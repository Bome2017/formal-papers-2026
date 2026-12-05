module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.RadialProfile
public import Papers.arxiv_2608_22640.SteadyState3DConverse
public import Papers.arxiv_2608_22640.SteadyState3DInterface
public import Papers.arxiv_2608_22640.SteadyState3DRegularity
public import Papers.arxiv_2608_22640.VerticalProfile
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Positive 2D Classical Elliptic Interface Solution Witness

Constructs an explicit, non-zero, strictly positive 2D classical elliptic interface solution witness
(`exists_pos_isClassicalInterfaceSolution`) for Theorem `\ref{t:3Dminimizer}` (`arXiv:2608.22640v1`,
Section 2.2) on the concentric colony-agar disk domain `Ω = B(0, 1)`, `ΩPlus = B(0, 1/2)`,
`ΩMinus = B(0, 1) \ closedBall 0 (1/2)`, `ΓD = sphere 0 1`, with diffusivity ratio `d₀ = 1 / 2`:

* `0 < c₀` a.e. on `ΓD` (positive surface measure on the positive-trace boundary set),
* `0 < gPlus` throughout `ΩPlus` and `0 < gMinus` throughout `ΩMinus`,
* `∇ gPlus x ≠ 0` and `∇ gMinus x ≠ 0` on the colony-agar interface with `interfaceFluxJump = 0`,
* `IsClassicalInterfaceSolution`, `IsSteadyWeakSolution`, and `IsSteadyMinimizer` hold jointly.

Also exports shared `C²` gluing and `W^{1,2}` Sobolev trace helpers (`quadTaylor`,
`contDiff_two_piecewise`, `hasDerivWithinAt_Ici_of_tendsto`, `hasDerivWithinAt_Iic_of_tendsto`,
`w1p_of_locallyLipschitz_bounded`, `trace_pos_measure_of_ae_const`); the mixed Dirichlet–Neumann
split-rectangle witness resides in `SteadyState3DRectWitness`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  `\label{t:3Dminimizer}` (lines 992–1220).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2608_22640

open TauCeti

/-! ### Non-zero, strictly positive 2D classical elliptic interface solution witness -/

section Positive2DWitness

private theorem gradient_comp_norm_sq {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (‖y‖ ^ 2)) x = (2 * deriv h (‖x‖ ^ 2)) • x := by
  apply ext_inner_right ℝ; intro v
  have hhd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (‖y‖ ^ 2))
      (deriv h (‖x‖ ^ 2) • 2 • innerSL ℝ x) x :=
    (hh (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [inner_gradient_left, hhd.fderiv]
  simp [innerSL_apply_apply, real_inner_smul_left]; ring

private theorem laplacian_comp_norm_sq {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (‖y‖ ^ 2)) x =
      4 * deriv h (‖x‖ ^ 2) + 4 * ‖x‖ ^ 2 * deriv (deriv h) (‖x‖ ^ 2) := by
  rw [ContDiff.laplacian_comp_norm_sq hh x, finrank_euclideanSpace_fin]
  norm_num; ring

/-- Second-order Taylor polynomial `v + d₁ * (s - a) + (d₂ / 2) * (s - a) ^ 2` at `a`. -/
def quadTaylor (a v d₁ d₂ s : ℝ) : ℝ := v + d₁ * (s - a) + (d₂ / 2) * (s - a) ^ 2

/-- Unfolds `quadTaylor`. -/
@[simp] theorem quadTaylor_def (a v d₁ d₂ s : ℝ) :
    quadTaylor a v d₁ d₂ s = v + d₁ * (s - a) + (d₂ / 2) * (s - a) ^ 2 := by rfl

private theorem contDiff_quadTaylor (a v d₁ d₂ : ℝ) : ContDiff ℝ ∞ (quadTaylor a v d₁ d₂) := by
  unfold quadTaylor; fun_prop

private theorem hasDerivAt_quadTaylor (a v d₁ d₂ s : ℝ) :
    HasDerivAt (quadTaylor a v d₁ d₂) (d₁ + d₂ * (s - a)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ v + d₁ * (x - a)) d₁ s := by
    simpa using (((hasDerivAt_id' s).sub_const a).const_mul d₁).const_add v
  have h2 : HasDerivAt (fun x : ℝ ↦ (d₂ / 2) * (x - a) ^ 2) (d₂ * (s - a)) s := by
    convert (((hasDerivAt_id' s).sub_const a).pow 2).const_mul (d₂ / 2) using 1
    simp; ring
  exact (h1.add h2).congr_deriv rfl

private theorem hasDerivAt_deriv_quadTaylor (a v d₁ d₂ s : ℝ) :
    HasDerivAt (deriv (quadTaylor a v d₁ d₂)) d₂ s := by
  have hev : deriv (quadTaylor a v d₁ d₂) = fun x ↦ d₁ + d₂ * (x - a) :=
    funext fun x ↦ (hasDerivAt_quadTaylor a v d₁ d₂ x).deriv
  rw [hev]
  simpa using (((hasDerivAt_id' s).sub_const a).const_mul d₂).const_add d₁

/-- Extends a `C²` function on `[0, 1]` by quadratic Taylor polynomials outside `[0, 1]`. -/
theorem contDiff_two_piecewise {φ φ₁ φ₂ : ℝ → ℝ}
    (hφ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ₁ s) s)
    (hφ0 : HasDerivWithinAt φ (φ₁ 0) (Ici 0) 0)
    (hφ1 : HasDerivWithinAt φ (φ₁ 1) (Iic 1) 1)
    (hφ₁ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt φ₁ (φ₂ s) s)
    (hφ₁0 : HasDerivWithinAt φ₁ (φ₂ 0) (Ici 0) 0)
    (hφ₁1 : HasDerivWithinAt φ₁ (φ₂ 1) (Iic 1) 1)
    (hφ₂ : ContinuousOn φ₂ (Icc 0 1)) :
    let g := fun s : ℝ ↦ if s < 0 then quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s
      else if 1 < s then quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s else φ s
    ContDiff ℝ 2 g ∧ (∀ s ∈ Icc (0 : ℝ) 1, g s = φ s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, deriv g s = φ₁ s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, deriv (deriv g) s = φ₂ s) := by
  intro g
  let p₀ := quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0); let p₁ := quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1)
  let g₁ : ℝ → ℝ := fun s ↦ if s < 0 then deriv p₀ s else if 1 < s then deriv p₁ s else φ₁ s
  let g₂ : ℝ → ℝ :=
    fun s ↦ if s < 0 then deriv (deriv p₀) s else if 1 < s then deriv (deriv p₁) s else φ₂ s
  have hg_Icc : ∀ s ∈ Icc (0 : ℝ) 1, g s = φ s := fun s hs ↦ by
    simp [g, not_lt.mpr hs.1, not_lt.mpr hs.2]
  have hnhds_Iic : Icc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := Icc_mem_nhdsLE zero_lt_one
  have hnhds_Ici : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  have hg₁_eq : ∀ s : ℝ, HasDerivAt g (g₁ s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · refine (hasDerivAt_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hs0) fun x (hx : x < 0) ↦ ?_) |>.congr_deriv ?_
      · dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      · dsimp only [g₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
        exact (hasDerivAt_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s).deriv.symm
    · have hleft : HasDerivWithinAt g (g₁ 0) (Iio 0) 0 := by
        have heq : EqOn g p₀ (Iic 0) := fun x hx ↦ by
          rcases eq_or_lt_of_le hx with rfl | hxlt <;> simp [g, p₀, quadTaylor, *]
        have hp₀_val : deriv p₀ 0 = φ₁ 0 :=
          (hasDerivAt_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) 0).deriv.trans (by ring)
        rw [show g₁ 0 = φ₁ 0 by simp [g₁]]
        simpa [quadTaylor] using (hasDerivAt_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0)
          0).hasDerivWithinAt.congr (heq.mono Iio_subset_Iic_self) (heq le_rfl)
      have hright : HasDerivWithinAt g (g₁ 0) (Ici 0) 0 := by
        rw [show g₁ 0 = φ₁ 0 by simp [g₁]]
        exact hφ0.congr_of_eventuallyEq (eventuallyEq_of_mem hnhds_Ici fun x hx ↦ hg_Icc x hx)
          (hg_Icc 0 ⟨le_rfl, zero_le_one⟩)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact (hasDerivWithinAt_Iio_iff_Iic.mp hleft).union hright
    · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
      · refine (hφ s ⟨hs0, hs1⟩).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds hs0 hs1) fun x hx ↦ hg_Icc x (Ioo_subset_Icc_self hx))
          |>.congr_deriv (by simp [g₁, not_lt.mpr hs0.le, not_lt.mpr hs1.le])
      · have hleft : HasDerivWithinAt g (g₁ 1) (Iic 1) 1 := by
          rw [show g₁ 1 = φ₁ 1 by simp [g₁]]
          exact hφ1.congr_of_eventuallyEq (eventuallyEq_of_mem hnhds_Iic fun x hx ↦ hg_Icc x hx)
            (hg_Icc 1 ⟨zero_le_one, le_rfl⟩)
        have hright : HasDerivWithinAt g (g₁ 1) (Ici 1) 1 := by
          have heq : EqOn g p₁ (Ici 1) := fun x hx ↦ by
            rcases eq_or_lt_of_le hx with rfl | hxgt
            · simp [g, p₁, quadTaylor]
            · have hn0 : ¬ x < 0 := by linarith
              simp [g, p₁, hn0, hxgt]
          rw [show g₁ 1 = φ₁ 1 by simp [g₁]]
          simpa [quadTaylor] using
            (hasDerivAt_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) 1).hasDerivWithinAt.congr heq (heq le_rfl)
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
        exact hleft.union hright
      · have hn0 : ¬ s < 0 := by linarith
        refine (hasDerivAt_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioi_mem_nhds hs1) fun x (hx : 1 < x) ↦ ?_) |>.congr_deriv ?_
        · have hxn0 : ¬ x < 0 := by linarith
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxn0, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        · dsimp only [g₁]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
          exact ((hasDerivAt_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s).deriv).symm
  have hg₁_Icc : ∀ s ∈ Icc (0 : ℝ) 1, deriv g s = φ₁ s := fun s hs ↦ by
    rw [(hg₁_eq s).deriv]; simp [g₁, not_lt.mpr hs.1, not_lt.mpr hs.2]
  have hg₂_eq : ∀ s : ℝ, HasDerivAt g₁ (g₂ s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · refine (hasDerivAt_deriv_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hs0) fun x (hx : x < 0) ↦ ?_) |>.congr_deriv ?_
      · dsimp only [g₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      · dsimp only [g₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
        exact ((hasDerivAt_deriv_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s).deriv).symm
    · have hleft : HasDerivWithinAt g₁ (g₂ 0) (Iic 0) 0 := by
        have heq : EqOn g₁ (deriv p₀) (Iic 0) := fun x hx ↦ by
          rcases eq_or_lt_of_le hx with rfl | hxlt
          · have hp₀0 : deriv p₀ 0 = φ₁ 0 := by
              rw [(hasDerivAt_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) 0).deriv]; ring
            dsimp only [g₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
              ite_eq_right_iff.mpr fun h ↦ by linarith, hp₀0]
          · dsimp only [g₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxlt h]
        rw [show g₂ 0 = φ₂ 0 by simp [g₂]]
        simpa using (hasDerivAt_deriv_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0)
          0).hasDerivWithinAt.congr heq (heq le_rfl)
      have hright : HasDerivWithinAt g₁ (g₂ 0) (Ici 0) 0 := by
        rw [show g₂ 0 = φ₂ 0 by simp [g₂]]
        refine hφ₁0.congr_of_eventuallyEq (eventuallyEq_of_mem hnhds_Ici fun x hx ↦ by
          simp [g₁, not_lt.mpr hx.1, not_lt.mpr hx.2]) (by simp [g₁])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact hleft.union hright
    · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
      · refine (hφ₁ s ⟨hs0, hs1⟩).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds hs0 hs1) fun x hx ↦ by
            simp [g₁, not_lt.mpr hx.1.le, not_lt.mpr hx.2.le])
          |>.congr_deriv (by simp [g₂, not_lt.mpr hs0.le, not_lt.mpr hs1.le])
      · have hleft : HasDerivWithinAt g₁ (g₂ 1) (Iic 1) 1 := by
          rw [show g₂ 1 = φ₂ 1 by simp [g₂]]
          refine hφ₁1.congr_of_eventuallyEq (eventuallyEq_of_mem hnhds_Iic fun x hx ↦ by
            simp [g₁, not_lt.mpr hx.1, not_lt.mpr hx.2]) (by simp [g₁])
        have hright : HasDerivWithinAt g₁ (g₂ 1) (Ici 1) 1 := by
          have heq : EqOn g₁ (deriv p₁) (Ici 1) := fun x hx ↦ by
            rcases eq_or_lt_of_le hx with rfl | hxgt
            · have hp₁1 : deriv p₁ 1 = φ₁ 1 := by
                rw [(hasDerivAt_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) 1).deriv]; ring
              dsimp only [g₁]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
                ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1), hp₁1]
            · have hn0 : ¬ x < 0 := by linarith
              dsimp only [g₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
                ite_eq_left_iff.mpr fun h ↦ absurd hxgt h]
          rw [show g₂ 1 = φ₂ 1 by simp [g₂]]
          simpa using (hasDerivAt_deriv_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1)
            1).hasDerivWithinAt.congr heq (heq le_rfl)
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
        exact hleft.union hright
      · have hn0 : ¬ s < 0 := by linarith
        refine (hasDerivAt_deriv_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioi_mem_nhds hs1) fun x (hx : 1 < x) ↦ ?_) |>.congr_deriv ?_
        · have hxn0 : ¬ x < 0 := by linarith
          dsimp only [g₁]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxn0, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        · dsimp only [g₂]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
          exact ((hasDerivAt_deriv_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s).deriv).symm
  have hg₂_eq_deriv : deriv (deriv g) = g₂ := funext fun s ↦ by
    rw [show deriv g = g₁ from funext fun x ↦ (hg₁_eq x).deriv, (hg₂_eq s).deriv]
  have hg₂_cont : Continuous g₂ := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), ← Icc_union_Ici_eq_Ici zero_le_one]
    have hdp₀ : Continuous (deriv (deriv p₀)) := continuous_const.congr fun x ↦
      (hasDerivAt_deriv_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) x).deriv.symm
    have hdp₁ : Continuous (deriv (deriv p₁)) := continuous_const.congr fun x ↦
      (hasDerivAt_deriv_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) x).deriv.symm
    refine (hdp₀.continuousOn.congr fun x hx ↦ ?_).union_of_isClosed
      ((hφ₂.congr fun x hx ↦ ?_).union_of_isClosed (hdp₁.continuousOn.congr fun x hx ↦ ?_)
        isClosed_Icc isClosed_Ici) isClosed_Iic (isClosed_Icc.union isClosed_Ici)
    · rcases eq_or_lt_of_le hx with rfl | hxlt
      · dsimp only [g₂]; rw [(hasDerivAt_deriv_quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) 0).deriv]; simp
      · dsimp only [g₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxlt h]
    · simp [g₂, not_lt.mpr hx.1, not_lt.mpr hx.2]
    · rcases eq_or_lt_of_le hx with rfl | hxgt
      · dsimp only [g₂]; rw [(hasDerivAt_deriv_quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) 1).deriv]
        simp [show ¬ (1 : ℝ) < 0 by norm_num]
      · have hn0 : ¬ x < 0 := by linarith
        dsimp only [g₂]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, ite_eq_left_iff.mpr fun h ↦ absurd hxgt h]
  have hcd2 : ContDiff ℝ 2 g := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hg₁_eq s).differentiableAt, by simp, ?_⟩
    rw [show deriv g = g₁ from funext fun x ↦ (hg₁_eq x).deriv, contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hg₂_eq s).differentiableAt, ?_⟩
    rw [show deriv g₁ = g₂ from funext fun s ↦ (hg₂_eq s).deriv]; exact hg₂_cont
  refine ⟨hcd2, hg_Icc, hg₁_Icc,
    fun s hs ↦ by rw [hg₂_eq_deriv]; simp [g₂, not_lt.mpr hs.1, not_lt.mpr hs.2]⟩

/-- Right-endpoint derivative at `0` from interior derivatives and right-continuity of `g'`. -/
theorem hasDerivWithinAt_Ici_of_tendsto {g g' : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc 0 1)) (hgd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'c : ContinuousWithinAt g' (Icc 0 1) 0) : HasDerivWithinAt g (g' 0) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
    show (Ioi (0 : ℝ) \ {0}) = Ioi 0 from by ext; simp]
  refine Tendsto.congr' (EventuallyEq.symm <| by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); rw [slope_def_field, sub_zero]) ?_
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg'c.tendsto ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun x hx0 hxd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hxd
  have hx1 : x < 1 := hxd.trans_le (min_le_right _ _)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope g hx0
    (hgc.mono (Icc_subset_Icc_right hx1.le))
    (fun y hy ↦ (hgd y ⟨hy.1, hy.2.trans hx1⟩).differentiableAt.differentiableWithinAt)
  rw [sub_zero] at hξ_eq
  rw [← hξ_eq, (hgd ξ ⟨hξ_mem.1, hξ_mem.2.trans hx1⟩).deriv]
  exact hball ⟨hξ_mem.1.le, hξ_mem.2.le.trans hx1.le⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_mem.1]
    exact hξ_mem.2.trans (hxd.trans_le (min_le_left _ _)))

/-- Left-endpoint derivative at `1` from interior derivatives and left-continuity of `g'`. -/
theorem hasDerivWithinAt_Iic_of_tendsto {g g' : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc 0 1)) (hgd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'c : ContinuousWithinAt g' (Icc 0 1) 1) : HasDerivWithinAt g (g' 1) (Iic 1) 1 := by
  have hrev := hasDerivWithinAt_Ici_of_tendsto (g := fun t ↦ g (1 - t)) (g' := fun t ↦ -g' (1 - t))
    (hgc.comp (continuous_const.sub continuous_id).continuousOn fun _ ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ ((hgd (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring))
    (((by simpa only [sub_zero] using hg'c : ContinuousWithinAt g' (Icc (0 : ℝ) 1) (1 - 0)).comp
      (continuous_const.sub continuous_id).continuousWithinAt
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg)
  simp only [sub_zero] at hrev
  have h11 : HasDerivWithinAt (fun t ↦ g (1 - t)) (-g' 1) (Ici (0 : ℝ)) (1 - 1) := by
    simpa only [sub_self] using hrev
  simpa [Function.comp_def] using (h11.scomp (1 : ℝ)
    ((hasDerivAt_id' (1 : ℝ)).const_sub 1).hasDerivWithinAt
    (fun _ hx ↦ show (0 : ℝ) ≤ 1 - _ by linarith [mem_Iic.mp hx])).congr_deriv (by ring)

private theorem exists_smooth_log3_profile :
    ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧
      (∀ u ∈ Icc (0 : ℝ) 1, h u = Real.log (1 + 3 * u)) ∧ h 0 = 0 ∧ deriv h 0 = 3 := by
  let φ : ℝ → ℝ := fun u ↦ Real.log (1 + 3 * u)
  let φ₁ : ℝ → ℝ := fun u ↦ 3 / (1 + 3 * u); let φ₂ : ℝ → ℝ := fun u ↦ -9 / (1 + 3 * u) ^ 2
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 + 3 * u := fun u hu ↦ by linarith [hu.1]
  have hd1 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ₁ u) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 3 * x) 3 u := by
      simpa using ((hasDerivAt_id' u).const_mul 3).const_add 1
    have hlog : HasDerivAt (Real.log ∘ fun x : ℝ ↦ 1 + 3 * x) ((1 + 3 * u)⁻¹ * 3) u :=
      (Real.hasDerivAt_log (hpos u hu).ne').comp u hlin
    exact hlog.congr_deriv (by dsimp only [φ₁]; ring)
  have hd2 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt φ₁ (φ₂ u) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 3 * x) 3 u := by
      simpa using ((hasDerivAt_id' u).const_mul 3).const_add 1
    refine ((hlin.inv (hpos u hu).ne').const_mul 3).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · dsimp only [φ₁]; rw [div_eq_mul_inv]; rfl
    · dsimp only [φ₂]; ring
  have hc2 : ContinuousOn φ₂ (Icc 0 1) := ContinuousOn.div continuousOn_const
    ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
    fun u hu ↦ pow_ne_zero 2 (hpos u hu).ne'
  obtain ⟨hh_cd, hh_eq, hh_d1, _⟩ := contDiff_two_piecewise
    (fun u hu ↦ hd1 u (Ioo_subset_Icc_self hu)) (hd1 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
    (hd1 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt (fun u hu ↦ hd2 u (Ioo_subset_Icc_self hu))
    (hd2 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt (hd2 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
    hc2
  exact ⟨_, hh_cd, hh_eq, (hh_eq 0 ⟨le_rfl, zero_le_one⟩).trans (by simp [φ]),
    (hh_d1 0 ⟨le_rfl, zero_le_one⟩).trans (by simp [φ₁])⟩

private theorem exists_smooth_radialMonod_profile :
    let f := radialSteadySol (1 / 2) 1
    let q₁ := deriv f (1 / 2)
    ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧
      (∀ s ∈ Icc (0 : ℝ) 1, h s = f (Real.sqrt s / 2)) ∧
      h 1 = 1 ∧ deriv h 1 = q₁ / 4 := by
  intro f q₁
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hc₀ : (0 : ℝ) < 1 := zero_lt_one
  have hf_pos : ∀ r : ℝ, 0 < f r := fun _ ↦ radialSteadySol_pos hR hc₀
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_radialSteadySol hR hc₀).continuousAt
  let φ : ℝ → ℝ := fun s ↦ f (Real.sqrt s / 2)
  let φ₁ : ℝ → ℝ := fun s ↦ (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..1, t * monodRate (φ (t ^ 2 * s))
  let φ₂ : ℝ → ℝ := fun s ↦
    (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 3 * (1 / (1 + φ (t ^ 2 * s)) ^ 2) * φ₁ (t ^ 2 * s)
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ hf_pos (Real.sqrt s / 2)
  have hφ_cont : Continuous φ := hf_cont.comp (Real.continuous_sqrt.div_const 2)
  have hφ₁_cont : Continuous φ₁ := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_snd.mul (contDiffOn_monodRate.continuousOn.comp_continuous
        (hφ_cont.comp ((continuous_snd.pow 2).mul continuous_fst)) fun p ↦ mem_Ioi.mpr (by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
          linarith [hφ_pos (p.2 ^ 2 * p.1)]))) 0 1)
  have hφ₂_cont : Continuous φ₂ := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_snd.pow 3).mul (Continuous.div continuous_const
        ((continuous_const.add (hφ_cont.comp ((continuous_snd.pow 2).mul continuous_fst))).pow 2)
        fun p ↦ pow_ne_zero 2 (by
          dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
          linarith [hφ_pos (p.2 ^ 2 * p.1)]))).mul
        (hφ₁_cont.comp ((continuous_snd.pow 2).mul continuous_fst))) 0 1)
  have hd_pos : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt φ (φ₁ s) s := fun s hs ↦ by
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt x / 2) (1 / (4 * Real.sqrt s)) s := by
      convert (Real.hasDerivAt_sqrt hs.1.ne').div_const 2 using 1; ring
    have hf_s := (hasDerivAt_radialSteadySol (r := Real.sqrt s / 2) hR hc₀).comp s hsqrt
    have hr_mem : Real.sqrt s / 2 ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨div_nonneg (Real.sqrt_nonneg s) (by norm_num),
        by have hle : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs.2; linarith⟩
    have hint := mul_derivWithin_radialSteadySol_eq_integral hR hc₀ hr_mem
    rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ hr_mem] at hint
    let r := Real.sqrt s / 2
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hs.1) (by norm_num)
    have hsub : (∫ ρ in (0 : ℝ)..r, ρ * monodRate (f ρ)) =
        r * ∫ t in (0 : ℝ)..1, (r * t) * monodRate (f (r * t)) := by
      simpa using (intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (c := r) (f := fun ρ ↦ ρ * monodRate (f ρ))).symm
    have hdr : deriv f r = r * ∫ t in (0 : ℝ)..1, t * monodRate (f (r * t)) := by
      refine mul_left_cancel₀ hr_pos.ne' (hint.trans (hsub.trans ?_))
      congr 1; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hderiv_eq : deriv f (Real.sqrt s / 2) * (1 / (4 * Real.sqrt s)) = φ₁ s := by
      dsimp only [φ₁]; rw [show Real.sqrt s / 2 = r from rfl, hdr]
      have hrt_eq : ∀ t : ℝ, 0 ≤ t → r * t = Real.sqrt (t ^ 2 * s) / 2 := fun t ht ↦ by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]; dsimp only [r]; ring
      have hint_eq : (∫ t in (0 : ℝ)..1, t * monodRate (f (r * t))) =
          ∫ t in (0 : ℝ)..1, t * monodRate (φ (t ^ 2 * s)) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; rw [hrt_eq t ht.1]
      rw [hint_eq]
      have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      let I := ∫ t in (0 : ℝ)..1, t * monodRate (φ (t ^ 2 * s))
      change r * I * (1 / (4 * Real.sqrt s)) = (1 / 8) * I
      dsimp only [r]; field_simp; ring
    exact hf_s.congr_deriv hderiv_eq
  have hd0 : HasDerivWithinAt φ (φ₁ 0) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto hφ_cont.continuousOn (fun s hs ↦ hd_pos s ⟨hs.1, hs.2.le⟩)
      hφ₁_cont.continuousWithinAt
  have hd1 : HasDerivWithinAt φ (φ₁ 1) (Iic 1) 1 :=
    (hd_pos 1 ⟨zero_lt_one, le_rfl⟩).hasDerivWithinAt
  have hd2_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt φ₁ (φ₂ s) s := fun s hs ↦ by
    let F : ℝ → ℝ → ℝ := fun u t ↦ t * monodRate (φ (t ^ 2 * u))
    let F' : ℝ → ℝ → ℝ := fun u t ↦
      t ^ 3 * (1 / (1 + φ (t ^ 2 * u)) ^ 2) * φ₁ (t ^ 2 * u)
    have hF_meas : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (F u) (volume.restrict (uIoc 0 1)) :=
      Eventually.of_forall fun u ↦ (continuous_id.mul
        (contDiffOn_monodRate.continuousOn.comp_continuous (hφ_cont.comp
        ((continuous_id.pow 2).mul continuous_const)) fun t ↦ mem_Ioi.mpr (by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
          linarith [hφ_pos (t ^ 2 * u)]))).aestronglyMeasurable
    have hF_int : IntervalIntegrable (F s) volume 0 1 :=
      (continuous_id.mul (contDiffOn_monodRate.continuousOn.comp_continuous
        (hφ_cont.comp ((continuous_id.pow 2).mul continuous_const)) fun t ↦ mem_Ioi.mpr (by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
          linarith [hφ_pos (t ^ 2 * s)]))).intervalIntegrable 0 1
    have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (uIoc 0 1)) :=
      (((continuous_id.pow 3).mul (Continuous.div continuous_const
        ((continuous_const.add (hφ_cont.comp ((continuous_id.pow 2).mul continuous_const))).pow 2)
        fun t ↦ pow_ne_zero 2 (by
          dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
          linarith [hφ_pos (t ^ 2 * s)]))).mul
        (hφ₁_cont.comp ((continuous_id.pow 2).mul continuous_const))).aestronglyMeasurable
    have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ ‖F' p.1 p.2‖) :=
      (((continuous_snd.pow 3).mul (Continuous.div continuous_const
        ((continuous_const.add (hφ_cont.comp ((continuous_snd.pow 2).mul continuous_fst))).pow 2)
        fun p ↦ pow_ne_zero 2 (by
          dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
          linarith [hφ_pos (p.2 ^ 2 * p.1)]))).mul
        (hφ₁_cont.comp ((continuous_snd.pow 2).mul continuous_fst))).norm
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b :=
      1))).exists_bound_of_continuousOn hF'_cont.continuousOn
    have hbound : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ∀ u ∈ ball s (min s (1 - s)), ‖F' u t‖ ≤ |B| := by
      rw [uIoc_of_le zero_le_one]
      refine Eventually.of_forall fun t ht u hu ↦ ?_
      rw [mem_ball, Real.dist_eq] at hu
      have hu_cc : u ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(abs_lt.mp (hu.trans_le (min_le_left _ _))).1],
         by linarith [(abs_lt.mp (hu.trans_le (min_le_right _ _))).2]⟩
      simpa only [norm_norm] using (hB (u, t) ⟨hu_cc, ⟨ht.1.le, ht.2⟩⟩).trans (le_abs_self B)
    have hderiv_pt : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 →
        ∀ u ∈ ball s (min s (1 - s)), HasDerivAt (fun x ↦ F x t) (F' u t) u := by
      rw [uIoc_of_le zero_le_one]
      refine Eventually.of_forall fun t ht u hu ↦ ?_
      rw [mem_ball, Real.dist_eq] at hu
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [(abs_lt.mp (hu.trans_le (min_le_left _ _))).1],
         by linarith [(abs_lt.mp (hu.trans_le (min_le_right _ _))).2]⟩
      have harg_pos : 0 < t ^ 2 * u := mul_pos (pow_pos ht.1 2) hu_oo.1
      have harg_le : t ^ 2 * u ≤ 1 := by
        have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [hu_oo.1, hu_oo.2]
      have harg_d : HasDerivAt (fun x : ℝ ↦ t ^ 2 * x) (t ^ 2) u := by
        simpa using (hasDerivAt_id' u).const_mul (t ^ 2)
      have hφ_d : HasDerivAt (fun x ↦ φ (t ^ 2 * x)) (φ₁ (t ^ 2 * u) * t ^ 2) u :=
        (hd_pos (t ^ 2 * u) ⟨harg_pos, harg_le⟩).comp u harg_d
      have hmon_d : HasDerivAt (fun x ↦ monodRate (φ (t ^ 2 * x)))
          (1 / (1 + φ (t ^ 2 * u)) ^ 2 * (φ₁ (t ^ 2 * u) * t ^ 2)) u :=
        (hasDerivAt_monodRate (by linarith [hφ_pos (t ^ 2 * u)])).comp u hφ_d
      exact (hmon_d.const_mul t).congr_deriv (by dsimp only [F']; ring)
    exact ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds s (lt_min hs.1 (sub_pos.mpr hs.2))) hF_meas hF_int hF'_meas hbound
      (intervalIntegrable_const) hderiv_pt).2).const_mul (1 / 8 : ℝ)
  have hd2_0 : HasDerivWithinAt φ₁ (φ₂ 0) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto hφ₁_cont.continuousOn hd2_Ioo hφ₂_cont.continuousWithinAt
  have hd2_1 : HasDerivWithinAt φ₁ (φ₂ 1) (Iic 1) 1 :=
    hasDerivWithinAt_Iic_of_tendsto hφ₁_cont.continuousOn hd2_Ioo hφ₂_cont.continuousWithinAt
  obtain ⟨hh_cd, hh_eq, hh_d1, _⟩ := contDiff_two_piecewise
    (fun s hs ↦ hd_pos s ⟨hs.1, hs.2.le⟩) hd0 hd1 hd2_Ioo hd2_0 hd2_1 hφ₂_cont.continuousOn
  have h1_val : (fun s : ℝ ↦ if s < 0 then quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s
      else if 1 < s then quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s else φ s) 1 = 1 := by
    rw [hh_eq 1 ⟨zero_le_one, le_rfl⟩]; dsimp only [φ, f]; rw [Real.sqrt_one]
    exact radialSteadySol_at_radius hR hc₀
  have h1_deriv : deriv (fun s : ℝ ↦ if s < 0 then quadTaylor 0 (φ 0) (φ₁ 0) (φ₂ 0) s
      else if 1 < s then quadTaylor 1 (φ 1) (φ₁ 1) (φ₂ 1) s else φ s) 1 = q₁ / 4 := by
    rw [hh_d1 1 ⟨zero_le_one, le_rfl⟩]
    have h1 := (hd_pos 1 ⟨zero_lt_one, le_rfl⟩).unique
      ((hasDerivAt_radialSteadySol (r := Real.sqrt 1 / 2) hR hc₀).comp 1
        ((Real.hasDerivAt_sqrt one_ne_zero).div_const 2))
    rw [show Real.sqrt 1 / 2 = 1 / 2 by norm_num, Real.sqrt_one] at h1
    dsimp only [q₁]; linarith
  exact ⟨_, hh_cd, hh_eq, h1_val, h1_deriv⟩

/-- Constructs a `W^{1,2}(Ω)` element from a continuous, locally Lipschitz function with bounded
weak gradient. -/
theorem w1p_of_locallyLipschitz_bounded {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_cont : Continuous u) (hu_lip : LocallyLipschitzOn Ω u)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hG_meas : Measurable G)
    (hG_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖G x‖ ≤ M)
    (hderiv : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      HasFDerivAt u (innerSL ℝ (G x)) x) :
    ∃ c : W1p volume Ω 2,
      W1p.value c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u ∧
      W1p.gradient c =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] G := by
  let E := EuclideanSpace ℝ (Fin 2)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  obtain ⟨Mu, hMu⟩ := (isBoundedLipschitzDomain_iff.mp
    hΩ).1.isCompact_closure.exists_bound_of_continuousOn hu_cont.continuousOn
  obtain ⟨MG, hMG⟩ := hG_bdd
  have hu_lp : MemLp u 2 (volume.restrict (Ω : Set E)) :=
    (memLp_top_of_bound hu_cont.aestronglyMeasurable Mu
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        hMu x (subset_closure hx))).mono_exponent le_top
  have hG_lp : MemLp G 2 (volume.restrict (Ω : Set E)) :=
    (memLp_top_of_bound hG_meas.aestronglyMeasurable MG
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hMG x hx)).mono_exponent le_top
  have hweak : HasWeakFDerivOn volume Ω (hu_lp.toLp u) (fun x ↦ innerSL ℝ ((hG_lp.toLp G) x)) :=
    ((hu_lip.hasWeakFDerivOn hderiv).congr_ae hu_lp.coeFn_toLp.symm).congr_ae_deriv
      (hG_lp.coeFn_toLp.mono fun x hx ↦ by ext v; simp [hx])
  exact ⟨W1p.mk (hu_lp.toLp u) (hG_lp.toLp G) hweak,
    by rw [W1p.value_mk]; exact hu_lp.coeFn_toLp, by rw [W1p.gradient_mk]; exact hG_lp.coeFn_toLp⟩

/-- Positivity of the surface measure of `{x ∈ ΓD | 0 < partialBoundaryTraceL ... c₀ x}` when `c₀`
agrees a.e. on `Ω` with a continuous function taking a positive constant value `v` on `ΓD`. -/
theorem trace_pos_measure_of_ae_const {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))} (hΓD_m : MeasurableSet ΓD)
    (hΓD_pos : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    (c₀ : W1p volume Ω 2) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g)
    (hc₀_val : W1p.value c₀ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g)
    {v : ℝ} (hv_pos : 0 < v) (hg_on : ∀ x ∈ ΓD, g x = v) :
    0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      {x ∈ ΓD | 0 < partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD c₀ x} := by
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let tr₀ := partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD c₀
  have htr : (tr₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[σ.restrict ΓD] fun _ ↦ v :=
    (partialBoundaryTraceL_ae_eq (by decide) hΩ ΓD c₀).trans
      (((frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) hΩ
        hg.continuousOn hc₀_val).filter_mono
        (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD)))).trans
        (by rw [EventuallyEq, ae_restrict_iff' hΓD_m]; exact Eventually.of_forall hg_on))
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < tr₀ x}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable tr₀).measurable
  have hnullS : (σ.restrict ΓD) Sᶜ = 0 := measure_mono_null
    (show Sᶜ ⊆ {x | tr₀ x ≠ v} from fun x hx heq ↦ hx (show 0 < tr₀ x by rw [heq]; exact hv_pos))
    (ae_iff.mp htr)
  have hposS : 0 < (σ.restrict ΓD) S := by
    have hle := measure_union_le (μ := σ.restrict ΓD) S Sᶜ
    rw [union_compl_self, Measure.restrict_apply_univ, hnullS, add_zero] at hle
    exact hΓD_pos.trans_le hle
  rwa [Measure.restrict_apply hSm, inter_comm] at hposS

/-- Non-zero, strictly positive 2D classical elliptic interface solution witness on the concentric
colony-agar disk domain `Ω = B(0, 1)`, `ΩPlus = B(0, 1/2)`, `ΩMinus = B(0, 1) \ closedBall 0 (1/2)`,
`ΓD = sphere 0 1`, with diffusivity ratio `d₀ = 1 / 2`. -/
theorem exists_pos_isClassicalInterfaceSolution :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
    let ΩPlus : Opens E := ⟨ball (0 : E) (1 / 2), isOpen_ball⟩
    let ΩMinus : Opens E := ⟨ball (0 : E) 1 \ closedBall (0 : E) (1 / 2),
      isOpen_ball.sdiff isClosed_closedBall⟩
    let ΓD : Set E := sphere (0 : E) 1
    ∃ (hΩ : IsBoundedLipschitzDomain (Ω : Set E))
      (c₀ c : W1p volume Ω 2) (gPlus gMinus : E → ℝ),
      0 < PDE.euclideanSurfaceMeasure (Ω : Set E)
        {x ∈ ΓD | 0 < partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD c₀ x} ∧
      IsClassicalInterfaceSolution (by decide : 0 < 2) ΩPlus ΩMinus hΩ (1 / 2) ΓD c₀ c
        gPlus gMinus ∧
      IsSteadyWeakSolution (by decide : 0 < 2) hΩ (1 / 2) (ΩPlus : Set E) ΓD c₀ c ∧
      IsSteadyMinimizer (by decide : 0 < 2) hΩ (1 / 2) (ΩPlus : Set E) ΓD c₀ c ∧
      (∀ x ∈ ΩPlus, 0 < gPlus x) ∧ (∀ x ∈ ΩMinus, 0 < gMinus x) ∧
      (∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E), ∇ gPlus x ≠ 0 ∧ ∇ gMinus x ≠ 0) := by
  let E := EuclideanSpace ℝ (Fin 2); let Ω : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let ΩPlus : Opens E := ⟨ball (0 : E) (1 / 2), isOpen_ball⟩
  let ΩMinus : Opens E := ⟨ball (0 : E) 1 \ closedBall (0 : E) (1 / 2),
    isOpen_ball.sdiff isClosed_closedBall⟩; let ΓD : Set E := sphere (0 : E) 1
  have hΩ : IsBoundedLipschitzDomain (Ω : Set E) := (PDE.isBoundedCkHolderDomain_ball (d := 2)
    (by decide) le_rfl le_rfl zero_le_one one_pos 0).isBoundedLipschitzDomain
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hc₀1 : (0 : ℝ) < 1 := zero_lt_one
  let f := radialSteadySol (1 / 2) 1; let q₁ := deriv f (1 / 2)
  have hq₁_pos : 0 < q₁ := by
    dsimp only [q₁, f]; rw [← derivWithin_radialSteadySol_eq_deriv hR hc₀1 ⟨by norm_num, le_rfl⟩]
    exact derivWithin_radialSteadySol_at_radius_pos hR hc₀1
  obtain ⟨hRad, hhRad_cd, hhRad_eq, hhRad_1, hhRad_d1⟩ := exists_smooth_radialMonod_profile
  obtain ⟨hLog, hhLog_cd, hhLog_eq, hhLog_0, hhLog_d0⟩ := exists_smooth_log3_profile
  let gPlus : E → ℝ := fun x ↦ hRad (4 * ‖x‖ ^ 2)
  let gMinus : E → ℝ := fun x ↦ 1 + (q₁ / 2) * hLog ((4 * ‖x‖ ^ 2 - 1) / 3)
  have hgP_cd : ContDiff ℝ 2 gPlus := hhRad_cd.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hgM_cd : ContDiff ℝ 2 gMinus := contDiff_const.add (contDiff_const.mul
    (hhLog_cd.comp (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 3)))
  have hgP_pos : ∀ x ∈ ΩPlus, 0 < gPlus x := fun x hx ↦ by
    dsimp only [gPlus]
    rw [hhRad_eq _ ⟨by positivity, by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]⟩]
    exact radialSteadySol_pos hR hc₀1
  have hgM_pos : ∀ x ∈ ΩMinus, 0 < gMinus x := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
    have hx2 : 1 / 2 < ‖x‖ := lt_of_not_ge fun h ↦ hx.2 (mem_closedBall_zero_iff.mpr h)
    dsimp only [gMinus]; nlinarith [show 0 < hLog ((4 * ‖x‖ ^ 2 - 1) / 3) by
      rw [hhLog_eq _ ⟨by nlinarith, by nlinarith⟩]; exact Real.log_pos (by nlinarith)]
  have hgP_pde : ∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0 := by
    have hsub : ∀ x ∈ (ΩPlus : Set E) \ ({0} : Set E), Δ gPlus x - monodRate (gPlus x) = 0 := by
      rintro x ⟨hxP, hx0⟩
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx0)
      have hx_lt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hxP
      let r := ‖x‖; let H : ℝ → ℝ := fun ρ ↦ hRad (4 * ρ ^ 2)
      have hH_eq : ∀ ρ ∈ Ioo (0 : ℝ) (1 / 2), H ρ = f ρ := fun ρ hρ ↦ by
        dsimp only [H]
        rw [hhRad_eq (4 * ρ ^ 2) ⟨by positivity, by nlinarith [hρ.1, hρ.2]⟩,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hρ.1.le,
          show (Real.sqrt 4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq
            (by norm_num)], show 2 * ρ / 2 = ρ by ring]
      have hH_d1 : ∀ ρ ∈ Ioo (0 : ℝ) (1 / 2), deriv H ρ = deriv f ρ := fun ρ hρ ↦
        Filter.EventuallyEq.deriv_eq
          (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hρ) fun t ht ↦ hH_eq t ht)
      have hH_chain : ∀ ρ : ℝ, deriv H ρ = 8 * ρ * deriv hRad (4 * ρ ^ 2) := fun ρ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * ρ) ρ := by
          convert ((hasDerivAt_id' ρ).pow 2).const_mul 4 using 1; ring
        have h2 := ((hhRad_cd.differentiable two_ne_zero (4 * ρ ^ 2)).hasDerivAt.comp ρ h1).deriv
        change deriv H ρ = _ at h2; rw [h2]; ring
      have hmul_eq : EqOn (fun ρ : ℝ ↦ 8 * ρ ^ 2 * deriv hRad (4 * ρ ^ 2))
          (fun ρ : ℝ ↦ ρ * deriv f ρ) (Ioo 0 (1 / 2)) := fun ρ hρ ↦ by
        dsimp only; rw [show 8 * ρ ^ 2 * deriv hRad (4 * ρ ^ 2) =
          ρ * (8 * ρ * deriv hRad (4 * ρ ^ 2)) by ring, ← hH_chain ρ, hH_d1 ρ hρ]
      have hd_eq := Filter.EventuallyEq.deriv_eq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hx_pos, hx_lt⟩) hmul_eq)
      have h_inner_d : HasDerivAt (fun ρ : ℝ ↦ 4 * ρ ^ 2) (8 * r) r := by
        convert ((hasDerivAt_id' r).pow 2).const_mul 4 using 1; ring
      have h_d2 : HasDerivAt (deriv hRad ∘ fun ρ : ℝ ↦ 4 * ρ ^ 2)
          (deriv (deriv hRad) (4 * r ^ 2) * (8 * r)) r :=
        (hhRad_cd.differentiable_deriv_two (4 * r ^ 2)).hasDerivAt.comp r h_inner_d
      have hlhs_d : HasDerivAt (fun ρ : ℝ ↦ 8 * ρ ^ 2 * deriv hRad (4 * ρ ^ 2))
          (16 * r * deriv hRad (4 * r ^ 2) + 64 * r ^ 3 * deriv (deriv hRad) (4 * r ^ 2)) r := by
        have hsq_d : HasDerivAt (fun ρ : ℝ ↦ 8 * ρ ^ 2) (16 * r) r := by
          convert ((hasDerivAt_id' r).pow 2).const_mul 8 using 1; ring
        exact (hsq_d.mul h_d2).congr_deriv (by dsimp only [Function.comp_apply]; ring)
      have hode := deriv_mul_deriv_radialSteadySol hR hc₀1 ⟨hx_pos, hx_lt⟩
      have hlap_r : 16 * r * deriv hRad (4 * r ^ 2) + 64 * r ^ 3 * deriv (deriv hRad) (4 * r ^ 2) =
          r * monodRate (f r) := by rw [← hlhs_d.deriv, hd_eq, hode]
      have hlap_eq : Δ gPlus x = monodRate (f r) := by
        have hL : Δ gPlus x = 16 * deriv hRad (4 * r ^ 2) +
            64 * r ^ 2 * deriv (deriv hRad) (4 * r ^ 2) := by
          let hComp : ℝ → ℝ := fun s ↦ hRad (4 * s)
          have hComp_cd : ContDiff ℝ 2 hComp := hhRad_cd.comp (contDiff_const.mul contDiff_id)
          have hd1c : ∀ s : ℝ, deriv hComp s = 4 * deriv hRad (4 * s) := fun s ↦ by
            have h1 : HasDerivAt (hRad ∘ fun t : ℝ ↦ 4 * t) (deriv hRad (4 * s) * 4) s :=
              (hhRad_cd.differentiable two_ne_zero (4 * s)).hasDerivAt.comp
                (h := fun t : ℝ ↦ 4 * t) s (by simpa using (hasDerivAt_id' s).const_mul 4)
            change deriv (hRad ∘ fun t : ℝ ↦ 4 * t) s = _; rw [h1.deriv]; ring
          have hd2c : ∀ s : ℝ, deriv (deriv hComp) s = 16 * deriv (deriv hRad) (4 * s) := fun s ↦ by
            rw [show deriv hComp = fun t ↦ 4 * deriv hRad (4 * t) from funext hd1c]
            have h1 : HasDerivAt (deriv hRad ∘ fun t : ℝ ↦ 4 * t)
                (deriv (deriv hRad) (4 * s) * 4) s :=
              (hhRad_cd.differentiable_deriv_two (4 * s)).hasDerivAt.comp
                (h := fun t : ℝ ↦ 4 * t) s (by simpa using (hasDerivAt_id' s).const_mul 4)
            exact ((h1.const_mul 4).deriv).trans (by ring)
          dsimp only [gPlus, r]
          rw [show (fun y : E ↦ hRad (4 * ‖y‖ ^ 2)) = fun y : E ↦ hComp (‖y‖ ^ 2) from rfl,
            laplacian_comp_norm_sq hComp_cd x, hd1c (‖x‖ ^ 2), hd2c (‖x‖ ^ 2)]; ring
        rw [hL]; exact mul_left_cancel₀ hx_pos.ne' (by linarith)
      rw [hlap_eq, ← hH_eq r ⟨hx_pos, hx_lt⟩]; simp [H, r, gPlus]
    have hcont : ContinuousOn (fun x : E ↦ Δ gPlus x - monodRate (gPlus x)) (ΩPlus : Set E) :=
      ((hgP_cd.laplacian (m := 0) (by norm_num)).continuous.continuousOn).sub
        (contDiffOn_monodRate.continuousOn.comp hgP_cd.continuous.continuousOn fun x hx ↦
          mem_Ioi.mpr (by linarith [hgP_pos x hx]))
    intro x hx; rcases eq_or_ne x 0 with rfl | hx0
    · have hmem : (ΩPlus : Set E) ∈ 𝓝[≠] (0 : E) := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)
      have hne : NeBot (𝓝[(ΩPlus : Set E) \ {0}] (0 : E)) := by
        rw [Set.sdiff_eq, nhdsWithin_inter_of_mem hmem]; infer_instance
      refine tendsto_nhds_unique ((hcont.continuousWithinAt hx).mono_left
        (nhdsWithin_mono 0 (sdiff_subset (t := {0})))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx), self_mem_nhdsWithin] with y
        _ hy0; exact (hsub y hy0).symm
    · exact hsub x ⟨hx, hx0⟩
  have hgM_pde : ∀ x ∈ ΩMinus, (1 / 2 : ℝ) * Δ gMinus x = 0 := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
    have hx2 : 1 / 2 < ‖x‖ := lt_of_not_ge fun h ↦ hx.2 (mem_closedBall_zero_iff.mpr h)
    have hnx_pos : 0 < ‖x‖ := by linarith
    let hM : ℝ → ℝ := fun s ↦ 1 + (q₁ / 2) * hLog ((4 * s - 1) / 3)
    have hhM_cd : ContDiff ℝ 2 hM := contDiff_const.add (contDiff_const.mul
      (hhLog_cd.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)))
    have hhM_eq : hM =ᶠ[𝓝 (‖x‖ ^ 2)] fun s ↦ 1 + (q₁ / 2) * Real.log (4 * s) :=
      eventuallyEq_of_mem ((isOpen_Ioo (a := (1 / 4 : ℝ)) (b := 1)).mem_nhds
        ⟨by nlinarith, by nlinarith⟩) fun s hs ↦ by
        dsimp only [hM]; rw [hhLog_eq ((4 * s - 1) / 3) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          show 1 + 3 * ((4 * s - 1) / 3) = 4 * s by ring]
    have hd1 : ∀ᶠ s in 𝓝 (‖x‖ ^ 2), deriv hM s = (q₁ / 2) / s := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr hhM_eq,
        isOpen_Ioi.mem_nhds (by positivity : (0 : ℝ) < ‖x‖ ^ 2)] with s hev (hs : 0 < s)
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 s := by simpa using (hasDerivAt_id' s).const_mul 4
      exact (((Real.hasDerivAt_log (by positivity : 4 * s ≠ 0)).comp s h1).const_mul
        (q₁ / 2) |>.const_add 1).deriv.trans (by field_simp)
    have hd2 : deriv (deriv hM) (‖x‖ ^ 2) = -(q₁ / 2) / (‖x‖ ^ 2) ^ 2 := by
      rw [EventuallyEq.deriv_eq hd1]
      have h1 := ((hasDerivAt_id' (‖x‖ ^ 2)).inv (pow_ne_zero 2 hnx_pos.ne')).const_mul (q₁ / 2)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [div_eq_mul_inv]; rfl)).deriv.trans (by ring)
    have hlap : Δ gMinus x = 0 := by
      dsimp only [gMinus]
      rw [show (fun y : E ↦ 1 + (q₁ / 2) * hLog ((4 * ‖y‖ ^ 2 - 1) / 3)) =
          fun y : E ↦ hM (‖y‖ ^ 2) from rfl,
        laplacian_comp_norm_sq hhM_cd x, hd1.self_of_nhds, hd2]
      field_simp; ring
    rw [hlap, mul_zero]
  have hiface_vals : ∀ x ∈ sphere (0 : E) (1 / 2),
      gPlus x = 1 ∧ gMinus x = 1 ∧ ∇ gPlus x = (2 * q₁) • x ∧ ∇ gMinus x = (4 * q₁) • x := by
    intro x hx
    have hnx : ‖x‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hx
    have hsq : 4 * ‖x‖ ^ 2 = 1 := by rw [hnx]; norm_num
    have hu0 : (4 * ‖x‖ ^ 2 - 1) / 3 = 0 := by rw [hsq]; norm_num
    refine ⟨by dsimp only [gPlus]; rw [hsq, hhRad_1],
      by dsimp only [gMinus]; rw [hu0, hhLog_0]; ring, ?_, ?_⟩
    · let hP : ℝ → ℝ := fun s ↦ hRad (4 * s)
      have hhP_cd : ContDiff ℝ 2 hP := hhRad_cd.comp (contDiff_const.mul contDiff_id)
      have hdP : deriv hP (‖x‖ ^ 2) = q₁ := by
        have h1 : HasDerivAt (hRad ∘ fun s : ℝ ↦ 4 * s) (deriv hRad (4 * ‖x‖ ^ 2) * 4) (‖x‖ ^ 2) :=
          (hhRad_cd.differentiable two_ne_zero (4 * ‖x‖ ^ 2)).hasDerivAt.comp
            (h := fun s : ℝ ↦ 4 * s) (‖x‖ ^ 2)
            (by simpa using (hasDerivAt_id' (‖x‖ ^ 2)).const_mul 4)
        change deriv (hRad ∘ fun s : ℝ ↦ 4 * s) (‖x‖ ^ 2) = q₁; rw [h1.deriv, hsq, hhRad_d1]; ring
      dsimp only [gPlus]
      rw [show (fun y : E ↦ hRad (4 * ‖y‖ ^ 2)) = fun y : E ↦ hP (‖y‖ ^ 2) from rfl,
        gradient_comp_norm_sq (hhP_cd.differentiable two_ne_zero) x, hdP]
    · let hM : ℝ → ℝ := fun s ↦ 1 + (q₁ / 2) * hLog ((4 * s - 1) / 3)
      have hhM_cd : ContDiff ℝ 2 hM := contDiff_const.add (contDiff_const.mul
        (hhLog_cd.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)))
      have hdM : deriv hM (‖x‖ ^ 2) = 2 * q₁ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (4 * s - 1) / 3) (4 / 3) (‖x‖ ^ 2) := by
          convert (((hasDerivAt_id' (‖x‖ ^ 2)).const_mul 4).sub_const 1).div_const 3 using 1; ring
        have h1 : HasDerivAt hM (q₁ / 2 * (deriv hLog ((4 * ‖x‖ ^ 2 - 1) / 3) * (4 / 3)))
            (‖x‖ ^ 2) :=
          (((hhLog_cd.differentiable two_ne_zero ((4 * ‖x‖ ^ 2 - 1) / 3)).hasDerivAt.comp
            (‖x‖ ^ 2) hlin).const_mul (q₁ / 2)).const_add 1
        rw [h1.deriv, hu0, hhLog_d0]; ring
      dsimp only [gMinus]
      rw [show (fun y : E ↦ 1 + (q₁ / 2) * hLog ((4 * ‖y‖ ^ 2 - 1) / 3)) =
          fun y : E ↦ hM (‖y‖ ^ 2) from rfl,
        gradient_comp_norm_sq (hhM_cd.differentiable two_ne_zero) x, hdM,
        show 2 * (2 * q₁) = 4 * q₁ by ring]
  let cFun : E → ℝ := fun x ↦ if ‖x‖ ≤ 1 / 2 then gPlus x else gMinus x
  have hcFun_cont : Continuous cFun := by
    rw [← continuousOn_univ, show (univ : Set E) = closedBall (0 : E) (1 / 2) ∪
      {x : E | 1 / 2 ≤ ‖x‖} from by
        ext x; simp only [mem_univ, mem_union, mem_closedBall, dist_zero_right, mem_ofPred_eq,
          true_iff]
        exact (le_or_gt ‖x‖ (1 / 2)).imp_right le_of_lt]
    refine (hgP_cd.continuous.continuousOn.congr fun x hx ↦ ?_).union_of_isClosed
      (hgM_cd.continuous.continuousOn.congr fun x hx ↦ ?_) isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    · dsimp only [cFun]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_closedBall_zero_iff.mp hx) h
    · rcases eq_or_lt_of_le (show 1 / 2 ≤ ‖x‖ from hx) with h | h
      · obtain ⟨h1, h2, _, _⟩ := hiface_vals x (mem_sphere_zero_iff_norm.mpr h.symm)
        dsimp only [cFun]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd h.symm.le hc, h1, h2]
      · dsimp only [cFun]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h)
  obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hgP_cd.continuous_gradient two_ne_zero).continuousOn
  obtain ⟨MM, hMM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hgM_cd.continuous_gradient two_ne_zero).continuousOn
  let M : ℝ := max (max MP MM) 0; let Knn : ℝ≥0 := ⟨M, le_max_right _ _⟩
  have hP_lip : LipschitzOnWith Knn gPlus (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hgP_cd.differentiable two_ne_zero x) fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_gradient_eq_norm_fderiv]
      exact (hMP x hx).trans ((le_max_left MP MM).trans (le_max_left _ 0))
  have hM_lip : LipschitzOnWith Knn gMinus (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hgM_cd.differentiable two_ne_zero x) fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_gradient_eq_norm_fderiv]
      exact (hMM x hx).trans ((le_max_right MP MM).trans (le_max_left _ 0))
  have hcFun_lip_cb : LipschitzOnWith Knn cFun (closedBall (0 : E) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have haux : ∀ a b : E, a ∈ closedBall (0 : E) 1 → b ∈ closedBall (0 : E) 1 →
        ‖a‖ ≤ 1 / 2 → 1 / 2 < ‖b‖ → dist (cFun a) (cFun b) ≤ Knn * dist a b := by
      intro a b ha hb ha_le hb_gt
      have hseg_cont : ContinuousOn (fun t : ℝ ↦ ‖(1 - t) • a + t • b‖) (Icc 0 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).norm.continuousOn
      obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hseg_cont
        ⟨by simpa using ha_le, by simpa using hb_gt.le⟩
      let z := (1 - t) • a + t • b
      have hz_cb : z ∈ closedBall (0 : E) 1 := (convex_closedBall (0 : E) 1) ha hb
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      obtain ⟨hzP, hzM, _, _⟩ := hiface_vals z (mem_sphere_zero_iff_norm.mpr (by simpa using htz))
      have hxz : dist a z = t * dist a b := by
        rw [dist_eq_norm, dist_eq_norm, show a - z = t • (a - b) from by dsimp only [z]; module,
          norm_smul, Real.norm_of_nonneg ht.1]
      have hzy : dist z b = (1 - t) * dist a b := by
        rw [dist_eq_norm, dist_eq_norm,
          show z - b = (1 - t) • (a - b) from by dsimp only [z]; module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      dsimp only [cFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_le h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb_gt)]
      calc dist (gPlus a) (gMinus b) ≤ dist (gPlus a) (gPlus z) + dist (gMinus z) (gMinus b) := by
            rw [hzP, hzM]; exact dist_triangle (gPlus a) 1 (gMinus b)
        _ ≤ Knn * dist a z + Knn * dist z b :=
            add_le_add (hP_lip.dist_le_mul a ha z hz_cb) (hM_lip.dist_le_mul z hz_cb b hb)
        _ = Knn * dist a b := by rw [hxz, hzy]; ring
    by_cases hx_le : ‖x‖ ≤ 1 / 2 <;> by_cases hy_le : ‖y‖ ≤ 1 / 2
    · dsimp only [cFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_le h,
        ite_eq_left_iff.mpr fun h ↦ absurd hy_le h]; exact hP_lip.dist_le_mul x hx y hy
    · exact haux x y hx hy hx_le (lt_of_not_ge hy_le)
    · rw [dist_comm, dist_comm x y]; exact haux y x hy hx hy_le (lt_of_not_ge hx_le)
    · dsimp only [cFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_le,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy_le]; exact hM_lip.dist_le_mul x hx y hy
  have hcFun_locLip : LocallyLipschitzOn Ω cFun := fun _ hx ↦ ⟨Knn, (Ω : Set E),
    mem_nhdsWithin_of_mem_nhds (Ω.isOpen.mem_nhds hx), hcFun_lip_cb.mono ball_subset_closedBall⟩
  let G : E → E := fun x ↦ if ‖x‖ < 1 / 2 then ∇ gPlus x else ∇ gMinus x
  obtain ⟨c, hc_val, hc_grad⟩ := w1p_of_locallyLipschitz_bounded hΩ hcFun_cont hcFun_locLip (G := G)
    (Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      (hgP_cd.continuous_gradient two_ne_zero).measurable
      (hgM_cd.continuous_gradient two_ne_zero).measurable) ⟨max MP MM, fun x hx ↦ by
      have hxcb : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
      by_cases hlt : ‖x‖ < 1 / 2
      · rw [show G x = ∇ gPlus x from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact (hMP x hxcb).trans (le_max_left MP MM)
      · rw [show G x = ∇ gMinus x from ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        exact (hMM x hxcb).trans (le_max_right MP MM)⟩ (by
      filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : E) (1 / 2))] with
        x hns _
      rcases lt_or_gt_of_ne (fun (h : ‖x‖ = 1 / 2) ↦ hns (mem_sphere_zero_iff_norm.mpr h)) with
        hlt | hgt
      · rw [show G x = ∇ gPlus x from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact ((hgP_cd.differentiable two_ne_zero x).hasFDerivAt.congr_fderiv (by
          ext v; simp [innerSL_apply_apply, inner_gradient_left])).congr_of_eventuallyEq
          (eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
            fun y (hy : y ∈ ball (0 : E) (1 / 2)) ↦ by
              dsimp only [cFun]
              exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp hy).le h)
      · rw [show G x = ∇ gMinus x from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
        exact ((hgM_cd.differentiable two_ne_zero x).hasFDerivAt.congr_fderiv (by
          ext v; simp [innerSL_apply_apply, inner_gradient_left])).congr_of_eventuallyEq
          (eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds fun h ↦
            hgt.not_ge (mem_closedBall_zero_iff.mp h)) fun y hy ↦ by
              dsimp only [cFun]
              exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy (mem_closedBall_zero_iff.mpr h))))
  obtain ⟨c₀, hc₀_val, _⟩ := w1p_of_locallyLipschitz_bounded hΩ hgM_cd.continuous
    (fun _ hx ↦ ⟨Knn, (Ω : Set E), mem_nhdsWithin_of_mem_nhds (Ω.isOpen.mem_nhds hx),
      hM_lip.mono ball_subset_closedBall⟩) (hgM_cd.continuous_gradient two_ne_zero).measurable
    ⟨MM, fun x hx ↦ hMM x (ball_subset_closedBall hx)⟩ (Eventually.of_forall fun x _ ↦
      (hgM_cd.differentiable two_ne_zero x).hasFDerivAt.congr_fderiv
        (by ext v; simp [innerSL_apply_apply, inner_gradient_left]))
  have hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value c x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hc_val] with x hx hval
    rw [hval]; by_cases hle : ‖x‖ ≤ 1 / 2
    · dsimp only [cFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; dsimp only [gPlus]
      rw [hhRad_eq _ ⟨by positivity, by nlinarith [norm_nonneg x]⟩]
      exact (radialSteadySol_pos hR hc₀1).le
    · dsimp only [cFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact (hgM_pos x ⟨hx, fun h ↦ hle (mem_closedBall_zero_iff.mp h)⟩).le
  have htr_eq : partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD c =
      partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD c₀ := by
    let σ := PDE.euclideanSurfaceMeasure (Ω : Set E)
    have hbc : cFun =ᵐ[σ.restrict ΓD] gMinus := by
      rw [EventuallyEq, ae_restrict_iff' isClosed_sphere.measurableSet]
      exact Eventually.of_forall fun x hx ↦ by
        have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
        dsimp only [cFun]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
    exact Lp.ext (((partialBoundaryTraceL_ae_eq (by decide) hΩ ΓD c).trans
      ((frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) hΩ hcFun_cont.continuousOn
        hc_val).filter_mono (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD))))).trans
      (hbc.trans ((partialBoundaryTraceL_ae_eq (by decide) hΩ ΓD c₀).trans
        ((frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) hΩ
          hgM_cd.continuous.continuousOn hc₀_val).filter_mono
          (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD))))).symm))
  have hsubP : (ΩPlus : Set E) ⊆ (Ω : Set E) := ball_subset_ball (by norm_num)
  have hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set E)] gPlus := by
    filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet, ae_restrict_of_ae_restrict_of_subset
      hsubP hc_val] with x hx hv
    rw [hv]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp hx).le h
  have hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set E)] ∇ gPlus := by
    filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet, ae_restrict_of_ae_restrict_of_subset
      hsubP hc_grad] with x hx hg
    rw [hg]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp hx) h
  have hvalM : W1p.value c =ᵐ[volume.restrict (ΩMinus : Set E)] gMinus := by
    filter_upwards [ae_restrict_mem ΩMinus.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset
      sdiff_subset hc_val] with x hx hv
    rw [hv]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx.2 (mem_closedBall_zero_iff.mpr h))
  have hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set E)] ∇ gMinus := by
    filter_upwards [ae_restrict_mem ΩMinus.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset
      sdiff_subset hc_grad] with x hx hg
    rw [hg]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx.2 (mem_closedBall_zero_iff.mpr h.le))
  have hiface_rb : ∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E),
      interfaceFluxJump (1 / 2) gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) x) x = 0 :=
    fun x hx ↦ by
      have hx_sph : x ∈ sphere (0 : E) (1 / 2) := by
        have h := reducedBoundary_subset_frontier hx
        change x ∈ frontier (ball (0 : E) (1 / 2)) at h
        rwa [frontier_ball (0 : E) (one_div_ne_zero (by norm_num))] at h
      obtain ⟨_, _, hgP_x, hgM_x⟩ := hiface_vals x hx_sph
      rw [interfaceFluxJump_def, hgP_x, hgM_x, real_inner_smul_left, real_inner_smul_left]; ring
  have hfr_empty : frontier (Ω : Set E) \ ΓD = ∅ := by
    simp [Ω, frontier_ball (0 : E) one_ne_zero, ΓD]
  have hcl : IsClassicalInterfaceSolution (by decide : 0 < 2) ΩPlus ΩMinus hΩ (1 / 2) ΓD c₀ c
      gPlus gMinus := (isClassicalInterfaceSolution_iff (by decide) ΩPlus ΩMinus hΩ (1 / 2) ΓD
        c₀ c gPlus gMinus).mpr ⟨(mem_admissibleConc_iff (by decide) hΩ ΓD c₀ c).mpr
        ⟨hc_nonneg, htr_eq⟩, hgP_cd, hgM_cd, hvalP, hgradP, hvalM, hgradM, hgP_pde, hgM_pde,
        hiface_rb, fun x hx ↦ False.elim (by simpa [hfr_empty] using hx.2),
        fun x hx ↦ False.elim (by simpa [hfr_empty] using hx.2)⟩
  have hperM : perimeter volume (⊤ : Opens E) ↑ΩMinus < ⊤ := by
    have hper_cb : perimeter volume (⊤ : Opens E) (closedBall (0 : E) (1 / 2))ᶜ < ⊤ := by
      rw [perimeter_compl]
      exact (convex_closedBall (0 : E) (1 / 2)).perimeter_lt_top isBounded_closedBall
    rw [show (ΩMinus : Set E) = (Ω : Set E) \ closedBall (0 : E) (1 / 2) from rfl, Set.sdiff_eq]
    exact (perimeter_inter_le Ω.isOpen.measurableSet.nullMeasurableSet
      isClosed_closedBall.isOpen_compl.measurableSet.nullMeasurableSet).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(convex_ball (0 : E) 1).perimeter_lt_top isBounded_ball, hper_cb⟩)
  have hnull : volume ((Ω : Set E) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume (0 : E) (1 / 2))
    rw [mem_sphere_zero_iff_norm]; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx.2 (.inl (mem_ball_zero_iff.mpr hlt))
    · exact hx.2 (.inr ⟨hx.1, fun h ↦ hgt.not_ge (mem_closedBall_zero_iff.mp h)⟩)
  have hweak := isSteadyWeakSolution_of_isClassicalInterfaceSolution (by decide : 0 < 2) hΩ
    (show ΩPlus ≤ Ω from ball_subset_ball (by norm_num)) (show ΩMinus ≤ Ω from sdiff_subset)
    (disjoint_left.mpr fun x hxP hxM ↦ hxM.2 (ball_subset_closedBall hxP)) hnull
    ((convex_ball (0 : E) (1 / 2)).perimeter_lt_top isBounded_ball) hperM (by norm_num)
    isClosed_sphere.measurableSet hcl
  exact ⟨hΩ, c₀, c, gPlus, gMinus, trace_pos_measure_of_ae_const hΩ isClosed_sphere.measurableSet
      (by rw [← frontier_ball (0 : E) one_ne_zero]
          exact PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ
            (Metric.nonempty_ball.mpr zero_lt_one))
      c₀ hgM_cd.continuous hc₀_val (v := 1 + (q₁ / 2) * Real.log 4)
      (by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity) (fun x hx ↦ by
        have hu1 : (4 * ‖x‖ ^ 2 - 1) / 3 = 1 := by
          rw [mem_sphere_zero_iff_norm.mp hx]; norm_num
        dsimp only [gMinus]; rw [hu1, hhLog_eq 1 ⟨zero_le_one, le_rfl⟩]; norm_num),
    hcl, hweak, isSteadyMinimizer_of_isSteadyWeakSolution (by decide : 0 < 2) hΩ (by norm_num)
      ΩPlus.isOpen.measurableSet hweak, hgP_pos, hgM_pos, fun x hx ↦ by
      have hx_sph : x ∈ sphere (0 : E) (1 / 2) := by
        have h := reducedBoundary_subset_frontier hx
        change x ∈ frontier (ball (0 : E) (1 / 2)) at h
        rwa [frontier_ball (0 : E) (one_div_ne_zero (by norm_num))] at h
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp hx_sph; rw [h0, norm_zero] at this; norm_num at this
      obtain ⟨_, _, hgP_x, hgM_x⟩ := hiface_vals x hx_sph
      rw [hgP_x, hgM_x]; exact ⟨smul_ne_zero (by positivity) hx_ne,
        smul_ne_zero (by positivity) hx_ne⟩⟩

end Positive2DWitness

end Papers.arxiv_2608_22640
