module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Nanda Kanan Pal, Dipan
   Saha, Santanu Raut, "Exact solution of the (2+1)-dimensional damping forcing coupled Burgers
   equation by using Darboux transformation", arXiv:2601.13634 (v1),
   https://arxiv.org/abs/2601.13634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_13634.SliceCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lax Pair and Zero-Curvature Integrability of the (2+1)-Dimensional DFCB System

This module formalizes the third-order scalar Lax pair `(L, M)` for the `(2+1)`-dimensional
damping forcing coupled Burgers (DFCB) system, linear Lax pair solution predicates, the
operator zero-curvature expression `(L_t - M_y + L M - M L) ψ`, and the exact two-way
zero-curvature integrability equivalence in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2601_13634.laxL`, `Papers.arxiv_2601_13634.laxM`,
  `Papers.arxiv_2601_13634.laxYResidual`, `Papers.arxiv_2601_13634.laxTResidual`,
  `Papers.arxiv_2601_13634.IsLaxPairSolutionAt`, `Papers.arxiv_2601_13634.IsLaxPairSolution`,
  `Papers.arxiv_2601_13634.zeroCurvatureOp`: the scalar Lax operators, linear Lax pair solution
  predicates, and operator zero-curvature expression `(L_t - M_y + L M - M L) ψ`.
- `Papers.arxiv_2601_13634.zeroCurvatureOp_eq_laxResidual_comm`,
  `Papers.arxiv_2601_13634.zeroCurvatureOp_eq_dfcbResiduals`,
  `Papers.arxiv_2601_13634.zeroCurvatureOp_eq_zero_iff_isDfcbSolutionAt`,
  `Papers.arxiv_2601_13634.zeroCurvatureOp_eq_zero_iff_isDfcbSolution`,
  `Papers.arxiv_2601_13634.dfcbResiduals_compat_of_isLaxPairSolutionAt`: the Lax-residual
  commutator identity, exact decomposition of the zero-curvature operator in terms of the DFCB
  residuals, two-way integrability equivalence, and local Lax compatibility.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 2 (`\label{laxpair}`, lines
  90–101): `laxL`, `laxM`, `laxYResidual`, `laxTResidual`, `IsLaxPairSolutionAt`,
  `IsLaxPairSolution`, `zeroCurvatureOp`, `zeroCurvatureOp_eq_laxResidual_comm`,
  `zeroCurvatureOp_eq_dfcbResiduals`, `zeroCurvatureOp_eq_zero_iff_isDfcbSolutionAt`,
  `zeroCurvatureOp_eq_zero_iff_isDfcbSolution`, `dfcbResiduals_compat_of_isLaxPairSolutionAt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology

section LaxPair

/-- Spatial Lax operator `L ψ = ψ_{xxx} + ((u - H(t)) / Λ(t)) ψ_x + ((v - H(t)) / Λ(t)) ψ`. -/
noncomputable def laxL (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialX (partialX (partialX ψ)) x y t +
    (u x y t - H t) / Λ t * partialX ψ x y t + (v x y t - H t) / Λ t * ψ x y t

theorem laxL_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    laxL H Λ u v ψ = fun x y t ↦
      partialX (partialX (partialX ψ)) x y t +
        (u x y t - H t) / Λ t * partialX ψ x y t + (v x y t - H t) / Λ t * ψ x y t := rfl

@[simp, grind =]
theorem laxL_apply (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxL H Λ u v ψ x y t =
      partialX (partialX (partialX ψ)) x y t +
        (u x y t - H t) / Λ t * partialX ψ x y t + (v x y t - H t) / Λ t * ψ x y t := rfl

/-- Temporal Lax operator
`M ψ = ψ_{xxx} + (3/2) ψ_{xx} + ((u - H(t)) / Λ(t)) ψ_x + ψ_y + ((u + v - 2 H(t)) / Λ(t)) ψ`. -/
noncomputable def laxM (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialX (partialX (partialX ψ)) x y t + (3 / 2 : ℝ) * partialX (partialX ψ) x y t +
    (u x y t - H t) / Λ t * partialX ψ x y t + partialY ψ x y t +
    (u x y t + v x y t - 2 * H t) / Λ t * ψ x y t

theorem laxM_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    laxM H Λ u v ψ = fun x y t ↦
      partialX (partialX (partialX ψ)) x y t + (3 / 2 : ℝ) * partialX (partialX ψ) x y t +
        (u x y t - H t) / Λ t * partialX ψ x y t + partialY ψ x y t +
        (u x y t + v x y t - 2 * H t) / Λ t * ψ x y t := rfl

@[simp, grind =]
theorem laxM_apply (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxM H Λ u v ψ x y t =
      partialX (partialX (partialX ψ)) x y t + (3 / 2 : ℝ) * partialX (partialX ψ) x y t +
        (u x y t - H t) / Λ t * partialX ψ x y t + partialY ψ x y t +
        (u x y t + v x y t - 2 * H t) / Λ t * ψ x y t := rfl

/-- Residual `ψ_y - L ψ` of the first Lax equation `L ψ = ψ_y`. -/
noncomputable def laxYResidual (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialY ψ x y t - laxL H Λ u v ψ x y t

theorem laxYResidual_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    laxYResidual H Λ u v ψ = fun x y t ↦ partialY ψ x y t - laxL H Λ u v ψ x y t := rfl

@[simp, grind =]
theorem laxYResidual_apply (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxYResidual H Λ u v ψ x y t = partialY ψ x y t - laxL H Λ u v ψ x y t := rfl

/-- Residual `ψ_t - M ψ` of the second Lax equation `ψ_t = M ψ`. -/
noncomputable def laxTResidual (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT ψ x y t - laxM H Λ u v ψ x y t

theorem laxTResidual_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    laxTResidual H Λ u v ψ = fun x y t ↦ partialT ψ x y t - laxM H Λ u v ψ x y t := rfl

@[simp, grind =]
theorem laxTResidual_apply (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxTResidual H Λ u v ψ x y t = partialT ψ x y t - laxM H Λ u v ψ x y t := rfl

/-- Neighborhood germ congruence for `laxL` in `ψ` (and potentials `u, v`). -/
theorem laxL_congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂)
    (hψ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₂) :
    laxL H Λ u₁ v₁ ψ₁ x y t = laxL H Λ u₂ v₂ ψ₂ x y t := by
  have hu0 : u₁ x y t = u₂ x y t := hu.self_of_nhds
  have hv0 : v₁ x y t = v₂ x y t := hv.self_of_nhds
  have hψ0 : ψ₁ x y t = ψ₂ x y t := hψ.self_of_nhds
  have hψ3 := partialX_iterate_congr_nhds 3 hψ
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hψ3
  rw [laxL_apply, laxL_apply, hψ3, hu0, hv0, partialX_congr_nhds hψ, hψ0]

/-- Neighborhood germ congruence for `laxM` in `ψ` (and potentials `u, v`). -/
theorem laxM_congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂)
    (hψ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₂) :
    laxM H Λ u₁ v₁ ψ₁ x y t = laxM H Λ u₂ v₂ ψ₂ x y t := by
  have hu0 : u₁ x y t = u₂ x y t := hu.self_of_nhds
  have hv0 : v₁ x y t = v₂ x y t := hv.self_of_nhds
  have hψ0 : ψ₁ x y t = ψ₂ x y t := hψ.self_of_nhds
  have hψ3 := partialX_iterate_congr_nhds 3 hψ
  have hψ2 := partialX_iterate_congr_nhds 2 hψ
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hψ3 hψ2
  rw [laxM_apply, laxM_apply, hψ3, hψ2, hu0, hv0, partialX_congr_nhds hψ,
    partialY_congr_nhds hψ, hψ0]

/-- Neighborhood germ congruence for `laxYResidual`. -/
theorem laxYResidual_congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂)
    (hψ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₂) :
    laxYResidual H Λ u₁ v₁ ψ₁ x y t = laxYResidual H Λ u₂ v₂ ψ₂ x y t := by
  rw [laxYResidual_apply, laxYResidual_apply, partialY_congr_nhds hψ, laxL_congr_nhds hu hv hψ]

/-- Neighborhood germ congruence for `laxTResidual`. -/
theorem laxTResidual_congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂)
    (hψ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₂) :
    laxTResidual H Λ u₁ v₁ ψ₁ x y t = laxTResidual H Λ u₂ v₂ ψ₂ x y t := by
  rw [laxTResidual_apply, laxTResidual_apply, partialT_congr_nhds hψ, laxM_congr_nhds hu hv hψ]

private lemma deriv_three_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    deriv (fun x' ↦ f x' + g x') x = deriv f x + deriv g x ∧
      deriv (deriv (fun x' ↦ f x' + g x')) x = deriv (deriv f) x + deriv (deriv g) x ∧
      deriv (deriv (deriv (fun x' ↦ f x' + g x'))) x =
        deriv (deriv (deriv f)) x + deriv (deriv (deriv g)) x := by
  have h1 : deriv (fun x' ↦ f x' + g x') =ᶠ[𝓝 x] fun x' ↦ deriv f x' + deriv g x' := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with x' hfx hgx
    exact deriv_fun_add (hfx.differentiableAt (by simp)) (hgx.differentiableAt (by simp))
  have hf1 : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hg1 : ContDiffAt ℝ 2 (deriv g) x := hg.derivWithin (by norm_num)
  have h2 : deriv (deriv (fun x' ↦ f x' + g x')) =ᶠ[𝓝 x]
      fun x' ↦ deriv (deriv f) x' + deriv (deriv g) x' := by
    refine h1.deriv.trans ?_
    filter_upwards [hf1.eventually (by simp), hg1.eventually (by simp)] with x' hfx hgx
    exact deriv_fun_add (hfx.differentiableAt (by simp)) (hgx.differentiableAt (by simp))
  have hf2 : ContDiffAt ℝ 1 (deriv (deriv f)) x := hf1.derivWithin (by norm_num)
  have hg2 : ContDiffAt ℝ 1 (deriv (deriv g)) x := hg1.derivWithin (by norm_num)
  refine ⟨h1.self_of_nhds, h2.self_of_nhds, ?_⟩
  rw [h2.deriv_eq]
  exact deriv_fun_add (hf2.differentiableAt one_ne_zero) (hg2.differentiableAt one_ne_zero)

/-- `laxL` maps the zero function to zero. -/
theorem laxL_zero (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxL H Λ u v (fun _ _ _ ↦ 0) x y t = 0 := by simp [laxL_apply]

/-- Scalar-multiplication linearity of `laxL` in `ψ`. -/
theorem laxL_const_mul (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (c x y t : ℝ) :
    laxL H Λ u v (fun x' y' t' ↦ c * ψ x' y' t') x y t = c * laxL H Λ u v ψ x y t := by
  have h3 := partialX_iterate_time_mul 3 (fun _ ↦ c) ψ x y t
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h3
  rw [laxL_apply, laxL_apply, h3, partialX_time_mul (fun _ ↦ c)]; ring

/-- Additive linearity of `laxL` in `ψ` under `C³` `x`-slice regularity. -/
theorem laxL_add {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : ContDiffAt ℝ 3 (fun x' ↦ ψ₁ x' y t) x)
    (hψ₂ : ContDiffAt ℝ 3 (fun x' ↦ ψ₂ x' y t) x) :
    laxL H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' + ψ₂ x' y' t') x y t =
      laxL H Λ u v ψ₁ x y t + laxL H Λ u v ψ₂ x y t := by
  obtain ⟨hd1, _, hd3⟩ := deriv_three_add hψ₁ hψ₂
  simp only [laxL_apply, partialX_apply]
  change deriv (deriv (deriv fun x' ↦ ψ₁ x' y t + ψ₂ x' y t)) x +
      (u x y t - H t) / Λ t * deriv (fun x' ↦ ψ₁ x' y t + ψ₂ x' y t) x +
      (v x y t - H t) / Λ t * (ψ₁ x y t + ψ₂ x y t) =
    (deriv (deriv (deriv fun x' ↦ ψ₁ x' y t)) x +
      (u x y t - H t) / Λ t * deriv (fun x' ↦ ψ₁ x' y t) x +
      (v x y t - H t) / Λ t * ψ₁ x y t) +
    (deriv (deriv (deriv fun x' ↦ ψ₂ x' y t)) x +
      (u x y t - H t) / Λ t * deriv (fun x' ↦ ψ₂ x' y t) x +
      (v x y t - H t) / Λ t * ψ₂ x y t)
  rw [hd1, hd3]; ring

/-- Subtractive linearity of `laxL` in `ψ` under `C³` `x`-slice regularity. -/
theorem laxL_sub {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : ContDiffAt ℝ 3 (fun x' ↦ ψ₁ x' y t) x)
    (hψ₂ : ContDiffAt ℝ 3 (fun x' ↦ ψ₂ x' y t) x) :
    laxL H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' - ψ₂ x' y' t') x y t =
      laxL H Λ u v ψ₁ x y t - laxL H Λ u v ψ₂ x y t := by
  have hsub : (fun x' y' t' ↦ ψ₁ x' y' t' - ψ₂ x' y' t') =
      (fun x' y' t' ↦ ψ₁ x' y' t' + (-1 : ℝ) * ψ₂ x' y' t') := by ext; ring
  rw [hsub, laxL_add hψ₁ ((contDiffAt_const (c := (-1 : ℝ))).mul hψ₂), laxL_const_mul]; ring

/-- `laxM` maps the zero function to zero. -/
theorem laxM_zero (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxM H Λ u v (fun _ _ _ ↦ 0) x y t = 0 := by simp [laxM_apply]

/-- Scalar-multiplication linearity of `laxM` in `ψ`. -/
theorem laxM_const_mul (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (c x y t : ℝ) :
    laxM H Λ u v (fun x' y' t' ↦ c * ψ x' y' t') x y t = c * laxM H Λ u v ψ x y t := by
  have h3 := partialX_iterate_time_mul 3 (fun _ ↦ c) ψ x y t
  have h2 := partialX_iterate_time_mul 2 (fun _ ↦ c) ψ x y t
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h3 h2
  rw [laxM_apply, laxM_apply, h3, h2, partialX_time_mul (fun _ ↦ c),
    partialY_time_mul (fun _ ↦ c)]; ring

/-- Additive linearity of `laxM` in `ψ` under coordinate slice regularity. -/
theorem laxM_add {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁x : ContDiffAt ℝ 3 (fun x' ↦ ψ₁ x' y t) x)
    (hψ₂x : ContDiffAt ℝ 3 (fun x' ↦ ψ₂ x' y t) x)
    (hψ₁y : DifferentiableAt ℝ (fun y' ↦ ψ₁ x y' t) y)
    (hψ₂y : DifferentiableAt ℝ (fun y' ↦ ψ₂ x y' t) y) :
    laxM H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' + ψ₂ x' y' t') x y t =
      laxM H Λ u v ψ₁ x y t + laxM H Λ u v ψ₂ x y t := by
  obtain ⟨hd1, hd2, hd3⟩ := deriv_three_add hψ₁x hψ₂x
  have hdy := deriv_fun_add hψ₁y hψ₂y
  simp only [laxM_apply, partialX_apply, partialY_apply]
  change deriv (deriv (deriv fun x' ↦ ψ₁ x' y t + ψ₂ x' y t)) x +
      3 / 2 * deriv (deriv fun x' ↦ ψ₁ x' y t + ψ₂ x' y t) x +
      (u x y t - H t) / Λ t * deriv (fun x' ↦ ψ₁ x' y t + ψ₂ x' y t) x +
      deriv (fun y' ↦ ψ₁ x y' t + ψ₂ x y' t) y +
      (u x y t + v x y t - 2 * H t) / Λ t * (ψ₁ x y t + ψ₂ x y t) =
    (deriv (deriv (deriv fun x' ↦ ψ₁ x' y t)) x +
      3 / 2 * deriv (deriv fun x' ↦ ψ₁ x' y t) x +
      (u x y t - H t) / Λ t * deriv (fun x' ↦ ψ₁ x' y t) x +
      deriv (fun y' ↦ ψ₁ x y' t) y +
      (u x y t + v x y t - 2 * H t) / Λ t * ψ₁ x y t) +
    (deriv (deriv (deriv fun x' ↦ ψ₂ x' y t)) x +
      3 / 2 * deriv (deriv fun x' ↦ ψ₂ x' y t) x +
      (u x y t - H t) / Λ t * deriv (fun x' ↦ ψ₂ x' y t) x +
      deriv (fun y' ↦ ψ₂ x y' t) y +
      (u x y t + v x y t - 2 * H t) / Λ t * ψ₂ x y t)
  rw [hd1, hd2, hd3, hdy]; ring

/-- Subtractive linearity of `laxM` in `ψ` under coordinate slice regularity. -/
theorem laxM_sub {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁x : ContDiffAt ℝ 3 (fun x' ↦ ψ₁ x' y t) x)
    (hψ₂x : ContDiffAt ℝ 3 (fun x' ↦ ψ₂ x' y t) x)
    (hψ₁y : DifferentiableAt ℝ (fun y' ↦ ψ₁ x y' t) y)
    (hψ₂y : DifferentiableAt ℝ (fun y' ↦ ψ₂ x y' t) y) :
    laxM H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' - ψ₂ x' y' t') x y t =
      laxM H Λ u v ψ₁ x y t - laxM H Λ u v ψ₂ x y t := by
  have hsub : (fun x' y' t' ↦ ψ₁ x' y' t' - ψ₂ x' y' t') =
      (fun x' y' t' ↦ ψ₁ x' y' t' + (-1 : ℝ) * ψ₂ x' y' t') := by ext; ring
  rw [hsub, laxM_add hψ₁x ((contDiffAt_const (c := (-1 : ℝ))).mul hψ₂x) hψ₁y (hψ₂y.const_mul _),
    laxM_const_mul]; ring

/-- `laxYResidual` maps the zero function to zero. -/
theorem laxYResidual_zero (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxYResidual H Λ u v (fun _ _ _ ↦ 0) x y t = 0 := by simp [laxYResidual_apply]

/-- Scalar-multiplication linearity of `laxYResidual` in `ψ`. -/
theorem laxYResidual_const_mul (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (c x y t : ℝ) :
    laxYResidual H Λ u v (fun x' y' t' ↦ c * ψ x' y' t') x y t =
      c * laxYResidual H Λ u v ψ x y t := by
  rw [laxYResidual_apply, laxYResidual_apply, partialY_time_mul (fun _ ↦ c), laxL_const_mul]; ring

/-- Additive linearity of `laxYResidual` in `ψ`. -/
theorem laxYResidual_add {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁x : ContDiffAt ℝ 3 (fun x' ↦ ψ₁ x' y t) x)
    (hψ₂x : ContDiffAt ℝ 3 (fun x' ↦ ψ₂ x' y t) x)
    (hψ₁y : DifferentiableAt ℝ (fun y' ↦ ψ₁ x y' t) y)
    (hψ₂y : DifferentiableAt ℝ (fun y' ↦ ψ₂ x y' t) y) :
    laxYResidual H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' + ψ₂ x' y' t') x y t =
      laxYResidual H Λ u v ψ₁ x y t + laxYResidual H Λ u v ψ₂ x y t := by
  rw [laxYResidual_apply, laxYResidual_apply, laxYResidual_apply,
    laxL_add hψ₁x hψ₂x, partialY_apply, partialY_apply, partialY_apply, deriv_fun_add hψ₁y hψ₂y]
  ring

/-- `laxTResidual` maps the zero function to zero. -/
theorem laxTResidual_zero (H Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laxTResidual H Λ u v (fun _ _ _ ↦ 0) x y t = 0 := by simp [laxTResidual_apply]

/-- Scalar-multiplication linearity of `laxTResidual` in `ψ`. -/
theorem laxTResidual_const_mul (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (c x y t : ℝ) :
    laxTResidual H Λ u v (fun x' y' t' ↦ c * ψ x' y' t') x y t =
      c * laxTResidual H Λ u v ψ x y t := by
  rw [laxTResidual_apply, laxTResidual_apply, laxM_const_mul, partialT_apply,
    deriv_const_mul_field, ← partialT_apply]; ring

/-- Additive linearity of `laxTResidual` in `ψ`. -/
theorem laxTResidual_add {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁x : ContDiffAt ℝ 3 (fun x' ↦ ψ₁ x' y t) x)
    (hψ₂x : ContDiffAt ℝ 3 (fun x' ↦ ψ₂ x' y t) x)
    (hψ₁y : DifferentiableAt ℝ (fun y' ↦ ψ₁ x y' t) y)
    (hψ₂y : DifferentiableAt ℝ (fun y' ↦ ψ₂ x y' t) y)
    (hψ₁t : DifferentiableAt ℝ (fun t' ↦ ψ₁ x y t') t)
    (hψ₂t : DifferentiableAt ℝ (fun t' ↦ ψ₂ x y t') t) :
    laxTResidual H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' + ψ₂ x' y' t') x y t =
      laxTResidual H Λ u v ψ₁ x y t + laxTResidual H Λ u v ψ₂ x y t := by
  rw [laxTResidual_apply, laxTResidual_apply, laxTResidual_apply,
    laxM_add hψ₁x hψ₂x hψ₁y hψ₂y, partialT_apply, partialT_apply, partialT_apply,
    deriv_fun_add hψ₁t hψ₂t]; ring

/-- Pointwise solution predicate for the scalar Lax pair `L ψ = ψ_y`, `ψ_t = M ψ` at `(x, y, t)`. -/
def IsLaxPairSolutionAt (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  Λ t ≠ 0 ∧ ContDiffAt ℝ 3 (fun x' ↦ ψ x' y t) x ∧
    DifferentiableAt ℝ (fun y' ↦ ψ x y' t) y ∧ DifferentiableAt ℝ (fun t' ↦ ψ x y t') t ∧
    laxL H Λ u v ψ x y t = partialY ψ x y t ∧ partialT ψ x y t = laxM H Λ u v ψ x y t

theorem isLaxPairSolutionAt_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsLaxPairSolutionAt H Λ u v ψ x y t =
      (Λ t ≠ 0 ∧ ContDiffAt ℝ 3 (fun x' ↦ ψ x' y t) x ∧
        DifferentiableAt ℝ (fun y' ↦ ψ x y' t) y ∧ DifferentiableAt ℝ (fun t' ↦ ψ x y t') t ∧
        laxL H Λ u v ψ x y t = partialY ψ x y t ∧ partialT ψ x y t = laxM H Λ u v ψ x y t) := rfl

@[grind =]
theorem isLaxPairSolutionAt_iff (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsLaxPairSolutionAt H Λ u v ψ x y t ↔
      Λ t ≠ 0 ∧ ContDiffAt ℝ 3 (fun x' ↦ ψ x' y t) x ∧
        DifferentiableAt ℝ (fun y' ↦ ψ x y' t) y ∧ DifferentiableAt ℝ (fun t' ↦ ψ x y t') t ∧
        laxL H Λ u v ψ x y t = partialY ψ x y t ∧
        partialT ψ x y t = laxM H Λ u v ψ x y t := Iff.rfl

/-- Characterization of `IsLaxPairSolutionAt` via vanishing of `laxYResidual` and `laxTResidual`. -/
theorem isLaxPairSolutionAt_iff_residuals_eq_zero (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    IsLaxPairSolutionAt H Λ u v ψ x y t ↔
      Λ t ≠ 0 ∧ ContDiffAt ℝ 3 (fun x' ↦ ψ x' y t) x ∧
        DifferentiableAt ℝ (fun y' ↦ ψ x y' t) y ∧ DifferentiableAt ℝ (fun t' ↦ ψ x y t') t ∧
        laxYResidual H Λ u v ψ x y t = 0 ∧ laxTResidual H Λ u v ψ x y t = 0 := by
  simp only [isLaxPairSolutionAt_iff, laxYResidual_apply, laxTResidual_apply, sub_eq_zero]; tauto

/-- Neighborhood germ congruence for `IsLaxPairSolutionAt`. -/
theorem IsLaxPairSolutionAt.congr_nhds {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (h : IsLaxPairSolutionAt H Λ u₁ v₁ ψ₁ x y t)
    (hu : uncurry3 u₁ =ᶠ[𝓝 (x, y, t)] uncurry3 u₂)
    (hv : uncurry3 v₁ =ᶠ[𝓝 (x, y, t)] uncurry3 v₂)
    (hψ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₂) :
    IsLaxPairSolutionAt H Λ u₂ v₂ ψ₂ x y t := by
  rcases h with ⟨hΛ0, hψx, hψy, hψt, heqY, heqT⟩
  refine ⟨hΛ0, hψx.congr_of_eventuallyEq (eventuallyEq_sliceX hψ.symm),
    hψy.congr_of_eventuallyEq (eventuallyEq_sliceY hψ.symm),
    hψt.congr_of_eventuallyEq (eventuallyEq_sliceT hψ.symm), ?_, ?_⟩
  · rwa [← laxL_congr_nhds hu hv hψ, ← partialY_congr_nhds hψ]
  · rwa [← partialT_congr_nhds hψ, ← laxM_congr_nhds hu hv hψ]

/-- The zero eigenfunction solves the Lax pair at `(x, y, t)` whenever `Λ(t) ≠ 0`. -/
theorem isLaxPairSolutionAt_zero {H Λ : ℝ → ℝ} (u v : ℝ → ℝ → ℝ → ℝ) {x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) : IsLaxPairSolutionAt H Λ u v (fun _ _ _ ↦ 0) x y t :=
  ⟨hΛ0, contDiffAt_const, differentiableAt_const _, differentiableAt_const _,
    by simp [laxL_apply], by simp [laxM_apply]⟩

/-- Superposition principle (additivity) for `IsLaxPairSolutionAt`. -/
theorem IsLaxPairSolutionAt.add {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h₁ : IsLaxPairSolutionAt H Λ u v ψ₁ x y t)
    (h₂ : IsLaxPairSolutionAt H Λ u v ψ₂ x y t) :
    IsLaxPairSolutionAt H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' + ψ₂ x' y' t') x y t := by
  rcases h₁ with ⟨hΛ0, h₁x, h₁y, h₁t, h₁L, h₁M⟩
  rcases h₂ with ⟨_, h₂x, h₂y, h₂t, h₂L, h₂M⟩
  refine ⟨hΛ0, h₁x.add h₂x, h₁y.add h₂y, h₁t.add h₂t, ?_, ?_⟩
  · rw [laxL_add h₁x h₂x, partialY_apply, deriv_fun_add h₁y h₂y, ← partialY_apply,
      ← partialY_apply, h₁L, h₂L]
  · rw [laxM_add h₁x h₂x h₁y h₂y, partialT_apply, deriv_fun_add h₁t h₂t, ← partialT_apply,
      ← partialT_apply, h₁M, h₂M]

/-- Scalar-multiple closure for `IsLaxPairSolutionAt`. -/
theorem IsLaxPairSolutionAt.const_mul {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (c : ℝ) (h : IsLaxPairSolutionAt H Λ u v ψ x y t) :
    IsLaxPairSolutionAt H Λ u v (fun x' y' t' ↦ c * ψ x' y' t') x y t := by
  rcases h with ⟨hΛ0, hx, hy, ht, hL, hM⟩
  refine ⟨hΛ0, (contDiffAt_const (c := c)).mul hx, hy.const_mul c, ht.const_mul c, ?_, ?_⟩
  · rw [laxL_const_mul, partialY_time_mul (fun _ ↦ c), hL]
  · rw [laxM_const_mul, partialT_apply, deriv_const_mul_field, ← partialT_apply, hM]

/-- Global solution predicate for the scalar Lax pair `L ψ = ψ_y`, `ψ_t = M ψ` on `ℝ³`. -/
def IsLaxPairSolution (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, IsLaxPairSolutionAt H Λ u v ψ x y t

theorem isLaxPairSolution_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    IsLaxPairSolution H Λ u v ψ = ∀ x y t, IsLaxPairSolutionAt H Λ u v ψ x y t := rfl

@[simp, grind =]
theorem isLaxPairSolution_iff (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    IsLaxPairSolution H Λ u v ψ ↔ ∀ x y t, IsLaxPairSolutionAt H Λ u v ψ x y t := Iff.rfl

/-- The zero eigenfunction solves the Lax pair globally whenever `Λ` is nowhere zero. -/
theorem isLaxPairSolution_zero {H Λ : ℝ → ℝ} (u v : ℝ → ℝ → ℝ → ℝ) (hΛ0 : ∀ t, Λ t ≠ 0) :
    IsLaxPairSolution H Λ u v (fun _ _ _ ↦ 0) :=
  fun _ _ t ↦ isLaxPairSolutionAt_zero u v (hΛ0 t)

/-- Global superposition principle (additivity) for `IsLaxPairSolution`. -/
theorem IsLaxPairSolution.add {H Λ : ℝ → ℝ} {u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : IsLaxPairSolution H Λ u v ψ₁) (h₂ : IsLaxPairSolution H Λ u v ψ₂) :
    IsLaxPairSolution H Λ u v (fun x' y' t' ↦ ψ₁ x' y' t' + ψ₂ x' y' t') :=
  fun x y t ↦ (h₁ x y t).add (h₂ x y t)

/-- Global scalar-multiple closure for `IsLaxPairSolution`. -/
theorem IsLaxPairSolution.const_mul {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} (c : ℝ)
    (h : IsLaxPairSolution H Λ u v ψ) :
    IsLaxPairSolution H Λ u v (fun x' y' t' ↦ c * ψ x' y' t') :=
  fun x y t ↦ (h x y t).const_mul c

/-- Operator zero-curvature expression `(L_t - M_y + L M - M L) ψ` evaluated at `(x, y, t)`. -/
noncomputable def zeroCurvatureOp (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (partialT (laxL H Λ u v ψ) x y t - laxL H Λ u v (partialT ψ) x y t) -
    (partialY (laxM H Λ u v ψ) x y t - laxM H Λ u v (partialY ψ) x y t) +
    laxL H Λ u v (laxM H Λ u v ψ) x y t - laxM H Λ u v (laxL H Λ u v ψ) x y t

theorem zeroCurvatureOp_def (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) :
    zeroCurvatureOp H Λ u v ψ = fun x y t ↦
      (partialT (laxL H Λ u v ψ) x y t - laxL H Λ u v (partialT ψ) x y t) -
        (partialY (laxM H Λ u v ψ) x y t - laxM H Λ u v (partialY ψ) x y t) +
        laxL H Λ u v (laxM H Λ u v ψ) x y t - laxM H Λ u v (laxL H Λ u v ψ) x y t := rfl

@[simp, grind =]
theorem zeroCurvatureOp_apply (H Λ : ℝ → ℝ) (u v ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    zeroCurvatureOp H Λ u v ψ x y t =
      (partialT (laxL H Λ u v ψ) x y t - laxL H Λ u v (partialT ψ) x y t) -
        (partialY (laxM H Λ u v ψ) x y t - laxM H Λ u v (partialY ψ) x y t) +
        laxL H Λ u v (laxM H Λ u v ψ) x y t - laxM H Λ u v (laxL H Λ u v ψ) x y t := rfl

private lemma contDiffAt_frozen_laxL {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (H₀ Λ₀ : ℝ)
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (laxL (fun _ ↦ H₀) (fun _ ↦ Λ₀) u v ψ)) (x, y, t) := by
  have heq : uncurry3 (laxL (fun _ ↦ H₀) (fun _ ↦ Λ₀) u v ψ) =
      fun p ↦ uncurry3 (partialX (partialX (partialX ψ))) p +
        ((uncurry3 u p - H₀) * Λ₀⁻¹) * uncurry3 (partialX ψ) p +
        ((uncurry3 v p - H₀) * Λ₀⁻¹) * uncurry3 ψ p := by
    ext p; simp only [uncurry3_apply, laxL_apply, div_eq_mul_inv]
  rw [heq]
  exact ((contDiffAt_partialX_iterate 3 hψ).add
    (((hu.sub contDiffAt_const).mul contDiffAt_const).mul (contDiffAt_partialX hψ))).add
    (((hv.sub contDiffAt_const).mul contDiffAt_const).mul hψ)

private lemma contDiffAt_frozen_laxM {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (H₀ Λ₀ : ℝ)
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (laxM (fun _ ↦ H₀) (fun _ ↦ Λ₀) u v ψ)) (x, y, t) := by
  have heq : uncurry3 (laxM (fun _ ↦ H₀) (fun _ ↦ Λ₀) u v ψ) =
      fun p ↦ uncurry3 (laxL (fun _ ↦ H₀) (fun _ ↦ Λ₀) u v ψ) p +
        (3 / 2 : ℝ) * uncurry3 (partialX (partialX ψ)) p + uncurry3 (partialY ψ) p +
        ((uncurry3 u p - H₀) * Λ₀⁻¹) * uncurry3 ψ p := by
    ext p; simp only [uncurry3_apply, laxM_apply, laxL_apply, div_eq_mul_inv]; ring
  rw [heq]
  exact (((contDiffAt_frozen_laxL H₀ Λ₀ hu hv hψ).add
    (contDiffAt_const.mul (contDiffAt_partialX_iterate 2 hψ))).add (contDiffAt_partialY hψ)).add
    (((hu.sub contDiffAt_const).mul contDiffAt_const).mul hψ)

private lemma differentiableAt_sliceT_laxL {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0) :
    DifferentiableAt ℝ (fun t' ↦ laxL H Λ u v ψ x y t') t ∧
      partialT (laxL H Λ u v ψ) x y t - laxL H Λ u v (partialT ψ) x y t =
        ((partialT u x y t - coeffS Λ t * u x y t - coeffT H Λ t) / Λ t) * partialX ψ x y t +
        ((partialT v x y t - coeffS Λ t * v x y t - coeffT H Λ t) / Λ t) * ψ x y t := by
  have hψ3t := differentiableAt_sliceT (contDiffAt_partialX_iterate 3 hψ)
  have hψ1t := differentiableAt_sliceT (contDiffAt_partialX hψ)
  have hψ0t := differentiableAt_sliceT hψ
  have hut := differentiableAt_sliceT hu
  have hvt := differentiableAt_sliceT hv
  have hat : DifferentiableAt ℝ (fun t' ↦ (u x y t' - H t') / Λ t') t := (hut.sub hH).div hΛ hΛ0
  have hbt : DifferentiableAt ℝ (fun t' ↦ (v x y t' - H t') / Λ t') t := (hvt.sub hH).div hΛ hΛ0
  refine ⟨by simp only [laxL_apply]; exact (hψ3t.add (hat.mul hψ1t)).add (hbt.mul hψ0t), ?_⟩
  have hcomm3 : partialT (partialX (partialX (partialX ψ))) x y t =
      partialX (partialX (partialX (partialT ψ))) x y t :=
    (partialX_iterate_partialT_comm 3 hψ).symm
  have hcomm1 : partialT (partialX ψ) x y t = partialX (partialT ψ) x y t :=
    (partialX_partialT_comm hψ).symm
  have hpt : partialT (laxL H Λ u v ψ) x y t =
      partialT (partialX (partialX (partialX ψ))) x y t +
        (deriv (fun t' ↦ (u x y t' - H t') / Λ t') t * partialX ψ x y t +
          (u x y t - H t) / Λ t * partialT (partialX ψ) x y t) +
        (deriv (fun t' ↦ (v x y t' - H t') / Λ t') t * ψ x y t +
          (v x y t - H t) / Λ t * partialT ψ x y t) := by
    simp only [partialT_apply, laxL_apply]
    rw [deriv_fun_add (f := fun t' ↦ partialX (partialX (partialX ψ)) x y t' +
          (u x y t' - H t') / Λ t' * partialX ψ x y t')
        (g := fun t' ↦ (v x y t' - H t') / Λ t' * ψ x y t') (hψ3t.add (hat.mul hψ1t))
        (hbt.mul hψ0t),
      deriv_fun_add (f := fun t' ↦ partialX (partialX (partialX ψ)) x y t')
        (g := fun t' ↦ (u x y t' - H t') / Λ t' * partialX ψ x y t') hψ3t (hat.mul hψ1t),
      deriv_fun_mul (c := fun t' ↦ (u x y t' - H t') / Λ t')
        (d := fun t' ↦ partialX ψ x y t') hat hψ1t,
      deriv_fun_mul (c := fun t' ↦ (v x y t' - H t') / Λ t')
        (d := fun t' ↦ ψ x y t') hbt hψ0t]
  have hda : deriv (fun t' ↦ (u x y t' - H t') / Λ t') t =
      ((partialT u x y t - deriv H t) * Λ t - (u x y t - H t) * deriv Λ t) / (Λ t) ^ 2 := by
    rw [deriv_fun_div (c := fun t' ↦ u x y t' - H t') (d := Λ) (hut.sub hH) hΛ hΛ0,
      deriv_fun_sub hut hH, partialT_apply]
  have hdb : deriv (fun t' ↦ (v x y t' - H t') / Λ t') t =
      ((partialT v x y t - deriv H t) * Λ t - (v x y t - H t) * deriv Λ t) / (Λ t) ^ 2 := by
    rw [deriv_fun_div (c := fun t' ↦ v x y t' - H t') (d := Λ) (hvt.sub hH) hΛ hΛ0,
      deriv_fun_sub hvt hH, partialT_apply]
  rw [hpt, hcomm3, hcomm1, hda, hdb, laxL_apply, coeffT_apply, coeffS_apply]
  field_simp [hΛ0]; ring

/-- **Lax-residual commutator identity**: the operator zero-curvature expression equals the
commutator `(∂_y - L)(∂_t - M) ψ - (∂_t - M)(∂_y - L) ψ` of the Lax pair residuals. -/
theorem zeroCurvatureOp_eq_laxResidual_comm {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0) :
    zeroCurvatureOp H Λ u v ψ x y t =
      laxYResidual H Λ u v (laxTResidual H Λ u v ψ) x y t -
        laxTResidual H Λ u v (laxYResidual H Λ u v ψ) x y t := by
  let Hc : ℝ → ℝ := fun _ ↦ H t; let Λc : ℝ → ℝ := fun _ ↦ Λ t
  have hLf := contDiffAt_frozen_laxL (H t) (Λ t) hu hv hψ
  have hMf := contDiffAt_frozen_laxM (H t) (Λ t) hu hv hψ
  have hψt := contDiffAt_partialT hψ; have hψy := contDiffAt_partialY hψ
  have hMx : ContDiffAt ℝ 3 (fun x' ↦ laxM H Λ u v ψ x' y t) x := by
    change ContDiffAt ℝ 3 (fun x' ↦ laxM Hc Λc u v ψ x' y t) x
    exact (contDiffAt_sliceX hMf).of_le (by simp)
  have hMy : DifferentiableAt ℝ (fun y' ↦ laxM H Λ u v ψ x y' t) y := by
    change DifferentiableAt ℝ (fun y' ↦ laxM Hc Λc u v ψ x y' t) y
    exact differentiableAt_sliceY hMf
  have hLx : ContDiffAt ℝ 3 (fun x' ↦ laxL H Λ u v ψ x' y t) x := by
    change ContDiffAt ℝ 3 (fun x' ↦ laxL Hc Λc u v ψ x' y t) x
    exact (contDiffAt_sliceX hLf).of_le (by simp)
  have hLy : DifferentiableAt ℝ (fun y' ↦ laxL H Λ u v ψ x y' t) y := by
    change DifferentiableAt ℝ (fun y' ↦ laxL Hc Λc u v ψ x y' t) y
    exact differentiableAt_sliceY hLf
  have hLt := (differentiableAt_sliceT_laxL hu hv hψ hH hΛ hΛ0).1
  have hyT : laxYResidual H Λ u v (laxTResidual H Λ u v ψ) x y t =
      (partialY (partialT ψ) x y t - partialY (laxM H Λ u v ψ) x y t) -
        (laxL H Λ u v (partialT ψ) x y t - laxL H Λ u v (laxM H Λ u v ψ) x y t) := by
    rw [laxYResidual_apply, laxTResidual_def,
      laxL_sub ((contDiffAt_sliceX hψt).of_le (by simp)) hMx,
      partialY_apply, deriv_fun_sub (differentiableAt_sliceY hψt) hMy,
      ← partialY_apply, ← partialY_apply]
  have htY : laxTResidual H Λ u v (laxYResidual H Λ u v ψ) x y t =
      (partialT (partialY ψ) x y t - partialT (laxL H Λ u v ψ) x y t) -
        (laxM H Λ u v (partialY ψ) x y t - laxM H Λ u v (laxL H Λ u v ψ) x y t) := by
    rw [laxTResidual_apply, laxYResidual_def,
      laxM_sub ((contDiffAt_sliceX hψy).of_le (by simp)) hLx (differentiableAt_sliceY hψy) hLy,
      partialT_apply, deriv_fun_sub (differentiableAt_sliceT hψy) hLt,
      ← partialT_apply, ← partialT_apply]
  rw [hyT, htY, partialY_partialT_comm hψ, zeroCurvatureOp_apply]; ring

/-- One-dimensional differential operator commutator `[∂³ + a ∂ + b, (3/2) ∂² + a] f` on `ℝ`,
isolating all spatial `x`-derivative cancellations up to fifth order. -/
private lemma oneDim_lax_aux_comm {a b f : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 3 a x) (hb : ContDiffAt ℝ 2 b x) (hf : ContDiffAt ℝ 5 f x) :
    let N : ℝ → ℝ := fun z ↦ (3 / 2 : ℝ) * deriv (deriv f) z + a z * f z
    let L : ℝ → ℝ := fun z ↦ deriv (deriv (deriv f)) z + a z * deriv f z + b z * f z
    (deriv (deriv (deriv N)) x + a x * deriv N x + b x * N x) -
        ((3 / 2 : ℝ) * deriv (deriv L) x + a x * L x) =
      ((3 / 2 : ℝ) * deriv (deriv a) x - 3 * deriv b x) * deriv f x +
        (deriv (deriv (deriv a)) x + a x * deriv a x - (3 / 2 : ℝ) * deriv (deriv b) x) * f x := by
  intro N L
  have ha1 := ha.derivWithin (m := 2) (by norm_num)
  have ha2 := ha1.derivWithin (m := 1) (by norm_num)
  have hb1 := hb.derivWithin (m := 1) (by norm_num)
  have hf1 := hf.derivWithin (m := 4) (by norm_num)
  have hf2 := hf1.derivWithin (m := 3) (by norm_num)
  have hf3 := hf2.derivWithin (m := 2) (by norm_num)
  have hf4 := hf3.derivWithin (m := 1) (by norm_num)
  have hN1 : deriv N =ᶠ[𝓝 x] fun z ↦
      (3 / 2 : ℝ) * deriv (deriv (deriv f)) z + (deriv a z * f z + a z * deriv f z) := by
    filter_upwards [ha.eventually (by simp), hf.eventually (by simp),
      hf2.eventually (by simp)] with z haz hfz hf2z
    dsimp only [N]
    rw [deriv_fun_add (f := fun z ↦ (3 / 2 : ℝ) * deriv (deriv f) z) (g := fun z ↦ a z * f z)
        ((hf2z.differentiableAt (by simp)).const_mul _)
        ((haz.differentiableAt (by simp)).mul (hfz.differentiableAt (by simp))),
      deriv_const_mul_field,
      deriv_fun_mul (haz.differentiableAt (by simp)) (hfz.differentiableAt (by simp))]
  have hN2 : deriv (deriv N) =ᶠ[𝓝 x] fun z ↦
      (3 / 2 : ℝ) * deriv (deriv (deriv (deriv f))) z +
        ((deriv (deriv a) z * f z + deriv a z * deriv f z) +
          (deriv a z * deriv f z + a z * deriv (deriv f) z)) := by
    refine hN1.deriv.trans ?_
    filter_upwards [ha.eventually (by simp), ha1.eventually (by simp), hf.eventually (by simp),
      hf1.eventually (by simp), hf3.eventually (by simp)] with z haz ha1z hfz hf1z hf3z
    have hza := haz.differentiableAt (by simp); have hda := ha1z.differentiableAt (by simp)
    have hdf := hfz.differentiableAt (by simp); have hdf1 := hf1z.differentiableAt (by simp)
    have hdf3 := hf3z.differentiableAt (by simp)
    rw [deriv_fun_add (f := fun z ↦ (3 / 2 : ℝ) * deriv (deriv (deriv f)) z)
        (g := fun z ↦ deriv a z * f z + a z * deriv f z)
        (hdf3.const_mul _) ((hda.mul hdf).add (hza.mul hdf1)),
      deriv_const_mul_field,
      deriv_fun_add (f := fun z ↦ deriv a z * f z) (g := fun z ↦ a z * deriv f z)
        (hda.mul hdf) (hza.mul hdf1),
      deriv_fun_mul hda hdf, deriv_fun_mul hza hdf1]
  have hN3 : deriv (deriv (deriv N)) x =
      (3 / 2 : ℝ) * deriv (deriv (deriv (deriv (deriv f)))) x +
        (((deriv (deriv (deriv a)) x * f x + deriv (deriv a) x * deriv f x) +
          (deriv (deriv a) x * deriv f x + deriv a x * deriv (deriv f) x)) +
          ((deriv (deriv a) x * deriv f x + deriv a x * deriv (deriv f) x) +
            (deriv a x * deriv (deriv f) x + a x * deriv (deriv (deriv f)) x))) := by
    rw [hN2.deriv_eq]
    have hda := ha.differentiableAt (by simp); have hda1 := ha1.differentiableAt (by simp)
    have hda2 := ha2.differentiableAt one_ne_zero; have hdf := hf.differentiableAt (by simp)
    have hdf1 := hf1.differentiableAt (by simp); have hdf2 := hf2.differentiableAt (by simp)
    have hdf4 := hf4.differentiableAt one_ne_zero
    rw [deriv_fun_add (f := fun z ↦ (3 / 2 : ℝ) * deriv (deriv (deriv (deriv f))) z)
        (g := fun z ↦ (deriv (deriv a) z * f z + deriv a z * deriv f z) +
          (deriv a z * deriv f z + a z * deriv (deriv f) z))
        (hdf4.const_mul _) (((hda2.mul hdf).add (hda1.mul hdf1)).add
          ((hda1.mul hdf1).add (hda.mul hdf2))),
      deriv_const_mul_field,
      deriv_fun_add (f := fun z ↦ deriv (deriv a) z * f z + deriv a z * deriv f z)
        (g := fun z ↦ deriv a z * deriv f z + a z * deriv (deriv f) z)
        ((hda2.mul hdf).add (hda1.mul hdf1)) ((hda1.mul hdf1).add (hda.mul hdf2)),
      deriv_fun_add (f := fun z ↦ deriv (deriv a) z * f z) (g := fun z ↦ deriv a z * deriv f z)
        (hda2.mul hdf) (hda1.mul hdf1),
      deriv_fun_add (f := fun z ↦ deriv a z * deriv f z) (g := fun z ↦ a z * deriv (deriv f) z)
        (hda1.mul hdf1) (hda.mul hdf2),
      deriv_fun_mul hda2 hdf, deriv_fun_mul hda1 hdf1, deriv_fun_mul hda hdf2]
  have hL1 : deriv L =ᶠ[𝓝 x] fun z ↦
      deriv (deriv (deriv (deriv f))) z + (deriv a z * deriv f z + a z * deriv (deriv f) z) +
        (deriv b z * f z + b z * deriv f z) := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp), hf.eventually (by simp),
      hf1.eventually (by simp), hf3.eventually (by simp)] with z haz hbz hfz hf1z hf3z
    have hza := haz.differentiableAt (by simp); have hzb := hbz.differentiableAt (by simp)
    have hdf := hfz.differentiableAt (by simp); have hdf1 := hf1z.differentiableAt (by simp)
    have hdf3 := hf3z.differentiableAt (by simp)
    dsimp only [L]
    rw [deriv_fun_add (f := fun z ↦ deriv (deriv (deriv f)) z + a z * deriv f z)
        (g := fun z ↦ b z * f z) (hdf3.add (hza.mul hdf1)) (hzb.mul hdf),
      deriv_fun_add (f := fun z ↦ deriv (deriv (deriv f)) z) (g := fun z ↦ a z * deriv f z)
        hdf3 (hza.mul hdf1),
      deriv_fun_mul hza hdf1, deriv_fun_mul hzb hdf]
  have hL2 : deriv (deriv L) x =
      deriv (deriv (deriv (deriv (deriv f)))) x +
        ((deriv (deriv a) x * deriv f x + deriv a x * deriv (deriv f) x) +
          (deriv a x * deriv (deriv f) x + a x * deriv (deriv (deriv f)) x)) +
        ((deriv (deriv b) x * f x + deriv b x * deriv f x) +
          (deriv b x * deriv f x + b x * deriv (deriv f) x)) := by
    rw [hL1.deriv_eq]
    have hda := ha.differentiableAt (by simp); have hda1 := ha1.differentiableAt (by simp)
    have hdb := hb.differentiableAt (by simp); have hdb1 := hb1.differentiableAt one_ne_zero
    have hdf := hf.differentiableAt (by simp); have hdf1 := hf1.differentiableAt (by simp)
    have hdf2 := hf2.differentiableAt (by simp); have hdf4 := hf4.differentiableAt one_ne_zero
    rw [deriv_fun_add (f := fun z ↦ deriv (deriv (deriv (deriv f))) z +
          (deriv a z * deriv f z + a z * deriv (deriv f) z))
        (g := fun z ↦ deriv b z * f z + b z * deriv f z)
        (hdf4.add ((hda1.mul hdf1).add (hda.mul hdf2))) ((hdb1.mul hdf).add (hdb.mul hdf1)),
      deriv_fun_add (f := fun z ↦ deriv (deriv (deriv (deriv f))) z)
        (g := fun z ↦ deriv a z * deriv f z + a z * deriv (deriv f) z)
        hdf4 ((hda1.mul hdf1).add (hda.mul hdf2)),
      deriv_fun_add (f := fun z ↦ deriv a z * deriv f z) (g := fun z ↦ a z * deriv (deriv f) z)
        (hda1.mul hdf1) (hda.mul hdf2),
      deriv_fun_add (f := fun z ↦ deriv b z * f z) (g := fun z ↦ b z * deriv f z)
        (hdb1.mul hdf) (hdb.mul hdf1),
      deriv_fun_mul hda1 hdf1, deriv_fun_mul hda hdf2, deriv_fun_mul hdb1 hdf,
      deriv_fun_mul hdb hdf1]
  rw [hN3, hN1.self_of_nhds, hL2]; dsimp only [N, L]; ring

/-- **Exact zero-curvature decomposition**: for smooth potentials `u, v`, smooth test function
`ψ`, and differentiable `H, Λ` with `Λ(t) ≠ 0`, the zero-curvature operator reduces to the linear
combination `(dfcbEq1Residual / Λ(t)) ψ_x + (dfcbEq2Residual / Λ(t)) ψ`. -/
theorem zeroCurvatureOp_eq_dfcbResiduals {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0) :
    zeroCurvatureOp H Λ u v ψ x y t =
      dfcbEq1Residual H Λ u v x y t / Λ t * partialX ψ x y t +
        dfcbEq2Residual H Λ u v x y t / Λ t * ψ x y t := by
  have htPart := (differentiableAt_sliceT_laxL hu hv hψ hH hΛ hΛ0).2
  let Hc : ℝ → ℝ := fun _ ↦ H t; let Λc : ℝ → ℝ := fun _ ↦ Λ t
  let N : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦
    (3 / 2 : ℝ) * partialX (partialX ψ) x' y' t' + (u x' y' t' - H t) / Λ t * ψ x' y' t'
  have hLf := contDiffAt_frozen_laxL (H t) (Λ t) hu hv hψ
  have hψy := contDiffAt_partialY hψ
  have hNf : ContDiffAt ℝ ∞ (uncurry3 N) (x, y, t) := by
    have heq : uncurry3 N = fun p ↦ (3 / 2 : ℝ) * uncurry3 (partialX (partialX ψ)) p +
        ((uncurry3 u p - H t) * (Λ t)⁻¹) * uncurry3 ψ p := by
      ext p; simp only [uncurry3_apply, N, div_eq_mul_inv]
    rw [heq]
    exact (contDiffAt_const.mul (contDiffAt_partialX_iterate 2 hψ)).add
      (((hu.sub contDiffAt_const).mul contDiffAt_const).mul hψ)
  have hM_split : ∀ x' y', laxM H Λ u v ψ x' y' t =
      (laxL Hc Λc u v ψ x' y' t + partialY ψ x' y' t) + N x' y' t := by
    intro x' y'; simp only [laxM_apply, laxL_apply, N, Hc, Λc]; ring
  have hMy : partialY (laxM H Λ u v ψ) x y t =
      (partialY (laxL Hc Λc u v ψ) x y t + partialY (partialY ψ) x y t) + partialY N x y t := by
    simp only [partialY_apply, hM_split]
    rw [deriv_fun_add (f := fun y' ↦ laxL Hc Λc u v ψ x y' t + deriv (fun y'' ↦ ψ x y'' t) y')
        (g := fun y' ↦ N x y' t)
        ((differentiableAt_sliceY hLf).add (differentiableAt_sliceY hψy))
        (differentiableAt_sliceY hNf),
      deriv_fun_add (f := fun y' ↦ laxL Hc Λc u v ψ x y' t)
        (g := fun y' ↦ deriv (fun y'' ↦ ψ x y'' t) y')
        (differentiableAt_sliceY hLf) (differentiableAt_sliceY hψy)]
  have hM_on_y : laxM H Λ u v (partialY ψ) x y t =
      laxL Hc Λc u v (partialY ψ) x y t + partialY (partialY ψ) x y t +
        ((3 / 2 : ℝ) * partialX (partialX (partialY ψ)) x y t +
          (u x y t - H t) / Λ t * partialY ψ x y t) := by
    simp only [laxM_apply, laxL_apply, Hc, Λc]; ring
  have hLM : laxL H Λ u v (laxM H Λ u v ψ) x y t =
      (laxL Hc Λc u v (laxL Hc Λc u v ψ) x y t + laxL Hc Λc u v (partialY ψ) x y t) +
        laxL Hc Λc u v N x y t := by
    have hslice : laxL H Λ u v (laxM H Λ u v ψ) x y t =
        laxL Hc Λc u v (fun x' y' t' ↦
          (laxL Hc Λc u v ψ x' y' t' + partialY ψ x' y' t') + N x' y' t') x y t := by
      simp only [laxL_apply, partialX_apply, hM_split, Hc, Λc]
    rw [hslice,
      laxL_add (((contDiffAt_sliceX hLf).add (contDiffAt_sliceX hψy)).of_le (by simp))
        ((contDiffAt_sliceX hNf).of_le (by simp)),
      laxL_add ((contDiffAt_sliceX hLf).of_le (by simp)) ((contDiffAt_sliceX hψy).of_le (by simp))]
  have hML : laxM H Λ u v (laxL H Λ u v ψ) x y t =
      laxL Hc Λc u v (laxL Hc Λc u v ψ) x y t + partialY (laxL Hc Λc u v ψ) x y t +
        ((3 / 2 : ℝ) * partialX (partialX (laxL Hc Λc u v ψ)) x y t +
          (u x y t - H t) / Λ t * laxL Hc Λc u v ψ x y t) := by
    simp only [laxM_apply, laxL_apply, partialX_apply, partialY_apply, Hc, Λc]; ring
  have hyCommL : partialY (laxL Hc Λc u v ψ) x y t - laxL Hc Λc u v (partialY ψ) x y t =
      partialY u x y t / Λ t * partialX ψ x y t + partialY v x y t / Λ t * ψ x y t := by
    have hψ3y := differentiableAt_sliceY (contDiffAt_partialX_iterate 3 hψ)
    have hψ1y := differentiableAt_sliceY (contDiffAt_partialX hψ)
    have hψ0y := differentiableAt_sliceY hψ
    have hay : DifferentiableAt ℝ (fun y' ↦ (u x y' t - H t) / Λ t) y :=
      ((differentiableAt_sliceY hu).sub (differentiableAt_const _)).div_const _
    have hby : DifferentiableAt ℝ (fun y' ↦ (v x y' t - H t) / Λ t) y :=
      ((differentiableAt_sliceY hv).sub (differentiableAt_const _)).div_const _
    have hcomm3 : partialY (partialX (partialX (partialX ψ))) x y t =
        partialX (partialX (partialX (partialY ψ))) x y t :=
      (partialX_iterate_partialY_comm 3 hψ).symm
    have hpy : partialY (laxL Hc Λc u v ψ) x y t =
        partialY (partialX (partialX (partialX ψ))) x y t +
          (deriv (fun y' ↦ (u x y' t - H t) / Λ t) y * partialX ψ x y t +
            (u x y t - H t) / Λ t * partialY (partialX ψ) x y t) +
          (deriv (fun y' ↦ (v x y' t - H t) / Λ t) y * ψ x y t +
            (v x y t - H t) / Λ t * partialY ψ x y t) := by
      simp only [partialY_apply, laxL_apply, Hc, Λc]
      rw [deriv_fun_add (f := fun y' ↦ partialX (partialX (partialX ψ)) x y' t +
            (u x y' t - H t) / Λ t * partialX ψ x y' t)
          (g := fun y' ↦ (v x y' t - H t) / Λ t * ψ x y' t) (hψ3y.add (hay.mul hψ1y))
          (hby.mul hψ0y),
        deriv_fun_add (f := fun y' ↦ partialX (partialX (partialX ψ)) x y' t)
          (g := fun y' ↦ (u x y' t - H t) / Λ t * partialX ψ x y' t) hψ3y (hay.mul hψ1y),
        deriv_fun_mul (c := fun y' ↦ (u x y' t - H t) / Λ t)
          (d := fun y' ↦ partialX ψ x y' t) hay hψ1y,
        deriv_fun_mul (c := fun y' ↦ (v x y' t - H t) / Λ t)
          (d := fun y' ↦ ψ x y' t) hby hψ0y]
    rw [hpy, deriv_div_const, deriv_sub_const, deriv_div_const, deriv_sub_const,
      ← partialY_apply, ← partialY_apply, hcomm3, ← partialX_partialY_comm hψ, laxL_apply]
    simp only [Hc, Λc]; ring
  have hyCommN : partialY N x y t -
      ((3 / 2 : ℝ) * partialX (partialX (partialY ψ)) x y t +
        (u x y t - H t) / Λ t * partialY ψ x y t) =
      partialY u x y t / Λ t * ψ x y t := by
    have hψ2y := differentiableAt_sliceY (contDiffAt_partialX_iterate 2 hψ)
    have hψ0y := differentiableAt_sliceY hψ
    have hay : DifferentiableAt ℝ (fun y' ↦ (u x y' t - H t) / Λ t) y :=
      ((differentiableAt_sliceY hu).sub (differentiableAt_const _)).div_const _
    have hcomm2 : partialY (partialX (partialX ψ)) x y t =
        partialX (partialX (partialY ψ)) x y t := (partialX_iterate_partialY_comm 2 hψ).symm
    have hpy : partialY N x y t = (3 / 2 : ℝ) * partialY (partialX (partialX ψ)) x y t +
        (deriv (fun y' ↦ (u x y' t - H t) / Λ t) y * ψ x y t +
          (u x y t - H t) / Λ t * partialY ψ x y t) := by
      simp only [partialY_apply, N]
      rw [deriv_fun_add (f := fun y' ↦ (3 / 2 : ℝ) * partialX (partialX ψ) x y' t)
          (g := fun y' ↦ (u x y' t - H t) / Λ t * ψ x y' t) (hψ2y.const_mul _) (hay.mul hψ0y),
        deriv_const_mul_field,
        deriv_fun_mul (c := fun y' ↦ (u x y' t - H t) / Λ t) (d := fun y' ↦ ψ x y' t) hay hψ0y]
    rw [hpy, deriv_div_const, deriv_sub_const, ← partialY_apply, hcomm2]; ring
  have hxComm : laxL Hc Λc u v N x y t -
      ((3 / 2 : ℝ) * partialX (partialX (laxL Hc Λc u v ψ)) x y t +
        (u x y t - H t) / Λ t * laxL Hc Λc u v ψ x y t) =
      ((3 / 2 : ℝ) * partialX (partialX u) x y t - 3 * partialX v x y t) / Λ t *
          partialX ψ x y t +
        (partialX (partialX (partialX u)) x y t + coeffP Λ t * u x y t * partialX u x y t -
          (3 / 2 : ℝ) * partialX (partialX v) x y t +
          coeffR H Λ t * partialX u x y t) / Λ t * ψ x y t := by
    let a : ℝ → ℝ := fun x' ↦ (u x' y t - H t) / Λ t
    let b : ℝ → ℝ := fun x' ↦ (v x' y t - H t) / Λ t
    let f : ℝ → ℝ := fun x' ↦ ψ x' y t
    have ha : ContDiffAt ℝ 3 a x :=
      (((contDiffAt_sliceX hu).sub contDiffAt_const).mul contDiffAt_const).of_le (by simp)
    have hb : ContDiffAt ℝ 2 b x :=
      (((contDiffAt_sliceX hv).sub contDiffAt_const).mul contDiffAt_const).of_le (by simp)
    have h1d := oneDim_lax_aux_comm ha hb ((contDiffAt_sliceX hψ).of_le (by simp))
    have ha1 : deriv a = fun x' ↦ deriv (fun z ↦ u z y t) x' / Λ t := by
      ext x'; dsimp only [a]; rw [deriv_div_const, deriv_sub_const]
    have ha2 : deriv (deriv a) = fun x' ↦ deriv (deriv (fun z ↦ u z y t)) x' / Λ t := by
      ext x'; rw [ha1, deriv_div_const]
    have ha3 : deriv (deriv (deriv a)) x =
        deriv (deriv (deriv (fun z ↦ u z y t))) x / Λ t := by rw [ha2, deriv_div_const]
    have hb1 : deriv b = fun x' ↦ deriv (fun z ↦ v z y t) x' / Λ t := by
      ext x'; dsimp only [b]; rw [deriv_div_const, deriv_sub_const]
    have hb2 : deriv (deriv b) x = deriv (deriv (fun z ↦ v z y t)) x / Λ t := by
      rw [hb1, deriv_div_const]
    have hlhs : laxL Hc Λc u v N x y t -
        ((3 / 2 : ℝ) * partialX (partialX (laxL Hc Λc u v ψ)) x y t +
          (u x y t - H t) / Λ t * laxL Hc Λc u v ψ x y t) =
        (deriv (deriv (deriv (fun z ↦ (3 / 2 : ℝ) * deriv (deriv f) z + a z * f z))) x +
            a x * deriv (fun z ↦ (3 / 2 : ℝ) * deriv (deriv f) z + a z * f z) x +
            b x * ((3 / 2 : ℝ) * deriv (deriv f) x + a x * f x)) -
          ((3 / 2 : ℝ) *
              deriv (deriv (fun z ↦ deriv (deriv (deriv f)) z + a z * deriv f z + b z * f z)) x +
            a x * (deriv (deriv (deriv f)) x + a x * deriv f x + b x * f x)) := by
      simp only [laxL_apply, partialX_apply, N, Hc, Λc, a, b, f]
    rw [hlhs, h1d, ha3, hb2, ha2, ha1, hb1]
    simp only [partialX_apply, coeffP_apply, coeffR_apply, a]
    field_simp [hΛ0]; ring
  have hrearr : zeroCurvatureOp H Λ u v ψ x y t =
      (partialT (laxL H Λ u v ψ) x y t - laxL H Λ u v (partialT ψ) x y t) -
        2 * (partialY (laxL Hc Λc u v ψ) x y t - laxL Hc Λc u v (partialY ψ) x y t) -
        (partialY N x y t -
          ((3 / 2 : ℝ) * partialX (partialX (partialY ψ)) x y t +
            (u x y t - H t) / Λ t * partialY ψ x y t)) +
        (laxL Hc Λc u v N x y t -
          ((3 / 2 : ℝ) * partialX (partialX (laxL Hc Λc u v ψ)) x y t +
            (u x y t - H t) / Λ t * laxL Hc Λc u v ψ x y t)) := by
    rw [zeroCurvatureOp_apply, hMy, hM_on_y, hLM, hML]; ring
  rw [hrearr, htPart, hyCommL, hyCommN, hxComm, dfcbEq1Residual_apply, dfcbEq2Residual_apply]
  field_simp [hΛ0]; ring

/-- **Pointwise zero-curvature integrability equivalence**: for smooth potentials `u, v` at
`(x, y, t)` and differentiable `H, Λ` with `Λ(t) ≠ 0`, the zero-curvature operator vanishes at
`(x, y, t)` on all smooth test functions `ψ` if and only if `(u, v)` solves the DFCB system at
`(x, y, t)`. -/
theorem zeroCurvatureOp_eq_zero_iff_isDfcbSolutionAt {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) (hΛ0 : Λ t ≠ 0) :
    (∀ ψ, ContDiff ℝ ∞ (uncurry3 ψ) → zeroCurvatureOp H Λ u v ψ x y t = 0) ↔
      IsDfcbSolutionAt H Λ u v x y t := by
  constructor
  · intro hz
    have h2 : dfcbEq2Residual H Λ u v x y t = 0 := by
      have hconst : ContDiff ℝ ∞ (uncurry3 (fun _ _ _ : ℝ ↦ (1 : ℝ))) := contDiff_const
      have h0 := hz (fun _ _ _ ↦ 1) hconst
      rw [zeroCurvatureOp_eq_dfcbResiduals hu hv hconst.contDiffAt hH hΛ hΛ0] at h0
      simpa only [partialX_apply, deriv_const, mul_zero, zero_add, mul_one,
        div_eq_zero_iff, hΛ0, or_false] using h0
    have h1 : dfcbEq1Residual H Λ u v x y t = 0 := by
      have hlin : ContDiff ℝ ∞ (uncurry3 (fun x' _ _ : ℝ ↦ x' - x)) :=
        contDiff_fst.sub contDiff_const
      have h0 := hz (fun x' _ _ ↦ x' - x) hlin
      rw [zeroCurvatureOp_eq_dfcbResiduals hu hv hlin.contDiffAt hH hΛ hΛ0] at h0
      have hdx : deriv (fun x' : ℝ ↦ x' - x) x = 1 := by rw [deriv_sub_const, deriv_id'']
      simpa only [partialX_apply, hdx, sub_self, mul_one, mul_zero, add_zero,
        div_eq_zero_iff, hΛ0, or_false] using h0
    exact isDfcbSolutionAt_of_contDiffAt hΛ0 hH hΛ hu hv h1 h2
  · intro hsol ψ hψ
    rw [zeroCurvatureOp_eq_dfcbResiduals hu hv hψ.contDiffAt hH hΛ hΛ0,
      hsol.2.2.2.2.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2.2.2.2]
    simp

/-- **Global zero-curvature integrability equivalence**: for globally smooth potentials `u, v` and
differentiable `H, Λ` with nowhere-vanishing `Λ`, the zero-curvature operator vanishes identically
for every smooth test function `ψ` if and only if `(u, v)` is a global DFCB solution. -/
theorem zeroCurvatureOp_eq_zero_iff_isDfcbSolution {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (uncurry3 u)) (hv : ContDiff ℝ ∞ (uncurry3 v))
    (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ) (hΛ0 : ∀ t, Λ t ≠ 0) :
    (∀ ψ, ContDiff ℝ ∞ (uncurry3 ψ) → ∀ x y t, zeroCurvatureOp H Λ u v ψ x y t = 0) ↔
      IsDfcbSolution H Λ u v := by
  rw [isDfcbSolution_iff]
  exact ⟨fun hz x y t ↦ (zeroCurvatureOp_eq_zero_iff_isDfcbSolutionAt hu.contDiffAt hv.contDiffAt
      (hH t) (hΛ t) (hΛ0 t)).mp fun ψ hψ ↦ hz ψ hψ x y t,
    fun hsol ψ hψ x y t ↦ (zeroCurvatureOp_eq_zero_iff_isDfcbSolutionAt hu.contDiffAt hv.contDiffAt
      (hH t) (hΛ t) (hΛ0 t)).mpr (hsol x y t) ψ hψ⟩

/-- **Local Lax compatibility**: if `ψ` solves the Lax pair on a neighborhood of `(x, y, t)` for
smooth `u, v, ψ` and differentiable `H, Λ`, then the DFCB residuals satisfy the linear
compatibility relation `R₁ ψ_x + R₂ ψ = 0` at `(x, y, t)`. -/
theorem dfcbResiduals_compat_of_isLaxPairSolutionAt {H Λ : ℝ → ℝ} {u v ψ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ}
    (hlax : ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt H Λ u v ψ p.1 p.2.1 p.2.2)
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t) :
    dfcbEq1Residual H Λ u v x y t * partialX ψ x y t +
      dfcbEq2Residual H Λ u v x y t * ψ x y t = 0 := by
  have hΛ0 : Λ t ≠ 0 := hlax.self_of_nhds.1
  have hevY : uncurry3 (laxYResidual H Λ u v ψ) =ᶠ[𝓝 (x, y, t)] uncurry3 (fun _ _ _ ↦ 0) := by
    filter_upwards [hlax] with p hp
    exact ((isLaxPairSolutionAt_iff_residuals_eq_zero H Λ u v ψ p.1 p.2.1 p.2.2).mp hp).2.2.2.2.1
  have hevT : uncurry3 (laxTResidual H Λ u v ψ) =ᶠ[𝓝 (x, y, t)] uncurry3 (fun _ _ _ ↦ 0) := by
    filter_upwards [hlax] with p hp
    exact ((isLaxPairSolutionAt_iff_residuals_eq_zero H Λ u v ψ p.1 p.2.1 p.2.2).mp hp).2.2.2.2.2
  have hz : zeroCurvatureOp H Λ u v ψ x y t = 0 := by
    rw [zeroCurvatureOp_eq_laxResidual_comm hu hv hψ hH hΛ hΛ0,
      laxYResidual_congr_nhds EventuallyEq.rfl EventuallyEq.rfl hevT,
      laxTResidual_congr_nhds EventuallyEq.rfl EventuallyEq.rfl hevY,
      laxYResidual_zero, laxTResidual_zero, sub_self]
  rw [zeroCurvatureOp_eq_dfcbResiduals hu hv hψ hH hΛ hΛ0] at hz
  have hmul : (dfcbEq1Residual H Λ u v x y t / Λ t * partialX ψ x y t +
      dfcbEq2Residual H Λ u v x y t / Λ t * ψ x y t) * Λ t = 0 := by rw [hz, zero_mul]
  have hcancel : (dfcbEq1Residual H Λ u v x y t / Λ t * partialX ψ x y t +
      dfcbEq2Residual H Λ u v x y t / Λ t * ψ x y t) * Λ t =
      dfcbEq1Residual H Λ u v x y t * partialX ψ x y t +
        dfcbEq2Residual H Λ u v x y t * ψ x y t := by field_simp [hΛ0]
  rwa [← hcancel]

end LaxPair

end Papers.arxiv_2601_13634
