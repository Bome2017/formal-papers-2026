module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
   M. Romero de Terreros, M. Favela, "A Differential Algebraic Framework for Boundary Layer
   $α$-Models", arXiv:2609.16442, https://arxiv.org/abs/2609.16442v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, "A Differential Algebraic Framework for Boundary Layer
alpha-Models", arXiv:2609.16442 (v1), https://arxiv.org/abs/2609.16442v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_16442/README.md.
-/

public import Papers.arxiv_2609_16442.BoundaryLayer

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Pressure-Driven Poiseuille–Helmholtz Solutions and One-Sided Boundary-Layer Non-Vacuity

This module constructs the explicit family of smooth pressure-driven Poiseuille–Helmholtz solutions
to the steady incompressible Leray-$\alpha$ boundary-layer system formalized in
`Papers.arxiv_2609_16442.BoundaryLayer`, establishes non-vacuity of the fourth-order wall-normal
Taylor recurrence with nonvanishing fourth coefficient `a₄(x) = G / (24 α² ν)` under a constant
streamwise pressure gradient `p'(x) = -G`, and verifies strict one-sidedness of the fluid-domain
predicate `IsLerayAlphaBoundaryLayerOn` on `boundaryLayerRect L δ = (0, L) × (0, δ)`.

All declarations operate directly on real planar velocity fields `U V : ℝ × ℝ → ℝ` and streamwise
pressure `p : ℝ → ℝ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_16442.poiseuilleHelmholtzVelocity`,
  `Papers.arxiv_2609_16442.poiseuilleHelmholtzVelocity_def`,
  `Papers.arxiv_2609_16442.poiseuilleHelmholtzVelocity_apply`: exact pressure-driven
  Poiseuille–Helmholtz velocity profile
  `U(x, y) = c₁ y - (G / (2 ν)) y² - (G α² / ν) (1 - cosh(y / α))`.
* `Papers.arxiv_2609_16442.linearStreamwisePressure`,
  `Papers.arxiv_2609_16442.linearStreamwisePressure_def`,
  `Papers.arxiv_2609_16442.linearStreamwisePressure_apply`,
  `Papers.arxiv_2609_16442.deriv_linearStreamwisePressure`,
  `Papers.arxiv_2609_16442.contDiffOn_linearStreamwisePressure`: constant-gradient streamwise
  pressure `p(x) = -G x`, its derivative `p'(x) = -G`, and its `C^∞` regularity on every set.
* `Papers.arxiv_2609_16442.helmholtzWallFilter_poiseuilleHelmholtzVelocity`: action of the
  Helmholtz wall filter `W = (1 - α² ∂_{yy}) U` recovering the quadratic Poiseuille profile
  `c₁ y - (G / (2 ν)) y²`.
* `Papers.arxiv_2609_16442.isLerayAlphaBoundaryLayerOn_poiseuilleHelmholtz`: verification that
  `(poiseuilleHelmholtzVelocity α ν c₁ G, 0, linearStreamwisePressure G)` satisfies
  `IsLerayAlphaBoundaryLayerOn α ν L δ Ω` for all `0 < α`, `0 < ν`, `0 < L`, `0 < δ`, and any
  open neighborhood `Ω` of `(0, L) × {0}`.
* `Papers.arxiv_2609_16442.wallTaylorCoeff_four_poiseuilleHelmholtzVelocity`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_four_poiseuilleHelmholtzVelocity_ne_zero`: explicit
  evaluation `a₁(x) = c₁`, `a₂(x) = 0`, and `a₄(x) = G / (24 α² ν)`, which is strictly nonzero
  whenever `G ≠ 0`.
* `Papers.arxiv_2609_16442.exists_oneSided_lerayAlphaBoundaryLayerOn_not_div_free_below_wall`:
  smooth one-sided boundary-layer solution on `boundaryLayerRect L δ` violating
  `∂_x U + ∂_y V = 0` inside the solid wall `y < 0`.

## Source correspondence

Non-vacuity and explicit-solution companion to the steady incompressible Leray-$\alpha$
boundary-layer system and wall-normal Taylor recurrence of Section 3
(`template.tex`, lines 379–481, Eqs. `\label{eq:3b}` and
`\label{eq:2}`), exhibiting genuine smooth planar solutions on `(0, L) × (0, δ)` with nontrivial
pressure forcing `p_x = -G` and nonvanishing `a₄(x)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Explicit Pressure-Driven Poiseuille–Helmholtz Solutions -/

section PoiseuilleHelmholtz

/-- Streamwise velocity profile of the exact pressure-driven Poiseuille–Helmholtz boundary-layer
family:
`U(x, y) = c₁ y - (G / (2 ν)) y² - (G α² / ν) (1 - cosh(y / α))`. -/
noncomputable def poiseuilleHelmholtzVelocity (α ν c₁ G : ℝ) (q : ℝ × ℝ) : ℝ :=
  c₁ * q.2 - (G / (2 * ν)) * q.2 ^ 2 - (G * α ^ 2 / ν) * (1 - Real.cosh (q.2 / α))

/-- Definitional unfolding of `poiseuilleHelmholtzVelocity`. -/
theorem poiseuilleHelmholtzVelocity_def (α ν c₁ G : ℝ) (q : ℝ × ℝ) :
    poiseuilleHelmholtzVelocity α ν c₁ G q =
      c₁ * q.2 - (G / (2 * ν)) * q.2 ^ 2 - (G * α ^ 2 / ν) * (1 - Real.cosh (q.2 / α)) := rfl

@[simp, grind =]
theorem poiseuilleHelmholtzVelocity_apply (α ν c₁ G x y : ℝ) :
    poiseuilleHelmholtzVelocity α ν c₁ G (x, y) =
      c₁ * y - (G / (2 * ν)) * y ^ 2 - (G * α ^ 2 / ν) * (1 - Real.cosh (y / α)) := rfl

/-- Constant-gradient streamwise pressure `p(x) = -G x` driving a pressure gradient `p'(x) = -G`. -/
def linearStreamwisePressure (G : ℝ) (x : ℝ) : ℝ :=
  -G * x

/-- Definitional unfolding of `linearStreamwisePressure`. -/
theorem linearStreamwisePressure_def (G : ℝ) (x : ℝ) :
    linearStreamwisePressure G x = -G * x := rfl

@[simp, grind =]
theorem linearStreamwisePressure_apply (G x : ℝ) :
    linearStreamwisePressure G x = -G * x := rfl

@[simp]
theorem deriv_linearStreamwisePressure (G x : ℝ) :
    deriv (linearStreamwisePressure G) x = -G := by
  have hd : HasDerivAt (linearStreamwisePressure G) (-G * 1) x :=
    (hasDerivAt_id x).const_mul (-G)
  simpa using hd.deriv

/-- `linearStreamwisePressure G` is `C^∞` on every subset `s : Set ℝ`. -/
theorem contDiffOn_linearStreamwisePressure (G : ℝ) (s : Set ℝ) :
    ContDiffOn ℝ ∞ (linearStreamwisePressure G) s :=
  (contDiffOn_const (c := -G)).mul contDiffOn_id

private lemma partialSnd_poiseuilleHelmholtzVelocity {α : ℝ} (hα : 0 < α) (ν c₁ G : ℝ)
    (q : ℝ × ℝ) :
    partialSnd (poiseuilleHelmholtzVelocity α ν c₁ G) q =
      c₁ - (G / ν) * q.2 + (G * α / ν) * Real.sinh (q.2 / α) := by
  rcases q with ⟨x, y⟩
  have h1 : HasDerivAt (fun η : ℝ ↦ c₁ * η) (c₁ * 1) y := (hasDerivAt_id y).const_mul c₁
  have h2 : HasDerivAt (fun η : ℝ ↦ (G / (2 * ν)) * η ^ 2)
      ((G / (2 * ν)) * ((2 : ℕ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul (G / (2 * ν))
  have h3 : HasDerivAt (fun η : ℝ ↦ (G * α ^ 2 / ν) * (1 - Real.cosh (η / α)))
      ((G * α ^ 2 / ν) * (0 - Real.sinh (y / α) * (1 / α))) y :=
    ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).div_const α).cosh)).const_mul
      (G * α ^ 2 / ν)
  have hd : HasDerivAt (fun η : ℝ ↦ poiseuilleHelmholtzVelocity α ν c₁ G (x, η))
      (c₁ * 1 - (G / (2 * ν)) * ((2 : ℕ) * y ^ (2 - 1)) -
        (G * α ^ 2 / ν) * (0 - Real.sinh (y / α) * (1 / α))) y :=
    (h1.sub h2).sub h3
  rw [partialSnd_def, hd.deriv]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]
  ring

private lemma partialSnd_partialSnd_poiseuilleHelmholtzVelocity {α : ℝ} (hα : 0 < α)
    (ν c₁ G : ℝ) (q : ℝ × ℝ) :
    partialSnd (partialSnd (poiseuilleHelmholtzVelocity α ν c₁ G)) q =
      -(G / ν) + (G / ν) * Real.cosh (q.2 / α) := by
  rcases q with ⟨x, y⟩
  have hfun : partialSnd (poiseuilleHelmholtzVelocity α ν c₁ G) =
      fun p ↦ c₁ - (G / ν) * p.2 + (G * α / ν) * Real.sinh (p.2 / α) :=
    funext (partialSnd_poiseuilleHelmholtzVelocity hα ν c₁ G)
  have h1 : HasDerivAt (fun η : ℝ ↦ c₁ - (G / ν) * η) (0 - (G / ν) * 1) y :=
    (hasDerivAt_const y c₁).sub ((hasDerivAt_id y).const_mul (G / ν))
  have h2 : HasDerivAt (fun η : ℝ ↦ (G * α / ν) * Real.sinh (η / α))
      ((G * α / ν) * (Real.cosh (y / α) * (1 / α))) y :=
    ((Real.hasDerivAt_sinh (y / α)).comp y ((hasDerivAt_id y).div_const α)).const_mul
      (G * α / ν)
  have hd : HasDerivAt (fun η : ℝ ↦ c₁ - (G / ν) * η + (G * α / ν) * Real.sinh (η / α))
      ((0 - (G / ν) * 1) + (G * α / ν) * (Real.cosh (y / α) * (1 / α))) y :=
    h1.add h2
  rw [hfun, partialSnd_def, hd.deriv]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]
  ring

/-- Applying `helmholtzWallFilter α` (`0 < α`) to `poiseuilleHelmholtzVelocity α ν c₁ G` eliminates
the exponential boundary-layer sublayer `(1 - cosh(y / α))` and recovers the quadratic Poiseuille
profile `c₁ y - (G / (2 ν)) y²`. -/
theorem helmholtzWallFilter_poiseuilleHelmholtzVelocity {α : ℝ} (hα : 0 < α)
    (ν c₁ G : ℝ) (x y : ℝ) :
    helmholtzWallFilter α (poiseuilleHelmholtzVelocity α ν c₁ G) (x, y) =
      c₁ * y - (G / (2 * ν)) * y ^ 2 := by
  rw [helmholtzWallFilter_apply, poiseuilleHelmholtzVelocity_apply,
    partialSnd_partialSnd_poiseuilleHelmholtzVelocity hα]
  ring

/-- The pressure-driven Poiseuille–Helmholtz family `(poiseuilleHelmholtzVelocity α ν c₁ G, 0,
linearStreamwisePressure G)` is a smooth (`ContDiffOn ℝ ∞`) exact solution of
`IsLerayAlphaBoundaryLayerOn α ν L δ Ω` for every `0 < α`, `0 < ν`, `0 < L`, `0 < δ`, `c₁, G : ℝ`,
and every open neighborhood `Ω` of `(0, L) × {0}` (in particular `Ω = Set.univ`). -/
theorem isLerayAlphaBoundaryLayerOn_poiseuilleHelmholtz {α ν L δ : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hL : 0 < L) (hδ : 0 < δ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hwallΩ : Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω)
    (c₁ G : ℝ) :
    IsLerayAlphaBoundaryLayerOn α ν L δ Ω
      (poiseuilleHelmholtzVelocity α ν c₁ G) 0 (linearStreamwisePressure G) := by
  have hU_cd : ContDiff ℝ ∞ (poiseuilleHelmholtzVelocity α ν c₁ G) := by
    have hcosh : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.cosh (q.2 / α)) :=
      Real.contDiff_cosh.comp (contDiff_snd.div_const α)
    exact ((contDiff_const.mul contDiff_snd).sub
      (contDiff_const.mul (contDiff_snd.pow 2))).sub
        (contDiff_const.mul (contDiff_const.sub hcosh))
  have hW_eq : helmholtzWallFilter α (poiseuilleHelmholtzVelocity α ν c₁ G) =
      fun q ↦ c₁ * q.2 - (G / (2 * ν)) * q.2 ^ 2 := by
    ext ⟨x, y⟩
    exact helmholtzWallFilter_poiseuilleHelmholtzVelocity hα ν c₁ G x y
  rw [isLerayAlphaBoundaryLayerOn_iff]
  refine ⟨hL, hδ, hΩ, hwallΩ, hU_cd.contDiffOn, contDiff_const.contDiffOn, ?_, ?_, ?_⟩
  · intro x _
    simp [poiseuilleHelmholtzVelocity_apply]
  · intro ⟨x, y⟩ _
    have hUx : partialFst (poiseuilleHelmholtzVelocity α ν c₁ G) (x, y) = 0 :=
      partialFst_comp_snd
        (fun η ↦ c₁ * η - (G / (2 * ν)) * η ^ 2 - (G * α ^ 2 / ν) * (1 - Real.cosh (η / α)))
        (x, y)
    have hVy : partialSnd (0 : ℝ × ℝ → ℝ) (x, y) = 0 := partialSnd_const 0 (x, y)
    rw [hUx, hVy, add_zero]
  · intro ⟨x, y⟩ _
    rw [hW_eq, deriv_linearStreamwisePressure]
    have hWx : partialFst (fun q : ℝ × ℝ ↦ c₁ * q.2 - (G / (2 * ν)) * q.2 ^ 2) (x, y) = 0 :=
      partialFst_comp_snd (fun η ↦ c₁ * η - (G / (2 * ν)) * η ^ 2) (x, y)
    have hWy1 : partialSnd (fun q : ℝ × ℝ ↦ c₁ * q.2 - (G / (2 * ν)) * q.2 ^ 2) =
        fun q ↦ c₁ - (G / ν) * q.2 := by
      ext ⟨ξ, η⟩
      rw [partialSnd_def]
      have hd : HasDerivAt (fun t : ℝ ↦ c₁ * t - (G / (2 * ν)) * t ^ 2)
          (c₁ * 1 - (G / (2 * ν)) * ((2 : ℕ) * η ^ (2 - 1))) η :=
        ((hasDerivAt_id η).const_mul c₁).sub ((hasDerivAt_pow 2 η).const_mul (G / (2 * ν)))
      rw [hd.deriv]
      have hν0 : ν ≠ 0 := hν.ne'
      field_simp [hν0]
      ring
    have hWy2 : partialSnd (partialSnd (fun q : ℝ × ℝ ↦ c₁ * q.2 - (G / (2 * ν)) * q.2 ^ 2))
        (x, y) = -(G / ν) := by
      rw [hWy1, partialSnd_def]
      have hd : HasDerivAt (fun t : ℝ ↦ c₁ - (G / ν) * t) (0 - (G / ν) * 1) y :=
        (hasDerivAt_const y c₁).sub ((hasDerivAt_id y).const_mul (G / ν))
      rw [hd.deriv]
      ring
    have hν0 : ν ≠ 0 := hν.ne'
    simp only [Pi.zero_apply, zero_mul, add_zero]
    rw [hWx, hWy2, mul_zero]
    field_simp [hν0]
    ring

/-- First, second, and fourth wall-normal Taylor coefficients of `poiseuilleHelmholtzVelocity`:
`a₁(x) = c₁`, `a₂(x) = 0`, and `a₄(x) = G / (24 α² ν)`, which is nonzero whenever `G ≠ 0`. -/
theorem wallTaylorCoeff_four_poiseuilleHelmholtzVelocity {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (c₁ G x : ℝ) :
    wallTaylorCoeff 1 (poiseuilleHelmholtzVelocity α ν c₁ G) x = c₁ ∧
      wallTaylorCoeff 2 (poiseuilleHelmholtzVelocity α ν c₁ G) x = 0 ∧
      wallTaylorCoeff 4 (poiseuilleHelmholtzVelocity α ν c₁ G) x = G / (24 * α ^ 2 * ν) := by
  have ha1 : wallTaylorCoeff 1 (poiseuilleHelmholtzVelocity α ν c₁ G) x = c₁ := by
    rw [wallTaylorCoeff_one, partialSnd_poiseuilleHelmholtzVelocity hα]
    simp
  have ha2 : wallTaylorCoeff 2 (poiseuilleHelmholtzVelocity α ν c₁ G) x = 0 := by
    rw [wallTaylorCoeff_two, partialSnd_partialSnd_poiseuilleHelmholtzVelocity hα]
    simp
  have hBL := isLerayAlphaBoundaryLayerOn_poiseuilleHelmholtz hα hν
    (L := 2) (δ := 1) zero_lt_two zero_lt_one isOpen_univ (subset_univ _) c₁ G
  have ha4_1 := lerayAlpha_wallTaylorCoeff_recurrence hα hν hBL
    (k := 4) le_rfl (x := 1) ⟨zero_lt_one, one_lt_two⟩
  have ha2_1 : wallTaylorCoeff 2 (poiseuilleHelmholtzVelocity α ν c₁ G) 1 = 0 := by
    rw [wallTaylorCoeff_two, partialSnd_partialSnd_poiseuilleHelmholtzVelocity hα]
    simp
  have hindep : wallTaylorCoeff 4 (poiseuilleHelmholtzVelocity α ν c₁ G) x =
      wallTaylorCoeff 4 (poiseuilleHelmholtzVelocity α ν c₁ G) 1 := by
    simp only [wallTaylorCoeff_def, poiseuilleHelmholtzVelocity_apply]
  rw [show (4 - 2 : ℕ) = 2 from rfl, show (4 - 4 : ℕ) = 0 from rfl,
    show (4 - 1 : ℕ) = 3 from rfl, show (4 - 3 : ℕ) = 1 from rfl,
    ha2_1, convectiveSeq_zero, deriv_linearStreamwisePressure, kroneckerZero_zero] at ha4_1
  refine ⟨ha1, ha2, ?_⟩
  rw [hindep, ha4_1]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  field_simp [hα2, hν0]
  ring

/-- For nonzero pressure gradient `G ≠ 0` (`0 < α`, `0 < ν`), the fourth wall-normal Taylor
coefficient of `poiseuilleHelmholtzVelocity α ν c₁ G` is strictly nonzero at every `x : ℝ`. -/
theorem wallTaylorCoeff_four_poiseuilleHelmholtzVelocity_ne_zero {α ν : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (c₁ : ℝ) {G : ℝ} (hG : G ≠ 0) (x : ℝ) :
    wallTaylorCoeff 4 (poiseuilleHelmholtzVelocity α ν c₁ G) x ≠ 0 := by
  rw [(wallTaylorCoeff_four_poiseuilleHelmholtzVelocity hα hν c₁ G x).2.2]
  exact div_ne_zero hG (by positivity)

/-- Strict one-sidedness of `IsLerayAlphaBoundaryLayerOn`: for any `0 < L`, `0 < δ`, and
`α, ν : ℝ`, there exists a globally `C^∞` velocity field `U(x, y) = x * smoothTransition(-y - 1)`
satisfying `IsLerayAlphaBoundaryLayerOn α ν L δ Set.univ U 0 0` on the fluid domain
`boundaryLayerRect L δ`, while strictly violating incompressibility `∂_x U + ∂_y V = 0` inside the
solid wall at `(L / 2, -2)` (`y = -2 < 0`). -/
theorem exists_oneSided_lerayAlphaBoundaryLayerOn_not_div_free_below_wall
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (α ν : ℝ) :
    ∃ U : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ U ∧
        IsLerayAlphaBoundaryLayerOn α ν L δ Set.univ U 0 0 ∧
        partialFst U (L / 2, -2) + partialSnd (0 : ℝ × ℝ → ℝ) (L / 2, -2) = 1 ∧
        partialFst U (L / 2, -2) + partialSnd (0 : ℝ × ℝ → ℝ) (L / 2, -2) ≠ 0 := by
  let U : ℝ × ℝ → ℝ := fun q ↦ q.1 * Real.smoothTransition (-q.2 - 1)
  have hU_cd : ContDiff ℝ ∞ U :=
    contDiff_fst.mul
      ((@Real.smoothTransition.contDiff ⊤).comp (contDiff_snd.neg.sub contDiff_const))
  have hOpen : IsOpen {q : ℝ × ℝ | -1 < q.2} := isOpen_lt continuous_const continuous_snd
  have hZero : EqOn U 0 {q : ℝ × ℝ | -1 < q.2} := fun q (hq : -1 < q.2) ↦ by
    dsimp [U]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hUy : EqOn (partialSnd U) 0 {q : ℝ × ℝ | -1 < q.2} := fun q hq ↦ by
    rw [partialSnd_congrOn hOpen hq hZero]
    exact partialSnd_const 0 q
  have hUyy : EqOn (partialSnd (partialSnd U)) 0 {q : ℝ × ℝ | -1 < q.2} := fun q hq ↦ by
    rw [partialSnd_congrOn hOpen hq hUy]
    exact partialSnd_const 0 q
  have hW : EqOn (helmholtzWallFilter α U) 0 {q : ℝ × ℝ | -1 < q.2} := fun q hq ↦ by
    rw [helmholtzWallFilter_def, hZero hq, hUyy hq, Pi.zero_apply]
    ring
  have hWy : EqOn (partialSnd (helmholtzWallFilter α U)) 0 {q : ℝ × ℝ | -1 < q.2} := fun q hq ↦ by
    rw [partialSnd_congrOn hOpen hq hW]
    exact partialSnd_const 0 q
  have hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Set.univ U 0 0 := by
    rw [isLerayAlphaBoundaryLayerOn_iff]
    refine ⟨hL, hδ, isOpen_univ, subset_univ _, hU_cd.contDiffOn, contDiff_const.contDiffOn,
      ?_, ?_, ?_⟩
    · intro x _
      exact ⟨hZero (show (-1 : ℝ) < (x, (0 : ℝ)).2 by norm_num), rfl⟩
    · intro q hq
      have hq1 : -1 < q.2 := by linarith [(mem_boundaryLayerRect.mp hq).2.1]
      have hUx : partialFst U q = 0 := by
        rw [partialFst_congrOn hOpen hq1 hZero]
        exact partialFst_const 0 q
      have hVy : partialSnd (0 : ℝ × ℝ → ℝ) q = 0 := partialSnd_const 0 q
      rw [hUx, hVy, add_zero]
    · intro q hq
      have hq1 : -1 < q.2 := by linarith [(mem_boundaryLayerRect.mp hq).2.1]
      have hU0 : U q = 0 := hZero hq1
      have hWyy : partialSnd (partialSnd (helmholtzWallFilter α U)) q = 0 := by
        rw [partialSnd_congrOn hOpen hq1 hWy]
        exact partialSnd_const 0 q
      have hp0 : deriv (0 : ℝ → ℝ) q.1 = 0 := deriv_const q.1 (0 : ℝ)
      simp only [Pi.zero_apply]
      rw [hU0, hWyy, hp0]
      ring
  have hdiv_wall : partialFst U (L / 2, -2) + partialSnd (0 : ℝ × ℝ → ℝ) (L / 2, -2) = 1 := by
    have hst : Real.smoothTransition (-(-2 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have hUx : partialFst U (L / 2, -2) = 1 := by
      rw [partialFst_def]
      have hfn : (fun ξ : ℝ ↦ U (ξ, -2)) = fun ξ ↦ ξ := by
        ext ξ
        dsimp [U]
        rw [hst, mul_one]
      rw [hfn, deriv_id'']
    have hVy : partialSnd (0 : ℝ × ℝ → ℝ) (L / 2, -2) = 0 := partialSnd_const 0 (L / 2, -2)
    rw [hUx, hVy, add_zero]
  exact ⟨U, hU_cd, hBL, hdiv_wall, by rw [hdiv_wall]; exact one_ne_zero⟩

end PoiseuilleHelmholtz

end Papers.arxiv_2609_16442
