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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Helmholtz-Kernel Counterexamples to Unconditioned Boundary-Layer PDE Bounds

This module constructs explicit smooth steady and unsteady solutions of the planar incompressible
Leray-$\alpha$ boundary-layer system on `boundaryLayerRect L δ = (0, L) × (0, δ)` driven by the
odd homogeneous wall-normal Helmholtz kernel `sinh(y / α)`, complementing the one-sided
boundary-layer formulation in `Papers.arxiv_2609_16442.BoundaryLayer` and clarifying the
boundary conditions required for the derivative and velocity bounds stated in Section 4 of
C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros, and M. Favela, *A Differential
Algebraic Framework for Boundary Layer $\alpha$-Models* (`arXiv:2609.16442v1`).

Because the one-dimensional wall-normal Helmholtz operator `1 - α² ∂_{yy}` with only one-sided
no-slip wall data at `y = 0` annihilates `sinh(y / α)` (`sinh(0) = 0`), smooth divergence-free
solutions on `(0, L) × (0, δ)` can attain arbitrarily large interior velocities and wall-normal
derivatives, exhibit diverging odd-order wall derivatives at fixed amplitude for `0 < α < 1`, and
blow up in finite time unless two-sided boundary conditions (such as Dirichlet channel walls) or
modal hypotheses eliminate the exponential kernel mode. All proofs run under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_16442.IsLerayAlphaBoundaryLayerOn.mono`: neighborhood monotonicity of
  `IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p` for open subsets `Ω₁ ⊆ Ω₂` containing the wall
  `(0, L) × {0}`.
* `Papers.arxiv_2609_16442.helmholtzKernelShear`,
  `Papers.arxiv_2609_16442.helmholtzKernelShear_def`,
  `Papers.arxiv_2609_16442.helmholtzKernelShear_apply`,
  `Papers.arxiv_2609_16442.isLerayAlphaBoundaryLayerOn_helmholtzKernelShear`: steady shear
  family `U_A(x, y) = y + A sinh(y / α)` solving `IsLerayAlphaBoundaryLayerOn α ν L δ Ω` with
  `V = 0`, `p = 0`, and nontrivial filtered velocity `W(x, y) = y`.
* `Papers.arxiv_2609_16442.exists_helmholtzKernelShear_exceeding_bound`: steady counterexample
  showing that for any `0 < L`, `0 < δ`, `0 < α`, `ν : ℝ`, and proposed cap `B : ℝ`, a smooth
  steady solution on `Set.univ` has both `|U(L / 2, δ / 2)| > B` and `|∂_y³ U(L / 2, 0)| > B`.
* `Papers.arxiv_2609_16442.tendsto_abs_iterate_partialSnd_helmholtzKernelShear_atTop`:
  divergence `|(partialSnd^[2m + 1] U)(x, 0)| → +∞` as `m → ∞` on the fixed smooth solution
  `helmholtzKernelShear α 1` for `0 < α < 1`.
* `Papers.arxiv_2609_16442.unsteadyHelmholtzBlowup`,
  `Papers.arxiv_2609_16442.unsteadyHelmholtzBlowup_def`,
  `Papers.arxiv_2609_16442.unsteadyHelmholtzBlowup_apply`,
  `Papers.arxiv_2609_16442.unsteadyHelmholtzBlowup_momentum_and_blowup`: unsteady finite-time
  blow-up profile `U(t, x, y) = (T - t)⁻¹ sinh(y / α)` with `V = 0`, `p = 0`, and `W ≡ 0` solving
  the unsteady Leray-$\alpha$ momentum equation while `U(t, x, y) → +∞` as `t → T⁻` at every point
  of `boundaryLayerRect L δ`.

## Source correspondence

Counterexample companion to Theorem 2 in Section 4 (`template.tex`,
lines 503–510; compare Subsection 4.2, lines 691–791), demonstrating that unconditioned one-sided
boundary-layer PDE velocity and derivative caps fail without additional boundary conditions
eliminating the homogeneous Helmholtz kernel `sinh(y / α)`.

## Formalization Notes

* **Unconditioned PDE velocity and spatial-derivative bounds (`template.tex`, lines 503–510)**:
  Theorem 2 and its proof assert that nonvanishing of the constant separant `α² ν` bounds all
  spatial derivatives proportionally to `1 / α²` and prevents unbounded velocities in finite time
  on `(0, L) × (0, δ)`. Because `1 - α² ∂_{yy}` annihilates `sinh(y / α)` while preserving
  no-slip at `y = 0`, both unconditioned steady derivative/velocity bounds and finite-time
  velocity bounds fail on `(0, L) × (0, δ)` (`exists_helmholtzKernelShear_exceeding_bound`,
  `tendsto_abs_iterate_partialSnd_helmholtzKernelShear_atTop`,
  `unsteadyHelmholtzBlowup_momentum_and_blowup`) until two-sided boundary conditions or spectral
  restrictions eliminate the exponential kernel mode.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Helmholtz-Kernel Counterexamples to Unconditioned PDE Bounds -/

section KernelCounterexamples

/-- Neighborhood monotonicity of `IsLerayAlphaBoundaryLayerOn`: a solution smooth on an open
neighborhood `Ω₂` of `(0, L) × {0}` restricts to any smaller open neighborhood `Ω₁ ⊆ Ω₂`
containing `(0, L) × {0}`. -/
theorem IsLerayAlphaBoundaryLayerOn.mono {α ν L δ : ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    {U V : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    (hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₂ U V p)
    (hΩ₁ : IsOpen Ω₁) (hwall₁ : Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    IsLerayAlphaBoundaryLayerOn α ν L δ Ω₁ U V p := by
  rw [isLerayAlphaBoundaryLayerOn_iff] at hBL ⊢
  rcases hBL with ⟨hL, hδ, _, _, hU, hV, hwall, hdiv, hmom⟩
  exact ⟨hL, hδ, hΩ₁, hwall₁, hU.mono hsub, hV.mono hsub, hwall, hdiv, hmom⟩

/-- Steady Helmholtz-kernel shear family `U_A(x, y) = y + A sinh(y / α)`, combining Couette wall
shear `y` with the odd homogeneous Helmholtz kernel `sinh(y / α)`. -/
noncomputable def helmholtzKernelShear (α A : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 + A * Real.sinh (q.2 / α)

/-- Definitional unfolding of `helmholtzKernelShear`. -/
theorem helmholtzKernelShear_def (α A : ℝ) (q : ℝ × ℝ) :
    helmholtzKernelShear α A q = q.2 + A * Real.sinh (q.2 / α) := rfl

@[simp, grind =]
theorem helmholtzKernelShear_apply (α A x y : ℝ) :
    helmholtzKernelShear α A (x, y) = y + A * Real.sinh (y / α) := rfl

private lemma partialSnd_sinh_div (α : ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ Real.sinh (q.2 / α)) =
      fun q ↦ (1 / α) * Real.cosh (q.2 / α) := by
  ext ⟨x, y⟩
  have hd : HasDerivAt (fun η : ℝ ↦ Real.sinh (η / α))
      (Real.cosh (y / α) * (1 / α)) y :=
    ((hasDerivAt_id y).div_const α).sinh
  rw [partialSnd_def, hd.deriv]
  ring

private lemma partialSnd_cosh_div (α : ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ Real.cosh (q.2 / α)) =
      fun q ↦ (1 / α) * Real.sinh (q.2 / α) := by
  ext ⟨x, y⟩
  have hd : HasDerivAt (fun η : ℝ ↦ Real.cosh (η / α))
      (Real.sinh (y / α) * (1 / α)) y :=
    ((hasDerivAt_id y).div_const α).cosh
  rw [partialSnd_def, hd.deriv]
  ring

private lemma partialSnd_helmholtzKernelShear (α A : ℝ) :
    partialSnd (helmholtzKernelShear α A) =
      fun q ↦ 1 + (A / α) * Real.cosh (q.2 / α) := by
  ext ⟨x, y⟩
  have hd : HasDerivAt (fun η : ℝ ↦ η + A * Real.sinh (η / α))
      (1 + A * (Real.cosh (y / α) * (1 / α))) y :=
    (hasDerivAt_id y).add ((((hasDerivAt_id y).div_const α).sinh).const_mul A)
  rw [partialSnd_def, show (fun η ↦ helmholtzKernelShear α A (x, η)) =
    fun η ↦ η + A * Real.sinh (η / α) from rfl, hd.deriv]
  ring

private lemma partialSnd_two_helmholtzKernelShear (α A : ℝ) :
    partialSnd (partialSnd (helmholtzKernelShear α A)) =
      fun q ↦ (A / α ^ 2) * Real.sinh (q.2 / α) := by
  ext ⟨x, y⟩
  rw [partialSnd_helmholtzKernelShear α A]
  have hd : HasDerivAt (fun η : ℝ ↦ 1 + (A / α) * Real.cosh (η / α))
      (0 + (A / α) * (Real.sinh (y / α) * (1 / α))) y :=
    (hasDerivAt_const y (1 : ℝ)).add ((((hasDerivAt_id y).div_const α).cosh).const_mul (A / α))
  rw [partialSnd_def, hd.deriv]
  ring

private lemma partialSnd_three_helmholtzKernelShear (α A : ℝ) :
    partialSnd (partialSnd (partialSnd (helmholtzKernelShear α A))) =
      fun q ↦ (A / α ^ 3) * Real.cosh (q.2 / α) := by
  ext ⟨x, y⟩
  rw [partialSnd_two_helmholtzKernelShear α A]
  have hd : HasDerivAt (fun η : ℝ ↦ (A / α ^ 2) * Real.sinh (η / α))
      ((A / α ^ 2) * (Real.cosh (y / α) * (1 / α))) y :=
    ((((hasDerivAt_id y).div_const α).sinh).const_mul (A / α ^ 2))
  rw [partialSnd_def, hd.deriv]
  ring

/-- For every `0 < α`, `0 < L`, `0 < δ`, open neighborhood `Ω` of `(0, L) × {0}`, and `ν, A : ℝ`,
`helmholtzKernelShear α A` has nontrivial filtered velocity
`helmholtzWallFilter α (helmholtzKernelShear α A) (x, y) = y` (`≠ 0` off `y = 0`) and solves
`IsLerayAlphaBoundaryLayerOn α ν L δ Ω` with `V = 0` and `p = 0`. -/
theorem isLerayAlphaBoundaryLayerOn_helmholtzKernelShear {α L δ : ℝ} (hα : 0 < α)
    (hL : 0 < L) (hδ : 0 < δ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hwallΩ : Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω) (ν A : ℝ) :
    (∀ x y : ℝ, helmholtzWallFilter α (helmholtzKernelShear α A) (x, y) = y) ∧
      IsLerayAlphaBoundaryLayerOn α ν L δ Ω (helmholtzKernelShear α A) 0 0 := by
  have hW : ∀ x y : ℝ, helmholtzWallFilter α (helmholtzKernelShear α A) (x, y) = y :=
    fun x y ↦ by
      rw [helmholtzWallFilter_apply, helmholtzKernelShear_apply,
        partialSnd_two_helmholtzKernelShear α A]
      field_simp [hα.ne']
      ring
  have hW_fn : helmholtzWallFilter α (helmholtzKernelShear α A) = Prod.snd :=
    funext fun ⟨x, y⟩ ↦ hW x y
  have hcd : ContDiff ℝ ∞ (helmholtzKernelShear α A) :=
    contDiff_snd.add (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_snd.div_const α)))
  refine ⟨hW, ?_⟩
  rw [isLerayAlphaBoundaryLayerOn_iff]
  refine ⟨hL, hδ, hΩ, hwallΩ, hcd.contDiffOn, contDiff_const.contDiffOn,
    fun x _ ↦ by simp, ?_, ?_⟩
  · rintro ⟨x, y⟩ _
    have hUx : partialFst (helmholtzKernelShear α A) (x, y) = 0 :=
      partialFst_comp_snd (fun η ↦ η + A * Real.sinh (η / α)) (x, y)
    have hVy : partialSnd (0 : ℝ × ℝ → ℝ) (x, y) = 0 := partialSnd_const 0 (x, y)
    rw [hUx, hVy, add_zero]
  · rintro ⟨x, y⟩ _
    rw [hW_fn, partialFst_snd, partialSnd_snd]
    have hyy : partialSnd (partialSnd (Prod.snd : ℝ × ℝ → ℝ)) (x, y) = 0 := by
      rw [show partialSnd (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ 1 from funext partialSnd_snd,
        partialSnd_const]
    simp [hyy]

/-- **Steady counterexample to unconditioned PDE velocity and derivative caps**: for any `0 < L`,
`0 < δ`, `0 < α`, `ν : ℝ`, and any proposed real bound `B : ℝ` (including `B = C / α²`), there
exists a smooth steady solution `(U, 0, 0)` of `IsLerayAlphaBoundaryLayerOn α ν L δ Set.univ` with
nontrivial filtered velocity `W(x, y) = y` whose interior velocity at
`(L / 2, δ / 2) ∈ boundaryLayerRect L δ` and third wall-normal derivative at `(L / 2, 0)` both
strictly exceed `B`. -/
theorem exists_helmholtzKernelShear_exceeding_bound {L δ α : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hα : 0 < α) (ν B : ℝ) :
    ∃ U : ℝ × ℝ → ℝ,
      IsLerayAlphaBoundaryLayerOn α ν L δ Set.univ U 0 0 ∧
      (∀ x y : ℝ, helmholtzWallFilter α U (x, y) = y) ∧
      (L / 2, δ / 2) ∈ boundaryLayerRect L δ ∧
      B < |U (L / 2, δ / 2)| ∧
      B < |partialSnd (partialSnd (partialSnd U)) (L / 2, 0)| := by
  set s := Real.sinh (δ / 2 / α)
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  set M := max 0 B + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : B < M := lt_of_le_of_lt (le_max_right 0 B) (lt_add_one _)
  set A := M / s + α ^ 3 * M
  have hsol :=
    isLerayAlphaBoundaryLayerOn_helmholtzKernelShear hα hL hδ isOpen_univ (subset_univ _) ν A
  refine ⟨helmholtzKernelShear α A, hsol.2, hsol.1,
    mem_boundaryLayerRect.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
  · have hval : M < helmholtzKernelShear α A (L / 2, δ / 2) := by
      rw [helmholtzKernelShear_apply]
      have hAs : M ≤ A * s := by
        dsimp [A]
        rw [add_mul, div_mul_cancel₀ M hs_pos.ne']
        linarith [mul_pos (mul_pos (pow_pos hα 3) hM_pos) hs_pos]
      linarith
    exact hM_gt.trans (hval.trans_le (le_abs_self _))
  · have hval :
        M < partialSnd (partialSnd (partialSnd (helmholtzKernelShear α A))) (L / 2, 0) := by
      rw [partialSnd_three_helmholtzKernelShear α A]
      simp only [zero_div, Real.cosh_zero, mul_one]
      dsimp [A]
      rw [add_div, mul_div_cancel_left₀ M (pow_ne_zero 3 hα.ne')]
      linarith [show 0 < M / s / α ^ 3 by positivity]
    exact hM_gt.trans (hval.trans_le (le_abs_self _))

private lemma iterate_partialSnd_odd_sinh_div (α : ℝ) :
    ∀ m : ℕ, partialSnd^[2 * m + 1] (fun q : ℝ × ℝ ↦ Real.sinh (q.2 / α)) =
      fun q ↦ (1 / α) ^ (2 * m + 1) * Real.cosh (q.2 / α)
  | 0 => by
    simpa using partialSnd_sinh_div α
  | m + 1 => by
    have hstep : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
    rw [hstep, Function.iterate_add_apply, iterate_partialSnd_odd_sinh_div α m]
    have h1 : partialSnd (fun q : ℝ × ℝ ↦ (1 / α) ^ (2 * m + 1) * Real.cosh (q.2 / α)) =
        fun q ↦ (1 / α) ^ (2 * m + 2) * Real.sinh (q.2 / α) := by
      ext q
      have hc := partialSnd_const_smul ((1 / α) ^ (2 * m + 1))
        (fun p : ℝ × ℝ ↦ Real.cosh (p.2 / α)) q
      simp only [smul_eq_mul] at hc
      rw [hc, partialSnd_cosh_div α]
      ring
    have h2 : partialSnd (fun q : ℝ × ℝ ↦ (1 / α) ^ (2 * m + 2) * Real.sinh (q.2 / α)) =
        fun q ↦ (1 / α) ^ (2 + (2 * m + 1)) * Real.cosh (q.2 / α) := by
      ext q
      have hc := partialSnd_const_smul ((1 / α) ^ (2 * m + 2))
        (fun p : ℝ × ℝ ↦ Real.sinh (p.2 / α)) q
      simp only [smul_eq_mul] at hc
      rw [hc, partialSnd_sinh_div α]
      ring
    simpa [Function.iterate_succ_apply'] using (congrArg partialSnd h1).trans h2

/-- On the single fixed smooth solution `helmholtzKernelShear α 1` (`0 < α < 1`), the odd-order
wall-normal derivatives `|(partialSnd^[2m + 1] U)(x, 0)|` diverge to `+∞` as `m → ∞`. -/
theorem tendsto_abs_iterate_partialSnd_helmholtzKernelShear_atTop {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Tendsto (fun m : ℕ ↦ |(partialSnd^[2 * m + 1] (helmholtzKernelShear α 1)) (x, 0)|)
      atTop atTop := by
  have hge : ∀ m : ℕ,
      (1 / α) ^ (2 * m + 1) ≤ |(partialSnd^[2 * m + 1] (helmholtzKernelShear α 1)) (x, 0)| := by
    intro m
    rcases m with _ | m
    · simp only [Nat.mul_zero, zero_add, Function.iterate_one,
        partialSnd_helmholtzKernelShear α 1, zero_div, Real.cosh_zero, mul_one, pow_one]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)
    · have h2 : partialSnd (partialSnd (helmholtzKernelShear α 1)) =
          fun q ↦ (1 / α) ^ 2 * Real.sinh (q.2 / α) := by
        ext q
        rw [partialSnd_two_helmholtzKernelShear α 1]
        ring
      have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have hiter : (partialSnd^[2 * (m + 1) + 1] (helmholtzKernelShear α 1)) (x, 0) =
          (1 / α) ^ (2 * (m + 1) + 1) := by
        rw [hstep, Function.iterate_add_apply]
        have hbase : (partialSnd^[2] (helmholtzKernelShear α 1)) =
            fun q ↦ (1 / α) ^ 2 * Real.sinh (q.2 / α) := by
          simpa [Function.iterate_succ_apply'] using h2
        rw [hbase, iterate_partialSnd_apply,
          show (fun η ↦ (1 / α) ^ 2 * Real.sinh ((x, η).2 / α)) =
            fun η ↦ (1 / α) ^ 2 * Real.sinh (η / α) from rfl,
          iteratedDeriv_const_mul_field,
          ← iterate_partialSnd_apply (2 * m + 1) (fun q : ℝ × ℝ ↦ Real.sinh (q.2 / α)) x 0,
          iterate_partialSnd_odd_sinh_div α m]
        simp only [zero_div, Real.cosh_zero, mul_one]
        ring
      rw [hiter]
      exact le_abs_self _
  have hone_lt : 1 < 1 / α := one_lt_one_div hα hα1
  have hsub : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  exact tendsto_atTop_mono hge ((tendsto_pow_atTop_atTop_of_one_lt hone_lt).comp hsub)

/-- Unsteady Helmholtz-kernel finite-time blow-up velocity field
`U(t, x, y) = (T - t)⁻¹ sinh(y / α)` on `t ∈ (0, T)`. -/
noncomputable def unsteadyHelmholtzBlowup (T α t : ℝ) (q : ℝ × ℝ) : ℝ :=
  (T - t)⁻¹ * Real.sinh (q.2 / α)

/-- Definitional unfolding of `unsteadyHelmholtzBlowup`. -/
theorem unsteadyHelmholtzBlowup_def (T α t : ℝ) (q : ℝ × ℝ) :
    unsteadyHelmholtzBlowup T α t q = (T - t)⁻¹ * Real.sinh (q.2 / α) := rfl

@[simp, grind =]
theorem unsteadyHelmholtzBlowup_apply (T α t x y : ℝ) :
    unsteadyHelmholtzBlowup T α t (x, y) = (T - t)⁻¹ * Real.sinh (y / α) := rfl

/-- **Unsteady finite-time blow-up Helmholtz-kernel counterexample**: for `0 < T`, `0 < α`, and
`0 < ν`, `U(t, x, y) = (T - t)⁻¹ sinh(y / α)` with `V = 0` and `p = 0` is spatially `C^∞`,
satisfies no-slip `U(t, x, 0) = 0`, incompressibility `∂_x U + ∂_y V = 0`, and
`helmholtzWallFilter α (U t) ≡ 0` (hence solves the full unsteady Leray-$\alpha$ boundary-layer
momentum equation `∂_t W + U ∂_x W + V ∂_y W = ν ∂_{yy} W - p_x` identically), yet at every
interior point `(x, y) ∈ boundaryLayerRect L δ` (`0 < L`, `0 < δ`) one has
`U(t, x, y) → +∞` as `t → T⁻`. -/
theorem unsteadyHelmholtzBlowup_momentum_and_blowup {T α ν L δ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hν : 0 < ν) (hL : 0 < L) (hδ : 0 < δ) :
    0 < α ^ 2 * ν ∧
      (Set.Ioo 0 T).Nonempty ∧
      (∀ t ∈ Set.Ioo 0 T,
        ContDiff ℝ ∞ (unsteadyHelmholtzBlowup T α t) ∧
          (∀ x : ℝ, unsteadyHelmholtzBlowup T α t (x, 0) = 0) ∧
          (∀ q : ℝ × ℝ, partialFst (unsteadyHelmholtzBlowup T α t) q +
            partialSnd (0 : ℝ × ℝ → ℝ) q = 0)) ∧
      (∀ t : ℝ, ∀ q : ℝ × ℝ, helmholtzWallFilter α (unsteadyHelmholtzBlowup T α t) q = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ q : ℝ × ℝ,
        deriv (fun s ↦ helmholtzWallFilter α (unsteadyHelmholtzBlowup T α s) q) t +
          unsteadyHelmholtzBlowup T α t q *
            partialFst (helmholtzWallFilter α (unsteadyHelmholtzBlowup T α t)) q +
          (0 : ℝ × ℝ → ℝ) q *
            partialSnd (helmholtzWallFilter α (unsteadyHelmholtzBlowup T α t)) q =
          ν * partialSnd (partialSnd (helmholtzWallFilter α (unsteadyHelmholtzBlowup T α t))) q -
            deriv (0 : ℝ → ℝ) q.1) ∧
      ((boundaryLayerRect L δ).Nonempty ∧
        ∀ q ∈ boundaryLayerRect L δ,
          Tendsto (fun t ↦ unsteadyHelmholtzBlowup T α t q) (𝓝[<] T) atTop) := by
  have hfilter : ∀ t : ℝ, ∀ q : ℝ × ℝ,
      helmholtzWallFilter α (unsteadyHelmholtzBlowup T α t) q = 0 := by
    intro t ⟨x, y⟩
    have hsinh_yy : partialSnd (partialSnd (fun q : ℝ × ℝ ↦ Real.sinh (q.2 / α))) (x, y) =
        (1 / α ^ 2) * Real.sinh (y / α) := by
      rw [partialSnd_sinh_div α]
      have hc := partialSnd_const_smul (1 / α) (fun p : ℝ × ℝ ↦ Real.cosh (p.2 / α)) (x, y)
      simp only [smul_eq_mul] at hc
      rw [hc, partialSnd_cosh_div α]
      ring
    rw [show unsteadyHelmholtzBlowup T α t =
      fun p ↦ (T - t)⁻¹ * Real.sinh (p.2 / α) from rfl,
      helmholtzWallFilter_const_mul, helmholtzWallFilter_apply, hsinh_yy]
    field_simp [hα.ne']
    ring
  have hfilter_fn : ∀ t : ℝ, helmholtzWallFilter α (unsteadyHelmholtzBlowup T α t) = 0 :=
    fun t ↦ funext (hfilter t)
  refine ⟨by positivity, ⟨T / 2, by linarith, by linarith⟩, ?_, hfilter, ?_,
    boundaryLayerRect_nonempty hL hδ, ?_⟩
  · intro t _
    refine ⟨contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_snd.div_const α)),
      fun x ↦ by simp, fun ⟨x, y⟩ ↦ ?_⟩
    have hUx : partialFst (unsteadyHelmholtzBlowup T α t) (x, y) = 0 :=
      partialFst_comp_snd (fun η ↦ (T - t)⁻¹ * Real.sinh (η / α)) (x, y)
    have hVy : partialSnd (0 : ℝ × ℝ → ℝ) (x, y) = 0 := partialSnd_const 0 (x, y)
    rw [hUx, hVy, add_zero]
  · intro t _ q
    have htime : (fun s ↦ helmholtzWallFilter α (unsteadyHelmholtzBlowup T α s) q) =
        fun _ ↦ 0 := funext fun s ↦ hfilter s q
    rw [htime, hfilter_fn t]
    have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := deriv_const t (0 : ℝ)
    have hp0 : deriv (0 : ℝ → ℝ) q.1 = 0 := deriv_const q.1 (0 : ℝ)
    have hx0 : partialFst (0 : ℝ × ℝ → ℝ) q = 0 := partialFst_const 0 q
    have hy0 : partialSnd (0 : ℝ × ℝ → ℝ) q = 0 := partialSnd_const 0 q
    have hyy0 : partialSnd (partialSnd (0 : ℝ × ℝ → ℝ)) q = 0 := by
      have h1 : partialSnd (0 : ℝ × ℝ → ℝ) = 0 := funext (partialSnd_const 0)
      rw [h1]
      exact partialSnd_const 0 q
    rw [hd0, hx0, hy0, hyy0, hp0]
    ring
  · rintro ⟨x, y⟩ hq
    have hy_pos : 0 < y := (mem_boundaryLayerRect.mp hq).2.1
    have hsinh_pos : 0 < Real.sinh (y / α) := Real.sinh_pos_iff.mpr (by positivity)
    have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : ℝ ↦ T - t) T :=
          (continuous_const.sub continuous_id).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t (ht : t < T) ↦ sub_pos.mpr ht
    exact hsub.inv_tendsto_nhdsGT_zero.atTop_mul_const hsinh_pos

end KernelCounterexamples

end Papers.arxiv_2609_16442
