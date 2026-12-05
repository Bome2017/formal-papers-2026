module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2603_17477.ContinuousLLG
public import Papers.arxiv_2603_17477.ExactBenchmarks
public import Papers.arxiv_2603_17477.FractionalStepScheme

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Consistency, Nonlinear Error Evolution, and Fixed-Mesh Convergence for Stabilized LLG Schemes

This module establishes the non-perturbative consistency of the Helmholtz-stabilized exchange
operator $\Delta_h (I - \Delta t\,\Delta_h)^{-1}$ on periodic grids (`arXiv:2603.17477v1`), the
quantitative $\mathcal{O}(\Delta t + h^2)$ discrete-$L^2_h$ local truncation error bounds for the
explicit-$g$, implicit-$g$, and mixed Gauss–Seidel fractional-step schemes for the undamped
Landau–Lifshitz–Gilbert (LLG) equation, the exact nonlinear vector and discrete-$L^2_h$ energy
error identities and fixed-mesh discrete-Gronwall convergence estimate for the implicit stabilized
scheme, and the cell-centered bridge between the discrete 3D benchmark witness and the continuous
polynomial initial profile, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17477.samplePeriodicScalar1D`, `samplePeriodicMag1D`,
  `periodicFDLaplacian1D_samplePeriodicScalar1D`,
  `abs_periodicFDLaplacian1D_sample_sub_iteratedDeriv_two_le`,
  `abs_periodicFDLaplacian1D_sq_sample_le`, `norm_laplacian_helmholtz_sample_sub_deriv2_l2_le`:
  periodic grid sampling on `ZMod N`, centered stencil across wrap-around nodes, uniform discrete
  fourth-difference bound $|(\Delta_h^2 u_h)_i| \le M_4$, and unconditional discrete-$L^2_h$
  consistency $\|\Delta_h (I - \Delta t\,\Delta_h)^{-1} u_h - \partial_x^2 u\|_{L^2_h} \le
  M_4\,\Delta t + \frac{M_4}{12} h^2$ for all $\Delta t \ge 0$ and $N \ge 1$.
* `Papers.arxiv_2603_17477.explicitGStabilizedTruncation1D`, `implicitGStabilizedTruncation1D`,
  `mixedGSStabilizedTruncation1D`, `discreteMagL2Norm_explicitGStabilizedTruncation1D_le`,
  `discreteMagL2Norm_implicitGStabilizedTruncation1D_le`,
  `discreteMagL2Norm_mixedGSStabilizedTruncation1D_le`, `spinWaveMag1D_consistency_witness`:
  $\mathcal{O}(\Delta t + h^2)$ discrete-$L^2_h$ truncation bounds for all three stabilized
  schemes, instantiated jointly on `spinWaveMag1D`.
* `Papers.arxiv_2603_17477.implicitGStabilizedResidual`, `implicitGStabilized_error_diff_eq`,
  `implicitGStabilized_error_l2Sq_sub_eq`,
  `discreteMagL2Norm_gridLaplacianMag_gridHelmholtzMag_periodic1D_le`,
  `implicitGStabilized_fixedMesh_error_bound`, `implicitGStabilized_fixedMesh_spinWave_convergence`,
  `witness3DInitMag_eq_initMag3DPoly_cellCenter`:
  nonlinear error difference equation, exact discrete-$L^2_h$ energy error identity, fixed-mesh
  discrete-Gronwall convergence bound, `spinWaveMag1D` instantiation, and 3D cell-centered bridge.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`):
  Section 3.1 (lines 811–919), Section 3.2 (lines 1026–1040), Section 3.3
  (lines 1042–1066), and Section 4.3 (lines 1244–1255).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped BigOperators ContDiff InnerProductSpace Interval Matrix

/-! ### Part 1: Periodic Grid Sampling, Fourth-Difference Bounds & Resolvent Consistency -/

section PeriodicResolventConsistency

/-- Samples a scalar function `u : ℝ → ℝ` at the `N` uniform periodic grid nodes `i / N`
(`i : ZMod N`) on `[0, 1)`. -/
noncomputable def samplePeriodicScalar1D (N : ℕ) (u : ℝ → ℝ) (i : ZMod N) : ℝ :=
  u ((i.val : ℝ) / (N : ℝ))

/-- Definitional unfolding of `samplePeriodicScalar1D`. -/
theorem samplePeriodicScalar1D_def (N : ℕ) (u : ℝ → ℝ) :
    samplePeriodicScalar1D N u = fun i : ZMod N ↦ u ((i.val : ℝ) / (N : ℝ)) := rfl

/-- Pointwise evaluation of `samplePeriodicScalar1D`. -/
@[simp, grind =] theorem samplePeriodicScalar1D_apply (N : ℕ) (u : ℝ → ℝ) (i : ZMod N) :
    samplePeriodicScalar1D N u i = u ((i.val : ℝ) / (N : ℝ)) := rfl

/-- Samples a spacetime magnetization field `m` at time `t` on the periodic grid `ZMod N`. -/
noncomputable def samplePeriodicMag1D (N : ℕ) (m : ℝ → ℝ → MagVec) (t : ℝ) :
    GridMagField (ZMod N) :=
  fun i ↦ m ((i.val : ℝ) / (N : ℝ)) t

/-- Definitional unfolding of `samplePeriodicMag1D`. -/
theorem samplePeriodicMag1D_def (N : ℕ) (m : ℝ → ℝ → MagVec) (t : ℝ) :
    samplePeriodicMag1D N m t = fun i : ZMod N ↦ m ((i.val : ℝ) / (N : ℝ)) t := rfl

/-- Pointwise evaluation of `samplePeriodicMag1D`. -/
@[simp, grind =] theorem samplePeriodicMag1D_apply (N : ℕ) (m : ℝ → ℝ → MagVec) (t : ℝ)
    (i : ZMod N) : samplePeriodicMag1D N m t i = m ((i.val : ℝ) / (N : ℝ)) t := rfl

/-- Scalar component `c` of `samplePeriodicMag1D N m t` agrees with `samplePeriodicScalar1D`. -/
@[simp, grind =] theorem gridComp_samplePeriodicMag1D (N : ℕ) (m : ℝ → ℝ → MagVec) (t : ℝ)
    (c : Fin 3) : gridComp (samplePeriodicMag1D N m t) c =
      samplePeriodicScalar1D N (fun x ↦ m x t c) := rfl

private lemma periodic_shift_succ (N : ℕ) [NeZero N] {u : ℝ → ℝ}
    (hper : ∀ x : ℝ, u (x + 1) = u x) (i : ZMod N) :
    u (((i + 1).val : ℝ) / (N : ℝ)) = u ((i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hi_lt : i.val < N := ZMod.val_lt i
  have hi_cast : ((i.val : ℕ) : ZMod N) = i := ZMod.natCast_zmod_val i
  by_cases hlt : i.val + 1 < N
  · have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
      nth_rw 1 [← hi_cast]; rw [Nat.cast_add, Nat.cast_one]
    have hval : (i + 1).val = i.val + 1 := by rw [h1, ZMod.val_natCast_of_lt hlt]
    rw [hval, Nat.cast_add, Nat.cast_one, add_div]
  · have heqN : i.val + 1 = N := by omega
    have h1 : i + 1 = 0 := by
      calc i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
              nth_rw 1 [← hi_cast]; rw [Nat.cast_add, Nat.cast_one]
        _ = (N : ZMod N) := by rw [heqN]
        _ = 0 := ZMod.natCast_self N
    have harg : (i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 0 + 1 := by
      have hcast : (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heqN
      field_simp; linarith
    rw [h1, ZMod.val_zero, Nat.cast_zero, zero_div, harg, hper 0]

private lemma periodic_shift_pred (N : ℕ) [NeZero N] {u : ℝ → ℝ}
    (hper : ∀ x : ℝ, u (x + 1) = u x) (i : ZMod N) :
    u (((i - 1).val : ℝ) / (N : ℝ)) = u ((i.val : ℝ) / (N : ℝ) - 1 / (N : ℝ)) := by
  let v : ℝ → ℝ := fun x ↦ u (x - 1 / (N : ℝ))
  have hv_per : ∀ x : ℝ, v (x + 1) = v x := fun x ↦ by
    dsimp [v]; rw [show x + 1 - 1 / (N : ℝ) = (x - 1 / (N : ℝ)) + 1 by ring, hper]
  simpa only [v, sub_add_cancel, add_sub_cancel_right] using
    (periodic_shift_succ N hv_per (i - 1)).symm

/-- For any `1`-periodic function `u : ℝ → ℝ`, applying `periodicFDLaplacian1D N (1 / N)` to the
grid sample `samplePeriodicScalar1D N u` produces the exact centered second-difference quotient at
`x_i = i / N` across all interior and periodic wrap-around nodes. -/
theorem periodicFDLaplacian1D_samplePeriodicScalar1D (N : ℕ) [NeZero N] {u : ℝ → ℝ}
    (hper : ∀ x : ℝ, u (x + 1) = u x) (i : ZMod N) :
    (periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ samplePeriodicScalar1D N u) i =
      (u ((i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ)) - 2 * u ((i.val : ℝ) / (N : ℝ)) +
        u ((i.val : ℝ) / (N : ℝ) - 1 / (N : ℝ))) / (1 / (N : ℝ)) ^ 2 := by
  rw [periodicFDLaplacian1D_mulVec, samplePeriodicScalar1D_apply, samplePeriodicScalar1D_apply,
    samplePeriodicScalar1D_apply, periodic_shift_succ N hper i, periodic_shift_pred N hper i]

private lemma taylorWithinEval_one_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 2 f a) :
    taylorWithinEval f 1 (Set.uIcc a x) a x = f a + iteratedDeriv 1 f a * (x - a) := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 1, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
    inv_one, mul_one, hid 0 (by omega), hid 1 (by omega), iteratedDeriv_zero]
  ring

/-- Uniform second-difference quotient bound via first-order Lagrange Taylor remainder: if `f` is
`C²` on `[a - h, a + h]` with `0 < h` and `|f''| ≤ K`, then
`|(f(a + h) - 2 f(a) + f(a - h)) / h²| ≤ K`. -/
theorem abs_secondDiff_le_of_iteratedDeriv_two_le {f : ℝ → ℝ} {a h K : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 2 f (Set.Icc (a - h) (a + h)))
    (hK : ∀ z ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 2 f z| ≤ K) :
    |(f (a + h) - 2 * f a + f (a - h)) / h ^ 2| ≤ K := by
  have hfa : ContDiffAt ℝ 2 f a := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc a (a + h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc a (a - h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : a ≠ a + h := by linarith
  have hne_m : a ≠ a - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne_p
    (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne_m
    (hf.mono hsub_m)
  rw [taylorWithinEval_one_eq_sum hne_p hfa] at hξ₁
  rw [taylorWithinEval_one_eq_sum hne_m hfa] at hξ₂
  have hξ₁_le : |iteratedDeriv 2 f ξ₁| ≤ K := hK ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hξ₂_le : |iteratedDeriv 2 f ξ₂| ≤ K := hK ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hh_ne : h ≠ 0 := hh.ne'
  have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have hrem1 : f (a + h) - (f a + iteratedDeriv 1 f a * h) = iteratedDeriv 2 f ξ₁ * h ^ 2 / 2 := by
    simpa only [add_sub_cancel_left, hfac] using hξ₁
  have hrem2 : f (a - h) - (f a - iteratedDeriv 1 f a * h) = iteratedDeriv 2 f ξ₂ * h ^ 2 / 2 := by
    rw [show (a - h) - a = -h by ring, hfac] at hξ₂; linarith [show (-h) ^ (1 + 1) = h ^ 2 by ring]
  have hquot : (f (a + h) - 2 * f a + f (a - h)) / h ^ 2 =
      (iteratedDeriv 2 f ξ₁ + iteratedDeriv 2 f ξ₂) / 2 := by
    rw [show f (a + h) - 2 * f a + f (a - h) =
      (iteratedDeriv 2 f ξ₁ + iteratedDeriv 2 f ξ₂) * h ^ 2 / 2 by linarith]; field_simp
  rw [hquot, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (iteratedDeriv 2 f ξ₁) (iteratedDeriv 2 f ξ₂)]

/-- Pointwise second-order consistency of `periodicFDLaplacian1D` on `1`-periodic `C⁴` functions:
`|(Δ_h u_h)_i - u''(i / N)| ≤ (M₄ / 12) * (1 / N)²`. -/
theorem abs_periodicFDLaplacian1D_sample_sub_iteratedDeriv_two_le (N : ℕ) [NeZero N]
    {u : ℝ → ℝ} {M₄ : ℝ} (hper : ∀ x : ℝ, u (x + 1) = u x) (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ x : ℝ, |iteratedDeriv 4 u x| ≤ M₄) (i : ZMod N) :
    |(periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ samplePeriodicScalar1D N u) i -
        iteratedDeriv 2 u ((i.val : ℝ) / (N : ℝ))| ≤
      (M₄ / 12) * (1 / (N : ℝ)) ^ 2 := by
  have hh_pos : 0 < (1 / (N : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [periodicFDLaplacian1D_samplePeriodicScalar1D N hper i]
  exact NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh_pos hu.contDiffOn
    fun t _ ↦ hM₄ t

private lemma contDiff_two_iteratedDeriv_two {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    ContDiff ℝ 2 (iteratedDeriv 2 u) := by
  rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) by norm_num, contDiff_nat_iff_iteratedDeriv]
  have heq : ∀ m : ℕ, iteratedDeriv m (iteratedDeriv 2 u) = iteratedDeriv (m + 2) u := fun m ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [heq m]; exact hu.continuous_iteratedDeriv (m + 2) (by exact_mod_cast (by omega : m + 2 ≤ 4))
  · rw [heq m]; exact hu.differentiable_iteratedDeriv (m + 2)
      (by exact_mod_cast (by omega : m + 2 < 4))

/-- Pointwise discrete biharmonic bound on `1`-periodic `C⁴` functions:
`|(Δ_h (Δ_h u_h))_i| ≤ M₄` whenever `∀ x, |u⁽⁴⁾(x)| ≤ M₄`. -/
theorem abs_periodicFDLaplacian1D_sq_sample_le (N : ℕ) [NeZero N]
    {u : ℝ → ℝ} {M₄ : ℝ} (hper : ∀ x : ℝ, u (x + 1) = u x) (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ x : ℝ, |iteratedDeriv 4 u x| ≤ M₄) (i : ZMod N) :
    |(periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ
        (periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ samplePeriodicScalar1D N u)) i| ≤ M₄ := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let g : ℝ → ℝ := fun x ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2
  have hg_per : ∀ x : ℝ, g (x + 1) = g x := fun x ↦ by
    dsimp [g]
    rw [show x + 1 + h = (x + h) + 1 by ring, show x + 1 - h = (x - h) + 1 by ring,
      hper (x + h), hper x, hper (x - h)]
  have hsample_g : periodicFDLaplacian1D N h *ᵥ samplePeriodicScalar1D N u =
      samplePeriodicScalar1D N g :=
    funext fun j ↦ periodicFDLaplacian1D_samplePeriodicScalar1D N hper j
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu_add : ContDiff ℝ 2 (fun x ↦ u (x + h)) := hu2.comp (contDiff_id.add contDiff_const)
  have hu_sub : ContDiff ℝ 2 (fun x ↦ u (x - h)) := hu2.comp (contDiff_id.sub contDiff_const)
  have hg_cd : ContDiff ℝ 2 g :=
    ((hu_add.sub (contDiff_const.mul hu2)).add hu_sub).div_const (h ^ 2)
  have hu''_cd : ContDiff ℝ 2 (iteratedDeriv 2 u) := contDiff_two_iteratedDeriv_two hu
  have hg_deriv2 : ∀ z : ℝ, |iteratedDeriv 2 g z| ≤ M₄ := fun z ↦ by
    have hg''_eq : iteratedDeriv 2 g z =
        (iteratedDeriv 2 u (z + h) - 2 * iteratedDeriv 2 u z +
          iteratedDeriv 2 u (z - h)) / h ^ 2 := by
      dsimp [g]
      rw [iteratedDeriv_div_const,
        iteratedDeriv_fun_add ((hu_add.sub (contDiff_const.mul hu2)).contDiffAt) hu_sub.contDiffAt,
        iteratedDeriv_fun_sub hu_add.contDiffAt (contDiff_const.mul hu2).contDiffAt,
        iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]
    rw [hg''_eq]
    refine abs_secondDiff_le_of_iteratedDeriv_two_le hh_pos hu''_cd.contDiffOn fun w _ ↦ ?_
    have h4 : iteratedDeriv 2 (iteratedDeriv 2 u) w = iteratedDeriv 4 u w := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rw [h4]; exact hM₄ w
  change |(periodicFDLaplacian1D N h *ᵥ (periodicFDLaplacian1D N h *ᵥ samplePeriodicScalar1D N u))
      i| ≤ M₄
  rw [hsample_g, periodicFDLaplacian1D_samplePeriodicScalar1D N hg_per i]
  exact abs_secondDiff_le_of_iteratedDeriv_two_le hh_pos hg_cd.contDiffOn fun z _ ↦ hg_deriv2 z

private lemma norm_discreteL2_periodic_le_of_abs_le (N : ℕ) [NeZero N]
    [Fact (0 < (1 / (N : ℝ)))] {v : ZMod N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : ZMod N, |v i| ≤ B) :
    ‖(⟨v⟩ : NumericalAnalysis.DiscreteL2Space (ZMod N) (1 / (N : ℝ)))‖ ≤ B := by
  let u : NumericalAnalysis.DiscreteL2Space (ZMod N) (1 / (N : ℝ)) := ⟨v⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : ‖u‖ ^ 2 ≤ B ^ 2 := by
    rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
    have hsum : (∑ i : ZMod N, (u i) ^ 2) ≤ (N : ℝ) * B ^ 2 := by
      calc (∑ i : ZMod N, (u i) ^ 2)
          ≤ ∑ _ : ZMod N, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hv i
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
        _ = (Fintype.card (ZMod N) : ℝ) * B ^ 2 := by simp
        _ = (N : ℝ) * B ^ 2 := by rw [ZMod.card N]
    calc (1 / (N : ℝ)) * ∑ i : ZMod N, (u i) ^ 2
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B ^ 2 := by field_simp
  exact (sq_le_sq₀ (norm_nonneg u) hB).mp hsq

/-- **Unconditional non-perturbative discrete-$L^2_h$ consistency of `Δ_h (I - dt Δ_h)⁻¹`**:
for every `N ≥ 1`, `0 ≤ dt`, and `1`-periodic `C⁴` function `u : ℝ → ℝ` with `|u⁽⁴⁾| ≤ M₄`, the
discrete-$L^2_h$ error (`h = 1 / N`) between `Δ_h (I - dt Δ_h)⁻¹ u_h` and `u''` is bounded by
`M₄ * dt + (M₄ / 12) * (1 / N)²`, with zero smallness restriction on `dt / h²`. -/
theorem norm_laplacian_helmholtz_sample_sub_deriv2_l2_le (N : ℕ) [NeZero N]
    {u : ℝ → ℝ} {M₄ dt : ℝ} (hper : ∀ x : ℝ, u (x + 1) = u x) (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ x : ℝ, |iteratedDeriv 4 u x| ≤ M₄) (hdt : 0 ≤ dt) :
    Real.sqrt ((1 / (N : ℝ)) * ∑ i : ZMod N,
        ((periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ
            helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
              (samplePeriodicScalar1D N u)) i -
          iteratedDeriv 2 u ((i.val : ℝ) / (N : ℝ))) ^ 2) ≤
      M₄ * dt + (M₄ / 12) * (1 / (N : ℝ)) ^ 2 := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let _ : Fact (0 < h) := ⟨hh_pos⟩
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ 0)
  let Δh := periodicFDLaplacian1D N h
  have hL : IsNegSemidefLaplacian Δh := isNegSemidefLaplacian_periodicFDLaplacian1D N h
  let uL2 : NumericalAnalysis.DiscreteL2Space (ZMod N) h := ⟨samplePeriodicScalar1D N u⟩
  let d2L2 : NumericalAnalysis.DiscreteL2Space (ZMod N) h :=
    ⟨fun i : ZMod N ↦ iteratedDeriv 2 u ((i.val : ℝ) / (N : ℝ))⟩
  let errL2 : NumericalAnalysis.DiscreteL2Space (ZMod N) h :=
    laplacianApplyL2 h Δh (helmholtzSolveL2 h Δh dt uL2) - d2L2
  have hnorm_eq : Real.sqrt (h * ∑ i : ZMod N,
      ((Δh *ᵥ helmholtzSolve Δh dt (samplePeriodicScalar1D N u)) i -
        iteratedDeriv 2 u ((i.val : ℝ) / (N : ℝ))) ^ 2) = ‖errL2‖ := by
    have hsq : ‖errL2‖ ^ 2 = h * ∑ i : ZMod N,
        ((Δh *ᵥ helmholtzSolve Δh dt (samplePeriodicScalar1D N u)) i -
          iteratedDeriv 2 u ((i.val : ℝ) / (N : ℝ))) ^ 2 := by
      rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
      rfl
    rw [← hsq, Real.sqrt_sq (norm_nonneg errL2)]
  rw [hnorm_eq]
  have hsplit : errL2 =
      (laplacianApplyL2 h Δh (helmholtzSolveL2 h Δh dt uL2) - laplacianApplyL2 h Δh uL2) +
        (laplacianApplyL2 h Δh uL2 - d2L2) :=
    (sub_add_sub_cancel _ _ _).symm
  have h1 : ‖laplacianApplyL2 h Δh (helmholtzSolveL2 h Δh dt uL2) - laplacianApplyL2 h Δh uL2‖ ≤
      M₄ * dt := by
    have hdef := norm_laplacian_helmholtzSolveL2_sub_laplacian_le hL hdt uL2
    have hsq_le : ‖laplacianApplyL2 h Δh (laplacianApplyL2 h Δh uL2)‖ ≤ M₄ :=
      norm_discreteL2_periodic_le_of_abs_le N hM₄_nn fun i ↦
        abs_periodicFDLaplacian1D_sq_sample_le N hper hu hM₄ i
    calc ‖laplacianApplyL2 h Δh (helmholtzSolveL2 h Δh dt uL2) - laplacianApplyL2 h Δh uL2‖
        ≤ dt * ‖laplacianApplyL2 h Δh (laplacianApplyL2 h Δh uL2)‖ := hdef
      _ ≤ dt * M₄ := mul_le_mul_of_nonneg_left hsq_le hdt
      _ = M₄ * dt := mul_comm dt M₄
  have h2 : ‖laplacianApplyL2 h Δh uL2 - d2L2‖ ≤ (M₄ / 12) * h ^ 2 :=
    norm_discreteL2_periodic_le_of_abs_le N (by positivity) fun i ↦
      abs_periodicFDLaplacian1D_sample_sub_iteratedDeriv_two_le N hper hu hM₄ i
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end PeriodicResolventConsistency

/-! ### Part 2: `O(dt + h²)` Consistency of the Stabilized Schemes & Spin-Wave Witness -/

section StabilizedConsistency

/-- Local truncation error grid field on `ZMod N` (`h = 1 / N`) for the explicit-`g`
Helmholtz-stabilized Crank–Nicolson scheme (`g = (I - dt Δ_h)⁻¹ m(t)`). -/
noncomputable def explicitGStabilizedTruncation1D (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) : GridMagField (ZMod N) :=
  fun i ↦ (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
    magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
      (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
        (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
          (samplePeriodicMag1D N m t)) i)

/-- Definitional unfolding of `explicitGStabilizedTruncation1D`. -/
theorem explicitGStabilizedTruncation1D_def (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) :
    explicitGStabilizedTruncation1D N dt m t = fun i ↦
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
          (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
            (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
              (samplePeriodicMag1D N m t)) i) := rfl

/-- Pointwise evaluation of `explicitGStabilizedTruncation1D`. -/
@[simp, grind =]
theorem explicitGStabilizedTruncation1D_apply (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) (i : ZMod N) :
    explicitGStabilizedTruncation1D N dt m t i =
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
          (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
            (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
              (samplePeriodicMag1D N m t)) i) := rfl

/-- Local truncation error grid field on `ZMod N` (`h = 1 / N`) for the implicit-`g`
Helmholtz-stabilized Crank–Nicolson scheme (`g = (I - dt Δ_h)⁻¹ m(t + dt)`). -/
noncomputable def implicitGStabilizedTruncation1D (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) : GridMagField (ZMod N) :=
  fun i ↦ (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
    magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
      (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
        (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
          (samplePeriodicMag1D N m (t + dt))) i)

/-- Definitional unfolding of `implicitGStabilizedTruncation1D`. -/
theorem implicitGStabilizedTruncation1D_def (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) :
    implicitGStabilizedTruncation1D N dt m t = fun i ↦
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
          (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
            (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
              (samplePeriodicMag1D N m (t + dt))) i) := rfl

/-- Pointwise evaluation of `implicitGStabilizedTruncation1D`. -/
@[simp, grind =]
theorem implicitGStabilizedTruncation1D_apply (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) (i : ZMod N) :
    implicitGStabilizedTruncation1D N dt m t i =
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
          (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
            (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
              (samplePeriodicMag1D N m (t + dt))) i) := rfl

/-- Local truncation error grid field on `ZMod N` (`h = 1 / N`) for the mixed Gauss–Seidel
Helmholtz-stabilized scheme evaluating `(g₁(t + dt), g₂(t + dt), g₃(t))`. -/
noncomputable def mixedGSStabilizedTruncation1D (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) : GridMagField (ZMod N) :=
  fun i ↦ (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
    magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
      (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
        (ofGridComp
          (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
            (gridComp (samplePeriodicMag1D N m (t + dt)) 0))
          (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
            (gridComp (samplePeriodicMag1D N m (t + dt)) 1))
          (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
            (gridComp (samplePeriodicMag1D N m t) 2))) i)

/-- Definitional unfolding of `mixedGSStabilizedTruncation1D`. -/
theorem mixedGSStabilizedTruncation1D_def (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) :
    mixedGSStabilizedTruncation1D N dt m t = fun i ↦
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
          (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
            (ofGridComp
              (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
                (gridComp (samplePeriodicMag1D N m (t + dt)) 0))
              (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
                (gridComp (samplePeriodicMag1D N m (t + dt)) 1))
              (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
                (gridComp (samplePeriodicMag1D N m t) 2))) i) := rfl

/-- Pointwise evaluation of `mixedGSStabilizedTruncation1D`. -/
@[simp, grind =]
theorem mixedGSStabilizedTruncation1D_apply (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) (i : ZMod N) :
    mixedGSStabilizedTruncation1D N dt m t i =
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) • (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i))
          (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
            (ofGridComp
              (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
                (gridComp (samplePeriodicMag1D N m (t + dt)) 0))
              (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
                (gridComp (samplePeriodicMag1D N m (t + dt)) 1))
              (helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
                (gridComp (samplePeriodicMag1D N m t) 2))) i) := rfl

private lemma abs_magVec_coord_le (v : MagVec) (c : Fin 3) : |v c| ≤ ‖v‖ := by
  have hsq : v c ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_magVec]; fin_cases c <;> dsimp <;>
      linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg v))

private lemma norm_magVec_le_sqrt_three {v : MagVec} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ c : Fin 3, |v c| ≤ r) : ‖v‖ ≤ Real.sqrt 3 * r := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 3 * r) ^ 2 := by
    rw [norm_sq_magVec, mul_pow, Real.sq_sqrt (by norm_num)]
    have h0 := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hv 0)
    have h1 := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hv 1)
    have h2 := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hv 2)
    rw [sq_abs] at h0 h1 h2; linarith
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hsq

private lemma deriv_magVec_coord {f : ℝ → MagVec} (hf : Differentiable ℝ f) (z : ℝ) (c : Fin 3) :
    deriv (fun y ↦ f y c) z = deriv f z c := by
  have hc : HasDerivAt (fun y ↦ f y c) (deriv f z c) z := by
    simpa [Function.comp_def] using
      (PiLp.hasFDerivAt_apply 2 (f z) c).comp_hasDerivAt z (hf z).hasDerivAt
  exact hc.deriv

private lemma iteratedDeriv_magVec_coord_exact (k : ℕ) {f : ℝ → MagVec} (hf : ContDiff ℝ k f)
    (z : ℝ) (c : Fin 3) :
    iteratedDeriv k (fun y ↦ f y c) z = iteratedDeriv k f z c := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hfn : iteratedDeriv k (fun y ↦ f y c) = fun y ↦ iteratedDeriv k f y c :=
      funext fun y ↦ ih hfk y
    have hdiff : Differentiable ℝ (iteratedDeriv k f) := hf.differentiable_iteratedDeriv' k
    rw [iteratedDeriv_succ, hfn, deriv_magVec_coord hdiff z c, ← iteratedDeriv_succ]

private lemma iteratedDeriv_magVec_coord (k : ℕ) {n : WithTop ℕ∞} {f : ℝ → MagVec}
    (hf : ContDiff ℝ n f) (hk : (k : WithTop ℕ∞) ≤ n) (z : ℝ) (c : Fin 3) :
    iteratedDeriv k (fun y ↦ f y c) z = iteratedDeriv k f z c :=
  iteratedDeriv_magVec_coord_exact k (hf.of_le hk) z c

private lemma contDiff_magVec_coord {k : WithTop ℕ∞} {f : ℝ → MagVec} (hf : ContDiff ℝ k f)
    (c : Fin 3) : ContDiff ℝ k (fun y ↦ f y c) :=
  (contDiff_piLp 2).mp hf c

private lemma hasDerivAt_of_isUndampedLLGSolutionOn_real {m : ℝ → ℝ → MagVec}
    (hsol : IsUndampedLLGSolutionOn Set.univ m) (x s : ℝ) :
    HasDerivAt (fun τ ↦ m x τ)
      (-magCross (m x s) (iteratedDeriv 2 (fun y ↦ m y s) x)) s := by
  have hd := ((isUndampedLLGSolutionOn_def Set.univ m).mp hsol) x trivial s
  rwa [InnerProductSpace.laplacian_eq_iteratedDeriv_real] at hd

private lemma half_smul_add_magVec (u v : MagVec) :
    (1 / 2 : ℝ) • (u + v) = v + (1 / 2 : ℝ) • (u - v) := by
  ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma magVec_trunc_split {d p c r1 r2 : MagVec} (hp : p = -c) :
    d + (c + r1 + r2) = (d - p) + r1 + r2 := by
  subst hp; ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring

private lemma discreteMagL2Norm_periodic_le_of_norm_le (N : ℕ) [NeZero N]
    {v : GridMagField (ZMod N)} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i : ZMod N, ‖v i‖ ≤ B) :
    discreteMagL2Norm (1 / (N : ℝ)) v ≤ B := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : discreteMagL2Sq (1 / (N : ℝ)) v ≤ B ^ 2 := by
    rw [discreteMagL2Sq_def]
    have hsum : (∑ i : ZMod N, ‖v i‖ ^ 2) ≤ (N : ℝ) * B ^ 2 := by
      calc (∑ i : ZMod N, ‖v i‖ ^ 2)
          ≤ ∑ _ : ZMod N, B ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) hB).mpr (hv i)
        _ = (Fintype.card (ZMod N) : ℝ) * B ^ 2 := by simp
        _ = (N : ℝ) * B ^ 2 := by rw [ZMod.card N]
    calc (1 / (N : ℝ)) * ∑ i : ZMod N, ‖v i‖ ^ 2
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B ^ 2 := by field_simp
  rw [discreteMagL2Norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hB)

private lemma discreteMagL2Norm_pointwise_mul_le {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w)
    {u v : GridMagField ι} {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ i : ι, ‖u i‖ ≤ C * ‖v i‖) :
    discreteMagL2Norm w u ≤ C * discreteMagL2Norm w v := by
  have hsq : discreteMagL2Sq w u ≤ (C * discreteMagL2Norm w v) ^ 2 := by
    rw [mul_pow, sq_discreteMagL2Norm hw v, discreteMagL2Sq_def, discreteMagL2Sq_def]
    have hsum : (∑ i : ι, ‖u i‖ ^ 2) ≤ C ^ 2 * ∑ i : ι, ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hpt i)
      rwa [mul_pow] at hi
    calc w * ∑ i : ι, ‖u i‖ ^ 2
        ≤ w * (C ^ 2 * ∑ i : ι, ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_left hsum hw
      _ = C ^ 2 * (w * ∑ i : ι, ‖v i‖ ^ 2) := by ring
  rw [discreteMagL2Norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg hC (discreteMagL2Norm_nonneg _ _)))

private lemma norm_forwardDiff_sub_deriv_le {f : ℝ → MagVec} {t dt M_tt : ℝ}
    (hdt : 0 < dt) (hf : ContDiff ℝ 2 f) (hM_tt : ∀ s, ‖iteratedDeriv 2 f s‖ ≤ M_tt) :
    ‖(1 / dt) • (f (t + dt) - f t) - deriv f t‖ ≤ Real.sqrt 3 * (M_tt / 2) * dt := by
  have hM_nn : 0 ≤ M_tt := (norm_nonneg _).trans (hM_tt t)
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hdiff_f : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcoord : ∀ c : Fin 3,
      |((1 / dt) • (f (t + dt) - f t) - deriv f t) c| ≤ (M_tt / 2) * dt := fun c ↦ by
    let fc : ℝ → ℝ := fun s ↦ f s c
    have hfc_cd : ContDiff ℝ 2 fc := contDiff_magVec_coord hf c
    have hne : t ≠ t + dt := by linarith
    obtain ⟨ξ, _, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
      hfc_cd.contDiffOn
    rw [taylorWithinEval_one_eq_sum hne hfc_cd.contDiffAt] at hξ
    have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have h1 : iteratedDeriv 1 fc t = deriv f t c := by
      rw [iteratedDeriv_one, deriv_magVec_coord hdiff_f t c]
    have hrem : fc (t + dt) - (fc t + deriv f t c * dt) =
        iteratedDeriv 2 fc ξ * dt ^ 2 / 2 := by
      simpa only [add_sub_cancel_left, hfac, h1] using hξ
    have hquot : ((1 / dt) • (f (t + dt) - f t) - deriv f t) c =
        iteratedDeriv 2 fc ξ * dt / 2 := by
      change (1 / dt) * (fc (t + dt) - fc t) - deriv f t c = iteratedDeriv 2 fc ξ * dt / 2
      field_simp; linarith
    have hξ_le : |iteratedDeriv 2 fc ξ| ≤ M_tt := by
      rw [iteratedDeriv_magVec_coord 2 hf le_rfl ξ c]
      exact (abs_magVec_coord_le _ c).trans (hM_tt ξ)
    rw [hquot, abs_div, abs_mul, abs_of_pos hdt, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |iteratedDeriv 2 fc ξ| * dt / 2 ≤ M_tt * dt / 2 := by gcongr
      _ = (M_tt / 2) * dt := by ring
  exact (norm_magVec_le_sqrt_three (by positivity) hcoord).trans_eq (by ring)

private lemma norm_le_of_isUndampedLLGSolutionOn_real {m : ℝ → ℝ → MagVec} {B_m : ℝ}
    (hsol : IsUndampedLLGSolutionOn Set.univ m) (hB_m : ∀ x, ‖m x 0‖ ≤ B_m) (x s : ℝ) :
    ‖m x s‖ ≤ B_m := by
  rw [norm_eq_of_isUndampedLLGSolutionOn hsol x trivial s]; exact hB_m x

private lemma norm_time_diff_undampedLLG_le {m : ℝ → ℝ → MagVec} {B_m B_xx x t dt : ℝ}
    (hsol : IsUndampedLLGSolutionOn Set.univ m) (hdt : 0 < dt)
    (hB_m : ∀ z, ‖m z 0‖ ≤ B_m)
    (hB_xx : ∀ z s, ‖iteratedDeriv 2 (fun y ↦ m y s) z‖ ≤ B_xx) :
    ‖m x (t + dt) - m x t‖ ≤ (B_m * B_xx) * dt := by
  have hBm_nn : 0 ≤ B_m := (norm_nonneg _).trans (hB_m 0)
  have hd : ∀ s ∈ Set.Icc t (t + dt),
      HasDerivWithinAt (fun τ ↦ m x τ)
        (-magCross (m x s) (iteratedDeriv 2 (fun y ↦ m y s) x)) (Set.Icc t (t + dt)) s :=
    fun s _ ↦ (hasDerivAt_of_isUndampedLLGSolutionOn_real hsol x s).hasDerivWithinAt
  have hbnd : ∀ s ∈ Set.Ico t (t + dt),
      ‖-magCross (m x s) (iteratedDeriv 2 (fun y ↦ m y s) x)‖ ≤ B_m * B_xx := fun s _ ↦ by
    rw [norm_neg]
    exact (norm_magCross_le _ _).trans (mul_le_mul
      (norm_le_of_isUndampedLLGSolutionOn_real hsol hB_m x s) (hB_xx x s) (norm_nonneg _) hBm_nn)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hd hbnd (t + dt) ⟨by linarith, le_rfl⟩
  rwa [add_sub_cancel_left] at hseg

private lemma discreteMagL2Norm_fun_add_le {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w)
    (u v : GridMagField ι) :
    discreteMagL2Norm w (fun i ↦ u i + v i) ≤ discreteMagL2Norm w u + discreteMagL2Norm w v := by
  have hexp : discreteMagL2Sq w (fun i ↦ u i + v i) =
      discreteMagL2Sq w u + 2 * discreteMagInner w u v + discreteMagL2Sq w v := by
    simp only [discreteMagL2Sq_def, discreteMagInner_def]
    have hsum : (∑ i : ι, ‖u i + v i‖ ^ 2) =
        ∑ i : ι, (‖u i‖ ^ 2 + 2 * ⟪u i, v i⟫_ℝ + ‖v i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_add_sq_real]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcs := (le_abs_self _).trans (abs_discreteMagInner_le hw u v)
  have hsq : discreteMagL2Norm w (fun i ↦ u i + v i) ^ 2 ≤
      (discreteMagL2Norm w u + discreteMagL2Norm w v) ^ 2 := by
    rw [sq_discreteMagL2Norm hw, hexp, ← sq_discreteMagL2Norm hw u, ← sq_discreteMagL2Norm hw v]
    nlinarith
  exact (sq_le_sq₀ (discreteMagL2Norm_nonneg w _)
    (add_nonneg (discreteMagL2Norm_nonneg w u) (discreteMagL2Norm_nonneg w v))).mp hsq

private lemma discreteMagL2Norm_stabilizedTruncation_master (N : ℕ) [NeZero N]
    {m : ℝ → ℝ → MagVec} (hsol : IsUndampedLLGSolutionOn Set.univ m)
    (hm_t : ∀ x, ContDiff ℝ 2 (fun s ↦ m x s))
    {B_m B_xx M_tt dt t E_G : ℝ} (hdt : 0 < dt)
    (hB_m : ∀ x, ‖m x 0‖ ≤ B_m)
    (hB_xx : ∀ x s, ‖iteratedDeriv 2 (fun y ↦ m y s) x‖ ≤ B_xx)
    (hM_tt : ∀ x s, ‖iteratedDeriv 2 (fun τ ↦ m x τ) s‖ ≤ M_tt)
    (G : GridMagField (ZMod N))
    (hG : discreteMagL2Norm (1 / (N : ℝ))
      (fun i : ZMod N ↦ G i - iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))) ≤ E_G) :
    discreteMagL2Norm (1 / (N : ℝ))
        (fun i ↦ (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
          magCross ((1 / 2 : ℝ) •
            (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i)) (G i)) ≤
      (Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2) * dt + B_m * E_G := by
  have hh_nn : 0 ≤ (1 / (N : ℝ)) := (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).le
  have hBm_nn : 0 ≤ B_m := (norm_nonneg _).trans (hB_m 0)
  have hBxx_nn : 0 ≤ B_xx := (norm_nonneg _).trans (hB_xx 0 0)
  have hMtt_nn : 0 ≤ M_tt := (norm_nonneg _).trans (hM_tt 0 0)
  let R_time : GridMagField (ZMod N) := fun i ↦
    (1 / dt) • (m ((i.val : ℝ) / (N : ℝ)) (t + dt) - m ((i.val : ℝ) / (N : ℝ)) t) -
      deriv (fun s ↦ m ((i.val : ℝ) / (N : ℝ)) s) t
  let R_avg : GridMagField (ZMod N) := fun i ↦
    magCross ((1 / 2 : ℝ) • (m ((i.val : ℝ) / (N : ℝ)) (t + dt) - m ((i.val : ℝ) / (N : ℝ)) t))
      (iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ)))
  let R_lap : GridMagField (ZMod N) := fun i ↦
    magCross ((1 / 2 : ℝ) • (m ((i.val : ℝ) / (N : ℝ)) (t + dt) + m ((i.val : ℝ) / (N : ℝ)) t))
      (G i - iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ)))
  have htau_eq : (fun i : ZMod N ↦
      (1 / dt) • (samplePeriodicMag1D N m (t + dt) i - samplePeriodicMag1D N m t i) +
        magCross ((1 / 2 : ℝ) •
          (samplePeriodicMag1D N m (t + dt) i + samplePeriodicMag1D N m t i)) (G i)) =
      fun i ↦ (R_time i + R_avg i) + R_lap i := funext fun i ↦ by
    rw [samplePeriodicMag1D_apply, samplePeriodicMag1D_apply]
    have hpde := (hasDerivAt_of_isUndampedLLGSolutionOn_real hsol ((i.val : ℝ) / (N : ℝ)) t).deriv
    have hcross : magCross ((1 / 2 : ℝ) •
          (m ((i.val : ℝ) / (N : ℝ)) (t + dt) + m ((i.val : ℝ) / (N : ℝ)) t)) (G i) =
        magCross (m ((i.val : ℝ) / (N : ℝ)) t)
          (iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))) + R_avg i + R_lap i := by
      dsimp only [R_avg, R_lap]
      rw [← magCross_add_left, ← half_smul_add_magVec, ← magCross_add_right, add_sub_cancel]
    exact (congrArg _ hcross).trans (magVec_trunc_split hpde)
  have h1 : discreteMagL2Norm (1 / (N : ℝ)) R_time ≤ Real.sqrt 3 * (M_tt / 2) * dt :=
    discreteMagL2Norm_periodic_le_of_norm_le N (by positivity) fun i ↦
      norm_forwardDiff_sub_deriv_le hdt (hm_t _) (hM_tt _)
  have h2 : discreteMagL2Norm (1 / (N : ℝ)) R_avg ≤ ((1 / 2) * B_m * B_xx ^ 2) * dt := by
    refine discreteMagL2Norm_periodic_le_of_norm_le N (by positivity) fun i ↦ ?_
    dsimp only [R_avg]
    calc ‖magCross ((1 / 2 : ℝ) •
            (m ((i.val : ℝ) / (N : ℝ)) (t + dt) - m ((i.val : ℝ) / (N : ℝ)) t))
            (iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ)))‖
        ≤ ‖(1 / 2 : ℝ) • (m ((i.val : ℝ) / (N : ℝ)) (t + dt) - m ((i.val : ℝ) / (N : ℝ)) t)‖ *
            ‖iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))‖ := norm_magCross_le _ _
      _ = (1 / 2) * ‖m ((i.val : ℝ) / (N : ℝ)) (t + dt) - m ((i.val : ℝ) / (N : ℝ)) t‖ *
            ‖iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2) * ((B_m * B_xx) * dt) * B_xx := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (norm_time_diff_undampedLLG_le hsol hdt hB_m hB_xx) (by norm_num))
            (hB_xx _ t) (norm_nonneg _) (by positivity)
      _ = ((1 / 2) * B_m * B_xx ^ 2) * dt := by ring
  have h3 : discreteMagL2Norm (1 / (N : ℝ)) R_lap ≤ B_m * E_G := by
    have hpt : ∀ i : ZMod N, ‖R_lap i‖ ≤ B_m *
        ‖G i - iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))‖ := fun i ↦ by
      dsimp only [R_lap]
      have havg_le : ‖(1 / 2 : ℝ) •
          (m ((i.val : ℝ) / (N : ℝ)) (t + dt) + m ((i.val : ℝ) / (N : ℝ)) t)‖ ≤ B_m := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        have htri := (norm_add_le (m ((i.val : ℝ) / (N : ℝ)) (t + dt))
          (m ((i.val : ℝ) / (N : ℝ)) t)).trans (add_le_add
            (norm_le_of_isUndampedLLGSolutionOn_real hsol hB_m _ (t + dt))
            (norm_le_of_isUndampedLLGSolutionOn_real hsol hB_m _ t))
        linarith
      exact (norm_magCross_le _ _).trans (mul_le_mul_of_nonneg_right havg_le (norm_nonneg _))
    exact (discreteMagL2Norm_pointwise_mul_le hh_nn hBm_nn hpt).trans
      (mul_le_mul_of_nonneg_left hG hBm_nn)
  rw [htau_eq]
  calc discreteMagL2Norm (1 / (N : ℝ)) (fun i ↦ (R_time i + R_avg i) + R_lap i)
      ≤ discreteMagL2Norm (1 / (N : ℝ)) (fun i ↦ R_time i + R_avg i) +
          discreteMagL2Norm (1 / (N : ℝ)) R_lap :=
        discreteMagL2Norm_fun_add_le hh_nn (fun i ↦ R_time i + R_avg i) R_lap
    _ ≤ discreteMagL2Norm (1 / (N : ℝ)) R_time + discreteMagL2Norm (1 / (N : ℝ)) R_avg +
          discreteMagL2Norm (1 / (N : ℝ)) R_lap :=
        add_le_add (discreteMagL2Norm_fun_add_le hh_nn R_time R_avg) le_rfl
    _ ≤ Real.sqrt 3 * (M_tt / 2) * dt + ((1 / 2) * B_m * B_xx ^ 2) * dt + B_m * E_G :=
        add_le_add (add_le_add h1 h2) h3
    _ = (Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2) * dt + B_m * E_G := by ring

private lemma discreteMagL2Norm_of_comp_bounds (N : ℕ) [NeZero N]
    {E : GridMagField (ZMod N)} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ c : Fin 3,
      Real.sqrt ((1 / (N : ℝ)) * ∑ i : ZMod N, (gridComp E c i) ^ 2) ≤ B) :
    discreteMagL2Norm (1 / (N : ℝ)) E ≤ Real.sqrt 3 * B := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let _ : Fact (0 < h) := ⟨hh_pos⟩
  have hsq : discreteMagL2Sq h E ≤ (Real.sqrt 3 * B) ^ 2 := by
    rw [discreteMagL2Sq_eq_sum_comp_norm_sq, mul_pow, Real.sq_sqrt (by norm_num),
      Fin.sum_univ_three]
    have hcomp : ∀ c : Fin 3,
        ‖(⟨gridComp E c⟩ : NumericalAnalysis.DiscreteL2Space (ZMod N) h)‖ ^ 2 ≤ B ^ 2 := fun c ↦ by
      have heq : ‖(⟨gridComp E c⟩ : NumericalAnalysis.DiscreteL2Space (ZMod N) h)‖ =
          Real.sqrt (h * ∑ i : ZMod N, (gridComp E c i) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (⟨gridComp E c⟩ :
          NumericalAnalysis.DiscreteL2Space (ZMod N) h)),
          NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
        rfl
      rw [heq]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hB).mpr (hc c)
    linarith [hcomp 0, hcomp 1, hcomp 2]
  rw [discreteMagL2Norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma comp_helmholtzLap_sample_sub_deriv2_le (N : ℕ) [NeZero N]
    {m : ℝ → ℝ → MagVec} {M_xxxx dt s : ℝ} (hper : ∀ x τ, m (x + 1) τ = m x τ)
    (hm_x : ContDiff ℝ 4 (fun y ↦ m y s))
    (hM_xxxx : ∀ x, ‖iteratedDeriv 4 (fun y ↦ m y s) x‖ ≤ M_xxxx) (hdt : 0 ≤ dt) (c : Fin 3) :
    Real.sqrt ((1 / (N : ℝ)) * ∑ i : ZMod N,
      ((periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ
          helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
            (gridComp (samplePeriodicMag1D N m s) c)) i -
        (iteratedDeriv 2 (fun y ↦ m y s) ((i.val : ℝ) / (N : ℝ))) c) ^ 2) ≤
      M_xxxx * dt + (M_xxxx / 12) * (1 / (N : ℝ)) ^ 2 := by
  have hc_cd : ContDiff ℝ 4 (fun y ↦ m y s c) := contDiff_magVec_coord hm_x c
  have hc_M4 : ∀ x : ℝ, |iteratedDeriv 4 (fun y ↦ m y s c) x| ≤ M_xxxx := fun x ↦ by
    rw [iteratedDeriv_magVec_coord 4 hm_x le_rfl x c]
    exact (abs_magVec_coord_le _ c).trans (hM_xxxx x)
  have hterm : ∀ i : ZMod N,
      (periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ
        helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
          (gridComp (samplePeriodicMag1D N m s) c)) i -
        (iteratedDeriv 2 (fun y ↦ m y s) ((i.val : ℝ) / (N : ℝ))) c =
      (periodicFDLaplacian1D N (1 / (N : ℝ)) *ᵥ
        helmholtzSolve (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
          (samplePeriodicScalar1D N (fun y ↦ m y s c))) i -
        iteratedDeriv 2 (fun y ↦ m y s c) ((i.val : ℝ) / (N : ℝ)) := fun i ↦ by
    rw [gridComp_samplePeriodicMag1D,
      iteratedDeriv_magVec_coord 2 hm_x (by norm_num) ((i.val : ℝ) / (N : ℝ)) c]
  simp_rw [hterm]
  exact norm_laplacian_helmholtz_sample_sub_deriv2_l2_le N (fun x ↦ by rw [hper x s])
    hc_cd hc_M4 hdt

private lemma discreteMagL2Norm_helmholtzLap_sample_sub_deriv2_le (N : ℕ) [NeZero N]
    {m : ℝ → ℝ → MagVec} {M_xxxx dt s : ℝ} (hper : ∀ x τ, m (x + 1) τ = m x τ)
    (hm_x : ContDiff ℝ 4 (fun y ↦ m y s))
    (hM_xxxx : ∀ x, ‖iteratedDeriv 4 (fun y ↦ m y s) x‖ ≤ M_xxxx) (hdt : 0 ≤ dt) :
    let h : ℝ := 1 / (N : ℝ)
    let Δh := periodicFDLaplacian1D N h
    discreteMagL2Norm h
      (fun i : ZMod N ↦
        gridLaplacianMag Δh (gridHelmholtzMag Δh dt (samplePeriodicMag1D N m s)) i -
          iteratedDeriv 2 (fun y ↦ m y s) ((i.val : ℝ) / (N : ℝ))) ≤
      Real.sqrt 3 * (M_xxxx * dt + (M_xxxx / 12) * (1 / (N : ℝ)) ^ 2) := by
  have hM_nn : 0 ≤ M_xxxx := (norm_nonneg _).trans (hM_xxxx 0)
  refine discreteMagL2Norm_of_comp_bounds N (by positivity) fun c ↦ ?_
  fin_cases c
  · exact comp_helmholtzLap_sample_sub_deriv2_le N hper hm_x hM_xxxx hdt 0
  · exact comp_helmholtzLap_sample_sub_deriv2_le N hper hm_x hM_xxxx hdt 1
  · exact comp_helmholtzLap_sample_sub_deriv2_le N hper hm_x hM_xxxx hdt 2

/-- **First-order-in-time, second-order-in-space discrete-$L^2_h$ consistency of the explicit-`g`
stabilized scheme**: for any smooth `1`-periodic solution `m` of the undamped LLG equation on `ℝ`
and any `0 < dt` and `N ≥ 1`, `discreteMagL2Norm (1 / N) (explicitGStabilizedTruncation1D N dt m t)`
is bounded by `O(dt + (1 / N)²)`. -/
theorem discreteMagL2Norm_explicitGStabilizedTruncation1D_le (N : ℕ) [NeZero N]
    {m : ℝ → ℝ → MagVec} {B_m B_xx M_tt M_xxxx dt t : ℝ}
    (hper : ∀ x s, m (x + 1) s = m x s)
    (hsol : IsUndampedLLGSolutionOn Set.univ m)
    (hm_x : ContDiff ℝ 4 (fun y ↦ m y t))
    (hm_t : ∀ x, ContDiff ℝ 2 (fun s ↦ m x s))
    (hdt : 0 < dt)
    (hB_m : ∀ x, ‖m x 0‖ ≤ B_m)
    (hB_xx : ∀ x s, ‖iteratedDeriv 2 (fun y ↦ m y s) x‖ ≤ B_xx)
    (hM_tt : ∀ x s, ‖iteratedDeriv 2 (fun τ ↦ m x τ) s‖ ≤ M_tt)
    (hM_xxxx : ∀ x, ‖iteratedDeriv 4 (fun y ↦ m y t) x‖ ≤ M_xxxx) :
    discreteMagL2Norm (1 / (N : ℝ)) (explicitGStabilizedTruncation1D N dt m t) ≤
      (Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2 + Real.sqrt 3 * B_m * M_xxxx) * dt +
        (Real.sqrt 3 * B_m * (M_xxxx / 12)) * (1 / (N : ℝ)) ^ 2 := by
  have hG := discreteMagL2Norm_helmholtzLap_sample_sub_deriv2_le N hper hm_x hM_xxxx hdt.le
  have hmaster := discreteMagL2Norm_stabilizedTruncation_master N hsol hm_t hdt hB_m hB_xx hM_tt
    (gridLaplacianMag (periodicFDLaplacian1D N (1 / (N : ℝ)))
      (gridHelmholtzMag (periodicFDLaplacian1D N (1 / (N : ℝ))) dt (samplePeriodicMag1D N m t))) hG
  exact hmaster.trans_eq (by ring)

private lemma norm_secondDeriv_time_shift_le {m : ℝ → ℝ → MagVec} {t dt M_txx : ℝ}
    (hdt : 0 < dt) (hm_txx : ∀ x, Differentiable ℝ (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s) x))
    (hM_txx : ∀ x s, ‖deriv (fun τ ↦ iteratedDeriv 2 (fun y ↦ m y τ) x) s‖ ≤ M_txx) (x : ℝ) :
    ‖iteratedDeriv 2 (fun y ↦ m y (t + dt)) x - iteratedDeriv 2 (fun y ↦ m y t) x‖ ≤
      M_txx * dt := by
  have hd : ∀ s ∈ Set.Icc t (t + dt),
      HasDerivWithinAt (fun τ ↦ iteratedDeriv 2 (fun y ↦ m y τ) x)
        (deriv (fun τ ↦ iteratedDeriv 2 (fun y ↦ m y τ) x) s) (Set.Icc t (t + dt)) s :=
    fun s _ ↦ (hm_txx x s).hasDerivAt.hasDerivWithinAt
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun s _ ↦ hM_txx x s) (t + dt)
    ⟨by linarith, le_rfl⟩
  simpa only [add_sub_cancel_left] using hseg

/-- **First-order-in-time, second-order-in-space discrete-$L^2_h$ consistency of the implicit-`g`
stabilized scheme**: for any smooth `1`-periodic solution `m` of the undamped LLG equation on `ℝ`
and any `0 < dt` and `N ≥ 1`, `discreteMagL2Norm (1 / N) (implicitGStabilizedTruncation1D N dt m t)`
is bounded by `O(dt + (1 / N)²)`. -/
theorem discreteMagL2Norm_implicitGStabilizedTruncation1D_le (N : ℕ) [NeZero N]
    {m : ℝ → ℝ → MagVec} (hper : ∀ x s, m (x + 1) s = m x s)
    (hsol : IsUndampedLLGSolutionOn Set.univ m)
    (hm_x : ∀ s, ContDiff ℝ 4 (fun y ↦ m y s))
    (hm_t : ∀ x, ContDiff ℝ 2 (fun s ↦ m x s))
    (hm_txx : ∀ x, Differentiable ℝ (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s) x))
    {B_m B_xx M_tt M_xxxx M_txx dt t : ℝ} (hdt : 0 < dt)
    (hB_m : ∀ x, ‖m x 0‖ ≤ B_m)
    (hB_xx : ∀ x s, ‖iteratedDeriv 2 (fun y ↦ m y s) x‖ ≤ B_xx)
    (hM_tt : ∀ x s, ‖iteratedDeriv 2 (fun τ ↦ m x τ) s‖ ≤ M_tt)
    (hM_xxxx : ∀ x s, ‖iteratedDeriv 4 (fun y ↦ m y s) x‖ ≤ M_xxxx)
    (hM_txx : ∀ x s, ‖deriv (fun τ ↦ iteratedDeriv 2 (fun y ↦ m y τ) x) s‖ ≤ M_txx) :
    discreteMagL2Norm (1 / (N : ℝ)) (implicitGStabilizedTruncation1D N dt m t) ≤
      (Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2 + B_m * M_txx +
          Real.sqrt 3 * B_m * M_xxxx) * dt +
        (Real.sqrt 3 * B_m * (M_xxxx / 12)) * (1 / (N : ℝ)) ^ 2 := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_nn : 0 ≤ h := (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).le
  have hMtxx_nn : 0 ≤ M_txx := (norm_nonneg _).trans (hM_txx 0 0)
  let Δh := periodicFDLaplacian1D N h
  let G := gridLaplacianMag Δh (gridHelmholtzMag Δh dt (samplePeriodicMag1D N m (t + dt)))
  let Lnext : GridMagField (ZMod N) :=
    fun i ↦ iteratedDeriv 2 (fun y ↦ m y (t + dt)) ((i.val : ℝ) / (N : ℝ))
  let Lcurr : GridMagField (ZMod N) :=
    fun i ↦ iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))
  have hG1 : discreteMagL2Norm h (fun i ↦ G i - Lnext i) ≤
      Real.sqrt 3 * (M_xxxx * dt + (M_xxxx / 12) * h ^ 2) :=
    discreteMagL2Norm_helmholtzLap_sample_sub_deriv2_le N hper (hm_x (t + dt))
      (fun x ↦ hM_xxxx x (t + dt)) hdt.le
  have hG2 : discreteMagL2Norm h (fun i ↦ Lnext i - Lcurr i) ≤ M_txx * dt :=
    discreteMagL2Norm_periodic_le_of_norm_le N (by positivity) fun i ↦
      norm_secondDeriv_time_shift_le hdt hm_txx hM_txx ((i.val : ℝ) / (N : ℝ))
  have hG_tot : discreteMagL2Norm h (fun i ↦ G i - Lcurr i) ≤
      M_txx * dt + Real.sqrt 3 * (M_xxxx * dt + (M_xxxx / 12) * h ^ 2) := by
    have hsplit : (fun i ↦ G i - Lcurr i) = fun i ↦ (Lnext i - Lcurr i) + (G i - Lnext i) :=
      funext fun i ↦ by rw [add_comm, sub_add_sub_cancel]
    rw [hsplit]
    exact (discreteMagL2Norm_fun_add_le hh_nn _ _).trans (add_le_add hG2 hG1)
  exact (discreteMagL2Norm_stabilizedTruncation_master N hsol hm_t hdt hB_m hB_xx hM_tt
    G hG_tot).trans_eq (by ring)

/-- **First-order-in-time, second-order-in-space discrete-$L^2_h$ consistency of the mixed
Gauss–Seidel stabilized scheme**: for any smooth `1`-periodic solution `m` of the undamped LLG
equation on `ℝ` and any `0 < dt` and `N ≥ 1`,
`discreteMagL2Norm (1 / N) (mixedGSStabilizedTruncation1D N dt m t)` is bounded by
`O(dt + (1 / N)²)`. -/
theorem discreteMagL2Norm_mixedGSStabilizedTruncation1D_le (N : ℕ) [NeZero N]
    {m : ℝ → ℝ → MagVec} (hper : ∀ x s, m (x + 1) s = m x s)
    (hsol : IsUndampedLLGSolutionOn Set.univ m)
    (hm_x : ∀ s, ContDiff ℝ 4 (fun y ↦ m y s))
    (hm_t : ∀ x, ContDiff ℝ 2 (fun s ↦ m x s))
    (hm_txx : ∀ x, Differentiable ℝ (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s) x))
    {B_m B_xx M_tt M_xxxx M_txx dt t : ℝ} (hdt : 0 < dt)
    (hB_m : ∀ x, ‖m x 0‖ ≤ B_m)
    (hB_xx : ∀ x s, ‖iteratedDeriv 2 (fun y ↦ m y s) x‖ ≤ B_xx)
    (hM_tt : ∀ x s, ‖iteratedDeriv 2 (fun τ ↦ m x τ) s‖ ≤ M_tt)
    (hM_xxxx : ∀ x s, ‖iteratedDeriv 4 (fun y ↦ m y s) x‖ ≤ M_xxxx)
    (hM_txx : ∀ x s, ‖deriv (fun τ ↦ iteratedDeriv 2 (fun y ↦ m y τ) x) s‖ ≤ M_txx) :
    discreteMagL2Norm (1 / (N : ℝ)) (mixedGSStabilizedTruncation1D N dt m t) ≤
      (Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2 + B_m * M_txx +
          Real.sqrt 3 * B_m * M_xxxx) * dt +
        (Real.sqrt 3 * B_m * (M_xxxx / 12)) * (1 / (N : ℝ)) ^ 2 := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_nn : 0 ≤ h := (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).le
  have hMxxxx_nn : 0 ≤ M_xxxx := (norm_nonneg _).trans (hM_xxxx 0 0)
  have hMtxx_nn : 0 ≤ M_txx := (norm_nonneg _).trans (hM_txx 0 0)
  let Δh := periodicFDLaplacian1D N h
  let mCurr := samplePeriodicMag1D N m t
  let mNext := samplePeriodicMag1D N m (t + dt)
  let Gmix := gridLaplacianMag Δh
    (ofGridComp (helmholtzSolve Δh dt (gridComp mNext 0))
      (helmholtzSolve Δh dt (gridComp mNext 1))
      (helmholtzSolve Δh dt (gridComp mCurr 2)))
  let Lnext : GridMagField (ZMod N) :=
    fun i ↦ iteratedDeriv 2 (fun y ↦ m y (t + dt)) ((i.val : ℝ) / (N : ℝ))
  let Lcurr : GridMagField (ZMod N) :=
    fun i ↦ iteratedDeriv 2 (fun y ↦ m y t) ((i.val : ℝ) / (N : ℝ))
  let Lmix : GridMagField (ZMod N) :=
    ofGridComp (gridComp Lnext 0) (gridComp Lnext 1) (gridComp Lcurr 2)
  have hG1 : discreteMagL2Norm h (fun i ↦ Gmix i - Lmix i) ≤
      Real.sqrt 3 * (M_xxxx * dt + (M_xxxx / 12) * h ^ 2) := by
    refine discreteMagL2Norm_of_comp_bounds N (by positivity) fun c ↦ ?_
    fin_cases c
    · exact comp_helmholtzLap_sample_sub_deriv2_le N hper (hm_x (t + dt))
        (fun x ↦ hM_xxxx x (t + dt)) hdt.le 0
    · exact comp_helmholtzLap_sample_sub_deriv2_le N hper (hm_x (t + dt))
        (fun x ↦ hM_xxxx x (t + dt)) hdt.le 1
    · exact comp_helmholtzLap_sample_sub_deriv2_le N hper (hm_x t)
        (fun x ↦ hM_xxxx x t) hdt.le 2
  have hG2 : discreteMagL2Norm h (fun i ↦ Lmix i - Lcurr i) ≤ M_txx * dt := by
    refine discreteMagL2Norm_periodic_le_of_norm_le N (by positivity) fun i ↦ ?_
    have hle : ‖Lmix i - Lcurr i‖ ≤ ‖Lnext i - Lcurr i‖ := by
      have hsq : ‖Lmix i - Lcurr i‖ ^ 2 ≤ ‖Lnext i - Lcurr i‖ ^ 2 := by
        rw [norm_sq_magVec, norm_sq_magVec]
        simp only [PiLp.sub_apply, Lmix, ofGridComp_apply, magVecOf_apply_zero,
          magVecOf_apply_one, magVecOf_apply_two, gridComp_apply, sub_self]
        linarith [sq_nonneg (Lnext i 2 - Lcurr i 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hle.trans (norm_secondDeriv_time_shift_le hdt hm_txx hM_txx ((i.val : ℝ) / (N : ℝ)))
  have hG_tot : discreteMagL2Norm h (fun i ↦ Gmix i - Lcurr i) ≤
      M_txx * dt + Real.sqrt 3 * (M_xxxx * dt + (M_xxxx / 12) * h ^ 2) := by
    have hsplit : (fun i ↦ Gmix i - Lcurr i) = fun i ↦ (Lmix i - Lcurr i) + (Gmix i - Lmix i) :=
      funext fun i ↦ by rw [add_comm, sub_add_sub_cancel]
    rw [hsplit]
    exact (discreteMagL2Norm_fun_add_le hh_nn _ _).trans (add_le_add hG2 hG1)
  exact (discreteMagL2Norm_stabilizedTruncation_master N hsol hm_t hdt hB_m hB_xx hM_tt
    Gmix hG_tot).trans_eq (by ring)

private lemma hasDerivAt_magVecOf_local {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ z : ℝ}
    (hf₁ : HasDerivAt f₁ d₁ z) (hf₂ : HasDerivAt f₂ d₂ z) (hf₃ : HasDerivAt f₃ d₃ z) :
    HasDerivAt (fun y ↦ magVecOf (f₁ y) (f₂ y) (f₃ y)) (magVecOf d₁ d₂ d₃) z := by
  have hpi : HasDerivAt (fun y ↦ ![f₁ y, f₂ y, f₃ y]) ![d₁, d₂, d₃] z := by
    rw [hasDerivAt_pi]; intro j; fin_cases j <;> assumption
  convert (PiLp.hasFDerivAt_toLp 2 ![f₁ z, f₂ z, f₃ z]).comp_hasDerivAt z hpi; all_goals rfl

private lemma planarWave_hasDerivAt (a c α β z : ℝ) :
    HasDerivAt (fun y ↦ magVecOf (a * Real.cos (α * y + β)) (a * Real.sin (α * y + β)) c)
      (magVecOf (-a * α * Real.sin (α * z + β)) (a * α * Real.cos (α * z + β)) 0) z := by
  have hθ : HasDerivAt (fun y ↦ α * y + β) α z := by
    simpa using ((hasDerivAt_id z).const_mul α).add_const β
  refine (hasDerivAt_magVecOf_local ((hθ.cos).const_mul a) ((hθ.sin).const_mul a)
    (hasDerivAt_const z c)).congr_deriv (by ext j; fin_cases j <;> simp <;> ring)

private lemma planarWave_iteratedDeriv_two (a c α β z : ℝ) :
    iteratedDeriv 2 (fun y ↦ magVecOf (a * Real.cos (α * y + β)) (a * Real.sin (α * y + β)) c) z =
      magVecOf (-(a * α ^ 2) * Real.cos (α * z + β))
        (-(a * α ^ 2) * Real.sin (α * z + β)) 0 := by
  have hd1 : deriv (fun y ↦ magVecOf (a * Real.cos (α * y + β)) (a * Real.sin (α * y + β)) c) =
      fun y ↦ magVecOf (-a * α * Real.sin (α * y + β)) (a * α * Real.cos (α * y + β)) 0 :=
    funext fun y ↦ (planarWave_hasDerivAt a c α β y).deriv
  have hθ : HasDerivAt (fun y ↦ α * y + β) α z := by
    simpa using ((hasDerivAt_id z).const_mul α).add_const β
  have hd2 : HasDerivAt
      (fun y ↦ magVecOf (-a * α * Real.sin (α * y + β)) (a * α * Real.cos (α * y + β)) 0)
      (magVecOf (-(a * α ^ 2) * Real.cos (α * z + β))
        (-(a * α ^ 2) * Real.sin (α * z + β)) 0) z :=
    (hasDerivAt_magVecOf_local ((hθ.sin).const_mul (-a * α)) ((hθ.cos).const_mul (a * α))
      (hasDerivAt_const z 0)).congr_deriv (by ext j; fin_cases j <;> simp <;> ring)
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one, hd1]
  exact hd2.deriv

private lemma planarWave_contDiff (k : WithTop ℕ∞) (a c α β : ℝ) :
    ContDiff ℝ k (fun y ↦ magVecOf (a * Real.cos (α * y + β)) (a * Real.sin (α * y + β)) c) := by
  have hθ : ContDiff ℝ k (fun y : ℝ ↦ α * y + β) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  simp only [magVecOf_def]; refine contDiff_piLp' 2 fun j ↦ ?_; fin_cases j
  · exact contDiff_const.mul hθ.cos
  · exact contDiff_const.mul hθ.sin
  · exact contDiff_const

private lemma norm_planarWave_zero_z (A θ : ℝ) (hA : 0 ≤ A) :
    ‖magVecOf (A * Real.cos θ) (A * Real.sin θ) 0‖ ≤ A ∧
      ‖magVecOf (-A * Real.cos θ) (-A * Real.sin θ) 0‖ ≤ A ∧
      ‖magVecOf (-A * Real.sin θ) (A * Real.cos θ) 0‖ ≤ A := by
  have hcs := Real.cos_sq_add_sin_sq θ
  refine ⟨(sq_le_sq₀ (norm_nonneg _) hA).mp (by rw [norm_sq_magVecOf]; nlinarith),
    (sq_le_sq₀ (norm_nonneg _) hA).mp (by rw [norm_sq_magVecOf]; nlinarith),
    (sq_le_sq₀ (norm_nonneg _) hA).mp (by rw [norm_sq_magVecOf]; nlinarith)⟩

/-- **Joint intended-domain consistency witness (`spinWaveMag1D_consistency_witness`)**:
instantiates all three $\mathcal{O}(\Delta t + h^2)$ consistency theorems simultaneously on the
non-constant smooth `1`-periodic exact undamped LLG spin-wave solution `spinWaveMag1D`. -/
theorem spinWaveMag1D_consistency_witness :
    ∃ C_time ≥ 0, ∃ C_space ≥ 0,
      ∀ (N : ℕ) [NeZero N] (dt t : ℝ), 0 < dt → dt ≤ 1 →
        discreteMagL2Norm (1 / (N : ℝ)) (explicitGStabilizedTruncation1D N dt spinWaveMag1D t) ≤
          C_time * dt + C_space * (1 / (N : ℝ)) ^ 2 ∧
        discreteMagL2Norm (1 / (N : ℝ)) (implicitGStabilizedTruncation1D N dt spinWaveMag1D t) ≤
          C_time * dt + C_space * (1 / (N : ℝ)) ^ 2 ∧
        discreteMagL2Norm (1 / (N : ℝ)) (mixedGSStabilizedTruncation1D N dt spinWaveMag1D t) ≤
          C_time * dt + C_space * (1 / (N : ℝ)) ^ 2 := by
  let B_m : ℝ := 1
  let B_xx : ℝ := (3 / 5) * (2 * Real.pi) ^ 2
  let M_tt : ℝ := (3 / 5) * (16 * Real.pi ^ 2 / 5) ^ 2
  let M_xxxx : ℝ := (3 / 5) * (2 * Real.pi) ^ 4
  let M_txx : ℝ := (3 / 5) * (2 * Real.pi) ^ 2 * (16 * Real.pi ^ 2 / 5)
  let C_time : ℝ := Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2 + B_m * M_txx +
    Real.sqrt 3 * B_m * M_xxxx
  let C_space : ℝ := Real.sqrt 3 * B_m * (M_xxxx / 12)
  have hm_x : ∀ s, ContDiff ℝ 4 (fun y ↦ spinWaveMag1D y s) := fun s ↦ by
    simpa only [spinWaveMag1D_def] using
      planarWave_contDiff 4 (3 / 5) (4 / 5) (2 * Real.pi) ((16 * Real.pi ^ 2 / 5) * s)
  have hm_t : ∀ x, ContDiff ℝ 2 (fun s ↦ spinWaveMag1D x s) := fun x ↦ by
    have heq : (fun s ↦ spinWaveMag1D x s) = fun s ↦
        magVecOf ((3 / 5) * Real.cos ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x))
          ((3 / 5) * Real.sin ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x)) (4 / 5) :=
      funext fun s ↦ by simp only [spinWaveMag1D_def, add_comm (2 * Real.pi * x)]
    rw [heq]; exact planarWave_contDiff 2 (3 / 5) (4 / 5) (16 * Real.pi ^ 2 / 5) (2 * Real.pi * x)
  have hd2_x : ∀ x s, iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s) x =
      magVecOf (-B_xx * Real.cos (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * s))
        (-B_xx * Real.sin (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * s)) 0 := fun x s ↦ by
    simpa only [spinWaveMag1D_def, B_xx] using
      planarWave_iteratedDeriv_two (3 / 5) (4 / 5) (2 * Real.pi) ((16 * Real.pi ^ 2 / 5) * s) x
  have hB_m : ∀ x, ‖spinWaveMag1D x 0‖ ≤ B_m := fun x ↦ (norm_spinWaveMag1D x 0).le
  have hB_xx : ∀ x s, ‖iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s) x‖ ≤ B_xx := fun x s ↦ by
    rw [hd2_x x s]; exact (norm_planarWave_zero_z B_xx _ (by positivity)).2.1
  have hM_tt : ∀ x s, ‖iteratedDeriv 2 (fun τ ↦ spinWaveMag1D x τ) s‖ ≤ M_tt := fun x s ↦ by
    have heq : (fun τ ↦ spinWaveMag1D x τ) = fun τ ↦
        magVecOf ((3 / 5) * Real.cos ((16 * Real.pi ^ 2 / 5) * τ + 2 * Real.pi * x))
          ((3 / 5) * Real.sin ((16 * Real.pi ^ 2 / 5) * τ + 2 * Real.pi * x)) (4 / 5) :=
      funext fun τ ↦ by simp only [spinWaveMag1D_def, add_comm (2 * Real.pi * x)]
    rw [heq, planarWave_iteratedDeriv_two]
    exact (norm_planarWave_zero_z M_tt _ (by positivity)).2.1
  have hM_xxxx : ∀ x s, ‖iteratedDeriv 4 (fun y ↦ spinWaveMag1D y s) x‖ ≤ M_xxxx := fun x s ↦ by
    have h4 : iteratedDeriv 4 (fun y ↦ spinWaveMag1D y s) x =
        iteratedDeriv 2 (iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s)) x := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    have hfn : iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s) = fun y ↦
        magVecOf (-B_xx * Real.cos (2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * s))
          (-B_xx * Real.sin (2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * s)) 0 :=
      funext fun y ↦ hd2_x y s
    rw [h4, hfn, planarWave_iteratedDeriv_two]
    have hneg : -(-B_xx * (2 * Real.pi) ^ 2) = M_xxxx := by dsimp [B_xx, M_xxxx]; ring
    rw [hneg]; exact (norm_planarWave_zero_z M_xxxx _ (by positivity)).1
  have hm_txx_hd : ∀ x s, HasDerivAt (fun τ ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y τ) x)
      (magVecOf (M_txx * Real.sin ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x))
        (-M_txx * Real.cos ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x)) 0) s := fun x s ↦ by
    have hfn : (fun τ ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y τ) x) = fun τ ↦
        magVecOf (-B_xx * Real.cos ((16 * Real.pi ^ 2 / 5) * τ + 2 * Real.pi * x))
          (-B_xx * Real.sin ((16 * Real.pi ^ 2 / 5) * τ + 2 * Real.pi * x)) 0 :=
      funext fun τ ↦ by rw [hd2_x x τ]; simp only [add_comm (2 * Real.pi * x)]
    rw [hfn]
    convert planarWave_hasDerivAt (-B_xx) 0 (16 * Real.pi ^ 2 / 5) (2 * Real.pi * x) s using 2 <;>
      (dsimp [B_xx, M_txx]; ring)
  have hm_txx : ∀ x, Differentiable ℝ (fun τ ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y τ) x) :=
    fun x s ↦ (hm_txx_hd x s).differentiableAt
  have hM_txx : ∀ x s, ‖deriv (fun τ ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y τ) x) s‖ ≤
      M_txx := fun x s ↦ by
    rw [(hm_txx_hd x s).deriv]
    have hcs := Real.sin_sq_add_cos_sq ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x)
    have hsq : ‖magVecOf (M_txx * Real.sin ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x))
        (-M_txx * Real.cos ((16 * Real.pi ^ 2 / 5) * s + 2 * Real.pi * x)) 0‖ ^ 2 ≤ M_txx ^ 2 := by
      rw [norm_sq_magVecOf]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨C_time, by positivity, C_space, by positivity, fun N _ dt t hdt _ ↦ ?_⟩
  have hexp := discreteMagL2Norm_explicitGStabilizedTruncation1D_le N spinWaveMag1D_periodic
    isUndampedLLGSolutionOn_spinWaveMag1D (hm_x t) hm_t hdt hB_m hB_xx hM_tt (fun x ↦ hM_xxxx x t)
  have himp := discreteMagL2Norm_implicitGStabilizedTruncation1D_le N (t := t)
    spinWaveMag1D_periodic isUndampedLLGSolutionOn_spinWaveMag1D hm_x hm_t hm_txx hdt hB_m hB_xx
    hM_tt hM_xxxx hM_txx
  have hmix := discreteMagL2Norm_mixedGSStabilizedTruncation1D_le N (t := t)
    spinWaveMag1D_periodic isUndampedLLGSolutionOn_spinWaveMag1D hm_x hm_t hm_txx hdt hB_m hB_xx
    hM_tt hM_xxxx hM_txx
  have hexp_le : (Real.sqrt 3 * (M_tt / 2) + (1 / 2) * B_m * B_xx ^ 2 +
      Real.sqrt 3 * B_m * M_xxxx) * dt + (Real.sqrt 3 * B_m * (M_xxxx / 12)) * (1 / (N : ℝ)) ^ 2 ≤
      C_time * dt + C_space * (1 / (N : ℝ)) ^ 2 := by
    dsimp [C_time, C_space]; linarith [show 0 ≤ B_m * M_txx * dt by positivity]
  exact ⟨hexp.trans hexp_le, himp, hmix⟩

end StabilizedConsistency

/-! ### Part 3: Nonlinear Error Evolution, Fixed-Mesh Convergence & 3D Benchmark Bridge -/

section NonlinearErrorAndConvergence

/-- Residual (truncation defect) grid field on a finite grid `ι` obtained by substituting exact grid
states `mExCurr`, `mExNext` into the implicit-`g` Helmholtz-stabilized scheme. -/
noncomputable def implicitGStabilizedResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mExCurr mExNext : GridMagField ι) : GridMagField ι :=
  fun i ↦ (1 / dt) • (mExNext i - mExCurr i) +
    magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
      (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) i)

/-- Definitional unfolding of `implicitGStabilizedResidual`. -/
theorem implicitGStabilizedResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mExCurr mExNext : GridMagField ι) :
    implicitGStabilizedResidual Δh dt mExCurr mExNext =
      fun i ↦ (1 / dt) • (mExNext i - mExCurr i) +
        magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
          (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) i) := rfl

/-- Pointwise evaluation of `implicitGStabilizedResidual`. -/
@[simp, grind =]
theorem implicitGStabilizedResidual_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mExCurr mExNext : GridMagField ι) (i : ι) :
    implicitGStabilizedResidual Δh dt mExCurr mExNext i =
      (1 / dt) • (mExNext i - mExCurr i) +
        magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
          (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) i) := rfl

/-- On `ZMod N` with `h = 1 / N`, `implicitGStabilizedResidual` on sampled exact states coincides
definitionally with `implicitGStabilizedTruncation1D`. -/
@[simp]
theorem implicitGStabilizedResidual_samplePeriodicMag1D (N : ℕ) [NeZero N] (dt : ℝ)
    (m : ℝ → ℝ → MagVec) (t : ℝ) :
    implicitGStabilizedResidual (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
      (samplePeriodicMag1D N m t) (samplePeriodicMag1D N m (t + dt)) =
      implicitGStabilizedTruncation1D N dt m t := rfl

/-- **Exact nonlinear vector error difference equation** for `IsImplicitGStabilizedStep`:
for `eCurr = mCurr - mExCurr` and `eNext = mNext - mExNext`, the divided time difference
`(1 / dt) • (eNext i - eCurr i)` splits into the self-orthogonal error precession term
`-((eNext + eCurr) / 2) × Δ_h g^{n+1}`, the linear exchange-error coupling
`-((mExNext + mExCurr) / 2) × Δ_h (I - dt Δ_h)⁻¹ eNext`, and `-τ i`. -/
theorem implicitGStabilized_error_diff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} {dt : ℝ} (hdt : dt ≠ 0)
    {mCurr mNext : GridMagField ι} (hstep : IsImplicitGStabilizedStep Δh dt mCurr mNext)
    (mExCurr mExNext : GridMagField ι) (i : ι) :
    let eCurr := mCurr - mExCurr
    let eNext := mNext - mExNext
    (1 / dt) • (eNext i - eCurr i) =
      -magCross ((1 / 2 : ℝ) • (eNext i + eCurr i))
          (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) -
        magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
          (gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i) -
        implicitGStabilizedResidual Δh dt mExCurr mExNext i := by
  let eCurr := mCurr - mExCurr
  let eNext := mNext - mExNext
  have hnum_cn : IsCNPrecessionStep (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i)
      dt (mCurr i) (mNext i) :=
    ((isUndampedStabilizedCNStep_def Δh dt _ mCurr mNext).mp
      ((isImplicitGStabilizedStep_def Δh dt mCurr mNext).mp hstep)) i
  have hnum_div : (1 / dt) • (mNext i - mCurr i) =
      -magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
        (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) :=
    (isCNPrecessionStep_iff_div hdt (mCurr i) (mNext i)).mp hnum_cn
  have hlin_lap : gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i =
      gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i +
        gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) i := by
    have hsub : gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) =
        gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) -
          gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) := by
      dsimp [eNext]; rw [gridHelmholtzMag_sub, gridLaplacianMag_sub]
    rw [congrFun hsub i, Pi.sub_apply, sub_add_cancel]
  have hsum_m : (1 / 2 : ℝ) • (mNext i + mCurr i) =
      (1 / 2 : ℝ) • (eNext i + eCurr i) + (1 / 2 : ℝ) • (mExNext i + mExCurr i) := by
    dsimp [eCurr, eNext]; ext c; simp; ring
  have hdiff_e : eNext i - eCurr i = (mNext i - mCurr i) - (mExNext i - mExCurr i) := by
    dsimp [eCurr, eNext]; abel
  dsimp only
  change (1 / dt) • (eNext i - eCurr i) = _
  rw [hdiff_e, smul_sub, hnum_div, implicitGStabilizedResidual_apply]
  have hcross_split :
      magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
          (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) =
        magCross ((1 / 2 : ℝ) • (eNext i + eCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) +
          magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i) +
          magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) i) := by
    calc magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i)
        = magCross ((1 / 2 : ℝ) • (eNext i + eCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) +
          magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) := by
            rw [hsum_m, magCross_add_left]
      _ = magCross ((1 / 2 : ℝ) • (eNext i + eCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mNext) i) +
          (magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i) +
           magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt mExNext) i)) := by
            congr 1; rw [hlin_lap, magCross_add_right]
      _ = _ := by abel
  rw [hcross_split]; abel

/-- **Exact discrete-$L^2_h$ energy error identity** for `IsImplicitGStabilizedStep`:
taking the weighted discrete-$L^2_h$ inner product of the error difference equation with
`eNext + eCurr` annihilates the nonlinear self-interaction term
`-((eNext + eCurr) / 2) × Δ_h g^{n+1}` identically, leaving only the exact-solution exchange
coupling and the truncation residual inner product. -/
theorem implicitGStabilized_error_l2Sq_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) {Δh : Matrix ι ι ℝ} {dt : ℝ} (hdt : dt ≠ 0)
    {mCurr mNext : GridMagField ι} (hstep : IsImplicitGStabilizedStep Δh dt mCurr mNext)
    (mExCurr mExNext : GridMagField ι) :
    let eCurr := mCurr - mExCurr
    let eNext := mNext - mExNext
    discreteMagL2Sq w eNext - discreteMagL2Sq w eCurr =
      -dt * discreteMagInner w
          (fun i ↦ magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i))
          (eNext + eCurr) -
        dt * discreteMagInner w
          (implicitGStabilizedResidual Δh dt mExCurr mExNext) (eNext + eCurr) := by
  let eCurr := mCurr - mExCurr
  let eNext := mNext - mExNext
  have hpt : ∀ i : ι, ‖eNext i‖ ^ 2 - ‖eCurr i‖ ^ 2 =
      -dt * ⟪magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
          (gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i), eNext i + eCurr i⟫_ℝ -
        dt * ⟪implicitGStabilizedResidual Δh dt mExCurr mExNext i, eNext i + eCurr i⟫_ℝ :=
    fun i ↦ by
      have herr := congrArg (fun v : MagVec ↦ dt • v)
        (implicitGStabilized_error_diff_eq hdt hstep mExCurr mExNext i)
      simp only [smul_smul, mul_one_div_cancel hdt, one_smul] at herr
      have hnorm_sub :
          ‖eNext i‖ ^ 2 - ‖eCurr i‖ ^ 2 = ⟪eNext i - eCurr i, eNext i + eCurr i⟫_ℝ := by
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm (eCurr i) (eNext i)]; ring
      rw [hnorm_sub, herr, smul_sub, smul_sub, smul_neg, inner_sub_left, inner_sub_left,
        inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        magCross_smul_left, real_inner_smul_left, inner_magCross_self_left]
      ring
  dsimp only
  simp only [discreteMagL2Sq_def, discreteMagInner_def, Pi.add_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  calc w * ∑ i : ι, (‖eNext i‖ ^ 2 - ‖eCurr i‖ ^ 2)
      = w * ∑ i : ι, (-dt * ⟪magCross ((1 / 2 : ℝ) • (mExNext i + mExCurr i))
            (gridLaplacianMag Δh (gridHelmholtzMag Δh dt eNext) i), eNext i + eCurr i⟫_ℝ -
          dt * ⟪implicitGStabilizedResidual Δh dt mExCurr mExNext i, eNext i + eCurr i⟫_ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Vector-valued 1D periodic spatial-mesh operator bound (independent of `dt ≥ 0`):
`discreteMagL2Norm w (gridLaplacianMag Δh (gridHelmholtzMag Δh dt u)) ≤
(4 / h²) * discreteMagL2Norm w u` for `Δh = periodicFDLaplacian1D N h`, `0 < w`, `0 < h`,
and `0 ≤ dt`. -/
theorem discreteMagL2Norm_gridLaplacianMag_gridHelmholtzMag_periodic1D_le
    {N : ℕ} [NeZero N] {w h dt : ℝ} (hw : 0 < w) (hh : 0 < h) (hdt : 0 ≤ dt)
    (u : GridMagField (ZMod N)) :
    discreteMagL2Norm w
        (gridLaplacianMag (periodicFDLaplacian1D N h)
          (gridHelmholtzMag (periodicFDLaplacian1D N h) dt u)) ≤
      (4 / h ^ 2) * discreteMagL2Norm w u := by
  let _ : Fact (0 < w) := ⟨hw⟩
  let Δh := periodicFDLaplacian1D N h
  have hC : 0 ≤ 4 / h ^ 2 := by positivity
  have hsq : discreteMagL2Sq w (gridLaplacianMag Δh (gridHelmholtzMag Δh dt u)) ≤
      ((4 / h ^ 2) * discreteMagL2Norm w u) ^ 2 := by
    rw [discreteMagL2Sq_eq_sum_comp_norm_sq, mul_pow, sq_discreteMagL2Norm hw.le u,
      discreteMagL2Sq_eq_sum_comp_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hc := norm_laplacian_helmholtzSolveL2_periodic1D_le (N := N) (w := w) hh hdt
      ⟨gridComp u c⟩
    have hsq_c := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hc
    rw [mul_pow] at hsq_c
    have heq_c : (⟨gridComp (gridLaplacianMag Δh (gridHelmholtzMag Δh dt u)) c⟩ :
        NumericalAnalysis.DiscreteL2Space (ZMod N) w) =
        laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt ⟨gridComp u c⟩) := by
      ext i; rw [gridComp_gridLaplacianMag, gridComp_gridHelmholtzMag]; rfl
    rw [heq_c]; exact hsq_c
  rw [discreteMagL2Norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg hC (discreteMagL2Norm_nonneg w u)))

private lemma linear_discrete_gronwall {E : ℕ → ℝ} {K dt σ : ℝ} {n : ℕ}
    (hK : 0 ≤ K) (hdt : 0 ≤ dt) (hσ : 0 ≤ σ)
    (hstep : ∀ k < n, E (k + 1) ≤ (1 + K * dt) * E k + 2 * dt * σ) :
    E n ≤ (1 + K * dt) ^ n * E 0 + (2 * (n : ℝ) * dt * (1 + K * dt) ^ n) * σ := by
  let R : ℝ := 1 + K * dt
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hR_nn : 0 ≤ R := zero_le_one.trans hR1
  have hind : ∀ k ≤ n, E k ≤ R ^ k * E 0 + (2 * (k : ℝ) * dt * R ^ k) * σ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      have hih := ih (Nat.le_of_lt hk_lt)
      have hRk1 : 1 ≤ R ^ (k + 1) := one_le_pow₀ hR1
      have hmul_ih := mul_le_mul_of_nonneg_left hih hR_nn
      have hadd_r : (2 * dt * σ) * 1 ≤ (2 * dt * σ) * R ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hRk1 (by positivity)
      calc E (k + 1)
          ≤ R * E k + 2 * dt * σ := hstep k hk_lt
        _ ≤ R * (R ^ k * E 0 + (2 * (k : ℝ) * dt * R ^ k) * σ) + 2 * dt * σ := by linarith
        _ = R ^ (k + 1) * E 0 + (2 * (k : ℝ) * dt * R ^ (k + 1)) * σ + (2 * dt * σ) * 1 := by
            simp only [pow_succ']; ring
        _ ≤ R ^ (k + 1) * E 0 + (2 * (k : ℝ) * dt * R ^ (k + 1)) * σ +
              (2 * dt * σ) * R ^ (k + 1) := by linarith
        _ = R ^ (k + 1) * E 0 + (2 * ((k + 1 : ℕ) : ℝ) * dt * R ^ (k + 1)) * σ := by
            push_cast; ring
  exact hind n le_rfl

/-- **Fixed-mesh discrete-Gronwall convergence bound** for the implicit-`g` Helmholtz-stabilized
scheme on `ZMod N` (`h = 1 / N`): under exact-solution amplitude bound `‖mEx k i‖ ≤ B_m` and
time-step condition `dt * (8 * B_m / h² + 1) ≤ 1 / 2`, the discrete-$L^2_h$ error after `n` steps
(`n * dt ≤ T`) satisfies
`discreteMagL2Norm h (m n - mEx n) ≤ exp((8 B_m / h²) T) * discreteMagL2Norm h (m 0 - mEx 0) +
(2 T exp((8 B_m / h²) T)) * sup_τ`. -/
theorem implicitGStabilized_fixedMesh_error_bound (N : ℕ) [NeZero N]
    {dt T B_m sup_τ : ℝ} (n : ℕ) {m mEx : ℕ → GridMagField (ZMod N)}
    (hdt : 0 < dt) (hT : (n : ℝ) * dt ≤ T)
    (hB_m : ∀ k i, ‖mEx k i‖ ≤ B_m)
    (hcfl : dt * (8 * B_m / (1 / (N : ℝ)) ^ 2 + 1) ≤ 1 / 2)
    (hstep : ∀ k < n, IsImplicitGStabilizedStep
      (periodicFDLaplacian1D N (1 / (N : ℝ))) dt (m k) (m (k + 1)))
    (hsup_nn : 0 ≤ sup_τ)
    (hτ : ∀ k < n, discreteMagL2Norm (1 / (N : ℝ))
      (implicitGStabilizedResidual (periodicFDLaplacian1D N (1 / (N : ℝ))) dt
        (mEx k) (mEx (k + 1))) ≤ sup_τ) :
    let h : ℝ := 1 / (N : ℝ)
    let K_h : ℝ := 8 * B_m / h ^ 2
    discreteMagL2Norm h (m n - mEx n) ≤
      Real.exp (K_h * T) * discreteMagL2Norm h (m 0 - mEx 0) +
        (2 * T * Real.exp (K_h * T)) * sup_τ := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hBm_nn : 0 ≤ B_m := (norm_nonneg _).trans (hB_m 0 0)
  let α_h : ℝ := 4 * B_m / h ^ 2
  let K_h : ℝ := 8 * B_m / h ^ 2
  have hα_nn : 0 ≤ α_h := by positivity
  have hK_nn : 0 ≤ K_h := by positivity
  have hK_eq : K_h = 2 * α_h := by dsimp [K_h, α_h]; ring
  have hdt_α_le : dt * α_h ≤ 1 / 2 := by
    have h2 : 2 * (dt * α_h) + dt = dt * (8 * B_m / h ^ 2 + 1) := by dsimp [α_h]; ring
    linarith
  let Δh := periodicFDLaplacian1D N h
  let E : ℕ → ℝ := fun k ↦ discreteMagL2Norm h (m k - mEx k)
  have hone_step : ∀ k < n, E (k + 1) ≤ (1 + K_h * dt) * E k + 2 * dt * sup_τ := fun k hk ↦ by
    let ek := m k - mEx k
    let ek1 := m (k + 1) - mEx (k + 1)
    let τk := implicitGStabilizedResidual Δh dt (mEx k) (mEx (k + 1))
    have hid := implicitGStabilized_error_l2Sq_sub_eq h hdt.ne' (hstep k hk)
      (mEx k) (mEx (k + 1))
    have hlhs : discreteMagL2Sq h ek1 - discreteMagL2Sq h ek =
        (E (k + 1) - E k) * (E (k + 1) + E k) := by
      dsimp [E, ek, ek1]
      rw [← sq_discreteMagL2Norm hh_pos.le, ← sq_discreteMagL2Norm hh_pos.le]; ring
    let Fk : GridMagField (ZMod N) := fun i ↦
      magCross ((1 / 2 : ℝ) • (mEx (k + 1) i + mEx k i))
        (gridLaplacianMag Δh (gridHelmholtzMag Δh dt ek1) i)
    have hFk_norm : discreteMagL2Norm h Fk ≤ α_h * E (k + 1) := by
      have hpt : ∀ i : ZMod N,
          ‖Fk i‖ ≤ B_m * ‖gridLaplacianMag Δh (gridHelmholtzMag Δh dt ek1) i‖ := fun i ↦ by
        have havg : ‖(1 / 2 : ℝ) • (mEx (k + 1) i + mEx k i)‖ ≤ B_m := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          have hsum := (norm_add_le (mEx (k + 1) i) (mEx k i)).trans
            (add_le_add (hB_m (k + 1) i) (hB_m k i))
          linarith
        exact (norm_magCross_le _ _).trans (mul_le_mul_of_nonneg_right havg (norm_nonneg _))
      have hlap := discreteMagL2Norm_gridLaplacianMag_gridHelmholtzMag_periodic1D_le hh_pos hh_pos
        hdt.le ek1
      calc discreteMagL2Norm h Fk
          ≤ B_m * discreteMagL2Norm h (gridLaplacianMag Δh (gridHelmholtzMag Δh dt ek1)) :=
            discreteMagL2Norm_pointwise_mul_le hh_pos.le hBm_nn hpt
        _ ≤ B_m * ((4 / h ^ 2) * E (k + 1)) := mul_le_mul_of_nonneg_left hlap hBm_nn
        _ = α_h * E (k + 1) := by dsimp [α_h]; ring
    have hsum_norm : discreteMagL2Norm h (ek1 + ek) ≤ E (k + 1) + E k :=
      discreteMagL2Norm_add_le hh_pos.le ek1 ek
    have hin1 : |discreteMagInner h Fk (ek1 + ek)| ≤ (α_h * E (k + 1)) * (E (k + 1) + E k) :=
      (abs_discreteMagInner_le hh_pos.le Fk (ek1 + ek)).trans
        (mul_le_mul hFk_norm hsum_norm (discreteMagL2Norm_nonneg _ _)
          (mul_nonneg hα_nn (discreteMagL2Norm_nonneg _ _)))
    have hin2 : |discreteMagInner h τk (ek1 + ek)| ≤ sup_τ * (E (k + 1) + E k) :=
      (abs_discreteMagInner_le hh_pos.le τk (ek1 + ek)).trans
        (mul_le_mul (hτ k hk) hsum_norm (discreteMagL2Norm_nonneg _ _) hsup_nn)
    have hsq_le : (E (k + 1) - E k) * (E (k + 1) + E k) ≤
        dt * (α_h * E (k + 1) + sup_τ) * (E (k + 1) + E k) := by
      have h1 := neg_le_abs (discreteMagInner h Fk (ek1 + ek))
      have h2 := neg_le_abs (discreteMagInner h τk (ek1 + ek))
      dsimp only at hid; rw [hlhs] at hid
      have hrhs_le : -dt * discreteMagInner h Fk (ek1 + ek) -
          dt * discreteMagInner h τk (ek1 + ek) ≤
          dt * |discreteMagInner h Fk (ek1 + ek)| + dt * |discreteMagInner h τk (ek1 + ek)| := by
        nlinarith
      have h3 := add_le_add (mul_le_mul_of_nonneg_left hin1 hdt.le)
        (mul_le_mul_of_nonneg_left hin2 hdt.le)
      linarith [hid.trans_le hrhs_le]
    have hEk1_nn : 0 ≤ E (k + 1) := discreteMagL2Norm_nonneg _ _
    have hEk_nn : 0 ≤ E k := discreteMagL2Norm_nonneg _ _
    have hlin : E (k + 1) - E k ≤ dt * (α_h * E (k + 1) + sup_τ) := by
      rcases eq_or_lt_of_le (add_nonneg hEk1_nn hEk_nn) with hzero | hpos_sum
      · have h0 : E (k + 1) = 0 ∧ E k = 0 := ⟨by linarith, by linarith⟩
        rw [h0.1, h0.2, sub_self, mul_zero, zero_add]; positivity
      · exact le_of_mul_le_mul_right hsq_le hpos_sum
    have hhalf_le : (1 / 2) * E (k + 1) ≤ (1 - dt * α_h) * E (k + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hEk1_nn
    have hEk1_bound : E (k + 1) ≤ 2 * E k + 2 * dt * sup_τ := by linarith
    have hstep1 : dt * α_h * E (k + 1) ≤ K_h * dt * E k + 2 * (dt * α_h) * (dt * sup_τ) := by
      calc dt * α_h * E (k + 1)
          ≤ dt * α_h * (2 * E k + 2 * dt * sup_τ) :=
            mul_le_mul_of_nonneg_left hEk1_bound (mul_nonneg hdt.le hα_nn)
        _ = K_h * dt * E k + 2 * (dt * α_h) * (dt * sup_τ) := by rw [hK_eq]; ring
    have hstep2 : 2 * (dt * α_h) * (dt * sup_τ) ≤ 1 * (dt * sup_τ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hdt.le hsup_nn)
    linarith
  have hgron := linear_discrete_gronwall hK_nn hdt.le hsup_nn hone_step
  have hpow_exp : (1 + K_h * dt) ^ n ≤ Real.exp (K_h * T) := by
    have h1 : 1 + K_h * dt ≤ Real.exp (K_h * dt) := by
      simpa only [add_comm] using Real.add_one_le_exp (K_h * dt)
    calc (1 + K_h * dt) ^ n
        ≤ (Real.exp (K_h * dt)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * (K_h * dt)) := (Real.exp_nat_mul (K_h * dt) n).symm
      _ = Real.exp (K_h * ((n : ℝ) * dt)) := by ring_nf
      _ ≤ Real.exp (K_h * T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hK_nn)
  have hT_nn : 0 ≤ T := (by positivity : (0 : ℝ) ≤ (n : ℝ) * dt).trans hT
  have hcoef2 : 2 * (n : ℝ) * dt * (1 + K_h * dt) ^ n ≤ 2 * T * Real.exp (K_h * T) := by
    calc 2 * (n : ℝ) * dt * (1 + K_h * dt) ^ n
        ≤ 2 * T * (1 + K_h * dt) ^ n := by
          nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + K_h * dt) n]
      _ ≤ 2 * T * Real.exp (K_h * T) := mul_le_mul_of_nonneg_left hpow_exp (by positivity)
  dsimp only
  calc E n
      ≤ (1 + K_h * dt) ^ n * E 0 + (2 * (n : ℝ) * dt * (1 + K_h * dt) ^ n) * sup_τ := hgron
    _ ≤ Real.exp (K_h * T) * E 0 + (2 * T * Real.exp (K_h * T)) * sup_τ :=
        add_le_add (mul_le_mul_of_nonneg_right hpow_exp (discreteMagL2Norm_nonneg _ _))
          (mul_le_mul_of_nonneg_right hcoef2 hsup_nn)

/-- **End-to-end fixed-mesh `O(dt + h²)` convergence instantiation on `spinWaveMag1D`**:
combining `spinWaveMag1D_consistency_witness` with `implicitGStabilized_fixedMesh_error_bound` for
exact initial data `m 0 = samplePeriodicMag1D N spinWaveMag1D 0` yields an explicit multi-step
discrete-$L^2_h$ error bound over `[0, T]`. -/
theorem implicitGStabilized_fixedMesh_spinWave_convergence :
    ∃ C_time ≥ 0, ∃ C_space ≥ 0,
      ∀ (N : ℕ) [NeZero N] (dt T : ℝ) (n : ℕ) (m : ℕ → GridMagField (ZMod N)),
        0 < dt → (n : ℝ) * dt ≤ T →
        dt * (8 / (1 / (N : ℝ)) ^ 2 + 1) ≤ 1 / 2 →
        m 0 = samplePeriodicMag1D N spinWaveMag1D 0 →
        (∀ k < n, IsImplicitGStabilizedStep
          (periodicFDLaplacian1D N (1 / (N : ℝ))) dt (m k) (m (k + 1))) →
        discreteMagL2Norm (1 / (N : ℝ))
            (m n - samplePeriodicMag1D N spinWaveMag1D ((n : ℝ) * dt)) ≤
          (2 * T * Real.exp ((8 / (1 / (N : ℝ)) ^ 2) * T)) *
            (C_time * dt + C_space * (1 / (N : ℝ)) ^ 2) := by
  obtain ⟨C_time, hCt, C_space, hCs, hwit⟩ := spinWaveMag1D_consistency_witness
  refine ⟨C_time, hCt, C_space, hCs, fun N _ dt T n m hdt hT hcfl hm0 hstep ↦ ?_⟩
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let mEx : ℕ → GridMagField (ZMod N) := fun k ↦ samplePeriodicMag1D N spinWaveMag1D ((k : ℝ) * dt)
  have hdt_le1 : dt ≤ 1 := by
    have hh2_pos : 0 < 8 / h ^ 2 := by positivity
    nlinarith
  have hBm : ∀ k i, ‖mEx k i‖ ≤ (1 : ℝ) := fun k i ↦
    (norm_spinWaveMag1D ((i.val : ℝ) / (N : ℝ)) ((k : ℝ) * dt)).le
  have hcfl1 : dt * (8 * (1 : ℝ) / h ^ 2 + 1) ≤ 1 / 2 := by simpa only [mul_one] using hcfl
  have hτ : ∀ k < n, discreteMagL2Norm h
      (implicitGStabilizedResidual (periodicFDLaplacian1D N h) dt (mEx k) (mEx (k + 1))) ≤
      C_time * dt + C_space * h ^ 2 := fun k _ ↦ by
    have htime : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
    have hres : implicitGStabilizedResidual (periodicFDLaplacian1D N h) dt (mEx k) (mEx (k + 1)) =
        implicitGStabilizedTruncation1D N dt spinWaveMag1D ((k : ℝ) * dt) := by
      dsimp [mEx]; rw [htime, implicitGStabilizedResidual_samplePeriodicMag1D]
    rw [hres]
    exact (hwit N dt ((k : ℝ) * dt) hdt hdt_le1).2.1
  have hbound := implicitGStabilized_fixedMesh_error_bound N n hdt hT hBm hcfl1 hstep
    (by positivity) hτ
  have he0 : discreteMagL2Norm h (m 0 - mEx 0) = 0 := by
    have h0 : m 0 - mEx 0 = 0 := by
      rw [hm0]; dsimp [mEx]; rw [Nat.cast_zero, zero_mul, sub_self]
    rw [h0, discreteMagL2Norm_def, discreteMagL2Sq_def]; simp
  dsimp only at hbound
  rw [he0, mul_zero, zero_add, mul_one] at hbound
  exact hbound

/-- **3D cell-centered benchmark bridge**: the discrete 3D unit-sphere benchmark witness
`witness3DInitMag` on `(Fin 20 × Fin 20) × Fin 20` coincides pointwise with the continuous 3D
product-polynomial initial magnetization profile `initMag3DPoly` evaluated at the cell centers
`(cellCenter1D (1 / 20) i, cellCenter1D (1 / 20) j, cellCenter1D (1 / 20) k)`. -/
theorem witness3DInitMag_eq_initMag3DPoly_cellCenter (p : (Fin 20 × Fin 20) × Fin 20) :
    witness3DInitMag p = initMag3DPoly (WithLp.toLp 2
      ![cellCenter1D (1 / 20) p.1.1.1, cellCenter1D (1 / 20) p.1.2.1,
        cellCenter1D (1 / 20) p.2.1]) := by
  rw [congrFun witness3DInitMag_def p, initMag3DPoly_def, polyFactor_def, polyFactor_def,
    polyFactor_def]
  have h01 : (1 / 100 : ℝ) = (0.01 : ℝ) := by norm_num
  dsimp only
  rw [h01]
  rfl

end NonlinearErrorAndConvergence

end Papers.arxiv_2603_17477
