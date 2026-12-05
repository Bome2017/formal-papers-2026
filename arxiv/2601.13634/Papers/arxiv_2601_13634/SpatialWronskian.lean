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

public import PaperLib.Analysis.ODE.CrumDarboux
public import Papers.arxiv_2601_13634.Darboux

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatial Wronskians and N-Fold Darboux Definitions for the (2+1)-Dimensional DFCB System

This module defines spatial `x`-derivative Wronskians, the `N`-fold Wronskian Darboux
transformations `nFoldDarbouxEigen`, `nFoldDarbouxU`, and `nFoldDarbouxV` for the
`(2+1)`-dimensional damping forcing coupled Burgers (DFCB) system, their `N = 0, 1, 2`
specializations, the `K → K + 1` one-fold recurrence identities (both `C^∞` and finite-order),
and gauge-normalized smoothness preservation in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2601_13634.spatialWronskianMatrix`, `Papers.arxiv_2601_13634.spatialWronskian`,
  `Papers.arxiv_2601_13634.contDiffAt_spatialWronskian`,
  `Papers.arxiv_2601_13634.spatialWronskian_mul_left`,
  `Papers.arxiv_2601_13634.spatialWronskian_pair_wronskian`: spatial Wronskian wrappers built on
  `ODE.analyticWronskian` with smoothness, scaling, and Sylvester–Jacobi identities.
- `Papers.arxiv_2601_13634.prefixEigenTuple`, `Papers.arxiv_2601_13634.nFoldDarbouxEigen`,
  `Papers.arxiv_2601_13634.nFoldDarbouxU`, `Papers.arxiv_2601_13634.nFoldDarbouxV`,
  `Papers.arxiv_2601_13634.HasNonzeroPrefixWronskiansAt`,
  `Papers.arxiv_2601_13634.HasNonzeroPrefixWronskians`: the `N`-fold Wronskian Darboux maps,
  nonvanishing prefix-Wronskian predicates, `N = 0, 1, 2` explicit reductions, `K → K + 1`
  recurrences, and smoothness preservation.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 3 (Theorem 2, lines 176–274):
  `spatialWronskian`, `nFoldDarbouxEigen`, `nFoldDarbouxU`, `nFoldDarbouxV`,
  `nFoldDarbouxEigen_succ_eq_oneFoldDarbouxEigen`, `nFoldDarbouxU_succ_eq_oneFoldDarbouxU`,
  `nFoldDarbouxV_succ_eq_oneFoldDarbouxV`.
- `Damping_FC_Burger..tex`, Section 4.2 (eq. 34, lines 308–313):
  `nFoldDarbouxU_pair_eq`, `nFoldDarbouxV_pair_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology

/-! ### Spatial Wronskians and Finite-Order Slice Helpers -/

section SpatialWronskian

/-- The `K × K` spatial `x`-derivative Wronskian matrix of `ψs` at `(x, y, t)`. -/
noncomputable def spatialWronskianMatrix {K : ℕ} (ψs : Fin K → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  ODE.analyticWronskianMatrix (fun j x' ↦ ψs j x' y t) x

theorem spatialWronskianMatrix_def {K : ℕ} (ψs : Fin K → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskianMatrix ψs x y t =
      ODE.analyticWronskianMatrix (fun j x' ↦ ψs j x' y t) x := rfl

theorem spatialWronskianMatrix_apply {K : ℕ} (ψs : Fin K → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (i j : Fin K) :
    spatialWronskianMatrix ψs x y t i j = (partialX^[i.val] (ψs j)) x y t := by
  simp [spatialWronskianMatrix, ODE.analyticWronskianMatrix_apply, partialX_iterate_apply]

/-- The spatial `x`-derivative Wronskian determinant `W(ψ_1, …, ψ_K)(x, y, t)`. -/
noncomputable def spatialWronskian {K : ℕ} (ψs : Fin K → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  ODE.analyticWronskian (fun j x' ↦ ψs j x' y t) x

theorem spatialWronskian_def {K : ℕ} (ψs : Fin K → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskian ψs x y t = ODE.analyticWronskian (fun j x' ↦ ψs j x' y t) x := rfl

@[simp, grind =]
theorem spatialWronskian_apply {K : ℕ} (ψs : Fin K → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskian ψs x y t = ODE.analyticWronskian (fun j x' ↦ ψs j x' y t) x := rfl

/-- The empty spatial Wronskian is identically `1`. -/
theorem spatialWronskian_zero (ψs : Fin 0 → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskian ψs x y t = 1 := by
  simp [spatialWronskian_apply]

/-- The `1 × 1` spatial Wronskian evaluates to the single entry `ψs 0 x y t`. -/
theorem spatialWronskian_one (ψs : Fin 1 → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskian ψs x y t = ψs 0 x y t := by
  simp [spatialWronskian_apply]

/-- Explicit `2 × 2` formula for `spatialWronskian`. -/
theorem spatialWronskian_two (ψs : Fin 2 → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskian ψs x y t =
      ψs 0 x y t * partialX (ψs 1) x y t - partialX (ψs 0) x y t * ψs 1 x y t := by
  rw [spatialWronskian_apply, ODE.analyticWronskian_two]; rfl

/-- Explicit `2 × 2` formula for the spatial Wronskian of a pair `![f, g]`. -/
theorem spatialWronskian_pair (f g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialWronskian ![f, g] x y t =
      f x y t * partialX g x y t - partialX f x y t * g x y t := by
  simpa using spatialWronskian_two ![f, g] x y t

/-- Slice `x`-germ invariance of `spatialWronskian`. -/
theorem spatialWronskian_congr_sliceX {K : ℕ} {ψs ψs' : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : ∀ j, (fun x' ↦ ψs j x' y t) =ᶠ[𝓝 x] (fun x' ↦ ψs' j x' y t)) :
    spatialWronskian ψs x y t = spatialWronskian ψs' x y t := by
  rw [spatialWronskian_apply, spatialWronskian_apply]
  exact ODE.analyticWronskian_congr h

/-- Three-dimensional neighborhood germ invariance of `spatialWronskian`. -/
theorem spatialWronskian_congr_nhds {K : ℕ} {ψs ψs' : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : ∀ j, uncurry3 (ψs j) =ᶠ[𝓝 (x, y, t)] uncurry3 (ψs' j)) :
    spatialWronskian ψs x y t = spatialWronskian ψs' x y t :=
  spatialWronskian_congr_sliceX fun j ↦ eventuallyEq_sliceX (h j)

/-- Neighborhood germ equality of `spatialWronskian` when all entries agree near `(x, y, t)`. -/
theorem eventuallyEq_spatialWronskian_nhds {K : ℕ} {ψs ψs' : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : ∀ j, uncurry3 (ψs j) =ᶠ[𝓝 (x, y, t)] uncurry3 (ψs' j)) :
    uncurry3 (spatialWronskian ψs) =ᶠ[𝓝 (x, y, t)] uncurry3 (spatialWronskian ψs') :=
  (Filter.eventually_all.mpr fun j ↦ (h j).eventuallyEq_nhds).mono
    fun _ hp ↦ spatialWronskian_congr_nhds hp

/-- `C^∞` smoothness at `(x, y, t)` of `spatialWronskian` from `C^∞` entries. -/
theorem contDiffAt_spatialWronskian {K : ℕ} {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t)) :
    ContDiffAt ℝ ∞ (uncurry3 (spatialWronskian ψs)) (x, y, t) := by
  have hdet : uncurry3 (spatialWronskian ψs) = fun p ↦ ∑ σ : Equiv.Perm (Fin K),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin K, uncurry3 (partialX^[(σ i).val] (ψs i)) p := by
    ext p
    simp only [uncurry3_apply, spatialWronskian_apply, ODE.analyticWronskian_def,
      Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ODE.analyticWronskianMatrix_apply,
      partialX_iterate_apply]
  rw [hdet]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_prod fun i _ ↦ contDiffAt_partialX_iterate (σ i).val (hψ i))

/-- Global `C^∞` smoothness of `spatialWronskian` from globally `C^∞` entries. -/
theorem contDiff_spatialWronskian {K : ℕ} {ψs : Fin K → ℝ → ℝ → ℝ → ℝ}
    (hψ : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j))) :
    ContDiff ℝ ∞ (uncurry3 (spatialWronskian ψs)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_spatialWronskian fun j ↦ (hψ j).contDiffAt

/-- Neighborhood equality between `partialX`, `partialY`, `partialT` and directional `fderiv`s for
`C¹` fields at `(x, y, t)`. -/
theorem eventuallyEq_partial_fderiv_nat {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 1 (uncurry3 f) (x, y, t)) :
    (uncurry3 (partialX f) =ᶠ[𝓝 (x, y, t)] fun p ↦ fderiv ℝ (uncurry3 f) p (1, 0, 0)) ∧
    (uncurry3 (partialY f) =ᶠ[𝓝 (x, y, t)] fun p ↦ fderiv ℝ (uncurry3 f) p (0, 1, 0)) ∧
    (uncurry3 (partialT f) =ᶠ[𝓝 (x, y, t)] fun p ↦ fderiv ℝ (uncurry3 f) p (0, 0, 1)) := by
  have hev := hf.eventually (by simp)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hev] with ⟨x', y', t'⟩ hq
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x'
      ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' (y', t')))).deriv
  · filter_upwards [hev] with ⟨x', y', t'⟩ hq
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y'
      ((hasDerivAt_const y' x').prodMk
        ((hasDerivAt_id' y').prodMk (hasDerivAt_const y' t')))).deriv
  · filter_upwards [hev] with ⟨x', y', t'⟩ hq
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t'
      ((hasDerivAt_const t' x').prodMk
        ((hasDerivAt_const t' y').prodMk (hasDerivAt_id' t')))).deriv

private lemma contDiffAt_fderiv_apply_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (w : ℝ × ℝ × ℝ) (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (fun p ↦ fderiv ℝ (uncurry3 f) p w) (x, y, t) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp (x, y, t)
    (hf.fderiv_right (by norm_cast))

/-- Finite-order regularity preservation for `partialX`: `C^(k + 1)` implies `C^k`. -/
theorem contDiffAt_partialX_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialX f)) (x, y, t) :=
  (contDiffAt_fderiv_apply_nat (1, 0, 0) hf).congr_of_eventuallyEq
    (eventuallyEq_partial_fderiv_nat (hf.of_le (by norm_cast; omega))).1

/-- Finite-order regularity preservation for `partialY`: `C^(k + 1)` implies `C^k`. -/
theorem contDiffAt_partialY_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialY f)) (x, y, t) :=
  (contDiffAt_fderiv_apply_nat (0, 1, 0) hf).congr_of_eventuallyEq
    (eventuallyEq_partial_fderiv_nat (hf.of_le (by norm_cast; omega))).2.1

/-- Finite-order regularity preservation for `partialT`: `C^(k + 1)` implies `C^k`. -/
theorem contDiffAt_partialT_nat {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialT f)) (x, y, t) :=
  (contDiffAt_fderiv_apply_nat (0, 0, 1) hf).congr_of_eventuallyEq
    (eventuallyEq_partial_fderiv_nat (hf.of_le (by norm_cast; omega))).2.2

/-- Finite-order regularity preservation for `partialX^[n]`: `C^(k + n)` implies `C^k`. -/
theorem contDiffAt_partialX_iterate_nat_real {k n : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + n : ℕ) (uncurry3 f) (x, y, t)) :
    ContDiffAt ℝ k (uncurry3 (partialX^[n] f)) (x, y, t) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiffAt_partialX_nat (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hf))

/-- Finite-order smoothness of `spatialWronskian`: `C^(n + (K - 1))` entries yield a `C^n`
spatial Wronskian. -/
theorem contDiffAt_spatialWronskian_nat {K n : ℕ} {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ : ∀ j, ContDiffAt ℝ (n + (K - 1) : ℕ) (uncurry3 (ψs j)) (x, y, t)) :
    ContDiffAt ℝ n (uncurry3 (spatialWronskian ψs)) (x, y, t) := by
  have hdet : uncurry3 (spatialWronskian ψs) = fun p ↦ ∑ σ : Equiv.Perm (Fin K),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin K, uncurry3 (partialX^[(σ i).val] (ψs i)) p := by
    ext p
    simp only [uncurry3_apply, spatialWronskian_apply, ODE.analyticWronskian_def,
      Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ODE.analyticWronskianMatrix_apply,
      partialX_iterate_apply]
  rw [hdet]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ by
    have hle : n + (σ i).val ≤ n + (K - 1) := by have := (σ i).isLt; omega
    exact contDiffAt_partialX_iterate_nat_real ((hψ i).of_le (by exact_mod_cast hle)))

/-- **Common-factor scaling** for spatial Wronskians on `x`-slice `C^K` fields. -/
theorem spatialWronskian_mul_left {K : ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hg : ContDiffAt ℝ K (fun x' ↦ g x' y t) x)
    (hψ : ∀ j, ContDiffAt ℝ K (fun x' ↦ ψs j x' y t) x) :
    spatialWronskian (fun j x' y' t' ↦ g x' y' t' * ψs j x' y' t') x y t =
      (g x y t) ^ K * spatialWronskian ψs x y t := by
  rw [spatialWronskian_apply, spatialWronskian_apply]
  exact ODE.analyticWronskian_mul_left hg hψ

/-- **Sylvester–Jacobi `2 × 2` spatial Wronskian identity**:
`W(W(ψs, f), W(ψs, g)) = W(ψs) · W(ψs, f, g)`. -/
theorem spatialWronskian_pair_wronskian {K : ℕ} {ψs : Fin K → ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ : ∀ i, ContDiffAt ℝ (K + 1 : ℕ) (fun x' ↦ ψs i x' y t) x)
    (hf : ContDiffAt ℝ (K + 1 : ℕ) (fun x' ↦ f x' y t) x)
    (hg : ContDiffAt ℝ (K + 1 : ℕ) (fun x' ↦ g x' y t) x) :
    spatialWronskian
      ![fun x' y' t' ↦ spatialWronskian (Fin.snoc ψs f) x' y' t',
        fun x' y' t' ↦ spatialWronskian (Fin.snoc ψs g) x' y' t'] x y t =
      spatialWronskian ψs x y t * spatialWronskian (Fin.snoc (Fin.snoc ψs f) g) x y t := by
  have hsnoc : ∀ (h : ℝ → ℝ → ℝ → ℝ),
      (fun j x' ↦ Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψs h j x' y t) =
        Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun j x' ↦ ψs j x' y t) (fun x' ↦ h x' y t) := by
    intro h; ext j x'; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
  have hsnoc2 : (fun j x' ↦ Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ)
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψs f) g j x' y t) =
      Fin.snoc (α := fun _ ↦ ℝ → ℝ)
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun j x' ↦ ψs j x' y t) (fun x' ↦ f x' y t))
        (fun x' ↦ g x' y t) := by
    ext j x'
    refine Fin.lastCases (by simp) (fun k ↦ by
      simp only [Fin.snoc_castSucc]; exact congrFun (congrFun (hsnoc f) k) x') j
  have hvec : (fun j x' ↦
      ![fun x'' y' t' ↦ spatialWronskian (Fin.snoc ψs f) x'' y' t',
        fun x'' y' t' ↦ spatialWronskian (Fin.snoc ψs g) x'' y' t'] j x' y t) =
      ![fun x' ↦ ODE.analyticWronskian
          (Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun j z ↦ ψs j z y t) (fun z ↦ f z y t)) x',
        fun x' ↦ ODE.analyticWronskian
          (Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun j z ↦ ψs j z y t) (fun z ↦ g z y t)) x'] := by
    ext j x'; fin_cases j <;> simp [spatialWronskian_apply, hsnoc]
  rw [spatialWronskian_apply, hvec, ODE.analyticWronskian_pair_wronskian hψ hf hg,
    spatialWronskian_apply, spatialWronskian_apply, hsnoc2]

private lemma partialX_logField_div_slice {f g : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 3 (fun x' ↦ f x' y t) x) (hg : ContDiffAt ℝ 3 (fun x' ↦ g x' y t) x)
    (hf0 : f x y t ≠ 0) (hg0 : g x y t ≠ 0) :
    let q : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦ f x' y' t' / g x' y' t'
    partialX (logField q) x y t =
        partialX (logField f) x y t - partialX (logField g) x y t ∧
      partialX (partialX (logField q)) x y t =
        partialX (partialX (logField f)) x y t - partialX (partialX (logField g)) x y t ∧
      partialX (partialX (partialX (logField q))) x y t =
        partialX (partialX (partialX (logField f))) x y t -
          partialX (partialX (partialX (logField g))) x y t := by
  intro q
  have hlogf := hf.log hf0; have hlogg := hg.log hg0
  have hlogf1 := hlogf.derivWithin (m := 2) (by norm_num)
  have hlogg1 := hlogg.derivWithin (m := 2) (by norm_num)
  have hev0 := eventuallyEq_sliceX_logField_div hf.continuousAt hg.continuousAt hf0 hg0
  have h1_ev : (fun x' ↦ partialX (logField q) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ partialX (logField f) x' y t - partialX (logField g) x' y t := by
    refine hev0.deriv.trans ?_
    filter_upwards [hlogf.eventually (by simp), hlogg.eventually (by simp)] with x' hfx hgx
    exact deriv_fun_sub (hfx.differentiableAt (by simp)) (hgx.differentiableAt (by simp))
  have h2_ev : (fun x' ↦ partialX (partialX (logField q)) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ partialX (partialX (logField f)) x' y t -
        partialX (partialX (logField g)) x' y t := by
    refine h1_ev.deriv.trans ?_
    filter_upwards [hlogf1.eventually (by simp), hlogg1.eventually (by simp)] with x' hfx hgx
    exact deriv_fun_sub (hfx.differentiableAt (by simp)) (hgx.differentiableAt (by simp))
  refine ⟨h1_ev.self_of_nhds, h2_ev.self_of_nhds, ?_⟩
  rw [partialX_apply, h2_ev.deriv_eq]
  exact deriv_fun_sub ((hlogf1.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hlogg1.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

end SpatialWronskian

/-! ### N-Fold Darboux Maps, Reductions, Recurrence, and Smoothness -/

section NFoldDarbouxDefs

/-- Restricts an `N`-tuple of eigenfunctions to its first `r ≤ N` entries. -/
def prefixEigenTuple {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) {r : ℕ} (hr : r ≤ N) :
    Fin r → ℝ → ℝ → ℝ → ℝ :=
  fun i ↦ ψs (Fin.castLE hr i)

theorem prefixEigenTuple_def {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) {r : ℕ} (hr : r ≤ N) :
    prefixEigenTuple ψs hr = fun i ↦ ψs (Fin.castLE hr i) := rfl

@[simp, grind =]
theorem prefixEigenTuple_apply {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) {r : ℕ} (hr : r ≤ N)
    (i : Fin r) : prefixEigenTuple ψs hr i = ψs (Fin.castLE hr i) := rfl

/-- `N`-fold Wronskian Darboux dressed eigenfunction `ψ[N] = W(ψ_1, …, ψ_N, ψ) / W(ψ_1, …, ψ_N)`. -/
noncomputable def nFoldDarbouxEigen {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  spatialWronskian (Fin.snoc ψs ψ) x y t / spatialWronskian ψs x y t

theorem nFoldDarbouxEigen_def {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) :
    nFoldDarbouxEigen ψs ψ =
      fun x y t ↦ spatialWronskian (Fin.snoc ψs ψ) x y t / spatialWronskian ψs x y t := rfl

@[simp, grind =]
theorem nFoldDarbouxEigen_apply {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    nFoldDarbouxEigen ψs ψ x y t =
      spatialWronskian (Fin.snoc ψs ψ) x y t / spatialWronskian ψs x y t := rfl

/-- First `N`-fold Darboux dressed potential `u[N] = u + 3 Λ(t) ∂_x² log W(ψ_1, …, ψ_N)`. -/
noncomputable def nFoldDarbouxU {N : ℕ} (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u x y t + 3 * Λ t * partialX (partialX (logField (spatialWronskian ψs))) x y t

theorem nFoldDarbouxU_def {N : ℕ} (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) :
    nFoldDarbouxU Λ u ψs = fun x y t ↦
      u x y t + 3 * Λ t * partialX (partialX (logField (spatialWronskian ψs))) x y t := rfl

@[simp, grind =]
theorem nFoldDarbouxU_apply {N : ℕ} (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxU Λ u ψs x y t =
      u x y t + 3 * Λ t * partialX (partialX (logField (spatialWronskian ψs))) x y t := rfl

/-- Second `N`-fold Darboux dressed potential `v[N]` expressed via the prefix Wronskians
`W(ψ_1, …, ψ_r)` for `1 ≤ r ≤ N`. -/
noncomputable def nFoldDarbouxV {N : ℕ} (Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  v x y t + (N : ℝ) * partialX u x y t +
    3 * Λ t * ∑ r : Fin N,
      (partialX (logField fun x' y' t' ↦
          spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
            spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t') x y t *
        partialX (partialX (logField fun x' y' t' ↦
          spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
            spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t')) x y t +
        partialX (partialX (partialX (logField
          (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)))))) x y t)

theorem nFoldDarbouxV_def {N : ℕ} (Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) :
    nFoldDarbouxV Λ u v ψs = fun x y t ↦
      v x y t + (N : ℝ) * partialX u x y t +
        3 * Λ t * ∑ r : Fin N,
          (partialX (logField fun x' y' t' ↦
              spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
                spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t') x y t *
            partialX (partialX (logField fun x' y' t' ↦
              spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
                spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t')) x y t +
            partialX (partialX (partialX (logField
              (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)))))) x y t) := rfl

@[simp, grind =]
theorem nFoldDarbouxV_apply {N : ℕ} (Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxV Λ u v ψs x y t =
      v x y t + (N : ℝ) * partialX u x y t +
        3 * Λ t * ∑ r : Fin N,
          (partialX (logField fun x' y' t' ↦
              spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
                spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t') x y t *
            partialX (partialX (logField fun x' y' t' ↦
              spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
                spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t')) x y t +
            partialX (partialX (partialX (logField
              (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)))))) x y t) := rfl

/-- Pointwise nonvanishing of all prefix spatial Wronskians `W(ψ_1, …, ψ_r)` (`r ≤ N`) at
`(x, y, t)`. -/
def HasNonzeroPrefixWronskiansAt {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  ∀ (r : ℕ) (hr : r ≤ N), spatialWronskian (prefixEigenTuple ψs hr) x y t ≠ 0

theorem hasNonzeroPrefixWronskiansAt_def {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    HasNonzeroPrefixWronskiansAt ψs x y t =
      ∀ (r : ℕ) (hr : r ≤ N), spatialWronskian (prefixEigenTuple ψs hr) x y t ≠ 0 := rfl

@[simp, grind =]
theorem hasNonzeroPrefixWronskiansAt_iff {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    HasNonzeroPrefixWronskiansAt ψs x y t ↔
      ∀ (r : ℕ) (hr : r ≤ N), spatialWronskian (prefixEigenTuple ψs hr) x y t ≠ 0 := Iff.rfl

/-- Equivalence between `HasNonzeroPrefixWronskiansAt` and nonvanishing on positive prefixes
`1 ≤ r ≤ N`. -/
theorem hasNonzeroPrefixWronskiansAt_iff_pos {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    HasNonzeroPrefixWronskiansAt ψs x y t ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ (hr : r ≤ N),
        spatialWronskian (prefixEigenTuple ψs hr) x y t ≠ 0 := by
  constructor
  · intro h r _ hr; exact h r hr
  · intro h r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp
    · exact h r hr1 hr

/-- Global nonvanishing of all prefix spatial Wronskians on `ℝ³`. -/
def HasNonzeroPrefixWronskians {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, HasNonzeroPrefixWronskiansAt ψs x y t

theorem hasNonzeroPrefixWronskians_def {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) :
    HasNonzeroPrefixWronskians ψs = ∀ x y t, HasNonzeroPrefixWronskiansAt ψs x y t := rfl

@[simp, grind =]
theorem hasNonzeroPrefixWronskians_iff {N : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ) :
    HasNonzeroPrefixWronskians ψs ↔ ∀ x y t, HasNonzeroPrefixWronskiansAt ψs x y t := Iff.rfl

theorem HasNonzeroPrefixWronskiansAt.self {N : ℕ} {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : HasNonzeroPrefixWronskiansAt ψs x y t) : spatialWronskian ψs x y t ≠ 0 := by
  simpa [prefixEigenTuple_def] using h N le_rfl

theorem HasNonzeroPrefixWronskiansAt.init {K : ℕ} {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : HasNonzeroPrefixWronskiansAt ψs x y t) :
    HasNonzeroPrefixWronskiansAt (Fin.init ψs) x y t := fun r hr ↦ by
  have heq : prefixEigenTuple (Fin.init ψs) hr = prefixEigenTuple ψs (Nat.le_succ_of_le hr) := by
    ext i x' y' t'; rfl
  rw [heq]; exact h r (Nat.le_succ_of_le hr)

theorem HasNonzeroPrefixWronskiansAt.prefix {N r : ℕ} {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h : HasNonzeroPrefixWronskiansAt ψs x y t) (hr : r ≤ N) :
    HasNonzeroPrefixWronskiansAt (prefixEigenTuple ψs hr) x y t := fun k hk ↦ by
  have heq : prefixEigenTuple (prefixEigenTuple ψs hr) hk = prefixEigenTuple ψs (hk.trans hr) := by
    ext i x' y' t'; rfl
  rw [heq]; exact h k (hk.trans hr)

/-- Finite-order neighborhood persistence of `HasNonzeroPrefixWronskiansAt`. -/
theorem hasNonzeroPrefixWronskiansAt_eventually_nhds_nat {N : ℕ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ : ∀ j, ContDiffAt ℝ (N - 1 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t) :
    ∀ᶠ p in 𝓝 (x, y, t), HasNonzeroPrefixWronskiansAt ψs p.1 p.2.1 p.2.2 := by
  have hall : ∀ k : Fin (N + 1), ∀ᶠ p in 𝓝 (x, y, t),
      spatialWronskian (prefixEigenTuple ψs (Nat.lt_succ_iff.mp k.isLt)) p.1 p.2.1 p.2.2 ≠ 0 :=
    fun k ↦ by
      have hk := Nat.lt_succ_iff.mp k.isLt
      have hcd : ContDiffAt ℝ 0
          (uncurry3 (spatialWronskian (prefixEigenTuple ψs hk))) (x, y, t) :=
        contDiffAt_spatialWronskian_nat fun j ↦
          (hψ _).of_le (by exact_mod_cast (by omega : 0 + (k.val - 1) ≤ N - 1))
      exact hcd.continuousAt.eventually_ne (hW k.val hk)
  exact (Filter.eventually_all.mpr hall).mono fun p hp r hr ↦ hp ⟨r, Nat.lt_succ_of_le hr⟩

theorem HasNonzeroPrefixWronskiansAt.eventually_nhds {N : ℕ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t) :
    ∀ᶠ p in 𝓝 (x, y, t), HasNonzeroPrefixWronskiansAt ψs p.1 p.2.1 p.2.2 :=
  hasNonzeroPrefixWronskiansAt_eventually_nhds_nat
    (fun j ↦ (hψ j).of_le (by simp)) hW

/-- Gauge normalization `normPotential H Λ` commutes with `nFoldDarbouxU` when `Λ(t) ≠ 0`. -/
theorem normPotential_nFoldDarbouxU {N : ℕ} {H Λ : ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΛ0 : Λ t ≠ 0) :
    normPotential H Λ (nFoldDarbouxU Λ u ψs) x y t =
      nFoldDarbouxU (fun _ ↦ 1) (normPotential H Λ u) ψs x y t := by
  simp only [normPotential_apply, nFoldDarbouxU_apply]; field_simp [hΛ0]; ring

/-- Gauge normalization `normPotential H Λ` commutes with `nFoldDarbouxV` when `Λ(t) ≠ 0`. -/
theorem normPotential_nFoldDarbouxV {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hΛ0 : Λ t ≠ 0) :
    normPotential H Λ (nFoldDarbouxV Λ u v ψs) x y t =
      nFoldDarbouxV (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψs x y t := by
  simp only [normPotential_apply, nFoldDarbouxV_apply, partialX_normPotential]
  field_simp [hΛ0]; ring

/-! #### Base Cases (`N = 0, 1`), `N = 2` Formula, and `K → K + 1` Recurrence -/

/-- `N = 0` dressed eigenfunction reduces to the input `ψ`. -/
theorem nFoldDarbouxEigen_zero (ψs : Fin 0 → ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxEigen ψs ψ x y t = ψ x y t := by
  have hsn : Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψs ψ 0 = ψ := by
    simpa using Fin.snoc_last (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ ψs
  simp [nFoldDarbouxEigen_apply, hsn]

/-- `N = 0` first dressed potential reduces to `u`. -/
theorem nFoldDarbouxU_zero (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (ψs : Fin 0 → ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : nFoldDarbouxU Λ u ψs x y t = u x y t := by
  have hW : spatialWronskian ψs = fun _ _ _ ↦ 1 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ spatialWronskian_zero ψs _ _ _
  simp [nFoldDarbouxU_apply, hW, logField_def, partialX_apply, deriv_const]

/-- `N = 0` second dressed potential reduces to `v`. -/
theorem nFoldDarbouxV_zero (Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (ψs : Fin 0 → ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : nFoldDarbouxV Λ u v ψs x y t = v x y t := by
  simp [nFoldDarbouxV_apply]

/-- `N = 1` dressed eigenfunction agrees with `oneFoldDarbouxEigen` wherever `ψs 0` is
`x`-differentiable and nonvanishing. -/
theorem nFoldDarbouxEigen_one_eq_oneFoldDarbouxEigen (ψs : Fin 1 → ℝ → ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ → ℝ) {x y t : ℝ}
    (hψs : DifferentiableAt ℝ (fun x' ↦ ψs 0 x' y t) x) (hne : ψs 0 x y t ≠ 0) :
    nFoldDarbouxEigen ψs ψ x y t = oneFoldDarbouxEigen (ψs 0) ψ x y t := by
  have hsn : Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψs ψ = ![ψs 0, ψ] := by
    ext i x' y' t'
    fin_cases i
    · simp [Fin.snoc]
    · simp [Fin.snoc]
  rw [nFoldDarbouxEigen_apply, hsn, spatialWronskian_pair, spatialWronskian_one,
    oneFoldDarbouxEigen_apply, partialX_logField hψs hne]
  field_simp [hne]

/-- Specialization of `nFoldDarbouxEigen_one_eq_oneFoldDarbouxEigen` to `![ψ₁]`. -/
theorem nFoldDarbouxEigen_singleton (ψ₁ ψ : ℝ → ℝ → ℝ → ℝ) {x y t : ℝ}
    (hψ₁ : DifferentiableAt ℝ (fun x' ↦ ψ₁ x' y t) x) (hne : ψ₁ x y t ≠ 0) :
    nFoldDarbouxEigen ![ψ₁] ψ x y t = oneFoldDarbouxEigen ψ₁ ψ x y t :=
  nFoldDarbouxEigen_one_eq_oneFoldDarbouxEigen ![ψ₁] ψ hψ₁ hne

/-- `N = 1` first dressed potential coincides everywhere with `oneFoldDarbouxU`. -/
theorem nFoldDarbouxU_one_eq_oneFoldDarbouxU (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin 1 → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxU Λ u ψs x y t = oneFoldDarbouxU Λ u (ψs 0) x y t := by
  have hW : spatialWronskian ψs = ψs 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ spatialWronskian_one ψs _ _ _
  simp [nFoldDarbouxU_apply, oneFoldDarbouxU_apply, hW]

/-- Specialization of `nFoldDarbouxU_one_eq_oneFoldDarbouxU` to `![ψ₁]`. -/
theorem nFoldDarbouxU_singleton (Λ : ℝ → ℝ) (u ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxU Λ u ![ψ₁] x y t = oneFoldDarbouxU Λ u ψ₁ x y t :=
  nFoldDarbouxU_one_eq_oneFoldDarbouxU Λ u ![ψ₁] x y t

/-- `N = 1` second dressed potential coincides everywhere with `oneFoldDarbouxV`. -/
theorem nFoldDarbouxV_one_eq_oneFoldDarbouxV (Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (ψs : Fin 1 → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxV Λ u v ψs x y t = oneFoldDarbouxV Λ u v (ψs 0) x y t := by
  have hW1 : spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt (0 : Fin 1).isLt)) = ψs 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
      rw [spatialWronskian_one]; rfl
  have hW0 : spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt (0 : Fin 1).isLt)) =
      fun _ _ _ ↦ 1 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ spatialWronskian_zero _ _ _ _
  simp only [nFoldDarbouxV_apply, oneFoldDarbouxV_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hW1, hW0, div_one, Nat.cast_one, one_mul]

/-- Specialization of `nFoldDarbouxV_one_eq_oneFoldDarbouxV` to `![ψ₁]`. -/
theorem nFoldDarbouxV_singleton (Λ : ℝ → ℝ) (u v ψ₁ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxV Λ u v ![ψ₁] x y t = oneFoldDarbouxV Λ u v ψ₁ x y t :=
  nFoldDarbouxV_one_eq_oneFoldDarbouxV Λ u v ![ψ₁] x y t

/-- Explicit `N = 2` formula for the first Darboux dressed potential `u[2]`. -/
theorem nFoldDarbouxU_pair_eq (Λ : ℝ → ℝ) (u ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxU Λ u ![ψ₁, ψ₂] x y t =
      u x y t + 3 * Λ t * partialX (partialX (logField (spatialWronskian ![ψ₁, ψ₂]))) x y t :=
  rfl

private lemma spatialWronskian_prefix_of_eq_zero {N r : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ)
    (h : r = 0) (hr : r ≤ N) :
    spatialWronskian (prefixEigenTuple ψs hr) = fun _ _ _ ↦ 1 := by
  subst h; exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ spatialWronskian_zero _ _ _ _

private lemma spatialWronskian_prefix_of_eq_one {N r : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ)
    (h : r = 1) (hr : r ≤ N) :
    spatialWronskian (prefixEigenTuple ψs hr) = ψs ⟨0, (h ▸ Nat.zero_lt_one).trans_le hr⟩ := by
  subst h
  exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
    rw [spatialWronskian_one]; rfl

private lemma spatialWronskian_prefix_of_eq_self {N r : ℕ} (ψs : Fin N → ℝ → ℝ → ℝ → ℝ)
    (h : r = N) (hr : r ≤ N) :
    spatialWronskian (prefixEigenTuple ψs hr) = spatialWronskian ψs := by
  subst h
  have heq : prefixEigenTuple ψs hr = ψs := by ext i x' y' t'; rfl
  rw [heq]

/-- Explicit `N = 2` formula for the second Darboux dressed potential `v[2]`. -/
theorem nFoldDarbouxV_pair_eq (Λ : ℝ → ℝ) (u v ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nFoldDarbouxV Λ u v ![ψ₁, ψ₂] x y t =
      v x y t + 2 * partialX u x y t +
        3 * Λ t *
          (partialX (logField ψ₁) x y t * partialX (partialX (logField ψ₁)) x y t +
            partialX (partialX (partialX (logField ψ₁))) x y t +
            partialX (logField fun x' y' t' ↦
              spatialWronskian ![ψ₁, ψ₂] x' y' t' / ψ₁ x' y' t') x y t *
            partialX (partialX (logField fun x' y' t' ↦
              spatialWronskian ![ψ₁, ψ₂] x' y' t' / ψ₁ x' y' t')) x y t +
            partialX (partialX (partialX (logField (spatialWronskian ![ψ₁, ψ₂])))) x y t) := by
  have hW0 : spatialWronskian
      (prefixEigenTuple ![ψ₁, ψ₂] (Nat.le_of_lt (0 : Fin 2).isLt)) = fun _ _ _ ↦ 1 :=
    spatialWronskian_prefix_of_eq_zero ![ψ₁, ψ₂] rfl _
  have hW1 : spatialWronskian
      (prefixEigenTuple ![ψ₁, ψ₂] (Nat.succ_le_of_lt (0 : Fin 2).isLt)) = ψ₁ :=
    spatialWronskian_prefix_of_eq_one ![ψ₁, ψ₂] rfl _
  have hW2 : ∀ hr : (Nat.succ 0).succ ≤ 2,
      spatialWronskian (prefixEigenTuple ![ψ₁, ψ₂] hr) = spatialWronskian ![ψ₁, ψ₂] :=
    fun hr ↦ spatialWronskian_prefix_of_eq_self ![ψ₁, ψ₂] rfl hr
  rw [nFoldDarbouxV_apply, Fin.sum_univ_two]
  change _ = v x y t + 2 * partialX u x y t + _
  rw [hW0, hW1, hW2]
  simp only [div_one]
  ring

/-- Splitting an `(K + 1)`-tuple as `Fin.snoc (Fin.init ψs) (ψs (Fin.last K))`. -/
theorem snoc_init_last {K : ℕ} (ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ) :
    Fin.snoc (Fin.init ψs) (ψs (Fin.last K)) = ψs := by
  ext i x' y' t'; refine Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) i

/-- Regularity at `(x, y, t)` for `Fin.snoc ψs ψ` from regularity of `ψs` and `ψ`. -/
theorem contDiffAt_snoc_uncurry3 {K : ℕ} {n : ℕ∞ω}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψs : ∀ i, ContDiffAt ℝ n (uncurry3 (ψs i)) (x, y, t))
    (hψ : ContDiffAt ℝ n (uncurry3 ψ) (x, y, t)) (j : Fin (K + 1)) :
    ContDiffAt ℝ n (uncurry3 (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψs ψ j)) (x, y, t) := by
  by_cases hj : j = Fin.last K
  · subst hj; simpa using hψ
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simpa using hψs i

/-- Finite-order `x`-slice regularity of `spatialWronskian`. -/
theorem contDiffAt_sliceX_spatialWronskian_nat {K n : ℕ}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ : ∀ j, ContDiffAt ℝ (n + (K - 1) : ℕ) (fun x' ↦ ψs j x' y t) x) :
    ContDiffAt ℝ n (fun x' ↦ spatialWronskian ψs x' y t) x :=
  ODE.contDiffAt_analyticWronskian hψ

/-- Finite-order inductive step for the dressed eigenfunction `ψ[K + 1]`. -/
theorem nFoldDarbouxEigen_succ_eq_oneFoldDarbouxEigen_nat {K : ℕ}
    {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψs : ∀ j, ContDiffAt ℝ (K + 2 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (hψ : ContDiffAt ℝ (K + 2 : ℕ) (uncurry3 ψ) (x, y, t))
    (hW0 : spatialWronskian (Fin.init ψs) x y t ≠ 0)
    (hW1 : spatialWronskian ψs x y t ≠ 0) :
    nFoldDarbouxEigen ψs ψ x y t =
      oneFoldDarbouxEigen (nFoldDarbouxEigen (Fin.init ψs) (ψs (Fin.last K)))
        (nFoldDarbouxEigen (Fin.init ψs) ψ) x y t := by
  let ψ₀ := Fin.init ψs
  let ψK := ψs (Fin.last K)
  let φK := nFoldDarbouxEigen ψ₀ ψK
  let χK := nFoldDarbouxEigen ψ₀ ψ
  have hsn : Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψK = ψs := snoc_init_last ψs
  have hW0_cd : ContDiffAt ℝ 2 (fun x' ↦ spatialWronskian ψ₀ x' y t) x :=
    contDiffAt_sliceX (contDiffAt_spatialWronskian_nat fun j ↦
      (hψs j.castSucc).of_le (by exact_mod_cast (by omega : 2 + (K - 1) ≤ K + 2)))
  have hW1_cd : ContDiffAt ℝ 2 (fun x' ↦
      spatialWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψK) x' y t) x := by
    rw [hsn]
    exact contDiffAt_sliceX (contDiffAt_spatialWronskian_nat fun j ↦
      (hψs j).of_le (by exact_mod_cast (by omega : 2 + (K + 1 - 1) ≤ K + 2)))
  have hWχ_cd : ContDiffAt ℝ 2 (fun x' ↦
      spatialWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψ) x' y t) x :=
    contDiffAt_sliceX (contDiffAt_spatialWronskian_nat fun j ↦
      (contDiffAt_snoc_uncurry3 (fun i ↦ hψs i.castSucc) hψ j).of_le
        (by exact_mod_cast (by omega : 2 + (K + 1 - 1) ≤ K + 2)))
  have hφK_cd : ContDiffAt ℝ 2 (fun x' ↦ φK x' y t) x := hW1_cd.div hW0_cd hW0
  have hφK_ne : φK x y t ≠ 0 := by
    simp only [φK, nFoldDarbouxEigen_apply, hsn]; exact div_ne_zero hW1 hW0
  have hmul : spatialWronskian ![φK, χK] x y t =
      (spatialWronskian ψ₀ x y t)⁻¹ ^ 2 *
        spatialWronskian
          ![fun x' y' t' ↦
              spatialWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψK) x' y' t',
            fun x' y' t' ↦
              spatialWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψ) x' y' t']
          x y t := by
    have hvec : ![φK, χK] = fun j x' y' t' ↦ (spatialWronskian ψ₀ x' y' t')⁻¹ *
        (![fun x'' y'' t'' ↦
             spatialWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψK) x'' y'' t'',
           fun x'' y'' t'' ↦
             spatialWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψ) x'' y'' t'']
          j x' y' t') := by
      ext j x' y' t'
      fin_cases j <;> simp [φK, χK, nFoldDarbouxEigen_apply, div_eq_inv_mul]
    rw [hvec]
    exact spatialWronskian_mul_left (hW0_cd.inv hW0) fun j ↦ by
      fin_cases j <;> [exact hW1_cd; exact hWχ_cd]
  have hSJ := spatialWronskian_pair_wronskian (ψs := ψ₀) (f := ψK) (g := ψ) (x := x) (y := y)
    (t := t)
    (fun i ↦ (contDiffAt_sliceX (hψs i.castSucc)).of_le
      (by exact_mod_cast (by omega : K + 1 ≤ K + 2)))
    ((contDiffAt_sliceX (hψs (Fin.last K))).of_le (by exact_mod_cast (by omega : K + 1 ≤ K + 2)))
    ((contDiffAt_sliceX hψ).of_le (by exact_mod_cast (by omega : K + 1 ≤ K + 2)))
  rw [oneFoldDarbouxEigen_apply, partialX_logField (hφK_cd.differentiableAt (by simp)) hφK_ne]
  have hpair : partialX χK x y t - partialX φK x y t / φK x y t * χK x y t =
      spatialWronskian ![φK, χK] x y t / φK x y t := by
    rw [spatialWronskian_pair]; field_simp [hφK_ne]
  rw [hpair, hmul, hSJ, hsn]
  simp only [φK, nFoldDarbouxEigen_apply, hsn]
  field_simp [hW1]
  exact (mul_div_cancel_right₀ _ hW0).symm

/-- Inductive step for the dressed eigenfunction: `(K + 1)`-fold Darboux transformation factors
as a one-fold Darboux transformation on top of the `K`-fold transformation. -/
theorem nFoldDarbouxEigen_succ_eq_oneFoldDarbouxEigen {K : ℕ}
    {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hW0 : spatialWronskian (Fin.init ψs) x y t ≠ 0)
    (hW1 : spatialWronskian ψs x y t ≠ 0) :
    nFoldDarbouxEigen ψs ψ x y t =
      oneFoldDarbouxEigen (nFoldDarbouxEigen (Fin.init ψs) (ψs (Fin.last K)))
        (nFoldDarbouxEigen (Fin.init ψs) ψ) x y t :=
  nFoldDarbouxEigen_succ_eq_oneFoldDarbouxEigen_nat
    (fun j ↦ (hψs j).of_le (by simp)) (hψ.of_le (by simp)) hW0 hW1

/-- Finite-order inductive step for the first dressed potential `u[K + 1]`. -/
theorem nFoldDarbouxU_succ_eq_oneFoldDarbouxU_nat {K : ℕ} (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψs : ∀ j, ContDiffAt ℝ (K + 3 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (hW0 : spatialWronskian (Fin.init ψs) x y t ≠ 0)
    (hW1 : spatialWronskian ψs x y t ≠ 0) :
    nFoldDarbouxU Λ u ψs x y t =
      oneFoldDarbouxU Λ (nFoldDarbouxU Λ u (Fin.init ψs))
        (nFoldDarbouxEigen (Fin.init ψs) (ψs (Fin.last K))) x y t := by
  let ψ₀ := Fin.init ψs
  let ψK := ψs (Fin.last K)
  have hsn : Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψK = ψs := snoc_init_last ψs
  have hW1_cd : ContDiffAt ℝ 3 (fun x' ↦ spatialWronskian ψs x' y t) x :=
    contDiffAt_sliceX_spatialWronskian_nat fun j ↦
      (contDiffAt_sliceX (hψs j)).of_le (by exact_mod_cast (by omega : 3 + (K + 1 - 1) ≤ K + 3))
  have hW0_cd : ContDiffAt ℝ 3 (fun x' ↦ spatialWronskian ψ₀ x' y t) x :=
    contDiffAt_sliceX_spatialWronskian_nat fun j ↦
      (contDiffAt_sliceX (hψs j.castSucc)).of_le
        (by exact_mod_cast (by omega : 3 + (K - 1) ≤ K + 3))
  have hlog := (partialX_logField_div_slice hW1_cd hW0_cd hW1 hW0).2.1
  have heig : nFoldDarbouxEigen ψ₀ ψK =
      fun x' y' t' ↦ spatialWronskian ψs x' y' t' / spatialWronskian ψ₀ x' y' t' := by
    ext x' y' t'; simp only [nFoldDarbouxEigen_apply, hsn]
  rw [oneFoldDarbouxU_apply, nFoldDarbouxU_apply, nFoldDarbouxU_apply, heig, hlog]
  ring

/-- Inductive step for the first dressed potential `u[K + 1]`. -/
theorem nFoldDarbouxU_succ_eq_oneFoldDarbouxU {K : ℕ} (Λ : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW0 : spatialWronskian (Fin.init ψs) x y t ≠ 0)
    (hW1 : spatialWronskian ψs x y t ≠ 0) :
    nFoldDarbouxU Λ u ψs x y t =
      oneFoldDarbouxU Λ (nFoldDarbouxU Λ u (Fin.init ψs))
        (nFoldDarbouxEigen (Fin.init ψs) (ψs (Fin.last K))) x y t :=
  nFoldDarbouxU_succ_eq_oneFoldDarbouxU_nat Λ u (fun j ↦ (hψs j).of_le (by simp)) hW0 hW1

/-- Finite-order inductive step for the second dressed potential `v[K + 1]`. -/
theorem nFoldDarbouxV_succ_eq_oneFoldDarbouxV_nat {K : ℕ} (Λ : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ) {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hψs : ∀ j, ContDiffAt ℝ (K + 3 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (hW0 : spatialWronskian (Fin.init ψs) x y t ≠ 0)
    (hW1 : spatialWronskian ψs x y t ≠ 0) :
    nFoldDarbouxV Λ u v ψs x y t =
      oneFoldDarbouxV Λ (nFoldDarbouxU Λ u (Fin.init ψs))
        (nFoldDarbouxV Λ u v (Fin.init ψs))
        (nFoldDarbouxEigen (Fin.init ψs) (ψs (Fin.last K))) x y t := by
  let ψ₀ := Fin.init ψs
  let ψK := ψs (Fin.last K)
  let φK := nFoldDarbouxEigen ψ₀ ψK
  have hsn : Fin.snoc (α := fun _ ↦ ℝ → ℝ → ℝ → ℝ) ψ₀ ψK = ψs := snoc_init_last ψs
  have hW1_cd : ContDiffAt ℝ 3 (fun x' ↦ spatialWronskian ψs x' y t) x :=
    contDiffAt_sliceX_spatialWronskian_nat fun j ↦
      (contDiffAt_sliceX (hψs j)).of_le (by exact_mod_cast (by omega : 3 + (K + 1 - 1) ≤ K + 3))
  have hW0_cd : ContDiffAt ℝ 3 (fun x' ↦ spatialWronskian ψ₀ x' y t) x :=
    contDiffAt_sliceX_spatialWronskian_nat fun j ↦
      (contDiffAt_sliceX (hψs j.castSucc)).of_le
        (by exact_mod_cast (by omega : 3 + (K - 1) ≤ K + 3))
  have hlog := partialX_logField_div_slice hW1_cd hW0_cd hW1 hW0
  have heig : φK = fun x' y' t' ↦ spatialWronskian ψs x' y' t' / spatialWronskian ψ₀ x' y' t' := by
    ext x' y' t'; simp only [φK, nFoldDarbouxEigen_apply, hsn]
  have hlogW0_x2 : DifferentiableAt ℝ
      (fun x' ↦ partialX (partialX (logField (spatialWronskian ψ₀))) x' y t) x := by
    have h1 : ContDiffAt ℝ 1 (fun x' ↦ deriv (deriv (fun z ↦
        logField (spatialWronskian ψ₀) z y t)) x') x :=
      ((hW0_cd.log hW0).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have heq : (fun x' ↦ partialX (partialX (logField (spatialWronskian ψ₀))) x' y t) =
        fun x' ↦ deriv (deriv (fun z ↦ logField (spatialWronskian ψ₀) z y t)) x' := rfl
    rw [heq]; exact h1.differentiableAt one_ne_zero
  have hd_uK : partialX (nFoldDarbouxU Λ u ψ₀) x y t =
      partialX u x y t +
        3 * Λ t * partialX (partialX (partialX (logField (spatialWronskian ψ₀)))) x y t := by
    simp only [nFoldDarbouxU_apply, partialX_apply]
    exact (hu.hasDerivAt.fun_add (hlogW0_x2.hasDerivAt.const_mul (3 * Λ t))).deriv
  have hpref_succ : ∀ r : Fin K,
      prefixEigenTuple (Fin.init ψs) (Nat.succ_le_of_lt r.isLt) =
        prefixEigenTuple ψs (Nat.succ_le_of_lt r.castSucc.isLt) := by
    intro r; ext i x' y' t'; rfl
  have hpref_le : ∀ r : Fin K,
      prefixEigenTuple (Fin.init ψs) (Nat.le_of_lt r.isLt) =
        prefixEigenTuple ψs (Nat.le_of_lt r.castSucc.isLt) := by
    intro r; ext i x' y' t'; rfl
  have hlast_succ : prefixEigenTuple ψs (Nat.succ_le_of_lt (Fin.last K).isLt) = ψs := by
    ext i x' y' t'; rfl
  have hlast_le : prefixEigenTuple ψs (Nat.le_of_lt (Fin.last K).isLt) = Fin.init ψs := by
    ext i x' y' t'; rfl
  rw [oneFoldDarbouxV_apply, nFoldDarbouxV_apply, nFoldDarbouxV_apply, hd_uK,
    Fin.sum_univ_castSucc]
  simp_rw [hpref_succ, hpref_le]
  rw [hlast_succ, hlast_le]
  change _ = _ + _ + 3 * Λ t * _ + _ + 3 * Λ t * (partialX (logField φK) x y t *
    partialX (partialX (logField φK)) x y t + partialX (partialX (partialX (logField φK))) x y t)
  rw [heig, hlog.2.2]
  push_cast
  ring

/-- Inductive step for the second dressed potential `v[K + 1]`. -/
theorem nFoldDarbouxV_succ_eq_oneFoldDarbouxV {K : ℕ} (Λ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    {ψs : Fin (K + 1) → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW0 : spatialWronskian (Fin.init ψs) x y t ≠ 0)
    (hW1 : spatialWronskian ψs x y t ≠ 0) :
    nFoldDarbouxV Λ u v ψs x y t =
      oneFoldDarbouxV Λ (nFoldDarbouxU Λ u (Fin.init ψs))
        (nFoldDarbouxV Λ u v (Fin.init ψs))
        (nFoldDarbouxEigen (Fin.init ψs) (ψs (Fin.last K))) x y t :=
  nFoldDarbouxV_succ_eq_oneFoldDarbouxV_nat Λ u v hu (fun j ↦ (hψs j).of_le (by simp)) hW0 hW1

/-- `nFoldDarbouxEigen` is `C^∞` at `(x, y, t)` when `ψs, ψ` are `C^∞` and `W(ψs) ≠ 0`. -/
theorem contDiffAt_nFoldDarbouxEigen {N : ℕ} {ψs : Fin N → ℝ → ℝ → ℝ → ℝ}
    {ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hW : spatialWronskian ψs x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (nFoldDarbouxEigen ψs ψ)) (x, y, t) :=
  (contDiffAt_spatialWronskian (contDiffAt_snoc_uncurry3 hψs hψ)).div
    (contDiffAt_spatialWronskian hψs) hW

/-- `nFoldDarbouxEigen` is globally `C^∞` when `ψs, ψ` are `C^∞` and `W(ψs)` is nowhere zero. -/
theorem contDiff_nFoldDarbouxEigen {N : ℕ} {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j))) (hψ : ContDiff ℝ ∞ (uncurry3 ψ))
    (hW : ∀ x y t, spatialWronskian ψs x y t ≠ 0) :
    ContDiff ℝ ∞ (uncurry3 (nFoldDarbouxEigen ψs ψ)) :=
  contDiff_iff_contDiffAt.mpr fun ⟨x, y, t⟩ ↦
    contDiffAt_nFoldDarbouxEigen (fun j ↦ (hψs j).contDiffAt) hψ.contDiffAt (hW x y t)

/-- Smoothness at `(x, y, t)` of `nFoldDarbouxU` for constant scaling `Λ ≡ c`. -/
theorem contDiffAt_nFoldDarbouxU_const {N : ℕ} (c : ℝ) {u : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW : spatialWronskian ψs x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (nFoldDarbouxU (fun _ ↦ c) u ψs)) (x, y, t) :=
  hu.add (contDiffAt_const.mul (contDiffAt_partialX_iterate 2
    (contDiffAt_logField (contDiffAt_spatialWronskian hψs) hW)))

/-- Smoothness at `(x, y, t)` of `nFoldDarbouxV` for constant scaling `Λ ≡ c`. -/
theorem contDiffAt_nFoldDarbouxV_const {N : ℕ} (c : ℝ) {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry3 u) (x, y, t))
    (hv : ContDiffAt ℝ ∞ (uncurry3 v) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t) :
    ContDiffAt ℝ ∞ (uncurry3 (nFoldDarbouxV (fun _ ↦ c) u v ψs)) (x, y, t) := by
  refine (hv.add (contDiffAt_const.mul (contDiffAt_partialX hu))).add (contDiffAt_const.mul ?_)
  refine ContDiffAt.sum fun r _ ↦ ?_
  have hWr1 := contDiffAt_spatialWronskian (ψs := prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt))
    fun i ↦ hψs _
  have hWr0 := contDiffAt_spatialWronskian (ψs := prefixEigenTuple ψs (Nat.le_of_lt r.isLt))
    fun i ↦ hψs _
  have hne1 := hW (r.val + 1) (Nat.succ_le_of_lt r.isLt)
  have hne0 := hW r.val (Nat.le_of_lt r.isLt)
  have hlog_q : ContDiffAt ℝ ∞ (uncurry3 (logField fun x' y' t' ↦
      spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt)) x' y' t' /
        spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt r.isLt)) x' y' t')) (x, y, t) :=
    contDiffAt_logField (hWr1.div hWr0 hne0) (div_ne_zero hne1 hne0)
  have hlog_1 : ContDiffAt ℝ ∞ (uncurry3 (logField
      (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt r.isLt))))) (x, y, t) :=
    contDiffAt_logField hWr1 hne1
  exact ((contDiffAt_partialX hlog_q).mul (contDiffAt_partialX_iterate 2 hlog_q)).add
    (contDiffAt_partialX_iterate 3 hlog_1)

/-- Smoothness at `(x, y, t)` of `normPotential H Λ (nFoldDarbouxU Λ u ψs)` requiring only
continuity and nonvanishing of `Λ` at `t`. -/
theorem contDiffAt_normPotential_nFoldDarbouxU {N : ℕ} {H Λ : ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hΛ : ContinuousAt Λ t) (hΛ0 : Λ t ≠ 0)
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW : spatialWronskian ψs x y t ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ (nFoldDarbouxU Λ u ψs))) (x, y, t) := by
  refine (contDiffAt_nFoldDarbouxU_const 1 hU hψs hW).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.snd :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.tendsto.eventually_ne hΛ0)] with p hp
  exact normPotential_nFoldDarbouxU hp

/-- Smoothness at `(x, y, t)` of `normPotential H Λ (nFoldDarbouxV Λ u v ψs)` requiring only
continuity and nonvanishing of `Λ` at `t` and `HasNonzeroPrefixWronskiansAt`. -/
theorem contDiffAt_normPotential_nFoldDarbouxV {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hΛ : ContinuousAt Λ t) (hΛ0 : Λ t ≠ 0)
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hV : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ v)) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t) :
    ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ (nFoldDarbouxV Λ u v ψs))) (x, y, t) := by
  refine (contDiffAt_nFoldDarbouxV_const 1 hU hV hψs hW).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.snd :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.tendsto.eventually_ne hΛ0)] with p hp
  exact normPotential_nFoldDarbouxV hp

/-- Global smoothness of `normPotential H Λ (nFoldDarbouxU Λ u ψs)` when `Λ` and `W(ψs)` are
nowhere zero. -/
theorem contDiff_normPotential_nFoldDarbouxU {N : ℕ} {H Λ : ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} (hΛ0 : ∀ t, Λ t ≠ 0)
    (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j)))
    (hW : ∀ x y t, spatialWronskian ψs x y t ≠ 0) :
    ContDiff ℝ ∞ (uncurry3 (normPotential H Λ (nFoldDarbouxU Λ u ψs))) := by
  have heq : normPotential H Λ (nFoldDarbouxU Λ u ψs) =
      nFoldDarbouxU (fun _ ↦ 1) (normPotential H Λ u) ψs := by
    ext x y t; exact normPotential_nFoldDarbouxU (hΛ0 t)
  rw [heq]
  exact contDiff_iff_contDiffAt.mpr fun ⟨x, y, t⟩ ↦
    contDiffAt_nFoldDarbouxU_const 1 hU.contDiffAt (fun j ↦ (hψs j).contDiffAt) (hW x y t)

/-- Global smoothness of `normPotential H Λ (nFoldDarbouxV Λ u v ψs)` under
`HasNonzeroPrefixWronskians`. -/
theorem contDiff_normPotential_nFoldDarbouxV {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} (hΛ0 : ∀ t, Λ t ≠ 0)
    (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hV : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ v)))
    (hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j)))
    (hW : HasNonzeroPrefixWronskians ψs) :
    ContDiff ℝ ∞ (uncurry3 (normPotential H Λ (nFoldDarbouxV Λ u v ψs))) := by
  have heq : normPotential H Λ (nFoldDarbouxV Λ u v ψs) =
      nFoldDarbouxV (fun _ ↦ 1) (normPotential H Λ u) (normPotential H Λ v) ψs := by
    ext x y t; exact normPotential_nFoldDarbouxV (hΛ0 t)
  rw [heq]
  exact contDiff_iff_contDiffAt.mpr fun ⟨x, y, t⟩ ↦
    contDiffAt_nFoldDarbouxV_const 1 hU.contDiffAt hV.contDiffAt
      (fun j ↦ (hψs j).contDiffAt) (hW x y t)

end NFoldDarbouxDefs

end Papers.arxiv_2601_13634
