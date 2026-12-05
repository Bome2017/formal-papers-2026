module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvie Bronsard, Charles S. Peskin, "A
   Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design",
   arXiv:2605.15409, https://arxiv.org/abs/2605.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2605_15409.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upwind Finite-Difference Discretization and Consistency

Formalization of the uniform-grid finite-difference discretization, sharp Taylor truncation error
bounds, and repaired $(4n + 2)$-component discrete residual system for the dimensionless
buoyancy-driven heat exchanger boundary-value problem on $[0, 1]$ (`arXiv:2605.15409`,
Sections 3–4; see `Papers.arxiv_2605_15409.NumericalNewton` for the Fr\'echet Jacobian, Newton
framework, and mesh-refinement invariants).

## Main declarations

- **Uniform grid & stencils**: `gridStep`, `gridNode`, `gridNode_mem_Icc`, `gridNode_last`,
  `gridStep_refine`, `gridNode_refine`, `upwindStencil2Back`, `upwindStencil2Fwd`,
  `upwindStencil1Back`, `upwindStencil1Fwd`, `upwindDeriv2Back`, `upwindDeriv2Fwd`,
  `upwindDeriv1Back`, `upwindDeriv1Fwd`, quadratic/affine exactness, and sharp Taylor bounds.
- **Discrete system & consistency**: `DiscreteState`, `DiscreteState.IsRegular`,
  `discreteStateEquiv`, `repairedMom1Interior`, `repairedMom1Near`, `repairedMom2Interior`,
  `repairedMom2Near`, `energy1Interior`, `energy1Near`, `energy2Interior`, `energy2Near`,
  `discBC1`, `repairedDiscBC2`, `discBC3`, `discBC4`, `discBC5`, `discBC6`, `discreteResidual`,
  `discreteResidualVec`, `discreteResidualVec_eq_zero_iff`, `DimlessState.sampleGrid`,
  `discreteResidual_sampleGrid_bounds`, `discreteResidual_sampleGrid_consistency`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`):
- Section 3 (`\label{section3}`, lines 482–532): `gridStep`, `gridNode`,
  `upwindStencil2Back`, `upwindStencil2Fwd`, `upwindStencil1Back`, `upwindStencil1Fwd`,
  `DiscreteState`, `repairedMom1Interior`–`repairedMom2Near`, `energy1Interior`–`energy2Near`,
  `discBC1`, `repairedDiscBC2`, `discBC3`–`discBC6`, `discreteResidual`, `discreteResidualVec`.
- Section 4 (`\label{numexp}`, line 559): `gridStep_refine`, `gridNode_refine`.

## Formalization Notes

Two Section 3 statement discrepancies in `main.tex` are repaired
here and formalized with counterexamples in `Papers/arxiv_2605_15409/Errata.lean`
(`README.md#formalization-notes`):
(1) the discrete momentum gravity term (`\eqref{mo_1}`–`\eqref{mo_2a}`) uses `+ g' * \rho_{i,j}`
matching `\eqref{adimmom}` (`repairedMom1Interior`–`repairedMom2Near`); and (2) the tube-1 inflow
adiabatic condition (`\eqref{discbc2}`) uses $\rho_{\mathrm{int}}' = p_{\mathrm{int}}' /
T_{\mathrm{int}}'$ (`repairedDiscBC2`). The minor typographical print $\Delta z = H/(n-1)$ in
line 482 is normalized to dimensionless $\Delta z = 1/(n-1)$ (`gridStep`) as noted in
`Papers/arxiv_2605_15409/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open Set

/-! ### 1. Uniform Grid, Mesh Refinement, and Upwind Finite-Difference Stencils -/

section GridAndStencils

/-- Uniform dimensionless grid spacing $\Delta z = 1 / (n - 1)$ on $[0, 1]$. -/
noncomputable def gridStep (n : ℕ) : ℝ := 1 / ((n : ℝ) - 1)
lemma gridStep_def (n : ℕ) : gridStep n = 1 / ((n : ℝ) - 1) := rfl
@[simp, grind =] lemma gridStep_apply (n : ℕ) : gridStep n = 1 / ((n : ℝ) - 1) := rfl
lemma gridStep_pos {n : ℕ} (hn : 2 ≤ n) : 0 < gridStep n := by
  rw [gridStep_apply]; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

/-- Uniform grid node $z_j = j \Delta z$ in $[0, 1]$ for `j : Fin n`. -/
noncomputable def gridNode (n : ℕ) (j : Fin n) : ℝ := (j : ℝ) * gridStep n
lemma gridNode_def (n : ℕ) (j : Fin n) : gridNode n j = (j : ℝ) * gridStep n := rfl
@[simp, grind =] lemma gridNode_apply (n : ℕ) (j : Fin n) :
    gridNode n j = (j : ℝ) * gridStep n := rfl

/-- Every grid node belongs to $[0, 1]$ when $n \ge 2$. -/
theorem gridNode_mem_Icc {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : gridNode n j ∈ Icc 0 1 := by
  have hstep := gridStep_pos hn; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 :=
    (by exact_mod_cast Nat.le_pred_of_lt j.2 : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ)).trans_eq
      (by rw [Nat.cast_sub (by omega), Nat.cast_one])
  refine ⟨by rw [gridNode_apply]; positivity, ?_⟩
  rw [gridNode_apply, gridStep_apply, mul_one_div, div_le_one hden]; exact hj_le

lemma gridNode_zero (n : ℕ) [NeZero n] : gridNode n 0 = 0 := by simp [gridNode_apply]
lemma gridNode_zero_mk {n : ℕ} (hn : 1 ≤ n) : gridNode n ⟨0, hn⟩ = 0 := by simp [gridNode_apply]
/-- The terminal grid node equals $1$ when $n \ge 2$. -/
theorem gridNode_last {n : ℕ} (hn : 2 ≤ n) : gridNode n ⟨n - 1, by omega⟩ = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [gridNode_apply, gridStep_apply, Fin.val_mk, Nat.cast_sub (by omega), Nat.cast_one]
  exact mul_one_div_cancel (by linarith)
/-- The grid map `j ↦ gridNode n j` is strictly increasing when $n \ge 2$. -/
theorem strictMono_gridNode {n : ℕ} (hn : 2 ≤ n) : StrictMono (gridNode n) := fun _ _ hij ↦
  mul_lt_mul_of_pos_right (by exact_mod_cast hij) (gridStep_pos hn)

lemma gridNode_succ {n : ℕ} (j : ℕ) (hj : j + 1 < n) :
    gridNode n ⟨j + 1, hj⟩ = gridNode n ⟨j, Nat.lt_of_succ_lt hj⟩ + gridStep n := by
  simp only [gridNode_apply, Nat.cast_add, Nat.cast_one]; ring
lemma gridNode_sub_one {n : ℕ} (j : Fin n) (hj : 1 ≤ (j : ℕ)) :
    gridNode n ⟨(j : ℕ) - 1, by omega⟩ = gridNode n j - gridStep n := by
  simp only [gridNode_apply, Nat.cast_sub hj, Nat.cast_one]; ring
lemma gridNode_sub_two {n : ℕ} (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    gridNode n ⟨(j : ℕ) - 2, by omega⟩ = gridNode n j - 2 * gridStep n := by
  simp only [gridNode_apply, Nat.cast_sub hj, Nat.cast_ofNat]; ring
lemma gridNode_add_two {n : ℕ} (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    gridNode n ⟨(j : ℕ) + 2, hj⟩ = gridNode n j + 2 * gridStep n := by
  simp only [gridNode_apply, Nat.cast_add, Nat.cast_ofNat]; ring

/-- Halving the mesh width via $n \mapsto 2n - 1$ halves `gridStep`. -/
theorem gridStep_refine {n : ℕ} (hn : 1 ≤ n) : gridStep (2 * n - 1) = gridStep n / 2 := by
  rw [gridStep_apply, gridStep_apply, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, show (2 : ℝ) * n - 1 - 1 = ((n : ℝ) - 1) * 2 by ring, div_mul_eq_div_div]
/-- Every coarse node coincides with even-index node $2j$ of the refined mesh. -/
theorem gridNode_refine {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    gridNode (2 * n - 1) ⟨2 * (j : ℕ), by omega⟩ = gridNode n j := by
  rw [gridNode_apply, gridNode_apply, Fin.val_mk, gridStep_refine hn, Nat.cast_mul,
    Nat.cast_ofNat]; ring

/-- Second-order backward finite-difference stencil on $\mathbb{R}$. -/
noncomputable def upwindStencil2Back (f : ℝ → ℝ) (z Δz : ℝ) : ℝ :=
  (3 * f z - 4 * f (z - Δz) + f (z - 2 * Δz)) / (2 * Δz)
lemma upwindStencil2Back_def (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil2Back f z Δz = (3 * f z - 4 * f (z - Δz) + f (z - 2 * Δz)) / (2 * Δz) := rfl
@[simp, grind =] lemma upwindStencil2Back_apply (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil2Back f z Δz = (3 * f z - 4 * f (z - Δz) + f (z - 2 * Δz)) / (2 * Δz) := rfl
/-- Second-order forward finite-difference stencil on $\mathbb{R}$. -/
noncomputable def upwindStencil2Fwd (f : ℝ → ℝ) (z Δz : ℝ) : ℝ :=
  (-f (z + 2 * Δz) + 4 * f (z + Δz) - 3 * f z) / (2 * Δz)
lemma upwindStencil2Fwd_def (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil2Fwd f z Δz = (-f (z + 2 * Δz) + 4 * f (z + Δz) - 3 * f z) / (2 * Δz) := rfl
@[simp, grind =] lemma upwindStencil2Fwd_apply (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil2Fwd f z Δz = (-f (z + 2 * Δz) + 4 * f (z + Δz) - 3 * f z) / (2 * Δz) := rfl
/-- First-order backward stencil $(f(z) - f(z - \Delta z)) / \Delta z$. -/
noncomputable def upwindStencil1Back (f : ℝ → ℝ) (z Δz : ℝ) : ℝ := (f z - f (z - Δz)) / Δz
lemma upwindStencil1Back_def (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil1Back f z Δz = (f z - f (z - Δz)) / Δz := rfl
@[simp, grind =] lemma upwindStencil1Back_apply (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil1Back f z Δz = (f z - f (z - Δz)) / Δz := rfl
/-- First-order forward stencil $(f(z + \Delta z) - f(z)) / \Delta z$. -/
noncomputable def upwindStencil1Fwd (f : ℝ → ℝ) (z Δz : ℝ) : ℝ := (f (z + Δz) - f z) / Δz
lemma upwindStencil1Fwd_def (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil1Fwd f z Δz = (f (z + Δz) - f z) / Δz := rfl
@[simp, grind =] lemma upwindStencil1Fwd_apply (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil1Fwd f z Δz = (f (z + Δz) - f z) / Δz := rfl

lemma upwindStencil2Fwd_eq_neg_back_comp_neg (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil2Fwd f z Δz = -upwindStencil2Back (fun t ↦ f (-t)) (-z) Δz := by
  simp only [upwindStencil2Fwd_apply, upwindStencil2Back_apply]
  rw [neg_neg, show -(-z - Δz) = z + Δz by ring, show -(-z - 2 * Δz) = z + 2 * Δz by ring]; ring
lemma upwindStencil1Fwd_eq_neg_back_comp_neg (f : ℝ → ℝ) (z Δz : ℝ) :
    upwindStencil1Fwd f z Δz = -upwindStencil1Back (fun t ↦ f (-t)) (-z) Δz := by
  simp only [upwindStencil1Fwd_apply, upwindStencil1Back_apply]
  rw [neg_neg, show -(-z - Δz) = z + Δz by ring]; ring

/-- Second-order backward finite difference on `f : Fin n → ℝ` at index `j ≥ 2`. -/
noncomputable def upwindDeriv2Back {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    ℝ := (3 * f j - 4 * f ⟨(j : ℕ) - 1, by omega⟩ + f ⟨(j : ℕ) - 2, by omega⟩) / (2 * Δz)
@[simp, grind =] lemma upwindDeriv2Back_apply {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n)
    (hj : 2 ≤ (j : ℕ)) : upwindDeriv2Back f Δz j hj =
      (3 * f j - 4 * f ⟨(j : ℕ) - 1, by omega⟩ + f ⟨(j : ℕ) - 2, by omega⟩) / (2 * Δz) := rfl
/-- Second-order forward finite difference on `f : Fin n → ℝ` at index `j + 2 < n`. -/
noncomputable def upwindDeriv2Fwd {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n)
    (hj : (j : ℕ) + 2 < n) : ℝ :=
  (-f ⟨(j : ℕ) + 2, hj⟩ + 4 * f ⟨(j : ℕ) + 1, by omega⟩ - 3 * f j) / (2 * Δz)
@[simp, grind =] lemma upwindDeriv2Fwd_apply {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n)
    (hj : (j : ℕ) + 2 < n) : upwindDeriv2Fwd f Δz j hj =
      (-f ⟨(j : ℕ) + 2, hj⟩ + 4 * f ⟨(j : ℕ) + 1, by omega⟩ - 3 * f j) / (2 * Δz) := rfl
/-- First-order backward finite difference on `f : Fin n → ℝ` at index `j ≥ 1`. -/
noncomputable def upwindDeriv1Back {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n) (hj : 1 ≤ (j : ℕ)) :
    ℝ := (f j - f ⟨(j : ℕ) - 1, by omega⟩) / Δz
@[simp, grind =] lemma upwindDeriv1Back_apply {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n)
    (hj : 1 ≤ (j : ℕ)) :
    upwindDeriv1Back f Δz j hj = (f j - f ⟨(j : ℕ) - 1, by omega⟩) / Δz := rfl
/-- First-order forward finite difference on `f : Fin n → ℝ` at index `j + 1 < n`. -/
noncomputable def upwindDeriv1Fwd {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n)
    (hj : (j : ℕ) + 1 < n) : ℝ := (f ⟨(j : ℕ) + 1, hj⟩ - f j) / Δz
@[simp, grind =] lemma upwindDeriv1Fwd_apply {n : ℕ} (f : Fin n → ℝ) (Δz : ℝ) (j : Fin n)
    (hj : (j : ℕ) + 1 < n) :
    upwindDeriv1Fwd f Δz j hj = (f ⟨(j : ℕ) + 1, hj⟩ - f j) / Δz := rfl

lemma upwindDeriv2Back_sample {n : ℕ} (f : ℝ → ℝ) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    upwindDeriv2Back (fun k ↦ f (gridNode n k)) (gridStep n) j hj =
      upwindStencil2Back f (gridNode n j) (gridStep n) := by
  rw [upwindDeriv2Back_apply, upwindStencil2Back_apply, gridNode_sub_one j (by omega),
    gridNode_sub_two j hj]
lemma upwindDeriv2Fwd_sample {n : ℕ} (f : ℝ → ℝ) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    upwindDeriv2Fwd (fun k ↦ f (gridNode n k)) (gridStep n) j hj =
      upwindStencil2Fwd f (gridNode n j) (gridStep n) := by
  rw [upwindDeriv2Fwd_apply, upwindStencil2Fwd_apply, gridNode_succ j.1 (by omega),
    gridNode_add_two j hj]
lemma upwindDeriv1Back_sample {n : ℕ} (f : ℝ → ℝ) (j : Fin n) (hj : 1 ≤ (j : ℕ)) :
    upwindDeriv1Back (fun k ↦ f (gridNode n k)) (gridStep n) j hj =
      upwindStencil1Back f (gridNode n j) (gridStep n) := by
  rw [upwindDeriv1Back_apply, upwindStencil1Back_apply, gridNode_sub_one j hj]
lemma upwindDeriv1Fwd_sample {n : ℕ} (f : ℝ → ℝ) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    upwindDeriv1Fwd (fun k ↦ f (gridNode n k)) (gridStep n) j hj =
      upwindStencil1Fwd f (gridNode n j) (gridStep n) := by
  rw [upwindDeriv1Fwd_apply, upwindStencil1Fwd_apply, gridNode_succ j.1 hj]

/-- Exactness of `upwindStencil2Back` on quadratic polynomials for nonzero step `Δz`. -/
theorem upwindStencil2Back_quadratic (a b c z Δz : ℝ) (hΔ : Δz ≠ 0) :
    upwindStencil2Back (fun x ↦ a * x ^ 2 + b * x + c) z Δz = 2 * a * z + b := by
  rw [upwindStencil2Back_apply]; field_simp [hΔ]; ring

/-- Exactness of `upwindStencil2Fwd` on quadratic polynomials for nonzero step `Δz`. -/
theorem upwindStencil2Fwd_quadratic (a b c z Δz : ℝ) (hΔ : Δz ≠ 0) :
    upwindStencil2Fwd (fun x ↦ a * x ^ 2 + b * x + c) z Δz = 2 * a * z + b := by
  rw [upwindStencil2Fwd_apply]; field_simp [hΔ]; ring

/-- Exactness of `upwindStencil1Back` on affine functions for nonzero step `Δz`. -/
theorem upwindStencil1Back_affine (b c z Δz : ℝ) (hΔ : Δz ≠ 0) :
    upwindStencil1Back (fun x ↦ b * x + c) z Δz = b := by
  rw [upwindStencil1Back_apply]; field_simp [hΔ]; ring

/-- Exactness of `upwindStencil1Fwd` on affine functions for nonzero step `Δz`. -/
theorem upwindStencil1Fwd_affine (b c z Δz : ℝ) (hΔ : Δz ≠ 0) :
    upwindStencil1Fwd (fun x ↦ b * x + c) z Δz = b := by
  rw [upwindStencil1Fwd_apply]; field_simp [hΔ]; ring

private lemma iteratedDerivWithin_subset_Icc {f : ℝ → ℝ} {s t : Set ℝ} {k : ℕ} {x : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ k f t)
    (hx : x ∈ s) : iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  simp only [iteratedDerivWithin, iteratedFDerivWithin_subset hst hs ht hf hx]

private lemma derivWithin_comp_neg_Icc {f : ℝ → ℝ} {a b z : ℝ} :
    derivWithin (fun t ↦ f (-t)) (Icc (-b) (-a)) (-z) = -derivWithin f (Icc a b) z := by
  rw [show derivWithin (fun t ↦ f (-t)) (Icc (-b) (-a)) (-z) =
      iteratedDerivWithin 1 (fun t ↦ f (-t)) (Icc (-b) (-a)) (-z) from
    (congrFun iteratedDerivWithin_one (-z)).symm, iteratedDerivWithin_comp_neg, Set.neg_Icc,
    neg_neg, neg_neg, neg_neg, iteratedDerivWithin_one]; simp

/-- Sharp first-order Taylor truncation error bound for `upwindStencil1Back` on `[a, b]`. -/
theorem upwindStencil1Back_sub_derivWithin_le {f : ℝ → ℝ} {a b z Δz M₂ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hz : z ∈ Icc a b) (hz1 : z - Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₂ : ∀ y ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) y| ≤ M₂) :
    |upwindStencil1Back f z Δz - derivWithin f (Icc a b) z| ≤ (1 / 2 : ℝ) * M₂ * Δz := by
  have hne : z ≠ z - Δz := by linarith
  have hu_sub : uIcc z (z - Δz) ⊆ Icc a b := by
    rw [uIcc_of_ge (by linarith)]; exact Icc_subset_Icc hz1.1 hz.2
  have hu_uniq := uniqueDiffOn_uIcc hne; have hf_sub := hf.mono hu_sub
  have hd_sub : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc z (z - Δz)))
      (uIoo z (z - Δz)) := by
    rw [uIoo_of_ge (by linarith)]
    exact (hf_sub.differentiableOn_iteratedDerivWithin (by norm_num) hu_uniq).mono
      (by rw [uIcc_of_ge (by linarith)]; exact Ioo_subset_Icc_self)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange hne hf_sub.of_succ hd_sub
  have hξ_uIcc := uIoo_subset_uIcc_self hξ_mem
  have htay : taylorWithinEval f 1 (uIcc z (z - Δz)) z (z - Δz) =
      f z - Δz * derivWithin f (Icc a b) z := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, pow_one, Nat.factorial_one, iteratedDerivWithin_one]
    rw [derivWithin_subset hu_sub (hu_uniq.uniqueDiffWithinAt left_mem_uIcc)
      (hf.differentiableOn (by norm_num) z hz)]; ring
  rw [show upwindStencil1Back f z Δz - derivWithin f (Icc a b) z =
      -(f (z - Δz) - taylorWithinEval f 1 (uIcc z (z - Δz)) z (z - Δz)) / Δz by
    rw [htay, upwindStencil1Back_apply]; field_simp [hΔ.ne']; ring, hξ_eq,
    iteratedDerivWithin_subset_Icc hu_sub hu_uniq (uniqueDiffOn_Icc hab) hf hξ_uIcc,
    show -(iteratedDerivWithin 2 f (Icc a b) ξ * (z - Δz - z) ^ (1 + 1) /
        ((Nat.factorial (1 + 1) : ℕ) : ℝ)) / Δz =
      -(iteratedDerivWithin 2 f (Icc a b) ξ * Δz / 2) by
    rw [show (z - Δz - z) ^ (1 + 1) = Δz ^ 2 by ring]
    simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]; field_simp [hΔ.ne'],
    abs_neg, abs_div, abs_mul, abs_of_pos hΔ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc _ ≤ M₂ * Δz / 2 := by gcongr; exact hM₂ ξ (hu_sub hξ_uIcc)
    _ = (1 / 2 : ℝ) * M₂ * Δz := by ring

/-- Sharp first-order Taylor truncation error bound for `upwindStencil1Fwd` on `[a, b]`. -/
theorem upwindStencil1Fwd_sub_derivWithin_le {f : ℝ → ℝ} {a b z Δz M₂ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hz : z ∈ Icc a b) (hz1 : z + Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₂ : ∀ y ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) y| ≤ M₂) :
    |upwindStencil1Fwd f z Δz - derivWithin f (Icc a b) z| ≤ (1 / 2 : ℝ) * M₂ * Δz := by
  have hmap : MapsTo (fun t : ℝ ↦ -t) (Icc (-b) (-a)) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hbound := upwindStencil1Back_sub_derivWithin_le (a := -b) (b := -a) (z := -z)
    (by linarith) (hf.comp contDiff_neg.contDiffOn hmap) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    ⟨by linarith [hz1.2], by linarith [hz1.1]⟩ hΔ fun y hy ↦ by
      dsimp only [Function.comp_def]
      rw [iteratedDerivWithin_comp_neg, Set.neg_Icc, neg_neg, neg_neg]
      simpa only [pow_two, neg_mul, one_mul, neg_neg, one_smul] using hM₂ (-y) (hmap hy)
  rw [show upwindStencil1Fwd f z Δz - derivWithin f (Icc a b) z =
      -(upwindStencil1Back (fun t ↦ f (-t)) (-z) Δz -
        derivWithin (fun t ↦ f (-t)) (Icc (-b) (-a)) (-z)) by
    rw [upwindStencil1Fwd_eq_neg_back_comp_neg, derivWithin_comp_neg_Icc]; ring, abs_neg]
  exact hbound

private lemma taylor_integral_rem2 {f : ℝ → ℝ} {a b z x : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hz : z ∈ Icc a b) (hx : x ∈ Icc a b) (hxz : x < z) :
    f x - (f z + (x - z) * derivWithin f (Icc a b) z +
        ((x - z) ^ 2 / 2) * iteratedDerivWithin 2 f (Icc a b) z) =
      -∫ t in x..z, ((x - t) ^ 2 / 2) * iteratedDerivWithin 3 f (Icc a b) t := by
  have hab_u := uniqueDiffOn_Icc hab; have hsu := uniqueDiffOn_uIcc hxz.ne'
  have hsub : uIcc z x ⊆ Icc a b := by rw [uIcc_of_ge hxz.le]; exact Icc_subset_Icc hx.1 hz.2
  have hrem := taylor_integral_remainder (f := f) (x := x) (x₀ := z) (n := 2) (hf.mono hsub)
  have htay : taylorWithinEval f 2 (uIcc z x) z x = f z + (x - z) * derivWithin f (Icc a b) z +
      ((x - z) ^ 2 / 2) * iteratedDerivWithin 2 f (Icc a b) z := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, pow_one, Nat.factorial_one, iteratedDerivWithin_one,
      Nat.factorial_two, Nat.cast_ofNat]
    have h1 := iteratedDerivWithin_subset_Icc hsub hsu hab_u (hf.of_le (m := 1) (by norm_num))
      left_mem_uIcc
    have h2 := iteratedDerivWithin_subset_Icc hsub hsu hab_u (hf.of_le (m := 2) (by norm_num))
      left_mem_uIcc
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one] at h1; rw [h1, h2]; ring
  rw [htay, intervalIntegral.integral_symm] at hrem; rw [hrem]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ uIcc z x := by rw [uIcc_comm]; exact ht
  rw [smul_eq_mul, iteratedDerivWithin_subset_Icc hsub hsu hab_u hf ht']; norm_num [Nat.factorial]

private lemma ker_integrable_Icc {g : ℝ → ℝ} {a b u v c : ℝ} (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t ↦ ((c - t) ^ 2 / 2) * g t) MeasureTheory.volume u v := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le huv]
  exact ((continuousOn_const.sub continuousOn_id).pow 2 |>.div_const 2).mul (hg.mono hsub)

private lemma integral_ker_abs_le {g K k : ℝ → ℝ} {a b u v M₃ : ℝ} (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc a b) (hkM : Continuous fun t ↦ K t * M₃)
    (hKnn : ∀ t ∈ Icc u v, 0 ≤ K t) (hkK : ∀ t ∈ Icc u v, |k t| = K t)
    (hM₃ : ∀ y ∈ Icc a b, |g y| ≤ M₃) :
    |∫ t in u..v, k t * g t| ≤ ∫ t in u..v, K t * M₃ := by
  refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := MeasureTheory.volume)
    (f := fun t ↦ k t * g t) huv (Filter.Eventually.of_forall fun t ht ↦ ?_)
    (hkM.intervalIntegrable u v)
  have htIcc : t ∈ Icc u v := Ioc_subset_Icc_self ht; rw [Real.norm_eq_abs, abs_mul, hkK t htIcc]
  exact mul_le_mul_of_nonneg_left (hM₃ t (hsub htIcc)) (hKnn t htIcc)

private lemma integral_sub_sq (u v c : ℝ) :
    ∫ t in u..v, (c - t) ^ 2 = ((c - u) ^ 3 - (c - v) ^ 3) / 3 := by
  have hsub : ∀ t ∈ uIcc u v, HasDerivAt (fun x : ℝ ↦ -(c - x) ^ 3 / 3) ((c - t) ^ 2) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c - x) (-1 : ℝ) t := by
        simpa only [sub_eq_add_neg, Pi.neg_apply, id_eq] using (hasDerivAt_id t).neg.const_add c
      convert ((h1.pow 3).neg).div_const 3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub
    ((by fun_prop : Continuous fun t ↦ (c - t) ^ 2).intervalIntegrable u v)]; ring

/-- Sharp second-order Taylor truncation error bound for `upwindStencil2Back` on `[a, b]`,
achieving the sharp constant `(1 / 3) * M₃ * Δz ^ 2`. -/
theorem upwindStencil2Back_sub_derivWithin_le {f : ℝ → ℝ} {a b z Δz M₃ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hz : z ∈ Icc a b) (hz2 : z - 2 * Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₃ : ∀ y ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) y| ≤ M₃) :
    |upwindStencil2Back f z Δz - derivWithin f (Icc a b) z| ≤ (1 / 3 : ℝ) * M₃ * Δz ^ 2 := by
  have hz1 : z - Δz ∈ Icc a b := ⟨by linarith [hz2.1], by linarith [hz.2]⟩
  have hrem1 := taylor_integral_rem2 hab hf hz hz1 (by linarith)
  have hrem2 := taylor_integral_rem2 hab hf hz hz2 (by linarith)
  let g : ℝ → ℝ := iteratedDerivWithin 3 f (Icc a b)
  have hg_cont := hf.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) (uniqueDiffOn_Icc hab)
  have hk1 := ker_integrable_Icc (c := z - Δz) (by linarith) (Icc_subset_Icc hz1.1 hz.2) hg_cont
  have hk2A := ker_integrable_Icc (c := z - 2 * Δz) (by linarith)
    (Icc_subset_Icc hz2.1 hz1.2) hg_cont
  have hk2B := ker_integrable_Icc (c := z - 2 * Δz) (by linarith)
    (Icc_subset_Icc hz1.1 hz.2) hg_cont
  have hnum_eq : 3 * f z - 4 * f (z - Δz) + f (z - 2 * Δz) -
      2 * Δz * derivWithin f (Icc a b) z =
      (∫ t in (z - Δz)..z, ((4 * (z - Δz - t) ^ 2 - (z - 2 * Δz - t) ^ 2) / 2) * g t) -
      (∫ t in (z - 2 * Δz)..(z - Δz), ((z - 2 * Δz - t) ^ 2 / 2) * g t) := by
    rw [show 3 * f z - 4 * f (z - Δz) + f (z - 2 * Δz) - 2 * Δz * derivWithin f (Icc a b) z =
        -4 * (f (z - Δz) - (f z + (z - Δz - z) * derivWithin f (Icc a b) z +
            ((z - Δz - z) ^ 2 / 2) * iteratedDerivWithin 2 f (Icc a b) z)) +
          (f (z - 2 * Δz) - (f z + (z - 2 * Δz - z) * derivWithin f (Icc a b) z +
            ((z - 2 * Δz - z) ^ 2 / 2) * iteratedDerivWithin 2 f (Icc a b) z)) by ring,
      hrem1, hrem2, (intervalIntegral.integral_add_adjacent_intervals hk2A hk2B).symm]
    have h4 : 4 * (∫ t in (z - Δz)..z, ((z - Δz - t) ^ 2 / 2) * g t) =
        ∫ t in (z - Δz)..z, 4 * (((z - Δz - t) ^ 2 / 2) * g t) :=
      (intervalIntegral.integral_const_mul 4 _).symm
    have hsub := intervalIntegral.integral_sub (hk1.const_mul 4) hk2B; rw [← h4] at hsub
    rw [show -4 * (-∫ t in (z - Δz)..z, ((z - Δz - t) ^ 2 / 2) * g t) +
        -((∫ t in (z - 2 * Δz)..(z - Δz), ((z - 2 * Δz - t) ^ 2 / 2) * g t) +
          (∫ t in (z - Δz)..z, ((z - 2 * Δz - t) ^ 2 / 2) * g t)) =
        (4 * (∫ t in (z - Δz)..z, ((z - Δz - t) ^ 2 / 2) * g t) -
          ∫ t in (z - Δz)..z, ((z - 2 * Δz - t) ^ 2 / 2) * g t) -
          ∫ t in (z - 2 * Δz)..(z - Δz), ((z - 2 * Δz - t) ^ 2 / 2) * g t by ring, ← hsub]
    congr 2; ext t; ring
  let K₁ : ℝ → ℝ := fun t ↦ ((z - 2 * Δz - t) ^ 2 - 4 * (z - Δz - t) ^ 2) / 2
  let K₂ : ℝ → ℝ := fun t ↦ (z - 2 * Δz - t) ^ 2 / 2
  have hK₁_nn : ∀ t ∈ Icc (z - Δz) z, 0 ≤ K₁ t := fun t ht ↦ by
    rw [show K₁ t = (z - t) * (4 * Δz - 3 * (z - t)) / 2 by simp only [K₁]; ring]
    have h1 : 0 ≤ z - t := by linarith [ht.2]
    have h2 : 0 ≤ 4 * Δz - 3 * (z - t) := by linarith [ht.1]
    positivity
  have hI₁ := integral_ker_abs_le (g := g) (K := K₁)
    (k := fun t ↦ (4 * (z - Δz - t) ^ 2 - (z - 2 * Δz - t) ^ 2) / 2) (by linarith)
    (Icc_subset_Icc hz1.1 hz.2) (by fun_prop) hK₁_nn (fun t ht ↦ by
      rw [show (4 * (z - Δz - t) ^ 2 - (z - 2 * Δz - t) ^ 2) / 2 = -K₁ t by simp only [K₁]; ring,
        abs_neg, abs_of_nonneg (hK₁_nn t ht)]) hM₃
  have hI₂ := integral_ker_abs_le (g := g) (K := K₂)
    (k := fun t ↦ (z - 2 * Δz - t) ^ 2 / 2) (by linarith) (Icc_subset_Icc hz2.1 hz1.2)
    (by fun_prop) (fun _ _ ↦ div_nonneg (sq_nonneg _) (by norm_num))
    (fun _ _ ↦ abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))) hM₃
  have hV₁ : ∫ t in (z - Δz)..z, K₁ t * M₃ = ((1 / 2 : ℝ) * Δz ^ 3) * M₃ := by
    rw [show (fun t ↦ K₁ t * M₃) =
        fun t ↦ ((z - 2 * Δz - t) ^ 2 - 4 * (z - Δz - t) ^ 2) * (M₃ / 2) by
      ext t; simp only [K₁]; ring, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_sub_sq, integral_sub_sq]; ring
  have hV₂ : ∫ t in (z - 2 * Δz)..(z - Δz), K₂ t * M₃ = ((1 / 6 : ℝ) * Δz ^ 3) * M₃ := by
    rw [show (fun t ↦ K₂ t * M₃) = fun t ↦ (z - 2 * Δz - t) ^ 2 * (M₃ / 2) by
      ext t; simp only [K₂]; ring, intervalIntegral.integral_mul_const, integral_sub_sq]; ring
  rw [show upwindStencil2Back f z Δz - derivWithin f (Icc a b) z =
      (3 * f z - 4 * f (z - Δz) + f (z - 2 * Δz) - 2 * Δz * derivWithin f (Icc a b) z) /
        (2 * Δz) by rw [upwindStencil2Back_apply]; field_simp [hΔ.ne'],
    abs_div, abs_of_pos (by linarith : 0 < 2 * Δz), hnum_eq]
  have hnum_le : |(∫ t in (z - Δz)..z, ((4 * (z - Δz - t) ^ 2 - (z - 2 * Δz - t) ^ 2) / 2) * g t) -
      ∫ t in (z - 2 * Δz)..(z - Δz), ((z - 2 * Δz - t) ^ 2 / 2) * g t| ≤
      (2 / 3 : ℝ) * M₃ * Δz ^ 3 :=
    (abs_sub _ _).trans ((add_le_add hI₁ hI₂).trans_eq (by rw [hV₁, hV₂]; ring))
  calc _ ≤ ((2 / 3 : ℝ) * M₃ * Δz ^ 3) / (2 * Δz) := by gcongr
    _ = (1 / 3 : ℝ) * M₃ * Δz ^ 2 := by field_simp [hΔ.ne']

/-- Sharp second-order Taylor truncation error bound for `upwindStencil2Fwd` on `[a, b]`,
achieving the sharp constant `(1 / 3) * M₃ * Δz ^ 2`. -/
theorem upwindStencil2Fwd_sub_derivWithin_le {f : ℝ → ℝ} {a b z Δz M₃ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hz : z ∈ Icc a b) (hz2 : z + 2 * Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₃ : ∀ y ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) y| ≤ M₃) :
    |upwindStencil2Fwd f z Δz - derivWithin f (Icc a b) z| ≤ (1 / 3 : ℝ) * M₃ * Δz ^ 2 := by
  have hmap : MapsTo (fun t : ℝ ↦ -t) (Icc (-b) (-a)) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hbound := upwindStencil2Back_sub_derivWithin_le (a := -b) (b := -a) (z := -z)
    (by linarith) (hf.comp contDiff_neg.contDiffOn hmap) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    ⟨by linarith [hz2.2], by linarith [hz2.1]⟩ hΔ fun y hy ↦ by
      dsimp only [Function.comp_def]
      rw [iteratedDerivWithin_comp_neg, Set.neg_Icc, neg_neg, neg_neg,
        show (-1 : ℝ) ^ 3 = -1 by norm_num, smul_eq_mul, neg_one_mul, abs_neg]
      exact hM₃ (-y) (hmap hy)
  rw [show upwindStencil2Fwd f z Δz - derivWithin f (Icc a b) z =
      -(upwindStencil2Back (fun t ↦ f (-t)) (-z) Δz -
        derivWithin (fun t ↦ f (-t)) (Icc (-b) (-a)) (-z)) by
    rw [upwindStencil2Fwd_eq_neg_back_comp_neg, derivWithin_comp_neg_Icc]; ring, abs_neg]
  exact hbound

/-- Interior derivative version of the second-order backward Taylor bound on `(a, b)`. -/
theorem upwindStencil2Back_sub_deriv_le {f : ℝ → ℝ} {a b z Δz M₃ : ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hz : z ∈ Ioo a b) (hz2 : z - 2 * Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₃ : ∀ y ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) y| ≤ M₃) :
    |upwindStencil2Back f z Δz - deriv f z| ≤ (1 / 3 : ℝ) * M₃ * Δz ^ 2 := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
  exact upwindStencil2Back_sub_derivWithin_le (hz.1.trans hz.2) hf
    (Ioo_subset_Icc_self hz) hz2 hΔ hM₃

/-- Interior derivative version of the second-order forward Taylor bound on `(a, b)`. -/
theorem upwindStencil2Fwd_sub_deriv_le {f : ℝ → ℝ} {a b z Δz M₃ : ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hz : z ∈ Ioo a b) (hz2 : z + 2 * Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₃ : ∀ y ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) y| ≤ M₃) :
    |upwindStencil2Fwd f z Δz - deriv f z| ≤ (1 / 3 : ℝ) * M₃ * Δz ^ 2 := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
  exact upwindStencil2Fwd_sub_derivWithin_le (hz.1.trans hz.2) hf
    (Ioo_subset_Icc_self hz) hz2 hΔ hM₃

/-- Interior derivative version of the first-order backward Taylor bound on `(a, b)`. -/
theorem upwindStencil1Back_sub_deriv_le {f : ℝ → ℝ} {a b z Δz M₂ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hz : z ∈ Ioo a b) (hz1 : z - Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₂ : ∀ y ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) y| ≤ M₂) :
    |upwindStencil1Back f z Δz - deriv f z| ≤ (1 / 2 : ℝ) * M₂ * Δz := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
  exact upwindStencil1Back_sub_derivWithin_le (hz.1.trans hz.2) hf
    (Ioo_subset_Icc_self hz) hz1 hΔ hM₂

/-- Interior derivative version of the first-order forward Taylor bound on `(a, b)`. -/
theorem upwindStencil1Fwd_sub_deriv_le {f : ℝ → ℝ} {a b z Δz M₂ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hz : z ∈ Ioo a b) (hz1 : z + Δz ∈ Icc a b)
    (hΔ : 0 < Δz) (hM₂ : ∀ y ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) y| ≤ M₂) :
    |upwindStencil1Fwd f z Δz - deriv f z| ≤ (1 / 2 : ℝ) * M₂ * Δz := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
  exact upwindStencil1Fwd_sub_derivWithin_le (hz.1.trans hz.2) hf
    (Ioo_subset_Icc_self hz) hz1 hΔ hM₂

end GridAndStencils

/-! ### 2. Discrete State Space, Repaired Residual System, and ODE Consistency -/

section DiscreteSystem

/-- Discrete steady-state vector $(\rho_{1,\cdot}, \rho_{2,\cdot}, T_{1,\cdot}, T_{2,\cdot},
\Phi, p_{\mathrm{int}})$ with pressures eliminated via $p_{i,j} = T_{i,j} \rho_{i,j}$. -/
@[ext]
structure DiscreteState (n : ℕ) where
  /-- Tube-1 dimensionless density values $\rho_{1,j}$ at grid nodes `j : Fin n`. -/
  ρ₁ : Fin n → ℝ
  /-- Tube-2 dimensionless density values $\rho_{2,j}$ at grid nodes `j : Fin n`. -/
  ρ₂ : Fin n → ℝ
  /-- Tube-1 dimensionless temperature values $T_{1,j}$ at grid nodes `j : Fin n`. -/
  T₁ : Fin n → ℝ
  /-- Tube-2 dimensionless temperature values $T_{2,j}$ at grid nodes `j : Fin n`. -/
  T₂ : Fin n → ℝ
  /-- Discrete dimensionless mass flux $\Phi$. -/
  Φ : ℝ
  /-- Discrete dimensionless interior reservoir pressure $p_{\mathrm{int}}$. -/
  pInt : ℝ

/-- Tube-1 discrete dimensionless pressure $p_{1,j} = T_{1,j} \rho_{1,j}$ at node `j`. -/
noncomputable def DiscreteState.p₁ {n : ℕ} (S : DiscreteState n) (j : Fin n) : ℝ := S.T₁ j * S.ρ₁ j
lemma DiscreteState.p₁_def {n : ℕ} (S : DiscreteState n) (j : Fin n) :
    S.p₁ j = S.T₁ j * S.ρ₁ j := rfl
@[simp, grind =] lemma DiscreteState.p₁_apply {n : ℕ} (S : DiscreteState n) (j : Fin n) :
    S.p₁ j = S.T₁ j * S.ρ₁ j := rfl

/-- Tube-2 discrete dimensionless pressure $p_{2,j} = T_{2,j} \rho_{2,j}$ at node `j`. -/
noncomputable def DiscreteState.p₂ {n : ℕ} (S : DiscreteState n) (j : Fin n) : ℝ := S.T₂ j * S.ρ₂ j
lemma DiscreteState.p₂_def {n : ℕ} (S : DiscreteState n) (j : Fin n) :
    S.p₂ j = S.T₂ j * S.ρ₂ j := rfl
@[simp, grind =] lemma DiscreteState.p₂_apply {n : ℕ} (S : DiscreteState n) (j : Fin n) :
    S.p₂ j = S.T₂ j * S.ρ₂ j := rfl

/-- Strict positivity regularity predicate on a discrete state `S`. -/
def DiscreteState.IsRegular {n : ℕ} (S : DiscreteState n) : Prop :=
  0 < S.Φ ∧ 0 < S.pInt ∧ ∀ j : Fin n, 0 < S.ρ₁ j ∧ 0 < S.ρ₂ j ∧ 0 < S.T₁ j ∧ 0 < S.T₂ j
lemma DiscreteState.isRegular_def {n : ℕ} (S : DiscreteState n) : S.IsRegular = (0 < S.Φ ∧
    0 < S.pInt ∧ ∀ j : Fin n, 0 < S.ρ₁ j ∧ 0 < S.ρ₂ j ∧ 0 < S.T₁ j ∧ 0 < S.T₂ j) := rfl
@[simp, grind =] lemma DiscreteState.isRegular_iff {n : ℕ} {S : DiscreteState n} : S.IsRegular ↔
    0 < S.Φ ∧ 0 < S.pInt ∧ ∀ j : Fin n, 0 < S.ρ₁ j ∧ 0 < S.ρ₂ j ∧ 0 < S.T₁ j ∧ 0 < S.T₂ j :=
  Iff.rfl
lemma DiscreteState.IsRegular.p₁_pos {n : ℕ} {S : DiscreteState n} (hS : S.IsRegular)
    (j : Fin n) : 0 < S.p₁ j := mul_pos (hS.2.2 j).2.2.1 (hS.2.2 j).1
lemma DiscreteState.IsRegular.p₂_pos {n : ℕ} {S : DiscreteState n} (hS : S.IsRegular)
    (j : Fin n) : 0 < S.p₂ j := mul_pos (hS.2.2 j).2.2.2 (hS.2.2 j).2.1

/-- Canonical coordinate equivalence between `DiscreteState n` and `Fin (4 * n + 2) → ℝ`. -/
def discreteStateEquiv (n : ℕ) : DiscreteState n ≃ (Fin (4 * n + 2) → ℝ) where
  toFun S i :=
    if h1 : (i : ℕ) < n then S.ρ₁ ⟨i.1, h1⟩
    else if h2 : (i : ℕ) < 2 * n then S.ρ₂ ⟨i.1 - n, by omega⟩
    else if h3 : (i : ℕ) < 3 * n then S.T₁ ⟨i.1 - 2 * n, by omega⟩
    else if h4 : (i : ℕ) < 4 * n then S.T₂ ⟨i.1 - 3 * n, by omega⟩
    else if (i : ℕ) = 4 * n then S.Φ
    else S.pInt
  invFun X :=
    { ρ₁ := fun j ↦ X ⟨j.1, by omega⟩, ρ₂ := fun j ↦ X ⟨n + j.1, by omega⟩
      T₁ := fun j ↦ X ⟨2 * n + j.1, by omega⟩, T₂ := fun j ↦ X ⟨3 * n + j.1, by omega⟩
      Φ := X ⟨4 * n, by omega⟩, pInt := X ⟨4 * n + 1, by omega⟩ }
  left_inv S := by
    ext j
    · dsimp only; exact dite_eq_left j.2
    · have hj := j.2; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by simp)
    · have hj := j.2; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]; congr 1; exact Fin.ext (by simp)
    · have hj := j.2; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; exact Fin.ext (by simp)
    · dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), ite_eq_left rfl]
    · dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), ite_eq_right (by omega)]
  right_inv X := by
    ext i; dsimp only; split_ifs <;> first | rfl | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp, grind =] lemma discreteStateEquiv_symm_ρ₁ {n : ℕ} (X : Fin (4 * n + 2) → ℝ) (j : Fin n) :
    ((discreteStateEquiv n).symm X).ρ₁ j = X ⟨j.1, by omega⟩ := rfl
@[simp, grind =] lemma discreteStateEquiv_symm_ρ₂ {n : ℕ} (X : Fin (4 * n + 2) → ℝ) (j : Fin n) :
    ((discreteStateEquiv n).symm X).ρ₂ j = X ⟨n + j.1, by omega⟩ := rfl
@[simp, grind =] lemma discreteStateEquiv_symm_T₁ {n : ℕ} (X : Fin (4 * n + 2) → ℝ) (j : Fin n) :
    ((discreteStateEquiv n).symm X).T₁ j = X ⟨2 * n + j.1, by omega⟩ := rfl
@[simp, grind =] lemma discreteStateEquiv_symm_T₂ {n : ℕ} (X : Fin (4 * n + 2) → ℝ) (j : Fin n) :
    ((discreteStateEquiv n).symm X).T₂ j = X ⟨3 * n + j.1, by omega⟩ := rfl
@[simp, grind =] lemma discreteStateEquiv_symm_Φ {n : ℕ} (X : Fin (4 * n + 2) → ℝ) :
    ((discreteStateEquiv n).symm X).Φ = X ⟨4 * n, by omega⟩ := rfl
@[simp, grind =] lemma discreteStateEquiv_symm_pInt {n : ℕ} (X : Fin (4 * n + 2) → ℝ) :
    ((discreteStateEquiv n).symm X).pInt = X ⟨4 * n + 1, by omega⟩ := rfl

/-- Repaired second-order backward upwind momentum residual in tube 1 at interior node
`j ≥ 2`. -/
noncomputable def repairedMom1Interior (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) : ℝ := upwindDeriv2Back S.p₁ (gridStep n) j hj -
  (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj + D.g' * S.ρ₁ j
lemma repairedMom1Interior_def (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    repairedMom1Interior D n S j hj = upwindDeriv2Back S.p₁ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj + D.g' * S.ρ₁ j := rfl
@[simp, grind =] lemma repairedMom1Interior_apply (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    repairedMom1Interior D n S j hj = upwindDeriv2Back S.p₁ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj + D.g' * S.ρ₁ j := rfl

/-- Repaired first-order backward upwind momentum residual in tube 1 at near-inflow node
`j = 1`. -/
noncomputable def repairedMom1Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : ℝ := let j1 : Fin n := ⟨1, by omega⟩
  upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
    (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
    D.g' * S.ρ₁ j1
lemma repairedMom1Near_def (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : repairedMom1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
        D.g' * S.ρ₁ j1 := rfl
@[simp, grind =] lemma repairedMom1Near_apply (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : repairedMom1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
        D.g' * S.ρ₁ j1 := rfl

/-- Repaired second-order forward upwind momentum residual in tube 2 at interior node `j`
(`j + 2 < n`). -/
noncomputable def repairedMom2Interior (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) : ℝ := upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
  (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj + D.g' * S.ρ₂ j
lemma repairedMom2Interior_def (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    repairedMom2Interior D n S j hj = upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj + D.g' * S.ρ₂ j := rfl
@[simp, grind =] lemma repairedMom2Interior_apply (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    repairedMom2Interior D n S j hj = upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj + D.g' * S.ρ₂ j := rfl

/-- Repaired first-order forward upwind momentum residual in tube 2 at near-inflow node
`j = n - 2`. -/
noncomputable def repairedMom2Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : ℝ := let jn2 : Fin n := ⟨n - 2, by omega⟩
  upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
    (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
    D.g' * S.ρ₂ jn2
lemma repairedMom2Near_def (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : repairedMom2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
        D.g' * S.ρ₂ jn2 := rfl
@[simp, grind =] lemma repairedMom2Near_apply (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : repairedMom2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
        D.g' * S.ρ₂ jn2 := rfl

/-- Second-order backward upwind energy residual in tube 1 at interior node `j ≥ 2`. -/
noncomputable def energy1Interior (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) : ℝ := (7 / 2 : ℝ) * upwindDeriv2Back S.T₁ (gridStep n) j hj -
  (S.Φ ^ 2 / S.ρ₁ j ^ 3) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj +
  (D.σ' / S.Φ) * (S.T₁ j - S.T₂ j) + D.g'
lemma energy1Interior_def (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    energy1Interior D n S j hj = (7 / 2 : ℝ) * upwindDeriv2Back S.T₁ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₁ j ^ 3) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj +
      (D.σ' / S.Φ) * (S.T₁ j - S.T₂ j) + D.g' := rfl
@[simp, grind =] lemma energy1Interior_apply (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    energy1Interior D n S j hj = (7 / 2 : ℝ) * upwindDeriv2Back S.T₁ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₁ j ^ 3) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj +
      (D.σ' / S.Φ) * (S.T₁ j - S.T₂ j) + D.g' := rfl

/-- First-order backward upwind energy residual in tube 1 at near-inflow node `j = 1`. -/
noncomputable def energy1Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : ℝ := let j1 : Fin n := ⟨1, by omega⟩
  (7 / 2 : ℝ) * upwindDeriv1Back S.T₁ (gridStep n) j1 (by simp [j1]) -
    (S.Φ ^ 2 / S.ρ₁ j1 ^ 3) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
    (D.σ' / S.Φ) * (S.T₁ j1 - S.T₂ j1) + D.g'
lemma energy1Near_def (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n) (S : DiscreteState n) :
    energy1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      (7 / 2 : ℝ) * upwindDeriv1Back S.T₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 3) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
        (D.σ' / S.Φ) * (S.T₁ j1 - S.T₂ j1) + D.g' := rfl
@[simp, grind =] lemma energy1Near_apply (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : energy1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      (7 / 2 : ℝ) * upwindDeriv1Back S.T₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 3) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
        (D.σ' / S.Φ) * (S.T₁ j1 - S.T₂ j1) + D.g' := rfl

/-- Second-order forward upwind energy residual in tube 2 at interior node `j`
(`j + 2 < n`). -/
noncomputable def energy2Interior (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) : ℝ :=
  (7 / 2 : ℝ) * upwindDeriv2Fwd S.T₂ (gridStep n) j hj -
    (S.Φ ^ 2 / S.ρ₂ j ^ 3) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj +
    (D.σ' / S.Φ) * (S.T₁ j - S.T₂ j) + D.g'
lemma energy2Interior_def (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    energy2Interior D n S j hj = (7 / 2 : ℝ) * upwindDeriv2Fwd S.T₂ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₂ j ^ 3) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj +
      (D.σ' / S.Φ) * (S.T₁ j - S.T₂ j) + D.g' := rfl
@[simp, grind =] lemma energy2Interior_apply (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    energy2Interior D n S j hj = (7 / 2 : ℝ) * upwindDeriv2Fwd S.T₂ (gridStep n) j hj -
      (S.Φ ^ 2 / S.ρ₂ j ^ 3) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj +
      (D.σ' / S.Φ) * (S.T₁ j - S.T₂ j) + D.g' := rfl

/-- First-order forward upwind energy residual in tube 2 at near-inflow node `j = n - 2`. -/
noncomputable def energy2Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : ℝ := let jn2 : Fin n := ⟨n - 2, by omega⟩
  (7 / 2 : ℝ) * upwindDeriv1Fwd S.T₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
    (S.Φ ^ 2 / S.ρ₂ jn2 ^ 3) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
    (D.σ' / S.Φ) * (S.T₁ jn2 - S.T₂ jn2) + D.g'
lemma energy2Near_def (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n) (S : DiscreteState n) :
    energy2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      (7 / 2 : ℝ) * upwindDeriv1Fwd S.T₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 3) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
        (D.σ' / S.Φ) * (S.T₁ jn2 - S.T₂ jn2) + D.g' := rfl
@[simp, grind =] lemma energy2Near_apply (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : energy2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      (7 / 2 : ℝ) * upwindDeriv1Fwd S.T₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 3) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
        (D.σ' / S.Φ) * (S.T₁ jn2 - S.T₂ jn2) + D.g' := rfl

/-- Discrete tube-1 inflow Bernoulli energy residual at node `0`. -/
noncomputable def discBC1 (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    ℝ := (7 / 2 : ℝ) * S.T₁ ⟨0, hn⟩ + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ ⟨0, hn⟩) ^ 2 - (7 / 2 : ℝ) * D.TInt'
lemma discBC1_def (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC1 D n hn S =
      (7 / 2 : ℝ) * S.T₁ ⟨0, hn⟩ + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ ⟨0, hn⟩) ^ 2 -
        (7 / 2 : ℝ) * D.TInt' := rfl
@[simp, grind =] lemma discBC1_apply (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n)
    (S : DiscreteState n) : discBC1 D n hn S =
      (7 / 2 : ℝ) * S.T₁ ⟨0, hn⟩ + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ ⟨0, hn⟩) ^ 2 -
        (7 / 2 : ℝ) * D.TInt' := rfl

/-- Repaired tube-1 inflow adiabatic boundary residual at node `0`. -/
noncomputable def repairedDiscBC2 (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n)
    (S : DiscreteState n) : ℝ :=
  S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ diatomicGamma - S.pInt / (S.pInt / D.TInt') ^ diatomicGamma
lemma repairedDiscBC2_def (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n)
    (S : DiscreteState n) : repairedDiscBC2 D n hn S =
      S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ diatomicGamma - S.pInt / (S.pInt / D.TInt') ^ diatomicGamma :=
  rfl
@[simp, grind =] lemma repairedDiscBC2_apply (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n)
    (S : DiscreteState n) : repairedDiscBC2 D n hn S =
      S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ diatomicGamma - S.pInt / (S.pInt / D.TInt') ^ diatomicGamma :=
  rfl

/-- Discrete tube-2 inflow Bernoulli energy residual at node `n - 1`. -/
noncomputable def discBC3 (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) : ℝ :=
  (7 / 2 : ℝ) * S.T₂ ⟨n - 1, by omega⟩ +
    (1 / 2 : ℝ) * (S.Φ / S.ρ₂ ⟨n - 1, by omega⟩) ^ 2 - (7 / 2 : ℝ)
lemma discBC3_def (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) : discBC3 n hn S =
    (7 / 2 : ℝ) * S.T₂ ⟨n - 1, by omega⟩ +
      (1 / 2 : ℝ) * (S.Φ / S.ρ₂ ⟨n - 1, by omega⟩) ^ 2 - (7 / 2 : ℝ) := rfl
@[simp, grind =] lemma discBC3_apply (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC3 n hn S = (7 / 2 : ℝ) * S.T₂ ⟨n - 1, by omega⟩ +
      (1 / 2 : ℝ) * (S.Φ / S.ρ₂ ⟨n - 1, by omega⟩) ^ 2 - (7 / 2 : ℝ) := rfl

/-- Discrete tube-2 inflow adiabatic boundary residual at node `n - 1`. -/
noncomputable def discBC4 (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) : ℝ :=
  S.p₂ ⟨n - 1, by omega⟩ / S.ρ₂ ⟨n - 1, by omega⟩ ^ diatomicGamma - 1
lemma discBC4_def (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC4 n hn S = S.p₂ ⟨n - 1, by omega⟩ / S.ρ₂ ⟨n - 1, by omega⟩ ^ diatomicGamma - 1 := rfl
@[simp, grind =] lemma discBC4_apply (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC4 n hn S = S.p₂ ⟨n - 1, by omega⟩ / S.ρ₂ ⟨n - 1, by omega⟩ ^ diatomicGamma - 1 := rfl

/-- Discrete tube-1 exit pressure boundary residual $p_{1,n-1} - 1$ at node `n - 1`. -/
noncomputable def discBC5 (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) : ℝ :=
  S.p₁ ⟨n - 1, by omega⟩ - 1
lemma discBC5_def (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC5 n hn S = S.p₁ ⟨n - 1, by omega⟩ - 1 := rfl
@[simp, grind =] lemma discBC5_apply (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC5 n hn S = S.p₁ ⟨n - 1, by omega⟩ - 1 := rfl

/-- Discrete tube-2 exit pressure boundary residual $p_{2,0} - p_{\mathrm{int}}$ at node `0`. -/
noncomputable def discBC6 (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) : ℝ := S.p₂ ⟨0, hn⟩ - S.pInt
lemma discBC6_def (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC6 n hn S = S.p₂ ⟨0, hn⟩ - S.pInt := rfl
@[simp, grind =] lemma discBC6_apply (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    discBC6 n hn S = S.p₂ ⟨0, hn⟩ - S.pInt := rfl

/-- Assembled `4 * n + 2`-component discrete residual evaluated on a `DiscreteState n`. -/
noncomputable def discreteResidual (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) (i : Fin (4 * n + 2)) : ℝ :=
  if h1 : (i : ℕ) < n then
    if h10 : (i : ℕ) = 0 then repairedDiscBC2 D n (by omega) S
    else if h11 : (i : ℕ) = 1 then repairedMom1Near D n (by omega) S
    else repairedMom1Interior D n S ⟨i.1, h1⟩ (by dsimp; omega)
  else if h2 : (i : ℕ) < 2 * n then
    if hk2 : ((i : ℕ) - n) + 2 < n then repairedMom2Interior D n S ⟨(i : ℕ) - n, by omega⟩ hk2
    else if hk1 : (i : ℕ) - n = n - 2 then repairedMom2Near D n (by omega) S
    else discBC4 n (by omega) S
  else if h3 : (i : ℕ) < 3 * n then
    if hk0 : (i : ℕ) - 2 * n = 0 then discBC1 D n (by omega) S
    else if hk1 : (i : ℕ) - 2 * n = 1 then energy1Near D n (by omega) S
    else energy1Interior D n S ⟨(i : ℕ) - 2 * n, by omega⟩ (by dsimp; omega)
  else if h4 : (i : ℕ) < 4 * n then
    if hk2 : ((i : ℕ) - 3 * n) + 2 < n then energy2Interior D n S ⟨(i : ℕ) - 3 * n, by omega⟩ hk2
    else if hk1 : (i : ℕ) - 3 * n = n - 2 then energy2Near D n (by omega) S
    else discBC3 n (by omega) S
  else if (i : ℕ) = 4 * n then discBC5 n (by omega) S
  else discBC6 n (by omega) S

/-- Vectorized residual map $\mathbf{F} : \mathbb{R}^{4n+2} \to \mathbb{R}^{4n+2}$. -/
noncomputable def discreteResidualVec (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (X : Fin (4 * n + 2) → ℝ) : Fin (4 * n + 2) → ℝ :=
  discreteResidual D n hn ((discreteStateEquiv n).symm X)
lemma discreteResidualVec_def (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n) :
    discreteResidualVec D n hn =
      fun X ↦ discreteResidual D n hn ((discreteStateEquiv n).symm X) := rfl
@[simp, grind =] lemma discreteResidualVec_apply (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (X : Fin (4 * n + 2) → ℝ) :
    discreteResidualVec D n hn X = discreteResidual D n hn ((discreteStateEquiv n).symm X) := rfl

lemma discreteResidual_tube1_zero (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨0, by omega⟩ = repairedDiscBC2 D n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_left (by omega), dite_eq_left rfl]
lemma discreteResidual_tube1_one (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨1, by omega⟩ = repairedMom1Near D n (by omega) S := by
  rw [discreteResidual]; dsimp only
  rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left rfl]
lemma discreteResidual_tube1_interior (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    discreteResidual D n hn S ⟨j.1, by omega⟩ = repairedMom1Interior D n S j hj := by
  have hjn := j.2; rw [discreteResidual]; dsimp only
  rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
lemma discreteResidual_tube2_interior (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    discreteResidual D n hn S ⟨n + j.1, by omega⟩ = repairedMom2Interior D n S j hj := by
  have hjn := j.2; rw [discreteResidual]; dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by simp)
lemma discreteResidual_tube2_near (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨n + (n - 2), by omega⟩ = repairedMom2Near D n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]
lemma discreteResidual_tube2_inflow (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨n + (n - 1), by omega⟩ = discBC4 n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega)]
lemma discreteResidual_energy1_zero (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨2 * n, by omega⟩ = discBC1 D n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega), dite_eq_left (by omega)]
lemma discreteResidual_energy1_one (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨2 * n + 1, by omega⟩ = energy1Near D n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
lemma discreteResidual_energy1_interior (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    discreteResidual D n hn S ⟨2 * n + j.1, by omega⟩ = energy1Interior D n S j hj := by
  have hjn := j.2; rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]; congr 1; exact Fin.ext (by simp)
lemma discreteResidual_energy2_interior (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    discreteResidual D n hn S ⟨3 * n + j.1, by omega⟩ = energy2Interior D n S j hj := by
  have hjn := j.2; rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_left (by omega)]; congr 1; exact Fin.ext (by simp)
lemma discreteResidual_energy2_near (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨3 * n + (n - 2), by omega⟩ = energy2Near D n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]
lemma discreteResidual_energy2_inflow (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨3 * n + (n - 1), by omega⟩ = discBC3 n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]
lemma discreteResidual_exit1 (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) : discreteResidual D n hn S ⟨4 * n, by omega⟩ = discBC5 n (by omega) S :=
  by rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]
lemma discreteResidual_exit2 (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (S : DiscreteState n) :
    discreteResidual D n hn S ⟨4 * n + 1, by omega⟩ = discBC6 n (by omega) S := by
  rw [discreteResidual]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Vanishing of `discreteResidual` is equivalent to vanishing of all $4n + 2$ equations. -/
theorem discreteResidual_eq_zero_iff {D : DimensionlessParams} {n : ℕ} {hn : 3 ≤ n}
    {S : DiscreteState n} :
    discreteResidual D n hn S = 0 ↔
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), repairedMom1Interior D n S j hj = 0) ∧
      repairedMom1Near D n (by omega) S = 0 ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n), repairedMom2Interior D n S j hj = 0) ∧
      repairedMom2Near D n (by omega) S = 0 ∧
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), energy1Interior D n S j hj = 0) ∧
      energy1Near D n (by omega) S = 0 ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n), energy2Interior D n S j hj = 0) ∧
      energy2Near D n (by omega) S = 0 ∧
      discBC1 D n (by omega) S = 0 ∧ repairedDiscBC2 D n (by omega) S = 0 ∧
      discBC3 n (by omega) S = 0 ∧ discBC4 n (by omega) S = 0 ∧
      discBC5 n (by omega) S = 0 ∧ discBC6 n (by omega) S = 0 := by
  constructor
  · intro h; have hc : ∀ k, discreteResidual D n hn S k = 0 := fun k ↦ congrFun h k
    exact ⟨fun j hj ↦ (discreteResidual_tube1_interior D n hn S j hj).symm.trans (hc _),
      (discreteResidual_tube1_one D n hn S).symm.trans (hc _),
      fun j hj ↦ (discreteResidual_tube2_interior D n hn S j hj).symm.trans (hc _),
      (discreteResidual_tube2_near D n hn S).symm.trans (hc _),
      fun j hj ↦ (discreteResidual_energy1_interior D n hn S j hj).symm.trans (hc _),
      (discreteResidual_energy1_one D n hn S).symm.trans (hc _),
      fun j hj ↦ (discreteResidual_energy2_interior D n hn S j hj).symm.trans (hc _),
      (discreteResidual_energy2_near D n hn S).symm.trans (hc _),
      (discreteResidual_energy1_zero D n hn S).symm.trans (hc _),
      (discreteResidual_tube1_zero D n hn S).symm.trans (hc _),
      (discreteResidual_energy2_inflow D n hn S).symm.trans (hc _),
      (discreteResidual_tube2_inflow D n hn S).symm.trans (hc _),
      (discreteResidual_exit1 D n hn S).symm.trans (hc _),
      (discreteResidual_exit2 D n hn S).symm.trans (hc _)⟩
  · rintro ⟨hm1, hm1n, hm2, hm2n, he1, he1n, he2, he2n, hbc1, hbc2, hbc3, hbc4, hbc5, hbc6⟩
    ext i; rw [Pi.zero_apply, discreteResidual]
    split_ifs with h1 _ _ _ hk2 _ _ _ _ _ hk2' _ _ <;> first
      | exact hbc2 | exact hm1n | exact hm1 ⟨i.1, h1⟩ (by dsimp; omega)
      | exact hm2 ⟨(i : ℕ) - n, by omega⟩ hk2 | exact hm2n | exact hbc4 | exact hbc1
      | exact he1n | exact he1 ⟨(i : ℕ) - 2 * n, by omega⟩ (by dsimp; omega)
      | exact he2 ⟨(i : ℕ) - 3 * n, by omega⟩ hk2' | exact he2n | exact hbc3
      | exact hbc5 | exact hbc6

/-- Coordinate-space characterization of `discreteResidualVec D n hn X = 0`. -/
theorem discreteResidualVec_eq_zero_iff {D : DimensionlessParams} {n : ℕ} {hn : 3 ≤ n}
    {X : Fin (4 * n + 2) → ℝ} :
    discreteResidualVec D n hn X = 0 ↔
      let S := (discreteStateEquiv n).symm X
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), repairedMom1Interior D n S j hj = 0) ∧
      repairedMom1Near D n (by omega) S = 0 ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n), repairedMom2Interior D n S j hj = 0) ∧
      repairedMom2Near D n (by omega) S = 0 ∧
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), energy1Interior D n S j hj = 0) ∧
      energy1Near D n (by omega) S = 0 ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n), energy2Interior D n S j hj = 0) ∧
      energy2Near D n (by omega) S = 0 ∧
      discBC1 D n (by omega) S = 0 ∧ repairedDiscBC2 D n (by omega) S = 0 ∧
      discBC3 n (by omega) S = 0 ∧ discBC4 n (by omega) S = 0 ∧
      discBC5 n (by omega) S = 0 ∧ discBC6 n (by omega) S = 0 := by
  rw [discreteResidualVec_apply, discreteResidual_eq_zero_iff]

/-- Restriction of a continuous `DimlessState` to the uniform $n$-point grid. -/
noncomputable def DimlessState.sampleGrid (n : ℕ) (S : DimlessState) : DiscreteState n where
  ρ₁ j := S.ρ₁ (gridNode n j); ρ₂ j := S.ρ₂ (gridNode n j)
  T₁ j := S.T₁ (gridNode n j); T₂ j := S.T₂ (gridNode n j); Φ := S.Φ; pInt := S.pInt

@[simp, grind =] lemma DimlessState.sampleGrid_ρ₁ (n : ℕ) (S : DimlessState) (j : Fin n) :
    (S.sampleGrid n).ρ₁ j = S.ρ₁ (gridNode n j) := rfl
@[simp, grind =] lemma DimlessState.sampleGrid_ρ₂ (n : ℕ) (S : DimlessState) (j : Fin n) :
    (S.sampleGrid n).ρ₂ j = S.ρ₂ (gridNode n j) := rfl
@[simp, grind =] lemma DimlessState.sampleGrid_T₁ (n : ℕ) (S : DimlessState) (j : Fin n) :
    (S.sampleGrid n).T₁ j = S.T₁ (gridNode n j) := rfl
@[simp, grind =] lemma DimlessState.sampleGrid_T₂ (n : ℕ) (S : DimlessState) (j : Fin n) :
    (S.sampleGrid n).T₂ j = S.T₂ (gridNode n j) := rfl
@[simp, grind =] lemma DimlessState.sampleGrid_Φ (n : ℕ) (S : DimlessState) :
    (S.sampleGrid n).Φ = S.Φ := rfl
@[simp, grind =] lemma DimlessState.sampleGrid_pInt (n : ℕ) (S : DimlessState) :
    (S.sampleGrid n).pInt = S.pInt := rfl

lemma DimlessState.sampleGrid_isRegular {n : ℕ} (hn : 2 ≤ n) {S : DimlessState}
    (hS : S.IsRegular) : (S.sampleGrid n).IsRegular := by
  rw [DimlessState.isRegular_iff] at hS; rw [DiscreteState.isRegular_iff]
  exact ⟨hS.1, hS.2.1, fun j ↦ by
    have hm := hS.2.2 _ (gridNode_mem_Icc hn j); exact ⟨hm.2.2.1, hm.2.2.2.1, hm.1, hm.2.1⟩⟩
lemma DimlessState.sampleGrid_p₁ {D : DimensionlessParams} {n : ℕ} (hn : 2 ≤ n)
    {S : DimlessState} (hode : IsDimlessODE D S) (j : Fin n) :
    (S.sampleGrid n).p₁ j = S.p₁ (gridNode n j) := by
  rw [isDimlessODE_def] at hode; have hz := hode (gridNode n j) (gridNode_mem_Icc hn j)
  rw [DiscreteState.p₁_apply, DimlessState.sampleGrid_T₁, DimlessState.sampleGrid_ρ₁, hz.1]
lemma DimlessState.sampleGrid_p₂ {D : DimensionlessParams} {n : ℕ} (hn : 2 ≤ n)
    {S : DimlessState} (hode : IsDimlessODE D S) (j : Fin n) :
    (S.sampleGrid n).p₂ j = S.p₂ (gridNode n j) := by
  rw [isDimlessODE_def] at hode; have hz := hode (gridNode n j) (gridNode_mem_Icc hn j)
  rw [DiscreteState.p₂_apply, DimlessState.sampleGrid_T₂, DimlessState.sampleGrid_ρ₂, hz.2.1]

private lemma dimlessODE_pointwise_mom {p ρ : ℝ → ℝ} {Φ g' z : ℝ} (hz : z ∈ Icc 0 1)
    (hρz : ρ z ≠ 0) (hρ : ContDiffOn ℝ 3 ρ (Icc 0 1)) (hp : ContDiffOn ℝ 3 p (Icc 0 1))
    (hode : HasDerivWithinAt (fun x ↦ p x + Φ ^ 2 / ρ x) (-ρ z * g') (Icc 0 1) z) :
    derivWithin p (Icc 0 1) z - (Φ ^ 2 / ρ z ^ 2) * derivWithin ρ (Icc 0 1) z + g' * ρ z = 0 := by
  have hd_p := (hp.differentiableOn (by norm_num) z hz).hasDerivWithinAt
  have hd_ρ := (hρ.differentiableOn (by norm_num) z hz).hasDerivWithinAt
  have hd_kin : HasDerivWithinAt (fun x ↦ Φ ^ 2 / ρ x)
      (-(Φ ^ 2 * derivWithin ρ (Icc 0 1) z) / ρ z ^ 2) (Icc 0 1) z := by
    convert (hd_ρ.inv hρz).const_mul (Φ ^ 2) using 1 <;> [rfl; ring]
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) z hz
  have heq := ((hd_p.add hd_kin).derivWithin hu).symm.trans (hode.derivWithin hu)
  linarith [show -(Φ ^ 2 * derivWithin ρ (Icc 0 1) z) / ρ z ^ 2 =
    -(Φ ^ 2 / ρ z ^ 2) * derivWithin ρ (Icc 0 1) z by ring]

private lemma dimlessODE_pointwise_en {T ρ : ℝ → ℝ} {Φ σ' Tdiff g' z : ℝ} (hz : z ∈ Icc 0 1)
    (hρz : ρ z ≠ 0) (hρ : ContDiffOn ℝ 3 ρ (Icc 0 1)) (hT : ContDiffOn ℝ 3 T (Icc 0 1))
    (hode : HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T x + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
      (-(σ' / Φ) * Tdiff - g') (Icc 0 1) z) :
    (7 / 2 : ℝ) * derivWithin T (Icc 0 1) z -
      (Φ ^ 2 / ρ z ^ 3) * derivWithin ρ (Icc 0 1) z + (σ' / Φ) * Tdiff + g' = 0 := by
  have hd_T := (hT.differentiableOn (by norm_num) z hz).hasDerivWithinAt.const_mul (7 / 2 : ℝ)
  have hd_ρ := (hρ.differentiableOn (by norm_num) z hz).hasDerivWithinAt
  have hd_div : HasDerivWithinAt (fun x ↦ Φ / ρ x)
      (-(Φ * derivWithin ρ (Icc 0 1) z) / ρ z ^ 2) (Icc 0 1) z := by
    convert (hd_ρ.inv hρz).const_mul Φ using 1 <;> [rfl; ring]
  have hd_kin : HasDerivWithinAt (fun x ↦ (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
      (-(Φ ^ 2 / ρ z ^ 3) * derivWithin ρ (Icc 0 1) z) (Icc 0 1) z := by
    convert (hd_div.pow 2).const_mul (1 / 2 : ℝ) using 1
    simp only [Nat.add_one_sub_one, pow_one]; field_simp [hρz]; ring
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) z hz
  have heq := ((hd_T.add hd_kin).derivWithin hu).symm.trans (hode.derivWithin hu)
  linarith

private lemma sampleGrid_mom_bound {p ρ : ℝ → ℝ} {Φ g' z Δz ρMin E h₁ res : ℝ}
    (hz : z ∈ Icc 0 1) (hρz : 0 < ρ z) (hρMin : 0 < ρMin) (hlo : ρMin ≤ ρ z) (hE : 0 ≤ E)
    (hcoeff : 1 ≤ h₁) (hρ : ContDiffOn ℝ 3 ρ (Icc 0 1)) (hp : ContDiffOn ℝ 3 p (Icc 0 1))
    (hode : HasDerivWithinAt (fun x ↦ p x + Φ ^ 2 / ρ x) (-ρ z * g') (Icc 0 1) z)
    (st : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hres : res = st p z Δz - (Φ ^ 2 / ρ z ^ 2) * st ρ z Δz + g' * ρ z)
    (hep : |st p z Δz - derivWithin p (Icc 0 1) z| ≤ E)
    (her : |st ρ z Δz - derivWithin ρ (Icc 0 1) z| ≤ E) :
    |res| ≤ (h₁ + Φ ^ 2 / ρMin ^ 2) * E := by
  have hcont := dimlessODE_pointwise_mom hz hρz.ne' hρ hp hode
  have hinv : Φ ^ 2 / ρ z ^ 2 ≤ Φ ^ 2 / ρMin ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hρMin) (by gcongr)
  have h0 : 0 ≤ Φ ^ 2 / ρ z ^ 2 := by positivity
  rw [show res = (st p z Δz - derivWithin p (Icc 0 1) z) -
      (Φ ^ 2 / ρ z ^ 2) * (st ρ z Δz - derivWithin ρ (Icc 0 1) z) by linarith]
  calc _ ≤ |st p z Δz - derivWithin p (Icc 0 1) z| +
        |(Φ ^ 2 / ρ z ^ 2) * (st ρ z Δz - derivWithin ρ (Icc 0 1) z)| := abs_sub _ _
    _ = |st p z Δz - derivWithin p (Icc 0 1) z| +
        (Φ ^ 2 / ρ z ^ 2) * |st ρ z Δz - derivWithin ρ (Icc 0 1) z| := by
        rw [abs_mul, abs_of_nonneg h0]
    _ ≤ E + (Φ ^ 2 / ρMin ^ 2) * E :=
        add_le_add hep (mul_le_mul hinv her (abs_nonneg _) (by positivity))
    _ ≤ (h₁ + Φ ^ 2 / ρMin ^ 2) * E := by nlinarith

private lemma sampleGrid_en_bound {T ρ : ℝ → ℝ} {Φ σ' Tdiff g' z Δz ρMin E h₂ res : ℝ}
    (hz : z ∈ Icc 0 1) (hρz : 0 < ρ z) (hρMin : 0 < ρMin) (hlo : ρMin ≤ ρ z) (hE : 0 ≤ E)
    (hcoeff : 0 ≤ h₂) (hρ : ContDiffOn ℝ 3 ρ (Icc 0 1)) (hT : ContDiffOn ℝ 3 T (Icc 0 1))
    (hode : HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T x + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
      (-(σ' / Φ) * Tdiff - g') (Icc 0 1) z)
    (st : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hres : res = (7 / 2 : ℝ) * st T z Δz - (Φ ^ 2 / ρ z ^ 3) * st ρ z Δz +
      (σ' / Φ) * Tdiff + g')
    (heT : |st T z Δz - derivWithin T (Icc 0 1) z| ≤ E)
    (her : |st ρ z Δz - derivWithin ρ (Icc 0 1) z| ≤ E) :
    |res| ≤ ((7 / 2 : ℝ) + h₂ + Φ ^ 2 / ρMin ^ 3) * E := by
  have hcont := dimlessODE_pointwise_en hz hρz.ne' hρ hT hode
  have hinv : Φ ^ 2 / ρ z ^ 3 ≤ Φ ^ 2 / ρMin ^ 3 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hρMin 3) (by gcongr)
  have h0 : 0 ≤ Φ ^ 2 / ρ z ^ 3 := by positivity
  have h72 : 0 ≤ (7 / 2 : ℝ) := by norm_num
  rw [show res = (7 / 2 : ℝ) * (st T z Δz - derivWithin T (Icc 0 1) z) -
      (Φ ^ 2 / ρ z ^ 3) * (st ρ z Δz - derivWithin ρ (Icc 0 1) z) by linarith]
  calc _ ≤ |(7 / 2 : ℝ) * (st T z Δz - derivWithin T (Icc 0 1) z)| +
        |(Φ ^ 2 / ρ z ^ 3) * (st ρ z Δz - derivWithin ρ (Icc 0 1) z)| := abs_sub _ _
    _ = (7 / 2 : ℝ) * |st T z Δz - derivWithin T (Icc 0 1) z| +
        (Φ ^ 2 / ρ z ^ 3) * |st ρ z Δz - derivWithin ρ (Icc 0 1) z| := by
        rw [abs_mul, abs_of_nonneg h72, abs_mul, abs_of_nonneg h0]
    _ ≤ (7 / 2 : ℝ) * E + (Φ ^ 2 / ρMin ^ 3) * E :=
        add_le_add (mul_le_mul_of_nonneg_left heT h72)
          (mul_le_mul hinv her (abs_nonneg _) (by positivity))
    _ ≤ ((7 / 2 : ℝ) + h₂ + Φ ^ 2 / ρMin ^ 3) * E := by nlinarith

/-- Explicit truncation-error bounds for the discrete residual evaluated at `S.sampleGrid n`,
for any $C^3([0, 1])$ solution `S` of `IsDimlessSolution D S`. -/
theorem discreteResidual_sampleGrid_bounds {D : DimensionlessParams} {S : DimlessState}
    (hsol : IsDimlessSolution D S)
    (hρ₁ : ContDiffOn ℝ 3 S.ρ₁ (Icc 0 1)) (hρ₂ : ContDiffOn ℝ 3 S.ρ₂ (Icc 0 1))
    (hT₁ : ContDiffOn ℝ 3 S.T₁ (Icc 0 1)) (hT₂ : ContDiffOn ℝ 3 S.T₂ (Icc 0 1))
    {ρ₁Min ρ₂Min M₂ M₃ : ℝ} (hρ₁Min : 0 < ρ₁Min) (hρ₂Min : 0 < ρ₂Min)
    (hρ₁_lo : ∀ y ∈ Icc 0 1, ρ₁Min ≤ S.ρ₁ y) (hρ₂_lo : ∀ y ∈ Icc 0 1, ρ₂Min ≤ S.ρ₂ y)
    (hM₂ : ∀ y ∈ Icc 0 1, |iteratedDerivWithin 2 S.p₁ (Icc 0 1) y| ≤ M₂ ∧
      |iteratedDerivWithin 2 S.p₂ (Icc 0 1) y| ≤ M₂ ∧
      |iteratedDerivWithin 2 S.ρ₁ (Icc 0 1) y| ≤ M₂ ∧
      |iteratedDerivWithin 2 S.ρ₂ (Icc 0 1) y| ≤ M₂ ∧
      |iteratedDerivWithin 2 S.T₁ (Icc 0 1) y| ≤ M₂ ∧
      |iteratedDerivWithin 2 S.T₂ (Icc 0 1) y| ≤ M₂)
    (hM₃ : ∀ y ∈ Icc 0 1, |iteratedDerivWithin 3 S.p₁ (Icc 0 1) y| ≤ M₃ ∧
      |iteratedDerivWithin 3 S.p₂ (Icc 0 1) y| ≤ M₃ ∧
      |iteratedDerivWithin 3 S.ρ₁ (Icc 0 1) y| ≤ M₃ ∧
      |iteratedDerivWithin 3 S.ρ₂ (Icc 0 1) y| ≤ M₃ ∧
      |iteratedDerivWithin 3 S.T₁ (Icc 0 1) y| ≤ M₃ ∧
      |iteratedDerivWithin 3 S.T₂ (Icc 0 1) y| ≤ M₃)
    {n : ℕ} (hn : 3 ≤ n) :
    let G := S.sampleGrid n; let ρMin := min ρ₁Min ρ₂Min
    let C₁ := ((7 / 2 : ℝ) + S.Φ ^ 2 / ρMin ^ 2 + S.Φ ^ 2 / ρMin ^ 3) * (M₂ / 2)
    let C₂ := ((7 / 2 : ℝ) + S.Φ ^ 2 / ρMin ^ 2 + S.Φ ^ 2 / ρMin ^ 3) * (M₃ / 3)
    discBC1 D n (by omega) G = 0 ∧ repairedDiscBC2 D n (by omega) G = 0 ∧
    discBC3 n (by omega) G = 0 ∧ discBC4 n (by omega) G = 0 ∧
    discBC5 n (by omega) G = 0 ∧ discBC6 n (by omega) G = 0 ∧
    |repairedMom1Near D n (by omega) G| ≤ C₁ * gridStep n ∧
    |repairedMom2Near D n (by omega) G| ≤ C₁ * gridStep n ∧
    |energy1Near D n (by omega) G| ≤ C₁ * gridStep n ∧
    |energy2Near D n (by omega) G| ≤ C₁ * gridStep n ∧
    (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), |repairedMom1Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
      |repairedMom2Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) ∧
    (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), |energy1Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
      |energy2Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) := by
  rw [isDimlessSolution_iff] at hsol; rcases hsol with ⟨hreg, hode, hbc⟩
  have hode' := hode; rw [isDimlessODE_def] at hode'
  have hp₁ : ContDiffOn ℝ 3 S.p₁ (Icc 0 1) := (hT₁.mul hρ₁).congr (fun z hz ↦ (hode' z hz).1)
  have hp₂ : ContDiffOn ℝ 3 S.p₂ (Icc 0 1) := (hT₂.mul hρ₂).congr (fun z hz ↦ (hode' z hz).2.1)
  have hp₁_grid : (S.sampleGrid n).p₁ = fun k ↦ S.p₁ (gridNode n k) :=
    funext (DimlessState.sampleGrid_p₁ (by omega) hode)
  have hp₂_grid : (S.sampleGrid n).p₂ = fun k ↦ S.p₂ (gridNode n k) :=
    funext (DimlessState.sampleGrid_p₂ (by omega) hode)
  have hρ₁_grid : (S.sampleGrid n).ρ₁ = fun k ↦ S.ρ₁ (gridNode n k) := rfl
  have hρ₂_grid : (S.sampleGrid n).ρ₂ = fun k ↦ S.ρ₂ (gridNode n k) := rfl
  have hT₁_grid : (S.sampleGrid n).T₁ = fun k ↦ S.T₁ (gridNode n k) := rfl
  have hT₂_grid : (S.sampleGrid n).T₂ = fun k ↦ S.T₂ (gridNode n k) := rfl
  have hreg' := hreg; rw [DimlessState.isRegular_iff] at hreg'
  have hρMin_pos := lt_min hρ₁Min hρ₂Min; have hstep := gridStep_pos (by omega : 2 ≤ n)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, zero_le_one⟩).1
  have hM₃_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩).1
  have hE₁ : 0 ≤ (1 / 2 : ℝ) * M₂ * gridStep n := by positivity
  have hE₂ : 0 ≤ (1 / 3 : ℝ) * M₃ * gridStep n ^ 2 := by positivity
  have hc1 : (1 : ℝ) ≤ (7 / 2 : ℝ) + S.Φ ^ 2 / min ρ₁Min ρ₂Min ^ 3 :=
    le_add_of_le_of_nonneg (by norm_num) (by positivity)
  have hc2 : 0 ≤ S.Φ ^ 2 / min ρ₁Min ρ₂Min ^ 2 := by positivity
  rw [hasDimlessBC_def] at hbc; rcases hbc with ⟨hbc1, hbc2, hbc3, hbc4, hbc5, hbc6⟩
  have h0 := gridNode_zero_mk (by omega : 1 ≤ n); have hlast := gridNode_last (by omega : 2 ≤ n)
  let j1 : Fin n := ⟨1, by omega⟩; have hj1 := gridNode_mem_Icc (by omega) j1
  have hj0 : gridNode n j1 - gridStep n ∈ Icc 0 1 := by
    rw [← gridNode_sub_one j1 (by simp [j1])]; exact gridNode_mem_Icc (by omega) ⟨0, by omega⟩
  let jn2 : Fin n := ⟨n - 2, by omega⟩; have hjn2 := gridNode_mem_Icc (by omega) jn2
  have hjn1 : gridNode n jn2 + gridStep n ∈ Icc 0 1 := by
    rw [← gridNode_succ (n - 2) (by omega)]; exact gridNode_mem_Icc (by omega) ⟨n - 2 + 1, by omega⟩
  have h2b_mem : ∀ (j : Fin n), 2 ≤ (j : ℕ) → gridNode n j - 2 * gridStep n ∈ Icc 0 1 :=
    fun j hj ↦ by
      rw [← gridNode_sub_two j hj]; exact gridNode_mem_Icc (by omega) ⟨j.1 - 2, by omega⟩
  have h2f_mem : ∀ (j : Fin n), (j : ℕ) + 2 < n → gridNode n j + 2 * gridStep n ∈ Icc 0 1 :=
    fun j hj ↦ by rw [← gridNode_add_two j hj]; exact gridNode_mem_Icc (by omega) ⟨j.1 + 2, hj⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [discBC1, DimlessState.sampleGrid_T₁, DimlessState.sampleGrid_ρ₁,
      DimlessState.sampleGrid_Φ, h0, sub_eq_zero]; exact hbc1
  · rw [repairedDiscBC2, DimlessState.sampleGrid_p₁ (by omega) hode, DimlessState.sampleGrid_ρ₁,
      DimlessState.sampleGrid_pInt, h0, sub_eq_zero]; exact hbc2
  · rw [discBC3, DimlessState.sampleGrid_T₂, DimlessState.sampleGrid_ρ₂,
      DimlessState.sampleGrid_Φ, hlast, sub_eq_zero]; exact hbc3
  · rw [discBC4, DimlessState.sampleGrid_p₂ (by omega) hode, DimlessState.sampleGrid_ρ₂, hlast,
      sub_eq_zero]; exact hbc4
  · rw [discBC5, DimlessState.sampleGrid_p₁ (by omega) hode, hlast, sub_eq_zero]; exact hbc5
  · rw [discBC6, DimlessState.sampleGrid_p₂ (by omega) hode, DimlessState.sampleGrid_pInt, h0,
      sub_eq_zero]; exact hbc6
  · exact (sampleGrid_mom_bound hj1 (hreg'.2.2 _ hj1).2.2.1 hρMin_pos
      ((min_le_left _ _).trans (hρ₁_lo _ hj1)) hE₁ hc1 hρ₁ hp₁ (hode' _ hj1).2.2.1
      upwindStencil1Back (by rw [repairedMom1Near, hp₁_grid, hρ₁_grid, upwindDeriv1Back_sample,
        upwindDeriv1Back_sample, DimlessState.sampleGrid_Φ])
      (upwindStencil1Back_sub_derivWithin_le zero_lt_one (hp₁.of_le (by norm_num)) hj1 hj0 hstep
        fun y hy ↦ (hM₂ y hy).1) (upwindStencil1Back_sub_derivWithin_le zero_lt_one
        (hρ₁.of_le (by norm_num)) hj1 hj0 hstep fun y hy ↦ (hM₂ y hy).2.2.1)).trans_eq (by ring)
  · exact (sampleGrid_mom_bound hjn2 (hreg'.2.2 _ hjn2).2.2.2.1 hρMin_pos
      ((min_le_right _ _).trans (hρ₂_lo _ hjn2)) hE₁ hc1 hρ₂ hp₂ (hode' _ hjn2).2.2.2.1
      upwindStencil1Fwd (by rw [repairedMom2Near, hp₂_grid, hρ₂_grid, upwindDeriv1Fwd_sample,
        upwindDeriv1Fwd_sample, DimlessState.sampleGrid_Φ])
      (upwindStencil1Fwd_sub_derivWithin_le zero_lt_one (hp₂.of_le (by norm_num)) hjn2 hjn1 hstep
        fun y hy ↦ (hM₂ y hy).2.1) (upwindStencil1Fwd_sub_derivWithin_le zero_lt_one
        (hρ₂.of_le (by norm_num)) hjn2 hjn1 hstep fun y hy ↦ (hM₂ y hy).2.2.2.1)).trans_eq (by ring)
  · exact (sampleGrid_en_bound hj1 (hreg'.2.2 _ hj1).2.2.1 hρMin_pos
      ((min_le_left _ _).trans (hρ₁_lo _ hj1)) hE₁ hc2 hρ₁ hT₁ (hode' _ hj1).2.2.2.2.1
      upwindStencil1Back (by rw [energy1Near, hT₁_grid, hρ₁_grid, upwindDeriv1Back_sample,
        upwindDeriv1Back_sample, DimlessState.sampleGrid_T₂, DimlessState.sampleGrid_Φ])
      (upwindStencil1Back_sub_derivWithin_le zero_lt_one (hT₁.of_le (by norm_num)) hj1 hj0 hstep
        fun y hy ↦ (hM₂ y hy).2.2.2.2.1) (upwindStencil1Back_sub_derivWithin_le zero_lt_one
        (hρ₁.of_le (by norm_num)) hj1 hj0 hstep fun y hy ↦ (hM₂ y hy).2.2.1)).trans_eq (by ring)
  · exact (sampleGrid_en_bound hjn2 (hreg'.2.2 _ hjn2).2.2.2.1 hρMin_pos
      ((min_le_right _ _).trans (hρ₂_lo _ hjn2)) hE₁ hc2 hρ₂ hT₂ (hode' _ hjn2).2.2.2.2.2
      upwindStencil1Fwd (by rw [energy2Near, hT₂_grid, hρ₂_grid, upwindDeriv1Fwd_sample,
        upwindDeriv1Fwd_sample, DimlessState.sampleGrid_T₁, DimlessState.sampleGrid_Φ])
      (upwindStencil1Fwd_sub_derivWithin_le zero_lt_one (hT₂.of_le (by norm_num)) hjn2 hjn1 hstep
        fun y hy ↦ (hM₂ y hy).2.2.2.2.2) (upwindStencil1Fwd_sub_derivWithin_le zero_lt_one
        (hρ₂.of_le (by norm_num)) hjn2 hjn1 hstep fun y hy ↦ (hM₂ y hy).2.2.2.1)).trans_eq (by ring)
  · intro j hj; have hm := gridNode_mem_Icc (by omega) j
    exact (sampleGrid_mom_bound hm (hreg'.2.2 _ hm).2.2.1 hρMin_pos
      ((min_le_left _ _).trans (hρ₁_lo _ hm)) hE₂ hc1 hρ₁ hp₁ (hode' _ hm).2.2.1
      upwindStencil2Back (by rw [repairedMom1Interior, hp₁_grid, hρ₁_grid,
        upwindDeriv2Back_sample, upwindDeriv2Back_sample, DimlessState.sampleGrid_Φ])
      (upwindStencil2Back_sub_derivWithin_le zero_lt_one hp₁ hm (h2b_mem j hj) hstep
        fun y hy ↦ (hM₃ y hy).1) (upwindStencil2Back_sub_derivWithin_le zero_lt_one hρ₁ hm
        (h2b_mem j hj) hstep fun y hy ↦ (hM₃ y hy).2.2.1)).trans_eq (by ring)
  · intro j hj; have hm := gridNode_mem_Icc (by omega) j
    exact (sampleGrid_mom_bound hm (hreg'.2.2 _ hm).2.2.2.1 hρMin_pos
      ((min_le_right _ _).trans (hρ₂_lo _ hm)) hE₂ hc1 hρ₂ hp₂ (hode' _ hm).2.2.2.1
      upwindStencil2Fwd (by rw [repairedMom2Interior, hp₂_grid, hρ₂_grid,
        upwindDeriv2Fwd_sample, upwindDeriv2Fwd_sample, DimlessState.sampleGrid_Φ])
      (upwindStencil2Fwd_sub_derivWithin_le zero_lt_one hp₂ hm (h2f_mem j hj) hstep
        fun y hy ↦ (hM₃ y hy).2.1) (upwindStencil2Fwd_sub_derivWithin_le zero_lt_one hρ₂ hm
        (h2f_mem j hj) hstep fun y hy ↦ (hM₃ y hy).2.2.2.1)).trans_eq (by ring)
  · intro j hj; have hm := gridNode_mem_Icc (by omega) j
    exact (sampleGrid_en_bound hm (hreg'.2.2 _ hm).2.2.1 hρMin_pos
      ((min_le_left _ _).trans (hρ₁_lo _ hm)) hE₂ hc2 hρ₁ hT₁ (hode' _ hm).2.2.2.2.1
      upwindStencil2Back (by rw [energy1Interior, hT₁_grid, hρ₁_grid, upwindDeriv2Back_sample,
        upwindDeriv2Back_sample, DimlessState.sampleGrid_T₂, DimlessState.sampleGrid_Φ])
      (upwindStencil2Back_sub_derivWithin_le zero_lt_one hT₁ hm (h2b_mem j hj) hstep
        fun y hy ↦ (hM₃ y hy).2.2.2.2.1) (upwindStencil2Back_sub_derivWithin_le zero_lt_one hρ₁ hm
        (h2b_mem j hj) hstep fun y hy ↦ (hM₃ y hy).2.2.1)).trans_eq (by ring)
  · intro j hj; have hm := gridNode_mem_Icc (by omega) j
    exact (sampleGrid_en_bound hm (hreg'.2.2 _ hm).2.2.2.1 hρMin_pos
      ((min_le_right _ _).trans (hρ₂_lo _ hm)) hE₂ hc2 hρ₂ hT₂ (hode' _ hm).2.2.2.2.2
      upwindStencil2Fwd (by rw [energy2Interior, hT₂_grid, hρ₂_grid, upwindDeriv2Fwd_sample,
        upwindDeriv2Fwd_sample, DimlessState.sampleGrid_T₁, DimlessState.sampleGrid_Φ])
      (upwindStencil2Fwd_sub_derivWithin_le zero_lt_one hT₂ hm (h2f_mem j hj) hstep
        fun y hy ↦ (hM₃ y hy).2.2.2.2.2) (upwindStencil2Fwd_sub_derivWithin_le zero_lt_one hρ₂ hm
        (h2f_mem j hj) hstep fun y hy ↦ (hM₃ y hy).2.2.2.1)).trans_eq (by ring)

private lemma exists_abs_max_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ M ≥ 0, ∀ y ∈ Icc 0 1, |f y| ≤ M := by
  obtain ⟨y, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hf.abs
  exact ⟨|f y|, abs_nonneg _, fun _ hy ↦ hm hy⟩

private lemma exists_common_deriv_bound (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ 3)
    {p₁ p₂ ρ₁ ρ₂ T₁ T₂ : ℝ → ℝ} (hp₁ : ContDiffOn ℝ 3 p₁ (Icc 0 1))
    (hp₂ : ContDiffOn ℝ 3 p₂ (Icc 0 1)) (hρ₁ : ContDiffOn ℝ 3 ρ₁ (Icc 0 1))
    (hρ₂ : ContDiffOn ℝ 3 ρ₂ (Icc 0 1)) (hT₁ : ContDiffOn ℝ 3 T₁ (Icc 0 1))
    (hT₂ : ContDiffOn ℝ 3 T₂ (Icc 0 1)) :
    ∃ M ≥ 0, ∀ y ∈ Icc 0 1,
      |iteratedDerivWithin m p₁ (Icc 0 1) y| ≤ M ∧ |iteratedDerivWithin m p₂ (Icc 0 1) y| ≤ M ∧
      |iteratedDerivWithin m ρ₁ (Icc 0 1) y| ≤ M ∧ |iteratedDerivWithin m ρ₂ (Icc 0 1) y| ≤ M ∧
      |iteratedDerivWithin m T₁ (Icc 0 1) y| ≤ M ∧ |iteratedDerivWithin m T₂ (Icc 0 1) y| ≤ M := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_abs_max_Icc (hp₁.continuousOn_iteratedDerivWithin hm hu)
  obtain ⟨M₂, _, hb₂⟩ := exists_abs_max_Icc (hp₂.continuousOn_iteratedDerivWithin hm hu)
  obtain ⟨M₃, _, hb₃⟩ := exists_abs_max_Icc (hρ₁.continuousOn_iteratedDerivWithin hm hu)
  obtain ⟨M₄, _, hb₄⟩ := exists_abs_max_Icc (hρ₂.continuousOn_iteratedDerivWithin hm hu)
  obtain ⟨M₅, _, hb₅⟩ := exists_abs_max_Icc (hT₁.continuousOn_iteratedDerivWithin hm hu)
  obtain ⟨M₆, _, hb₆⟩ := exists_abs_max_Icc (hT₂.continuousOn_iteratedDerivWithin hm hu)
  refine ⟨max M₁ (max M₂ (max M₃ (max M₄ (max M₅ M₆)))), hM₁.trans (le_max_left _ _),
    fun y hy ↦ ⟨(hb₁ y hy).trans (le_max_left _ _),
      (hb₂ y hy).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hb₃ y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hb₄ y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))),
      (hb₅ y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
      (hb₆ y hy).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))⟩⟩

/-- Grid-independent $O(\Delta z)$ / $O(\Delta z^2)$ consistency theorem for `discreteResidual`
evaluated on `S.sampleGrid n` for any $C^3([0, 1])$ solution `S` of `IsDimlessSolution D S`. -/
theorem discreteResidual_sampleGrid_consistency {D : DimensionlessParams} {S : DimlessState}
    (hsol : IsDimlessSolution D S)
    (hρ₁ : ContDiffOn ℝ 3 S.ρ₁ (Icc 0 1)) (hρ₂ : ContDiffOn ℝ 3 S.ρ₂ (Icc 0 1))
    (hT₁ : ContDiffOn ℝ 3 S.T₁ (Icc 0 1)) (hT₂ : ContDiffOn ℝ 3 S.T₂ (Icc 0 1)) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ (n : ℕ) (hn : 3 ≤ n),
      let G := S.sampleGrid n
      discBC1 D n (by omega) G = 0 ∧ repairedDiscBC2 D n (by omega) G = 0 ∧
      discBC3 n (by omega) G = 0 ∧ discBC4 n (by omega) G = 0 ∧
      discBC5 n (by omega) G = 0 ∧ discBC6 n (by omega) G = 0 ∧
      |repairedMom1Near D n (by omega) G| ≤ C₁ * gridStep n ∧
      |repairedMom2Near D n (by omega) G| ≤ C₁ * gridStep n ∧
      |energy1Near D n (by omega) G| ≤ C₁ * gridStep n ∧
      |energy2Near D n (by omega) G| ≤ C₁ * gridStep n ∧
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)),
        |repairedMom1Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
        |repairedMom2Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) ∧
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)),
        |energy1Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
        |energy2Interior D n G j hj| ≤ C₂ * gridStep n ^ 2) := by
  have hsol' := hsol; rw [isDimlessSolution_iff] at hsol'
  rcases hsol' with ⟨hreg, hode, _⟩; rw [DimlessState.isRegular_iff] at hreg
  have hode' := hode; rw [isDimlessODE_def] at hode'
  have hp₁ : ContDiffOn ℝ 3 S.p₁ (Icc 0 1) := (hT₁.mul hρ₁).congr (fun z hz ↦ (hode' z hz).1)
  have hp₂ : ContDiffOn ℝ 3 S.p₂ (Icc 0 1) := (hT₂.mul hρ₂).congr (fun z hz ↦ (hode' z hz).2.1)
  obtain ⟨y₁, hy₁, hmin₁⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hρ₁.continuousOn
  obtain ⟨y₂, hy₂, hmin₂⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hρ₂.continuousOn
  have hρ₁_pos : 0 < S.ρ₁ y₁ := (hreg.2.2 y₁ hy₁).2.2.1
  have hρ₂_pos : 0 < S.ρ₂ y₂ := (hreg.2.2 y₂ hy₂).2.2.2.1
  obtain ⟨M₂, _, hM₂⟩ := exists_common_deriv_bound 2 (by norm_num) hp₁ hp₂ hρ₁ hρ₂ hT₁ hT₂
  obtain ⟨M₃, _, hM₃⟩ := exists_common_deriv_bound 3 (by norm_num) hp₁ hp₂ hρ₁ hρ₂ hT₁ hT₂
  let ρMin := min (S.ρ₁ y₁) (S.ρ₂ y₂)
  refine ⟨((7 / 2 : ℝ) + S.Φ ^ 2 / ρMin ^ 2 + S.Φ ^ 2 / ρMin ^ 3) * (M₂ / 2), by positivity,
    ((7 / 2 : ℝ) + S.Φ ^ 2 / ρMin ^ 2 + S.Φ ^ 2 / ρMin ^ 3) * (M₃ / 3), by positivity,
    fun n hn ↦ discreteResidual_sampleGrid_bounds hsol hρ₁ hρ₂ hT₁ hT₂ hρ₁_pos hρ₂_pos
      (fun y hy ↦ hmin₁ hy) (fun y hy ↦ hmin₂ hy) hM₂ hM₃ hn⟩

end DiscreteSystem

end Papers.arxiv_2605_15409
