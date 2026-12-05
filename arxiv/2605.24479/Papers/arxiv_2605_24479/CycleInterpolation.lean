/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2605_24479.CircleHarmonicSobolev
public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.PeriodicEmbedding
public import Papers.arxiv_2605_24479.PeriodicQuadrature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Resistance-Arclength Cycle Interpolation, Mass Transfer, and Sinusoidal Test Vectors

This module constructs the continuous periodic piecewise-linear resistance-arclength interpolant
`cycleInterp` of a vertex vector on a weighted cycle, its piecewise-constant derivative
`cycleInterpDeriv`, and its periodic Sobolev embedding `cycleInterpToSobolev` into
`UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1`. Building on `Defs`, `PeriodicQuadrature`,
`PeriodicEmbedding`, and `CircleHarmonicSobolev`, it establishes the Dirichlet energy identity
and $L^2$ mass equivalence, low-energy quadratic and bilinear mass transfer, continuous mean
control for zero-sum vectors, and uniform Rayleigh-quotient estimates for phase-shifted
sinusoidal test vectors.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Resistance-arclength subdivision, piecewise-linear interpolant & Sobolev lift**:
  `cycleSubdivision`, `strictMono_cycleSubdivision`, `cycleSubdivision_mesh`, `cycleInterp`,
  `cycleInterp_prefixRes`, `cycleInterp_totalRes`, `cycleInterp_periodic_endpoints`,
  `cycleInterp_eq_on_Icc`, `continuous_cycleInterp`, `cycleInterpDeriv`,
  `cycleInterpDeriv_eq_of_mem_Ico`, `hasDerivAt_cycleInterp`,
  `intervalIntegrable_cycleInterpDeriv`, `intervalIntegrable_cycleInterpDeriv_sq`,
  `cycleInterp_ftc`, `cycleInterpToSobolev`, `coeFn_val_cycleInterpToSobolev`,
  `inner_val_cycleInterpToSobolev`, `inner_toL2_cycleInterpToSobolev`,
  `norm_sq_val_cycleInterpToSobolev`, `norm_sq_toL2_cycleInterpToSobolev`,
  `periodicGradEnergy_cycleInterpToSobolev`, `periodicMean_val_cycleInterpToSobolev`,
  `periodicMean_toL2_cycleInterpToSobolev`.
- **Dirichlet energy identity & $L^2$ mass equivalence**:
  `integral_cycleInterpDeriv_sq_eq_sum`, `dotProduct_laplacianMatrix_eq_integral_deriv_sq`,
  `dotProduct_laplacianMatrix_eq_periodicGradEnergy`, `integral_cycleInterp_sq_eq_sum`,
  `integral_cycleInterp_sq_bounds`.
- **Low-energy quadratic & bilinear mass transfer**: `inv_natCast_le_maxEdgeRatio`,
  `inv_natCast_le_mul_maxEdgeRatio`, `relDiscrepancy_add_inv_le_discParam`,
  `relDiscrepancy_add_inv_le_mul_discParam`, `bilinear_mass_transfer`, `low_energy_mass_transfer`.
- **Continuous mean control**: `continuous_mean_control`, `continuous_mean_control_discParam`,
  `continuous_mean_control_of_bounded`.
- **Phase-shifted sinusoidal Rayleigh test vectors**: `sinTestVec`, `sinTestVec_pi_div_two`,
  `centeredSinTestVec`, `sum_centeredSinTestVec`,
  `exists_smul_centeredSinTestVec_of_linear_comb`, `relDiscrepancy_le_one`,
  `abs_dotProduct_sinTestVec_sub_one_le`, `abs_avg_sinTestVec_le`,
  `abs_dotProduct_centeredSinTestVec_sub_one_le`,
  `dotProduct_centeredSinTestVec_laplacianMatrix_le`,
  `sinTestThreshold`, `sinTestConst`, `centeredSinTestVec_rayleigh_bounds`,
  `exists_centeredSinTestVec_rayleigh_bounds`.

## Source correspondence

Corresponds to `Manuscript_0521.tex`:
- `\label{lem:continuous_embed_disc}`, `\eqref{eq:energy_identity}`,
  `\eqref{eq:mass_equivalence}`: `cycleSubdivision`, `cycleInterp`, `cycleInterpDeriv`,
  `cycleInterp_ftc`, `cycleInterpToSobolev`, `dotProduct_laplacianMatrix_eq_integral_deriv_sq`,
  `dotProduct_laplacianMatrix_eq_periodicGradEnergy`, `integral_cycleInterp_sq_eq_sum`,
  `integral_cycleInterp_sq_bounds`.
- `\label{lem:low_energy_mass_transfer}`, `\eqref{eq:low_energy_mass_transfer}`,
  `\eqref{eq:bilinear_mass_transfer}`: `inv_natCast_le_maxEdgeRatio`,
  `inv_natCast_le_mul_maxEdgeRatio`, `relDiscrepancy_add_inv_le_discParam`,
  `relDiscrepancy_add_inv_le_mul_discParam`, `low_energy_mass_transfer`, `bilinear_mass_transfer`.
- `\label{lem:continuous_mean_control}`, `\eqref{eq:continuous_mean_control}`:
  `continuous_mean_control`, `continuous_mean_control_discParam`,
  `continuous_mean_control_of_bounded`.
- `\label{thm:fiedler-sine}`, `\label{cor:second-cosine}` (sinusoidal Rayleigh test-vector
  estimates): `sinTestVec`, `centeredSinTestVec`, `abs_dotProduct_sinTestVec_sub_one_le`,
  `abs_avg_sinTestVec_le`, `abs_dotProduct_centeredSinTestVec_sub_one_le`,
  `dotProduct_centeredSinTestVec_laplacianMatrix_le`, `centeredSinTestVec_rayleigh_bounds`,
  `exists_centeredSinTestVec_rayleigh_bounds`.
-/

@[expose] public section

open ElectricalNetwork Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2605_24479

/-! ### 1. Resistance-Arclength Subdivision, Piecewise-Linear Interpolant, and $H^1_{\mathrm{per}}$
Embedding -/

section SubdivisionAndInterp

variable {n : ℕ} [NeZero n]

/-- Finite resistance-arclength subdivision `0 = s_0 < s_1 < … < s_n = S` of `[0, totalRes c]`
associated with positive cycle conductances `hc : ∀ i, 0 < c i`. -/
noncomputable def cycleSubdivision {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    IntervalSubdivision 0 (totalRes c) where
  n := n
  hn := NeZero.pos n
  pts i := prefixRes c i.val
  monotone _ _ hij := prefixRes_mono (fun k ↦ (hc k).le) hij
  pts_zero := prefixRes_zero c
  pts_last := prefixRes_n_eq_totalRes c

/-- Definitional unfolding of `cycleSubdivision`. -/
theorem cycleSubdivision_def {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    cycleSubdivision hc =
      { n := n, hn := NeZero.pos n, pts := fun i ↦ prefixRes c i.val,
        monotone := fun _ _ hij ↦ prefixRes_mono (fun k ↦ (hc k).le) hij,
        pts_zero := prefixRes_zero c, pts_last := prefixRes_n_eq_totalRes c } := rfl

@[simp, grind =]
theorem cycleSubdivision_n {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    (cycleSubdivision hc).n = n := rfl

@[simp, grind =]
theorem cycleSubdivision_pts {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (i : Fin (n + 1)) :
    (cycleSubdivision hc).pts i = prefixRes c i.val := rfl

/-- The nodes of `cycleSubdivision hc` are strictly increasing. -/
theorem strictMono_cycleSubdivision {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    StrictMono (cycleSubdivision hc).pts := fun _ _ hij ↦
  prefixRes_strictMono (NeZero.pos n) hc hij

/-- The mesh of `cycleSubdivision hc` equals `maxEdgeRes c`. -/
@[simp, grind =]
theorem cycleSubdivision_mesh {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    (cycleSubdivision hc).mesh = maxEdgeRes c := by
  have hcell : ∀ i : Fin n,
      (cycleSubdivision hc).pts (i : Fin (cycleSubdivision hc).n).succ -
        (cycleSubdivision hc).pts (i : Fin (cycleSubdivision hc).n).castSucc = edgeRes c i :=
    fun i ↦ by
      change prefixRes c (i.val + 1) - prefixRes c i.val = edgeRes c i
      rw [prefixRes_succ_fin, add_sub_cancel_left]
  refine le_antisymm ((IntervalSubdivision.mesh_le_iff _).mpr fun i ↦ ?_)
    ((maxEdgeRes_le_iff (NeZero.pos n) c _).mpr fun i ↦ ?_)
  · exact (hcell i).trans_le (edgeRes_le_maxEdgeRes c i)
  · exact (hcell i).symm.trans_le ((cycleSubdivision hc).sub_le_mesh i)

/-- Continuous `S`-periodic piecewise-linear cycle interpolant `f_x : ℝ → ℝ` on `[0, totalRes c]`
over `cycleSubdivision hc`, satisfying `f_x(s_i) = x_i` for `i : Fin n` and
`f_x(S) = x_0 = f_x(0)` (clamped constantly outside `[0, totalRes c]`). -/
noncomputable def cycleInterp {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) : ℝ → ℝ :=
  (cycleSubdivision hc).piecewiseLinear fun t ↦
    let _ := Classical.propDecidable
    ∑ j : Fin (n + 1),
      if prefixRes c j.val = t then x ⟨j.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ else 0

/-- Definitional unfolding of `cycleInterp`. -/
theorem cycleInterp_def {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    cycleInterp hc x =
      (cycleSubdivision hc).piecewiseLinear fun t ↦
        let _ := Classical.propDecidable
        ∑ j : Fin (n + 1),
          if prefixRes c j.val = t then x ⟨j.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ else 0 := rfl

private lemma cycleNodal_at_pts {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ)
    (j₀ : Fin (n + 1)) :
    (let _ := Classical.propDecidable
     ∑ j : Fin (n + 1),
       if prefixRes c j.val = prefixRes c j₀.val then
         x ⟨j.val % n, Nat.mod_lt _ (NeZero.pos n)⟩
       else 0) = x ⟨j₀.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  classical
  have hinj := (strictMono_cycleSubdivision hc).injective
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    have hne : prefixRes c j.val ≠ prefixRes c j₀.val := fun heq ↦ hj (hinj heq)
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- Nodal evaluation of `cycleInterp hc x` at `prefixRes c k` (`k ≤ n`). -/
theorem cycleInterp_pts_nat {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) :
    cycleInterp hc x (prefixRes c k) = x ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  let j₀ : Fin ((cycleSubdivision hc).n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  change cycleInterp hc x ((cycleSubdivision hc).pts j₀) = _
  rw [cycleInterp_def, IntervalSubdivision.piecewiseLinear_pts]
  exact cycleNodal_at_pts hc x j₀

@[simp, grind =]
theorem cycleInterp_prefixRes {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) (i : Fin n) :
    cycleInterp hc x (prefixRes c i.val) = x i := by
  rw [cycleInterp_pts_nat hc x i.isLt.le]
  exact congrArg x (Fin.ext (Nat.mod_eq_of_lt i.isLt))

@[simp, grind =]
theorem cycleInterp_zero_right {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    cycleInterp hc x 0 = x ⟨0, NeZero.pos n⟩ := by
  simpa using cycleInterp_pts_nat hc x (Nat.zero_le n)

@[simp, grind =]
theorem cycleInterp_totalRes {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    cycleInterp hc x (totalRes c) = x ⟨0, NeZero.pos n⟩ := by
  rw [← prefixRes_n_eq_totalRes]; simpa using cycleInterp_pts_nat hc x le_rfl

/-- Periodic endpoint agreement `f_x(0) = f_x(S)` of `cycleInterp`. -/
theorem cycleInterp_periodic_endpoints {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    cycleInterp hc x 0 = cycleInterp hc x (totalRes c) := by
  rw [cycleInterp_zero_right, cycleInterp_totalRes]

/-- Explicit affine formula for `cycleInterp hc x` on each closed cell `[s_i, s_{i + 1}]`:
`f_x(t) = x_i + ((t - s_i) / r_i) * (x_{i + 1} - x_i)`. -/
theorem cycleInterp_eq_on_Icc {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (prefixRes c i.val) (prefixRes c (i.val + 1))) :
    cycleInterp hc x t = x i + (t - prefixRes c i.val) / edgeRes c i * (x (i + 1) - x i) := by
  let i' : Fin (cycleSubdivision hc).n := i
  have ht' : t ∈ Icc ((cycleSubdivision hc).pts i'.castSucc) ((cycleSubdivision hc).pts i'.succ) :=
    ht
  rw [cycleInterp_def, (cycleSubdivision hc).piecewiseLinear_eq_lineMap _ i' ht']
  have h1 := cycleNodal_at_pts hc x i.castSucc
  have h2 := cycleNodal_at_pts hc x i.succ
  have hmod1 : (⟨i.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hmod2 : (⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i + 1 :=
    Fin.ext (by simp [Fin.add_def])
  dsimp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  rw [hmod1] at h1; rw [hmod2] at h2
  refine (congrArg₂ (fun u v : ℝ ↦ AffineMap.lineMap u v
      ((t - prefixRes c i.val) / (prefixRes c (i.val + 1) - prefixRes c i.val))) h1 h2).trans ?_
  rw [prefixRes_succ_fin, add_sub_cancel_left, AffineMap.lineMap_apply_ring', add_comm]

@[simp, grind =]
theorem cycleInterp_zero_vec {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    cycleInterp hc (0 : Fin n → ℝ) = 0 := by
  classical
  rw [cycleInterp_def]
  have h0 : (fun t : ℝ ↦ ∑ j : Fin (n + 1),
      if prefixRes c j.val = t then (0 : Fin n → ℝ) ⟨j.val % n, Nat.mod_lt _ (NeZero.pos n)⟩
      else 0) = fun _ ↦ (0 : ℝ) := by ext; simp
  change (cycleSubdivision hc).piecewiseLinear _ = fun _ ↦ (0 : ℝ)
  rw [h0, IntervalSubdivision.piecewiseLinear_const]

@[simp]
theorem cycleInterp_const {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (v : ℝ) :
    cycleInterp hc (fun _ ↦ v) = fun _ ↦ v := by
  funext t
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [cycleInterp_def, IntervalSubdivision.piecewiseLinear_of_le_left _ _ ht0]
    simpa only [Fin.val_zero, prefixRes_zero] using cycleNodal_at_pts hc (fun _ ↦ v) 0
  · rcases le_or_gt (totalRes c) t with htS | htS
    · rw [cycleInterp_def, IntervalSubdivision.piecewiseLinear_of_right_le _ _ htS]
      simpa only [Fin.val_last, prefixRes_n_eq_totalRes] using
        cycleNodal_at_pts hc (fun _ ↦ v) (Fin.last n)
    · obtain ⟨i, hi⟩ := (cycleSubdivision hc).exists_mem_Icc ⟨ht0.le, htS.le⟩
      rw [cycleInterp_eq_on_Icc hc (fun _ ↦ v) i hi]; ring

/-- `cycleInterp hc` is additive in the vertex vector `x`. -/
theorem cycleInterp_add {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x y : Fin n → ℝ) :
    cycleInterp hc (x + y) = cycleInterp hc x + cycleInterp hc y := by
  classical
  rw [cycleInterp_def, cycleInterp_def, cycleInterp_def,
    ← (cycleSubdivision hc).piecewiseLinear_add]
  congr 1; ext t; dsimp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- `cycleInterp hc` is `ℝ`-homogeneous in the vertex vector `x`. -/
theorem cycleInterp_smul {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (a : ℝ) (x : Fin n → ℝ) :
    cycleInterp hc (a • x) = a • cycleInterp hc x := by
  classical
  rw [cycleInterp_def, cycleInterp_def, ← (cycleSubdivision hc).piecewiseLinear_smul]
  congr 1; ext t; dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- `cycleInterp hc` commutes with negation. -/
theorem cycleInterp_neg {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    cycleInterp hc (-x) = -cycleInterp hc x := by
  simpa only [neg_one_smul] using cycleInterp_smul hc (-1 : ℝ) x

/-- `cycleInterp hc` commutes with subtraction. -/
theorem cycleInterp_sub {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x y : Fin n → ℝ) :
    cycleInterp hc (x - y) = cycleInterp hc x - cycleInterp hc y := by
  rw [sub_eq_add_neg, cycleInterp_add, cycleInterp_neg, ← sub_eq_add_neg]

/-- Global continuity of `cycleInterp hc x` on `ℝ`. -/
theorem continuous_cycleInterp {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    Continuous (cycleInterp hc x) := by
  rw [cycleInterp_def]; exact (cycleSubdivision hc).continuous_piecewiseLinear _

/-- Continuity of `cycleInterp hc x` on `[0, totalRes c]`. -/
theorem continuousOn_cycleInterp {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    ContinuousOn (cycleInterp hc x) (Icc 0 (totalRes c)) :=
  (continuous_cycleInterp hc x).continuousOn

/-- Piecewise-constant derivative `f_x' : ℝ → ℝ` of `cycleInterp`, equal to
`(x (i + 1) - x i) / edgeRes c i` on each half-open cell `[s_i, s_{i + 1})` and `0` outside
`[0, totalRes c)`. -/
noncomputable def cycleInterpDeriv (c : Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n,
    (Ico (prefixRes c i.val) (prefixRes c (i.val + 1))).indicator
      (fun _ ↦ (x (i + 1) - x i) / edgeRes c i) t

/-- Definitional unfolding of `cycleInterpDeriv`. -/
theorem cycleInterpDeriv_def (c : Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    cycleInterpDeriv c x t =
      ∑ i : Fin n,
        (Ico (prefixRes c i.val) (prefixRes c (i.val + 1))).indicator
          (fun _ ↦ (x (i + 1) - x i) / edgeRes c i) t := rfl

omit [NeZero n] in
private lemma disjoint_cell_Ico {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {i j : Fin n} (hij : i ≠ j)
    {t : ℝ} (ht : t ∈ Ico (prefixRes c i.val) (prefixRes c (i.val + 1))) :
    t ∉ Ico (prefixRes c j.val) (prefixRes c (j.val + 1)) := fun htj ↦ by
  have hmono := prefixRes_mono hc
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [ht.2, htj.1, hmono (Nat.succ_le_of_lt hlt)]
  · linarith [htj.2, ht.1, hmono (Nat.succ_le_of_lt hgt)]

/-- On each half-open cell `[s_i, s_{i + 1})`, `cycleInterpDeriv c x` takes the constant slope
`(x (i + 1) - x i) / edgeRes c i`. -/
theorem cycleInterpDeriv_eq_of_mem_Ico {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (x : Fin n → ℝ)
    (i : Fin n) {t : ℝ} (ht : t ∈ Ico (prefixRes c i.val) (prefixRes c (i.val + 1))) :
    cycleInterpDeriv c x t = (x (i + 1) - x i) / edgeRes c i := by
  rw [cycleInterpDeriv_def, Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · exact fun j _ hji ↦ indicator_of_notMem (disjoint_cell_Ico hc hji.symm ht) _
  · exact fun h ↦ absurd (Finset.mem_univ i) h

@[simp, grind =]
theorem cycleInterpDeriv_zero_vec (c : Fin n → ℝ) :
    cycleInterpDeriv c (0 : Fin n → ℝ) = 0 := by
  ext t; simp [cycleInterpDeriv_def]

@[simp]
theorem cycleInterpDeriv_const (c : Fin n → ℝ) (v : ℝ) :
    cycleInterpDeriv c (fun _ ↦ v) = 0 := by
  ext t; simp [cycleInterpDeriv_def]

/-- `cycleInterpDeriv c` is additive in the vertex vector `x`. -/
theorem cycleInterpDeriv_add (c : Fin n → ℝ) (x y : Fin n → ℝ) :
    cycleInterpDeriv c (x + y) = cycleInterpDeriv c x + cycleInterpDeriv c y := by
  ext t; simp only [Pi.add_apply, cycleInterpDeriv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ht : t ∈ Ico (prefixRes c i.val) (prefixRes c (i.val + 1)) <;>
    simp [ht, indicator_of_mem, indicator_of_notMem, add_sub_add_comm, add_div]

/-- `cycleInterpDeriv c` is `ℝ`-homogeneous in the vertex vector `x`. -/
theorem cycleInterpDeriv_smul (c : Fin n → ℝ) (a : ℝ) (x : Fin n → ℝ) :
    cycleInterpDeriv c (a • x) = a • cycleInterpDeriv c x := by
  ext t; simp only [Pi.smul_apply, smul_eq_mul, cycleInterpDeriv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ht : t ∈ Ico (prefixRes c i.val) (prefixRes c (i.val + 1))
  · simp only [indicator_of_mem ht]; ring
  · simp [indicator_of_notMem ht]

/-- `cycleInterpDeriv c` commutes with negation. -/
theorem cycleInterpDeriv_neg (c : Fin n → ℝ) (x : Fin n → ℝ) :
    cycleInterpDeriv c (-x) = -cycleInterpDeriv c x := by
  simpa only [neg_one_smul] using cycleInterpDeriv_smul c (-1 : ℝ) x

/-- `cycleInterpDeriv c` commutes with subtraction. -/
theorem cycleInterpDeriv_sub (c : Fin n → ℝ) (x y : Fin n → ℝ) :
    cycleInterpDeriv c (x - y) = cycleInterpDeriv c x - cycleInterpDeriv c y := by
  rw [sub_eq_add_neg, cycleInterpDeriv_add, cycleInterpDeriv_neg, ← sub_eq_add_neg]

/-- On every open subinterval `(s_i, s_{i + 1})`, `cycleInterp hc x` has derivative
`cycleInterpDeriv c x t`. -/
theorem hasDerivAt_cycleInterp {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ioo (prefixRes c i.val) (prefixRes c (i.val + 1))) :
    HasDerivAt (cycleInterp hc x) (cycleInterpDeriv c x t) t := by
  have heq : cycleInterp hc x =ᶠ[𝓝 t] fun u ↦
      x i + (u - prefixRes c i.val) / edgeRes c i * (x (i + 1) - x i) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact cycleInterp_eq_on_Icc hc x i ⟨hu.1.le, hu.2.le⟩
  have hd : HasDerivAt (fun u : ℝ ↦
      x i + (u - prefixRes c i.val) / edgeRes c i * (x (i + 1) - x i))
      ((x (i + 1) - x i) / edgeRes c i) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - prefixRes c i.val) / edgeRes c i)
        (1 / edgeRes c i) t := ((hasDerivAt_id t).sub_const _).div_const _
    simpa only [zero_add, one_div, inv_mul_eq_div] using
      (h1.mul_const (x (i + 1) - x i)).const_add (x i)
  rw [cycleInterpDeriv_eq_of_mem_Ico (fun k ↦ (hc k).le) x i ⟨ht.1.le, ht.2⟩]
  exact hd.congr_of_eventuallyEq heq

private lemma integrable_cycleInterpDeriv (c : Fin n → ℝ) (x : Fin n → ℝ) :
    Integrable (cycleInterpDeriv c x) volume := by
  rw [funext (cycleInterpDeriv_def c x)]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

/-- `cycleInterpDeriv c x` is interval-integrable on every real interval `a..b`. -/
theorem intervalIntegrable_cycleInterpDeriv (c : Fin n → ℝ) (x : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (cycleInterpDeriv c x) volume a b :=
  (integrable_cycleInterpDeriv c x).intervalIntegrable

/-- `(cycleInterpDeriv c x) ^ 2` is interval-integrable on every real interval `a..b`. -/
theorem intervalIntegrable_cycleInterpDeriv_sq (c : Fin n → ℝ) (x : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (cycleInterpDeriv c x t) ^ 2) volume a b := by
  have hm : AEStronglyMeasurable (cycleInterpDeriv c x) volume :=
    (integrable_cycleInterpDeriv c x).aestronglyMeasurable
  let M : ℝ := ∑ i : Fin n, |(x (i + 1) - x i) / edgeRes c i|
  have hbdd : ∀ t : ℝ, ‖(cycleInterpDeriv c x t) ^ 2‖ ≤ M ^ 2 := fun t ↦ by
    have hle : |cycleInterpDeriv c x t| ≤ M := by
      rw [cycleInterpDeriv_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases ht : t ∈ Ico (prefixRes c i.val) (prefixRes c (i.val + 1)) <;>
        simp [ht, indicator_of_mem, indicator_of_notMem]
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hint : IntegrableOn (fun t ↦ (cycleInterpDeriv c x t) ^ 2) (uIcc a b) volume :=
    MeasureTheory.IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
      (hm.pow 2).restrict (M ^ 2) (ae_of_all _ hbdd)
  exact intervalIntegrable_iff.mpr (hint.mono_set uIoc_subset_uIcc)

/-- Fundamental theorem of calculus for `cycleInterp hc x` on `[0, totalRes c]`:
`f_x(b) - f_x(a) = ∫ u in a..b, cycleInterpDeriv c x u`. -/
theorem cycleInterp_ftc {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (totalRes c)) (hb : b ∈ Icc (0 : ℝ) (totalRes c)) :
    cycleInterp hc x b - cycleInterp hc x a = ∫ u in a..b, cycleInterpDeriv c x u := by
  have ha' : a ∈ Icc ((cycleSubdivision hc).pts 0) ((cycleSubdivision hc).pts (Fin.last n)) := by
    simpa using ha
  have hb' : b ∈ Icc ((cycleSubdivision hc).pts 0) ((cycleSubdivision hc).pts (Fin.last n)) := by
    simpa using hb
  exact piecewise_ftc_of_subdivision (cycleSubdivision hc).monotone
    (by simpa using continuousOn_cycleInterp hc x)
    (by simpa using intervalIntegrable_cycleInterpDeriv c x 0 (totalRes c))
    (fun i _ ht ↦ hasDerivAt_cycleInterp hc x i ht) a b ha' hb'

/-- Periodic Sobolev embedding `f_x ∈ H^1_per(0, S)` of `cycleInterp hc x` into
`UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1`. -/
noncomputable def cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1 :=
  let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
  toPeriodicSobolev (continuousOn_cycleInterp hc x) (cycleInterp_periodic_endpoints hc x)
    (intervalIntegrable_cycleInterpDeriv c x 0 (totalRes c))
    (intervalIntegrable_cycleInterpDeriv_sq c x 0 (totalRes c))
    (fun _ _ ha hb ↦ cycleInterp_ftc hc x ha hb)

/-- Definitional unfolding of `cycleInterpToSobolev`. -/
theorem cycleInterpToSobolev_def {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    cycleInterpToSobolev hc x =
      let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
      toPeriodicSobolev (continuousOn_cycleInterp hc x) (cycleInterp_periodic_endpoints hc x)
        (intervalIntegrable_cycleInterpDeriv c x 0 (totalRes c))
        (intervalIntegrable_cycleInterpDeriv_sq c x 0 (totalRes c))
        (fun _ _ ha hb ↦ cycleInterp_ftc hc x ha hb) := rfl

/-- Almost-everywhere representative of `(cycleInterpToSobolev hc x).val` on
`UnitAddTorus (Fin 1)`. -/
theorem coeFn_val_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    ((cycleInterpToSobolev hc x).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      periodicCircleLift (totalRes c) (cycleInterp hc x) := by
  let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
  rw [cycleInterpToSobolev_def, ← UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact coeFn_toL2_toPeriodicSobolev _ _ _ _ _

/-- Almost-everywhere representative of `(cycleInterpToSobolev hc x).toL2` on
`UnitAddTorus (Fin 1)`. -/
theorem coeFn_toL2_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) :
    ((cycleInterpToSobolev hc x).toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      periodicCircleLift (totalRes c) (cycleInterp hc x) := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact coeFn_val_cycleInterpToSobolev hc x

/-- `L²([0, S])` inner product of `(cycleInterpToSobolev hc x).val` and
`(cycleInterpToSobolev hc y).val`. -/
theorem inner_val_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x y : Fin n → ℝ) :
    ⟪(cycleInterpToSobolev hc x).val, (cycleInterpToSobolev hc y).val⟫_ℝ =
      ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc x t * cycleInterp hc y t := by
  let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
  rw [cycleInterpToSobolev_def, cycleInterpToSobolev_def,
    ← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact inner_toL2_toPeriodicSobolev _ _ _ _ _ _ _ _ _ _

/-- `L²([0, S])` inner product of `(cycleInterpToSobolev hc x).toL2` and
`(cycleInterpToSobolev hc y).toL2`. -/
theorem inner_toL2_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x y : Fin n → ℝ) :
    ⟪(cycleInterpToSobolev hc x).toL2, (cycleInterpToSobolev hc y).toL2⟫_ℝ =
      ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc x t * cycleInterp hc y t := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact inner_val_cycleInterpToSobolev hc x y

/-- `L²([0, S])` squared norm of `(cycleInterpToSobolev hc x).val`. -/
theorem norm_sq_val_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    ‖(cycleInterpToSobolev hc x).val‖ ^ 2 =
      ∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc x t) ^ 2 := by
  let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
  rw [cycleInterpToSobolev_def, ← UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact norm_sq_toL2_toPeriodicSobolev _ _ _ _ _

/-- `L²([0, S])` squared norm of `(cycleInterpToSobolev hc x).toL2`. -/
theorem norm_sq_toL2_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) :
    ‖(cycleInterpToSobolev hc x).toL2‖ ^ 2 =
      ∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc x t) ^ 2 := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact norm_sq_val_cycleInterpToSobolev hc x

/-- Dirichlet gradient energy of `cycleInterpToSobolev hc x` equals
`∫ t in 0..(totalRes c), (cycleInterpDeriv c x t) ^ 2`. -/
theorem periodicGradEnergy_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (x : Fin n → ℝ) :
    UnitAddTorus.periodicGradEnergy 1 (totalRes c) (cycleInterpToSobolev hc x) =
      ∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c x t) ^ 2 := by
  let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
  rw [cycleInterpToSobolev_def]; exact periodicGradEnergy_toPeriodicSobolev _ _ _ _ _

/-- Spatial mean of `(cycleInterpToSobolev hc x).val` equals
`(totalRes c)⁻¹ * ∫ t in 0..(totalRes c), cycleInterp hc x t`. -/
theorem periodicMean_val_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (x : Fin n → ℝ) :
    UnitAddTorus.periodicMean (cycleInterpToSobolev hc x).val =
      (totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc x t := by
  let _ : Fact (0 < totalRes c) := ⟨totalRes_pos (NeZero.pos n) hc⟩
  rw [cycleInterpToSobolev_def, ← UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact periodicMean_toL2_toPeriodicSobolev _ _ _ _ _

/-- Spatial mean of `(cycleInterpToSobolev hc x).toL2` equals
`(totalRes c)⁻¹ * ∫ t in 0..(totalRes c), cycleInterp hc x t`. -/
theorem periodicMean_toL2_cycleInterpToSobolev {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) :
    UnitAddTorus.periodicMean (cycleInterpToSobolev hc x).toL2 =
      (totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc x t := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact periodicMean_val_cycleInterpToSobolev hc x

end SubdivisionAndInterp

/-! ### 2. Dirichlet Energy Identity and $L^2$ Mass Equivalence -/

section EnergyAndMass

variable {n : ℕ} [NeZero n]

private lemma sum_integral_cells {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (totalRes c)) :
    ∫ t in (0 : ℝ)..(totalRes c), g t =
      ∑ i : Fin n, ∫ t in (prefixRes c i.val)..(prefixRes c (i.val + 1)), g t := by
  have hmono := prefixRes_mono fun i ↦ (hc i).le
  have hS : totalRes c = prefixRes c n := (prefixRes_n_eq_totalRes c).symm
  have hcell : ∀ k < n, IntervalIntegrable g volume (prefixRes c k) (prefixRes c (k + 1)) :=
    fun k hk ↦ hg.mono_set (by
      rw [uIcc_of_le (hmono (Nat.le_succ k)), uIcc_of_le (totalRes_pos (NeZero.pos n) hc).le]
      exact Icc_subset_Icc (by simpa using hmono (Nat.zero_le k))
        (by rw [hS]; exact hmono (Nat.succ_le_of_lt hk)))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  rw [prefixRes_zero, prefixRes_n_eq_totalRes] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]

/-- Integral of `(cycleInterpDeriv c x) ^ 2` over `[0, totalRes c]` equals the discrete edge
Dirichlet sum `∑ i : Fin n, c i * (x i - x (i + 1)) ^ 2`. -/
theorem integral_cycleInterpDeriv_sq_eq_sum {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    ∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c x t) ^ 2 =
      ∑ i : Fin n, c i * (x i - x (i + 1)) ^ 2 := by
  rw [sum_integral_cells hc (intervalIntegrable_cycleInterpDeriv_sq c x 0 (totalRes c))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : prefixRes c i.val ≤ prefixRes c (i.val + 1) := by
    rw [prefixRes_succ_fin]; linarith [edgeRes_pos hc i]
  have hae : ∀ᵐ t ∂volume,
      t ∈ uIoc (prefixRes c i.val) (prefixRes c (i.val + 1)) →
        (cycleInterpDeriv c x t) ^ 2 = ((x (i + 1) - x i) / edgeRes c i) ^ 2 := by
    have hne : ({prefixRes c (i.val + 1)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton _
    filter_upwards [hne] with t ht_ne ht_mem
    rw [uIoc_of_le hle] at ht_mem
    rw [cycleInterpDeriv_eq_of_mem_Ico (fun k ↦ (hc k).le) x i
      ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
    prefixRes_succ_fin, add_sub_cancel_left, smul_eq_mul, edgeRes_def]
  have hc_ne : c i ≠ 0 := (hc i).ne'
  field_simp [hc_ne]; ring

/-- **Weighted-cycle Dirichlet energy identity**:
`xᵀ L x = ∫ t in 0..(totalRes c), (cycleInterpDeriv c x t) ^ 2`. -/
theorem dotProduct_laplacianMatrix_eq_integral_deriv_sq (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    x ⬝ᵥ (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec x =
      ∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c x t) ^ 2 := by
  rw [weightedCycleNetwork_dotProduct_laplacianMatrix hn c hc x,
    integral_cycleInterpDeriv_sq_eq_sum hc x]

/-- **Periodic Sobolev Dirichlet energy identity**:
`xᵀ L x = UnitAddTorus.periodicGradEnergy 1 (totalRes c) (cycleInterpToSobolev hc x)`. -/
theorem dotProduct_laplacianMatrix_eq_periodicGradEnergy (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    x ⬝ᵥ (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec x =
      UnitAddTorus.periodicGradEnergy 1 (totalRes c) (cycleInterpToSobolev hc x) := by
  rw [dotProduct_laplacianMatrix_eq_integral_deriv_sq hn hc x,
    periodicGradEnergy_cycleInterpToSobolev hc x]

/-- Exact piecewise-quadratic formula for `∫ t in 0..(totalRes c), (cycleInterp hc x t) ^ 2`. -/
theorem integral_cycleInterp_sq_eq_sum {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    ∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc x t) ^ 2 =
      ∑ i : Fin n, (edgeRes c i / 3) * (x i ^ 2 + x i * x (i + 1) + x (i + 1) ^ 2) := by
  have hint : IntervalIntegrable (fun t ↦ (cycleInterp hc x t) ^ 2) volume 0 (totalRes c) :=
    ((continuous_cycleInterp hc x).pow 2).intervalIntegrable 0 (totalRes c)
  rw [sum_integral_cells hc hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let s₀ := prefixRes c i.val
  let r := edgeRes c i
  let d := x (i + 1) - x i
  have hr_pos : 0 < r := edgeRes_pos hc i
  have hle : s₀ ≤ prefixRes c (i.val + 1) := by dsimp [s₀]; rw [prefixRes_succ_fin]; linarith
  have hcongr : ∫ t in s₀..(prefixRes c (i.val + 1)), (cycleInterp hc x t) ^ 2 =
      ∫ t in s₀..(prefixRes c (i.val + 1)), (x i + (t - s₀) / r * d) ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hle] at ht; rw [cycleInterp_eq_on_Icc hc x i ht]
  let F : ℝ → ℝ := fun t ↦
    (t - s₀) * x i ^ 2 + (t - s₀) ^ 2 / r * (x i * d) + (t - s₀) ^ 3 / (3 * r ^ 2) * d ^ 2
  have hderiv : ∀ t ∈ uIcc s₀ (prefixRes c (i.val + 1)),
      HasDerivAt F ((x i + (t - s₀) / r * d) ^ 2) t := fun t _ ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - s₀) 1 t := (hasDerivAt_id t).sub_const s₀
    refine (((hsub.mul_const (x i ^ 2)).add
      (((hsub.pow 2).div_const r).mul_const (x i * d))).add
      (((hsub.pow 3).div_const (3 * r ^ 2)).mul_const (d ^ 2))).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]; ring
  have hcont : Continuous fun t : ℝ ↦ (x i + (t - s₀) / r * d) ^ 2 := by fun_prop
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F, s₀, r, d]
  rw [prefixRes_succ_fin, add_sub_cancel_left, sub_self]
  have hr_ne : edgeRes c i ≠ 0 := (edgeRes_pos hc i).ne'
  field_simp [hr_ne]; ring

/-- **$L^2$ mass equivalence for `cycleInterp`** (`m₁ = 1 / (3 * κ)`, `m₂ = κ`):
under `IsBoundedConductance κ c`,
`(1 / (3 * κ)) * meanRes c * (x ⬝ᵥ x) ≤ ∫ t in 0..S, f_x(t)² ≤ κ * meanRes c * (x ⬝ᵥ x)`. -/
theorem integral_cycleInterp_sq_bounds {κ : ℝ} {c : Fin n → ℝ} (hc : IsBoundedConductance κ c)
    (x : Fin n → ℝ) :
    (1 / (3 * κ)) * meanRes c * (x ⬝ᵥ x) ≤
        ∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos x t) ^ 2 ∧
      ∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos x t) ^ 2 ≤
        κ * meanRes c * (x ⬝ᵥ x) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hc.one_le_kappa (NeZero.pos n))
  have hm_bds := hc.meanRes_bounds (NeZero.pos n)
  have hshift : ∑ i : Fin n, x (i + 1) ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun _ ↦ rfl
  have hdot : x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by simp [dotProduct, sq]
  have hdot_nn : 0 ≤ x ⬝ᵥ x := by rw [hdot]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hsum2 : ∑ i : Fin n, (x i ^ 2 + x (i + 1) ^ 2) = 2 * (x ⬝ᵥ x) := by
    rw [Finset.sum_add_distrib, hshift, hdot]; ring
  rw [integral_cycleInterp_sq_eq_sum hc.pos x]
  constructor
  · have hlo1 : (1 / (3 * κ)) * meanRes c * (x ⬝ᵥ x) ≤ (1 / (3 * κ)) * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm_bds.2) hdot_nn
    have hlo2 : (1 / (3 * κ)) * (x ⬝ᵥ x) = ∑ i : Fin n, (κ⁻¹ / 6) * (x i ^ 2 + x (i + 1) ^ 2) := by
      rw [← Finset.mul_sum, hsum2]; field_simp [hκ_pos.ne']; ring
    refine hlo1.trans (hlo2.trans_le (Finset.sum_le_sum fun i _ ↦ ?_))
    have hr_lo : κ⁻¹ ≤ edgeRes c i := (hc.edgeRes_bounds i).1
    have hr_nn : 0 ≤ edgeRes c i := (edgeRes_pos hc.pos i).le
    have hq_lo : (1 / 2 : ℝ) * (x i ^ 2 + x (i + 1) ^ 2) ≤
        x i ^ 2 + x i * x (i + 1) + x (i + 1) ^ 2 := by nlinarith [sq_nonneg (x i + x (i + 1))]
    calc
      (κ⁻¹ / 6) * (x i ^ 2 + x (i + 1) ^ 2)
          ≤ (edgeRes c i / 6) * (x i ^ 2 + x (i + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (edgeRes c i / 3) * ((1 / 2) * (x i ^ 2 + x (i + 1) ^ 2)) := by ring
      _ ≤ (edgeRes c i / 3) * (x i ^ 2 + x i * x (i + 1) + x (i + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hq_lo (by linarith)
  · have hhi1 : ∑ i : Fin n, (edgeRes c i / 3) * (x i ^ 2 + x i * x (i + 1) + x (i + 1) ^ 2) ≤
        ∑ i : Fin n, (1 / 2 : ℝ) * (x i ^ 2 + x (i + 1) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hr_hi : edgeRes c i ≤ 1 := (hc.edgeRes_bounds i).2
      have hr_nn : 0 ≤ edgeRes c i := (edgeRes_pos hc.pos i).le
      have hq_hi : x i ^ 2 + x i * x (i + 1) + x (i + 1) ^ 2 ≤
          (3 / 2 : ℝ) * (x i ^ 2 + x (i + 1) ^ 2) := by nlinarith [sq_nonneg (x i - x (i + 1))]
      calc
        (edgeRes c i / 3) * (x i ^ 2 + x i * x (i + 1) + x (i + 1) ^ 2)
            ≤ (edgeRes c i / 2) * (x i ^ 2 + x (i + 1) ^ 2) :=
              (mul_le_mul_of_nonneg_left hq_hi (by linarith)).trans_eq (by ring)
        _ ≤ (1 / 2) * (x i ^ 2 + x (i + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hhi2 : ∑ i : Fin n, (1 / 2 : ℝ) * (x i ^ 2 + x (i + 1) ^ 2) = x ⬝ᵥ x := by
      rw [← Finset.mul_sum, hsum2]; ring
    have h1_le : 1 ≤ κ * meanRes c := by
      have := mul_le_mul_of_nonneg_left hm_bds.1 hκ_pos.le
      rwa [mul_inv_cancel₀ hκ_pos.ne'] at this
    exact (hhi1.trans_eq hhi2).trans (by nlinarith)

end EnergyAndMass

/-! ### 3. Low-Energy Quadratic and Bilinear Mass Transfer -/

section MassTransfer

variable {n : ℕ} [NeZero n]

/-- For any nonempty cycle with positive conductances, `(n : ℝ)⁻¹ ≤ maxEdgeRatio c`. -/
theorem inv_natCast_le_maxEdgeRatio {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    (n : ℝ)⁻¹ ≤ maxEdgeRatio c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hS_pos : 0 < totalRes c := totalRes_pos (NeZero.pos n) hc
  have hS_le : totalRes c ≤ (n : ℝ) * maxEdgeRes c := by
    rw [totalRes_def]
    exact (Finset.sum_le_sum fun i _ ↦ edgeRes_le_maxEdgeRes c i).trans_eq (by simp)
  rw [maxEdgeRatio_def, inv_eq_one_div, div_le_div_iff₀ hn_pos hS_pos]; linarith

/-- Under `IsBoundedConductance κ c`, `(n : ℝ)⁻¹ ≤ κ * maxEdgeRatio c`. -/
theorem inv_natCast_le_mul_maxEdgeRatio {κ : ℝ} {c : Fin n → ℝ} (hc : IsBoundedConductance κ c) :
    (n : ℝ)⁻¹ ≤ κ * maxEdgeRatio c := by
  have h1 : 1 ≤ κ := hc.one_le_kappa (NeZero.pos n)
  have hη_nn : 0 ≤ maxEdgeRatio c := maxEdgeRatio_nonneg fun i ↦ (hc.pos i).le
  exact (inv_natCast_le_maxEdgeRatio hc.pos).trans (by nlinarith)

/-- For any nonempty cycle with positive conductances,
`relDiscrepancy c + (n : ℝ)⁻¹ ≤ discParam c`. -/
theorem relDiscrepancy_add_inv_le_discParam {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    relDiscrepancy c + (n : ℝ)⁻¹ ≤ discParam c := by
  rw [discParam_def]; linarith [inv_natCast_le_maxEdgeRatio hc]

/-- Under `IsBoundedConductance κ c`, `relDiscrepancy c + (n : ℝ)⁻¹ ≤ (1 + κ) * discParam c`. -/
theorem relDiscrepancy_add_inv_le_mul_discParam {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) :
    relDiscrepancy c + (n : ℝ)⁻¹ ≤ (1 + κ) * discParam c := by
  have h1 : 1 ≤ κ := hc.one_le_kappa (NeZero.pos n)
  have hδ_nn : 0 ≤ discParam c := discParam_nonneg fun i ↦ (hc.pos i).le
  exact (relDiscrepancy_add_inv_le_discParam hc.pos).trans (by nlinarith)

omit [NeZero n] in
private lemma integral_abs_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume a b)
    (hu1 : IntervalIntegrable u volume a b)
    (hv : IntervalIntegrable (fun t ↦ (v t) ^ 2) volume a b)
    (hv1 : IntervalIntegrable v volume a b) :
    ∫ t in a..b, |u t * v t| ≤
      Real.sqrt (∫ t in a..b, (u t) ^ 2) * Real.sqrt (∫ t in a..b, (v t) ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hu_mem : MemLp (fun t ↦ |u t|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq hu1.abs.1.1,
      show (fun t ↦ |u t| ^ 2) = fun t ↦ (u t) ^ 2 by ext t; exact sq_abs _]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hu
  have hv_mem : MemLp (fun t ↦ |v t|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq hv1.abs.1.1,
      show (fun t ↦ |v t| ^ 2) = fun t ↦ (v t) ^ 2 by ext t; exact sq_abs _]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hv
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hu_mem hv_mem
  have hsq_eq (w : ℝ → ℝ) : (∫ t, |w t| ^ (2 : ℝ) ∂μ) = ∫ t in a..b, (w t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ by
      norm_cast; exact sq_abs (w t))
  have hlhs : ∫ t, |u t| * |v t| ∂μ = ∫ t in a..b, |u t * v t| := by
    rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ (abs_mul _ _).symm)
  rw [hlhs, hsq_eq u, hsq_eq v] at hholder
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private lemma intervalIntegrable_mul_cycleInterpDeriv {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (z y : Fin n → ℝ) :
    IntervalIntegrable (fun t ↦ cycleInterpDeriv c z t * cycleInterp hc y t)
      volume 0 (totalRes c) := by
  have hS : 0 ≤ totalRes c := (totalRes_pos (NeZero.pos n) hc).le
  have hdf : IntegrableOn (cycleInterpDeriv c z) (Ioc 0 (totalRes c)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).1
      (intervalIntegrable_cycleInterpDeriv c z 0 (totalRes c))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuous_cycleInterp hc y).norm.continuousOn
  have hmul : Integrable (fun t ↦ cycleInterp hc y t * cycleInterpDeriv c z t)
      (volume.restrict (Ioc 0 (totalRes c))) := by
    refine hdf.bdd_mul (continuous_cycleInterp hc y).aestronglyMeasurable (c := M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hM ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS]
  exact hmul.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- **Bilinear low-energy mass transfer**:
if `z` and `y` satisfy `vᵀ L v ≤ C_star * n⁻² * (v ⬝ᵥ v)` (`0 < C_star`) under
`IsBoundedConductance κ c`, then
`|∫₀^S f_z(t) f_y(t) dt - r̄ (z ⬝ᵥ y)| ≤
  2 * √(κ * C_star) * discParam c * meanRes c * √(z ⬝ᵥ z) * √(y ⬝ᵥ y)`. -/
theorem bilinear_mass_transfer (hn : 3 ≤ n) {κ C_star : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hC : 0 < C_star) {z y : Fin n → ℝ}
    (hz : z ⬝ᵥ (weightedCycleNetwork hn c hc.pos).laplacianMatrix.mulVec z ≤
      C_star * (n : ℝ)⁻¹ ^ 2 * (z ⬝ᵥ z))
    (hy : y ⬝ᵥ (weightedCycleNetwork hn c hc.pos).laplacianMatrix.mulVec y ≤
      C_star * (n : ℝ)⁻¹ ^ 2 * (y ⬝ᵥ y)) :
    |(∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc.pos z t * cycleInterp hc.pos y t) -
        meanRes c * (z ⬝ᵥ y)| ≤
      2 * Real.sqrt (κ * C_star) * discParam c * meanRes c *
        Real.sqrt (z ⬝ᵥ z) * Real.sqrt (y ⬝ᵥ y) := by
  have hn0 : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hS : 0 < totalRes c := totalRes_pos hn0 hc.pos
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hc.one_le_kappa hn0)
  let Q : ℝ → ℝ := fun t ↦ cycleInterp hc.pos z t * cycleInterp hc.pos y t
  let Q' : ℝ → ℝ := fun t ↦
    cycleInterpDeriv c z t * cycleInterp hc.pos y t +
      cycleInterp hc.pos z t * cycleInterpDeriv c y t
  have hQ' : IntervalIntegrable Q' volume 0 (totalRes c) :=
    (intervalIntegrable_mul_cycleInterpDeriv hc.pos z y).add
      ((intervalIntegrable_mul_cycleInterpDeriv hc.pos y z).congr fun _ _ ↦ mul_comm _ _)
  have hQ_cont : ContinuousOn Q (Icc 0 (totalRes c)) :=
    ((continuous_cycleInterp hc.pos z).mul (continuous_cycleInterp hc.pos y)).continuousOn
  have hQ_ftc : ∀ t ∈ Icc (0 : ℝ) (totalRes c), Q t - Q 0 = ∫ u in (0 : ℝ)..t, Q' u :=
    fun t ht ↦ by
      have h0 : (0 : ℝ) ∈ Icc ((cycleSubdivision hc.pos).pts 0)
          ((cycleSubdivision hc.pos).pts (Fin.last (cycleSubdivision hc.pos).n)) := by
        rw [(cycleSubdivision hc.pos).pts_zero, (cycleSubdivision hc.pos).pts_last]
        exact ⟨le_rfl, hS.le⟩
      have ht' : t ∈ Icc ((cycleSubdivision hc.pos).pts 0)
          ((cycleSubdivision hc.pos).pts (Fin.last (cycleSubdivision hc.pos).n)) := by
        rw [(cycleSubdivision hc.pos).pts_zero, (cycleSubdivision hc.pos).pts_last]
        exact ht
      have hcont' : ContinuousOn Q
          (Icc ((cycleSubdivision hc.pos).pts 0)
            ((cycleSubdivision hc.pos).pts (Fin.last (cycleSubdivision hc.pos).n))) := by
        rw [(cycleSubdivision hc.pos).pts_zero, (cycleSubdivision hc.pos).pts_last]
        exact hQ_cont
      have hQ'' : IntervalIntegrable Q' volume
          ((cycleSubdivision hc.pos).pts 0)
          ((cycleSubdivision hc.pos).pts (Fin.last (cycleSubdivision hc.pos).n)) := by
        rw [(cycleSubdivision hc.pos).pts_zero, (cycleSubdivision hc.pos).pts_last]
        exact hQ'
      exact piecewise_ftc_of_subdivision (cycleSubdivision hc.pos).monotone
        hcont' hQ''
        (fun i _ hu ↦ (hasDerivAt_cycleInterp hc.pos z i hu).mul
          (hasDerivAt_cycleInterp hc.pos y i hu)) 0 t h0 ht'
  have hΔ : ∀ i ≤ n, |prefixRes c i / totalRes c - (i : ℝ) / n| ≤ relDiscrepancy c := fun i hi ↦ by
    simpa only [normPrefixRes_def] using abs_normPrefixRes_sub_le_relDiscrepancy hc.pos hi
  have hquad := abs_avg_sub_inv_mul_integral_le_of_ftc hS hn0
    ((prefixRes_mono fun i ↦ (hc.pos i).le).monotoneOn _) (prefixRes_zero c)
    (prefixRes_n_eq_totalRes c) hΔ hQ' hQ_ftc
  have hsum_Q : ∑ i ∈ Finset.range n, Q (prefixRes c i) = z ⬝ᵥ y := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp [Q]; rw [cycleInterp_prefixRes, cycleInterp_prefixRes]
  rw [hsum_Q] at hquad
  have hmul_S := mul_le_mul_of_nonneg_left hquad hS.le
  have hlhs_eq :
      totalRes c * |(n : ℝ)⁻¹ * (z ⬝ᵥ y) - (totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), Q t| =
        |(∫ t in (0 : ℝ)..(totalRes c), Q t) - meanRes c * (z ⬝ᵥ y)| := by
    have h1 : totalRes c *
        |(n : ℝ)⁻¹ * (z ⬝ᵥ y) - (totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), Q t| =
      |totalRes c * ((n : ℝ)⁻¹ * (z ⬝ᵥ y) -
        (totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), Q t)| := by
      rw [abs_mul, abs_of_pos hS]
    rw [h1, mul_sub, mul_inv_cancel_left₀ hS.ne', abs_sub_comm]
    congr 2; rw [meanRes_def]; ring
  rw [hlhs_eq] at hmul_S
  have hfg_int : ∫ t in (0 : ℝ)..(totalRes c), |Q' t| ≤
      (∫ t in (0 : ℝ)..(totalRes c), |cycleInterpDeriv c z t * cycleInterp hc.pos y t|) +
        ∫ t in (0 : ℝ)..(totalRes c), |cycleInterpDeriv c y t * cycleInterp hc.pos z t| := by
    have hi1 := (intervalIntegrable_mul_cycleInterpDeriv hc.pos z y).abs
    have hi2 := (intervalIntegrable_mul_cycleInterpDeriv hc.pos y z).abs
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_mono_on hS.le hQ'.abs (hi1.add hi2) fun t _ ↦ ?_
    dsimp [Q']; rw [mul_comm (cycleInterpDeriv c y t) (cycleInterp hc.pos z t)]
    exact abs_add_le _ _
  have hcs1 := integral_abs_mul_le_sqrt_mul_sqrt hS.le
    (intervalIntegrable_cycleInterpDeriv_sq c z 0 (totalRes c))
    (intervalIntegrable_cycleInterpDeriv c z 0 (totalRes c))
    (((continuous_cycleInterp hc.pos y).pow 2).intervalIntegrable 0 (totalRes c))
    ((continuous_cycleInterp hc.pos y).intervalIntegrable 0 (totalRes c))
  have hcs2 := integral_abs_mul_le_sqrt_mul_sqrt hS.le
    (intervalIntegrable_cycleInterpDeriv_sq c y 0 (totalRes c))
    (intervalIntegrable_cycleInterpDeriv c y 0 (totalRes c))
    (((continuous_cycleInterp hc.pos z).pow 2).intervalIntegrable 0 (totalRes c))
    ((continuous_cycleInterp hc.pos z).intervalIntegrable 0 (totalRes c))
  have hderiv_bound (v : Fin n → ℝ)
      (hv : v ⬝ᵥ (weightedCycleNetwork hn c hc.pos).laplacianMatrix.mulVec v ≤
        C_star * (n : ℝ)⁻¹ ^ 2 * (v ⬝ᵥ v)) :
      Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c v t) ^ 2) ≤
        Real.sqrt C_star * (n : ℝ)⁻¹ * Real.sqrt (v ⬝ᵥ v) := by
    rw [← dotProduct_laplacianMatrix_eq_integral_deriv_sq hn hc.pos v]
    have hsq := Real.sqrt_le_sqrt hv
    rwa [mul_assoc, Real.sqrt_mul hC.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hn_pos.le), ← mul_assoc] at hsq
  have hmass_bound (v : Fin n → ℝ) :
      Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos v t) ^ 2) ≤
        Real.sqrt κ * Real.sqrt (v ⬝ᵥ v) := by
    have hb := (integral_cycleInterp_sq_bounds hc v).2
    have hm1 : meanRes c ≤ 1 := (hc.meanRes_bounds hn0).2
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hle : ∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos v t) ^ 2 ≤ κ * (v ⬝ᵥ v) :=
      hb.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hκ_pos.le hm1) hv_nn)
    simpa [Real.sqrt_mul hκ_pos.le] using Real.sqrt_le_sqrt hle
  have hprod1 : Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c z t) ^ 2) *
      Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos y t) ^ 2) ≤
        Real.sqrt (κ * C_star) * (n : ℝ)⁻¹ * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (y ⬝ᵥ y) :=
    (mul_le_mul (hderiv_bound z hz) (hmass_bound y) (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (by rw [Real.sqrt_mul hκ_pos.le]; ring)
  have hprod2 : Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c y t) ^ 2) *
      Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos z t) ^ 2) ≤
        Real.sqrt (κ * C_star) * (n : ℝ)⁻¹ * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (y ⬝ᵥ y) :=
    (mul_le_mul (hderiv_bound y hy) (hmass_bound z) (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (by rw [Real.sqrt_mul hκ_pos.le]; ring)
  have hQ'_le : ∫ t in (0 : ℝ)..(totalRes c), |Q' t| ≤
      2 * Real.sqrt (κ * C_star) * (n : ℝ)⁻¹ * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (y ⬝ᵥ y) :=
    hfg_int.trans (by linarith)
  have hdisc := relDiscrepancy_add_inv_le_discParam hc.pos
  have hδ_nn : 0 ≤ discParam c := discParam_nonneg fun i ↦ (hc.pos i).le
  have hQ'_nn : 0 ≤ ∫ t in (0 : ℝ)..(totalRes c), |Q' t| :=
    intervalIntegral.integral_nonneg hS.le fun _ _ ↦ abs_nonneg _
  calc
    |(∫ t in (0 : ℝ)..(totalRes c), Q t) - meanRes c * (z ⬝ᵥ y)|
        ≤ totalRes c * ((relDiscrepancy c + (n : ℝ)⁻¹) *
            ∫ t in (0 : ℝ)..(totalRes c), |Q' t|) := hmul_S
    _ ≤ totalRes c * (discParam c *
          (2 * Real.sqrt (κ * C_star) * (n : ℝ)⁻¹ * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (y ⬝ᵥ y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdisc hQ'_le hQ'_nn hδ_nn) hS.le
    _ = 2 * Real.sqrt (κ * C_star) * discParam c * meanRes c *
          Real.sqrt (z ⬝ᵥ z) * Real.sqrt (y ⬝ᵥ y) := by
          rw [← mul_meanRes hn0 c]; field_simp [hn_pos.ne']

/-- **Quadratic low-energy mass transfer**:
if `zᵀ L z ≤ C_star * n⁻² * (z ⬝ᵥ z)` (`0 < C_star`) under `IsBoundedConductance κ c`, then
`|∫₀^S f_z(t)² dt - r̄ (z ⬝ᵥ z)| ≤ 2 * √(κ * C_star) * discParam c * meanRes c * (z ⬝ᵥ z)`. -/
theorem low_energy_mass_transfer (hn : 3 ≤ n) {κ C_star : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hC : 0 < C_star) {z : Fin n → ℝ}
    (hz : z ⬝ᵥ (weightedCycleNetwork hn c hc.pos).laplacianMatrix.mulVec z ≤
      C_star * (n : ℝ)⁻¹ ^ 2 * (z ⬝ᵥ z)) :
    |(∫ t in (0 : ℝ)..(totalRes c), (cycleInterp hc.pos z t) ^ 2) - meanRes c * (z ⬝ᵥ z)| ≤
      2 * Real.sqrt (κ * C_star) * discParam c * meanRes c * (z ⬝ᵥ z) := by
  have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  simpa only [sq, mul_assoc, Real.mul_self_sqrt hz_nn] using
    bilinear_mass_transfer hn hc hC hz hz

end MassTransfer

/-! ### 4. Continuous Mean Control for Zero-Sum Vectors -/

section ContinuousMeanControl

variable {n : ℕ} [NeZero n]

/-- **Continuous mean control**:
for any zero-sum vector `z : Fin n → ℝ` (`∑ i, z i = 0`) and positive conductances `c`,
`|S⁻¹ * ∫₀^S f_z(t) dt| ≤ (relDiscrepancy c + n⁻¹) * S ^ (1 / 2) * √(∫₀^S f_z'(t)² dt)`. -/
theorem continuous_mean_control {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) {z : Fin n → ℝ}
    (hz : ∑ i : Fin n, z i = 0) :
    |(totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc z t| ≤
      (relDiscrepancy c + (n : ℝ)⁻¹) * (totalRes c) ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c z t) ^ 2) := by
  have hn0 : 0 < n := NeZero.pos n
  have hS : 0 < totalRes c := totalRes_pos hn0 hc
  have hΔ : ∀ i ≤ n, |prefixRes c i / totalRes c - (i : ℝ) / n| ≤ relDiscrepancy c := fun i hi ↦ by
    simpa only [normPrefixRes_def] using abs_normPrefixRes_sub_le_relDiscrepancy hc hi
  have hquad := abs_avg_sub_inv_mul_integral_le_of_ftc hS hn0
    ((prefixRes_mono fun i ↦ (hc i).le).monotoneOn _) (prefixRes_zero c)
    (prefixRes_n_eq_totalRes c) hΔ (intervalIntegrable_cycleInterpDeriv c z 0 (totalRes c))
    (fun t ht ↦ cycleInterp_ftc hc z ⟨le_rfl, hS.le⟩ ht)
  have hsum : ∑ i ∈ Finset.range n, cycleInterp hc z (prefixRes c i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range,
      Finset.sum_congr rfl fun i _ ↦ cycleInterp_prefixRes hc z i, hz]
  rw [hsum, mul_zero, zero_sub, abs_neg] at hquad
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt (u := fun _ ↦ (1 : ℝ)) hS.le
    (by simp) intervalIntegrable_const
    (intervalIntegrable_cycleInterpDeriv_sq c z 0 (totalRes c))
    (intervalIntegrable_cycleInterpDeriv c z 0 (totalRes c))
  simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, Real.sqrt_eq_rpow (totalRes c)] at hcs
  have hΔ_nn : 0 ≤ relDiscrepancy c + (n : ℝ)⁻¹ :=
    add_nonneg (relDiscrepancy_nonneg fun i ↦ (hc i).le) (by positivity)
  exact hquad.trans ((mul_le_mul_of_nonneg_left hcs hΔ_nn).trans_eq (by ring))

/-- Specialization of `continuous_mean_control` bounding `relDiscrepancy c + n⁻¹` by
`discParam c`. -/
theorem continuous_mean_control_discParam {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) {z : Fin n → ℝ}
    (hz : ∑ i : Fin n, z i = 0) :
    |(totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc z t| ≤
      discParam c * (totalRes c) ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c z t) ^ 2) := by
  have hS : 0 ≤ totalRes c := (totalRes_pos (NeZero.pos n) hc).le
  have h1 := relDiscrepancy_add_inv_le_discParam hc
  have h2 : 0 ≤ (totalRes c) ^ (1 / 2 : ℝ) *
      Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c z t) ^ 2) :=
    mul_nonneg (Real.rpow_nonneg hS _) (Real.sqrt_nonneg _)
  exact (continuous_mean_control hc hz).trans (by nlinarith)

/-- Specialization of `continuous_mean_control` under `IsBoundedConductance κ c` with factor
`(1 + κ) * discParam c`. -/
theorem continuous_mean_control_of_bounded {κ : ℝ} {c : Fin n → ℝ} (hc : IsBoundedConductance κ c)
    {z : Fin n → ℝ} (hz : ∑ i : Fin n, z i = 0) :
    |(totalRes c)⁻¹ * ∫ t in (0 : ℝ)..(totalRes c), cycleInterp hc.pos z t| ≤
      (1 + κ) * discParam c * (totalRes c) ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c z t) ^ 2) := by
  have hS : 0 ≤ totalRes c := (totalRes_pos (NeZero.pos n) hc.pos).le
  have h1 := relDiscrepancy_add_inv_le_mul_discParam hc
  have h2 : 0 ≤ (totalRes c) ^ (1 / 2 : ℝ) *
      Real.sqrt (∫ t in (0 : ℝ)..(totalRes c), (cycleInterpDeriv c z t) ^ 2) :=
    mul_nonneg (Real.rpow_nonneg hS _) (Real.sqrt_nonneg _)
  exact (continuous_mean_control hc.pos hz).trans (by nlinarith)

end ContinuousMeanControl

/-! ### 5. Phase-Shifted Sinusoidal Rayleigh Test Vectors -/

section SinusoidalTestVectors

/-- Phase-shifted sinusoidal test vector
`x_i^(ψ) = √(2 / n) * sin(2π s_i / S + ψ)` on `Fin n`. -/
noncomputable def sinTestVec {n : ℕ} (c : Fin n → ℝ) (ψ : ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + ψ)

/-- Definitional unfolding of `sinTestVec`. -/
theorem sinTestVec_def {n : ℕ} (c : Fin n → ℝ) (ψ : ℝ) (i : Fin n) :
    sinTestVec c ψ i =
      Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + ψ) := rfl

@[simp, grind =]
theorem sinTestVec_apply {n : ℕ} (c : Fin n → ℝ) (ψ : ℝ) (i : Fin n) :
    sinTestVec c ψ i =
      Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + ψ) := rfl

/-- At phase `ψ = π / 2`, `sinTestVec` evaluates to the cosine mode
`√(2 / n) * cos(2π s_i / S)`. -/
theorem sinTestVec_pi_div_two {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    sinTestVec c (Real.pi / 2) i =
      Real.sqrt (2 / (n : ℝ)) * Real.cos (2 * Real.pi * prefixRes c i.val / totalRes c) := by
  rw [sinTestVec_def, Real.sin_add_pi_div_two]

/-- Centered phase-shifted sinusoidal test vector
`x̃^(ψ) = Matrix.centeringProj (Fin n) *ᵥ sinTestVec c ψ`. -/
noncomputable def centeredSinTestVec {n : ℕ} (c : Fin n → ℝ) (ψ : ℝ) : Fin n → ℝ :=
  Matrix.centeringProj (Fin n) *ᵥ sinTestVec c ψ

/-- Definitional unfolding of `centeredSinTestVec`. -/
theorem centeredSinTestVec_def {n : ℕ} (c : Fin n → ℝ) (ψ : ℝ) :
    centeredSinTestVec c ψ = Matrix.centeringProj (Fin n) *ᵥ sinTestVec c ψ := rfl

/-- Every `centeredSinTestVec c ψ` has zero vertex sum. -/
@[simp, grind =]
theorem sum_centeredSinTestVec {n : ℕ} (c : Fin n → ℝ) (ψ : ℝ) :
    ∑ i : Fin n, centeredSinTestVec c ψ i = 0 :=
  Matrix.sum_centeringProj_mulVec (Fin n) (sinTestVec c ψ)

/-- Every real linear combination `a • centeredSinTestVec c (π / 2) + b • centeredSinTestVec c 0`
is a scalar multiple `r • centeredSinTestVec c ψ` with `r ^ 2 = a ^ 2 + b ^ 2`. -/
theorem exists_smul_centeredSinTestVec_of_linear_comb {n : ℕ} (c : Fin n → ℝ) (a b : ℝ) :
    ∃ ψ : ℝ, ∃ r : ℝ, r ^ 2 = a ^ 2 + b ^ 2 ∧
      a • centeredSinTestVec c (Real.pi / 2) + b • centeredSinTestVec c 0 =
        r • centeredSinTestVec c ψ := by
  obtain ⟨ψ, σ, hσ, hcomb⟩ := exists_phase_sign_of_firstHarmonic a b
  refine ⟨ψ, σ * Real.sqrt (a ^ 2 + b ^ 2), ?_, ?_⟩
  · have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (by positivity)]
  · have hvec : a • sinTestVec c (Real.pi / 2) + b • sinTestVec c 0 =
        (σ * Real.sqrt (a ^ 2 + b ^ 2)) • sinTestVec c ψ := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sinTestVec_apply,
        Real.sin_add_pi_div_two, add_zero]
      linear_combination
        Real.sqrt (2 / (n : ℝ)) * hcomb (2 * Real.pi * prefixRes c i.val / totalRes c)
    rw [centeredSinTestVec_def, centeredSinTestVec_def, centeredSinTestVec_def,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hvec, Matrix.mulVec_smul]

/-- For any nonempty cycle with positive conductances, `relDiscrepancy c ≤ 1`. -/
theorem relDiscrepancy_le_one {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    relDiscrepancy c ≤ 1 := by
  have hn0 : 0 < n := NeZero.pos n
  have hS : 0 < totalRes c := totalRes_pos hn0 hc
  rw [relDiscrepancy_def, div_le_one hS, discrepancyD_le_iff hn0]
  intro p ℓ _ hℓ₂
  have h1 : 0 ≤ lStepRes c p ℓ := by
    rw [lStepRes_def]; exact Finset.sum_nonneg fun _ _ ↦ (edgeRes_pos hc _).le
  have h2 : lStepRes c p ℓ ≤ totalRes c := by
    rw [← lStepRes_n_eq_totalRes c p, lStepRes_def, lStepRes_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hℓ₂)
      fun _ _ _ ↦ (edgeRes_pos hc _).le
  have h3 : 0 ≤ (ℓ : ℝ) / (n : ℝ) * totalRes c := by positivity
  have h4 : (ℓ : ℝ) / (n : ℝ) * totalRes c ≤ totalRes c :=
    mul_le_of_le_one_left hS.le ((div_le_one (Nat.cast_pos.mpr hn0)).mpr (Nat.cast_le.mpr hℓ₂))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma monotoneOn_normPrefixRes {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    MonotoneOn (normPrefixRes c) (Iic n) := fun _ _ _ _ hij ↦ by
  simp only [normPrefixRes_def]
  exact div_le_div_of_nonneg_right (prefixRes_mono (fun k ↦ (hc k).le) hij)
    (totalRes_pos (NeZero.pos n) hc).le

/-- Uniform quadrature norm bound for `sinTestVec`:
`|sinTestVec c ψ ⬝ᵥ sinTestVec c ψ - 1| ≤ 4 * π * (relDiscrepancy c + n⁻¹)`. -/
theorem abs_dotProduct_sinTestVec_sub_one_le {n : ℕ} [NeZero n] {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (ψ : ℝ) :
    |sinTestVec c ψ ⬝ᵥ sinTestVec c ψ - 1| ≤ 4 * Real.pi * (relDiscrepancy c + (n : ℝ)⁻¹) := by
  have hn0 : 0 < n := NeZero.pos n
  let g : ℝ → ℝ := fun t ↦ 2 * Real.sin (2 * Real.pi * t + ψ) ^ 2
  let g' : ℝ → ℝ := fun t ↦ 4 * Real.pi * Real.sin (4 * Real.pi * t + 2 * ψ)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg'_cont : Continuous g' := by dsimp [g']; fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u + ψ) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).add_const ψ
    refine ((hin.sin.pow 2).const_mul 2).congr_deriv ?_
    dsimp [g']
    rw [show 4 * Real.pi * t + 2 * ψ = 2 * (2 * Real.pi * t + ψ) by ring, Real.sin_two_mul]; ring
  have hquad := quadrature_discrepancy_contDiff hn0 (monotoneOn_normPrefixRes hc)
    (normPrefixRes_zero c) (normPrefixRes_n hn0 hc)
    (fun _ hi ↦ abs_normPrefixRes_sub_le_relDiscrepancy hc hi)
    hg_cont.continuousOn hg'_cont.continuousOn fun t _ ↦ hderiv t
  have hint_g : ∫ t in (0 : ℝ)..1, g t = 1 := by
    let G : ℝ → ℝ := fun t ↦ t - (4 * Real.pi)⁻¹ * Real.sin (4 * Real.pi * t + 2 * ψ)
    have hG : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g t) t := fun t _ ↦ by
      have hin : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * u + 2 * ψ) (4 * Real.pi) t := by
        simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi)).add_const (2 * ψ)
      refine ((hasDerivAt_id t).sub (hin.sin.const_mul (4 * Real.pi)⁻¹)).congr_deriv ?_
      dsimp [g]
      have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      have hcos : Real.cos (4 * Real.pi * t + 2 * ψ) =
          1 - 2 * Real.sin (2 * Real.pi * t + ψ) ^ 2 := by
        rw [show 4 * Real.pi * t + 2 * ψ = 2 * (2 * Real.pi * t + ψ) by ring, Real.cos_two_mul',
          Real.cos_sq']
        ring
      rw [mul_comm (Real.cos _), ← mul_assoc, inv_mul_cancel₀ hpi, one_mul, hcos]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable 0 1)]
    dsimp [G]
    have hper : Real.sin (4 * Real.pi * 1 + 2 * ψ) = Real.sin (2 * ψ) := by
      rw [show 4 * Real.pi * 1 + 2 * ψ = 2 * ψ + 2 * (2 * Real.pi) by ring]
      simpa [mul_assoc] using Real.sin_add_nat_mul_two_pi (2 * ψ) 2
    rw [hper, show 4 * Real.pi * 0 + 2 * ψ = 2 * ψ by ring]; ring
  have hdot_eq : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (normPrefixRes c i)) =
      sinTestVec c ψ ⬝ᵥ sinTestVec c ψ := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [dotProduct, sinTestVec_def, g, normPrefixRes_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    rw [← sq, mul_pow, hsq, mul_div_assoc]; ring
  have hint_g' : ∫ t in (0 : ℝ)..1, |g' t| ≤ 4 * Real.pi := by
    refine (intervalIntegral.integral_mono_on zero_le_one (hg'_cont.abs.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := 4 * Real.pi)) fun t _ ↦ ?_).trans_eq (by simp)
    dsimp [g']; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  rw [hdot_eq, hint_g] at hquad
  have hΔ_nn : 0 ≤ relDiscrepancy c + (n : ℝ)⁻¹ :=
    add_nonneg (relDiscrepancy_nonneg fun k ↦ (hc k).le) (by positivity)
  exact hquad.trans (by nlinarith)

/-- Uniform quadrature mean bound for `sinTestVec`:
`|n⁻¹ * ∑ i, sinTestVec c ψ i| ≤ √(2 / n) * (2 * π * (relDiscrepancy c + n⁻¹))`. -/
theorem abs_avg_sinTestVec_le {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (ψ : ℝ) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, sinTestVec c ψ i| ≤
      Real.sqrt (2 / (n : ℝ)) * (2 * Real.pi * (relDiscrepancy c + (n : ℝ)⁻¹)) := by
  have hn0 : 0 < n := NeZero.pos n
  let g : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t + ψ)
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t + ψ)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg'_cont : Continuous g' := by dsimp [g']; fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u + ψ) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).add_const ψ
    simpa [g, g', mul_comm] using hin.sin
  have hquad := quadrature_discrepancy_contDiff hn0 (monotoneOn_normPrefixRes hc)
    (normPrefixRes_zero c) (normPrefixRes_n hn0 hc)
    (fun _ hi ↦ abs_normPrefixRes_sub_le_relDiscrepancy hc hi)
    hg_cont.continuousOn hg'_cont.continuousOn fun t _ ↦ hderiv t
  have hint_g : ∫ t in (0 : ℝ)..1, g t = 0 := by
    let G : ℝ → ℝ := fun t ↦ -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * t + ψ)
    have hG : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g t) t := fun t _ ↦ by
      have hin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u + ψ) (2 * Real.pi) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).add_const ψ
      refine (hin.cos.const_mul (-(2 * Real.pi)⁻¹)).congr_deriv ?_
      dsimp [g]; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable 0 1)]
    dsimp [G]
    rw [show 2 * Real.pi * 1 + ψ = ψ + 2 * Real.pi by ring, Real.cos_add_two_pi,
      show 2 * Real.pi * 0 + ψ = ψ by ring]; ring
  have hint_g' : ∫ t in (0 : ℝ)..1, |g' t| ≤ 2 * Real.pi := by
    refine (intervalIntegral.integral_mono_on zero_le_one (hg'_cont.abs.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := 2 * Real.pi)) fun t _ ↦ ?_).trans_eq (by simp)
    dsimp [g']; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  rw [hint_g, sub_zero] at hquad
  have hΔ_nn : 0 ≤ relDiscrepancy c + (n : ℝ)⁻¹ :=
    add_nonneg (relDiscrepancy_nonneg fun k ↦ (hc k).le) (by positivity)
  have hquad2 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (normPrefixRes c i)| ≤
      2 * Real.pi * (relDiscrepancy c + (n : ℝ)⁻¹) := hquad.trans (by nlinarith)
  have havg_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, sinTestVec c ψ i =
      Real.sqrt (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (normPrefixRes c i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [sinTestVec_def, g, normPrefixRes_def, mul_div_assoc, ← Finset.mul_sum]; ring
  rw [havg_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hquad2 (Real.sqrt_nonneg _)

/-- Uniform squared-norm deviation bound for `centeredSinTestVec`:
`|centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1| ≤ (4 * π + 16 * π ^ 2) * discParam c`. -/
theorem abs_dotProduct_centeredSinTestVec_sub_one_le {n : ℕ} [NeZero n] {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (ψ : ℝ) :
    |centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1| ≤
      (4 * Real.pi + 16 * Real.pi ^ 2) * discParam c := by
  have hn0 : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let x := sinTestVec c ψ
  have hproj_norm : centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ =
      x ⬝ᵥ x - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 := by
    have h1 : centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ =
        x ⬝ᵥ (Matrix.centeringProj (Fin n) *ᵥ x) := by
      rw [centeredSinTestVec_def]
      calc
        (Matrix.centeringProj (Fin n) *ᵥ x) ⬝ᵥ (Matrix.centeringProj (Fin n) *ᵥ x)
            = (x ᵥ* (Matrix.centeringProj (Fin n))ᵀ) ⬝ᵥ (Matrix.centeringProj (Fin n) *ᵥ x) := by
              rw [Matrix.vecMul_transpose]
        _ = x ⬝ᵥ ((Matrix.centeringProj (Fin n))ᵀ *ᵥ (Matrix.centeringProj (Fin n) *ᵥ x)) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = x ⬝ᵥ ((Matrix.centeringProj (Fin n) * Matrix.centeringProj (Fin n)) *ᵥ x) := by
              rw [(Matrix.isSymm_centeringProj (Fin n)).eq, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ (Matrix.centeringProj (Fin n) *ᵥ x) := by
              rw [Matrix.centeringProj_mul_centeringProj]
    rw [h1]
    simp only [dotProduct, Matrix.centeringProj_mulVec_apply, Fintype.card_fin, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [hn_pos.ne']
  have hm := abs_avg_sinTestVec_le hc ψ
  have hm_sq : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 ≤
      8 * Real.pi ^ 2 * (relDiscrepancy c + (n : ℝ)⁻¹) ^ 2 := by
    have hsq : ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 ≤
        (Real.sqrt (2 / (n : ℝ)) * (2 * Real.pi * (relDiscrepancy c + (n : ℝ)⁻¹))) ^ 2 := by
      rw [← sq_abs ((n : ℝ)⁻¹ * ∑ i : Fin n, x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    have hsqrt : Real.sqrt (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    refine (mul_le_mul_of_nonneg_left hsq hn_pos.le).trans_eq ?_
    rw [mul_pow, hsqrt]; field_simp [hn_pos.ne']; ring
  have hΔ2 : relDiscrepancy c + (n : ℝ)⁻¹ ≤ 2 := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn0
    linarith [relDiscrepancy_le_one hc, inv_le_one_of_one_le₀ h1n]
  have hΔ_nn : 0 ≤ relDiscrepancy c + (n : ℝ)⁻¹ :=
    add_nonneg (relDiscrepancy_nonneg fun k ↦ (hc k).le) (by positivity)
  have ht_sq : (relDiscrepancy c + (n : ℝ)⁻¹) ^ 2 ≤ 2 * (relDiscrepancy c + (n : ℝ)⁻¹) := by
    nlinarith
  have hm_lin : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 ≤
      16 * Real.pi ^ 2 * (relDiscrepancy c + (n : ℝ)⁻¹) :=
    hm_sq.trans ((mul_le_mul_of_nonneg_left ht_sq (by positivity)).trans_eq (by ring))
  have hx1 := abs_dotProduct_sinTestVec_sub_one_le hc ψ
  have hnn_term : 0 ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 :=
    mul_nonneg hn_pos.le (sq_nonneg _)
  have htri : |centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1| ≤
      |x ⬝ᵥ x - 1| + (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 := by
    rw [hproj_norm, show x ⬝ᵥ x - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 - 1 =
      (x ⬝ᵥ x - 1) - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) ^ 2 by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hnn_term])
  calc
    |centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1|
        ≤ (4 * Real.pi + 16 * Real.pi ^ 2) * (relDiscrepancy c + (n : ℝ)⁻¹) := by linarith
    _ ≤ (4 * Real.pi + 16 * Real.pi ^ 2) * discParam c :=
          mul_le_mul_of_nonneg_left (relDiscrepancy_add_inv_le_discParam hc) (by positivity)

/-- **Uniform Dirichlet-energy upper bound for `centeredSinTestVec`**:
for every phase `ψ : ℝ`,
`centeredSinTestVec c ψ ⬝ᵥ L *ᵥ centeredSinTestVec c ψ ≤ meanRes c * (2 * π / totalRes c) ^ 2`. -/
theorem dotProduct_centeredSinTestVec_laplacianMatrix_le {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (ψ : ℝ) :
    centeredSinTestVec c ψ ⬝ᵥ
        (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec (centeredSinTestVec c ψ) ≤
      meanRes c * (2 * Real.pi / totalRes c) ^ 2 := by
  have hn0 : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hS : 0 < totalRes c := totalRes_pos hn0 hc
  let h : ℝ → ℝ := fun t ↦
    Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * t / totalRes c + ψ)
  let h' : ℝ → ℝ := fun t ↦
    Real.sqrt (2 / (n : ℝ)) * (2 * Real.pi / totalRes c) *
      Real.cos (2 * Real.pi * t / totalRes c + ψ)
  have hh'_cont : Continuous h' := by dsimp [h']; fun_prop
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u / totalRes c + ψ)
        (2 * Real.pi / totalRes c) t := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const (totalRes c)).add_const ψ
    simpa [h, h', mul_assoc, mul_comm (Real.cos _)] using
      hin.sin.const_mul (Real.sqrt (2 / (n : ℝ)))
  have hquad_eq : centeredSinTestVec c ψ ⬝ᵥ
      (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec (centeredSinTestVec c ψ) =
        ∑ i : Fin n, c i * (h (prefixRes c (i.val + 1)) - h (prefixRes c i.val)) ^ 2 := by
    rw [weightedCycleNetwork_dotProduct_laplacianMatrix hn c hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : centeredSinTestVec c ψ i - centeredSinTestVec c ψ (i + 1) =
        sinTestVec c ψ i - sinTestVec c ψ (i + 1) := by
      simp only [centeredSinTestVec_def, Matrix.centeringProj_mulVec_apply]; ring
    have hsi : sinTestVec c ψ i = h (prefixRes c i.val) := rfl
    have hmod_succ : (i + 1).val = (i.val + 1) % n := by simp [Fin.add_def]
    have hsi1 : sinTestVec c ψ (i + 1) = h (prefixRes c (i.val + 1)) := by
      by_cases hlt : i.val + 1 < n
      · have hval : (i + 1).val = i.val + 1 := hmod_succ.trans (Nat.mod_eq_of_lt hlt)
        simp only [sinTestVec_def, hval, h]
      · have heq_n : i.val + 1 = n := by omega
        have hval0 : (i + 1).val = 0 := by rw [hmod_succ, heq_n, Nat.mod_self]
        rw [heq_n, prefixRes_n_eq_totalRes]
        simp only [sinTestVec_def, hval0, prefixRes_zero, mul_zero, zero_div, zero_add, h]
        rw [show 2 * Real.pi * totalRes c / totalRes c + ψ = ψ + 2 * Real.pi by
          rw [mul_div_cancel_right₀ _ hS.ne']; ring, Real.sin_add_two_pi]
    rw [hdiff, hsi, hsi1]; ring
  have hcell_cs : ∀ i : Fin n,
      c i * (h (prefixRes c (i.val + 1)) - h (prefixRes c i.val)) ^ 2 ≤
        ∫ t in (prefixRes c i.val)..(prefixRes c (i.val + 1)), (h' t) ^ 2 := fun i ↦ by
    let a := prefixRes c i.val
    let b := prefixRes c (i.val + 1)
    have hr : b - a = edgeRes c i := by dsimp [a, b]; rw [prefixRes_succ_fin]; ring
    have hab : a ≤ b := by linarith [edgeRes_pos hc i]
    have hftc : h b - h a = ∫ t in a..b, h' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hh_deriv t)
        (hh'_cont.intervalIntegrable a b)).symm
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt (u := fun _ ↦ (1 : ℝ)) hab
      (by simp) intervalIntegrable_const
      ((Continuous.pow hh'_cont 2).intervalIntegrable a b)
      (hh'_cont.intervalIntegrable a b)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, hr] at hcs
    have habs_le : |h b - h a| ≤
        Real.sqrt (edgeRes c i) * Real.sqrt (∫ t in a..b, (h' t) ^ 2) := by
      rw [hftc]
      have hnorm : |∫ t in a..b, h' t| ≤ ∫ t in a..b, |h' t| := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm h'
      exact hnorm.trans hcs
    have hsq_le : (h b - h a) ^ 2 ≤ edgeRes c i * ∫ t in a..b, (h' t) ^ 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (edgeRes_pos hc i).le,
        Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)] at hp
    have hmul := mul_le_mul_of_nonneg_left hsq_le (hc i).le
    rwa [← mul_assoc, edgeRes_def, mul_inv_cancel₀ (hc i).ne', one_mul] at hmul
  have hsum_le : centeredSinTestVec c ψ ⬝ᵥ
      (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec (centeredSinTestVec c ψ) ≤
        ∫ t in (0 : ℝ)..(totalRes c), (h' t) ^ 2 := by
    rw [hquad_eq, sum_integral_cells (g := fun t ↦ (h' t) ^ 2) hc
      ((Continuous.pow hh'_cont 2).intervalIntegrable 0 (totalRes c))]
    exact Finset.sum_le_sum fun i _ ↦ hcell_cs i
  have hint_h' : ∫ t in (0 : ℝ)..(totalRes c), (h' t) ^ 2 =
      meanRes c * (2 * Real.pi / totalRes c) ^ 2 := by
    let α : ℝ := (2 / (n : ℝ)) * (2 * Real.pi / totalRes c) ^ 2
    have hfun : (fun t : ℝ ↦ (h' t) ^ 2) =
        fun t ↦ α * Real.cos (2 * Real.pi * t / totalRes c + ψ) ^ 2 := by
      ext t; dsimp [h', α]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    let F : ℝ → ℝ := fun t ↦ α * (t / 2 +
      totalRes c / (8 * Real.pi) * Real.sin (4 * Real.pi * t / totalRes c + 2 * ψ))
    have hF : ∀ t ∈ uIcc (0 : ℝ) (totalRes c),
        HasDerivAt F (α * Real.cos (2 * Real.pi * t / totalRes c + ψ) ^ 2) t := fun t _ ↦ by
      have hin : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * u / totalRes c + 2 * ψ)
          (4 * Real.pi / totalRes c) t := by
        simpa [mul_div_assoc] using
          (((hasDerivAt_id t).const_mul (4 * Real.pi)).div_const (totalRes c)).add_const (2 * ψ)
      refine ((((hasDerivAt_id t).div_const 2).add
        (hin.sin.const_mul (totalRes c / (8 * Real.pi)))).const_mul α).congr_deriv ?_
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      have hcancel : totalRes c / (8 * Real.pi) *
          (Real.cos (4 * Real.pi * t / totalRes c + 2 * ψ) * (4 * Real.pi / totalRes c)) =
          Real.cos (4 * Real.pi * t / totalRes c + 2 * ψ) / 2 := by
        field_simp [hS.ne', hpi]; ring
      have hcos : Real.cos (4 * Real.pi * t / totalRes c + 2 * ψ) =
          2 * Real.cos (2 * Real.pi * t / totalRes c + ψ) ^ 2 - 1 := by
        rw [show 4 * Real.pi * t / totalRes c + 2 * ψ =
          2 * (2 * Real.pi * t / totalRes c + ψ) by ring, Real.cos_two_mul]
      rw [hcancel, hcos]; ring
    have hcont_rhs : Continuous fun t : ℝ ↦
        α * Real.cos (2 * Real.pi * t / totalRes c + ψ) ^ 2 := by fun_prop
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hcont_rhs.intervalIntegrable 0 (totalRes c))]
    dsimp [F, α]
    have hper : Real.sin (4 * Real.pi * totalRes c / totalRes c + 2 * ψ) = Real.sin (2 * ψ) := by
      rw [show 4 * Real.pi * totalRes c / totalRes c + 2 * ψ = 2 * ψ + 2 * (2 * Real.pi) by
        rw [mul_div_cancel_right₀ _ hS.ne']; ring]
      simpa [mul_assoc] using Real.sin_add_nat_mul_two_pi (2 * ψ) 2
    rw [hper, show 4 * Real.pi * 0 / totalRes c + 2 * ψ = 2 * ψ by ring, meanRes_def]
    field_simp [hn_pos.ne']; ring
  exact hsum_le.trans_eq hint_h'

/-- Universal discrepancy threshold `1 / (2 * (4 * π + 16 * π ^ 2))` below which
`centeredSinTestVec c ψ` has squared Euclidean norm at least `1 / 2` for every phase `ψ`. -/
noncomputable def sinTestThreshold : ℝ := 1 / (2 * (4 * Real.pi + 16 * Real.pi ^ 2))

/-- Definitional unfolding of `sinTestThreshold`. -/
theorem sinTestThreshold_def :
    sinTestThreshold = 1 / (2 * (4 * Real.pi + 16 * Real.pi ^ 2)) := rfl

/-- `sinTestThreshold` is strictly positive. -/
theorem sinTestThreshold_pos : 0 < sinTestThreshold := by
  rw [sinTestThreshold_def]; positivity

/-- Universal error constant `2 * (4 * π + 16 * π ^ 2)` governing the squared-norm and
Rayleigh-quotient perturbation of `centeredSinTestVec`. -/
noncomputable def sinTestConst : ℝ := 2 * (4 * Real.pi + 16 * Real.pi ^ 2)

/-- Definitional unfolding of `sinTestConst`. -/
theorem sinTestConst_def : sinTestConst = 2 * (4 * Real.pi + 16 * Real.pi ^ 2) := rfl

/-- `sinTestConst` is strictly positive. -/
theorem sinTestConst_pos : 0 < sinTestConst := by
  rw [sinTestConst_def]; positivity

/-- **Uniform norm and Rayleigh-quotient bounds for `centeredSinTestVec`**:
whenever `discParam c ≤ sinTestThreshold`, uniformly in `ψ : ℝ`, `1 / 2 ≤ ‖x̃^(ψ)‖₂²`,
`|‖x̃^(ψ)‖₂² - 1| ≤ sinTestConst * discParam c`, and
`rayleighQuotient L (x̃^(ψ)) ≤ r̄ * (2π / S) ^ 2 * (1 + sinTestConst * discParam c)`. -/
theorem centeredSinTestVec_rayleigh_bounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hδ : discParam c ≤ sinTestThreshold) (ψ : ℝ) :
    1 / 2 ≤ centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ ∧
      |centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1| ≤ sinTestConst * discParam c ∧
      Matrix.rayleighQuotient (weightedCycleNetwork hn c hc).laplacianMatrix
          (centeredSinTestVec c ψ) ≤
        meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + sinTestConst * discParam c) := by
  let A : ℝ := 4 * Real.pi + 16 * Real.pi ^ 2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hδ_nn : 0 ≤ discParam c := discParam_nonneg fun i ↦ (hc i).le
  have hnorm_dev : |centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1| ≤ A * discParam c :=
    abs_dotProduct_centeredSinTestVec_sub_one_le hc ψ
  have ht_le : A * discParam c ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hδ hA_pos.le
    rw [sinTestThreshold_def] at hmul
    have hA_ne : A ≠ 0 := hA_pos.ne'
    dsimp only [A] at hmul hA_ne
    exact hmul.trans_eq (by field_simp [hA_ne])
  set u := centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ
  have hu_ge : 1 - A * discParam c ≤ u := by linarith [(abs_le.mp hnorm_dev).1]
  have hu_half : 1 / 2 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  refine ⟨hu_half, ?_, ?_⟩
  · rw [sinTestConst_def]; exact hnorm_dev.trans (by nlinarith)
  · rw [Matrix.rayleighQuotient_def, div_le_iff₀ hu_pos]
    have hnum := dotProduct_centeredSinTestVec_laplacianMatrix_le hn hc ψ
    have hμ_nn : 0 ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 :=
      mul_nonneg (meanRes_pos (NeZero.pos n) hc).le (sq_nonneg _)
    have hprod_ge_one : 1 ≤ (1 + sinTestConst * discParam c) * u := by
      rw [sinTestConst_def]
      have ht_nn : 0 ≤ A * discParam c := mul_nonneg hA_pos.le hδ_nn
      have hquad : 1 ≤ (1 + 2 * A * discParam c) * (1 - A * discParam c) := by nlinarith
      exact hquad.trans (mul_le_mul_of_nonneg_left hu_ge (by linarith))
    calc
      centeredSinTestVec c ψ ⬝ᵥ
          (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec (centeredSinTestVec c ψ)
          ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * 1 := by linarith
      _ ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 *
            ((1 + sinTestConst * discParam c) * u) :=
            mul_le_mul_of_nonneg_left hprod_ge_one hμ_nn
      _ = meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + sinTestConst * discParam c) * u := by
            ring

/-- Existential packaging of the uniform threshold `δ_test > 0` and constant `C_test > 0`
(depending only on `κ`) for the squared norm and Rayleigh quotient of `centeredSinTestVec`. -/
theorem exists_centeredSinTestVec_rayleigh_bounds (κ : ℝ) :
    ∃ δ_test > 0, ∃ C_test > 0,
      ∀ {n : ℕ} [NeZero n] (hn : 3 ≤ n) {c : Fin n → ℝ} (hc : IsBoundedConductance κ c),
        discParam c ≤ δ_test → ∀ ψ : ℝ,
          1 / 2 ≤ centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ ∧
            |centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ - 1| ≤ C_test * discParam c ∧
            Matrix.rayleighQuotient (weightedCycleNetwork hn c hc.pos).laplacianMatrix
                (centeredSinTestVec c ψ) ≤
              meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + C_test * discParam c) := by
  refine ⟨sinTestThreshold, sinTestThreshold_pos, sinTestConst, sinTestConst_pos, ?_⟩
  intro n _ hn c hc hδ ψ
  exact centeredSinTestVec_rayleigh_bounds hn hc.pos hδ ψ

end SinusoidalTestVectors

end Papers.arxiv_2605_24479

end
