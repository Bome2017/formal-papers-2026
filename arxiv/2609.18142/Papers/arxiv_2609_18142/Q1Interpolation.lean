/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Piecewise Constant and Multilinear $Q_1$ Interpolation on $\mathbb{Z}^N$

This module formalizes the lattice floor/fractional decomposition, the piecewise constant
extension $Pu$, and the multilinear $Q_1$ interpolant $Iu$ on $\mathbb{R}^N$
(`EuclideanSpace ℝ (Fin N)`) associated with lattice functions $u : \mathbb{Z}^N \to \mathbb{R}$,
together with their algebraic linearity, cell-polynomial representation, closed-cube boundary
agreement, global continuity, local Lipschitz regularity, and compact support for finitely
supported lattice functions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_18142.latticeFloor`, `Papers.arxiv_2609_18142.latticeFract`,
  `Papers.arxiv_2609_18142.piecewiseConstExt`, `Papers.arxiv_2609_18142.q1Weight`,
  `Papers.arxiv_2609_18142.q1Interpolant`, `Papers.arxiv_2609_18142.q1CellPoly`.
- `Papers.arxiv_2609_18142.q1Interpolant_zero`, `Papers.arxiv_2609_18142.q1Interpolant_add`,
  `Papers.arxiv_2609_18142.q1Interpolant_sub`, `Papers.arxiv_2609_18142.q1Interpolant_smul`.
- `Papers.arxiv_2609_18142.q1Interpolant_zLatticeVec_add_of_mem_unitCube`,
  `Papers.arxiv_2609_18142.q1Interpolant_zLatticeVec`,
  `Papers.arxiv_2609_18142.q1Interpolant_eq_q1CellPoly`.
- `Papers.arxiv_2609_18142.continuous_q1Interpolant`,
  `Papers.arxiv_2609_18142.locallyLipschitz_q1Interpolant`,
  `Papers.arxiv_2609_18142.locallyLipschitzOn_top_q1Interpolant`,
  `Papers.arxiv_2609_18142.hasCompactSupport_q1Interpolant_of_finsupp`.

## Source correspondence

Formalizes the definitions and basic regularity of $Pu$ and $Iu$ in Section 4.2 of
`Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18142

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### Lattice decomposition, `Pu`, `Q₁` weights, and `Iu` -/

section Definitions

/-- Coordinatewise floor map `ξ ↦ (⌊ξ_1⌋, …, ⌊ξ_N⌋)` from `ℝ^N` to `ℤ^N`. -/
noncomputable def latticeFloor {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) : Fin N → ℤ :=
  fun i ↦ ⌊ξ i⌋

/-- Definitional unfolding of `latticeFloor`. -/
lemma latticeFloor_def {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    latticeFloor ξ = fun i ↦ ⌊ξ i⌋ := by
  rfl

/-- Coordinatewise evaluation of `latticeFloor`. -/
@[simp, grind =]
lemma latticeFloor_apply {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    latticeFloor ξ i = ⌊ξ i⌋ := by
  rfl

/-- Coordinatewise fractional part map `ξ ↦ (fract (ξ_1), …, fract (ξ_N))`. -/
noncomputable def latticeFract {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun i ↦ Int.fract (ξ i)

/-- Definitional unfolding of `latticeFract`. -/
lemma latticeFract_def {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    latticeFract ξ = fun i ↦ Int.fract (ξ i) := by
  rfl

/-- Coordinatewise evaluation of `latticeFract`. -/
@[simp, grind =]
lemma latticeFract_apply {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    latticeFract ξ i = Int.fract (ξ i) := by
  rfl

/-- Every coordinate of `latticeFract ξ` lies in `[0, 1)`. -/
lemma latticeFract_mem_Ico {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    latticeFract ξ i ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Every coordinate of `latticeFract ξ` lies in `[0, 1]`. -/
lemma latticeFract_mem_Icc {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    latticeFract ξ i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ico_subset_Icc_self (latticeFract_mem_Ico ξ i)

/-- On a translated half-open unit cube `x + [0, 1)^N`, `latticeFloor` recovers `x`. -/
lemma latticeFloor_zLatticeVec_add {N : ℕ} (x : Fin N → ℤ)
    {θ : EuclideanSpace ℝ (Fin N)} (hθ : θ ∈ unitCubeIco N) :
    latticeFloor (zLatticeVec x + θ) = x := by
  ext i
  rw [latticeFloor_apply, PiLp.add_apply, zLatticeVec_apply, Int.floor_intCast_add,
    Int.floor_eq_zero_iff.mpr (hθ i), add_zero]

/-- On a translated half-open unit cube `x + [0, 1)^N`, `latticeFract` recovers `θ`. -/
lemma latticeFract_zLatticeVec_add {N : ℕ} (x : Fin N → ℤ)
    {θ : EuclideanSpace ℝ (Fin N)} (hθ : θ ∈ unitCubeIco N) (i : Fin N) :
    latticeFract (zLatticeVec x + θ) i = θ i := by
  rw [latticeFract_apply, PiLp.add_apply, zLatticeVec_apply, Int.fract_intCast_add,
    Int.fract_eq_self.mpr (hθ i)]

/-- `latticeFloor` is measurable on `ℝ^N`. -/
lemma measurable_latticeFloor {N : ℕ} : Measurable (@latticeFloor N) :=
  Measurable.of_eval fun i ↦
    Int.measurable_floor.comp (EuclideanSpace.proj i).continuous.measurable

/-- `latticeFract` is measurable on `ℝ^N`. -/
lemma measurable_latticeFract {N : ℕ} : Measurable (@latticeFract N) :=
  Measurable.of_eval fun i ↦
    measurable_fract.comp (EuclideanSpace.proj i).continuous.measurable

/-- Piecewise constant extension `Pu(x + θ) = u(x)` on `x + [0, 1)^N`. -/
noncomputable def piecewiseConstExt {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  u (latticeFloor ξ)

/-- Definitional unfolding of `piecewiseConstExt`. -/
lemma piecewiseConstExt_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    piecewiseConstExt u = fun ξ ↦ u (latticeFloor ξ) := by
  rfl

/-- Pointwise evaluation of `piecewiseConstExt`. -/
@[simp, grind =]
lemma piecewiseConstExt_apply {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    piecewiseConstExt u ξ = u (latticeFloor ξ) := by
  rfl

/-- On each half-open cell `x + [0, 1)^N`, `piecewiseConstExt u` equals `u x`. -/
theorem piecewiseConstExt_zLatticeVec_add {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) {θ : EuclideanSpace ℝ (Fin N)} (hθ : θ ∈ unitCubeIco N) :
    piecewiseConstExt u (zLatticeVec x + θ) = u x := by
  rw [piecewiseConstExt_apply, latticeFloor_zLatticeVec_add x hθ]

/-- `piecewiseConstExt u` is measurable for every lattice function `u`. -/
theorem measurable_piecewiseConstExt {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    Measurable (piecewiseConstExt u) :=
  (measurable_of_countable u).comp measurable_latticeFloor

/-- Multilinear `Q₁` basis weight `λ_ν(θ) = ∏_j θ_j^{ν_j} (1 - θ_j)^{1 - ν_j}` for
`ν ∈ {0, 1}^N`. -/
def q1Weight {N : ℕ} (ν : Fin N → Fin 2) (θ : Fin N → ℝ) : ℝ :=
  ∏ j : Fin N, if (ν j : ℕ) = 0 then 1 - θ j else θ j

/-- Definitional unfolding of `q1Weight`. -/
lemma q1Weight_def {N : ℕ} (ν : Fin N → Fin 2) :
    q1Weight ν = fun θ ↦ ∏ j : Fin N, if (ν j : ℕ) = 0 then 1 - θ j else θ j := by
  rfl

/-- Pointwise evaluation of `q1Weight`. -/
@[simp, grind =]
lemma q1Weight_apply {N : ℕ} (ν : Fin N → Fin 2) (θ : Fin N → ℝ) :
    q1Weight ν θ = ∏ j : Fin N, if (ν j : ℕ) = 0 then 1 - θ j else θ j := by
  rfl

/-- `q1Weight ν θ` is nonnegative whenever every coordinate of `θ` lies in `[0, 1]`. -/
theorem q1Weight_nonneg {N : ℕ} (ν : Fin N → Fin 2) {θ : Fin N → ℝ}
    (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ q1Weight ν θ := by
  rw [q1Weight_apply]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · linarith [(hθ j).2]
  · exact (hθ j).1

/-- The `Q₁` weights form a partition of unity `∑_ν λ_ν(θ) = 1` for every `θ : Fin N → ℝ`. -/
theorem sum_q1Weight {N : ℕ} (θ : Fin N → ℝ) :
    ∑ ν : Fin N → Fin 2, q1Weight ν θ = 1 := by
  have h := (Fintype.prod_sum (fun (j : Fin N) (b : Fin 2) ↦
    if (b : ℕ) = 0 then 1 - θ j else θ j)).symm
  simpa [q1Weight_apply, Fin.sum_univ_two] using h

/-- Fubini product integral over the closed unit cube `unitCube N`. -/
lemma setIntegral_unitCube_prod {N : ℕ} (f : Fin N → ℝ → ℝ) :
    ∫ θ in unitCube N, ∏ j : Fin N, f j (θ j) =
      ∏ j : Fin N, ∫ t in Set.Icc (0 : ℝ) 1, f j t := by
  let e := (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm
  have hpre : unitCube N = e ⁻¹' (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) := by
    ext θ
    simp only [unitCube_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)
  have htr : ∫ θ in e ⁻¹' (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1),
      ∏ j : Fin N, f j (e θ j) =
      ∫ y in Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1, ∏ j : Fin N, f j (y j) :=
    hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y : Fin N → ℝ ↦ ∏ j, f j (y j)) _
  have h1 : ∫ θ in unitCube N, ∏ j : Fin N, f j (θ j) =
      ∫ y in Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1, ∏ j : Fin N, f j (y j) := by
    simpa [hpre, e] using htr
  rw [h1]
  change ∫ y, (∏ j : Fin N, f j (y j)) ∂((Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).restrict
    (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1)) = _
  rw [Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

/-- Integral of `t` on `[0, 1]` equals `1 / 2`. -/
lemma setIntegral_Icc_zero_one_id :
    ∫ t in Set.Icc (0 : ℝ) 1, t = (1 / 2 : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

/-- Integral of `1 - t` on `[0, 1]` equals `1 / 2`. -/
lemma setIntegral_Icc_zero_one_one_sub :
    ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) = (1 / 2 : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid, intervalIntegral.integral_const,
    integral_id]
  norm_num

/-- Each multilinear `Q₁` basis weight integrates to `(1 / 2) ^ N` over the closed unit cube. -/
theorem setIntegral_unitCube_q1Weight {N : ℕ} (ν : Fin N → Fin 2) :
    ∫ θ in unitCube N, q1Weight ν (fun j ↦ θ j) = (1 / 2 : ℝ) ^ N := by
  simp_rw [q1Weight_apply]
  rw [setIntegral_unitCube_prod (fun j t ↦ if (ν j : ℕ) = 0 then 1 - t else t)]
  have hfac : ∀ j : Fin N,
      ∫ t in Set.Icc (0 : ℝ) 1, (if (ν j : ℕ) = 0 then 1 - t else t) = (1 / 2 : ℝ) := by
    intro j
    split_ifs
    · exact setIntegral_Icc_zero_one_one_sub
    · exact setIntegral_Icc_zero_one_id
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Each multilinear `Q₁` basis weight integrates to `(1 / 2) ^ N` over the half-open cube. -/
theorem setIntegral_unitCubeIco_q1Weight {N : ℕ} (ν : Fin N → Fin 2) :
    ∫ θ in unitCubeIco N, q1Weight ν (fun j ↦ θ j) = (1 / 2 : ℝ) ^ N := by
  rw [MeasureTheory.volume_restrict_unitCubeIco_eq N]
  exact setIntegral_unitCube_q1Weight ν

/-- The multilinear `Q₁` interpolant `Iu` of a lattice function `u : ℤ^N → ℝ`. -/
noncomputable def q1Interpolant {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ ν : Fin N → Fin 2,
    q1Weight ν (latticeFract ξ) * u (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ))

/-- Definitional unfolding of `q1Interpolant`. -/
lemma q1Interpolant_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    q1Interpolant u = fun ξ ↦
      ∑ ν : Fin N → Fin 2,
        q1Weight ν (latticeFract ξ) * u (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ)) := by
  rfl

/-- Pointwise evaluation of `q1Interpolant`. -/
@[simp, grind =]
lemma q1Interpolant_apply {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    q1Interpolant u ξ =
      ∑ ν : Fin N → Fin 2,
        q1Weight ν (latticeFract ξ) * u (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ)) := by
  rfl

/-- `q1Interpolant` vanishes on the zero lattice function. -/
theorem q1Interpolant_zero {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    q1Interpolant (0 : (Fin N → ℤ) → ℝ) ξ = 0 := by
  simp [q1Interpolant_apply]

/-- Additivity of `q1Interpolant` in the lattice function. -/
theorem q1Interpolant_add {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    q1Interpolant (u + v) ξ = q1Interpolant u ξ + q1Interpolant v ξ := by
  simp only [q1Interpolant_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `q1Interpolant` in the lattice function. -/
theorem q1Interpolant_sub {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    q1Interpolant (u - v) ξ = q1Interpolant u ξ - q1Interpolant v ξ := by
  simp only [q1Interpolant_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `q1Interpolant` in the lattice function. -/
theorem q1Interpolant_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    q1Interpolant (c • u) ξ = c * q1Interpolant u ξ := by
  simp only [q1Interpolant_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Closed-cube agreement of `q1Interpolant`: on every closed cell `x + [0, 1]^N` (including common
faces shared by neighboring cubes), `Iu(x + θ) = ∑_ν λ_ν(θ) u(x + ν)`. -/
theorem q1Interpolant_zLatticeVec_add_of_mem_unitCube {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) {θ : EuclideanSpace ℝ (Fin N)} (hθ : θ ∈ unitCube N) :
    q1Interpolant u (zLatticeVec x + θ) =
      ∑ ν : Fin N → Fin 2, q1Weight ν (fun j ↦ θ j) * u (x + fun j ↦ ((ν j : ℕ) : ℤ)) := by
  rw [q1Interpolant_apply]
  let σ : (Fin N → Fin 2) → (Fin N → Fin 2) :=
    fun ν j ↦ if θ j = 1 then (if (ν j : ℕ) = 0 then 1 else 0) else ν j
  have hσ_inv : Function.Involutive σ := by
    intro ν
    ext j
    dsimp [σ]
    split_ifs with h1 h2 h3 <;> first | rfl | omega
  refine Finset.sum_bij (fun ν _ ↦ σ ν) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ hσ_inv.injective h)
    (fun ν _ ↦ ⟨σ ν, Finset.mem_univ _, hσ_inv ν⟩) fun ν _ ↦ ?_
  have hfl_fr : ∀ j : Fin N,
      (θ j < 1 → latticeFloor (zLatticeVec x + θ) j = x j ∧
        latticeFract (zLatticeVec x + θ) j = θ j) ∧
      (θ j = 1 → latticeFloor (zLatticeVec x + θ) j = x j + 1 ∧
        latticeFract (zLatticeVec x + θ) j = 0) := by
    intro j
    constructor
    · intro hlt
      have hmem : θ j ∈ Set.Ico (0 : ℝ) 1 := ⟨(hθ j).1, hlt⟩
      exact ⟨by
        rw [latticeFloor_apply, PiLp.add_apply, zLatticeVec_apply, Int.floor_intCast_add,
          Int.floor_eq_zero_iff.mpr hmem, add_zero],
        by
        rw [latticeFract_apply, PiLp.add_apply, zLatticeVec_apply, Int.fract_intCast_add,
          Int.fract_eq_self.mpr hmem]⟩
    · intro heq
      have hcast : (x j : ℝ) + θ j = ((x j + 1 : ℤ) : ℝ) := by rw [heq]; push_cast; ring
      exact ⟨by
        rw [latticeFloor_apply, PiLp.add_apply, zLatticeVec_apply, hcast, Int.floor_intCast],
        by
        rw [latticeFract_apply, PiLp.add_apply, zLatticeVec_apply, hcast, Int.fract_intCast]⟩
  have hw : q1Weight ν (latticeFract (zLatticeVec x + θ)) =
      q1Weight (σ ν) (fun j ↦ θ j) := by
    simp_rw [q1Weight_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h1 : θ j = 1
    · have hfr := (hfl_fr j).2 h1 |>.2
      rw [hfr]
      dsimp [σ]
      by_cases h0 : (ν j : ℕ) = 0 <;> simp [h1, h0]
    · have hlt : θ j < 1 := lt_of_le_of_ne (hθ j).2 h1
      have hfr := (hfl_fr j).1 hlt |>.2
      rw [hfr]
      simp [σ, h1]
  by_cases hzero : ∃ j : Fin N, θ j = 1 ∧ (ν j : ℕ) ≠ 0
  · obtain ⟨j, hj1, hj0⟩ := hzero
    have hfr := (hfl_fr j).2 hj1 |>.2
    have hL : q1Weight ν (latticeFract (zLatticeVec x + θ)) = 0 := by
      rw [q1Weight_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), hfr]
    rw [← hw, hL, zero_mul, zero_mul]
  · push Not at hzero
    rw [hw]
    congr 2
    ext j
    simp only [Pi.add_apply]
    by_cases h1 : θ j = 1
    · have hj0 : (ν j : ℕ) = 0 := hzero j h1
      have hj0' : ν j = 0 := Fin.ext hj0
      have hfl := (hfl_fr j).2 h1 |>.1
      have hσ_val : σ ν j = 1 := by simp [σ, h1, hj0']
      rw [hfl, hj0, hσ_val]
      simp
    · have hlt : θ j < 1 := lt_of_le_of_ne (hθ j).2 h1
      have hfl := (hfl_fr j).1 hlt |>.1
      rw [hfl]
      simp [σ, h1]

/-- At every lattice point `zLatticeVec x`, `q1Interpolant u` recovers `u x`. -/
theorem q1Interpolant_zLatticeVec {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    q1Interpolant u (zLatticeVec x) = u x := by
  have h0 := q1Interpolant_zLatticeVec_add_of_mem_unitCube u x (zero_mem_unitCube N)
  rw [add_zero] at h0
  rw [h0]
  rw [Finset.sum_eq_single (0 : Fin N → Fin 2)]
  · have hx0 : x + (fun _ : Fin N ↦ (((0 : Fin 2) : ℕ) : ℤ)) = x := by ext j; simp
    have hw0 : q1Weight (0 : Fin N → Fin 2) (fun j ↦ (0 : EuclideanSpace ℝ (Fin N)) j) = 1 := by
      simp [q1Weight_apply]
    rw [hw0, one_mul]
    exact congrArg u hx0
  · intro ν _ hν
    have hne : ∃ j : Fin N, (ν j : ℕ) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hν (funext fun j ↦ Fin.ext (hall j))
    obtain ⟨j, hj⟩ := hne
    have hw : q1Weight ν (fun j ↦ (0 : EuclideanSpace ℝ (Fin N)) j) = 0 := by
      rw [q1Weight_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      rfl
    rw [hw, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Local multilinear polynomial representing `q1Interpolant u` on the cell `x + [0, 1]^N`. -/
def q1CellPoly {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ ν : Fin N → Fin 2,
    q1Weight ν (fun j ↦ ξ j - (x j : ℝ)) * u (x + fun j ↦ ((ν j : ℕ) : ℤ))

/-- Definitional unfolding of `q1CellPoly`. -/
lemma q1CellPoly_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    q1CellPoly u x = fun ξ ↦
      ∑ ν : Fin N → Fin 2,
        q1Weight ν (fun j ↦ ξ j - (x j : ℝ)) * u (x + fun j ↦ ((ν j : ℕ) : ℤ)) := by
  rfl

/-- Pointwise evaluation of `q1CellPoly`. -/
@[simp, grind =]
lemma q1CellPoly_apply {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    q1CellPoly u x ξ =
      ∑ ν : Fin N → Fin 2,
        q1Weight ν (fun j ↦ ξ j - (x j : ℝ)) * u (x + fun j ↦ ((ν j : ℕ) : ℤ)) := by
  rfl

/-- On each closed cell `x + [0, 1]^N`, `q1Interpolant u` coincides with `q1CellPoly u x`. -/
theorem q1Interpolant_eq_q1CellPoly {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ zLatticeVec x +ᵥ unitCube N) :
    q1Interpolant u ξ = q1CellPoly u x ξ := by
  rcases hξ with ⟨θ, hθ, rfl⟩
  change q1Interpolant u (zLatticeVec x + θ) = q1CellPoly u x (zLatticeVec x + θ)
  rw [q1Interpolant_zLatticeVec_add_of_mem_unitCube u x hθ]
  simp [q1CellPoly_apply]

private lemma continuous_q1CellPoly {N : ℕ} (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    Continuous (q1CellPoly u x) := by
  rw [q1CellPoly_def]
  refine continuous_finsetSum Finset.univ fun ν _ ↦ Continuous.mul ?_ continuous_const
  simp_rw [q1Weight_apply]
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ξ j - (x j : ℝ)) :=
    (EuclideanSpace.proj j).continuous.sub continuous_const
  split_ifs
  · exact continuous_const.sub hc
  · exact hc

private lemma abs_prod_sub_prod_le_sum_abs_sub {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hai : |a i| ≤ 1 := ha i (Finset.mem_insert_self i s)
    have hbi : |b i| ≤ 1 := hb i (Finset.mem_insert_self i s)
    have hPa : |∏ j ∈ s, a j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _)
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
    have hih := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        = |(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := by ring_nf
      _ ≤ |(a i - b i) * ∏ j ∈ s, a j| + |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := abs_add_le _ _
      _ = |a i - b i| * |∏ j ∈ s, a j| + |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
        rw [abs_mul, abs_mul]
      _ ≤ |a i - b i| * 1 + 1 * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
        gcongr
      _ ≤ |a i - b i| + ∑ j ∈ s, |a j - b j| := by linarith

private lemma abs_q1Interpolant_sub_le_on_cell {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) {ξ η : EuclideanSpace ℝ (Fin N)}
    (hξ : ξ ∈ zLatticeVec x +ᵥ unitCube N) (hη : η ∈ zLatticeVec x +ᵥ unitCube N) :
    |q1Interpolant u ξ - q1Interpolant u η| ≤
      ((∑ ν : Fin N → Fin 2, |u (x + fun j ↦ ((ν j : ℕ) : ℤ))|) * (N : ℝ)) * ‖ξ - η‖ := by
  rw [q1Interpolant_eq_q1CellPoly u x hξ, q1Interpolant_eq_q1CellPoly u x hη]
  rcases hξ with ⟨θ, hθ, rfl⟩
  rcases hη with ⟨τ, hτ, rfl⟩
  have hθ1 : ∀ (ν : Fin N → Fin 2) (j : Fin N),
      |if (ν j : ℕ) = 0 then 1 - θ j else θ j| ≤ 1 := by
    intro ν j
    split_ifs
    · exact abs_le.mpr ⟨by linarith [(hθ j).2], by linarith [(hθ j).1]⟩
    · exact abs_le.mpr ⟨by linarith [(hθ j).1], (hθ j).2⟩
  have hτ1 : ∀ (ν : Fin N → Fin 2) (j : Fin N),
      |if (ν j : ℕ) = 0 then 1 - τ j else τ j| ≤ 1 := by
    intro ν j
    split_ifs
    · exact abs_le.mpr ⟨by linarith [(hτ j).2], by linarith [(hτ j).1]⟩
    · exact abs_le.mpr ⟨by linarith [(hτ j).1], (hτ j).2⟩
  have hsub :
      q1CellPoly u x (zLatticeVec x +ᵥ θ) - q1CellPoly u x (zLatticeVec x +ᵥ τ) =
        ∑ ν : Fin N → Fin 2, (q1Weight ν (fun j ↦ θ j) - q1Weight ν (fun j ↦ τ j)) *
          u (x + fun j ↦ ((ν j : ℕ) : ℤ)) := by
    simp only [q1CellPoly_apply, vadd_eq_add, PiLp.add_apply, zLatticeVec_apply,
      add_sub_cancel_left, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [hsub]
  have hvadd : ‖(zLatticeVec x +ᵥ θ) - (zLatticeVec x +ᵥ τ)‖ = ‖θ - τ‖ := by
    simp [vadd_eq_add]
  rw [hvadd]
  calc |∑ ν : Fin N → Fin 2, (q1Weight ν (fun j ↦ θ j) - q1Weight ν (fun j ↦ τ j)) *
          u (x + fun j ↦ ((ν j : ℕ) : ℤ))|
      ≤ ∑ ν : Fin N → Fin 2, |(q1Weight ν (fun j ↦ θ j) - q1Weight ν (fun j ↦ τ j)) *
          u (x + fun j ↦ ((ν j : ℕ) : ℤ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ν : Fin N → Fin 2, ((N : ℝ) * ‖θ - τ‖) * |u (x + fun j ↦ ((ν j : ℕ) : ℤ))| := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hw := abs_prod_sub_prod_le_sum_abs_sub Finset.univ
          (fun j ↦ if (ν j : ℕ) = 0 then 1 - θ j else θ j)
          (fun j ↦ if (ν j : ℕ) = 0 then 1 - τ j else τ j)
          (fun j _ ↦ hθ1 ν j) (fun j _ ↦ hτ1 ν j)
        refine hw.trans ?_
        calc ∑ j : Fin N, |(if (ν j : ℕ) = 0 then 1 - θ j else θ j) -
                (if (ν j : ℕ) = 0 then 1 - τ j else τ j)|
            ≤ ∑ _j : Fin N, ‖θ - τ‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hcoord : |θ j - τ j| ≤ ‖θ - τ‖ := by
                simpa [PiLp.sub_apply] using PiLp.norm_apply_le (θ - τ) j
              split_ifs
              · simpa [abs_sub_comm] using hcoord
              · exact hcoord
          _ = (N : ℝ) * ‖θ - τ‖ := by simp
    _ = ((∑ ν : Fin N → Fin 2, |u (x + fun j ↦ ((ν j : ℕ) : ℤ))|) * (N : ℝ)) * ‖θ - τ‖ := by
        rw [← Finset.mul_sum]; ring

private noncomputable def nearbyLatticeBox {N : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin N)) :
    Finset (Fin N → ℤ) :=
  Fintype.piFinset fun j : Fin N ↦ Finset.Icc (⌊ξ₀ j⌋ - 2) (⌊ξ₀ j⌋ + 2)

private lemma mem_nearbyLatticeBox_of_ball {N : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin N))
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ Metric.ball ξ₀ (1 / 2))
    {x : Fin N → ℤ} (hx : ξ ∈ zLatticeVec x +ᵥ unitCube N) :
    x ∈ nearbyLatticeBox ξ₀ := by
  refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_
  rcases hx with ⟨θ, hθ, rfl⟩
  have hdist : |((x j : ℝ) + θ j) - ξ₀ j| < 1 / 2 := by
    have h1 := PiLp.norm_apply_le ((zLatticeVec x +ᵥ θ) - ξ₀) j
    have h2 : ‖(zLatticeVec x +ᵥ θ) - ξ₀‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hξ
    simpa [vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, zLatticeVec_apply] using h1.trans_lt h2
  have habs := abs_lt.mp hdist
  have hfl1 : (⌊ξ₀ j⌋ : ℝ) ≤ ξ₀ j := Int.floor_le _
  have hfl2 : ξ₀ j < (⌊ξ₀ j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ1 : 0 ≤ θ j := (hθ j).1
  have hθ2 : θ j ≤ 1 := (hθ j).2
  constructor
  · have : ((⌊ξ₀ j⌋ - 2 : ℤ) : ℝ) < (x j : ℝ) := by push_cast; linarith
    exact_mod_cast this.le
  · have : (x j : ℝ) < ((⌊ξ₀ j⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le

/-- The `Q₁` interpolant `q1Interpolant u` is globally continuous on `ℝ^N`. -/
theorem continuous_q1Interpolant {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    Continuous (q1Interpolant u) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  let S := nearbyLatticeBox ξ₀
  have hcov : Metric.ball ξ₀ (1 / 2) ⊆ ⋃ x ∈ (S : Set (Fin N → ℤ)),
      (zLatticeVec x +ᵥ unitCube N) := by
    intro ξ hξ
    have hmem : ξ ∈ zLatticeVec (latticeFloor ξ) +ᵥ unitCube N := by
      refine ⟨WithLp.toLp 2 (latticeFract ξ), fun j ↦ latticeFract_mem_Icc ξ j, ?_⟩
      ext j
      simp only [vadd_eq_add, PiLp.add_apply, zLatticeVec_apply, latticeFloor_apply,
        latticeFract_apply]
      exact Int.floor_add_fract (ξ j)
    exact Set.mem_biUnion (mem_nearbyLatticeBox_of_ball ξ₀ hξ hmem) hmem
  have hcont : ContinuousOn (q1Interpolant u)
      (⋃ x ∈ (S : Set (Fin N → ℤ)), (zLatticeVec x +ᵥ unitCube N)) := by
    have haux : ∀ (T : Finset (Fin N → ℤ)),
        ContinuousOn (q1Interpolant u)
          (⋃ x ∈ (T : Set (Fin N → ℤ)), (zLatticeVec x +ᵥ unitCube N)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert x T _ ih =>
        have hunion :
            (⋃ y ∈ ((insert x T : Finset (Fin N → ℤ)) : Set (Fin N → ℤ)),
              (zLatticeVec y +ᵥ unitCube N)) =
            (zLatticeVec x +ᵥ unitCube N) ∪
              ⋃ y ∈ (T : Set (Fin N → ℤ)), (zLatticeVec y +ᵥ unitCube N) := by
          ext ξ; simp
        rw [hunion]
        have hx_closed : IsClosed (zLatticeVec x +ᵥ unitCube N) :=
          (isClosed_unitCube N).vadd (zLatticeVec x)
        have hT_closed :
            IsClosed (⋃ y ∈ (T : Set (Fin N → ℤ)), (zLatticeVec y +ᵥ unitCube N)) :=
          T.finite_toSet.isClosed_biUnion fun y _ ↦ (isClosed_unitCube N).vadd (zLatticeVec y)
        have hx_cont : ContinuousOn (q1Interpolant u) (zLatticeVec x +ᵥ unitCube N) :=
          (continuous_q1CellPoly u x).continuousOn.congr fun ξ hξ ↦
            q1Interpolant_eq_q1CellPoly u x hξ
        exact hx_cont.union_of_isClosed ih hx_closed hT_closed
    exact haux S
  exact hcont.continuousAt (Filter.mem_of_superset (Metric.ball_mem_nhds ξ₀ (by norm_num)) hcov)

private lemma eventually_ray_mem_unitCube_cell {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (tStar : ℝ) :
    ∃ x : Fin N → ℤ, ∀ j : Fin N, ∀ᶠ t in 𝓝[≥] tStar,
      (a + t • (b - a)) j - (x j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ a + t • (b - a)
  let x : Fin N → ℤ := fun j ↦
    if γ tStar j = (⌊γ tStar j⌋ : ℝ) ∧ b j < a j then ⌊γ tStar j⌋ - 1 else ⌊γ tStar j⌋
  refine ⟨x, fun j ↦ ?_⟩
  have hγj : ∀ t : ℝ, γ t j = γ tStar j + (t - tStar) * (b j - a j) := by
    intro t; simp only [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hden : (0 : ℝ) < |b j - a j| + 1 := by positivity
  by_cases hInt : γ tStar j = (⌊γ tStar j⌋ : ℝ)
  · by_cases hneg : b j < a j
    · have hx : x j = ⌊γ tStar j⌋ - 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hInt, hneg⟩ h
      filter_upwards [Ico_mem_nhdsGE (show tStar < tStar + 1 / (|b j - a j| + 1) by
        linarith [div_pos one_pos hden])] with t ht
      change γ t j - (x j : ℝ) ∈ Set.Icc (0 : ℝ) 1
      rw [hγj t, hx]; push_cast
      have h1 : (t - tStar) * (b j - a j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr hneg.le)
      have h2 : -(t - tStar) * (b j - a j) ≤ 1 := by
        have hba : -(b j - a j) = |b j - a j| := by rw [abs_of_neg (sub_neg.mpr hneg)]
        have hmul : (t - tStar) * |b j - a j| ≤ |b j - a j| / (|b j - a j| + 1) := by
          have hlt' : t - tStar ≤ 1 / (|b j - a j| + 1) := by linarith [ht.2]
          simpa [one_div, mul_comm, div_eq_mul_inv] using
            mul_le_mul_of_nonneg_right hlt' (abs_nonneg (b j - a j))
        have hle1 : |b j - a j| / (|b j - a j| + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
        have heq_neg : -(t - tStar) * (b j - a j) = (t - tStar) * |b j - a j| := by
          rw [← hba]; ring
        linarith
      exact ⟨by linarith, by linarith⟩
    · have hx : x j = ⌊γ tStar j⌋ := ite_eq_right_iff.mpr fun h ↦ absurd h.2 hneg
      filter_upwards [Ico_mem_nhdsGE (show tStar < tStar + 1 / (|b j - a j| + 1) by
        linarith [div_pos one_pos hden])] with t ht
      change γ t j - (x j : ℝ) ∈ Set.Icc (0 : ℝ) 1
      rw [hγj t, hx]
      have hba : 0 ≤ b j - a j := sub_nonneg.mpr (not_lt.mp hneg)
      have h1 : 0 ≤ (t - tStar) * (b j - a j) := mul_nonneg (sub_nonneg.mpr ht.1) hba
      have h2 : (t - tStar) * (b j - a j) ≤ 1 := by
        have hlt' : t - tStar ≤ 1 / (|b j - a j| + 1) := by linarith [ht.2]
        have hmul := mul_le_mul_of_nonneg_right hlt' hba
        have habs : |b j - a j| = b j - a j := abs_of_nonneg hba
        have hle1 : (b j - a j) / (|b j - a j| + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
        simpa [one_div, div_eq_mul_inv, mul_comm] using hmul.trans (by
          simpa [one_div, div_eq_mul_inv, mul_comm] using hle1)
      exact ⟨by linarith, by linarith⟩
  · have hx : x j = ⌊γ tStar j⌋ := ite_eq_right_iff.mpr fun h ↦ absurd h.1 hInt
    have hpos1 : 0 < γ tStar j - (⌊γ tStar j⌋ : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hInt))
    have hpos2 : 0 < (⌊γ tStar j⌋ : ℝ) + 1 - γ tStar j :=
      sub_pos.mpr (Int.lt_floor_add_one _)
    let d := min (γ tStar j - (⌊γ tStar j⌋ : ℝ)) ((⌊γ tStar j⌋ : ℝ) + 1 - γ tStar j)
    have hd_pos : 0 < d := lt_min hpos1 hpos2
    have hd1 : d ≤ γ tStar j - (⌊γ tStar j⌋ : ℝ) := min_le_left _ _
    have hd2 : d ≤ (⌊γ tStar j⌋ : ℝ) + 1 - γ tStar j := min_le_right _ _
    filter_upwards [Ico_mem_nhdsGE (show tStar < tStar + d / (|b j - a j| + 1) by
      linarith [div_pos hd_pos hden])] with t ht
    change γ t j - (x j : ℝ) ∈ Set.Icc (0 : ℝ) 1
    rw [hγj t, hx]
    have hstep : |(t - tStar) * (b j - a j)| ≤ d := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hlt' : t - tStar ≤ d / (|b j - a j| + 1) := by linarith [ht.2]
      calc (t - tStar) * |b j - a j|
          ≤ (d / (|b j - a j| + 1)) * |b j - a j| :=
            mul_le_mul_of_nonneg_right hlt' (abs_nonneg _)
        _ = d * (|b j - a j| / (|b j - a j| + 1)) := by ring
        _ ≤ d * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) hd_pos.le
        _ = d := mul_one d
    have habs := abs_le.mp hstep
    exact ⟨by linarith, by linarith⟩

/-- The `Q₁` interpolant `q1Interpolant u` is locally Lipschitz on `ℝ^N`. -/
theorem locallyLipschitz_q1Interpolant {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    LocallyLipschitz (q1Interpolant u) := by
  intro ξ₀
  let S := nearbyLatticeBox ξ₀
  let K : ℝ≥0 :=
    ∑ x ∈ S, ⟨(∑ ν : Fin N → Fin 2, |u (x + fun j ↦ ((ν j : ℕ) : ℤ))|) * (N : ℝ),
      by positivity⟩
  refine ⟨K, Metric.ball ξ₀ (1 / 2), Metric.ball_mem_nhds ξ₀ (by norm_num), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  rw [Real.dist_eq, dist_eq_norm, abs_sub_comm]
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ a + t • (b - a)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball ξ₀ (1 / 2) := by
    intro t ht
    have hconv := (convex_ball ξ₀ (1 / 2)) ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • a + t • b = γ t := by
      dsimp [γ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [heq] at hconv
  have hcell_bound : ∀ {x : Fin N → ℤ} {ξ η : EuclideanSpace ℝ (Fin N)},
      ξ ∈ Metric.ball ξ₀ (1 / 2) → ξ ∈ zLatticeVec x +ᵥ unitCube N →
      η ∈ zLatticeVec x +ᵥ unitCube N →
      |q1Interpolant u ξ - q1Interpolant u η| ≤ (K : ℝ) * ‖ξ - η‖ := by
    intro x ξ η hξB hξC hηC
    have hxS : x ∈ S := mem_nearbyLatticeBox_of_ball ξ₀ hξB hξC
    have hKx : (∑ ν : Fin N → Fin 2, |u (x + fun j ↦ ((ν j : ℕ) : ℤ))|) * (N : ℝ) ≤ (K : ℝ) := by
      have h1 :
          (⟨(∑ ν : Fin N → Fin 2, |u (x + fun j ↦ ((ν j : ℕ) : ℤ))|) * (N : ℝ),
            by positivity⟩ : ℝ≥0) ≤ K :=
        Finset.single_le_sum (f := fun y ↦
          (⟨(∑ ν : Fin N → Fin 2, |u (y + fun j ↦ ((ν j : ℕ) : ℤ))|) * (N : ℝ),
            by positivity⟩ : ℝ≥0)) (fun _ _ ↦ zero_le) hxS
      exact_mod_cast h1
    exact (abs_q1Interpolant_sub_le_on_cell u x hξC hηC).trans
      (mul_le_mul_of_nonneg_right hKx (norm_nonneg _))
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 |
    ∀ s ∈ Set.Icc (0 : ℝ) t, |q1Interpolant u (γ s) - q1Interpolant u a| ≤
      (K : ℝ) * s * ‖b - a‖}
  have h0E : (0 : ℝ) ∈ E := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simp [hs0, γ]
  have hbdd : BddAbove E := ⟨1, fun t ht ↦ ht.1.2⟩
  let tStar := sSup E
  have htStar_ge : 0 ≤ tStar := le_csSup hbdd h0E
  have htStar_le : tStar ≤ 1 := csSup_le ⟨0, h0E⟩ fun t ht ↦ ht.1.2
  have hcont_g : Continuous (fun t : ℝ ↦ q1Interpolant u (γ t)) :=
    (continuous_q1Interpolant u).comp (continuous_const.add (continuous_id.smul continuous_const))
  have htStar_mem : tStar ∈ E := by
    refine ⟨⟨htStar_ge, htStar_le⟩, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hle_all : ∀ r ∈ Set.Ico (0 : ℝ) tStar,
          |q1Interpolant u (γ r) - q1Interpolant u a| ≤ (K : ℝ) * r * ‖b - a‖ := by
        intro r hr
        obtain ⟨t, htE, hrt⟩ := exists_lt_of_lt_csSup ⟨0, h0E⟩ hr.2
        exact htE.2 r ⟨hr.1, hrt.le⟩
      rcases eq_or_lt_of_le htStar_ge with h0 | hpos
      · simp [← h0, γ]
      · have hlim1 : Tendsto (fun r ↦ |q1Interpolant u (γ r) - q1Interpolant u a|)
            (𝓝[<] tStar) (𝓝 |q1Interpolant u (γ tStar) - q1Interpolant u a|) :=
          ((hcont_g.sub continuous_const).abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun r ↦ (K : ℝ) * r * ‖b - a‖)
            (𝓝[<] tStar) (𝓝 ((K : ℝ) * tStar * ‖b - a‖)) :=
          (((continuous_const.mul continuous_id).mul
            continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ r in 𝓝[<] tStar,
            |q1Interpolant u (γ r) - q1Interpolant u a| ≤ (K : ℝ) * r * ‖b - a‖ := by
          filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
          exact hle_all r ⟨hr.1.le, hr.2⟩
        exact le_of_tendsto_of_tendsto hlim1 hlim2 hev
    · obtain ⟨t, htE, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0E⟩ hlt
      exact htE.2 s ⟨hs.1, hst.le⟩
  have htStar_eq_one : tStar = 1 := by
    by_contra hne
    have hlt1 : tStar < 1 := lt_of_le_of_ne htStar_le hne
    obtain ⟨x, hev_coord⟩ := eventually_ray_mem_unitCube_cell a b tStar
    have hev_all : ∀ᶠ t in 𝓝[≥] tStar,
        t ≤ 1 ∧ ∀ j : Fin N, γ t j - (x j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ico_mem_nhdsGE hlt1, Filter.eventually_all.mpr hev_coord] with t ht hcoord
      exact ⟨ht.2.le, hcoord⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_all
    let t1 := min 1 (tStar + δ / 2)
    have htStar_lt_t1 : tStar < t1 := lt_min hlt1 (by linarith)
    have ht1_le1 : t1 ≤ 1 := min_le_left _ _
    have hmem_cell : ∀ s ∈ Set.Icc tStar t1, γ s ∈ zLatticeVec x +ᵥ unitCube N := by
      intro s hs
      have hdist_s : dist s tStar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : s ≤ tStar + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
      have hcoord := (hδ hdist_s hs.1).2
      refine ⟨γ s - zLatticeVec x, fun j ↦ ?_, by simp [vadd_eq_add]⟩
      simpa [PiLp.sub_apply, zLatticeVec_apply] using hcoord j
    have ht1_E : t1 ∈ E := by
      refine ⟨⟨htStar_ge.trans htStar_lt_t1.le, ht1_le1⟩, fun s hs ↦ ?_⟩
      by_cases hst : s ≤ tStar
      · exact htStar_mem.2 s ⟨hs.1, hst⟩
      · have hts : tStar ≤ s := le_of_not_ge hst
        have hstep := hcell_bound (hγ_ball tStar ⟨htStar_ge, htStar_le⟩)
          (hmem_cell tStar ⟨le_rfl, htStar_lt_t1.le⟩) (hmem_cell s ⟨hts, hs.2⟩)
        have hnorm : ‖γ tStar - γ s‖ = (s - tStar) * ‖b - a‖ := by
          have heq : γ tStar - γ s = (-(s - tStar)) • (b - a) := by
            dsimp [γ]; rw [neg_sub, sub_smul]; abel
          rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr hts)]
        have h1 := htStar_mem.2 tStar ⟨htStar_ge, le_rfl⟩
        calc |q1Interpolant u (γ s) - q1Interpolant u a|
            = |(q1Interpolant u (γ tStar) - q1Interpolant u a) -
                (q1Interpolant u (γ tStar) - q1Interpolant u (γ s))| := by ring_nf
          _ ≤ |q1Interpolant u (γ tStar) - q1Interpolant u a| +
                |q1Interpolant u (γ tStar) - q1Interpolant u (γ s)| := abs_sub _ _
          _ ≤ (K : ℝ) * tStar * ‖b - a‖ + (K : ℝ) * ((s - tStar) * ‖b - a‖) := by
                linarith [h1, hnorm ▸ hstep]
          _ = (K : ℝ) * s * ‖b - a‖ := by ring
    exact not_lt_of_ge (le_csSup hbdd ht1_E) htStar_lt_t1
  have hfinal := htStar_mem.2 1 ⟨zero_le_one, htStar_eq_one.symm.le⟩
  have hγ1 : γ 1 = b := by simp [γ]
  rw [hγ1, mul_one] at hfinal
  simpa [norm_sub_rev] using hfinal

/-- `q1Interpolant u` is locally Lipschitz on the full open space `(⊤ : Opens (ℝ^N))`. -/
theorem locallyLipschitzOn_top_q1Interpolant {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    LocallyLipschitzOn (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)))
      (q1Interpolant u) :=
  (locallyLipschitz_q1Interpolant u).locallyLipschitzOn

/-- The `Q₁` interpolant of a finitely supported lattice function has compact support in
`ℝ^N`. -/
theorem hasCompactSupport_q1Interpolant_of_finsupp {N : ℕ} (φ : (Fin N → ℤ) →₀ ℝ) :
    HasCompactSupport (q1Interpolant φ) := by
  let R : ℝ := (∑ x ∈ φ.support, ‖zLatticeVec x‖) + (N : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
  intro ξ hξ
  rw [Function.mem_support, q1Interpolant_apply] at hξ
  obtain ⟨ν, _, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  have hφ_ne : φ (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ)) ≠ 0 := right_ne_zero_of_mul hν
  let x : Fin N → ℤ := latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ)
  have hx_mem : x ∈ φ.support := Finsupp.mem_support_iff.mpr hφ_ne
  have hx_le : ‖zLatticeVec x‖ ≤ ∑ y ∈ φ.support, ‖zLatticeVec y‖ :=
    Finset.single_le_sum (fun y _ ↦ norm_nonneg (zLatticeVec y)) hx_mem
  have hdiff_le : ‖ξ - zLatticeVec x‖ ≤ (N : ℝ) := by
    have hsq : ∑ j : Fin N, ‖(ξ - zLatticeVec x) j‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
      have hcoord : ∀ j : Fin N, ‖(ξ - zLatticeVec x) j‖ ^ 2 ≤ 1 := by
        intro j
        have habs : |ξ j - (x j : ℝ)| ≤ 1 := by
          have hxj : (x j : ℝ) = (⌊ξ j⌋ : ℝ) + ((ν j : ℕ) : ℝ) := by
            simp [x, latticeFloor_apply]
          have hfr : ξ j - (⌊ξ j⌋ : ℝ) = Int.fract (ξ j) := Int.self_sub_floor (ξ j)
          have h0 : 0 ≤ Int.fract (ξ j) := Int.fract_nonneg _
          have h1 : Int.fract (ξ j) < 1 := Int.fract_lt_one _
          have hν0 : (0 : ℝ) ≤ ((ν j : ℕ) : ℝ) := Nat.cast_nonneg _
          have hν1 : ((ν j : ℕ) : ℝ) ≤ 1 := by
            have : (ν j : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (ν j).isLt
            exact_mod_cast this
          rw [hxj, abs_le]
          constructor <;> linarith
        rw [Real.norm_eq_abs, PiLp.sub_apply, zLatticeVec_apply]
        nlinarith [abs_nonneg (ξ j - (x j : ℝ))]
      calc ∑ j : Fin N, ‖(ξ - zLatticeVec x) j‖ ^ 2
          ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = (N : ℝ) := by simp
        _ ≤ (N : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos N with rfl | hpos
            · simp
            · have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hpos
              nlinarith
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg N, hsq⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ξ‖ = ‖zLatticeVec x + (ξ - zLatticeVec x)‖ := by abel_nf
    _ ≤ ‖zLatticeVec x‖ + ‖ξ - zLatticeVec x‖ := norm_add_le _ _
    _ ≤ R := by linarith

end Definitions

end Papers.arxiv_2609_18142
