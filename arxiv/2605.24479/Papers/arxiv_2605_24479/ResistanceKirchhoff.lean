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

public import Papers.arxiv_2605_24479.Defs

import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Effective Resistance Updates, Kirchhoff Index Reduction, and Optimal Chord Selection

Exact resistance and Kirchhoff-index update formulas, monotonicity, convexity/concavity, budget
saturation, optimal single-chord selection, and uniform-cycle antipodal optimality.

## Main declarations

- **Weighted cycle**: `weightedCycle_effRes_eq`, `weightedCycle_effRes_eq_arcRes`,
  `weightedCycle_kirchhoffIndex_eq_sum`.
- **Sherman–Morrison & fast scoring**: `chord_hermitianPseudoInverse_mulVec_zero_sum`,
  `dotProduct_unitDemand_hermitianPseudoInverse`, `chord_effRes_endpoints_eq`,
  `weightedCycle_chord_effRes_endpoints_eq`, `chord_effRes_pair_eq`, `chord_kirchhoffGain_eq`,
  `chord_kirchhoffIndex_eq`, `kirchhoffGain_eq_fast`.
- **Quantitative dependence (`thm:R_Kf_quant`)**: `effResSym2`, `endpointResReduction`,
  `endpointResReductionSym2`, `hasDerivAt_chord_effRes_endpoints`,
  `deriv_chord_effRes_endpoints_neg`, `strictAntiOn_chord_effRes_endpoints`,
  `convexOn_chord_effRes_endpoints`, `endpointResReduction_eq`, `hasDerivAt_endpointResReduction`,
  `strictMonoOn_endpointResReduction`, `strictMonoOn_kirchhoffGain`, `concaveOn_kirchhoffGain`,
  `strictAntiOn_chord_kirchhoffIndex`.
- **Optimal selection & witness (`cor:selection_RK`)**: `cor_selection_endpointResReduction`,
  `cor_selection_endpointResReduction_iff`, `exists_optimal_endpointResReduction`,
  `cor_selection_kirchhoff`, `fin6_kirchhoffGain_numerator_reversal`.
- **Budget saturation (`remark:budget`)**: `eigInc_le_of_le`, `algConn_chordLaplacian_mono`,
  `kirchhoffGain_mono_weight`, `chord_budget_saturation`.
- **Uniform cycle**: `cycleDist`, `cycleDistSym2`, `uniformCycle_effRes_eq`,
  `uniformCycle_endpointResReduction_eq`, `uniformCycle_kirchhoffGain_eq`,
  `uniformCycle_kirchhoffGain_strictMono_dist`, `uniformCycle_endpointResReduction_strictMono_dist`,
  `uniformCycle_antipodal_optimal`.

## Source correspondence

Corresponds to `Manuscript_0521.tex` Section 3
(`\label{sec:resistance}`, `\label{lem:Rab_cycle}`, `\label{lem:res_kir_update}`,
`\label{thm:R_Kf_quant}`, `\label{cor:selection_RK}`, `\label{remark:budget}`, and lines 466--477)
and Section 5 (`\eqref{eq:pareto_fast_kirchhoff}`).

## Formalization notes

None.
-/

@[expose] public section

open ElectricalNetwork
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2605_24479

/-! ### 1. Effective Resistance on Weighted Cycles -/

section CycleResistance

variable {n : ℕ}

private lemma directedArcRes_step [NeZero n] (hn : 3 ≤ n) (c : Fin n → ℝ) {x y : Fin n}
    (hxy : x ≠ y) : directedArcRes c x y = edgeRes c x + directedArcRes c (x + 1) y := by
  have hn1 : 1 < n := by omega
  by_cases hxn : x.val + 1 < n
  · have hval : (x + 1).val = x.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hxn]
    rcases lt_or_gt_of_ne hxy with hlt_xy | hgt_xy
    · rw [directedArcRes_of_lt c hlt_xy]
      have hle : x + 1 ≤ y := Fin.le_def.mpr (by rw [hval]; exact Nat.succ_le_of_lt hlt_xy)
      rw [show Finset.Ico x y = insert x (Finset.Ico (x + 1) y) by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def, hval]; omega,
        Finset.sum_insert fun hs ↦ by simp only [Finset.mem_Ico, Fin.le_def, hval] at hs; omega]
      rcases eq_or_lt_of_le hle with rfl | hlt2
      · simp
      · rw [directedArcRes_of_lt c hlt2]
    · have hlt : x < x + 1 := Fin.lt_def.mpr (by rw [hval]; omega)
      rw [directedArcRes_of_gt c hgt_xy, directedArcRes_of_gt c (lt_trans hgt_xy hlt),
        show Finset.Ici x = insert x (Finset.Ici (x + 1)) by
          ext s; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, hval]; omega,
        Finset.sum_insert fun hs ↦ by simp only [Finset.mem_Ici, Fin.le_def, hval] at hs; omega,
        add_assoc]
  · have hx_eq : x.val = n - 1 := by have := x.isLt; omega
    have h0 : x + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hn1, hx_eq,
        Nat.sub_add_cancel (by omega), Nat.mod_self])
    have hgt : y < x := Fin.lt_def.mpr (by have := y.isLt; have := Fin.val_ne_of_ne hxy; omega)
    rw [directedArcRes_of_gt c hgt, show Finset.Ici x = {x} by
      ext s; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, hx_eq]
      have := s.isLt; omega, Finset.sum_singleton, h0]
    rcases eq_or_lt_of_le (Fin.zero_le y) with hy0 | hy_pos
    · rw [← hy0, directedArcRes_self, show (Finset.Iio (0 : Fin n)) = ∅ by ext s; simp,
        Finset.sum_empty, add_zero]
    · rw [directedArcRes_of_lt c hy_pos]
      exact congrArg (edgeRes c x + ·) (Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl)

private lemma weightedCycle_netCurrent_eq [NeZero n] (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (φ : Fin n → ℝ) (x : Fin n) :
    (weightedCycleNetwork hn c hc).netCurrent φ x =
      c x * (φ x - φ (x + 1)) - c (x - 1) * (φ (x - 1) - φ x) := by
  set N := weightedCycleNetwork hn c hc; rw [ResistorNetwork.netCurrent_apply]
  have hne : x + 1 ≠ x - 1 := fun h ↦ fin_eq_succ_not_symm hn (sub_add_cancel x 1).symm h.symm
  rw [← Finset.sum_subset (Finset.subset_univ {x + 1, x - 1}) fun v _ hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hv2 : x ≠ v + 1 := by rintro rfl; exact hv.2 (add_sub_cancel_right v 1).symm
    simp only [N, weightedCycleNetwork_conductance, hv.1, hv2, ↓reduceIte, zero_mul],
    Finset.sum_pair hne, weightedCycleNetwork_conductance_succ,
    weightedCycleNetwork_conductance_pred]; ring

private lemma fin_sub_add_one_val [NeZero n] (hn : 3 ≤ n) (u a : Fin n) :
    ((u + 1 - a).val : ℕ) = if (u - a).val + 1 < n then (u - a).val + 1 else 0 := by
  have hn1 : 1 < n := by omega
  rw [show u + 1 - a = (u - a) + 1 by abel]
  by_cases hlt : (u - a).val + 1 < n
  · simp only [hlt, ↓reduceIte, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1,
      Nat.mod_eq_of_lt hlt]
  · have hz : (u - a) + 1 = 0 := Fin.ext (by
      have heq : (u - a).val = n - 1 := by have := (u - a).isLt; omega
      rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hn1, heq,
        Nat.sub_add_cancel (by omega), Nat.mod_self])
    simp [hlt, hz]

private lemma fin_sub_one_sub_val [NeZero n] (hn : 3 ≤ n) (x a : Fin n) :
    ((x - 1 - a).val : ℕ) = if x = a then n - 1 else (x - a).val - 1 := by
  have hn1 : 1 < n := by omega
  rw [show x - 1 - a = (x - a) - 1 by abel]
  by_cases hxa : x = a
  · subst hxa; have h1ne : (1 : Fin n) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_one', Nat.mod_eq_of_lt hn1, Fin.val_zero] at this
      omega
    simp [Fin.val_neg, Nat.mod_eq_of_lt hn1, h1ne]
  · have hle : (1 : Fin n) ≤ x - a := by
      rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt hn1]
      exact Nat.pos_of_ne_zero fun h ↦ hxa (sub_eq_zero.mp (Fin.ext h))
    simp only [hxa, ↓reduceIte, Fin.sub_val_of_le hle, Fin.val_one', Nat.mod_eq_of_lt hn1]

private noncomputable def weightedCyclePotential (c : Fin n → ℝ) (a b : Fin n) (u : Fin n) : ℝ :=
  if (u - a).val ≤ (b - a).val then (directedArcRes c b a / totalRes c) * directedArcRes c u b
  else (directedArcRes c a b / totalRes c) * directedArcRes c b u

private lemma weightedCyclePotential_isUnitPotential [NeZero n] (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) {a b : Fin n} (hab : a ≠ b) :
    (weightedCycleNetwork hn c hc).IsUnitPotential a b (weightedCyclePotential c a b) := by
  set N := weightedCycleNetwork hn c hc; set T := totalRes c
  have hT : 0 < T := totalRes_pos (by omega) hc
  have hsum_d : directedArcRes c a b + directedArcRes c b a = T := directedArcRes_add_symm c hab
  have hm_pos : 0 < (b - a).val :=
    Nat.pos_of_ne_zero fun h ↦ hab (sub_eq_zero.mp (Fin.ext h)).symm
  have hedge : ∀ u : Fin n,
      weightedCyclePotential c a b u - weightedCyclePotential c a b (u + 1) =
        if (u - a).val < (b - a).val then (directedArcRes c b a / T) * edgeRes c u
        else -(directedArcRes c a b / T) * edgeRes c u := fun u ↦ by
    have hsucc := fin_sub_add_one_val hn u a
    have hsr : ∀ {u' : Fin n}, u' ≠ b → u' + 1 ≠ b →
        directedArcRes c b (u' + 1) = directedArcRes c b u' + edgeRes c u' := fun hu1 hu2 ↦ by
      linarith [directedArcRes_add_symm c hu1, directedArcRes_add_symm c hu2,
        directedArcRes_step hn c hu1]
    dsimp only [weightedCyclePotential]
    by_cases hkm : (u - a).val < (b - a).val
    · have hub : u ≠ b := fun h ↦ by subst h; omega
      have hk1m : (u + 1 - a).val ≤ (b - a).val := by rw [hsucc]; split_ifs <;> omega
      simp only [hkm, hkm.le, hk1m, ↓reduceIte, directedArcRes_step hn c hub]; change _ = _; ring
    · rcases eq_or_lt_of_le (le_of_not_gt hkm) with hkeq | hmlt
      · have hub : u = b := sub_left_inj.mp (Fin.ext hkeq.symm); subst hub
        simp only [hkm, le_rfl, directedArcRes_self, mul_zero, zero_sub, ↓reduceIte]
        by_cases hm1 : (u - a).val + 1 < n
        · have hm1' : ¬ ((u + 1 - a).val ≤ (u - a).val) := by rw [hsucc]; simp [hm1]
          simp only [hm1', ↓reduceIte, directedArcRes_step hn c (fin_succ_ne_self hn u).symm,
            directedArcRes_self, add_zero]; change _ = _; ring
        · have hua : u + 1 = a := sub_eq_zero.mp (Fin.ext (by rw [hsucc]; simp [hm1]))
          have hba : directedArcRes c u a = edgeRes c u := by
            rw [directedArcRes_step hn c hab.symm, hua, directedArcRes_self, add_zero]
          simp only [hua, sub_self, Fin.val_zero, hm_pos.le, ↓reduceIte, hba]; change _ = _; ring
      · have hub : u ≠ b := fun h ↦ by subst h; omega
        by_cases hk1 : (u - a).val + 1 < n
        · have hk1m : ¬ ((u + 1 - a).val ≤ (b - a).val) := by
            rw [hsucc]; simp only [hk1, ↓reduceIte]; omega
          have hnot_eq : u + 1 ≠ b := fun h ↦ by
            have := congrArg (fun z : Fin n ↦ (z - a).val) h
            rw [hsucc] at this; simp only [hk1, ↓reduceIte] at this; omega
          simp only [hkm, not_le_of_gt hmlt, hk1m, ↓reduceIte, hsr hub hnot_eq]
          change _ = _; ring
        · have hua : u + 1 = a := sub_eq_zero.mp (Fin.ext (by rw [hsucc]; simp [hk1]))
          have hba : directedArcRes c b a = directedArcRes c b u + edgeRes c u := by
            simpa only [hua] using hsr hub (hua ▸ hab)
          simp only [hkm, not_le_of_gt hmlt, hua, sub_self, Fin.val_zero, hm_pos.le, ↓reduceIte,
            hba]; change _ = _; ring
  rw [N.isUnitPotential_iff_of_ne hab]
  have hcur : ∀ x : Fin n, N.netCurrent (weightedCyclePotential c a b) x =
      (if (x - a).val < (b - a).val then directedArcRes c b a / T else -(directedArcRes c a b / T))
      - (if (x - 1 - a).val < (b - a).val then directedArcRes c b a / T
        else -(directedArcRes c a b / T)) := fun x ↦ by
    have hxm := hedge (x - 1); rw [sub_add_cancel] at hxm
    rw [weightedCycle_netCurrent_eq hn c hc, hedge x, hxm, edgeRes_def, edgeRes_def]
    split_ifs <;> field_simp [(hc x).ne', (hc (x - 1)).ne']
  refine ⟨?_, ?_, fun x hxa hxb ↦ ?_⟩
  · rw [hcur a, fin_sub_one_sub_val hn a a]
    simp only [sub_self, Fin.val_zero, hm_pos, ↓reduceIte,
      show ¬ (n - 1 < (b - a).val) by have := (b - a).isLt; omega]
    rw [sub_neg_eq_add, ← add_div, add_comm, hsum_d, div_self hT.ne']
  · rw [hcur b, fin_sub_one_sub_val hn b a]
    simp only [lt_irrefl, ↓reduceIte, hab.symm, show (b - a).val - 1 < (b - a).val by omega]
    rw [show -(directedArcRes c a b / T) - directedArcRes c b a / T =
      -(directedArcRes c a b + directedArcRes c b a) / T by ring, hsum_d, neg_div, div_self hT.ne']
  · rw [hcur x, fin_sub_one_sub_val hn x a]
    have hxm : (x - a).val ≠ (b - a).val := fun h ↦ hxb (sub_left_inj.mp (Fin.ext h))
    have hx0 : 0 < (x - a).val := Nat.pos_of_ne_zero fun h ↦ hxa (sub_eq_zero.mp (Fin.ext h))
    by_cases hlt : (x - a).val < (b - a).val
    · simp only [hxa, ↓reduceIte, hlt, show (x - a).val - 1 < (b - a).val by omega, sub_self]
    · simp only [hxa, ↓reduceIte, hlt, show ¬ ((x - a).val - 1 < (b - a).val) by omega, sub_self]

/-- **Resistance on the weighted cycle (`lem:Rab_cycle`, `\eqref{eq:Rab_cycle}`)**:
between any two vertices `a` and `b` on a connected weighted cycle (`3 ≤ n`),
`effRes L a b = d(a, b) * d(b, a) / T`. -/
theorem weightedCycle_effRes_eq {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (a b : Fin n) :
    effRes (weightedCycleNetwork hn c hc).laplacianMatrix a b =
      directedArcRes c a b * directedArcRes c b a / totalRes c := by
  by_cases hab : a = b
  · subst hab; simp
  · have _ : NeZero n := ⟨by omega⟩; set N := weightedCycleNetwork hn c hc
    rw [effRes_eq_effectiveResistance (weightedCycleNetwork_connected hn c hc),
      N.effectiveResistance_eq_of_isUnitPotential
        (weightedCyclePotential_isUnitPotential hn c hc hab)]
    simp only [weightedCyclePotential, sub_self, Fin.val_zero, Nat.zero_le, ↓reduceIte, le_rfl,
      directedArcRes_self, mul_zero, sub_zero]; ring

/-- Complementary-arc resistance form: `effRes L p q = A_{p, q} * B_{p, q} / T`. -/
theorem weightedCycle_effRes_eq_arcRes {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (p q : Fin n) :
    effRes (weightedCycleNetwork hn c hc).laplacianMatrix p q =
      arcResA c p q * arcResB c p q / totalRes c := by
  rw [arcResA_def, arcResB_def, weightedCycle_effRes_eq]

end CycleResistance

/-! ### 2. Sherman–Morrison Updates, Kirchhoff Index, and Fast Scoring -/

section ShermanMorrison

variable {n : ℕ}

private lemma chordLaplacian_hermitianPseudoInverse_mulVec_of_ne
    {N : ResistorNetwork (Fin n)} (hconn : N.Connected) (p q : Fin n) {t : ℝ}
    (ht : 1 + t * effRes N.laplacianMatrix p q ≠ 0) {g : Fin n → ℝ} (hg : ∑ i : Fin n, g i = 0) :
    (chordLaplacian N.laplacianMatrix p q t).hermitianPseudoInverse.mulVec g =
      N.laplacianMatrix.hermitianPseudoInverse.mulVec g -
        (t * (unitDemand p q ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec g) /
          (1 + t * effRes N.laplacianMatrix p q)) •
          (N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand p q)) := by
  have _ : Nonempty (Fin n) := hconn.nonempty
  have hn_pos : 0 < n := by simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set L := N.laplacianMatrix; set J := allOnesMatrix (Fin n)
  set A₁ := N.shiftedLaplacian 1; set L_t := chordLaplacian L p q t
  set U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ unitDemand p q i
  have hA₁_unit : IsUnit A₁ := ((N.posDef_shiftedLaplacian_iff one_pos).mpr hconn).isUnit
  have hU_mul : U * Uᵀ = rankOnePair p q := by
    rw [rankOnePair_eq_vecMulVec_unitDemand]; ext i j
    simp [U, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hRJ1 : rankOnePair p q * J = 0 := by
    ext i j; dsimp only [J]; simp only [Matrix.mul_apply, rankOnePair_eq_vecMulVec_unitDemand,
      Matrix.vecMulVec_apply, allOnesMatrix_apply, mul_one, Matrix.zero_apply]
    rw [← Finset.mul_sum, sum_unitDemand, mul_zero]
  have hRJ2 : J * rankOnePair p q = 0 := by
    ext i j; dsimp only [J]; simp only [Matrix.mul_apply, rankOnePair_eq_vecMulVec_unitDemand,
      Matrix.vecMulVec_apply, allOnesMatrix_apply, one_mul, Matrix.zero_apply]
    rw [← Finset.sum_mul, sum_unitDemand, zero_mul]
  have hR_eq : unitDemand p q ⬝ᵥ A₁⁻¹.mulVec (unitDemand p q) = effRes L p q := by
    rw [effRes_eq_mpEffectiveResistance,
      N.mpEffectiveResistance_eq_dotProduct_shiftedLaplacian_inv hconn one_ne_zero]
  have hC_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) + t • (Uᵀ * A₁⁻¹ * U) =
      (1 + t * effRes L p q) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    have hent : (Uᵀ * A₁⁻¹ * U) 0 0 = effRes L p q := by
      rw [← hR_eq, Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.transpose_apply, U,
        Matrix.of_apply, dotProduct, Matrix.mulVec]
    simp [hent]
  have hC_unit : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • (Uᵀ * A₁⁻¹ * U)) := by
    rw [hC_eq, Matrix.isUnit_iff_isUnit_det]
    simpa [Matrix.det_smul] using IsUnit.mk0 (1 + t * effRes L p q) ht
  have hC_inv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • (Uᵀ * A₁⁻¹ * U))⁻¹ =
      (1 + t * effRes L p q)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [hC_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, mul_inv_cancel₀ ht, one_smul])
  set M := A₁ + t • (U * Uᵀ)
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    ((Matrix.isUnit_add_smul_mul_iff A₁ hA₁_unit t U Uᵀ).mpr hC_unit)
  have hM_eq : M = L_t + (1 : ℝ) • J := by
    dsimp only [M, L_t, A₁]; rw [chordLaplacian_def, hU_mul, N.shiftedLaplacian_def]; abel
  have hLt_J : L_t * J = 0 := by
    dsimp only [L_t]; rw [chordLaplacian_def, Matrix.add_mul, Matrix.smul_mul,
      N.laplacianMatrix_mul_allOnes, hRJ1, smul_zero, add_zero]
  have hJ_Lt : J * L_t = 0 := by
    dsimp only [L_t]; rw [chordLaplacian_def, Matrix.mul_add, Matrix.mul_smul,
      N.allOnes_mul_laplacianMatrix, hRJ2, smul_zero, add_zero]
  have hMJ : M * J = (n : ℝ) • J := by
    rw [hM_eq, Matrix.add_mul, hLt_J, zero_add, one_smul, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_fin]
  have hJM : J * M = (n : ℝ) • J := by
    rw [hM_eq, Matrix.mul_add, hJ_Lt, zero_add, one_smul, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_fin]
  have hMinv_J : M⁻¹ * J = (n : ℝ)⁻¹ • J := by
    have h1 := congrArg (fun X ↦ (n : ℝ)⁻¹ • (M⁻¹ * X)) hMJ
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mul, Matrix.mul_smul,
      smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at h1; exact h1.symm
  have hJ_Minv : J * M⁻¹ = (n : ℝ)⁻¹ • J := by
    have h1 := congrArg (fun X ↦ (n : ℝ)⁻¹ • (X * M⁻¹)) hJM
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_det, Matrix.mul_one, Matrix.smul_mul,
      smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at h1; exact h1.symm
  set P_t : Matrix (Fin n) (Fin n) ℝ := M⁻¹ - ((n : ℝ) ^ 2)⁻¹ • J
  have hc1 : ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) = (n : ℝ)⁻¹ := by field_simp [hn_ne]
  have hLt_eq : L_t = M - J := by rw [hM_eq, one_smul, add_sub_cancel_right]
  have hLt_Pt : L_t * P_t = 1 - (n : ℝ)⁻¹ • J := by
    rw [hLt_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_nonsing_inv M hM_det,
      Matrix.mul_smul, hMJ, hJ_Minv, Matrix.mul_smul, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_fin, smul_smul, hc1]; abel
  have hPt_Lt : P_t * L_t = 1 - (n : ℝ)⁻¹ • J := by
    rw [hLt_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.nonsing_inv_mul M hM_det,
      Matrix.smul_mul, hJM, hMinv_J, Matrix.smul_mul, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_fin, smul_smul, hc1]; abel
  have h1nJ_H : ((1 : Matrix (Fin n) (Fin n) ℝ) - (n : ℝ)⁻¹ • J).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, isHermitian_allOnesMatrix.eq]
  have hPt_eq : P_t = L_t.hermitianPseudoInverse := by
    refine Matrix.eq_hermitianPseudoInverse_of_penrose
      (isHermitian_chordLaplacian N.isHermitian_laplacianMatrix p q t) ?_ ?_
      (hLt_Pt ▸ h1nJ_H) (hPt_Lt ▸ h1nJ_H)
    · rw [hLt_Pt, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJ_Lt, smul_zero, sub_zero]
    · have hJ_Pt : J * P_t = 0 := by
        rw [Matrix.mul_sub, hJ_Minv, Matrix.mul_smul, allOnesMatrix_mul_allOnesMatrix,
          Fintype.card_fin, smul_smul, hc1, sub_self]
      rw [hPt_Lt, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJ_Pt, smul_zero, sub_zero]
  have hJg : J.mulVec g = 0 := funext fun i ↦ by rw [allOnesMatrix_mulVec, hg]; rfl
  have hWood := Matrix.inv_add_smul_mul_transpose_eq_woodbury A₁ hA₁_unit t U U hC_unit
  rw [hC_inv] at hWood
  have hA₁_g := N.shiftedLaplacian_inv_mulVec_of_sum_eq_zero hconn one_ne_zero hg
  have hA₁_b := N.shiftedLaplacian_inv_mulVec_of_sum_eq_zero hconn one_ne_zero (sum_unitDemand p q)
  have hU_vec : ∀ v : Fin 1 → ℝ, (A₁⁻¹ * U).mulVec v = (v 0) • (A₁⁻¹.mulVec (unitDemand p q)) :=
    fun v ↦ funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, U, mul_comm (v 0), Finset.sum_mul]
  have hUt_g : (Uᵀ * A₁⁻¹).mulVec g = fun _ ↦ unitDemand p q ⬝ᵥ L.hermitianPseudoInverse.mulVec g :=
    funext fun k ↦ by
      fin_cases k; rw [← Matrix.mulVec_mulVec, hA₁_g]; dsimp only [L]
      simp [Matrix.mulVec, dotProduct, U]
  have hPinv_g : L_t.hermitianPseudoInverse.mulVec g = M⁻¹.mulVec g := by
    rw [← hPt_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, hJg, smul_zero, sub_zero]
  have hmul : (A₁⁻¹ * U * ((1 + t * effRes L p q)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      Uᵀ * A₁⁻¹).mulVec g =
      ((1 + t * effRes L p q)⁻¹ * (unitDemand p q ⬝ᵥ L.hermitianPseudoInverse.mulVec g)) •
        L.hermitianPseudoInverse.mulVec (unitDemand p q) := by
    rw [Matrix.mul_assoc (A₁⁻¹ * U * _), ← Matrix.mulVec_mulVec, hUt_g,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, hU_vec, hA₁_b, smul_smul]
  rw [hPinv_g, hWood, Matrix.sub_mulVec, Matrix.smul_mulVec, hmul, hA₁_g, smul_smul]; congr 2; ring

/-- **Sherman–Morrison pseudoinverse action (`lem:res_kir_update`)**: for any connected resistor
network `N`, chord conductance `w ≥ 0`, and zero-sum vector `g`,
`L_{p, q}(w)⁺ *ᵥ g = L⁺ *ᵥ g - (w * (bᵀ L⁺ g) / (1 + w R_{p, q})) • (L⁺ b)`. -/
theorem chord_hermitianPseudoInverse_mulVec_zero_sum {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) {g : Fin n → ℝ}
    (hg : ∑ i : Fin n, g i = 0) :
    (chordLaplacian N.laplacianMatrix p q w).hermitianPseudoInverse.mulVec g =
      N.laplacianMatrix.hermitianPseudoInverse.mulVec g -
        (w * (unitDemand p q ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec g) /
          (1 + w * effRes N.laplacianMatrix p q)) •
          (N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand p q)) := by
  have hR := effRes_nonneg N.posSemidef_laplacianMatrix p q
  exact chordLaplacian_hermitianPseudoInverse_mulVec_of_ne hconn p q
    (by nlinarith : 1 + w * effRes N.laplacianMatrix p q ≠ 0) hg

/-- Bilinear cross-resistance identity:
`(e_u - e_v)ᵀ L⁺ (e_p - e_q) = (1 / 2) * (R_{u, q} + R_{v, p} - R_{u, p} - R_{v, q})`. -/
theorem dotProduct_unitDemand_hermitianPseudoInverse (L : Matrix (Fin n) (Fin n) ℝ)
    (u v p q : Fin n) :
    unitDemand u v ⬝ᵥ L.hermitianPseudoInverse.mulVec (unitDemand p q) =
      (1 / 2 : ℝ) * (effRes L u q + effRes L v p - effRes L u p - effRes L v q) := by
  have hmul : ∀ a b : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) ⬝ᵥ
      L.hermitianPseudoInverse.mulVec (Pi.single b (1 : ℝ)) = L.hermitianPseudoInverse a b :=
    fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [unitDemand_eq_single_sub_single u v, unitDemand_eq_single_sub_single p q,
    Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hmul u p, hmul v p,
    hmul u q, hmul v q, effRes_eq_entry, effRes_eq_entry, effRes_eq_entry, effRes_eq_entry]; ring

private lemma chord_effRes_pair_eq_of_ne {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q u v : Fin n) {t : ℝ} (ht : 1 + t * effRes N.laplacianMatrix p q ≠ 0) :
    effRes (chordLaplacian N.laplacianMatrix p q t) u v =
      effRes N.laplacianMatrix u v -
        t * (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
          effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 /
          (4 * (1 + t * effRes N.laplacianMatrix p q)) := by
  have hmul := chordLaplacian_hermitianPseudoInverse_mulVec_of_ne hconn p q ht (sum_unitDemand u v)
  have hsym : unitDemand p q ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand u v) =
      unitDemand u v ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand p q) := by
    rw [dotProduct_unitDemand_hermitianPseudoInverse, dotProduct_unitDemand_hermitianPseudoInverse,
      effRes_symm _ p v, effRes_symm _ q u, effRes_symm _ p u, effRes_symm _ q v]; ring
  nth_rw 1 [effRes_def]; rw [hmul, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← effRes_def, hsym,
    dotProduct_unitDemand_hermitianPseudoInverse]
  have h4 : 4 * (1 + t * effRes N.laplacianMatrix p q) ≠ 0 := mul_ne_zero (by norm_num) ht
  field_simp [ht, h4]; ring

/-- **Off-chord resistance update (`lem:res_kir_update` (ii),
`\eqref{eq:Ruv_update_cycle_compact}`)**: for connected `N` and `w ≥ 0`, `R_{u, v}(w)` equals
`R_{u, v} - w * (R_{u, q} + R_{v, p} - R_{u, p} - R_{v, q}) ^ 2 / (4 * (1 + w R_{p, q}))`. -/
theorem chord_effRes_pair_eq {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q u v : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    effRes (chordLaplacian N.laplacianMatrix p q w) u v =
      effRes N.laplacianMatrix u v -
        w * (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
          effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 /
          (4 * (1 + w * effRes N.laplacianMatrix p q)) := by
  have hR := effRes_nonneg N.posSemidef_laplacianMatrix p q
  exact chord_effRes_pair_eq_of_ne hconn p q u v
    (by nlinarith : 1 + w * effRes N.laplacianMatrix p q ≠ 0)

private lemma chord_effRes_endpoints_eq_of_ne {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {t : ℝ} (ht : 1 + t * effRes N.laplacianMatrix p q ≠ 0) :
    effRes (chordLaplacian N.laplacianMatrix p q t) p q =
      effRes N.laplacianMatrix p q / (1 + t * effRes N.laplacianMatrix p q) := by
  rw [chord_effRes_pair_eq_of_ne hconn p q p q ht, effRes_self, effRes_self, effRes_symm _ q p]
  have ht' : 1 + effRes N.laplacianMatrix p q * t ≠ 0 := by simpa only [mul_comm] using ht
  have h4 : 4 * (1 + effRes N.laplacianMatrix p q * t) ≠ 0 := mul_ne_zero (by norm_num) ht'
  rw [mul_comm t (effRes N.laplacianMatrix p q)]; field_simp [ht', h4]; ring

/-- **Endpoint resistance update (`lem:res_kir_update` (i), `\eqref{eq:Rpq_update_cycle}`)**:
for any connected network `N` and `w ≥ 0`, `R_{p, q}(w) = R_{p, q} / (1 + w R_{p, q})`. -/
theorem chord_effRes_endpoints_eq {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    effRes (chordLaplacian N.laplacianMatrix p q w) p q =
      effRes N.laplacianMatrix p q / (1 + w * effRes N.laplacianMatrix p q) := by
  have hR := effRes_nonneg N.posSemidef_laplacianMatrix p q
  exact chord_effRes_endpoints_eq_of_ne hconn p q
    (by nlinarith : 1 + w * effRes N.laplacianMatrix p q ≠ 0)

/-- Cycle specialization (`\eqref{eq:Rpq_update_cycle}`):
`R_{p, q}(w) = A_{p, q} B_{p, q} / (T + w A_{p, q} B_{p, q})`. -/
theorem weightedCycle_chord_effRes_endpoints_eq (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    effRes (chordLaplacian (weightedCycleNetwork hn c hc).laplacianMatrix p q w) p q =
      arcResA c p q * arcResB c p q / (totalRes c + w * (arcResA c p q * arcResB c p q)) := by
  have hT : 0 < totalRes c := totalRes_pos (by omega) hc
  rw [chord_effRes_endpoints_eq (weightedCycleNetwork_connected hn c hc) p q hw,
    weightedCycle_effRes_eq_arcRes]; field_simp [hT.ne']

/-- **Weighted-cycle Kirchhoff index (`lem:res_kir_update` (iii), `\eqref{eq:Kf_cycle_sum}`)**:
`K_f(L) = T⁻¹ * ∑_{u < v} d(u, v) * (T - d(u, v))`. -/
theorem weightedCycle_kirchhoffIndex_eq_sum (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    kirchhoffIndex (weightedCycleNetwork hn c hc).laplacianMatrix =
      (totalRes c)⁻¹ * ∑ u : Fin n, ∑ v : Fin n,
        if u < v then directedArcRes c u v * (totalRes c - directedArcRes c u v) else 0 := by
  rw [kirchhoffIndex_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with huv
  · rw [weightedCycle_effRes_eq, show directedArcRes c v u = totalRes c - directedArcRes c u v from
      by linarith [directedArcRes_add_symm c huv.ne]]; ring
  · rw [mul_zero]

/-- **Kirchhoff-index improvement (`lem:res_kir_update` (iii),
`\eqref{eq:Kf_improvement_full}`)**: for connected `N` and `w ≥ 0`, `ℐ_{p, q}(w)` equals
`w * (∑_{u < v} (R_{u, q} + R_{v, p} - R_{u, p} - R_{v, q}) ^ 2) / (4 * (1 + w R_{p, q}))`. -/
theorem chord_kirchhoffGain_eq {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    kirchhoffGain N.laplacianMatrix p q w =
      w * (∑ u : Fin n, ∑ v : Fin n,
        if u < v then (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
          effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 else 0) /
        (4 * (1 + w * effRes N.laplacianMatrix p q)) := by
  rw [kirchhoffGain_def, kirchhoffIndex_def, kirchhoffIndex_def, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hterm : ∀ u v : Fin n,
      (if u < v then effRes N.laplacianMatrix u v else 0) -
        (if u < v then effRes (chordLaplacian N.laplacianMatrix p q w) u v else 0) =
      (if u < v then (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
        effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 else 0) *
        (w / (4 * (1 + w * effRes N.laplacianMatrix p q))) := fun u v ↦ by
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte]; rw [chord_effRes_pair_eq hconn p q u v hw]; ring
    · simp only [huv, ↓reduceIte, sub_self, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul]; ring

/-- **Kirchhoff-index update (`lem:res_kir_update` (iii), `\eqref{eq:Kf_update_cycle_compact}`)**:
`K_f(L_{p, q}(w)) = K_f(L) - ℐ_{p, q}(w)`. -/
theorem chord_kirchhoffIndex_eq (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    kirchhoffIndex (chordLaplacian L p q w) = kirchhoffIndex L - kirchhoffGain L p q w := by
  rw [kirchhoffGain_def, sub_sub_cancel]

private lemma dotProduct_hermitianPseudoInverse_sq {L : Matrix (Fin n) (Fin n) ℝ}
    (b : Fin n → ℝ) :
    L.hermitianPseudoInverse.mulVec b ⬝ᵥ L.hermitianPseudoInverse.mulVec b =
      b ⬝ᵥ (L.hermitianPseudoInverse ^ 2).mulVec b := by
  have hP : L.hermitianPseudoInverseᵀ = L.hermitianPseudoInverse := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_hermitianPseudoInverse L).eq
  calc L.hermitianPseudoInverse.mulVec b ⬝ᵥ L.hermitianPseudoInverse.mulVec b
      = (b ᵥ* L.hermitianPseudoInverseᵀ) ⬝ᵥ L.hermitianPseudoInverse.mulVec b := by
        rw [Matrix.vecMul_transpose]
    _ = b ⬝ᵥ (L.hermitianPseudoInverse ^ 2).mulVec b := by
        rw [← Matrix.dotProduct_mulVec, hP, Matrix.mulVec_mulVec, ← sq]

private lemma sum_lt_sub_sq_eq {g : Fin n → ℝ} (hg : ∑ u : Fin n, g u = 0) :
    (∑ u : Fin n, ∑ v : Fin n, if u < v then (g u - g v) ^ 2 else 0) = (n : ℝ) * (g ⬝ᵥ g) := by
  have hsplit : ∀ u v : Fin n, (g u - g v) ^ 2 =
      (if u < v then (g u - g v) ^ 2 else 0) + (if v < u then (g u - g v) ^ 2 else 0) :=
    fun u v ↦ by
      rcases lt_trichotomy u v with huv | rfl | hvu <;>
        [simp [huv, asymm huv]; simp; simp [hvu, asymm hvu]]
  have hswap : (∑ u : Fin n, ∑ v : Fin n, if v < u then (g u - g v) ^ 2 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then (g u - g v) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hfull : ∑ u : Fin n, ∑ v : Fin n, (g u - g v) ^ 2 = 2 * (n : ℝ) * (g ⬝ᵥ g) := by
    simp_rw [show ∀ u v : Fin n, (g u - g v) ^ 2 = g u ^ 2 - 2 * g u * g v + g v ^ 2 by
      intro _ _; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ u : Fin n, ∑ _v : Fin n, g u ^ 2 = (n : ℝ) * (g ⬝ᵥ g) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct, sq,
        Finset.mul_sum]
    have h2 : ∑ u : Fin n, ∑ v : Fin n, 2 * g u * g v = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, hg, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ _u : Fin n, ∑ v : Fin n, g v ^ 2 = (n : ℝ) * (g ⬝ᵥ g) := by simp [dotProduct, sq]
    rw [h1, h2, h3]; ring
  have htwo : 2 * ∑ u : Fin n, ∑ v : Fin n, (if u < v then (g u - g v) ^ 2 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, (g u - g v) ^ 2 := by
    rw [show (∑ u : Fin n, ∑ v : Fin n, (g u - g v) ^ 2) =
      (∑ u : Fin n, ∑ v : Fin n, if u < v then (g u - g v) ^ 2 else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if v < u then (g u - g v) ^ 2 else 0) by
      simp_rw [← Finset.sum_add_distrib, ← hsplit], hswap]; ring
  linarith

/-- **Fast coherence scoring identity (`\eqref{eq:pareto_fast_kirchhoff}`)**:
for any connected network `N` and `w ≥ 0`,
`ℐ_{p, q}(w) = w * n * ((e_p - e_q)ᵀ (L⁺)² (e_p - e_q)) / (1 + w R_{p, q})`. -/
theorem kirchhoffGain_eq_fast {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    kirchhoffGain N.laplacianMatrix p q w =
      w * (n : ℝ) *
        (unitDemand p q ⬝ᵥ (N.laplacianMatrix.hermitianPseudoInverse ^ 2).mulVec (unitDemand p q)) /
        (1 + w * effRes N.laplacianMatrix p q) := by
  have _ : Nonempty (Fin n) := hconn.nonempty
  have hn_pos : 0 < n := by simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin n)
  set g := N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand p q)
  have hg_sum : ∑ u : Fin n, g u = 0 := by
    have h0 := congrFun (congrArg (· *ᵥ unitDemand p q)
      N.allOnes_mul_hermitianPseudoInverse_laplacianMatrix) ⟨0, hn_pos⟩
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply, allOnesMatrix_mulVec] at h0
    exact h0
  have hpt : ∀ u v : Fin n, (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
      effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 = 4 * (g u - g v) ^ 2 :=
    fun u v ↦ by
      have hdot := dotProduct_unitDemand_hermitianPseudoInverse N.laplacianMatrix u v p q
      have hsub : unitDemand u v ⬝ᵥ g = g u - g v := by
        simpa [dotProduct, mul_comm] using sum_mul_unitDemand g u v
      rw [hsub] at hdot
      rw [show effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
        effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q = 2 * (g u - g v) by linarith]
      ring
  have hdiff_sum :
      (∑ u : Fin n, ∑ v : Fin n, if u < v then (effRes N.laplacianMatrix u q +
        effRes N.laplacianMatrix v p - effRes N.laplacianMatrix u p -
        effRes N.laplacianMatrix v q) ^ 2 else 0) = 4 * (n : ℝ) * (g ⬝ᵥ g) := by
    have h4 : (∑ u : Fin n, ∑ v : Fin n, if u < v then (effRes N.laplacianMatrix u q +
        effRes N.laplacianMatrix v p - effRes N.laplacianMatrix u p -
        effRes N.laplacianMatrix v q) ^ 2 else 0) =
        4 * ∑ u : Fin n, ∑ v : Fin n, if u < v then (g u - g v) ^ 2 else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u < v
      · simp only [huv, ↓reduceIte]; exact hpt u v
      · simp only [huv, ↓reduceIte, mul_zero]
    rw [h4, sum_lt_sub_sq_eq hg_sum]; ring
  have hR := effRes_nonneg N.posSemidef_laplacianMatrix p q
  have hd1 : 1 + w * effRes N.laplacianMatrix p q ≠ 0 := by nlinarith
  have hd4 : 4 * (1 + w * effRes N.laplacianMatrix p q) ≠ 0 := mul_ne_zero (by norm_num) hd1
  rw [chord_kirchhoffGain_eq hconn p q hw, hdiff_sum, ← dotProduct_hermitianPseudoInverse_sq]
  dsimp only [g]; field_simp [hd1, hd4]

end ShermanMorrison

/-! ### 3. Quantitative Dependence on Weight (`thm:R_Kf_quant`) -/

section QuantitativeWeight

variable {n : ℕ}

/-- Unordered-pair lift of `effRes` to `Sym2 (Fin n)`. -/
noncomputable def effResSym2 (L : Matrix (Fin n) (Fin n) ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨effRes L, effRes_symm L⟩
theorem effResSym2_def (L : Matrix (Fin n) (Fin n) ℝ) (e : Sym2 (Fin n)) :
    effResSym2 L e = Sym2.lift ⟨effRes L, effRes_symm L⟩ e := rfl
@[simp, grind =] theorem effResSym2_mk (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    effResSym2 L s(p, q) = effRes L p q := rfl

/-- Endpoint effective resistance reduction `ΔR_{p, q}(w) = R_{p, q}(L) - R_{p, q}(L_{p, q}(w))`. -/
noncomputable def endpointResReduction (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) : ℝ :=
  effRes L p q - effRes (chordLaplacian L p q w) p q
theorem endpointResReduction_def (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    endpointResReduction L p q w = effRes L p q - effRes (chordLaplacian L p q w) p q := rfl
@[simp, grind =] theorem endpointResReduction_zero (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    endpointResReduction L p q 0 = 0 := by simp [endpointResReduction_def]
@[simp, grind =] theorem endpointResReduction_self (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n)
    (w : ℝ) : endpointResReduction L p p w = 0 := by simp [endpointResReduction_def]
/-- `endpointResReduction` is symmetric in the chord endpoints `p` and `q`. -/
theorem endpointResReduction_symm (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    endpointResReduction L p q w = endpointResReduction L q p w := by
  rw [endpointResReduction_def, endpointResReduction_def, effRes_symm L p q,
    chordLaplacian_symm_endpoints, effRes_symm _ p q]

/-- Lift of `endpointResReduction L · · w` to unordered vertex pairs `Sym2 (Fin n)`. -/
noncomputable def endpointResReductionSym2 (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) :
    Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun p q ↦ endpointResReduction L p q w, fun p q ↦ endpointResReduction_symm L p q w⟩
theorem endpointResReductionSym2_def (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) (e : Sym2 (Fin n)) :
    endpointResReductionSym2 L w e =
      Sym2.lift ⟨fun p q ↦ endpointResReduction L p q w,
        fun p q ↦ endpointResReduction_symm L p q w⟩ e := rfl
@[simp, grind =] theorem endpointResReductionSym2_mk (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ)
    (p q : Fin n) : endpointResReductionSym2 L w s(p, q) = endpointResReduction L p q w := rfl

private lemma effRes_pos_of_ne {N : ResistorNetwork (Fin n)} (hconn : N.Connected) {p q : Fin n}
    (hpq : p ≠ q) : 0 < effRes N.laplacianMatrix p q := by
  rw [effRes_eq_effectiveResistance hconn]
  exact N.effectiveResistance_pos_of_ne_of_reachable hpq (hconn.preconnected p q)

/-- **Derivative of endpoint effective resistance (`thm:R_Kf_quant` (i))**:
for distinct endpoints `p ≠ q` on a connected network `N` and every `w ≥ 0`,
`d/dw R_{p, q}(w) = -R_{p, q}² / (1 + w R_{p, q})²`. -/
theorem hasDerivAt_chord_effRes_endpoints {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (fun t ↦ effRes (chordLaplacian N.laplacianMatrix p q t) p q)
      (-((effRes N.laplacianMatrix p q) ^ 2 / (1 + w * effRes N.laplacianMatrix p q) ^ 2)) w := by
  set R := effRes N.laplacianMatrix p q; have hR : 0 < R := effRes_pos_of_ne hconn hpq
  have hden : 0 < 1 + w * R := by nlinarith
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t * R) R w := by
    simpa using HasDerivAt.const_add 1 (HasDerivAt.mul_const (hasDerivAt_id w) R)
  have hderiv : HasDerivAt (fun t ↦ R / (1 + t * R)) (-(R ^ 2 / (1 + w * R) ^ 2)) w := by
    convert HasDerivAt.const_mul R (HasDerivAt.inv hd hden.ne') using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr hR)) hw)]
    with t ht
  have ht_pos : 0 < 1 + t * R := by
    have : -1 < t * R := by
      simpa only [neg_mul, inv_mul_cancel₀ hR.ne'] using (mul_lt_mul_of_pos_right ht hR)
    linarith
  exact chord_effRes_endpoints_eq_of_ne hconn p q ht_pos.ne'

/-- Strict negativity of the endpoint-resistance derivative for `p ≠ q` and `w ≥ 0`
(`thm:R_Kf_quant` (i)). -/
theorem deriv_chord_effRes_endpoints_neg {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) {w : ℝ} (hw : 0 ≤ w) :
    -((effRes N.laplacianMatrix p q) ^ 2 / (1 + w * effRes N.laplacianMatrix p q) ^ 2) < 0 := by
  have hR : 0 < effRes N.laplacianMatrix p q := effRes_pos_of_ne hconn hpq
  have hden : 0 < 1 + w * effRes N.laplacianMatrix p q := by nlinarith
  exact neg_lt_zero.mpr (by positivity)

/-- Endpoint effective resistance `w ↦ R_{p, q}(w)` is strictly decreasing on `[0, ∞)` when
`p ≠ q` (`thm:R_Kf_quant` (i)). -/
theorem strictAntiOn_chord_effRes_endpoints {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) :
    StrictAntiOn (fun t ↦ effRes (chordLaplacian N.laplacianMatrix p q t) p q) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ hw₂ hlt; have hR : 0 < effRes N.laplacianMatrix p q := effRes_pos_of_ne hconn hpq
  dsimp only; rw [chord_effRes_endpoints_eq hconn p q hw₁, chord_effRes_endpoints_eq hconn p q hw₂]
  have hd1 : 0 < 1 + w₁ * effRes N.laplacianMatrix p q := by
    have : (0 : ℝ) ≤ w₁ := hw₁; nlinarith
  exact div_lt_div_of_pos_left hR hd1 (by nlinarith)

private lemma inv_one_add_mul_convexOn {R : ℝ} (hR : 0 ≤ R) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (1 + t * R)⁻¹) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : (0 : ℝ) ≤ x := hx; have hy' : (0 : ℝ) ≤ y := hy
  set u := 1 + x * R; set v := 1 + y * R
  have hu : 0 < u := by nlinarith
  have hv : 0 < v := by nlinarith
  have huv : 1 + (a * x + b * y) * R = a * u + b * v := by
    simp only [u, v]; linear_combination -hab
  have huv_pos : 0 < a * u + b * v := by
    rw [← huv]; have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
    nlinarith
  have hdiff : a * u⁻¹ + b * v⁻¹ - (a * u + b * v)⁻¹ =
      a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by
    have hsq : a ^ 2 + b ^ 2 = 1 - 2 * a * b := by linear_combination (a + b) * hab + hab
    have h1 : (a * v + b * u) * (a * u + b * v) - u * v = a * b * (u - v) ^ 2 := by
      calc (a * v + b * u) * (a * u + b * v) - u * v
          = (a ^ 2 + b ^ 2 - 1) * u * v + a * b * (u ^ 2 + v ^ 2) := by ring
        _ = a * b * (u - v) ^ 2 := by rw [hsq]; ring
    field_simp [hu.ne', hv.ne', huv_pos.ne']; linarith
  dsimp only; simp only [smul_eq_mul, huv]
  change (a * u + b * v)⁻¹ ≤ a * u⁻¹ + b * v⁻¹; rw [← sub_nonneg, hdiff]; positivity

/-- Endpoint effective resistance `w ↦ R_{p, q}(w)` is convex on `[0, ∞)` (`thm:R_Kf_quant` (i)). -/
theorem convexOn_chord_effRes_endpoints {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ effRes (chordLaplacian N.laplacianMatrix p q t) p q) := by
  set R := effRes N.laplacianMatrix p q
  have hR : 0 ≤ R := effRes_nonneg N.posSemidef_laplacianMatrix p q
  refine ((inv_one_add_mul_convexOn hR).smul hR).congr fun t ht ↦ ?_
  dsimp only; rw [smul_eq_mul, chord_effRes_endpoints_eq hconn p q ht, div_eq_mul_inv]

/-- **Closed form for endpoint resistance reduction (`thm:R_Kf_quant` (ii))**:
for any connected network `N` and `w ≥ 0`, `ΔR_{p, q}(w) = w * R_{p, q}² / (1 + w R_{p, q})`. -/
theorem endpointResReduction_eq {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    endpointResReduction N.laplacianMatrix p q w =
      w * (effRes N.laplacianMatrix p q) ^ 2 / (1 + w * effRes N.laplacianMatrix p q) := by
  have hR := effRes_nonneg N.posSemidef_laplacianMatrix p q
  have hden : 0 < 1 + w * effRes N.laplacianMatrix p q := by nlinarith
  rw [endpointResReduction_def, chord_effRes_endpoints_eq hconn p q hw]; field_simp [hden.ne']; ring

/-- **Derivative of endpoint resistance reduction (`thm:R_Kf_quant` (ii))**:
for `p ≠ q` and `w ≥ 0`, `d/dw ΔR_{p, q}(w) = R_{p, q}² / (1 + w R_{p, q})² > 0`. -/
theorem hasDerivAt_endpointResReduction {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (endpointResReduction N.laplacianMatrix p q)
      ((effRes N.laplacianMatrix p q) ^ 2 / (1 + w * effRes N.laplacianMatrix p q) ^ 2) w := by
  have hd := (hasDerivAt_chord_effRes_endpoints hconn hpq hw).const_sub
    (effRes N.laplacianMatrix p q)
  rw [neg_neg] at hd; convert hd; rfl

/-- `endpointResReduction L p q` is strictly increasing on `[0, ∞)` when `p ≠ q`
(`thm:R_Kf_quant` (ii)). -/
theorem strictMonoOn_endpointResReduction {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) :
    StrictMonoOn (endpointResReduction N.laplacianMatrix p q) (Set.Ici 0) :=
  fun _ hw₁ _ hw₂ hlt ↦
    sub_lt_sub_left (strictAntiOn_chord_effRes_endpoints hconn hpq hw₁ hw₂ hlt) _

private lemma kirchhoff_sqSum_pos {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) :
    0 < ∑ u : Fin n, ∑ v : Fin n,
      if u < v then (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
        effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 else 0 := by
  set L := N.laplacianMatrix; have hR : 0 < effRes L p q := effRes_pos_of_ne hconn hpq
  have hnn : ∀ u v : Fin n, 0 ≤ if u < v then (effRes L u q + effRes L v p -
      effRes L u p - effRes L v q) ^ 2 else 0 := fun u v ↦ by split_ifs <;> positivity
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnn u v)
      ⟨p, Finset.mem_univ p, Finset.sum_pos' (fun v _ ↦ hnn p v) ⟨q, Finset.mem_univ q, ?_⟩⟩
    simp only [hlt, ↓reduceIte, effRes_self, effRes_symm L q p]
    rw [show (effRes L p q + effRes L p q - 0 - 0) ^ 2 = 4 * effRes L p q ^ 2 by ring]; positivity
  · refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnn u v)
      ⟨q, Finset.mem_univ q, Finset.sum_pos' (fun v _ ↦ hnn q v) ⟨p, Finset.mem_univ p, ?_⟩⟩
    simp only [hgt, ↓reduceIte, effRes_self, effRes_symm L q p]
    rw [show (0 + 0 - effRes L p q - effRes L p q) ^ 2 = 4 * effRes L p q ^ 2 by ring]; positivity

/-- `w ↦ ℐ_{p, q}(w)` is strictly increasing on `[0, ∞)` when `p ≠ q` (`thm:R_Kf_quant` (iii)). -/
theorem strictMonoOn_kirchhoffGain {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) :
    StrictMonoOn (fun w ↦ kirchhoffGain N.laplacianMatrix p q w) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ hw₂ hlt; have hR : 0 < effRes N.laplacianMatrix p q := effRes_pos_of_ne hconn hpq
  set S := ∑ u : Fin n, ∑ v : Fin n,
    if u < v then (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
      effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 else 0
  have hS : 0 < S := kirchhoff_sqSum_pos hconn hpq
  dsimp only; rw [chord_kirchhoffGain_eq hconn p q hw₁, chord_kirchhoffGain_eq hconn p q hw₂]
  have hw₁' : (0 : ℝ) ≤ w₁ := hw₁; have hw₂' : (0 : ℝ) ≤ w₂ := hw₂
  have hd1 : 0 < 1 + w₁ * effRes N.laplacianMatrix p q := by nlinarith
  have hd2 : 0 < 1 + w₂ * effRes N.laplacianMatrix p q := by nlinarith
  have hd4_1 : 4 * (1 + w₁ * effRes N.laplacianMatrix p q) ≠ 0 := by positivity
  have hd4_2 : 4 * (1 + w₂ * effRes N.laplacianMatrix p q) ≠ 0 := by positivity
  have hfrac : w₁ / (1 + w₁ * effRes N.laplacianMatrix p q) <
      w₂ / (1 + w₂ * effRes N.laplacianMatrix p q) := by rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
  have hm := mul_lt_mul_of_pos_left hfrac (by positivity : 0 < S / 4)
  rwa [show (S / 4) * (w₁ / (1 + w₁ * effRes N.laplacianMatrix p q)) =
      w₁ * S / (4 * (1 + w₁ * effRes N.laplacianMatrix p q)) by field_simp [hd1.ne', hd4_1],
    show (S / 4) * (w₂ / (1 + w₂ * effRes N.laplacianMatrix p q)) =
      w₂ * S / (4 * (1 + w₂ * effRes N.laplacianMatrix p q)) by field_simp [hd2.ne', hd4_2]] at hm

/-- `w ↦ ℐ_{p, q}(w)` is concave on `[0, ∞)` (`thm:R_Kf_quant` (iii)). -/
theorem concaveOn_kirchhoffGain {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) :
    ConcaveOn ℝ (Set.Ici 0) (fun w ↦ kirchhoffGain N.laplacianMatrix p q w) := by
  by_cases hpq : p = q
  · subst hpq; simp only [kirchhoffGain_self]; exact concaveOn_const 0 (convex_Ici 0)
  · set R := effRes N.laplacianMatrix p q; have hR : 0 < R := effRes_pos_of_ne hconn hpq
    set S := ∑ u : Fin n, ∑ v : Fin n,
      if u < v then (effRes N.laplacianMatrix u q + effRes N.laplacianMatrix v p -
        effRes N.laplacianMatrix u p - effRes N.laplacianMatrix v q) ^ 2 else 0
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity
    have hshift : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ 1 + -(1 + t * R)⁻¹) :=
      (concaveOn_const 1 (convex_Ici 0)).add (inv_one_add_mul_convexOn hR.le).neg
    refine (hshift.smul (by positivity : 0 ≤ S / (4 * R))).congr fun t ht ↦ ?_
    dsimp only; rw [smul_eq_mul, chord_kirchhoffGain_eq hconn p q ht]
    have hden : 1 + R * t ≠ 0 := by have : (0 : ℝ) ≤ t := ht; nlinarith
    change S / (4 * R) * (1 + -(1 + t * R)⁻¹) = t * S / (4 * (1 + t * R))
    rw [mul_comm t R]; field_simp [hR.ne', hden]; ring

/-- `w ↦ K_f(L_{p, q}(w))` is strictly decreasing on `[0, ∞)` when `p ≠ q`
(`thm:R_Kf_quant` (iii)). -/
theorem strictAntiOn_chord_kirchhoffIndex {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {p q : Fin n} (hpq : p ≠ q) :
    StrictAntiOn (fun w ↦ kirchhoffIndex (chordLaplacian N.laplacianMatrix p q w)) (Set.Ici 0) :=
  fun _ hw₁ _ hw₂ hlt ↦ by
    dsimp only; rw [chord_kirchhoffIndex_eq, chord_kirchhoffIndex_eq]
    exact sub_lt_sub_left (strictMonoOn_kirchhoffGain hconn hpq hw₁ hw₂ hlt) _

end QuantitativeWeight

/-! ### 4. Optimal Chord Selection and Non-Monotonicity Witness (`cor:selection_RK`) -/

section OptimalSelection

variable {n : ℕ}

private lemma endpointResReduction_mono_aux {w₁ w₂ R₁ R₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂)
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    w₁ * R₁ ^ 2 / (1 + w₁ * R₁) ≤ w₂ * R₂ ^ 2 / (1 + w₂ * R₂) := by
  have hd1 : 0 < 1 + w₁ * R₁ := by nlinarith
  have hd2 : 0 < 1 + w₂ * R₂ := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have h1 : w₂ * R₂ ^ 2 * (1 + w₁ * R₁) - w₁ * R₁ ^ 2 * (1 + w₂ * R₂) =
      (w₂ - w₁) * R₂ ^ 2 + w₁ * (R₂ - R₁) * (R₂ + R₁ + w₂ * R₁ * R₂) := by ring
  have hw₂ : 0 ≤ w₂ := hw₁.trans hw; have hR₂ : 0 ≤ R₂ := hR₁.trans hR
  have hsw : 0 ≤ w₂ - w₁ := sub_nonneg.mpr hw; have hsR : 0 ≤ R₂ - R₁ := sub_nonneg.mpr hR
  linarith [show 0 ≤ (w₂ - w₁) * R₂ ^ 2 + w₁ * (R₂ - R₁) * (R₂ + R₁ + w₂ * R₁ * R₂) by
    positivity]

private lemma endpointResReduction_strictMono_R {w R₁ R₂ : ℝ} (hw : 0 < w)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    w * R₁ ^ 2 / (1 + w * R₁) < w * R₂ ^ 2 / (1 + w * R₂) := by
  have hd1 : 0 < 1 + w * R₁ := by nlinarith
  have hd2 : 0 < 1 + w * R₂ := by nlinarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have h1 : w * R₂ ^ 2 * (1 + w * R₁) - w * R₁ ^ 2 * (1 + w * R₂) =
      w * (R₂ - R₁) * (R₂ + R₁ + w * R₁ * R₂) := by ring
  have hR₂ : 0 < R₂ := lt_of_le_of_lt hR₁ hR; have hsR : 0 < R₂ - R₁ := sub_pos.mpr hR
  linarith [show 0 < w * (R₂ - R₁) * (R₂ + R₁ + w * R₁ * R₂) by positivity]

/-- **Optimal chord for endpoint resistance reduction (`cor:selection_RK` (i))**:
if `eStar ∈ admissibleChords n` maximizes `effResSym2 L` over `admissibleChords n`, then
`(eStar, wHat)` maximizes `endpointResReductionSym2 L` over `admissibleChords n × [0, wHat]`. -/
theorem cor_selection_endpointResReduction {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {wHat : ℝ} (hwHat : 0 ≤ wHat) {eStar : Sym2 (Fin n)}
    (hmax : ∀ e ∈ admissibleChords n,
      effResSym2 N.laplacianMatrix e ≤ effResSym2 N.laplacianMatrix eStar)
    {e : Sym2 (Fin n)} (he : e ∈ admissibleChords n) {w : ℝ} (hw : w ∈ Set.Icc 0 wHat) :
    endpointResReductionSym2 N.laplacianMatrix w e ≤
      endpointResReductionSym2 N.laplacianMatrix wHat eStar := by
  induction e using Sym2.ind with | _ p q =>
  induction eStar using Sym2.ind with | _ pStar qStar =>
  simp only [endpointResReductionSym2_mk]
  rw [endpointResReduction_eq hconn p q hw.1, endpointResReduction_eq hconn pStar qStar hwHat]
  exact endpointResReduction_mono_aux hw.1 hw.2 (effRes_nonneg N.posSemidef_laplacianMatrix p q)
    (by simpa only [effResSym2_mk] using hmax s(p, q) he)

/-- When `0 < wHat`, maximizing `endpointResReductionSym2 L wHat` over `admissibleChords n` is
equivalent to maximizing `effResSym2 L` (`cor:selection_RK` (i)). -/
theorem cor_selection_endpointResReduction_iff {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {wHat : ℝ} (hwHat : 0 < wHat) {eStar : Sym2 (Fin n)} :
    (∀ e ∈ admissibleChords n,
        effResSym2 N.laplacianMatrix e ≤ effResSym2 N.laplacianMatrix eStar) ↔
      (∀ e ∈ admissibleChords n, ∀ w ∈ Set.Icc 0 wHat,
        endpointResReductionSym2 N.laplacianMatrix w e ≤
          endpointResReductionSym2 N.laplacianMatrix wHat eStar) := by
  refine ⟨fun hmax e he w hw ↦ cor_selection_endpointResReduction hconn hwHat.le hmax he hw,
    fun hmax e he ↦ ?_⟩
  by_contra hlt; rw [not_le] at hlt
  have hcmp := hmax e he wHat ⟨hwHat.le, le_rfl⟩
  induction e using Sym2.ind with | _ p q =>
  induction eStar using Sym2.ind with | _ pStar qStar =>
  simp only [endpointResReductionSym2_mk, effResSym2_mk] at hlt hcmp
  rw [endpointResReduction_eq hconn p q hwHat.le,
    endpointResReduction_eq hconn pStar qStar hwHat.le] at hcmp
  linarith [endpointResReduction_strictMono_R hwHat
    (effRes_nonneg N.posSemidef_laplacianMatrix pStar qStar) hlt]

/-- Existence of a maximizer for `endpointResReductionSym2` over `admissibleChords n × [0, wHat]`
for `4 ≤ n` (`cor:selection_RK` (i)). -/
theorem exists_optimal_endpointResReduction (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {wHat : ℝ} (hwHat : 0 ≤ wHat) :
    ∃ eStar ∈ admissibleChords n,
      (∀ e ∈ admissibleChords n,
        effResSym2 N.laplacianMatrix e ≤ effResSym2 N.laplacianMatrix eStar) ∧
      (∀ e ∈ admissibleChords n, ∀ w ∈ Set.Icc 0 wHat,
        endpointResReductionSym2 N.laplacianMatrix w e ≤
          endpointResReductionSym2 N.laplacianMatrix wHat eStar) := by
  obtain ⟨eStar, heStar, hmax⟩ := Finset.exists_max_image (admissibleChords n)
    (effResSym2 N.laplacianMatrix) (admissibleChords_nonempty hn)
  exact ⟨eStar, heStar, hmax, fun e he w hw ↦
    cor_selection_endpointResReduction hconn hwHat hmax he hw⟩

/-- **Optimal chord for Kirchhoff index and network coherence (`cor:selection_RK` (ii))**:
for `4 ≤ n` and `wHat ≥ 0`, there exists `eStar = s(pStar, qStar) ∈ admissibleChords n` such that
`(eStar, wHat)` maximizes `kirchhoffGainSym2 L` and simultaneously minimizes `kirchhoffIndex` and
`networkCoherence` over `admissibleChords n × [0, wHat]`. -/
theorem cor_selection_kirchhoff (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {wHat : ℝ} (hwHat : 0 ≤ wHat) :
    ∃ pStar qStar : Fin n, s(pStar, qStar) ∈ admissibleChords n ∧
      (∀ e ∈ admissibleChords n, ∀ w ∈ Set.Icc 0 wHat,
        kirchhoffGainSym2 N.laplacianMatrix w e ≤
          kirchhoffGainSym2 N.laplacianMatrix wHat s(pStar, qStar)) ∧
      (∀ p q : Fin n, s(p, q) ∈ admissibleChords n → ∀ w ∈ Set.Icc 0 wHat,
        kirchhoffIndex (chordLaplacian N.laplacianMatrix pStar qStar wHat) ≤
          kirchhoffIndex (chordLaplacian N.laplacianMatrix p q w)) ∧
      (∀ (σ : ℝ) (p q : Fin n), s(p, q) ∈ admissibleChords n → ∀ w ∈ Set.Icc 0 wHat,
        networkCoherence σ (chordLaplacian N.laplacianMatrix pStar qStar wHat) ≤
          networkCoherence σ (chordLaplacian N.laplacianMatrix p q w)) := by
  obtain ⟨eStar, heStar, hmax⟩ := Finset.exists_max_image (admissibleChords n)
    (kirchhoffGainSym2 N.laplacianMatrix wHat) (admissibleChords_nonempty hn)
  induction eStar using Sym2.ind with | _ pStar qStar =>
  have hgain : ∀ e ∈ admissibleChords n, ∀ w ∈ Set.Icc 0 wHat,
      kirchhoffGainSym2 N.laplacianMatrix w e ≤
        kirchhoffGainSym2 N.laplacianMatrix wHat s(pStar, qStar) := fun e he w hw ↦ by
    induction e using Sym2.ind with | _ p q =>
    have hne : p ≠ q := (mem_admissibleChords_mk_iff.mp he).1
    have hwle : kirchhoffGain N.laplacianMatrix p q w ≤
        kirchhoffGain N.laplacianMatrix p q wHat := by
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_kirchhoffGain hconn hne hw.1 hwHat hlt).le
    exact hwle.trans (hmax s(p, q) he)
  have hkf : ∀ p q : Fin n, s(p, q) ∈ admissibleChords n → ∀ w ∈ Set.Icc 0 wHat,
      kirchhoffIndex (chordLaplacian N.laplacianMatrix pStar qStar wHat) ≤
        kirchhoffIndex (chordLaplacian N.laplacianMatrix p q w) := fun p q hpq w hw ↦ by
    rw [chord_kirchhoffIndex_eq, chord_kirchhoffIndex_eq]
    exact sub_le_sub_left (by simpa only [kirchhoffGainSym2_mk] using hgain s(p, q) hpq w hw) _
  refine ⟨pStar, qStar, heStar, hgain, hkf, fun σ p q hpq w hw ↦ ?_⟩
  rw [networkCoherence_def, networkCoherence_def]
  exact mul_le_mul_of_nonneg_left (hkf p q hpq w hw) (by positivity)

/-- **Denominator obstruction witness on `Fin 6` (`cor:selection_RK` (ii), line 448)**:
on the 6-cycle with conductances `c = ![1, 1, 1, 10, 1, 10]` and budget `wHat = 10`, chord `(0, 2)`
has a strictly larger numerator square-sum than `(0, 3)`, yet chord `(0, 3)` achieves a strictly
larger Kirchhoff-index improvement `ℐ_{0, 3}(10) > ℐ_{0, 2}(10)`. -/
theorem fin6_kirchhoffGain_numerator_reversal :
    let c : Fin 6 → ℝ := ![1, 1, 1, 10, 1, 10]
    let hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
    let L := (weightedCycleNetwork (by omega : 3 ≤ 6) c hc).laplacianMatrix
    s((0 : Fin 6), 2) ∈ admissibleChords 6 ∧ s((0 : Fin 6), 3) ∈ admissibleChords 6 ∧
      (∑ u : Fin 6, ∑ v : Fin 6,
        if u < v then (effRes L u 3 + effRes L v 0 - effRes L u 0 - effRes L v 3) ^ 2 else 0) <
      (∑ u : Fin 6, ∑ v : Fin 6,
        if u < v then (effRes L u 2 + effRes L v 0 - effRes L u 0 - effRes L v 2) ^ 2 else 0) ∧
      kirchhoffGain L 0 2 10 < kirchhoffGain L 0 3 10 := by
  intro c hc L
  have hconn := weightedCycleNetwork_connected (by omega : 3 ≤ 6) c hc
  have h02 : s((0 : Fin 6), 2) ∈ admissibleChords 6 := by rw [mem_admissibleChords_dist_iff]; decide
  have h03 : s((0 : Fin 6), 3) ∈ admissibleChords 6 := by rw [mem_admissibleChords_dist_iff]; decide
  have hT : totalRes c = 21 / 5 := by
    rw [totalRes_def, Fin.sum_univ_six]; simp only [edgeRes_def, c]; norm_num
  have hd_eval : ∀ u v : Fin 6, directedArcRes c u v =
      if u < v then ∑ s : Fin 6, if u ≤ s ∧ s < v then (c s)⁻¹ else 0
      else if u = v then 0
      else (∑ s : Fin 6, if u ≤ s then (c s)⁻¹ else 0) +
        ∑ s : Fin 6, if s < v then (c s)⁻¹ else 0 := fun u v ↦ by
    simp only [directedArcRes_def, edgeRes_def]; split_ifs
    · rw [← Finset.sum_filter]; congr 1; ext s; simp
    · rfl
    · congr 1 <;> rw [← Finset.sum_filter] <;> congr 1 <;> ext s <;> simp
  have hR_eval : ∀ u v : Fin 6,
      effRes L u v = directedArcRes c u v * directedArcRes c v u / (21 / 5) := fun u v ↦ by
    rw [← hT]; exact weightedCycle_effRes_eq (by omega : 3 ≤ 6) c hc u v
  have hss2 : (∑ u : Fin 6, ∑ v : Fin 6,
      if u < v then (effRes L u 2 + effRes L v 0 - effRes L u 0 - effRes L v 2) ^ 2 else 0) =
      2636 / 147 := by simp_rw [hR_eval, hd_eval, Fin.sum_univ_six]; simp [c]; norm_num
  have hss3 : (∑ u : Fin 6, ∑ v : Fin 6,
      if u < v then (effRes L u 3 + effRes L v 0 - effRes L u 0 - effRes L v 3) ^ 2 else 0) =
      780 / 49 := by simp_rw [hR_eval, hd_eval, Fin.sum_univ_six]; simp [c]; norm_num
  have hR02 : effRes L 0 2 = 22 / 21 := by
    rw [hR_eval, hd_eval, hd_eval]; simp [Fin.sum_univ_six, c]; norm_num
  have hR03 : effRes L 0 3 = 6 / 7 := by
    rw [hR_eval, hd_eval, hd_eval]; simp [Fin.sum_univ_six, c]; norm_num
  have hg2 : kirchhoffGain L 0 2 10 = 6590 / 1687 := by
    rw [chord_kirchhoffGain_eq hconn 0 2 (by norm_num), hss2, hR02]; norm_num
  have hg3 : kirchhoffGain L 0 3 10 = 1950 / 469 := by
    rw [chord_kirchhoffGain_eq hconn 0 3 (by norm_num), hss3, hR03]; norm_num
  exact ⟨h02, h03, by rw [hss3, hss2]; norm_num, by rw [hg2, hg3]; norm_num⟩

end OptimalSelection

/-! ### 5. Budget Saturation (`remark:budget`) -/

section BudgetSaturation

variable {n : ℕ}

/-- Loewner monotonicity of ascending eigenvalues `eigInc` for Hermitian matrices on `Fin n`. -/
theorem eigInc_le_of_le {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hle : A ≤ B) (k : ℕ) : eigInc A k ≤ eigInc B k := by
  by_cases hk : k < n
  · rw [eigInc_eq_eigenvaluesInc hA hk, eigInc_eq_eigenvaluesInc hB hk]
    set j : Fin (Fintype.card (Fin n)) := ⟨k, by rw [Fintype.card_fin]; exact hk⟩
    rw [hA.eigenvaluesInc_eq_minMaxFunctional j, hB.eigenvaluesInc_eq_minMaxFunctional j,
      ← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
      (by simpa only [finrank_top, Module.finrank_pi, Fintype.card_fin] using
        Nat.succ_le_of_lt j.isLt)
      (fun x _ hx0 ↦ ?_) (hA.bddBelow_rayleighQuotient ⊤) (hB.bddAbove_rayleighQuotient ⊤)
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    have hpos : 0 < x ⬝ᵥ x := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx0
      have hsum : 0 < ∑ v : Fin n, x v ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
      simpa [dotProduct, sq] using hsum
    have hquad : x ⬝ᵥ A.mulVec x ≤ x ⬝ᵥ B.mulVec x := by
      have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hpsd
    exact div_le_div_of_nonneg_right hquad hpos.le
  · rw [eigInc_of_ge A (by omega), eigInc_of_ge B (by omega)]

/-- Algebraic connectivity of `chordLaplacian L p q w` is monotone nondecreasing in `w`
(`remark:budget`). -/
theorem algConn_chordLaplacian_mono {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (p q : Fin n) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    algConn (chordLaplacian L p q w₁) ≤ algConn (chordLaplacian L p q w₂) := by
  rw [algConn_def, algConn_def]
  exact eigInc_le_of_le (isHermitian_chordLaplacian hL p q w₁)
    (isHermitian_chordLaplacian hL p q w₂) (chordLaplacian_mono L p q hw) 1

/-- Kirchhoff-index gain `kirchhoffGain N.laplacianMatrix p q w` is monotone nondecreasing in
`w ≥ 0` (`remark:budget`). -/
theorem kirchhoffGain_mono_weight {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    kirchhoffGain N.laplacianMatrix p q w₁ ≤ kirchhoffGain N.laplacianMatrix p q w₂ := by
  by_cases hpq : p = q
  · subst hpq; simp
  · rcases eq_or_lt_of_le hw with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_kirchhoffGain hconn hpq hw₁ (hw₁.trans hw) hlt).le

/-- **Budget saturation (`remark:budget`)**: for any chord `{p, q}` and `0 ≤ w ≤ wHat`, full budget
`wHat` simultaneously maximizes algebraic connectivity, `deltaGain`, and `kirchhoffGain`. -/
theorem chord_budget_saturation {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w wHat : ℝ} (hw : 0 ≤ w) (hw_le : w ≤ wHat) :
    algConn (chordLaplacian N.laplacianMatrix p q w) ≤
        algConn (chordLaplacian N.laplacianMatrix p q wHat) ∧
      deltaGain N.laplacianMatrix p q w ≤ deltaGain N.laplacianMatrix p q wHat ∧
      kirchhoffGain N.laplacianMatrix p q w ≤ kirchhoffGain N.laplacianMatrix p q wHat := by
  have halg := algConn_chordLaplacian_mono N.isHermitian_laplacianMatrix p q hw_le
  refine ⟨halg, ?_, kirchhoffGain_mono_weight hconn p q hw hw_le⟩
  rw [deltaGain_def, deltaGain_def]; exact sub_le_sub_right halg _

end BudgetSaturation

/-! ### 6. Uniform Cycle with One Chord -/

section UniformCycle

variable {n : ℕ}

/-- Cyclic graph distance `min |p - q| (n - |p - q|)` between vertices `p` and `q` on `Fin n`. -/
def cycleDist (p q : Fin n) : ℕ :=
  min (Int.natAbs ((p : ℤ) - q)) (n - Int.natAbs ((p : ℤ) - q))
theorem cycleDist_def (p q : Fin n) :
    cycleDist p q = min (Int.natAbs ((p : ℤ) - q)) (n - Int.natAbs ((p : ℤ) - q)) := rfl
@[simp, grind =] theorem cycleDist_self (p : Fin n) : cycleDist p p = 0 := by simp [cycleDist_def]
/-- `cycleDist` is symmetric in `p` and `q`. -/
theorem cycleDist_symm (p q : Fin n) : cycleDist p q = cycleDist q p := by
  rw [cycleDist_def, cycleDist_def, show Int.natAbs ((p : ℤ) - q) = Int.natAbs ((q : ℤ) - p) by
    rw [← Int.natAbs_neg, neg_sub]]
/-- On any cycle, `cycleDist p q ≤ n / 2`. -/
theorem cycleDist_le_half (p q : Fin n) : cycleDist p q ≤ n / 2 := by
  rw [cycleDist_def]
  have ha : Int.natAbs ((p : ℤ) - q) < n := by have := p.isLt; have := q.isLt; omega
  omega
/-- Membership in `admissibleChords n` in terms of `cycleDist`. -/
theorem mem_admissibleChords_iff_two_le_cycleDist (p q : Fin n) :
    s(p, q) ∈ admissibleChords n ↔ 2 ≤ cycleDist p q := mem_admissibleChords_dist_iff p q
/-- Unordered-pair lift of `cycleDist` to `Sym2 (Fin n)`. -/
def cycleDistSym2 : Sym2 (Fin n) → ℕ := Sym2.lift ⟨cycleDist, cycleDist_symm⟩
theorem cycleDistSym2_def (e : Sym2 (Fin n)) :
    cycleDistSym2 e = Sym2.lift ⟨cycleDist, cycleDist_symm⟩ e := rfl
@[simp, grind =] theorem cycleDistSym2_mk (p q : Fin n) :
    cycleDistSym2 s(p, q) = cycleDist p q := rfl

private lemma uniform_directedArcRes [NeZero n] (c₀ : ℝ) (a b : Fin n) :
    directedArcRes (fun _ ↦ c₀) a b = ((b - a).val : ℝ) * c₀⁻¹ := by
  have hsum_c : ∀ s : Finset (Fin n), ∑ _i ∈ s, edgeRes (fun _ : Fin n ↦ c₀) _i =
      (s.card : ℝ) * c₀⁻¹ := fun s ↦ by simp [edgeRes_def]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hbij : (Finset.Ico a b).card = (Finset.Ico a.val b.val).card :=
      Finset.card_bij (fun s _ ↦ s.val)
        (fun s hs ↦ by simpa only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] using hs)
        (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
          rw [Finset.mem_Ico] at hk; exact ⟨⟨k, lt_trans hk.2 b.isLt⟩, Finset.mem_Ico.mpr hk, rfl⟩
    rw [directedArcRes_of_lt _ hab, hsum_c, hbij, Nat.card_Ico, Fin.sub_val_of_le hab.le]
  · simp
  · have h1 : (Finset.Ici a).card = n - a.val := by
      have hbij : (Finset.Ici a).card = (Finset.Ico a.val n).card :=
        Finset.card_bij (fun s _ ↦ s.val)
          (fun s hs ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_Ici.mp hs), s.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
            rw [Finset.mem_Ico] at hk; exact ⟨⟨k, hk.2⟩, Finset.mem_Ici.mpr hk.1, rfl⟩
      rw [hbij, Nat.card_Ico]
    have h2 : (Finset.Iio b).card = b.val := by
      have hbij : (Finset.Iio b).card = (Finset.Ico 0 b.val).card :=
        Finset.card_bij (fun s _ ↦ s.val)
          (fun s hs ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, Fin.lt_def.mp (Finset.mem_Iio.mp hs)⟩)
          (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact ⟨⟨k, lt_trans hk.2 b.isLt⟩, Finset.mem_Iio.mpr hk.2, rfl⟩
      rw [hbij, Nat.card_Ico, Nat.sub_zero]
    have hsub : (b - a).val = n - a.val + b.val := by
      have := Fin.coe_sub_iff_lt.mpr hba; omega
    rw [directedArcRes_of_gt _ hba, hsum_c, hsum_c, h1, h2, hsub, Nat.cast_add]; ring

private lemma uniform_totalRes (c₀ : ℝ) : totalRes (fun _ : Fin n ↦ c₀) = (n : ℝ) * c₀⁻¹ := by
  simp [totalRes_def, edgeRes_def]

private lemma cycleDist_mul_sub_eq [NeZero n] {p q : Fin n} (hpq : p ≠ q) :
    (q - p).val + (p - q).val = n ∧ 0 < (q - p).val ∧ 0 < (p - q).val ∧
      cycleDist p q * (n - cycleDist p q) = (q - p).val * (p - q).val := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hd1_pos : 0 < (q - p).val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
  have hd2_val : (p - q).val = n - (q - p).val := by
    rw [← neg_sub q p, Fin.val_neg]; simp [hne]
  have hd2_pos : 0 < (p - q).val := by have := (q - p).isLt; omega
  have hsum : (q - p).val + (p - q).val = n := by have := (q - p).isLt; omega
  have hmin : cycleDist p q = min (q - p).val (p - q).val := by
    rw [cycleDist_def]
    rcases le_or_gt p q with hpq_le | hqp_lt
    · have habs : Int.natAbs ((p : ℤ) - q) = q.val - p.val := by rw [Fin.le_def] at hpq_le; omega
      rw [habs, ← Fin.sub_val_of_le hpq_le, hd2_val]
    · have habs : Int.natAbs ((p : ℤ) - q) = p.val - q.val := by rw [Fin.lt_def] at hqp_lt; omega
      rw [habs, ← Fin.sub_val_of_le hqp_lt.le, show n - (p - q).val = (q - p).val by omega,
        min_comm]
  refine ⟨hsum, hd1_pos, hd2_pos, ?_⟩; rw [hmin]
  rcases le_total (q - p).val (p - q).val with hle | hge
  · rw [min_eq_left hle, show n - (q - p).val = (p - q).val by omega]
  · rw [min_eq_right hge, show n - (p - q).val = (q - p).val by omega, mul_comm]

/-- Effective resistance on a uniform cycle of conductance `c₀ > 0`:
`R_{p, q} = d * (n - d) / (c₀ * n)` where `d = cycleDist p q`. -/
theorem uniformCycle_effRes_eq (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) (p q : Fin n) :
    effRes (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix p q =
      ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) / (c₀ * (n : ℝ)) := by
  by_cases hpq : p = q
  · subst hpq; simp
  · have _ : NeZero n := ⟨by omega⟩
    have ⟨_, _, _, hmul⟩ := cycleDist_mul_sub_eq hpq
    rw [weightedCycle_effRes_eq, uniform_directedArcRes, uniform_directedArcRes,
      uniform_totalRes, hmul, Nat.cast_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hc₀.ne', hn_ne]

/-- Endpoint resistance reduction on a uniform cycle of conductance `c₀ > 0`:
`ΔR_{p, q}(w) = w * (d * (n - d))² / (c₀ * n * (c₀ * n + w * d * (n - d)))`. -/
theorem uniformCycle_endpointResReduction_eq (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    endpointResReduction (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p q w =
      w * ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) ^ 2 /
        (c₀ * (n : ℝ) *
          (c₀ * (n : ℝ) + w * ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ))) := by
  have hconn := weightedCycleNetwork_connected hn (fun _ ↦ c₀) (fun _ ↦ hc₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < c₀ * (n : ℝ) + w * ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) := by
    positivity
  rw [endpointResReduction_eq hconn p q hw, uniformCycle_effRes_eq hn hc₀ p q]
  field_simp [hc₀.ne', hn_pos.ne', hden.ne']

private lemma sum_range_id_real (m : ℕ) :
    2 * ∑ k ∈ Finset.range (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

private lemma sum_range_sq_real (m : ℕ) :
    6 * ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

private lemma sum_uniform_psi_pow (d₁ d₂ : ℕ) (hd₂ : 0 < d₂) {p : ℕ} (hp : p ≠ 0) :
    let ψ : ℕ → ℝ := fun k ↦
      if k ≤ d₁ then (d₂ : ℝ) * ((d₁ - k : ℕ) : ℝ) else (d₁ : ℝ) * ((k - d₁ : ℕ) : ℝ)
    ∑ k ∈ Finset.range (d₁ + d₂), ψ k ^ p =
      (d₂ : ℝ) ^ p * ∑ k ∈ Finset.range (d₁ + 1), (k : ℝ) ^ p +
        (d₁ : ℝ) ^ p * ∑ k ∈ Finset.range ((d₂ - 1) + 1), (k : ℝ) ^ p := by
  intro ψ
  have ha : ∑ k ∈ Finset.range d₁, ψ k ^ p =
      (d₂ : ℝ) ^ p * ∑ k ∈ Finset.range (d₁ + 1), (k : ℝ) ^ p := by
    calc ∑ k ∈ Finset.range d₁, ψ k ^ p =
          (d₂ : ℝ) ^ p * ∑ k ∈ Finset.range d₁, ((d₁ - k : ℕ) : ℝ) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
            simp [ψ, (Finset.mem_range.mp hk).le, mul_pow]
      _ = (d₂ : ℝ) ^ p * ∑ k ∈ Finset.range (d₁ + 1), (k : ℝ) ^ p := by
          congr 1; rw [← Finset.sum_range_reflect (fun k : ℕ ↦ (k : ℝ) ^ p) (d₁ + 1),
            Finset.sum_range_succ]; simp [hp]
  have hb : ∑ k ∈ Finset.range d₂, ψ (d₁ + k) ^ p =
      (d₁ : ℝ) ^ p * ∑ k ∈ Finset.range ((d₂ - 1) + 1), (k : ℝ) ^ p := by
    rw [Nat.sub_add_cancel hd₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [ψ, hp]
    · simp only [ψ, show ¬ (d₁ + k ≤ d₁) by omega, ↓reduceIte, Nat.add_sub_cancel_left, mul_pow]
  rw [Finset.sum_range_add, ha, hb]

private lemma uniformCycle_dotProduct_sq [NeZero n] (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {p q : Fin n} (hpq : p ≠ q) :
    let L := (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
    unitDemand p q ⬝ᵥ (L.hermitianPseudoInverse ^ 2).mulVec (unitDemand p q) =
      ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) *
        (((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) + 2) / (12 * c₀ ^ 2 * (n : ℝ)) := by
  set N := weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)
  have hconn := weightedCycleNetwork_connected hn (fun _ ↦ c₀) (fun _ ↦ hc₀)
  have ⟨hsum_d, _, hd2_pos, hmul_d⟩ := cycleDist_mul_sub_eq hpq
  set d₁ := (q - p).val; set d₂ := (p - q).val
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_real : (d₁ : ℝ) + (d₂ : ℝ) = (n : ℝ) := by exact_mod_cast hsum_d
  set φ := weightedCyclePotential (fun _ ↦ c₀) p q
  set g := N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand p q)
  obtain ⟨C, hC⟩ := (N.isUnitPotential_hermitianPseudoInverse_mulVec
    (hconn.preconnected p q)).exists_add_const_of_connected hconn
    (weightedCyclePotential_isUnitPotential hn (fun _ ↦ c₀) (fun _ ↦ hc₀) hpq)
  change ∀ x : Fin n, g x = φ x + C at hC
  have hg_sum : ∑ x : Fin n, g x = 0 := by
    have h0 := congrFun (congrArg (· *ᵥ unitDemand p q)
      N.allOnes_mul_hermitianPseudoInverse_laplacianMatrix) ⟨0, by omega⟩
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply, allOnesMatrix_mulVec] at h0
    exact h0
  have hC_eq : C = -(n : ℝ)⁻¹ * ∑ x : Fin n, φ x := by
    have hs : ∑ x : Fin n, (φ x + C) = 0 := by simpa only [← hC] using hg_sum
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hC' : (n : ℝ) * C = -∑ x : Fin n, φ x := by linarith
    have h2 := congrArg ((n : ℝ)⁻¹ * ·) hC'
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h2; linarith
  have hgg_phi : g ⬝ᵥ g = (∑ x : Fin n, φ x ^ 2) - (n : ℝ)⁻¹ * (∑ x : Fin n, φ x) ^ 2 := by
    have h1 : g ⬝ᵥ g = ∑ x : Fin n, (φ x + C) ^ 2 := by
      simp only [dotProduct, ← sq]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hC x]
    rw [h1]; simp_rw [show ∀ x : Fin n, (φ x + C) ^ 2 = φ x ^ 2 + 2 * C * φ x + C ^ 2 by
      intro _; ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hC_eq]
    field_simp [hn_pos.ne']; ring
  set ψ : ℕ → ℝ := fun k ↦
    if k ≤ d₁ then (d₂ : ℝ) * ((d₁ - k : ℕ) : ℝ) else (d₁ : ℝ) * ((k - d₁ : ℕ) : ℝ)
  have hφ_shift : ∀ m : Fin n, φ (p + m) = (c₀ * (n : ℝ))⁻¹ * ψ m.val := fun m ↦ by
    dsimp only [φ, weightedCyclePotential]
    rw [uniform_directedArcRes, uniform_directedArcRes, uniform_directedArcRes,
      uniform_directedArcRes, uniform_totalRes, show p + m - p = m by abel]
    split_ifs with hm
    · have hqm : (q - (p + m)).val = d₁ - m.val := by
        rw [show q - (p + m) = (q - p) - m by abel, Fin.sub_val_of_le (Fin.le_def.mpr hm)]
      have hm' : m.val ≤ d₁ := hm
      simp only [ψ, hm', ↓reduceIte, hqm]; dsimp only [d₂]; field_simp [hc₀.ne', hn_pos.ne']
    · have hmq : (p + m - q).val = m.val - d₁ := by
        rw [show p + m - q = m - (q - p) by abel,
          Fin.sub_val_of_le (Fin.le_def.mpr (le_of_not_ge hm))]
      have hm' : ¬ (m.val ≤ d₁) := hm
      simp only [ψ, hm', ↓reduceIte, hmq]; dsimp only [d₁]; field_simp [hc₀.ne', hn_pos.ne']
  have hS1_eq : ∑ x : Fin n, φ x = (c₀ * (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ψ k := by
    rw [← Equiv.sum_comp (Equiv.addLeft p) φ, Finset.mul_sum]
    exact Finset.sum_bij (fun m _ ↦ m.val) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      fun m _ ↦ by change φ (p + m) = _; exact hφ_shift m
  have hS2_eq : ∑ x : Fin n, φ x ^ 2 = ((c₀ * (n : ℝ))⁻¹) ^ 2 * ∑ k ∈ Finset.range n, ψ k ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addLeft p) (fun x ↦ φ x ^ 2), Finset.mul_sum]
    exact Finset.sum_bij (fun m _ ↦ m.val) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      fun m _ ↦ by change φ (p + m) ^ 2 = _; rw [hφ_shift m]; ring
  have hsum_ψ1 : ∑ k ∈ Finset.range n, ψ k = (d₁ : ℝ) * (d₂ : ℝ) * (n : ℝ) / 2 := by
    have hpow := sum_uniform_psi_pow d₁ d₂ hd2_pos (by omega : 1 ≠ 0)
    simp only [pow_one, hsum_d] at hpow
    have h2 : 2 * ∑ k ∈ Finset.range n, ψ k = (d₁ : ℝ) * (d₂ : ℝ) * (n : ℝ) := by
      rw [hpow, mul_add, ← mul_assoc (2 : ℝ) (d₂ : ℝ), mul_comm (2 : ℝ) (d₂ : ℝ),
        mul_assoc (d₂ : ℝ) 2, sum_range_id_real, ← mul_assoc (2 : ℝ) (d₁ : ℝ),
        mul_comm (2 : ℝ) (d₁ : ℝ), mul_assoc (d₁ : ℝ) 2, sum_range_id_real,
        Nat.cast_sub hd2_pos, ← hsum_real]; ring
    linarith
  have hsum_ψ2 : ∑ k ∈ Finset.range n, ψ k ^ 2 =
      (d₁ : ℝ) * (d₂ : ℝ) * ((d₂ : ℝ) * ((d₁ : ℝ) + 1) * (2 * (d₁ : ℝ) + 1) +
        (d₁ : ℝ) * ((d₂ : ℝ) - 1) * (2 * (d₂ : ℝ) - 1)) / 6 := by
    have hpow := sum_uniform_psi_pow d₁ d₂ hd2_pos (by omega : 2 ≠ 0)
    rw [hsum_d] at hpow
    have h6 : 6 * ∑ k ∈ Finset.range n, ψ k ^ 2 =
        (d₁ : ℝ) * (d₂ : ℝ) * ((d₂ : ℝ) * ((d₁ : ℝ) + 1) * (2 * (d₁ : ℝ) + 1) +
          (d₁ : ℝ) * ((d₂ : ℝ) - 1) * (2 * (d₂ : ℝ) - 1)) := by
      rw [hpow, mul_add, ← mul_assoc (6 : ℝ) ((d₂ : ℝ) ^ 2), mul_comm (6 : ℝ) ((d₂ : ℝ) ^ 2),
        mul_assoc ((d₂ : ℝ) ^ 2) 6, sum_range_sq_real, ← mul_assoc (6 : ℝ) ((d₁ : ℝ) ^ 2),
        mul_comm (6 : ℝ) ((d₁ : ℝ) ^ 2), mul_assoc ((d₁ : ℝ) ^ 2) 6, sum_range_sq_real,
        Nat.cast_sub hd2_pos]; ring
    linarith
  have hmul_cast : ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast hmul_d
  dsimp only; rw [← dotProduct_hermitianPseudoInverse_sq, hgg_phi, hS1_eq, hS2_eq, hsum_ψ1,
    hsum_ψ2, hmul_cast]
  field_simp [hc₀.ne', hn_pos.ne']; rw [← hsum_real]; ring

/-- **Closed-form Kirchhoff-index improvement on a uniform cycle**: for conductance `c₀ > 0`,
`3 ≤ n`, `w ≥ 0`, and `d = cycleDist p q`, `ℐ_{p, q}(w)` equals
`w * n * d * (n - d) * (d * (n - d) + 2) / (12 * c₀ * (c₀ * n + w * d * (n - d)))`. -/
theorem uniformCycle_kirchhoffGain_eq (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    kirchhoffGain (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix p q w =
      w * (n : ℝ) * ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) *
        (((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) + 2) /
        (12 * c₀ * (c₀ * (n : ℝ) + w * ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ))) := by
  by_cases hpq : p = q
  · subst hpq; simp
  · have _ : NeZero n := ⟨by omega⟩
    have hconn := weightedCycleNetwork_connected hn (fun _ ↦ c₀) (fun _ ↦ hc₀)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < c₀ * (n : ℝ) + w * ((cycleDist p q * (n - cycleDist p q) : ℕ) : ℝ) := by
      positivity
    rw [kirchhoffGain_eq_fast hconn p q hw, uniformCycle_dotProduct_sq hn hc₀ hpq,
      uniformCycle_effRes_eq hn hc₀ p q]
    field_simp [hc₀.ne', hn_pos.ne', hden.ne']

private lemma cycleDist_prod_strictMono {d₁ d₂ : ℕ} (hd : d₁ < d₂) (hd2 : d₂ ≤ n / 2) :
    d₁ * (n - d₁) < d₂ * (n - d₂) := by
  have hlt : d₁ + d₂ < n := by omega
  have h1 : (d₁ : ℤ) * ((n : ℤ) - d₁) < (d₂ : ℤ) * ((n : ℤ) - d₂) := by nlinarith
  zify; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; exact h1

/-- Strict monotonicity of `kirchhoffGain` on a uniform cycle with respect to graph distance
`cycleDist`. -/
theorem uniformCycle_kirchhoffGain_strictMono_dist (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : ℝ} (hw : 0 < w) {p₁ q₁ p₂ q₂ : Fin n} (hd : cycleDist p₁ q₁ < cycleDist p₂ q₂) :
    kirchhoffGain (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₁ q₁ w <
      kirchhoffGain (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₂ q₂ w := by
  rw [uniformCycle_kirchhoffGain_eq hn hc₀ p₁ q₁ hw.le,
    uniformCycle_kirchhoffGain_eq hn hc₀ p₂ q₂ hw.le]
  set x₁ : ℝ := ((cycleDist p₁ q₁ * (n - cycleDist p₁ q₁) : ℕ) : ℝ)
  set x₂ : ℝ := ((cycleDist p₂ q₂ * (n - cycleDist p₂ q₂) : ℕ) : ℝ)
  have hx1_nn : 0 ≤ x₁ := Nat.cast_nonneg _
  have hx_lt : x₁ < x₂ := Nat.cast_lt.mpr (cycleDist_prod_strictMono hd (cycleDist_le_half p₂ q₂))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : 0 < 12 * c₀ * (c₀ * (n : ℝ) + w * x₁) := by positivity
  have hd2 : 0 < 12 * c₀ * (c₀ * (n : ℝ) + w * x₂) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff : w * (n : ℝ) * x₂ * (x₂ + 2) * (12 * c₀ * (c₀ * (n : ℝ) + w * x₁)) -
      w * (n : ℝ) * x₁ * (x₁ + 2) * (12 * c₀ * (c₀ * (n : ℝ) + w * x₂)) =
      12 * c₀ * w * (n : ℝ) * (x₂ - x₁) * (c₀ * (n : ℝ) * (x₂ + x₁ + 2) + w * x₁ * x₂) := by ring
  have hsub : 0 < x₂ - x₁ := sub_pos.mpr hx_lt
  linarith [show 0 < 12 * c₀ * w * (n : ℝ) * (x₂ - x₁) *
    (c₀ * (n : ℝ) * (x₂ + x₁ + 2) + w * x₁ * x₂) by positivity]

/-- Monotonicity of `kirchhoffGain` on a uniform cycle with respect to graph distance `cycleDist`
for `w ≥ 0`. -/
theorem uniformCycle_kirchhoffGain_le_of_dist_le (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : ℝ} (hw : 0 ≤ w) {p₁ q₁ p₂ q₂ : Fin n} (hd : cycleDist p₁ q₁ ≤ cycleDist p₂ q₂) :
    kirchhoffGain (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₁ q₁ w ≤
      kirchhoffGain (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₂ q₂ w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · rcases eq_or_lt_of_le hd with heq | hlt
    · rw [uniformCycle_kirchhoffGain_eq hn hc₀ p₁ q₁ hw,
        uniformCycle_kirchhoffGain_eq hn hc₀ p₂ q₂ hw, heq]
    · exact (uniformCycle_kirchhoffGain_strictMono_dist hn hc₀ hw_pos hlt).le

/-- Strict monotonicity of `endpointResReduction` on a uniform cycle with respect to graph distance
`cycleDist`. -/
theorem uniformCycle_endpointResReduction_strictMono_dist (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : ℝ} (hw : 0 < w) {p₁ q₁ p₂ q₂ : Fin n} (hd : cycleDist p₁ q₁ < cycleDist p₂ q₂) :
    endpointResReduction (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₁ q₁ w <
      endpointResReduction (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₂ q₂ w := by
  set N := weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)
  have hconn := weightedCycleNetwork_connected hn (fun _ ↦ c₀) (fun _ ↦ hc₀)
  rw [endpointResReduction_eq hconn p₁ q₁ hw.le, endpointResReduction_eq hconn p₂ q₂ hw.le]
  have hx_lt : ((cycleDist p₁ q₁ * (n - cycleDist p₁ q₁) : ℕ) : ℝ) <
      ((cycleDist p₂ q₂ * (n - cycleDist p₂ q₂) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (cycleDist_prod_strictMono hd (cycleDist_le_half p₂ q₂))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_lt : effRes N.laplacianMatrix p₁ q₁ < effRes N.laplacianMatrix p₂ q₂ := by
    rw [uniformCycle_effRes_eq hn hc₀ p₁ q₁, uniformCycle_effRes_eq hn hc₀ p₂ q₂]
    exact div_lt_div_of_pos_right hx_lt (by positivity)
  exact endpointResReduction_strictMono_R hw
    (effRes_nonneg N.posSemidef_laplacianMatrix p₁ q₁) hR_lt

/-- Monotonicity of `endpointResReduction` on a uniform cycle with respect to `cycleDist` for
`w ≥ 0`. -/
theorem uniformCycle_endpointResReduction_le_of_dist_le (hn : 3 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : ℝ} (hw : 0 ≤ w) {p₁ q₁ p₂ q₂ : Fin n} (hd : cycleDist p₁ q₁ ≤ cycleDist p₂ q₂) :
    endpointResReduction (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₁ q₁ w ≤
      endpointResReduction (weightedCycleNetwork hn (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
        p₂ q₂ w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · rcases eq_or_lt_of_le hd with heq | hlt
    · rw [uniformCycle_endpointResReduction_eq hn hc₀ p₁ q₁ hw,
        uniformCycle_endpointResReduction_eq hn hc₀ p₂ q₂ hw, heq]
    · exact (uniformCycle_endpointResReduction_strictMono_dist hn hc₀ hw_pos hlt).le

/-- **Antipodal optimality on a uniform cycle (Remark, lines 466--477)**: for `4 ≤ n`, uniform
conductance `c₀ > 0`, and budget `0 < wHat`:
1. there exists an antipodal admissible chord `s(pStar, qStar)` with
   `cycleDist pStar qStar = n / 2`;
2. every antipodal pair `(pStar, qStar)` with `w = wHat` simultaneously maximizes `kirchhoffGain`
   and `endpointResReduction` (and minimizes `kirchhoffIndex` and `networkCoherence`) over
   `admissibleChords n × [0, wHat]`, strictly when `cycleDist < n / 2` or `w < wHat`. -/
theorem uniformCycle_antipodal_optimal (hn : 4 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀) {wHat : ℝ}
    (hwHat : 0 < wHat) :
    let L := (weightedCycleNetwork (by omega : 3 ≤ n) (fun _ ↦ c₀) (fun _ ↦ hc₀)).laplacianMatrix
    (∃ pStar qStar : Fin n, s(pStar, qStar) ∈ admissibleChords n ∧
      cycleDist pStar qStar = n / 2) ∧
    (∀ pStar qStar : Fin n, cycleDist pStar qStar = n / 2 →
      ∀ p q : Fin n, s(p, q) ∈ admissibleChords n → ∀ w ∈ Set.Icc 0 wHat,
        kirchhoffGain L p q w ≤ kirchhoffGain L pStar qStar wHat ∧
        endpointResReduction L p q w ≤ endpointResReduction L pStar qStar wHat ∧
        kirchhoffIndex (chordLaplacian L pStar qStar wHat) ≤
          kirchhoffIndex (chordLaplacian L p q w) ∧
        (∀ σ : ℝ, networkCoherence σ (chordLaplacian L pStar qStar wHat) ≤
          networkCoherence σ (chordLaplacian L p q w)) ∧
        ((cycleDist p q < n / 2 ∨ w < wHat) →
          kirchhoffGain L p q w < kirchhoffGain L pStar qStar wHat ∧
          endpointResReduction L p q w < endpointResReduction L pStar qStar wHat)) := by
  intro L
  have hn3 : 3 ≤ n := by omega
  have hconn := weightedCycleNetwork_connected hn3 (fun _ ↦ c₀) (fun _ ↦ hc₀)
  have hdist0 : cycleDist (⟨0, by omega⟩ : Fin n) ⟨n / 2, by omega⟩ = n / 2 := by
    rw [cycleDist_def]
    have hnat : Int.natAbs (((⟨0, by omega⟩ : Fin n).val : ℤ) -
        ((⟨n / 2, by omega⟩ : Fin n).val : ℤ)) = n / 2 := by simp; omega
    rw [hnat]; omega
  refine ⟨⟨⟨0, by omega⟩, ⟨n / 2, by omega⟩, (mem_admissibleChords_iff_two_le_cycleDist _ _).mpr
    (by rw [hdist0]; omega), hdist0⟩, fun pStar qStar hdist p q hpq w hw ↦ ?_⟩
  have hpq_ne : p ≠ q := (mem_admissibleChords_mk_iff.mp hpq).1
  have hle_dist : cycleDist p q ≤ cycleDist pStar qStar :=
    (cycleDist_le_half p q).trans_eq hdist.symm
  have hg_w := kirchhoffGain_mono_weight hconn p q hw.1 hw.2
  have hg_d := uniformCycle_kirchhoffGain_le_of_dist_le hn3 hc₀ hwHat.le hle_dist
  have hg_le := hg_w.trans hg_d
  have hr_w : endpointResReduction L p q w ≤ endpointResReduction L p q wHat := by
    rcases eq_or_lt_of_le hw.2 with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_endpointResReduction hconn hpq_ne hw.1 hwHat.le hlt).le
  have hr_d := uniformCycle_endpointResReduction_le_of_dist_le hn3 hc₀ hwHat.le hle_dist
  have hr_le := hr_w.trans hr_d
  have hkf : kirchhoffIndex (chordLaplacian L pStar qStar wHat) ≤
      kirchhoffIndex (chordLaplacian L p q w) := by
    rw [chord_kirchhoffIndex_eq, chord_kirchhoffIndex_eq]; exact sub_le_sub_left hg_le _
  refine ⟨hg_le, hr_le, hkf, fun σ ↦ ?_, fun hstrict ↦ ?_⟩
  · rw [networkCoherence_def, networkCoherence_def]
    exact mul_le_mul_of_nonneg_left hkf (by positivity)
  · rcases hstrict with hd_lt | hw_lt
    · have hd_lt' : cycleDist p q < cycleDist pStar qStar := hdist.symm ▸ hd_lt
      exact ⟨hg_w.trans_lt (uniformCycle_kirchhoffGain_strictMono_dist hn3 hc₀ hwHat hd_lt'),
        hr_w.trans_lt (uniformCycle_endpointResReduction_strictMono_dist hn3 hc₀ hwHat hd_lt')⟩
    · exact ⟨(strictMonoOn_kirchhoffGain hconn hpq_ne hw.1 hwHat.le hw_lt).trans_le hg_d,
        (strictMonoOn_endpointResReduction hconn hpq_ne hw.1 hwHat.le hw_lt).trans_le hr_d⟩

end UniformCycle

end Papers.arxiv_2605_24479

end
