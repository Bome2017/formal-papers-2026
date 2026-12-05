/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensHmmZeroBase
public import Papers.arxiv_2601_13291.SignRegion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Kernel Properties, Positivity, and Branch Invertibility for $H_{0,M}$

Builds on `GreensHmmZeroBase` to establish the Green's kernel characterization and spectral
properties of `greensHmmZeroGeneral T M t s` for Problem `(tot1)` with `m = 0`, `M ≠ 0`, and
arbitrary `T > 0` under standard Lean axioms:

3. **Continuity & Green's kernel characterization**: `greensHmmZeroGeneral_continuous`,
   `greensMatrixZero_mulVec_greensHmmZeroGeneral`, and `isGreensKernelTot1_greensHmmZeroGeneral`.
4. **Derivative jumps & Proposition `\ref{carah}`**: `greensHmmZeroGeneral_diag_jump`,
   `greensHmmZeroGeneral_endpoint_jump`, and `satisfiesPropCarah_greensHmmZeroGeneral`.
5. **Small-`M` positivity**: `greensHmmZeroGeneral_pos_of_small`.
6. **Positive-branch endpoint invertibility**: `greensMatrixZero_isUnit_det_of_pos_branch`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

/-! ### Section 3: Continuity and Green's kernel characterization `IsGreensKernelTot1` -/

/-- Joint continuity of `greensHmmZeroGeneral T M` on `ℝ × ℝ`. -/
theorem greensHmmZeroGeneral_continuous (T M : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greensHmmZeroGeneral T M p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ greensHmmZeroGeneral T M p.1 p.2) = fun p ↦
      1 / (2 * T * M) + periodicTiltedGreen T p.1 p.2 -
        M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
          cellZeroInt T (i : ℤ) p.1 * (greensMatrixZero T M)⁻¹ i j *
            (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) p.2) :=
    funext fun p ↦ greensHmmZeroGeneral_def T M p.1 p.2
  have hterm : ∀ i j : jumpIndices T, Continuous (fun p : ℝ × ℝ ↦
      cellZeroInt T (i : ℤ) p.1 * (greensMatrixZero T M)⁻¹ i j *
        (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) p.2)) := fun i j ↦
    (((cellZeroInt_continuous T (i : ℤ)).comp continuous_fst).mul continuous_const).mul
      (continuous_const.add ((periodicTiltedGreen_continuous T).comp
        ((continuous_const (y := (j : ℝ))).prodMk continuous_snd)))
  have hsum : Continuous (fun p : ℝ × ℝ ↦ ∑ i : jumpIndices T, ∑ j : jumpIndices T,
      cellZeroInt T (i : ℤ) p.1 * (greensMatrixZero T M)⁻¹ i j *
        (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) p.2)) :=
    continuous_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
      continuous_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun j _ ↦ hterm i j
  rw [h]
  exact (continuous_const.add (periodicTiltedGreen_continuous T)).sub (continuous_const.mul hsum)

/-- Formula for `greensHmmZeroGeneral T M (l : ℝ) s` at jump nodes `l ∈ jumpIndices T`. -/
theorem greensHmmZeroGeneral_at_index {T M : ℝ}
    (hdet : IsUnit (greensMatrixZero T M).det) (l : jumpIndices T) (s : ℝ) :
    greensHmmZeroGeneral T M (l : ℝ) s =
      ∑ k : jumpIndices T, (greensMatrixZero T M)⁻¹ l k *
        (1 / (2 * T * M) + periodicTiltedGreen T (k : ℝ) s) := by
  let w : jumpIndices T → ℝ := fun i ↦ ∑ k : jumpIndices T,
    (greensMatrixZero T M)⁻¹ i k * (1 / (2 * T * M) + periodicTiltedGreen T (k : ℝ) s)
  have hmul : ∑ i : jumpIndices T, greensMatrixZero T M l i * w i =
      1 / (2 * T * M) + periodicTiltedGreen T (l : ℝ) s := by
    simp_rw [w, Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : ∀ k : jumpIndices T,
        (∑ i : jumpIndices T, greensMatrixZero T M l i *
          ((greensMatrixZero T M)⁻¹ i k * (1 / (2 * T * M) + periodicTiltedGreen T (k : ℝ) s))) =
          (if l = k then (1 : ℝ) else 0) *
            (1 / (2 * T * M) + periodicTiltedGreen T (k : ℝ) s) := fun k ↦ by
      have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (greensMatrixZero T M) hdet) l) k
      rw [Matrix.mul_apply, Matrix.one_apply] at hm
      rw [← hm, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hexp : ∑ i : jumpIndices T, greensMatrixZero T M l i * w i =
      w l + M * ∑ i : jumpIndices T, cellZeroInt T (i : ℤ) (l : ℝ) * w i := by
    simp_rw [greensMatrixZero_def, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    exact congrArg (w l + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hdef : greensHmmZeroGeneral T M (l : ℝ) s =
      1 / (2 * T * M) + periodicTiltedGreen T (l : ℝ) s -
        M * ∑ i : jumpIndices T, cellZeroInt T (i : ℤ) (l : ℝ) * w i := by
    rw [greensHmmZeroGeneral_def]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; simp_rw [mul_assoc]
  linarith

/-- Decomposition of `greensHmmZeroGeneral T M t s` in terms of node values
`greensHmmZeroGeneral T M (i : ℝ) s`. -/
theorem greensHmmZeroGeneral_eq_decomp {T M : ℝ}
    (hdet : IsUnit (greensMatrixZero T M).det) (t s : ℝ) :
    greensHmmZeroGeneral T M t s =
      1 / (2 * T * M) + periodicTiltedGreen T t s -
        M * ∑ i : jumpIndices T, cellZeroInt T (i : ℤ) t *
          greensHmmZeroGeneral T M (i : ℝ) s := by
  rw [greensHmmZeroGeneral_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [greensHmmZeroGeneral_at_index hdet i s, Finset.mul_sum]
    simp_rw [mul_assoc]

/-- Coupling-matrix action identity: `A₀(T, M) *ᵥ H_{0,M}(·, s) = (2TM)⁻¹ + K₁(·, s)` on
`jumpIndices T`. -/
theorem greensMatrixZero_mulVec_greensHmmZeroGeneral {T M : ℝ}
    (hdet : IsUnit (greensMatrixZero T M).det) (l : jumpIndices T) (s : ℝ) :
    ∑ j : jumpIndices T, greensMatrixZero T M l j * greensHmmZeroGeneral T M (j : ℝ) s =
      1 / (2 * T * M) + periodicTiltedGreen T (l : ℝ) s := by
  simp_rw [greensMatrixZero_def, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hdec := greensHmmZeroGeneral_eq_decomp hdet (l : ℝ) s
  rw [Finset.mul_sum] at hdec; simp_rw [← mul_assoc] at hdec; linarith

/-- Cell-weighted sum identity `∑ l, cellWeight T l * H_{0,M}(l, s) = 1 / M`. -/
theorem sum_cellWeight_mul_greensHmmZeroGeneral {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M).det) (s : ℝ) :
    ∑ l : jumpIndices T, cellWeight T (l : ℤ) * greensHmmZeroGeneral T M (l : ℝ) s = 1 / M := by
  have heq : ∀ l : jumpIndices T, cellWeight T (l : ℤ) * greensHmmZeroGeneral T M (l : ℝ) s =
      cellWeight T (l : ℤ) * (1 / (2 * T * M)) +
        cellWeight T (l : ℤ) * periodicTiltedGreen T (l : ℝ) s -
        M * ∑ i : jumpIndices T, (cellWeight T (l : ℤ) * cellZeroInt T (i : ℤ) (l : ℝ)) *
          greensHmmZeroGeneral T M (i : ℝ) s := fun l ↦ by
    rw [greensHmmZeroGeneral_eq_decomp hdet (l : ℝ) s, mul_sub, mul_add]
    congr 1; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_coe_sort (jumpIndices T) (fun l ↦ cellWeight T l),
    sum_cellWeight hT.le]
  rw [Finset.sum_coe_sort (jumpIndices T)
    (fun l ↦ cellWeight T l * periodicTiltedGreen T (l : ℝ) s),
    sum_cellWeight_mul_periodicTiltedGreen hT s]
  have h3 : (∑ x : jumpIndices T, ∑ x_1 : jumpIndices T,
      (cellWeight T (x : ℤ) * cellZeroInt T (x_1 : ℤ) (x : ℝ)) *
        greensHmmZeroGeneral T M (x_1 : ℝ) s) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.sum_mul, Finset.sum_coe_sort (jumpIndices T)
          (fun l ↦ cellWeight T l * cellZeroInt T (i : ℤ) (l : ℝ)),
        sum_cellWeight_mul_cellZeroInt hT (i : ℤ), zero_mul]
  rw [h3]; field_simp [hT.ne', hM]; ring

private lemma integral_piecewiseArg_mul {T : ℝ} (hT : 0 < T) (f g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume (-T) T) :
    (∫ r in (-T)..T, f (piecewiseArg r) * g r) =
      ∑ l : jumpIndices T, f (l : ℝ) * ∫ r in (-T)..T, cellInd (l : ℤ) r * g r := by
  have hint : ∀ l : jumpIndices T, IntervalIntegrable
      (fun r ↦ f (l : ℝ) * (cellInd (l : ℤ) r * g r)) volume (-T) T := fun l ↦ by
    have hm : Measurable (cellInd (l : ℤ)) := by
      rw [show cellInd (l : ℤ) = fun r ↦ if piecewiseArgInt r = (l : ℤ) then 1 else 0 from
        funext (cellInd_apply (l : ℤ))]
      exact Measurable.ite (measurable_piecewiseArgInt (measurableSet_singleton _))
        measurable_const measurable_const
    have hci : IntervalIntegrable (fun r ↦ cellInd (l : ℤ) r * g r) volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hg ⊢
      refine hg.norm.mono' (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_mul, cellInd_apply]
      split_ifs <;> simp
    exact hci.const_mul _
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
      f (piecewiseArg r) * g r = ∑ l : jumpIndices T, f (l : ℝ) * (cellInd (l : ℤ) r * g r) := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r _ hr
    rw [uIoc_of_le (by linarith)] at hr
    have hk : piecewiseArgInt r ∈ jumpIndices T :=
      piecewiseArgInt_mem_jumpIndices (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2⟩)
    rw [piecewiseArg_def, Finset.sum_eq_single ⟨piecewiseArgInt r, hk⟩]
    · simp [cellInd_apply]
    · intro l _ hlk
      have hne' : piecewiseArgInt r ≠ (l : ℤ) := fun h ↦ hlk (Subtype.ext h.symm)
      rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne', zero_mul, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [intervalIntegral.integral_congr_ae hae,
    finset_sum_intervalIntegral Finset.univ fun l _ ↦ hint l]
  exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _

private lemma absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ i ∈ s, f i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval (a := a) (b := b)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp [Finset.sum_insert hi]

/-- Integral operator with kernel `greensHmmZeroGeneral T M` produces a `W^{2,1}` solution of
`(tot1)` for every `σ ∈ L¹([-T, T])`. -/
theorem greensHmmZeroGeneral_isLinearSolW21 {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M).det)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    IsLinearSolW21 T 0 M σ (fun t ↦ ∫ s in (-T)..T, greensHmmZeroGeneral T M t s * σ s) := by
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  let v : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensHmmZeroGeneral T M t s * σ s
  let c0 : ℝ := (1 / (2 * T * M)) * ∫ s in (-T)..T, σ s
  let u : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, periodicTiltedGreen T t s * σ s
  let a : jumpIndices T → ℝ := fun i ↦ ∫ s in (-T)..T, greensHmmZeroGeneral T M (i : ℝ) s * σ s
  have hu_sol := isW21On_integral_periodicTiltedGreen_mul hT hσ
  have hcell_sol : ∀ i : jumpIndices T, _ :=
    fun i ↦ isW21On_integral_periodicTiltedGreen_mul hT (integrableOn_cellInd T (i : ℤ))
  have hv_eq : v = fun t ↦ c0 + u t - M * ∑ i : jumpIndices T, a i * cellZeroInt T (i : ℤ) t := by
    ext t
    have h1 : IntervalIntegrable (fun s ↦ greensHmmZeroGeneral T M t s * σ s) volume (-T) T :=
      hσ_int.continuousOn_mul ((greensHmmZeroGeneral_continuous T M).comp
        (continuous_const.prodMk continuous_id : Continuous fun s : ℝ ↦ (t, s))).continuousOn
    have h2 : IntervalIntegrable (fun s ↦ periodicTiltedGreen T t s * σ s) volume (-T) T :=
      hσ_int.continuousOn_mul ((periodicTiltedGreen_continuous T).comp
        (continuous_const.prodMk continuous_id : Continuous fun s : ℝ ↦ (t, s))).continuousOn
    have h3 : ∀ i ∈ (Finset.univ : Finset (jumpIndices T)), IntervalIntegrable
        (fun s ↦ (M * cellZeroInt T (i : ℤ) t) * (greensHmmZeroGeneral T M (i : ℝ) s * σ s))
        volume (-T) T :=
          fun i _ ↦ (hσ_int.continuousOn_mul ((greensHmmZeroGeneral_continuous T M).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun s : ℝ ↦ ((i : ℝ), s))).continuousOn).const_mul _
    have h3_eq : ∀ i : jumpIndices T,
        (∫ s in (-T)..T, (M * cellZeroInt T (i : ℤ) t) *
          (greensHmmZeroGeneral T M (i : ℝ) s * σ s)) =
          M * (a i * cellZeroInt T (i : ℤ) t) := fun i ↦ by
      rw [intervalIntegral.integral_const_mul]; dsimp only [a]; ring
    dsimp only [v, c0, u]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hσ_int.const_mul _) h2, Finset.mul_sum]
    simp_rw [← h3_eq]
    rw [← finset_sum_intervalIntegral Finset.univ h3,
      ← intervalIntegral.integral_sub ((hσ_int.const_mul _).add h2)
        (intervalIntegrable_finset_sum_zero Finset.univ h3)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [greensHmmZeroGeneral_eq_decomp hdet t s, Finset.mul_sum]
    simp_rw [sub_mul, add_mul, Finset.sum_mul]
    congr 2; funext i; ring
  have hv_hd : ∀ t : ℝ, HasDerivAt v
      (deriv u t - M * ∑ i : jumpIndices T, a i * deriv (cellZeroInt T (i : ℤ)) t) t := fun t ↦ by
    rw [hv_eq]
    have hsum_d := HasDerivAt.fun_sum fun (i : jumpIndices T) (_ : i ∈ Finset.univ) ↦
      (cellZeroInt_hasDerivAt hT (i : ℤ) t).const_mul (a i)
    have hu_d : HasDerivAt u (deriv u t) t :=
      (hu_sol.1 t).deriv ▸ hu_sol.1 t
    convert (hu_d.const_add c0).sub (hsum_d.const_mul M) using 1
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(cellZeroInt_hasDerivAt hT (i : ℤ) t).deriv]
  have hdv_eq : deriv v = fun t ↦
      deriv u t - M * ∑ i : jumpIndices T, a i * deriv (cellZeroInt T (i : ℤ)) t :=
    funext fun t ↦ (hv_hd t).deriv
  have hv_c1 : ContDiffOn ℝ 1 v (symInterval T) :=
    (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hv_hd t).differentiableAt, by
      rw [hdv_eq]
      exact (continuous_integral_baseGreenDerivT_mul hT hσ).congr (fun t ↦ (hu_sol.1 t).deriv.symm)
        |>.sub (continuous_const.mul (continuous_finset_sum_zero Finset.univ fun i _ ↦
          continuous_const.mul (cellZeroInt_continuous_deriv hT (i : ℤ))))⟩).contDiffOn
  have hv_ac : AbsolutelyContinuousOnInterval (deriv v) (-T) T := by
    have hcell_ac : ∀ i : jumpIndices T,
        AbsolutelyContinuousOnInterval (deriv (cellZeroInt T (i : ℤ))) (-T) T := fun i ↦ by
      rw [show cellZeroInt T (i : ℤ) =
          fun t ↦ ∫ s in (-T)..T, periodicTiltedGreen T t s * cellInd (i : ℤ) s from
        funext (cellZeroInt_def T (i : ℤ))]
      exact (isW21On_iff.mp (hcell_sol i).2.1).2
    rw [hdv_eq]
    refine (isW21On_iff.mp hu_sol.2.1).2.sub
      (AbsolutelyContinuousOnInterval.const_mul M
        (absolutelyContinuousOnInterval_finset_sum Finset.univ fun i _ ↦
          AbsolutelyContinuousOnInterval.const_mul (a i) (hcell_ac i)))
  have hv_bc1 : v T = v (-T) := by
    have hu_bc1 : (∫ s in (-T)..T, periodicTiltedGreen T T s * σ s) =
        ∫ s in (-T)..T, periodicTiltedGreen T (-T) s * σ s := hu_sol.2.2.1
    rw [hv_eq]; dsimp only [u]
    rw [hu_bc1]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cellZeroInt_periodic hT (i : ℤ)]
  have hv_bc2 : deriv v (-T) = deriv v T := by
    rw [hdv_eq]; dsimp only
    rw [hu_sol.2.2.2.1]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cellZeroInt_deriv_periodic hT (i : ℤ)]
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (σ t - 0 * v (-t) - M * v (piecewiseArg t)) t := by
    have hjp_fin : (jumpPoints T).Finite := by
      rw [jumpPoints_def]; exact (jumpIndices T).finite_toSet.image _
    have hne : ∀ᵐ t ∂volume, t ∉ ({-T, T} : Set ℝ) ∪ jumpPoints T :=
      (Set.Finite.union (by simp) hjp_fin).countable.ae_notMem volume
    have hmem : ∀ᵐ t ∂volume.restrict (symInterval T), t ∈ symInterval T :=
      ae_restrict_mem (by rw [symInterval_def]; exact measurableSet_Icc)
    filter_upwards [ae_restrict_of_ae hne, hu_sol.2.2.2.2, hmem] with t ht_not hu_d ht_mem
    have ht_Ioo : t ∈ Ioo (-T) T :=
      ⟨lt_of_le_of_ne (mem_symInterval_iff.mp ht_mem).1 (fun h ↦ ht_not (Or.inl (Or.inl h.symm))),
       lt_of_le_of_ne (mem_symInterval_iff.mp ht_mem).2 (fun h ↦ ht_not (Or.inl (Or.inr h)))⟩
    have ht_notJ : t ∉ jumpPoints T \ {0} := fun h ↦ ht_not (Or.inr h.1)
    have hsum_d := HasDerivAt.fun_sum fun (i : jumpIndices T) (_ : i ∈ Finset.univ) ↦
      (cellZeroInt_hasDerivAt_deriv hT ht_Ioo ht_notJ (i : ℤ)).const_mul (a i)
    have hk : piecewiseArgInt t ∈ jumpIndices T := piecewiseArgInt_mem_jumpIndices ht_mem
    have ha_k : (∑ i : jumpIndices T, a i * cellInd (i : ℤ) t) = v (piecewiseArg t) := by
      rw [Finset.sum_eq_single ⟨piecewiseArgInt t, hk⟩]
      · simp [cellInd_apply, a, v, piecewiseArg_def]
      · intro i _ hik
        have hne' : piecewiseArgInt t ≠ (i : ℤ) := fun h ↦ hik (Subtype.ext h.symm)
        rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne', mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hcw_a : M * ∑ i : jumpIndices T, a i * (cellWeight T (i : ℤ) / (2 * T)) =
        (1 / (2 * T)) * ∫ s in (-T)..T, σ s := by
      have hint : ∀ i ∈ (Finset.univ : Finset (jumpIndices T)), IntervalIntegrable
          (fun s ↦ (M * (cellWeight T (i : ℤ) / (2 * T))) *
            (greensHmmZeroGeneral T M (i : ℝ) s * σ s)) volume (-T) T := fun i _ ↦
        (hσ_int.continuousOn_mul ((greensHmmZeroGeneral_continuous T M).comp
          ((continuous_const (y := (i : ℝ))).prodMk continuous_id)).continuousOn).const_mul _
      calc M * ∑ i : jumpIndices T, a i * (cellWeight T (i : ℤ) / (2 * T))
          = ∑ i : jumpIndices T, ∫ s in (-T)..T,
              (M * (cellWeight T (i : ℤ) / (2 * T))) *
                (greensHmmZeroGeneral T M (i : ℝ) s * σ s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intervalIntegral.integral_const_mul]; dsimp only [a]; ring
        _ = ∫ s in (-T)..T, ∑ i : jumpIndices T,
              (M * (cellWeight T (i : ℤ) / (2 * T))) *
                (greensHmmZeroGeneral T M (i : ℝ) s * σ s) :=
            (finset_sum_intervalIntegral Finset.univ hint).symm
        _ = ∫ s in (-T)..T, (1 / (2 * T)) * σ s := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            have hsum_s : (∑ i : jumpIndices T,
                (M * (cellWeight T (i : ℤ) / (2 * T))) *
                  (greensHmmZeroGeneral T M (i : ℝ) s * σ s)) =
                (M / (2 * T)) * (∑ i : jumpIndices T,
                  cellWeight T (i : ℤ) * greensHmmZeroGeneral T M (i : ℝ) s) * σ s := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hsum_s, sum_cellWeight_mul_greensHmmZeroGeneral hT hM hdet s]
            field_simp [hT.ne', hM]
        _ = (1 / (2 * T)) * ∫ s in (-T)..T, σ s := intervalIntegral.integral_const_mul _ _
    rw [hdv_eq]
    convert hu_d.sub (hsum_d.const_mul M) using 1
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub, ha_k, hcw_a]; ring
  exact (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hv_c1, hv_ac⟩, hae, hv_bc1, hv_bc2⟩

/-- Uniqueness representation: every `W^{2,1}` solution of `(tot1)` with `m = 0` is given by
integrating against `greensHmmZeroGeneral T M`. -/
theorem greensHmmZeroGeneral_unique {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M).det)
    {σ v : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T))
    (hv : IsLinearSolW21 T 0 M σ v) :
    ∀ t ∈ symInterval T, v t = ∫ s in (-T)..T, greensHmmZeroGeneral T M t s * σ s := by
  let w : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensHmmZeroGeneral T M t s * σ s
  have hw := greensHmmZeroGeneral_isLinearSolW21 hT hM hdet hσ
  obtain ⟨hv_w21, hv_ae, hv_bc1, hv_bc2⟩ := (isLinearSolW21_iff).mp hv
  obtain ⟨hw_w21, hw_ae, hw_bc1, hw_bc2⟩ := (isLinearSolW21_iff).mp hw
  obtain ⟨hv_c1, hv_ac⟩ := (isW21On_iff).mp hv_w21
  obtain ⟨hw_c1, hw_ac⟩ := (isW21On_iff).mp hw_w21
  let d : ℝ → ℝ := v - w
  let g : ℝ → ℝ := deriv v - deriv w
  have hd_diff : ∀ t ∈ Ioo (-T) T, HasDerivAt d (g t) t := fun t ht ↦ by
    have hmem_nhds : symInterval T ∈ 𝓝 t :=
      mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx ↦
        mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩
    exact ((hv_c1.differentiableOn (by simp)).differentiableAt hmem_nhds).hasDerivAt.sub
      ((hw_c1.differentiableOn (by simp)).differentiableAt hmem_nhds).hasDerivAt
  have hg_ac : AbsolutelyContinuousOnInterval g (-T) T := hv_ac.sub hw_ac
  have hg_ae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt g (-M * d (piecewiseArg t)) t := by
    filter_upwards [hv_ae, hw_ae] with t hvt hwt
    convert hvt.sub hwt using 1; dsimp only [Pi.sub_apply, d, w]; ring
  have hd_int : IntervalIntegrable (fun s ↦ -M * d (piecewiseArg s)) volume (-T) T := by
    have hsum_int : IntervalIntegrable
        (fun s ↦ ∑ l : jumpIndices T, (-M * d (l : ℝ)) * cellInd (l : ℤ) s) volume (-T) T := by
      refine intervalIntegrable_finset_sum_zero Finset.univ fun (l : jumpIndices T) _ ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact (integrableOn_cellInd T (l : ℤ)).const_mul (-M * d (l : ℝ))
    refine hsum_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le (by linarith)] at hs
    have hk := piecewiseArgInt_mem_jumpIndices (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩)
    rw [Finset.sum_eq_single ⟨piecewiseArgInt s, hk⟩]
    · simp [cellInd_apply, piecewiseArg_def]
    · intro l _ hlk
      have hne' : piecewiseArgInt s ≠ (l : ℤ) := fun h ↦ hlk (Subtype.ext h.symm)
      rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne', mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hcw_d : ∑ l : jumpIndices T, cellWeight T (l : ℤ) * d (l : ℝ) = 0 := by
    have hint_g : (∫ x in (-T)..T, deriv g x) = g T - g (-T) := hg_ac.integral_deriv_eq_sub
    have hae_g : ∀ᵐ t ∂volume, t ∈ Ι (-T) T → deriv g t = -M * d (piecewiseArg t) := by
      have h1 := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hg_ae
      filter_upwards [h1] with t ht hmem
      rw [uIoc_of_le (by linarith)] at hmem
      exact (ht (mem_symInterval_iff.mpr ⟨hmem.1.le, hmem.2⟩)).deriv
    rw [intervalIntegral.integral_congr_ae hae_g] at hint_g
    have hw_bc2' : deriv w (-T) = deriv w T := hw_bc2
    have hbc_g : g T - g (-T) = 0 := by
      dsimp only [Pi.sub_apply, g]; rw [hv_bc2, hw_bc2', sub_self]
    rw [hbc_g] at hint_g
    have hmul : (∫ x in (-T)..T, -M * d (piecewiseArg x)) =
        -M * ∑ l : jumpIndices T, cellWeight T (l : ℤ) * d (l : ℝ) := by
      have h1 := integral_piecewiseArg_mul hT d (fun _ ↦ (1 : ℝ)) intervalIntegrable_const
      simp_rw [mul_one] at h1
      rw [intervalIntegral.integral_const_mul, h1]
      exact congrArg (-M * ·) (Finset.sum_congr rfl fun l _ ↦ by
        rw [← cellWeight_def T (l : ℤ), mul_comm])
    rw [hmul, mul_eq_zero, neg_eq_zero] at hint_g
    exact hint_g.resolve_left hM
  let q : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, periodicTiltedGreen T t s * (-M * d (piecewiseArg s))
  have hq_int : IntegrableOn (fun s ↦ -M * d (piecewiseArg s)) (symInterval T) := by
    rw [symInterval_def]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hd_int
  have hq_sol := isW21On_integral_periodicTiltedGreen_mul hT hq_int
  obtain ⟨hq_c1, hq_ac⟩ := (isW21On_iff).mp hq_sol.2.1
  have hq_zero_int : (∫ s in (-T)..T, -M * d (piecewiseArg s)) = 0 := by
    have h1 := integral_piecewiseArg_mul hT d (fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    simp_rw [mul_one] at h1
    rw [intervalIntegral.integral_const_mul, h1]
    simp_rw [← cellWeight_def]
    have h2 : ∑ l : jumpIndices T, d (l : ℝ) * cellWeight T (l : ℤ) = 0 := by
      convert hcw_d using 2 with l; ring
    rw [h2, mul_zero]
  have hconst_dg : ∃ c : ℝ, ∀ x ∈ symInterval T, (g - deriv q) x = c := by
    have hae0 : ∀ᵐ x, x ∈ uIcc (-T) T → HasDerivAt (g - deriv q) 0 x := by
      rw [uIcc_of_le (by linarith), ← symInterval_def,
        ← ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)]
      filter_upwards [hg_ae, hq_sol.2.2.2.2] with x hgx hqx
      rw [hq_zero_int, mul_zero, sub_zero] at hqx
      convert hgx.sub hqx using 1; ring
    obtain ⟨c, hc⟩ := (hg_ac.sub hq_ac).const_of_ae_hasDerivAt_zero hae0
    exact ⟨c, fun x hx ↦ hc x (by rwa [uIcc_of_le (by linarith), ← symInterval_def])⟩
  obtain ⟨c, hc⟩ := hconst_dg
  have hdq_deriv : ∀ x ∈ Ioo (-T) T, HasDerivAt (d - q) c x := fun x hx ↦ by
    have hq_d : HasDerivAt q (deriv q x) x := (hq_sol.1 x).deriv ▸ hq_sol.1 x
    have hsub := (hd_diff x hx).sub hq_d
    rwa [← Pi.sub_apply, hc x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)] at hsub
  have hdq_cont : ContinuousOn (d - q) (Icc (-T) T) := by
    rw [← symInterval_def]
    exact (hv_c1.continuousOn.sub hw_c1.continuousOn).sub hq_c1.continuousOn
  have hc_zero : c = 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      hdq_cont hdq_deriv intervalIntegrable_const
    have hw_bc1' : w T = w (-T) := hw_bc1
    have hq_bc1 : q T = q (-T) := hq_sol.2.2.1
    have hbc : (d - q) T - (d - q) (-T) = 0 := by
      dsimp only [Pi.sub_apply, d]; rw [hv_bc1, hw_bc1', hq_bc1]; ring
    rw [hbc, intervalIntegral.integral_const, smul_eq_mul, mul_eq_zero] at hint
    exact hint.resolve_left (by linarith)
  have hdq_eq : ∀ x ∈ symInterval T, d x = (d - q) (-T) + q x := fun x hx ↦ by
    have hx' := mem_symInterval_iff.mp hx
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx'.1
      (hdq_cont.mono (Icc_subset_Icc_right hx'.2))
      (fun r hr ↦ hdq_deriv r ⟨hr.1, lt_of_lt_of_le hr.2 hx'.2⟩)
      intervalIntegrable_const
    rw [hc_zero, intervalIntegral.integral_zero] at hint
    dsimp only [Pi.sub_apply] at hint ⊢; linarith
  have hq_exp : ∀ t : ℝ, q t = -M * ∑ j : jumpIndices T, cellZeroInt T (j : ℤ) t * d (j : ℝ) := by
    intro t
    have hpt_int : IntervalIntegrable (fun s ↦ periodicTiltedGreen T t s) volume (-T) T :=
      ((periodicTiltedGreen_continuous T).comp
        (continuous_const.prodMk continuous_id :
          Continuous fun s : ℝ ↦ (t, s))).intervalIntegrable (-T) T
    dsimp only [q]
    rw [show (fun s ↦ periodicTiltedGreen T t s * (-M * d (piecewiseArg s))) =
        fun s ↦ -M * (d (piecewiseArg s) * periodicTiltedGreen T t s) by ext s; ring,
      intervalIntegral.integral_const_mul,
      integral_piecewiseArg_mul hT d (fun s ↦ periodicTiltedGreen T t s) hpt_int]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cellZeroInt_def T (j : ℤ) t, mul_comm (d (j : ℝ))]
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ mul_comm _ _
  let C : ℝ := (d - q) (-T)
  have hmat : ∀ l : jumpIndices T,
      (∑ j : jumpIndices T, greensMatrixZero T M l j * d (j : ℝ)) = C := fun l ↦ by
    have hl := hdq_eq (l : ℝ) (jumpIndices_cast_mem_symInterval hT l)
    rw [hq_exp (l : ℝ)] at hl
    simp_rw [greensMatrixZero_def, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsum : (∑ x : jumpIndices T, M * cellZeroInt T (x : ℤ) (l : ℝ) * d (x : ℝ)) =
        M * ∑ x : jumpIndices T, cellZeroInt T (x : ℤ) (l : ℝ) * d (x : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]; linarith
  have hC_zero : C = 0 := by
    have hsum_C : (∑ l : jumpIndices T, cellWeight T (l : ℤ) *
        ∑ j : jumpIndices T, greensMatrixZero T M l j * d (j : ℝ)) =
        ∑ l : jumpIndices T, cellWeight T (l : ℤ) * C :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hmat l]
    have hRHS : (∑ l : jumpIndices T, cellWeight T (l : ℤ) * C) = (2 * T) * C := by
      rw [← Finset.sum_mul, Finset.sum_coe_sort (jumpIndices T) (fun l ↦ cellWeight T l),
        sum_cellWeight hT.le]
    have hLHS : (∑ l : jumpIndices T, cellWeight T (l : ℤ) *
        ∑ j : jumpIndices T, greensMatrixZero T M l j * d (j : ℝ)) = 0 := by
      simp_rw [greensMatrixZero_def, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ x : jumpIndices T, cellWeight T (x : ℤ) * d (x : ℝ) = 0 := hcw_d
      have h2 : (∑ x : jumpIndices T, cellWeight T (x : ℤ) *
          ∑ x_1 : jumpIndices T, M * cellZeroInt T (x_1 : ℤ) (x : ℝ) * d (x_1 : ℝ)) = 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hterm : (∑ x : jumpIndices T,
              cellWeight T (x : ℤ) * (M * cellZeroInt T (j : ℤ) (x : ℝ) * d (j : ℝ))) =
              (M * d (j : ℝ)) * ∑ x : jumpIndices T,
                cellWeight T (x : ℤ) * cellZeroInt T (j : ℤ) (x : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
          rw [hterm, Finset.sum_coe_sort (jumpIndices T)
              (fun l ↦ cellWeight T l * cellZeroInt T (j : ℤ) (l : ℝ)),
            sum_cellWeight_mul_cellZeroInt hT (j : ℤ), mul_zero]
      rw [h1, h2, add_zero]
    rw [hLHS, hRHS, eq_comm, mul_eq_zero] at hsum_C
    exact hsum_C.resolve_left (by linarith)
  have hd_idx : ∀ j : jumpIndices T, d (j : ℝ) = 0 := fun j ↦ by
    have hmul_vec : ∑ i : jumpIndices T, (greensMatrixZero T M)⁻¹ j i *
        ∑ k : jumpIndices T, greensMatrixZero T M i k * d (k : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hmat i, hC_zero, mul_zero]
    simp_rw [Finset.mul_sum] at hmul_vec; rw [Finset.sum_comm] at hmul_vec
    have h1 : ∀ k : jumpIndices T,
        (∑ i : jumpIndices T,
          (greensMatrixZero T M)⁻¹ j i * (greensMatrixZero T M i k * d (k : ℝ))) =
          (if j = k then (1 : ℝ) else 0) * d (k : ℝ) := fun k ↦ by
      have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (greensMatrixZero T M) hdet) j) k
      rw [Matrix.mul_apply, Matrix.one_apply] at hm
      rw [← hm, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq] at hmul_vec
    simp only [Finset.mem_univ, ↓reduceIte] at hmul_vec
    exact hmul_vec
  intro t ht
  have hqt : q t = 0 := by
    rw [hq_exp t, Finset.sum_eq_zero fun j _ ↦ by rw [hd_idx j, mul_zero], mul_zero]
  have hdt := hdq_eq t ht
  change d t = C + q t at hdt
  rw [hC_zero, hqt, add_zero] at hdt
  exact sub_eq_zero.mp hdt

/-- For `T > 0`, `M ≠ 0`, and invertible `greensMatrixZero T M`, `greensHmmZeroGeneral T M` is
a Green's kernel for Problem `(tot1)` with `m = 0`. -/
theorem isGreensKernelTot1_greensHmmZeroGeneral {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M).det) :
    IsGreensKernelTot1 T 0 M (greensHmmZeroGeneral T M) :=
  (isGreensKernelTot1_iff).mpr
    ⟨hT, (greensHmmZeroGeneral_continuous T M).continuousOn,
      fun _ hσ ↦ greensHmmZeroGeneral_isLinearSolW21 hT hM hdet hσ,
      fun _ _ hσ hv ↦ greensHmmZeroGeneral_unique hT hM hdet hσ hv⟩

/-! ### Section 4: Derivative jumps and Proposition `\ref{carah}` -/

private lemma greensHmmZeroGeneral_hasDerivAt_t {T M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (greensMatrixZero T M).det) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensHmmZeroGeneral T M x s)
      (baseGreenDerivT T t s - M * ∑ i : jumpIndices T,
        deriv (cellZeroInt T (i : ℤ)) t * greensHmmZeroGeneral T M (i : ℝ) s) t := by
  have hfun : (fun x ↦ greensHmmZeroGeneral T M x s) = fun x ↦
      1 / (2 * T * M) + periodicTiltedGreen T x s -
        M * ∑ i : jumpIndices T, cellZeroInt T (i : ℤ) x * greensHmmZeroGeneral T M (i : ℝ) s :=
    funext fun x ↦ greensHmmZeroGeneral_eq_decomp hdet x s
  rw [hfun]
  have hsum := HasDerivAt.fun_sum fun (i : jumpIndices T) (_ : i ∈ Finset.univ) ↦
    (cellZeroInt_hasDerivAt hT (i : ℤ) t).mul_const (greensHmmZeroGeneral T M (i : ℝ) s)
  convert ((periodicTiltedGreen_hasDerivAt_t hT hts).const_add _).sub (hsum.const_mul M) using 1
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [(cellZeroInt_hasDerivAt hT (i : ℤ) t).deriv]

private lemma greensHmmZeroGeneral_deriv_t_eq {T M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (greensMatrixZero T M).det) {t s : ℝ} (hts : t ≠ s) :
    deriv (fun x ↦ greensHmmZeroGeneral T M x s) t =
      baseGreenDerivT T t s - M * ∑ i : jumpIndices T,
        deriv (cellZeroInt T (i : ℤ)) t * greensHmmZeroGeneral T M (i : ℝ) s :=
  (greensHmmZeroGeneral_hasDerivAt_t hT hdet hts).deriv

/-- Diagonal derivative jump `∂_t H_{0,M}(t⁺, t) - ∂_t H_{0,M}(t⁻, t) = 1` for all `t : ℝ`. -/
theorem greensHmmZeroGeneral_diag_jump {T M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (greensMatrixZero T M).det) (t : ℝ) :
    ∃ lMinus lPlus,
      Tendsto (fun x ↦ deriv (fun y ↦ greensHmmZeroGeneral T M y t) x) (𝓝[<] t) (𝓝 lMinus) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ greensHmmZeroGeneral T M y t) x) (𝓝[>] t) (𝓝 lPlus) ∧
        lPlus - lMinus = 1 := by
  let L : ℝ := M * ∑ i : jumpIndices T,
    deriv (cellZeroInt T (i : ℤ)) t * greensHmmZeroGeneral T M (i : ℝ) t
  have hL : ContinuousAt (fun x ↦ M * ∑ i : jumpIndices T,
      deriv (cellZeroInt T (i : ℤ)) x * greensHmmZeroGeneral T M (i : ℝ) t) t :=
    (continuous_const.mul (continuous_finset_sum_zero (Finset.univ : Finset (jumpIndices T))
      fun i _ ↦ (cellZeroInt_continuous_deriv hT (i : ℤ)).mul continuous_const)).continuousAt
  refine ⟨-1 / 2 - L, 1 / 2 - L, ?_, ?_, by ring⟩
  · refine ((periodicBaseGreen_deriv_t_tendsto_left hT t).sub
      (hL.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxt : x ≠ t := (mem_Iio.mp hx).ne
    rw [greensHmmZeroGeneral_deriv_t_eq hT hdet hxt, periodicBaseGreen_deriv_t_eq hT hxt]
  · refine ((periodicBaseGreen_deriv_t_tendsto_right hT t).sub
      (hL.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxt : x ≠ t := (mem_Ioi.mp hx).ne'
    rw [greensHmmZeroGeneral_deriv_t_eq hT hdet hxt, periodicBaseGreen_deriv_t_eq hT hxt]

/-- Endpoint derivative jump `∂_t H_{0,M}(-T⁺, T) - ∂_t H_{0,M}(T⁻, T) = 1` at `s = T`. -/
theorem greensHmmZeroGeneral_endpoint_jump {T M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (greensMatrixZero T M).det) :
    ∃ lMinus lPlus,
      Tendsto (fun x ↦ deriv (fun y ↦ greensHmmZeroGeneral T M y T) x) (𝓝[<] T) (𝓝 lMinus) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ greensHmmZeroGeneral T M y T) x) (𝓝[>] (-T)) (𝓝 lPlus) ∧
        lPlus - lMinus = 1 := by
  let L : ℝ := M * ∑ i : jumpIndices T,
    deriv (cellZeroInt T (i : ℤ)) T * greensHmmZeroGeneral T M (i : ℝ) T
  have hL_cont : Continuous (fun x ↦ M * ∑ i : jumpIndices T,
      deriv (cellZeroInt T (i : ℤ)) x * greensHmmZeroGeneral T M (i : ℝ) T) :=
    continuous_const.mul (continuous_finset_sum_zero (Finset.univ : Finset (jumpIndices T))
      fun i _ ↦ (cellZeroInt_continuous_deriv hT (i : ℤ)).mul continuous_const)
  have hL_neg : M * ∑ i : jumpIndices T,
      deriv (cellZeroInt T (i : ℤ)) (-T) * greensHmmZeroGeneral T M (i : ℝ) T = L := by
    dsimp only [L]; congr 1
    exact Finset.sum_congr rfl fun (i : jumpIndices T) _ ↦ by
      rw [cellZeroInt_deriv_periodic hT (i : ℤ)]
  refine ⟨-1 / 2 - L, 1 / 2 - L, ?_, ?_, by ring⟩
  · refine ((periodicBaseGreen_deriv_t_endpoint_tendsto hT).1.sub
      (hL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxT : x ≠ T := (mem_Iio.mp hx).ne
    rw [greensHmmZeroGeneral_deriv_t_eq hT hdet hxT, periodicBaseGreen_deriv_t_eq hT hxT]
  · refine ((periodicBaseGreen_deriv_t_endpoint_tendsto hT).2.sub
      (hL_neg ▸ hL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (-T : ℝ) < T)] with x hx
    rw [greensHmmZeroGeneral_deriv_t_eq hT hdet hx.2.ne, periodicBaseGreen_deriv_t_eq hT hx.2.ne]

private def greenDerivS (T M t s : ℝ) : ℝ :=
  baseGreenDerivT T s t - (1 / (2 * T)) * ∑ k : jumpIndices T,
    cellWeight T (k : ℤ) * baseGreenDerivT T s (k : ℝ) -
  M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
    cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
      (baseGreenDerivT T s (j : ℝ) - (1 / (2 * T)) * ∑ k : jumpIndices T,
        cellWeight T (k : ℤ) * baseGreenDerivT T s (k : ℝ))

private lemma greenDerivS_continuousAt {T M t s : ℝ} (hts : s ≠ t) (hsJ : s ∉ jumpPoints T) :
    ContinuousAt (fun y ↦ greenDerivS T M t y) s := by
  have hsD : ∀ k : jumpIndices T, s ≠ (k : ℝ) := fun k h ↦
    hsJ (by rw [jumpPoints_def]; exact ⟨k, k.2, h.symm⟩)
  have h1 : ContinuousAt (fun y ↦ baseGreenDerivT T y t) s := baseGreenDerivT_continuousAt hts
  have hsum_k : ContinuousAt (fun y ↦ (1 / (2 * T)) * ∑ k : jumpIndices T,
      cellWeight T (k : ℤ) * baseGreenDerivT T y (k : ℝ)) s :=
    continuousAt_const.mul (continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T))
      fun k _ ↦ continuousAt_const.mul (baseGreenDerivT_continuousAt (hsD k)))
  have hterm : ∀ i j : jumpIndices T, ContinuousAt (fun y ↦
      cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
        (baseGreenDerivT T y (j : ℝ) - (1 / (2 * T)) * ∑ k : jumpIndices T,
          cellWeight T (k : ℤ) * baseGreenDerivT T y (k : ℝ))) s := fun i j ↦
    continuousAt_const.mul ((baseGreenDerivT_continuousAt (hsD j)).sub hsum_k)
  refine (h1.sub hsum_k).sub (continuousAt_const.mul
    (continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
      continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun j _ ↦ hterm i j))

private lemma greensHmmZeroGeneral_hasDerivAt_s {T M : ℝ} (hT : 0 < T) {t s : ℝ}
    (hst : s ≠ t) (hsJ : s ∉ jumpPoints T) :
    HasDerivAt (fun y ↦ greensHmmZeroGeneral T M t y) (greenDerivS T M t s) s := by
  have hsD : ∀ k : jumpIndices T, s ≠ (k : ℝ) := fun k h ↦
    hsJ (by rw [jumpPoints_def]; exact ⟨k, k.2, h.symm⟩)
  have hfun : (fun y ↦ greensHmmZeroGeneral T M t y) = fun y ↦
      1 / (2 * T * M) + periodicTiltedGreen T t y -
        M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
          cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
            (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) y) :=
    funext fun y ↦ greensHmmZeroGeneral_def T M t y
  rw [hfun]
  have hsum := HasDerivAt.fun_sum fun (i : jumpIndices T) (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun (j : jumpIndices T) (_ : j ∈ Finset.univ) ↦
      ((periodicTiltedGreen_hasDerivAt_s hT (hsD j) hsD).const_add (1 / (2 * T * M))).const_mul
        (cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j)
  exact ((periodicTiltedGreen_hasDerivAt_s hT hst hsD).const_add _).sub (hsum.const_mul M)

private lemma greensHmmZeroGeneral_deriv_s_eq {T M : ℝ} (hT : 0 < T) {t s : ℝ}
    (hst : s ≠ t) (hsJ : s ∉ jumpPoints T) :
    deriv (fun y ↦ greensHmmZeroGeneral T M t y) s = greenDerivS T M t s :=
  (greensHmmZeroGeneral_hasDerivAt_s hT hst hsJ).deriv

private lemma neg_T_not_mem_jumpPoints {T : ℝ} (hT : T ∉ jumpPoints T) :
    -T ∉ jumpPoints T := by
  rw [jumpPoints_def] at hT ⊢
  rintro ⟨k, hk, hkn⟩
  have hmk : -k ∈ jumpIndices T := by
    rw [Finset.mem_coe, mem_jumpIndices_iff] at hk
    rw [mem_jumpIndices_iff]; exact ⟨by omega, by omega⟩
  exact hT ⟨-k, hmk, by push_cast; linarith⟩

/-- Full Proposition `\ref{carah}` regularity, PDE/delay ODE, jump, periodicity, and reflection
symmetry verification `SatisfiesPropCarah T 0 M (greensHmmZeroGeneral T M)`. -/
theorem satisfiesPropCarah_greensHmmZeroGeneral {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M).det) :
    SatisfiesPropCarah T 0 M (greensHmmZeroGeneral T M) := by
  refine
    { continuousOn := (greensHmmZeroGeneral_continuous T M).continuousOn
      hasDerivAt_t := fun s _ t _ hts ↦
        (greensHmmZeroGeneral_hasDerivAt_t hT hdet hts).differentiableAt.hasDerivAt
      deriv_t_continuousOn := fun s _ t ht ↦ by
        have hc : ContinuousAt (fun x ↦ baseGreenDerivT T x s - M * ∑ i : jumpIndices T,
            deriv (cellZeroInt T (i : ℤ)) x * greensHmmZeroGeneral T M (i : ℝ) s) t :=
          (baseGreenDerivT_continuousAt ht.2).sub (continuousAt_const.mul
            (continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
              (cellZeroInt_continuous_deriv hT (i : ℤ)).continuousAt.mul continuousAt_const))
        exact (hc.continuousWithinAt).congr
          (fun x hx ↦ greensHmmZeroGeneral_deriv_t_eq hT hdet hx.2)
          (greensHmmZeroGeneral_deriv_t_eq hT hdet ht.2)
      hasDerivAt_t_deriv := fun s _ t ht hts hnot ↦ by
        have hsum_d := HasDerivAt.fun_sum fun (i : jumpIndices T) (_ : i ∈ Finset.univ) ↦
          (cellZeroInt_hasDerivAt_deriv hT ht hnot (i : ℤ)).mul_const
            (greensHmmZeroGeneral T M (i : ℝ) s)
        have h2d := (periodicTiltedGreen_secondDeriv_t hT hts).sub (hsum_d.const_mul M)
        have hopen : {x : ℝ | x ≠ s} ∈ 𝓝 t := isOpen_ne.mem_nhds hts
        have hcongr : deriv (fun y ↦ greensHmmZeroGeneral T M y s) =ᶠ[𝓝 t]
            fun x ↦ deriv (fun y ↦ periodicTiltedGreen T y s) x - M * ∑ i : jumpIndices T,
              deriv (cellZeroInt T (i : ℤ)) x * greensHmmZeroGeneral T M (i : ℝ) s := by
          filter_upwards [hopen] with x hx
          rw [greensHmmZeroGeneral_deriv_t_eq hT hdet hx, periodicTiltedGreen_deriv_t_eq hT hx]
        have hk : piecewiseArgInt t ∈ jumpIndices T :=
          piecewiseArgInt_mem_jumpIndices (mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)
        have h1 : (∑ i : jumpIndices T, cellInd (i : ℤ) t *
            greensHmmZeroGeneral T M (i : ℝ) s) = greensHmmZeroGeneral T M (piecewiseArg t) s := by
          rw [Finset.sum_eq_single ⟨piecewiseArgInt t, hk⟩]
          · simp [cellInd_apply, piecewiseArg_def]
          · intro i _ hik
            have hne : piecewiseArgInt t ≠ (i : ℤ) := fun h ↦ hik (Subtype.ext h.symm)
            rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have h2 : M * ∑ i : jumpIndices T, (cellWeight T (i : ℤ) / (2 * T)) *
            greensHmmZeroGeneral T M (i : ℝ) s = 1 / (2 * T) := by
          have hs : (∑ i : jumpIndices T, (cellWeight T (i : ℤ) / (2 * T)) *
              greensHmmZeroGeneral T M (i : ℝ) s) = (1 / (2 * T)) * ∑ i : jumpIndices T,
              cellWeight T (i : ℤ) * greensHmmZeroGeneral T M (i : ℝ) s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hs, sum_cellWeight_mul_greensHmmZeroGeneral hT hM hdet s]
          field_simp [hT.ne', hM]
        refine (h2d.congr_of_eventuallyEq hcongr).congr_deriv ?_
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
        rw [h1, h2]; ring
      hasDerivAt_s := fun t _ s _ hst hsJ ↦
        (greensHmmZeroGeneral_hasDerivAt_s hT hst hsJ).differentiableAt.hasDerivAt
      deriv_s_continuousOn := fun t _ s hs ↦
        (greenDerivS_continuousAt hs.2.1 hs.2.2).continuousWithinAt.congr
          (fun y hy ↦ greensHmmZeroGeneral_deriv_s_eq hT hy.2.1 hy.2.2)
          (greensHmmZeroGeneral_deriv_s_eq hT hs.2.1 hs.2.2)
      hasDerivAt_s_deriv := fun t _ s _ hsW ↦ by
        rw [jumpPointsWith_def] at hsW
        have hsJ : s ∉ jumpPoints T := fun h ↦ hsW (Or.inl h)
        have hst : s ≠ t := fun h ↦ hsW (Or.inr (Or.inl h))
        have hsD : ∀ k : jumpIndices T, s ≠ (k : ℝ) := fun k h ↦
          hsJ (by rw [jumpPoints_def]; exact ⟨k, k.2, h.symm⟩)
        have hsum_d := HasDerivAt.fun_sum fun (i : jumpIndices T) (_ : i ∈ Finset.univ) ↦
          HasDerivAt.fun_sum fun (j : jumpIndices T) (_ : j ∈ Finset.univ) ↦
            (periodicTiltedGreen_secondDeriv_s hT (hsD j) hsD).const_mul
              (cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j)
        have h2d := (periodicTiltedGreen_secondDeriv_s hT hst hsD).sub (hsum_d.const_mul M)
        have hopen : {y : ℝ | y ≠ t ∧ ∀ k : jumpIndices T, y ≠ (k : ℝ)} ∈ 𝓝 s := by
          rw [ofPred_and]
          refine Filter.inter_mem (isOpen_ne.mem_nhds hst) ?_
          rw [show {y : ℝ | ∀ k : jumpIndices T, y ≠ (k : ℝ)} =
              ⋂ k : jumpIndices T, {y : ℝ | y ≠ (k : ℝ)} by ext; simp]
          exact Filter.iInter_mem.mpr fun k ↦ isOpen_ne.mem_nhds (hsD k)
        have hcongr : deriv (fun z ↦ greensHmmZeroGeneral T M t z) =ᶠ[𝓝 s]
            fun y ↦ deriv (fun z ↦ periodicTiltedGreen T t z) y - M * ∑ i : jumpIndices T,
              ∑ j : jumpIndices T, cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
                deriv (fun z ↦ periodicTiltedGreen T (j : ℝ) z) y := by
          filter_upwards [hopen] with y ⟨hyt, hyD⟩
          rw [greensHmmZeroGeneral_deriv_s_eq hT hyt
              (by rw [jumpPoints_def]; rintro ⟨k, hk, hky⟩; exact hyD ⟨k, hk⟩ hky.symm),
            periodicTiltedGreen_deriv_s_eq hT hyt hyD, greenDerivS]
          congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [periodicTiltedGreen_deriv_s_eq hT (hyD j) hyD]
        refine (h2d.congr_of_eventuallyEq hcongr).congr_deriv ?_
        simp
      diag_jump := fun t _ _ ↦ greensHmmZeroGeneral_diag_jump hT hdet t
      periodic_t := fun s hs ↦ by
        rw [greensHmmZeroGeneral_def, greensHmmZeroGeneral_def,
          periodicTiltedGreen_periodic_t hs]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cellZeroInt_periodic hT (i : ℤ)]
      deriv_t_periodic := fun s hs ↦ by
        rw [greensHmmZeroGeneral_deriv_t_eq hT hdet hs.2.ne',
          greensHmmZeroGeneral_deriv_t_eq hT hdet hs.1.ne,
          ← periodicBaseGreen_deriv_t_eq hT hs.2.ne',
          ← periodicBaseGreen_deriv_t_eq hT hs.1.ne,
          periodicBaseGreen_deriv_t_periodic hT hs]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [cellZeroInt_deriv_periodic hT (i : ℤ)]
      deriv_t_periodic_tendsto := fun s hs ↦ by
        have hcont : ∀ t₀ : ℝ, t₀ ≠ s →
            ContinuousAt (fun x ↦ deriv (fun y ↦ greensHmmZeroGeneral T M y s) x) t₀ :=
          fun t₀ ht₀ ↦ by
            have hc : ContinuousAt (fun x ↦ baseGreenDerivT T x s - M * ∑ i : jumpIndices T,
                deriv (cellZeroInt T (i : ℤ)) x * greensHmmZeroGeneral T M (i : ℝ) s) t₀ :=
              (baseGreenDerivT_continuousAt ht₀).sub (continuousAt_const.mul
                (continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
                  (cellZeroInt_continuous_deriv hT (i : ℤ)).continuousAt.mul continuousAt_const))
            refine hc.congr ?_
            filter_upwards [isOpen_ne.mem_nhds ht₀] with x hx
            exact (greensHmmZeroGeneral_deriv_t_eq hT hdet hx).symm
        exact ⟨(hcont T hs.2.ne').tendsto.mono_left nhdsWithin_le_nhds,
          (hcont (-T) hs.1.ne).tendsto.mono_left nhdsWithin_le_nhds⟩
      periodic_s := fun t ht ↦ by
        rw [greensHmmZeroGeneral_def, greensHmmZeroGeneral_def,
          periodicTiltedGreen_periodic_s hT ht]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [periodicTiltedGreen_periodic_s hT (jumpIndices_cast_mem_symInterval hT j)]
      deriv_s_periodic := fun t ht hTJ ↦ by
        have hnegTJ : -T ∉ jumpPoints T := neg_T_not_mem_jumpPoints hTJ
        rw [greensHmmZeroGeneral_deriv_s_eq hT ht.2.ne' hTJ,
          greensHmmZeroGeneral_deriv_s_eq hT ht.1.ne hnegTJ]
        have hk_per : ∀ k : jumpIndices T, baseGreenDerivT T T (k : ℝ) =
            baseGreenDerivT T (-T) (k : ℝ) := fun k ↦ by
          have hk_mem := mem_symInterval_iff.mp (jumpIndices_cast_mem_symInterval hT k)
          have hk_Ioo : (k : ℝ) ∈ Ioo (-T) T :=
            ⟨lt_of_le_of_ne hk_mem.1 fun h ↦ hnegTJ (by rw [jumpPoints_def]; exact ⟨k, k.2,
              h.symm⟩),
             lt_of_le_of_ne hk_mem.2 fun h ↦ hTJ (by rw [jumpPoints_def]; exact ⟨k, k.2, h⟩)⟩
          have hp := periodicBaseGreen_deriv_s_periodic hT hk_Ioo
          rwa [periodicBaseGreen_deriv_s_eq hT hk_Ioo.2.ne',
            periodicBaseGreen_deriv_s_eq hT hk_Ioo.1.ne] at hp
        have ht_per : baseGreenDerivT T T t = baseGreenDerivT T (-T) t := by
          have hp := periodicBaseGreen_deriv_s_periodic hT ht
          rwa [periodicBaseGreen_deriv_s_eq hT ht.2.ne',
            periodicBaseGreen_deriv_s_eq hT ht.1.ne] at hp
        simp_rw [greenDerivS, ht_per, hk_per]
      deriv_s_periodic_tendsto := fun t ht hTJ ↦ by
        have hnegTJ : -T ∉ jumpPoints T := neg_T_not_mem_jumpPoints hTJ
        have hcont : ∀ s₀ : ℝ, s₀ ≠ t → s₀ ∉ jumpPoints T →
            ContinuousAt (fun y ↦ deriv (fun z ↦ greensHmmZeroGeneral T M t z) y) s₀ :=
          fun s₀ hs₀t hs₀J ↦ by
            have hopen : {y : ℝ | y ≠ t ∧ ∀ k : jumpIndices T, y ≠ (k : ℝ)} ∈ 𝓝 s₀ := by
              rw [ofPred_and]
              refine Filter.inter_mem (isOpen_ne.mem_nhds hs₀t) ?_
              rw [show {y : ℝ | ∀ k : jumpIndices T, y ≠ (k : ℝ)} =
                  ⋂ k : jumpIndices T, {y : ℝ | y ≠ (k : ℝ)} by ext; simp]
              exact Filter.iInter_mem.mpr fun k ↦ isOpen_ne.mem_nhds
                (fun h ↦ hs₀J (by rw [jumpPoints_def]; exact ⟨k, k.2, h.symm⟩))
            have heq : (fun y ↦ greenDerivS T M t y) =ᶠ[𝓝 s₀]
                fun y ↦ deriv (fun z ↦ greensHmmZeroGeneral T M t z) y := by
              filter_upwards [hopen] with y ⟨hyt, hyD⟩
              exact (greensHmmZeroGeneral_deriv_s_eq hT hyt
                (by rw [jumpPoints_def]; rintro ⟨k, hk, hky⟩; exact hyD ⟨k, hk⟩ hky.symm)).symm
            exact (greenDerivS_continuousAt (M := M) hs₀t hs₀J).congr heq
        exact ⟨(hcont T ht.2.ne' hTJ).tendsto.mono_left nhdsWithin_le_nhds,
          (hcont (-T) ht.1.ne hnegTJ).tendsto.mono_left nhdsWithin_le_nhds⟩
      symm_neg := fun t _ s _ ↦ by
        symm
        rw [greensHmmZeroGeneral_def, greensHmmZeroGeneral_def, periodicTiltedGreen_neg_neg]
        congr 2
        let negE : jumpIndices T ≃ jumpIndices T :=
          { toFun := negIdxZero T, invFun := negIdxZero T,
            left_inv := negIdxZero_negIdxZero T,
            right_inv := negIdxZero_negIdxZero T }
        rw [← Equiv.sum_comp negE]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp negE]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [negE, Equiv.coe_fn_mk]
        rw [greensMatrixZero_inv_neg hdet i j, negIdxZero_coe, negIdxZero_coe,
          Int.cast_neg, cellZeroInt_neg, neg_neg, periodicTiltedGreen_neg_neg] }

/-! ### Section 5: Positivity for small `M > 0` -/

/-- For every `T > 0`, there exists `ε > 0` such that for all `M ∈ (0, ε)`, `greensMatrixZero T M`
is invertible and `greensHmmZeroGeneral T M t s > 0` for all `t, s ∈ [-T, T]`. -/
theorem greensHmmZeroGeneral_pos_of_small {T : ℝ} (hT : 0 < T) :
    ∃ ε > 0, ∀ M ∈ Ioo 0 ε, IsUnit (greensMatrixZero T M).det ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmZeroGeneral T M t s := by
  have hA_cont : Continuous (fun M : ℝ ↦ greensMatrixZero T M) :=
    continuous_pi fun l ↦ continuous_pi fun j ↦ by
      simp_rw [greensMatrixZero_def]
      exact continuous_const.add (continuous_id.mul continuous_const)
  have hdet0 : (greensMatrixZero T 0).det = 1 := by
    have h1 : greensMatrixZero T 0 = 1 := by
      ext l j; rw [greensMatrixZero_def, Matrix.one_apply, zero_mul, add_zero]
    rw [h1, Matrix.det_one]
  obtain ⟨ε₁, hε₁, hdet_near⟩ :=
    Metric.continuousAt_iff.mp hA_cont.matrix_det.continuousAt (1 / 2) (by norm_num)
  have hdet_lb : ∀ M ∈ Icc (-ε₁ / 2) (ε₁ / 2), (1 / 2 : ℝ) ≤ (greensMatrixZero T M).det := by
    intro M hM
    have hlt := hdet_near (x := M) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hM.1], by linarith [hM.2]⟩)
    rw [Real.dist_eq, hdet0, abs_lt] at hlt; linarith [hlt.1]
  have hadj_bd : ∀ p : jumpIndices T × jumpIndices T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ M ∈ Icc (-ε₁ / 2) (ε₁ / 2), |(greensMatrixZero T M).adjugate p.1 p.2| ≤ B := by
    intro p
    have hc : Continuous (fun M : ℝ ↦ (greensMatrixZero T M).adjugate p.1 p.2) :=
      (continuous_apply p.2).comp ((continuous_apply p.1).comp hA_cont.matrix_adjugate)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun M hM ↦ le_trans (hB M hM) (le_max_left _ _)⟩
  choose B_adj_fn hB_adj_nn hB_adj_le using hadj_bd
  let B_adj : ℝ := ∑ p : jumpIndices T × jumpIndices T, B_adj_fn p
  have hB_adj_nonneg : 0 ≤ B_adj := Finset.sum_nonneg fun p _ ↦ hB_adj_nn p
  have hinv_bd : ∀ M ∈ Icc (-ε₁ / 2) (ε₁ / 2), ∀ i j : jumpIndices T,
      |(greensMatrixZero T M)⁻¹ i j| ≤ 2 * B_adj := by
    intro M hM i j
    have hd : (1 / 2 : ℝ) ≤ (greensMatrixZero T M).det := hdet_lb M hM
    have hinv_eq : (greensMatrixZero T M)⁻¹ i j =
        (greensMatrixZero T M).det⁻¹ * (greensMatrixZero T M).adjugate i j := by
      rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
    rw [hinv_eq, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < (greensMatrixZero T M).det)]
    refine mul_le_mul (inv_le_of_inv_le₀ (by norm_num) (by linarith)) ?_ (abs_nonneg _)
      (by norm_num)
    exact le_trans (hB_adj_le (i, j) M hM)
      (Finset.single_le_sum (fun p _ ↦ hB_adj_nn p) (Finset.mem_univ (i, j)))
  obtain ⟨B_K0, hB_K0⟩ :=
    ((by rw [symInterval_def]; exact isCompact_Icc : IsCompact (symInterval T)).prod
      (by rw [symInterval_def]; exact isCompact_Icc : IsCompact (symInterval T)))
    |>.exists_bound_of_continuousOn (periodicTiltedGreen_continuous T).continuousOn
  let B_K : ℝ := max B_K0 0
  have hB_K_nn : 0 ≤ B_K := le_max_right _ _
  have hB_K_le : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, |periodicTiltedGreen T t s| ≤ B_K :=
    fun t ht s hs ↦ le_trans (hB_K0 (t, s) ⟨ht, hs⟩) (le_max_left _ _)
  obtain ⟨B_C0, hB_C0⟩ := (by rw [symInterval_def]; exact isCompact_Icc : IsCompact (symInterval T))
    |>.exists_bound_of_continuousOn
      (continuous_finset_sum_zero (Finset.univ : Finset (jumpIndices T))
        fun i _ ↦ (cellZeroInt_continuous T (i : ℤ)).abs).continuousOn
  let B_C : ℝ := max B_C0 0
  have hB_C_nn : 0 ≤ B_C := le_max_right _ _
  have hB_C_le : ∀ t ∈ symInterval T, (∑ i : jumpIndices T, |cellZeroInt T (i : ℤ) t|) ≤ B_C := by
    intro t ht
    have h1 := hB_C0 t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)] at h1
    exact le_trans h1 (le_max_left _ _)
  let N_J : ℝ := (Fintype.card (jumpIndices T) : ℝ)
  let B_rem : ℝ := B_K + B_C * (2 * B_adj) * N_J * (1 / (2 * T) + (ε₁ / 2) * B_K)
  have hB_rem_nn : 0 ≤ B_rem := by positivity
  refine ⟨min (ε₁ / 2) (1 / (2 * T * (B_rem + 1))), by positivity, fun M hM ↦ ?_⟩
  have hM_Icc : M ∈ Icc (-ε₁ / 2) (ε₁ / 2) :=
    ⟨by linarith [hM.1], le_trans hM.2.le (min_le_left _ _)⟩
  have hdet_M : IsUnit (greensMatrixZero T M).det :=
    isUnit_iff_ne_zero.mpr (by linarith [hdet_lb M hM_Icc])
  refine ⟨hdet_M, fun t ht s hs ↦ ?_⟩
  have hM_lt : M < 1 / (2 * T * (B_rem + 1)) := lt_of_lt_of_le hM.2 (min_le_right _ _)
  have hmain_lb : B_rem + 1 < 1 / (2 * T * M) := by
    have h1 : (2 * T * M) * (B_rem + 1) < 1 := by
      have h2 := mul_lt_mul_of_pos_left hM_lt (by positivity : 0 < 2 * T * (B_rem + 1))
      rw [mul_one_div_cancel (by positivity)] at h2
      linarith
    exact (lt_div_iff₀ (by have := hM.1; positivity : 0 < 2 * T * M)).mpr (by linarith)
  have hsum_bd : |M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
      cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
        (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s)| ≤
      B_C * (2 * B_adj) * N_J * (1 / (2 * T) + (ε₁ / 2) * B_K) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i j : jumpIndices T,
        |M * (cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
          (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s))| ≤
        |cellZeroInt T (i : ℤ) t| * (2 * B_adj) * (1 / (2 * T) + (ε₁ / 2) * B_K) := by
      intro i j
      have hrew : M * (cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
          (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s)) =
          cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
            (1 / (2 * T) + M * periodicTiltedGreen T (j : ℝ) s) := by
        field_simp [hT.ne', hM.1.ne']
      rw [hrew, abs_mul, abs_mul]
      have h3 : |1 / (2 * T) + M * periodicTiltedGreen T (j : ℝ) s| ≤
          1 / (2 * T) + (ε₁ / 2) * B_K := by
        calc |1 / (2 * T) + M * periodicTiltedGreen T (j : ℝ) s|
            ≤ |1 / (2 * T)| + |M * periodicTiltedGreen T (j : ℝ) s| := abs_add_le _ _
          _ = 1 / (2 * T) + |M| * |periodicTiltedGreen T (j : ℝ) s| := by
              rw [abs_of_pos (by positivity), abs_mul]
          _ ≤ 1 / (2 * T) + (ε₁ / 2) * B_K := by
              gcongr
              · rw [abs_of_pos hM.1]; exact hM_Icc.2
              · exact hB_K_le (j : ℝ) (jumpIndices_cast_mem_symInterval hT j) s hs
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hinv_bd M hM_Icc i j) (abs_nonneg _))
        h3 (abs_nonneg _) (by positivity)
    calc |∑ i : jumpIndices T, M * ∑ j : jumpIndices T,
            cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
              (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s)|
        ≤ ∑ i : jumpIndices T, |M * ∑ j : jumpIndices T,
            cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
              (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : jumpIndices T, ∑ j : jumpIndices T,
            |cellZeroInt T (i : ℤ) t| * (2 * B_adj) * (1 / (2 * T) + (ε₁ / 2) * B_K) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j _ ↦ hterm i j)
      _ = (∑ i : jumpIndices T, |cellZeroInt T (i : ℤ) t|) *
            (2 * B_adj) * N_J * (1 / (2 * T) + (ε₁ / 2) * B_K) := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul]
          dsimp only [N_J]; ring
      _ ≤ B_C * (2 * B_adj) * N_J * (1 / (2 * T) + (ε₁ / 2) * B_K) := by
          gcongr; exact hB_C_le t ht
  rw [greensHmmZeroGeneral_def]
  have hK_lb : -B_K ≤ periodicTiltedGreen T t s := neg_le_of_abs_le (hB_K_le t ht s hs)
  have hs_ub : M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
      cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
        (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s) ≤
      B_C * (2 * B_adj) * N_J * (1 / (2 * T) + (ε₁ / 2) * B_K) :=
    le_trans (le_abs_self _) hsum_bd
  dsimp only [B_rem] at hmain_lb
  linarith

/-! ### Section 6: Invertibility at the endpoint of a positive branch -/

/-- Invertibility of `greensMatrixZero T M_star` at the endpoint `M_star > 0` of any positive
branch: if `IsUnit (greensMatrixZero T M').det` and `greensHmmZeroGeneral T M' t s > 0` on
`[-T, T] × [-T, T]` for every `M' ∈ (0, M_star)`, then `IsUnit (greensMatrixZero T M_star).det`. -/
theorem greensMatrixZero_isUnit_det_of_pos_branch {T M_star : ℝ} (hT : 0 < T) (hM : 0 < M_star)
    (hbranch : ∀ M' ∈ Ioo 0 M_star, IsUnit (greensMatrixZero T M').det ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmZeroGeneral T M' t s) :
    IsUnit (greensMatrixZero T M_star).det := by
  by_contra hnot
  have hdet_zero : (greensMatrixZero T M_star)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact not_not.mp (isUnit_iff_ne_zero.not.mp hnot)
  obtain ⟨y, hy_ne, hy_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have hy_bdry : ∀ l : jumpIndices T, ((l : ℝ) = T ∨ (l : ℝ) = -T) → y l = 0 := by
    intro l hl
    have h0 := congr_fun hy_mul l
    rw [Matrix.mulVec, dotProduct] at h0
    have hterm : ∀ j : jumpIndices T, (greensMatrixZero T M_star)ᵀ l j * y j =
        (if l = j then (1 : ℝ) else 0) * y j := fun j ↦ by
      rw [Matrix.transpose_apply, greensMatrixZero_def,
        cellZeroInt_eq_zero_of_abs_eq_T hT hl (j : ℝ), mul_zero, add_zero]
      by_cases hlj : l = j <;> simp [hlj, eq_comm]
    simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq] at h0
    simp only [Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  let M₀ : ℝ := M_star / 2
  have hM₀_mem : M₀ ∈ Ioo 0 M_star := by dsimp only [M₀]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hdet₀, hpos₀⟩ := hbranch M₀ hM₀_mem
  have hK₀ := isGreensKernelTot1_greensHmmZeroGeneral hT hM₀_mem.1.ne' hdet₀
  have hH_ub : ∀ M' ∈ Ioo M₀ M_star, ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      greensHmmZeroGeneral T M' t s ≤ greensHmmZeroGeneral T M₀ t s := by
    intro M' hM' t ht s hs
    have hM'_mem : M' ∈ Ioo 0 M_star := ⟨by linarith [hM₀_mem.1, hM'.1], hM'.2⟩
    obtain ⟨hdet', hpos'⟩ := hbranch M' hM'_mem
    have hK' := isGreensKernelTot1_greensHmmZeroGeneral hT hM'_mem.1.ne' hdet'
    have hres := greensKernelTot1_resolvent_eq hK₀ hK' ht hs
    have hint_nn : 0 ≤ ∫ r in (-T)..T,
        greensHmmZeroGeneral T M' t r * greensHmmZeroGeneral T M₀ (piecewiseArg r) s := by
      refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ mul_nonneg ?_ ?_
      · exact (hpos' t ht r (mem_symInterval_iff.mpr hr)).le
      · exact (hpos₀ (piecewiseArg r) (piecewiseArg_mem_symInterval hT.le
          (mem_symInterval_iff.mpr hr)) s hs).le
    have hsub : 0 ≤ M' - M₀ := by linarith [hM'.1]
    linarith [mul_nonneg hsub hint_nn]
  have hlim : ∀ s ∈ symInterval T,
      ∑ j : jumpIndices T, y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s) = 0 := by
    intro s hs
    let L : ℝ := ∑ j : jumpIndices T,
      y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s)
    let B₀ : ℝ := ∑ j : jumpIndices T, ∑ l : jumpIndices T,
      |y j| * |cellZeroInt T (l : ℤ) (j : ℝ)| * greensHmmZeroGeneral T M₀ (l : ℝ) s
    let Y_abs : ℝ := ∑ j : jumpIndices T, |y j|
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hpos₀ (l : ℝ) (jumpIndices_cast_mem_symInterval hT l) s hs).le
    have hY_nn : 0 ≤ Y_abs := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    rw [← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    let denom : ℝ := B₀ + Y_abs / (T * M_star ^ 2) + 1
    have hdenom_pos : 0 < denom := by positivity
    let δ : ℝ := min (M_star / 4) (ε / denom)
    have hδ_pos : 0 < δ := by positivity
    let M' : ℝ := M_star - δ
    have hM'_Ioo : M' ∈ Ioo M₀ M_star := by
      dsimp only [M', M₀, δ]
      exact ⟨by linarith [min_le_left (M_star / 4) (ε / denom)], by
        have : 0 < min (M_star / 4) (ε / denom) := hδ_pos; linarith⟩
    have hM'_mem : M' ∈ Ioo 0 M_star := ⟨by linarith [hM₀_mem.1, hM'_Ioo.1], hM'_Ioo.2⟩
    obtain ⟨hdet', hpos'⟩ := hbranch M' hM'_mem
    let H' : jumpIndices T → ℝ := fun l ↦ greensHmmZeroGeneral T M' (l : ℝ) s
    have hdot_zero : ∑ j : jumpIndices T, y j * ∑ l : jumpIndices T,
        greensMatrixZero T M_star j l * H' l = 0 := by
      calc ∑ j : jumpIndices T, y j * ∑ l : jumpIndices T, greensMatrixZero T M_star j l * H' l
          = ∑ l : jumpIndices T, (∑ j : jumpIndices T,
              (greensMatrixZero T M_star)ᵀ l j * y j) * H' l := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [Matrix.transpose_apply]; ring
        _ = 0 := Finset.sum_eq_zero fun l _ ↦ by
            have hl := congr_fun hy_mul l
            rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hl
            rw [hl, zero_mul]
    have hL'_eq : ∑ j : jumpIndices T, y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s) =
        (M' - M_star) * ∑ j : jumpIndices T, ∑ l : jumpIndices T,
          y j * cellZeroInt T (l : ℤ) (j : ℝ) * H' l := by
      have h1 : ∀ j : jumpIndices T,
          y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s) =
            y j * ∑ l : jumpIndices T, greensMatrixZero T M' j l * H' l := fun j ↦ by
        rw [greensMatrixZero_mulVec_greensHmmZeroGeneral hdet' j s]
      simp_rw [h1]
      have hsub : (∑ j : jumpIndices T, y j * ∑ l : jumpIndices T,
        greensMatrixZero T M' j l * H' l) =
          (∑ j : jumpIndices T, y j * ∑ l : jumpIndices T, greensMatrixZero T M' j l * H' l) -
          (∑ j : jumpIndices T, y j * ∑ l : jumpIndices T,
            greensMatrixZero T M_star j l * H' l) := by
        rw [hdot_zero, sub_zero]
      rw [hsub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [greensMatrixZero_def, greensMatrixZero_def]; ring
    have hL'_bd : |∑ j : jumpIndices T,
        y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)| ≤ δ * B₀ := by
      have hM_abs : |M' - M_star| = δ := by
        rw [show M' - M_star = -δ by dsimp only [M']; ring, abs_neg, abs_of_pos hδ_pos]
      rw [hL'_eq, abs_mul, hM_abs]
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hpos' (l : ℝ) (jumpIndices_cast_mem_symInterval hT l) s hs)]
      exact mul_le_mul_of_nonneg_left
        (hH_ub M' hM'_Ioo (l : ℝ) (jumpIndices_cast_mem_symInterval hT l) s hs)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hdiff_bd : |L - ∑ j : jumpIndices T,
        y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)| ≤
        δ * (Y_abs / (T * M_star ^ 2)) := by
      dsimp only [L]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : jumpIndices T,
          |y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s) -
            y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)| ≤
          |y j| * (δ / (T * M_star ^ 2)) := fun j ↦ by
        have hrew : y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s) -
            y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s) =
            y j * (-δ / (2 * T * M_star * M')) := by
          have hM'_ne : M_star - δ ≠ 0 := by
            have h1 := hM'_mem.1.ne'; dsimp only [M'] at h1; exact h1
          dsimp only [M']; field_simp [hT.ne', hM.ne', hM'_ne]; ring
        rw [hrew, abs_mul, abs_div, abs_neg, abs_of_pos hδ_pos,
          abs_of_pos (by have := hM'_mem.1; positivity : 0 < 2 * T * M_star * M')]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
          (by have hM'_ge : M_star / 2 ≤ M' := by
                have h1 : M₀ < M' := hM'_Ioo.1
                dsimp only [M₀] at h1; linarith
              have hprod : 0 ≤ 2 * T * M_star := by positivity
              have h2 : T * M_star ^ 2 ≤ 2 * T * M_star * M' := by
                nlinarith [mul_le_mul_of_nonneg_left hM'_ge hprod]
              linarith)
      calc |∑ j : jumpIndices T, (y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s) -
              y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s))|
          ≤ ∑ j : jumpIndices T, |y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s) -
              y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : jumpIndices T, |y j| * (δ / (T * M_star ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = δ * (Y_abs / (T * M_star ^ 2)) := by rw [← Finset.sum_mul]; ring
    calc |L| ≤ |L - ∑ j : jumpIndices T,
            y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)| +
          |∑ j : jumpIndices T, y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)| := by
          simpa [sub_add_cancel] using abs_sub_le L
            (∑ j : jumpIndices T, y j * (1 / (2 * T * M') + periodicTiltedGreen T (j : ℝ) s)) 0
      _ ≤ δ * (Y_abs / (T * M_star ^ 2)) + δ * B₀ := add_le_add hdiff_bd hL'_bd
      _ ≤ δ * denom := by dsimp only [denom]; nlinarith
      _ ≤ ε := (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
      _ ≤ 0 + ε := by linarith
  let Y : ℝ := ∑ j : jumpIndices T, y j
  let z : jumpIndices T → ℝ := fun j ↦ y j - (Y / (2 * T)) * cellWeight T (j : ℤ)
  have hz_eq : ∀ s ∈ symInterval T,
      ∑ j : jumpIndices T, z j * periodicBaseGreen T (j : ℝ) s = -(Y / (2 * T * M_star)) := by
    intro s hs
    have hs0 := hlim s hs
    have hsplit : (∑ j : jumpIndices T,
        y j * (1 / (2 * T * M_star) + periodicTiltedGreen T (j : ℝ) s)) =
        Y / (2 * T * M_star) +
          ∑ j : jumpIndices T, z j * periodicBaseGreen T (j : ℝ) s := by
      simp_rw [periodicTiltedGreen_def, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have h1 : (∑ j : jumpIndices T, y j * ((1 / (2 * T)) *
          ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s)) =
          ∑ x : jumpIndices T, (Y / (2 * T)) * cellWeight T (x : ℤ) *
            periodicBaseGreen T (x : ℝ) s := by
        rw [← Finset.sum_mul, ← Finset.sum_coe_sort (jumpIndices T)
            (fun k ↦ cellWeight T k * periodicBaseGreen T (k : ℝ) s),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [Y]; ring
      have h2 : (∑ j : jumpIndices T, y j * (1 / (2 * T * M_star))) = Y / (2 * T * M_star) := by
        rw [← Finset.sum_mul]; dsimp only [Y]; ring
      dsimp only [z]; rw [h1, h2]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hz_zero : ∀ l₀ : jumpIndices T, z l₀ = 0 := by
    intro l₀
    by_cases hbdry : (l₀ : ℝ) = T ∨ (l₀ : ℝ) = -T
    · dsimp only [z]
      rw [hy_bdry l₀ hbdry, cellWeight_eq_zero_of_abs_eq_T hT hbdry, mul_zero, sub_zero]
    · push Not at hbdry
      have hl₀_mem := mem_symInterval_iff.mp (jumpIndices_cast_mem_symInterval hT l₀)
      have hl₀_Ioo : (l₀ : ℝ) ∈ Ioo (-T) T :=
        ⟨lt_of_le_of_ne hl₀_mem.1 hbdry.2.symm, lt_of_le_of_ne hl₀_mem.2 hbdry.1⟩
      let t₀ : ℝ := (l₀ : ℝ)
      let g : ℝ → ℝ := fun s ↦ ∑ j : jumpIndices T, z j * periodicBaseGreen T (j : ℝ) s
      have hg_deriv_zero : ∀ s ∈ Ioo (-T) T, deriv g s = 0 := fun s hs ↦ by
        have hd : HasDerivAt g 0 s := by
          refine (hasDerivAt_const s (-(Y / (2 * T * M_star)))).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hz_eq r (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2.le⟩)
        exact hd.deriv
      have htend_zero_L : Tendsto (deriv g) (𝓝[<] t₀) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hl₀_Ioo.1] with s hs
        exact (hg_deriv_zero s ⟨hs.1, hs.2.trans hl₀_Ioo.2⟩).symm
      have htend_zero_R : Tendsto (deriv g) (𝓝[>] t₀) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hl₀_Ioo.2] with s hs
        exact (hg_deriv_zero s ⟨hl₀_Ioo.1.trans hs.1, hs.2⟩).symm
      have hg_deriv_off : ∀ s : ℝ, s ≠ t₀ → (∀ j : jumpIndices T, j ≠ l₀ → s ≠ (j : ℝ)) →
          deriv g s = z l₀ * baseGreenDerivT T s t₀ +
            ∑ j ∈ Finset.univ.erase l₀, z j * baseGreenDerivT T s (j : ℝ) := by
        intro s hst hsj
        have hs_all : ∀ j : jumpIndices T, s ≠ (j : ℝ) := fun j ↦ by
          by_cases hj : j = l₀
          · subst hj; exact hst
          · exact hsj j hj
        have hd : HasDerivAt g (∑ j : jumpIndices T, z j * baseGreenDerivT T s (j : ℝ)) s :=
          HasDerivAt.fun_sum fun (j : jumpIndices T) _ ↦
            (periodicBaseGreen_hasDerivAt_s hT (hs_all j)).const_mul (z j)
        rw [hd.deriv, ← Finset.add_sum_erase Finset.univ
          (fun j : jumpIndices T ↦ z j * baseGreenDerivT T s (j : ℝ)) (Finset.mem_univ l₀)]
      let L_rest : ℝ := ∑ j ∈ Finset.univ.erase l₀, z j * baseGreenDerivT T t₀ (j : ℝ)
      have hrest_cont : ContinuousAt
          (fun s ↦ ∑ j ∈ Finset.univ.erase l₀, z j * baseGreenDerivT T s (j : ℝ)) t₀ :=
        continuousAt_finset_sum_zero (Finset.univ.erase l₀) fun j hj ↦
          continuousAt_const.mul (baseGreenDerivT_continuousAt
            (fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext (Int.cast_injective h.symm))))
      have hoff_nhds : {s : ℝ | ∀ j : jumpIndices T, j ≠ l₀ → s ≠ (j : ℝ)} ∈ 𝓝 t₀ := by
        rw [show {s : ℝ | ∀ j : jumpIndices T, j ≠ l₀ → s ≠ (j : ℝ)} =
            ⋂ j ∈ Finset.univ.erase l₀, {s : ℝ | s ≠ (j : ℝ)} by ext; simp]
        exact Filter.biInter_finset_mem (Finset.univ.erase l₀) |>.mpr fun j hj ↦
          isOpen_ne.mem_nhds
            (fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext (Int.cast_injective h.symm)))
      have htend_L : Tendsto (deriv g) (𝓝[<] t₀) (𝓝 (z l₀ * (-1 / 2) + L_rest)) := by
        refine ((periodicBaseGreen_deriv_t_tendsto_left hT t₀).const_mul (z l₀) |>.add
          (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hoff_nhds] with s hst hsj
        rw [hg_deriv_off s (mem_Iio.mp hst).ne hsj,
          periodicBaseGreen_deriv_t_eq hT (mem_Iio.mp hst).ne]
      have htend_R : Tendsto (deriv g) (𝓝[>] t₀) (𝓝 (z l₀ * (1 / 2) + L_rest)) := by
        refine ((periodicBaseGreen_deriv_t_tendsto_right hT t₀).const_mul (z l₀) |>.add
          (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hoff_nhds] with s hst hsj
        rw [hg_deriv_off s (mem_Ioi.mp hst).ne' hsj,
          periodicBaseGreen_deriv_t_eq hT (mem_Ioi.mp hst).ne']
      have hL_eq : z l₀ * (-1 / 2) + L_rest = 0 := tendsto_nhds_unique htend_L htend_zero_L
      have hR_eq : z l₀ * (1 / 2) + L_rest = 0 := tendsto_nhds_unique htend_R htend_zero_R
      linarith
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
  have hY0 : -(Y / (2 * T * M_star)) = 0 := by
    have h := (hz_eq 0 h0_mem).symm
    have hsum0 : (∑ j : jumpIndices T, z j * periodicBaseGreen T (j : ℝ) 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hz_zero j, zero_mul]
    rwa [hsum0] at h
  have hY : Y = 0 := by
    rw [neg_eq_zero, div_eq_zero_iff] at hY0
    exact hY0.resolve_right (by positivity)
  have hy_all : y = 0 := by
    ext l
    have hz := hz_zero l
    dsimp only [z] at hz
    rw [hY, zero_div, zero_mul, sub_zero] at hz
    exact hz
  exact hy_ne hy_all

end Papers.arxiv_2601_13291
