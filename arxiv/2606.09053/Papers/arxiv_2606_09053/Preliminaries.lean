module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Belcheva, N. Zlateva, "Perturbation
   method for non-convex variational problems", arXiv:2606.09053,
   https://arxiv.org/abs/2606.09053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Papers.arxiv_2606_09053.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.LocallyConvex.WeakSpace

/-!
# Preliminaries for the Perturbation Method on Non-Convex Variational Problems

This module formalizes Section 2 of H. Belcheva and N. Zlateva,
*Perturbation method for non-convex variational problems* (`arXiv:2606.09053`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2606_09053.l2BasisVelocity`,
  `Papers.arxiv_2606_09053.l2BasisVelocity_tendsto_weak_zero`, and
  `Papers.arxiv_2606_09053.norm_sq_volterraOp_l2BasisVelocity_sub`: The canonical basis sequence
  `vₙ(t) = eₙ` in `L²([0, 1], ℓ₂)`, demonstrating that `vₙ → 0` weakly while
  `‖φ(vᵢ) - φ(vⱼ)‖² = 2 / 3` for `i ≠ j`.
- `Papers.arxiv_2606_09053.simpleFunc_dense_L2Unit`: Density of simple functions in
  `L²([0, 1], X)`.
- `Papers.arxiv_2606_09053.volterraOp_seqWeakToNormClosed`: Sequential weak-to-norm closedness
  of the Volterra integration operator `φ : L²([0, 1], X) →L[ℝ] L²([0, 1], X)`.
- `Papers.arxiv_2606_09053.instCompleteSpaceSquaredSeminorm` and
  `Papers.arxiv_2606_09053.instCompleteSpaceLiftedSquaredSeminorm`: Completeness of `(P, ρ̄)`
  and `(𝒫, ρ)`.
- `Papers.arxiv_2606_09053.potential_le_liminf_of_volterraOp_tendsto`,
  `Papers.arxiv_2606_09053.potential_lowerSemicontinuous`,
  `Papers.arxiv_2606_09053.kinetic_continuous`,
  `Papers.arxiv_2606_09053.kinetic_weak_lowerSemicontinuous`, and
  `Papers.arxiv_2606_09053.objective_lowerSemicontinuous`: Fatou-type lower semicontinuity
  results for the potential `F`, kinetic energy `K_p`, and total objective `H_p`.

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 2:
  the `ℓ₂` counterexample (lines 107–125), ,
  , completeness of `(P, ρ̄)` (lines 236–240), and
   with norm/weak lower semicontinuity of `F`, `K_p`, and `H_p` (lines 266–302).
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

section L2Counterexample

private noncomputable def l2UnitVec (n : ℕ) : lp (fun _ : ℕ => ℝ) 2 :=
  lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)

/-- Constant velocity `vₙ(t) = eₙ` in `L²([0, 1], ℓ₂)`, where `{eₙ}` is the canonical basis of
`ℓ₂`. -/
noncomputable def l2BasisVelocity (n : ℕ) : L2Unit (lp (fun _ : ℕ => ℝ) 2) :=
  (memLp_const (l2UnitVec n)).toLp (fun _ => l2UnitVec n)

theorem l2BasisVelocity_ae_eq (n : ℕ) :
    (l2BasisVelocity n : ℝ → lp (fun _ : ℕ => ℝ) 2) =ᵐ[unitIntervalMeasure]
      fun _ => lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ) :=
  MemLp.coeFn_toLp (memLp_const (l2UnitVec n))

/-- Pointwise Volterra primitive `φ(vₙ)(t) = t • eₙ` for `t ∈ [0, 1]`. -/
theorem volterraPt_l2BasisVelocity (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volterraPt (l2BasisVelocity n) t = t • lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ) := by
  rw [volterraPt_def, intervalIntegral.integral_of_le ht0]
  have hae : (l2BasisVelocity n : ℝ → lp (fun _ : ℕ => ℝ) 2) =ᵐ[volume.restrict (Ioc 0 t)]
      fun _ => l2UnitVec n :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht1) le_rfl) (l2BasisVelocity_ae_eq n)
  rw [integral_congr_ae hae, integral_const]
  simp [l2UnitVec, Measure.real, Real.volume_Ioc, ht0]

/-- The sequence `vₙ(t) = eₙ` converges weakly to `0` in `L²([0, 1], ℓ₂)`. -/
theorem l2BasisVelocity_tendsto_weak_zero :
    Tendsto (fun n => toWeakSpace ℝ (L2Unit (lp (fun _ : ℕ => ℝ) 2)) (l2BasisVelocity n))
      atTop (nhds 0) := by
  let H := L2Unit (lp (fun _ : ℕ => ℝ) 2)
  have hemb : IsEmbedding
      (fun (u : WeakSpace ℝ H) (g : StrongDual ℝ H) => g ((toWeakSpace ℝ H).symm u)) :=
    WeakBilin.isEmbedding (B := (topDualPairing ℝ H).flip)
      (fun x y h => (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
        fun g => LinearMap.congr_fun h g)
  rw [hemb.tendsto_nhds_iff, tendsto_pi_nhds]
  intro g
  simp only [map_zero]
  set y : H := (InnerProductSpace.toDual ℝ H).symm g
  have hg : ∀ x : H, g x = ⟪y, x⟫_ℝ := fun x =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := g)).symm
  set Y₀ : lp (fun _ : ℕ => ℝ) 2 := ∫ t, (y : ℝ → lp (fun _ : ℕ => ℝ) 2) t ∂unitIntervalMeasure
  have hy_int : Integrable (y : ℝ → lp (fun _ : ℕ => ℝ) 2) unitIntervalMeasure :=
    integrableOn_Ioc_of_mem_L2Unit y
  have h_inner : ∀ n : ℕ, g (l2BasisVelocity n) = Y₀ n := by
    intro n
    rw [hg, L2.inner_def]
    have hae : (fun t => ⟪(y : ℝ → lp (fun _ : ℕ => ℝ) 2) t,
        (l2BasisVelocity n : ℝ → lp (fun _ : ℕ => ℝ) 2) t⟫_ℝ) =ᵐ[unitIntervalMeasure]
        fun t => ⟪l2UnitVec n, (y : ℝ → lp (fun _ : ℕ => ℝ) 2) t⟫_ℝ := by
      filter_upwards [l2BasisVelocity_ae_eq n] with t ht
      rw [ht, real_inner_comm]
      rfl
    rw [integral_congr_ae hae]
    let L : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] ℝ := innerSL ℝ (l2UnitVec n)
    have hcomm := L.integral_comp_comm hy_int
    change ∫ t, L ((y : ℝ → lp (fun _ : ℕ => ℝ) 2) t) ∂unitIntervalMeasure = Y₀ n
    rw [hcomm]
    change innerSL ℝ (l2UnitVec n) Y₀ = Y₀ n
    rw [innerSL_apply_apply]
    dsimp only [l2UnitVec]
    rw [lp.inner_single_left, RCLike.inner_apply]
    norm_num
  change Tendsto (fun n : ℕ => g (l2BasisVelocity n)) atTop (nhds 0)
  rw [funext h_inner]
  have hsum : Summable (fun n : ℕ => (Y₀ n) ^ 2) := by
    simpa [RCLike.inner_apply, sq] using lp.summable_inner (𝕜 := ℝ) Y₀ Y₀
  have hsq : Tendsto (fun n : ℕ => (Y₀ n) ^ 2) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((Y₀ n) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt

private theorem norm_sq_l2UnitVec_sub {i j : ℕ} (hij : i ≠ j) :
    ‖l2UnitVec i - l2UnitVec j‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real]
  have hi : ‖l2UnitVec i‖ = 1 := by simp [l2UnitVec, lp.norm_single]
  have hj : ‖l2UnitVec j‖ = 1 := by simp [l2UnitVec, lp.norm_single]
  have hij_inner : ⟪l2UnitVec i, l2UnitVec j⟫_ℝ = 0 := by
    simp only [l2UnitVec, lp.inner_single_left]
    rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ) hij, inner_zero_right]
  rw [hi, hj, hij_inner]
  norm_num

/-- Distinct images `φ(vᵢ)` and `φ(vⱼ)` (`i ≠ j`) are separated by squared `L²`-distance `2 / 3`. -/
theorem norm_sq_volterraOp_l2BasisVelocity_sub {i j : ℕ} (hij : i ≠ j) :
    ‖volterraOp (l2BasisVelocity i) - volterraOp (l2BasisVelocity j)‖ ^ 2 = 2 / 3 := by
  set w : L2Unit (lp (fun _ : ℕ => ℝ) 2) :=
    volterraOp (l2BasisVelocity i) - volterraOp (l2BasisVelocity j)
  set d : lp (fun _ : ℕ => ℝ) 2 := l2UnitVec i - l2UnitVec j
  have hae : (w : ℝ → lp (fun _ : ℕ => ℝ) 2) =ᵐ[unitIntervalMeasure] fun t => t • d := by
    filter_upwards [Lp.coeFn_sub (volterraOp (l2BasisVelocity i)) (volterraOp (l2BasisVelocity j)),
      volterraOp_ae_eq (l2BasisVelocity i), volterraOp_ae_eq (l2BasisVelocity j),
      ae_restrict_mem measurableSet_Ioc] with t hsub hi hj ht
    rw [hsub, Pi.sub_apply, hi, hj,
      volterraPt_l2BasisVelocity i ht.1.le ht.2,
      volterraPt_l2BasisVelocity j ht.1.le ht.2, ← smul_sub]
    rfl
  have hw_sq : ‖w‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(w : ℝ → lp (fun _ : ℕ => ℝ) 2) t‖ ^ 2 := by
    have h0 := kinetic_eq_norm_sq_add_lifted (0 : SquaredSeminorm (lp (fun _ : ℕ => ℝ) 2)) w
    simp only [kinetic_def, SquaredSeminorm.zero_apply, intervalIntegral.integral_zero,
      add_zero] at h0
    change _ = ‖w‖ ^ 2 + (0 : LiftedSquaredSeminorm (lp (fun _ : ℕ => ℝ) 2)) w at h0
    rw [LiftedSquaredSeminorm.zero_apply, add_zero] at h0
    exact h0.symm
  rw [hw_sq, intervalIntegral.integral_of_le zero_le_one]
  have hae_norm : (fun t => ‖(w : ℝ → lp (fun _ : ℕ => ℝ) 2) t‖ ^ 2) =ᵐ[unitIntervalMeasure]
      fun t => t ^ 2 * ‖d‖ ^ 2 := by
    filter_upwards [hae] with t ht
    rw [ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change ∫ t, ‖(w : ℝ → lp (fun _ : ℕ => ℝ) 2) t‖ ^ 2 ∂unitIntervalMeasure = 2 / 3
  rw [integral_congr_ae hae_norm, unitIntervalMeasure_def,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const, integral_pow]
  have hd : ‖d‖ ^ 2 = 2 := norm_sq_l2UnitVec_sub hij
  rw [hd]
  norm_num

/-- The image `{φ(vₙ) : n ∈ ℕ}` is not compact in `L²([0, 1], ℓ₂)`, showing that `φ` is not
weak-to-norm continuous on infinite-dimensional spaces. -/
theorem not_isCompact_range_volterraOp_l2BasisVelocity :
    ¬ IsCompact (range fun n => volterraOp (l2BasisVelocity n)) := by
  intro hcomp
  obtain ⟨u, _, φ, hφ_mono, hφ_conv⟩ :=
    hcomp.tendsto_subseq (fun n => mem_range_self n)
  have hcauchy := hφ_conv.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
  have hdist := hN (N + 1) (Nat.le_add_right N 1) N le_rfl
  rw [dist_eq_norm] at hdist
  have hne : φ (N + 1) ≠ φ N := (hφ_mono (Nat.lt_succ_self N)).ne'
  have hsq := norm_sq_volterraOp_l2BasisVelocity_sub hne
  have hlt : ‖volterraOp (l2BasisVelocity (φ (N + 1))) -
      volterraOp (l2BasisVelocity (φ N))‖ ^ 2 < (1 / 2) ^ 2 :=
    pow_lt_pow_left₀ hdist (norm_nonneg _) (by norm_num)
  linarith

end L2Counterexample

section SimpleDenseAndVolterraClosed

/-- Simple functions are dense in `L²([0, 1], X)`. -/
theorem simpleFunc_dense_L2Unit {X : Type*} [NormedAddCommGroup X] :
    Dense (MeasureTheory.Lp.simpleFunc X 2 unitIntervalMeasure : Set (L2Unit X)) :=
  MeasureTheory.Lp.simpleFunc.dense (by norm_num)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For `x' ∈ X*` and `t ∈ [0, 1]`, the map `w ↦ x'(φ(w)(t))` defines a continuous linear
functional on `L²([0, 1], X)`. -/
@[expose]
noncomputable def evalDualVolterraFunctional (x' : StrongDual ℝ X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StrongDual ℝ (L2Unit X) :=
  LinearMap.mkContinuous
    { toFun := fun w => x' (volterraPt w t)
      map_add' := fun u w => by rw [volterraPt_add u w ht0 ht1, map_add]
      map_smul' := fun c w => by rw [volterraPt_smul c w ht0 ht1, map_smul, RingHom.id_apply] }
    ‖x'‖
    (fun w => by
      change ‖x' (volterraPt w t)‖ ≤ ‖x'‖ * ‖w‖
      calc ‖x' (volterraPt w t)‖ ≤ ‖x'‖ * ‖volterraPt w t‖ := x'.le_opNorm _
        _ ≤ ‖x'‖ * ‖w‖ := mul_le_mul_of_nonneg_left (norm_volterraPt_le w ht0 ht1) (norm_nonneg _))

@[simp]
theorem evalDualVolterraFunctional_apply (x' : StrongDual ℝ X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w : L2Unit X) :
    evalDualVolterraFunctional x' t ht0 ht1 w = x' (volterraPt w t) := rfl

theorem evalDualVolterraFunctional_eq_integral [CompleteSpace X] (x' : StrongDual ℝ X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w : L2Unit X) :
    evalDualVolterraFunctional x' t ht0 ht1 w = ∫ s in (0 : ℝ)..t, x' ((w : ℝ → X) s) := by
  rw [evalDualVolterraFunctional_apply, volterraPt_def]
  exact (x'.intervalIntegral_comp_comm (intervalIntegrable_of_mem_L2Unit w ht0 ht1)).symm

/-- Weak convergence `vₙ →_w v₀` in `L²([0, 1], X)` implies weak convergence `φ(vₙ)(t) →_w φ(v₀)(t)`
in `X` for every `t ∈ [0, 1]`. -/
theorem tendsto_dual_volterraPt_of_tendsto_weak {v : ℕ → L2Unit X} {v₀ : L2Unit X}
    (hw : Tendsto (fun n => toWeakSpace ℝ (L2Unit X) (v n)) atTop
      (nhds (toWeakSpace ℝ (L2Unit X) v₀)))
    (x' : StrongDual ℝ X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n => x' (volterraPt (v n) t)) atTop (nhds (x' (volterraPt v₀ t))) := by
  let L : StrongDual ℝ (L2Unit X) := evalDualVolterraFunctional x' t ht0 ht1
  have hcont : Continuous fun u : WeakSpace ℝ (L2Unit X) => L ((toWeakSpace ℝ (L2Unit X)).symm u) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (L2Unit X)).flip L
  exact hcont.continuousAt.tendsto.comp hw

private theorem exists_subseq_volterraPt_ae_tendsto {v : ℕ → L2Unit X} {u₀ : L2Unit X}
    (hn : Tendsto (fun n => volterraOp (v n)) atTop (nhds u₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂unitIntervalMeasure,
      Tendsto (fun k => volterraPt (v (φ k)) t) atTop (nhds ((u₀ : ℝ → X) t)) := by
  have heLp : Tendsto (fun n => eLpNorm ((volterraOp (v n) : ℝ → X) - (u₀ : ℝ → X)) 2
      unitIntervalMeasure) atTop (nhds 0) := by
    have hnorm : Tendsto (fun n => ‖volterraOp (v n) - u₀‖) atTop (nhds 0) := by
      simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hn
    have hcongr : (fun n => eLpNorm ((volterraOp (v n) : ℝ → X) - (u₀ : ℝ → X)) 2
        unitIntervalMeasure) =
        fun n => ENNReal.ofReal ‖volterraOp (v n) - u₀‖ := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (volterraOp (v n)) u₀).symm
    rw [hcongr]
    have hcomp : Tendsto (fun n => ENNReal.ofReal ‖volterraOp (v n) - u₀‖) atTop
        (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    simpa only [ENNReal.ofReal_zero] using hcomp
  have hmeas : TendstoInMeasure unitIntervalMeasure
      (fun n => (volterraOp (v n) : ℝ → X)) atTop (u₀ : ℝ → X) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [hφ_ae, ae_all_iff.mpr fun k => volterraOp_ae_eq (v (φ k))] with t ht hpt
  simpa [hpt] using ht

/-- The Volterra operator `φ : L²([0, 1], X) →L[ℝ] L²([0, 1], X)` is sequentially weak-to-norm
closed: if `vₙ →_w v₀` weakly and `φ(vₙ) → u₀` in norm, then `u₀ = φ(v₀)`. -/
theorem volterraOp_seqWeakToNormClosed {v : ℕ → L2Unit X} {v₀ u₀ : L2Unit X}
    (hw : Tendsto (fun n => toWeakSpace ℝ (L2Unit X) (v n)) atTop
      (nhds (toWeakSpace ℝ (L2Unit X) v₀)))
    (hn : Tendsto (fun n => volterraOp (v n)) atTop (nhds u₀)) :
    u₀ = volterraOp v₀ := by
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_subseq_volterraPt_ae_tendsto hn
  refine Lp.ext ?_
  filter_upwards [hφ_ae, volterraOp_ae_eq v₀, ae_restrict_mem measurableSet_Ioc] with t ht hv₀ hIoc
  rw [hv₀]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun x' => ?_
  have h1 : Tendsto (fun k => x' (volterraPt (v (φ k)) t)) atTop (nhds (x' ((u₀ : ℝ → X) t))) :=
    x'.continuous.continuousAt.tendsto.comp ht
  have h2 : Tendsto (fun k => x' (volterraPt (v (φ k)) t)) atTop (nhds (x' (volterraPt v₀ t))) :=
    (tendsto_dual_volterraPt_of_tendsto_weak hw x' hIoc.1.le hIoc.2).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

end SimpleDenseAndVolterraClosed

section CompleteSquaredSeminorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem sqrt_subadditive_of_nonneg_convex_homog {g : X → ℝ}
    (hnonneg : ∀ x, 0 ≤ g x) (hconv : ConvexOn ℝ univ g)
    (hhomog : ∀ (t : ℝ) (x : X), g (t • x) = t ^ 2 * g x) (x y : X) :
    Real.sqrt (g (x + y)) ≤ Real.sqrt (g x) + Real.sqrt (g y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a : ℝ := Real.sqrt (g x) + ε / 2
  let b : ℝ := Real.sqrt (g y) + ε / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith [Real.sqrt_nonneg (g x)]
  have hb : 0 < b := by
    dsimp only [b]
    linarith [Real.sqrt_nonneg (g y)]
  have hab : 0 < a + b := add_pos ha hb
  have hgx : g x ≤ a ^ 2 := by
    have h1 : Real.sqrt (g x) ≤ a := by
      dsimp only [a]
      linarith
    calc g x = (Real.sqrt (g x)) ^ 2 := (Real.sq_sqrt (hnonneg x)).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hgy : g y ≤ b ^ 2 := by
    have h1 : Real.sqrt (g y) ≤ b := by
      dsimp only [b]
      linarith
    calc g y = (Real.sqrt (g y)) ^ 2 := (Real.sq_sqrt (hnonneg y)).symm
      _ ≤ b ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hdecomp : x + y = (a + b) • ((a / (a + b)) • (a⁻¹ • x) + (b / (a + b)) • (b⁻¹ • y)) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    field_simp [ha.ne', hb.ne', hab.ne']
    simp
  have hc := hconv.2 (mem_univ (a⁻¹ • x)) (mem_univ (b⁻¹ • y))
    (div_nonneg ha.le hab.le) (div_nonneg hb.le hab.le)
    (by rw [← add_div]; exact div_self hab.ne')
  have hterm1 : g (a⁻¹ • x) ≤ 1 := by
    rw [hhomog, inv_pow]
    calc (a ^ 2)⁻¹ * g x ≤ (a ^ 2)⁻¹ * a ^ 2 :=
          mul_le_mul_of_nonneg_left hgx (inv_nonneg.mpr (sq_nonneg a))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ha.ne')
  have hterm2 : g (b⁻¹ • y) ≤ 1 := by
    rw [hhomog, inv_pow]
    calc (b ^ 2)⁻¹ * g y ≤ (b ^ 2)⁻¹ * b ^ 2 :=
          mul_le_mul_of_nonneg_left hgy (inv_nonneg.mpr (sq_nonneg b))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hb.ne')
  have hmid : g ((a / (a + b)) • (a⁻¹ • x) + (b / (a + b)) • (b⁻¹ • y)) ≤ 1 := by
    simp only [smul_eq_mul] at hc
    calc g ((a / (a + b)) • (a⁻¹ • x) + (b / (a + b)) • (b⁻¹ • y))
        ≤ a / (a + b) * g (a⁻¹ • x) + b / (a + b) * g (b⁻¹ • y) := hc
      _ ≤ a / (a + b) * 1 + b / (a + b) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hterm1 (div_nonneg ha.le hab.le))
          (mul_le_mul_of_nonneg_left hterm2 (div_nonneg hb.le hab.le))
      _ = 1 := by rw [mul_one, mul_one, ← add_div, div_self hab.ne']
  have hgxy : g (x + y) ≤ (a + b) ^ 2 := by
    rw [hdecomp, hhomog]
    nlinarith [sq_nonneg (a + b)]
  have hsqrt : Real.sqrt (g (x + y)) ≤ a + b := Real.sqrt_le_iff.mpr ⟨hab.le, hgxy⟩
  have hab_eq : a + b = Real.sqrt (g x) + Real.sqrt (g y) + ε := by
    dsimp only [a, b]
    ring
  linarith

private theorem continuous_of_nonneg_convex_homog_continuousAt_zero {g : X → ℝ}
    (hnonneg : ∀ x, 0 ≤ g x) (hconv : ConvexOn ℝ univ g)
    (hhomog : ∀ (t : ℝ) (x : X), g (t • x) = t ^ 2 * g x)
    (hcont0 : ContinuousAt g 0) :
    Continuous g := by
  have hg0 : g 0 = 0 := by simpa using hhomog 0 0
  have hsqrt0 : ContinuousAt (fun x => Real.sqrt (g x)) 0 :=
    Real.continuous_sqrt.continuousAt.comp hcont0
  rw [Metric.continuousAt_iff] at hsqrt0
  obtain ⟨δ, hδ_pos, hδ⟩ := hsqrt0 1 zero_lt_one
  have hlip : ∀ z : X, Real.sqrt (g z) ≤ (2 / δ) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · simp [hz, hg0]
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      set c : ℝ := (δ / 2) / ‖z‖
      have hc_pos : 0 < c := div_pos (half_pos hδ_pos) hnz
      have hdist : dist (c • z) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        calc c * ‖z‖ = δ / 2 := div_mul_cancel₀ _ hnz.ne'
          _ < δ := half_lt_self hδ_pos
      have h1 : Real.sqrt (g (c • z)) < 1 := by
        have hd := hδ hdist
        simpa [hg0, Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hd
      have h2 : Real.sqrt (g (c • z)) = c * Real.sqrt (g z) := by
        rw [hhomog, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
      rw [h2] at h1
      calc Real.sqrt (g z) = (c * Real.sqrt (g z)) / c := by field_simp [hc_pos.ne']
        _ ≤ 1 / c := div_le_div_of_nonneg_right h1.le hc_pos.le
        _ = (2 / δ) * ‖z‖ := by
          simp only [c]
          field_simp [hδ_pos.ne', hnz.ne']
  have hpos : 0 < 2 / δ + 1 := add_pos (div_pos two_pos hδ_pos) zero_lt_one
  have hcont_sqrt : Continuous (fun x => Real.sqrt (g x)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (2 / δ + 1), div_pos hε hpos, fun y hy => ?_⟩
    have htri1 := sqrt_subadditive_of_nonneg_convex_homog hnonneg hconv hhomog (y - x) x
    have htri2 := sqrt_subadditive_of_nonneg_convex_homog hnonneg hconv hhomog (x - y) y
    have hsymm : g (y - x) = g (x - y) := by
      have : y - x = (-1 : ℝ) • (x - y) := by simp
      rw [this, hhomog]
      norm_num
    rw [sub_add_cancel] at htri1 htri2
    rw [hsymm] at htri1
    rw [Real.dist_eq]
    have habs : |Real.sqrt (g y) - Real.sqrt (g x)| ≤ Real.sqrt (g (x - y)) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [dist_eq_norm, norm_sub_rev] at hy
    calc |Real.sqrt (g y) - Real.sqrt (g x)|
        ≤ Real.sqrt (g (x - y)) := habs
      _ ≤ (2 / δ) * ‖x - y‖ := hlip (x - y)
      _ ≤ (2 / δ + 1) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (2 / δ + 1) * (ε / (2 / δ + 1)) :=
          mul_lt_mul_of_pos_left hy hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have heq : g = fun x => (Real.sqrt (g x)) ^ 2 := by
    ext x
    exact (Real.sq_sqrt (hnonneg x)).symm
  rw [heq]
  exact hcont_sqrt.pow 2

/-- The space `(P, ρ̄)` of squared continuous seminorms on `X` is a complete metric space. -/
noncomputable instance instCompleteSpaceSquaredSeminorm : CompleteSpace (SquaredSeminorm X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun p hp => ?_
  let B : Set X := Metric.closedBall (0 : X) 1
  have hp_ball : ∀ x ∈ B, CauchySeq (fun n => p n x) := by
    intro x hx
    rw [Metric.cauchySeq_iff] at hp ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hp ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (SquaredSeminorm.abs_sub_le_dist (p m) (p n) hx).trans_lt (hN m hm n hn)
  let p₀ : X → ℝ := fun x => limUnder atTop (fun n => p n x)
  have hp₀ : ∀ x ∈ B, Tendsto (fun n => p n x) atTop (nhds (p₀ x)) := by
    intro x hx
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hp_ball x hx)
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  let pLimFun : X → ℝ := fun x => ‖x‖ ^ 2 * p₀ (‖x‖⁻¹ • x)
  have hpLim_tendsto : ∀ x : X, Tendsto (fun n => p n x) atTop (nhds (pLimFun x)) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp [pLimFun]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu : ‖x‖⁻¹ • x ∈ B := by
        simp [B, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hseq : (fun n => p n x) = fun n => ‖x‖ ^ 2 * p n (‖x‖⁻¹ • x) := by
        ext n
        have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
          rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
        conv_lhs => rw [hx_eq]
        exact (p n).map_smul ‖x‖ (‖x‖⁻¹ • x)
      rw [hseq]
      exact tendsto_const_nhds.mul (hp₀ (‖x‖⁻¹ • x) hu)
  have hnonneg : ∀ x : X, 0 ≤ pLimFun x := fun x =>
    ge_of_tendsto' (hpLim_tendsto x) fun n => (p n).nonneg x
  have hhomog : ∀ (t : ℝ) (x : X), pLimFun (t • x) = t ^ 2 * pLimFun x := by
    intro t x
    have h1 := hpLim_tendsto (t • x)
    have h2 : Tendsto (fun n => p n (t • x)) atTop (nhds (t ^ 2 * pLimFun x)) := by
      have hseq : (fun n => p n (t • x)) = fun n => t ^ 2 * p n x := by
        ext n
        exact (p n).map_smul t x
      rw [hseq]
      exact tendsto_const_nhds.mul (hpLim_tendsto x)
    exact tendsto_nhds_unique h1 h2
  have hconv : ConvexOn ℝ univ pLimFun := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    refine le_of_tendsto_of_tendsto' (hpLim_tendsto (a • x + b • y))
      ((tendsto_const_nhds.mul (hpLim_tendsto x)).add
        (tendsto_const_nhds.mul (hpLim_tendsto y))) fun n => ?_
    simpa [smul_eq_mul] using (p n).convex.2 (mem_univ x) (mem_univ y) ha hb hab
  have hunif : TendstoUniformlyOn (fun n x => p n x) pLimFun atTop B := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hp
    obtain ⟨N, hN⟩ := hp (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlim : Tendsto (fun m => |p n x - p m x|) atTop (nhds |p n x - pLimFun x|) :=
      (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp
        (hpLim_tendsto x)
    have hle : |p n x - pLimFun x| ≤ ε / 2 := by
      refine le_of_tendsto hlim ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm => ?_⟩
      exact (SquaredSeminorm.abs_sub_le_dist (p n) (p m) hx).trans (hN n hn m hm).le
    exact hle.trans_lt (half_lt_self hε)
  have hcontOn : ContinuousOn pLimFun B :=
    hunif.continuousOn
      (Filter.Eventually.of_forall fun n => (p n).continuous.continuousOn).frequently
  have hcont0 : ContinuousAt pLimFun 0 :=
    hcontOn.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have hcont : Continuous pLimFun :=
    continuous_of_nonneg_convex_homog_continuousAt_zero hnonneg hconv hhomog hcont0
  let pLim : SquaredSeminorm X :=
    { toFun := pLimFun
      nonneg' := hnonneg
      convex' := hconv
      continuous' := hcont
      homog' := hhomog }
  refine ⟨pLim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  have hle : dist (p n) pLim ≤ ε / 2 := by
    refine csSup_le (squaredSeminormDist_nonempty (p n) pLim) ?_
    rintro r ⟨x, hx, rfl⟩
    have hd := hN n hn x hx
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd.le
  exact hle.trans_lt (half_lt_self hε)

/-- The lifted perturbation cone `(𝒫, ρ)` is a complete metric space. -/
noncomputable instance instCompleteSpaceLiftedSquaredSeminorm :
    CompleteSpace (LiftedSquaredSeminorm X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun p hp => ?_
  have hbase : CauchySeq (fun n => (p n).base) := by
    rw [Metric.cauchySeq_iff] at hp ⊢
    simpa only [LiftedSquaredSeminorm.dist_def] using hp
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hbase
  refine ⟨⟨b⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hb ⊢
  simpa only [LiftedSquaredSeminorm.dist_def] using hb

end CompleteSquaredSeminorm

section FatouAndSemicontinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem measurable_indicator_potential_integrand {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (c : ℝ) (v : L2Unit X) :
    Measurable ((Ioc (0 : ℝ) 1).indicator
      fun t => (f (volterraPt v t) - (c : EReal)).toENNReal) := by
  have hcont_sub : Continuous ((Ioc (0 : ℝ) 1).domRestrict (volterraPt v)) :=
    ((continuousOn_volterraPt v).mono Ioc_subset_Icc_self).domRestrict
  have hlsc_sub : LowerSemicontinuous fun t : Ioc (0 : ℝ) 1 =>
      f ((Ioc (0 : ℝ) 1).domRestrict (volterraPt v) t) :=
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun y =>
      hcont_sub.isOpen_preimage _ (hf_lsc.isOpen_preimage y)
  have hmeas_sub : Measurable fun t : Ioc (0 : ℝ) 1 =>
      (f (volterraPt v (t : ℝ)) - (c : EReal)).toENNReal :=
    measurable_ereal_toENNReal.comp (hlsc_sub.measurable.sub measurable_const)
  have heq : ((Ioc (0 : ℝ) 1).indicator
      fun t => (f (volterraPt v t) - (c : EReal)).toENNReal) =
      fun t : ℝ => if ht : t ∈ Ioc (0 : ℝ) 1 then
        (f (volterraPt v ((⟨t, ht⟩ : Ioc (0 : ℝ) 1) : ℝ)) - (c : EReal)).toENNReal else 0 := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
  rw [heq]
  exact Measurable.dite hmeas_sub measurable_const measurableSet_Ioc

omit [NormedSpace ℝ X] in
private theorem toENNReal_sub_le_liminf_of_lsc {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (nhds x₀)) :
    (f x₀ - (c : EReal)).toENNReal ≤
      Filter.liminf (fun n => (f (x n) - (c : EReal)).toENNReal) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  lift r to ℝ≥0 using hr.ne_top
  have hlt : ((c + (r : ℝ) : ℝ) : EReal) < f x₀ := by
    by_contra hle
    push Not at hle
    rw [EReal.coe_add, add_comm] at hle
    have hsub : f x₀ - (c : EReal) ≤ (((r : ℝ≥0) : ℝ≥0∞) : EReal) :=
      EReal.sub_le_of_le_add hle
    have hto : (f x₀ - (c : EReal)).toENNReal ≤ (r : ℝ≥0∞) := by
      calc (f x₀ - (c : EReal)).toENNReal ≤ (((r : ℝ≥0) : ℝ≥0∞) : EReal).toENNReal :=
            EReal.toENNReal_le_toENNReal hsub
        _ = (r : ℝ≥0∞) := EReal.toENNReal_coe
    exact not_lt_of_ge hto hr
  have hev : ∀ᶠ n in atTop, ((c + (r : ℝ) : ℝ) : EReal) < f (x n) :=
    hx.eventually (hf_lsc x₀ ((c + (r : ℝ) : ℝ) : EReal) hlt)
  have hev' : ∀ᶠ n in atTop, (r : ℝ≥0∞) ≤ (f (x n) - (c : EReal)).toENNReal := by
    filter_upwards [hev] with n hn
    cases hfn : f (x n) with
    | bot =>
      rw [hfn] at hn
      exact False.elim (not_lt_of_ge bot_le hn)
    | top => simp
    | coe y =>
      rw [hfn, EReal.coe_lt_coe_iff] at hn
      have hyc : c ≤ y := EReal.coe_le_coe_iff.mp (hfn ▸ hc (x n))
      have hdiff : ((y : EReal) - (c : EReal)).toENNReal = ENNReal.ofReal (y - c) := by
        rw [← EReal.coe_sub y c, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hyc)]
        exact EReal.toENNReal_coe (x := NNReal.mk (y - c) (sub_nonneg.mpr hyc))
      rw [hdiff, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev'

/-- Fatou-type lower semicontinuity of the potential functional `F` along sequences whose
Volterra primitives converge in `L²([0, 1], X)`. -/
theorem potential_le_liminf_of_volterraOp_tendsto {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    {v : ℕ → L2Unit X} {v₀ : L2Unit X}
    (hv : Tendsto (fun n => volterraOp (v n)) atTop (nhds (volterraOp v₀))) :
    potential f v₀ ≤ Filter.liminf (fun n => potential f (v n)) atTop := by
  set L : EReal := Filter.liminf (fun n => potential f (v n)) atTop
  obtain ⟨ψ, hψ_lim, hψ_tendsto⟩ :=
    exists_seq_tendsto_liminf (f := atTop) (u := fun n => potential f (v n))
  have hvψ : Tendsto (fun k => volterraOp (v (ψ k))) atTop (nhds (volterraOp v₀)) :=
    hv.comp hψ_tendsto
  obtain ⟨η, hη_mono, hη_ae⟩ := exists_subseq_volterraPt_ae_tendsto hvψ
  let φ : ℕ → ℕ := ψ ∘ η
  have hφ_lim : Tendsto (fun m => potential f (v (φ m))) atTop (nhds L) :=
    hψ_lim.comp hη_mono.tendsto_atTop
  have hφ_ae : ∀ᵐ t ∂unitIntervalMeasure,
      Tendsto (fun m => volterraPt (v (φ m)) t) atTop (nhds (volterraPt v₀ t)) := by
    filter_upwards [hη_ae, volterraOp_ae_eq v₀] with t ht hv₀
    simpa [φ, hv₀] using ht
  let g : ℕ → ℝ → ℝ≥0∞ := fun m => (Ioc (0 : ℝ) 1).indicator
    fun t => (f (volterraPt (v (φ m)) t) - (c : EReal)).toENNReal
  let g₀ : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator
    fun t => (f (volterraPt v₀ t) - (c : EReal)).toENNReal
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m =>
    measurable_indicator_potential_integrand hf_lsc c (v (φ m))
  have hae_liminf : g₀ ≤ᵐ[volume] fun t => Filter.liminf (fun m => g m t) atTop := by
    have hrest : ∀ᵐ t ∂unitIntervalMeasure,
        g₀ t ≤ Filter.liminf (fun m => g m t) atTop := by
      filter_upwards [hφ_ae, ae_restrict_mem measurableSet_Ioc] with t ht hIoc
      simp only [g, g₀, indicator_of_mem hIoc]
      exact toENNReal_sub_le_liminf_of_lsc hf_lsc hc ht
    rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc] at hrest
    filter_upwards [hrest] with t ht
    by_cases hIoc : t ∈ Ioc (0 : ℝ) 1
    · exact ht hIoc
    · simp [g₀, indicator_of_notMem hIoc]
  have hfatou : ∫⁻ t, g₀ t ≤ Filter.liminf (fun m => ∫⁻ t, g m t) atTop :=
    (lintegral_mono_ae hae_liminf).trans (MeasureTheory.lintegral_liminf_le hg_meas)
  have hint_eq : ∀ w : L2Unit X,
      (∫⁻ t, (Ioc (0 : ℝ) 1).indicator
        (fun s => (f (volterraPt w s) - (c : EReal)).toENNReal) t) =
      ∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt w t) - (c : EReal)).toENNReal := fun w =>
    lintegral_indicator measurableSet_Ioc _
  have hpot_seq : (fun m => potential f (v (φ m))) =
      fun m => (c : EReal) + (∫⁻ t, g m t).toEReal := by
    ext m
    rw [potential_eq_of_lowerBound hc, hint_eq]
  have hpot0 : potential f v₀ = (c : EReal) + (∫⁻ t, g₀ t).toEReal := by
    rw [potential_eq_of_lowerBound hc, hint_eq]
  rw [hpot0]
  have hmono : Monotone fun r : ℝ≥0∞ => (c : EReal) + r.toEReal := fun a b hab =>
    add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab) _
  have hcont : Continuous fun r : ℝ≥0∞ => (c : EReal) + r.toEReal :=
    continuous_iff_continuousAt.mpr fun r =>
      (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top c))
        (Or.inl (EReal.coe_ne_bot c))).comp
        (continuousAt_const.prodMk continuous_coe_ennreal_ereal.continuousAt)
  have hlim_shift : Tendsto (fun m => (c : EReal) + (∫⁻ t, g m t).toEReal) atTop (nhds L) := by
    simpa [hpot_seq] using hφ_lim
  have hliminf_eq : Filter.liminf (fun m => (c : EReal) + (∫⁻ t, g m t).toEReal) atTop = L :=
    hlim_shift.liminf_eq
  calc (c : EReal) + (∫⁻ t, g₀ t).toEReal
      ≤ (c : EReal) + (Filter.liminf (fun m => ∫⁻ t, g m t) atTop).toEReal :=
        hmono hfatou
    _ = Filter.liminf (fun m => (c : EReal) + (∫⁻ t, g m t).toEReal) atTop :=
        hmono.map_liminf_of_continuousAt (F := atTop) (fun m => ∫⁻ t, g m t) hcont.continuousAt
    _ = L := hliminf_eq

/-- The potential functional `F : L²([0, 1], X) → EReal` is norm lower semicontinuous. -/
theorem potential_lowerSemicontinuous {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) :
    LowerSemicontinuous (potential f) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  refine IsSeqClosed.isClosed fun v v₀ hv_mem hv_lim => ?_
  have hvol : Tendsto (fun n => volterraOp (v n)) atTop (nhds (volterraOp v₀)) :=
    (volterraOp.continuous.continuousAt.tendsto).comp hv_lim
  have hle := potential_le_liminf_of_volterraOp_tendsto hf_lsc hc hvol
  have hliminf : Filter.liminf (fun n => potential f (v n)) atTop ≤ a := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := (hb.and (Filter.Eventually.of_forall hv_mem)).exists
    exact hn.1.trans hn.2
  exact hle.trans hliminf

/-- The perturbed kinetic energy `K_p : L²([0, 1], X) → ℝ` is convex on `L²([0, 1], X)`. -/
theorem kinetic_convexOn (p : SquaredSeminorm X) :
    ConvexOn ℝ univ (kinetic p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [kinetic_eq_norm_sq_add_lifted, smul_eq_mul]
  have hnorm_tri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, Real.norm_eq_abs,
          abs_of_nonneg hb]
  have hnorm_sq : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    have h1 : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
    have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
        a * b * (‖u‖ - ‖v‖) ^ 2 := by
      calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2
          = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - (a * ‖u‖ + b * ‖v‖) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u‖ - ‖v‖))]
  have hlift : (⟨p⟩ : LiftedSquaredSeminorm X) (a • u + b • v) ≤
      a * (⟨p⟩ : LiftedSquaredSeminorm X) u + b * (⟨p⟩ : LiftedSquaredSeminorm X) v := by
    simp only [LiftedSquaredSeminorm.apply_def, intervalIntegral.integral_of_le zero_le_one]
    have hae : (fun t => p (((a • u + b • v : L2Unit X) : ℝ → X) t)) ≤ᵐ[unitIntervalMeasure]
        fun t => a * p ((u : ℝ → X) t) + b * p ((v : ℝ → X) t) := by
      filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v] with
        t hadd hsm1 hsm2
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
      simpa [smul_eq_mul] using p.convex.2 (mem_univ ((u : ℝ → X) t)) (mem_univ ((v : ℝ → X) t))
        ha hb hab
    have hint1 : Integrable (fun t => p ((u : ℝ → X) t)) unitIntervalMeasure :=
      integrableOn_squaredSeminorm_comp p u
    have hint2 : Integrable (fun t => p ((v : ℝ → X) t)) unitIntervalMeasure :=
      integrableOn_squaredSeminorm_comp p v
    have hint_comb : Integrable (fun t => p (((a • u + b • v : L2Unit X) : ℝ → X) t))
        unitIntervalMeasure :=
      integrableOn_squaredSeminorm_comp p (a • u + b • v)
    change ∫ t, p (((a • u + b • v : L2Unit X) : ℝ → X) t) ∂unitIntervalMeasure ≤
      a * ∫ t, p ((u : ℝ → X) t) ∂unitIntervalMeasure +
        b * ∫ t, p ((v : ℝ → X) t) ∂unitIntervalMeasure
    calc ∫ t, p (((a • u + b • v : L2Unit X) : ℝ → X) t) ∂unitIntervalMeasure
        ≤ ∫ t, (a * p ((u : ℝ → X) t) + b * p ((v : ℝ → X) t)) ∂unitIntervalMeasure :=
          integral_mono_ae hint_comb ((hint1.const_mul a).add (hint2.const_mul b)) hae
      _ = a * ∫ t, p ((u : ℝ → X) t) ∂unitIntervalMeasure +
            b * ∫ t, p ((v : ℝ → X) t) ∂unitIntervalMeasure := by
          rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul,
            integral_const_mul]
  linarith

private theorem abs_lifted_sub_le (p : SquaredSeminorm X) (u v : L2Unit X) {η : ℝ} (hη : 0 < η) :
    |(⟨p⟩ : LiftedSquaredSeminorm X) u - (⟨p⟩ : LiftedSquaredSeminorm X) v| ≤
      dist p 0 * (η⁻¹ * ‖u - v‖ ^ 2 + 2 * η * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
  simp only [LiftedSquaredSeminorm.apply_def, intervalIntegral.integral_of_le zero_le_one]
  have hint_u : Integrable (fun t => p ((u : ℝ → X) t)) unitIntervalMeasure :=
    integrableOn_squaredSeminorm_comp p u
  have hint_v : Integrable (fun t => p ((v : ℝ → X) t)) unitIntervalMeasure :=
    integrableOn_squaredSeminorm_comp p v
  change |∫ t, p ((u : ℝ → X) t) ∂unitIntervalMeasure -
      ∫ t, p ((v : ℝ → X) t) ∂unitIntervalMeasure| ≤ _
  rw [← integral_sub hint_u hint_v]
  have hpt : (fun t => ‖p ((u : ℝ → X) t) - p ((v : ℝ → X) t)‖) ≤ᵐ[unitIntervalMeasure]
      fun t => dist p 0 * (η⁻¹ * ‖((u - v : L2Unit X) : ℝ → X) t‖ ^ 2 +
        2 * η * (‖(u : ℝ → X) t‖ ^ 2 + ‖(v : ℝ → X) t‖ ^ 2)) := by
    filter_upwards [Lp.coeFn_sub u v] with t hsub
    rw [Real.norm_eq_abs, hsub, Pi.sub_apply]
    set q := p.toSeminorm
    have hdiff_sq : |p ((u : ℝ → X) t) - p ((v : ℝ → X) t)| =
        |q ((u : ℝ → X) t) - q ((v : ℝ → X) t)| * (q ((u : ℝ → X) t) + q ((v : ℝ → X) t)) := by
      have hu_sq : p ((u : ℝ → X) t) = (q ((u : ℝ → X) t)) ^ 2 := (p.sq_toSeminorm _).symm
      have hv_sq : p ((v : ℝ → X) t) = (q ((v : ℝ → X) t)) ^ 2 := (p.sq_toSeminorm _).symm
      rw [hu_sq, hv_sq, sq_sub_sq, abs_mul,
        abs_of_nonneg (add_nonneg (apply_nonneg q _) (apply_nonneg q _)), mul_comm]
    have hq_diff : |q ((u : ℝ → X) t) - q ((v : ℝ → X) t)| ≤ q ((u : ℝ → X) t - (v : ℝ → X) t) := by
      have h1 : q ((u : ℝ → X) t) ≤ q ((u : ℝ → X) t - (v : ℝ → X) t) + q ((v : ℝ → X) t) := by
        simpa using map_add_le_add q ((u : ℝ → X) t - (v : ℝ → X) t) ((v : ℝ → X) t)
      have h2 : q ((v : ℝ → X) t) ≤ q ((u : ℝ → X) t - (v : ℝ → X) t) + q ((u : ℝ → X) t) := by
        have hneg : q ((v : ℝ → X) t - (u : ℝ → X) t) = q ((u : ℝ → X) t - (v : ℝ → X) t) := by
          simpa using map_neg_eq_map q ((u : ℝ → X) t - (v : ℝ → X) t)
        rw [← hneg]
        simpa using map_add_le_add q ((v : ℝ → X) t - (u : ℝ → X) t) ((u : ℝ → X) t)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hq_bound : ∀ z : X, q z ≤ Real.sqrt (dist p 0) * ‖z‖ := by
      intro z
      have hpz := p.apply_le_dist_zero_mul_norm_sq z
      calc q z = Real.sqrt (p z) := rfl
        _ ≤ Real.sqrt (dist p 0 * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hpz
        _ = Real.sqrt (dist p 0) * ‖z‖ := by
          rw [Real.sqrt_mul dist_nonneg, Real.sqrt_sq (norm_nonneg z)]
    have hprod : |p ((u : ℝ → X) t) - p ((v : ℝ → X) t)| ≤
        dist p 0 * (‖(u : ℝ → X) t - (v : ℝ → X) t‖ *
          (‖(u : ℝ → X) t‖ + ‖(v : ℝ → X) t‖)) := by
      rw [hdiff_sq]
      calc |q ((u : ℝ → X) t) - q ((v : ℝ → X) t)| * (q ((u : ℝ → X) t) + q ((v : ℝ → X) t))
          ≤ (Real.sqrt (dist p 0) * ‖(u : ℝ → X) t - (v : ℝ → X) t‖) *
              (Real.sqrt (dist p 0) * ‖(u : ℝ → X) t‖ + Real.sqrt (dist p 0) * ‖(v : ℝ → X) t‖) :=
            mul_le_mul (hq_diff.trans (hq_bound _))
              (add_le_add (hq_bound _) (hq_bound _))
              (add_nonneg (apply_nonneg q _) (apply_nonneg q _))
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        _ = (Real.sqrt (dist p 0)) ^ 2 * (‖(u : ℝ → X) t - (v : ℝ → X) t‖ *
              (‖(u : ℝ → X) t‖ + ‖(v : ℝ → X) t‖)) := by ring
        _ = dist p 0 * (‖(u : ℝ → X) t - (v : ℝ → X) t‖ *
              (‖(u : ℝ → X) t‖ + ‖(v : ℝ → X) t‖)) := by
            rw [Real.sq_sqrt dist_nonneg]
    set A := ‖(u : ℝ → X) t - (v : ℝ → X) t‖
    set B := ‖(u : ℝ → X) t‖ + ‖(v : ℝ → X) t‖
    have hyoung : A * B ≤ η⁻¹ * A ^ 2 + η * B ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt η⁻¹ * A - Real.sqrt η * B) ^ 2 := sq_nonneg _
      have hsub : (Real.sqrt η⁻¹ * A - Real.sqrt η * B) ^ 2 =
          η⁻¹ * A ^ 2 + η * B ^ 2 - 2 * (A * B) := by
        calc (Real.sqrt η⁻¹ * A - Real.sqrt η * B) ^ 2
            = (Real.sqrt η⁻¹) ^ 2 * A ^ 2 + (Real.sqrt η) ^ 2 * B ^ 2 -
                2 * (Real.sqrt η⁻¹ * Real.sqrt η) * (A * B) := by ring
          _ = η⁻¹ * A ^ 2 + η * B ^ 2 - 2 * (A * B) := by
              rw [Real.sq_sqrt (inv_nonneg.mpr hη.le), Real.sq_sqrt hη.le,
                ← Real.sqrt_mul (inv_nonneg.mpr hη.le), inv_mul_cancel₀ hη.ne', Real.sqrt_one,
                mul_one]
      have hAB_nonneg : 0 ≤ A * B :=
        mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith
    have hB_sq : B ^ 2 ≤ 2 * (‖(u : ℝ → X) t‖ ^ 2 + ‖(v : ℝ → X) t‖ ^ 2) := by
      dsimp only [B]
      nlinarith [sq_nonneg (‖(u : ℝ → X) t‖ - ‖(v : ℝ → X) t‖)]
    exact hprod.trans (mul_le_mul_of_nonneg_left (by nlinarith) dist_nonneg)
  have hint_norm_sq : ∀ w : L2Unit X,
      ∫ t, ‖(w : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure = ‖w‖ ^ 2 := by
    intro w
    have h0 := kinetic_eq_norm_sq_add_lifted (0 : SquaredSeminorm X) w
    simp only [kinetic_def, SquaredSeminorm.zero_apply, intervalIntegral.integral_zero,
      add_zero] at h0
    change _ = ‖w‖ ^ 2 + (0 : LiftedSquaredSeminorm X) w at h0
    rw [LiftedSquaredSeminorm.zero_apply, add_zero, intervalIntegral.integral_of_le zero_le_one]
      at h0
    exact h0
  have h_int1 : Integrable (fun t => η⁻¹ * ‖((u - v : L2Unit X) : ℝ → X) t‖ ^ 2)
      unitIntervalMeasure :=
    ((Lp.memLp (u - v)).integrable_norm_pow (by norm_num)).const_mul η⁻¹
  have h_int2 : Integrable (fun t => 2 * η * (‖(u : ℝ → X) t‖ ^ 2 + ‖(v : ℝ → X) t‖ ^ 2))
      unitIntervalMeasure :=
    (((Lp.memLp u).integrable_norm_pow (by norm_num)).add
      ((Lp.memLp v).integrable_norm_pow (by norm_num))).const_mul (2 * η)
  have hint_rhs : Integrable (fun t => dist p 0 * (η⁻¹ * ‖((u - v : L2Unit X) : ℝ → X) t‖ ^ 2 +
      2 * η * (‖(u : ℝ → X) t‖ ^ 2 + ‖(v : ℝ → X) t‖ ^ 2))) unitIntervalMeasure :=
    (h_int1.add h_int2).const_mul _
  rw [← Real.norm_eq_abs]
  calc ‖∫ t, (p ((u : ℝ → X) t) - p ((v : ℝ → X) t)) ∂unitIntervalMeasure‖
      ≤ ∫ t, ‖p ((u : ℝ → X) t) - p ((v : ℝ → X) t)‖ ∂unitIntervalMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, dist p 0 * (η⁻¹ * ‖((u - v : L2Unit X) : ℝ → X) t‖ ^ 2 +
          2 * η * (‖(u : ℝ → X) t‖ ^ 2 + ‖(v : ℝ → X) t‖ ^ 2)) ∂unitIntervalMeasure :=
        integral_mono_ae (hint_u.sub hint_v).norm hint_rhs hpt
    _ = dist p 0 * (η⁻¹ * ‖u - v‖ ^ 2 + 2 * η * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
        rw [integral_const_mul, integral_add h_int1 h_int2, integral_const_mul, integral_const_mul,
          integral_add ((Lp.memLp u).integrable_norm_pow (by norm_num))
            ((Lp.memLp v).integrable_norm_pow (by norm_num)),
          hint_norm_sq (u - v), hint_norm_sq u, hint_norm_sq v]

/-- The perturbed kinetic energy `K_p : L²([0, 1], X) → ℝ` is norm continuous. -/
theorem kinetic_continuous (p : SquaredSeminorm X) :
    Continuous (kinetic p) := by
  have heq : kinetic p = fun v => ‖v‖ ^ 2 + (⟨p⟩ : LiftedSquaredSeminorm X) v := by
    ext v
    exact kinetic_eq_norm_sq_add_lifted p v
  rw [heq]
  refine (continuous_norm.pow 2).add ?_
  rw [Metric.continuous_iff]
  intro v ε hε
  set C : ℝ := dist p 0 + 1
  have hC : 0 < C := by positivity
  set R : ℝ := 2 * (2 * ‖v‖ ^ 2 + 3) + 1
  have hR : 0 < R := by positivity
  set η : ℝ := ε / (4 * C * R)
  have hη : 0 < η := div_pos hε (by positivity)
  set δ : ℝ := min 1 (Real.sqrt (ε / (2 * C * η⁻¹)))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hε (by positivity)))
  refine ⟨δ, hδ, fun u hu => ?_⟩
  rw [dist_eq_norm] at hu
  have hu_lt1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu_norm : ‖u‖ ≤ ‖v‖ + 1 := by
    calc ‖u‖ = ‖(u - v) + v‖ := by simp
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 + ‖v‖ := add_le_add_left hu_lt1.le ‖v‖
      _ = ‖v‖ + 1 := add_comm _ _
  have hu_sq : ‖u‖ ^ 2 ≤ (‖v‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
  have hsum_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ R := by
    dsimp only [R]
    nlinarith [norm_nonneg v]
  have hdiff_sq : ‖u - v‖ ^ 2 < ε / (2 * C * η⁻¹) := by
    have h1 : ‖u - v‖ < Real.sqrt (ε / (2 * C * η⁻¹)) := hu.trans_le (min_le_right _ _)
    calc ‖u - v‖ ^ 2 < (Real.sqrt (ε / (2 * C * η⁻¹))) ^ 2 :=
          pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
      _ = ε / (2 * C * η⁻¹) := Real.sq_sqrt (div_nonneg hε.le (by positivity))
  have h1 : dist p 0 * (η⁻¹ * ‖u - v‖ ^ 2) < ε / 2 := by
    calc dist p 0 * (η⁻¹ * ‖u - v‖ ^ 2)
        ≤ C * (η⁻¹ * ‖u - v‖ ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < C * (η⁻¹ * (ε / (2 * C * η⁻¹))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdiff_sq (inv_pos.mpr hη)) hC
      _ = ε / 2 := by field_simp [hC.ne', hη.ne']
  have h2 : dist p 0 * (2 * η * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ≤ ε / 2 := by
    calc dist p 0 * (2 * η * (‖u‖ ^ 2 + ‖v‖ ^ 2))
        ≤ C * (2 * η * R) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
            (by positivity) hC.le
      _ = ε / 2 := by
          simp only [η]
          field_simp [hC.ne', hR.ne']
          ring
  have habs := abs_lifted_sub_le p u v hη
  rw [Real.dist_eq]
  linarith [mul_add (dist p 0) (η⁻¹ * ‖u - v‖ ^ 2) (2 * η * (‖u‖ ^ 2 + ‖v‖ ^ 2))]

/-- The perturbed kinetic energy `K_p` is weakly lower semicontinuous on `L²([0, 1], X)`. -/
theorem kinetic_weak_lowerSemicontinuous (p : SquaredSeminorm X) :
    LowerSemicontinuous
      (fun u : WeakSpace ℝ (L2Unit X) => kinetic p ((toWeakSpace ℝ (L2Unit X)).symm u)) :=
  ((kinetic_convexOn p).quasiconvexOn).lowerSemicontinuous_comp_toWeakSpace_symm
    (kinetic_continuous p).lowerSemicontinuous

/-- The total objective `H_p(v) = K_p(v) + F(v)` is norm lower semicontinuous. -/
theorem objective_lowerSemicontinuous {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) :
    LowerSemicontinuous (objective f p) := by
  have heq : objective f p = fun v => (kinetic p v : EReal) + potential f v := rfl
  rw [heq]
  have hk : LowerSemicontinuous (fun v : L2Unit X => (kinetic p v : EReal)) :=
    (EReal.continuous_coe_iff.mpr (kinetic_continuous p)).lowerSemicontinuous
  have hpot := potential_lowerSemicontinuous hf_lsc hc
  refine hk.add' hpot fun v => ?_
  refine EReal.continuousAt_add ?_ ?_
  · left
    exact EReal.coe_ne_top _
  · left
    exact EReal.coe_ne_bot _

end FatouAndSemicontinuity

end Papers.arxiv_2606_09053
