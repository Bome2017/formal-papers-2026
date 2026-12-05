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

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
public import Papers.arxiv_2609_18142.ConstrainedMinimization
public import Papers.arxiv_2609_18142.Q1Estimates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# $Q_1$ Sobolev Bridge and Interpolant Norm Asymptotics

This module formalizes the two bridge lemmas linking the discrete lattice space
$D^{1,p}(\mathbb{Z}^N)$ to the continuous homogeneous Sobolev space $D^{1,p}_0(\mathbb{R}^N)$
via the multilinear $Q_1$ interpolant $Iu$, together with the asymptotic $L^\alpha$ norm
equivalence $\|Iu_n\|_{L^\alpha(\mathbb{R}^N)} / t_n \to 1$ along constrained minimizing
sequences, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_18142.lem_Q1_gradient_estimate`: for `2 ≤ p < N` and
  `u ∈ D^{1,p}(ℤ^N)`, the interpolant `Iu` lies in `D^{1,p}_0(ℝ^N)` with weak gradient
  `q1GradVec (toFun u)` and `∫ ‖∇Iu‖^p ≤ (N^(p/2 - 1) / 2) * ∑_x ∑_{y ~ x} |∇_{xy} u|^p`.
- `Papers.arxiv_2609_18142.sharp_sobolev_q1Interpolant_le_latticeD1p`: sharp continuous Sobolev
  comparison `S_{N,p}^{-p} (∫ |Iu|^{p^*})^{(N-p)/N} ≤ N^{p/2 - 1} ‖u‖^p`.
- `Papers.arxiv_2609_18142.integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le_energy`:
  for `3 ≤ N`, `α > 2^*`, and `u ∈ X`, `∫ |Iu - Pu|^α ≤ N^{α - 1} J(u)`.
- `Papers.arxiv_2609_18142.lem_interpolant_norm_asymptotics` and
  `Papers.arxiv_2609_18142.lem_interpolant_norm_asymptotics_integral`: asymptotic convergence
  `‖Iu_n‖_{L^\alpha(\mathbb{R}^N)} / t_n → 1` along constrained minimizing sequences with finite
  `liminf_{t → ∞} m(t) / t^{p_\alpha}`.
-/

public section

namespace Papers.arxiv_2609_18142

open scoped Topology ENNReal Distributions
open Filter MeasureTheory DiscreteSobolev TopologicalSpace

/-! ### 1. Auxiliary `L^q` norm identities -/

private lemma eLpNorm_toReal_rpow_eq_integral {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q) {f : E → F}
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q = ∫ x, ‖f x‖ ^ q ∂μ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp [hq]
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ q) μ :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hmeas]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

private lemma eLpNorm_toReal_eq_integral_rpow {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q) {f : E → F}
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal = (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) := by
  rw [← eLpNorm_toReal_rpow_eq_integral hq hf, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma norm_Lp_rpow_eq_integral {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q)
    (g : Lp F (ENNReal.ofReal q) μ) :
    ‖g‖ ^ q = ∫ x, ‖g x‖ ^ q ∂μ := by
  rw [Lp.norm_def, eLpNorm_toReal_rpow_eq_integral hq (Lp.memLp g)]

/-! ### 2. $Q_1$ Interpolant in $D^{1,p}_0(\mathbb{R}^N)$ and Sharp Sobolev Comparison -/

section Q1SobolevBridge

private lemma memLp_top_iff {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin N) → F} {q : ℝ≥0∞} :
    MemLp f q ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)) ↔
      MemLp f q (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma q1Interpolant_finsupp_mem_d1p0 {N : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpN : p < (N : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (φ : (Fin N → ℤ) →₀ ℝ) :
    ∃ w : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ (ENNReal.ofReal p),
      (TauCeti.D1p0.sobolevEmbeddingL
          (TauCeti.inv_sobolevConjugate_add_inv_finrank N (by linarith) hpN) w :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] q1Interpolant φ ∧
      (w.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] q1GradVec φ := by
  let E := EuclideanSpace ℝ (Fin N)
  have hp_pos : 0 < p := by linarith
  have hp1_lt : 1 < p := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  let pstar := TauCeti.sobolevConjugate N p
  have hpstar_pos : 0 < pstar := TauCeti.sobolevConjugate_pos hp_pos hpN
  let hexp := TauCeti.inv_sobolevConjugate_add_inv_finrank N hp1_lt hpN
  have hI_vol : MemLp (q1Interpolant φ) (ENNReal.ofReal p) (volume : Measure E) :=
    (continuous_q1Interpolant φ).memLp_of_hasCompactSupport
      (hasCompactSupport_q1Interpolant_of_finsupp φ)
  have hG_vol : MemLp (q1GradVec φ) (ENNReal.ofReal p) (volume : Measure E) :=
    memLp_q1GradVec hN1 hp2 (summable_latticeEdgeEnergy_sub_of_finsupp φ hp_pos.ne')
  have hI_top : MemLp (q1Interpolant φ) (ENNReal.ofReal p)
      ((volume : Measure E).restrict (⊤ : Opens E)) := memLp_top_iff.mpr hI_vol
  have hG_top : MemLp (q1GradVec φ) (ENNReal.ofReal p)
      ((volume : Measure E).restrict (⊤ : Opens E)) := memLp_top_iff.mpr hG_vol
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤
      (hI_top.toLp (q1Interpolant φ))
      (fun ξ ↦ innerSL ℝ ((hG_top.toLp (q1GradVec φ)) ξ)) := by
    refine ((hasWeakFDerivOn_q1Interpolant φ).congr_ae hI_top.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hG_top.coeFn_toLp] with ξ hξ
    rw [hξ]
  let V : TauCeti.W1p (volume : Measure E) ⊤ (ENNReal.ofReal p) :=
    TauCeti.W1p.mk (hI_top.toLp (q1Interpolant φ)) (hG_top.toLp (q1GradVec φ)) hweak
  have hV_mem : V ∈ closure (Set.range
      (TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (ENNReal.ofReal p))) :=
    TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E))
      (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top V
  obtain ⟨v_seq, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp hV_mem
  choose ψ hψ_eq using hv_mem
  have hψ_tend : Tendsto (fun n ↦
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (ENNReal.ofReal p) (ψ n))
      atTop (𝓝 V) := by
    simpa only [hψ_eq] using hv_tend
  obtain ⟨hval_tend, hgrad_tend⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp hψ_tend
  simp only [TauCeti.W1p.value_ofTestFunctionₗ] at hval_tend
  simp only [TauCeti.W1p.gradient_ofTestFunctionₗ] at hgrad_tend
  have hV_val : TauCeti.W1p.value V = hI_top.toLp (q1Interpolant φ) :=
    TauCeti.W1p.value_mk _ _ _
  have hV_grad : TauCeti.W1p.gradient V = hG_top.toLp (q1GradVec φ) :=
    TauCeti.W1p.gradient_mk _ _ _
  rw [hV_val] at hval_tend
  rw [hV_grad] at hgrad_tend
  have hG_d1p0 : hG_top.toLp (q1GradVec φ) ∈
      (TauCeti.d1p0Submodule (volume : Measure E) ⊤ (ENNReal.ofReal p) : Set _) := by
    rw [TauCeti.coe_d1p0Submodule]
    exact isClosed_closure.mem_of_tendsto hgrad_tend
      (Filter.Eventually.of_forall fun n ↦ subset_closure ⟨ψ n, rfl⟩)
  let w : TauCeti.D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) :=
    ⟨hG_top.toLp (q1GradVec φ), hG_d1p0⟩
  have hw_tend : Tendsto (fun n ↦
      TauCeti.D1p0.ofTestFunctionₗ (volume : Measure E) ⊤ (ENNReal.ofReal p) (ψ n))
      atTop (𝓝 w) := by
    apply tendsto_subtype_rng.mpr
    simpa only [TauCeti.D1p0.coe_ofTestFunctionₗ] using hgrad_tend
  have hpstar1 : 1 ≤ pstar := by
    rw [show pstar = TauCeti.sobolevConjugate N p from rfl,
      TauCeti.sobolevConjugate_def, le_div_iff₀ (sub_pos.mpr hpN)]
    nlinarith
  have : Fact (1 ≤ ENNReal.ofReal pstar) := ⟨ENNReal.one_le_ofReal.mpr hpstar1⟩
  have hstar_tend : Tendsto (fun n ↦
      TauCeti.testFunctionLp (mu := (volume : Measure E)) (Omega := ⊤)
        (ENNReal.ofReal pstar) (ψ n))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp w)) := by
    have hcont := ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.tendsto w).comp hw_tend
    simpa only [Function.comp_def,
      TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top] using hcont
  have htim_p : TendstoInMeasure (volume : Measure E)
      (fun n ↦ (ψ n : E → ℝ)) atTop (q1Interpolant φ) := by
    have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hI_top).mp hval_tend
    have heq : ∀ n, eLpNorm ((ψ n : E → ℝ) - q1Interpolant φ) (ENNReal.ofReal p)
        (volume : Measure E) =
        eLpNorm ((TauCeti.testFunctionLp (mu := (volume : Measure E)) (Omega := ⊤)
          (ENNReal.ofReal p) (ψ n) : E → ℝ) - q1Interpolant φ)
          (ENNReal.ofReal p) ((volume : Measure E).restrict (⊤ : Opens E)) := by
      intro n
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine eLpNorm_congr_ae ?_
      have hae := TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := ⊤)
        (ENNReal.ofReal p) (ψ n)
      simp only [Opens.coe_top, Measure.restrict_univ] at hae
      filter_upwards [hae] with ξ hξ
      simp [hξ]
    have h0 : Tendsto (fun n ↦ eLpNorm ((ψ n : E → ℝ) - q1Interpolant φ)
        (ENNReal.ofReal p) (volume : Measure E)) atTop (𝓝 0) := by
      simpa only [heq] using hlp
    exact tendstoInMeasure_of_tendsto_eLpNorm (by simp [hp_pos]) h0
  have htim_star : TendstoInMeasure (volume : Measure E)
      (fun n ↦ (ψ n : E → ℝ)) atTop
      (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) := by
    have hlp : Tendsto (fun n ↦
        eLpNorm ((TauCeti.testFunctionLp (mu := (volume : Measure E)) (Omega := ⊤)
          (ENNReal.ofReal pstar) (ψ n) : E → ℝ) -
          (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ))
          (ENNReal.ofReal pstar) ((volume : Measure E).restrict (⊤ : Opens E)))
        atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hstar_tend
    have heq : ∀ n, eLpNorm ((ψ n : E → ℝ) - (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ))
        (ENNReal.ofReal pstar) (volume : Measure E) =
        eLpNorm ((TauCeti.testFunctionLp (mu := (volume : Measure E)) (Omega := ⊤)
          (ENNReal.ofReal pstar) (ψ n) : E → ℝ) -
          (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ))
          (ENNReal.ofReal pstar) ((volume : Measure E).restrict (⊤ : Opens E)) := by
      intro n
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine eLpNorm_congr_ae ?_
      have hae := TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := ⊤)
        (ENNReal.ofReal pstar) (ψ n)
      simp only [Opens.coe_top, Measure.restrict_univ] at hae
      filter_upwards [hae] with ξ hξ
      simp [hξ]
    have h0 : Tendsto (fun n ↦ eLpNorm ((ψ n : E → ℝ) -
        (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ))
        (ENNReal.ofReal pstar) (volume : Measure E)) atTop (𝓝 0) := by
      simpa only [heq] using hlp
    exact tendstoInMeasure_of_tendsto_eLpNorm (by simp [hpstar_pos]) h0
  obtain ⟨ns, hns_mono, hns_ae⟩ := htim_p.exists_seq_tendsto_ae
  have htim_star_sub : TendstoInMeasure (volume : Measure E)
      (fun m ↦ (ψ (ns m) : E → ℝ)) atTop
      (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) :=
    htim_star.comp hns_mono.tendsto_atTop
  obtain ⟨ms, hms_mono, hms_ae⟩ := htim_star_sub.exists_seq_tendsto_ae
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hns_ae, hms_ae] with ξ hξ1 hξ2
    exact tendsto_nhds_unique hξ2 (hξ1.comp hms_mono.tendsto_atTop)
  · have hae := hG_top.coeFn_toLp
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- For `2 ≤ p < N` and `u ∈ D^{1,p}(ℤ^N)`, the multilinear $Q_1$ interpolant `Iu` defines an
element of `D^{1,p}_0(ℝ^N)` whose weak gradient agrees almost everywhere with `q1GradVec (toFun u)`
and satisfies the gradient energy bound
`∫ ‖∇Iu‖^p ≤ (N^(p/2 - 1) / 2) * ∑_x ∑_{y ~ x} |∇_{xy} u|^p`. -/
theorem lem_Q1_gradient_estimate {N : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpN : p < (N : ℝ))
    (u : LatticeD1p N p (one_le_two.trans hp2)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (one_le_two.trans hp2)⟩
    ∃ w : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ (ENNReal.ofReal p),
      (TauCeti.D1p0.sobolevEmbeddingL
          (TauCeti.inv_sobolevConjugate_add_inv_finrank N (by linarith) hpN) w :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        q1Interpolant (LatticeD1p.toFun (one_le_two.trans hp2) hpN u) ∧
      (w.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume]
        q1GradVec (LatticeD1p.toFun (one_le_two.trans hp2) hpN u) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin N),
          ‖(w.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) ξ‖ ^ p ≤
        (N : ℝ) ^ (p / 2 - 1) / 2 *
          ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |LatticeD1p.edgeDiff u x y| ^ p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (one_le_two.trans hp2)⟩
  let E := EuclideanSpace ℝ (Fin N)
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hp_pos : 0 < p := by linarith
  have hp1_lt : 1 < p := by linarith
  let pstar := TauCeti.sobolevConjugate N p
  have hpstar_pos : 0 < pstar := TauCeti.sobolevConjugate_pos hp_pos hpN
  have hpstar1 : 1 ≤ pstar := by
    rw [show pstar = TauCeti.sobolevConjugate N p from rfl,
      TauCeti.sobolevConjugate_def, le_div_iff₀ (sub_pos.mpr hpN)]
    nlinarith
  have : Fact (1 ≤ ENNReal.ofReal (TauCeti.sobolevConjugate N p)) :=
    ⟨ENNReal.one_le_ofReal.mpr hpstar1⟩
  let hexp := TauCeti.inv_sobolevConjugate_add_inv_finrank N hp1_lt hpN
  let f := LatticeD1p.toFun hp1 hpN u
  have hG_vol : MemLp (q1GradVec f) (ENNReal.ofReal p) (volume : Measure E) :=
    memLp_q1GradVec_of_latticeD1p hp2 hpN u
  have hI_vol : MemLp (q1Interpolant f) (ENNReal.ofReal pstar) (volume : Measure E) :=
    memLp_q1Interpolant_sobolevConjugate_of_latticeD1p hp1 hpN u
  have hG_top : MemLp (q1GradVec f) (ENNReal.ofReal p)
      ((volume : Measure E).restrict (⊤ : Opens E)) := memLp_top_iff.mpr hG_vol
  have hI_top : MemLp (q1Interpolant f) (ENNReal.ofReal pstar)
      ((volume : Measure E).restrict (⊤ : Opens E)) := memLp_top_iff.mpr hI_vol
  have hu_mem : u ∈ closure (Set.range (LatticeD1p.ofCc N p hp1)) :=
    LatticeD1p.denseRange_ofCc N p hp1 u
  obtain ⟨u_seq, hu_seq_mem, hu_seq_tend⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose φ hφ_eq using hu_seq_mem
  have hφ_tend : Tendsto (fun n ↦ LatticeD1p.ofCc N p hp1 (φ n)) atTop (𝓝 u) := by
    simpa only [hφ_eq] using hu_seq_tend
  have hφ_sub_norm : Tendsto (fun n ↦ ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
  choose w hw_val hw_grad using fun n ↦ q1Interpolant_finsupp_mem_d1p0 hp2 hpN (φ n)
  have hgrad_tend : Tendsto (fun n ↦ (w n).1) atTop (𝓝 (hG_top.toLp (q1GradVec f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n, ‖(w n).1 - hG_top.toLp (q1GradVec f)‖ ≤
        ((N : ℝ) ^ (p / 2 - 1)) ^ (1 / p) * ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖ := by
      intro n
      have hdiff_ae : ⇑((w n).1 - hG_top.toLp (q1GradVec f)) =ᵐ[volume]
          q1GradVec (LatticeD1p.toFun hp1 hpN (LatticeD1p.ofCc N p hp1 (φ n) - u)) := by
        have hsub_ae := Lp.coeFn_sub (w n).1 (hG_top.toLp (q1GradVec f))
        have hG_ae := hG_top.coeFn_toLp
        simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae hG_ae
        filter_upwards [hsub_ae, hw_grad n, hG_ae] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, LatticeD1p.toFun_sub, LatticeD1p.toFun_ofCc]
        exact (q1GradVec_sub (φ n) f ξ).symm
      have hint_eq : ∫ ξ : E, ‖⇑((w n).1 - hG_top.toLp (q1GradVec f)) ξ‖ ^ p =
          ∫ ξ : E, ‖q1GradVec (LatticeD1p.toFun hp1 hpN
            (LatticeD1p.ofCc N p hp1 (φ n) - u)) ξ‖ ^ p :=
        integral_congr_ae (hdiff_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      have hpow_le : ‖(w n).1 - hG_top.toLp (q1GradVec f)‖ ^ p ≤
          (N : ℝ) ^ (p / 2 - 1) * ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖ ^ p := by
        have hr := norm_Lp_rpow_eq_integral hp_pos ((w n).1 - hG_top.toLp (q1GradVec f))
        simp only [Opens.coe_top, Measure.restrict_univ] at hr
        rw [hr, hint_eq]
        exact integral_norm_q1GradVec_rpow_le_of_latticeD1p hp2 hpN _
      have hrhs_nn : 0 ≤ (N : ℝ) ^ (p / 2 - 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      calc ‖(w n).1 - hG_top.toLp (q1GradVec f)‖
          = (‖(w n).1 - hG_top.toLp (q1GradVec f)‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ ((N : ℝ) ^ (p / 2 - 1) * ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖ ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
        _ = ((N : ℝ) ^ (p / 2 - 1)) ^ (1 / p) * ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖ := by
              rw [Real.mul_rpow hrhs_nn (Real.rpow_nonneg (norm_nonneg _) _),
                ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hlim0 : Tendsto (fun n ↦ ((N : ℝ) ^ (p / 2 - 1)) ^ (1 / p) *
        ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_sub_norm.const_mul (((N : ℝ) ^ (p / 2 - 1)) ^ (1 / p))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim0
  have hG_d1p0 : hG_top.toLp (q1GradVec f) ∈
      (TauCeti.d1p0Submodule (volume : Measure E) ⊤ (ENNReal.ofReal p) : Set _) :=
    (TauCeti.d1p0Submodule (volume : Measure E) ⊤ (ENNReal.ofReal p)).isClosed.mem_of_tendsto
      hgrad_tend (Filter.Eventually.of_forall fun n ↦ (w n).2)
  let w_lim : TauCeti.D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) :=
    ⟨hG_top.toLp (q1GradVec f), hG_d1p0⟩
  have hw_lim_tend : Tendsto w atTop (𝓝 w_lim) := tendsto_subtype_rng.mpr hgrad_tend
  have hemb_tend1 : Tendsto (fun n ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (w n))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp w_lim)) :=
    ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.tendsto w_lim).comp hw_lim_tend
  have hemb_tend2 : Tendsto (fun n ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (w n))
      atTop (𝓝 (hI_top.toLp (q1Interpolant f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n,
        ‖TauCeti.D1p0.sobolevEmbeddingL hexp (w n) - hI_top.toLp (q1Interpolant f)‖ ≤
          discreteSobolevConst N p * ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖ := by
      intro n
      have hdiff_ae : ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp (w n) -
          hI_top.toLp (q1Interpolant f)) =ᵐ[volume]
          q1Interpolant (LatticeD1p.toFun hp1 hpN (LatticeD1p.ofCc N p hp1 (φ n) - u)) := by
        have hsub_ae := Lp.coeFn_sub (TauCeti.D1p0.sobolevEmbeddingL hexp (w n))
          (hI_top.toLp (q1Interpolant f))
        have hI_ae := hI_top.coeFn_toLp
        simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae hI_ae
        filter_upwards [hsub_ae, hw_val n, hI_ae] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, LatticeD1p.toFun_sub, LatticeD1p.toFun_ofCc]
        exact (q1Interpolant_sub (φ n) f ξ).symm
      have hint_eq : ∫ ξ : E, ‖⇑(TauCeti.D1p0.sobolevEmbeddingL hexp (w n) -
            hI_top.toLp (q1Interpolant f)) ξ‖ ^ pstar =
          ∫ ξ : E, |q1Interpolant (LatticeD1p.toFun hp1 hpN
            (LatticeD1p.ofCc N p hp1 (φ n) - u)) ξ| ^ pstar :=
        integral_congr_ae (hdiff_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ, Real.norm_eq_abs])
      have hpow_le : ‖TauCeti.D1p0.sobolevEmbeddingL hexp (w n) -
            hI_top.toLp (q1Interpolant f)‖ ^ pstar ≤
          ‖LatticeD1p.toLpStar hp1 hpN (LatticeD1p.ofCc N p hp1 (φ n) - u)‖ ^ pstar := by
        have hr := norm_Lp_rpow_eq_integral hpstar_pos
          (TauCeti.D1p0.sobolevEmbeddingL hexp (w n) - hI_top.toLp (q1Interpolant f))
        simp only [Opens.coe_top, Measure.restrict_univ] at hr
        rw [hr, hint_eq]
        exact integral_abs_q1Interpolant_sobolevConjugate_le_of_latticeD1p hp1 hpN _
      have hstep : ‖TauCeti.D1p0.sobolevEmbeddingL hexp (w n) -
            hI_top.toLp (q1Interpolant f)‖ ≤
          ‖LatticeD1p.toLpStar hp1 hpN (LatticeD1p.ofCc N p hp1 (φ n) - u)‖ := by
        calc ‖TauCeti.D1p0.sobolevEmbeddingL hexp (w n) - hI_top.toLp (q1Interpolant f)‖
            = (‖TauCeti.D1p0.sobolevEmbeddingL hexp (w n) -
                hI_top.toLp (q1Interpolant f)‖ ^ pstar) ^ (1 / pstar) := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpstar_pos.ne',
                  Real.rpow_one]
          _ ≤ (‖LatticeD1p.toLpStar hp1 hpN
                (LatticeD1p.ofCc N p hp1 (φ n) - u)‖ ^ pstar) ^ (1 / pstar) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
          _ = ‖LatticeD1p.toLpStar hp1 hpN (LatticeD1p.ofCc N p hp1 (φ n) - u)‖ := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpstar_pos.ne',
                  Real.rpow_one]
      exact hstep.trans (LatticeD1p.norm_toLpStar_le hp1 hpN _)
    have hlim0 : Tendsto (fun n ↦ discreteSobolevConst N p *
        ‖LatticeD1p.ofCc N p hp1 (φ n) - u‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_sub_norm.const_mul (discreteSobolevConst N p)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim0
  have hemb_eq : TauCeti.D1p0.sobolevEmbeddingL hexp w_lim = hI_top.toLp (q1Interpolant f) :=
    tendsto_nhds_unique hemb_tend1 hemb_tend2
  have hval_ae : (TauCeti.D1p0.sobolevEmbeddingL hexp w_lim : E → ℝ) =ᵐ[volume]
      q1Interpolant f := by
    rw [hemb_eq]
    have hae := hI_top.coeFn_toLp
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae
  have hgrad_ae : (w_lim.1 : E → E) =ᵐ[volume] q1GradVec f := by
    have hae := hG_top.coeFn_toLp
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae
  refine ⟨w_lim, hval_ae, hgrad_ae, ?_⟩
  have hint_eq : ∫ ξ : E, ‖(w_lim.1 : E → E) ξ‖ ^ p = ∫ ξ : E, ‖q1GradVec f ξ‖ ^ p :=
    integral_congr_ae (hgrad_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  rw [hint_eq]
  have hbound := integral_norm_q1GradVec_rpow_le_of_latticeD1p hp2 hpN u
  have hnorm := (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u).2
  rw [hnorm, latticeEdgeEnergySum_def] at hbound
  linarith

/-- Sharp continuous Sobolev inequality applied to the $Q_1$ interpolant of `u ∈ D^{1,p}(ℤ^N)`
(`2 ≤ p < N`):
`S_{N,p}^{-p} (∫ |Iu|^{p^*})^{(N - p) / N} ≤ N^{p/2 - 1} ‖u‖^p`. -/
theorem sharp_sobolev_q1Interpolant_le_latticeD1p {N : ℕ} {p : ℝ} (hp2 : 2 ≤ p)
    (hpN : p < (N : ℝ)) (u : LatticeD1p N p (one_le_two.trans hp2)) :
    TauCeti.sharpSobolevConst N p ^ (-p) *
      (∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant (LatticeD1p.toFun (one_le_two.trans hp2) hpN u) ξ| ^
          TauCeti.sobolevConjugate N p) ^ (((N : ℝ) - p) / (N : ℝ)) ≤
      (N : ℝ) ^ (p / 2 - 1) * ‖u‖ ^ p := by
  have hp1_lt : 1 < p := by linarith
  have hnorm := (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u).2
  rw [latticeEdgeEnergySum_def] at hnorm
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  obtain ⟨w, hw_val, _, hw_int⟩ := lem_Q1_gradient_estimate hp2 hpN u
  have hsob := TauCeti.sharp_sobolev_d1p0_integral hp1_lt hpN w
  have hS_pos : 0 < TauCeti.sharpSobolevConst N p := TauCeti.sharpSobolevConst_pos hp1_lt hpN
  have hI_eq : ∫ ξ : EuclideanSpace ℝ (Fin N),
      |(TauCeti.D1p0.sobolevEmbeddingL
          (TauCeti.inv_sobolevConjugate_add_inv_finrank N hp1_lt hpN) w :
        EuclideanSpace ℝ (Fin N) → ℝ) ξ| ^ TauCeti.sobolevConjugate N p =
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant (LatticeD1p.toFun (one_le_two.trans hp2) hpN u) ξ| ^
          TauCeti.sobolevConjugate N p :=
    integral_congr_ae (hw_val.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  rw [hI_eq] at hsob
  have hmul := mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hS_pos.le (-p))
  have hcancel : TauCeti.sharpSobolevConst N p ^ (-p) * TauCeti.sharpSobolevConst N p ^ p = 1 := by
    rw [← Real.rpow_add hS_pos, neg_add_cancel, Real.rpow_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  calc TauCeti.sharpSobolevConst N p ^ (-p) *
        (∫ ξ : EuclideanSpace ℝ (Fin N),
          |q1Interpolant (LatticeD1p.toFun (one_le_two.trans hp2) hpN u) ξ| ^
            TauCeti.sobolevConjugate N p) ^ (((N : ℝ) - p) / (N : ℝ))
      ≤ ∫ ξ : EuclideanSpace ℝ (Fin N),
          ‖(w.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) ξ‖ ^ p := hmul
    _ ≤ (N : ℝ) ^ (p / 2 - 1) / 2 *
          ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |LatticeD1p.edgeDiff u x y| ^ p := hw_int
    _ = (N : ℝ) ^ (p / 2 - 1) * ‖u‖ ^ p := by
        have hnorm' : ‖u‖ ^ p =
            (1 / 2 : ℝ) * ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
              |LatticeD1p.edgeDiff u x y| ^ p := hnorm
        rw [hnorm']; ring

end Q1SobolevBridge

/-! ### 3. $L^\alpha$ Interpolant Norm Asymptotics -/

section InterpolantNormAsymptotics

/-- For `3 ≤ N`, `α > 2^*`, and `u ∈ X`, the $L^\alpha$ discrepancy between the $Q_1$ interpolant
`Iu` and the piecewise constant extension `Pu` is controlled by the Born--Infeld energy:
`∫ |Iu - Pu|^α ≤ N^{α - 1} J(u)`. -/
theorem integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le_energy {N : ℕ} (hN : 3 ≤ N)
    {α : ℝ} (hα : criticalExp N < α) {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) :
    ∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant (LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u) ξ -
          piecewiseConstExt (LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u) ξ| ^ α ≤
      (N : ℝ) ^ (α - 1) * bornInfeldEnergy u := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hα1 : 1 ≤ α := by linarith [two_lt_criticalExp hN]
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  let p := pAlpha N α
  have hp2 : 2 ≤ p := ((two_lt_pAlpha_iff hN hα0).mpr hα).le
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hp_lt_α : p < α := pAlpha_lt_self hα0
  have hα_sub_p : 0 < α - p := sub_pos.mpr hp_lt_α
  let f := LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u
  have hadj_le : ∀ x y : Fin N → ℤ, (SimpleGraph.intLatticeGraph N).Adj x y → |f y - f x| ≤ 1 := by
    intro x y hxy
    rw [← LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u hxy]
    exact mem_admissibleSet_iff.mp hu x y hxy
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin N),
      |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α ≤
        (N : ℝ) ^ (α - p) * |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ p := by
    intro ξ
    have hleN : |q1Interpolant f ξ - piecewiseConstExt f ξ| ≤ (N : ℝ) :=
      abs_q1Interpolant_sub_piecewiseConstExt_le hadj_le ξ
    have habs_nn : 0 ≤ |q1Interpolant f ξ - piecewiseConstExt f ξ| := abs_nonneg _
    rcases eq_or_lt_of_le habs_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow hα0.ne', Real.zero_rpow (by linarith), mul_zero]
    · have hsplit : |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α =
          |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ (α - p) *
            |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ p := by
        rw [← Real.rpow_add hpos, sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow habs_nn hleN hα_sub_p.le)
        (Real.rpow_nonneg habs_nn _)
  have hf_lα : Memℓp f (ENNReal.ofReal α) := memℓp_toFun_of_criticalExp_le hN hα.le u
  have hdiff_lα : MemLp (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
      (ENNReal.ofReal α) volume :=
    (memLp_q1Interpolant hα1 hf_lα).sub ((memLp_piecewiseConstExt_iff hα0 f).mpr hf_lα)
  have hint_α : Integrable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
      |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α) volume := by
    have h := hdiff_lα.integrable_norm_rpow (by simp [hα0]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα0.le] at h
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have henergy_p : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |f y - f x| ^ p := by
    refine (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u).1.of_nonneg_of_le
      (fun x ↦ Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun x ↦ ?_
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    rw [← LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u hxy]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
      (mem_admissibleSet_iff.mp hu x y hxy) (by norm_num) hp2
  have hdiff_lp : MemLp (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
      (ENNReal.ofReal p) volume :=
    memLp_q1Interpolant_sub_piecewiseConstExt (by omega) hp1 henergy_p
  have hint_p : Integrable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
      |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ p) volume := by
    have h := hdiff_lp.integrable_norm_rpow (by simp [show 0 < p by linarith]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hstep1 : ∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α ≤
      (N : ℝ) ^ (α - p) *
        ∫ ξ : EuclideanSpace ℝ (Fin N), |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ p := by
    rw [← integral_const_mul]
    exact integral_mono hint_α (hint_p.const_mul _) hpt
  have hstep2 := integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le (by omega) hp1 henergy_p
  have hE_le : latticeEdgeEnergySum N (fun x y ↦ |f y - f x| ^ p) ≤ ‖u‖ ^ 2 := by
    obtain ⟨hsum2, hnorm2⟩ := LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u
    have hnorm2' : ‖u‖ ^ 2 =
        latticeEdgeEnergySum N (fun x y ↦ |LatticeD1p.edgeDiff u x y| ^ (2 : ℝ)) := by
      simpa only [Real.rpow_two] using hnorm2
    rw [hnorm2', latticeEdgeEnergySum_def, latticeEdgeEnergySum_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Summable.tsum_le_tsum (fun x ↦ Finset.sum_le_sum fun y hy ↦ ?_) henergy_p hsum2
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    rw [← LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u hxy]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
      (mem_admissibleSet_iff.mp hu x y hxy) (by norm_num) hp2
  have hhalf_le : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ bornInfeldEnergy u :=
    half_norm_sq_le_bornInfeldEnergy hu
  have hpowN : (N : ℝ) ^ (α - p) * (N : ℝ) ^ (p - 1) = (N : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_add hN0]; ring_nf
  calc ∫ ξ : EuclideanSpace ℝ (Fin N), |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α
      ≤ (N : ℝ) ^ (α - p) *
          (((N : ℝ) ^ (p - 1) / 2) * latticeEdgeEnergySum N (fun x y ↦ |f y - f x| ^ p)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hN0.le _))
    _ = (N : ℝ) ^ (α - 1) * ((1 / 2 : ℝ) * latticeEdgeEnergySum N (fun x y ↦ |f y - f x| ^ p)) := by
        rw [← hpowN]; ring
    _ ≤ (N : ℝ) ^ (α - 1) * ((1 / 2 : ℝ) * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le (by positivity))
          (Real.rpow_nonneg hN0.le _)
    _ ≤ (N : ℝ) ^ (α - 1) * bornInfeldEnergy u :=
        mul_le_mul_of_nonneg_left hhalf_le (Real.rpow_nonneg hN0.le _)

/-- Asymptotic $L^\alpha$ norm equivalence (`eLpNorm` form): for `3 ≤ N`, `α > 2^*`, and any
sequence of constrained minimizers `u_n ∈ X` with `∑_x |u_n(x)|^α = t_n^α`, `t_n → ∞`, and
`m(t_n) / t_n^{p_α} → liminf_{t → ∞} m(t) / t^{p_α} < ∞`, one has
`‖Iu_n‖_{L^\alpha(\mathbb{R}^N)} / t_n → 1`. -/
theorem lem_interpolant_norm_asymptotics {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N < α)
    (hfin : Filter.liminf (fun t : ℝ ↦
      ((constrainedMin hN α t / t ^ (pAlpha N α) : ℝ) : EReal)) atTop < ⊤)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_top : Tendsto t atTop atTop)
    (ht_lim : Tendsto (fun n ↦
      ((constrainedMin hN α (t n) / (t n) ^ (pAlpha N α) : ℝ) : EReal)) atTop
      (𝓝 (Filter.liminf (fun s : ℝ ↦
        ((constrainedMin hN α s / s ^ (pAlpha N α) : ℝ) : EReal)) atTop)))
    {u : ℕ → LatticeD1p N 2 (by norm_num)}
    (hu_adm : ∀ n, u n ∈ admissibleSet N)
    (hu_norm : ∀ n, ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) (u n) x| ^ α = (t n) ^ α)
    (hu_min : ∀ n, bornInfeldEnergy (u n) = constrainedMin hN α (t n)) :
    Tendsto (fun n ↦
      (eLpNorm (q1Interpolant (LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) (u n)))
        (ENNReal.ofReal α) volume).toReal / t n) atTop (𝓝 1) := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hα1 : 1 ≤ α := by linarith [two_lt_criticalExp hN]
  have : Fact (1 ≤ ENNReal.ofReal α) := ⟨ENNReal.one_le_ofReal.mpr hα1⟩
  set L : EReal := Filter.liminf (fun s : ℝ ↦
    ((constrainedMin hN α s / s ^ (pAlpha N α) : ℝ) : EReal)) atTop with hL_def
  let M : ℝ := max L.toReal 0 + 1
  have hM_pos : 0 < M := by positivity
  have hL_lt_M : L < (M : EReal) := by
    have hfin' : L < ⊤ := hfin
    cases hL : L using EReal.rec with
    | bot => exact EReal.bot_lt_coe M
    | top => rw [hL] at hfin'; exact (lt_irrefl ⊤ hfin').elim
    | coe r =>
      have hM_eq : M = max r 0 + 1 := by simp [M, hL]
      rw [hM_eq, EReal.coe_lt_coe_iff]
      exact lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
  have hev_M : ∀ᶠ n in atTop, bornInfeldEnergy (u n) ≤ M * (t n) ^ (pAlpha N α) := by
    have hev : ∀ᶠ n in atTop,
        ((constrainedMin hN α (t n) / (t n) ^ (pAlpha N α) : ℝ) : EReal) < (M : EReal) :=
      ht_lim.eventually (isOpen_Iio.mem_nhds hL_lt_M)
    filter_upwards [hev] with n hn
    rw [EReal.coe_lt_coe_iff] at hn
    have htp : 0 < (t n) ^ (pAlpha N α) := Real.rpow_pos_of_pos (ht_pos n) _
    rw [hu_min n]
    exact ((div_lt_iff₀ htp).mp hn).le
  have hbound : ∀ᶠ n in atTop,
      ‖(eLpNorm (q1Interpolant (LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u n)))
          (ENNReal.ofReal α) volume).toReal / t n - 1‖ ≤
        ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * (t n) ^ (pAlpha N α / α - 1) := by
    filter_upwards [hev_M] with n hnM
    let f := LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) (u n)
    have hf_lα : Memℓp f (ENNReal.ofReal α) := memℓp_toFun_of_criticalExp_le hN hα.le (u n)
    have hI_mem : MemLp (q1Interpolant f) (ENNReal.ofReal α) volume :=
      memLp_q1Interpolant hα1 hf_lα
    have hP_mem : MemLp (piecewiseConstExt f) (ENNReal.ofReal α) volume :=
      (memLp_piecewiseConstExt_iff hα0 f).mpr hf_lα
    have hP_norm : (eLpNorm (piecewiseConstExt f) (ENNReal.ofReal α) volume).toReal = t n := by
      rw [eLpNorm_toReal_piecewiseConstExt hα0 hf_lα, hu_norm n,
        ← Real.rpow_mul (ht_pos n).le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    have htri : |(eLpNorm (q1Interpolant f) (ENNReal.ofReal α) volume).toReal - t n| ≤
        (eLpNorm (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
          (ENNReal.ofReal α) volume).toReal := by
      have h1 := abs_norm_sub_norm_le (hI_mem.toLp (q1Interpolant f))
        (hP_mem.toLp (piecewiseConstExt f))
      rw [Lp.norm_toLp, Lp.norm_toLp, hP_norm] at h1
      have hsub_norm : ‖hI_mem.toLp (q1Interpolant f) - hP_mem.toLp (piecewiseConstExt f)‖ =
          (eLpNorm (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
            (ENNReal.ofReal α) volume).toReal := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hI_mem.toLp (q1Interpolant f))
          (hP_mem.toLp (piecewiseConstExt f)), hI_mem.coeFn_toLp, hP_mem.coeFn_toLp] with
          ξ hsub hI hP
        rw [hsub, Pi.sub_apply, hI, hP]
      rwa [hsub_norm] at h1
    have hdiff_eq : (eLpNorm (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
          (ENNReal.ofReal α) volume).toReal =
        (∫ ξ : EuclideanSpace ℝ (Fin N),
          |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α) ^ (1 / α) := by
      have hsub_mem : MemLp (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
          (ENNReal.ofReal α) volume := hI_mem.sub hP_mem
      simpa only [Real.norm_eq_abs] using eLpNorm_toReal_eq_integral_rpow hα0 hsub_mem
    have hint_le := integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le_energy hN hα (hu_adm n)
    have hN_nn : 0 ≤ (N : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hint_nn : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hdiff_le : (eLpNorm (fun ξ ↦ q1Interpolant f ξ - piecewiseConstExt f ξ)
          (ENNReal.ofReal α) volume).toReal ≤
        ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * (t n) ^ (pAlpha N α / α) := by
      rw [hdiff_eq]
      calc (∫ ξ : EuclideanSpace ℝ (Fin N),
              |q1Interpolant f ξ - piecewiseConstExt f ξ| ^ α) ^ (1 / α)
          ≤ ((N : ℝ) ^ (α - 1) * bornInfeldEnergy (u n)) ^ (1 / α) :=
            Real.rpow_le_rpow hint_nn hint_le (by positivity)
        _ ≤ ((N : ℝ) ^ (α - 1) * (M * (t n) ^ (pAlpha N α))) ^ (1 / α) :=
            Real.rpow_le_rpow (mul_nonneg hN_nn (bornInfeldEnergy_nonneg _))
              (mul_le_mul_of_nonneg_left hnM hN_nn) (by positivity)
        _ = (((N : ℝ) ^ (α - 1) * M) * (t n) ^ (pAlpha N α)) ^ (1 / α) := by ring_nf
        _ = ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * ((t n) ^ (pAlpha N α)) ^ (1 / α) :=
            Real.mul_rpow (mul_nonneg hN_nn hM_pos.le) (Real.rpow_nonneg (ht_pos n).le _)
        _ = ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * (t n) ^ (pAlpha N α / α) := by
            rw [← Real.rpow_mul (ht_pos n).le, mul_one_div]
    rw [Real.norm_eq_abs]
    have hdiv_eq : |(eLpNorm (q1Interpolant f) (ENNReal.ofReal α) volume).toReal / t n - 1| =
        |(eLpNorm (q1Interpolant f) (ENNReal.ofReal α) volume).toReal - t n| / t n := by
      rw [← div_self (ht_pos n).ne', ← sub_div, abs_div, abs_of_pos (ht_pos n)]
    rw [hdiv_eq]
    calc |(eLpNorm (q1Interpolant f) (ENNReal.ofReal α) volume).toReal - t n| / t n
        ≤ (((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * (t n) ^ (pAlpha N α / α)) / t n :=
          div_le_div_of_nonneg_right (htri.trans hdiff_le) (ht_pos n).le
      _ = ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * ((t n) ^ (pAlpha N α / α) / t n) := by ring
      _ = ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * (t n) ^ (pAlpha N α / α - 1) := by
          congr 1
          rw [Real.rpow_sub (ht_pos n), Real.rpow_one]
  have hexp_neg : pAlpha N α / α - 1 < 0 := by
    rw [sub_neg, div_lt_one hα0]
    exact pAlpha_lt_self hα0
  have hlim_rhs : Tendsto (fun n ↦
      ((N : ℝ) ^ (α - 1) * M) ^ (1 / α) * (t n) ^ (pAlpha N α / α - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (t n) ^ (pAlpha N α / α - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp ht_top |>.congr fun n ↦ by
        simp only [Function.comp_def, neg_neg]
    simpa only [mul_zero] using h1.const_mul (((N : ℝ) ^ (α - 1) * M) ^ (1 / α))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_rhs)

/-- Asymptotic $L^\alpha$ norm equivalence (Bochner integral form): under the hypotheses of
`lem_interpolant_norm_asymptotics`,
`(∫ |Iu_n|^α)^{1/α} / t_n → 1`. -/
theorem lem_interpolant_norm_asymptotics_integral {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N < α)
    (hfin : Filter.liminf (fun t : ℝ ↦
      ((constrainedMin hN α t / t ^ (pAlpha N α) : ℝ) : EReal)) atTop < ⊤)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_top : Tendsto t atTop atTop)
    (ht_lim : Tendsto (fun n ↦
      ((constrainedMin hN α (t n) / (t n) ^ (pAlpha N α) : ℝ) : EReal)) atTop
      (𝓝 (Filter.liminf (fun s : ℝ ↦
        ((constrainedMin hN α s / s ^ (pAlpha N α) : ℝ) : EReal)) atTop)))
    {u : ℕ → LatticeD1p N 2 (by norm_num)}
    (hu_adm : ∀ n, u n ∈ admissibleSet N)
    (hu_norm : ∀ n, ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) (u n) x| ^ α = (t n) ^ α)
    (hu_min : ∀ n, bornInfeldEnergy (u n) = constrainedMin hN α (t n)) :
    Tendsto (fun n ↦
      (∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant (LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^ (1 / α) / t n)
      atTop (𝓝 1) := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hα1 : 1 ≤ α := by linarith [two_lt_criticalExp hN]
  have h := lem_interpolant_norm_asymptotics hN hα hfin ht_pos ht_top ht_lim hu_adm hu_norm hu_min
  refine h.congr fun n ↦ ?_
  have hf_lα := memℓp_toFun_of_criticalExp_le hN hα.le (u n)
  have hI_mem := memLp_q1Interpolant hα1 hf_lα
  rw [eLpNorm_toReal_eq_integral_rpow hα0 hI_mem]
  simp only [Real.norm_eq_abs]

end InterpolantNormAsymptotics

end Papers.arxiv_2609_18142
