/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ScalarContinuity
public import Papers.arxiv_2601_18355.Defs

import PaperLib.Analysis.FractionalSobolev.DirichletEigenbasis
import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.Variational.DirectMethod
import Papers.arxiv_2601_18355.WaveEstimates
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Weak-`L²` Lower Semicontinuity and Cylindrical Energy Passage

Bochner weak-`L²` lower semicontinuity for norms and fractional seminorms, and passage of
cylindrical energy-damping inequalities first a.e. and then everywhere on `[a, b]` using scalar
continuity (`arXiv:2601.18355v3`, Sections 4--5 and Appendix A), under standard Lean axioms.

## Main declarations

* `norm_sq_clm_le_liminf_of_tendsto_toWeakSpace`,
  `setIntegral_norm_sq_le_liminf_of_tendsto_toWeakSpace`,
  `setIntegral_fracSeminormSq_le_liminf_of_tendsto_toWeakSpace`: weak-`L²` lower semicontinuity
  on subintervals `Ioo α β ⊆ Ioo a b`.
* `ae_cylindrical_energy_ineq`, `cylindrical_energy_ineq_everywhere`,
  `cylindrical_energy_ineq_everywhere_undamped`: cylindrical energy-damping inequality passage a.e.
  and everywhere on `[a, b]`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{ineq: en bal u^n 2}`, `\label{energy epsilon level}`, `\label{app:thmexistence}`:
  `norm_sq_clm_le_liminf_of_tendsto_toWeakSpace`,
  `setIntegral_norm_sq_le_liminf_of_tendsto_toWeakSpace`,
  `setIntegral_fracSeminormSq_le_liminf_of_tendsto_toWeakSpace`, `ae_cylindrical_energy_ineq`,
  `cylindrical_energy_ineq_everywhere`, `cylindrical_energy_ineq_everywhere_undamped`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

section EnergySemicontinuity

private def fracDirichletRieszSemCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (s : ℝ) (Ω : Set E) :
    VecFracSobolev.zeroOutsideSubmodule E m s Ω →L[ℝ]
      VecFracSobolev.zeroOutsideSubmodule E m s Ω :=
  (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω)

private lemma inner_fracDirichletRieszSemCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {s : ℝ} {Ω : Set E} (w z : VecFracSobolev.zeroOutsideSubmodule E m s Ω) :
    w.1.fracDirichletForm z.1 = ⟪w, fracDirichletRieszSemCLM E m s Ω z⟫_ℝ := by
  have h1 : ⟪w, fracDirichletRieszSemCLM E m s Ω z⟫_ℝ =
      (VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω z) w :=
    (real_inner_comm _ _).trans (InnerProductSpace.toDual_symm_apply
      (x := w) (y := VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω z))
  rw [h1, VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
  exact VecFracSobolev.fracDirichletForm_symm w.1 z.1

/-- Squared-norm weak sequential lower semicontinuity under any continuous linear map
`A : X →L[ℝ] Y` between real Banach spaces. -/
theorem norm_sq_clm_le_liminf_of_tendsto_toWeakSpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {w_seq : ℕ → X} {w : X}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ X (w_seq k)) atTop (𝓝 (toWeakSpace ℝ X w))) :
    ‖A w‖ ^ 2 ≤ Filter.liminf (fun k ↦ ‖A (w_seq k)‖ ^ 2) atTop := by
  have hAw : Tendsto (fun k ↦ toWeakSpace ℝ Y (A (w_seq k))) atTop (𝓝 (toWeakSpace ℝ Y (A w))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ψ ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (ψ.comp A)
  simpa only [Real.rpow_two] using
    TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace one_le_two hAw

private lemma lp_norm_sq_eq_setIntegral_Ioo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b α β : ℝ} (hsub : Ioo α β ⊆ Ioo a b)
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    ‖LpToLpRestrictCLM ℝ H ℝ (volume.restrict (Ioo a b)) 2 (Ioo α β) (hg.toLp g)‖ ^ 2 =
      ∫ t in Ioo α β, ‖g t‖ ^ 2 := by
  let R := LpToLpRestrictCLM ℝ H ℝ (volume.restrict (Ioo a b)) 2 (Ioo α β) (hg.toLp g)
  have h1 : (R : ℝ → H) =ᵐ[(volume.restrict (Ioo a b)).restrict (Ioo α β)] (hg.toLp g : ℝ → H) :=
    LpToLpRestrictCLM_coeFn ℝ (Ioo α β) (hg.toLp g)
  have h2 : (hg.toLp g : ℝ → H) =ᵐ[(volume.restrict (Ioo a b)).restrict (Ioo α β)] g :=
    ae_restrict_of_ae hg.coeFn_toLp
  have hint : ‖R‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂(volume.restrict (Ioo a b)).restrict (Ioo α β) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1, h2] with t ht1 ht2; rw [ht1, ht2, real_inner_self_eq_norm_sq]
  simpa only [Measure.restrict_restrict_of_subset hsub] using hint

/-- Weak `L²(a, b; H)` convergence implies lower semicontinuity of `∫_{Ioo α β} ‖w(t)‖² dt`
on every subinterval `Ioo α β ⊆ Ioo a b`. -/
theorem setIntegral_norm_sq_le_liminf_of_tendsto_toWeakSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b α β : ℝ}
    (hsub : Ioo α β ⊆ Ioo a b) {w_seq : ℕ → ℝ → H} {w : ℝ → H}
    (hw_seq : ∀ k, MemLp (w_seq k) 2 (volume.restrict (Ioo a b)))
    (hw : MemLp w 2 (volume.restrict (Ioo a b)))
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ _ ((hw_seq k).toLp (w_seq k))) atTop
      (𝓝 (toWeakSpace ℝ _ (hw.toLp w)))) :
    ∫ t in Ioo α β, ‖w t‖ ^ 2 ≤
      Filter.liminf (fun k ↦ ∫ t in Ioo α β, ‖w_seq k t‖ ^ 2) atTop := by
  have h := norm_sq_clm_le_liminf_of_tendsto_toWeakSpace
    (LpToLpRestrictCLM ℝ H ℝ (volume.restrict (Ioo a b)) 2 (Ioo α β)) hlim
  rwa [lp_norm_sq_eq_setIntegral_Ioo hsub hw,
    show (fun k ↦ ‖LpToLpRestrictCLM ℝ H ℝ (volume.restrict (Ioo a b)) 2 (Ioo α β)
      ((hw_seq k).toLp (w_seq k))‖ ^ 2) = fun k ↦ ∫ t in Ioo α β, ‖w_seq k t‖ ^ 2 from
      funext fun k ↦ lp_norm_sq_eq_setIntegral_Ioo hsub (hw_seq k)] at h

private lemma two_mul_fracDirichletForm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {s : ℝ} (w u : VecFracSobolev E m s) :
    2 * w.fracDirichletForm u - u.fracSeminormSq ≤ w.fracSeminormSq := by
  have hnn : 0 ≤ (w - u).fracSeminormSq := VecFracSobolev.fracSeminormSq_nonneg (w - u)
  simp only [VecFracSobolev.fracSeminormSq_eq_fracDirichletForm, sub_eq_add_neg,
    show -u = (-1 : ℝ) • u from (neg_one_smul ℝ u).symm,
    VecFracSobolev.fracDirichletForm_add_left, VecFracSobolev.fracDirichletForm_add_right,
    VecFracSobolev.fracDirichletForm_smul_left, VecFracSobolev.fracDirichletForm_smul_right,
    VecFracSobolev.fracDirichletForm_symm u w] at hnn
  rw [VecFracSobolev.fracSeminormSq_eq_fracDirichletForm w,
    VecFracSobolev.fracSeminormSq_eq_fracDirichletForm u]; linarith

private lemma integrable_fracSeminormSq_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {m : ℕ} {s : ℝ} {Ω : Set E}
    {u : α → VecFracSobolev.zeroOutsideSubmodule E m s Ω} (hu : MemLp u 2 μ) :
    Integrable (fun t ↦ (u t).1.fracSeminormSq) μ := by
  have hcont : Continuous
      (fun w : VecFracSobolev.zeroOutsideSubmodule E m s Ω ↦ w.1.fracSeminormSq) :=
    (show (fun w : VecFracSobolev.zeroOutsideSubmodule E m s Ω ↦ w.1.fracSeminormSq) =
        fun w ↦ VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω w w from
      funext fun w ↦ (VecFracSobolev.zeroOutsideDirichletFormCLM_self w).symm) ▸
      (VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω).isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk continuous_id)
  refine hu.norm.integrable_sq.mono' (hcont.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (VecFracSobolev.fracSeminormSq_nonneg _),
    VecFracSobolev.norm_sq_eq_fracSeminormSq_add_toL2DomainCLM]
  linarith [sq_nonneg ‖VecFracSobolev.toL2DomainCLM E m s Ω (u t)‖]

/-- Weak `L²(a, b; H̃^s(Ω))` convergence implies lower semicontinuity of
`∫_{Ioo α β} [u(t)]_s² dt` on every subinterval `Ioo α β ⊆ Ioo a b`. -/
theorem setIntegral_fracSeminormSq_le_liminf_of_tendsto_toWeakSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {m : ℕ} {s a b α β : ℝ} {Ω : Set E} (hsub : Ioo α β ⊆ Ioo a b)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule E m s Ω}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule E m s Ω}
    (hu_seq : ∀ k, MemLp (u_seq k) 2 (volume.restrict (Ioo a b)))
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ _ ((hu_seq k).toLp (u_seq k))) atTop
      (𝓝 (toWeakSpace ℝ _ (hu.toLp u)))) :
    ∫ t in Ioo α β, (u t).1.fracSeminormSq ≤
      Filter.liminf (fun k ↦ ∫ t in Ioo α β, (u_seq k t).1.fracSeminormSq) atTop := by
  let μ_ab := volume.restrict (Ioo a b)
  let L := fracDirichletRieszSemCLM E m s Ω
  let ψ : ℝ → VecFracSobolev.zeroOutsideSubmodule E m s Ω := (Ioo α β).indicator fun t ↦ L (u t)
  have hψ_mem : MemLp ψ 2 μ_ab :=
    MemLp.indicator (measurableSet_Ioo (a := α) (b := β)).nullMeasurableSet (L.comp_memLp' hu)
  have hdual := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
    (innerSLFlip ℝ (hψ_mem.toLp ψ))
  have hpair (w : ℝ → VecFracSobolev.zeroOutsideSubmodule E m s Ω) (hw : MemLp w 2 μ_ab) :
      ⟪hw.toLp w, hψ_mem.toLp ψ⟫_ℝ = ∫ t in Ioo α β, (w t).1.fracDirichletForm (u t).1 := by
    rw [L2.inner_def]
    have hae : (fun t ↦ ⟪(hw.toLp w : ℝ → _) t, (hψ_mem.toLp ψ : ℝ → _) t⟫_ℝ) =ᵐ[μ_ab]
        (Ioo α β).indicator fun t ↦ (w t).1.fracDirichletForm (u t).1 := by
      filter_upwards [hw.coeFn_toLp, hψ_mem.coeFn_toLp] with t hwt hψt
      rw [hwt, hψt]; by_cases ht : t ∈ Ioo α β <;> simp [ψ, ht, L, inner_fracDirichletRieszSemCLM]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  have hlim_form : Tendsto (fun k ↦ ∫ t in Ioo α β, (u_seq k t).1.fracDirichletForm (u t).1)
      atTop (𝓝 (∫ t in Ioo α β, (u t).1.fracSeminormSq)) := by
    have heq_u : ∫ t in Ioo α β, (u t).1.fracDirichletForm (u t).1 =
        ∫ t in Ioo α β, (u t).1.fracSeminormSq :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        (VecFracSobolev.fracSeminormSq_eq_fracDirichletForm (u t).1).symm
    rw [← heq_u]; exact (hdual.congr fun k ↦ hpair (u_seq k) (hu_seq k)).trans_eq
      (congrArg 𝓝 (hpair u hu))
  have hbdd : Bornology.IsBounded
      (range fun k ↦ (hu_seq k).toLp (u_seq k)) := hlim.isBounded_range_of_toWeakSpace
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ ∫ t in Ioo α β, (u_seq k t).1.fracSeminormSq) :=
    IsCoboundedUnder.of_frequently_le (a := max M 0 ^ 2) <| Frequently.of_forall fun k ↦ by
      have hint_k := integrable_fracSeminormSq_of_memLp (hu_seq k)
      have hlp_eq : ∫ t in Ioo a b, ‖u_seq k t‖ ^ 2 = ‖(hu_seq k).toLp (u_seq k)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ((hu_seq k).coeFn_toLp.symm.mono fun t ht ↦ ?_)
        change ‖u_seq k t‖ ^ 2 = ⟪((hu_seq k).toLp (u_seq k) : ℝ → _) t,
          ((hu_seq k).toLp (u_seq k) : ℝ → _) t⟫_ℝ
        rw [ht, real_inner_self_eq_norm_sq]
      calc ∫ t in Ioo α β, (u_seq k t).1.fracSeminormSq
          ≤ ∫ t in Ioo a b, (u_seq k t).1.fracSeminormSq := setIntegral_mono_set hint_k
              (ae_of_all _ fun _ ↦ VecFracSobolev.fracSeminormSq_nonneg _) hsub.eventuallySubset
        _ ≤ ∫ t in Ioo a b, ‖u_seq k t‖ ^ 2 := integral_mono hint_k (hu_seq k).norm.integrable_sq
            fun t ↦ by
              rw [VecFracSobolev.norm_sq_eq_fracSeminormSq_add_toL2DomainCLM]
              linarith [sq_nonneg ‖VecFracSobolev.toL2DomainCLM E m s Ω (u_seq k t)‖]
        _ = ‖(hu_seq k).toLp (u_seq k)‖ ^ 2 := hlp_eq
        _ ≤ max M 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            ((hM _ (mem_range_self k)).trans (le_max_left M 0)) 2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set I_u := ∫ t in Ioo α β, (u t).1.fracSeminormSq
  have hev : ∀ᶠ k in atTop, I_u - ε ≤ ∫ t in Ioo α β, (u_seq k t).1.fracSeminormSq := by
    filter_upwards [hlim_form.eventually (Ioi_mem_nhds (by linarith : I_u - ε / 2 < I_u))] with k hk
    have hi_form : IntegrableOn (fun t ↦ (u_seq k t).1.fracDirichletForm (u t).1) (Ioo α β) := by
      let B := VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω
      have heq_f : (fun t ↦ (u_seq k t).1.fracDirichletForm (u t).1) =
          fun t ↦ B (u_seq k t) (u t) :=
        funext fun t ↦ (VecFracSobolev.zeroOutsideDirichletFormCLM_apply _ _).symm
      rw [heq_f]
      refine (IntegrableOn.mono_set ((hu_seq k).norm.integrable_mul hu.norm) hsub).mono'
        (B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
          (((hu_seq k).aestronglyMeasurable.prodMk hu.aestronglyMeasurable).mono_measure
            (Measure.restrict_mono hsub le_rfl)))
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]; exact VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _
    have hi_u := IntegrableOn.mono_set (integrable_fracSeminormSq_of_memLp hu) hsub
    have hi_k := IntegrableOn.mono_set (integrable_fracSeminormSq_of_memLp (hu_seq k)) hsub
    have hpt := integral_mono ((hi_form.const_mul 2).sub hi_u) hi_k
      fun t ↦ two_mul_fracDirichletForm_sub_le (u_seq k t).1 (u t).1
    have hsub_eq : ∫ t in Ioo α β, ((fun t ↦ 2 * (u_seq k t).1.fracDirichletForm (u t).1) -
        fun t ↦ (u t).1.fracSeminormSq) t =
        2 * (∫ t in Ioo α β, (u_seq k t).1.fracDirichletForm (u t).1) -
          ∫ t in Ioo α β, (u t).1.fracSeminormSq := by
      dsimp only [Pi.sub_apply]
      rw [integral_sub (hi_form.const_mul 2) hi_u, integral_const_mul]
    rw [hsub_eq] at hpt; dsimp only [I_u] at hk ⊢; linarith
  linarith [le_liminf_of_le hcobdd hev]

private lemma eventually_sub_le_of_le_liminf_of_nonneg {a : ℕ → ℝ} {L : ℝ}
    (h0 : ∀ k, 0 ≤ a k) (hL : L ≤ Filter.liminf a atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, L - ε ≤ a k :=
  (eventually_lt_of_lt_liminf (by linarith : L - ε < Filter.liminf a atTop)
    ⟨0, eventually_map.mpr (Eventually.of_forall h0)⟩).mono fun _ hk ↦ hk.le

private lemma le_of_forall_pos_eventually_le {L R : ℝ} {B : ℕ → ℝ}
    (hR : Tendsto B atTop (𝓝 R)) (hL : ∀ ε > 0, ∀ᶠ k in atTop, L - ε ≤ B k) : L ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk1, hk2⟩ := ((hR.eventually (Iio_mem_nhds (by linarith : R < R + ε / 2))).and
    (hL (ε / 2) (half_pos hε))).exists
  linarith

private lemma continuousOn_setIntegral_Ioo_left {a b : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioo a b)) : ContinuousOn (fun t ↦ ∫ τ in Ioo a t, ψ τ) (Icc a b) := by
  have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rw [uIcc_of_le hab]; exact hψ.congr_set_ae Ioo_ae_eq_Icc.symm : IntegrableOn ψ (uIcc a b))
  rw [uIcc_of_le hab] at hpr
  exact hpr.congr fun t ht ↦ by
    dsimp only; rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

private lemma potential_l1_lipschitz_and_continuous {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) :
    (∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ h₁ h₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω),
        |(∫ x in Ω, |W (h₁ x)|) - (∫ x in Ω, |W (h₂ x)|)| ≤
          (C₁ * (‖h₁‖ + ‖h₂‖) + C₂) * ‖h₁ - h₂‖) ∧
      Continuous (fun h : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ↦
        ∫ x in Ω, |W (h x)|) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hW_sub⟩ := exists_abs_potential_sub_le hW hLip
  let C₂' := C₂ * Real.sqrt (volume Ω).toReal
  have hdiff (h₁ h₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
      |(∫ x in Ω, |W (h₁ x)|) - (∫ x in Ω, |W (h₂ x)|)| ≤
        (C₁ * (‖h₁‖ + ‖h₂‖) + C₂') * ‖h₁ - h₂‖ := by
    have hi₁ := integrable_comp_potential_restrict hW hLip hΩ_bdd h₁
    have hi₂ := integrable_comp_potential_restrict hW hLip hΩ_bdd h₂
    rw [← integral_sub hi₁.2 hi₂.2]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hi₁.2.sub hi₂.2).abs
      (hi₁.1.sub hi₂.1).abs fun _ ↦ abs_abs_sub_abs_le_abs_sub _ _).trans
      (integral_abs_potential_sub_le hC₁.le hC₂.le hW_sub hΩ_bdd h₁ h₂))
  refine ⟨⟨C₁, hC₁.le, C₂', by positivity, hdiff⟩, continuous_iff_continuousAt.mpr fun h₀ ↦ ?_⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  set B : ℝ := C₁ * (2 * ‖h₀‖ + 1) + C₂' + 1; have hB : 0 < B := by positivity
  refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun h hh ↦ ?_⟩
  have hh1 : ‖h - h₀‖ < 1 := dist_eq_norm h h₀ ▸ hh.trans_le (min_le_left _ _)
  have hh2 : ‖h - h₀‖ < ε / B := dist_eq_norm h h₀ ▸ hh.trans_le (min_le_right _ _)
  have hcoef : C₁ * (‖h‖ + ‖h₀‖) + C₂' ≤ B := by
    dsimp [B]; nlinarith [norm_sub_norm_le h h₀]
  rw [Real.dist_eq]
  exact ((hdiff h h₀).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hh2 hB).trans_eq (mul_div_cancel₀ ε hB.ne'))

private lemma damp_eq_bochner_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : ℝ}
    {P_bochner : Lp H 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp H 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → H → H}
    (hP_ae : ∀ (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ τ in Ioo a t, ‖P_op τ (w τ)‖ ^ 2 =
      ∫ τ in Ioo a t, ‖(P_bochner (hw.toLp w) : ℝ → H) τ‖ ^ 2 := by
  refine integral_congr_ae (EventuallyEq.symm ?_)
  have hae : (P_bochner (hw.toLp w) : ℝ → H) =ᵐ[volume.restrict (Ioo a t)] fun τ ↦ P_op τ (w τ) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) (hP_ae w hw)
  filter_upwards [hae] with τ hτ
  rw [hτ]

private lemma integrableOn_fun_add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) : IntegrableOn (fun t ↦ f t + g t) s :=
  (hf.add hg).congr (.of_forall fun _ ↦ Pi.add_apply _ _ _)

private lemma integrableOn_cylEnergy_add_damp {d m : ℕ} {s a b γ : ℝ} (hab : a < b)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ}
    {P_bochner : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
        (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hP_ae : ∀ (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hu_2 : MemLp u 2 (volume.restrict (Ioo a b))) (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hpot_int : IntegrableOn (fun t ↦ ∫ x in Ω, |W ((u t).1.toLp x)|) (Ioo a b)) :
    IntegrableOn
      (fun t ↦ cylEnergy Ω W (u t) (v t) + γ * ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) (Ioo a b) := by
  have hd_cont : ContinuousOn (fun t ↦ γ * ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_setIntegral_Ioo_left hab.le
      (Lp.memLp (P_bochner (hv_2.toLp v))).norm.integrable_sq).congr
      fun _ ht ↦ damp_eq_bochner_integral hP_ae v hv_2 ht)
  have h1 := hv_2.norm.integrable_sq.const_mul (1 / 2 : ℝ)
  have h2 := (integrable_fracSeminormSq_of_memLp hu_2).const_mul (1 / 2 : ℝ)
  have h4 := (hd_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  simp_rw [cylEnergy_def]
  exact integrableOn_fun_add (integrableOn_fun_add (integrableOn_fun_add h1 h2) hpot_int) h4

private lemma integral_cylEnergy_add_damp_eq {d m : ℕ} {s a b α β γ : ℝ} (hab : a < b)
    (hsub : Ioo α β ⊆ Ioo a b) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    {P_bochner : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
        (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hP_ae : ∀ (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hu_2 : MemLp u 2 (volume.restrict (Ioo a b))) (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hpot_int : IntegrableOn (fun t ↦ ∫ x in Ω, |W ((u t).1.toLp x)|) (Ioo a b)) :
    ∫ t in Ioo α β, (cylEnergy Ω W (u t) (v t) + γ * ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) =
      (1 / 2 : ℝ) * (∫ t in Ioo α β, ‖v t‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ t in Ioo α β, (u t).1.fracSeminormSq) +
        (∫ t in Ioo α β, ∫ x in Ω, |W ((u t).1.toLp x)|) +
        γ * ∫ t in Ioo α β, ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2 := by
  have hd_cont : ContinuousOn (fun t ↦ ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) (Icc a b) :=
    (continuousOn_setIntegral_Ioo_left hab.le
      (Lp.memLp (P_bochner (hv_2.toLp v))).norm.integrable_sq).congr
      fun _ ht ↦ damp_eq_bochner_integral hP_ae v hv_2 ht
  have h1 := IntegrableOn.mono_set (hv_2.norm.integrable_sq.const_mul (1 / 2 : ℝ)) hsub
  have h2 := IntegrableOn.mono_set ((integrable_fracSeminormSq_of_memLp hu_2).const_mul (1 / 2 : ℝ))
    hsub
  have h3 := hpot_int.mono_set hsub
  have h4 := ((hd_cont.integrableOn_Icc (μ := volume)).mono_set
    (hsub.trans Ioo_subset_Icc_self)).const_mul γ
  simp_rw [cylEnergy_def]
  rw [integral_add (integrableOn_fun_add (integrableOn_fun_add h1 h2) h3) h4,
    integral_add (integrableOn_fun_add h1 h2) h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma eventually_sub_le_damp_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b α β γ : ℝ} (hab : a < b)
    (hγ : 0 ≤ γ) (hsub : Ioo α β ⊆ Ioo a b)
    {P_bochner : Lp H 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp H 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → H → H} {v_seq : ℕ → ℝ → H} {v : ℝ → H}
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo a b)))
    (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b)))
        ((hv_seq_2 k).toLp (v_seq k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) (hv_2.toLp v))))
    (hP_ae : ∀ (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      γ * (∫ t in Ioo α β, ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) - ε / 4 ≤
        γ * ∫ t in Ioo α β, ∫ τ in Ioo a t, ‖P_op τ (v_seq k τ)‖ ^ 2 := by
  let damp (w : ℝ → H) (t : ℝ) : ℝ := ∫ τ in Ioo a t, ‖P_op τ (w τ)‖ ^ 2
  change ∀ᶠ k in atTop, γ * (∫ t in Ioo α β, damp v t) - ε / 4 ≤
    γ * ∫ t in Ioo α β, damp (v_seq k) t
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · exact Eventually.of_forall fun _ ↦ by simp only [zero_mul, zero_sub]; linarith
  have hsub_Icc : Ioo α β ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
  have hdamp_cont (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
      ContinuousOn (damp w) (Icc a b) :=
    (continuousOn_setIntegral_Ioo_left hab.le (Lp.memLp (P_bochner (hw.toLp w))).norm.integrable_sq)
      |>.congr fun _ ht ↦ damp_eq_bochner_integral hP_ae w hw ht
  let z₀ := P_bochner (hv_2.toLp v)
  let z_k (k : ℕ) := P_bochner ((hv_seq_2 k).toLp (v_seq k))
  have hz_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) (z_k k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) z₀)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ψ ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_wL2 (ψ.comp P_bochner)
  have hzbdd : Bornology.IsBounded (range z_k) := hz_wL2.isBounded_range_of_toWeakSpace
  obtain ⟨M_z, hM_z⟩ := isBounded_iff_forall_norm_le.mp hzbdd
  let R_clm (t : ℝ) := LpToLpRestrictCLM ℝ H ℝ (volume.restrict (Ioo a b)) 2 (Ioo a t)
  have hR_norm (t : ℝ) (ht : t ∈ Icc a b) (y : Lp H 2 (volume.restrict (Ioo a b))) :
      ‖R_clm t y‖ ≤ ‖y‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg y)
    have hy_m : MemLp (y : ℝ → H) 2 (volume.restrict (Ioo a b)) := Lp.memLp y
    have h1 := lp_norm_sq_eq_setIntegral_Ioo (Ioo_subset_Ioo_right ht.2) hy_m
    rw [Lp.toLp_coeFn y hy_m] at h1
    have h2 : ‖y‖ ^ 2 = ∫ τ in Ioo a b, ‖(y : ℝ → H) τ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
    rw [h1, h2]; exact setIntegral_mono_set hy_m.norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Ioo_subset_Ioo_right ht.2).eventuallySubset
  have hR_sq (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))) {t : ℝ} (ht : t ∈ Icc a b) :
      ‖R_clm t (P_bochner (hw.toLp w))‖ ^ 2 = damp w t := by
    let pw := P_bochner (hw.toLp w)
    have h1 := lp_norm_sq_eq_setIntegral_Ioo (Ioo_subset_Ioo_right ht.2) (Lp.memLp pw)
    rw [Lp.toLp_coeFn pw (Lp.memLp pw)] at h1
    rw [h1]; dsimp only [damp]; exact (damp_eq_bochner_integral hP_ae w hw ht).symm
  have hcross_eq (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
      ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ =
        ∫ τ in Ioo a t, ⟪(z_k k : ℝ → H) τ, (z₀ : ℝ → H) τ⟫_ℝ := by
    have h1 : (R_clm t (z_k k) : ℝ → H) =ᵐ[(volume.restrict (Ioo a b)).restrict (Ioo a t)]
        (z_k k : ℝ → H) := LpToLpRestrictCLM_coeFn ℝ (Ioo a t) (z_k k)
    have h2 : (R_clm t z₀ : ℝ → H) =ᵐ[(volume.restrict (Ioo a b)).restrict (Ioo a t)]
        (z₀ : ℝ → H) := LpToLpRestrictCLM_coeFn ℝ (Ioo a t) z₀
    have hint : ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ =
        ∫ τ, ⟪(z_k k : ℝ → H) τ, (z₀ : ℝ → H) τ⟫_ℝ
          ∂(volume.restrict (Ioo a b)).restrict (Ioo a t) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1, h2] with τ hτ1 hτ2; rw [hτ1, hτ2]
    simpa only [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)] using hint
  have hcross_int_ab (k : ℕ) :
      IntegrableOn (fun τ ↦ ⟪(z_k k : ℝ → H) τ, (z₀ : ℝ → H) τ⟫_ℝ) (Ioo a b) :=
    ((Lp.memLp (z_k k)).norm.integrable_mul (Lp.memLp z₀).norm).mono'
      ((Lp.aestronglyMeasurable (z_k k)).inner (Lp.aestronglyMeasurable z₀))
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hcross_cont (k : ℕ) :
      ContinuousOn (fun t ↦ ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ) (Icc a b) :=
    (continuousOn_setIntegral_Ioo_left hab.le (hcross_int_ab k)).congr
      fun _ ht ↦ hcross_eq k ht
  have hcross_meas (k : ℕ) :
      AEStronglyMeasurable (fun t ↦ ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ)
        (volume.restrict (Ioo α β)) :=
    ((hcross_cont k).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hsub_Icc le_rfl)
  have hdct_damp : Tendsto (fun k ↦ ∫ t in Ioo α β, ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo α β, damp v t)) := by
    have heq_lim : ∫ t in Ioo α β, damp v t = ∫ t in Ioo α β, ⟪R_clm t z₀, R_clm t z₀⟫_ℝ :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [real_inner_self_eq_norm_sq, hR_sq v hv_2 (hsub_Icc ht)]
    rw [heq_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M_z 0 * ‖z₀‖)
      hcross_meas (integrable_const _) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((hR_norm t (hsub_Icc ht) (z_k k)).trans
          ((hM_z _ (mem_range_self k)).trans (le_max_left M_z 0)))
        (hR_norm t (hsub_Icc ht) z₀) (norm_nonneg _) (le_max_right M_z 0))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_wL2
        ((innerSLFlip ℝ (R_clm t z₀)).comp (R_clm t))
  set Id_v := ∫ t in Ioo α β, damp v t
  filter_upwards [hdct_damp.eventually (Ioi_mem_nhds
    (sub_lt_self Id_v (by positivity : 0 < ε / 8 / γ)))] with k hk
  have hi_c := ((hcross_cont k).integrableOn_Icc (μ := volume)).mono_set hsub_Icc
  have hi_v := ((hdamp_cont v hv_2).integrableOn_Icc (μ := volume)).mono_set hsub_Icc
  have hi_k := ((hdamp_cont (v_seq k) (hv_seq_2 k)).integrableOn_Icc
    (μ := volume)).mono_set hsub_Icc
  have hpt := setIntegral_mono_on ((hi_c.const_mul 2).sub hi_v) hi_k measurableSet_Ioo
    fun t ht ↦ by
      dsimp only [Pi.sub_apply]
      rw [← hR_sq v hv_2 (hsub_Icc ht), ← hR_sq (v_seq k) (hv_seq_2 k) (hsub_Icc ht)]
      have hsq : 0 ≤ ‖R_clm t (z_k k) - R_clm t z₀‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq; linarith
  have hsub_eq : ∫ t in Ioo α β, ((fun t ↦ 2 * ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ) - damp v) t =
      2 * (∫ t in Ioo α β, ⟪R_clm t (z_k k), R_clm t z₀⟫_ℝ) - Id_v := by
    dsimp only [Pi.sub_apply]
    rw [integral_sub (hi_c.const_mul 2) hi_v, integral_const_mul]
  rw [hsub_eq] at hpt
  have hId : Id_v - ε / 4 / γ ≤ ∫ t in Ioo α β, damp (v_seq k) t := by
    have h2 : Id_v - ε / 4 / γ = 2 * (Id_v - ε / 8 / γ) - Id_v := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hId hγ_pos.le
  rw [mul_sub, mul_div_cancel₀ _ hγ_pos.ne'] at hmul; linarith

private lemma tendsto_setIntegral_of_tendstoUniformlyOn {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_fin : volume s ≠ ⊤) {f_seq : ℕ → ℝ → Y} {f : ℝ → Y}
    (hf_int : ∀ k, IntegrableOn (f_seq k) s) (hf_lim_int : IntegrableOn f s)
    (hunif : TendstoUniformlyOn f_seq f atTop s) :
    Tendsto (fun k ↦ ∫ t in s, f_seq k t) atTop (𝓝 (∫ t in s, f t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set V : ℝ := (volume s).toReal + 1; have hV : 0 < V := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / V) (div_pos hε hV)] with k hk
  rw [dist_eq_norm, ← integral_sub (hf_int k) hf_lim_int]
  calc ‖∫ t in s, (f_seq k t - f t)‖
      ≤ ∫ t in s, ‖f_seq k t - f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in s, (ε / V) := setIntegral_mono_on ((hf_int k).sub hf_lim_int).norm
        (integrableOn_const (hs := hs_fin)) hs_meas fun t ht ↦ by
          rw [← dist_eq_norm, dist_comm]; exact (hk t ht).le
    _ = (volume s).toReal * (ε / V) := by simp [Measure.real]
    _ < V * (ε / V) := mul_lt_mul_of_pos_right (by dsimp [V]; linarith) (div_pos hε hV)
    _ = ε := mul_div_cancel₀ ε hV.ne'

private lemma tendsto_setIntegral_forcing_work {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b α β C_v E₀ : ℝ} (hab : a < b)
    (hsub : Ioo α β ⊆ Ioo a b) {v_seq : ℕ → ℝ → H} {v f : ℝ → H} {E₀_seq : ℕ → ℝ}
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo a b)))
    (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv_ws : ∀ ψ : ℝ → H, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ)))
    (hv_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v)
    (hE₀_lim : Tendsto E₀_seq atTop (𝓝 E₀))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b))) :
    Tendsto (fun k ↦ ∫ t in Ioo α β, (E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ)) atTop
      (𝓝 (∫ t in Ioo α β, (E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hsub_Icc : Ioo α β ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
  have hf_2 : MemLp f 2 (volume.restrict (Ioo a b)) := hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hf_int : Integrable f (volume.restrict (Ioo a b)) := hf.integrable le_top
  have hfv_int (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
      IntegrableOn (fun τ ↦ ⟪f τ, w τ⟫_ℝ) (Ioo a b) :=
    (hf_2.norm.integrable_mul hw.norm).mono'
      (hf_2.aestronglyMeasurable.inner hw.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hwork_meas (k : ℕ) :
      AEStronglyMeasurable (fun t ↦ ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ)
        (volume.restrict (Ioo α β)) :=
    ((continuousOn_setIntegral_Ioo_left hab.le
      (hfv_int (v_seq k) (hv_seq_2 k))).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hsub_Icc le_rfl)
  have hwork_lim : Tendsto (fun k ↦ ∫ t in Ioo α β, ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo α β, ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ)) := by
    let M_f : ℝ := max C_v 0 * ∫ τ in Ioo a b, ‖f τ‖
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_f)
      hwork_meas (integrable_const M_f) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub_t : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right (hsub ht).2.le
      rw [Real.norm_eq_abs]; dsimp only [M_f]; rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_ae ((hfv_int (v_seq k) (hv_seq_2 k)).mono_set hsub_t).abs
          (IntegrableOn.mono_set (hf_int.norm.const_mul (max C_v 0)) hsub_t) ?_).trans
          (setIntegral_mono_set (hf_int.norm.const_mul (max C_v 0))
            (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right C_v 0) (norm_nonneg _))
            hsub_t.eventuallySubset))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact (abs_real_inner_le_norm (f τ) (v_seq k τ)).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right
          ((hv_seq_bdd k τ (Ioo_subset_Icc_self (hsub_t hτ))).trans (le_max_left C_v 0))
          (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub_t : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right (hsub ht).2.le
      let ψ_t := (Ioo a t).indicator f
      have hpair_t (w : ℝ → H) :
          ∫ τ in Ioo a t, ⟪f τ, w τ⟫_ℝ = ∫ τ in Ioo a b, ⟪w τ, ψ_t τ⟫_ℝ := by
        have hfn : (fun τ ↦ ⟪w τ, ψ_t τ⟫_ℝ) = (Ioo a t).indicator fun τ ↦ ⟪f τ, w τ⟫_ℝ := by
          ext τ; by_cases hτ : τ ∈ Ioo a t <;> simp [ψ_t, hτ, real_inner_comm]
        rw [hfn, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_t]
      simpa only [hpair_t] using hv_ws ψ_t (hf_int.indicator measurableSet_Ioo)
  have hsplit (c : ℝ) (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
      ∫ t in Ioo α β, (c + ∫ τ in Ioo a t, ⟪f τ, w τ⟫_ℝ) =
        (volume (Ioo α β)).toReal * c + ∫ t in Ioo α β, ∫ τ in Ioo a t, ⟪f τ, w τ⟫_ℝ := by
    rw [integral_add (integrableOn_const (hs := by simp [Real.volume_Ioo]))
      (((continuousOn_setIntegral_Ioo_left hab.le (hfv_int w hw)).integrableOn_Icc
        (μ := volume)).mono_set hsub_Icc), setIntegral_const, Measure.real, smul_eq_mul]
  rw [show (fun k ↦ ∫ t in Ioo α β, (E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ)) =
      fun k ↦ (volume (Ioo α β)).toReal * E₀_seq k +
        ∫ t in Ioo α β, ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ from
      funext fun k ↦ hsplit (E₀_seq k) (v_seq k) (hv_seq_2 k),
    hsplit E₀ v hv_2]
  exact (hE₀_lim.const_mul _).add hwork_lim

private lemma setIntegral_cylEnergy_ineq_subinterval {d m : ℕ} {s a b α β C_v γ E₀ : ℝ}
    (hab : a < b) (hγ : 0 ≤ γ) (hsub : Ioo α β ⊆ Ioo a b)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ}
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)} {E₀_seq : ℕ → ℝ}
    {P_bochner : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
        (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hu_seq_2 : ∀ k, MemLp (u_seq k) 2 (volume.restrict (Ioo a b)))
    (hu_2 : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) ((hu_seq_2 k).toLp (u_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) (hu_2.toLp u))))
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo a b)))
    (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) ((hv_seq_2 k).toLp (v_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) (hv_2.toLp v))))
    (hv_ws : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ)))
    (hv_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v)
    (hpot_int : IntegrableOn (fun t ↦ ∫ x in Ω, |W ((u t).1.toLp x)|) (Ioo a b))
    (hpot_seq_int : ∀ k, IntegrableOn (fun t ↦ ∫ x in Ω, |W ((u_seq k t).1.toLp x)|) (Ioo a b))
    (hpot_unif : TendstoUniformlyOn (fun k t ↦ ∫ x in Ω, |W ((u_seq k t).1.toLp x)|)
      (fun t ↦ ∫ x in Ω, |W ((u t).1.toLp x)|) atTop (Icc a b))
    (hP_ae : ∀ (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    (hE₀_lim : Tendsto E₀_seq atTop (𝓝 E₀))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (henergy_seq : ∀ k, ∀ t ∈ Icc a b,
      cylEnergy Ω W (u_seq k t) (v_seq k t) + γ * (∫ τ in Ioo a t, ‖P_op τ (v_seq k τ)‖ ^ 2) ≤
        E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ) :
    ∫ t in Ioo α β, (cylEnergy Ω W (u t) (v t) + γ * ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) ≤
      ∫ t in Ioo α β, (E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hsub_Icc : Ioo α β ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
  have hf_2 : MemLp f 2 (volume.restrict (Ioo a b)) := hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hfv_int (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
      IntegrableOn (fun τ ↦ ⟪f τ, w τ⟫_ℝ) (Ioo a b) :=
    (hf_2.norm.integrable_mul hw.norm).mono'
      (hf_2.aestronglyMeasurable.inner hw.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  let A₁ (k : ℕ) := (1 / 2 : ℝ) * ∫ t in Ioo α β, ‖v_seq k t‖ ^ 2
  let A₂ (k : ℕ) := (1 / 2 : ℝ) * ∫ t in Ioo α β, (u_seq k t).1.fracSeminormSq
  let A₃ (k : ℕ) := ∫ t in Ioo α β, ∫ x in Ω, |W ((u_seq k t).1.toLp x)|
  let A₄ (k : ℕ) := γ * ∫ t in Ioo α β, ∫ τ in Ioo a t, ‖P_op τ (v_seq k τ)‖ ^ 2
  let B (k : ℕ) := ∫ t in Ioo α β, (E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ)
  let L₁ : ℝ := (1 / 2 : ℝ) * ∫ t in Ioo α β, ‖v t‖ ^ 2
  let L₂ : ℝ := (1 / 2 : ℝ) * ∫ t in Ioo α β, (u t).1.fracSeminormSq
  let L₃ : ℝ := ∫ t in Ioo α β, ∫ x in Ω, |W ((u t).1.toLp x)|
  let L₄ : ℝ := γ * ∫ t in Ioo α β, ∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2
  have hB_ge (k : ℕ) : A₁ k + A₂ k + A₃ k + A₄ k ≤ B k := by
    have hlhs_int_k := (integrableOn_cylEnergy_add_damp (γ := γ) hab hP_ae
      (hu_seq_2 k) (hv_seq_2 k) (hpot_seq_int k)).mono_set hsub
    have hrhs_k := (((continuousOn_const (c := E₀_seq k)).add (continuousOn_setIntegral_Ioo_left
      hab.le (hfv_int (v_seq k) (hv_seq_2 k)))).integrableOn_Icc (μ := volume)).mono_set hsub_Icc
    rw [← integral_cylEnergy_add_damp_eq hab hsub hP_ae (hu_seq_2 k) (hv_seq_2 k) (hpot_seq_int k)]
    exact setIntegral_mono_on hlhs_int_k hrhs_k measurableSet_Ioo
      fun t ht ↦ henergy_seq k t (hsub_Icc ht)
  have hA₃_lim : Tendsto A₃ atTop (𝓝 L₃) :=
    tendsto_setIntegral_of_tendstoUniformlyOn measurableSet_Ioo (by simp [Real.volume_Ioo])
      (fun k ↦ (hpot_seq_int k).mono_set hsub) (hpot_int.mono_set hsub) (hpot_unif.mono hsub_Icc)
  have hB_lim := tendsto_setIntegral_forcing_work hab hsub hv_seq_2 hv_2 hv_ws hv_seq_bdd hE₀_lim hf
  rw [integral_cylEnergy_add_damp_eq hab hsub hP_ae hu_2 hv_2 hpot_int]
  change L₁ + L₂ + L₃ + L₄ ≤ _
  refine le_of_forall_pos_eventually_le hB_lim fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  have hev₁ : ∀ᶠ k in atTop, L₁ - ε / 4 ≤ A₁ k := by
    filter_upwards [eventually_sub_le_of_le_liminf_of_nonneg
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
      (setIntegral_norm_sq_le_liminf_of_tendsto_toWeakSpace hsub hv_seq_2 hv_2 hv_wL2)
      (half_pos hε)] with k hk; dsimp only [L₁, A₁]; linarith
  have hev₂ : ∀ᶠ k in atTop, L₂ - ε / 4 ≤ A₂ k := by
    filter_upwards [eventually_sub_le_of_le_liminf_of_nonneg
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        VecFracSobolev.fracSeminormSq_nonneg _)
      (setIntegral_fracSeminormSq_le_liminf_of_tendsto_toWeakSpace hsub hu_seq_2 hu_2 hu_wL2)
      (half_pos hε)] with k hk; dsimp only [L₂, A₂]; linarith
  have hev₃ : ∀ᶠ k in atTop, L₃ - ε / 4 ≤ A₃ k :=
    (hA₃_lim.eventually (Ioi_mem_nhds (sub_lt_self L₃ hε4))).mono fun _ hk ↦ hk.le
  have hev₄ : ∀ᶠ k in atTop, L₄ - ε / 4 ≤ A₄ k :=
    eventually_sub_le_damp_integral hab hγ hsub hv_seq_2 hv_2 hv_wL2 hP_ae hε
  filter_upwards [hev₁, hev₂, hev₃, hev₄] with k h1 h2 h3 h4; linarith [hB_ge k]

/-- **Almost-Everywhere Cylindrical Energy and Damping Inequality.** Passes a sequence of
pointwise cylindrical wave energy inequalities (with optional non-negative quadratic damping
`γ * ∫_{Ioo a t} ‖P_op τ (v_k τ)‖²`) to the weak/uniform limit for a.e. `t ∈ (a, b)`. -/
theorem ae_cylindrical_energy_ineq {d m : ℕ} {s a b C_u C_v γ E₀ : ℝ} (hab : a < b) (hγ : 0 ≤ γ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)} {E₀_seq : ℕ → ℝ}
    {P_bochner : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
        (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hu_seq_2 : ∀ k, MemLp (u_seq k) 2 (volume.restrict (Ioo a b)))
    (hu_2 : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) ((hu_seq_2 k).toLp (u_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) (hu_2.toLp u))))
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo a b)))
    (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) ((hv_seq_2 k).toLp (v_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) (hv_2.toLp v))))
    (hv_ws : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ)))
    (hu_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖u_seq k t‖ ≤ C_u)
    (hv_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v)
    (hu_L2_cont : ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b))
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) atTop (Icc a b))
    (hP_ae : ∀ (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    (hE₀_lim : Tendsto E₀_seq atTop (𝓝 E₀))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (henergy_seq : ∀ k, ∀ t ∈ Icc a b,
      cylEnergy Ω W (u_seq k t) (v_seq k t) + γ * (∫ τ in Ioo a t, ‖P_op τ (v_seq k τ)‖ ^ 2) ≤
        E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      cylEnergy Ω W (u t) (v t) + γ * (∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) ≤
        E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨⟨C₁, hC₁, C₂, hC₂, hpot_diff⟩, hg_pot_cont⟩ :=
    potential_l1_lipschitz_and_continuous hΩ_bdd hW hLip
  let ι_u := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
  let g_pot (h : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : ℝ := ∫ x in Ω, |W (h x)|
  let pot (w : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) : ℝ :=
    ∫ x in Ω, |W (w.1.toLp x)|
  have hpot_eq (w : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
      pot w = g_pot (ι_u w) :=
    integral_congr_ae ((VecFracSobolev.toL2DomainCLM_ae w).symm.mono fun _ hx ↦ by
      dsimp only; rw [hx])
  have hpot_cont : ContinuousOn (fun t ↦ pot (u t)) (Icc a b) :=
    (hg_pot_cont.comp_continuousOn hu_L2_cont).congr fun t _ ↦ by
      dsimp only [Function.comp_apply, g_pot]; exact hpot_eq (u t)
  have hpot_int : IntegrableOn (fun t ↦ pot (u t)) (Ioo a b) :=
    (hpot_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hpot_unif : TendstoUniformlyOn (fun k t ↦ pot (u_seq k t)) (fun t ↦ pot (u t))
      atTop (Icc a b) := by
    simp_rw [hpot_eq]
    exact (isCompact_Icc.image_of_continuousOn hu_L2_cont).comp_tendstoUniformlyOn
      (fun _ _ ↦ hg_pot_cont.continuousAt) hu_L2_unif
  have hpot_seq_int (k : ℕ) : IntegrableOn (fun t ↦ pot (u_seq k t)) (Ioo a b) := by
    simp_rw [hpot_eq]
    refine (MemLp.of_bound (hg_pot_cont.comp_aestronglyMeasurable
      (ι_u.continuous.comp_aestronglyMeasurable (hu_seq_2 k).aestronglyMeasurable))
      (|g_pot 0| + (C₁ * max C_u 0 + C₂) * max C_u 0) ?_).integrable le_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have h0 := hpot_diff (ι_u (u_seq k t)) 0; simp only [norm_zero, add_zero, sub_zero] at h0
    have hn : ‖ι_u (u_seq k t)‖ ≤ max C_u 0 :=
      ((VecFracSobolev.norm_toL2DomainCLM_le _).trans (VecFracSobolev.norm_toLp_le _)).trans
        ((hu_seq_bdd k t (Ioo_subset_Icc_self ht)).trans (le_max_left C_u 0))
    have hmul : (C₁ * ‖ι_u (u_seq k t)‖ + C₂) * ‖ι_u (u_seq k t)‖ ≤
        (C₁ * max C_u 0 + C₂) * max C_u 0 :=
      mul_le_mul (by nlinarith) hn (norm_nonneg _) (by positivity)
    linarith [abs_sub_abs_le_abs_sub (g_pot (ι_u (u_seq k t))) (g_pot 0)]
  have hf_2 : MemLp f 2 (volume.restrict (Ioo a b)) := hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hfv_int : IntegrableOn (fun τ ↦ ⟪f τ, v τ⟫_ℝ) (Ioo a b) :=
    (hf_2.norm.integrable_mul hv_2.norm).mono'
      (hf_2.aestronglyMeasurable.inner hv_2.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hLHS_int := integrableOn_cylEnergy_add_damp (γ := γ) hab hP_ae hu_2 hv_2 hpot_int
  have hRHS_int : IntegrableOn (fun t ↦ E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ) (Ioo a b) :=
    (((continuousOn_const (c := E₀)).add
      (continuousOn_setIntegral_Ioo_left hab.le hfv_int)).integrableOn_Icc
        (μ := volume)).mono_set Ioo_subset_Icc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right hLHS_int,
    MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right hRHS_int] with τ hτ hl₁ hl₂
  refine le_of_tendsto_of_tendsto hl₁ hl₂ ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)] with δ hδ
  exact mul_le_mul_of_nonneg_left
    (setIntegral_cylEnergy_ineq_subinterval hab hγ (Ioo_subset_Ioo hτ.1.le (by linarith [hδ.2]))
      hu_seq_2 hu_2 hu_wL2 hv_seq_2 hv_2 hv_wL2 hv_ws hv_seq_bdd hpot_int hpot_seq_int hpot_unif
      hP_ae hE₀_lim hf henergy_seq)
    (inv_nonneg.mpr hδ.1.le)

/-- **Everywhere Cylindrical Energy and Damping Inequality on `[a, b]`.** Upgrades the
almost-everywhere energy-damping inequality to **every** `t ∈ [a, b]` using scalar continuity
`u ∈ C^0_{\mathrm{sc}}([a, b]; H̃^s(Ω))` and `v ∈ C^0_{\mathrm{sc}}([a, b]; L²(Ω))`. -/
theorem cylindrical_energy_ineq_everywhere {d m : ℕ} {s a b C_u C_v γ E₀ : ℝ} (hab : a < b)
    (hγ : 0 ≤ γ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)} {E₀_seq : ℕ → ℝ}
    {P_bochner : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
        (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b))}
    {P_op : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hu_seq_2 : ∀ k, MemLp (u_seq k) 2 (volume.restrict (Ioo a b)))
    (hu_2 : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) ((hu_seq_2 k).toLp (u_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) (hu_2.toLp u))))
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo a b)))
    (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) ((hv_seq_2 k).toLp (v_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) (hv_2.toLp v))))
    (hv_ws : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ)))
    (hu_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖u_seq k t‖ ≤ C_u)
    (hv_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v)
    (hu_L2_cont : ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b))
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) atTop (Icc a b))
    (hu_sc : IsScalarlyContinuousOn u (Icc a b))
    (hv_sc : IsScalarlyContinuousOn v (Icc a b))
    (hP_ae : ∀ (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (hw : MemLp w 2 (volume.restrict (Ioo a b))),
      (P_bochner (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P_op τ (w τ))
    (hE₀_lim : Tendsto E₀_seq atTop (𝓝 E₀))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (henergy_seq : ∀ k, ∀ t ∈ Icc a b,
      cylEnergy Ω W (u_seq k t) (v_seq k t) + γ * (∫ τ in Ioo a t, ‖P_op τ (v_seq k τ)‖ ^ 2) ≤
        E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ) :
    ∀ t ∈ Icc a b,
      cylEnergy Ω W (u t) (v t) + γ * (∫ τ in Ioo a t, ‖P_op τ (v τ)‖ ^ 2) ≤
        E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ := by
  have hae := ae_cylindrical_energy_ineq hab hγ hΩ_bdd hW hLip hu_seq_2 hu_2 hu_wL2 hv_seq_2 hv_2
    hv_wL2 hv_ws hu_seq_bdd hv_seq_bdd hu_L2_cont hu_L2_unif hP_ae hE₀_lim hf henergy_seq
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨-, hg_pot_cont⟩ := potential_l1_lipschitz_and_continuous hΩ_bdd hW hLip
  have hpot_cont : ContinuousOn (fun t ↦ ∫ x in Ω, |W ((u t).1.toLp x)|) (Icc a b) :=
    (hg_pot_cont.comp_continuousOn hu_L2_cont).congr fun t _ ↦
      integral_congr_ae ((VecFracSobolev.toL2DomainCLM_ae (u t)).mono fun _ hx ↦ by
        dsimp only [Function.comp_apply]; rw [hx])
  have hf_2 : MemLp f 2 (volume.restrict (Ioo a b)) := hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hfv_int : IntegrableOn (fun τ ↦ ⟪f τ, v τ⟫_ℝ) (Ioo a b) :=
    (hf_2.norm.integrable_mul hv_2.norm).mono'
      (hf_2.aestronglyMeasurable.inner hv_2.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hd_cont : ContinuousOn (fun s ↦ γ * ∫ τ in Ioo a s, ‖P_op τ (v τ)‖ ^ 2) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_setIntegral_Ioo_left hab.le
      (Lp.memLp (P_bochner (hv_2.toLp v))).norm.integrable_sq).congr
      fun _ hs ↦ damp_eq_bochner_integral hP_ae v hv_2 hs)
  intro t₀ ht₀
  obtain ⟨seq, hseq, hlim⟩ := exists_seq_tendsto_of_ae_Ioo hab hae ht₀
  have htS : Tendsto seq atTop (𝓝[Icc a b] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun j ↦ Ioo_subset_Icc_self (hseq j).1⟩
  have hRHS_lim : Tendsto (fun j ↦ E₀ + ∫ τ in Ioo a (seq j), ⟪f τ, v τ⟫_ℝ) atTop
      (𝓝 (E₀ + ∫ τ in Ioo a t₀, ⟪f τ, v τ⟫_ℝ)) :=
    (((continuousOn_const (c := E₀)).add
      (continuousOn_setIntegral_Ioo_left hab.le hfv_int)) t₀ ht₀).tendsto.comp htS
  have hv_pair : Tendsto (fun j ↦ ⟪v (seq j), v t₀⟫_ℝ) atTop (𝓝 (‖v t₀‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq, ← innerSLFlip_apply_apply ℝ (v t₀) (v t₀)]
    exact (((isScalarlyContinuousOn_iff_forall_dual.mp hv_sc
      (innerSLFlip ℝ (v t₀)) t₀ ht₀).tendsto).comp htS).congr fun j ↦ by
        dsimp only [Function.comp_apply]; exact innerSLFlip_apply_apply ℝ (v t₀) (v (seq j))
  have hu_pair : Tendsto (fun j ↦ (u (seq j)).1.fracDirichletForm (u t₀).1) atTop
      (𝓝 (u t₀).1.fracSeminormSq) := by
    rw [VecFracSobolev.fracSeminormSq_eq_fracDirichletForm,
      ← VecFracSobolev.zeroOutsideDirichletFormCLM_apply (u t₀) (u t₀)]
    exact (((isScalarlyContinuousOn_iff_forall_dual.mp hu_sc
      (VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω (u t₀)) t₀ ht₀).tendsto).comp
        htS).congr fun j ↦ by
      dsimp only [Function.comp_apply]
      rw [VecFracSobolev.zeroOutsideDirichletFormCLM_apply, VecFracSobolev.fracDirichletForm_symm]
  refine le_of_forall_pos_eventually_le hRHS_lim fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  have hev₁ : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) * ‖v t₀‖ ^ 2 - ε / 4 ≤ (1 / 2 : ℝ) * ‖v (seq j)‖ ^ 2 := by
    filter_upwards [hv_pair.eventually (Ioi_mem_nhds (sub_lt_self (‖v t₀‖ ^ 2) hε4))] with j hj
    have hsq : 0 ≤ ‖v (seq j) - v t₀‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at hsq; linarith
  have hev₂ : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) * (u t₀).1.fracSeminormSq - ε / 4 ≤
        (1 / 2 : ℝ) * (u (seq j)).1.fracSeminormSq := by
    filter_upwards [hu_pair.eventually (Ioi_mem_nhds (sub_lt_self (u t₀).1.fracSeminormSq hε4))]
      with j hj; linarith [two_mul_fracDirichletForm_sub_le (u (seq j)).1 (u t₀).1]
  have hev₃ : ∀ᶠ j in atTop, (∫ x in Ω, |W ((u t₀).1.toLp x)|) - ε / 4 ≤
      ∫ x in Ω, |W ((u (seq j)).1.toLp x)| :=
    (((hpot_cont t₀ ht₀).tendsto.comp htS).eventually
      (Ioi_mem_nhds (sub_lt_self _ hε4))).mono fun _ hj ↦ hj.le
  have hev₄ : ∀ᶠ j in atTop, (γ * ∫ τ in Ioo a t₀, ‖P_op τ (v τ)‖ ^ 2) - ε / 4 ≤
      γ * ∫ τ in Ioo a (seq j), ‖P_op τ (v τ)‖ ^ 2 :=
    (((hd_cont t₀ ht₀).tendsto.comp htS).eventually
      (Ioi_mem_nhds (sub_lt_self _ hε4))).mono fun _ hj ↦ hj.le
  filter_upwards [hev₁, hev₂, hev₃, hev₄] with j h1 h2 h3 h4
  have hj_en := (hseq j).2; rw [cylEnergy_def] at hj_en ⊢; linarith

/-- Undamped (`γ = 0`) specialization of `cylindrical_energy_ineq_everywhere`. -/
theorem cylindrical_energy_ineq_everywhere_undamped {d m : ℕ} {s a b C_u C_v E₀ : ℝ} (hab : a < b)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)} {E₀_seq : ℕ → ℝ}
    (hu_seq_2 : ∀ k, MemLp (u_seq k) 2 (volume.restrict (Ioo a b)))
    (hu_2 : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) ((hu_seq_2 k).toLp (u_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) 2
          (volume.restrict (Ioo a b))) (hu_2.toLp u))))
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo a b)))
    (hv_2 : MemLp v 2 (volume.restrict (Ioo a b)))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) ((hv_seq_2 k).toLp (v_seq k))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo a b))) (hv_2.toLp v))))
    (hv_ws : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ)))
    (hu_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖u_seq k t‖ ≤ C_u)
    (hv_seq_bdd : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v)
    (hu_L2_cont : ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b))
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) atTop (Icc a b))
    (hu_sc : IsScalarlyContinuousOn u (Icc a b))
    (hv_sc : IsScalarlyContinuousOn v (Icc a b))
    (hE₀_lim : Tendsto E₀_seq atTop (𝓝 E₀))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (henergy_seq : ∀ k, ∀ t ∈ Icc a b,
      cylEnergy Ω W (u_seq k t) (v_seq k t) ≤ E₀_seq k + ∫ τ in Ioo a t, ⟪f τ, v_seq k τ⟫_ℝ) :
    ∀ t ∈ Icc a b,
      cylEnergy Ω W (u t) (v t) ≤ E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ := by
  have h := cylindrical_energy_ineq_everywhere (γ := 0) (P_bochner := 0) (P_op := fun _ _ ↦ 0)
    hab le_rfl hΩ_bdd hW hLip hu_seq_2 hu_2 hu_wL2 hv_seq_2 hv_2 hv_wL2 hv_ws hu_seq_bdd
    hv_seq_bdd hu_L2_cont hu_L2_unif hu_sc hv_sc
    (fun _ _ ↦ (Lp.coeFn_zero (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
      (volume.restrict (Ioo a b))).mono fun _ hx ↦ hx)
    hE₀_lim hf fun k t ht ↦ by simpa using henergy_seq k t ht
  intro t ht; simpa using h t ht

end EnergySemicontinuity

end Papers.arxiv_2601_18355
