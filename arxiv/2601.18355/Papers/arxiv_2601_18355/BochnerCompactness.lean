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
import PaperLib.Analysis.Variational.WeakStarCompactness
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Joint Bochner Wave Compactness and Lions--Magenes Extraction

Joint Banach--Alaoglu weak-$^*$ compactness, Rellich--Arzelà--Ascoli strong uniform convergence in
$C([a, b]; L^2(\Omega_T))$ and $C([a, b]; H^{-s}(\Omega_0))$, and Lions--Magenes scalar-continuity
lifting for fractional wave sequences (`arXiv:2601.18355v3`, Sections 4--5 and Appendix A), proved
under standard Lean axioms.

## Main declarations

* `tendsto_integral_fracDirichletForm_of_weakStar`: passes weak-$^*$ convergence in
  `zeroOutsideSubmodule E m s Ω` to Bochner integrals of `fracDirichletForm`.
* `exists_subseq_bochner_wave_limit`: extracts a common subsequence `σ` and limit pair `(u, v)`
  satisfying weak-$L^2$ convergence, uniform convergence in `C([a, b]; L²(Ω_T))` and
  `C([a, b]; H^{-s}(Ω₀))`, scalar continuity in `C^0_{sc}([a, b]; H̃^s(Ω_T))` and
  `C^0_{sc}([a, b]; L²(Ω₀))`, and weak derivative `u' = v`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{eq: convergence u^n to u}`, `\label{eq: convergence u^n to u in C0}`,
  `\label{compactness1}`, `\label{eq: convergence u^n to u in C0 II}`,
  `\label{eq: convergence u^n to u in C0 penalty}`, `\label{compactness for u}`:
  `tendsto_integral_fracDirichletForm_of_weakStar`, `exists_subseq_bochner_wave_limit`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section BochnerCompactness

private def fracDirichletRieszCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (s : ℝ) (Ω : Set E) :
    VecFracSobolev.zeroOutsideSubmodule E m s Ω →L[ℝ]
      VecFracSobolev.zeroOutsideSubmodule E m s Ω :=
  (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω)

private lemma inner_fracDirichletRieszCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {s : ℝ} {Ω : Set E} (w z : VecFracSobolev.zeroOutsideSubmodule E m s Ω) :
    w.1.fracDirichletForm z.1 = ⟪w, fracDirichletRieszCLM E m s Ω z⟫_ℝ := by
  have h1 : ⟪w, fracDirichletRieszCLM E m s Ω z⟫_ℝ =
      (VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω z) w :=
    (real_inner_comm _ _).trans (InnerProductSpace.toDual_symm_apply
      (x := w) (y := VecFracSobolev.zeroOutsideDirichletFormCLM E m s Ω z))
  rw [h1, VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
  exact VecFracSobolev.fracDirichletForm_symm w.1 z.1

/-- Weak-$^*$ convergence in `zeroOutsideSubmodule E m s Ω` passes to Bochner integrals of the
fractional Dirichlet form against any Bochner-integrable test function `φ`. -/
theorem tendsto_integral_fracDirichletForm_of_weakStar {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {s : ℝ} {Ω : Set E}
    {u_seq : ℕ → α → VecFracSobolev.zeroOutsideSubmodule E m s Ω}
    {u : α → VecFracSobolev.zeroOutsideSubmodule E m s Ω}
    (hu_ws : ∀ ψ : α → VecFracSobolev.zeroOutsideSubmodule E m s Ω, Integrable ψ μ →
      Tendsto (fun k ↦ ∫ t, ⟪u_seq k t, ψ t⟫_ℝ ∂μ) atTop (𝓝 (∫ t, ⟪u t, ψ t⟫_ℝ ∂μ)))
    {φ : α → VecFracSobolev.zeroOutsideSubmodule E m s Ω} (hφ : Integrable φ μ) :
    Tendsto (fun k ↦ ∫ t, (u_seq k t).1.fracDirichletForm (φ t).1 ∂μ) atTop
      (𝓝 (∫ t, (u t).1.fracDirichletForm (φ t).1 ∂μ)) := by
  simp_rw [inner_fracDirichletRieszCLM]
  exact hu_ws _ ((fracDirichletRieszCLM E m s Ω).integrable_comp hφ)

private lemma exists_subseq_tendstoUniformlyOn_of_compact_lipschitz {Z Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : Z →L[ℝ] Y} (hJ : IsCompactOperator J) {a b C : ℝ} {L : ℝ≥0} {w_seq : ℕ → ℝ → Z}
    (hw_bdd : ∀ n, ∀ t ∈ Icc a b, ‖w_seq n t‖ ≤ C)
    (hlip : ∀ n, LipschitzOnWith L (fun t ↦ J (w_seq n t)) (Icc a b)) :
    ∃ (g : ℝ → Y) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn g (Icc a b) ∧
      TendstoUniformlyOn (fun k t ↦ J (w_seq (φ k) t)) g atTop (Icc a b) := by
  classical
  let K := Icc a b
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  set R : ℝ := max C 0 + 1
  have hQ : IsCompact (closure ((J : Z → Y) '' closedBall 0 R)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap (by positivity)).mp hJ
  let F : ℕ → C(K, Y) := fun n ↦
    ⟨K.domRestrict (fun t ↦ J (w_seq n t)), (hlip n).continuousOn.domRestrict⟩
  have hequi : Equicontinuous (fun n ↦ ⇑(F n)) := fun x ↦ Metric.equicontinuousAt_iff.mpr
    fun ε hε ↦ by
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      refine ⟨ε / ((L : ℝ) + 1), by positivity, fun y hy n ↦ ?_⟩
      calc dist (F n x) (F n y)
          ≤ (L : ℝ) * dist x.1 y.1 := lipschitzOnWith_iff_dist_le_mul.mp (hlip n) x.1 x.2 y.1 y.2
        _ ≤ ((L : ℝ) + 1) * dist x.1 y.1 := by gcongr; linarith
        _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left (dist_comm x.1 y.1 ▸ hy) hL1
        _ = ε := mul_div_cancel₀ ε hL1.ne'
  obtain ⟨f_lim, -, φ, hφ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun x ↦
      ⟨_, hQ, fun n ↦ subset_closure ⟨w_seq n x.1, mem_closedBall_zero_iff.mpr
        (((hw_bdd n x.1 x.2).trans (le_max_left C 0)).trans (by linarith)), rfl⟩⟩).isSeqCompact
      fun n ↦ subset_closure (mem_range_self n)
  let g : ℝ → Y := fun t ↦ if ht : t ∈ Icc a b then f_lim ⟨t, ht⟩ else 0
  have hg_dom : K.domRestrict g = ⇑f_lim := funext fun x ↦ by
    change (if ht : x.1 ∈ Icc a b then f_lim ⟨x.1, ht⟩ else 0) = f_lim x
    exact dite_eq_left x.2
  refine ⟨g, φ, hφ, continuousOn_iff_continuous_domRestrict.mpr (hg_dom ▸ f_lim.continuous), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with k hk t ht
  dsimp only [g]
  rw [dist_comm, dite_eq_left ht]
  exact (ContinuousMap.dist_apply_le_dist (f := F (φ k)) (g := f_lim) ⟨t, ht⟩).trans_lt hk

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

private lemma ae_eq_of_weakStar_of_tendstoUniformlyOn {Z Y : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {J : Z →L[ℝ] Y} {a b : ℝ} {w_seq : ℕ → ℝ → Z} {w_raw : ℝ → Z} {g : ℝ → Y}
    (hw_seq_int : ∀ k, IntegrableOn (w_seq k) (Ioo a b))
    (hw_raw_int : IntegrableOn w_raw (Ioo a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hw_ws : ∀ ψ : ℝ → Z, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪w_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪w_raw t, ψ t⟫_ℝ)))
    (hunif : TendstoUniformlyOn (fun k t ↦ J (w_seq k t)) g atTop (Icc a b)) :
    (fun t ↦ J (w_raw t)) =ᵐ[volume.restrict (Ioo a b)] g := by
  have hg_int : IntegrableOn g (Ioo a b) :=
    (hg_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hJw_int : IntegrableOn (fun t ↦ J (w_raw t)) (Ioo a b) := J.integrable_comp hw_raw_int
  have hint_eq {α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b) :
      ∫ t in Ioo α β, J (w_raw t) = ∫ t in Ioo α β, g t := by
    have hsub : Ioo α β ⊆ Ioo a b := Ioo_subset_Ioo haα hβb
    suffices hdual : ∀ ℓ : StrongDual ℝ Y,
        ℓ (∫ t in Ioo α β, J (w_raw t)) = ℓ (∫ t in Ioo α β, g t) by
      set diff := (∫ t in Ioo α β, J (w_raw t)) - ∫ t in Ioo α β, g t
      obtain ⟨ℓ₀, -, hℓ₀⟩ := exists_dual_vector'' ℝ diff
      have h0 : ℓ₀ diff = 0 := by rw [map_sub, hdual ℓ₀, sub_self]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [h0] using hℓ₀.symm))
    intro ℓ
    let z_ℓ : Z := (InnerProductSpace.toDual ℝ Z).symm (ℓ.comp J)
    have hz_ℓ (z : Z) : ⟪z, z_ℓ⟫_ℝ = ℓ (J z) :=
      (real_inner_comm z_ℓ z).trans (InnerProductSpace.toDual_symm_apply (x := z) (y := ℓ.comp J))
    let ψ : ℝ → Z := (Ioo α β).indicator fun _ ↦ z_ℓ
    have hψ_int : Integrable ψ (volume.restrict (Ioo a b)) :=
      (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Ioo
    have hpair (w : ℝ → Z) (hw : IntegrableOn w (Ioo a b)) :
        ∫ t in Ioo a b, ⟪w t, ψ t⟫_ℝ = ℓ (∫ t in Ioo α β, J (w t)) := by
      have hfn : (fun t ↦ ⟪w t, ψ t⟫_ℝ) = (Ioo α β).indicator fun t ↦ ℓ (J (w t)) := by
        ext t; by_cases ht : t ∈ Ioo α β <;> simp [ψ, ht, hz_ℓ]
      rw [hfn, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
        ← ℓ.integral_comp_comm (J.integrable_comp (hw.mono_set hsub))]
    exact tendsto_nhds_unique
      (((hw_ws ψ hψ_int).congr fun k ↦ hpair (w_seq k) (hw_seq_int k)).trans_eq
        (congrArg 𝓝 (hpair w_raw hw_raw_int)))
      ((ℓ.continuous.tendsto _).comp (tendsto_setIntegral_of_tendstoUniformlyOn measurableSet_Ioo
        (by simp [Real.volume_Ioo]) (fun k ↦ J.integrable_comp ((hw_seq_int k).mono_set hsub))
        (hg_int.mono_set hsub) (hunif.mono (hsub.trans Ioo_subset_Icc_self))))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    MeasureTheory.ae_tendsto_inv_smul_setIntegral_Ioo_right hJw_int,
    MeasureTheory.ae_tendsto_inv_smul_setIntegral_Ioo_right hg_int] with τ hτ hl₁ hl₂
  refine tendsto_nhds_unique hl₁ (hl₂.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)] with δ hδ
  rw [hint_eq hτ.1.le (by linarith [hδ.2])]

private lemma lipschitzOnWith_of_hasWeakLineDerivOn_norm_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b C : ℝ}
    {y y' : ℝ → Y} (hy_cont : ContinuousOn y (Icc a b))
    (hy'_meas : AEStronglyMeasurable y' (volume.restrict (Ioo a b)))
    (hy'_bdd : ∀ t ∈ Icc a b, ‖y' t‖ ≤ C)
    (hderiv : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y y' 1) :
    LipschitzOnWith (Real.toNNReal (max C 0)) y (Icc a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hy'_int : IntegrableOn y' (Ioo a b) :=
    (MemLp.of_bound hy'_meas C (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hy'_bdd t (Ioo_subset_Icc_self ht))).integrable le_top
  have hle {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      ‖y t - y s‖ ≤ max C 0 * (t - s) := by
    rw [← hderiv.integral_eq_sub hy'_int hy_cont EventuallyEq.rfl hs ht]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0) fun τ hτ ↦ ?_
      ).trans_eq ?_
    · rw [Set.uIoc_of_le hst] at hτ
      exact (hy'_bdd τ ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩).trans (le_max_left C 0)
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ (le_max_right C 0)]
  intro s hs t ht; rcases le_total s t with hst | hts
  · rw [dist_comm (y s), dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hle hs ht hst
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle ht hs hts

private lemma hasWeakLineDerivOn_of_tendstoUniformlyOn_weakStar {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (hab : a < b)
    {y_seq v_seq : ℕ → ℝ → H} {y v : ℝ → H} (hv_int : IntegrableOn v (Ioo a b))
    (hy_seq_cont : ∀ k, ContinuousOn (y_seq k) (Icc a b))
    (hv_seq_int : ∀ k, IntegrableOn (v_seq k) (Ioo a b))
    (hderiv : ∀ k, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (y_seq k) (v_seq k) 1)
    (hunif : TendstoUniformlyOn y_seq y atTop (Icc a b))
    (hv_ws : ∀ ψ : ℝ → H, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y v 1 := by
  have heq_on : ∀ t ∈ Ioo a b, y t = y a + ∫ τ in a..t, v τ := fun t ht ↦ by
    have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    suffices hsub_eq : ∫ τ in a..t, v τ = y t - y a by rw [hsub_eq, add_sub_cancel]
    refine ext_inner_right ℝ fun w ↦ ?_
    let ψ : ℝ → H := (Ioo a t).indicator fun _ ↦ w
    have hψ_int : Integrable ψ (volume.restrict (Ioo a b)) :=
      (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Ioo
    have hpair (z : ℝ → H) (hz : IntegrableOn z (Ioo a b)) :
        ∫ τ in Ioo a b, ⟪z τ, ψ τ⟫_ℝ = ⟪∫ τ in a..t, z τ, w⟫_ℝ := by
      have hfn : (fun τ ↦ ⟪z τ, ψ τ⟫_ℝ) = (Ioo a t).indicator fun τ ↦ ⟪z τ, w⟫_ℝ := by
        ext τ; by_cases hτ : τ ∈ Ioo a t <;> simp [ψ, hτ]
      rw [hfn, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      exact Eq.trans
        (integral_congr_ae (.of_forall fun τ ↦ (innerSLFlip_apply_apply ℝ w (z τ)).symm))
        (((innerSLFlip ℝ w).integral_comp_comm (hz.mono_set hsub)).trans
          (innerSLFlip_apply_apply ℝ w _))
    have hl₁ := ((hv_ws ψ hψ_int).congr fun k ↦ hpair (v_seq k) (hv_seq_int k)).trans_eq
      (congrArg 𝓝 (hpair v hv_int))
    have hl₂ : Tendsto (fun k ↦ ⟪y_seq k t - y_seq k a, w⟫_ℝ) atTop (𝓝 ⟪y t - y a, w⟫_ℝ) :=
      ((innerSLFlip ℝ w).continuous.tendsto _).comp
        ((hunif.tendsto_at ht_mem).sub (hunif.tendsto_at ha_mem))
    exact tendsto_nhds_unique hl₁ (hl₂.congr fun k ↦ congrArg (⟪·, w⟫_ℝ)
      ((hderiv k).integral_eq_sub (hv_seq_int k) (hy_seq_cont k)
        EventuallyEq.rfl ha_mem ht_mem).symm)
  exact (((hasWeakLineDerivOn_const (y a)).add (hasWeakLineDerivOn_intervalIntegral_left hv_int))
    |>.congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall
      fun t ht ↦ (heq_on t ht).symm))).congr_ae_deriv (EventuallyEq.of_eq (zero_add v))

private lemma tendsto_toWeakSpace_lp_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure ℝ} {w_seq : ℕ → ℝ → H} {w₀ w₁ : ℝ → H}
    (hw_seq : ∀ k, MemLp (w_seq k) 2 μ) (hw₀ : MemLp w₀ 2 μ) (hw₁ : MemLp w₁ 2 μ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ) ((hw_seq k).toLp (w_seq k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hw₀.toLp w₀))))
    (hae : w₁ =ᵐ[μ] w₀) (hw_seq' : ∀ k, MemLp (w_seq k) 2 μ) :
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ) ((hw_seq' k).toLp (w_seq k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hw₁.toLp w₁))) := by
  have heq₀ : hw₁.toLp w₁ = hw₀.toLp w₀ := MemLp.toLp_congr hw₁ hw₀ hae
  have heq_k (k : ℕ) : (hw_seq' k).toLp (w_seq k) = (hw_seq k).toLp (w_seq k) :=
    MemLp.toLp_congr (hw_seq' k) (hw_seq k) EventuallyEq.rfl
  simpa only [heq₀, heq_k] using hlim

private lemma exists_subseq_bochner_wave_limit_abstract {U_space V_space V₀_space Y_v : Type*}
    [NormedAddCommGroup U_space] [InnerProductSpace ℝ U_space] [CompleteSpace U_space]
    [NormedAddCommGroup V_space] [InnerProductSpace ℝ V_space] [CompleteSpace V_space]
    [NormedAddCommGroup V₀_space] [InnerProductSpace ℝ V₀_space] [CompleteSpace V₀_space]
    [NormedAddCommGroup Y_v] [NormedSpace ℝ Y_v] [CompleteSpace Y_v]
    {a b C_u C_v : ℝ} (hab : a < b) {D : ℝ≥0}
    (ι_u : U_space →L[ℝ] V_space) (hιu_comp : IsCompactOperator ι_u) (hιu_inj : Injective ι_u)
    (R₀ : V_space →L[ℝ] V₀_space) (E₀ : V₀_space →L[ℝ] V_space)
    (hRE₀ : ∀ w : V₀_space, R₀ (E₀ w) = w) (hR₀_norm : ∀ v : V_space, ‖R₀ v‖ ≤ ‖v‖)
    (ι_v : V₀_space →L[ℝ] Y_v) (hιv_comp : IsCompactOperator ι_v) (hιv_inj : Injective ι_v)
    {u_seq : ℕ → ℝ → U_space} {v_seq : ℕ → ℝ → V_space}
    (hu_meas : ∀ n, AEStronglyMeasurable (u_seq n) (volume.restrict (Ioo a b)))
    (hu_bound : ∀ n, ∀ t ∈ Icc a b, ‖u_seq n t‖ ≤ C_u)
    (hv_meas : ∀ n, AEStronglyMeasurable (v_seq n) (volume.restrict (Ioo a b)))
    (hv_bound : ∀ n, ∀ t ∈ Icc a b, ‖v_seq n t‖ ≤ C_v)
    (hu_cont : ∀ n, ContinuousOn (fun t ↦ ι_u (u_seq n t)) (Icc a b))
    (hderiv : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι_u (u_seq n t)) (v_seq n) 1)
    (hv_lip : ∀ n, LipschitzOnWith D (fun t ↦ ι_v (R₀ (v_seq n t))) (Icc a b)) :
    ∃ (σ : ℕ → ℕ) (u : ℝ → U_space) (v : ℝ → V_space),
      StrictMono σ ∧
      (MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ C_u) ∧
      (MemLp v ⊤ (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ‖v t‖ ≤ C_v) ∧
        ∀ t ∈ Icc a b, ‖R₀ (v t)‖ ≤ C_v) ∧
      (IsScalarlyContinuousOn u (Icc a b) ∧
        IsScalarlyContinuousOn (fun t ↦ R₀ (v t)) (Icc a b)) ∧
      (ContinuousOn (fun t ↦ ι_u (u t)) (Icc a b) ∧
        TendstoUniformlyOn (fun k t ↦ ι_u (u_seq (σ k) t)) (fun t ↦ ι_u (u t)) atTop
          (Icc a b)) ∧
      (ContinuousOn (fun t ↦ ι_v (R₀ (v t))) (Icc a b) ∧
        TendstoUniformlyOn (fun k t ↦ ι_v (R₀ (v_seq (σ k) t)))
          (fun t ↦ ι_v (R₀ (v t))) atTop (Icc a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι_u (u t)) v 1 ∧
      (∃ (hu_seq_2 : ∀ n, MemLp (u_seq n) 2 (volume.restrict (Ioo a b)))
          (hu_2 : MemLp u 2 (volume.restrict (Ioo a b))),
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp U_space 2 (volume.restrict (Ioo a b)))
            ((hu_seq_2 (σ k)).toLp (u_seq (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp U_space 2 (volume.restrict (Ioo a b))) (hu_2.toLp u)))) ∧
      (∀ ψ : ℝ → U_space, Integrable ψ (volume.restrict (Ioo a b)) →
        Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪u_seq (σ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo a b, ⟪u t, ψ t⟫_ℝ))) ∧
      (∃ (hv_seq_2 : ∀ n, MemLp (v_seq n) 2 (volume.restrict (Ioo a b)))
          (hv_2 : MemLp v 2 (volume.restrict (Ioo a b))),
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp V_space 2 (volume.restrict (Ioo a b)))
            ((hv_seq_2 (σ k)).toLp (v_seq (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp V_space 2 (volume.restrict (Ioo a b))) (hv_2.toLp v)))) ∧
      (∀ ψ : ℝ → V_space, Integrable ψ (volume.restrict (Ioo a b)) →
        Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hu_ae_bdd (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u_seq n t‖ ≤ C_u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      hu_bound n t (Ioo_subset_Icc_self ht)
  have hv_ae_bdd (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖v_seq n t‖ ≤ C_v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      hv_bound n t (Ioo_subset_Icc_self ht)
  obtain ⟨u_raw, hu_raw_meas, hu_raw_bdd, φ₁, hφ₁, ⟨hu_seq_2, hu_raw_2, hu_wL2⟩, hu_ws₁⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hu_meas hu_ae_bdd
  obtain ⟨v_raw, hv_raw_meas, hv_raw_bdd, φ₂, hφ₂, ⟨hv_φ₁_2, hv_raw_2, hv_wL2⟩, hv_ws₂⟩ :=
    exists_subseq_weakStar_of_ae_norm_le (fun k ↦ hv_meas (φ₁ k)) (fun k ↦ hv_ae_bdd (φ₁ k))
  have hy_lip (n : ℕ) := lipschitzOnWith_of_hasWeakLineDerivOn_norm_le (hu_cont n) (hv_meas n)
    (hv_bound n) (hderiv n)
  obtain ⟨y_cont, φ₃, hφ₃, hy_cont, hy_unif₃⟩ :=
    exists_subseq_tendstoUniformlyOn_of_compact_lipschitz hιu_comp
      (fun k t ht ↦ hu_bound (φ₁ (φ₂ k)) t ht) (fun k ↦ hy_lip (φ₁ (φ₂ k)))
  obtain ⟨z_cont, φ₄, hφ₄, hz_cont, hz_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_compact_lipschitz hιv_comp
      (fun k t ht ↦ (hR₀_norm _).trans (hv_bound (φ₁ (φ₂ (φ₃ k))) t ht))
      (fun k ↦ hv_lip (φ₁ (φ₂ (φ₃ k))))
  let σ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ (φ₄ k)))
  have hσ_mono : StrictMono σ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hφ₂₃₄ : StrictMono (fun k ↦ φ₂ (φ₃ (φ₄ k))) := hφ₂.comp (hφ₃.comp hφ₄)
  have hu_ws_raw : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪u_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪u_raw t, ψ t⟫_ℝ)) := fun ψ hψ ↦
    (hu_ws₁ ψ hψ).comp hφ₂₃₄.tendsto_atTop
  have hv_ws_raw : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v_raw t, ψ t⟫_ℝ)) := fun ψ hψ ↦
    (hv_ws₂ ψ hψ).comp (hφ₃.comp hφ₄).tendsto_atTop
  have hy_unif : TendstoUniformlyOn (fun k t ↦ ι_u (u_seq (σ k) t)) y_cont atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hφ₄.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hy_unif₃ ε hε)
  have hv_seq_2 (n : ℕ) : MemLp (v_seq n) 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound (hv_meas n) C_v (hv_ae_bdd n)
  have hu_ae_y := ae_eq_of_weakStar_of_tendstoUniformlyOn
    (fun k ↦ (hu_seq_2 (σ k)).integrable one_le_two) (hu_raw_2.integrable one_le_two) hy_cont
    hu_ws_raw hy_unif
  have hv_ae_z := ae_eq_of_weakStar_of_tendstoUniformlyOn (J := ι_v.comp R₀)
    (fun k ↦ (hv_seq_2 (σ k)).integrable one_le_two) (hv_raw_2.integrable one_le_two) hz_cont
    hv_ws_raw hz_unif
  have hmeas_Icc : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  obtain ⟨u, hu_sc, hu_ι, hu_le, hu_ae_Icc, -⟩ :=
    exists_isScalarlyContinuousOn_Icc_of_ae_norm_le_of_innerProductSpace hιu_inj hab
      (hmeas_Icc.symm ▸ hu_raw_bdd) hy_cont.isScalarlyContinuousOn (hmeas_Icc.symm ▸ hu_ae_y)
  obtain ⟨v₀_sc, hv₀_sc, hv₀_ι, hv₀_le, hv₀_ae_Icc, -⟩ :=
    exists_isScalarlyContinuousOn_Icc_of_ae_norm_le_of_innerProductSpace hιv_inj hab
      ((hmeas_Icc.symm ▸ hv_raw_bdd).mono fun _ ht ↦ (hR₀_norm _).trans ht)
      hz_cont.isScalarlyContinuousOn (hmeas_Icc.symm ▸ hv_ae_z)
  have hu_ae : u =ᵐ[volume.restrict (Ioo a b)] u_raw := hmeas_Icc ▸ hu_ae_Icc
  have hv₀_ae : v₀_sc =ᵐ[volume.restrict (Ioo a b)] fun t ↦ R₀ (v_raw t) :=
    hmeas_Icc ▸ hv₀_ae_Icc
  let v : ℝ → V_space := fun t ↦ v_raw t - E₀ (R₀ (v_raw t)) + E₀ (v₀_sc t)
  have hv_R₀ (t : ℝ) : R₀ (v t) = v₀_sc t := by
    simp only [v, map_add, map_sub, hRE₀, sub_self, zero_add]
  have hv_ae : v =ᵐ[volume.restrict (Ioo a b)] v_raw := by
    filter_upwards [hv₀_ae] with t ht; simp [v, ht]
  have hu_bdd_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C_u := by
    filter_upwards [hu_ae, hu_raw_bdd] with t h1 h2; rwa [h1]
  have hv_bdd_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖v t‖ ≤ C_v := by
    filter_upwards [hv_ae, hv_raw_bdd] with t h1 h2; rwa [h1]
  have hu_top : MemLp u ⊤ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound (hu_raw_meas.congr hu_ae.symm) C_u hu_bdd_ae
  have hv_top : MemLp v ⊤ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound (hv_raw_meas.congr hv_ae.symm) C_v hv_bdd_ae
  have hu_2 : MemLp u 2 (volume.restrict (Ioo a b)) := hu_raw_2.ae_eq hu_ae.symm
  have hv_2 : MemLp v 2 (volume.restrict (Ioo a b)) := hv_raw_2.ae_eq hv_ae.symm
  have hu_wL2_lim := tendsto_toWeakSpace_lp_congr (fun k ↦ hu_seq_2 (σ k)) hu_raw_2 hu_2
    (hu_wL2.comp hφ₂₃₄.tendsto_atTop) hu_ae (fun k ↦ hu_seq_2 (σ k))
  have hv_wL2_lim := tendsto_toWeakSpace_lp_congr (fun k ↦ hv_φ₁_2 (φ₂ (φ₃ (φ₄ k)))) hv_raw_2
    hv_2 (hv_wL2.comp (hφ₃.comp hφ₄).tendsto_atTop) hv_ae (fun k ↦ hv_seq_2 (σ k))
  have hu_ws : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪u_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪u t, ψ t⟫_ℝ)) := fun ψ hψ ↦
    (hu_ws_raw ψ hψ).trans_eq (congrArg 𝓝 (integral_congr_ae
      (hu_ae.symm.mono fun _ ht ↦ congrArg (⟪·, _⟫_ℝ) ht)))
  have hv_ws : ∀ ψ, Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ)) := fun ψ hψ ↦
    (hv_ws_raw ψ hψ).trans_eq (congrArg 𝓝 (integral_congr_ae
      (hv_ae.symm.mono fun _ ht ↦ congrArg (⟪·, _⟫_ℝ) ht)))
  have hv_sc : IsScalarlyContinuousOn (fun t ↦ R₀ (v t)) (Icc a b) :=
    hv₀_sc.congr fun t _ ↦ hv_R₀ t
  have hu_L2_cont : ContinuousOn (fun t ↦ ι_u (u t)) (Icc a b) :=
    hy_cont.congr fun t ht ↦ hu_ι t ht
  have hu_L2_unif : TendstoUniformlyOn (fun k t ↦ ι_u (u_seq (σ k) t)) (fun t ↦ ι_u (u t))
      atTop (Icc a b) := hy_unif.congr_right fun t ht ↦ (hu_ι t ht).symm
  have hv_L2_cont : ContinuousOn (fun t ↦ ι_v (R₀ (v t))) (Icc a b) :=
    hz_cont.congr fun t ht ↦ by rw [hv_R₀ t, hv₀_ι t ht]
  have hv_L2_unif : TendstoUniformlyOn (fun k t ↦ ι_v (R₀ (v_seq (σ k) t)))
      (fun t ↦ ι_v (R₀ (v t))) atTop (Icc a b) :=
    hz_unif.congr_right fun t ht ↦ by rw [hv_R₀ t, hv₀_ι t ht]
  have hu_wderiv : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι_u (u t)) v 1 :=
    hasWeakLineDerivOn_of_tendstoUniformlyOn_weakStar hab (hv_2.integrable one_le_two)
      (fun k ↦ hu_cont (σ k)) (fun k ↦ (hv_seq_2 (σ k)).integrable one_le_two)
      (fun k ↦ hderiv (σ k)) hu_L2_unif hv_ws
  exact ⟨σ, u, v, hσ_mono, ⟨hu_top, hu_le⟩,
    ⟨hv_top, hv_bdd_ae, fun t ht ↦ by rw [hv_R₀ t]; exact hv₀_le t ht⟩,
    ⟨hu_sc, hv_sc⟩, ⟨hu_L2_cont, hu_L2_unif⟩, ⟨hv_L2_cont, hv_L2_unif⟩, hu_wderiv,
    ⟨fun n ↦ hu_seq_2 n, hu_2, hu_wL2_lim⟩, hu_ws, ⟨hv_seq_2, hv_2, hv_wL2_lim⟩, hv_ws⟩

/-- **Joint Bochner Wave Compactness and Lions–Magenes Engine.** Extracts a common subsequence
`σ` and limit pair `(u, v)` enjoying weak `L²`/weak-$^*$ convergence, uniform convergence in
`C([a, b]; L²(Ω_T))` and `C([a, b]; H^{-s}(Ω₀))`, scalar continuity in
`C^0_{\mathrm{sc}}([a, b]; H̃^s(Ω_T))` and `C^0_{\mathrm{sc}}([a, b]; L²(Ω₀))`, and weak
derivative `u' = v` on `(a, b)`. -/
theorem exists_subseq_bochner_wave_limit {d m : ℕ} {s a b C_u C_v : ℝ} (hs : 0 < s) (hab : a < b)
    {D : ℝ≥0} {Ω₀ Ω_T : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ⊆ Ω_T)
    (hΩ₀_open : IsOpen Ω₀) (hΩT_open : IsOpen Ω_T) (hΩT_bdd : IsBounded Ω_T)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω_T}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω_T)}
    (hu_meas : ∀ n, AEStronglyMeasurable (u_seq n) (volume.restrict (Ioo a b)))
    (hu_bound : ∀ n, ∀ t ∈ Icc a b, ‖u_seq n t‖ ≤ C_u)
    (hv_meas : ∀ n, AEStronglyMeasurable (v_seq n) (volume.restrict (Ioo a b)))
    (hv_bound : ∀ n, ∀ t ∈ Icc a b, ‖v_seq n t‖ ≤ C_v)
    (hu_cont : ∀ n, ContinuousOn
      (fun t ↦ VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T (u_seq n t))
      (Icc a b))
    (hderiv : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T (u_seq n t))
      (v_seq n) 1)
    (hv_lip : ∀ n, LipschitzOnWith D
      (fun t ↦ VecFracSobolev.l2ToDualCLM (EuclideanSpace ℝ (Fin d)) m s Ω₀
        (FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub (v_seq n t)))
      (Icc a b)) :
    ∃ (σ : ℕ → ℕ)
      (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω_T)
      (v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω_T)),
      StrictMono σ ∧
      (MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ C_u) ∧
      (MemLp v ⊤ (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ‖v t‖ ≤ C_v) ∧
        ∀ t ∈ Icc a b,
          ‖FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub (v t)‖ ≤ C_v) ∧
      (IsScalarlyContinuousOn u (Icc a b) ∧ IsScalarlyContinuousOn
        (fun t ↦ FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub (v t))
        (Icc a b)) ∧
      (ContinuousOn
          (fun t ↦ VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T (u t))
          (Icc a b) ∧
        TendstoUniformlyOn
          (fun k t ↦
            VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T (u_seq (σ k) t))
          (fun t ↦ VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T (u t))
          atTop (Icc a b)) ∧
      (ContinuousOn
          (fun t ↦ VecFracSobolev.l2ToDualCLM (EuclideanSpace ℝ (Fin d)) m s Ω₀
            (FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub (v t)))
          (Icc a b) ∧
        TendstoUniformlyOn
          (fun k t ↦ VecFracSobolev.l2ToDualCLM (EuclideanSpace ℝ (Fin d)) m s Ω₀
            (FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub (v_seq (σ k) t)))
          (fun t ↦ VecFracSobolev.l2ToDualCLM (EuclideanSpace ℝ (Fin d)) m s Ω₀
            (FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub (v t)))
          atTop (Icc a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T (u t)) v 1 ∧
      (∃ (hu_seq_2 : ∀ n, MemLp (u_seq n) 2 (volume.restrict (Ioo a b)))
          (hu_2 : MemLp u 2 (volume.restrict (Ioo a b))),
        Tendsto (fun k ↦ toWeakSpace ℝ
            (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω_T) 2
              (volume.restrict (Ioo a b))) ((hu_seq_2 (σ k)).toLp (u_seq (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ
            (Lp (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω_T) 2
              (volume.restrict (Ioo a b))) (hu_2.toLp u)))) ∧
      (∀ ψ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω_T,
        Integrable ψ (volume.restrict (Ioo a b)) →
        Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪u_seq (σ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo a b, ⟪u t, ψ t⟫_ℝ))) ∧
      (∀ φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω_T,
        Integrable φ (volume.restrict (Ioo a b)) →
        Tendsto (fun k ↦ ∫ t in Ioo a b, (u_seq (σ k) t).1.fracDirichletForm (φ t).1) atTop
          (𝓝 (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1))) ∧
      (∃ (hv_seq_2 : ∀ n, MemLp (v_seq n) 2 (volume.restrict (Ioo a b)))
          (hv_2 : MemLp v 2 (volume.restrict (Ioo a b))),
        Tendsto (fun k ↦ toWeakSpace ℝ
            (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω_T)) 2
              (volume.restrict (Ioo a b))) ((hv_seq_2 (σ k)).toLp (v_seq (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ
            (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω_T)) 2
              (volume.restrict (Ioo a b))) (hv_2.toLp v)))) ∧
      (∀ ψ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω_T),
        Integrable ψ (volume.restrict (Ioo a b)) →
        Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo a b, ⟪v t, ψ t⟫_ℝ))) := by
  have h_abs := exists_subseq_bochner_wave_limit_abstract hab
    (VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω_T)
    (VecFracSobolev.isCompactOperator_toL2DomainCLM hs hΩT_bdd)
    (VecFracSobolev.injective_toL2DomainCLM hΩT_open.measurableSet)
    (FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub)
    (FractionalSobolev.extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ₀_open.measurableSet hsub)
    (fun w ↦ FractionalSobolev.restrictL2CLM_extendZeroL2CLM hΩ₀_open.measurableSet hsub w)
    (fun v ↦ FractionalSobolev.norm_restrictL2CLM_le hsub v)
    (VecFracSobolev.l2ToDualCLM (EuclideanSpace ℝ (Fin d)) m s Ω₀)
    (VecFracSobolev.isCompactOperator_l2ToDualCLM hs (hΩT_bdd.subset hsub))
    (VecFracSobolev.injective_l2ToDualCLM hΩ₀_open)
    hu_meas hu_bound hv_meas hv_bound hu_cont hderiv hv_lip
  rcases h_abs with ⟨σ, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨σ, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun φ hφ ↦ tendsto_integral_fracDirichletForm_of_weakStar h9 hφ, h10, h11⟩

end BochnerCompactness

end Papers.arxiv_2601_18355
