module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Defs
public import Mathlib.Analysis.InnerProductSpace.Completion

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Completion of `H¹` and Cone Norm Estimates (`arXiv:2610.10813`)

Formalizes the completion of `H¹([0, t], ℝ^d)` under the weak norm `‖·‖_H` as
`ℝ^d ⊕ L²([0, t], ℝ^d)`, realization of `L²` primitives inside `H¹([0, t], ℝ^d)`, and the
pointwise, `L²`, `L¹`, and monotonicity estimates on admissible variations, using standard Lean
axioms.

## Main declarations

* `toKSpaceLI`, `denseRange_toKSpace`, `completionEquiv`, `completionEquiv_coe`: isometric density
  of `H1Space d t ht` in `KSpace d t` and the induced `LinearIsometryEquiv` from
  `UniformSpace.Completion (H1Space d t ht)` to `KSpace d t`.
* `existsUnique_h1Space_eval_eq_primitive`, `primitiveH1`, `primitiveH1_eval`,
  `norm_primitiveH1_eq`: canonical realization of `primitive v` in `H1Space d t ht`.
* `pointwise_cone_le`, `admissible_splitFirst_nonpos_ae`, `admissible_norm_sq_ae_le`,
  `admissible_l2_norm_sq_le`, `admissible_l1_norm_le`: pointwise and integral cone bounds on
  admissible variations.
* `admissible_primitive_splitFirst_antitoneOn`, `admissible_primitive_splitFirst_le`,
  `admissible_abs_primitive_splitFirst_le`, `admissible_integral_primitive_splitFirst_sq_le`:
  monotonicity and `L²` control of the first component of the primitive.

## Source correspondence

* `Legendre_paper.tex`: Section 4.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology

public section

/-! ### Isometric density of `H¹([0, t], ℝ^d)` in `K = ℝ^d ⊕ L²((0, t), ℝ^d)` -/

section Completion

/-- Canonical isometric linear embedding `H¹([0, t], ℝ^d) →ₗᵢ[ℝ] K`. -/
def toKSpaceLI (d : ℕ) (t : ℝ) (ht : 0 < t) : H1Space d t ht →ₗᵢ[ℝ] KSpace d t where
  toLinearMap := H1Space.toKSpace d t ht
  norm_map' x := (H1Space.norm_eq_toKSpace x).symm

lemma toKSpaceLI_def (d : ℕ) (t : ℝ) (ht : 0 < t) :
    toKSpaceLI d t ht =
      { toLinearMap := H1Space.toKSpace d t ht
        norm_map' := fun x ↦ (H1Space.norm_eq_toKSpace x).symm } := by rfl

@[simp]
lemma toKSpaceLI_apply {d : ℕ} {t : ℝ} {ht : 0 < t} (x : H1Space d t ht) :
    toKSpaceLI d t ht x = H1Space.toKSpace d t ht x := by rfl

private lemma memLp_Ioo_of_continuousOn {d : ℕ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f (Icc 0 t)) :
    MemLp f 2 (volume.restrict (Ioo 0 t)) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 t)) :=
    (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound hmeas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact hM τ (Ioo_subset_Icc_self hτ)

private lemma exists_h1Space_eval_eq_of_contDiff {d : ℕ} {t : ℝ} (ht : 0 < t)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : ContDiff ℝ 1 x) :
    ∃ h : H1Space d t ht, ∀ τ ∈ Icc 0 t, h.eval τ = x τ := by
  have hcoord : ∀ i : Fin d, ∃ u : TauCeti.W1p volume ⟨Ioo 0 t, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 t)] fun τ ↦ x τ i := by
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hxi : ContDiff ℝ 1 (fun τ ↦ x τ i) := L.contDiff.comp hx
    obtain ⟨u, hu, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo 0 t, isOpen_Ioo⟩) (p := 2) isOpen_univ hxi.contDiffOn
      isCompact_Icc Ioo_subset_Icc_self (Set.subset_univ _)
    exact ⟨u, hu⟩
  choose u hu using hcoord
  refine ⟨⟨u⟩, fun τ hτ ↦ ?_⟩
  ext i
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let w : C(Icc 0 t, ℝ) :=
    ⟨fun s ↦ x s.1 i, (L.continuous.comp hx.continuous).comp continuous_subtype_val⟩
  have hw : TauCeti.W1p.intervalRepresentativeL ht (u i) = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff ht (u i) w).2
    filter_upwards [hu i, ae_restrict_mem measurableSet_Ioo] with s hs hmem
    rw [hs, Set.projIcc_of_mem ht.le (Ioo_subset_Icc_self hmem)]
    rfl
  rw [H1Space.eval_apply]
  change TauCeti.W1p.intervalRepresentativeL ht (u i) (Set.projIcc 0 t ht.le τ) = x τ i
  rw [hw, Set.projIcc_of_mem ht.le hτ]
  rfl

/-- `H¹([0, t], ℝ^d)` embeds with dense range in `K = ℝ^d ⊕ L²((0, t), ℝ^d)`. -/
theorem denseRange_toKSpace (d : ℕ) (t : ℝ) (ht : 0 < t) :
    DenseRange (H1Space.toKSpace d t ht) := by
  rw [Metric.denseRange_iff]
  intro p ε hε
  have hf_dense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (μ := volume.restrict (Ioo 0 t))
    (p := (2 : ℝ≥0∞)) (by norm_num)
  obtain ⟨gLp, hg_dist, g, hg_ae, _, hg_smooth⟩ :=
    Metric.dense_iff.1 hf_dense p.snd (ε / 2) (half_pos hε)
  let a : EuclideanSpace ℝ (Fin d) := p.fst
  let v : EuclideanSpace ℝ (Fin d) := a - g t
  let δ : ℝ := min (t / 2) ((ε / 2) ^ 2 / (4 * (‖v‖ ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos ht) (by positivity)
  have hδ_lt : δ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  let ψ : ℝ → ℝ := fun τ ↦ Real.smoothTransition ((τ - (t - δ)) / δ)
  have hψ_smooth : ContDiff ℝ 1 ψ := by
    refine (Real.smoothTransition.contDiff (n := 1)).comp ?_
    exact ((contDiff_id.sub contDiff_const).div_const δ)
  have hψ_t : ψ t = 1 := by
    simp only [ψ]
    have harg : (t - (t - δ)) / δ = 1 := by rw [sub_sub_cancel, div_self hδ_pos.ne']
    rw [harg, Real.smoothTransition.one]
  have hψ_zero : ∀ τ ≤ t - δ, ψ τ = 0 := fun τ hτ ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hτ) hδ_pos.le
  let x : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ g τ + ψ τ • v
  have hx_smooth : ContDiff ℝ 1 x :=
    (hg_smooth.of_le (by exact_mod_cast le_top)).add (hψ_smooth.smul contDiff_const)
  obtain ⟨h, hh_eval⟩ := exists_h1Space_eval_eq_of_contDiff ht hx_smooth
  have hh_t : h.eval t = a := by
    rw [hh_eval t (right_mem_Icc.2 ht.le)]
    simp [x, hψ_t, v]
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ ψ τ • v
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 t)) :=
    memLp_Ioo_of_continuousOn (hψ_smooth.continuous.smul continuous_const).continuousOn
  let wLp : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 t)) := hw_mem.toLp w
  have hw_sq_le : ‖wLp‖ ^ 2 ≤ δ * ‖v‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq wLp]
    have hcongr : ∫ τ in Ioo 0 t, ‖wLp τ‖ ^ 2 = ∫ τ in Ioo 0 t, ‖w τ‖ ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hw_mem.coeFn_toLp] with τ hτ
      rw [hτ]
    rw [hcongr]
    have hbound : ∀ τ ∈ Ioo 0 t, ‖w τ‖ ^ 2 ≤ (Ioo (t - δ) t).indicator (fun _ ↦ ‖v‖ ^ 2) τ := by
      intro τ hτ
      by_cases hle : τ ≤ t - δ
      · simp [w, hψ_zero τ hle, Set.indicator_nonneg]
      · have hmem : τ ∈ Ioo (t - δ) t := ⟨lt_of_not_ge hle, hτ.2⟩
        rw [Set.indicator_of_mem hmem]
        simp only [w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hψ0 : 0 ≤ ψ τ := Real.smoothTransition.nonneg _
        have hψ1 : ψ τ ≤ 1 := Real.smoothTransition.le_one _
        have hψsq : ψ τ ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hψsq
    have hint_w : IntegrableOn (fun τ ↦ ‖w τ‖ ^ 2) (Ioo 0 t) volume :=
      (hw_mem.norm).integrable_sq
    have hint_ind : IntegrableOn ((Ioo (t - δ) t).indicator (fun _ ↦ ‖v‖ ^ 2)) (Ioo 0 t)
        volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mono_measure
        Measure.restrict_le_self
    have hmono := MeasureTheory.setIntegral_mono_on hint_w hint_ind measurableSet_Ioo hbound
    refine hmono.trans_eq ?_
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Ioo 0 t ∩ Ioo (t - δ) t = Ioo (t - δ) t := by
      ext τ
      simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun hτ ↦ hτ.2, fun hτ ↦ ⟨⟨by linarith [hτ.1], hτ.2⟩, hτ⟩⟩
    rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), sub_sub_cancel]
  have hw_norm_lt : ‖wLp‖ < ε / 2 := by
    have hsq_lt : ‖wLp‖ ^ 2 < (ε / 2) ^ 2 := by
      calc
        ‖wLp‖ ^ 2 ≤ δ * ‖v‖ ^ 2 := hw_sq_le
        _ ≤ ((ε / 2) ^ 2 / (4 * (‖v‖ ^ 2 + 1))) * ‖v‖ ^ 2 := by
          gcongr
          exact min_le_right _ _
        _ < (ε / 2) ^ 2 := by
          have hpos : 0 < ‖v‖ ^ 2 + 1 := by positivity
          have hlt : ‖v‖ ^ 2 < 4 * (‖v‖ ^ 2 + 1) := by linarith [sq_nonneg ‖v‖]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [sq_pos_of_pos (half_pos hε)]
    nlinarith [norm_nonneg wLp, half_pos hε]
  have htoLp_eq : h.toLp = gLp + wLp := by
    apply MeasureTheory.Lp.ext
    filter_upwards [H1Space.toLp_ae_eq h, MeasureTheory.Lp.coeFn_add gLp wLp, hg_ae,
      hw_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with τ hhτ hadd hgτ hwτ hmem
    rw [hhτ, hh_eval τ (Ioo_subset_Icc_self hmem), hadd, Pi.add_apply, hgτ, hwτ]
  refine ⟨h, ?_⟩
  rw [dist_comm, WithLp.prod_dist_eq_of_L2, H1Space.toKSpace_fst, H1Space.toKSpace_snd, hh_t,
    dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg]
  calc
    dist h.toLp p.snd = ‖(gLp - p.snd) + wLp‖ := by
      rw [dist_eq_norm, htoLp_eq]
      congr 1
      abel
    _ ≤ ‖gLp - p.snd‖ + ‖wLp‖ := norm_add_le _ _
    _ = dist gLp p.snd + ‖wLp‖ := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hg_dist hw_norm_lt
    _ = ε := add_halves ε

private lemma surjective_fromCompletion_toKSpace (d : ℕ) (t : ℝ) (ht : 0 < t) :
    Function.Surjective (toKSpaceLI d t ht).fromCompletion := by
  let Φ := (toKSpaceLI d t ht).fromCompletion
  have hclosed : IsClosed (Set.range Φ) := Φ.isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (H1Space.toKSpace d t ht) ⊆ Set.range Φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (toKSpaceLI d t ht).fromCompletion_apply_coe x⟩
  have hdense : DenseRange Φ := (denseRange_toKSpace d t ht).mono hsub
  rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_range]

/-- Isometric isomorphism `UniformSpace.Completion (H1Space d t ht) ≃ₗᵢ[ℝ] KSpace d t`. -/
def completionEquiv (d : ℕ) (t : ℝ) (ht : 0 < t) :
    UniformSpace.Completion (H1Space d t ht) ≃ₗᵢ[ℝ] KSpace d t :=
  LinearIsometryEquiv.ofSurjective (toKSpaceLI d t ht).fromCompletion
    (surjective_fromCompletion_toKSpace d t ht)

lemma completionEquiv_apply {d : ℕ} {t : ℝ} {ht : 0 < t}
    (z : UniformSpace.Completion (H1Space d t ht)) :
    completionEquiv d t ht z = (toKSpaceLI d t ht).fromCompletion z := by
  rw [completionEquiv, LinearIsometryEquiv.coe_ofSurjective]

@[simp]
theorem completionEquiv_coe {d : ℕ} {t : ℝ} {ht : 0 < t} (x : H1Space d t ht) :
    completionEquiv d t ht x = H1Space.toKSpace d t ht x := by
  rw [completionEquiv_apply, LinearIsometry.fromCompletion_apply_coe, toKSpaceLI_apply]

@[simp]
theorem completionEquiv_symm_toKSpace {d : ℕ} {t : ℝ} {ht : 0 < t} (x : H1Space d t ht) :
    (completionEquiv d t ht).symm (H1Space.toKSpace d t ht x) = x := by
  rw [← completionEquiv_coe (ht := ht) x, LinearIsometryEquiv.symm_apply_apply]

end Completion

/-! ### Primitives in `H1Space` -/

section Primitives

private lemma memLp_coord_of_memLp {d : ℕ} {μ : Measure ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 μ) (i : Fin d) :
    MemLp (fun τ ↦ v τ i) 2 μ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact L.comp_memLp' hv

private lemma intervalIntegrable_of_memLp_Icc {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    IntervalIntegrable v volume 0 t := by
  have hint : IntegrableOn v (Icc 0 t) volume := hv.integrable one_le_two
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hint.mono_set Ioc_subset_Icc_self)

private lemma intervalIntegrable_clm_comp {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F} {a b : ℝ} (L : F →L[ℝ] G) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun τ ↦ L (f τ)) volume a b :=
  intervalIntegrable_iff.2 (L.integrable_comp (intervalIntegrable_iff.1 hf))

private lemma intervalIntegrable_splitFirst_of_memLp {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    IntervalIntegrable (fun τ ↦ splitFirst (v τ)) volume 0 t := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hL := intervalIntegrable_clm_comp L (intervalIntegrable_of_memLp_Icc ht hv)
  refine hL.congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp [L, splitFirst_apply hd]

/-- Every `v ∈ L²([0, t], ℝ^d)` has a unique primitive `V ∈ H¹([0, t], ℝ^d)`. -/
theorem existsUnique_h1Space_eval_eq_primitive {d : ℕ} {t : ℝ} (ht : 0 < t)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    ∃! V : H1Space d t ht, ∀ τ ∈ Icc 0 t, V.eval τ = primitive v τ := by
  have hv_int : IntervalIntegrable v volume 0 t := intervalIntegrable_of_memLp_Icc ht.le hv
  have hcoord : ∀ i : Fin d, ∃! u : TauCeti.W1p volume ⟨Ioo 0 t, isOpen_Ioo⟩ 2,
      ∀ τ : Icc 0 t, TauCeti.W1p.intervalRepresentativeL ht u τ = (primitive v τ.1) i := by
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    let vi : ℝ → ℝ := fun τ ↦ v τ i
    have hvi_mem_Icc : MemLp vi 2 (volume.restrict (Icc 0 t)) := memLp_coord_of_memLp hv i
    have hvi_mem_Ioo : MemLp vi 2 (volume.restrict (Ioo 0 t)) :=
      hvi_mem_Icc.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hvi_int : IntervalIntegrable vi volume 0 t :=
      intervalIntegrable_clm_comp L hv_int
    let Vi : ℝ → ℝ := fun τ ↦ ∫ θ in (0 : ℝ)..τ, vi θ
    have hAC : AbsolutelyContinuousOnInterval Vi 0 t :=
      hvi_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hderiv_ae : deriv Vi =ᵐ[volume.restrict (Ioo 0 t)] vi := by
      have hae := hvi_int.ae_hasDerivAt_integral
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae] with τ hτ hmem
      have hmem_uIcc : τ ∈ uIcc 0 t := (uIcc_of_le ht.le).symm ▸ Ioo_subset_Icc_self hmem
      have h0_uIcc : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
      exact (hτ hmem_uIcc 0 h0_uIcc).deriv
    have hderiv_mem : MemLp (deriv Vi) 2 (volume.restrict (Ioo 0 t)) :=
      hvi_mem_Ioo.ae_eq hderiv_ae.symm
    obtain ⟨u, hu, hu_uniq⟩ :=
      TauCeti.W1p.existsUnique_intervalRepresentativeL_eq ht hAC hderiv_mem
    have hprim_eq : ∀ τ ∈ Icc 0 t, (primitive v τ) i = Vi τ := fun τ hτ ↦ by
      have hsub : IntervalIntegrable v volume 0 τ :=
        hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht.le).symm ▸ hτ))
      rw [primitive_apply]
      exact (L.intervalIntegral_comp_comm hsub).symm
    refine ⟨u, fun τ ↦ (hu τ).trans (hprim_eq τ.1 τ.2).symm, fun u' hu' ↦ ?_⟩
    exact hu_uniq u' fun τ ↦ (hu' τ).trans (hprim_eq τ.1 τ.2)
  choose u hu hu_uniq using hcoord
  refine ⟨⟨u⟩, fun τ hτ ↦ ?_, fun V' hV' ↦ ?_⟩
  · ext i
    rw [H1Space.eval_apply]
    change TauCeti.W1p.intervalRepresentativeL ht (u i) (Set.projIcc 0 t ht.le τ) =
      (primitive v τ) i
    rw [Set.projIcc_of_mem ht.le hτ]
    exact hu i ⟨τ, hτ⟩
  · apply H1Space.ext
    funext i
    apply hu_uniq i
    intro τ
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) (hV' τ.1 τ.2)
    rw [H1Space.eval_apply, Set.projIcc_of_mem ht.le τ.2] at h
    exact h

/-- Canonical realization of the primitive `primitive v` in `H1Space d t ht`. -/
def primitiveH1 {d : ℕ} {t : ℝ} (ht : 0 < t) (v : ℝ → EuclideanSpace ℝ (Fin d))
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) : H1Space d t ht :=
  (existsUnique_h1Space_eval_eq_primitive ht v hv).choose

@[simp]
lemma primitiveH1_eval {d : ℕ} {t : ℝ} (ht : 0 < t) (v : ℝ → EuclideanSpace ℝ (Fin d))
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    (primitiveH1 ht v hv).eval τ = primitive v τ :=
  (existsUnique_h1Space_eval_eq_primitive ht v hv).choose_spec.1 τ hτ

lemma eq_primitiveH1_of_eval_eq {d : ℕ} {t : ℝ} (ht : 0 < t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 (volume.restrict (Icc 0 t)))
    {V : H1Space d t ht} (hV : ∀ τ ∈ Icc 0 t, V.eval τ = primitive v τ) :
    V = primitiveH1 ht v hv :=
  (existsUnique_h1Space_eval_eq_primitive ht v hv).choose_spec.2 V hV

lemma norm_sq_primitiveH1_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (v : ℝ → EuclideanSpace ℝ (Fin d))
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    ‖primitiveH1 ht v hv‖ ^ 2 = hNormSq t (primitive v) := by
  rw [H1Space.norm_sq_eq, hNormSq_apply, hNormSq_apply,
    primitiveH1_eval ht v hv (right_mem_Icc.2 ht.le)]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hmem : τ ∈ Icc 0 t := by
    rw [uIcc_of_le ht.le] at hτ
    exact hτ
  rw [primitiveH1_eval ht v hv hmem]

lemma norm_primitiveH1_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (v : ℝ → EuclideanSpace ℝ (Fin d))
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    ‖primitiveH1 ht v hv‖ = hNorm t (primitive v) := by
  rw [hNorm_apply, ← norm_sq_primitiveH1_eq ht v hv, Real.sqrt_sq (norm_nonneg _)]

end Primitives

/-! ### Cone norm bounds on admissible variations -/

section ConeNorm

/-- Pointwise cone estimate for `‖e₁ + w‖ ≤ 1`. -/
theorem pointwise_cone_le {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d))
    (hw : (1 + splitFirst w) ^ 2 + ‖splitTail w‖ ^ 2 ≤ 1) :
    -2 ≤ splitFirst w ∧ splitFirst w ≤ 0 ∧
      ‖w‖ ^ 2 ≤ 2 * |splitFirst w| ∧ 2 * |splitFirst w| ≤ 4 := by
  have h1sq : (1 + splitFirst w) ^ 2 ≤ 1 := by linarith [sq_nonneg ‖splitTail w‖]
  have habs : |1 + splitFirst w| ≤ 1 := by nlinarith [sq_abs (1 + splitFirst w)]
  rw [abs_le] at habs
  have hlo : -2 ≤ splitFirst w := by linarith [habs.1]
  have hhi : splitFirst w ≤ 0 := by linarith [habs.2]
  have habs_w : |splitFirst w| = -splitFirst w := abs_of_nonpos hhi
  have hnsq : ‖w‖ ^ 2 ≤ 2 * |splitFirst w| := by
    rw [norm_sq_split hd w, habs_w]
    nlinarith
  have h4 : 2 * |splitFirst w| ≤ 4 := by
    rw [habs_w]
    linarith
  exact ⟨hlo, hhi, hnsq, h4⟩

lemma admissible_splitFirst_mem_Icc_ae {d : ℕ} {t : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 t), -2 ≤ splitFirst (v τ) ∧ splitFirst (v τ) ≤ 0 := by
  by_cases hd : 0 < d
  · rw [isAdmissibleVariation_iff_split hd] at hv
    filter_upwards [hv.2] with τ hτ
    exact ⟨(pointwise_cone_le hd (v τ) hτ).1, (pointwise_cone_le hd (v τ) hτ).2.1⟩
  · filter_upwards with τ
    have h0 : splitFirst (v τ) = 0 := by simp [splitFirst_def, hd]
    rw [h0]
    constructor <;> norm_num

lemma admissible_splitFirst_nonpos_ae {d : ℕ} {t : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 t), splitFirst (v τ) ≤ 0 := by
  filter_upwards [admissible_splitFirst_mem_Icc_ae hv] with τ hτ
  exact hτ.2

lemma admissible_norm_sq_ae_le {d : ℕ} {t : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      ‖v τ‖ ^ 2 ≤ 2 * |splitFirst (v τ)| ∧ 2 * |splitFirst (v τ)| ≤ 4 := by
  by_cases hd : 0 < d
  · rw [isAdmissibleVariation_iff_split hd] at hv
    filter_upwards [hv.2] with τ hτ
    exact ⟨(pointwise_cone_le hd (v τ) hτ).2.2.1, (pointwise_cone_le hd (v τ) hτ).2.2.2⟩
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    filter_upwards with τ
    have hv0 : v τ = 0 := Subsingleton.elim _ _
    simp [hv0, splitFirst_def]

lemma admissible_norm_ae_le {d : ℕ} {t : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖v τ‖ ≤ 2 := by
  filter_upwards [admissible_norm_sq_ae_le hv] with τ hτ
  have hsq : ‖v τ‖ ^ 2 ≤ 2 ^ 2 := by linarith [hτ.1, hτ.2]
  nlinarith [norm_nonneg (v τ)]

/-- `L²` cone bound `‖v‖²_{L²([0,t])} ≤ 2 |V₁(t)| ≤ 2 ‖V‖_H` for admissible variations. -/
theorem admissible_l2_norm_sq_le {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IsAdmissibleVariation t v) :
    (∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2) ≤ 2 * |splitFirst (primitive v t)| ∧
      2 * |splitFirst (primitive v t)| ≤ 2 * hNorm t (primitive v) := by
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).1 hv |>.1
  have hv_int : IntervalIntegrable v volume 0 t := intervalIntegrable_of_memLp_Icc ht hv_mem
  have hv_sq_int : IntervalIntegrable (fun τ ↦ ‖v τ‖ ^ 2) volume 0 t := by
    have hsq : IntegrableOn (fun τ ↦ ‖v τ‖ ^ 2) (Icc 0 t) volume := (hv_mem.norm).integrable_sq
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hsq.mono_set Ioc_subset_Icc_self)
  have hv1_int : IntervalIntegrable (fun τ ↦ splitFirst (v τ)) volume 0 t :=
    intervalIntegrable_splitFirst_of_memLp hd ht hv_mem
  have hneg2v1_int : IntervalIntegrable (fun τ ↦ -2 * splitFirst (v τ)) volume 0 t :=
    hv1_int.const_mul (-2)
  have hle_ae : (fun τ ↦ ‖v τ‖ ^ 2) ≤ᵐ[volume.restrict (Icc 0 t)]
      fun τ ↦ -2 * splitFirst (v τ) := by
    filter_upwards [admissible_norm_sq_ae_le hv, admissible_splitFirst_nonpos_ae hv]
      with τ hsq hle0
    have habs : |splitFirst (v τ)| = -splitFirst (v τ) := abs_of_nonpos hle0
    linarith [hsq.1, habs]
  have hmono := intervalIntegral.integral_mono_ae_restrict ht hv_sq_int hneg2v1_int hle_ae
  have hprim_nonpos : splitFirst (primitive v t) ≤ 0 := by
    rw [splitFirst_primitive hd hv_int]
    have h0_int : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t := intervalIntegrable_const
    have hle0 := intervalIntegral.integral_mono_ae_restrict ht hv1_int h0_int
      (admissible_splitFirst_nonpos_ae hv)
    simpa using hle0
  have hint_eq : (∫ τ in (0 : ℝ)..t, -2 * splitFirst (v τ)) = 2 * |splitFirst (primitive v t)| := by
    rw [intervalIntegral.integral_const_mul, ← splitFirst_primitive hd hv_int,
      abs_of_nonpos hprim_nonpos]
    ring
  have hl2 : (∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2) ≤ 2 * |splitFirst (primitive v t)| := by
    linarith [hmono, hint_eq]
  have hcomp : |splitFirst (primitive v t)| ≤ ‖primitive v t‖ := by
    have hsq : splitFirst (primitive v t) ^ 2 ≤ ‖primitive v t‖ ^ 2 := by
      rw [norm_sq_split hd]
      linarith [sq_nonneg ‖splitTail (primitive v t)‖]
    nlinarith [abs_nonneg (splitFirst (primitive v t)), norm_nonneg (primitive v t),
      sq_abs (splitFirst (primitive v t))]
  have hnorm_le : ‖primitive v t‖ ≤ hNorm t (primitive v) := by
    rw [hNorm_apply]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hNormSq_apply]
    have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖primitive v τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    linarith
  exact ⟨hl2, by linarith⟩

lemma admissible_l2_norm_sq_le_hNorm {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IsAdmissibleVariation t v) :
    ∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2 ≤ 2 * hNorm t (primitive v) :=
  (admissible_l2_norm_sq_le hd ht hv).1.trans (admissible_l2_norm_sq_le hd ht hv).2

/-- `L¹` cone bound `‖v‖_{L¹([0,t])} ≤ 2 t` for admissible variations. -/
theorem admissible_l1_norm_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IsAdmissibleVariation t v) :
    ∫ τ in (0 : ℝ)..t, ‖v τ‖ ≤ 2 * t := by
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).1 hv |>.1
  have hv_norm_int : IntervalIntegrable (fun τ ↦ ‖v τ‖) volume 0 t :=
    (intervalIntegrable_of_memLp_Icc ht hv_mem).norm
  have h2_int : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 t := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_ae_restrict ht hv_norm_int h2_int
    (admissible_norm_ae_le hv)
  simpa [sub_zero, mul_comm] using hmono

lemma admissible_controlLength_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IsAdmissibleVariation t v) :
    controlLength t v ≤ 2 * t := by
  rw [controlLength_apply]
  exact admissible_l1_norm_le ht hv

lemma admissible_primitive_splitFirst_antitoneOn {d : ℕ} {t : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IsAdmissibleVariation t v) :
    AntitoneOn (fun τ ↦ splitFirst (primitive v τ)) (Icc 0 t) := by
  intro τ₁ hτ₁ τ₂ hτ₂ h₁₂
  by_cases hd : 0 < d
  · have ht : 0 ≤ t := hτ₁.1.trans hτ₁.2
    have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) :=
      (isAdmissibleVariation_iff t v).1 hv |>.1
    have hv_int : IntervalIntegrable v volume 0 t := intervalIntegrable_of_memLp_Icc ht hv_mem
    have h0τ₁ : IntervalIntegrable v volume 0 τ₁ :=
      hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht).symm ▸ hτ₁))
    have h0τ₂ : IntervalIntegrable v volume 0 τ₂ :=
      hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht).symm ▸ hτ₂))
    have hτ₁₂ : IntervalIntegrable (fun θ ↦ splitFirst (v θ)) volume τ₁ τ₂ := by
      have hv₁₂ : IntervalIntegrable v volume τ₁ τ₂ :=
        hv_int.mono_set (uIcc_subset_uIcc ((uIcc_of_le ht).symm ▸ hτ₁)
          ((uIcc_of_le ht).symm ▸ hτ₂))
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
      have hL := intervalIntegrable_clm_comp L hv₁₂
      refine hL.congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      simp [L, splitFirst_apply hd]
    dsimp only
    rw [splitFirst_primitive hd h0τ₁, splitFirst_primitive hd h0τ₂]
    have hsub : (∫ θ in (0 : ℝ)..τ₂, splitFirst (v θ)) -
        ∫ θ in (0 : ℝ)..τ₁, splitFirst (v θ) = ∫ θ in τ₁..τ₂, splitFirst (v θ) := by
      have hv1 : IntervalIntegrable (fun θ ↦ splitFirst (v θ)) volume 0 t :=
        intervalIntegrable_splitFirst_of_memLp hd ht hv_mem
      have hv1_01 : IntervalIntegrable (fun θ ↦ splitFirst (v θ)) volume 0 τ₁ :=
        hv1.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht).symm ▸ hτ₁))
      have hv1_02 : IntervalIntegrable (fun θ ↦ splitFirst (v θ)) volume 0 τ₂ :=
        hv1.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht).symm ▸ hτ₂))
      exact intervalIntegral.integral_interval_sub_left hv1_02 hv1_01
    have hnonpos : ∫ θ in τ₁..τ₂, splitFirst (v θ) ≤ 0 := by
      have hae : (fun θ ↦ splitFirst (v θ)) ≤ᵐ[volume.restrict (Icc τ₁ τ₂)] fun _ ↦ 0 :=
        ae_mono (Measure.restrict_mono (Icc_subset_Icc hτ₁.1 hτ₂.2) le_rfl)
          (admissible_splitFirst_nonpos_ae hv)
      simpa using intervalIntegral.integral_mono_ae_restrict h₁₂ hτ₁₂ intervalIntegrable_const hae
    linarith
  · simp [splitFirst_def, hd]

lemma admissible_primitive_splitFirst_le {d : ℕ} {t : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    splitFirst (primitive v t) ≤ splitFirst (primitive v τ) ∧
      splitFirst (primitive v τ) ≤ 0 := by
  have ht : 0 ≤ t := hτ0.trans hτt
  have hanti := admissible_primitive_splitFirst_antitoneOn hv
  refine ⟨hanti ⟨hτ0, hτt⟩ (right_mem_Icc.2 ht) hτt, ?_⟩
  have h0 := hanti (left_mem_Icc.2 ht) ⟨hτ0, hτt⟩ hτ0
  simpa [primitive_zero, splitFirst_zero] using h0

lemma admissible_abs_primitive_splitFirst_le {d : ℕ} {t : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    |splitFirst (primitive v τ)| ≤ |splitFirst (primitive v t)| := by
  have ht : 0 ≤ t := hτ0.trans hτt
  have hτ := admissible_primitive_splitFirst_le hv hτ0 hτt
  have ht_nonpos := (admissible_primitive_splitFirst_le hv ht le_rfl).2
  rw [abs_of_nonpos hτ.2, abs_of_nonpos ht_nonpos]
  linarith [hτ.1]

lemma admissible_integral_primitive_splitFirst_sq_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IsAdmissibleVariation t v) :
    ∫ τ in (0 : ℝ)..t, splitFirst (primitive v τ) ^ 2 ≤ t * splitFirst (primitive v t) ^ 2 := by
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).1 hv |>.1
  have hprim_cont : ContinuousOn (fun τ ↦ primitive v τ) (Icc 0 t) := by
    have hint : IntegrableOn v (Icc 0 t) volume := hv_mem.integrable one_le_two
    simpa only [primitive_def] using uIcc_of_le ht ▸
      intervalIntegral.continuousOn_primitive_interval ((uIcc_of_le ht).symm ▸ hint)
  have hfirst_cont : ContinuousOn (fun τ ↦ splitFirst (primitive v τ)) (Icc 0 t) := by
    by_cases hd : 0 < d
    · let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
      have hcont : ContinuousOn (fun τ ↦ L (primitive v τ)) (Icc 0 t) :=
        L.continuous.comp_continuousOn hprim_cont
      refine hcont.congr fun τ _ ↦ ?_
      simp [L, splitFirst_apply hd]
    · have h0 : (fun τ ↦ splitFirst (primitive v τ)) = fun _ ↦ 0 := by
        ext τ; simp [splitFirst_def, hd]
      rw [h0]
      exact continuousOn_const
  have hsq_int : IntervalIntegrable (fun τ ↦ splitFirst (primitive v τ) ^ 2) volume 0 t :=
    (hfirst_cont.pow 2).intervalIntegrable_of_Icc ht
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ splitFirst (primitive v t) ^ 2) volume 0 t :=
    intervalIntegrable_const
  have hmono : ∀ τ ∈ Icc 0 t, splitFirst (primitive v τ) ^ 2 ≤ splitFirst (primitive v t) ^ 2 := by
    intro τ hτ
    have habs := admissible_abs_primitive_splitFirst_le hv hτ.1 hτ.2
    nlinarith [abs_nonneg (splitFirst (primitive v τ)), sq_abs (splitFirst (primitive v τ)),
      sq_abs (splitFirst (primitive v t))]
  calc
    ∫ τ in (0 : ℝ)..t, splitFirst (primitive v τ) ^ 2
        ≤ ∫ _ in (0 : ℝ)..t, splitFirst (primitive v t) ^ 2 :=
      intervalIntegral.integral_mono_on ht hsq_int hconst_int hmono
    _ = t * splitFirst (primitive v t) ^ 2 := by simp [sub_zero]

end ConeNorm

end

end Papers.arxiv_2610_10813
