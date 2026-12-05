module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.APrioriEstimates

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Spatial Fourier Weak Well-Posedness and Uniqueness for `arXiv:2608.19717v1`

Formalizes the first part of Section 6 of `arXiv:2608.19717v1` (`main.tex` lines 1379–1561):
1. `IsLocallyIntegrableL2Symbol.ae_integrableOn_Ioo_zero`: time-integrability on `(0, T')` for
   almost every frequency under `\eqref{20260811 01}`.
2. `uniquenessTheorem` (`Theorem \ref{uniqueness theorem}`): uniqueness of spatial Fourier weak
   solutions in `L_{2,loc} ∩ H^ψ_{1,2,loc}` under `\eqref{20260811 01}` (omitting the redundant
   `f ∈ L_{2,loc}` hypothesis used neither in the statement cancellation nor in the proof).
3. `weakWell` (`Theorem \ref{weak well}`): unweighted existence, Duhamel representation
   `\eqref{u defn}`, estimates `\eqref{20260321 01-2}`–`\eqref{20260321 02}`, and uniqueness in
   the `L¹`-symbol product class `\eqref{20260819 01}`.
4. `weakWellWeight` (`Corollary \ref{weak well weight}`): quasi-decreasing weighted analogue in
   `L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²)`.

## Main declarations

* `Papers.«arxiv-2608.19717».IsLocallyIntegrableL2Symbol.ae_integrableOn_Ioo_zero`: slicewise
  initial-time integrability `ψ(·, ξ) ∈ L¹(0, T')` for a.e. `ξ`.
* `Papers.«arxiv-2608.19717».uniquenessTheorem`: uniqueness of spatial Fourier weak solutions in
  `L_{2,loc} ∩ H^ψ_{1,2,loc}` (`Theorem \ref{uniqueness theorem}`).
* `Papers.«arxiv-2608.19717».weakWell`: spatial Fourier weak well-posedness and Duhamel
  representation (`Theorem \ref{weak well}`).
* `Papers.«arxiv-2608.19717».weakWellWeight`: weighted spatial Fourier weak well-posedness
  (`Corollary \ref{weak well weight}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{uniqueness theorem}`: `uniquenessTheorem`.
  * `\label{weak well}`: `weakWell`.
  * `\label{weak well weight}`: `weakWellWeight`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace SchwartzMap

namespace Papers.arxiv_2608_19717

section WeakWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma enorm_star_complex (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, norm_star, ofReal_norm]

private lemma lintegral_enorm_sq_eq_eLpNorm_sq' {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ 2 ∂volume = eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

private lemma ae_swap_prod_of_ae_prod' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {P : α × β → Prop}
    (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma ae_prod_eq_zero_of_ae_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℂ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = 0) :
    f =ᵐ[μ.prod ν] 0 := by
  have hmk : hf.mk f =ᵐ[μ.prod ν] 0 := by
    refine (Measure.ae_prod_iff_ae_ae
      (hf.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_zero)).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk, h] with x hx_mk hx_zero
    filter_upwards [hx_mk, hx_zero] with y hy_mk hy_zero
    exact hy_mk.symm.trans hy_zero
  exact hf.ae_eq_mk.trans hmk

private lemma ae_prod_eq_zero_of_ae_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α × β → ℂ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = 0) :
    f =ᵐ[μ.prod ν] 0 :=
  (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
    (ae_prod_eq_zero_of_ae_ae_snd hf.prod_swap h)

private lemma measure_IooENN_le_sum' {T : ℝ≥0∞} (hT : 0 < T) :
    ∃ Tseq : ℕ → ℝ, (∀ k, Tseq k ∈ IooENN T) ∧
      volume.restrict (IooENN T) ≤ Measure.sum fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k)) := by
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  exact ⟨Tseq, fun k ↦ ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩, by
    rw [hTseq_union]; exact Measure.restrict_iUnion_le⟩

private lemma setLIntegral_le_sqrt_mul_lintegral_sq' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) :
    ∫⁻ x in S, g x ∂μ ≤ (μ S) ^ (1 / 2 : ℝ) * (∫⁻ x in S, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (f := fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict S) hhc
    measurable_const.aemeasurable hg
  simpa only [Pi.mul_apply, one_mul, one_div, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] using hh

private lemma integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top {T' : ℝ} {g : ℝ × E → ℂ}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hfin : weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) g < ⊤) :
    IntegrableOn (fun s : ℝ ↦ (eLpNorm (fun x : E ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
  rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap,
    eLpNorm_one_eq_lintegral_eNorm hg_meas.eLpNorm_prod_right] at hfin
  refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable
    hg_meas.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hfin
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, eNorm_eq_self]
  exact ENNReal.ofReal_toReal_le

private lemma hasCompactFourierSupport_exists_ball_bound (φ : 𝓢(E, ℂ))
    (hφ : φ.HasCompactFourierSupport) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      tsupport (bochnerFourier (φ : E → ℂ)) ⊆ Metric.ball (0 : E) R ∧
      (∀ ξ ∉ Metric.ball (0 : E) R, bochnerFourier (φ : E → ℂ) ξ = 0) ∧
      (∀ ξ : E, ‖bochnerFourier (φ : E → ℂ) ξ‖ ≤ M) := by
  obtain ⟨R, hR_sub⟩ := hφ.isCompact.isBounded.subset_ball (0 : E)
  let R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : tsupport (bochnerFourier (φ : E → ℂ)) ⊆ Metric.ball (0 : E) R' :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hcont : Continuous (bochnerFourier (φ : E → ℂ)) := by
    rw [← SchwartzMap.coe_bochnerFourierCLM (E := E) (H := ℂ) φ]
    exact (SchwartzMap.bochnerFourierCLM E ℂ φ).continuous
  obtain ⟨M, hM⟩ := hφ.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨R', max M 0, hR'_pos, le_max_right M 0, hsub, fun ξ hξ ↦ ?_, fun ξ ↦ ?_⟩
  · by_contra hne
    exact hξ (hsub (subset_tsupport _ hne))
  · by_cases hmem : ξ ∈ tsupport (bochnerFourier (φ : E → ℂ))
    · exact (hM ξ hmem).trans (le_max_left M 0)
    · have h0 : bochnerFourier (φ : E → ℂ) ξ = 0 := by
        by_contra hne; exact hmem (subset_tsupport _ hne)
      rw [h0, norm_zero]; exact le_max_right M 0

private lemma ae_memLp_two_star_mul_bochnerFourier {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ) {φ : 𝓢(E, ℂ)}
    (hφ : φ.HasCompactFourierSupport) :
    ∀ᵐ s ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) 2 volume := by
  obtain ⟨R, M, hR_pos, _, _, hR_zero, hM_bd⟩ :=
    hasCompactFourierSupport_exists_ball_bound φ hφ
  have hcont : Continuous (bochnerFourier (φ : E → ℂ)) := by
    rw [← SchwartzMap.coe_bochnerFourierCLM (E := E) (H := ℂ) φ]
    exact (SchwartzMap.bochnerFourierCLM E ℂ φ).continuous
  filter_upwards [hψ_meas.prodMk_left, hψ_l2.2] with s hs_m hs_l2
  have hsm : AEStronglyMeasurable
      (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) volume :=
    hs_m.star.mul hcont.aestronglyMeasurable
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos zero_lt_two,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
    ← lintegral_enorm_sq_eq_eLpNorm_sq' hsm]
  have heq : ∫⁻ ξ : E, ‖star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ‖ₑ ^ 2 ∂volume =
      ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ‖ₑ ^ 2 ∂volume := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases hξ : ξ ∈ Metric.ball (0 : E) R
    · simp [hξ]
    · rw [indicator_of_notMem hξ, hR_zero ξ hξ, mul_zero, eNorm_zero, zero_pow two_ne_zero]
  have hle : ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ‖ₑ ^ 2 ∂volume ≤
      ENNReal.ofReal M ^ 2 * ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (s, ξ)‖ₑ ^ 2 ∂volume := by
    rw [← lintegral_const_mul' (ENNReal.ofReal M ^ 2) _
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne]
    refine lintegral_mono fun ξ ↦ ?_
    rw [eNorm_mul, enorm_star_complex, mul_pow, mul_comm (‖ψ (s, ξ)‖ₑ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    exact pow_le_pow_left₀ bot_le (ofReal_norm (bochnerFourier (φ : E → ℂ) ξ) ▸
      ENNReal.ofReal_le_ofReal (hM_bd ξ)) 2
  rw [heq]
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (hs_l2 R hR_pos))

private lemma memLp_bochnerFourierInvL1L2 {g : E → ℂ} (hg : MemLp g 2 volume) :
    MemLp (bochnerFourierInvL1L2 g) 2 volume :=
  (Lp.memLp _).ae_eq (bochnerFourierInvL1L2_ae_eq_bochnerPlancherelEquiv_symm hg).symm

private lemma l2Pairing_eq_fourier_integral {T : ℝ≥0∞} {u : ℝ × E → ℂ} (φ : 𝓢(E, ℂ))
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ s ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (s, x)) 2 volume) :
    ∀ᵐ s ∂volume.restrict (IooENN T),
      l2Pairing (fun x : E ↦ u (s, x)) (φ : E → ℂ) =
        ∫ ξ : E, sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ) *
          star (bochnerFourier (φ : E → ℂ) ξ) := by
  filter_upwards [hu_mem, sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem] with
    s hsu hsF
  rw [sliceToLp_of_memLp hsu] at hsF
  have h1 := l2Pairing_bochnerPlancherelEquiv_eq hsu (φ.memLp 2 volume)
  have h2 : (⇑(Lp.bochnerPlancherelEquiv E ℂ ((φ.memLp 2 volume).toLp (φ : E → ℂ))) : E → ℂ)
      =ᵐ[volume] bochnerFourier (φ : E → ℂ) :=
    φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume)
  rw [← h1, l2Pairing_congr_ae_left hsF.symm, l2Pairing_congr_ae_right h2, l2Pairing_def]

private lemma l2Pairing_bochnerFourierInvL1L2_star_eq {T : ℝ≥0∞} {ψ u : ℝ × E → ℂ} {φ : 𝓢(E, ℂ)}
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ s ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (s, x)) 2 volume)
    (hg_mem : ∀ᵐ s ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) 2 volume) :
    ∀ᵐ s ∂volume.restrict (IooENN T),
      l2Pairing (fun x : E ↦ u (s, x))
          (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) =
        ∫ ξ : E, (ψ (s, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ)) *
          star (bochnerFourier (φ : E → ℂ) ξ) := by
  filter_upwards [hu_mem, hg_mem,
    sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem] with s hsu hsg hsF
  rw [sliceToLp_of_memLp hsu] at hsF
  let g_s : E → ℂ := fun ξ ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ
  have hinv := bochnerFourierInvL1L2_ae_eq_bochnerPlancherelEquiv_symm hsg
  have h1 := l2Pairing_bochnerPlancherelEquiv_eq hsu
    (Lp.memLp ((Lp.bochnerPlancherelEquiv E ℂ).symm (hsg.toLp g_s)))
  have hback : (Lp.bochnerPlancherelEquiv E ℂ)
      ((Lp.memLp _).toLp (⇑((Lp.bochnerPlancherelEquiv E ℂ).symm (hsg.toLp g_s)))) =
      hsg.toLp g_s := by
    rw [Lp.toLp_coeFn, LinearIsometryEquiv.apply_symm_apply]
  rw [l2Pairing_congr_ae_right hinv, ← h1, hback, l2Pairing_congr_ae_left hsF.symm,
    l2Pairing_congr_ae_right hsg.coeFn_toLp, l2Pairing_def]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [g_s]
  rw [star_mul', star_star]; ring

private lemma l2Pairing_eq_inner_sliceToLp {f : ℝ × E → ℂ} {μ : Measure ℝ}
    (hf_mem : ∀ᵐ t ∂μ, MemLp (fun x : E ↦ f (t, x)) 2 volume) (φ : 𝓢(E, ℂ)) :
    ∀ᵐ t ∂μ, l2Pairing (fun x : E ↦ f (t, x)) (φ : E → ℂ) =
      ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) f t⟫_ℂ := by
  filter_upwards [hf_mem] with t hft
  rw [l2Pairing_eq_inner_toLp hft (φ.memLp 2 volume), sliceToLp_of_memLp hft]
  congr 1

/-- **Interior-to-zero time integrability under `IsLocallyIntegrableL2Symbol`**: for every
`T' ∈ (0, T)`, `s ↦ ψ(s, ξ)` belongs to `L¹(0, T')` for almost every `ξ ∈ E`. -/
theorem IsLocallyIntegrableL2Symbol.ae_integrableOn_Ioo_zero {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ : IsLocallyIntegrableL2Symbol T ψ) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    ∀ᵐ ξ : E ∂volume, IntegrableOn (fun s : ℝ ↦ ψ (s, ξ)) (Ioo 0 T') volume := by
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hψ_T' : AEStronglyMeasurable ψ (μT'.prod volume) :=
    hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hball : ∀ m : ℕ, ∀ᵐ ξ ∂volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)),
      ∫⁻ s in Ioo 0 T', ‖ψ (s, ξ)‖ₑ ∂volume < ⊤ := fun m ↦ by
    have hlt := hψ.1 T' hT' ((m : ℝ) + 1) (by positivity)
    have hprod_meas : AEStronglyMeasurable ψ
        (μT'.prod (volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))) :=
      hψ_T'.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hswap : ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1),
          ∫⁻ s in Ioo 0 T', ‖ψ (s, ξ)‖ₑ ∂volume ∂volume =
        ∫⁻ s in Ioo 0 T',
          ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1), ‖ψ (s, ξ)‖ₑ ∂volume ∂volume :=
      (lintegral_lintegral_swap (μ := μT')
        (ν := volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))
        (f := fun s ξ ↦ ‖ψ (s, ξ)‖ₑ) hprod_meas.eNorm).symm
    rw [← hswap] at hlt
    exact ae_lt_top' (AEMeasurable.lintegral_prod_left' hprod_meas.eNorm) hlt.ne
  have hcov : (⋃ m : ℕ, Metric.ball (0 : E) ((m : ℝ) + 1)) = Set.univ := by
    ext ξ; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
    exact ⟨m, hm.trans (by linarith)⟩
  have hfin_all : ∀ᵐ ξ : E ∂volume, ∫⁻ s in Ioo 0 T', ‖ψ (s, ξ)‖ₑ ∂volume < ⊤ := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcov, ae_restrict_iUnion_iff]
    exact hball
  filter_upwards [hψ_T'.prod_swap.prodMk_left, hfin_all] with ξ hξ_sm hξ_fin
  exact ⟨hξ_sm, hξ_fin⟩

private lemma uniquenessTheorem_on_Ioo {T : ℝ≥0∞} {ψ f u₁ u₂ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hu₁_weak : IsSpatialFourierWeakSolution T ψ f u₁)
    (hu₁_psi : MemPsiOneTwoLoc T ψ u₁)
    (hu₂_weak : IsSpatialFourierWeakSolution T ψ f u₂)
    (hu₂_psi : MemPsiOneTwoLoc T ψ u₂)
    {T' : ℝ} (hT' : T' ∈ IooENN T) :
    u₁ =ᵐ[(volume.restrict (Ioo 0 T')).prod volume] u₂ := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  let v := u₁ - u₂
  let G := pseudoDiffOp T ψ v
  have hv_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) v :=
    hu₁_weak.1.sub one_le_two one_le_two ENNReal.ofNat_ne_top aemeasurable_const hu₂_weak.1
  have hv_psi : MemPsiOneTwoLoc T ψ v := hu₁_psi.sub hψ_meas hu₂_psi
  have hv_meas_T : AEStronglyMeasurable v (μT.prod volume) := hv_loc.aestronglyMeasurable_IooENN
  have hv_mem_T : ∀ᵐ s ∂μT, MemLp (fun x : E ↦ v (s, x)) 2 volume :=
    hv_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
      (.of_forall fun _ ↦ zero_lt_one)
  have hu₁_meas := hu₁_weak.1.aestronglyMeasurable_IooENN
  have hu₁_mem := hu₁_weak.1.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hu₂_meas := hu₂_weak.1.aestronglyMeasurable_IooENN
  have hu₂_mem := hu₂_weak.1.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hG_meas_T : AEStronglyMeasurable G (μT.prod volume) :=
    aestronglyMeasurable_pseudoDiffOp T ψ v
  have hG_meas_T' : AEStronglyMeasurable G (μT'.prod volume) :=
    hG_meas_T.mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hψv_mem : ∀ᵐ s ∂μT,
      MemLp (fun ξ : E ↦ ψ (s, ξ) * sliceBochnerFourier μT v (s, ξ)) 2 volume :=
    hv_psi.ae_memLp_two_mul_fourier hψ_meas
  have hG_mem_T : ∀ᵐ s ∂μT, MemLp (fun x : E ↦ G (s, x)) 2 volume := by
    have hprod_meas : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT v p)
        (μT.prod volume) :=
      hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT v)
    exact ae_memLp_two_sliceBochnerFourierInv hprod_meas hψv_mem
  have hG_mem_T' : ∀ᵐ s ∂μT', MemLp (fun x : E ↦ G (s, x)) 2 volume := ae_mono hμ_le hG_mem_T
  have hG_int_norm : IntegrableOn (fun s ↦ (eLpNorm (fun x : E ↦ G (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
    refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top hG_meas_T' ?_
    rw [hv_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
    exact (hv_psi T' hT').2.2
  have hG_lp_int : IntegrableOn (sliceToLp 2 (volume : Measure E) G) (Ioo 0 T') volume :=
    integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hG_meas_T' hG_mem_T' hG_int_norm
  have hG_F_ae := sliceBochnerFourier_pseudoDiffOp_ae_eq hψ_meas hψv_mem
  have h_test : ∀ φ : 𝓢(E, ℂ), φ.HasCompactFourierSupport →
      ∀ᵐ t ∂μT', ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) v t⟫_ℂ =
        ⟪φ.toLp 2 volume, ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s⟫_ℂ := fun φ hφ ↦ by
    obtain ⟨_, h1_u, h1_f, h1_id⟩ := hu₁_weak.2 φ hφ
    obtain ⟨_, h2_u, h2_f, h2_id⟩ := hu₂_weak.2 φ hφ
    have hg_mem := ae_memLp_two_star_mul_bochnerFourier hψ_meas hψ_l2 hφ
    have h_op_ae : ∀ᵐ s ∂μT,
        l2Pairing (fun x : E ↦ v (s, x))
            (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) =
          l2Pairing (fun x : E ↦ G (s, x)) (φ : E → ℂ) := by
      filter_upwards [l2Pairing_bochnerFourierInvL1L2_star_eq hv_meas_T hv_mem_T hg_mem,
        l2Pairing_eq_fourier_integral φ hG_meas_T hG_mem_T,
        Measure.ae_ae_of_ae_prod hG_F_ae] with s hs1 hs2 hsF
      rw [hs1, hs2]
      exact integral_congr_ae (hsF.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    have h_diff_ae : ∀ᵐ s ∂μT,
        l2Pairing (fun x : E ↦ u₁ (s, x))
            (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) -
          l2Pairing (fun x : E ↦ u₂ (s, x))
            (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) =
          l2Pairing (fun x : E ↦ G (s, x)) (φ : E → ℂ) := by
      filter_upwards [hu₁_mem, hu₂_mem, hg_mem, h_op_ae] with s hs1 hs2 hsg hs_op
      rw [← l2Pairing_sub_left hs1 hs2 (memLp_bochnerFourierInvL1L2 hsg)]
      exact hs_op
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hu₁_mem,
      ae_mono hμ_le hu₂_mem, ae_mono hμ_le h1_id, ae_mono hμ_le h2_id,
      ae_mono hμ_le (l2Pairing_eq_inner_sliceToLp hv_mem_T φ)] with
      t ht htu1 htu2 hid1 hid2 hv_inn
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
      Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
    have h_lhs : ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) v t⟫_ℂ =
        l2Pairing (fun x : E ↦ u₁ (t, x)) (φ : E → ℂ) -
          l2Pairing (fun x : E ↦ u₂ (t, x)) (φ : E → ℂ) := by
      rw [← hv_inn]
      exact l2Pairing_sub_left htu1 htu2 (φ.memLp 2 volume)
    have h_rhs : l2Pairing (fun x : E ↦ u₁ (t, x)) (φ : E → ℂ) -
          l2Pairing (fun x : E ↦ u₂ (t, x)) (φ : E → ℂ) =
        ⟪φ.toLp 2 volume, ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s⟫_ℂ := by
      rw [hid1, hid2, add_sub_add_right_eq_sub,
        ← integral_sub ((h1_u T' hT').mono_set hsub_t) ((h2_u T' hT').mono_set hsub_t),
        integral_congr_ae (ae_mono hμt_le h_diff_ae),
        integral_congr_ae (ae_mono hμt_le (l2Pairing_eq_inner_sliceToLp hG_mem_T φ))]
      have hcomm := (innerSL ℂ (φ.toLp 2 volume)).integral_comp_comm (hG_lp_int.mono_set hsub_t)
      change ∫ s in Ioo 0 t, ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) G s⟫_ℂ =
        ⟪φ.toLp 2 volume, ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s⟫_ℂ at hcomm
      exact hcomm
    exact h_lhs.trans h_rhs
  obtain ⟨φseq, hφ_supp, hφ_dense⟩ :=
    SchwartzMap.exists_countable_dense_hasCompactFourierSupport (E := E) (H := ℂ)
  have h_all : ∀ᵐ t ∂μT', ∀ n : ℕ,
      ⟪(φseq n).toLp 2 volume,
        sliceToLp 2 (volume : Measure E) v t -
          ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s⟫_ℂ = 0 :=
    ae_all_iff.mpr fun n ↦ (h_test (φseq n) (hφ_supp n)).mono fun t ht ↦ by
      rw [inner_sub_right, ht, sub_self]
  have h_lp_eq : ∀ᵐ t ∂μT',
      ∃ ht : MemLp (fun x : E ↦ v (t, x)) 2 volume,
        ht.toLp (fun x : E ↦ v (t, x)) =
          ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s := by
    filter_upwards [ae_mono hμ_le hv_mem_T, h_all] with t hvt ht_all
    refine ⟨hvt, ?_⟩
    let z : Lp ℂ 2 (volume : Measure E) :=
      sliceToLp 2 (volume : Measure E) v t - ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s
    have hsub : Set.range (fun n : ℕ ↦ (φseq n).toLp 2 volume) ⊆
        {w : Lp ℂ 2 (volume : Measure E) | ⟪w, z⟫_ℂ = 0} := by
      rintro _ ⟨n, rfl⟩; exact ht_all n
    have hclosed : IsClosed {w : Lp ℂ 2 (volume : Measure E) | ⟪w, z⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hz_zero : z = 0 := inner_self_eq_zero.mp (closure_minimal hsub hclosed (hφ_dense z))
    rw [← sliceToLp_of_memLp hvt]
    exact sub_eq_zero.mp hz_zero
  let H : ℝ × E → ℂ := fun p ↦ ψ p * sliceBochnerFourier μT v p
  have hH_meas_T' : AEStronglyMeasurable H (μT'.prod volume) :=
    (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT v)).mono_measure
      (Measure.prod_mono hμ_le le_rfl)
  have hH_mem_T' : ∀ᵐ s ∂μT', MemLp (fun ξ : E ↦ H (s, ξ)) 2 volume := ae_mono hμ_le hψv_mem
  have hH_int_norm : IntegrableOn (fun s ↦ (eLpNorm (fun ξ : E ↦ H (s, ξ)) 2 volume).toReal)
      (Ioo 0 T') volume := by
    refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top hH_meas_T' ?_
    rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap]
    have hfin := (hv_psi T' hT').2.2
    rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top
      ((hψ_meas.norm.aemeasurable.pow_const 2).mono_measure (Measure.prod_mono hμ_le le_rfl))
      ((aestronglyMeasurable_sliceBochnerFourier μT v).mono_measure
        (Measure.prod_mono hμ_le le_rfl))] at hfin
    refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae ?_)) hfin
    filter_upwards [hH_meas_T'.prodMk_left] with s hs
    rw [← eLpNorm_eNorm _ hs]
    refine eLpNorm_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [H]
    rw [max_eq_left (sq_nonneg _), ENNReal.toReal_ofNat, one_div,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast ‖ψ (s, ξ)‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one, ofReal_norm, eNorm_mul]
  have h_pl_slice : ∀ᵐ t ∂μT',
      ∃ ht : MemLp (fun ξ : E ↦ sliceBochnerFourier μT v (t, ξ)) 2 volume,
        ht.toLp (fun ξ : E ↦ sliceBochnerFourier μT v (t, ξ)) =
          ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) H s := by
    have hF_mem_T' := ae_mono hμ_le (ae_memLp_two_sliceBochnerFourier hv_meas_T hv_mem_T)
    have hF_eq_T' :=
      ae_mono hμ_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hv_meas_T hv_mem_T)
    have hG_F_slice := ae_mono hμ_le (Measure.ae_ae_of_ae_prod hG_F_ae)
    have hG_pl :=
      ae_mono hμ_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hG_meas_T hG_mem_T)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_lp_eq, hF_mem_T', hF_eq_T'] with
      t ht ⟨hvt, hvt_eq⟩ hFt hFt_eq
    refine ⟨hFt, ?_⟩
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have hμt_le : volume.restrict (Ioo 0 t) ≤ μT' := Measure.restrict_mono hsub_t le_rfl
    rw [sliceToLp_of_memLp hvt] at hFt_eq
    have hLHS : hFt.toLp (fun ξ ↦ sliceBochnerFourier μT v (t, ξ)) =
        Lp.bochnerPlancherelEquiv E ℂ (hvt.toLp (fun x ↦ v (t, x))) :=
      Lp.ext_iff.mpr (hFt.coeFn_toLp.trans hFt_eq)
    have h_comm :=
      ((Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap).integral_comp_comm
        (hG_lp_int.mono_set hsub_t)
    change ∫ s in Ioo 0 t, Lp.bochnerPlancherelEquiv E ℂ (sliceToLp 2 (volume : Measure E) G s) =
      Lp.bochnerPlancherelEquiv E ℂ (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s) at h_comm
    have h_integrand : (fun s ↦ Lp.bochnerPlancherelEquiv E ℂ (sliceToLp 2 volume G s))
        =ᵐ[volume.restrict (Ioo 0 t)] sliceToLp 2 (volume : Measure E) H := by
      filter_upwards [ae_mono hμt_le hH_mem_T',
        ae_mono hμt_le hG_pl, ae_mono hμt_le hG_F_slice] with s hHs hGpl hGF
      rw [sliceToLp_of_memLp hHs]
      exact Lp.ext_iff.mpr ((hGpl.symm.trans hGF).trans hHs.coeFn_toLp.symm)
    rw [hLHS, hvt_eq, ← h_comm]
    exact integral_congr_ae h_integrand
  have hFv_meas_T' : AEStronglyMeasurable (sliceBochnerFourier μT v) (μT'.prod volume) :=
    (aestronglyMeasurable_sliceBochnerFourier μT v).mono_measure (Measure.prod_mono hμ_le le_rfl)
  have h_volterra_prod : ∀ᵐ p ∂(μT'.prod volume),
      sliceBochnerFourier μT v p = ∫ s in Ioo 0 p.1, H (s, p.2) :=
    (ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp hH_meas_T' hH_mem_T' hH_int_norm
      hFv_meas_T').mpr h_pl_slice
  have hH_int_ξ : ∀ᵐ ξ : E ∂volume, IntegrableOn (fun s ↦ H (s, ξ)) (Ioo 0 T') volume :=
    ae_integrableOn_of_integrableOn_eLpNorm_two hH_meas_T' hH_mem_T' hH_int_norm
  have h_zero_swap : ∀ᵐ ξ : E ∂volume, ∀ᵐ t ∂μT', sliceBochnerFourier μT v (t, ξ) = 0 := by
    filter_upwards [hψ_l2.ae_integrableOn_Ioo_zero hψ_meas hT', hH_int_ξ,
      ae_swap_prod_of_ae_prod' h_volterra_prod] with ξ hψ_int hH_int h_eq
    exact ae_eq_zero_of_ae_eq_setIntegral_Ioo_mul hT'.1 hψ_int hH_int h_eq
  have h_F_zero : sliceBochnerFourier μT v =ᵐ[μT'.prod volume] 0 :=
    ae_prod_eq_zero_of_ae_ae_fst hFv_meas_T' h_zero_swap
  have h_v_zero : v =ᵐ[μT'.prod volume] 0 := by
    refine ae_prod_eq_of_ae_slice_eq (hv_meas_T.mono_measure (Measure.prod_mono hμ_le le_rfl))
      aestronglyMeasurable_zero ?_
    filter_upwards [ae_mono hμ_le hv_mem_T,
      ae_mono hμ_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hv_meas_T hv_mem_T),
      Measure.ae_ae_of_ae_prod h_F_zero] with t hvt hFt h0
    rw [sliceToLp_of_memLp hvt] at hFt
    have hpl0 : Lp.bochnerPlancherelEquiv E ℂ (hvt.toLp (fun x ↦ v (t, x))) = 0 := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [hFt, h0, Lp.coeFn_zero ℂ 2 volume] with ξ hξ1 hξ2 hξ3
      exact hξ1.symm.trans (hξ2.trans hξ3.symm)
    have hlp0 : hvt.toLp (fun x ↦ v (t, x)) = 0 :=
      (Lp.bochnerPlancherelEquiv E ℂ).injective (hpl0.trans (map_zero _).symm)
    exact hvt.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero ℂ 2 volume)
  exact h_v_zero.mono fun p hp ↦ sub_eq_zero.mp hp

/-- **Uniqueness of spatial Fourier weak solutions**: when `ψ` is locally integrable in time
with values in `L^2` (`IsLocallyIntegrableL2Symbol T ψ`), any two spatial Fourier weak
solutions `u₁, u₂` in `MemPsiOneTwoLoc T ψ` agree almost everywhere on `(0, T) × E`. -/
theorem uniquenessTheorem {T : ℝ≥0∞} {ψ f u₁ u₂ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hu₁_weak : IsSpatialFourierWeakSolution T ψ f u₁)
    (hu₁_psi : MemPsiOneTwoLoc T ψ u₁)
    (hu₂_weak : IsSpatialFourierWeakSolution T ψ f u₂)
    (hu₂_psi : MemPsiOneTwoLoc T ψ u₂) :
    u₁ =ᵐ[(volume.restrict (IooENN T)).prod volume] u₂ := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero, Filter.EventuallyEq]
  obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum' hT
  have hle_prod : (volume.restrict (IooENN T)).prod (volume : Measure E) ≤
      Measure.sum fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume := by
    rw [← Measure.prod_sum_left]; exact Measure.prod_mono hle_sum le_rfl
  exact ae_mono hle_prod (Measure.ae_sum_iff.mpr fun k ↦
    uniquenessTheorem_on_Ioo hψ_meas hψ_l2 hu₁_weak hu₁_psi hu₂_weak hu₂_psi (hTseq_mem k))

private lemma ae_integrableOn_sliceBochnerFourier_Ioo_zero {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    ∀ᵐ ξ : E ∂volume, IntegrableOn
      (fun s : ℝ ↦ sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ))
      (Ioo 0 T') volume := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT f
  have hf_mem := hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hsq_lt : ∫⁻ ξ : E, ∫⁻ s in Ioo 0 T',
      ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume ∂volume < ⊤ := by
    have hF_am : AEMeasurable (Function.uncurry fun s (ξ : E) ↦
        ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2) (μT'.prod volume) :=
      (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2
    rw [← lintegral_lintegral_swap hF_am]
    have hpl : ∀ᵐ s ∂μT', ∫⁻ ξ : E, ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume =
        ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume := by
      filter_upwards [ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq
        hf_loc.aestronglyMeasurable_IooENN hf_mem),
        (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
        (hf_loc T' hT').1.prodMk_left] with s hpl hFs hfs
      rw [lintegral_enorm_sq_eq_eLpNorm_sq' hFs, lintegral_enorm_sq_eq_eLpNorm_sq' hfs, hpl]
    rw [lintegral_congr_ae hpl]
    have hsq := weightedMixedELpNorm_two_two_time_weight_sq (μ := μT')
      (w := fun _ ↦ (1 : ℝ)) aemeasurable_const (hf_loc T' hT').1
    simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at hsq
    rw [← hsq]; exact ENNReal.pow_lt_top (hf_loc T' hT').2
  have hswap_am : AEMeasurable (Function.uncurry fun ξ s ↦ ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2)
      (volume.prod μT') :=
    ((hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2)
      |>.comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := volume) (ν := μT')).quasiMeasurePreserving
  filter_upwards [(hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prod_swap.prodMk_left,
    ae_lt_top' hswap_am.lintegral_prod_right' hsq_lt.ne] with ξ hsm hsq
  change AEStronglyMeasurable (fun s ↦ sliceBochnerFourier μT f (s, ξ)) (volume.restrict (Ioo 0 T'))
    at hsm
  refine ⟨hsm, ?_⟩
  have hcs := setLIntegral_le_sqrt_mul_lintegral_sq' volume (Ioo 0 T') hsm.eNorm
  have hcs' : ∫⁻ s in Ioo 0 T', ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ∂volume ≤
      (volume (Ioo 0 T')) ^ (1 / 2 : ℝ) *
        (∫⁻ s in Ioo 0 T', ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using hcs
  exact hcs'.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_Ioo_lt_top.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq.ne))

private lemma duhamelCandidate_isSolutionSymbolIntegrable {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hsrc : IsSourceCompatibleSymbol T ψ f) :
    IsSolutionSymbolIntegrable T ψ (duhamelCandidate T ψ f) := by
  intro R hR T' hT'
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hF_eq : sliceBochnerFourier μT (duhamelCandidate T ψ f) =ᵐ[μT'.prod volume]
      duhamelFourier T ψ f :=
    ae_mono (Measure.prod_mono hμ_le le_rfl)
      (sliceBochnerFourier_duhamelCandidate_ae_eq hψ_meas hψ_ell hf_loc)
  have hD_meas := aestronglyMeasurable_duhamelFourier hψ_meas f
  have hG_am : AEMeasurable (Function.uncurry fun s (ξ : E) ↦
      ‖ψ (s, ξ)‖ₑ * ‖duhamelFourier T ψ f (s, ξ)‖ₑ)
      (μT'.prod (volume.restrict (Metric.ball (0 : E) R))) :=
    ((hψ_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)).eNorm).mul
      ((hD_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)).eNorm)
  have h_eq : ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier μT (duhamelCandidate T ψ f) (s, ξ)‖ₑ ∂volume ∂volume =
      ∫⁻ ξ in Metric.ball (0 : E) R, ∫⁻ s in Ioo 0 T',
        ‖ψ (s, ξ)‖ₑ * ‖duhamelFourier T ψ f (s, ξ)‖ₑ ∂volume ∂volume := by
    have h_ae_slice := Measure.ae_ae_of_ae_prod hF_eq
    have heq1 : ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier μT (duhamelCandidate T ψ f) (s, ξ)‖ₑ ∂volume ∂volume =
        ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖ψ (s, ξ)‖ₑ * ‖duhamelFourier T ψ f (s, ξ)‖ₑ ∂volume ∂volume :=
      lintegral_congr_ae (h_ae_slice.mono fun s hs ↦ lintegral_congr_ae
        (Filter.Eventually.mono (ae_mono Measure.restrict_le_self hs) fun ξ hξ ↦ by
          dsimp only; rw [hξ]))
    rw [heq1, lintegral_lintegral_swap hG_am]
  rw [h_eq]
  refine (lintegral_mono_ae (ae_mono Measure.restrict_le_self
    (enorm_duhamelFourier_le hψ_ell f hT' |>.mono fun ξ hξ ↦ lintegral_mono_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦
        mul_le_mul_of_nonneg_left (hξ ρ hρ) bot_le)))).trans_lt (hsrc R hR T' hT')

private lemma duhamelCandidate_isSpatialFourierWeakSolution {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hsrc : IsSourceCompatibleSymbol T ψ f) :
    IsSpatialFourierWeakSolution T ψ f (duhamelCandidate T ψ f) := by
  let μT := volume.restrict (IooENN T)
  let u := duhamelCandidate T ψ f
  have hu_two := l2BoundedLemma1_mem_two hψ_meas hψ_ell hf_loc
  have hu_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u :=
    memWeightedMixedLpLoc_time_weight_of_div_sq aemeasurable_const
      fun T' hT' ↦ ⟨(hu_two T' hT').1, by simpa only [one_div] using (hu_two T' hT').2⟩
  have hu_meas := hu_loc.aestronglyMeasurable_IooENN
  have hu_mem := hu_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hf_meas := hf_loc.aestronglyMeasurable_IooENN
  have hf_mem := hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hu_int_sym := duhamelCandidate_isSolutionSymbolIntegrable hf_loc hψ_meas hψ_ell hsrc
  refine ⟨hu_loc, fun φ hφ ↦ ?_⟩
  have hg_mem := ae_memLp_two_star_mul_bochnerFourier hψ_meas hψ_l2 hφ
  obtain ⟨R, M, hR_pos, hM_nn, _, hR_zero, hM_bd⟩ :=
    hasCompactFourierSupport_exists_ball_bound φ hφ
  have hcont_φ : Continuous (bochnerFourier (φ : E → ℂ)) := by
    rw [← SchwartzMap.coe_bochnerFourierCLM (E := E) (H := ℂ) φ]
    exact (SchwartzMap.bochnerFourierCLM E ℂ φ).continuous
  have hu_F_eq := sliceBochnerFourier_duhamelCandidate_ae_eq hψ_meas hψ_ell hf_loc
  have hD_meas := aestronglyMeasurable_duhamelFourier hψ_meas f
  have hF_f_meas := aestronglyMeasurable_sliceBochnerFourier μT f
  let G : ℝ × E → ℂ := fun p ↦
    (ψ p * duhamelFourier T ψ f p) * star (bochnerFourier (φ : E → ℂ) p.2)
  let Fφ : ℝ × E → ℂ := fun p ↦
    sliceBochnerFourier μT f p * star (bochnerFourier (φ : E → ℂ) p.2)
  have hG_int : ∀ T' : ℝ, T' ∈ IooENN T →
      Integrable G ((volume.restrict (Ioo 0 T')).prod volume) := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hGm : AEStronglyMeasurable G (μT'.prod volume) :=
      (((hψ_meas.mul hD_meas).mono_measure (Measure.prod_mono hμ_le le_rfl)).mul
        (hcont_φ.star.comp continuous_snd).aestronglyMeasurable)
    refine ⟨hGm, ?_⟩
    have hbd : ∫⁻ p : ℝ × E, ‖G p‖ₑ ∂(μT'.prod volume) ≤
        ENNReal.ofReal M * ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖ψ (s, ξ)‖ₑ * ‖duhamelFourier T ψ f (s, ξ)‖ₑ ∂volume ∂volume := by
      rw [lintegral_prod _ hGm.eNorm,
        ← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s ↦ ?_
      rw [← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Metric.ball (0 : E) R
      · simp only [G, indicator_of_mem hξ, eNorm_mul, enorm_star_complex]
        rw [mul_comm (ENNReal.ofReal M)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM_bd ξ)
      · simp only [G, indicator_of_notMem hξ, hR_zero ξ hξ, star_zero, mul_zero, eNorm_zero,
          le_refl]
    have hfin_int : ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖ψ (s, ξ)‖ₑ * ‖duhamelFourier T ψ f (s, ξ)‖ₑ ∂volume ∂volume < ⊤ := by
      have h_eq : ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
            ‖ψ (s, ξ)‖ₑ * ‖duhamelFourier T ψ f (s, ξ)‖ₑ ∂volume ∂volume =
          ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
            ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier μT u (s, ξ)‖ₑ ∂volume ∂volume :=
        lintegral_congr_ae ((Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμ_le le_rfl)
          hu_F_eq)).mono fun s hs ↦ lintegral_congr_ae
          (Filter.Eventually.mono (ae_mono Measure.restrict_le_self hs) fun ξ hξ ↦ by
            dsimp only; rw [hξ]))
      rw [h_eq]; exact hu_int_sym R hR_pos T' hT'
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_int)
  have hFφ_int : ∀ T' : ℝ, T' ∈ IooENN T →
      Integrable Fφ ((volume.restrict (Ioo 0 T')).prod volume) := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hFm : AEStronglyMeasurable Fφ (μT'.prod volume) :=
      (hF_f_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).mul
        (hcont_φ.star.comp continuous_snd).aestronglyMeasurable
    refine ⟨hFm, ?_⟩
    have hbd : ∫⁻ p : ℝ × E, ‖Fφ p‖ₑ ∂(μT'.prod volume) ≤
        ENNReal.ofReal M * ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ∂volume ∂volume := by
      rw [lintegral_prod _ hFm.eNorm,
        ← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s ↦ ?_
      rw [← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Metric.ball (0 : E) R
      · simp only [Fφ, indicator_of_mem hξ, eNorm_mul, enorm_star_complex]
        rw [mul_comm (ENNReal.ofReal M)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM_bd ξ)
      · simp only [Fφ, indicator_of_notMem hξ, hR_zero ξ hξ, star_zero, mul_zero, eNorm_zero,
          le_refl]
    have hfin_f : ∫⁻ s in Ioo 0 T', ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ∂volume ∂volume < ⊤ := by
      let ν := μT'.prod (volume.restrict (Metric.ball (0 : E) R))
      have hν_le : ν ≤ μT'.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
      have hFν_m : AEStronglyMeasurable (sliceBochnerFourier μT f) ν :=
        (hF_f_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).mono_measure hν_le
      rw [← lintegral_prod _ hFν_m.eNorm]
      have hcs : ∫⁻ p : ℝ × E, ‖sliceBochnerFourier μT f p‖ₑ ∂ν ≤
          (ν Set.univ) ^ (1 / 2 : ℝ) *
            (∫⁻ p : ℝ × E, ‖sliceBochnerFourier μT f p‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        simpa only [Measure.restrict_univ] using
          setLIntegral_le_sqrt_mul_lintegral_sq' ν Set.univ (by
            simpa only [Measure.restrict_univ] using hFν_m.eNorm)
      have hν_fin : ν Set.univ < ⊤ := by
        rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
      have hsq_fin : ∫⁻ p : ℝ × E, ‖sliceBochnerFourier μT f p‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
        have hsq_le : ∫⁻ p : ℝ × E, ‖sliceBochnerFourier μT f p‖ₑ ^ (2 : ℝ) ∂ν ≤
            ∫⁻ s in Ioo 0 T', ∫⁻ ξ : E, ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume ∂volume := by
          rw [lintegral_prod _ (hFν_m.eNorm.pow_const 2)]
          refine lintegral_mono fun s ↦ (setLIntegral_le_lintegral _ _).trans_eq ?_
          exact lintegral_congr fun ξ ↦ by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast]
        have hpl : ∀ᵐ s ∂μT', ∫⁻ ξ : E, ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume =
            ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume := by
          filter_upwards [ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hf_meas hf_mem),
            (hF_f_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
            (hf_loc T' hT').1.prodMk_left] with s hpl hFs hfs
          rw [lintegral_enorm_sq_eq_eLpNorm_sq' hFs, lintegral_enorm_sq_eq_eLpNorm_sq' hfs, hpl]
        have hsq := weightedMixedELpNorm_two_two_time_weight_sq (μ := μT')
          (w := fun _ ↦ (1 : ℝ)) aemeasurable_const (hf_loc T' hT').1
        simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at hsq
        rw [lintegral_congr_ae hpl, ← hsq] at hsq_le
        exact hsq_le.trans_lt (ENNReal.pow_lt_top (hf_loc T' hT').2)
      exact hcs.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hν_fin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq_fin.ne))
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_f)
  have hint_u_fn : ∀ T' : ℝ, T' ∈ IooENN T → IntegrableOn
      (fun s : ℝ ↦ l2Pairing (fun x : E ↦ u (s, x))
        (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)))
      (Ioo 0 T') volume := fun T' hT' ↦ by
    have hμ_le : volume.restrict (Ioo 0 T') ≤ μT :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    refine (hG_int T' hT').integral_prod_left.congr ?_
    filter_upwards [ae_mono hμ_le (l2Pairing_bochnerFourierInvL1L2_star_eq hu_meas hu_mem hg_mem),
      Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμ_le le_rfl) hu_F_eq)] with s hs1 hs2
    dsimp only [G]
    have heq : ∫ ξ : E, (ψ (s, ξ) * duhamelFourier T ψ f (s, ξ)) *
        star (bochnerFourier (φ : E → ℂ) ξ) =
        ∫ ξ : E, (ψ (s, ξ) * sliceBochnerFourier μT u (s, ξ)) *
          star (bochnerFourier (φ : E → ℂ) ξ) :=
      integral_congr_ae (hs2.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    exact heq.trans hs1.symm
  have hint_f_fn : ∀ T' : ℝ, T' ∈ IooENN T →
      IntegrableOn (fun s : ℝ ↦ l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ))
        (Ioo 0 T') volume := fun T' hT' ↦ by
    have hμ_le : volume.restrict (Ioo 0 T') ≤ μT :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    refine (hFφ_int T' hT').integral_prod_left.congr ?_
    filter_upwards [ae_mono hμ_le (l2Pairing_eq_fourier_integral φ hf_meas hf_mem)] with s hs
    exact hs.symm
  have hid_on_Ioo : ∀ T' : ℝ, T' ∈ IooENN T → ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      l2Pairing (fun x : E ↦ u (t, x)) (φ : E → ℂ) =
        (∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ u (s, x))
          (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ))) +
        ∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ) := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have h_voc : ∀ᵐ ξ : E ∂volume, ∀ t ∈ Icc 0 T',
        duhamelFourier T ψ f (t, ξ) =
          (∫ s in Ioo 0 t, ψ (s, ξ) * duhamelFourier T ψ f (s, ξ)) +
          ∫ s in Ioo 0 t, sliceBochnerFourier μT f (s, ξ) := by
      filter_upwards [hψ_l2.ae_integrableOn_Ioo_zero hψ_meas hT',
        ae_integrableOn_sliceBochnerFourier_Ioo_zero hf_loc hT'] with ξ hψ_ξ hf_ξ
      exact (setIntegral_Ioo_cexp_setIntegral_mul_eq hT'.1 hψ_ξ hf_ξ).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono hμ_le (l2Pairing_eq_fourier_integral φ hu_meas hu_mem),
      Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμ_le le_rfl) hu_F_eq)] with
      t ht hu_pair hu_F_t
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
      Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
    have hGt : Integrable G ((volume.restrict (Ioo 0 t)).prod volume) :=
      (hG_int T' hT').mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl) le_rfl)
    have hFt : Integrable Fφ ((volume.restrict (Ioo 0 t)).prod volume) :=
      (hFφ_int T' hT').mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl) le_rfl)
    have h_ae_ξ :
        (fun ξ : E ↦ sliceBochnerFourier μT u (t, ξ) * star (bochnerFourier (φ : E → ℂ) ξ))
        =ᵐ[volume] fun ξ : E ↦ (∫ s in Ioo 0 t, G (s, ξ)) + ∫ s in Ioo 0 t, Fφ (s, ξ) := by
      filter_upwards [hu_F_t, h_voc] with ξ hξ_F hξ_voc
      rw [hξ_F, hξ_voc t (Ioo_subset_Icc_self ht), add_mul]
      dsimp only [G, Fφ]
      rw [← integral_mul_const, ← integral_mul_const]
    have hsw_G := integral_integral_swap (f := fun s ξ ↦ G (s, ξ)) hGt
    have hsw_F := integral_integral_swap (f := fun s ξ ↦ Fφ (s, ξ)) hFt
    rw [hu_pair, integral_congr_ae h_ae_ξ,
      integral_add hGt.integral_prod_right hFt.integral_prod_right, ← hsw_G, ← hsw_F]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_mono hμt_le
          (l2Pairing_bochnerFourierInvL1L2_star_eq hu_meas hu_mem hg_mem),
        Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμt_le le_rfl) hu_F_eq)] with
        s hs1 hs2
      dsimp only [G]
      have heq : ∫ ξ : E, (ψ (s, ξ) * duhamelFourier T ψ f (s, ξ)) *
          star (bochnerFourier (φ : E → ℂ) ξ) =
          ∫ ξ : E, (ψ (s, ξ) * sliceBochnerFourier μT u (s, ξ)) *
            star (bochnerFourier (φ : E → ℂ) ξ) :=
        integral_congr_ae (hs2.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      exact heq.trans hs1.symm
    · refine integral_congr_ae ?_
      filter_upwards [ae_mono hμt_le (l2Pairing_eq_fourier_integral φ hf_meas hf_mem)] with s hs
      exact hs.symm
  refine ⟨hg_mem.mono fun _ h ↦ h.memL1AddL2, hint_u_fn, hint_f_fn, ?_⟩
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero]
  obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum' hT
  exact ae_mono hle_sum (Measure.ae_sum_iff.mpr fun k ↦ hid_on_Ioo (Tseq k) (hTseq_mem k))

private lemma weakWell_unique_on_Ioo {T : ℝ≥0∞} {ψ f u v : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hu_weak : IsSpatialFourierWeakSolution T ψ f u)
    (hu_int : IsSolutionSymbolIntegrable T ψ u)
    (hv_weak : IsSpatialFourierWeakSolution T ψ f v)
    (hv_int : IsSolutionSymbolIntegrable T ψ v)
    {T' : ℝ} (hT' : T' ∈ IooENN T) :
    v =ᵐ[(volume.restrict (Ioo 0 T')).prod volume] u := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  let w := v - u
  have hw_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) w :=
    hv_weak.1.sub one_le_two one_le_two ENNReal.ofNat_ne_top aemeasurable_const hu_weak.1
  have hw_meas_T := hw_loc.aestronglyMeasurable_IooENN
  have hw_mem_T := hw_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hu_meas_T := hu_weak.1.aestronglyMeasurable_IooENN
  have hu_mem_T := hu_weak.1.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hv_meas_T := hv_weak.1.aestronglyMeasurable_IooENN
  have hv_mem_T := hv_weak.1.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hFw_meas_T' : AEStronglyMeasurable (sliceBochnerFourier μT w) (μT'.prod volume) :=
    (aestronglyMeasurable_sliceBochnerFourier μT w).mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hF_sub := sliceBochnerFourier_sub hv_meas_T hv_mem_T hu_meas_T hu_mem_T
  have h_ball : ∀ m : ℕ, ∀ᵐ p ∂(μT'.prod (volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))),
      sliceBochnerFourier μT w p = 0 := fun m ↦ by
    let R : ℝ := (m : ℝ) + 1
    have hR : 0 < R := by positivity
    let B := Metric.ball (0 : E) R
    let μB : Measure E := volume.restrict B
    obtain ⟨φ, hφ_supp, hφ_sep⟩ :=
      SchwartzMap.exists_countable_separating_hasCompactFourierSupport_ball (E := E) hR
    have hφ_cs : ∀ k : ℕ, (φ k).HasCompactFourierSupport := fun k ↦
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) R) isClosed_closure
        ((hφ_supp k).trans Metric.ball_subset_closedBall)
    have hH_int : Integrable (fun p : ℝ × E ↦ ψ p * sliceBochnerFourier μT w p) (μT'.prod μB) := by
      have hm_prod : AEStronglyMeasurable (fun p : ℝ × E ↦ ψ p * sliceBochnerFourier μT w p)
          (μT'.prod μB) :=
        (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT w)).mono_measure
          (Measure.prod_mono hμ_le Measure.restrict_le_self)
      refine ⟨hm_prod, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_prod.eNorm]
      have hψ_m_B : AEStronglyMeasurable ψ (μT'.prod μB) :=
        hψ_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)
      have hv_m_B : AEStronglyMeasurable (sliceBochnerFourier μT v) (μT'.prod μB) :=
        (aestronglyMeasurable_sliceBochnerFourier μT v).mono_measure
          (Measure.prod_mono hμ_le Measure.restrict_le_self)
      have hm_v : AEMeasurable (fun p : ℝ × E ↦ ‖ψ p‖ₑ * ‖sliceBochnerFourier μT v p‖ₑ)
          (μT'.prod μB) :=
        hψ_m_B.eNorm.mul hv_m_B.eNorm
      have hbd : ∫⁻ s in Ioo 0 T', ∫⁻ ξ in B, ‖ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ)‖ₑ
            ∂volume ∂volume ≤
          (∫⁻ s in Ioo 0 T', ∫⁻ ξ in B, ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier μT v (s, ξ)‖ₑ
            ∂volume ∂volume) +
          (∫⁻ s in Ioo 0 T', ∫⁻ ξ in B, ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier μT u (s, ξ)‖ₑ
            ∂volume ∂volume) := by
        rw [← lintegral_add_left' hm_v.lintegral_prod_right']
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμ_le le_rfl) hF_sub),
          hψ_m_B.prodMk_left, hv_m_B.prodMk_left] with s hs hsψ hsv
        have hm_s : AEMeasurable
            (fun ξ : E ↦ ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier μT v (s, ξ)‖ₑ) μB :=
          hsψ.eNorm.mul hsv.eNorm
        rw [← lintegral_add_left' hm_s]
        refine lintegral_mono_ae (Filter.Eventually.mono (ae_mono Measure.restrict_le_self hs)
          fun ξ hξ ↦ ?_)
        dsimp only [Pi.sub_apply] at hξ ⊢
        rw [eNorm_mul, hξ, ← mul_add]
        exact mul_le_mul_of_nonneg_left eNorm_sub_le bot_le
      exact hbd.trans_lt (ENNReal.add_lt_top.mpr ⟨hv_int R hR T' hT', hu_int R hR T' hT'⟩)
    have hcont_φ : ∀ k : ℕ, Continuous (bochnerFourier (φ k : E → ℂ)) := fun k ↦ by
      rw [← SchwartzMap.coe_bochnerFourierCLM (E := E) (H := ℂ) (φ k)]
      exact (SchwartzMap.bochnerFourierCLM E ℂ (φ k)).continuous
    have hφ_zero : ∀ (k : ℕ) {ξ : E}, ξ ∉ B → bochnerFourier (φ k : E → ℂ) ξ = 0 := fun k ξ hξ ↦ by
      by_contra hne; exact hξ (hφ_supp k (subset_tsupport _ hne))
    have hφ_bd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : E, ‖bochnerFourier (φ k : E → ℂ) ξ‖ ≤ M :=
      fun k ↦ by
        obtain ⟨M, hM⟩ := (hφ_cs k).isCompact.exists_bound_of_continuousOn
          (hcont_φ k).continuousOn
        refine ⟨max M 0, le_max_right M 0, fun ξ ↦ ?_⟩
        by_cases hmem : ξ ∈ tsupport (bochnerFourier (φ k : E → ℂ))
        · exact (hM ξ hmem).trans (le_max_left M 0)
        · have h0 : bochnerFourier (φ k : E → ℂ) ξ = 0 := by
            by_contra hne; exact hmem (subset_tsupport _ hne)
          rw [h0, norm_zero]; exact le_max_right M 0
    have hFw_mem_T' := ae_mono hμ_le (ae_memLp_two_sliceBochnerFourier hw_meas_T hw_mem_T)
    have h_ae_k : ∀ k : ℕ, ∀ᵐ t ∂μT',
        ∫ ξ in B, (sliceBochnerFourier μT w (t, ξ) -
            ∫ s in Ioo 0 t, ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ)) *
          star (bochnerFourier (φ k : E → ℂ) ξ) = 0 := fun k ↦ by
      obtain ⟨_, hv_u, _, hv_id⟩ := hv_weak.2 (φ k) (hφ_cs k)
      obtain ⟨_, hu_u, _, hu_id⟩ := hu_weak.2 (φ k) (hφ_cs k)
      obtain ⟨M, _, hM_bd⟩ := hφ_bd k
      have hg_mem := ae_memLp_two_star_mul_bochnerFourier hψ_meas hψ_l2 (hφ_cs k)
      have h_op_ae : ∀ᵐ s ∂μT,
          l2Pairing (fun x : E ↦ v (s, x))
              (bochnerFourierInvL1L2 (fun ξ : E ↦
                star (ψ (s, ξ)) * bochnerFourier (φ k : E → ℂ) ξ)) -
            l2Pairing (fun x : E ↦ u (s, x))
              (bochnerFourierInvL1L2 (fun ξ : E ↦
                star (ψ (s, ξ)) * bochnerFourier (φ k : E → ℂ) ξ)) =
            ∫ ξ in B, (ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ)) *
              star (bochnerFourier (φ k : E → ℂ) ξ) := by
        filter_upwards [hv_mem_T, hu_mem_T, hg_mem,
          l2Pairing_bochnerFourierInvL1L2_star_eq hw_meas_T hw_mem_T hg_mem] with
          s hsv hsu hsg hs_eq
        have hw_s : (fun x : E ↦ w (s, x)) = (fun x ↦ v (s, x)) - (fun x ↦ u (s, x)) := rfl
        rw [← l2Pairing_sub_left hsv hsu (memLp_bochnerFourierInvL1L2 hsg), ← hw_s, hs_eq,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro ξ hξ; rw [hφ_zero k hξ, star_zero, mul_zero]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hw_mem_T,
        ae_mono hμ_le hv_mem_T, ae_mono hμ_le hu_mem_T, hFw_mem_T',
        ae_mono hμ_le hv_id, ae_mono hμ_le hu_id,
        ae_mono hμ_le (l2Pairing_eq_fourier_integral (φ k) hw_meas_T hw_mem_T)] with
        t ht hwt hvt hut hFwt hvid huid hwpair
      have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
      have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
        Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
      have hHt_int : Integrable (fun p : ℝ × E ↦ ψ p * sliceBochnerFourier μT w p)
          ((volume.restrict (Ioo 0 t)).prod μB) :=
        hH_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl) le_rfl)
      have h_mul_int : Integrable (fun p : ℝ × E ↦
          (ψ p * sliceBochnerFourier μT w p) * star (bochnerFourier (φ k : E → ℂ) p.2))
          ((volume.restrict (Ioo 0 t)).prod μB) := by
        refine (hHt_int.norm.const_mul M).mono'
          (hHt_int.aestronglyMeasurable.mul
            ((hcont_φ k).star.comp continuous_snd).aestronglyMeasurable)
          (.of_forall fun p ↦ ?_)
        rw [norm_mul, norm_star, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bd p.2) (norm_nonneg _)
      have h_lhs : l2Pairing (fun x : E ↦ w (t, x)) (φ k : E → ℂ) =
          ∫ ξ in B, sliceBochnerFourier μT w (t, ξ) * star (bochnerFourier (φ k : E → ℂ) ξ) := by
        rw [hwpair, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro ξ hξ; rw [hφ_zero k hξ, star_zero, mul_zero]
      have h_rhs : l2Pairing (fun x : E ↦ w (t, x)) (φ k : E → ℂ) =
          ∫ ξ in B, (∫ s in Ioo 0 t, ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ)) *
            star (bochnerFourier (φ k : E → ℂ) ξ) := by
        have hw_t : (fun x : E ↦ w (t, x)) = (fun x ↦ v (t, x)) - (fun x ↦ u (t, x)) := rfl
        rw [hw_t, l2Pairing_sub_left hvt hut ((φ k).memLp 2 volume), hvid, huid,
          add_sub_add_right_eq_sub,
          ← integral_sub ((hv_u T' hT').mono_set hsub_t) ((hu_u T' hT').mono_set hsub_t),
          integral_congr_ae (ae_mono hμt_le h_op_ae), integral_integral_swap h_mul_int]
        refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
        rw [integral_mul_const]
      have h1_int : IntegrableOn (fun ξ ↦ sliceBochnerFourier μT w (t, ξ) *
          star (bochnerFourier (φ k : E → ℂ) ξ)) B volume := by
        have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
        have hFw_B : Integrable (fun ξ ↦ sliceBochnerFourier μT w (t, ξ)) μB :=
          (hFwt.restrict B).integrable one_le_two
        refine (hFw_B.norm.const_mul M).mono'
          (hFw_B.aestronglyMeasurable.mul (hcont_φ k).star.aestronglyMeasurable)
          (.of_forall fun ξ ↦ ?_)
        rw [norm_mul, norm_star, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bd ξ) (norm_nonneg _)
      have h2_int : IntegrableOn (fun ξ ↦
          (∫ s in Ioo 0 t, ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ)) *
            star (bochnerFourier (φ k : E → ℂ) ξ)) B volume :=
        IntegrableOn.congr_fun (show IntegrableOn _ B volume from h_mul_int.integral_prod_right)
          (fun ξ _ ↦ by dsimp only; exact integral_mul_const _ _) measurableSet_ball
      have h_sub := integral_sub h1_int h2_int
      rw [h_lhs.symm.trans h_rhs, sub_self] at h_sub
      exact (setIntegral_congr_fun measurableSet_ball fun ξ _ ↦
        sub_mul _ _ (star (bochnerFourier (φ k : E → ℂ) ξ))).trans h_sub
    have h_ae_t_B : ∀ᵐ t ∂μT', ∀ᵐ ξ ∂μB,
        sliceBochnerFourier μT w (t, ξ) -
          ∫ s in Ioo 0 t, ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ) = 0 := by
      have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hFw_mem_T',
        ae_all_iff.mpr h_ae_k] with t ht hFwt ht_k
      have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
      have hHt_int : Integrable (fun p : ℝ × E ↦ ψ p * sliceBochnerFourier μT w p)
          ((volume.restrict (Ioo 0 t)).prod μB) :=
        hH_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl) le_rfl)
      have h1 : IntegrableOn (fun ξ ↦ sliceBochnerFourier μT w (t, ξ)) B volume :=
        (hFwt.restrict B).integrable one_le_two
      have h2 : IntegrableOn (fun ξ ↦ ∫ s in Ioo 0 t, ψ (s, ξ) * sliceBochnerFourier μT w (s, ξ))
          B volume := hHt_int.integral_prod_right
      exact hφ_sep _ (h1.sub h2) ht_k
    let H₀ := hH_int.aestronglyMeasurable.mk (fun p : ℝ × E ↦ ψ p * sliceBochnerFourier μT w p)
    let K : (ℝ × E) × ℝ → ℂ :=
      {q | 0 < q.2 ∧ q.2 < q.1.1}.indicator fun q ↦ H₀ (q.2, q.1.2)
    have hK_sm : StronglyMeasurable K :=
      (hH_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)))
    have h_int_meas : AEStronglyMeasurable
        (fun p : ℝ × E ↦ ∫ s in Ioo 0 p.1, ψ (s, p.2) * sliceBochnerFourier μT w (s, p.2))
        (μT'.prod μB) := by
      refine (hK_sm.integral_prod_right' : StronglyMeasurable fun p ↦ ∫ s, K (p, s) ∂volume)
        |>.aestronglyMeasurable.congr ?_
      have h_ae_mk_swap := ae_swap_prod_of_ae_prod' hH_int.aestronglyMeasurable.ae_eq_mk
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μT') (ν := μB)).ae
          (ae_restrict_mem measurableSet_Ioo),
        (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := μB)).ae h_ae_mk_swap] with
        p hp hξ
      have hK_eq : (fun s : ℝ ↦ K (p, s)) = (Ioo 0 p.1).indicator fun s ↦ H₀ (s, p.2) := by
        ext s; simp only [K, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioo]
      rw [hK_eq, integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (Filter.Eventually.mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hp.2.le) le_rfl) hξ)
        fun _ h ↦ h.symm)
    have h_prod_eq : ∀ᵐ p ∂(μT'.prod μB),
        sliceBochnerFourier μT w p =
          ∫ s in Ioo 0 p.1, ψ (s, p.2) * sliceBochnerFourier μT w (s, p.2) := by
      have hm_diff := (hFw_meas_T'.mono_measure (Measure.prod_mono le_rfl
        Measure.restrict_le_self)).sub h_int_meas
      have h0 : (fun p : ℝ × E ↦ sliceBochnerFourier μT w p -
          ∫ s in Ioo 0 p.1, ψ (s, p.2) * sliceBochnerFourier μT w (s, p.2)) =ᵐ[μT'.prod μB] 0 :=
        ae_prod_eq_zero_of_ae_ae_snd hm_diff h_ae_t_B
      exact h0.mono fun p hp ↦ sub_eq_zero.mp hp
    have h_swap : ∀ᵐ ξ ∂μB, ∀ᵐ t ∂μT', sliceBochnerFourier μT w (t, ξ) = 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self (hψ_l2.ae_integrableOn_Ioo_zero hψ_meas hT'),
        hH_int.swap.prod_right_ae, ae_swap_prod_of_ae_prod' h_prod_eq] with
        ξ hψ_int hH_ξ h_eq
      exact ae_eq_zero_of_ae_eq_setIntegral_Ioo_mul hT'.1 hψ_int hH_ξ h_eq
    exact ae_prod_eq_zero_of_ae_ae_fst
      (hFw_meas_T'.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)) h_swap
  have hcov : (⋃ m : ℕ, Metric.ball (0 : E) ((m : ℝ) + 1)) = Set.univ := by
    ext ξ; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
    exact ⟨m, hm.trans (by linarith)⟩
  have hle_sum : μT'.prod (volume : Measure E) ≤
      Measure.sum fun m : ℕ ↦ μT'.prod (volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1))) := by
    have hsum : (volume : Measure E) ≤
        Measure.sum fun m : ℕ ↦ volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)) := by
      calc (volume : Measure E)
          = Measure.restrict (volume : Measure E) Set.univ := Measure.restrict_univ.symm
        _ = Measure.restrict (volume : Measure E)
              (⋃ m : ℕ, Metric.ball (0 : E) ((m : ℝ) + 1)) := by rw [hcov]
        _ ≤ Measure.sum fun m : ℕ ↦ volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)) :=
            Measure.restrict_iUnion_le
    simpa only [Measure.prod_sum_right] using Measure.prod_mono (le_refl μT') hsum
  have h_F_zero : sliceBochnerFourier μT w =ᵐ[μT'.prod volume] 0 :=
    ae_mono hle_sum (Measure.ae_sum_iff.mpr h_ball)
  have h_w_zero : w =ᵐ[μT'.prod volume] 0 := by
    refine ae_prod_eq_of_ae_slice_eq (hw_meas_T.mono_measure (Measure.prod_mono hμ_le le_rfl))
      aestronglyMeasurable_zero ?_
    filter_upwards [ae_mono hμ_le hw_mem_T,
      ae_mono hμ_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hw_meas_T hw_mem_T),
      Measure.ae_ae_of_ae_prod h_F_zero] with t hwt hFt h0
    rw [sliceToLp_of_memLp hwt] at hFt
    have hpl0 : Lp.bochnerPlancherelEquiv E ℂ (hwt.toLp (fun x ↦ w (t, x))) = 0 := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [hFt, h0, Lp.coeFn_zero ℂ 2 volume] with ξ hξ1 hξ2 hξ3
      exact hξ1.symm.trans (hξ2.trans hξ3.symm)
    have hlp0 : hwt.toLp (fun x ↦ w (t, x)) = 0 :=
      (Lp.bochnerPlancherelEquiv E ℂ).injective (hpl0.trans (map_zero _).symm)
    exact hwt.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero ℂ 2 volume)
  exact h_w_zero.mono fun p hp ↦ sub_eq_zero.mp hp

/-- **Unweighted spatial Fourier weak well-posedness**: for `f ∈ L_{2,loc}((0, T) × E)`, under
`IsEllipticSymbol T ψ`, `IsLocallyIntegrableL2Symbol T ψ`, and `IsSourceCompatibleSymbol T ψ f`,
`u := duhamelCandidate T ψ f` is a spatial Fourier weak solution satisfying
`IsSolutionSymbolIntegrable T ψ u` and the `L_{∞,2,loc}(t⁻¹)` and `L_{2,loc}(t⁻²)` a priori
bounds, and is unique among spatial Fourier weak solutions satisfying
`IsSolutionSymbolIntegrable`. -/
theorem weakWell {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hsrc : IsSourceCompatibleSymbol T ψ f) :
    IsSpatialFourierWeakSolution T ψ f (duhamelCandidate T ψ f) ∧
    IsSolutionSymbolIntegrable T ψ (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ p.1⁻¹) (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ (p.1 ^ 2)⁻¹) (duhamelCandidate T ψ f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ p.1⁻¹)
          (duhamelCandidate T ψ f) ^ 2 ≤
        ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ (p.1 ^ 2)⁻¹)
          (duhamelCandidate T ψ f) ^ 2 ≤
        4 * ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume) ∧
    (∀ v : ℝ × E → ℂ,
      IsSpatialFourierWeakSolution T ψ f v → IsSolutionSymbolIntegrable T ψ v →
        v =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelCandidate T ψ f) := by
  have hu_weak := duhamelCandidate_isSpatialFourierWeakSolution hf_loc hψ_meas hψ_ell hψ_l2 hsrc
  have hu_int := duhamelCandidate_isSolutionSymbolIntegrable hf_loc hψ_meas hψ_ell hsrc
  have hbd := l2BoundedLemma1 hψ_meas hψ_ell hf_loc
  refine ⟨hu_weak, hu_int, hbd.2.2.1, hbd.2.2.2.2, hbd.2.1, hbd.2.2.2.1, fun v hv_w hv_i ↦ ?_⟩
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero, Filter.EventuallyEq]
  obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum' hT
  have hle_prod : (volume.restrict (IooENN T)).prod (volume : Measure E) ≤
      Measure.sum fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume := by
    rw [← Measure.prod_sum_left]; exact Measure.prod_mono hle_sum le_rfl
  exact ae_mono hle_prod (Measure.ae_sum_iff.mpr fun k ↦
    weakWell_unique_on_Ioo hψ_meas hψ_l2 hu_weak hu_int hv_w hv_i (hTseq_mem k))

/-- **Weighted spatial Fourier weak well-posedness**: for `f ∈ L_{2,loc}((0, T) × E, w)`, under
`IsQuasiDecreasingWeight`, `IsEllipticSymbol`, `IsLocallyIntegrableL2Symbol`, and
`IsSourceCompatibleSymbol`, `u := duhamelCandidate T ψ f` is a spatial Fourier weak solution
satisfying `IsSolutionSymbolIntegrable T ψ u` and the weighted `L_{∞,2,loc}(w/t)` and
`L_{2,loc}(w/t²)` estimates with constant `Nw`, and is unique among spatial Fourier weak
solutions satisfying `IsSolutionSymbolIntegrable`. -/
theorem weakWellWeight {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hsrc : IsSourceCompatibleSymbol T ψ f) :
    IsSpatialFourierWeakSolution T ψ f (duhamelCandidate T ψ f) ∧
    IsSolutionSymbolIntegrable T ψ (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1) (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) (duhamelCandidate T ψ f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1)
          (duhamelCandidate T ψ f) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
          (duhamelCandidate T ψ f) ^ 2 ≤
        4 * ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ v : ℝ × E → ℂ,
      IsSpatialFourierWeakSolution T ψ f v → IsSolutionSymbolIntegrable T ψ v →
        v =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelCandidate T ψ f) := by
  have hw_u := weakWell (memWeightedMixedLpLoc_one_of_weight hw hf_w) hψ_meas hψ_ell hψ_l2 hsrc
  have hcor := l2BoundedCorollary1 hw hf_w hψ_meas hψ_ell
  exact ⟨hw_u.1, hw_u.2.1, hcor.2.2.1, hcor.2.2.2.2, hcor.2.1, hcor.2.2.2.1, hw_u.2.2.2.2.2.2⟩

end WeakWellPosedness

end Papers.arxiv_2608_19717
