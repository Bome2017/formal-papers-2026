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

public import Papers.arxiv_2608_19717.WeakWellPosedness

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Strong Solution Regularity and Uniqueness for `arXiv:2608.19717v1`

Formalizes the strong-solution lemmas and smooth-data theorem in Sections 6 and 8 of
`arXiv:2608.19717v1` (`main.tex` lines 1591–1854 and 2088–2103):
1. `strongUniqueLem` (`Lemma \ref{strong unique lem}`) & `inclusionSolutionsLem`
   (`Lemma \ref{inculsuion solutions lemma}`): any strong solution in `H^ψ_{1,2,loc}` is a
   spatial Fourier weak solution and is unique in `H^ψ_{1,2,loc}` (strengthening the source
   intersection with `L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²)`, which is already implied by
   `IsStrongSolution` and unused in the proof).
2. `strongSolutionLem` (`Lemma \ref{strong solution lem}`): upgrading a spatial Fourier weak
   solution in `H^ψ_{1,2,loc} ∩ ℱ⁻¹ H^ψ_{1,loc}` with data `f ∈ L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc}` to
   a unique strong solution via symmetric non-negative Fourier mollifiers and Bochner–Plancherel
   interchange (Hille's theorem).
3. `strongSolutionThm` (`Theorem \ref{strong solution thm}`): strong well-posedness and weighted
   estimates for regular data satisfying `\eqref{20260401 01}`.

## Main declarations

* `Papers.«arxiv-2608.19717».strongUniqueLem`: strong-to-weak embedding and uniqueness in
  `H^ψ_{1,2,loc}` (`Lemma \ref{strong unique lem}`).
* `Papers.«arxiv-2608.19717».inclusionSolutionsLem`: strong solutions in `H^ψ_{1,2,loc}` are
  spatial Fourier weak solutions (`Lemma \ref{inculsuion solutions lemma}`).
* `Papers.«arxiv-2608.19717».strongSolutionLem`: upgrading weak solutions to strong solutions
  (`Lemma \ref{strong solution lem}`).
* `Papers.«arxiv-2608.19717».strongSolutionThm`: strong well-posedness under `\eqref{20260401 01}`
  (`Theorem \ref{strong solution thm}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{strong unique lem}`: `strongUniqueLem`.
  * `\label{inculsuion solutions lemma}`: `inclusionSolutionsLem`.
  * `\label{strong solution lem}`: `strongSolutionLem`.
  * `\label{strong solution thm}`: `strongSolutionThm`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace SchwartzMap

namespace Papers.arxiv_2608_19717

section StrongRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_enorm_sq_eq_eLpNorm_sq'' {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ 2 ∂volume = eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

private lemma ae_swap_prod_of_ae_prod'' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {P : α × β → Prop}
    (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma measure_IooENN_le_sum'' {T : ℝ≥0∞} (hT : 0 < T) :
    ∃ Tseq : ℕ → ℝ, (∀ k, Tseq k ∈ IooENN T) ∧
      volume.restrict (IooENN T) ≤ Measure.sum fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k)) := by
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  exact ⟨Tseq, fun k ↦ ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩, by
    rw [hTseq_union]; exact Measure.restrict_iUnion_le⟩

private lemma setLIntegral_le_sqrt_mul_lintegral_sq'' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) :
    ∫⁻ x in S, g x ∂μ ≤ (μ S) ^ (1 / 2 : ℝ) * (∫⁻ x in S, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (f := fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict S) hhc
    measurable_const.aemeasurable hg
  simpa only [Pi.mul_apply, one_mul, one_div, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] using hh

private lemma integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' {T' : ℝ} {g : ℝ × E → ℂ}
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

private lemma integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    IntegrableOn (fun s : ℝ ↦ (eLpNorm (fun x : E ↦ f (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
  let μT' := volume.restrict (Ioo 0 T')
  have hf_meas := (hf_loc T' hT').1
  refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hf_meas ?_
  rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap,
    eLpNorm_one_eq_lintegral_eNorm hf_meas.eLpNorm_prod_right]
  have hsq : ∫⁻ s in Ioo 0 T', eLpNorm (fun x ↦ f (s, x)) 2 volume ^ 2 ∂volume < ⊤ := by
    have heq := weightedMixedELpNorm_two_two_time_weight_sq (μ := μT')
      (w := fun _ ↦ (1 : ℝ)) aemeasurable_const hf_meas
    simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at heq
    have hlt := ENNReal.pow_lt_top (hf_loc T' hT').2 (n := 2)
    rw [heq] at hlt
    refine hlt.trans_eq' (lintegral_congr_ae (hf_meas.prodMk_left.mono fun s hs ↦ ?_))
    dsimp only; rw [lintegral_enorm_sq_eq_eLpNorm_sq'' hs]
  have hcs := setLIntegral_le_sqrt_mul_lintegral_sq'' volume (Ioo 0 T')
    (hf_meas.eLpNorm_prod_right (p := 2)).aemeasurable
  have hcs' : ∫⁻ s in Ioo 0 T', eLpNorm (fun x ↦ f (s, x)) 2 volume ∂volume ≤
      (volume (Ioo 0 T')) ^ (1 / 2 : ℝ) *
        (∫⁻ s in Ioo 0 T', eLpNorm (fun x ↦ f (s, x)) 2 volume ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using hcs
  refine (lintegral_mono fun _ ↦ le_of_eq (eNorm_eq_self _)).trans_lt (hcs'.trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_Ioo_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq.ne)))

private lemma hasCompactFourierSupport_exists_ball_bound' (φ : 𝓢(E, ℂ))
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
  · by_contra hne; exact hξ (hsub (subset_tsupport _ hne))
  · by_cases hmem : ξ ∈ tsupport (bochnerFourier (φ : E → ℂ))
    · exact (hM ξ hmem).trans (le_max_left M 0)
    · have h0 : bochnerFourier (φ : E → ℂ) ξ = 0 := by
        by_contra hne; exact hmem (subset_tsupport _ hne)
      rw [h0, norm_zero]; exact le_max_right M 0

private lemma ae_memLp_two_star_mul_bochnerFourier' {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ) {φ : 𝓢(E, ℂ)}
    (hφ : φ.HasCompactFourierSupport) :
    ∀ᵐ s ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) 2 volume := by
  obtain ⟨R, M, hR_pos, _, _, hR_zero, hM_bd⟩ :=
    hasCompactFourierSupport_exists_ball_bound' φ hφ
  have hcont : Continuous (bochnerFourier (φ : E → ℂ)) := by
    rw [← SchwartzMap.coe_bochnerFourierCLM (E := E) (H := ℂ) φ]
    exact (SchwartzMap.bochnerFourierCLM E ℂ φ).continuous
  filter_upwards [hψ_meas.prodMk_left, hψ_l2.2] with s hs_m hs_l2
  have hsm : AEStronglyMeasurable
      (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) volume :=
    hs_m.star.mul hcont.aestronglyMeasurable
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos zero_lt_two,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
    ← lintegral_enorm_sq_eq_eLpNorm_sq'' hsm]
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
    have hst : ‖star (ψ (s, ξ))‖ₑ = ‖ψ (s, ξ)‖ₑ := by
      rw [← ofReal_norm, norm_star, ofReal_norm]
    rw [eNorm_mul, hst, mul_pow, mul_comm (‖ψ (s, ξ)‖ₑ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    exact pow_le_pow_left₀ bot_le (ofReal_norm (bochnerFourier (φ : E → ℂ) ξ) ▸
      ENNReal.ofReal_le_ofReal (hM_bd ξ)) 2
  rw [heq]
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (hs_l2 R hR_pos))

private lemma l2Pairing_eq_fourier_integral' {T : ℝ≥0∞} {u : ℝ × E → ℂ} (φ : 𝓢(E, ℂ))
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

private lemma l2Pairing_bochnerFourierInvL1L2_star_eq' {T : ℝ≥0∞} {ψ u : ℝ × E → ℂ} {φ : 𝓢(E, ℂ)}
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
  dsimp only [g_s]; rw [star_mul', star_star]; ring

private lemma l2Pairing_eq_inner_sliceToLp' {f : ℝ × E → ℂ} {μ : Measure ℝ}
    (hf_mem : ∀ᵐ t ∂μ, MemLp (fun x : E ↦ f (t, x)) 2 volume) (φ : 𝓢(E, ℂ)) :
    ∀ᵐ t ∂μ, l2Pairing (fun x : E ↦ f (t, x)) (φ : E → ℂ) =
      ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) f t⟫_ℂ := by
  filter_upwards [hf_mem] with t hft
  rw [l2Pairing_eq_inner_toLp hft (φ.memLp 2 volume), sliceToLp_of_memLp hft]
  congr 1

private lemma isStrongSolution_to_isSpatialFourierWeakSolution {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {ψ f u : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ) (hu_strong : IsStrongSolution T ψ f u)
    (hu_psi : MemPsiOneTwoLoc T ψ u) :
    IsSpatialFourierWeakSolution T ψ f u := by
  let μT := volume.restrict (IooENN T)
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  obtain ⟨hu_loc, _, g, hg_meas, hg_inv, _, hg_eq⟩ := hu_strong
  let G := pseudoDiffOp T ψ u
  have hg_G : g =ᵐ[μT.prod volume] G :=
    IsStrongSolution.ae_eq_pseudoDiffOp_of_memPsiOneTwoLoc hψ_meas hu_psi hg_meas hg_inv
  have hu_meas := hu_loc.aestronglyMeasurable_IooENN
  have hu_mem := hu_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hf_meas := hf_loc.aestronglyMeasurable_IooENN
  have hf_mem := hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hG_meas := aestronglyMeasurable_pseudoDiffOp T ψ u
  have hψu_mem := hu_psi.ae_memLp_two_mul_fourier hψ_meas
  have hG_mem : ∀ᵐ s ∂μT, MemLp (fun x : E ↦ G (s, x)) 2 volume :=
    ae_memLp_two_sliceBochnerFourierInv
      (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT u)) hψu_mem
  have hG_F_ae := sliceBochnerFourier_pseudoDiffOp_ae_eq hψ_meas hψu_mem
  have h_sl_eq : ∀ T' : ℝ, T' ∈ IooENN T → ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      ∃ ht : MemLp (fun x : E ↦ u (t, x)) 2 volume,
        ht.toLp (fun x : E ↦ u (t, x)) =
          (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s) +
            ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) f s := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hG_m' := hG_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
    have hf_m' := (hf_loc T' hT').1
    have hG_mem' := ae_mono hμ_le hG_mem
    have hf_mem' := ae_mono hμ_le hf_mem
    have hG_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ G (s, x)) 2 volume).toReal)
        (Ioo 0 T') volume := by
      refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hG_m' ?_
      rw [hu_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
      exact (hu_psi T' hT').2.2
    have hf_in := integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc hf_loc hT'
    have hG_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hG_m' hG_mem' hG_in
    have hf_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hf_m' hf_mem' hf_in
    let H := G + f
    have hH_m' := hG_m'.add hf_m'
    have hH_mem' : ∀ᵐ s ∂μT', MemLp (fun x ↦ H (s, x)) 2 volume := by
      filter_upwards [hG_mem', hf_mem'] with s hsG hsf
      exact hsG.add hsf
    have hH_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ H (s, x)) 2 volume).toReal)
        (Ioo 0 T') volume := by
      refine (hG_in.add hf_in).mono'
        (ENNReal.measurable_toReal.comp_aemeasurable
          hH_m'.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable ?_
      filter_upwards [hG_m'.prodMk_left, hf_m'.prodMk_left, hG_mem', hf_mem'] with s hGs hfs hGm hfm
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.toReal_add hGm.eLpNorm_ne_top hfm.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGm.eLpNorm_ne_top, hfm.eLpNorm_ne_top⟩)
        (eLpNorm_add_le one_le_two)
    have hg_G_x : ∀ᵐ x : E ∂volume, ∀ᵐ s : ℝ ∂μT', g (s, x) = G (s, x) :=
      ae_swap_prod_of_ae_prod'' (ae_mono (Measure.prod_mono hμ_le le_rfl) hg_G)
    have hu_H : ∀ᵐ p ∂(μT'.prod volume), u p = ∫ s in Ioo 0 p.1, H (s, p.2) := by
      filter_upwards [ae_mono (Measure.prod_mono hμ_le le_rfl) hg_eq,
        (Measure.quasiMeasurePreserving_fst (μ := μT') (ν := (volume : Measure E))).ae
          (ae_restrict_mem measurableSet_Ioo),
        (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := (volume : Measure E))).ae hg_G_x]
        with p hp hp_mem hp_x
      have hμp : volume.restrict (Ioo 0 p.1) ≤ μT' :=
        Measure.restrict_mono (Ioo_subset_Ioo_right hp_mem.2.le) le_rfl
      refine hp.trans (integral_congr_ae (Filter.Eventually.mono (ae_mono hμp hp_x) fun s hs ↦ ?_))
      dsimp only [H, Pi.add_apply]; rw [hs]
    have hsl := (ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp hH_m' hH_mem' hH_in
      (hu_loc T' hT').1).mp hu_H
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsl] with t ht ⟨hut, hut_eq⟩
    refine ⟨hut, ?_⟩
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have hμt_le : volume.restrict (Ioo 0 t) ≤ μT' := Measure.restrict_mono hsub_t le_rfl
    have hsl_add : sliceToLp 2 (volume : Measure E) H =ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ sliceToLp 2 (volume : Measure E) G s + sliceToLp 2 (volume : Measure E) f s := by
      filter_upwards [ae_mono hμt_le hG_mem', ae_mono hμt_le hf_mem',
        ae_mono hμt_le hH_mem'] with s hGs hfs hHs
      rw [sliceToLp_of_memLp hGs, sliceToLp_of_memLp hfs, sliceToLp_of_memLp hHs]
      exact Lp.ext_iff.mpr (hHs.coeFn_toLp.trans
        ((hGs.coeFn_toLp.add hfs.coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
    rw [hut_eq, integral_congr_ae hsl_add,
      integral_add (hG_lp.mono_set hsub_t) (hf_lp.mono_set hsub_t)]
  refine ⟨hu_loc, fun φ hφ ↦ ?_⟩
  have hg_mem := ae_memLp_two_star_mul_bochnerFourier' hψ_meas hψ_l2 hφ
  have h_op_ae : ∀ᵐ s ∂μT,
      l2Pairing (fun x : E ↦ u (s, x))
          (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) =
        l2Pairing (fun x : E ↦ G (s, x)) (φ : E → ℂ) := by
    filter_upwards [l2Pairing_bochnerFourierInvL1L2_star_eq' hu_meas hu_mem hg_mem,
      l2Pairing_eq_fourier_integral' φ hG_meas hG_mem, Measure.ae_ae_of_ae_prod hG_F_ae] with
      s hs1 hs2 hsF
    rw [hs1, hs2]
    exact integral_congr_ae (hsF.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_u : ∀ T' : ℝ, T' ∈ IooENN T → IntegrableOn
      (fun s : ℝ ↦ l2Pairing (fun x : E ↦ u (s, x))
        (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)))
      (Ioo 0 T') volume := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hG_m' := hG_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
    have hG_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ G (s, x)) 2 volume).toReal)
        (Ioo 0 T') volume := by
      refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hG_m' ?_
      rw [hu_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
      exact (hu_psi T' hT').2.2
    have hG_lp :=
      integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hG_m' (ae_mono hμ_le hG_mem) hG_in
    refine ((innerSL ℂ (φ.toLp 2 volume)).integrable_comp hG_lp).congr ?_
    filter_upwards [ae_mono hμ_le h_op_ae,
      ae_mono hμ_le (l2Pairing_eq_inner_sliceToLp' hG_mem φ)] with s hs_op hs_inn
    exact hs_inn.symm.trans hs_op.symm
  have hint_f : ∀ T' : ℝ, T' ∈ IooENN T →
      IntegrableOn (fun s : ℝ ↦ l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ))
        (Ioo 0 T') volume := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hf_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two (hf_loc T' hT').1
      (ae_mono hμ_le hf_mem) (integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc hf_loc hT')
    refine ((innerSL ℂ (φ.toLp 2 volume)).integrable_comp hf_lp).congr ?_
    filter_upwards [ae_mono hμ_le (l2Pairing_eq_inner_sliceToLp' hf_mem φ)] with s hs_inn
    exact hs_inn.symm
  have hid_on_Ioo : ∀ T' : ℝ, T' ∈ IooENN T → ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      l2Pairing (fun x : E ↦ u (t, x)) (φ : E → ℂ) =
        (∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ u (s, x))
          (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ))) +
        ∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ) := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hG_m' := hG_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
    have hG_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ G (s, x)) 2 volume).toReal)
        (Ioo 0 T') volume := by
      refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hG_m' ?_
      rw [hu_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
      exact (hu_psi T' hT').2.2
    have hG_lp :=
      integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hG_m' (ae_mono hμ_le hG_mem) hG_in
    have hf_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two (hf_loc T' hT').1
      (ae_mono hμ_le hf_mem) (integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc hf_loc hT')
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_sl_eq T' hT',
      ae_mono hμ_le (l2Pairing_eq_inner_sliceToLp' hu_mem φ)] with t ht ⟨hut, hut_eq⟩ hu_inn
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
      Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
    rw [sliceToLp_of_memLp hut] at hu_inn
    have hcomm_G := (innerSL ℂ (φ.toLp 2 volume)).integral_comp_comm (hG_lp.mono_set hsub_t)
    have hcomm_f := (innerSL ℂ (φ.toLp 2 volume)).integral_comp_comm (hf_lp.mono_set hsub_t)
    change ∫ s in Ioo 0 t, ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) G s⟫_ℂ =
      ⟪φ.toLp 2 volume, ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) G s⟫_ℂ at hcomm_G
    change ∫ s in Ioo 0 t, ⟪φ.toLp 2 volume, sliceToLp 2 (volume : Measure E) f s⟫_ℂ =
      ⟪φ.toLp 2 volume, ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) f s⟫_ℂ at hcomm_f
    rw [hu_inn, hut_eq, inner_add_right, ← hcomm_G, ← hcomm_f]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_mono hμt_le h_op_ae,
        ae_mono hμt_le (l2Pairing_eq_inner_sliceToLp' hG_mem φ)] with s hs_op hs_inn
      exact hs_inn.symm.trans hs_op.symm
    · refine integral_congr_ae ?_
      filter_upwards [ae_mono hμt_le (l2Pairing_eq_inner_sliceToLp' hf_mem φ)] with s hs_inn
      exact hs_inn.symm
  refine ⟨hg_mem.mono fun _ h ↦ h.memL1AddL2, hint_u, hint_f, ?_⟩
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero]
  obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum'' hT
  exact ae_mono hle_sum (Measure.ae_sum_iff.mpr fun k ↦ hid_on_Ioo (Tseq k) (hTseq_mem k))

/-- **Strong-solution uniqueness and weak embedding**: if `f ∈ L_{2,loc}(w)` for a
quasi-decreasing weight `w` and `ψ` satisfies `IsLocallyIntegrableL2Symbol T ψ`, then any strong
solution `u ∈ MemPsiOneTwoLoc T ψ` is a spatial Fourier weak solution and is unique among both
spatial Fourier weak solutions and strong solutions in `MemPsiOneTwoLoc T ψ`. -/
theorem strongUniqueLem {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f u : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hu_strong : IsStrongSolution T ψ f u)
    (hu_psi : MemPsiOneTwoLoc T ψ u) :
    IsSpatialFourierWeakSolution T ψ f u ∧
    (∀ v : ℝ × E → ℂ, IsSpatialFourierWeakSolution T ψ f v → MemPsiOneTwoLoc T ψ v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume] u) ∧
    (∀ v : ℝ × E → ℂ, IsStrongSolution T ψ f v → MemPsiOneTwoLoc T ψ v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume] u) := by
  have hu_weak := isStrongSolution_to_isSpatialFourierWeakSolution hw hf_w hψ_meas hψ_l2
    hu_strong hu_psi
  refine ⟨hu_weak, fun v hv_w hv_psi ↦ ?_, fun v hv_s hv_psi ↦ ?_⟩
  · exact uniquenessTheorem hψ_meas hψ_l2 hv_w hv_psi hu_weak hu_psi
  · have hv_weak := isStrongSolution_to_isSpatialFourierWeakSolution hw hf_w hψ_meas hψ_l2
      hv_s hv_psi
    exact uniquenessTheorem hψ_meas hψ_l2 hv_weak hv_psi hu_weak hu_psi

/-- **Solution inclusion**: under `IsQuasiDecreasingWeight T w Nw` and
`IsLocallyIntegrableL2Symbol T ψ`, any strong solution `u ∈ MemPsiOneTwoLoc T ψ` for data
`f ∈ L_{2,loc}(w)` is also a spatial Fourier weak solution. -/
theorem inclusionSolutionsLem {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f u : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hu_strong : IsStrongSolution T ψ f u)
    (hu_psi : MemPsiOneTwoLoc T ψ u) :
    IsSpatialFourierWeakSolution T ψ f u :=
  (strongUniqueLem hw hf_w hψ_meas hψ_l2 hu_strong hu_psi).1

private lemma bochnerFourier_mollifier_test {χ : 𝓢(E, ℂ)}
    (hχ_im : ∀ ξ : E, (bochnerFourier (χ : E → ℂ) ξ).im = 0 ∧ 0 ≤ (bochnerFourier (χ : E → ℂ) ξ).re)
    (hχ_symm : ∀ ξ : E, bochnerFourier (χ : E → ℂ) (-ξ) = bochnerFourier (χ : E → ℂ) ξ)
    {ε : ℝ} (hε : ε ≠ 0) (x₀ ξ : E) :
    let φ : 𝓢(E, ℂ) :=
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv
        (SchwartzMap.dilateCLM E ℂ ε χ)).compSubConstCLM ℂ x₀
    star (bochnerFourier (φ : E → ℂ) ξ) =
      Complex.exp ((⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I) * bochnerFourier (χ : E → ℂ) (ε • ξ) := by
  intro φ
  let g := SchwartzMap.dilateCLM E ℂ ε χ
  have hcoe : (φ : E → ℂ) = fun y : E ↦ (g : E → ℂ) (x₀ - y) := by
    ext y
    change ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv g : 𝓢(E, ℂ)) (y - x₀)) = _
    simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, neg_sub]
  rw [show bochnerFourier (φ : E → ℂ) ξ = bochnerFourier (fun y : E ↦ (g : E → ℂ) (x₀ - y)) ξ by
      rw [hcoe],
    bochnerFourier_translate_neg (g : E → ℂ) x₀ ξ, smul_eq_mul,
    SchwartzMap.bochnerFourier_dilateCLM hε χ (-ξ), smul_neg, hχ_symm]
  rw [star_mul']
  have hconj_e : star (Complex.exp (-(⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I)) =
      Complex.exp ((⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hconj_χ : star (bochnerFourier (χ : E → ℂ) (ε • ξ)) =
      bochnerFourier (χ : E → ℂ) (ε • ξ) := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact (hχ_im (ε • ξ)).1
  rw [hconj_e, hconj_χ, mul_comm]

private lemma integrable_bochnerFourierInv_eq_scale {h : E → ℂ} (x₀ : E) :
    ∫ ξ : E, h ξ * Complex.exp ((⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I) =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * bochnerFourierInv h x₀ := by
  rw [bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourier_def, Complex.real_smul]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul : (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpi,
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  rw [← mul_assoc, hmul, one_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, inner_neg_right, real_inner_comm ξ x₀, Complex.ofReal_neg, neg_neg, mul_comm]

/-- **Weak-to-strong upgrade**: if `f ∈ L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc}` with quasi-decreasing
`w`, `ψ` satisfies `IsLocallyIntegrableL2Symbol T ψ`, and `u` is a spatial Fourier weak
solution in `MemPsiOneTwoLoc T ψ ∩ MemInvFourierPsiOneLoc T ψ`, then `u` is the unique strong
solution in `MemPsiOneTwoLoc T ψ`. -/
theorem strongSolutionLem {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f u : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hf_l1 : MemInvFourierLOneLoc T f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hu_weak : IsSpatialFourierWeakSolution T ψ f u)
    (hu_psi : MemPsiOneTwoLoc T ψ u)
    (hu_f1 : MemInvFourierPsiOneLoc T ψ u) :
    IsStrongSolution T ψ f u ∧
    (∀ v : ℝ × E → ℂ, IsStrongSolution T ψ f v → MemPsiOneTwoLoc T ψ v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume] u) := by
  let μT := volume.restrict (IooENN T)
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  have hu_meas := hu_weak.1.aestronglyMeasurable_IooENN
  have hu_mem := hu_weak.1.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hf_meas := hf_loc.aestronglyMeasurable_IooENN
  have hf_mem := hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hψu_mem := hu_psi.ae_memLp_two_mul_fourier hψ_meas
  let G := pseudoDiffOp T ψ u
  have hG_meas := aestronglyMeasurable_pseudoDiffOp T ψ u
  have hG_mem : ∀ᵐ s ∂μT, MemLp (fun x : E ↦ G (s, x)) 2 volume :=
    ae_memLp_two_sliceBochnerFourierInv
      (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT u)) hψu_mem
  let H : ℝ × E → ℂ := fun p ↦ ψ p * sliceBochnerFourier μT u p
  let Ff : ℝ × E → ℂ := sliceBochnerFourier μT f
  let Fu : ℝ × E → ℂ := sliceBochnerFourier μT u
  have hH_meas : AEStronglyMeasurable H (μT.prod volume) :=
    hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  have hFf_meas : AEStronglyMeasurable Ff (μT.prod volume) :=
    aestronglyMeasurable_sliceBochnerFourier μT f
  have hFu_meas : AEStronglyMeasurable Fu (μT.prod volume) :=
    aestronglyMeasurable_sliceBochnerFourier μT u
  have hFu_mem : ∀ᵐ t ∂μT, MemLp (fun ξ : E ↦ Fu (t, ξ)) 2 volume :=
    ae_memLp_two_sliceBochnerFourier hu_meas hu_mem
  have hFf_mem : ∀ᵐ t ∂μT, MemLp (fun ξ : E ↦ Ff (t, ξ)) 2 volume :=
    ae_memLp_two_sliceBochnerFourier hf_meas hf_mem
  obtain ⟨χ, hχ_cs, hχ_im, hχ_symm, _, hχ_zero, _⟩ :=
    SchwartzMap.exists_symm_nonneg_bochnerFourier_mollifier (E := E)
  obtain ⟨_, M, _, hM_nn, _, _, hM_bd⟩ := hasCompactFourierSupport_exists_ball_bound' χ hχ_cs
  have hχ_cont : Continuous (bochnerFourier (χ : E → ℂ)) := by
    rw [← SchwartzMap.coe_bochnerFourierCLM (E := E) (H := ℂ) χ]
    exact (SchwartzMap.bochnerFourierCLM E ℂ χ).continuous
  obtain ⟨xSeq, hxSeq⟩ := TopologicalSpace.exists_dense_seq E
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  let φ : ℕ → ℕ → 𝓢(E, ℂ) := fun n k ↦
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv
      (SchwartzMap.dilateCLM E ℂ (ε n) χ)).compSubConstCLM ℂ (xSeq k)
  have hφ_cs : ∀ n k : ℕ, (φ n k).HasCompactFourierSupport := fun n k ↦
    (hχ_cs.dilate (ε n)).translate_neg (xSeq k)
  have h_strong_on_T' : ∀ T' : ℝ, T' ∈ IooENN T → ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      ∃ ht : MemLp (fun x : E ↦ u (t, x)) 2 volume,
        ht.toLp (fun x : E ↦ u (t, x)) =
          ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) (G + f) s :=
    fun T' hT' ↦ by
      let μT' := volume.restrict (Ioo 0 T')
      have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
      have hH_m' := hH_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
      have hFf_m' := hFf_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
      have hH_mem' := ae_mono hμ_le hψu_mem
      have hFf_mem' := ae_mono hμ_le hFf_mem
      have hH_in_norm : IntegrableOn (fun s ↦ (eLpNorm (fun ξ ↦ H (s, ξ)) 2 volume).toReal)
          (Ioo 0 T') volume := by
        refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hH_m' ?_
        rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap]
        have hfin := (hu_psi T' hT').2.2
        rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top
          ((hψ_meas.norm.aemeasurable.pow_const 2).mono_measure (Measure.prod_mono hμ_le le_rfl))
          ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
            (Measure.prod_mono hμ_le le_rfl))] at hfin
        refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae ?_)) hfin
        filter_upwards [hH_m'.prodMk_left] with s hs
        rw [← eLpNorm_eNorm _ hs]
        refine eLpNorm_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only [H]
        rw [max_eq_left (sq_nonneg _), ENNReal.toReal_ofNat, one_div,
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
          ← Real.rpow_natCast ‖ψ (s, ξ)‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one, ofReal_norm, eNorm_mul]
      have hFf_in_norm : IntegrableOn (fun s ↦ (eLpNorm (fun ξ ↦ Ff (s, ξ)) 2 volume).toReal)
          (Ioo 0 T') volume := by
        refine (integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc hf_loc hT').congr ?_
        filter_upwards [ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hf_meas hf_mem)] with s hs
        dsimp only [Ff]; rw [hs]
      have hH_int1 : Integrable H (μT'.prod volume) := by
        refine ⟨hH_m', ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hH_m'.eNorm]
        change ∫⁻ s in Ioo 0 T', ∫⁻ ξ : E, ‖H (s, ξ)‖ₑ ∂volume < ⊤
        exact (hu_f1 T' hT').2.2
      have hFf_int1 : Integrable Ff (μT'.prod volume) := by
        refine ⟨hFf_m', ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hFf_m'.eNorm]
        change ∫⁻ s in Ioo 0 T', ∫⁻ ξ : E, ‖Ff (s, ξ)‖ₑ ∂volume < ⊤
        exact (hf_l1 T' hT').2.2
      have hG_m' := hG_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
      have hG_mem' := ae_mono hμ_le hG_mem
      have hG_in_norm : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ G (s, x)) 2 volume).toReal)
          (Ioo 0 T') volume := by
        refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hG_m' ?_
        rw [hu_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
        exact (hu_psi T' hT').2.2
      have hf_in_norm := integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc hf_loc hT'
      have hG_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hG_m' hG_mem' hG_in_norm
      have hf_lp :=
        integrableOn_sliceToLp_of_integrableOn_eLpNorm_two (hf_loc T' hT').1 (ae_mono hμ_le hf_mem)
          hf_in_norm
      have hH_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hH_m' hH_mem' hH_in_norm
      have hFf_lp := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hFf_m' hFf_mem' hFf_in_norm
      let scale : ℂ := (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)
      have hscale_ne : scale ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h_id_nk : ∀ (n k : ℕ), ∀ᵐ t ∂μT',
          bochnerFourierInv (fun ξ : E ↦ Fu (t, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ))
              (xSeq k) =
            bochnerFourierInv (fun ξ : E ↦
              (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) * bochnerFourier (χ : E → ℂ) (ε n • ξ))
              (xSeq k) := fun n k ↦ by
        obtain ⟨_, _, _, hid⟩ := hu_weak.2 (φ n k) (hφ_cs n k)
        have hg_mem := ae_memLp_two_star_mul_bochnerFourier' hψ_meas hψ_l2 (hφ_cs n k)
        have h_star : ∀ ξ : E, star (bochnerFourier (φ n k : E → ℂ) ξ) =
            bochnerFourier (χ : E → ℂ) (ε n • ξ) *
              Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I) := fun ξ ↦ by
          rw [bochnerFourier_mollifier_test hχ_im hχ_symm (hε_pos n).ne' (xSeq k) ξ, mul_comm]
        have h_op_s : ∀ᵐ s ∂μT,
            l2Pairing (fun x : E ↦ u (s, x))
                (bochnerFourierInvL1L2
                  (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ n k : E → ℂ) ξ)) =
              ∫ ξ : E, (H (s, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I) := by
          filter_upwards [l2Pairing_bochnerFourierInvL1L2_star_eq' hu_meas hu_mem hg_mem]
            with s hs
          rw [hs]
          exact integral_congr_ae (.of_forall fun ξ ↦ by
            dsimp only [H, μT]; rw [h_star ξ]; ring)
        have hf_s : ∀ᵐ s ∂μT,
            l2Pairing (fun x : E ↦ f (s, x)) (φ n k : E → ℂ) =
              ∫ ξ : E, (Ff (s, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I) := by
          filter_upwards [l2Pairing_eq_fourier_integral' (φ n k) hf_meas hf_mem] with s hs
          rw [hs]
          exact integral_congr_ae (.of_forall fun ξ ↦ by
            dsimp only [Ff, μT]; rw [h_star ξ]; ring)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hid,
          ae_mono hμ_le (l2Pairing_eq_fourier_integral' (φ n k) hu_meas hu_mem)] with
          t ht htid hupair
        have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
        have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
          Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
        have hcm : Continuous fun p : ℝ × E ↦
            bochnerFourier (χ : E → ℂ) (ε n • p.2) *
              Complex.exp ((⟪xSeq k, p.2⟫_ℝ : ℂ) * Complex.I) :=
          (hχ_cont.comp (continuous_const.smul continuous_snd)).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_snd)).mul_const
                Complex.I))
        have hbd_cm : ∀ p : ℝ × E,
            ‖bochnerFourier (χ : E → ℂ) (ε n • p.2) *
              Complex.exp ((⟪xSeq k, p.2⟫_ℝ : ℂ) * Complex.I)‖ ≤ M := fun p ↦ by
          rw [norm_mul, show ‖Complex.exp ((⟪xSeq k, p.2⟫_ℝ : ℂ) * Complex.I)‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
          exact hM_bd _
        have hH_t := hH_int1.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl)
          le_rfl)
        have hFf_t := hFf_int1.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl)
          le_rfl)
        have hH_nk_int : Integrable (fun p : ℝ × E ↦
            (H p * bochnerFourier (χ : E → ℂ) (ε n • p.2)) *
              Complex.exp ((⟪xSeq k, p.2⟫_ℝ : ℂ) * Complex.I))
            ((volume.restrict (Ioo 0 t)).prod volume) := by
          refine (hH_t.norm.const_mul M).mono'
            ((hH_t.aestronglyMeasurable.mul hcm.aestronglyMeasurable).congr
              (.of_forall fun p ↦ by simp only [Pi.mul_apply, mul_assoc]))
            (.of_forall fun p ↦ ?_)
          rw [mul_assoc, norm_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hbd_cm p) (norm_nonneg _)
        have hFf_nk_int : Integrable (fun p : ℝ × E ↦
            (Ff p * bochnerFourier (χ : E → ℂ) (ε n • p.2)) *
              Complex.exp ((⟪xSeq k, p.2⟫_ℝ : ℂ) * Complex.I))
            ((volume.restrict (Ioo 0 t)).prod volume) := by
          refine (hFf_t.norm.const_mul M).mono'
            ((hFf_t.aestronglyMeasurable.mul hcm.aestronglyMeasurable).congr
              (.of_forall fun p ↦ by simp only [Pi.mul_apply, mul_assoc]))
            (.of_forall fun p ↦ ?_)
          rw [mul_assoc, norm_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hbd_cm p) (norm_nonneg _)
        have hLHS_eq : l2Pairing (fun x : E ↦ u (t, x)) (φ n k : E → ℂ) =
            scale * bochnerFourierInv (fun ξ : E ↦
              Fu (t, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) (xSeq k) := by
          rw [hupair, ← integrable_bochnerFourierInv_eq_scale (xSeq k)]
          exact integral_congr_ae (.of_forall fun ξ ↦ by
            dsimp only [Fu, μT]; rw [h_star ξ]; ring)
        have hRHS_eq :
            (∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ u (s, x))
                (bochnerFourierInvL1L2
                  (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ n k : E → ℂ) ξ))) +
              (∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ f (s, x)) (φ n k : E → ℂ)) =
            scale * bochnerFourierInv (fun ξ : E ↦
              (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) *
                bochnerFourier (χ : E → ℂ) (ε n • ξ)) (xSeq k) := by
          have h1 : ∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ u (s, x))
                (bochnerFourierInvL1L2
                  (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ n k : E → ℂ) ξ)) =
              ∫ ξ : E, ((∫ s in Ioo 0 t, H (s, ξ)) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I) := by
            rw [integral_congr_ae (ae_mono hμt_le h_op_s)]
            have hsw := integral_integral_swap (f := fun s (ξ : E) ↦
              (H (s, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I)) hH_nk_int
            rw [hsw]
            exact integral_congr_ae (.of_forall fun ξ ↦ by
              dsimp only; rw [integral_mul_const, integral_mul_const])
          have h2 : ∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ f (s, x)) (φ n k : E → ℂ) =
              ∫ ξ : E, ((∫ s in Ioo 0 t, Ff (s, ξ)) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I) := by
            rw [integral_congr_ae (ae_mono hμt_le hf_s)]
            have hsw := integral_integral_swap (f := fun s (ξ : E) ↦
              (Ff (s, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I)) hFf_nk_int
            rw [hsw]
            exact integral_congr_ae (.of_forall fun ξ ↦ by
              dsimp only; rw [integral_mul_const, integral_mul_const])
          have h_add_int : Integrable (fun ξ : E ↦
              ((∫ s in Ioo 0 t, H (s, ξ)) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I)) volume := by
            refine hH_nk_int.integral_prod_right.congr (.of_forall fun ξ ↦ ?_)
            dsimp only; rw [integral_mul_const, integral_mul_const]
          have h_add_int2 : Integrable (fun ξ : E ↦
              ((∫ s in Ioo 0 t, Ff (s, ξ)) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) *
                Complex.exp ((⟪xSeq k, ξ⟫_ℝ : ℂ) * Complex.I)) volume := by
            refine hFf_nk_int.integral_prod_right.congr (.of_forall fun ξ ↦ ?_)
            dsimp only; rw [integral_mul_const, integral_mul_const]
          rw [h1, h2, ← integral_add h_add_int h_add_int2,
            ← integrable_bochnerFourierInv_eq_scale (xSeq k)]
          refine integral_congr_ae ?_
          filter_upwards [hH_t.swap.prod_right_ae, hFf_t.swap.prod_right_ae] with ξ hHξ hFfξ
          have hHξ' : Integrable (fun s : ℝ ↦ H (s, ξ)) (volume.restrict (Ioo 0 t)) := hHξ
          have hFfξ' : Integrable (fun s : ℝ ↦ Ff (s, ξ)) (volume.restrict (Ioo 0 t)) := hFfξ
          rw [integral_add hHξ' hFfξ']
          ring
        have h_tot := hLHS_eq.symm.trans (htid.trans hRHS_eq)
        exact mul_left_cancel₀ hscale_ne h_tot
      have h_all_nk : ∀ᵐ t ∂μT', ∀ n k : ℕ,
          bochnerFourierInv (fun ξ : E ↦ Fu (t, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ))
              (xSeq k) =
            bochnerFourierInv (fun ξ : E ↦
              (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) * bochnerFourier (χ : E → ℂ) (ε n • ξ))
              (xSeq k) :=
        ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ h_id_nk n k
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hu_mem,
        ae_mono hμ_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem),
        ae_mono hμ_le hFu_mem, h_all_nk] with t ht hut hFut hFu_l2 h_t_nk
      refine ⟨hut, ?_⟩
      have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
      have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
        Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
      have hH_t := hH_int1.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl)
        le_rfl)
      have hFf_t := hFf_int1.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl)
        le_rfl)
      have ht_Icc : t ∈ Icc 0 T' := Ioo_subset_Icc_self ht
      have hH_sl :=
        setIntegral_sliceToLp_ae_eq_setIntegral_pointwise hH_m' hH_mem' hH_in_norm ht_Icc
      have hFf_sl :=
        setIntegral_sliceToLp_ae_eq_setIntegral_pointwise hFf_m' hFf_mem' hFf_in_norm ht_Icc
      let S_lp : Lp ℂ 2 (volume : Measure E) :=
        (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) H s) +
          ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) Ff s
      have hS_ae :
          (fun ξ : E ↦ ∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) =ᵐ[volume] (⇑S_lp : E → ℂ) := by
        filter_upwards [hH_t.swap.prod_right_ae, hFf_t.swap.prod_right_ae, hH_sl, hFf_sl,
          Lp.coeFn_add (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) H s)
            (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) Ff s)] with
          ξ hHξ hFfξ hsl1 hsl2 hadd_lp
        have hHξ' : Integrable (fun s : ℝ ↦ H (s, ξ)) (volume.restrict (Ioo 0 t)) := hHξ
        have hFfξ' : Integrable (fun s : ℝ ↦ Ff (s, ξ)) (volume.restrict (Ioo 0 t)) := hFfξ
        dsimp only [S_lp]
        dsimp only [Pi.add_apply] at hadd_lp
        rw [integral_add hHξ' hFfξ', ← hsl1, ← hsl2, hadd_lp]
      have hS_l2 : MemLp (fun ξ : E ↦ ∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) 2 volume :=
        (Lp.memLp S_lp).ae_eq hS_ae.symm
      have hS_int : Integrable (fun ξ : E ↦ ∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) volume :=
        (hH_t.add hFf_t).integral_prod_right
      have h_eq_n : ∀ n : ℕ,
          (fun ξ : E ↦ Fu (t, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)) =ᵐ[volume]
            fun ξ : E ↦
              (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) * bochnerFourier (χ : E → ℂ) (ε n • ξ) :=
        fun n ↦ by
          let L : E → ℂ := fun ξ ↦ Fu (t, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ)
          let R : E → ℂ := fun ξ ↦
            (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) * bochnerFourier (χ : E → ℂ) (ε n • ξ)
          have hFχ_l2 : MemLp (fun ξ : E ↦ bochnerFourier (χ : E → ℂ) (ε n • ξ)) 2 volume := by
            have hmem := (SchwartzMap.bochnerFourierCLM E ℂ
              (SchwartzMap.dilateCLM E ℂ (ε n) χ)).memLp 2 volume
            exact hmem.ae_eq (.of_forall fun ξ ↦ by
              rw [SchwartzMap.coe_bochnerFourierCLM,
                SchwartzMap.bochnerFourier_dilateCLM (hε_pos n).ne'])
          have hL_int : Integrable L volume :=
            memLp_one_iff_integrable.mp (hFu_l2.mul (r := 1) hFχ_l2)
          have hR_int : Integrable R volume := by
            have hcm : Continuous fun ξ : E ↦ bochnerFourier (χ : E → ℂ) (ε n • ξ) :=
              hχ_cont.comp (continuous_const.smul continuous_id)
            refine (hS_int.norm.const_mul M).mono'
              (hS_int.aestronglyMeasurable.mul hcm.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
            dsimp only [R]
            rw [norm_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM_bd _) (norm_nonneg _)
          have hL_l2 : MemLp L 2 volume := by
            have hcm : Continuous fun ξ : E ↦ bochnerFourier (χ : E → ℂ) (ε n • ξ) :=
              hχ_cont.comp (continuous_const.smul continuous_id)
            refine (hFu_l2.norm.const_mul M).mono
              (hFu_l2.aestronglyMeasurable.mul hcm.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
            dsimp only [L]
            rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _)), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM_bd _) (norm_nonneg _)
          have hR_l2 : MemLp R 2 volume := by
            have hcm : Continuous fun ξ : E ↦ bochnerFourier (χ : E → ℂ) (ε n • ξ) :=
              hχ_cont.comp (continuous_const.smul continuous_id)
            refine (hS_l2.norm.const_mul M).mono
              (hS_l2.aestronglyMeasurable.mul hcm.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
            dsimp only [R]
            rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _)), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM_bd _) (norm_nonneg _)
          have hF_inv_eq : bochnerFourierInv L = bochnerFourierInv R :=
            hxSeq.equalizer hL_int.continuous_bochnerFourierInv hR_int.continuous_bochnerFourierInv
              (funext fun k ↦ h_t_nk n k)
          have hsym_eq : (Lp.bochnerPlancherelEquiv E ℂ).symm (hL_l2.toLp L) =
              (Lp.bochnerPlancherelEquiv E ℂ).symm (hR_l2.toLp R) := by
            refine Lp.ext_iff.mpr ?_
            exact (hL_int.coeFn_bochnerPlancherelEquiv_symm_toLp hL_l2).trans
              (by rw [hF_inv_eq]; exact (hR_int.coeFn_bochnerPlancherelEquiv_symm_toLp hR_l2).symm)
          have htoLp_eq := (Lp.bochnerPlancherelEquiv E ℂ).symm.injective hsym_eq
          exact hL_l2.coeFn_toLp.symm.trans (htoLp_eq ▸ hR_l2.coeFn_toLp)
      have h_freq_eq : (fun ξ : E ↦ Fu (t, ξ)) =ᵐ[volume] (⇑S_lp : E → ℂ) := by
        filter_upwards [ae_all_iff.mpr h_eq_n, hS_ae] with ξ hξ_n hξ_S
        have hε_lim : Tendsto ε atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hχ_lim : Tendsto (fun n : ℕ ↦ bochnerFourier (χ : E → ℂ) (ε n • ξ)) atTop (𝓝 1) := by
          rw [← hχ_zero, ← zero_smul ℝ ξ]
          exact hχ_cont.continuousAt.tendsto.comp (hε_lim.smul_const ξ)
        have hL_lim : Tendsto
            (fun n : ℕ ↦ Fu (t, ξ) * bochnerFourier (χ : E → ℂ) (ε n • ξ))
            atTop (𝓝 (Fu (t, ξ))) := by
          simpa only [mul_one] using tendsto_const_nhds.mul hχ_lim
        have hR_lim : Tendsto
            (fun n : ℕ ↦ (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ))) *
              bochnerFourier (χ : E → ℂ) (ε n • ξ))
            atTop (𝓝 (∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ)))) := by
          simpa only [mul_one] using tendsto_const_nhds.mul hχ_lim
        have h12 : Fu (t, ξ) = ∫ s in Ioo 0 t, (H (s, ξ) + Ff (s, ξ)) :=
          tendsto_nhds_unique hL_lim (hR_lim.congr fun n ↦ (hξ_n n).symm)
        exact h12.trans hξ_S
      rw [sliceToLp_of_memLp hut] at hFut
      have hpl_eq : Lp.bochnerPlancherelEquiv E ℂ (hut.toLp (fun x ↦ u (t, x))) = S_lp :=
        Lp.ext_iff.mpr (hFut.symm.trans h_freq_eq)
      have h_symm_eq : hut.toLp (fun x ↦ u (t, x)) = (Lp.bochnerPlancherelEquiv E ℂ).symm S_lp := by
        rw [← hpl_eq, LinearIsometryEquiv.symm_apply_apply]
      let Φ_inv :=
        (Lp.bochnerPlancherelEquiv E ℂ).symm.toLinearIsometry.toContinuousLinearMap
      have hcomm_H := Φ_inv.integral_comp_comm (hH_lp.mono_set hsub_t)
      have hcomm_Ff := Φ_inv.integral_comp_comm (hFf_lp.mono_set hsub_t)
      change ∫ s in Ioo 0 t,
          (Lp.bochnerPlancherelEquiv E ℂ).symm (sliceToLp 2 (volume : Measure E) H s) =
        (Lp.bochnerPlancherelEquiv E ℂ).symm
          (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) H s) at hcomm_H
      change ∫ s in Ioo 0 t,
          (Lp.bochnerPlancherelEquiv E ℂ).symm (sliceToLp 2 (volume : Measure E) Ff s) =
        (Lp.bochnerPlancherelEquiv E ℂ).symm
          (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) Ff s) at hcomm_Ff
      have hH_to_G :
          (fun s ↦ (Lp.bochnerPlancherelEquiv E ℂ).symm (sliceToLp 2 (volume : Measure E) H s))
          =ᵐ[volume.restrict (Ioo 0 t)] sliceToLp 2 (volume : Measure E) G := by
        filter_upwards [ae_mono hμt_le (sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm
            hH_meas hψu_mem),
          ae_mono hμt_le hG_mem] with s hs_inv hs_G
        rw [sliceToLp_of_memLp hs_G]
        exact Lp.ext_iff.mpr (hs_inv.symm.trans hs_G.coeFn_toLp.symm)
      have hFf_to_f :
          (fun s ↦ (Lp.bochnerPlancherelEquiv E ℂ).symm (sliceToLp 2 (volume : Measure E) Ff s))
          =ᵐ[volume.restrict (Ioo 0 t)] sliceToLp 2 (volume : Measure E) f := by
        filter_upwards [ae_mono hμt_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv
            hf_meas hf_mem),
          ae_mono hμt_le hFf_mem, ae_mono hμt_le hf_mem] with s hs_F hs_Ff hs_f
        rw [sliceToLp_of_memLp hs_Ff, sliceToLp_of_memLp hs_f]
        rw [sliceToLp_of_memLp hs_f] at hs_F
        have hF_lp : hs_Ff.toLp (fun ξ ↦ Ff (s, ξ)) =
            Lp.bochnerPlancherelEquiv E ℂ (hs_f.toLp (fun x ↦ f (s, x))) :=
          Lp.ext_iff.mpr (hs_Ff.coeFn_toLp.trans hs_F)
        rw [hF_lp, LinearIsometryEquiv.symm_apply_apply]
      have hGf_add :
          (fun s ↦ sliceToLp 2 (volume : Measure E) G s + sliceToLp 2 (volume : Measure E) f s)
          =ᵐ[volume.restrict (Ioo 0 t)] sliceToLp 2 (volume : Measure E) (G + f) := by
        filter_upwards [ae_mono hμt_le hG_mem, ae_mono hμt_le hf_mem] with s hsG hsf
        have hsGf := hsG.add hsf
        rw [sliceToLp_of_memLp hsG, sliceToLp_of_memLp hsf, sliceToLp_of_memLp hsGf]
        exact Lp.ext_iff.mpr ((Lp.coeFn_add _ _).trans
          ((hsG.coeFn_toLp.add hsf.coeFn_toLp).trans hsGf.coeFn_toLp.symm))
      rw [h_symm_eq,
        show S_lp = (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) H s) +
          ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) Ff s from rfl,
        map_add, ← hcomm_H, ← hcomm_Ff, integral_congr_ae hH_to_G, integral_congr_ae hFf_to_f,
        ← integral_add (hG_lp.mono_set hsub_t) (hf_lp.mono_set hsub_t),
        integral_congr_ae hGf_add]
  have hGf_data : ∀ T' : ℝ, T' ∈ IooENN T →
      AEStronglyMeasurable (G + f) ((volume.restrict (Ioo 0 T')).prod volume) ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x : E ↦ (G + f) (s, x)) 2 volume) ∧
      IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ (G + f) (s, x)) 2 volume).toReal) (Ioo 0 T')
        volume := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hG_m' := hG_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)
    have hf_m' := (hf_loc T' hT').1
    have hG_mem' := ae_mono hμ_le hG_mem
    have hf_mem' := ae_mono hμ_le hf_mem
    have hG_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ G (s, x)) 2 volume).toReal)
        (Ioo 0 T') volume := by
      refine integrableOn_eLpNorm_two_of_mixedELpNorm_lt_top'' hG_m' ?_
      rw [hu_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
      exact (hu_psi T' hT').2.2
    have hf_in := integrableOn_eLpNorm_two_of_memWeightedMixedLpLoc hf_loc hT'
    have hGf_m' := hG_m'.add hf_m'
    have hGf_mem' : ∀ᵐ s ∂μT', MemLp (fun x : E ↦ (G + f) (s, x)) 2 volume := by
      filter_upwards [hG_mem', hf_mem'] with s hsG hsf
      exact hsG.add hsf
    have hGf_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ (G + f) (s, x)) 2 volume).toReal)
        (Ioo 0 T') volume := by
      refine (hG_in.add hf_in).mono'
        (ENNReal.measurable_toReal.comp_aemeasurable
          hGf_m'.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable ?_
      filter_upwards [hG_m'.prodMk_left, hf_m'.prodMk_left, hG_mem', hf_mem'] with
        s hGs hfs hGm hfm
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.toReal_add hGm.eLpNorm_ne_top hfm.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGm.eLpNorm_ne_top, hfm.eLpNorm_ne_top⟩)
        (eLpNorm_add_le one_le_two)
    exact ⟨hGf_m', hGf_mem', hGf_in⟩
  have hu_strong : IsStrongSolution T ψ f u := by
    refine ⟨hu_weak.1, hψu_mem.mono fun _ h ↦ h.memL1AddL2, G, hG_meas, ?_, ?_, ?_⟩
    · filter_upwards [hψu_mem,
        sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hH_meas hψu_mem] with s hs hinv
      rw [sliceToLp_of_memLp hs] at hinv
      exact hinv.trans (bochnerFourierInvL1L2_ae_eq_bochnerPlancherelEquiv_symm hs).symm
    · intro T' hT'
      obtain ⟨hGf_m', hGf_mem', hGf_in⟩ := hGf_data T' hT'
      exact ae_integrableOn_of_integrableOn_eLpNorm_two hGf_m' hGf_mem' hGf_in
    · rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
      · simp [IooENN_zero]
      obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum'' hT
      have hle_prod : μT.prod (volume : Measure E) ≤
          Measure.sum fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume := by
        rw [← Measure.prod_sum_left]; exact Measure.prod_mono hle_sum le_rfl
      refine ae_mono hle_prod (Measure.ae_sum_iff.mpr fun k ↦ ?_)
      let T' := Tseq k
      have hT' := hTseq_mem k
      obtain ⟨hGf_m', hGf_mem', hGf_in⟩ := hGf_data T' hT'
      exact (ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp hGf_m' hGf_mem' hGf_in
        (hu_weak.1 T' hT').1).mpr (h_strong_on_T' T' hT')
  exact ⟨hu_strong, fun v hv_s hv_psi ↦
    (strongUniqueLem hw hf_w hψ_meas hψ_l2 hu_strong hu_psi).2.2 v hv_s hv_psi⟩

/-- **Strong well-posedness for smooth/compatible data**: under `IsQuasiDecreasingWeight`,
`IsEllipticSymbol`, `IsLocallyIntegrableL2Symbol`, and `IsStrongSourceCompatible`, for
`f ∈ L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc}` the Duhamel candidate `u := duhamelCandidate T ψ f` is a
strong solution in `L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²) ∩ H^ψ_{1,2,loc} ∩ ℱ⁻¹ H^ψ_{1,loc}`
satisfying the weighted `L_{∞,2,loc}(w/t)` and `L_{2,loc}(w/t²)` estimates with constant `Nw`,
and is unique among strong solutions in `MemPsiOneTwoLoc T ψ`. -/
theorem strongSolutionThm {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hf_l1 : MemInvFourierLOneLoc T f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hψ_l2 : IsLocallyIntegrableL2Symbol T ψ)
    (hf_compat : IsStrongSourceCompatible T ψ f) :
    IsStrongSolution T ψ f (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1) (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) (duhamelCandidate T ψ f) ∧
    MemPsiOneTwoLoc T ψ (duhamelCandidate T ψ f) ∧
    MemInvFourierPsiOneLoc T ψ (duhamelCandidate T ψ f) ∧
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
    (∀ v : ℝ × E → ℂ, IsStrongSolution T ψ f v → MemPsiOneTwoLoc T ψ v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelCandidate T ψ f) := by
  let μT := volume.restrict (IooENN T)
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  have hsrc := hf_compat.isSourceCompatibleSymbol hψ_meas
  have hww := weakWellWeight hw hf_w hψ_meas hψ_ell hψ_l2 hsrc
  let u := duhamelCandidate T ψ f
  have hu_F_eq := sliceBochnerFourier_duhamelCandidate_ae_eq hψ_meas hψ_ell hf_loc
  have hu_loc := hww.1.1
  have hu_meas := hu_loc.aestronglyMeasurable_IooENN
  have hu_mem := hu_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hu_psi : MemPsiOneTwoLoc T ψ u := fun t ht ↦ by
    let μt := volume.restrict (Ioo 0 t)
    have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
    refine ⟨hu_meas.mono_measure (Measure.prod_mono hμ_le le_rfl), ae_mono hμ_le hu_mem, ?_⟩
    rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top
      ((hψ_meas.norm.aemeasurable.pow_const 2).mono_measure (Measure.prod_mono hμ_le le_rfl))
      ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
        (Measure.prod_mono hμ_le le_rfl))]
    have h1_lt := (hf_compat t ht).1
    have h_ae_du := enorm_duhamelFourier_le hψ_ell f ht
    have h_wt_m : AEStronglyMeasurable (fun p : ℝ × E ↦
        ENNReal.ofReal (max (‖ψ p‖ ^ 2) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
          ‖sliceBochnerFourier μT u p‖ₑ) (μt.prod volume) :=
      (((ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_id.max measurable_const).comp_aemeasurable
          ((hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).norm.aemeasurable.pow_const
            2))).pow_const _).mul
        ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
          (Measure.prod_mono hμ_le le_rfl)).eNorm).aestronglyMeasurable
    have h_eq : (fun ρ : ℝ ↦ eLpNorm (fun ξ : E ↦
        ENNReal.ofReal (max (‖ψ (ρ, ξ)‖ ^ 2) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
          ‖sliceBochnerFourier μT u (ρ, ξ)‖ₑ) 2 volume) =ᵐ[μt]
        fun ρ : ℝ ↦ (∫⁻ ξ : E, (‖ψ (ρ, ξ)‖ₑ * ‖duhamelFourier T ψ f (ρ, ξ)‖ₑ) ^ (2 : ℝ)
          ∂volume) ^ (1 / 2 : ℝ) := by
      have hm_d := ((hψ_meas.mul (aestronglyMeasurable_duhamelFourier hψ_meas f)).mono_measure
        (Measure.prod_mono hμ_le le_rfl)).prodMk_left
      filter_upwards [Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono hμ_le le_rfl) hu_F_eq),
        hm_d] with ρ hρ_eq hρ_m
      have heq_ξ : (fun ξ : E ↦
          ENNReal.ofReal (max (‖ψ (ρ, ξ)‖ ^ 2) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
            ‖sliceBochnerFourier μT u (ρ, ξ)‖ₑ) =ᵐ[volume]
          fun ξ : E ↦ ‖ψ (ρ, ξ)‖ₑ * ‖duhamelFourier T ψ f (ρ, ξ)‖ₑ :=
        hρ_eq.mono fun ξ hξ ↦ by
          dsimp only
          rw [hξ, max_eq_left (sq_nonneg _), ENNReal.toReal_ofNat, one_div,
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
            ← Real.rpow_natCast ‖ψ (ρ, ξ)‖ 2, ← Real.rpow_mul (norm_nonneg _),
            show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one, ofReal_norm]
      have hρ_m' : AEStronglyMeasurable (fun ξ : E ↦ ψ (ρ, ξ) * duhamelFourier T ψ f (ρ, ξ))
          volume := hρ_m
      rw [eLpNorm_congr_ae heq_ξ, ← eLpNorm_congr_ae (.of_forall fun ξ ↦ eNorm_mul _ _),
        eLpNorm_eNorm _ hρ_m',
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hρ_m']
      simp only [ENNReal.toReal_ofNat, one_div]
      refine congrArg (· ^ (2⁻¹ : ℝ)) (lintegral_congr fun ξ ↦ ?_)
      simp only [eNorm_mul]
    rw [eLpNorm_one_eq_lintegral_eNorm h_wt_m.eLpNorm_prod_right]
    have h_eq' : (fun ρ : ℝ ↦ ‖eLpNorm (fun ξ : E ↦
        ENNReal.ofReal (max (‖ψ (ρ, ξ)‖ ^ 2) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
          ‖sliceBochnerFourier μT u (ρ, ξ)‖ₑ) 2 volume‖ₑ) =ᵐ[μt]
        fun ρ : ℝ ↦ (∫⁻ ξ : E, (‖ψ (ρ, ξ)‖ₑ * ‖duhamelFourier T ψ f (ρ, ξ)‖ₑ) ^ (2 : ℝ)
          ∂volume) ^ (1 / 2 : ℝ) :=
      h_eq.mono fun ρ hρ ↦ by dsimp only at hρ ⊢; rw [eNorm_eq_self]; exact hρ
    rw [lintegral_congr_ae h_eq']
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ ?_)).trans_lt
      h1_lt
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae (h_ae_du.mono fun ξ hξ ↦ ?_))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (hξ ρ hρ) bot_le) zero_le_two
  have hu_f1 : MemInvFourierPsiOneLoc T ψ u := fun t ht ↦ by
    let μt := volume.restrict (Ioo 0 t)
    have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
    refine ⟨hu_meas.mono_measure (Measure.prod_mono hμ_le le_rfl), ae_mono hμ_le hu_mem, ?_⟩
    have h_eq : ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E, ‖ψ (ρ, ξ) * sliceBochnerFourier μT u (ρ, ξ)‖ₑ ∂volume =
        ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E, ‖ψ (ρ, ξ)‖ₑ * ‖duhamelFourier T ψ f (ρ, ξ)‖ₑ ∂volume := by
      refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod
        (ae_mono (Measure.prod_mono hμ_le le_rfl) hu_F_eq)).mono fun ρ hρ ↦
          lintegral_congr_ae (hρ.mono fun ξ hξ ↦ by dsimp only; rw [hξ, eNorm_mul]))
    rw [h_eq]
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦
      lintegral_mono_ae ((enorm_duhamelFourier_le hψ_ell f ht).mono fun ξ hξ ↦
        mul_le_mul_of_nonneg_left (hξ ρ hρ) bot_le))).trans_lt (hf_compat t ht).2
  have hstrong := strongSolutionLem hw hf_w hf_l1 hψ_meas hψ_l2 hww.1 hu_psi hu_f1
  exact ⟨hstrong.1, hww.2.2.1, hww.2.2.2.1, hu_psi, hu_f1, hww.2.2.2.2.1, hww.2.2.2.2.2.1,
    hstrong.2⟩

end StrongRegularity

end Papers.arxiv_2608_19717
