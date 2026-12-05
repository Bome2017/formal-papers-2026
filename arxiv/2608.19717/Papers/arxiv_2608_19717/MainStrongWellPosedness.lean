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

public import Papers.arxiv_2608_19717.Density
public import Papers.arxiv_2608_19717.OperatorContinuity
public import Papers.arxiv_2608_19717.StrongRegularity

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Strong Well-Posedness and Maximal Regularity Theorem for `arXiv:2608.19717v1`

Formalizes `Theorem \ref{main thm 3}` in Sections 3 and 8 of `arXiv:2608.19717v1`
(`main.tex` lines 880–905 and 2294–2558):
strong well-posedness and maximal `φ`-regularity estimates under
`Assumption \ref{main as 3}` (`IsWeightCompatibleLocallyIntegrableSymbol`) and
`Assumption \ref{main as 5}` (`IsSpectralCompatibleSymbol`), proved via the repaired
`Corollary \ref{dense cor}` approximation (`Density.lean`), `strongSolutionThm`, and Bochner
`L¹((0, T'); L²)` limit passage.

## Main declarations

* `Papers.«arxiv-2608.19717».mainThm3`: strong well-posedness and maximal regularity
  (`Theorem \ref{main thm 3}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{main thm 3}`: `mainThm3`.

## Formalization notes

None (uses the repaired density theorem from `Density.lean`; see
`Papers/arxiv-2608.19717/README.md`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

section MainStrongWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma rpow_half_sq_strong (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]

private lemma ae_swap_prod_of_ae_prod_strong {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {P : α × β → Prop} (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma lintegral_enorm_sq_eq_eLpNorm_sq_strong {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

private lemma measure_IooENN_le_sum_strong {T : ℝ≥0∞} (hT : 0 < T) :
    ∃ Tseq : ℕ → ℝ, (∀ k, Tseq k ∈ IooENN T) ∧
      volume.restrict (IooENN T) ≤ Measure.sum fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k)) := by
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  exact ⟨Tseq, fun k ↦ ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩, by
    rw [hTseq_union]; exact Measure.restrict_iUnion_le⟩

private lemma setLIntegral_le_sqrt_mul_lintegral_sq_strong {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) :
    ∫⁻ x in S, g x ∂μ ≤ (μ S) ^ (1 / 2 : ℝ) * (∫⁻ x in S, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (f := fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict S) hhc
    measurable_const.aemeasurable hg
  simpa only [Pi.mul_apply, one_mul, one_div, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] using hh

private lemma integrableOn_sliceToLp_of_weightedMixedELpNorm_lt_top {T' : ℝ} {z : ℝ × E → ℂ}
    (hz_meas : AEStronglyMeasurable z ((volume.restrict (Ioo 0 T')).prod volume))
    (hz_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x : E ↦ z (s, x)) 2 volume)
    (hfin : weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) z < ⊤) :
    IntegrableOn (sliceToLp 2 (volume : Measure E) z) (Ioo 0 T') volume := by
  refine ⟨aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top hz_meas hz_mem,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [weightedMixedELpNorm_two_one_eq hz_meas] at hfin
  refine (lintegral_mono_ae (hz_mem.mono fun s hs ↦ ?_)).trans_lt hfin
  rw [Lp.eNorm_def, eLpNorm_sliceToLp hs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hs.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact le_of_eq (congrArg (· ^ (2⁻¹ : ℝ))
    (lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]))

private lemma integral_norm_sliceToLp_eq_toReal {T' : ℝ} {z : ℝ × E → ℂ}
    (hz_meas : AEStronglyMeasurable z ((volume.restrict (Ioo 0 T')).prod volume))
    (hz_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x : E ↦ z (s, x)) 2 volume)
    (hfin : weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) z < ⊤) :
    ∫ s in Ioo 0 T', ‖sliceToLp 2 (volume : Measure E) z s‖ =
      (weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) z).toReal := by
  let μT' := volume.restrict (Ioo 0 T')
  have h_int := integrableOn_sliceToLp_of_weightedMixedELpNorm_lt_top hz_meas hz_mem hfin
  have heq : ENNReal.ofReal (∫ s in Ioo 0 T', ‖sliceToLp 2 (volume : Measure E) z s‖) =
      weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) z := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm h_int, weightedMixedELpNorm_two_one_eq hz_meas]
    refine lintegral_congr_ae (hz_mem.mono fun s hs ↦ ?_)
    dsimp only
    rw [Lp.eNorm_def, eLpNorm_sliceToLp hs,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hs.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact congrArg (· ^ (2⁻¹ : ℝ))
      (lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat])
  rw [← heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma integrableOn_eLpNorm_two_add_pseudoDiffOp {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {ψ u f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu_psi : MemPsiOneTwoLoc T ψ u) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    AEStronglyMeasurable (pseudoDiffOp T ψ u + f) ((volume.restrict (Ioo 0 T')).prod volume) ∧
    (∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      MemLp (fun x : E ↦ (pseudoDiffOp T ψ u + f) (s, x)) 2 volume) ∧
    IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ (pseudoDiffOp T ψ u + f) (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  let G := pseudoDiffOp T ψ u
  have hG_m' := (aestronglyMeasurable_pseudoDiffOp T ψ u).mono_measure
    (Measure.prod_mono hμ_le le_rfl)
  have hf_m' := (hf_loc T' hT').1
  have hψu_mem := hu_psi.ae_memLp_two_mul_fourier hψ_meas
  have hH_m : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p) (μT.prod volume) :=
    hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  have hG_mem' : ∀ᵐ s ∂μT', MemLp (fun x ↦ G (s, x)) 2 volume :=
    ae_mono hμ_le (ae_memLp_two_sliceBochnerFourierInv hH_m hψu_mem)
  have hf_mem' := ae_mono hμ_le (hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero
    aemeasurable_const (.of_forall fun _ ↦ zero_lt_one))
  have h_in_of_fin : ∀ {g : ℝ × E → ℂ}, AEStronglyMeasurable g (μT'.prod volume) →
      weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) g < ⊤ →
      IntegrableOn (fun s ↦ (eLpNorm (fun x : E ↦ g (s, x)) 2 volume).toReal) (Ioo 0 T')
        volume := fun {g} hg_m hg_fin ↦ by
    rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap,
      eLpNorm_one_eq_lintegral_eNorm hg_m.eLpNorm_prod_right] at hg_fin
    refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable
      hg_m.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hg_fin
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, eNorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  have hG_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ G (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
    refine h_in_of_fin hG_m' ?_
    rw [hu_psi.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas hT']
    exact (hu_psi T' hT').2.2
  have hf_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ f (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
    refine h_in_of_fin hf_m' ?_
    rw [weightedMixedELpNorm_two_one_eq hf_m']
    have hcs := setLIntegral_le_sqrt_mul_lintegral_sq_strong volume (Ioo 0 T')
      ((AEMeasurable.lintegral_prod_right' (ν := (volume : Measure E))
        (hf_m'.eNorm.pow_const 2)).pow_const (1 / 2 : ℝ))
    have hsq : ∫⁻ s in Ioo 0 T',
          ((∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂volume < ⊤ := by
      have heq := weightedMixedELpNorm_two_two_time_weight_sq (w := fun _ ↦ (1 : ℝ))
        aemeasurable_const hf_m'
      simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at heq
      have hlt := ENNReal.pow_lt_top (hf_loc T' hT').2 (n := 2)
      rw [heq] at hlt
      refine hlt.trans_eq' (lintegral_congr fun s ↦ ?_)
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact hcs.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_Ioo_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq.ne))
  have hGf_m' := hG_m'.add hf_m'
  have hGf_mem' : ∀ᵐ s ∂μT', MemLp (fun x : E ↦ (G + f) (s, x)) 2 volume := by
    filter_upwards [hG_mem', hf_mem'] with s hsG hsf; exact hsG.add hsf
  have hGf_in : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ (G + f) (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume := by
    refine (hG_in.add hf_in).mono'
      (ENNReal.measurable_toReal.comp_aemeasurable
        hGf_m'.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hG_m'.prodMk_left, hf_m'.prodMk_left, hG_mem', hf_mem'] with
      s _ _ hGm hfm
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.toReal_add hGm.eLpNorm_ne_top hfm.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGm.eLpNorm_ne_top, hfm.eLpNorm_ne_top⟩)
      (eLpNorm_add_le one_le_two)
  exact ⟨hGf_m', hGf_mem', hGf_in⟩

/-- **Strong well-posedness and maximal `φ`-regularity**: under
`IsQuasiDecreasingWeight T w Nw`, `IsWeightCompatibleLocallyIntegrableSymbol T w ψ`, and
`IsSpectralCompatibleSymbol T w ψ φ`, for any `f ∈ L_{2,loc}((0, T) × E, w)` the Duhamel
candidate `duhamelCandidate T ψ f` is a strong solution belonging to
`L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²) ∩ MemPhiPotentialLoc T w φ`, satisfies the weighted
`L^{∞,2}([0, t], w/t)`, `L^{2,2}((0, t), w/t²)`, `L^{1,2}((0, t))` operator-continuity, and
`L^{2,2}((0, t), w)` maximal `φ`-regularity bounds, and is unique among strong solutions in
`MemPhiPotentialLoc T w φ`. -/
theorem mainThm3 {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    {f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hψ_compat : IsWeightCompatibleLocallyIntegrableSymbol T w ψ)
    (hψ_spec : IsSpectralCompatibleSymbol T w ψ φ) :
    IsStrongSolution T ψ f (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1) (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) (duhamelCandidate T ψ f) ∧
    MemPhiPotentialLoc T w φ (duhamelCandidate T ψ f) ∧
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
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 t)) (fun _ ↦ 1)
          (pseudoDiffOp T ψ (duhamelCandidate T ψ f)) ≤
        (∫⁻ s in Ioo 0 t, (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
          (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume) ^ (1 / 2 : ℝ) *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1)
            (pseudoDiffOp T (fun p : ℝ × E ↦ φ p.2) (duhamelCandidate T ψ f))) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1)
          (pseudoDiffOp T (fun p : ℝ × E ↦ φ p.2) (duhamelCandidate T ψ f)) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ v : ℝ × E → ℂ, IsStrongSolution T ψ f v → MemPhiPotentialLoc T w φ v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelCandidate T ψ f) := by
  let μT := volume.restrict (IooENN T)
  have hψ_l2 := hψ_compat.isLocallyIntegrableL2Symbol hw hψ_meas
  have hψ_int := hψ_l2.isInteriorTimeLocallyIntegrableSymbol hψ_meas
  have hψ_ell := hψ_spec.1.isEllipticSymbol
  have hcor := l2BoundedCorollary1 hw hf_w hψ_meas hψ_ell
  have hlem := l2BoundedLemma hw hf_w hψ_meas hψ_int hφ_meas hψ_spec.1
  let u := duhamelCandidate T ψ f
  have hu_phi : MemPhiPotentialLoc T w φ u := hlem.1
  have hu_psi : MemPsiOneTwoLoc T ψ u :=
    memPhiPotentialLoc_memPsiOneTwoLoc hw hφ_meas hψ_meas hψ_spec hu_phi
  have hu_w := memWeightedMixedLpLoc_time_weight_of_div_sq hw.aemeasurable hcor.2.2.2.2
  have hu_loc := memWeightedMixedLpLoc_one_of_weight hw hu_w
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  let G := pseudoDiffOp T ψ u
  have hψu_mem := hu_psi.ae_memLp_two_mul_fourier hψ_meas
  have hu_mem := hu_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hf_mem := hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)
  have hG_mem : ∀ᵐ s ∂μT, MemLp (fun x ↦ G (s, x)) 2 volume :=
    ae_memLp_two_sliceBochnerFourierInv
      (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT u)) hψu_mem
  have hG_meas := aestronglyMeasurable_pseudoDiffOp T ψ u
  obtain ⟨fSeq, hfSeq_mem, hfSeq_tend⟩ :=
    exists_seq_mem_strongSourceCompatible_tendstoWeightedMixedLpLoc hw hψ_meas hψ_compat hf_w
  let uSeq : ℕ → ℝ × E → ℂ := fun n ↦ duhamelCandidate T ψ (fSeq n)
  let GSeq : ℕ → ℝ × E → ℂ := fun n ↦ pseudoDiffOp T ψ (uSeq n)
  have hsth : ∀ n : ℕ, IsStrongSolution T ψ (fSeq n) (uSeq n) ∧
      MemPsiOneTwoLoc T ψ (uSeq n) := fun n ↦
    let h := strongSolutionThm hw (hfSeq_mem n).1 (hfSeq_mem n).2.1 hψ_meas hψ_ell hψ_l2
      (hfSeq_mem n).2.2
    ⟨h.1, h.2.2.2.1⟩
  have h_sl_add : ∀ {a b : ℝ × E → ℂ} {s : ℝ},
      MemLp (fun x : E ↦ a (s, x)) 2 volume → MemLp (fun x : E ↦ b (s, x)) 2 volume →
      sliceToLp 2 (volume : Measure E) (a + b) s =
        sliceToLp 2 (volume : Measure E) a s + sliceToLp 2 (volume : Measure E) b s := by
    intro a b s ha hb
    rw [sliceToLp_of_memLp (ha.add hb), sliceToLp_of_memLp ha, sliceToLp_of_memLp hb, Lp.ext_iff]
    exact (ha.add hb).coeFn_toLp.trans
      ((ha.coeFn_toLp.add hb.coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  have h_sl_sub : ∀ {a b : ℝ × E → ℂ} {s : ℝ},
      MemLp (fun x : E ↦ a (s, x)) 2 volume → MemLp (fun x : E ↦ b (s, x)) 2 volume →
      sliceToLp 2 (volume : Measure E) (a - b) s =
        sliceToLp 2 (volume : Measure E) a s - sliceToLp 2 (volume : Measure E) b s := by
    intro a b s ha hb
    rw [sliceToLp_of_memLp (ha.sub hb), sliceToLp_of_memLp ha, sliceToLp_of_memLp hb, Lp.ext_iff]
    exact (ha.sub hb).coeFn_toLp.trans
      ((ha.coeFn_toLp.sub hb.coeFn_toLp).symm.trans (Lp.coeFn_sub _ _).symm)
  have h_strong_eq : ∀ᵐ p ∂μT.prod volume, u p = ∫ s in Ioo 0 p.1, (G (s, p.2) + f (s, p.2)) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp [μT, IooENN_zero]
    have hT : 0 < T := pos_iff_ne_zero.mpr hT0
    obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum_strong hT
    have hle_prod : μT.prod (volume : Measure E) ≤
        Measure.sum fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume := by
      rw [← Measure.prod_sum_left]; exact Measure.prod_mono hle_sum le_rfl
    refine ae_mono hle_prod (Measure.ae_sum_iff.mpr fun k ↦ ?_)
    let T' := Tseq k
    have hT' := hTseq_mem k
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    obtain ⟨hGf_m', hGf_mem', hGf_in⟩ :=
      integrableOn_eLpNorm_two_add_pseudoDiffOp hw hf_w hψ_meas hu_psi hT'
    simp_rw [← Pi.add_apply (f := G) (g := f)]
    rw [ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp hGf_m' hGf_mem' hGf_in (hu_loc T' hT').1]
    let U_lp : ℝ → Lp ℂ 2 volume := sliceToLp 2 volume u
    let I_lp : ℝ → Lp ℂ 2 volume := fun t ↦ ∫ s in Ioo 0 t, sliceToLp 2 volume (G + f) s
    have hGf_lp_int : IntegrableOn (sliceToLp 2 (volume : Measure E) (G + f)) (Ioo 0 T') volume :=
      integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hGf_m' hGf_mem' hGf_in
    have hU_int : IntegrableOn U_lp (Ioo 0 T') volume := by
      have h_in : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) u < ⊤ := by
        rw [weightedMixedELpNorm_two_one_eq (hu_loc T' hT').1]
        have hcs := setLIntegral_le_sqrt_mul_lintegral_sq_strong volume (Ioo 0 T')
          ((AEMeasurable.lintegral_prod_right' (ν := (volume : Measure E))
            ((hu_loc T' hT').1.eNorm.pow_const 2)).pow_const (1 / 2 : ℝ))
        have hsq : ∫⁻ s in Ioo 0 T',
              ((∫⁻ x : E, ‖u (s, x)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂volume < ⊤ := by
          have heq := weightedMixedELpNorm_two_two_time_weight_sq (w := fun _ ↦ (1 : ℝ))
            aemeasurable_const (hu_loc T' hT').1
          simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at heq
          have hlt := ENNReal.pow_lt_top (hu_loc T' hT').2 (n := 2)
          rw [heq] at hlt
          refine hlt.trans_eq' (lintegral_congr fun s ↦ ?_)
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        exact hcs.trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_Ioo_lt_top.ne)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq.ne))
      exact integrableOn_sliceToLp_of_weightedMixedELpNorm_lt_top (hu_loc T' hT').1
        (ae_mono hμ_le hu_mem) h_in
    have hI_int : IntegrableOn I_lp (Ioo 0 T') volume :=
      (continuousOn_setIntegral_Ioo_sliceToLp hGf_m' hGf_mem' hGf_in).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    obtain ⟨c, hc_pos, hc_ae⟩ := hw.exists_ae_ge_on_Ioo hT'
    let δ : ℕ → ℝ≥0∞ := fun n ↦ weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) (f - fSeq n)
    have h_l1_of_l2w : ∀ {z : ℝ × E → ℂ},
        AEStronglyMeasurable z (μT'.prod volume) →
        weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) z ≤
          ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) *
            weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) z := fun {z} hz_m ↦ by
      rw [weightedMixedELpNorm_two_one_eq hz_m]
      have hcs := setLIntegral_le_sqrt_mul_lintegral_sq_strong volume (Ioo 0 T')
        ((AEMeasurable.lintegral_prod_right' (ν := (volume : Measure E))
          (hz_m.eNorm.pow_const 2)).pow_const (1 / 2 : ℝ))
      have h_sq_bd : ∫⁻ s in Ioo 0 T',
            ((∫⁻ x : E, ‖z (s, x)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal c⁻¹ * weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) z ^ 2 := by
        rw [weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le) hz_m,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (hc_ae.mono fun s hsc ↦ ?_)
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          max_eq_left (hc_pos.le.trans hsc), ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
        refine le_mul_of_one_le_left bot_le ?_
        rw [ENNReal.one_le_ofReal, one_le_inv_mul₀ hc_pos]; exact hsc
      calc ∫⁻ s in Ioo 0 T', (∫⁻ x : E, ‖z (s, x)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) ∂volume
          ≤ (volume (Ioo 0 T')) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal c⁻¹ *
                weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) z ^ 2) ^ (1 / 2 : ℝ) :=
            hcs.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow h_sq_bd (by positivity))
              bot_le)
        _ = ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) *
              weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) z := by
            rw [Real.volume_Ioo, sub_zero, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.ofReal_mul hT'.1.le, ← div_eq_mul_inv,
              ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
              mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    let A_T' : ℝ≥0∞ := (∫⁻ s in Ioo 0 T',
      (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
        (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume) ^ (1 / 2 : ℝ)
    have hA_ne : A_T' ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (hψ_spec.2 T' hT').ne
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * T') *
        ENNReal.ofReal Nw ^ (1 / 2 : ℝ) +
      ENNReal.ofReal T' * (A_T' * ENNReal.ofReal Nw ^ (1 / 2 : ℝ)) +
      ENNReal.ofReal T' * ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ)
    have h_C_ne : C ≠ ⊤ := by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA_ne
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have h_step : ∀ n : ℕ, ∫ t in Ioo 0 T', ‖U_lp t - I_lp t‖ ≤ (C * δ n).toReal := fun n ↦ by
      have hf_n_loc := memWeightedMixedLpLoc_one_of_weight hw (hfSeq_mem n).1
      have hfn_mem := hf_n_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
        (.of_forall fun _ ↦ zero_lt_one)
      have hun_w := memWeightedMixedLpLoc_time_weight_of_div_sq hw.aemeasurable
        (l2BoundedCorollary1 hw (hfSeq_mem n).1 hψ_meas hψ_ell).2.2.2.2
      have hun_loc := memWeightedMixedLpLoc_one_of_weight hw hun_w
      have hun_mem := hun_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
        (.of_forall fun _ ↦ zero_lt_one)
      have hψun_mem := (hsth n).2.ae_memLp_two_mul_fourier hψ_meas
      have hGn_mem : ∀ᵐ s ∂μT, MemLp (fun x ↦ GSeq n (s, x)) 2 volume :=
        ae_memLp_two_sliceBochnerFourierInv
          (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT (uSeq n))) hψun_mem
      have hGn_meas := aestronglyMeasurable_pseudoDiffOp T ψ (uSeq n)
      obtain ⟨hGfn_m', hGfn_mem', hGfn_in⟩ :=
        integrableOn_eLpNorm_two_add_pseudoDiffOp hw (hfSeq_mem n).1 hψ_meas (hsth n).2 hT'
      have hGfn_lp_int :
          IntegrableOn (sliceToLp 2 (volume : Measure E) (GSeq n + fSeq n)) (Ioo 0 T') volume :=
        integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hGfn_m' hGfn_mem' hGfn_in
      have hun_eq : ∀ᵐ t ∂μT',
          sliceToLp 2 (volume : Measure E) (uSeq n) t =
            ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) (GSeq n + fSeq n) s := by
        obtain ⟨_, _, gn, hgn_m, hgn_inv, _, hgn_eq⟩ := (hsth n).1
        have hgn_G := IsStrongSolution.ae_eq_pseudoDiffOp_of_memPsiOneTwoLoc hψ_meas
          (hsth n).2 hgn_m hgn_inv
        have h_ae_gn : ∀ᵐ p ∂(μT'.prod volume),
            uSeq n p = ∫ s in Ioo 0 p.1, (GSeq n (s, p.2) + fSeq n (s, p.2)) := by
          have hsw := ae_swap_prod_of_ae_prod_strong
            (ae_mono (Measure.prod_mono hμ_le le_rfl) hgn_G)
          filter_upwards [ae_mono (Measure.prod_mono hμ_le le_rfl) hgn_eq,
            (Measure.quasiMeasurePreserving_fst (μ := μT') (ν := volume)).ae
              (ae_restrict_mem measurableSet_Ioo),
            (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := volume)).ae hsw] with
            ⟨t, x⟩ h_eq ht hx
          rw [h_eq]
          refine integral_congr_ae ?_
          have hsub_t : volume.restrict (Ioo 0 t) ≤ μT' :=
            Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl
          filter_upwards [ae_mono hsub_t hx] with s hs
          rw [hs]
        have h_t_eq :=
          (ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp hGfn_m' hGfn_mem' hGfn_in
            (hun_loc T' hT').1).mp h_ae_gn
        exact h_t_eq.mono fun t ⟨ht_m, ht_eq⟩ ↦ by rw [sliceToLp_of_memLp ht_m, ht_eq]
      have h_du_diff : u - uSeq n =ᵐ[μT.prod volume] duhamelCandidate T ψ (f - fSeq n) :=
        (duhamelCandidate_sub_ae_eq hψ_meas hψ_ell hf_loc hf_n_loc).symm
      have h_G_diff : G - GSeq n =ᵐ[μT.prod volume]
          pseudoDiffOp T ψ (duhamelCandidate T ψ (f - fSeq n)) := by
        have h1 := (pseudoDiffOp_sub_ae_eq hψ_meas hu_loc.aestronglyMeasurable_IooENN hu_mem
          hun_loc.aestronglyMeasurable_IooENN hun_mem hψu_mem hψun_mem).symm
        have hF_sub := sliceBochnerFourier_congr_ae h_du_diff
        have h2 : sliceBochnerFourierInv μT (fun p ↦ ψ p * sliceBochnerFourier μT (u - uSeq n) p)
            =ᵐ[μT.prod volume]
            sliceBochnerFourierInv μT
              (fun p ↦ ψ p * sliceBochnerFourier μT (duhamelCandidate T ψ (f - fSeq n)) p) :=
          sliceBochnerFourierInv_congr_ae (hF_sub.mono fun p hp ↦ by dsimp only; rw [hp])
        exact h1.trans h2
      have hf_diff_loc := hf_w.sub one_le_two one_le_two ENNReal.ofNat_ne_top
        hw.aemeasurable.comp_fst (hfSeq_mem n).1
      have h_norm_u : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (u - uSeq n) ≤
          ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * T') *
            ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n := by
        have hu_m' : AEStronglyMeasurable (u - uSeq n) (μT'.prod volume) :=
          (hu_w T' hT').1.sub (hun_w T' hT').1
        have h_c1 := l2BoundedCorollary1_weightedMixedELpNorm_two_sq_le hw hf_diff_loc
          hψ_meas hψ_ell hT'
        have h_div_w : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1)
              (duhamelCandidate T ψ (f - fSeq n)) ^ 2 ≤
            ENNReal.ofReal (T' ^ 2) * weightedMixedELpNorm 2 2 μT'
              (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) (duhamelCandidate T ψ (f - fSeq n)) ^ 2 := by
          have h_dm := (l2BoundedCorollary1_mem_two hw hf_diff_loc hψ_meas hψ_ell T' hT').1
          have hw_div_am : AEMeasurable (fun s : ℝ ↦ w s / s ^ 2) μT' :=
            (hw.aemeasurable.mono_measure hμ_le).div (measurable_id.pow_const 2).aemeasurable
          rw [weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le)
              h_dm,
            weightedMixedELpNorm_two_two_time_weight_sq hw_div_am h_dm,
            ← lintegral_const_mul' (ENNReal.ofReal (T' ^ 2)) _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg T')]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
          rcases le_or_gt (w s) 0 with hws | hws
          · simp [max_eq_right hws, max_eq_right (div_nonpos_of_nonpos_of_nonneg hws (sq_nonneg s))]
          · rw [max_eq_left hws.le, max_eq_left (div_nonneg hws.le (sq_nonneg s)), mul_div_assoc',
              mul_comm (T' ^ 2)]
            exact (le_div_iff₀ (sq_pos_of_pos hs.1)).mpr
              (mul_le_mul_of_nonneg_left (by nlinarith [hs.1, hs.2]) hws.le)
        have h_w_sq : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) (u - uSeq n) ^ 2 ≤
            (ENNReal.ofReal (2 * T') * ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n) ^ 2 := by
          rw [weightedMixedELpNorm_congr_ae (ae_mono (Measure.prod_mono hμ_le le_rfl) h_du_diff)]
          refine (h_div_w.trans (mul_le_mul_of_nonneg_left h_c1 bot_le)).trans_eq ?_
          rw [ENNReal.ofReal_mul zero_le_two, show ENNReal.ofReal 2 = 2 by norm_num,
            ENNReal.ofReal_pow hT'.1.le, mul_pow, mul_pow, mul_pow, rpow_half_sq_strong]
          norm_num
          dsimp only [δ]; ring
        have h_w_le : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) (u - uSeq n) ≤
            ENNReal.ofReal (2 * T') * ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n := by
          rw [← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) zero_lt_two,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
          exact h_w_sq
        exact (h_l1_of_l2w hu_m').trans ((mul_le_mul_of_nonneg_left h_w_le bot_le).trans_eq
          (by ring))
      have h_norm_G : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (G - GSeq n) ≤
          A_T' * ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n := by
        have h_phi := l2BoundedLemma_memPhiPotentialLoc hw hf_diff_loc hψ_meas hψ_int hφ_meas
          hψ_spec.1
        have h_est0 := h_phi.weightedMixedELpNorm_pseudoDiffOp_le_of_spectral hw hφ_meas hψ_meas
          hψ_spec hT'
        have h_est1 := l2BoundedLemma_pseudoDiffOp hw hf_diff_loc hψ_meas hψ_int hφ_meas
          hψ_spec.1 hT'
        have h_est1' : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1)
              (pseudoDiffOp T (fun p ↦ φ p.2) (duhamelCandidate T ψ (f - fSeq n))) ≤
            ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n := by
          rw [← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) zero_lt_two]
          have hr2 : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x ↦ by
            rw [← ENNReal.rpow_natCast x 2, Nat.cast_ofNat]
          rw [hr2, hr2, mul_pow, rpow_half_sq_strong]
          exact h_est1
        rw [weightedMixedELpNorm_congr_ae (ae_mono (Measure.prod_mono hμ_le le_rfl) h_G_diff)]
        exact (h_est0.trans (mul_le_mul_of_nonneg_left h_est1' bot_le)).trans_eq (by ring)
      have h_norm_f : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (f - fSeq n) ≤
          ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) * δ n :=
        h_l1_of_l2w ((hf_loc T' hT').1.sub (hf_n_loc T' hT').1)
      have h_fin_u : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (u - uSeq n) < ⊤ :=
        h_norm_u.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_lt_top)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
          (hf_diff_loc T' hT').2)
      have h_fin_G : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (G - GSeq n) < ⊤ :=
        h_norm_G.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA_ne.lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
          (hf_diff_loc T' hT').2)
      have h_fin_f : weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (f - fSeq n) < ⊤ :=
        h_norm_f.trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (hf_diff_loc T' hT').2)
      have hdu_mem : ∀ᵐ t ∂μT', MemLp (fun x ↦ (u - uSeq n) (t, x)) 2 volume := by
        filter_upwards [ae_mono hμ_le hu_mem, ae_mono hμ_le hun_mem] with _ h1 h2
        exact h1.sub h2
      have hdG_mem : ∀ᵐ s ∂μT', MemLp (fun x ↦ (G - GSeq n) (s, x)) 2 volume := by
        filter_upwards [ae_mono hμ_le hG_mem, ae_mono hμ_le hGn_mem] with _ h1 h2
        exact h1.sub h2
      have hdf_mem : ∀ᵐ s ∂μT', MemLp (fun x ↦ (f - fSeq n) (s, x)) 2 volume := by
        filter_upwards [ae_mono hμ_le hf_mem, ae_mono hμ_le hfn_mem] with _ h1 h2
        exact h1.sub h2
      have hdG_meas : AEStronglyMeasurable (G - GSeq n) (μT'.prod volume) :=
        (hG_meas.sub hGn_meas).mono_measure (Measure.prod_mono hμ_le le_rfl)
      have hdf_meas : AEStronglyMeasurable (f - fSeq n) (μT'.prod volume) :=
        (hf_loc T' hT').1.sub (hf_n_loc T' hT').1
      have hdu_meas : AEStronglyMeasurable (u - uSeq n) (μT'.prod volume) :=
        (hu_loc T' hT').1.sub (hun_loc T' hT').1
      have h_int_u : IntegrableOn (sliceToLp 2 (volume : Measure E) (u - uSeq n)) (Ioo 0 T')
          volume :=
        integrableOn_sliceToLp_of_weightedMixedELpNorm_lt_top hdu_meas hdu_mem h_fin_u
      have h_int_G : IntegrableOn (sliceToLp 2 (volume : Measure E) (G - GSeq n)) (Ioo 0 T')
          volume :=
        integrableOn_sliceToLp_of_weightedMixedELpNorm_lt_top hdG_meas hdG_mem h_fin_G
      have h_int_f : IntegrableOn (sliceToLp 2 (volume : Measure E) (f - fSeq n)) (Ioo 0 T')
          volume :=
        integrableOn_sliceToLp_of_weightedMixedELpNorm_lt_top hdf_meas hdf_mem h_fin_f
      let M_n : ℝ := (∫ s in Ioo 0 T', ‖sliceToLp 2 (volume : Measure E) (G - GSeq n) s‖) +
        ∫ s in Ioo 0 T', ‖sliceToLp 2 (volume : Measure E) (f - fSeq n) s‖
      have h_I_diff : ∀ t ∈ Ioo 0 T',
          ‖I_lp t - ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) (GSeq n + fSeq n) s‖ ≤
            M_n := fun t ht ↦ by
        have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
        have hμt_le : volume.restrict (Ioo 0 t) ≤ μT' := Measure.restrict_mono hsub_t le_rfl
        rw [← integral_sub (hGf_lp_int.mono_set hsub_t) (hGfn_lp_int.mono_set hsub_t)]
        have h_ae_sl :
            (fun s ↦ sliceToLp 2 (volume : Measure E) (G + f) s -
              sliceToLp 2 (volume : Measure E) (GSeq n + fSeq n) s) =ᵐ[volume.restrict (Ioo 0 t)]
            fun s ↦ sliceToLp 2 (volume : Measure E) (G - GSeq n) s +
              sliceToLp 2 (volume : Measure E) (f - fSeq n) s := by
          filter_upwards [ae_mono (hμt_le.trans hμ_le) hG_mem,
            ae_mono (hμt_le.trans hμ_le) hf_mem,
            ae_mono (hμt_le.trans hμ_le) hGn_mem,
            ae_mono (hμt_le.trans hμ_le) hfn_mem] with s hsG hsf hsGn hsfn
          rw [h_sl_add hsG hsf, h_sl_add hsGn hsfn, h_sl_sub hsG hsGn, h_sl_sub hsf hsfn]
          abel
        rw [integral_congr_ae h_ae_sl]
        have h_sum_int : IntegrableOn
            (fun s ↦ ‖sliceToLp 2 (volume : Measure E) (G - GSeq n) s‖ +
              ‖sliceToLp 2 (volume : Measure E) (f - fSeq n) s‖) (Ioo 0 t) volume :=
          (h_int_G.mono_set hsub_t).norm.add (h_int_f.mono_set hsub_t).norm
        have h_norm_sum : IntegrableOn
            (fun s ↦ ‖sliceToLp 2 (volume : Measure E) (G - GSeq n) s +
              sliceToLp 2 (volume : Measure E) (f - fSeq n) s‖) (Ioo 0 t) volume :=
          ((h_int_G.mono_set hsub_t).add (h_int_f.mono_set hsub_t)).norm
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono h_norm_sum h_sum_int fun s ↦ norm_add_le _ _).trans ?_
        rw [integral_add (h_int_G.mono_set hsub_t).norm (h_int_f.mono_set hsub_t).norm]
        exact add_le_add
          (setIntegral_mono_set h_int_G.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            hsub_t.eventuallySubset)
          (setIntegral_mono_set h_int_f.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            hsub_t.eventuallySubset)
      have h_pt_bound : ∀ᵐ t ∂μT', ‖U_lp t - I_lp t‖ ≤
          ‖sliceToLp 2 (volume : Measure E) (u - uSeq n) t‖ + M_n := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hu_mem,
          ae_mono hμ_le hun_mem, hun_eq] with t ht htu htun heq_un
        have h1 : U_lp t - I_lp t =
            sliceToLp 2 (volume : Measure E) (u - uSeq n) t -
              (I_lp t - ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) (GSeq n + fSeq n) s) := by
          dsimp only [U_lp]
          rw [h_sl_sub htu htun, heq_un]
          abel
        rw [h1]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (h_I_diff t ht))
      have h_rhs_int : IntegrableOn
          (fun t ↦ ‖sliceToLp 2 (volume : Measure E) (u - uSeq n) t‖ + M_n) (Ioo 0 T') volume :=
        h_int_u.norm.add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      have h_le_int := integral_mono_ae (hU_int.sub hI_int).norm h_rhs_int h_pt_bound
      rw [integral_add h_int_u.norm (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
        setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT'.1.le, smul_eq_mul,
        integral_norm_sliceToLp_eq_toReal hdu_meas hdu_mem h_fin_u] at h_le_int
      have hM_eq : M_n =
          (weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (G - GSeq n)).toReal +
            (weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (f - fSeq n)).toReal := by
        dsimp only [M_n]
        rw [integral_norm_sliceToLp_eq_toReal hdG_meas hdG_mem h_fin_G,
          integral_norm_sliceToLp_eq_toReal hdf_meas hdf_mem h_fin_f]
      rw [hM_eq] at h_le_int
      let n_u := weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (u - uSeq n)
      let n_G := weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (G - GSeq n)
      let n_f := weightedMixedELpNorm 2 1 μT' (fun _ ↦ 1) (f - fSeq n)
      have h_rhs_eq : n_u.toReal + T' * (n_G.toReal + n_f.toReal) =
          (n_u + ENNReal.ofReal T' * (n_G + n_f)).toReal := by
        rw [ENNReal.toReal_add h_fin_u.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨h_fin_G.ne, h_fin_f.ne⟩)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hT'.1.le,
          ENNReal.toReal_add h_fin_G.ne h_fin_f.ne]
      have h_enn : n_u + ENNReal.ofReal T' * (n_G + n_f) ≤ C * δ n := by
        calc n_u + ENNReal.ofReal T' * (n_G + n_f)
            ≤ ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * T') *
                ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n +
              ENNReal.ofReal T' *
                (A_T' * ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * δ n +
                  ENNReal.ofReal (T' / c) ^ (1 / 2 : ℝ) * δ n) :=
              add_le_add h_norm_u (mul_le_mul_of_nonneg_left (add_le_add h_norm_G h_norm_f) bot_le)
          _ = C * δ n := by dsimp only [C]; ring
      exact h_le_int.trans (h_rhs_eq ▸
        ENNReal.toReal_mono (ENNReal.mul_ne_top h_C_ne (hf_diff_loc T' hT').2.ne) h_enn)
    have h_delta_lim : Tendsto δ atTop (𝓝 0) := hfSeq_tend.2.2 T' hT'
    have h_rhs_lim : Tendsto (fun n : ℕ ↦ (C * δ n).toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C * δ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_delta_lim (Or.inr h_C_ne)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have h_int_zero : ∫ t in Ioo 0 T', ‖U_lp t - I_lp t‖ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs_lim h_step)
        (integral_nonneg fun _ ↦ norm_nonneg _)
    have h_ae_zero : ∀ᵐ t ∂μT', U_lp t = I_lp t := by
      have h1 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hU_int.sub hI_int).norm).mp h_int_zero
      exact h1.mono fun t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp ht)
    filter_upwards [ae_mono hμ_le hu_mem, h_ae_zero] with t htu hteq
    exact ⟨htu, by rw [← sliceToLp_of_memLp htu]; exact hteq⟩
  have hu_strong : IsStrongSolution T ψ f u := by
    refine ⟨hu_loc, hψu_mem.mono fun _ h ↦ h.memL1AddL2, G, hG_meas, ?_, ?_, h_strong_eq⟩
    · filter_upwards [hψu_mem,
        sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm
          (hψ_meas.mul (aestronglyMeasurable_sliceBochnerFourier μT u)) hψu_mem] with s hs hinv
      rw [sliceToLp_of_memLp hs] at hinv
      exact hinv.trans (bochnerFourierInvL1L2_ae_eq_bochnerPlancherelEquiv_symm hs).symm
    · intro T' hT'
      obtain ⟨hGf_m', hGf_mem', hGf_in⟩ :=
        integrableOn_eLpNorm_two_add_pseudoDiffOp hw hf_w hψ_meas hu_psi hT'
      exact ae_integrableOn_of_integrableOn_eLpNorm_two hGf_m' hGf_mem' hGf_in
  refine ⟨hu_strong, hcor.2.2.1, hcor.2.2.2.2, hu_phi, hcor.2.1, hcor.2.2.2.1,
    fun t ht ↦ hu_phi.weightedMixedELpNorm_pseudoDiffOp_le_of_spectral hw hφ_meas hψ_meas
      hψ_spec ht,
    hlem.2.1, fun v hv_s hv_phi ↦ ?_⟩
  have hv_psi := memPhiPotentialLoc_memPsiOneTwoLoc hw hφ_meas hψ_meas hψ_spec hv_phi
  exact (strongUniqueLem hw hf_w hψ_meas hψ_l2 hu_strong hu_psi).2.2 v hv_s hv_psi

end MainStrongWellPosedness

end Papers.arxiv_2608_19717
