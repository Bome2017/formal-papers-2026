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

public import Papers.arxiv_2608_19717.Assumptions

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Continuity of Pseudo-Differential Operators on Potential Spaces for `arXiv:2608.19717v1`

Formalizes `Theorem \ref{continuity operator}` (`\eqref{20260406 10}`, `main.tex` lines
2026–2059) and its weighted spectral embedding corollary for
quasi-decreasing weights and `IsSpectralCompatibleSymbol` (`Assumption \ref{main as 5}`).

## Main declarations

* `Papers.«arxiv-2608.19717».MemPhiPotentialLoc.ae_memLp_two_phi_mul_fourier`: slicewise `L²`
  membership of `φ * ℱ[u]` on `MemPhiPotentialLoc`.
* `Papers.«arxiv-2608.19717».MemPhiPotentialLoc.weightedMixedELpNorm_phiOp_eq`: Plancherel norm
  identification `‖φ(-i∇) u‖_{L^{2,2}(w)} = ‖√w · φ · ℱ[u]‖_{L^{2,2}}`.
* `Papers.«arxiv-2608.19717».continuity_pseudoDiffOp`: continuity and quantitative `L^{1,2}` bound
  for `pseudoDiffOp T ψ` from `H^φ_{2,loc}(|w|)` to `L_{1,2,loc}` (`Theorem \ref{continuity
  operator}`).
* `Papers.«arxiv-2608.19717».memPhiPotentialLoc_memPsiOneTwoLoc`,
  `Papers.«arxiv-2608.19717».MemPhiPotentialLoc.weightedMixedELpNorm_pseudoDiffOp_le_of_spectral`:
  embedding `H^φ_{2,loc}(w) ⊆ H^ψ_{1,2,loc}` and weighted spectral bound under
  `IsSpectralCompatibleSymbol`.

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{continuity operator}`, `\label{20260406 10}`: `continuity_pseudoDiffOp`,
    `memPhiPotentialLoc_memPsiOneTwoLoc`,
    `MemPhiPotentialLoc.weightedMixedELpNorm_pseudoDiffOp_le_of_spectral`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

private lemma enorm_ofReal_of_nonneg'' {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma eq_of_sq_eq_ennreal'' {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  have h' : a ^ (2 : ℝ) = b ^ (2 : ℝ) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using h
  exact le_antisymm ((ENNReal.rpow_le_rpow_iff zero_lt_two).mp h'.le)
    ((ENNReal.rpow_le_rpow_iff zero_lt_two).mp h'.symm.le)

private lemma lintegral_enorm_sq_eq_eLpNorm_sq'' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

section ContinuityOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma weight_mul_norm_sq_eq {w_t : ℝ} (z φ_ξ : ℂ) :
    ENNReal.ofReal (max (w_t * ‖φ_ξ‖ ^ 2) 0) * ‖z‖ₑ ^ 2 =
      ENNReal.ofReal (max w_t 0) * ‖φ_ξ * z‖ₑ ^ 2 := by
  rcases le_or_gt w_t 0 with hw0 | hw0
  · rw [max_eq_right hw0, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hw0 (sq_nonneg _)),
      ENNReal.ofReal_zero, zero_mul, zero_mul]
  · rw [max_eq_left hw0.le, max_eq_left (mul_nonneg hw0.le (sq_nonneg _)),
      ENNReal.ofReal_mul hw0.le, mul_assoc, eNorm_mul, mul_pow,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Any `u ∈ MemPhiPotentialLoc T w φ` (`w > 0` a.e.) has `φ * ℱ[u(t, ·)] ∈ L²(E)` for a.e.
`t ∈ (0, T)`. -/
theorem MemPhiPotentialLoc.ae_memLp_two_phi_mul_fourier {T : ℝ≥0∞} {w : ℝ → ℝ} {φ : E → ℂ}
    {u : ℝ × E → ℂ} (hu : MemPhiPotentialLoc T w φ u)
    (hw_meas : AEMeasurable w (volume.restrict (IooENN T)))
    (hw_pos : ∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t)
    (hφ_meas : AEStronglyMeasurable φ volume) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ φ ξ * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume := by
  let μT := volume.restrict (IooENN T)
  have hm_prod : AEStronglyMeasurable (fun p : ℝ × E ↦ φ p.2 * sliceBochnerFourier μT u p)
      (μT.prod volume) := hφ_meas.comp_snd.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  rcases eq_or_ne T 0 with rfl | hT0
  · simp [IooENN_zero]
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN (pos_iff_ne_zero.mpr hT0)
  have hle : μT ≤ Measure.sum (fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k))) := by
    dsimp [μT]; rw [hTseq_union]; exact Measure.restrict_iUnion_le
  refine ae_mono hle (Measure.ae_sum_iff.mpr fun k ↦ ?_)
  let μT' := volume.restrict (Ioo 0 (Tseq k))
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN (hTseq_bnd k).2.le) le_rfl
  have hfin := (hu.2 (Tseq k) ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩).2.2
  have hW_m : AEMeasurable (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2) (μT'.prod volume) :=
    (hw_meas.mono_measure hμ_le).comp_fst.mul (hφ_meas.norm.comp_snd.aemeasurable.pow_const 2)
  have hF_m : AEStronglyMeasurable (sliceBochnerFourier μT u) (μT'.prod volume) :=
    (aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hsq_fin : ∫⁻ t : ℝ, ENNReal.ofReal (max (w t) 0) *
      ∫⁻ ξ : E, ‖φ ξ * sliceBochnerFourier μT u (t, ξ)‖ₑ ^ 2 ∂volume ∂μT' < ⊤ := by
    have hpow := ENNReal.pow_lt_top hfin (n := 2)
    rw [weightedMixedELpNorm_two_two_sq hW_m hF_m] at hpow
    refine hpow.trans_eq' (lintegral_congr fun t ↦ ?_)
    rw [← lintegral_const_mul' (ENNReal.ofReal (max (w t) 0)) _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun ξ ↦ by dsimp only; exact weight_mul_norm_sq_eq _ _
  have hm_int : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (max (w t) 0) *
      ∫⁻ ξ : E, ‖φ ξ * sliceBochnerFourier μT u (t, ξ)‖ₑ ^ 2 ∂volume) μT' :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((measurable_id.max measurable_const).comp_aemeasurable (hw_meas.mono_measure hμ_le))).mul
      (AEMeasurable.lintegral_prod_right'
        ((hm_prod.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2))
  filter_upwards [ae_lt_top' hm_int hsq_fin.ne, ae_mono hμ_le hw_pos,
    (hm_prod.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left] with t ht_fin hwt htm
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos zero_lt_two,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
    ← lintegral_enorm_sq_eq_eLpNorm_sq'' htm]
  have hw0 : ENNReal.ofReal (max (w t) 0) ≠ 0 := by
    rw [max_eq_left hwt.le]; exact (ENNReal.ofReal_pos.mpr hwt).ne'
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hw0] at ht_fin
  exact lt_irrefl ⊤ ht_fin

/-- Plancherel identification on `MemPhiPotentialLoc`:
`‖φ(-i∇) u‖_{L^{2,2}(w)} = ‖√w · φ · ℱ[u]‖_{L^{2,2}}`. -/
theorem MemPhiPotentialLoc.weightedMixedELpNorm_phiOp_eq {T : ℝ≥0∞} {w : ℝ → ℝ} {φ : E → ℂ}
    {u : ℝ × E → ℂ} (hu : MemPhiPotentialLoc T w φ u)
    (hw_meas : AEMeasurable w (volume.restrict (IooENN T)))
    (hw_pos : ∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t)
    (hφ_meas : AEStronglyMeasurable φ volume) {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1)
        (pseudoDiffOp T (fun p ↦ φ p.2) u) =
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
        (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2)
        (sliceBochnerFourier (volume.restrict (IooENN T)) u) := by
  let μT := volume.restrict (IooENN T); let μt := volume.restrict (Ioo 0 t)
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  have hm_op : AEStronglyMeasurable (pseudoDiffOp T (fun p ↦ φ p.2) u) (μt.prod volume) :=
    (aestronglyMeasurable_pseudoDiffOp T _ u).mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hW_m : AEMeasurable (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2) (μt.prod volume) :=
    (hw_meas.mono_measure hμ_le).comp_fst.mul (hφ_meas.norm.comp_snd.aemeasurable.pow_const 2)
  have hF_m : AEStronglyMeasurable (sliceBochnerFourier μT u) (μt.prod volume) :=
    (aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hpl := ae_mono hμ_le (eLpNorm_pseudoDiffOp_two_ae_eq hφ_meas.comp_snd
    (hu.ae_memLp_two_phi_mul_fourier hw_meas hw_pos hφ_meas))
  have hm_prod : AEStronglyMeasurable (fun p : ℝ × E ↦ φ p.2 * sliceBochnerFourier μT u p)
      (μt.prod volume) :=
    (hφ_meas.comp_snd.mul (aestronglyMeasurable_sliceBochnerFourier μT u)).mono_measure
      (Measure.prod_mono hμ_le le_rfl)
  refine eq_of_sq_eq_ennreal'' ?_
  rw [weightedMixedELpNorm_two_two_time_weight_sq (hw_meas.mono_measure hμ_le) hm_op,
    weightedMixedELpNorm_two_two_sq hW_m hF_m]
  refine lintegral_congr_ae ?_
  filter_upwards [hm_op.prodMk_left, hm_prod.prodMk_left, hpl] with s hso hsm hs_pl
  rw [lintegral_enorm_sq_eq_eLpNorm_sq'' hso, hs_pl, ← lintegral_enorm_sq_eq_eLpNorm_sq'' hsm,
    ← lintegral_const_mul' (ENNReal.ofReal (max (w s) 0)) _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ξ ↦ (weight_mul_norm_sq_eq _ _).symm

/-- **Operator continuity on weighted potential spaces**: under
`∫_0^t (essSup_ξ symbolRatioENorm φ ψ (s, ξ))^2 ‖w s‖ₑ⁻¹ ds < ∞` for all `t ∈ (0, T)`,
`pseudoDiffOp T ψ` maps `MemPhiPotentialLoc T (fun t ↦ ‖w t‖) φ` into `MemPsiOneTwoLoc T ψ`
with the quantitative `L^{1,2}` Cauchy–Schwarz bound against `φ(-i∇) u` in `L^{2,2}(‖w‖)`. -/
theorem continuity_pseudoDiffOp {T : ℝ≥0∞} {w : ℝ → ℂ} {φ : E → ℂ} {ψ : ℝ × E → ℂ}
    (hw_meas : AEMeasurable w (volume.restrict (IooENN T)))
    (hw_ne : ∀ᵐ t ∂volume.restrict (IooENN T), w t ≠ 0)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (h_cond : ∀ t : ℝ, t ∈ IooENN T →
      ∫⁻ s in Ioo 0 t,
        (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 * ‖w s‖ₑ⁻¹ ∂volume < ⊤)
    {u : ℝ × E → ℂ} (hu : MemPhiPotentialLoc T (fun t ↦ ‖w t‖) φ u) :
    MemPsiOneTwoLoc T ψ u ∧
    ∀ t : ℝ, t ∈ IooENN T →
      weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 t)) (fun _ ↦ 1) (pseudoDiffOp T ψ u) ≤
        (∫⁻ s in Ioo 0 t,
          (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 * ‖w s‖ₑ⁻¹ ∂volume) ^
            (1 / 2 : ℝ) *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ ‖w p.1‖)
            (pseudoDiffOp T (fun p ↦ φ p.2) u) := by
  let μT := volume.restrict (IooENN T)
  have hwn_meas : AEMeasurable (fun t : ℝ ↦ ‖w t‖) μT := hw_meas.norm
  have hwn_pos : ∀ᵐ t ∂μT, 0 < ‖w t‖ := hw_ne.mono fun _ h ↦ norm_pos_iff.mpr h
  let R_ess : ℝ → ℝ≥0∞ := fun s ↦ essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume
  have hR_meas : AEMeasurable R_ess μT := by
    have hR_am := aemeasurable_symbolRatioENorm (μ := μT) hφ_meas hψ_meas
    refine (Measurable.eLpNorm_prod_right (p := ⊤) (ν := volume)
      hR_am.measurable_mk).aemeasurable.congr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hR_am.ae_eq_mk] with s hs
    have hsm : AEStronglyMeasurable (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume :=
      (hR_am.measurable_mk.comp measurable_prodMk_left).aestronglyMeasurable.congr
        (EventuallyEq.symm hs)
    rw [eLpNorm_congr_ae (EventuallyEq.symm hs), eLpNorm_exponent_top hsm,
      eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]; rfl
  let F := sliceBochnerFourier μT u
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT u
  have h_bound_t : ∀ t : ℝ, t ∈ IooENN T →
      weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ ‖ψ p‖ ^ 2) F ≤
        (∫⁻ s in Ioo 0 t, R_ess s ^ 2 * ‖w s‖ₑ⁻¹ ∂volume) ^ (1 / 2 : ℝ) *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ ‖w p.1‖)
            (pseudoDiffOp T (fun p ↦ φ p.2) u) := fun t ht ↦ by
    let μt := volume.restrict (Ioo 0 t)
    have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
    have hψF_m : AEStronglyMeasurable (fun p : ℝ × E ↦ ψ p * F p) (μt.prod volume) :=
      (hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).mul
        (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl))
    have hφF_m : AEStronglyMeasurable (fun p : ℝ × E ↦ φ p.2 * F p) (μt.prod volume) :=
      (hφ_meas.comp_snd.mul hF_meas).mono_measure (Measure.prod_mono hμ_le le_rfl)
    have hcond_m : AEMeasurable (fun s ↦ R_ess s ^ 2 * ‖w s‖ₑ⁻¹) μt :=
      ((hR_meas.mono_measure hμ_le).pow_const 2).mul (hw_meas.mono_measure hμ_le).eNorm.inv
    have hae_R_fin : ∀ᵐ s ∂μt, R_ess s < ⊤ := by
      filter_upwards [ae_lt_top' hcond_m (h_cond t ht).ne, ae_mono hμ_le hw_ne] with s hs_fin _
      have hw_inv0 : ‖w s‖ₑ⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr eNorm_ne_top
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_pow (by norm_num), ENNReal.top_mul hw_inv0] at hs_fin
      exact lt_irrefl ⊤ hs_fin
    let K : ℝ → ℝ≥0∞ := fun s ↦ (∫⁻ ξ : E, ‖φ ξ * F (s, ξ)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
    have h_inner_eq : weightedMixedELpNorm 2 1 μt (fun p : ℝ × E ↦ ‖ψ p‖ ^ 2) F =
        ∫⁻ s in Ioo 0 t, (∫⁻ ξ : E, ‖ψ (s, ξ) * F (s, ξ)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) ∂volume := by
      rw [← weightedMixedELpNorm_two_one_eq (u := fun p ↦ ψ p * F p) hψF_m,
        weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top
          ((hψ_meas.norm.aemeasurable.pow_const 2).mono_measure (Measure.prod_mono hμ_le le_rfl))
          (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)),
        weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top aemeasurable_const
          hψF_m]
      refine eLpNorm_congr_ae (.of_forall fun s ↦ eLpNorm_congr_ae (.of_forall fun ξ ↦ ?_))
      dsimp only
      rw [max_eq_left (sq_nonneg _), max_eq_left zero_le_one, ENNReal.ofReal_one, ENNReal.one_rpow,
        one_mul, ENNReal.toReal_ofNat, one_div,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.rpow_natCast ‖ψ (s, ξ)‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one, ofReal_norm, eNorm_mul]
    have h_pt_s : ∀ᵐ s ∂μt,
        (∫⁻ ξ : E, ‖ψ (s, ξ) * F (s, ξ)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤ R_ess s * K s := by
      filter_upwards [hae_R_fin] with s hsR
      have hsq : ∫⁻ ξ : E, ‖ψ (s, ξ) * F (s, ξ)‖ₑ ^ 2 ∂volume ≤
          R_ess s ^ 2 * ∫⁻ ξ : E, ‖φ ξ * F (s, ξ)‖ₑ ^ 2 ∂volume := by
        rw [← lintegral_const_mul' (R_ess s ^ 2) _ (ENNReal.pow_lt_top hsR).ne]
        refine lintegral_mono_ae ((ae_le_essSup (f := fun ξ ↦ symbolRatioENorm φ ψ (s, ξ))).mono
          fun ξ hξ ↦ ?_)
        have hle_mul : ‖ψ (s, ξ)‖ₑ ≤ ‖φ ξ‖ₑ * R_ess s := by
          rw [mul_comm]
          exact (enorm_le_mul_enorm_of_symbolRatioENorm_ne_top (hξ.trans_lt hsR).ne).trans
            (mul_le_mul_of_nonneg_right hξ bot_le)
        rw [eNorm_mul, eNorm_mul, mul_pow, mul_pow, ← mul_assoc, mul_comm (R_ess s ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        calc ‖ψ (s, ξ)‖ₑ ^ 2 ≤ (‖φ ξ‖ₑ * R_ess s) ^ 2 := pow_le_pow_left₀ bot_le hle_mul 2
          _ = ‖φ ξ‖ₑ ^ 2 * R_ess s ^ 2 := by ring
      have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast _ 2,
        ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
        ENNReal.rpow_one] at hr
    have h_cs : ∫⁻ s in Ioo 0 t, R_ess s * K s ∂volume ≤
        (∫⁻ s in Ioo 0 t, R_ess s ^ 2 * ‖w s‖ₑ⁻¹ ∂volume) ^ (1 / 2 : ℝ) *
          (∫⁻ s in Ioo 0 t, ‖w s‖ₑ * ∫⁻ ξ : E, ‖φ ξ * F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume) ^
            (1 / 2 : ℝ) := by
      let f₁ : ℝ → ℝ≥0∞ := fun s ↦ R_ess s * (‖w s‖ₑ⁻¹) ^ (1 / 2 : ℝ)
      let f₂ : ℝ → ℝ≥0∞ := fun s ↦ ‖w s‖ₑ ^ (1 / 2 : ℝ) * K s
      have heq_prod : (fun s ↦ R_ess s * K s) =ᵐ[μt] fun s ↦ f₁ s * f₂ s := by
        filter_upwards [ae_mono hμ_le hw_ne] with s hws; dsimp only [f₁, f₂]
        rw [mul_assoc, ← mul_assoc ((‖w s‖ₑ⁻¹) ^ (1 / 2 : ℝ)),
          ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.inv_mul_cancel (eNorm_ne_zero.mpr hws) eNorm_ne_top, ENNReal.one_rpow, one_mul]
      have hI1 : ∫⁻ s, f₁ s ^ (2 : ℝ) ∂μt =
          ∫⁻ s in Ioo 0 t, R_ess s ^ 2 * ‖w s‖ₑ⁻¹ ∂volume := lintegral_congr fun s ↦ by
        dsimp only [f₁]
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast]
      have hI2 : ∫⁻ s, f₂ s ^ (2 : ℝ) ∂μt =
          ∫⁻ s in Ioo 0 t, ‖w s‖ₑ * ∫⁻ ξ : E, ‖φ ξ * F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume :=
        lintegral_congr fun s ↦ by
          dsimp only [f₂, K]
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
      have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
      have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hhc (f := f₁) (g := f₂)
        ((hR_meas.mono_measure hμ_le).mul ((hw_meas.mono_measure hμ_le).eNorm.inv.pow_const _))
        (((hw_meas.mono_measure hμ_le).eNorm.pow_const _).mul
          ((AEMeasurable.lintegral_prod_right' (hφF_m.eNorm.pow_const 2)).pow_const _))
      dsimp only [Pi.mul_apply] at hle
      rw [hI1, hI2] at hle
      exact (lintegral_congr_ae heq_prod).trans_le hle
    have h_rhs_eq : (∫⁻ s in Ioo 0 t, ‖w s‖ₑ * ∫⁻ ξ : E, ‖φ ξ * F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume) ^
          (1 / 2 : ℝ) =
        weightedMixedELpNorm 2 2 μt (fun p : ℝ × E ↦ ‖w p.1‖)
          (pseudoDiffOp T (fun p ↦ φ p.2) u) := by
      have hW_m : AEMeasurable (fun p : ℝ × E ↦ ‖w p.1‖ * ‖φ p.2‖ ^ 2) (μt.prod volume) :=
        (hwn_meas.mono_measure hμ_le).comp_fst.mul (hφ_meas.norm.comp_snd.aemeasurable.pow_const 2)
      have hsq : weightedMixedELpNorm 2 2 μt (fun p : ℝ × E ↦ ‖w p.1‖)
            (pseudoDiffOp T (fun p ↦ φ p.2) u) ^ 2 =
          ∫⁻ s in Ioo 0 t, ‖w s‖ₑ * ∫⁻ ξ : E, ‖φ ξ * F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [hu.weightedMixedELpNorm_phiOp_eq hwn_meas hwn_pos hφ_meas ht,
          weightedMixedELpNorm_two_two_sq hW_m
            (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl))]
        refine lintegral_congr fun s ↦ ?_
        rw [← lintegral_const_mul' ‖w s‖ₑ _ eNorm_ne_top]
        refine lintegral_congr fun ξ ↦ ?_; dsimp only
        rw [show ‖w s‖ₑ = ENNReal.ofReal (max ‖w s‖ 0) by
          rw [max_eq_left (norm_nonneg (w s)), ofReal_norm]]
        exact weight_mul_norm_sq_eq _ _
      rw [← hsq, ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
        mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    rw [h_inner_eq]; exact (lintegral_mono_ae h_pt_s).trans (h_cs.trans_eq (by rw [h_rhs_eq]))
  have hpsi_mem : MemPsiOneTwoLoc T ψ u := fun t ht ↦ by
    refine ⟨(hu.1 t ht).1, ae_mono (Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl)
      hu.ae_memLp_two_IooENN, ?_⟩
    have hfin2 : weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ ‖w p.1‖)
        (pseudoDiffOp T (fun p ↦ φ p.2) u) < ⊤ := by
      rw [hu.weightedMixedELpNorm_phiOp_eq hwn_meas hwn_pos hφ_meas ht]; exact (hu.2 t ht).2.2
    exact (h_bound_t t ht).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (h_cond t ht).ne) hfin2)
  refine ⟨hpsi_mem, fun t ht ↦ ?_⟩
  rw [hpsi_mem.weightedMixedELpNorm_pseudoDiffOp_eq hψ_meas ht]; exact h_bound_t t ht

private lemma memPhiPotentialLoc_abs_of_pos {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) {φ : E → ℂ} {u : ℝ × E → ℂ}
    (hu : MemPhiPotentialLoc T w φ u) :
    MemPhiPotentialLoc T (fun s ↦ ‖(w s : ℂ)‖) φ u := by
  have heq_t : ∀ t ∈ IooENN T,
      (fun p : ℝ × E ↦ ‖(w p.1 : ℂ)‖) =ᵐ[(volume.restrict (Ioo 0 t)).prod volume]
        fun p : ℝ × E ↦ w p.1 := fun t ht ↦
    (Measure.quasiMeasurePreserving_fst.ae (ae_mono
      (Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl) hw.ae_pos)).mono fun p hp ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine ⟨fun t ht ↦ ⟨(hu.1 t ht).1, ?_⟩, fun t ht ↦ ⟨(hu.2 t ht).1, (hu.2 t ht).2.1, ?_⟩⟩
  · rw [weightedMixedELpNorm_congr_weight_ae (heq_t t ht)]; exact (hu.1 t ht).2
  · have heq_φ : (fun p : ℝ × E ↦ ‖(w p.1 : ℂ)‖ * ‖φ p.2‖ ^ 2) =ᵐ[
        (volume.restrict (Ioo 0 t)).prod volume] fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2 :=
      (heq_t t ht).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [weightedMixedELpNorm_congr_weight_ae heq_φ]; exact (hu.2 t ht).2.2

private lemma spectral_cond_enorm {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    {t : ℝ} (ht : t ∈ IooENN T) :
    ∫⁻ s in Ioo 0 t,
      (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 * ‖(w s : ℂ)‖ₑ⁻¹ ∂volume =
    ∫⁻ s in Ioo 0 t, (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
      (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume :=
  lintegral_congr_ae (Filter.Eventually.mono (ae_mono
    (Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl) hw.ae_pos) fun s hs ↦ by
      dsimp only; rw [enorm_ofReal_of_nonneg'' hs.le, max_eq_left hs.le])

/-- **Spectral operator embedding**: for a quasi-decreasing positive weight `w` and a
spectral-compatible pair `(ψ, φ)` (`IsSpectralCompatibleSymbol T w ψ φ`), every function in
`MemPhiPotentialLoc T w φ` belongs to `MemPsiOneTwoLoc T ψ`. -/
theorem memPhiPotentialLoc_memPsiOneTwoLoc {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_spec : IsSpectralCompatibleSymbol T w ψ φ)
    {u : ℝ × E → ℂ} (hu : MemPhiPotentialLoc T w φ u) :
    MemPsiOneTwoLoc T ψ u :=
  (continuity_pseudoDiffOp (Complex.continuous_ofReal.measurable.comp_aemeasurable hw.aemeasurable)
    (hw.ae_pos.mono fun _ h ↦ Complex.ofReal_ne_zero.mpr h.ne') hφ_meas hψ_meas
    (fun t ht ↦ (hψ_spec.2 t ht).trans_eq' (spectral_cond_enorm hw ht).symm)
    (memPhiPotentialLoc_abs_of_pos hw hu)).1

/-- Quantitative `L^{1,2}` estimate for `pseudoDiffOp T ψ u` under `IsQuasiDecreasingWeight` and
`IsSpectralCompatibleSymbol`. -/
theorem MemPhiPotentialLoc.weightedMixedELpNorm_pseudoDiffOp_le_of_spectral {T : ℝ≥0∞}
    {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_spec : IsSpectralCompatibleSymbol T w ψ φ)
    {u : ℝ × E → ℂ} (hu : MemPhiPotentialLoc T w φ u) {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 t)) (fun _ ↦ 1) (pseudoDiffOp T ψ u) ≤
      (∫⁻ s in Ioo 0 t, (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
        (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume) ^ (1 / 2 : ℝ) *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1)
          (pseudoDiffOp T (fun p ↦ φ p.2) u) := by
  have hle := (continuity_pseudoDiffOp (w := fun s ↦ (w s : ℂ))
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hw.aemeasurable)
    (hw.ae_pos.mono fun _ h ↦ Complex.ofReal_ne_zero.mpr h.ne') hφ_meas hψ_meas
    (fun t' ht' ↦ (hψ_spec.2 t' ht').trans_eq' (spectral_cond_enorm hw ht').symm)
    (memPhiPotentialLoc_abs_of_pos hw hu)).2 t ht
  have heq_w : (fun p : ℝ × E ↦ ‖(w p.1 : ℂ)‖) =ᵐ[(volume.restrict (Ioo 0 t)).prod volume]
      fun p : ℝ × E ↦ w p.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_mono (Measure.restrict_mono
      (Ioo_subset_IooENN ht.2.le) le_rfl) hw.ae_pos)).mono fun p hp ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  rwa [spectral_cond_enorm hw ht, weightedMixedELpNorm_congr_weight_ae heq_w] at hle

end ContinuityOperator

end Papers.arxiv_2608_19717
