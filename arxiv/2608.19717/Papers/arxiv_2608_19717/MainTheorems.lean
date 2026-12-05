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

public import Papers.arxiv_2608_19717.StrongRegularity

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Spatial Fourier Weak and Spectral-Limit Main Theorems for `arXiv:2608.19717v1`

Formalizes the spatial Fourier weak and spectral-limit main well-posedness theorems in Sections 3
and 8 of `arXiv:2608.19717v1` (`main.tex` lines 781–842 and
2112–2287):
1. `mainThm2` (`Theorem \ref{main thm 2}`): spatial Fourier weak well-posedness under
   `Assumption \ref{main as}` (`IsEllipticSymbol`) and `Assumption \ref{main as 3}`
   (`IsWeightCompatibleLocallyIntegrableSymbol`), proving uniqueness among spatial Fourier weak
   solutions in `L_{2,loc}(w/t²)` (generalizing `L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²)`).
2. `mainThm` (`Theorem \ref{main thm}`): spectral-limit well-posedness under
   `Assumption \ref{main as}` and `Assumption \ref{main as 2}`
   (`IsInteriorTimeLocallyIntegrableSymbol`).

See `MainStrongWellPosedness.lean` for `mainThm3` (`Theorem \ref{main thm 3}`).

## Main declarations

* `Papers.«arxiv-2608.19717».mainThm2`: spatial Fourier weak well-posedness
  (`Theorem \ref{main thm 2}`).
* `Papers.«arxiv-2608.19717».mainThm`: spectral-limit well-posedness (`Theorem \ref{main thm}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{main thm 2}`: `mainThm2`.
  * `\label{main thm}`: `mainThm`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lt_top_of_sq_lt_top''' {a : ℝ≥0∞} (h : a ^ 2 < ⊤) : a < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop; simp [htop] at h

private lemma rpow_half_sq''' (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]

private lemma ae_swap_prod_of_ae_prod''' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {P : α × β → Prop}
    (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma lintegral_enorm_sq_eq_eLpNorm_sq''' {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

private lemma measure_IooENN_le_sum''' {T : ℝ≥0∞} (hT : 0 < T) :
    ∃ Tseq : ℕ → ℝ, (∀ k, Tseq k ∈ IooENN T) ∧
      volume.restrict (IooENN T) ≤ Measure.sum fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k)) := by
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  exact ⟨Tseq, fun k ↦ ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩, by
    rw [hTseq_union]; exact Measure.restrict_iUnion_le⟩

private lemma setLIntegral_le_sqrt_mul_lintegral_sq''' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) :
    ∫⁻ x in S, g x ∂μ ≤ (μ S) ^ (1 / 2 : ℝ) * (∫⁻ x in S, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (f := fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict S) hhc
    measurable_const.aemeasurable hg
  simpa only [Pi.mul_apply, one_mul, one_div, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] using hh

private lemma lintegral_Ioo_sq_le_of_sq''' (t : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo 0 t, g s ∂volume) ^ 2 ≤
      ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, g s ^ 2 ∂volume := by
  have hrpow := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioo 0 t)) (u := g) one_le_two
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hrpow
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using hrpow

private lemma isSourceCompatibleSymbol_of_weightCompatible {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {ψ f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_compat : IsWeightCompatibleLocallyIntegrableSymbol T w ψ) :
    IsSourceCompatibleSymbol T ψ f := by
  intro R hR t ht
  let μT := volume.restrict (IooENN T)
  let μt := volume.restrict (Ioo 0 t)
  let B := Metric.ball (0 : E) R
  let μB : Measure E := volume.restrict B
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  let F := sliceBochnerFourier μT f
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT f
  let ψ₀ := (hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).mk ψ
  let F₀ := (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).mk F
  let w₀ := (hw.aemeasurable.mono_measure hμ_le).mk w
  have hψ₀_m : Measurable ψ₀ :=
    (hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).stronglyMeasurable_mk.measurable
  have hF₀_m : Measurable F₀ :=
    (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).stronglyMeasurable_mk.measurable
  have hw₀_m : Measurable w₀ := (hw.aemeasurable.mono_measure hμ_le).measurable_mk
  have hψ_ae : ψ =ᵐ[μt.prod volume] ψ₀ :=
    (hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).ae_eq_mk
  have hF_ae : F =ᵐ[μt.prod volume] F₀ :=
    (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).ae_eq_mk
  have hw_ae : w =ᵐ[μt] w₀ := (hw.aemeasurable.mono_measure hμ_le).ae_eq_mk
  let I₀ : ℝ × E → ℝ≥0∞ := fun p ↦ ∫⁻ s in Ioo 0 p.1, ‖F₀ (s, p.2)‖ₑ ∂volume
  have hI₀_m : Measurable I₀ := by
    let K : (ℝ × E) × ℝ → ℝ≥0∞ := fun q ↦
      {q' : (ℝ × E) × ℝ | q'.2 < q'.1.1 ∧ 0 < q'.2}.indicator (fun q' ↦ ‖F₀ (q'.2, q'.1.2)‖ₑ) q
    have hK_m : Measurable K :=
      ((hF₀_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).eNorm).indicator
        ((measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
          (measurableSet_lt measurable_const measurable_snd))
    have heq : I₀ = fun p ↦ ∫⁻ s : ℝ, K (p, s) ∂volume := by
      ext ⟨ρ, ξ⟩
      dsimp only [I₀, K]
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo 0 ρ
      · have hs' : s < ρ ∧ 0 < s := ⟨hs.2, hs.1⟩
        simp [hs, hs']
      · have hs' : ¬ (s < ρ ∧ 0 < s) := fun h ↦ hs ⟨h.2, h.1⟩
        simp [hs, hs']
    rw [heq]
    exact hK_m.lintegral_prod_right'
  have hswap_F : ∀ᵐ ξ : E ∂volume, ∀ᵐ s ∂μt, ‖F (s, ξ)‖ₑ = ‖F₀ (s, ξ)‖ₑ :=
    (ae_swap_prod_of_ae_prod''' hF_ae).mono fun _ hξ ↦ hξ.mono fun _ hs ↦ congrArg eNorm hs
  have hswap_ψ : ∀ᵐ ξ : E ∂μB, ∀ᵐ ρ ∂μt, ‖ψ (ρ, ξ)‖ₑ = ‖ψ₀ (ρ, ξ)‖ₑ :=
    (ae_swap_prod_of_ae_prod''' (ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
      hψ_ae)).mono fun _ hξ ↦ hξ.mono fun _ hρ ↦ congrArg eNorm hρ
  have h_eq_₀ : ∫⁻ ξ in B, ∫⁻ ρ in Ioo 0 t, ‖ψ (ρ, ξ)‖ₑ *
        ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume ∂volume ∂volume =
      ∫⁻ ξ in B, ∫⁻ ρ in Ioo 0 t, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) ∂volume ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono Measure.restrict_le_self hswap_F, hswap_ψ] with ξ hξ_F hξ_ψ
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hξ_ψ] with ρ hρ hρ_ψ
    have hsub_ρ : volume.restrict (Ioo 0 ρ) ≤ μt :=
      Measure.restrict_mono (Ioo_subset_Ioo_right hρ.2.le) le_rfl
    rw [hρ_ψ]
    exact congrArg (‖ψ₀ (ρ, ξ)‖ₑ * ·) (lintegral_congr_ae (ae_mono hsub_ρ hξ_F))
  have h_swap_0 : ∫⁻ ξ in B, ∫⁻ ρ in Ioo 0 t, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) ∂volume ∂volume =
      ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) ∂volume ∂volume := by
    refine lintegral_lintegral_swap ?_
    exact ((hψ₀_m.comp (measurable_snd.prodMk measurable_fst)).eNorm.mul
      (hI₀_m.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
  let A : ℝ → ℝ≥0∞ := fun ρ ↦
    (∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ ^ 2 *
      (ENNReal.ofReal (ρ ^ 2) / ENNReal.ofReal (max (w₀ ρ) 0)) ∂volume) ^ (1 / 2 : ℝ)
  let G : ℝ → ℝ≥0∞ := fun s ↦
    (ENNReal.ofReal (max (w₀ s) 0) * ∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
  have hA_m : Measurable A :=
    (Measurable.lintegral_prod_right' (ν := μB) ((hψ₀_m.eNorm.pow_const 2).mul
      (((ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).div
        (ENNReal.measurable_ofReal.comp (hw₀_m.max measurable_const))).comp
          measurable_fst))).pow_const (1 / 2 : ℝ)
  have hG_m : Measurable G := by
    refine ((ENNReal.measurable_ofReal.comp (hw₀_m.max measurable_const)).mul
      (Measurable.lintegral_prod_right' (ν := (volume : Measure E))
        (hF₀_m.eNorm.pow_const 2))).pow_const _
  have hw_le_swap : ∀ᵐ ρ ∂μt, ∀ᵐ s ∂μt, s < ρ → w₀ ρ ≤ Nw * w₀ s := by
    have h1 := ae_swap_prod_of_ae_prod'''
      (ae_mono (Measure.prod_mono hμ_le hμ_le) hw.ae_le_mul)
    filter_upwards [hw_ae, h1] with ρ hρ_w hρ_ae
    filter_upwards [hw_ae, hρ_ae] with s hs_w hs_ae hlt
    rw [← hρ_w, ← hs_w]
    exact hs_ae hlt
  have hw_pos_t : ∀ᵐ t' ∂μt, 0 < w₀ t' := by
    filter_upwards [hw_ae, ae_mono hμ_le hw.ae_pos] with t' h1 h2; rwa [← h1]
  have h_row_bd : ∀ᵐ ρ ∂μt,
      ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) ∂volume ≤
        ENNReal.ofReal Nw ^ (1 / 2 : ℝ) *
          (A ρ * ((ENNReal.ofReal ρ)⁻¹ * ∫⁻ s in Ioo 0 ρ, G s ∂volume)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_pos_t, hw_le_swap] with
      ρ hρ hwρ_pos hρ_swap
    have hsub_ρ : volume.restrict (Ioo 0 ρ) ≤ μt :=
      Measure.restrict_mono (Ioo_subset_Ioo_right hρ.2.le) le_rfl
    have h_inner_eq : ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) ∂volume =
        ∫⁻ s in Ioo 0 ρ, ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * ‖F₀ (s, ξ)‖ₑ ∂volume ∂volume := by
      have h_pull : ∀ ξ : E, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) =
          ∫⁻ s in Ioo 0 ρ, ‖ψ₀ (ρ, ξ)‖ₑ * ‖F₀ (s, ξ)‖ₑ ∂volume := fun ξ ↦ by
        dsimp only [I₀]
        have hm_s : Measurable fun s : ℝ ↦ ‖F₀ (s, ξ)‖ₑ :=
          (hF₀_m.comp measurable_prodMk_right).eNorm
        rw [← lintegral_const_mul _ hm_s]
      simp_rw [h_pull]
      refine (lintegral_lintegral_swap ?_).symm
      exact (((hψ₀_m.comp (measurable_const.prodMk measurable_snd)).eNorm).mul
        ((hF₀_m.comp (measurable_fst.prodMk measurable_snd)).eNorm)).aemeasurable
    rw [h_inner_eq]
    have hcs_s : ∀ᵐ s ∂volume.restrict (Ioo 0 ρ),
        ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * ‖F₀ (s, ξ)‖ₑ ∂volume ≤
          ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * (A ρ * ((ENNReal.ofReal ρ)⁻¹ * G s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub_ρ hw_pos_t,
        ae_mono hsub_ρ hρ_swap] with s hs hws_pos hs_le
      have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
      have h_hol := ENNReal.lintegral_mul_le_Lp_mul_Lq μB hhc
        (f := fun ξ ↦ ‖ψ₀ (ρ, ξ)‖ₑ) (g := fun ξ ↦ ‖F₀ (s, ξ)‖ₑ)
        (hψ₀_m.comp measurable_prodMk_left).eNorm.aemeasurable
        (hF₀_m.comp measurable_prodMk_left).eNorm.aemeasurable
      dsimp only [Pi.mul_apply] at h_hol
      simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, one_div] at h_hol
      have hψ_fac : (∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) =
          ENNReal.ofReal (w₀ ρ) ^ (1 / 2 : ℝ) * (ENNReal.ofReal ρ)⁻¹ * A ρ := by
        have h_c_ne : ENNReal.ofReal (w₀ ρ) / ENNReal.ofReal (ρ ^ 2) ≠ ⊤ :=
          ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hρ.1)).ne'
        have h_eq1 : ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ ^ 2 ∂volume =
            (ENNReal.ofReal (w₀ ρ) / ENNReal.ofReal (ρ ^ 2)) *
              ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ ^ 2 *
                (ENNReal.ofReal (ρ ^ 2) / ENNReal.ofReal (max (w₀ ρ) 0)) ∂volume := by
          rw [← lintegral_const_mul' _ _ h_c_ne]
          refine lintegral_congr fun ξ ↦ ?_
          rw [max_eq_left hwρ_pos.le, ← mul_assoc, mul_comm _ (‖ψ₀ (ρ, ξ)‖ₑ ^ 2), mul_assoc]
          have h_inv : (ENNReal.ofReal (w₀ ρ) / ENNReal.ofReal (ρ ^ 2)) *
              (ENNReal.ofReal (ρ ^ 2) / ENNReal.ofReal (w₀ ρ)) = 1 := by
            rw [ENNReal.div_mul_div_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hρ.1)).ne'
                ENNReal.ofReal_ne_top,
              ENNReal.div_self (ENNReal.ofReal_pos.mpr hwρ_pos).ne' ENNReal.ofReal_ne_top]
          rw [h_inv, mul_one]
        rw [h_eq1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        conv_lhs =>
          lhs; rhs
          rw [ENNReal.ofReal_pow hρ.1.le, ← ENNReal.rpow_natCast (ENNReal.ofReal ρ) 2,
            Nat.cast_ofNat, ENNReal.inv_rpow, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
            ENNReal.rpow_one]
        dsimp only [A]
        rw [one_div]
      have hF_fac : (∫⁻ ξ in B, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) ≤
          (∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      have hw_rpow : ENNReal.ofReal (w₀ ρ) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * ENNReal.ofReal (max (w₀ s) 0) ^ (1 / 2 : ℝ) := by
        rw [max_eq_left hws_pos.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_mul hw.pos.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hs_le hs.2)) (by positivity)
      calc ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * ‖F₀ (s, ξ)‖ₑ ∂volume
          ≤ (ENNReal.ofReal (w₀ ρ) ^ (1 / 2 : ℝ) * (ENNReal.ofReal ρ)⁻¹ * A ρ) *
              (∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) :=
            h_hol.trans (mul_le_mul hψ_fac.le hF_fac bot_le bot_le)
        _ ≤ ((ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * ENNReal.ofReal (max (w₀ s) 0) ^ (1 / 2 : ℝ)) *
              (ENNReal.ofReal ρ)⁻¹ * A ρ) *
              (∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) := by
            gcongr
        _ = ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * (A ρ * ((ENNReal.ofReal ρ)⁻¹ *
              (ENNReal.ofReal (max (w₀ s) 0) ^ (1 / 2 : ℝ) *
                (∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ)))) := by ring
        _ = ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * (A ρ * ((ENNReal.ofReal ρ)⁻¹ * G s)) := by
            congr 3; dsimp only [G]
            rw [← one_div, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have h_pull_eq : (fun s : ℝ ↦ ENNReal.ofReal Nw ^ (1 / 2 : ℝ) *
          (A ρ * ((ENNReal.ofReal ρ)⁻¹ * G s))) =
        fun s : ℝ ↦ (ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * (A ρ * (ENNReal.ofReal ρ)⁻¹)) * G s :=
      funext fun s ↦ by ring
    refine (lintegral_mono_ae hcs_s).trans_eq ?_
    rw [h_pull_eq, lintegral_const_mul _ hG_m]; ring
  have hψ_ae_slice : ∀ᵐ ρ ∂μt, ∀ᵐ ξ ∂μB, ‖ψ (ρ, ξ)‖ₑ = ‖ψ₀ (ρ, ξ)‖ₑ :=
    (Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
      hψ_ae)).mono fun _ hρ ↦ hρ.mono fun _ hξ ↦ congrArg eNorm hξ
  have hA_sq_eq : ∫⁻ ρ in Ioo 0 t, A ρ ^ (2 : ℝ) ∂volume =
      ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ in B,
        ‖ψ (ρ, ξ)‖ₑ ^ 2 * (ENNReal.ofReal (ρ ^ 2) / ENNReal.ofReal (max (w ρ) 0)) ∂volume
        ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hw_ae, hψ_ae_slice] with ρ hρ_w hρ_ψ
    dsimp only [A]
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ← hρ_w]
    exact lintegral_congr_ae (hρ_ψ.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hA_sq_fin : ∫⁻ ρ in Ioo 0 t, A ρ ^ (2 : ℝ) ∂volume < ⊤ := by
    rw [hA_sq_eq]
    exact (lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ le_add_self).trans_lt (hψ_compat t ht R hR)
  have hG_sq_eq : ∫⁻ s in Ioo 0 t, G s ^ 2 ∂volume =
      weightedMixedELpNorm 2 2 μt (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
    rw [weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le)
      (hf_w t ht).1]
    refine lintegral_congr_ae ?_
    filter_upwards [hw_ae, Measure.ae_ae_of_ae_prod hF_ae,
      ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hf_loc.aestronglyMeasurable_IooENN
        (hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
          (.of_forall fun _ ↦ zero_lt_one))),
      (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
      (hf_w t ht).1.prodMk_left] with s hs_w hs_F hs_pl hFs_m hfs_m
    dsimp only [G]
    rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ← hs_w]
    congr 1
    have hF0_eq : ∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume = ∫⁻ ξ : E, ‖F (s, ξ)‖ₑ ^ 2 ∂volume :=
      lintegral_congr_ae (Filter.Eventually.mono hs_F fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [hF0_eq, lintegral_enorm_sq_eq_eLpNorm_sq''' hFs_m, hs_pl,
      ← lintegral_enorm_sq_eq_eLpNorm_sq''' hfs_m]
  let IG : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ s in Ioo 0 ρ, G s ∂volume
  have hIG_m : Measurable IG := by
    let KG : ℝ × ℝ → ℝ≥0∞ := fun q ↦
      {q' : ℝ × ℝ | 0 < q'.2 ∧ q'.2 < q'.1}.indicator (fun q' ↦ G q'.2) q
    have hKG_m : Measurable KG :=
      (hG_m.comp measurable_snd).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    have heq : IG = fun ρ ↦ ∫⁻ s : ℝ, KG (ρ, s) ∂volume := by
      ext ρ; dsimp only [IG, KG]; rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo 0 ρ
      · simp [hs, hs.1, hs.2]
      · have hs' : ¬ (0 < s ∧ s < ρ) := fun h ↦ hs ⟨h.1, h.2⟩
        simp [hs, hs']
    rw [heq]; exact hKG_m.lintegral_prod_right' (ν := volume)
  let J : ℝ → ℝ≥0∞ := fun ρ ↦ (ENNReal.ofReal ρ)⁻¹ * IG ρ
  have hJ_m : Measurable J := ENNReal.measurable_ofReal.inv.mul hIG_m
  have hJ_sq_le : ∫⁻ ρ in Ioo 0 t, J ρ ^ (2 : ℝ) ∂volume ≤
      4 * weightedMixedELpNorm 2 2 μt (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
    have h_eq_J : ∫⁻ ρ in Ioo 0 t, J ρ ^ (2 : ℝ) ∂volume =
        ∫⁻ ρ in Ioo 0 t, ENNReal.ofReal (ρ ^ 2)⁻¹ * (∫⁻ s in Ioo 0 ρ, G s ∂volume) ^ 2
          ∂volume := by
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ ?_)
      dsimp only [J, IG]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, mul_pow,
        ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hρ.1), ENNReal.ofReal_pow hρ.1.le,
        ENNReal.inv_pow]
    rw [h_eq_J, ← hG_sq_eq]
    exact lintegral_inv_sq_mul_setLIntegral_Ioo_sq_le hG_m
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hhc hA_m.aemeasurable hJ_m.aemeasurable
  dsimp only [Pi.mul_apply] at hCS
  have h_fin : ∫⁻ ρ in Ioo 0 t, A ρ * J ρ ∂volume < ⊤ :=
    hCS.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_sq_fin.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hJ_sq_le.trans_lt
        (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top (hf_w t ht).2))).ne))
  rw [h_eq_₀, h_swap_0]
  calc ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ in B, ‖ψ₀ (ρ, ξ)‖ₑ * I₀ (ρ, ξ) ∂volume ∂volume
      ≤ ∫⁻ ρ in Ioo 0 t, ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * (A ρ * J ρ) ∂volume :=
        lintegral_mono_ae h_row_bd
    _ = ENNReal.ofReal Nw ^ (1 / 2 : ℝ) * ∫⁻ ρ in Ioo 0 t, A ρ * J ρ ∂volume :=
        lintegral_const_mul _ (hA_m.mul hJ_m)
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) h_fin

private lemma isSolutionSymbolIntegrable_of_weightCompatible {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {ψ v : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_compat : IsWeightCompatibleLocallyIntegrableSymbol T w ψ)
    (hv_div : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) v) :
    IsSolutionSymbolIntegrable T ψ v := by
  intro R hR t ht
  let μT := volume.restrict (IooENN T)
  let μt := volume.restrict (Ioo 0 t)
  let B := Metric.ball (0 : E) R
  let μB : Measure E := volume.restrict B
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  have hv_w := memWeightedMixedLpLoc_time_weight_of_div_sq hw.aemeasurable hv_div
  have hv_loc := memWeightedMixedLpLoc_one_of_weight hw hv_w
  let F := sliceBochnerFourier μT v
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT v
  have hF_B : AEStronglyMeasurable F (μt.prod μB) :=
    hF_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)
  have hψ_B : AEStronglyMeasurable ψ (μt.prod μB) :=
    hψ_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)
  have hw_fst : AEMeasurable (fun p : ℝ × E ↦ w p.1) (μt.prod μB) :=
    (hw.aemeasurable.mono_measure hμ_le).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  let f₁ : ℝ × E → ℝ≥0∞ := fun p ↦
    ‖ψ p‖ₑ * (ENNReal.ofReal (p.1 ^ 2) / ENNReal.ofReal (max (w p.1) 0)) ^ (1 / 2 : ℝ)
  let f₂ : ℝ × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (max (w p.1 / p.1 ^ 2) 0) ^ (1 / 2 : ℝ) * ‖F p‖ₑ
  have hf₁_am : AEMeasurable f₁ (μt.prod μB) :=
    hψ_B.eNorm.mul (((ENNReal.measurable_ofReal.comp
      (measurable_fst.pow_const 2)).aemeasurable.div
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_id.max measurable_const).comp_aemeasurable hw_fst))).pow_const _)
  have hf₂_am : AEMeasurable f₂ (μt.prod μB) :=
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((measurable_id.max measurable_const).comp_aemeasurable
        (hw_fst.div (measurable_fst.pow_const 2).aemeasurable))).pow_const _).mul hF_B.eNorm
  have hprod_eq : (fun p : ℝ × E ↦ ‖ψ p‖ₑ * ‖F p‖ₑ) =ᵐ[μt.prod μB] fun p ↦ f₁ p * f₂ p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μB)).ae
        (ae_restrict_mem measurableSet_Ioo),
      (Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μB)).ae (ae_mono hμ_le hw.ae_pos)] with
      p hp hwp
    dsimp only [f₁, f₂]
    rw [mul_assoc, ← mul_assoc (_ ^ (1 / 2 : ℝ)), ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      max_eq_left hwp.le, max_eq_left (div_nonneg hwp.le (sq_nonneg p.1)),
      ENNReal.ofReal_div_of_pos (sq_pos_of_pos hp.1),
      ENNReal.div_mul_div_cancel (ENNReal.ofReal_pos.mpr hwp).ne' ENNReal.ofReal_ne_top,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp.1)).ne' ENNReal.ofReal_ne_top,
      ENNReal.one_rpow, one_mul]
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (μt.prod μB) hhc hf₁_am hf₂_am
  have hI1 : ∫⁻ p : ℝ × E, f₁ p ^ (2 : ℝ) ∂(μt.prod μB) < ⊤ := by
    rw [lintegral_prod _ (hf₁_am.pow_const 2)]
    refine (lintegral_mono fun s ↦ lintegral_mono fun ξ ↦ ?_).trans_lt (hψ_compat t ht R hR)
    dsimp only [f₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ← ENNReal.rpow_natCast (‖ψ (s, ξ)‖ₑ) 2, Nat.cast_ofNat]
    exact le_add_self
  have hI2 : ∫⁻ p : ℝ × E, f₂ p ^ (2 : ℝ) ∂(μt.prod μB) < ⊤ := by
    have hm_vol : AEMeasurable (fun p : ℝ × E ↦ f₂ p ^ (2 : ℝ)) (μt.prod volume) :=
      (((ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_id.max measurable_const).comp_aemeasurable
          (((hw.aemeasurable.mono_measure hμ_le).comp_fst).div
            (measurable_fst.pow_const 2).aemeasurable))).pow_const _).mul
        (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm).pow_const 2
    have hle_vol := lintegral_mono' (μ := μt.prod μB) (ν := μt.prod volume)
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
      (le_refl fun p : ℝ × E ↦ f₂ p ^ (2 : ℝ))
    refine hle_vol.trans_lt ?_
    rw [lintegral_prod _ hm_vol]
    have h_eq_v : ∫⁻ s in Ioo 0 t, ∫⁻ ξ : E, f₂ (s, ξ) ^ (2 : ℝ) ∂volume ∂volume =
        weightedMixedELpNorm 2 2 μt (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) v ^ 2 := by
      have hw_div_am : AEMeasurable (fun s : ℝ ↦ w s / s ^ 2) μt :=
        (hw.aemeasurable.mono_measure hμ_le).div (measurable_id.pow_const 2).aemeasurable
      rw [weightedMixedELpNorm_two_two_time_weight_sq hw_div_am (hv_div t ht).1]
      refine lintegral_congr_ae ?_
      have hpl := ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hv_loc.aestronglyMeasurable_IooENN
        (hv_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
          (.of_forall fun _ ↦ zero_lt_one)))
      filter_upwards [(hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
        (hv_div t ht).1.prodMk_left, hpl] with s hFs hvs hspl
      have h_pow_eq : (fun ξ : E ↦ f₂ (s, ξ) ^ (2 : ℝ)) =
          fun ξ : E ↦ ENNReal.ofReal (max (w s / s ^ 2) 0) * ‖F (s, ξ)‖ₑ ^ 2 := funext fun ξ ↦ by
        dsimp only [f₂]
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          ← ENNReal.rpow_natCast (‖F (s, ξ)‖ₑ) 2, Nat.cast_ofNat]
      rw [h_pow_eq, lintegral_const_mul'' _ (hFs.eNorm.pow_const 2),
        lintegral_enorm_sq_eq_eLpNorm_sq''' hFs, hspl, lintegral_enorm_sq_eq_eLpNorm_sq''' hvs]
    rw [h_eq_v]
    exact ENNReal.pow_lt_top (hv_div t ht).2
  rw [← lintegral_prod (fun p : ℝ × E ↦ ‖ψ p‖ₑ * ‖F p‖ₑ) (hψ_B.eNorm.mul hF_B.eNorm),
    lintegral_congr_ae hprod_eq]
  exact hCS.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI1.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI2.ne))

/-- **Spatial Fourier weak well-posedness**: under `IsQuasiDecreasingWeight T w Nw`,
`IsEllipticSymbol T ψ`, and `IsWeightCompatibleLocallyIntegrableSymbol T w ψ`, for any
`f ∈ L_{2,loc}((0, T) × E, w)` the Duhamel candidate `duhamelCandidate T ψ f` is a spatial
Fourier weak solution in `L_{2,loc}(w) ∩ L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²)` satisfying the
weighted `L^{∞,2}([0, t], w/t)` and `L^{2,2}((0, t), w/t²)` a priori bounds, and is unique
among spatial Fourier weak solutions in `L_{2,loc}(w / t²)`. -/
theorem mainThm2 {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hψ_compat : IsWeightCompatibleLocallyIntegrableSymbol T w ψ) :
    IsSpatialFourierWeakSolution T ψ f (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) (duhamelCandidate T ψ f) ∧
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
    (∀ v : ℝ × E → ℂ, IsSpatialFourierWeakSolution T ψ f v →
      MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) v →
        v =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelCandidate T ψ f) := by
  have hψ_l2 := hψ_compat.isLocallyIntegrableL2Symbol hw hψ_meas
  have hsrc := isSourceCompatibleSymbol_of_weightCompatible hw hf_w hψ_meas hψ_compat
  have hww := weakWellWeight hw hf_w hψ_meas hψ_ell hψ_l2 hsrc
  have hu_w := memWeightedMixedLpLoc_time_weight_of_div_sq hw.aemeasurable hww.2.2.2.1
  refine ⟨hww.1, hu_w, hww.2.2.1, hww.2.2.2.1, hww.2.2.2.2.1, hww.2.2.2.2.2.1,
    fun v hv_weak hv_div ↦ ?_⟩
  exact hww.2.2.2.2.2.2 v hv_weak
    (isSolutionSymbolIntegrable_of_weightCompatible hw hψ_meas hψ_compat hv_div)

private lemma truncatedSymbol_isWeightCompatible {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) (ψ : ℝ × E → ℂ) (n : ℕ) :
    IsWeightCompatibleLocallyIntegrableSymbol T w (truncatedSymbol n ψ) := by
  intro t ht R _
  obtain ⟨c, hc_pos, hc_ae⟩ := hw.exists_ae_ge_on_Ioo ht
  let B := Metric.ball (0 : E) R
  let M : ℝ := Real.sqrt 2 * (n : ℝ)
  let C : ℝ≥0∞ := ENNReal.ofReal M + ENNReal.ofReal M ^ 2 * ENNReal.ofReal (t ^ 2 / c)
  have hC_ne : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top⟩
  have h_le : ∫⁻ s in Ioo 0 t, ∫⁻ ξ in B,
      ‖truncatedSymbol n ψ (s, ξ)‖ₑ + ‖truncatedSymbol n ψ (s, ξ)‖ₑ ^ 2 *
        (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0)) ∂volume ∂volume ≤
      ∫⁻ _ in Ioo 0 t, ∫⁻ _ in B, C ∂volume ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hc_ae] with s hs hsc
    refine lintegral_mono fun ξ ↦ ?_
    have hnorm : ‖truncatedSymbol n ψ (s, ξ)‖ₑ ≤ ENNReal.ofReal M := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_truncatedSymbol_le n ψ (s, ξ))
    have hwt :
        ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0) ≤ ENNReal.ofReal (t ^ 2 / c) := by
      have hws_pos : 0 < w s := hc_pos.trans_le hsc
      rw [max_eq_left hws_pos.le, ← ENNReal.ofReal_div_of_pos hws_pos]
      refine ENNReal.ofReal_le_ofReal (div_le_div₀ (sq_nonneg t) ?_ hc_pos hsc)
      nlinarith [hs.1, hs.2]
    exact add_le_add hnorm (mul_le_mul' (pow_le_pow_left₀ bot_le hnorm 2) hwt)
  refine h_le.trans_lt ?_
  rw [setLIntegral_const, setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC_ne.lt_top measure_ball_lt_top)
    measure_Ioo_lt_top

private lemma isSolutionSymbolIntegrable_truncatedSymbol {T : ℝ≥0∞} {z : ℝ × E → ℂ} (n : ℕ)
    (ψ : ℝ × E → ℂ) (hz_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) z) :
    IsSolutionSymbolIntegrable T (truncatedSymbol n ψ) z := by
  intro R _ t ht
  let μT := volume.restrict (IooENN T)
  let μt := volume.restrict (Ioo 0 t)
  let μB : Measure E := volume.restrict (Metric.ball (0 : E) R)
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  let F := sliceBochnerFourier μT z
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT z
  have hF_B : AEStronglyMeasurable F (μt.prod μB) :=
    hF_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)
  have h_bd : ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
      ‖truncatedSymbol n ψ (s, ξ)‖ₑ * ‖F (s, ξ)‖ₑ ∂volume ∂volume ≤
      ENNReal.ofReal (Real.sqrt 2 * (n : ℝ)) * ∫⁻ p : ℝ × E, ‖F p‖ₑ ∂(μt.prod μB) := by
    rw [lintegral_prod _ hF_B.eNorm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ mul_le_mul_of_nonneg_right ?_ bot_le
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_truncatedSymbol_le n ψ (s, ξ))
  have hCS := setLIntegral_le_sqrt_mul_lintegral_sq''' (μt.prod μB) Set.univ
    (by simpa [Measure.restrict_univ] using hF_B.eNorm)
  simp only [Measure.restrict_univ] at hCS
  have h_sq_fin : ∫⁻ p : ℝ × E, ‖F p‖ₑ ^ (2 : ℝ) ∂(μt.prod μB) < ⊤ := by
    have hle_vol := lintegral_mono' (μ := μt.prod μB) (ν := μt.prod volume)
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
      (le_refl fun p : ℝ × E ↦ ‖F p‖ₑ ^ (2 : ℝ))
    refine hle_vol.trans_lt ?_
    have hm_vol : AEMeasurable (fun p : ℝ × E ↦ ‖F p‖ₑ ^ (2 : ℝ)) (μt.prod volume) :=
      (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2
    rw [lintegral_prod _ hm_vol]
    have hpl := ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hz_loc.aestronglyMeasurable_IooENN
      (hz_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
        (.of_forall fun _ ↦ zero_lt_one)))
    have h_eq : ∫⁻ s in Ioo 0 t, ∫⁻ ξ : E, ‖F (s, ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume =
        weightedMixedELpNorm 2 2 μt (fun _ ↦ 1) z ^ 2 := by
      rw [weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const (hz_loc t ht).1]
      refine lintegral_congr_ae ?_
      filter_upwards [(hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
        (hz_loc t ht).1.prodMk_left, hpl] with s hFs hzs hspl
      rw [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul,
        lintegral_enorm_sq_eq_eLpNorm_sq''' hzs]
      have hr : ∫⁻ ξ : E, ‖F (s, ξ)‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ ξ : E, ‖F (s, ξ)‖ₑ ^ 2 ∂volume :=
        lintegral_congr fun ξ ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]
      dsimp only [F] at hr ⊢
      rw [hr, lintegral_enorm_sq_eq_eLpNorm_sq''' hFs, hspl]
    rw [h_eq]; exact ENNReal.pow_lt_top (hz_loc t ht).2
  have hmeas_prod_lt : (μt.prod μB) Set.univ < ⊤ := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
  exact h_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hCS.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hmeas_prod_lt.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) h_sq_fin.ne))))

private lemma ae_enorm_cexp_setIntegral_le_one''' {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_ell : IsEllipticSymbol T ψ) :
    ∀ᵐ ξ : E ∂volume, ∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
      ‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ ≤ 1 := by
  rw [isEllipticSymbol_def] at hψ_ell
  filter_upwards [ae_swap_prod_of_ae_prod''' hψ_ell] with ξ hξ t ht s hs
  rw [← ofReal_norm, Complex.norm_exp, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one, Real.exp_le_one_iff]
  by_cases hint : Integrable (fun r ↦ ψ (r, ξ)) (volume.restrict (Ioo s t))
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    simp only [Complex.reCLM_apply]
    have hsub : Ioo s t ⊆ IooENN T := fun r hr ↦
      ⟨hs.1.trans hr.1, ((ENNReal.ofReal_lt_ofReal_iff ht.1).mpr hr.2).trans ht.2⟩
    exact integral_nonpos_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hξ)
  · rw [integral_undef hint, Complex.zero_re]

private lemma ae_lintegral_sliceBochnerFourier_sq_lt_top''' {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    ∀ᵐ ξ : E ∂volume, ∫⁻ s in Ioo 0 T',
      ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ^ 2 ∂volume < ⊤ := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hF_m := aestronglyMeasurable_sliceBochnerFourier μT f
  have hF_am :
      AEMeasurable (Function.uncurry fun s (ξ : E) ↦ ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2)
        (μT'.prod volume) :=
    (hF_m.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2
  have hswap : AEMeasurable (Function.uncurry fun ξ s ↦ ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2)
      (volume.prod μT') :=
    hF_am.comp_quasiMeasurePreserving (Measure.measurePreserving_swap
      (μ := volume) (ν := μT')).quasiMeasurePreserving
  have hlt : ∫⁻ ξ : E, ∫⁻ s in Ioo 0 T',
      ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume ∂volume < ⊤ := by
    rw [← lintegral_lintegral_swap hF_am]
    have hpl := ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hf_loc.aestronglyMeasurable_IooENN
      (hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
        (.of_forall fun _ ↦ zero_lt_one)))
    have heq : ∫⁻ s in Ioo 0 T', ∫⁻ ξ : E, ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume =
        weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) f ^ 2 := by
      rw [weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const (hf_loc T' hT').1]
      refine lintegral_congr_ae ?_
      filter_upwards [(hF_m.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
        (hf_loc T' hT').1.prodMk_left, hpl] with s hFs hfs hspl
      rw [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul,
        lintegral_enorm_sq_eq_eLpNorm_sq''' hFs, hspl, lintegral_enorm_sq_eq_eLpNorm_sq''' hfs]
    rw [heq]
    exact ENNReal.pow_lt_top (hf_loc T' hT').2
  exact ae_lt_top' (hswap.lintegral_prod_right' (ν := μT')) hlt.ne

private lemma aestronglyMeasurable_cexp_setIntegral_Ioo''' {t : ℝ} {φ : ℝ → ℂ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 t))) :
    AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (∫ r in Ioo s t, φ r))
      (volume.restrict (Ioo 0 t)) := by
  let φ₀ := hφ.mk φ
  let K : ℝ × ℝ → ℂ := {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < t}.indicator fun q ↦ φ₀ q.2
  have hK_sm : StronglyMeasurable K :=
    (hφ.stronglyMeasurable_mk.comp_measurable measurable_snd).indicator
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  refine (Complex.continuous_exp.comp_stronglyMeasurable
    (hK_sm.integral_prod_right' (ν := (volume : Measure ℝ)))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsub : volume.restrict (Ioo s t) ≤ volume.restrict (Ioo 0 t) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left hs.1.le) le_rfl
  have h_eq : (fun r ↦ K (s, r)) = (Ioo s t).indicator φ₀ := by
    ext r; simp only [K, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioo]
  rw [h_eq, integral_indicator measurableSet_Ioo]
  exact congrArg Complex.exp
    (integral_congr_ae (ae_mono hsub (Filter.Eventually.mono hφ.ae_eq_mk fun _ h ↦ h.symm)))

/-- **Spectral-limit well-posedness**: under `IsQuasiDecreasingWeight`, `IsEllipticSymbol`,
and `IsInteriorTimeLocallyIntegrableSymbol`, for any `f ∈ L_{2,loc}((0, T) × E, w)` the Duhamel
candidate `duhamelCandidate T ψ f` is a spectral-limit solution belonging to
`L_{2,loc}((0, T) × E, w)` and `L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²)`, satisfies the weighted
`L_{∞,2,loc}(w/t)` and `L_{2,loc}(w/t²)` a priori bounds with constant `Nw`, and is unique
among all spectral-limit solutions. -/
theorem mainThm {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hψ_int : IsInteriorTimeLocallyIntegrableSymbol T ψ) :
    IsSpectralLimitSolution T ψ f (duhamelCandidate T ψ f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) (duhamelCandidate T ψ f) ∧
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
    (∀ v : ℝ × E → ℂ, IsSpectralLimitSolution T ψ f v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelCandidate T ψ f) := by
  let μT := volume.restrict (IooENN T)
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  have hcor := l2BoundedCorollary1 hw hf_w hψ_meas hψ_ell
  let u := duhamelCandidate T ψ f
  have hu_w := memWeightedMixedLpLoc_time_weight_of_div_sq hw.aemeasurable hcor.2.2.2.2
  have hu_loc := memWeightedMixedLpLoc_one_of_weight hw hu_w
  let uSeq : ℕ → ℝ × E → ℂ := fun n ↦ duhamelCandidate T (truncatedSymbol n ψ) f
  have hψn_meas : ∀ n : ℕ, AEStronglyMeasurable (truncatedSymbol n ψ) (μT.prod volume) :=
    fun n ↦ aestronglyMeasurable_truncatedSymbol n hψ_meas
  have hψn_ell : ∀ n : ℕ, IsEllipticSymbol T (truncatedSymbol n ψ) :=
    fun n ↦ hψ_ell.mono fun _ h ↦ re_truncatedSymbol_nonpos n h
  have hψn_compat : ∀ n : ℕ, IsWeightCompatibleLocallyIntegrableSymbol T w (truncatedSymbol n ψ) :=
    fun n ↦ truncatedSymbol_isWeightCompatible hw ψ n
  have hthm2_n : ∀ n : ℕ,
      IsSpatialFourierWeakSolution T (truncatedSymbol n ψ) f (uSeq n) ∧
      MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) (uSeq n) := fun n ↦
    let h := mainThm2 hw hf_w (hψn_meas n) (hψn_ell n) (hψn_compat n)
    ⟨h.1, h.2.1⟩
  have htend_w : TendstoWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) uSeq u := by
    refine ⟨hu_w, fun n ↦ (hthm2_n n).2, fun T' hT' ↦ ?_⟩
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    let D := duhamelFourier T ψ f
    let Dn : ℕ → ℝ × E → ℂ := fun n ↦ duhamelFourier T (truncatedSymbol n ψ) f
    have hD_meas := aestronglyMeasurable_duhamelFourier hψ_meas f
    have hD_mem := ae_memLp_two_duhamelFourier hψ_meas hψ_ell hf_loc
    have hDn_meas : ∀ n : ℕ, AEStronglyMeasurable (Dn n) (μT.prod volume) :=
      fun n ↦ aestronglyMeasurable_duhamelFourier (hψn_meas n) f
    have hDn_mem : ∀ n : ℕ, ∀ᵐ t ∂μT, MemLp (fun ξ : E ↦ Dn n (t, ξ)) 2 volume :=
      fun n ↦ ae_memLp_two_duhamelFourier (hψn_meas n) (hψn_ell n) hf_loc
    let G : ℕ → ℝ × E → ℝ≥0∞ := fun n p ↦
      ENNReal.ofReal (max (w p.1) 0) * ‖D p - Dn n p‖ₑ ^ 2
    have hG_am : ∀ n : ℕ, AEMeasurable (G n) (μT'.prod volume) := fun n ↦
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_id.max measurable_const).comp_aemeasurable
          ((hw.aemeasurable.mono_measure hμ_le).comp_fst))).mul
        (((hD_meas.sub (hDn_meas n)).mono_measure
          (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2)
    have hnorm_sq_eq : ∀ n : ℕ,
        weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) (u - uSeq n) ^ 2 =
          ∫⁻ p : ℝ × E, G n p ∂(μT'.prod volume) := fun n ↦ by
      have hdiff_meas : AEStronglyMeasurable (u - uSeq n) (μT'.prod volume) :=
        (hu_w T' hT').1.sub ((hthm2_n n).2 T' hT').1
      have hDDn_meas : AEStronglyMeasurable (D - Dn n) (μT'.prod volume) :=
        (hD_meas.sub (hDn_meas n)).mono_measure (Measure.prod_mono hμ_le le_rfl)
      have hu_sub := ae_mono (Measure.prod_mono hμ_le le_rfl)
        (sliceBochnerFourierInv_sub hD_meas hD_mem (hDn_meas n) (hDn_mem n)).symm
      have hinv_pl := ae_mono hμ_le (sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm
        (hD_meas.sub (hDn_meas n)) ((hD_mem.and (hDn_mem n)).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2))
      rw [weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le)
          hdiff_meas,
        lintegral_prod (G n) (hG_am n)]
      refine lintegral_congr_ae ?_
      filter_upwards [hdiff_meas.prodMk_left, hDDn_meas.prodMk_left,
        Measure.ae_ae_of_ae_prod hu_sub, hinv_pl,
        ae_mono hμ_le hD_mem, ae_mono hμ_le (hDn_mem n)] with t ht_u ht_D ht_sub ht_pl h1 h2
      have h_pl_t : eLpNorm (fun x : E ↦ (u - uSeq n) (t, x)) 2 volume =
          eLpNorm (fun ξ : E ↦ (D - Dn n) (t, ξ)) 2 volume := by
        dsimp only [u, uSeq]
        simp_rw [Pi.sub_apply, duhamelCandidate_def]
        change eLpNorm (fun x : E ↦
          (sliceBochnerFourierInv μT (duhamelFourier T ψ f) -
            sliceBochnerFourierInv μT (Dn n)) (t, x)) 2 volume = _
        rw [eLpNorm_congr_ae ht_sub, eLpNorm_congr_ae ht_pl, ← Lp.eNorm_def]
        have hiso : ‖(Lp.bochnerPlancherelEquiv E ℂ).symm
            (sliceToLp 2 volume (D - Dn n) t)‖ₑ =
            ‖sliceToLp 2 volume (D - Dn n) t‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
        rw [hiso, Lp.eNorm_def, eLpNorm_sliceToLp (h1.sub h2)]
        rfl
      rw [lintegral_enorm_sq_eq_eLpNorm_sq''' ht_u, h_pl_t,
        ← lintegral_enorm_sq_eq_eLpNorm_sq''' ht_D,
        ← lintegral_const_mul'' _ (ht_D.eNorm.pow_const 2)]
      rfl
    let F := sliceBochnerFourier μT f
    have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT f
    let F₀ := (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).mk F
    let w₀ := (hw.aemeasurable.mono_measure hμ_le).mk w
    have hw_ae : w =ᵐ[μT'] w₀ := (hw.aemeasurable.mono_measure hμ_le).ae_eq_mk
    have hF_ae : F =ᵐ[μT'.prod volume] F₀ :=
      (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).ae_eq_mk
    let bound : ℝ × E → ℝ≥0∞ := fun p ↦ 4 * ENNReal.ofReal Nw * ENNReal.ofReal T' *
      ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, p.2)‖ₑ ^ 2 ∂volume
    have hw_swap : ∀ᵐ t ∂μT', ∀ᵐ s ∂μT', s < t → w t ≤ Nw * w₀ s := by
      have h1 := ae_swap_prod_of_ae_prod'''
        (ae_mono (Measure.prod_mono hμ_le hμ_le) hw.ae_le_mul)
      filter_upwards [h1] with t ht
      filter_upwards [hw_ae, ht] with s hs_w hs_le hst
      rw [← hs_w]; exact hs_le hst
    have hw₀_pos : ∀ᵐ s ∂μT', 0 < w₀ s := by
      filter_upwards [hw_ae, ae_mono hμ_le hw.ae_pos] with s h1 h2; rwa [← h1]
    have h_bound : ∀ n : ℕ, G n ≤ᵐ[μT'.prod volume] bound := fun n ↦ by
      have h_fst_good : ∀ᵐ t ∂μT', t ∈ Ioo 0 T' ∧ 0 < w t ∧
          ∀ᵐ s ∂μT', s < t → w t ≤ Nw * w₀ s :=
        Filter.Eventually.and (ae_restrict_mem measurableSet_Ioo)
          (Filter.Eventually.and (ae_mono hμ_le hw.ae_pos) hw_swap)
      have h_snd_good : ∀ᵐ ξ : E ∂volume,
          (∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
            ‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ ≤ 1) ∧
          (∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
            ‖Complex.exp (∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ))‖ₑ ≤ 1) ∧
          (∀ᵐ s ∂μT', F (s, ξ) = F₀ (s, ξ)) :=
        Filter.Eventually.and (ae_enorm_cexp_setIntegral_le_one''' hψ_ell)
          (Filter.Eventually.and (ae_enorm_cexp_setIntegral_le_one''' (hψn_ell n))
            (ae_swap_prod_of_ae_prod''' hF_ae))
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μT') (ν := volume)).ae h_fst_good,
        (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := volume)).ae h_snd_good] with
        ⟨t, ξ⟩ ⟨ht, hwt_pos, ht_sw⟩ ⟨hE_ξ, hEn_ξ, hF_ξ⟩
      have htT : t ∈ IooENN T := Ioo_subset_IooENN hT'.2.le ht
      have hsub_t : volume.restrict (Ioo 0 t) ≤ μT' :=
        Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl
      have hD_pt : ‖D (t, ξ)‖ₑ ≤ ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ∂volume := by
        dsimp only [D]; rw [duhamelFourier_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub_t hF_ξ] with s hs hFs
        rw [eNorm_mul]
        change ‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ * ‖F (s, ξ)‖ₑ ≤ _
        rw [hFs]; exact mul_le_of_le_one_left bot_le (hE_ξ htT hs)
      have hDn_pt : ‖Dn n (t, ξ)‖ₑ ≤ ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ∂volume := by
        dsimp only [Dn]; rw [duhamelFourier_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub_t hF_ξ] with s hs hFs
        rw [eNorm_mul]
        change ‖Complex.exp (∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ))‖ₑ * ‖F (s, ξ)‖ₑ ≤ _
        rw [hFs]; exact mul_le_of_le_one_left bot_le (hEn_ξ htT hs)
      have h_sub_sq : ‖D (t, ξ) - Dn n (t, ξ)‖ₑ ^ 2 ≤
          4 * ENNReal.ofReal T' * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume := by
        have h2 : ‖D (t, ξ) - Dn n (t, ξ)‖ₑ ≤ 2 * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ∂volume :=
          (eNorm_sub_le).trans (by rw [two_mul]; exact add_le_add hD_pt hDn_pt)
        calc ‖D (t, ξ) - Dn n (t, ξ)‖ₑ ^ 2
            ≤ (2 * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ∂volume) ^ 2 := pow_le_pow_left₀ bot_le h2 2
          _ = 4 * (∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ∂volume) ^ 2 := by rw [mul_pow]; norm_num
          _ ≤ 4 * (ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) :=
              mul_le_mul_of_nonneg_left (lintegral_Ioo_sq_le_of_sq''' t _) bot_le
          _ ≤ 4 * (ENNReal.ofReal T' * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal ht.2.le) bot_le) bot_le
          _ = 4 * ENNReal.ofReal T' * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume := by ring
      have h_w_mul : ENNReal.ofReal (max (w t) 0) * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal Nw *
            ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (lintegral_mono_ae ?_).trans
          (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le))
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub_t hw₀_pos,
          ae_mono hsub_t ht_sw] with s hs hws hs_le
        rw [max_eq_left hwt_pos.le, max_eq_left hws.le, ← mul_assoc,
          ← ENNReal.ofReal_mul hw.pos.le]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hs_le hs.2)) bot_le
      dsimp only [G, bound]
      calc ENNReal.ofReal (max (w t) 0) * ‖D (t, ξ) - Dn n (t, ξ)‖ₑ ^ 2
          ≤ ENNReal.ofReal (max (w t) 0) *
              (4 * ENNReal.ofReal T' * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left h_sub_sq bot_le
        _ = 4 * ENNReal.ofReal T' *
              (ENNReal.ofReal (max (w t) 0) * ∫⁻ s in Ioo 0 t, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) := by ring
        _ ≤ 4 * ENNReal.ofReal T' * (ENNReal.ofReal Nw *
              ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left h_w_mul bot_le
        _ = bound (t, ξ) := by dsimp only [bound]; ring
    have h_bound_fin : ∫⁻ p : ℝ × E, bound p ∂(μT'.prod volume) ≠ ⊤ := by
      have hF₀_m : Measurable F₀ :=
        (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).stronglyMeasurable_mk.measurable
      have hw₀_m : Measurable w₀ := (hw.aemeasurable.mono_measure hμ_le).measurable_mk
      have h_in_m : Measurable fun q : E × ℝ ↦
          ENNReal.ofReal (max (w₀ q.2) 0) * ‖F₀ (q.2, q.1)‖ₑ ^ 2 :=
        ((ENNReal.measurable_ofReal.comp (hw₀_m.max measurable_const)).comp measurable_snd).mul
          ((hF₀_m.comp (measurable_snd.prodMk measurable_fst)).eNorm.pow_const 2)
      have h_in_int : Measurable fun ξ : E ↦
          ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume :=
        h_in_m.lintegral_prod_right'
      have hb_m : Measurable bound := measurable_const.mul (h_in_int.comp measurable_snd)
      have h_int_eq : ∫⁻ p : ℝ × E, bound p ∂(μT'.prod volume) =
          ENNReal.ofReal T' * (4 * ENNReal.ofReal Nw * ENNReal.ofReal T') *
            weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
        rw [lintegral_prod _ hb_m.aemeasurable]
        have h_const_t : ∀ t : ℝ, ∫⁻ ξ : E, bound (t, ξ) ∂volume =
            4 * ENNReal.ofReal Nw * ENNReal.ofReal T' *
              ∫⁻ ξ : E, ∫⁻ s in Ioo 0 T',
                ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume ∂volume := fun t ↦ by
          dsimp only [bound]; rw [lintegral_const_mul _ h_in_int]
        simp_rw [h_const_t]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
        have h_sw : ∫⁻ ξ : E, ∫⁻ s in Ioo 0 T',
              ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume ∂volume =
            weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
          have h_in_am : AEMeasurable (Function.uncurry fun (ξ : E) (s : ℝ) ↦
              ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2) (volume.prod μT') :=
            h_in_m.aemeasurable
          rw [lintegral_lintegral_swap h_in_am,
            weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le)
              (hf_w T' hT').1]
          refine lintegral_congr_ae ?_
          have hpl := ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq
            hf_loc.aestronglyMeasurable_IooENN
            (hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
              (.of_forall fun _ ↦ zero_lt_one)))
          filter_upwards [hw_ae, Measure.ae_ae_of_ae_prod hF_ae,
            (hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
            (hf_w T' hT').1.prodMk_left, hpl] with s hsw hsF hFs hfs hspl
          have hF0_s : ∫⁻ ξ : E, ‖F₀ (s, ξ)‖ₑ ^ 2 ∂volume =
              ∫⁻ ξ : E, ‖F (s, ξ)‖ₑ ^ 2 ∂volume :=
            lintegral_congr_ae (Filter.Eventually.mono hsF fun ξ hξ ↦ by dsimp only; rw [hξ])
          rw [← hsw, lintegral_const_mul'' _ ((hFs.congr hsF).eNorm.pow_const 2), hF0_s,
            lintegral_enorm_sq_eq_eLpNorm_sq''' hFs, hspl,
            lintegral_enorm_sq_eq_eLpNorm_sq''' hfs]
        rw [h_sw]; ring
      rw [h_int_eq]
      exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top)) (ENNReal.pow_lt_top (hf_w T' hT').2)).ne
    have h_lim : ∀ᵐ p : ℝ × E ∂(μT'.prod volume), Tendsto (fun n ↦ G n p) atTop (𝓝 0) := by
      have h_fst_t : ∀ᵐ t ∂μT', t ∈ Ioo 0 T' := ae_restrict_mem measurableSet_Ioo
      have h_snd_ξ : ∀ᵐ ξ : E ∂volume,
          AEStronglyMeasurable (fun r ↦ ψ (r, ξ)) μT' ∧
          (∀ n : ℕ, AEStronglyMeasurable (fun r ↦ truncatedSymbol n ψ (r, ξ)) μT') ∧
          (∀ ⦃s t : ℝ⦄, 0 < s → s < t → ENNReal.ofReal t < T →
            ∫⁻ r in Ioo s t, ‖ψ (r, ξ)‖ₑ ∂volume < ⊤) ∧
          (∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
            ‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ ≤ 1) ∧
          (∀ n : ℕ, ∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
            ‖Complex.exp (∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ))‖ₑ ≤ 1) ∧
          AEStronglyMeasurable (fun s ↦ F (s, ξ)) μT' ∧
          ∫⁻ s in Ioo 0 T', ‖F (s, ξ)‖ₑ ^ 2 ∂volume < ⊤ :=
        Filter.Eventually.and
          ((hψ_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prod_swap.prodMk_left)
          (Filter.Eventually.and (ae_all_iff.mpr fun n ↦
            ((hψn_meas n).mono_measure (Measure.prod_mono hμ_le le_rfl)).prod_swap.prodMk_left)
            (Filter.Eventually.and hψ_int
              (Filter.Eventually.and (ae_enorm_cexp_setIntegral_le_one''' hψ_ell)
                (Filter.Eventually.and
                  (ae_all_iff.mpr fun n ↦ ae_enorm_cexp_setIntegral_le_one''' (hψn_ell n))
                  (Filter.Eventually.and
                    ((hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prod_swap.prodMk_left)
                    (ae_lintegral_sliceBochnerFourier_sq_lt_top''' hf_loc hT'))))))
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μT') (ν := volume)).ae h_fst_t,
        (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := volume)).ae h_snd_ξ] with
        ⟨t, ξ⟩ ht ⟨hψ_ξ_m, hψn_ξ_m, hψ_ξ_int, hE_ξ, hEn_ξ, hF_ξ_m, hF_ξ_sq⟩
      have htT : t ∈ IooENN T := Ioo_subset_IooENN hT'.2.le ht
      have hsub_t : volume.restrict (Ioo 0 t) ≤ μT' :=
        Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl
      have h_exp_lim : ∀ s ∈ Ioo 0 t,
          Tendsto (fun n : ℕ ↦ Complex.exp (∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ)))
            atTop (𝓝 (Complex.exp (∫ r in Ioo s t, ψ (r, ξ)))) := fun s hs ↦ by
        have hsub_st : volume.restrict (Ioo s t) ≤ μT' :=
          Measure.restrict_mono (Ioo_subset_Ioo hs.1.le ht.2.le) le_rfl
        have h_int_lim : Tendsto (fun n : ℕ ↦ ∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ))
            atTop (𝓝 (∫ r in Ioo s t, ψ (r, ξ))) := by
          refine tendsto_integral_of_dominated_convergence
            (F := fun n r ↦ truncatedSymbol n ψ (r, ξ))
            (bound := fun r ↦ ‖ψ (r, ξ)‖) (fun n ↦ (hψn_ξ_m n).mono_measure hsub_st) ?_
            (fun n ↦ .of_forall fun r ↦ norm_truncatedSymbol_le_norm n ψ (r, ξ))
            (.of_forall fun r ↦ tendsto_truncatedSymbol ψ (r, ξ))
          exact ⟨(hψ_ξ_m.mono_measure hsub_st).norm, hasFiniteIntegral_iff_eNorm.mpr (by
            simpa only [eNorm_norm] using hψ_ξ_int hs.1 hs.2 htT.2)⟩
        exact (Complex.continuous_exp.tendsto _).comp h_int_lim
      have hF_ξ_L1 : Integrable (fun s ↦ 2 * ‖F (s, ξ)‖) (volume.restrict (Ioo 0 t)) := by
        have hL2 : MemLp (fun s ↦ F (s, ξ)) 2 (volume.restrict (Ioo 0 t)) := by
          have h_am := hF_ξ_m.mono_measure hsub_t
          rw [memLp_iff,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top h_am]
          simp only [ENNReal.toReal_ofNat, one_div]
          exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((lintegral_mono_set
            (Ioo_subset_Ioo_right ht.2.le)).trans_lt (by simpa only [← ENNReal.rpow_natCast _ 2,
              Nat.cast_ofNat] using hF_ξ_sq)).ne
        have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
          isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
        exact (hL2.integrable one_le_two).norm.const_mul 2
      have hD_lim : Tendsto (fun n : ℕ ↦ Dn n (t, ξ)) atTop (𝓝 (D (t, ξ))) := by
        dsimp only [Dn, D]
        simp_rw [duhamelFourier_def]
        refine tendsto_integral_of_dominated_convergence
          (F := fun n s ↦ Complex.exp (∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ)) * F (s, ξ))
          (bound := fun s ↦ 2 * ‖F (s, ξ)‖)
          (fun n ↦ (aestronglyMeasurable_cexp_setIntegral_Ioo'''
            ((hψn_ξ_m n).mono_measure hsub_t)).mul (hF_ξ_m.mono_measure hsub_t))
          hF_ξ_L1 (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        · have h_e1 : ‖Complex.exp (∫ r in Ioo s t, truncatedSymbol n ψ (r, ξ))‖ ≤ 1 := by
            rw [← ENNReal.ofReal_le_one, ofReal_norm]; exact hEn_ξ n htT hs
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (h_e1.trans one_le_two) (norm_nonneg _)
        · simpa using (h_exp_lim s hs).mul_const (F (s, ξ))
      have h_sub_lim : Tendsto (fun n : ℕ ↦ ‖D (t, ξ) - Dn n (t, ξ)‖ₑ ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ ‖D (t, ξ) - Dn n (t, ξ)‖ₑ) atTop (𝓝 0) := by
          have hsub : Tendsto (fun n ↦ D (t, ξ) - Dn n (t, ξ)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := D (t, ξ))).sub hD_lim
          simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℂ)).comp hsub
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos zero_lt_two] using
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ)).tendsto 0).comp h0).congr fun n ↦ by
            dsimp only [Function.comp_def]
            rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]
      simpa [G] using ENNReal.Tendsto.const_mul h_sub_lim (Or.inr ENNReal.ofReal_ne_top)
    have hdct := tendsto_lintegral_of_dominated_convergence' bound hG_am h_bound h_bound_fin h_lim
    simp only [lintegral_zero, ← hnorm_sq_eq] at hdct
    have hnorm_lim : Tendsto (fun n : ℕ ↦
        (weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) (u - uSeq n) ^ 2) ^ (1 / 2 : ℝ))
        atTop (𝓝 (0 ^ (1 / 2 : ℝ))) :=
      (ENNReal.continuous_rpow_const (y := 1 / 2).tendsto 0).comp hdct
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hnorm_lim
    refine hnorm_lim.congr fun n ↦ ?_
    rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  refine ⟨⟨hu_loc, uSeq, fun n ↦ (hthm2_n n).1, tendstoWeightedMixedLpLoc_one_of_weight hw htend_w⟩,
    hu_w, hcor.2.2.1, hcor.2.2.2.2, hcor.2.1, hcor.2.2.2.1, fun v hv_spec ↦ ?_⟩
  obtain ⟨hv_loc, vSeq, hv_weak, hv_tend⟩ := hv_spec
  have hv_eq_u : ∀ n : ℕ, vSeq n =ᵐ[μT.prod volume] uSeq n := fun n ↦ by
    have h_v_int := isSolutionSymbolIntegrable_truncatedSymbol n ψ (hv_weak n).1
    have h_l2 := (hψn_compat n).isLocallyIntegrableL2Symbol hw (hψn_meas n)
    have h_src := isSourceCompatibleSymbol_of_weightCompatible hw hf_w (hψn_meas n) (hψn_compat n)
    exact (weakWell hf_loc (hψn_meas n) (hψn_ell n) h_l2 h_src).2.2.2.2.2.2 (vSeq n)
      (hv_weak n) h_v_int
  have h_on_T' : ∀ T' : ℝ, T' ∈ IooENN T →
      v =ᵐ[(volume.restrict (Ioo 0 T')).prod volume] u := fun T' hT' ↦ by
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have h_tend_1 := tendstoWeightedMixedLpLoc_one_of_weight hw htend_w
    have h_tri : ∀ n : ℕ, weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - u) ≤
        weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - vSeq n) +
          weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (u - uSeq n) := fun n ↦ by
      have heq_vn : (v - uSeq n) =ᵐ[μT'.prod volume] (v - vSeq n) :=
        ae_mono (Measure.prod_mono hμ_le le_rfl) ((hv_eq_u n).mono fun p hp ↦ by
          dsimp only [Pi.sub_apply]; rw [hp])
      have h_sub_sum : v - u = (v - uSeq n) + (uSeq n - u) := by ext p; simp
      calc weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - u)
          = weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) ((v - uSeq n) + (uSeq n - u)) := by
            rw [h_sub_sum]
        _ ≤ weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - uSeq n) +
              weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (uSeq n - u) :=
            weightedMixedELpNorm_add_le one_le_two one_le_two ENNReal.ofNat_ne_top
              aemeasurable_const ((hv_loc T' hT').1.sub ((h_tend_1.2.1 n) T' hT').1)
              (((h_tend_1.2.1 n) T' hT').1.sub (hu_loc T' hT').1)
        _ = weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - vSeq n) +
              weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (u - uSeq n) := by
            rw [weightedMixedELpNorm_congr_ae heq_vn, show uSeq n - u = -(u - uSeq n) from by
              ext p; simp, weightedMixedELpNorm_neg]
    have h_sum_lim : Tendsto (fun n : ℕ ↦
        weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - vSeq n) +
          weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (u - uSeq n)) atTop (𝓝 0) := by
      simpa using (hv_tend.2.2 T' hT').add (h_tend_1.2.2 T' hT')
    have h_zero : weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - u) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_sum_lim h_tri) bot_le
    have h_int_zero : ∫⁻ p : ℝ × E, ‖(v - u) p‖ₑ ^ 2 ∂(μT'.prod volume) = 0 := by
      have hm := (hv_loc T' hT').1.sub (hu_loc T' hT').1
      have hsq : weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (v - u) ^ 2 = 0 := by rw [h_zero]; simp
      rw [weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const hm] at hsq
      simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at hsq
      rw [← lintegral_prod _ (hm.eNorm.pow_const 2)] at hsq
      exact hsq
    have hae0 := (lintegral_eq_zero_iff'
      (((hv_loc T' hT').1.sub (hu_loc T' hT').1).eNorm.pow_const 2)).mp h_int_zero
    exact hae0.mono fun p hp ↦
      sub_eq_zero.mp (eNorm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hp))
  rcases eq_or_ne T 0 with rfl | hT0
  · simp [IooENN_zero, Filter.EventuallyEq]
  have hT : 0 < T := pos_iff_ne_zero.mpr hT0
  obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum''' hT
  have hle_prod : μT.prod (volume : Measure E) ≤
      Measure.sum fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume := by
    rw [← Measure.prod_sum_left]; exact Measure.prod_mono hle_sum le_rfl
  exact ae_mono hle_prod (Measure.ae_sum_iff.mpr fun k ↦ h_on_T' (Tseq k) (hTseq_mem k))

end MainTheorems

end Papers.arxiv_2608_19717
