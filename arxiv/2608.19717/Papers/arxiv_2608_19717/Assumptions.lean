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

public import Papers.arxiv_2608_19717.Solutions

/-!
# Symbol Hypotheses, Source Conditions, and Duhamel Representation for `arXiv:2608.19717v1`

Defines the symbol and source hypotheses of Sections 3 and 5–7 (`Assumptions \ref{main as}`,
`\ref{main as 2}`, `\ref{main as 3}`, `\ref{main as 4}`, `\ref{main as 5}`, `\eqref{20260811 01}`,
`\eqref{20260324 01}`, `\eqref{20260819 01}`, `\eqref{20260401 01}`), the basic implications among
them, and the Duhamel candidate solution (`\eqref{u defn}`, `\eqref{unique solution}`).

## Main declarations

* `Papers.«arxiv-2608.19717».IsEllipticSymbol`: degenerate ellipticity `Re ψ ≤ 0` a.e.
* `Papers.«arxiv-2608.19717».IsInteriorTimeLocallyIntegrableSymbol`: interior local time
  integrability (`Assumption \ref{main as 2}`).
* `Papers.«arxiv-2608.19717».IsWeightCompatibleLocallyIntegrableSymbol`: weighted local
  square-integrability (`Assumption \ref{main as 3}`).
* `Papers.«arxiv-2608.19717».IsSpectralEllipticSymbol`,
  `Papers.«arxiv-2608.19717».IsSpectralCompatibleSymbol`: spectral profile assumptions
  (`Assumptions \ref{main as 4}` and `\ref{main as 5}`).
* `Papers.«arxiv-2608.19717».IsLocallyIntegrableL2Symbol`,
  `Papers.«arxiv-2608.19717».IsSourceCompatibleSymbol`,
  `Papers.«arxiv-2608.19717».IsSolutionSymbolIntegrable`,
  `Papers.«arxiv-2608.19717».IsStrongSourceCompatible`: local `L^1`/`L^2` Fourier and source
  compatibility hypotheses.
* `Papers.«arxiv-2608.19717».duhamelFourier`, `Papers.«arxiv-2608.19717».duhamelCandidate`:
  frequency-side and physical-space Duhamel representation formula.

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{main as}`, `\label{elliptic con}`: `IsEllipticSymbol`.
  * `\label{main as 2}`: `IsInteriorTimeLocallyIntegrableSymbol`.
  * `\label{main as 3}`: `IsWeightCompatibleLocallyIntegrableSymbol`.
  * `\label{main as 4}`, `\label{elliptic con phi}`: `IsSpectralEllipticSymbol`.
  * `\label{main as 5}`, `\label{20260403 10}`: `IsSpectralCompatibleSymbol`.
  * `\label{20260811 01}`: `IsLocallyIntegrableL2Symbol`.
  * `\label{20260324 01}`: `IsSourceCompatibleSymbol`.
  * `\label{20260819 01}`: `IsSolutionSymbolIntegrable`.
  * `\label{20260401 01}`: `IsStrongSourceCompatible`.
  * `\label{u defn}`, `\label{unique solution}`: `duhamelFourier`, `duhamelCandidate`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

section Assumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Degenerate ellipticity `Re[ψ(t, ξ)] ≤ 0` a.e. on `(0, T) × E`. -/
@[expose]
def IsEllipticSymbol (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) : Prop :=
  ∀ᵐ p ∂(volume.restrict (IooENN T)).prod volume, (ψ p).re ≤ 0

/-- Definitional unfolding of `IsEllipticSymbol`. -/
theorem isEllipticSymbol_def (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) :
    IsEllipticSymbol T ψ =
      (∀ᵐ p ∂(volume.restrict (IooENN T)).prod volume, (ψ p).re ≤ 0) := rfl

/-- Interior local integrability in time: for a.e. `ξ ∈ E`, `∫_s^t |ψ(r, ξ)| dr < ∞` for all
`0 < s < t < T`. -/
@[expose]
def IsInteriorTimeLocallyIntegrableSymbol (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) : Prop :=
  ∀ᵐ ξ : E ∂volume, ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ENNReal.ofReal t < T →
    ∫⁻ r in Ioo s t, ‖ψ (r, ξ)‖ₑ ∂volume < ⊤

/-- Definitional unfolding of `IsInteriorTimeLocallyIntegrableSymbol`. -/
theorem isInteriorTimeLocallyIntegrableSymbol_def (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) :
    IsInteriorTimeLocallyIntegrableSymbol T ψ =
      (∀ᵐ ξ : E ∂volume, ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ENNReal.ofReal t < T →
        ∫⁻ r in Ioo s t, ‖ψ (r, ξ)‖ₑ ∂volume < ⊤) := rfl

/-- Weighted local square-integrability of `ψ` relative to `w`:
`∫_0^t ∫_{B_R} (|ψ(s, ξ)| + |ψ(s, ξ)|^2 s^2 / max(w(s), 0)) dξ ds < ∞` for all `t ∈ (0, T)`
and `R > 0`. -/
@[expose]
def IsWeightCompatibleLocallyIntegrableSymbol (T : ℝ≥0∞) (w : ℝ → ℝ) (ψ : ℝ × E → ℂ) : Prop :=
  ∀ (t : ℝ), t ∈ IooENN T → ∀ (R : ℝ), 0 < R →
    ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
      ‖ψ (s, ξ)‖ₑ + ‖ψ (s, ξ)‖ₑ ^ 2 * (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0))
      ∂volume ∂volume < ⊤

/-- Definitional unfolding of `IsWeightCompatibleLocallyIntegrableSymbol`. -/
theorem isWeightCompatibleLocallyIntegrableSymbol_def (T : ℝ≥0∞) (w : ℝ → ℝ) (ψ : ℝ × E → ℂ) :
    IsWeightCompatibleLocallyIntegrableSymbol T w ψ =
      (∀ (t : ℝ), t ∈ IooENN T → ∀ (R : ℝ), 0 < R →
        ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖ψ (s, ξ)‖ₑ + ‖ψ (s, ξ)‖ₑ ^ 2 * (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0))
          ∂volume ∂volume < ⊤) := rfl

/-- Degenerate ellipticity relative to a non-negative spectral profile `φ`:
`(φ ξ).im = 0` and `0 ≤ (φ ξ).re` for a.e. `ξ ∈ E`, and `(ψ p).re ≤ -(φ p.2).re` a.e. on
`(0, T) × E`. -/
@[expose]
def IsSpectralEllipticSymbol (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) (φ : E → ℂ) : Prop :=
  (∀ᵐ ξ : E ∂volume, (φ ξ).im = 0 ∧ 0 ≤ (φ ξ).re) ∧
  ∀ᵐ p ∂(volume.restrict (IooENN T)).prod volume, (ψ p).re ≤ -(φ p.2).re

/-- Definitional unfolding of `IsSpectralEllipticSymbol`. -/
theorem isSpectralEllipticSymbol_def (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) (φ : E → ℂ) :
    IsSpectralEllipticSymbol T ψ φ =
      ((∀ᵐ ξ : E ∂volume, (φ ξ).im = 0 ∧ 0 ≤ (φ ξ).re) ∧
        ∀ᵐ p ∂(volume.restrict (IooENN T)).prod volume, (ψ p).re ≤ -(φ p.2).re) := rfl

/-- Any spectral-elliptic symbol satisfies `IsEllipticSymbol`. -/
theorem IsSpectralEllipticSymbol.isEllipticSymbol {T : ℝ≥0∞} {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    (h : IsSpectralEllipticSymbol T ψ φ) : IsEllipticSymbol T ψ := by
  have hφ_snd := (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (IooENN T)) (ν := (volume : Measure E))).ae h.1
  filter_upwards [h.2, hφ_snd] with p hp hφp
  linarith [hφp.2]

/-- Spatial compatibility of `ψ` with spectral profile `φ` and weight `w`:
`IsSpectralEllipticSymbol T ψ φ` together with local integrability of
`(essSup_ξ symbolRatioENorm φ ψ (s, ξ)) ^ 2 * (ENNReal.ofReal (max (w s) 0))⁻¹` on `(0, t)`
for every `t ∈ (0, T)`. -/
@[expose]
def IsSpectralCompatibleSymbol (T : ℝ≥0∞) (w : ℝ → ℝ) (ψ : ℝ × E → ℂ) (φ : E → ℂ) : Prop :=
  IsSpectralEllipticSymbol T ψ φ ∧
  ∀ t : ℝ, t ∈ IooENN T →
    ∫⁻ s in Ioo 0 t,
      (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
        (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume < ⊤

/-- Definitional unfolding of `IsSpectralCompatibleSymbol`. -/
theorem isSpectralCompatibleSymbol_def (T : ℝ≥0∞) (w : ℝ → ℝ) (ψ : ℝ × E → ℂ) (φ : E → ℂ) :
    IsSpectralCompatibleSymbol T w ψ φ =
      (IsSpectralEllipticSymbol T ψ φ ∧
        ∀ t : ℝ, t ∈ IooENN T →
          ∫⁻ s in Ioo 0 t,
            (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
              (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume < ⊤) := rfl

/-- Local `L^1_t L^1_ξ` integrability on `(0, t) × B_R` for all `t ∈ (0, T)`, `R > 0` and
slicewise `L^2_{loc, ξ}` integrability for a.e. `s ∈ (0, T)`. -/
@[expose]
def IsLocallyIntegrableL2Symbol (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) : Prop :=
  (∀ (t : ℝ), t ∈ IooENN T → ∀ (R : ℝ), 0 < R →
    ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (s, ξ)‖ₑ ∂volume ∂volume < ⊤) ∧
  ∀ᵐ s ∂volume.restrict (IooENN T), ∀ R : ℝ, 0 < R →
    ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (s, ξ)‖ₑ ^ 2 ∂volume < ⊤

/-- Definitional unfolding of `IsLocallyIntegrableL2Symbol`. -/
theorem isLocallyIntegrableL2Symbol_def (T : ℝ≥0∞) (ψ : ℝ × E → ℂ) :
    IsLocallyIntegrableL2Symbol T ψ =
      ((∀ (t : ℝ), t ∈ IooENN T → ∀ (R : ℝ), 0 < R →
        ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (s, ξ)‖ₑ ∂volume ∂volume < ⊤) ∧
      ∀ᵐ s ∂volume.restrict (IooENN T), ∀ R : ℝ, 0 < R →
        ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (s, ξ)‖ₑ ^ 2 ∂volume < ⊤) := rfl

/-- `IsLocallyIntegrableL2Symbol` implies `IsInteriorTimeLocallyIntegrableSymbol` when `ψ` is
jointly measurable. -/
theorem IsLocallyIntegrableL2Symbol.isInteriorTimeLocallyIntegrableSymbol {T : ℝ≥0∞}
    {ψ : ℝ × E → ℂ} (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ : IsLocallyIntegrableL2Symbol T ψ) :
    IsInteriorTimeLocallyIntegrableSymbol T ψ := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · refine .of_forall fun ξ s t hs hst ht ↦ ?_
    exfalso; exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (hs.trans hst))) ht.le
  obtain ⟨Tseq, _, hTseq_bnd, hTseq_tend, _⟩ := exists_seq_tendsto_IooENN hT
  have hball : ∀ (k m : ℕ),
      ∀ᵐ ξ ∂volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)),
        ∫⁻ r in Ioo 0 (Tseq k), ‖ψ (r, ξ)‖ₑ ∂volume < ⊤ := fun k m ↦ by
    have hlt := hψ.1 (Tseq k) ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩ ((m : ℝ) + 1) (by positivity)
    have hμ_le : (volume.restrict (Ioo 0 (Tseq k))).prod (volume : Measure E) ≤
        (volume.restrict (IooENN T)).prod (volume : Measure E) :=
      Measure.prod_mono (Measure.restrict_mono (Ioo_subset_IooENN (hTseq_bnd k).2.le) le_rfl) le_rfl
    have hprod_meas : AEStronglyMeasurable ψ ((volume.restrict (Ioo 0 (Tseq k))).prod
        (volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))) :=
      hψ_meas.mono_measure (hμ_le.trans' (Measure.prod_mono le_rfl Measure.restrict_le_self))
    have hswap : ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1),
        ∫⁻ r in Ioo 0 (Tseq k), ‖ψ (r, ξ)‖ₑ ∂volume ∂volume =
        ∫⁻ r in Ioo 0 (Tseq k),
          ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1), ‖ψ (r, ξ)‖ₑ ∂volume ∂volume :=
      (lintegral_lintegral_swap (μ := volume.restrict (Ioo 0 (Tseq k)))
        (ν := volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))
        (f := fun r ξ ↦ ‖ψ (r, ξ)‖ₑ) hprod_meas.eNorm).symm
    rw [← hswap] at hlt
    exact ae_lt_top' (AEMeasurable.lintegral_prod_left' hprod_meas.eNorm) hlt.ne
  have hcov : (⋃ m : ℕ, Metric.ball (0 : E) ((m : ℝ) + 1)) = Set.univ := by
    ext ξ; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
    exact ⟨m, hm.trans (by linarith)⟩
  have hball_all : ∀ k : ℕ, ∀ᵐ ξ : E ∂volume,
      ∫⁻ r in Ioo 0 (Tseq k), ‖ψ (r, ξ)‖ₑ ∂volume < ⊤ := fun k ↦ by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcov, ae_restrict_iUnion_iff]
    exact fun m ↦ hball k m
  filter_upwards [ae_all_iff.mpr hball_all] with ξ hξ s t hs hst htT
  have hT_pos : 0 < T := lt_trans (ENNReal.ofReal_pos.mpr (hs.trans hst)) htT
  obtain ⟨k, hk⟩ := (hTseq_tend.eventually (Ioi_mem_nhds htT)).exists
  have htk : t < Tseq k := (ENNReal.ofReal_lt_ofReal_iff (hTseq_bnd k).1).mp hk
  exact (lintegral_mono_set (Ioo_subset_Ioo hs.le htk.le)).trans_lt (hξ k)

/-- `IsWeightCompatibleLocallyIntegrableSymbol T w ψ` implies `IsLocallyIntegrableL2Symbol T ψ`
whenever `ψ` is jointly measurable and `w` is a quasi-decreasing weight. -/
theorem IsWeightCompatibleLocallyIntegrableSymbol.isLocallyIntegrableL2Symbol {T : ℝ≥0∞}
    {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ : IsWeightCompatibleLocallyIntegrableSymbol T w ψ) :
    IsLocallyIntegrableL2Symbol T ψ := by
  refine ⟨fun t ht R hR ↦ ?_, ?_⟩
  · refine (lintegral_mono fun s ↦ lintegral_mono fun ξ ↦ le_self_add).trans_lt (hψ t ht R hR)
  · rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
    · simp [IooENN_zero]
    obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
    have hle : volume.restrict (IooENN T) ≤
        Measure.sum (fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k))) := by
      rw [hTseq_union]; exact Measure.restrict_iUnion_le
    refine ae_mono hle (Measure.ae_sum_iff.mpr fun k ↦ ?_)
    have hT' : Tseq k ∈ IooENN T := ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩
    let μT' := volume.restrict (Ioo 0 (Tseq k))
    have hμ_le : μT' ≤ volume.restrict (IooENN T) :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hm_bound : ∀ m : ℕ, ∀ᵐ s ∂μT',
        ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1), ‖ψ (s, ξ)‖ₑ ^ 2 ∂volume < ⊤ := fun m ↦ by
      have htot := hψ (Tseq k) hT' ((m : ℝ) + 1) (by positivity)
      have h2 : ∫⁻ s in Ioo 0 (Tseq k), ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1),
          ‖ψ (s, ξ)‖ₑ ^ 2 * (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0))
          ∂volume ∂volume < ⊤ :=
        (lintegral_mono fun s ↦ lintegral_mono fun ξ ↦ le_add_self).trans_lt htot
      have hpsi_sq_meas : AEMeasurable (fun p : ℝ × E ↦ ‖ψ p‖ₑ ^ 2)
          (μT'.prod (volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))) :=
        (hψ_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)).eNorm.pow_const 2
      have hmeas_int : AEMeasurable (fun s ↦ ∫⁻ ξ in Metric.ball (0 : E) ((m : ℝ) + 1),
          ‖ψ (s, ξ)‖ₑ ^ 2 * (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0)) ∂volume)
          μT' :=
        AEMeasurable.lintegral_prod_right' (hpsi_sq_meas.mul
          (((ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).aemeasurable.div
            (ENNReal.measurable_ofReal.comp_aemeasurable
              ((measurable_id.max measurable_const).comp_aemeasurable
                (hw.aemeasurable.mono_measure hμ_le)))).comp_fst))
      have hae_fin := ae_lt_top' hmeas_int h2.ne
      have hpsi_slice : ∀ᵐ s ∂μT',
          AEMeasurable (fun ξ : E ↦ ‖ψ (s, ξ)‖ₑ ^ 2)
            (volume.restrict (Metric.ball (0 : E) ((m : ℝ) + 1))) :=
        ((hψ_meas.mono_measure (Measure.prod_mono hμ_le Measure.restrict_le_self)).prodMk_left).mono
          fun _ hs ↦ hs.eNorm.pow_const 2
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hw.ae_pos,
        hpsi_slice, hae_fin] with s hs hs_pos hslice hs_fin
      have hwt_pos : 0 < ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (w s) 0) :=
        ENNReal.div_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs.1)).ne' ENNReal.ofReal_ne_top
      rw [lintegral_mul_const'' _ hslice] at hs_fin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hwt_pos.ne'] at hs_fin
      exact (lt_irrefl ⊤) hs_fin
    filter_upwards [ae_all_iff.mpr hm_bound] with s hs R hR
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have hball_sub : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) ((m : ℝ) + 1) :=
      Metric.ball_subset_ball (hm.le.trans (by linarith))
    exact (lintegral_mono_set hball_sub).trans_lt (hs m)

/-- Source-symbol local integrability condition:
`∫_{B_R} ∫_0^t |ψ(ρ, ξ)| ∫_0^ρ |ℱ[f(s, ·)](ξ)| ds dρ dξ < ∞` for all `R > 0` and
`t ∈ (0, T)`. -/
@[expose]
def IsSourceCompatibleSymbol (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ t : ℝ, t ∈ IooENN T →
    ∫⁻ ξ in Metric.ball (0 : E) R, ∫⁻ ρ in Ioo 0 t,
      ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ,
        ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume
      ∂volume ∂volume < ⊤

/-- Definitional unfolding of `IsSourceCompatibleSymbol`. -/
theorem isSourceCompatibleSymbol_def (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) :
    IsSourceCompatibleSymbol T ψ f =
      (∀ (R : ℝ), 0 < R → ∀ t : ℝ, t ∈ IooENN T →
        ∫⁻ ξ in Metric.ball (0 : E) R, ∫⁻ ρ in Ioo 0 t,
          ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ,
            ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume
          ∂volume ∂volume < ⊤) := rfl

/-- Solution-symbol local integrability condition:
`∫_0^t ∫_{B_R} |ψ(s, ξ)| |ℱ[u(s, ·)](ξ)| dξ ds < ∞` for all `R > 0` and `t ∈ (0, T)`. -/
@[expose]
def IsSolutionSymbolIntegrable (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ t : ℝ, t ∈ IooENN T →
    ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
      ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ)‖ₑ
      ∂volume ∂volume < ⊤

/-- Definitional unfolding of `IsSolutionSymbolIntegrable`. -/
theorem isSolutionSymbolIntegrable_def (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) :
    IsSolutionSymbolIntegrable T ψ u =
      (∀ (R : ℝ), 0 < R → ∀ t : ℝ, t ∈ IooENN T →
        ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖ψ (s, ξ)‖ₑ * ‖sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ)‖ₑ
          ∂volume ∂volume < ⊤) := rfl

/-- Strong source compatibility condition: on `(0, t)` for every `t ∈ (0, T)`,
`ρ ↦ ‖ξ ↦ |ψ(ρ, ξ)| ∫_0^ρ |ℱ[f(s, ·)](ξ)| ds‖_{L²(E)}` lies in `L¹(0, t)` and
`(ρ, ξ) ↦ |ψ(ρ, ξ)| ∫_0^ρ |ℱ[f(s, ·)](ξ)| ds` lies in `L¹((0, t) × E)`. -/
@[expose]
def IsStrongSourceCompatible (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) : Prop :=
  ∀ t : ℝ, t ∈ IooENN T →
    (∫⁻ ρ in Ioo 0 t, (∫⁻ ξ : E,
      (‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ,
        ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ)
      ∂volume) ^ (1 / 2 : ℝ) ∂volume) < ⊤ ∧
    (∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E,
      ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ,
        ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume
      ∂volume ∂volume) < ⊤

/-- Definitional unfolding of `IsStrongSourceCompatible`. -/
theorem isStrongSourceCompatible_def (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) :
    IsStrongSourceCompatible T ψ f =
      (∀ t : ℝ, t ∈ IooENN T →
        (∫⁻ ρ in Ioo 0 t, (∫⁻ ξ : E,
          (‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ,
            ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ)
          ∂volume) ^ (1 / 2 : ℝ) ∂volume) < ⊤ ∧
        (∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E,
          ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ,
            ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume
          ∂volume ∂volume) < ⊤) := rfl

/-- `IsStrongSourceCompatible T ψ f` implies `IsSourceCompatibleSymbol T ψ f` whenever `ψ` is
jointly measurable on `(0, T) × E`. -/
theorem IsStrongSourceCompatible.isSourceCompatibleSymbol {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hf : IsStrongSourceCompatible T ψ f) : IsSourceCompatibleSymbol T ψ f := by
  intro R _ t ht
  let μT := volume.restrict (IooENN T)
  let μt := volume.restrict (Ioo 0 t)
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  let F₀ := (aestronglyMeasurable_sliceBochnerFourier μT f).mk _
  have hF₀_m : Measurable F₀ :=
    (aestronglyMeasurable_sliceBochnerFourier μT f).stronglyMeasurable_mk.measurable
  let I : ℝ × E → ℝ≥0∞ := fun p ↦ ∫⁻ s in Ioo 0 p.1, ‖F₀ (s, p.2)‖ₑ ∂volume
  have hI_m : Measurable I := by
    let K : (ℝ × E) × ℝ → ℝ≥0∞ := fun q ↦
      {q' : (ℝ × E) × ℝ | q'.2 < q'.1.1 ∧ 0 < q'.2}.indicator (fun q' ↦ ‖F₀ (q'.2, q'.1.2)‖ₑ) q
    have hK_m : Measurable K :=
      ((hF₀_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).eNorm).indicator
        ((measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
          (measurableSet_lt measurable_const measurable_snd))
    have heq : I = fun p ↦ ∫⁻ s : ℝ, K (p, s) ∂volume := by
      ext ⟨ρ, ξ⟩
      dsimp only [I, K]
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo 0 ρ
      · have hs' : s < ρ ∧ 0 < s := ⟨hs.2, hs.1⟩
        simp [hs, hs']
      · have hs' : ¬ (s < ρ ∧ 0 < s) := fun h ↦ hs ⟨h.2, h.1⟩
        simp [hs, hs']
    rw [heq]
    exact hK_m.lintegral_prod_right'
  have hI_ae : (fun p : ℝ × E ↦ ∫⁻ s in Ioo 0 p.1, ‖sliceBochnerFourier μT f (s, p.2)‖ₑ ∂volume)
      =ᵐ[μt.prod volume] I := by
    have hF_ae : (fun z : ℝ × E ↦ ‖sliceBochnerFourier μT f z‖ₑ) =ᵐ[μt.prod volume]
        fun z ↦ ‖F₀ z‖ₑ :=
      ae_mono (Measure.prod_mono hμ_le le_rfl)
        ((aestronglyMeasurable_sliceBochnerFourier μT f).ae_eq_mk.mono fun z hz ↦ by
          dsimp only; rw [hz])
    have hswap : ∀ᵐ ξ : E ∂volume, ∀ᵐ s : ℝ ∂μt,
        ‖sliceBochnerFourier μT f (s, ξ)‖ₑ = ‖F₀ (s, ξ)‖ₑ :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := volume) (ν := μt)).quasiMeasurePreserving.ae hF_ae)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μt) (ν := (volume : Measure E))).ae
      (ae_restrict_mem measurableSet_Ioo),
      (Measure.quasiMeasurePreserving_snd (μ := μt) (ν := (volume : Measure E))).ae hswap] with
      ⟨ρ, ξ⟩ hρ hξ
    have hsub_ρ : volume.restrict (Ioo 0 ρ) ≤ μt :=
      Measure.restrict_mono (Ioo_subset_Ioo_right hρ.2.le) le_rfl
    exact lintegral_congr_ae (ae_mono hsub_ρ hξ)
  let G : ℝ × E → ℝ≥0∞ := fun p ↦
    ‖ψ p‖ₑ * ∫⁻ s in Ioo 0 p.1, ‖sliceBochnerFourier μT f (s, p.2)‖ₑ ∂volume
  have hG_m : AEMeasurable G (μt.prod volume) :=
    ((hψ.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.mul
      hI_m.aemeasurable).congr (by
        filter_upwards [hI_ae] with p hp; dsimp only [G, Pi.mul_apply]; rw [hp])
  have hG_swap : AEMeasurable (Function.uncurry fun ξ ρ ↦ G (ρ, ξ)) (volume.prod μt) :=
    hG_m.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := volume) (ν := μt)).quasiMeasurePreserving
  calc ∫⁻ ξ in Metric.ball (0 : E) R, ∫⁻ ρ in Ioo 0 t, G (ρ, ξ) ∂volume ∂volume
      ≤ ∫⁻ ξ : E, ∫⁻ ρ in Ioo 0 t, G (ρ, ξ) ∂volume ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E, G (ρ, ξ) ∂volume ∂volume :=
        lintegral_lintegral_swap hG_swap
    _ < ⊤ := (hf t ht).2

end Assumptions

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier-side Duhamel integral:
`duhamelFourier T ψ f (t, ξ) = ∫_0^t exp(∫_s^t ψ(r, ξ) dr) ℱ[f(s, ·)](ξ) ds`. -/
@[expose]
def duhamelFourier (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) : ℝ × E → ℂ := fun p ↦
  ∫ s in Ioo 0 p.1,
    Complex.exp (∫ r in Ioo s p.1, ψ (r, p.2)) *
      sliceBochnerFourier (volume.restrict (IooENN T)) f (s, p.2)

/-- Definitional unfolding of `duhamelFourier`. -/
theorem duhamelFourier_def (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) (p : ℝ × E) :
    duhamelFourier T ψ f p =
      ∫ s in Ioo 0 p.1,
        Complex.exp (∫ r in Ioo s p.1, ψ (r, p.2)) *
          sliceBochnerFourier (volume.restrict (IooENN T)) f (s, p.2) := rfl

/-- Physical-space Duhamel candidate solution `ℱₓ⁻¹ [ duhamelFourier T ψ f ]`, obtained by
applying the slicewise inverse Bochner–Plancherel Fourier transform to `duhamelFourier T ψ f`.
-/
@[expose]
def duhamelCandidate (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) : ℝ × E → ℂ :=
  sliceBochnerFourierInv (volume.restrict (IooENN T)) (duhamelFourier T ψ f)

/-- Definitional unfolding of `duhamelCandidate`. -/
theorem duhamelCandidate_def (T : ℝ≥0∞) (ψ f : ℝ × E → ℂ) :
    duhamelCandidate T ψ f =
      sliceBochnerFourierInv (volume.restrict (IooENN T)) (duhamelFourier T ψ f) := rfl

end Duhamel

end Papers.arxiv_2608_19717
