module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.Pierce
public import PaperLib.InformationTheory.VectorQuantization.ZadorLower
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregmanCompact
public import Papers.arxiv_2604_02354.ZadorBregmanProxy
public import Papers.arxiv_2604_02354.ZadorBregmanProxyAsymptotics
public import Papers.arxiv_2604_02354.ZadorBregmanStep5

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Bregman Zador Theorem (`thm:ZadorBregman(a),(b)` and Shrinking-Domain Trick)

Completes Section 4.1 (`thm:ZadorBregman(a),(b)` and the shrinking-domain remark) and Section 5.2
Step 8 of Boutoille and Pagès (*Zador Theorem for optimal quantization with respect to Bregman
divergences*, `arXiv:2604.02354`):

1. **Universal Lower Bound (`thm:ZadorBregman(b)`)**:
   - Unconditional `ℝ≥0∞` lower bounds `le_liminf_bregmanOptQuantDistortion` and
     `le_liminf_bregmanOptQuantError` for any finite Borel measure supported on `U`, requiring
     neither moment assumptions nor Hessian operator-norm boundedness.
   - Real-valued counterparts `le_liminf_realBregmanOptQuantDistortion` and
     `le_liminf_realBregmanOptQuantError` (guarded against `⊤ ↦ 0` truncation by `liminf < ⊤`).
2. **Sub-Quadratic Growth, Shrinking-Domain Trick, and Sharp Rate (`thm:ZadorBregman(a)`)**:
   - `exists_abs_le_one_add_norm_sq_of_norm_hessianOp_le` (`|F(ξ)| ≤ C(1 + ‖ξ‖^2)`) and
     `lintegral_enorm_rpow_lt_top_of_rintegZador` (`eq:rintegZador` → `eq:rintegZador2`).
   - `tendsto_realBregmanOptQuantDistortion_on_convex_subset` and
     `tendsto_realBregmanOptQuantError_on_convex_subset` (*Shrinking `U` may again help*).
   - Headline `tendsto_realBregmanOptQuantError_zadorBregman`,
     `tendsto_realBregmanOptQuantDistortion_zadorBregman`, and `Measure.support`-phrased
     `tendsto_realBregmanOptQuantError_zadorBregman_support` (`thm:ZadorBregman(a)`).
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Universal Lower Bound (`thm:ZadorBregman(b)`) -/

section UniversalLowerBound

variable {d : ℕ}

/-- Measurability of `A.indicator f` for any measurable set `A` on which `f` is continuous. -/
theorem measurable_indicator_of_continuousOn_measurableSet
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f A) :
    Measurable (A.indicator f) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hcont_sub : Continuous (A.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  by_cases h0 : (0 : ℝ) ∈ V
  · obtain ⟨F_sub, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp
      (hV.isClosed_compl.preimage hcont_sub)
    have hpre : (A.indicator f) ⁻¹' Vᶜ = A ∩ F_sub := by
      ext ξ
      by_cases hξ : ξ ∈ A
      · have hmem : ξ ∈ F_sub ↔ f ξ ∉ V := Set.ext_iff.mp hF_eq ⟨ξ, hξ⟩
        simp [hξ, hmem.symm]
      · simp [hξ, h0]
    rw [← MeasurableSet.compl_iff, ← Set.preimage_compl, hpre]
    exact hA.inter hF_closed.measurableSet
  · obtain ⟨U_sub, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hV.preimage hcont_sub)
    have hpre : (A.indicator f) ⁻¹' V = A ∩ U_sub := by
      ext ξ
      by_cases hξ : ξ ∈ A
      · have hmem : ξ ∈ U_sub ↔ f ξ ∈ V := Set.ext_iff.mp hU_eq ⟨ξ, hξ⟩
        simp [hξ, hmem.symm]
      · simp [hξ, h0]
    rw [hpre]
    exact hA.inter hU_open.measurableSet

/-- If `P Uᶜ = 0` for an open set `U`, then `P.rnDeriv volume = 0` `volume`-a.e. outside `U`. -/
theorem rnDeriv_ae_zero_outside {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0) :
    ∀ᵐ ξ ∂volume, ξ ∉ U → P.rnDeriv volume ξ = 0 := by
  have hwd_le : volume.withDensity (P.rnDeriv volume) ≤ P := Measure.le_iff.mpr fun s _ ↦ by
    conv_rhs => rw [Measure.haveLebesgueDecomposition_add P volume]
    rw [FunLike.coe_add, Pi.add_apply]; exact le_add_self
  have hlint0 : ∫⁻ ξ in Uᶜ, P.rnDeriv volume ξ ∂volume = 0 := by
    rw [← withDensity_apply _ hU.isClosed_compl.measurableSet]
    exact le_antisymm ((hwd_le Uᶜ).trans_eq hPU) zero_le
  exact (ae_restrict_iff' hU.isClosed_compl.measurableSet).mp
    ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv P volume)).mp hlint0)

/-- **Universal Lower Bound (`thm:ZadorBregman(b)`, Distortion Form in `ℝ≥0∞`)**:
for every finite Borel measure `P` supported on `U` (`P Uᶜ = 0`), without moment or Hessian
boundedness hypotheses,
`bregmanZadorConst F P r ≤ liminf_{n → ∞} n^(r/d) * bregmanOptQuantDistortion F P U r n`. -/
theorem le_liminf_bregmanOptQuantDistortion (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0) :
    bregmanZadorConst F P r ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        bregmanOptQuantDistortion F P U r n) atTop := by
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hq0 : 0 < q := by positivity
  let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin d))
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (P.rnDeriv volume ξ).toReal
  have hh_nn : ∀ ξ, 0 ≤ h ξ := fun _ ↦ ENNReal.toReal_nonneg
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv P volume).ennreal_toReal
  have hh_int : Integrable h volume := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv P volume).aemeasurable
    (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne
  have hae_rn : (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume] P.rnDeriv volume :=
    (Measure.rnDeriv_lt_top P volume).mono fun _ hlt ↦ ENNReal.ofReal_toReal hlt.ne
  have hae_U := rnDeriv_ae_zero_outside hU P hPU
  let det_U : EuclideanSpace ℝ (Fin d) → ℝ := U.indicator fun ξ ↦ (hessianMatrix F ξ).det
  have hdetU_meas : Measurable det_U :=
    measurable_indicator_of_continuousOn_measurableSet hU.measurableSet
      (Continuous.matrix_det continuous_id |>.comp_continuousOn (continuousOn_hessianMatrix hU hF))
  let g_U : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦
    (ENNReal.ofReal (det_U ξ) ^ (r / (2 * (d : ℝ))) * P.rnDeriv volume ξ) ^ p
  have hgU_meas : Measurable g_U :=
    ((hdetU_meas.ennreal_ofReal.pow_const _).mul (Measure.measurable_rnDeriv P volume)).pow_const p
  let g_enn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦
    (ENNReal.ofReal ((hessianMatrix F ξ).det) ^ (r / (2 * (d : ℝ))) * P.rnDeriv volume ξ) ^ p
  have hg_ae : g_enn =ᵐ[volume] g_U := hae_U.mono fun ξ hξ0 ↦ by
    by_cases hξ : ξ ∈ U
    · simp [g_enn, g_U, det_U, Set.indicator_of_mem hξ]
    · simp [g_enn, g_U, hξ0 hξ, ENNReal.zero_rpow_of_pos hp0]
  let u_enn : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * bregmanOptQuantDistortion F P U r n
  have hk_le : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) *
      hypercubeConstantENNReal d N r *
      (∫⁻ ξ, (compactExhaustion U k).indicator g_U ξ ∂volume) ^ q ≤
      Filter.liminf u_enn atTop := fun k ↦ by
    let K_k := compactExhaustion U k
    have hKk_comp : IsCompact K_k := isCompact_compactExhaustion U k
    have hKk_sub : K_k ⊆ U := compactExhaustion_subset U k
    have hKk_meas : MeasurableSet K_k := hKk_comp.isClosed.measurableSet
    let ν_k := volume.withDensity (K_k.indicator (P.rnDeriv volume))
    have hνk_le : ν_k ≤ P := Measure.le_iff.mpr fun s hs ↦ by
      rw [withDensity_apply _ hs]
      have h1 : ∫⁻ ξ in s, K_k.indicator (P.rnDeriv volume) ξ ∂volume ≤
          ∫⁻ ξ in s, P.rnDeriv volume ξ ∂volume :=
        lintegral_mono fun ξ ↦ by by_cases hξ : ξ ∈ K_k <;> simp [hξ]
      refine h1.trans ?_
      rw [← withDensity_apply _ hs]
      conv_rhs => rw [Measure.haveLebesgueDecomposition_add P volume]
      rw [FunLike.coe_add, Pi.add_apply]; exact le_add_self
    have : IsFiniteMeasure ν_k := ⟨(hνk_le Set.univ).trans_lt (measure_lt_top P _)⟩
    have hνk_compl : ν_k K_kᶜ = 0 := by
      rw [withDensity_apply _ hKk_meas.compl]
      have hz : ∫⁻ ξ in K_kᶜ, K_k.indicator (P.rnDeriv volume) ξ ∂volume =
          ∫⁻ _ξ in K_kᶜ, (0 : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun hKk_meas.compl fun ξ hξ ↦ by
          simp [show ξ ∉ K_k from hξ]
      exact hz.trans (by simp)
    have ht_real := tendsto_realBregmanOptQuantDistortion_of_isCompact_support hd hr hUne hU
      hUconv hF hPos ν_k hKk_comp hKk_sub hνk_compl
    have ht_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F ν_k U r n))
        atTop (𝓝 (ENNReal.ofReal (realBregmanZadorConst F ν_k r))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ht_real
    have hev_le : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F ν_k U r n) ≤
          u_enn n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hfin : bregmanOptQuantDistortion F ν_k U r n < ⊤ := by
        by_cases hne : K_k.Nonempty
        · exact bregmanOptQuantDistortion_proxy_lt_top hU hF hKk_comp hKk_sub hne hνk_compl hr.le hn
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have h0 : ν_k = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hne] using hνk_compl)
          obtain ⟨a₀, ha₀⟩ := hUne
          exact (bregmanOptQuantDistortion_le_of_subset F ν_k U r (by simpa using ha₀)
            (Finset.singleton_nonempty a₀) (by simpa using hn)).trans_lt
              (by simp [bregmanQuantDistortion_singleton, h0])
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        realBregmanOptQuantDistortion_def, ENNReal.ofReal_toReal hfin.ne]
      exact mul_le_mul_right (optQuantizationDistortion_mono_measure _ hνk_le U r n) _
    have hlim_ν := ht_enn.liminf_eq.symm.trans_le (Filter.liminf_le_liminf hev_le)
    refine le_trans ?_ hlim_ν
    have hrn_ν : ν_k.rnDeriv volume =ᵐ[volume] K_k.indicator (P.rnDeriv volume) :=
      Measure.rnDeriv_withDensity volume ((Measure.measurable_rnDeriv P volume).indicator hKk_meas)
    let f_k : EuclideanSpace ℝ (Fin d) → ℝ :=
      K_k.indicator fun ξ ↦ ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) * h ξ) ^ p
    have hf_ae : (fun ξ ↦ ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
        (ν_k.rnDeriv volume ξ).toReal) ^ p) =ᵐ[volume] f_k :=
      hrn_ν.mono fun ξ hξ ↦ by
        dsimp only [f_k]; rw [hξ]
        by_cases hm : ξ ∈ K_k
        · simp [hm, h]
        · simp [hm, Real.zero_rpow hp0.ne']
    have hf_nn : ∀ ξ, 0 ≤ f_k ξ := fun ξ ↦ Set.indicator_nonneg (fun y hy ↦
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hPos y (hKk_sub hy)).det_pos.le _)
        (hh_nn y)) p) ξ
    have hf_int : Integrable f_k volume := by
      have hcont_det : ContinuousOn (fun y ↦ (hessianMatrix F y).det ^ (r / (2 * (d : ℝ)))) K_k :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
          (Continuous.matrix_det continuous_id |>.comp_continuousOn
            ((continuousOn_hessianMatrix hU hF).mono hKk_sub))
      have hfk_meas : Measurable f_k := by
        have heq : f_k = fun ξ ↦ (K_k.indicator (fun y ↦
            (hessianMatrix F y).det ^ (r / (2 * (d : ℝ)))) ξ * K_k.indicator h ξ) ^ p := by
          ext ξ; by_cases hm : ξ ∈ K_k <;> simp [f_k, hm, Real.zero_rpow hp0.ne']
        rw [heq]
        exact ((measurable_indicator_of_continuousOn_measurableSet hKk_meas hcont_det).mul
          (hh_meas.indicator hKk_meas)).pow_const p
      obtain ⟨C_k, hCk_nn, hCk_le⟩ : ∃ C_k : ℝ, 0 ≤ C_k ∧
          ∀ y ∈ K_k, (hessianMatrix F y).det ^ (r / (2 * (d : ℝ))) ≤ C_k := by
        by_cases hne : K_k.Nonempty
        · obtain ⟨y₀, hy₀, hmax⟩ := hKk_comp.exists_isMaxOn hne hcont_det
          exact ⟨_, Real.rpow_nonneg (hPos y₀ (hKk_sub hy₀)).det_pos.le _, fun _ hy ↦ hmax hy⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨0, le_rfl, fun _ hy ↦ absurd (hne ▸ hy) (Set.notMem_empty _)⟩
      have hvol_Kk : volume K_k < ⊤ := by
        have hsub_box : K_k ⊆ symmBox d (k : ℝ) := by
          dsimp only [K_k]; rw [compactExhaustion_def]; exact Set.inter_subset_left
        refine (measure_mono hsub_box).trans_lt ?_
        rw [symmBox_eq_boxClosed, volume_boxClosed _ (by positivity)]; exact ENNReal.ofReal_lt_top
      have hdom : Integrable (fun ξ ↦ K_k.indicator (fun _ ↦ (1 : ℝ)) ξ + C_k * h ξ) volume :=
        ((integrableOn_const hvol_Kk.ne).integrable_indicator hKk_meas).add (hh_int.const_mul C_k)
      refine hdom.mono' hfk_meas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ξ)]
      by_cases hm : ξ ∈ K_k
      · simp only [f_k, Set.indicator_of_mem hm]
        let t := (hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) * h ξ
        have ht_nn : 0 ≤ t := mul_nonneg
          (Real.rpow_nonneg (hPos ξ (hKk_sub hm)).det_pos.le _) (hh_nn ξ)
        have ht_le : t ≤ C_k * h ξ := mul_le_mul_of_nonneg_right (hCk_le ξ hm) (hh_nn ξ)
        by_cases ht1 : t ≤ 1
        · exact (Real.rpow_le_one ht_nn ht1 hp0.le).trans
            (le_add_of_nonneg_right (mul_nonneg hCk_nn (hh_nn ξ)))
        · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1) hp1).trans_eq
            (Real.rpow_one t)).trans (ht_le.trans (le_add_of_nonneg_left zero_le_one))
      · simp only [f_k, Set.indicator_of_notMem hm]; positivity
    have hI_eq : ∫⁻ ξ, K_k.indicator g_U ξ ∂volume = ENNReal.ofReal (∫ ξ, f_k ξ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)]
      refine lintegral_congr_ae (hae_rn.mono fun ξ hξ_rn ↦ ?_)
      by_cases hm : ξ ∈ K_k
      · have hdet_pos := (hPos ξ (hKk_sub hm)).det_pos
        simp only [f_k, g_U, det_U, Set.indicator_of_mem hm, Set.indicator_of_mem (hKk_sub hm)]
        rw [← hξ_rn, ENNReal.ofReal_rpow_of_nonneg hdet_pos.le (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hdet_pos.le _),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hdet_pos.le _) (hh_nn ξ))
            hp0.le]
      · simp [f_k, hm]
    rw [realBregmanZadorConst_def, integral_congr_ae hf_ae,
      ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (by rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul (by positivity), ofReal_hypercubeConstant N hr,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hf_nn) hq0.le, ← hI_eq]
  have ht_lint : Tendsto (fun k : ℕ ↦ ∫⁻ ξ, (compactExhaustion U k).indicator g_U ξ ∂volume)
      atTop (𝓝 (∫⁻ ξ, g_U ξ ∂volume)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hgU_meas.indicator
        (isCompact_compactExhaustion U k).isClosed.measurableSet).aemeasurable)
      (ae_of_all _ fun ξ k₁ k₂ hk ↦ Set.indicator_le_indicator_of_subset
        (monotone_compactExhaustion U hk) (fun _ ↦ zero_le) ξ)
      (hae_U.mono fun ξ hξ0 ↦ ?_)
    by_cases hξ : ξ ∈ U
    · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (iUnion_compactExhaustion_eq hU ▸ hξ)
      exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦
        Set.indicator_of_mem (monotone_compactExhaustion U hk hk₀) g_U
    · have hg0 : g_U ξ = 0 := by simp [g_U, hξ0 hξ, ENNReal.zero_rpow_of_pos hp0]
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ by
        rw [hg0, Set.indicator_of_notMem (fun hm ↦ hξ (compactExhaustion_subset U k hm))]
  have ht_lhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) *
      hypercubeConstantENNReal d N r *
      (∫⁻ ξ, (compactExhaustion U k).indicator g_U ξ ∂volume) ^ q)
      atTop (𝓝 (bregmanZadorConst F P r)) := by
    rw [bregmanZadorConst_def, lintegral_congr_ae hg_ae]
    exact ENNReal.Tendsto.const_mul
      (((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp ht_lint)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hypercubeConstantENNReal_lt_top N hr).ne))
  exact le_of_tendsto ht_lhs (Eventually.of_forall hk_le)

/-- **Universal Lower Bound (`thm:ZadorBregman(b)`, `L^r`-Error Form in `ℝ≥0∞`)**:
for every finite Borel measure `P` supported on `U`,
`bregmanZadorConst F P r ^ (1 / r) ≤ liminf_{n → ∞} n^(1/d) * bregmanOptQuantError F P U r n`. -/
theorem le_liminf_bregmanOptQuantError (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0) :
    bregmanZadorConst F P r ^ (1 / r) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
        bregmanOptQuantError F P U r n) atTop := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := fun x ↦ x ^ (1 / r)
      invFun := fun x ↦ x ^ r
      left_inv := fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      right_inv := fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      map_rel_iff' := fun {_ _} ↦ ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hr) }
  have hlow := e.monotone (le_liminf_bregmanOptQuantDistortion hd hr hUne hU hUconv hF hPos P hPU)
  rw [e.liminf_apply] at hlow
  refine hlow.trans_eq (Filter.liminf_congr (Eventually.of_forall fun n ↦ ?_))
  change (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      bregmanOptQuantDistortion F P U r n) ^ (1 / r) =
    ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) * bregmanOptQuantError F P U r n
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (one_div_nonneg.mpr hr.le),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    bregmanOptQuantDistortion_def, ← optQuantizationError_def, ← bregmanOptQuantError_def]

private lemma ofReal_realBregmanZadorConst_eq (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0)
    (hfin : bregmanZadorConst F P r < ⊤) :
    0 ≤ realBregmanZadorConst F P r ∧
      ENNReal.ofReal (realBregmanZadorConst F P r) = bregmanZadorConst F P r := by
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin d))
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (P.rnDeriv volume ξ).toReal
  have hh_nn : ∀ ξ, 0 ≤ h ξ := fun _ ↦ ENNReal.toReal_nonneg
  have hae_rn : (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume] P.rnDeriv volume :=
    (Measure.rnDeriv_lt_top P volume).mono fun _ hlt ↦ ENNReal.ofReal_toReal hlt.ne
  have hae_U := rnDeriv_ae_zero_outside hU P hPU
  let g_enn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦
    (ENNReal.ofReal ((hessianMatrix F ξ).det) ^ (r / (2 * (d : ℝ))) * P.rnDeriv volume ξ) ^ p
  let f_real : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) * h ξ) ^ p
  have hpre_pos : 0 < ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) * hypercubeConstantENNReal d N r :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (hypercubeConstantENNReal_pos hd N (fun _ hx ↦ norm_eq_zero.mp hx) hr).ne'
  have hI_lt_top : ∫⁻ ξ, g_enn ξ ∂volume < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [bregmanZadorConst_def, htop, ENNReal.top_rpow_of_pos hq0,
      ENNReal.mul_top hpre_pos.ne'] at hfin
    exact hfin.false
  have hf_nn_ae : 0 ≤ᵐ[volume] f_real := hae_U.mono fun ξ hξ0 ↦ by
    by_cases hξ : ξ ∈ U
    · exact Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (hPos ξ hξ).det_pos.le _) (hh_nn ξ)) p
    · simp [f_real, h, hξ0 hξ, Real.zero_rpow hp0.ne']
  have hf_ofReal_ae : (fun ξ ↦ ENNReal.ofReal (f_real ξ)) =ᵐ[volume] g_enn :=
    (hae_rn.and hae_U).mono fun ξ ⟨hξ_rn, hξ0⟩ ↦ by
      by_cases hξ : ξ ∈ U
      · have hdet_pos := (hPos ξ hξ).det_pos
        dsimp only [f_real, g_enn]
        rw [← hξ_rn, ENNReal.ofReal_rpow_of_nonneg hdet_pos.le (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hdet_pos.le _),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hdet_pos.le _) (hh_nn ξ))
            hp0.le]
      · simp [f_real, g_enn, h, hξ0 hξ, Real.zero_rpow hp0.ne', ENNReal.zero_rpow_of_pos hp0]
  have hf_aemeas : AEStronglyMeasurable f_real volume := by
    let f_U : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
      (U.indicator (fun y ↦ (hessianMatrix F y).det ^ (r / (2 * (d : ℝ)))) ξ * h ξ) ^ p
    have hfU_meas : Measurable f_U :=
      ((measurable_indicator_of_continuousOn_measurableSet hU.measurableSet
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
          (Continuous.matrix_det continuous_id |>.comp_continuousOn
            (continuousOn_hessianMatrix hU hF)))).mul
              (Measure.measurable_rnDeriv P volume).ennreal_toReal).pow_const p
    exact hfU_meas.aestronglyMeasurable.congr (hae_U.mono fun ξ hξ0 ↦ by
      by_cases hξ : ξ ∈ U
      · simp [f_U, f_real, Set.indicator_of_mem hξ]
      · simp [f_U, f_real, h, hξ0 hξ, Real.zero_rpow hp0.ne'])
  have hf_int : Integrable f_real volume := ⟨hf_aemeas, hasFiniteIntegral_iff_eNorm.mpr (by
    have hen : (fun ξ ↦ ‖f_real ξ‖ₑ) =ᵐ[volume] g_enn :=
      (hf_nn_ae.and hf_ofReal_ae).mono fun ξ ⟨hnn, heq⟩ ↦ by
        rw [Pi.zero_apply] at hnn
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
        exact heq
    rwa [lintegral_congr_ae hen])⟩
  have hI_eq : ENNReal.ofReal (∫ ξ, f_real ξ) = ∫⁻ ξ, g_enn ξ ∂volume :=
    (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn_ae).trans (lintegral_congr_ae hf_ofReal_ae)
  have hI_nn : 0 ≤ ∫ ξ, f_real ξ := integral_nonneg_of_ae hf_nn_ae
  have hQ_nn : 0 ≤ hypercubeConstant d N r := by
    rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg
  have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r / 2)) := Real.rpow_nonneg zero_le_two _
  refine ⟨?_, ?_⟩
  · rw [realBregmanZadorConst_def]
    exact mul_nonneg (mul_nonneg h2_nn hQ_nn) (Real.rpow_nonneg hI_nn q)
  · rw [realBregmanZadorConst_def, bregmanZadorConst_def,
      ENNReal.ofReal_mul (mul_nonneg h2_nn hQ_nn), ENNReal.ofReal_mul h2_nn,
      ofReal_hypercubeConstant N hr, ← ENNReal.ofReal_rpow_of_nonneg hI_nn hq0.le, hI_eq]

/-- **Real-Valued Universal Lower Bound (`thm:ZadorBregman(b)`, Distortion Form)**, guarded by
`liminf < ⊤` against `.toReal` `⊤ ↦ 0` truncation. -/
theorem le_liminf_realBregmanOptQuantDistortion (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0)
    (hlim : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      bregmanOptQuantDistortion F P U r n) atTop < ⊤) :
    realBregmanZadorConst F P r ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F P U r n) atTop := by
  have hlow_enn := le_liminf_bregmanOptQuantDistortion hd hr hUne hU hUconv hF hPos P hPU
  obtain ⟨hZ_nn, hZ_eq⟩ := ofReal_realBregmanZadorConst_eq hd hr hU hF hPos P hPU
    (hlow_enn.trans_lt hlim)
  obtain ⟨M, _, hM_lim, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlim
  have hM_pos : 0 < M := ENNReal.ofReal_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ _).trans_lt hM_lim)
  have hfreq : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      bregmanOptQuantDistortion F P U r n < ENNReal.ofReal M :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hM_lim
  obtain ⟨n₀, hn₀_lt, hn₀_1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀_1
  have hopt_n₀ : bregmanOptQuantDistortion F P U r n₀ < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn₀_pos _)).ne']
      at hn₀_lt
    exact (hn₀_lt.trans ENNReal.ofReal_lt_top).false
  have hev_fin : ∀ᶠ n : ℕ in atTop, bregmanOptQuantDistortion F P U r n < ⊤ := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (optQuantizationDistortion_antitone_card _ P U r hn).trans_lt hopt_n₀
  have hfreq_real : ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n ≤ M := by
    refine (hfreq.and_eventually hev_fin).mono fun n ⟨hlt, hfin⟩ ↦ ?_
    rw [← ENNReal.ofReal_toReal hfin.ne, ← realBregmanOptQuantDistortion_def,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hlt).le
  have hcobdd := Filter.IsCoboundedUnder.of_frequently_le hfreq_real
  have hu_nn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n :=
    fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realBregmanOptQuantDistortion_nonneg _ _ _ _ _)
  by_cases hZ0 : realBregmanZadorConst F P r = 0
  · rw [hZ0]; exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall hu_nn)
  · have hZ_pos : 0 < realBregmanZadorConst F P r := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
    refine le_of_forall_lt fun a ha ↦ ?_
    let b := (a + realBregmanZadorConst F P r) / 2
    have hb_lt : ENNReal.ofReal b < Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * bregmanOptQuantDistortion F P U r n) atTop :=
      lt_of_lt_of_le (hZ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hZ_pos).mpr (by dsimp [b]; linarith))
        hlow_enn
    have hev_b : ∀ᶠ n : ℕ in atTop,
        b ≤ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n := by
      filter_upwards [Filter.eventually_lt_of_lt_liminf hb_lt, hev_fin] with n hlt hfin
      rw [← ENNReal.ofReal_toReal hfin.ne, ← realBregmanOptQuantDistortion_def,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlt
      exact (ENNReal.ofReal_le_ofReal_iff (hu_nn n)).mp hlt.le
    exact (by dsimp [b]; linarith : a < b).trans_le (Filter.le_liminf_of_le hcobdd hev_b)

/-- **Real-Valued Universal Lower Bound (`thm:ZadorBregman(b)`, `L^r`-Error Form)**, guarded by
`liminf < ⊤` against `.toReal` `⊤ ↦ 0` truncation. -/
theorem le_liminf_realBregmanOptQuantError (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0)
    (hlim : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      bregmanOptQuantDistortion F P U r n) atTop < ⊤) :
    realBregmanZadorConst F P r ^ (1 / r) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realBregmanOptQuantError F P U r n) atTop := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow_enn := le_liminf_bregmanOptQuantError hd hr hUne hU hUconv hF hPos P hPU
  obtain ⟨hZ_nn, hZ_eq⟩ := ofReal_realBregmanZadorConst_eq hd hr hU hF hPos P hPU
    ((le_liminf_bregmanOptQuantDistortion hd hr hUne hU hUconv hF hPos P hPU).trans_lt hlim)
  obtain ⟨M, _, hM_lim, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlim
  have hM_pos : 0 < M := ENNReal.ofReal_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ _).trans_lt hM_lim)
  have hfreq : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      bregmanOptQuantDistortion F P U r n < ENNReal.ofReal M :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hM_lim
  obtain ⟨n₀, hn₀_lt, hn₀_1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀_1
  have hopt_n₀ : bregmanOptQuantDistortion F P U r n₀ < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn₀_pos _)).ne']
      at hn₀_lt
    exact (hn₀_lt.trans ENNReal.ofReal_lt_top).false
  have hev_fin : ∀ᶠ n : ℕ in atTop, bregmanOptQuantError F P U r n ≠ ⊤ := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [bregmanOptQuantError_def, optQuantizationError_def]
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le)
      ((optQuantizationDistortion_antitone_card _ P U r hn).trans_lt hopt_n₀).ne
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n) =
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) * bregmanOptQuantError F P U r n := by
    filter_upwards [hev_fin] with n hfin
    rw [realBregmanOptQuantError_def, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ENNReal.ofReal_toReal hfin]
  have hfreq_real : ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n ≤ M ^ (1 / r) := by
    refine (hfreq.and_eventually hev_eq).mono fun n ⟨hlt, heq⟩ ↦ ?_
    have hrpow := ENNReal.rpow_le_rpow hlt.le (one_div_nonneg.mpr hr.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (one_div_nonneg.mpr hr.le), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
      bregmanOptQuantDistortion_def, ← optQuantizationError_def, ← bregmanOptQuantError_def, ← heq,
      ENNReal.ofReal_rpow_of_nonneg hM_pos.le (one_div_nonneg.mpr hr.le)] at hrpow
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_pos.le _)).mp hrpow
  have hcobdd := Filter.IsCoboundedUnder.of_frequently_le hfreq_real
  have hu_nn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n :=
    fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (by rw [realBregmanOptQuantError_def]; exact ENNReal.toReal_nonneg)
  let L_real := realBregmanZadorConst F P r ^ (1 / r)
  have hL_nn : 0 ≤ L_real := Real.rpow_nonneg hZ_nn _
  have hL_eq : ENNReal.ofReal L_real = bregmanZadorConst F P r ^ (1 / r) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hZ_nn (one_div_nonneg.mpr hr.le), hZ_eq]
  change L_real ≤ _
  by_cases hL0 : L_real = 0
  · rw [hL0]; exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall hu_nn)
  · have hL_pos : 0 < L_real := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    refine le_of_forall_lt fun a ha ↦ ?_
    let b := (a + L_real) / 2
    have hb_lt : ENNReal.ofReal b < Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) * bregmanOptQuantError F P U r n) atTop :=
      lt_of_lt_of_le (hL_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by dsimp [b]; linarith))
        hlow_enn
    have hev_b : ∀ᶠ n : ℕ in atTop,
        b ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n := by
      filter_upwards [Filter.eventually_lt_of_lt_liminf hb_lt, hev_eq] with n hlt heq
      rw [← heq] at hlt; exact (ENNReal.ofReal_le_ofReal_iff (hu_nn n)).mp hlt.le
    exact (by dsimp [b]; linarith : a < b).trans_le (Filter.le_liminf_of_le hcobdd hev_b)

end UniversalLowerBound

/-! ### 2. Step 8: Sub-Quadratic Growth, Shrinking Domain, and `thm:ZadorBregman(a)` -/

section Step8NonCompactAndMainTheorem

variable {d : ℕ}

/-- **Sub-Quadratic Potential Growth (`Zador_Article.tex:2264`)**: if `F` is `C^2` on open `U` and
`‖hessianOp F x‖ ≤ M` on a nonempty open convex subset `V ⊆ U`, then
`|F ξ| ≤ C * (1 + ‖ξ‖ ^ 2)` for all `ξ ∈ V`. -/
theorem exists_abs_le_one_add_norm_sq_of_norm_hessianOp_le
    {U V : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hVne : V.Nonempty) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (hVconv : Convex ℝ V)
    (hF : ContDiffOn ℝ 2 F U) (hM : ∀ x ∈ V, ‖hessianOp F x‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ V, |F ξ| ≤ C * (1 + ‖ξ‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := hVne
  let M' : ℝ := max M 0
  have hLip := lipschitzOnWith_gradient_of_norm_hessianOp_le hU hF hVU hVconv (le_max_right M 0)
    fun x hx ↦ (hM x hx).trans (le_max_left M 0)
  let C : ℝ := |F x₀| + ‖gradient F x₀‖ * (1 + ‖x₀‖) + M' * (1 + ‖x₀‖ ^ 2) + 1
  refine ⟨C, by positivity, fun ξ hξ ↦ ?_⟩
  have hdiv_le := bregmanDiv_le_half_lipschitz_norm_sq hV hVconv
    ((hF.differentiableOn two_ne_zero).mono hVU) hLip hξ hx₀
  rw [Real.coe_toNNReal M' (le_max_right M 0)] at hdiv_le
  have hF_eq : F ξ = F x₀ + ⟪gradient F x₀, ξ - x₀⟫_ℝ + bregmanDiv F ξ x₀ := by
    rw [bregmanDiv_def]; ring
  have hinner_le : |⟪gradient F x₀, ξ - x₀⟫_ℝ| ≤ ‖gradient F x₀‖ * (‖ξ‖ + ‖x₀‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le ξ x₀)
      (norm_nonneg _))
  have hnorm_1 : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]
  have hdiff_sq : ‖ξ - x₀‖ ^ 2 ≤ 2 * (‖ξ‖ ^ 2 + ‖x₀‖ ^ 2) := by
    have h1 := norm_sub_le ξ x₀
    nlinarith [sq_nonneg (‖ξ‖ - ‖x₀‖), norm_nonneg (ξ - x₀), norm_nonneg ξ, norm_nonneg x₀]
  have habs_F : |F ξ| ≤ |F x₀| + |⟪gradient F x₀, ξ - x₀⟫_ℝ| + |bregmanDiv F ξ x₀| := by
    rw [hF_eq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have ht1 : |F x₀| ≤ |F x₀| * (1 + ‖ξ‖ ^ 2) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖ξ‖])
  have ht2 : ‖gradient F x₀‖ * (‖ξ‖ + ‖x₀‖) ≤
      (‖gradient F x₀‖ * (1 + ‖x₀‖)) * (1 + ‖ξ‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [hnorm_1, norm_nonneg x₀, mul_nonneg (norm_nonneg x₀) (sq_nonneg ‖ξ‖)])
      (norm_nonneg _)
  have ht3 : M' / 2 * (2 * (‖ξ‖ ^ 2 + ‖x₀‖ ^ 2)) ≤
      (M' * (1 + ‖x₀‖ ^ 2)) * (1 + ‖ξ‖ ^ 2) := by
    rw [show M' / 2 * (2 * (‖ξ‖ ^ 2 + ‖x₀‖ ^ 2)) = M' * (‖ξ‖ ^ 2 + ‖x₀‖ ^ 2) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ‖x₀‖, sq_nonneg ‖ξ‖, mul_nonneg (sq_nonneg ‖x₀‖) (sq_nonneg ‖ξ‖)])
      hM'_nn
  calc |F ξ|
    _ ≤ |F x₀| + ‖gradient F x₀‖ * (‖ξ‖ + ‖x₀‖) + M' / 2 * (2 * (‖ξ‖ ^ 2 + ‖x₀‖ ^ 2)) :=
        habs_F.trans (add_le_add (add_le_add le_rfl hinner_le)
          (hdiv_le.trans (mul_le_mul_of_nonneg_left hdiff_sq (by positivity))))
    _ ≤ |F x₀| * (1 + ‖ξ‖ ^ 2) + (‖gradient F x₀‖ * (1 + ‖x₀‖)) * (1 + ‖ξ‖ ^ 2) +
          (M' * (1 + ‖x₀‖ ^ 2)) * (1 + ‖ξ‖ ^ 2) := add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ C * (1 + ‖ξ‖ ^ 2) := by dsimp only [C]; nlinarith [sq_nonneg ‖ξ‖]

/-- **Moment Implication (`eq:rintegZador` → `eq:rintegZador2`, `Zador_Article.tex:961, 2260`)**:
finiteness of `∫ (max (‖ξ‖^(2(1+δ))) |F ξ|)^(r/2) ∂P` implies `∫ ‖ξ‖ₑ^(r(1+δ)) ∂P < ⊤`. -/
theorem lintegral_enorm_rpow_lt_top_of_rintegZador {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : ∫⁻ ξ, ENNReal.ofReal ((max (‖ξ‖ ^ (2 * (1 + δ))) |F ξ|) ^ (r / 2)) ∂P < ⊤) :
    ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P < ⊤ := by
  refine (lintegral_mono fun ξ ↦ ?_).trans_lt hint
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : ‖ξ‖ ^ (r * (1 + δ)) = (‖ξ‖ ^ (2 * (1 + δ))) ^ (r / 2) := by
    rw [← Real.rpow_mul (norm_nonneg ξ)]; congr 1; ring
  rw [hpow]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg ξ) _) (le_max_left _ _) (by positivity)

/-- Entrywise and Leibniz determinant bound `|(hessianMatrix A x).det| ≤ d! * B ^ d` when
`‖hessianOp A x‖ ≤ B`. -/
theorem abs_det_hessianMatrix_le_of_norm_hessianOp_le
    {A : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : ‖hessianOp A x‖ ≤ B) :
    |(hessianMatrix A x).det| ≤ (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * B ^ d := by
  have hentry : ∀ i j : Fin d, |(hessianMatrix A x) i j| ≤ B := fun i j ↦ by
    let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hej_norm : ‖ej‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [ej, Pi.single_apply]
    have hv : ((hessianMatrix A x).toEuclideanLin ej) i = (hessianMatrix A x) i j := by
      change (Matrix.mulVec (hessianMatrix A x) (Pi.single j (1 : ℝ))) i = _
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hv, toEuclideanLin_hessianMatrix]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((hessianOp A x) ej) i).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [hej_norm, mul_one]; exact hB))
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      |Equiv.Perm.sign σ • ∏ i : Fin d, (hessianMatrix A x) (σ i) i| ≤ B ^ d := fun σ ↦ by
    have habs : |Equiv.Perm.sign σ • ∏ i : Fin d, (hessianMatrix A x) (σ i) i| =
        ∏ i : Fin d, |(hessianMatrix A x) (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
        simp [hσ, Finset.abs_prod]
    rw [habs]
    have hprod : (∏ i : Fin d, |(hessianMatrix A x) (σ i) i|) ≤ ∏ _i : Fin d, B := by
      gcongr with i; exact hentry (σ i) i
    exact hprod.trans_eq (by simp)
  have hsum : (∑ σ : Equiv.Perm (Fin d),
      |Equiv.Perm.sign σ • ∏ i : Fin d, (hessianMatrix A x) (σ i) i|) ≤
      ∑ _σ : Equiv.Perm (Fin d), B ^ d :=
    Finset.sum_le_sum fun σ _ ↦ hterm σ
  exact hsum.trans_eq (by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
      (∑ _σ : Equiv.Perm (Fin d), B ^ d) = (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * B ^ d)

/-- **Step 8 Upper Bound on Convex Subset (`Zador_Article.tex:1012-1017, 2258-2361`)**:
if `F` is `C^2` with `PosDef` Hessian on nonempty open convex `U`, `V ⊆ U` is a nonempty open
convex subset supporting `P` (`P Vᶜ = 0`) on which `‖hessianOp F x‖ ≤ M`, and `P` has a finite
`(r * (1 + δ))`-th moment (`δ > 0`), then `bregmanOptQuantDistortion F P U r n < ⊤` (`n ≥ 1`),
`n^(r/d) * realBregmanOptQuantDistortion F P U r n` is bounded above, and its `limsup` is at most
`realBregmanZadorConst F P r`. -/
theorem limsup_realBregmanOptQuantDistortion_le_on_convex_subset (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hVne : V.Nonempty)
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U) (hVconv : Convex ℝ V)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) {M : ℝ} (hM : ∀ x ∈ V, ‖hessianOp F x‖ ≤ M)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPV : P Vᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P < ⊤) :
    (∀ n : ℕ, 1 ≤ n → bregmanOptQuantDistortion F P U r n < ⊤) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n) ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F P U r n) atTop ≤ realBregmanZadorConst F P r := by
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := by positivity
  have hLip := lipschitzOnWith_gradient_of_norm_hessianOp_le hU hF hVU hVconv hM'_pos.le
    fun x hx ↦ (hM x hx).trans (le_max_left M 1)
  have hfin_V : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), [IsFiniteMeasure μ] → μ Vᶜ = 0 →
      (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂μ < ⊤) → ∀ {n : ℕ}, 1 ≤ n →
        bregmanOptQuantDistortion F μ V r n < ⊤ := fun μ _ hμV hμ_mom {n} hn ↦ by
    have herr := bregmanOptQuantError_le_sqrt_lipschitz_mul_edist_univ hVne
      (hstrict.convexOn.subset hVU hVconv) hV ((hF.differentiableOn two_ne_zero).mono hVU)
      hLip μ hμV hr hn
    have hedist : optQuantizationError edist μ Set.univ r n < ⊤ := by
      rw [optQuantizationError_def]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr.le) ?_
      refine ((optQuantizationDistortion_le_of_subset edist μ Set.univ r (Set.subset_univ _)
        (Finset.singleton_nonempty 0) (by simpa using hn)).trans_lt ?_).ne
      rw [quantizationDistortion_singleton]
      have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d), edist ξ 0 ^ r ≤ 1 + ‖ξ‖ₑ ^ (r * (1 + δ)) :=
        fun ξ ↦ by
          rw [edist_zero_right]
          by_cases hle : ‖ξ‖ₑ ≤ 1
          · exact (ENNReal.rpow_le_rpow hle hr.le).trans
              (by rw [ENNReal.one_rpow]; exact self_le_add_right 1 _)
          · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hle)
              (by nlinarith)).trans le_add_self
      refine (lintegral_mono h1).trans_lt ?_
      rw [lintegral_add_left measurable_const, lintegral_const]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top μ _), hμ_mom⟩
    have hlt := herr.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hedist)
    have hrpow := ENNReal.rpow_lt_top_of_nonneg hr.le hlt.ne
    rwa [bregmanOptQuantError_def, optQuantizationError_def, one_div,
      ENNReal.rpow_inv_rpow hr.ne', ← bregmanOptQuantDistortion_def] at hrpow
  have hfin_U : ∀ n : ℕ, 1 ≤ n → bregmanOptQuantDistortion F P U r n < ⊤ := fun n hn ↦
    (optQuantizationDistortion_antitone_set (bregmanSqrtDist F) P r n hVU).trans_lt
      (hfin_V P hPV hmom hn)
  obtain ⟨C_p, hCp_pos, hpierce⟩ := exists_pierce_bound_edist hd hr hδ
  let C_mass : ℝ := (P Set.univ).toReal + 1
  have hCmass_pos : 0 < C_mass := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let C_tail : ℝ := C_mass ^ (δ / (1 + δ)) * (M' / 2) ^ (r / 2) * C_p ^ r
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (P.rnDeriv volume ξ).toReal
  have hh_int_p : Integrable (fun ξ ↦ h ξ ^ p) volume := by
    have hmom' : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + r * δ) ∂P < ⊤ := by
      simpa [show r + r * δ = r * (1 + δ) by ring] using hmom
    exact integrable_rnDeriv_rpow_of_moment hr (mul_pos hr hδ) P hmom'
  let C_det : ℝ := (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * M' ^ d + 1
  have hdet_le_V : ∀ ξ ∈ V, (hessianMatrix F ξ).det ≤ C_det := fun ξ hξ ↦
    (le_abs_self _).trans ((abs_det_hessianMatrix_le_of_norm_hessianOp_le
      ((hM ξ hξ).trans (le_max_left M 1))).trans (by dsimp [C_det]; linarith))
  have hae_PV := rnDeriv_ae_zero_outside hV P hPV
  have hZ_le_P : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
      (∀ᵐ ξ ∂volume, μ.rnDeriv volume ξ ≤ P.rnDeriv volume ξ) →
      realBregmanZadorConst F μ r ≤ realBregmanZadorConst F P r := fun μ _ hrn_le ↦ by
    rw [realBregmanZadorConst_def, realBregmanZadorConst_def]
    have hP_int : Integrable (fun ξ ↦
        ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) * h ξ) ^ p) volume := by
      have haemeas : AEStronglyMeasurable (fun ξ ↦
          ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) * h ξ) ^ p) volume := by
        have hm : Measurable (fun ξ ↦ (V.indicator (fun y ↦
            (hessianMatrix F y).det ^ (r / (2 * (d : ℝ)))) ξ * h ξ) ^ p) :=
          ((measurable_indicator_of_continuousOn_measurableSet hV.measurableSet
            ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
              (Continuous.matrix_det continuous_id |>.comp_continuousOn
                ((continuousOn_hessianMatrix hU hF).mono hVU)))).mul
                  (Measure.measurable_rnDeriv P volume).ennreal_toReal).pow_const p
        exact hm.aestronglyMeasurable.congr (hae_PV.mono fun ξ hξ0 ↦ by
          by_cases hξ : ξ ∈ V <;> simp [hξ, h, hξ0, Real.zero_rpow hp0.ne'])
      exact (hh_int_p.const_mul ((C_det ^ (r / (2 * (d : ℝ)))) ^ p)).mono' haemeas
        (hae_PV.mono fun ξ hξ0 ↦ by
          by_cases hξ : ξ ∈ V
          · have hd_pos' := (hPos ξ (hVU hξ)).det_pos
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg
              (Real.rpow_nonneg hd_pos'.le _) ENNReal.toReal_nonneg) p),
              Real.mul_rpow (Real.rpow_nonneg hd_pos'.le _) ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.rpow_nonneg hd_pos'.le _)
              (Real.rpow_le_rpow hd_pos'.le (hdet_le_V ξ hξ) (by positivity)) hp0.le)
              (Real.rpow_nonneg ENNReal.toReal_nonneg p)
          · simp [h, hξ0 hξ, Real.zero_rpow hp0.ne'])
    have hμ_int : Integrable (fun ξ ↦
        ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
          (μ.rnDeriv volume ξ).toReal) ^ p) volume := by
      have haemeas : AEStronglyMeasurable (fun ξ ↦
          ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
            (μ.rnDeriv volume ξ).toReal) ^ p) volume := by
        have hm : Measurable (fun ξ ↦ (V.indicator (fun y ↦
            (hessianMatrix F y).det ^ (r / (2 * (d : ℝ)))) ξ *
              (μ.rnDeriv volume ξ).toReal) ^ p) :=
          ((measurable_indicator_of_continuousOn_measurableSet hV.measurableSet
            ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
              (Continuous.matrix_det continuous_id |>.comp_continuousOn
                ((continuousOn_hessianMatrix hU hF).mono hVU)))).mul
                  (Measure.measurable_rnDeriv μ volume).ennreal_toReal).pow_const p
        exact hm.aestronglyMeasurable.congr ((hrn_le.and hae_PV).mono fun ξ ⟨hle, hξ0⟩ ↦ by
          by_cases hξ : ξ ∈ V
          · simp [hξ]
          · have hμ0 : μ.rnDeriv volume ξ = 0 := le_antisymm (hle.trans_eq (hξ0 hξ)) zero_le
            simp [hξ, hμ0, Real.zero_rpow hp0.ne'])
      refine hP_int.mono' haemeas
        (((hrn_le.and (Measure.rnDeriv_lt_top P volume)).and hae_PV).mono
          fun ξ ⟨⟨hle, hlt⟩, hξ0⟩ ↦ ?_)
      by_cases hξ : ξ ∈ V
      · have hd_nn := Real.rpow_nonneg (hPos ξ (hVU hξ)).det_pos.le (r / (2 * (d : ℝ)))
        rw [Real.norm_eq_abs, abs_of_nonneg
          (Real.rpow_nonneg (mul_nonneg hd_nn ENNReal.toReal_nonneg) p)]
        exact Real.rpow_le_rpow (mul_nonneg hd_nn ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hlt.ne hle) hd_nn) hp0.le
      · have hμ0 : μ.rnDeriv volume ξ = 0 := le_antisymm (hle.trans_eq (hξ0 hξ)) zero_le
        simp [h, hξ0 hξ, hμ0, Real.zero_rpow hp0.ne']
    have hint_nn : 0 ≤ ∫ ξ, ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
        (μ.rnDeriv volume ξ).toReal) ^ p :=
      integral_nonneg_of_ae ((hrn_le.and hae_PV).mono fun ξ ⟨hle, hξ0⟩ ↦ by
        by_cases hξ : ξ ∈ V
        · exact Real.rpow_nonneg (mul_nonneg
            (Real.rpow_nonneg (hPos ξ (hVU hξ)).det_pos.le _) ENNReal.toReal_nonneg) p
        · have hμ0 : μ.rnDeriv volume ξ = 0 := le_antisymm (hle.trans_eq (hξ0 hξ)) zero_le
          simp [hμ0, Real.zero_rpow hp0.ne'])
    have hint_le : ∫ ξ, ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
        (μ.rnDeriv volume ξ).toReal) ^ p ≤
        ∫ ξ, ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) * h ξ) ^ p :=
      integral_mono_ae hμ_int hP_int
        (((hrn_le.and (Measure.rnDeriv_lt_top P volume)).and hae_PV).mono
          fun ξ ⟨⟨hle, hlt⟩, hξ0⟩ ↦ by
            by_cases hξ : ξ ∈ V
            · have hd_nn := Real.rpow_nonneg (hPos ξ (hVU hξ)).det_pos.le (r / (2 * (d : ℝ)))
              exact Real.rpow_le_rpow (mul_nonneg hd_nn ENNReal.toReal_nonneg)
                (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hlt.ne hle) hd_nn) hp0.le
            · have hμ0 : μ.rnDeriv volume ξ = 0 := le_antisymm (hle.trans_eq (hξ0 hξ)) zero_le
              simp [h, hξ0 hξ, hμ0, Real.zero_rpow hp0.ne'])
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hint_nn hint_le hq0.le)
      (mul_nonneg (by positivity) (by rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg))
  let u := fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n
  let Z := realBregmanZadorConst F P r
  have h_k_ε : ∀ k : ℕ, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      u n ≤ (1 - 2 * ε) ^ (-(r / (d : ℝ))) * Z +
        ε ^ (-(r / (d : ℝ))) * C_tail *
          (∫⁻ ξ in (compactExhaustion V k)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^
            (1 / (1 + δ)) + η := fun k {ε} hε0 hε_half η hη ↦ by
    let K_k := compactExhaustion V k
    have hKk_comp : IsCompact K_k := isCompact_compactExhaustion V k
    have hKk_sub : K_k ⊆ V := compactExhaustion_subset V k
    have hKk_meas : MeasurableSet K_k := hKk_comp.isClosed.measurableSet
    let P_s := P.singularPart volume
    let ν_k := volume.withDensity (K_k.indicator (P.rnDeriv volume))
    let σ_k := P_s.restrict K_k
    let τ_k := P.restrict K_kᶜ
    have hP_decomp : P = ν_k + σ_k + τ_k := Measure.ext fun s hs ↦ by
      have h1 : P s = P (s ∩ K_k) + P (s ∩ K_kᶜ) := by
        rw [← Set.sdiff_eq, (measure_inter_add_sdiff s hKk_meas).symm]
      have h2 : P (s ∩ K_k) = P_s (s ∩ K_k) +
          (volume.withDensity (P.rnDeriv volume)) (s ∩ K_k) := by
        conv_lhs => rw [Measure.haveLebesgueDecomposition_add P volume]
        rfl
      have h3 : (volume.withDensity (P.rnDeriv volume)) (s ∩ K_k) = ν_k s := by
        rw [withDensity_apply _ (hs.inter hKk_meas), withDensity_apply _ hs, Set.inter_comm s K_k,
          ← Measure.restrict_restrict hKk_meas, lintegral_indicator hKk_meas]
      rw [h1, h2, h3, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
        Measure.restrict_apply hs, Measure.restrict_apply hs, add_comm (P_s (s ∩ K_k)) (ν_k s)]
    have hν_le : ν_k ≤ P := Measure.le_iff.mpr fun s _ ↦ by
      rw [hP_decomp]; simp only [FunLike.coe_add, Pi.add_apply, add_assoc]; exact le_self_add
    have hσ_le : σ_k ≤ P := Measure.le_iff.mpr fun s _ ↦ by
      rw [hP_decomp]; simp only [FunLike.coe_add, Pi.add_apply]
      exact le_add_self.trans le_self_add
    have hτ_le : τ_k ≤ P := Measure.restrict_le_self
    have : IsFiniteMeasure ν_k := ⟨(hν_le Set.univ).trans_lt (measure_lt_top P _)⟩
    have : IsFiniteMeasure σ_k := ⟨(hσ_le Set.univ).trans_lt (measure_lt_top P _)⟩
    have : IsFiniteMeasure τ_k := ⟨(hτ_le Set.univ).trans_lt (measure_lt_top P _)⟩
    have hν_K : ν_k K_kᶜ = 0 := by
      rw [withDensity_apply _ hKk_meas.compl]
      have hz : ∫⁻ ξ in K_kᶜ, K_k.indicator (P.rnDeriv volume) ξ ∂volume =
          ∫⁻ _ξ in K_kᶜ, (0 : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun hKk_meas.compl fun ξ hξ ↦ by
          simp [show ξ ∉ K_k from hξ]
      exact hz.trans (by simp)
    have hσ_K : σ_k K_kᶜ = 0 := by simp [σ_k, Measure.restrict_apply hKk_meas.compl]
    have hσ_sing : σ_k ⟂ₘ volume := by
      obtain ⟨S, hSm, hPsS, hvolSc⟩ := Measure.mutuallySingular_singularPart P volume
      exact ⟨S, hSm, le_antisymm ((Measure.restrict_apply_le K_k S).trans_eq hPsS) zero_le,
        hvolSc⟩
    have hτ_V : τ_k Vᶜ = 0 := le_antisymm ((hτ_le Vᶜ).trans_eq hPV) zero_le
    have hτ_mom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂τ_k < ⊤ :=
      (lintegral_mono' hτ_le le_rfl).trans_lt hmom
    have ht_ν := tendsto_realBregmanOptQuantDistortion_of_isCompact_support hd hr hVne hV hVconv
      (hF.mono hVU) (fun x hx ↦ hPos x (hVU hx)) ν_k hKk_comp hKk_sub hν_K
    have ht_σ := tendsto_realBregmanOptQuantDistortion_compact_singular hd hr hVne hV hVconv
      (hF.mono hVU) (hstrict.convexOn.subset hVU hVconv) σ_k hσ_sing hKk_comp hKk_sub hσ_K
    have hZ_ν_le : realBregmanZadorConst F ν_k r ≤ Z :=
      hZ_le_P ν_k ((Measure.rnDeriv_withDensity volume
        ((Measure.measurable_rnDeriv P volume).indicator hKk_meas)).mono fun ξ hξ ↦ by
          rw [hξ]; by_cases hm : ξ ∈ K_k <;> simp [hm])
    have h12ε : 0 < 1 - 2 * ε := by linarith
    let n₁ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * (1 - 2 * ε))
    let n₂ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * ε)
    have hn₁_top : Tendsto n₁ atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.atTop_mul_const h12ε tendsto_natCast_atTop_atTop)
    have hn₂_top : Tendsto n₂ atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.atTop_mul_const hε0 tendsto_natCast_atTop_atTop)
    let M_k := (∫⁻ ξ in K_kᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (1 + δ))
    have ht_1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n₁ n : ℝ)) ^ (r / (d : ℝ)) *
        ((n₁ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F ν_k V r (n₁ n)))
        atTop (𝓝 ((1 - 2 * ε) ^ (-(r / (d : ℝ))) * realBregmanZadorConst F ν_k r)) :=
      (tendsto_nat_div_floor_rpow h12ε).mul (ht_ν.comp hn₁_top)
    have ht_2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n₂ n : ℝ)) ^ (r / (d : ℝ)) *
        ((n₂ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F σ_k V r (n₂ n)))
        atTop (𝓝 (ε ^ (-(r / (d : ℝ))) * 0)) :=
      (tendsto_nat_div_floor_rpow hε0).mul (ht_σ.comp hn₂_top)
    rw [mul_zero] at ht_2
    have ht_3 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n₂ n : ℝ)) ^ (r / (d : ℝ)) * (C_tail * M_k))
        atTop (𝓝 (ε ^ (-(r / (d : ℝ))) * (C_tail * M_k))) :=
      (tendsto_nat_div_floor_rpow hε0).mul_const _
    have ht_sum := (ht_1.add ht_2).add ht_3
    rw [add_zero, ← mul_assoc] at ht_sum
    filter_upwards [eventually_ge_atTop 1, hn₁_top.eventually (eventually_ge_atTop 1),
      hn₂_top.eventually (eventually_ge_atTop 1),
      ht_sum.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη))]
      with n hn hn₁_pos hn₂_pos hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn₁_r : (0 : ℝ) < n₁ n := by exact_mod_cast hn₁_pos
    have hn₂_r : (0 : ℝ) < n₂ n := by exact_mod_cast hn₂_pos
    have hcard_le : n₁ n + n₂ n + n₂ n ≤ n := by
      have h1 : (n₁ n : ℝ) ≤ (n : ℝ) * (1 - 2 * ε) := Nat.floor_le (by positivity)
      have h2 : (n₂ n : ℝ) ≤ (n : ℝ) * ε := Nat.floor_le (by positivity)
      exact_mod_cast (by linarith : (n₁ n : ℝ) + (n₂ n : ℝ) + (n₂ n : ℝ) ≤ (n : ℝ))
    have hfin_ν : bregmanOptQuantDistortion F ν_k V r (n₁ n) < ⊤ :=
      hfin_V ν_k (measure_mono_null (Set.compl_subset_compl.mpr hKk_sub) hν_K)
        ((lintegral_mono' hν_le le_rfl).trans_lt hmom) hn₁_pos
    have hfin_σ : bregmanOptQuantDistortion F σ_k V r (n₂ n) < ⊤ :=
      hfin_V σ_k (measure_mono_null (Set.compl_subset_compl.mpr hKk_sub) hσ_K)
        ((lintegral_mono' hσ_le le_rfl).trans_lt hmom) hn₂_pos
    have hfin_τ : bregmanOptQuantDistortion F τ_k V r (n₂ n) < ⊤ :=
      hfin_V τ_k hτ_V hτ_mom hn₂_pos
    have hτ_bound : (n₂ n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F τ_k V r (n₂ n) ≤ C_tail * M_k := by
      by_cases hτ0 : τ_k Set.univ = 0
      · have h0 : τ_k = 0 := Measure.measure_univ_eq_zero.mp hτ0
        obtain ⟨a₀, ha₀⟩ := hVne
        have hopt0 : bregmanOptQuantDistortion F τ_k V r (n₂ n) = 0 := le_antisymm
          ((bregmanOptQuantDistortion_le_of_subset F τ_k V r (by simpa using ha₀)
            (Finset.singleton_nonempty a₀) (by simpa using hn₂_pos)).trans
              (by simp [bregmanQuantDistortion_singleton, h0])) zero_le
        simp only [realBregmanOptQuantDistortion_def, hopt0, ENNReal.toReal_zero, mul_zero]
        exact mul_nonneg (by dsimp [C_tail]; positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      · let c_τ : ℝ≥0∞ := τ_k Set.univ
        have hcτ_top : c_τ ≠ ⊤ := measure_ne_top τ_k Set.univ
        have hcτ_pos : 0 < c_τ.toReal := ENNReal.toReal_pos hτ0 hcτ_top
        have hcτ_le : c_τ.toReal ≤ C_mass :=
          (ENNReal.toReal_mono (measure_ne_top P Set.univ) (hτ_le Set.univ)).trans
            (by dsimp [C_mass]; linarith)
        let Q_τ := c_τ⁻¹ • τ_k
        have hQτ_univ : Q_τ Set.univ ≤ 1 := by
          simp [Q_τ, c_τ, ENNReal.inv_mul_cancel hτ0 hcτ_top]
        have hQτ_V : Q_τ Vᶜ = 0 := by simp [Q_τ, hτ_V]
        have hτ_eq : τ_k = c_τ • Q_τ := by
          rw [show Q_τ = c_τ⁻¹ • τ_k from rfl, smul_smul, ENNReal.mul_inv_cancel hτ0 hcτ_top,
            one_smul]
        have herr := (bregmanOptQuantError_le_sqrt_lipschitz_mul_edist_univ hVne
          (hstrict.convexOn.subset hVU hVconv) hV ((hF.differentiableOn two_ne_zero).mono hVU)
          hLip Q_τ hQτ_V hr hn₂_pos).trans
            (mul_le_mul_right (hpierce Q_τ hQτ_univ (n₂ n) hn₂_pos) _)
        have hrpow := ENNReal.rpow_le_rpow herr hr.le
        rw [bregmanOptQuantError_def, optQuantizationError_def, one_div,
          ENNReal.rpow_inv_rpow hr.ne', ← bregmanOptQuantDistortion_def,
          Real.coe_toNNReal M' hM'_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
          ENNReal.mul_rpow_of_nonneg _ _ hr.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * r = r / 2 by ring,
          ENNReal.ofReal_rpow_of_nonneg hCp_pos.le hr.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn₂_r.le _) hr.le,
          ← Real.rpow_mul hn₂_r.le,
          show (-(1 : ℝ) / (d : ℝ)) * r = -(r / (d : ℝ)) by ring,
          ← ENNReal.rpow_mul,
          show (1 / (r * (1 + δ))) * r = 1 / (1 + δ) by
            field_simp [hr.ne', (by linarith : (0 : ℝ) < 1 + δ)]] at hrpow
        have hQτ_mom : (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂Q_τ) ^ (1 / (1 + δ)) =
            ENNReal.ofReal (c_τ.toReal⁻¹ ^ (1 / (1 + δ)) * M_k) := by
          have hI_eq : (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂τ_k) ^ (1 / (1 + δ)) =
              ENNReal.ofReal M_k := by
            dsimp only [M_k, τ_k]
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal hτ_mom.ne]
          dsimp only [Q_τ]
          rw [lintegral_smul_measure, smul_eq_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hI_eq,
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hτ0), ENNReal.toReal_inv,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hcτ_pos.le) (by positivity),
            ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hcτ_pos.le) _)]
        rw [hQτ_mom, ← ENNReal.ofReal_mul (Real.rpow_nonneg hCp_pos.le r),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCp_pos.le r)
            (Real.rpow_nonneg hn₂_r.le _)),
          ← ENNReal.ofReal_mul (by positivity)] at hrpow
        have hreal_Q := ENNReal.toReal_le_of_le_ofReal (by positivity) hrpow
        rw [← realBregmanOptQuantDistortion_def] at hreal_Q
        have hsmul_real : realBregmanOptQuantDistortion F τ_k V r (n₂ n) =
            c_τ.toReal * realBregmanOptQuantDistortion F Q_τ V r (n₂ n) := by
          rw [realBregmanOptQuantDistortion_def, realBregmanOptQuantDistortion_def,
            bregmanOptQuantDistortion_def, bregmanOptQuantDistortion_def]
          conv_lhs => rw [hτ_eq]
          rw [optQuantizationDistortion_smul_measure _ _ _ hτ0 hcτ_top r (n₂ n),
            ENNReal.toReal_mul]
        have hcτ_exp : c_τ.toReal * c_τ.toReal⁻¹ ^ (1 / (1 + δ)) ≤
            C_mass ^ (δ / (1 + δ)) := by
          have heq : c_τ.toReal * c_τ.toReal⁻¹ ^ (1 / (1 + δ)) =
              c_τ.toReal ^ (δ / (1 + δ)) := by
            rw [Real.inv_rpow hcτ_pos.le, ← Real.rpow_neg hcτ_pos.le]
            conv_lhs => arg 1; rw [← Real.rpow_one c_τ.toReal]
            rw [← Real.rpow_add hcτ_pos]
            congr 1; field_simp [(by linarith : (0 : ℝ) < 1 + δ)]; ring
          rw [heq]
          exact Real.rpow_le_rpow hcτ_pos.le hcτ_le (by positivity)
        rw [hsmul_real]
        calc (n₂ n : ℝ) ^ (r / (d : ℝ)) *
              (c_τ.toReal * realBregmanOptQuantDistortion F Q_τ V r (n₂ n))
          _ ≤ (n₂ n : ℝ) ^ (r / (d : ℝ)) * (c_τ.toReal * ((M' / 2) ^ (r / 2) *
              (C_p ^ r * (n₂ n : ℝ) ^ (-(r / (d : ℝ))) *
                (c_τ.toReal⁻¹ ^ (1 / (1 + δ)) * M_k)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal_Q hcτ_pos.le)
                (Real.rpow_nonneg hn₂_r.le _)
          _ = ((n₂ n : ℝ) ^ (r / (d : ℝ)) * (n₂ n : ℝ) ^ (-(r / (d : ℝ)))) *
              ((c_τ.toReal * c_τ.toReal⁻¹ ^ (1 / (1 + δ))) *
                ((M' / 2) ^ (r / 2) * C_p ^ r * M_k)) := by ring
          _ ≤ 1 * (C_mass ^ (δ / (1 + δ)) * ((M' / 2) ^ (r / 2) * C_p ^ r * M_k)) := by
              rw [← Real.rpow_add hn₂_r, add_neg_cancel, Real.rpow_zero]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcτ_exp
                (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))) zero_le_one
          _ = C_tail * M_k := by dsimp only [C_tail]; ring
    have hsub_enn : bregmanOptQuantDistortion F P U r n ≤
        bregmanOptQuantDistortion F ν_k V r (n₁ n) +
          bregmanOptQuantDistortion F σ_k V r (n₂ n) +
          bregmanOptQuantDistortion F τ_k V r (n₂ n) := by
      refine (optQuantizationDistortion_antitone_set (bregmanSqrtDist F) P r n hVU).trans ?_
      refine (optQuantizationDistortion_antitone_card _ P V r hcard_le).trans ?_
      conv_lhs => rw [hP_decomp]
      exact (optQuantizationDistortion_add_le (bregmanSqrtDist F) (ν_k + σ_k) τ_k V hr.le
        (n₁ n + n₂ n) (n₂ n)).trans (add_le_add
          (optQuantizationDistortion_add_le (bregmanSqrtDist F) ν_k σ_k V hr.le (n₁ n) (n₂ n))
          le_rfl)
    have hsub_real : realBregmanOptQuantDistortion F P U r n ≤
        realBregmanOptQuantDistortion F ν_k V r (n₁ n) +
          realBregmanOptQuantDistortion F σ_k V r (n₂ n) +
          realBregmanOptQuantDistortion F τ_k V r (n₂ n) := by
      have h12_ne := ENNReal.add_ne_top.mpr ⟨hfin_ν.ne, hfin_σ.ne⟩
      rw [realBregmanOptQuantDistortion_def]
      refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12_ne, hfin_τ.ne⟩)
        hsub_enn).trans_eq ?_
      rw [ENNReal.toReal_add h12_ne hfin_τ.ne, ENNReal.toReal_add hfin_ν.ne hfin_σ.ne]
      simp only [realBregmanOptQuantDistortion_def]
    have hmul := mul_le_mul_of_nonneg_left hsub_real (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have hrew : (n : ℝ) ^ (r / (d : ℝ)) *
        (realBregmanOptQuantDistortion F ν_k V r (n₁ n) +
          realBregmanOptQuantDistortion F σ_k V r (n₂ n) +
          realBregmanOptQuantDistortion F τ_k V r (n₂ n)) ≤
        ((n : ℝ) / (n₁ n : ℝ)) ^ (r / (d : ℝ)) *
          ((n₁ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F ν_k V r (n₁ n)) +
        ((n : ℝ) / (n₂ n : ℝ)) ^ (r / (d : ℝ)) *
          ((n₂ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F σ_k V r (n₂ n)) +
        ((n : ℝ) / (n₂ n : ℝ)) ^ (r / (d : ℝ)) * (C_tail * M_k) := by
      rw [mul_add, mul_add, Real.div_rpow hn_pos.le hn₁_r.le, Real.div_rpow hn_pos.le hn₂_r.le]
      have heq1 : (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F ν_k V r (n₁ n) =
          (n : ℝ) ^ (r / (d : ℝ)) / (n₁ n : ℝ) ^ (r / (d : ℝ)) *
            ((n₁ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F ν_k V r (n₁ n)) := by
        field_simp [(Real.rpow_pos_of_pos hn₁_r (r / (d : ℝ))).ne']
      have heq2 : (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F σ_k V r (n₂ n) =
          (n : ℝ) ^ (r / (d : ℝ)) / (n₂ n : ℝ) ^ (r / (d : ℝ)) *
            ((n₂ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F σ_k V r (n₂ n)) := by
        field_simp [(Real.rpow_pos_of_pos hn₂_r (r / (d : ℝ))).ne']
      have hle3 : (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F τ_k V r (n₂ n) ≤
          (n : ℝ) ^ (r / (d : ℝ)) / (n₂ n : ℝ) ^ (r / (d : ℝ)) * (C_tail * M_k) := by
        rw [show (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F τ_k V r (n₂ n) =
            (n : ℝ) ^ (r / (d : ℝ)) / (n₂ n : ℝ) ^ (r / (d : ℝ)) *
              ((n₂ n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F τ_k V r (n₂ n)) by
                field_simp [(Real.rpow_pos_of_pos hn₂_r (r / (d : ℝ))).ne']]
        exact mul_le_mul_of_nonneg_left hτ_bound (by positivity)
      linarith
    exact (hmul.trans hrew).trans (hlt.le.trans (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hZ_ν_le (Real.rpow_nonneg h12ε.le _)) _) _))
  have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨_, Filter.eventually_map.mpr (h_k_ε 0 (ε := 1 / 4) (by norm_num) (by norm_num) 1 zero_lt_one)⟩
  have hlow_u : Filter.IsBoundedUnder (· ≥ ·) atTop u := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realBregmanOptQuantDistortion_nonneg _ _ _ _ _))⟩
  refine ⟨hfin_U, hbdd_u, ?_⟩
  have htail_zero : Tendsto (fun k : ℕ ↦
      (∫⁻ ξ in (compactExhaustion V k)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (1 + δ)))
      atTop (𝓝 0) := by
    have ht_lint : Tendsto (fun k : ℕ ↦
        ∫⁻ ξ, (compactExhaustion V k)ᶜ.indicator (fun y ↦ ‖y‖ₑ ^ (r * (1 + δ))) ξ ∂P)
        atTop (𝓝 (∫⁻ _ξ, (0 : ℝ≥0∞) ∂P)) :=
      tendsto_lintegral_of_dominated_convergence (fun ξ ↦ ‖ξ‖ₑ ^ (r * (1 + δ)))
        (fun k ↦ (continuous_eNorm.measurable.pow_const _).indicator
          (isCompact_compactExhaustion V k).isClosed.measurableSet.compl)
        (fun k ↦ Eventually.of_forall fun ξ ↦ by
          by_cases hm : ξ ∈ (compactExhaustion V k)ᶜ <;> simp [hm])
        hmom.ne
        ((ae_iff.mpr hPV).mono fun ξ hξV ↦ by
          obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (iUnion_compactExhaustion_eq hV ▸ hξV)
          exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦
            Set.indicator_of_notMem
              (Set.notMem_compl_iff.mpr (monotone_compactExhaustion V hk hk₀)) _)
    rw [lintegral_zero] at ht_lint
    have ht_congr : Tendsto (fun k : ℕ ↦
        ∫⁻ ξ in (compactExhaustion V k)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P) atTop (𝓝 0) :=
      ht_lint.congr fun k ↦ lintegral_indicator
        (isCompact_compactExhaustion V k).isClosed.measurableSet.compl _
    have ht_toReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_congr
    rw [ENNReal.toReal_zero] at ht_toReal
    have ht_rpow := ((continuous_id.rpow_const (p := 1 / (1 + δ))
      fun _ ↦ Or.inr (by positivity)).tendsto 0).comp ht_toReal
    rw [id_eq, Real.zero_rpow (by positivity : (1 : ℝ) / (1 + δ) ≠ 0)] at ht_rpow
    exact ht_rpow
  have h_ε_only : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      Filter.limsup u atTop ≤ (1 - 2 * ε) ^ (-(r / (d : ℝ))) * Z := fun {ε} hε0 hε_half ↦ by
    have hk_lim : ∀ k : ℕ, Filter.limsup u atTop ≤
        (1 - 2 * ε) ^ (-(r / (d : ℝ))) * Z + ε ^ (-(r / (d : ℝ))) * C_tail *
          (∫⁻ ξ in (compactExhaustion V k)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (1 + δ)) :=
      fun k ↦ le_of_forall_pos_le_add fun η hη ↦
        Filter.limsup_le_of_le hlow_u.isCoboundedUnder_le (h_k_ε k hε0 hε_half η hη)
    have ht_rhs : Tendsto (fun k : ℕ ↦ (1 - 2 * ε) ^ (-(r / (d : ℝ))) * Z +
        ε ^ (-(r / (d : ℝ))) * C_tail *
          (∫⁻ ξ in (compactExhaustion V k)ᶜ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (1 + δ)))
        atTop (𝓝 ((1 - 2 * ε) ^ (-(r / (d : ℝ))) * Z)) := by
      simpa using tendsto_const_nhds.add (htail_zero.const_mul (ε ^ (-(r / (d : ℝ))) * C_tail))
    exact ge_of_tendsto ht_rhs (Eventually.of_forall hk_lim)
  have h1k : Tendsto (fun m : ℕ ↦ 1 - 2 * (1 / ((m : ℝ) + 5))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 5)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub (h0.const_mul 2)
  exact ge_of_tendsto (by simpa using (h1k.rpow_const (Or.inl one_ne_zero)).mul_const Z :
    Tendsto (fun m : ℕ ↦ (1 - 2 * (1 / ((m : ℝ) + 5))) ^ (-(r / (d : ℝ))) * Z) atTop (𝓝 Z))
    (Eventually.of_forall fun m ↦ h_ε_only (ε := 1 / ((m : ℝ) + 5)) (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) m]))

/-- **Shrinking-Domain Sharp Bregman Zador Rate (Distortion Form, `Zador_Article.tex:1012-1017`)**:
if `V ⊆ U` is a nonempty open convex subset supporting `P` (`P Vᶜ = 0`) on which `‖hessianOp F x‖`
is bounded and `∫ ‖ξ‖ₑ^(r(1+δ)) ∂P < ⊤`, then
`n^(r/d) * realBregmanOptQuantDistortion F P U r n → realBregmanZadorConst F P r`. -/
theorem tendsto_realBregmanOptQuantDistortion_on_convex_subset (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hVne : V.Nonempty)
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U) (hVconv : Convex ℝ V)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) {M : ℝ} (hM : ∀ x ∈ V, ‖hessianOp F x‖ ≤ M)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPV : P Vᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n)
      atTop (𝓝 (realBregmanZadorConst F P r)) := by
  have hPU : P Uᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hVU) hPV
  obtain ⟨hfin_U, hbdd_u, hlimsup⟩ := limsup_realBregmanOptQuantDistortion_le_on_convex_subset
    hd hr hδ hVne hU hUconv hV hVU hVconv hF hPos hM P hPV hmom
  let u := fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n
  have hlow_u : Filter.IsBoundedUnder (· ≥ ·) atTop u := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realBregmanOptQuantDistortion_nonneg _ _ _ _ _))⟩
  obtain ⟨B_u, hBu⟩ := id hbdd_u
  have hlim_enn_lt : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      bregmanOptQuantDistortion F P U r n) atTop < ⊤ := by
    have hev_B : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * bregmanOptQuantDistortion F P U r n ≤
          ENNReal.ofReal B_u := by
      filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hBu] with n hn hle
      rw [← ENNReal.ofReal_toReal (hfin_U n hn).ne, ← realBregmanOptQuantDistortion_def,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact ENNReal.ofReal_le_ofReal hle
    exact ((Filter.liminf_le_liminf hev_B).trans_eq
      (liminf_const (ENNReal.ofReal B_u))).trans_lt ENNReal.ofReal_lt_top
  have hliminf := le_liminf_realBregmanOptQuantDistortion hd hr (hVne.mono hVU) hU hUconv hF hPos
    P hPU hlim_enn_lt
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_u hlow_u

/-- **Shrinking-Domain Sharp Bregman Zador Rate (`L^r`-Error Form,
`Zador_Article.tex:1012-1017`)**. -/
theorem tendsto_realBregmanOptQuantError_on_convex_subset (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hVne : V.Nonempty)
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U) (hVconv : Convex ℝ V)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) {M : ℝ} (hM : ∀ x ∈ V, ‖hessianOp F x‖ ≤ M)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPV : P Vᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n)
      atTop (𝓝 (realBregmanZadorConst F P r ^ (1 / r))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdist := tendsto_realBregmanOptQuantDistortion_on_convex_subset hd hr hδ hVne hU hUconv hV
    hVU hVconv hF hPos hM P hPV hmom
  have hpow := ((continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hr.le)).tendsto
    (realBregmanZadorConst F P r)).comp hdist
  refine hpow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realBregmanOptQuantDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realBregmanOptQuantDistortion_def, bregmanOptQuantDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← bregmanOptQuantError_def, ← realBregmanOptQuantError_def]

/-- **Zador Theorem for Bregman Divergences (`thm:ZadorBregman(a)`, Distortion Form,
`Zador_Article.tex:953-988`)**: under `eq:rintegZador` and either `(i)` compact support inside `U`
or `(ii)` concentration in `U_η` (`U_0 = U`) with bounded Hessian operator norm on `U_η`,
`n^(r/d) * realBregmanOptQuantDistortion F P U r n → realBregmanZadorConst F P r`. -/
theorem tendsto_realBregmanOptQuantDistortion_zadorBregman (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (_hPU : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal ((max (‖ξ‖ ^ (2 * (1 + δ))) |F ξ|) ^ (r / 2)) ∂P < ⊤)
    (hhyp : (∃ K, IsCompact K ∧ K ⊆ U ∧ P Kᶜ = 0) ∨
      ∃ η : ℝ, 0 ≤ η ∧ P (if η = 0 then U else epsInterior U η)ᶜ = 0 ∧
        ∃ M : ℝ, ∀ x ∈ (if η = 0 then U else epsInterior U η), ‖hessianOp F x‖ ≤ M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n)
      atTop (𝓝 (realBregmanZadorConst F P r)) := by
  rcases hhyp with ⟨K, hKcomp, hKU, hPK⟩ | ⟨η, _, hPη, M, hM⟩
  · exact tendsto_realBregmanOptQuantDistortion_of_isCompact_support hd hr hUne hU hUconv hF hPos
      P hKcomp hKU hPK
  · let V := if η = 0 then U else epsInterior U η
    have hVne : V.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [V, hemp] at hPη
    have hV_open : IsOpen V := by
      by_cases h0 : η = 0 <;> simp [V, h0, hU, isOpen_epsInterior hU η]
    have hV_sub : V ⊆ U := by
      dsimp only [V]
      split_ifs with h0
      · exact Subset.rfl
      · exact epsInterior_subset U η
    have hV_conv : Convex ℝ V := by
      by_cases h0 : η = 0 <;> simp [V, h0, hUconv, convex_epsInterior hU hUconv η]
    exact tendsto_realBregmanOptQuantDistortion_on_convex_subset hd hr hδ hVne hU hUconv hV_open
      hV_sub hV_conv hF hPos hM P hPη (lintegral_enorm_rpow_lt_top_of_rintegZador hr hδ hmom)

/-- **Zador Theorem for Bregman Divergences (`thm:ZadorBregman(a)`, `L^r`-Error Form,
`Zador_Article.tex:953-988`)**:
`n^(1/d) * realBregmanOptQuantError F P U r n → realBregmanZadorConst F P r ^ (1 / r)`. -/
theorem tendsto_realBregmanOptQuantError_zadorBregman (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPU : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal ((max (‖ξ‖ ^ (2 * (1 + δ))) |F ξ|) ^ (r / 2)) ∂P < ⊤)
    (hhyp : (∃ K, IsCompact K ∧ K ⊆ U ∧ P Kᶜ = 0) ∨
      ∃ η : ℝ, 0 ≤ η ∧ P (if η = 0 then U else epsInterior U η)ᶜ = 0 ∧
        ∃ M : ℝ, ∀ x ∈ (if η = 0 then U else epsInterior U η), ‖hessianOp F x‖ ≤ M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n)
      atTop (𝓝 (realBregmanZadorConst F P r ^ (1 / r))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdist := tendsto_realBregmanOptQuantDistortion_zadorBregman hd hr hδ hUne hU hUconv hF hPos
    P hPU hmom hhyp
  have hpow := ((continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hr.le)).tendsto
    (realBregmanZadorConst F P r)).comp hdist
  refine hpow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realBregmanOptQuantDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realBregmanOptQuantDistortion_def, bregmanOptQuantDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← bregmanOptQuantError_def, ← realBregmanOptQuantError_def]

/-- **`Measure.support` Formulation of `thm:ZadorBregman(a)` (`eq:HypoZadorBreg-chap2`)**:
phrased directly in terms of `P.support` (`supp(P)`) and `P.support ∩ U` (`supp_U(P)`). -/
theorem tendsto_realBregmanOptQuantError_zadorBregman_support (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPU : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal ((max (‖ξ‖ ^ (2 * (1 + δ))) |F ξ|) ^ (r / 2)) ∂P < ⊤)
    (hhyp : (IsCompact P.support ∧ P.support ⊆ U) ∨
      ∃ η : ℝ, 0 ≤ η ∧ P.support ∩ U ⊆ (if η = 0 then U else epsInterior U η) ∧
        ∃ M : ℝ, ∀ x ∈ (if η = 0 then U else epsInterior U η), ‖hessianOp F x‖ ≤ M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n)
      atTop (𝓝 (realBregmanZadorConst F P r ^ (1 / r))) := by
  refine tendsto_realBregmanOptQuantError_zadorBregman hd hr hδ hUne hU hUconv hF hPos P hPU hmom ?_
  rcases hhyp with ⟨hcomp, hsub⟩ | ⟨η, hη, hsub, M, hM⟩
  · exact Or.inl ⟨P.support, hcomp, hsub, P.measure_compl_support⟩
  · refine Or.inr ⟨η, hη, ?_, M, hM⟩
    have hcompl : (if η = 0 then U else epsInterior U η)ᶜ ⊆ (P.support)ᶜ ∪ Uᶜ := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl fun hxs ↦ hx (hsub ⟨hxs, hxU⟩)
      · exact Or.inr hxU
    exact measure_mono_null hcompl (measure_union_null P.measure_compl_support hPU)

end Step8NonCompactAndMainTheorem

end Papers.arxiv_2604_02354

end
