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

public import Papers.arxiv_2610_10813.Completion
public import Papers.arxiv_2610_10813.HessianExtension
public import Papers.arxiv_2610_10813.LocalizationDefect
public import Papers.arxiv_2610_10813.ReducedHessian

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Perturbed Kernel Estimate, Norm Equivalence, and Short-Time Coercivity (`arXiv:2610.10813`)

Formalization of the perturbed kernel boundary estimate (`prop:perturbedKer`,
`eq:perturbedkerest`), the perturbed `‖·‖_H` norm equivalence (`prop:perturbednorm`,
`eq:perturbednormequiv`), and short-time coercivity of the reduced and extended Hessians
(`thm:perturbedcoercivity`, `eq:perturbedcoercivity`) along strong-Legendre abnormal extremals from
Boarotto (*Strong Legendre regularity and short-time analysis of abnormal curves*,
`arXiv:2610.10813`), using standard Lean axioms.

## Main declarations

* `perturbedKer_estimate`: uniform boundary estimate `|V_i(t)| ≤ √C₀ ‖V‖_{L²} + C_η |G| +
  C_η C_Q t ‖V‖_H`.
* `perturbedNorm_equiv`: short-time norm equivalence `‖V‖_H² ≤ C₁² ‖V‖_{L²}² + C₂² |G|²` for
  `t ∈ (0, t₁]`.
* `perturbed_coercivity`: short-time coercivity `γ_star ‖V‖_H² - C₃ |G|² ≤ Q^t(v)` for
  `t ∈ (0, t₂]`.
* `perturbed_coercivity_extended`: equivalent coercivity for the extended Hessian
  `⟨λ(t), \widehat{H^t}(V(t), V)⟩`.

## Source correspondence

* `Legendre_paper.tex`: Section 4.3 and Section 4.4.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open AdaptedNormalization Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Private analytic, `L²`, and continuity helpers -/

section CoercivityHelpers

private lemma l2_inner_real_le {t : ℝ} (ht : 0 ≤ t) {a b : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Icc 0 t)))
    (hb : MemLp b 2 (volume.restrict (Icc 0 t))) :
    ∫ τ in (0 : ℝ)..t, a τ * b τ ≤
      √(∫ τ in (0 : ℝ)..t, a τ ^ 2) * √(∫ τ in (0 : ℝ)..t, b τ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have ha_ioc : MemLp a 2 μ := ha.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hb_ioc : MemLp b 2 μ := hb.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  let F₁ : Lp ℝ 2 μ := ha_ioc.toLp a
  let F₂ : Lp ℝ 2 μ := hb_ioc.toLp b
  have hinn : (∫ τ in (0 : ℝ)..t, a τ * b τ) = ⟪F₁, F₂⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ha_ioc.coeFn_toLp, hb_ioc.coeFn_toLp] with τ h1 h2
    simp only [F₁, F₂, h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hnorm_sq (c : ℝ → ℝ) (hc : MemLp c 2 μ) :
      ‖hc.toLp c‖ = √(∫ τ in (0 : ℝ)..t, c τ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hc.toLp c),
      intervalIntegral.integral_of_le ht]
    refine congrArg Real.sqrt (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [hc.coeFn_toLp] with τ hτ
    rw [hτ, Real.norm_eq_abs, sq_abs]
  rw [hinn, ← hnorm_sq a ha_ioc, ← hnorm_sq b hb_ioc]
  exact real_inner_le_norm F₁ F₂

private lemma memLp_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    {t : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc 0 t)) :
    MemLp f 2 (volume.restrict (Icc 0 t)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) B
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hB τ hτ)

private lemma continuousOn_primitive {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t)) :
    ContinuousOn (primitive v) (Icc 0 t) := by
  rw [primitive_def]
  exact uIcc_of_le ht ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht ▸ hv)

private lemma continuousOn_splitTail_primitive {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t)) :
    ContinuousOn (fun τ ↦ splitTail (primitive v τ)) (Icc 0 t) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (tailIdx j))
  exact (L.continuous.continuousOn.comp (continuousOn_primitive ht hv)
    (mapsTo_univ _ _)).congr fun τ _ ↦ by ext j; exact splitTail_apply_tailIdx _ j

private lemma integrableOn_smul_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} {a : ℝ → ℝ} {V : ℝ → F} (ha : IntegrableOn a (Icc 0 t))
    (hV : ContinuousOn V (Icc 0 t)) :
    IntegrableOn (fun τ ↦ a τ • V τ) (Icc 0 t) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  refine (ha.norm.mul_const (max B 0)).mono'
    (ha.aestronglyMeasurable.smul (hV.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (norm_smul (a τ) (V τ)).le.trans
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

private lemma continuousOn_qt_chart {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
    {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}
    (A : AdaptedNormalization X q₀ u q lam c) :
    ContinuousOn (fun t ↦ adaptedBaseChart I q₀ (q t)) (Icc 0 A.t₀) := by
  have hq_c : ContinuousOn q (Icc 0 A.t₀) :=
    (isControlledCurve_iff A.Y q₀ (fun _ ↦ e1Vec d) 0 A.t₀ q).mp A.hq_ctrl |>.2.2.2.1
  rw [adaptedBaseChart_def]
  exact (modelChartEquiv E).continuous.comp_continuousOn ((continuousOn_extChartAt q₀).comp hq_c
    fun s hs ↦ A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ s hs))))

private lemma continuousOn_dTransported_diag {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
    {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}
    (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) :
    ContinuousOn (fun p : ℝ × ℝ ↦ dTransportedCoord A i p.1 p.2 (adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hH_cd : ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
    rw [H_joint_def]
    exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [AdaptedNormalization.Y₀_def]
  have hfd_cont : ContinuousOn (fun q : ℝ × F_κ ↦ fderiv ℝ (H_joint A i) q (1, 0))
      (A.U_t ×ˢ A.U_B) :=
    (((hH_cd.of_le (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).fderiv_of_isOpen
      (A.hUt_open.prod A.hUB_open) le_rfl).continuousOn).clm_apply continuousOn_const
  have hmk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1, adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    (continuousOn_snd.sub continuousOn_fst).prodMk
      ((continuousOn_qt_chart A).comp continuousOn_fst fun _ hp ↦ hp.1)
  have hmk_map : MapsTo (fun p : ℝ × ℝ ↦ (p.2 - p.1, adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) (A.U_t ×ˢ A.U_B) := fun p hp ↦
    ⟨Icc_subset_shiftedUt' A hp.1 hp.2, qt_chart_mem_UB A hp.1⟩
  exact (hfd_cont.comp hmk_cont hmk_map).congr fun p _ ↦ dTransportedCoord_apply A i p.1 p.2 _

end CoercivityHelpers

/-! ### 2. Perturbed kernel boundary estimate -/

section PerturbedKer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

private lemma coframe_centeredEndpointDiff_ibp (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn v (Icc 0 t)) (i : Fin d) :
    primitive v t i = A.coframeChart t i (centeredEndpointDiff A t v) +
      ∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), splitTail (primitive v τ) j *
        A.coframeChart t i (dTransportedCoord A (tailIdx j) t τ (adaptedBaseChart I q₀ (q t))) := by
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  let z_t := adaptedBaseChart I q₀ (q t)
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht_icc
  have hsub : uIcc (0 : ℝ) t ⊆ {τ : ℝ | τ - t ∈ A.U_t} :=
    (uIcc_of_le ht.1.le).symm ▸ (Icc_subset_Icc_right ht.2).trans (Icc_subset_shiftedUt' A ht_icc)
  have hv_k_int (k : Fin d) : IntegrableOn (fun τ ↦ v τ k) (Icc 0 t) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hv_int
  have htr_cont (k : Fin d) : ContinuousOn (fun τ ↦ transportedCoord A k t τ z_t) (Icc 0 t) :=
    (contDiffOn_transportedCoord A k t).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const)
      fun τ hτ ↦ ⟨Icc_subset_shiftedUt' A ht_icc ⟨hτ.1, hτ.2.trans ht.2⟩, hz_t⟩
  have hsum_iv : IntervalIntegrable
      (fun τ ↦ ∑ k : Fin d, v τ k • transportedCoord A k t τ z_t) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr <| integrable_finsetSum
      Finset.univ fun k _ ↦ integrableOn_smul_continuousOn_Icc (hv_k_int k) (htr_cont k)
  let φ (k : Fin d) (τ : ℝ) : ℝ := A.coframeChart t i (transportedCoord A k t τ z_t)
  let φ' (k : Fin d) (τ : ℝ) : ℝ := A.coframeChart t i (dTransportedCoord A k t τ z_t)
  have hφ_int (k : Fin d) : IntervalIntegrable (fun τ ↦ v τ k * φ k τ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr <|
      integrableOn_smul_continuousOn_Icc (hv_k_int k)
        ((A.coframeChart t i).continuous.comp_continuousOn (htr_cont k))
  have hdiff_eq : A.coframeChart t i (centeredEndpointDiff A t v) =
      ∑ k : Fin d, ∫ τ in (0 : ℝ)..t, v τ k * φ k τ := by
    rw [centeredEndpointDiff_apply,
      ← (A.coframeChart t i).intervalIntegral_comp_comm
        (by simpa only [transportedCoord_apply] using hsum_iv),
      ← intervalIntegral.integral_finsetSum (fun k _ ↦ hφ_int k)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, ← transportedCoord_apply]
  have hV_ac (k : Fin d) : AbsolutelyContinuousOnInterval (fun τ ↦ primitive v τ k) 0 t ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), HasDerivAt (fun τ ↦ primitive v τ k) (v τ k) τ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun τ ↦ primitive v τ k) ht.1.le (hv_k_int k)).mpr fun τ hτ ↦ by
      rw [primitive_zero, PiLp.zero_apply, zero_add, primitive_apply]
      exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (hv_int.mono_set (Icc_subset_Icc_right hτ.2)))).symm
  have hV_ae (k : Fin d) :
      ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt (fun τ ↦ primitive v τ k) (v τ k) τ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hV_ac k).2] with τ hτ hmem
    exact hτ (Ioc_subset_Icc_self (uIoc_of_le ht.1.le ▸ hmem))
  have hφ_ac (k : Fin d) : AbsolutelyContinuousOnInterval (φ k) 0 t :=
    (((A.coframeChart t i).contDiff.comp_contDiffOn
      ((contDiffOn_transportedCoord A k t).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun τ hτ ↦ ⟨hsub hτ, hz_t⟩)).of_le (by simp)).absolutelyContinuousOnInterval
  have hφ_ae (k : Fin d) : ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt (φ k) (φ' k τ) τ :=
    Filter.Eventually.of_forall fun τ hτ ↦ by
      have hτ' : τ ∈ Ioc 0 t := uIoc_of_le ht.1.le ▸ hτ
      exact (A.coframeChart t i).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_transportedCoord A k
          (Icc_subset_shiftedUt' A ht_icc ⟨hτ'.1.le, hτ'.2.trans ht.2⟩) hz_t)
  have hibp (k : Fin d) : ∫ τ in (0 : ℝ)..t, v τ k * φ k τ =
      primitive v t k * (if i = k then 1 else 0) - ∫ τ in (0 : ℝ)..t, primitive v τ k * φ' k τ := by
    have h := (hV_ac k).1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt (hφ_ac k)
      (hV_ae k) (hφ_ae k)
    have hφt : φ k t = if i = k then 1 else 0 := by
      dsimp only [φ]; rw [transportedCoord_self_eq, A.hcoframe_dual t ht_icc i k]
    rw [hφt, primitive_zero, PiLp.zero_apply, zero_mul, sub_zero] at h
    linarith
  have hV_cont : ContinuousOn (primitive v) (Icc 0 t) := continuousOn_primitive ht.1.le hv_int
  have hφ'_cont (j : Fin (d - 1)) : ContinuousOn (φ' (tailIdx j)) (Icc 0 t) :=
    (A.coframeChart t i).continuous.comp_continuousOn <|
      (continuousOn_dTransported_diag A (tailIdx j)).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨ht_icc, hτ.1, hτ.2.trans ht.2⟩
  have htail_iv (j : Fin (d - 1)) :
      IntervalIntegrable (fun τ ↦ primitive v τ (tailIdx j) * φ' (tailIdx j) τ) volume 0 t :=
    (((EuclideanSpace.proj (tailIdx j)).continuous.comp_continuousOn hV_cont).mul
      (hφ'_cont j)).intervalIntegrable_of_Icc ht.1.le
  have hzero_term : ∫ τ in (0 : ℝ)..t, primitive v τ ⟨0, A.hd_pos⟩ * φ' ⟨0, A.hd_pos⟩ τ = 0 := by
    refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
    have hτ' : τ ∈ Icc 0 t := uIcc_of_le ht.1.le ▸ hτ
    have hτ_Ut : τ - t ∈ A.U_t := Icc_subset_shiftedUt' A ht_icc ⟨hτ'.1, hτ'.2.trans ht.2⟩
    simp only [φ', A.dTransportedCoord_zero_eq_zero hτ_Ut hz_t, map_zero, mul_zero]
  rw [hdiff_eq]
  simp_rw [hibp, Finset.sum_sub_distrib]
  have hfirst : ∑ k : Fin d, primitive v t k * (if i = k then (1 : ℝ) else 0) =
    primitive v t i := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hfirst, sum_fin_eq_zero_add_tail A.hd_pos, hzero_term, zero_add,
    ← intervalIntegral.integral_finsetSum (fun j _ ↦ htail_iv j)]
  have hsum_eq :
      (∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), primitive v τ (tailIdx j) * φ' (tailIdx j) τ) =
        ∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), splitTail (primitive v τ) j * φ' (tailIdx j) τ :=
    intervalIntegral.integral_congr fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [splitTail_apply_tailIdx]
  rw [hsum_eq]; linarith

private lemma coframe_tail_integral_bound (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn v (Icc 0 t)) (i : Fin d) {C₀ : ℝ}
    (hC₀ : (∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1),
      |A.coframeChart t i (dTransportedCoord A (tailIdx j) t τ
        (adaptedBaseChart I q₀ (q t)))| ^ 2) ≤ C₀) :
    |∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), splitTail (primitive v τ) j *
        A.coframeChart t i (dTransportedCoord A (tailIdx j) t τ
          (adaptedBaseChart I q₀ (q t)))| ≤
      √C₀ * √(∫ τ in (0 : ℝ)..t, ‖splitTail (primitive v τ)‖ ^ 2) := by
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  let g (j : Fin (d - 1)) (τ : ℝ) : ℝ :=
    A.coframeChart t i (dTransportedCoord A (tailIdx j) t τ (adaptedBaseChart I q₀ (q t)))
  let F (τ : ℝ) : ℝ := ‖splitTail (primitive v τ)‖
  let G (τ : ℝ) : ℝ := √(∑ j : Fin (d - 1), |g j τ| ^ 2)
  have hg_cont (j : Fin (d - 1)) : ContinuousOn (g j) (Icc 0 t) :=
    (A.coframeChart t i).continuous.comp_continuousOn <|
      (continuousOn_dTransported_diag A (tailIdx j)).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨ht_icc, hτ.1, hτ.2.trans ht.2⟩
  have hF_cont : ContinuousOn F (Icc 0 t) := (continuousOn_splitTail_primitive ht.1.le hv_int).norm
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦ ((hg_cont j).abs).pow 2).sqrt
  have hpt (τ : ℝ) : ‖∑ j : Fin (d - 1), splitTail (primitive v τ) j * g j τ‖ ≤ F τ * G τ := by
    rw [Real.norm_eq_abs]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j ↦ |splitTail (primitive v τ) j|) (fun j ↦ |g j τ|)
    have hnorm : √(∑ j : Fin (d - 1), |splitTail (primitive v τ) j| ^ 2) = F τ := by
      dsimp only [F]; rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs])
    calc |∑ j : Fin (d - 1), splitTail (primitive v τ) j * g j τ|
      _ ≤ ∑ j : Fin (d - 1), |splitTail (primitive v τ) j| * |g j τ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ (abs_mul _ _).le)
      _ ≤ √(∑ j : Fin (d - 1), |splitTail (primitive v τ) j| ^ 2) * G τ := hcs
      _ = F τ * G τ := by rw [hnorm]
  have hint_le : |∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), splitTail (primitive v τ) j * g j τ| ≤
      ∫ τ in (0 : ℝ)..t, F τ * G τ := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1.le
      (Eventually.of_forall fun τ _ ↦ hpt τ)
        ((hF_cont.mul hG_cont).intervalIntegrable_of_Icc ht.1.le)
  have hl2 := l2_inner_real_le ht.1.le (memLp_of_continuousOn_Icc hF_cont)
    (memLp_of_continuousOn_Icc hG_cont)
  have hG_sq : ∫ τ in (0 : ℝ)..t, G τ ^ 2 ≤ C₀ := by
    have heq : ∫ τ in (0 : ℝ)..t, G τ ^ 2 = ∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), |g j τ| ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact heq ▸ hC₀
  calc |∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), splitTail (primitive v τ) j * g j τ|
    _ ≤ ∫ τ in (0 : ℝ)..t, F τ * G τ := hint_le
    _ ≤ √(∫ τ in (0 : ℝ)..t, F τ ^ 2) * √(∫ τ in (0 : ℝ)..t, G τ ^ 2) := hl2
    _ ≤ √(∫ τ in (0 : ℝ)..t, F τ ^ 2) * √C₀ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG_sq) (Real.sqrt_nonneg _)
    _ = √C₀ * √(∫ τ in (0 : ℝ)..t, ‖splitTail (primitive v τ)‖ ^ 2) := by rw [mul_comm]

/-- **Perturbed kernel boundary estimate**: there exist `C_Q > 0` and `C₀ > 0` independent of `t
∈ (0, A.t₀]`
and admissible `v` such that `|V_i(t)| ≤ √C₀ ‖V‖_{L²} + C_η |G| + C_η C_Q t ‖V‖_H` for all
`i : Fin d`. -/
theorem perturbedKer_estimate (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ C_Q > 0, ∃ C₀ > 0, ∀ t ∈ Ioc 0 A.t₀, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
      IsAdmissibleVariation t v → ∀ i : Fin d,
        |primitive v t i| ≤
          √C₀ * √(∫ τ in (0 : ℝ)..t, ‖splitTail (primitive v τ)‖ ^ 2) +
            A.C_eta * ‖centeredEndpoint A t v‖ +
            A.C_eta * C_Q * t * hNorm t (primitive v) := by
  obtain ⟨C_Q, hC_Q, hdefect⟩ := defect_estimate A
  let g (t τ : ℝ) (i : Fin d) (j : Fin (d - 1)) : ℝ :=
    A.coframeChart t i (dTransportedCoord A (tailIdx j) t τ (adaptedBaseChart I q₀ (q t)))
  have hg_cont (i : Fin d) (j : Fin (d - 1)) :
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2 i j) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    ((A.hcoframe_cont i).comp continuousOn_fst
      fun _ (hp : _ ∈ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ↦ hp.1).clm_apply
      (continuousOn_dTransported_diag A (tailIdx j))
  choose M_ij hM_ij using fun i j ↦
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hg_cont i j)
  let M_g : ℝ := ∑ i : Fin d, ∑ j : Fin (d - 1), max (M_ij i j) 0
  have hg_bnd {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) (i : Fin d)
      (j : Fin (d - 1)) : |g t τ i j| ≤ M_g := by
    have h1 : |g t τ i j| ≤ max (M_ij i j) 0 :=
      (Real.norm_eq_abs _ ▸ hM_ij i j (t, τ) ⟨ht, hτ⟩).trans (le_max_left _ _)
    have h2 := Finset.single_le_sum (f := fun j' : Fin (d - 1) ↦ max (M_ij i j') 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
    have h3 := Finset.single_le_sum (f := fun i' : Fin d ↦ ∑ j' : Fin (d - 1), max (M_ij i' j') 0)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  let C₀ : ℝ := A.t₀ * ((d : ℝ) * M_g ^ 2) + 1
  have hC₀_pos : 0 < C₀ := by
    have hM : 0 ≤ M_g := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have h1 : 0 ≤ A.t₀ * ((d : ℝ) * M_g ^ 2) :=
      mul_nonneg A.ht₀_pos.le (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg M_g))
    linarith
  refine ⟨C_Q, hC_Q, C₀, hC₀_pos, fun t ht v hv i ↦ ?_⟩
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have hv_int : IntegrableOn v (Icc 0 t) :=
    ((isAdmissibleVariation_iff t v).mp hv).1.integrable one_le_two
  have hC₀_int : (∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), |g t τ i j| ^ 2) ≤ C₀ := by
    have hsum_cont : ContinuousOn (fun τ ↦ ∑ j : Fin (d - 1), |g t τ i j| ^ 2) (Icc 0 t) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (((hg_cont i j).comp (continuousOn_const.prodMk continuousOn_id)
          fun τ (hτ : τ ∈ Icc 0 t) ↦ ⟨ht_icc, hτ.1, hτ.2.trans ht.2⟩).abs).pow 2
    have hmono : (∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), |g t τ i j| ^ 2) ≤
        ∫ _ in (0 : ℝ)..t, (d : ℝ) * M_g ^ 2 := by
      refine intervalIntegral.integral_mono_on ht.1.le
        (hsum_cont.intervalIntegrable_of_Icc ht.1.le) intervalIntegrable_const fun τ hτ ↦ ?_
      have hcast : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      calc ∑ j : Fin (d - 1), |g t τ i j| ^ 2
        _ ≤ ∑ _ : Fin (d - 1), M_g ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (hg_bnd ht_icc ⟨hτ.1, hτ.2.trans ht.2⟩ i j) 2
        _ = ((d - 1 : ℕ) : ℝ) * M_g ^ 2 := by simp
        _ ≤ (d : ℝ) * M_g ^ 2 := mul_le_mul_of_nonneg_right hcast (sq_nonneg M_g)
    calc (∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), |g t τ i j| ^ 2)
      _ ≤ t * ((d : ℝ) * M_g ^ 2) := hmono.trans_eq (by simp [sub_zero]; ring)
      _ ≤ A.t₀ * ((d : ℝ) * M_g ^ 2) :=
          mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg M_g))
      _ ≤ C₀ := by dsimp only [C₀]; linarith
  have hcoframe_bnd : |A.coframeChart t i (centeredEndpointDiff A t v)| ≤
      A.C_eta * ‖centeredEndpoint A t v‖ + A.C_eta * C_Q * t * hNorm t (primitive v) := by
    have hnorm_diff :
        ‖centeredEndpointDiff A t v‖ ≤ ‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v) :=
      calc ‖centeredEndpointDiff A t v‖
        _ = ‖centeredEndpoint A t v - (centeredEndpoint A t v - centeredEndpointDiff A t v)‖ := by
            congr 1; abel
        _ ≤ ‖centeredEndpoint A t v‖ + ‖centeredEndpoint A t v - centeredEndpointDiff A t v‖ :=
            norm_sub_le _ _
        _ ≤ ‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v) :=
            add_le_add le_rfl (hdefect t ht v hv)
    calc |A.coframeChart t i (centeredEndpointDiff A t v)|
      _ = ‖A.coframeChart t i (centeredEndpointDiff A t v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A.coframeChart t i‖ * ‖centeredEndpointDiff A t v‖ := (A.coframeChart t i).le_opNorm _
      _ ≤ A.C_eta * ‖centeredEndpointDiff A t v‖ :=
          mul_le_mul_of_nonneg_right (A.hC_eta_bnd t ht_icc i) (norm_nonneg _)
      _ ≤ A.C_eta * (‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v)) :=
          mul_le_mul_of_nonneg_left hnorm_diff A.hC_eta_pos.le
      _ = A.C_eta * ‖centeredEndpoint A t v‖ + A.C_eta * C_Q * t * hNorm t (primitive v) := by ring
  rw [coframe_centeredEndpointDiff_ibp A ht hv_int i]
  exact (abs_add_le _ _).trans
    (by linarith [hcoframe_bnd, coframe_tail_integral_bound A ht hv_int i hC₀_int])

end PerturbedKer

/-! ### 3. Perturbed norm equivalence -/

section PerturbedNorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- **Perturbed `‖·‖_H` norm equivalence**: there exist `t₁ ∈ (0, A.t₀]` and `C₁, C₂ > 0` such that
`‖V‖_H² ≤ C₁² ‖V‖_{L²([0,t], ℝ^{d-1})}² + C₂² |G^t_{q(t)}(v)|²` for all `t ∈ (0, t₁]` and
admissible `v`. -/
theorem perturbedNorm_equiv (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ t₁ ∈ Ioc 0 A.t₀, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ t ∈ Ioc 0 t₁, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v →
          hNormSq t (primitive v) ≤
            C₁ ^ 2 * (∫ τ in (0 : ℝ)..t, ‖splitTail (primitive v τ)‖ ^ 2) +
              C₂ ^ 2 * ‖centeredEndpoint A t v‖ ^ 2 := by
  obtain ⟨C_Q, hC_Q, C₀, hC₀_pos, hker⟩ := perturbedKer_estimate A
  let K_A : ℝ := 3 * ((d : ℝ) + 1)
  have hK_A_pos : 0 < K_A := by positivity
  let denom : ℝ := 2 * √(K_A + 1) * (A.C_eta * C_Q)
  have hdenom_pos : 0 < denom :=
    mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))) (mul_pos A.hC_eta_pos hC_Q)
  let t₁ : ℝ := min A.t₀ (1 / denom)
  have ht₁_pos : 0 < t₁ := lt_min A.ht₀_pos (div_pos one_pos hdenom_pos)
  let C₁ : ℝ := √(2 * (K_A * C₀ + 1))
  let C₂ : ℝ := A.C_eta * √(2 * K_A)
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hC₂_pos : 0 < C₂ := mul_pos A.hC_eta_pos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨t₁, ⟨ht₁_pos, min_le_left _ _⟩, C₁, hC₁_pos, C₂, hC₂_pos, fun t ht v hv ↦ ?_⟩
  have ht_t₀ : t ∈ Ioc 0 A.t₀ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hv_int : IntegrableOn v (Icc 0 t) :=
    ((isAdmissibleVariation_iff t v).mp hv).1.integrable one_le_two
  let Lsq : ℝ := ∫ τ in (0 : ℝ)..t, ‖splitTail (primitive v τ)‖ ^ 2
  let D : ℝ := ‖centeredEndpoint A t v‖
  let Nsq : ℝ := hNormSq t (primitive v)
  have hLsq_nn : 0 ≤ Lsq := intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _
  have hNsq_nn : 0 ≤ Nsq := hNormSq_nonneg ht.1.le (primitive v)
  let M : ℝ := 3 * (C₀ * Lsq + A.C_eta ^ 2 * D ^ 2 + (A.C_eta * C_Q * t) ^ 2 * Nsq)
  have hcoord_sq (i : Fin d) : primitive v t i ^ 2 ≤ M := by
    have hsq : primitive v t i ^ 2 ≤
        (√C₀ * √Lsq + A.C_eta * D + A.C_eta * C_Q * t * hNorm t (primitive v)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hker t ht_t₀ v hv i) 2
    have h3 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
    refine hsq.trans ((h3 _ _ _).trans_eq ?_)
    simp only [M, Nsq, mul_pow, Real.sq_sqrt hC₀_pos.le, Real.sq_sqrt hLsq_nn,
      hNorm_sq ht.1.le (primitive v)]
  have hpt_sq : ‖primitive v t‖ ^ 2 ≤ (d : ℝ) * M := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ ↦ hcoord_sq i).trans_eq (by simp)
  have hprim_cont := continuousOn_primitive ht.1.le hv_int
  have hfirst_cont : ContinuousOn (fun τ ↦ splitFirst (primitive v τ)) (Icc 0 t) := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, A.hd_pos⟩
    exact (L.continuous.comp_continuousOn hprim_cont).congr fun τ _ ↦ by
      simp [L, splitFirst_apply A.hd_pos]
  have hL2_sq : ∫ τ in (0 : ℝ)..t, ‖primitive v τ‖ ^ 2 ≤ M + Lsq := by
    have h1_iv : IntervalIntegrable (fun τ ↦ splitFirst (primitive v τ) ^ 2) volume 0 t :=
      (hfirst_cont.pow 2).intervalIntegrable_of_Icc ht.1.le
    have h2_iv : IntervalIntegrable (fun τ ↦ ‖splitTail (primitive v τ)‖ ^ 2) volume 0 t :=
      ((continuousOn_splitTail_primitive ht.1.le hv_int).norm.pow 2).intervalIntegrable_of_Icc
        ht.1.le
    have heq : ∫ τ in (0 : ℝ)..t, ‖primitive v τ‖ ^ 2 =
        (∫ τ in (0 : ℝ)..t, splitFirst (primitive v τ) ^ 2) + Lsq := by
      dsimp only [Lsq]
      rw [← intervalIntegral.integral_add h1_iv h2_iv]
      exact intervalIntegral.integral_congr fun τ _ ↦ norm_sq_split A.hd_pos (primitive v τ)
    have hfirst_t_sq : splitFirst (primitive v t) ^ 2 ≤ M := by
      rw [splitFirst_apply A.hd_pos]; exact hcoord_sq ⟨0, A.hd_pos⟩
    have h1 : t * splitFirst (primitive v t) ^ 2 ≤ 1 * M :=
      mul_le_mul (ht_t₀.2.trans A.ht₀_le) hfirst_t_sq (sq_nonneg _) zero_le_one
    linarith [admissible_integral_primitive_splitFirst_sq_le ht.1.le hv]
  have hN_step : Nsq ≤ (K_A * C₀ + 1) * Lsq + K_A * A.C_eta ^ 2 * D ^ 2 +
      (K_A * (A.C_eta * C_Q * t) ^ 2) * Nsq := by
    have h0 : Nsq = ‖primitive v t‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ‖primitive v τ‖ ^ 2 :=
      hNormSq_apply t (primitive v)
    calc Nsq
      _ ≤ (d : ℝ) * M + (M + Lsq) := by linarith [h0, hpt_sq, hL2_sq]
      _ = ((d : ℝ) + 1) * M + Lsq := by ring
      _ = (K_A * C₀ + 1) * Lsq + K_A * A.C_eta ^ 2 * D ^ 2 +
            (K_A * (A.C_eta * C_Q * t) ^ 2) * Nsq := by dsimp only [K_A, M]; ring
  have hsmall : K_A * (A.C_eta * C_Q * t) ^ 2 ≤ 1 / 2 := by
    have hprod_le : A.C_eta * C_Q * t ≤ 1 / (2 * √(K_A + 1)) := by
      calc A.C_eta * C_Q * t
        _ ≤ A.C_eta * C_Q * (1 / denom) := mul_le_mul_of_nonneg_left
            (ht.2.trans (min_le_right _ _)) (mul_nonneg A.hC_eta_pos.le hC_Q.le)
        _ = 1 / (2 * √(K_A + 1)) := by
            dsimp only [denom]
            field_simp [A.hC_eta_pos.ne', hC_Q.ne',
              (Real.sqrt_pos.mpr (by positivity : 0 < K_A + 1)).ne']
    have hsq_le : (A.C_eta * C_Q * t) ^ 2 ≤ 1 / (4 * (K_A + 1)) := by
      have h1 := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg A.hC_eta_pos.le hC_Q.le) ht.1.le) hprod_le 2
      have h2 : (1 / (2 * √(K_A + 1))) ^ 2 = 1 / (4 * (K_A + 1)) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact h1.trans_eq h2
    calc K_A * (A.C_eta * C_Q * t) ^ 2
      _ ≤ K_A * (1 / (4 * (K_A + 1))) := mul_le_mul_of_nonneg_left hsq_le hK_A_pos.le
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      _ ≤ 1 / 2 := by norm_num
  have habsorb : (K_A * (A.C_eta * C_Q * t) ^ 2) * Nsq ≤ (1 / 2) * Nsq :=
    mul_le_mul_of_nonneg_right hsmall hNsq_nn
  have hC₁_sq : C₁ ^ 2 = 2 * (K_A * C₀ + 1) := Real.sq_sqrt (by positivity)
  have hC₂_sq : C₂ ^ 2 = 2 * K_A * A.C_eta ^ 2 := by
    dsimp only [C₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hC₁_sq, hC₂_sq]
  change Nsq ≤ 2 * (K_A * C₀ + 1) * Lsq + 2 * K_A * A.C_eta ^ 2 * D ^ 2
  linarith

end PerturbedNorm

/-! ### 4. Short-time coercivity -/

section PerturbedCoercivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

private lemma hessianLegTerm_ge_strongLegendre (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf_cont : ContinuousOn f (Icc 0 t)) :
    c * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2 ≤ hessianLegTerm A t f f := by
  rw [hessianLegTerm_def]
  have h1_iv : IntervalIntegrable (fun τ ↦ c * ‖f τ‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul (hf_cont.norm.pow 2)).intervalIntegrable_of_Icc ht.1
  have h2_cont : ContinuousOn
      (fun τ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f τ j * f τ k * legKernel A t τ j k)
      (Icc 0 t) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_finsetSum Finset.univ fun k _ ↦
        (((EuclideanSpace.proj j).continuous.comp_continuousOn hf_cont).mul
          ((EuclideanSpace.proj k).continuous.comp_continuousOn hf_cont)).mul
          ((continuousOn_legKernel A j k).comp (continuousOn_const.prodMk continuousOn_id)
            fun τ hτ ↦ ⟨ht, hτ.1, hτ.2.trans ht.2⟩)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.1 h1_iv (h2_cont.intervalIntegrable_of_Icc ht.1)
    fun τ hτ ↦ ?_
  have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [legKernel_sum_eq_legendreFormAt A ht hτ_t₀ (f τ)]
  have hperp : ⟪joinSplit (0 : ℝ) (f τ), e1Vec d⟫_ℝ = 0 :=
    (inner_e1Vec_eq_zero_iff A.hd_pos _).mpr (splitFirst_joinSplit A.hd_pos 0 (f τ))
  simpa only [norm_joinSplit_zero A.hd_pos] using
    A.hlam_leg τ hτ_t₀ (joinSplit (0 : ℝ) (f τ)) hperp

private lemma hessianCross_iter_bound (A : AdaptedNormalization X q₀ u q lam c)
    {K₀ : ℝ} (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ t ∈ Icc 0 A.t₀, ∀ θ ∈ Icc 0 A.t₀, ∀ τ ∈ Icc 0 A.t₀,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin (d - 1)),
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * legKernel A t τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ ∧
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * crossKernel A t τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ ∧
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * iterKernel A t θ τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (a : EuclideanSpace ℝ (Fin (d - 1)))
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} (hf_cont : ContinuousOn f (Icc 0 t)) :
    |hessianCrossTerm A t a f| ≤ K₀ * ‖a‖ * (√t * √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2)) ∧
      |hessianIterTerm A t f f| ≤ K₀ * t * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2 := by
  have hf_norm_iv : IntervalIntegrable (fun τ ↦ ‖f τ‖) volume 0 t :=
    hf_cont.norm.intervalIntegrable_of_Icc ht.1
  have hL1_sq : (∫ τ in (0 : ℝ)..t, ‖f τ‖) ^ 2 ≤ t * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2 :=
    sq_intervalIntegral_norm_le ht.1 (memLp_of_continuousOn_Icc hf_cont)
  have hL1 : ∫ τ in (0 : ℝ)..t, ‖f τ‖ ≤ √t * √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) := by
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖f τ‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact (Real.sqrt_le_sqrt hL1_sq).trans_eq (Real.sqrt_mul ht.1 _)
  have hcross : |hessianCrossTerm A t a f| ≤ K₀ * ‖a‖ * (√t * √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2)) := by
    rw [hessianCrossTerm_def, ← Real.norm_eq_abs]
    calc ‖∫ τ in (0 : ℝ)..t,
          ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), a j * f τ k * crossKernel A t τ j k‖
      _ ≤ ∫ τ in (0 : ℝ)..t, (K₀ * ‖a‖) * ‖f τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            exact (hK₀ t ht t ht τ ⟨hτ.1.le, hτ.2.trans ht.2⟩ a (f τ)).2.1)
            (hf_norm_iv.const_mul (K₀ * ‖a‖))
      _ = K₀ * ‖a‖ * ∫ τ in (0 : ℝ)..t, ‖f τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ K₀ * ‖a‖ * (√t * √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hL1 (mul_nonneg hK₀_pos.le (norm_nonneg a))
  let h : ℝ → ℝ → ℝ := fun θ τ ↦
    ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f θ j * f τ k * iterKernel A t θ τ j k
  have hh_cont : ContinuousOn (Function.uncurry h) (Icc 0 t ×ˢ Icc 0 t) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_finsetSum Finset.univ fun k _ ↦
        ((((EuclideanSpace.proj j).continuous.comp_continuousOn hf_cont).comp
          continuousOn_fst fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.1).mul
          (((EuclideanSpace.proj k).continuous.comp_continuousOn hf_cont).comp
            continuousOn_snd fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.2)).mul
          ((continuousOn_iterKernel A j k).comp
            (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
            fun _ hp ↦ ⟨ht, ⟨hp.1.1, hp.1.2.trans ht.2⟩, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩)
  have hh_prod : IntegrableOn (Function.uncurry h) (Icc 0 t ×ˢ Icc 0 t) :=
    hh_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hh_slice (τ : ℝ) (hτ : τ ∈ Ioc 0 t) : IntervalIntegrable (fun θ ↦ h θ τ) volume 0 t :=
    (hh_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun θ hθ ↦ ⟨hθ, hτ.1.le, hτ.2⟩).intervalIntegrable_of_Icc ht.1
  have h_outer_iv : IntervalIntegrable (fun τ ↦ ∫ θ in (0 : ℝ)..t, ‖h θ τ‖) volume 0 t := by
    let μ : Measure ℝ := volume.restrict (Ioc 0 t)
    have h_ioc : Integrable (Function.uncurry h) (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact hh_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact (MeasureTheory.Integrable.integral_prod_right h_ioc.norm).congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun _ _ ↦ (intervalIntegral.integral_of_le ht.1).symm))
  have hiter : |hessianIterTerm A t f f| ≤ K₀ * t * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2 := by
    rw [hessianIterTerm_def, ← simplex2Integral_apply, ← Real.norm_eq_abs]
    calc ‖simplex2Integral t h‖
      _ ≤ ∫ τ in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..t, ‖h θ τ‖ :=
          simplex2Integral_norm_le_of_integrableOn_prod ht.1 hh_prod hh_slice
      _ ≤ ∫ τ in (0 : ℝ)..t, (K₀ * ∫ θ in (0 : ℝ)..t, ‖f θ‖) * ‖f τ‖ :=
          intervalIntegral.integral_mono_on ht.1 h_outer_iv
            (hf_norm_iv.const_mul (K₀ * ∫ θ in (0 : ℝ)..t, ‖f θ‖)) fun τ hτ ↦ by
              have hθ_iv : IntervalIntegrable (fun θ ↦ ‖h θ τ‖) volume 0 t :=
                (hh_cont.comp (continuousOn_id.prodMk continuousOn_const)
                  fun θ hθ ↦ ⟨hθ, hτ⟩).norm.intervalIntegrable_of_Icc ht.1
              have hle := intervalIntegral.integral_mono_on ht.1 hθ_iv
                (hf_norm_iv.const_mul (K₀ * ‖f τ‖)) fun θ hθ ↦ by
                  rw [Real.norm_eq_abs]
                  exact (hK₀ t ht θ ⟨hθ.1, hθ.2.trans ht.2⟩ τ ⟨hτ.1, hτ.2.trans ht.2⟩
                    (f θ) (f τ)).2.2.trans_eq (by ring)
              rw [intervalIntegral.integral_const_mul] at hle; exact hle.trans_eq (by ring)
      _ = K₀ * (∫ τ in (0 : ℝ)..t, ‖f τ‖) ^ 2 := by rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ K₀ * (t * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) := mul_le_mul_of_nonneg_left hL1_sq hK₀_pos.le
      _ = K₀ * t * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2 := by ring
  exact ⟨hcross, hiter⟩

/-- **Short-time coercivity for the extended Hessian**: assuming strong Legendre regularity with
constant `c > 0`,
there exist `t₂ ∈ (0, A.t₀]` and `γ_star, C₃ > 0` such that
`γ_star ‖V‖_H² - C₃ |G^t_{q(t)}(v)|² ≤ ⟨λ(t), \widehat{H^t}(V(t), V)⟩` for all `t ∈ (0, t₂]` and
admissible `v`. -/
theorem perturbed_coercivity_extended (A : AdaptedNormalization X q₀ u q lam c) (hc : 0 < c) :
    ∃ t₂ ∈ Ioc 0 A.t₀, ∃ γ_star > 0, ∃ C₃ > 0,
      ∀ t ∈ Ioc 0 t₂, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v →
          γ_star * hNormSq t (primitive v) - C₃ * ‖centeredEndpoint A t v‖ ^ 2 ≤
            (lam t).2 (extendedHessian A t (splitTail (primitive v t))
              (fun τ ↦ splitTail (primitive v τ))) := by
  obtain ⟨C_Q, hC_Q, C₀, hC₀_pos, hker⟩ := perturbedKer_estimate A
  obtain ⟨t₁, ht₁, C₁, hC₁_pos, C₂, hC₂_pos, hnorm⟩ := perturbedNorm_equiv A
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_kernel_bound A
  have hC_eta := A.hC_eta_pos
  let c₄ : ℝ := √(d : ℝ) * (√C₀ + A.C_eta * C_Q * C₁)
  let c₅ : ℝ := √(d : ℝ) * (A.C_eta * C_Q * C₂ + A.C_eta)
  have hc₄_pos : 0 < c₄ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr A.hd_pos)) (by positivity)
  have hc₅_pos : 0 < c₅ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr A.hd_pos)) (by positivity)
  let t₂ : ℝ := min t₁ (min ((c / (4 * K₀ * c₄)) ^ 2) (c / (4 * K₀)))
  have ht₂_pos : 0 < t₂ := lt_min ht₁.1 (lt_min (sq_pos_of_pos (by positivity)) (by positivity))
  have ht₂_t₁ : t₂ ≤ t₁ := min_le_left _ _
  let γ_star : ℝ := c / (4 * C₁ ^ 2)
  let C₃ : ℝ := c * C₂ ^ 2 / (4 * C₁ ^ 2) + (K₀ * c₅) ^ 2 / c
  have hγ_pos : 0 < γ_star := by positivity
  refine ⟨t₂, ⟨ht₂_pos, ht₂_t₁.trans ht₁.2⟩, γ_star, hγ_pos, C₃, by positivity, fun t ht v hv ↦ ?_⟩
  have ht_t₁ : t ∈ Ioc 0 t₁ := ⟨ht.1, ht.2.trans ht₂_t₁⟩
  have ht_t₀ : t ∈ Ioc 0 A.t₀ := ⟨ht.1, ht_t₁.2.trans ht₁.2⟩
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht_t₀.2⟩
  have ht_le_one : t ≤ 1 := ht_t₀.2.trans A.ht₀_le
  have hv_int : IntegrableOn v (Icc 0 t) :=
    ((isAdmissibleVariation_iff t v).mp hv).1.integrable one_le_two
  let f : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun τ ↦ splitTail (primitive v τ)
  let a : EuclideanSpace ℝ (Fin (d - 1)) := splitTail (primitive v t)
  have hf_cont : ContinuousOn f (Icc 0 t) := continuousOn_splitTail_primitive ht.1.le hv_int
  let Lsq : ℝ := ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2
  let L : ℝ := √Lsq
  let D : ℝ := ‖centeredEndpoint A t v‖
  let Nsq : ℝ := hNormSq t (primitive v)
  let N : ℝ := hNorm t (primitive v)
  have hLsq_nn : 0 ≤ Lsq := intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _
  have hL_sq : L ^ 2 = Lsq := Real.sq_sqrt hLsq_nn
  have hN_sq : N ^ 2 = Nsq := hNorm_sq ht.1.le (primitive v)
  have hN_le : N ≤ C₁ * L + C₂ * D := by
    refine (sq_le_sq₀ (hNorm_nonneg t (primitive v)) (by positivity)).mp ?_
    have hn : Nsq ≤ C₁ ^ 2 * Lsq + C₂ ^ 2 * D ^ 2 := hnorm t ht_t₁ v hv
    have hcross_nn : 0 ≤ 2 * (C₁ * L) * (C₂ * D) := by positivity
    rw [hN_sq]; nlinarith [hn, hL_sq, hcross_nn]
  have ha_le : ‖a‖ ≤ c₄ * L + c₅ * D := by
    let B : ℝ := (√C₀ + A.C_eta * C_Q * C₁) * L + (A.C_eta * C_Q * C₂ + A.C_eta) * D
    have hB_nn : 0 ≤ B := by positivity
    have hcomp (j : Fin (d - 1)) : |a j| ≤ B := by
      have hj := hker t ht_t₀ v hv (tailIdx j)
      rw [← splitTail_apply_tailIdx (primitive v t) j] at hj
      have hθ : A.C_eta * C_Q * t * N ≤ A.C_eta * C_Q * (C₁ * L + C₂ * D) := by
        have h1 : A.C_eta * C_Q * t ≤ A.C_eta * C_Q * 1 :=
          mul_le_mul_of_nonneg_left ht_le_one (mul_nonneg hC_eta.le hC_Q.le)
        exact (mul_le_mul_of_nonneg_right h1 (hNorm_nonneg t (primitive v))).trans
          (by nlinarith [mul_nonneg hC_eta.le hC_Q.le, hN_le])
      linarith [hj, hθ]
    have ha_sq : ‖a‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun j _ ↦ ?_).trans ?_
      · rw [← sq_abs (a j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp j) 2
      · have hcast : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        simpa using mul_le_mul_of_nonneg_right hcast (sq_nonneg B)
    have ha_rt := Real.sqrt_le_sqrt ha_sq
    rw [Real.sqrt_sq (norm_nonneg a), Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq hB_nn] at ha_rt
    exact ha_rt.trans_eq (by dsimp only [c₄, c₅, B]; ring)
  have hsplit := lam_extendedHessian_eq_split A ht_icc a (memLp_of_continuousOn_Icc hf_cont)
  have hleg : c * Lsq ≤ hessianLegTerm A t f f := hessianLegTerm_ge_strongLegendre A ht_icc hf_cont
  obtain ⟨hcross, hiter⟩ := hessianCross_iter_bound A hK₀_pos hK₀ ht_icc a hf_cont
  have hiter' : |hessianIterTerm A t f f| ≤ K₀ * t * L ^ 2 := by
    change |hessianIterTerm A t f f| ≤ K₀ * t * Lsq at hiter; rwa [← hL_sq] at hiter
  have hcross' : |hessianCrossTerm A t a f| ≤ K₀ * c₄ * √t * L ^ 2 + K₀ * c₅ * D * L := by
    have h1 : K₀ * ‖a‖ * (√t * L) ≤ K₀ * (c₄ * L + c₅ * D) * (√t * L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hK₀_pos.le) (by positivity)
    have h2 : K₀ * c₅ * √t * D * L ≤ K₀ * c₅ * 1 * D * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ht_le_one)
          (mul_nonneg hK₀_pos.le hc₅_pos.le))
        (norm_nonneg (centeredEndpoint A t v))) (Real.sqrt_nonneg Lsq)
    linarith [hcross, h1, h2]
  have hshort : K₀ * c₄ * √t + K₀ * t ≤ c / 2 := by
    have hts : t ≤ min ((c / (4 * K₀ * c₄)) ^ 2) (c / (4 * K₀)) := ht.2.trans (min_le_right _ _)
    have hrt : √t ≤ c / (4 * K₀ * c₄) :=
      (Real.sqrt_le_sqrt (hts.trans (min_le_left _ _))).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : K₀ * c₄ * √t ≤ c / 4 :=
      (mul_le_mul_of_nonneg_left hrt (mul_nonneg hK₀_pos.le hc₄_pos.le)).trans_eq
        (by field_simp [hK₀_pos.ne', hc₄_pos.ne'])
    have h2 : K₀ * t ≤ c / 4 :=
      (mul_le_mul_of_nonneg_left (hts.trans (min_le_right _ _)) hK₀_pos.le).trans_eq
        (by field_simp [hK₀_pos.ne'])
    linarith
  have hI₂_abs : |hessianCrossTerm A t a f + hessianIterTerm A t f f| ≤
      (c / 2) * L ^ 2 + K₀ * c₅ * D * L := by
    have hquad : (K₀ * c₄ * √t + K₀ * t) * L ^ 2 ≤ (c / 2) * L ^ 2 :=
      mul_le_mul_of_nonneg_right hshort (sq_nonneg L)
    linarith [abs_add_le (hessianCrossTerm A t a f) (hessianIterTerm A t f f), hcross', hiter',
      hquad]
  have hyoung : K₀ * c₅ * D * L ≤ (c / 4) * L ^ 2 + ((K₀ * c₅) ^ 2 / c) * D ^ 2 := by
    have hsq : 0 ≤ (c * L - 2 * K₀ * c₅ * D) ^ 2 := sq_nonneg _
    have heq : 4 * c * ((c / 4) * L ^ 2 + ((K₀ * c₅) ^ 2 / c) * D ^ 2) -
        4 * c * (K₀ * c₅ * D * L) = (c * L - 2 * K₀ * c₅ * D) ^ 2 := by
      field_simp [hc.ne']; ring
    exact le_of_mul_le_mul_left (a := 4 * c) (by linarith) (by positivity)
  have hcoer_L : (c / 4) * L ^ 2 - ((K₀ * c₅) ^ 2 / c) * D ^ 2 ≤
      (lam t).2 (extendedHessian A t a f) := by
    rw [← hL_sq] at hleg
    linarith [hsplit, hleg, (abs_le.mp hI₂_abs).1, hyoung]
  have hN_to_L : γ_star * Nsq - (c * C₂ ^ 2 / (4 * C₁ ^ 2)) * D ^ 2 ≤ (c / 4) * L ^ 2 := by
    have hn0 : Nsq ≤ C₁ ^ 2 * Lsq + C₂ ^ 2 * D ^ 2 := hnorm t ht_t₁ v hv
    have hn := mul_le_mul_of_nonneg_left hn0 hγ_pos.le
    have heq1 : γ_star * (C₁ ^ 2 * Lsq + C₂ ^ 2 * D ^ 2) =
        (c / 4) * L ^ 2 + (c * C₂ ^ 2 / (4 * C₁ ^ 2)) * D ^ 2 := by
      dsimp only [γ_star]; rw [hL_sq]; field_simp [hC₁_pos.ne']
    linarith
  have hC₃_split : C₃ * D ^ 2 =
      (c * C₂ ^ 2 / (4 * C₁ ^ 2)) * D ^ 2 + ((K₀ * c₅) ^ 2 / c) * D ^ 2 := by
    dsimp only [C₃]; ring
  change γ_star * Nsq - C₃ * D ^ 2 ≤ (lam t).2 (extendedHessian A t a f)
  linarith [hN_to_L, hcoer_L, hC₃_split]

/-- **Short-time coercivity**:
assuming strong Legendre regularity with constant `c > 0`, there exist `t₂ ∈ (0, A.t₀]` and
`γ_star, C₃ > 0` such that `γ_star ‖V‖_H² - C₃ |G^t_{q(t)}(v)|² ≤ Q^t(v)` for all `t ∈ (0, t₂]` and
admissible `v`. -/
theorem perturbed_coercivity (A : AdaptedNormalization X q₀ u q lam c) (hc : 0 < c) :
    ∃ t₂ ∈ Ioc 0 A.t₀, ∃ γ_star > 0, ∃ C₃ > 0,
      ∀ t ∈ Ioc 0 t₂, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v →
          γ_star * hNormSq t (primitive v) - C₃ * ‖centeredEndpoint A t v‖ ^ 2 ≤
            reducedHessian A t v := by
  obtain ⟨t₂, ht₂, γ_star, hγ, C₃, hC₃, hcoer⟩ := perturbed_coercivity_extended A hc
  refine ⟨t₂, ht₂, γ_star, hγ, C₃, hC₃, fun t ht v hv ↦ ?_⟩
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2.trans ht₂.2⟩
  have hv_int : IntegrableOn v (Icc 0 t) :=
    ((isAdmissibleVariation_iff t v).mp hv).1.integrable one_le_two
  rw [reducedHessian_eq_extendedHessian A ht_icc hv_int]
  exact hcoer t ht v hv

end PerturbedCoercivity

end

end Papers.arxiv_2610_10813
