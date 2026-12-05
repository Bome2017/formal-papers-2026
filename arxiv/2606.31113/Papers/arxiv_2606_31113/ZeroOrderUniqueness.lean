module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31113.AdmissibleClasses
public import Papers.arxiv_2606_31113.SpectralRemainder

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall

/-!
# Zero-Order Source Identification and Regularity Obstructions at $t = 0^+$

Formalizes simultaneous order-and-source identification in
$\mathcal{P}_0 = \{p \in C([0, T]; \mathbb{k}) : p(0) \ne 0\}$, fixed-order source uniqueness in
$C([0, T]; \mathbb{k})$, higher-order $H_\gamma$ regularity of $\partial_t^\alpha R_{p, \alpha}$,
the $H_\theta$ extra-regularity obstruction, and the $t \to 0^+$ zero-limit obstruction (via both
the evolution equation and the Volterra integral equation) from
`main.tex` (`arXiv:2606.31113`).

## Main declarations

- `Papers.«arxiv-2606.31113».harmonicMulOp_single_mem_domain`,
  `Papers.«arxiv-2606.31113».eqOn_Icc_of_inner_fractionalEvolutionSol_eq`: basis domain membership
  and fixed-order source uniqueness on $[0, T]$ ($0 < \alpha < 2$).
- `Papers.«arxiv-2606.31113».uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0_of_lt_two`,
  `Papers.«arxiv-2606.31113».uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0`,
  `Papers.«arxiv-2606.31113».harmonicMulOp_isInClassP0_fractionalEvolutionSol_witness`:
  simultaneous identification in $\mathcal{P}_0$ across $0 < \alpha, \beta < 2$, specialization to
  $\alpha, \beta \in (0, 1)$, and non-vacuity witness on `LinearPMap.harmonicMulOp`.
- `Papers.«arxiv-2606.31113».rlDeriv_self_inner_eq_add_rlDeriv_remOrderOne_ae`,
  `Papers.«arxiv-2606.31113».memRLSobolev_rlDeriv_remOrderOne`,
  `Papers.«arxiv-2606.31113».memRLSobolev_of_memRLSobolev_rlDeriv_inner`,
  `Papers.«arxiv-2606.31113».eq_zero_at_zero_of_memRLSobolev_rlDeriv_inner`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_memRLSobolev_rlDeriv_inner_of_isInClassP0`,
  `Papers.«arxiv-2606.31113».harmonicMulOp_memRLSobolev_rlDeriv_id_witness`:
  endpoint $\partial_t^\alpha$ decomposition, $H_\gamma$ regularity of
  $\partial_t^\alpha R_{p, \alpha}$, $H_\gamma$ lifting, $p(0) = 0$ obstruction, $\mathcal{P}_0$
  vanishing, and witness $p(t) = t$.
- `Papers.«arxiv-2606.31113».eq_zero_at_zero_of_tendsto_rlDeriv_inner`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0`,
  `Papers.«arxiv-2606.31113».tendsto_fractionalEvolutionSol_nhdsGT_zero_of_continuousOn`,
  `Papers.«arxiv-2606.31113».eq_zero_at_zero_of_tendsto_rlDeriv_inner_via_volterra`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0_via_volterra`,
  `Papers.«arxiv-2606.31113».harmonicMulOp_tendsto_rlDeriv_id_witness`:
  zero-limit obstructions via the evolution and Volterra equations, automatic zero-limit lemma,
  and witness on `LinearPMap.harmonicMulOp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, Section 1,
lines 410--444; Section `\ref{sec4}`, lines 915--960; Section `\ref{sec5}`, lines 1026--1027):
- `\ref{cor1}` and fixed-order remark (lines 414--418):
  `Papers.«arxiv-2606.31113».eqOn_Icc_of_inner_fractionalEvolutionSol_eq`,
  `Papers.«arxiv-2606.31113».uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0_of_lt_two`
  (generalizing $\alpha, \beta \in (0, 1)$ to $0 < \alpha, \beta < 2$),
  `Papers.«arxiv-2606.31113».uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0`.
- `\ref{thm5}` (lines 419--421, 917--945; line 420 writes $H_\theta(0, T; X)$ for the scalar
  inner product, written as scalar $H_\theta(0, T)$ on line 920, formalized on
  $H_\theta(0, T; \mathbb{k})$ for $1/2 < \alpha < 2$, $1/2 < \theta$):
  `Papers.«arxiv-2606.31113».memRLSobolev_rlDeriv_remOrderOne`,
  `Papers.«arxiv-2606.31113».memRLSobolev_of_memRLSobolev_rlDeriv_inner`,
  `Papers.«arxiv-2606.31113».eq_zero_at_zero_of_memRLSobolev_rlDeriv_inner`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_memRLSobolev_rlDeriv_inner_of_isInClassP0`.
- `\ref{thm6}` and zero-limit / Volterra remarks (lines 432--443, 946--960, 1026--1027):
  `Papers.«arxiv-2606.31113».eq_zero_at_zero_of_tendsto_rlDeriv_inner`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0`,
  `Papers.«arxiv-2606.31113».tendsto_fractionalEvolutionSol_nhdsGT_zero_of_continuousOn`,
  `Papers.«arxiv-2606.31113».eq_zero_at_zero_of_tendsto_rlDeriv_inner_via_volterra`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0_via_volterra`.

-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Shared Sobolev, $L^2$, Limit, and Spectral Helpers -/

section SharedHelpers

private lemma memLp_two_of_continuousOn {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {p : ℝ → E} (hp : ContinuousOn p (Icc 0 T)) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hp
  refine MemLp.of_bound
    ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

private lemma rpow_isLittleO_rpow_nhdsGT_zero {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ b) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ a := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact fun h ↦ absurd h (Real.rpow_pos_of_pos ht _).ne'
  · have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (b - a)) (Ioi 0) 0 :=
      (Real.continuous_rpow_const (sub_pos.mpr hab).le).continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using hcont.tendsto
    exact hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); rw [← Real.rpow_sub ht])

private lemma memRLSobolev_const_mul {𝕜 : Type*} [RCLike 𝕜] {γ T : ℝ} (hγ : 0 < γ)
    (c : 𝕜) {g : ℝ → 𝕜} (hg : MemRLSobolev γ T g) :
    MemRLSobolev γ T (fun t ↦ c * g t) :=
  hg.clm_comp hγ ((c • ContinuousLinearMap.id 𝕜 𝕜).restrictScalars ℝ)

private lemma memRLSobolev_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ₁ γ₂ T : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) {v : ℝ → E}
    (hv : MemRLSobolev γ₂ T v) : MemRLSobolev γ₁ T v := by
  rcases hγ₁₂.eq_or_lt with rfl | hlt
  · exact hv
  · obtain ⟨w, hw, heq⟩ := hv
    have hsub : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
    have hcomp := riemannLiouvilleIntegral_comp_ae hγ₁ hsub (hw.integrable one_le_two)
    rw [show γ₁ + (γ₂ - γ₁) = γ₂ by ring] at hcomp
    exact ⟨riemannLiouvilleIntegral (γ₂ - γ₁) 0 w,
      hw.riemannLiouvilleIntegral hsub, heq.trans hcomp.symm⟩

/-- Every standard coordinate basis vector $e_k$ belongs to `LinearPMap.harmonicMulOp.domain`. -/
theorem harmonicMulOp_single_mem_domain (k : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) ∈ LinearPMap.harmonicMulOp.domain := by
  rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
  rw [lp.single_apply, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hn),
    mul_zero, zero_pow two_ne_zero]

private lemma harmonicMulOp_single_zero_inner_ne_zero :
    ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ), lp.single 2 0 1⟫_ℝ ≠ 0 := by
  rw [lp.inner_single_left, lp.single_apply_self, real_inner_self_eq_norm_sq, norm_one, one_pow]
  exact one_ne_zero

private lemma eq_of_ae_eq_Ioo_of_tendsto_nhdsGT {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 < T) {g h : ℝ → E} (hgh : g =ᵐ[volume.restrict (Ioo 0 T)] h)
    {a b : E} (hg : Tendsto g (𝓝[>] 0) (𝓝 a)) (hh : Tendsto h (𝓝[>] 0) (𝓝 b)) :
    a = b := by
  by_contra hne
  have hev : ∀ᶠ t in 𝓝[>] 0, g t ≠ h t := by
    filter_upwards [(hg.sub hh).eventually
      (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hne))] with t ht
    exact sub_ne_zero.mp ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hδ' : 0 < min T δ := lt_min hT hδ
  have hsub : Ioo 0 (min T δ) ⊆ {t | g t ≠ h t} ∩ Ioo 0 T := fun t ht ↦
    ⟨hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
               exact ht.2.trans_le (min_le_right _ _), ht.1⟩,
     ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  have hnull : volume ({t | g t ≠ h t} ∩ Ioo 0 T) = 0 := by
    simpa only [Measure.restrict_apply' measurableSet_Ioo] using ae_iff.mp hgh
  exact ((Measure.measure_Ioo_pos volume).mpr hδ').ne' (measure_mono_null hsub hnull)

private lemma norm_tsum_causalConv_mittagLeffler_self_le {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T C₀ : ℝ} (hα : 0 < α) (hC₀ : 0 < C₀)
    (hml_bd : ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler α α (-ξ)| ≤ C₀)
    (f : X) (ψ : A.domain) {r : ℝ → 𝕜} (hr_cont : ContinuousOn r (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ‖∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (α - 1) *
        Real.mittagLeffler α α
          (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) r t *
      ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
      (C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖r s‖ := by
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let k : ℕ → ℝ → ℝ := fun n u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-lam n * u ^ α)
  let c : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜
  let I : ℝ := C₀ * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖r s‖
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun s ↦ t - s)
      (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
    simpa only [hpre] using (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      t).restrict_preimage (s := Ioo 0 t) measurableSet_Ioo
  have hr_meas_t : AEStronglyMeasurable r (volume.restrict (Ioo 0 t)) :=
    (hr_cont.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right ht.2.le))).aestronglyMeasurable measurableSet_Ioo
  have hr_int_t : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖r s‖) (Ioo 0 t) := by
    have hk_rev : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo 0 t) :=
      hmp.integrable_comp_of_integrable ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        ht.1.le).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
    refine (hk_rev.mul_const (max M 0)).mono'
      ((((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable).mul
        hr_meas_t.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((hM s ⟨hs.1.le, (hs.2.trans ht.2).le⟩).trans (le_max_left M 0))
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  have hterm_le : ∀ n : ℕ, ‖causalConv (k n) r t * c n‖ ≤ I * ‖c n‖ := fun n ↦ by
    have hc_le : ‖causalConv (k n) r t‖ ≤ I := by
      dsimp only [I]; rw [causalConv_def, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hr_int_t.const_mul C₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hml := hml_bd (lam n * (t - s) ^ α) (mul_nonneg
        (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le (Real.rpow_nonneg hts.le _))
      rw [show -(lam n * (t - s) ^ α) = -lam n * (t - s) ^ α by ring] at hml
      dsimp only [k]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hts.le _)]
      calc (t - s) ^ (α - 1) * |Real.mittagLeffler α α (-lam n * (t - s) ^ α)| * ‖r s‖
          ≤ (t - s) ^ (α - 1) * C₀ * ‖r s‖ := by gcongr
        _ = C₀ * ((t - s) ^ (α - 1) * ‖r s‖) := by ring
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha_sum.mul_left I)
  have hI_nn : 0 ≤ I := mul_nonneg hC₀.le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _))
  calc ‖∑' n, causalConv (k n) r t * c n‖
      ≤ ∑' n, ‖causalConv (k n) r t * c n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n, I * ‖c n‖ := hsum_norm.tsum_le_tsum hterm_le (ha_sum.mul_left I)
    _ = I * ∑' n, ‖c n‖ := tsum_mul_left
    _ ≤ I * (‖f‖ * ‖A ψ‖) := mul_le_mul_of_nonneg_left
        (LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f) hI_nn
    _ = (C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖r s‖ := by dsimp [I]; ring

end SharedHelpers

/-! ### 2. Fixed-Order Uniqueness and Simultaneous Identification in $\mathcal{P}_0$ -/

section FixedOrderAndClassP0

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]

private lemma eq_of_isInClassP0_inner_fractionalEvolutionSol_eq
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α β T : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hβ : 0 < β) (hβ2 : β < 2) (hT : 0 < T) (f : X) (ψ : A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p q : ℝ → 𝕜} (hp : IsInClassP0 T p) (hq : IsInClassP0 T q)
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜) :
    α = β := by
  have hasymp : ∀ {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {r : ℝ → 𝕜} (hr : IsInClassP0 T r),
      ∃ d : 𝕜, d ≠ 0 ∧
        (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv γ f r t⟫_𝕜 -
          (t ^ γ : ℝ) • d) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ := by
    intro γ hγ hγ2 r hr
    obtain ⟨hr_cont, hr0⟩ := isInClassP0_iff.mp hr
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
    have hr_meas : AEStronglyMeasurable r (volume.restrict (Ioo 0 T)) :=
      (hr_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hG_pos : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
    let d : 𝕜 := ((Real.Gamma (γ + 1))⁻¹ : ℝ) • (⟪(ψ : X), f⟫_𝕜 * r 0)
    have hd_ne : d ≠ 0 := by
      dsimp only [d]; rw [RCLike.real_smul_eq_coe_mul]
      exact mul_ne_zero (RCLike.ofReal_ne_zero.mpr (inv_ne_zero hG_pos.ne'))
        (mul_ne_zero hfψ hr0)
    have hrl_o := (riemannLiouvilleIntegral_isLittleO_of_isInClassP0 hT hγ hr).const_mul_left
      ⟪(ψ : X), f⟫_𝕜
    have hrl_eq : (fun t ↦ ⟪(ψ : X), f⟫_𝕜 *
        (riemannLiouvilleIntegral γ 0 r t - ((t ^ γ / Real.Gamma (γ + 1) : ℝ) • r 0))) =
        fun t ↦ ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral γ 0 r t - (t ^ γ : ℝ) • d := by
      ext t; dsimp only [d]
      rw [mul_sub, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div, RCLike.ofReal_inv]; ring
    rw [hrl_eq] at hrl_o
    obtain ⟨C, _, hrem_bd⟩ := norm_remOrderOne_le (𝕜 := 𝕜) (X := X) hγ hγ2
    have hrem_O : remOrderOne A hA hpos hinv γ r f (ψ : X) =O[𝓝[>] 0]
        fun t : ℝ ↦ t ^ (2 * γ) := by
      refine IsBigO.of_bound (C * max M 0 * ‖f‖ * ‖A ψ‖) ?_
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      have ht_bd := hrem_bd A hA hpos hinv T r f ψ (le_max_right M 0)
        (fun s hs ↦ (hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
        t (Ioo_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]; exact ht_bd.trans_eq (by ring)
    have hrem_o : remOrderOne A hA hpos hinv γ r f (ψ : X) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ :=
      hrem_O.trans_isLittleO (rpow_isLittleO_rpow_nhdsGT_zero (by linarith))
    refine ⟨d, hd_ne, (hrl_o.add hrem_o).congr' ?_ EventuallyEq.rfl⟩
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    rw [inner_fractionalEvolutionSol_eq_add_remOrderOne A hA hpos hinv hγ hγ2 f (ψ : X)
      hr_meas (fun s hs ↦ hM s (Ioo_subset_Icc_self hs)) (Ioo_subset_Icc_self ht)]; abel
  obtain ⟨d₁, hd₁, hf₁⟩ := hasymp hα hα2 hp
  obtain ⟨d₂, hd₂, hf₂⟩ := hasymp hβ hβ2 hq
  have hev : (fun t ↦ (t ^ α : ℝ) • d₁ +
        (⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 - (t ^ α : ℝ) • d₁))
      =ᶠ[𝓝[>] 0]
      (fun t ↦ (t ^ β : ℝ) • d₂ +
        (⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜 - (t ^ β : ℝ) • d₂)) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht; simp only [add_sub_cancel, heq t ht]
  exact (eq_of_rpow_smul_add_isLittleO_eq hd₁ hd₂ hev hf₁ hf₂).1

/-- Fixed-order temporal source uniqueness: for $0 < \alpha < 2$, $T > 0$, $\psi \in \mathcal{D}(A)$
with $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and $p, q \in C([0, T]; \mathbb{k})$, if
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi, u_{q, \alpha}(t) \rangle_{\mathbb{k}}$ for all $t \in (0, T)$, then $p(t) = q(t)$ for
all $t \in [0, T]$. -/
theorem eqOn_Icc_of_inner_fractionalEvolutionSol_eq
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p q : ℝ → 𝕜}
    (hp : ContinuousOn p (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f q t⟫_𝕜) :
    ∀ t ∈ Icc 0 T, p t = q t := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let μ := volume.restrict (Ioo 0 T)
  let r : ℝ → 𝕜 := p - q
  have hr_cont : ContinuousOn r (Icc 0 T) := hp.sub hq
  have hr_mem : MemLp r 2 μ := memLp_two_of_continuousOn hr_cont
  let u₁ := fractionalEvolutionSol A hA hpos hinv α f p
  let u₂ := fractionalEvolutionSol A hA hpos hinv α f q
  have hu₁ := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f
    (memLp_two_of_continuousOn hp)
  have hu₂ := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f
    (memLp_two_of_continuousOn hq)
  rw [isFractionalEvolutionSol_iff] at hu₁ hu₂
  obtain ⟨hu₁_sob, w₁, hw₁_mem, hw₁_dom, hw₁_eq⟩ := hu₁
  obtain ⟨hu₂_sob, w₂, hw₂_mem, hw₂_dom, hw₂_eq⟩ := hu₂
  have hu_sub_sol : IsFractionalEvolutionSol A α T f r (u₁ - u₂) := by
    rw [isFractionalEvolutionSol_iff]
    refine ⟨hu₁_sob.sub hα hu₂_sob, w₁ - w₂, hw₁_mem.sub hw₂_mem, ?_, ?_⟩
    · filter_upwards [hw₁_dom, hw₂_dom] with t ⟨ht₁, hA₁⟩ ⟨ht₂, hA₂⟩
      refine ⟨A.domain.sub_mem ht₁ ht₂, ?_⟩
      change A (⟨u₁ t, ht₁⟩ - ⟨u₂ t, ht₂⟩) = w₁ t - w₂ t
      rw [A.map_sub, hA₁, hA₂]
    · filter_upwards [rlDeriv_sub_ae hα hu₁_sob hu₂_sob, hw₁_eq, hw₂_eq] with t ht1 ht2 ht3
      simp only [Pi.sub_apply, r] at ht1 ht2 ht3 ⊢
      rw [ht1, ht2, ht3, sub_smul]; abel
  have hu_ae : u₁ - u₂ =ᵐ[μ] fractionalEvolutionSol A hA hpos hinv α f r :=
    eq_ae_of_isFractionalEvolutionSol hA hpos hinv hα hu_sub_sol
      (isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hr_mem)
  have hderiv_zero :
      rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f r t⟫_𝕜) =ᵐ[μ] 0 := by
    refine (rlDeriv_congr_ae hα ?_).trans (rlDeriv_zero_ae hα)
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rw [← ht, Pi.sub_apply, inner_sub_right, Pi.zero_apply, sub_eq_zero]; exact heq t ht_mem
  have hlem3 := rlDeriv_self_inner_fractionalEvolutionSol_ae A hA hpos hinv hα hα2 hT.le f ψ hr_mem
  obtain ⟨C₀, hC₀, hml_bd, _⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  let G : ℝ := (C₀ * ‖f‖ * ‖A ψ‖) / ‖⟪(ψ : X), f⟫_𝕜‖
  let φ : ℝ → ℝ := fun t ↦ ‖r t‖
  have hstep : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      φ t ≤ 0 + G * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * φ s := by
    rw [← restrict_Ioo_eq_restrict_Ico]
    filter_upwards [hderiv_zero, hlem3, ae_restrict_mem measurableSet_Ioo] with t ht0 hts ht
    have hprod_le : ‖⟪(ψ : X), f⟫_𝕜‖ * φ t ≤
        (C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * φ s := by
      rw [← norm_mul, sub_eq_zero.mp (ht0.symm.trans hts).symm]
      exact norm_tsum_causalConv_mittagLeffler_self_le A hA hpos hinv hα hC₀ hml_bd f ψ hr_cont ht
    rw [zero_add, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    calc φ t = (‖⟪(ψ : X), f⟫_𝕜‖ * φ t) / ‖⟪(ψ : X), f⟫_𝕜‖ := by
            rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hfψ)]
      _ ≤ ((C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * φ s) /
            ‖⟪(ψ : X), f⟫_𝕜‖ := div_le_div_of_nonneg_right hprod_le (norm_nonneg _)
      _ = G * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * φ s := by dsimp only [G]; ring
  have hgron := ae_fractional_gronwall_Ico hα
    ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn (Ico 0 T))
    ((hr_cont.norm.mono Ico_subset_Icc_self).locallyIntegrableOn measurableSet_Ico)
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun _ _ ↦ by positivity) (fun _ _ _ _ _ ↦ le_rfl) hstep
  rw [← restrict_Ioo_eq_restrict_Ico] at hgron
  have hr_ae : r =ᵐ[volume.restrict (Icc 0 T)] 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hgron] with t ht
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at ht
    exact norm_le_zero_iff.mp ht
  have hr_Icc := Measure.eqOn_Icc_of_ae_eq volume hT.ne hr_ae hr_cont continuousOn_const
  exact fun t ht ↦ sub_eq_zero.mp (hr_Icc ht)

/-- Simultaneous identification of fractional order and temporal source in $\mathcal{P}_0$ for all
$0 < \alpha < 2$ and $0 < \beta < 2$: if $T > 0$, $\psi \in \mathcal{D}(A)$,
$\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, $p, q \in \mathcal{P}_0$, and
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi, u_{q, \beta}(t) \rangle_{\mathbb{k}}$ on $(0, T)$, then $\alpha = \beta$ and
$p = q$ on $[0, T]$. -/
theorem uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0_of_lt_two
    {α β T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hβ2 : β < 2) (hT : 0 < T)
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : IsInClassP0 T p) (hq : IsInClassP0 T q)
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜) :
    α = β ∧ ∀ t ∈ Icc 0 T, p t = q t := by
  have hα_eq := eq_of_isInClassP0_inner_fractionalEvolutionSol_eq A hA hpos hinv
    hα hα2 hβ hβ2 hT f ψ hfψ hp hq heq
  subst hα_eq
  exact ⟨rfl, eqOn_Icc_of_inner_fractionalEvolutionSol_eq A hA hpos hinv hα hα2 hT f ψ
    hfψ (isInClassP0_iff.mp hp).1 (isInClassP0_iff.mp hq).1 heq⟩

/-- Simultaneous identification of fractional order $\alpha \in (0, 1)$ and temporal source
$p \in \mathcal{P}_0$ from scalar-product observations
$t \mapsto \langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}}$ on $(0, T)$. -/
theorem uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0
    {α β T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T)
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : IsInClassP0 T p) (hq : IsInClassP0 T q)
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜) :
    α = β ∧ ∀ t ∈ Icc 0 T, p t = q t :=
  uniq_of_inner_fractionalEvolutionSol_eq_of_isInClassP0_of_lt_two
    hα.1 (by linarith [hα.2]) hβ.1 (by linarith [hβ.2]) hT A hA hpos hinv f ψ hfψ hp hq heq

/-- Joint intended-domain non-vacuity witness on `LinearPMap.harmonicMulOp` for
$\mathcal{P}_0$ simultaneous identification with $\alpha = \beta = 1/2$, $T = 1$,
$f = \psi = e_0$, and $p(t) = q(t) = 1 + t^2$. -/
theorem harmonicMulOp_isInClassP0_fractionalEvolutionSol_witness :
    let A := LinearPMap.harmonicMulOp
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let p : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    ∃ hψ : e₀ ∈ A.domain, ⟪e₀, e₀⟫_ℝ ≠ 0 ∧ IsInClassP0 (1 : ℝ) p ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        ⟪(⟨e₀, hψ⟩ : A.domain).1, fractionalEvolutionSol A LinearPMap.isSelfAdjoint_harmonicMulOp
          LinearPMap.isPositiveDefinite_harmonicMulOp LinearPMap.hasCompactInverse_harmonicMulOp
          (1 / 2) e₀ p t⟫_ℝ =
        ⟪(⟨e₀, hψ⟩ : A.domain).1, fractionalEvolutionSol A LinearPMap.isSelfAdjoint_harmonicMulOp
          LinearPMap.isPositiveDefinite_harmonicMulOp LinearPMap.hasCompactInverse_harmonicMulOp
          (1 / 2) e₀ p t⟫_ℝ :=
  ⟨harmonicMulOp_single_mem_domain 0, harmonicMulOp_single_zero_inner_ne_zero,
    isInClassP0_one_add_sq 1, ⟨by norm_num, by norm_num⟩, zero_lt_one, fun _ _ ↦ rfl⟩

/-! ### 3. Higher-Order Regularity of $\partial_t^\alpha R_{p,\alpha}$ and $H_\theta$ Obstruction -/

/-- Endpoint fractional-derivative decomposition for $0 < \alpha < 2$, $0 \le T$,
$\psi \in \mathcal{D}(A)$, and $p \in L^2(0, T; \mathbb{k})$:
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} =
\langle \psi, f \rangle_{\mathbb{k}} p + \partial_t^\alpha R_{p, \alpha}$ almost everywhere on
$(0, T)$. -/
theorem rlDeriv_self_inner_eq_add_rlDeriv_remOrderOne_ae
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) (ψ : A.domain) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t) +
          rlDeriv α T (remOrderOne A hA hpos hinv α p f (ψ : X)) := by
  have hlem3 := rlDeriv_self_inner_fractionalEvolutionSol_ae A hA hpos hinv hα hα2 hT f ψ hp
  have hrem := rlDeriv_remOrderOne_ae A hA hpos hinv hα hα2 hα (by linarith) hT p f ψ hp
  filter_upwards [hlem3, hrem] with t ht1 ht2
  rw [ht1, Pi.add_apply, ht2, sub_eq_add_neg]; congr 2
  refine tsum_congr fun n ↦ ?_
  congr 2; ext u; rw [show 2 * α - α - 1 = α - 1 by ring, show 2 * α - α = α by ring]

/-- Higher-order fractional Sobolev regularity of $\partial_t^\alpha R_{p, \alpha}$:
for $0 < \alpha < 2$, $0 < \gamma < \alpha$, $0 \le T$, $\psi \in \mathcal{D}(A)$, and
$p \in L^2(0, T; \mathbb{k})$, we have
$\partial_t^\alpha R_{p, \alpha} \in H_\gamma(0, T; \mathbb{k})$. -/
theorem memRLSobolev_rlDeriv_remOrderOne (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α γ T : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hγ : 0 < γ) (hγα : γ < α) (hT : 0 ≤ T)
    (p : ℝ → 𝕜) (f : X) (ψ : A.domain) (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev γ T (rlDeriv α T (remOrderOne A hA hpos hinv α p f (ψ : X))) := by
  have hsob := memRLSobolev_remOrderOne A hA hpos hinv hα hα2 (by linarith : 0 < α + γ)
    (by linarith : α + γ < 2 * α) hT p f ψ hp
  let w := rlDeriv (α + γ) T (remOrderOne A hA hpos hinv α p f (ψ : X))
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 T)) := memLp_rlDeriv _ _ _
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hr_eq := (riemannLiouvilleIntegral_rlDeriv_ae hsob).symm.trans
    (riemannLiouvilleIntegral_comp_ae hα hγ (hw_mem.integrable one_le_two)).symm
  exact ⟨w, hw_mem, (rlDeriv_congr_ae hα hr_eq).trans
    (rlDeriv_riemannLiouvilleIntegral_ae hα (hw_mem.riemannLiouvilleIntegral hγ))⟩

/-- Regularity lifting for $p \in L^2(0, T; \mathbb{k})$: if $1/2 < \alpha < 2$, $1/2 < \theta$,
$0 \le T$, $\psi \in \mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, T;
\mathbb{k})$, then $p \in H_\gamma(0, T; \mathbb{k})$ for some $\gamma > 1/2$. -/
theorem memRLSobolev_of_memRLSobolev_rlDeriv_inner
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α θ T : ℝ} (hα : 1 / 2 < α) (hα2 : α < 2)
    (hθ : 1 / 2 < θ) (hT : 0 ≤ T) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {p : ℝ → 𝕜} (hp_mem : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hsob : MemRLSobolev θ T
      (rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜))) :
    ∃ γ : ℝ, 1 / 2 < γ ∧ MemRLSobolev γ T p := by
  have hα_pos : 0 < α := by linarith
  have hsplit := rlDeriv_self_inner_eq_add_rlDeriv_remOrderOne_ae A hA hpos hinv
    hα_pos hα2 hT f ψ hp_mem
  let γ : ℝ := min θ ((1 / 2 + α) / 2)
  have hγ_half : 1 / 2 < γ := lt_min hθ (by linarith)
  have hγ_pos : 0 < γ := by linarith
  have hleft_sob := memRLSobolev_of_le hγ_pos (min_le_left _ _) hsob
  have hrem_gamma := memRLSobolev_rlDeriv_remOrderOne A hA hpos hinv hα_pos hα2 hγ_pos
    ((min_le_right _ _).trans_lt (by linarith)) hT p f ψ hp_mem
  have hw₁_sob : MemRLSobolev γ T (fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t) := by
    refine (hleft_sob.sub hγ_pos hrem_gamma).congr_ae ?_
    filter_upwards [hsplit] with t ht; simp only [Pi.sub_apply]
    rw [ht, Pi.add_apply, add_sub_cancel_right]
  refine ⟨γ, hγ_half, (memRLSobolev_const_mul hγ_pos (⟪(ψ : X), f⟫_𝕜)⁻¹ hw₁_sob).congr_ae
    (Eventually.of_forall fun t ↦ ?_)⟩
  dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hfψ, one_mul]

/-- Contrapositive form of the $H_\theta$ regularity obstruction for
$p \in C([0, T]; \mathbb{k})$: if $1/2 < \alpha < 2$, $1/2 < \theta$, $T > 0$,
$\psi \in \mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, T;
\mathbb{k})$, then necessarily $p(0) = 0$. -/
theorem eq_zero_at_zero_of_memRLSobolev_rlDeriv_inner
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α θ T : ℝ} (hα : 1 / 2 < α) (hα2 : α < 2)
    (hθ : 1 / 2 < θ) (hT : 0 < T) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {p : ℝ → 𝕜} (hp_cont : ContinuousOn p (Icc 0 T))
    (hsob : MemRLSobolev θ T
      (rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜))) :
    p 0 = 0 := by
  obtain ⟨γ, hγ_half, hp_sob⟩ := memRLSobolev_of_memRLSobolev_rlDeriv_inner
    A hA hpos hinv hα hα2 hθ hT.le f ψ hfψ (memLp_two_of_continuousOn hp_cont) hsob
  obtain ⟨v, hv_cont, hv0, hpv⟩ := exists_continuousOn_eq_ae_of_memRLSobolev hγ_half hT.le hp_sob
  have hpv_Icc : p =ᵐ[volume.restrict (Icc 0 T)] v := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (Measure.eqOn_Icc_of_ae_eq volume hT.ne hpv_Icc hp_cont hv_cont
    (left_mem_Icc.mpr hT.le)).trans hv0

/-- Non-existence of extra $H_\theta$ regularity for $p \in \mathcal{P}_0$: for
$1/2 < \alpha < 2$, $1/2 < \theta$, $T > 0$, $\psi \in \mathcal{D}(A)$ with
$\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and $p \in \mathcal{P}_0$, if
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, T;
\mathbb{k})$, then $p(t) = 0$ for all $t \in (0, T)$ (by contradiction with $p(0) \ne 0$). -/
theorem eq_zero_on_Ioo_of_memRLSobolev_rlDeriv_inner_of_isInClassP0
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α θ T : ℝ} (hα : 1 / 2 < α) (hα2 : α < 2)
    (hθ : 1 / 2 < θ) (hT : 0 < T) (f : X) (ψ : A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp : IsInClassP0 T p)
    (hsob : MemRLSobolev θ T
      (rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜))) :
    ∀ t ∈ Ioo 0 T, p t = 0 :=
  absurd (eq_zero_at_zero_of_memRLSobolev_rlDeriv_inner A hA hpos hinv hα hα2 hθ hT f ψ hfψ
    (isInClassP0_iff.mp hp).1 hsob) (isInClassP0_iff.mp hp).2

/-- Joint non-vacuity witness on `LinearPMap.harmonicMulOp` at $\alpha = 3/4$, $\theta = 5/8$,
$T = 1$, $f = \psi = e_0$, and $p(t) = t$: all hypotheses of the contrapositive
$H_\theta$-regularity theorem hold, $p \ne 0$, and $p(0) = 0$. -/
theorem harmonicMulOp_memRLSobolev_rlDeriv_id_witness :
    let A := LinearPMap.harmonicMulOp
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let p : ℝ → ℝ := id
    ∃ hψ : e₀ ∈ A.domain,
      (1 / 2 : ℝ) < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1 ∧
      (1 / 2 : ℝ) < (5 / 8 : ℝ) ∧ (5 / 8 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      ⟪e₀, e₀⟫_ℝ ≠ 0 ∧ ContinuousOn p (Icc 0 1) ∧ p ≠ 0 ∧ p 0 = 0 ∧
      MemRLSobolev (5 / 8 : ℝ) 1 (rlDeriv (3 / 4 : ℝ) 1 (fun t ↦
        ⟪(⟨e₀, hψ⟩ : A.domain).1, fractionalEvolutionSol A LinearPMap.isSelfAdjoint_harmonicMulOp
          LinearPMap.isPositiveDefinite_harmonicMulOp LinearPMap.hasCompactInverse_harmonicMulOp
          (3 / 4) e₀ p t⟫_ℝ)) := by
  intro A e₀ p
  have hA := LinearPMap.isSelfAdjoint_harmonicMulOp
  have hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
  have hinv := LinearPMap.hasCompactInverse_harmonicMulOp
  have hψ := harmonicMulOp_single_mem_domain 0
  let ψ : A.domain := ⟨e₀, hψ⟩
  have hp_cont : ContinuousOn p (Icc 0 1) := continuous_id.continuousOn
  have hp_mem := memLp_two_of_continuousOn hp_cont
  have hsplit := rlDeriv_self_inner_eq_add_rlDeriv_remOrderOne_ae A hA hpos hinv
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 2) zero_le_one e₀ ψ hp_mem
  have hid_sob : MemRLSobolev (5 / 8) 1 p := by
    refine memRLSobolev_of_le (by norm_num) (by norm_num : (5 / 8 : ℝ) ≤ 1)
      ((memRLSobolev_rpow_div_gamma zero_lt_one 1).congr_ae (Eventually.of_forall fun t ↦ ?_))
    dsimp only [p]; rw [Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one, div_one, id_eq]
  have hw₁_sob : MemRLSobolev (5 / 8) 1 (fun t ↦ ⟪(ψ : lp (fun _ : ℕ ↦ ℝ) 2), e₀⟫_ℝ * p t) :=
    memRLSobolev_const_mul (by norm_num) _ hid_sob
  have hrem_gamma := memRLSobolev_rlDeriv_remOrderOne A hA hpos hinv
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num) zero_le_one p e₀ ψ hp_mem
  exact ⟨hψ, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
    harmonicMulOp_single_zero_inner_ne_zero, hp_cont, fun h ↦ one_ne_zero (congrFun h 1), rfl,
    (hw₁_sob.add (by norm_num) hrem_gamma).congr_ae hsplit.symm⟩

/-! ### 4. Zero-Limit Obstruction at $t = 0^+$ via Evolution and Volterra Equations -/

/-- Contrapositive zero-limit obstruction at $t = 0^+$ via the evolution equation for
$0 < \alpha < 2$: if $T > 0$, $\psi \in \mathcal{D}(A)$ with
$\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, $p \in C([0, T]; \mathbb{k})$,
$u_{p, \alpha}(t) \to 0$ as $t \to 0^+$, and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} = g$ a.e. on $(0, T)$ with
$g(t) \to 0$ as $t \to 0^+$, then necessarily $p(0) = 0$. -/
theorem eq_zero_at_zero_of_tendsto_rlDeriv_inner
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜}
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hu_lim : Tendsto (fractionalEvolutionSol A hA hpos hinv α f p) (𝓝[>] 0) (𝓝 0))
    {g : ℝ → 𝕜}
    (hg_ae : rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] g)
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    p 0 = 0 := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let μ := volume.restrict (Ioo 0 T)
  have hsol := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f
    (memLp_two_of_continuousOn hp_cont)
  rw [isFractionalEvolutionSol_iff] at hsol
  obtain ⟨hu_sob, w, _, hw_dom, hrl_u⟩ := hsol
  have hcomm := rlDeriv_inner_ae (𝕜 := 𝕜) hα (ψ : X) hu_sob
  let h : ℝ → 𝕜 := fun t ↦ -⟪A ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 +
    ⟪(ψ : X), f⟫_𝕜 * p t
  have hgh_ae : g =ᵐ[μ] h := by
    filter_upwards [hg_ae, hcomm, hrl_u, hw_dom] with t ht1 ht2 ht3 ⟨ht_dom, hAt⟩
    rw [← ht1, ht2, ht3, inner_add_right, inner_neg_right, inner_smul_right, ← hAt,
      (hA.isFormalAdjoint ψ ⟨fractionalEvolutionSol A hA hpos hinv α f p t, ht_dom⟩).symm,
      mul_comm (p t) ⟪(ψ : X), f⟫_𝕜]
  have hp_gt : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) :=
    (hp_cont.continuousWithinAt (left_mem_Icc.mpr hT.le)).mono_left
      (by rw [← nhdsWithin_Ioo_eq_nhdsGT hT]; exact nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hAψ_lim : Tendsto (fun t ↦ ⟪A ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, innerSL_apply_apply, inner_zero_right] using
      ((innerSL 𝕜 (A ψ)).continuous.tendsto 0).comp hu_lim
  have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 (⟪(ψ : X), f⟫_𝕜 * p 0)) := by
    simpa only [h, neg_zero, zero_add] using hAψ_lim.neg.add (hp_gt.const_mul ⟪(ψ : X), f⟫_𝕜)
  exact (mul_eq_zero.mp (eq_of_ae_eq_Ioo_of_tendsto_nhdsGT hT hgh_ae hg_lim hh_lim).symm
    ).resolve_left hfψ

/-- Zero-limit obstruction for $p \in \mathcal{P}_0$ and $0 < \alpha < 2$: if
$\psi \in \mathcal{D}(A)$, $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$,
$p \in \mathcal{P}_0$, $u_{p, \alpha}(t) \to 0$ as $t \to 0^+$, and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} = g$ a.e. on $(0, T)$ with
$g(t) \to 0$ as $t \to 0^+$, then $p(t) = 0$ for all $t \in (0, T)$ (by contradiction with
$p(0) \ne 0$). -/
theorem eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp : IsInClassP0 T p)
    (hu_lim : Tendsto (fractionalEvolutionSol A hA hpos hinv α f p) (𝓝[>] 0) (𝓝 0))
    {g : ℝ → 𝕜}
    (hg_ae : rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] g)
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioo 0 T, p t = 0 :=
  absurd (eq_zero_at_zero_of_tendsto_rlDeriv_inner A hA hpos hinv hα hα2 hT f ψ hfψ
    (isInClassP0_iff.mp hp).1 hu_lim hg_ae hg_lim) (isInClassP0_iff.mp hp).2

/-- Automatic zero-limit property for $u_{p, \alpha}$ at $t = 0^+$ when
$p \in C([0, T]; \mathbb{k})$ and $0 < \alpha < 2$. -/
theorem tendsto_fractionalEvolutionSol_nhdsGT_zero_of_continuousOn
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) {p : ℝ → 𝕜} (hp_cont : ContinuousOn p (Icc 0 T)) :
    Tendsto (fractionalEvolutionSol A hA hpos hinv α f p) (𝓝[>] 0) (𝓝 0) := by
  have hu_cont := continuousOn_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hp_cont
  rw [← fractionalEvolutionSol_zero A hA hpos hinv α f p]
  refine (hu_cont.continuousWithinAt (left_mem_Icc.mpr hT.le)).mono_left ?_
  rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
  exact nhdsWithin_mono 0 Ioo_subset_Icc_self

/-- Direct Volterra derivation of $p(0) = 0$ without assuming $u_{p, \alpha}(t) \to 0$ explicitly:
for $0 < \alpha < 2$, $T > 0$, $\psi \in \mathcal{D}(A)$ with
$\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and $p \in C([0, T]; \mathbb{k})$, if
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} = g$ a.e. on $(0, T)$ with
$g(t) \to 0$ as $t \to 0^+$, then the Volterra integral term is $O(t^\alpha) \to 0$ and hence
$p(0) = 0$. -/
theorem eq_zero_at_zero_of_tendsto_rlDeriv_inner_via_volterra
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜}
    (hp_cont : ContinuousOn p (Icc 0 T)) {g : ℝ → 𝕜}
    (hg_ae : rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] g)
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    p 0 = 0 := by
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let k : ℕ → ℝ → ℝ := fun n u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-lam n * u ^ α)
  let c : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜
  let K : ℝ → 𝕜 := fun t ↦ ∑' n : ℕ, causalConv (k n) p t * c n
  let h : ℝ → 𝕜 := fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t - K t
  have hlem3 := rlDeriv_self_inner_fractionalEvolutionSol_ae A hA hpos hinv hα hα2 hT.le f ψ
    (memLp_two_of_continuousOn hp_cont)
  have hgh_ae : g =ᵐ[volume.restrict (Ioo 0 T)] h := hg_ae.symm.trans hlem3
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  obtain ⟨C₀, hC₀, _, hint_bd⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  have hK_lim : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℝ := (C₀ / α * max M 0) * (‖f‖ * ‖A ψ‖)
    have hrpow : Tendsto (fun t : ℝ ↦ B * t ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ α) (Ioi 0) 0 :=
        (Real.continuous_rpow_const hα.le).continuousWithinAt
      simpa [Real.zero_rpow hα.ne'] using hc.tendsto.const_mul B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    let Ct : ℝ := C₀ / α * t ^ α * max M 0
    have hCt_nn : 0 ≤ Ct := mul_nonneg (mul_nonneg (div_nonneg hC₀.le hα.le)
      (Real.rpow_nonneg ht.1.le _)) (le_max_right M 0)
    have hterm_le : ∀ n : ℕ, ‖causalConv (k n) p t * c n‖ ≤ Ct * ‖c n‖ := fun n ↦ by
      have hc_le : ‖causalConv (k n) p t‖ ≤ Ct :=
        (norm_causalConv_le_integral_abs_mul ht.1.le
          (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) t)
          (fun s hs ↦ (hM s ⟨hs.1.le, (hs.2.trans ht.2).le⟩).trans (le_max_left M 0))).trans
          (mul_le_mul_of_nonneg_right
            (hint_bd (lam n) t (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht.1.le)
            (le_max_right M 0))
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
    have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha_sum.mul_left Ct)
    calc ‖K t‖ ≤ ∑' n, ‖causalConv (k n) p t * c n‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n, Ct * ‖c n‖ := hsum.tsum_le_tsum hterm_le (ha_sum.mul_left Ct)
      _ = Ct * ∑' n, ‖c n‖ := tsum_mul_left
      _ ≤ Ct * (‖f‖ * ‖A ψ‖) := mul_le_mul_of_nonneg_left
          (LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f) hCt_nn
      _ = B * t ^ α := by dsimp only [Ct, B]; ring
  have hp_gt : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) :=
    (hp_cont.continuousWithinAt (left_mem_Icc.mpr hT.le)).mono_left
      (by rw [← nhdsWithin_Ioo_eq_nhdsGT hT]; exact nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 (⟪(ψ : X), f⟫_𝕜 * p 0)) := by
    simpa only [h, sub_zero] using (hp_gt.const_mul ⟪(ψ : X), f⟫_𝕜).sub hK_lim
  exact (mul_eq_zero.mp (eq_of_ae_eq_Ioo_of_tendsto_nhdsGT hT hgh_ae hg_lim hh_lim).symm
    ).resolve_left hfψ

/-- Direct Volterra derivation of $p = 0$ on $(0, T)$ for $p \in \mathcal{P}_0$ and $0 < \alpha < 2$
from $\lim_{t \to 0^+} \partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}}(t) = 0$
alone (without requiring $\lim_{t \to 0^+} u_{p, \alpha}(t) = 0$ as an explicit hypothesis). -/
theorem eq_zero_on_Ioo_of_tendsto_rlDeriv_inner_of_isInClassP0_via_volterra
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp : IsInClassP0 T p)
    {g : ℝ → 𝕜}
    (hg_ae : rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] g)
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioo 0 T, p t = 0 :=
  absurd (eq_zero_at_zero_of_tendsto_rlDeriv_inner_via_volterra A hA hpos hinv hα hα2 hT f ψ hfψ
    (isInClassP0_iff.mp hp).1 hg_ae hg_lim) (isInClassP0_iff.mp hp).2

/-- Joint non-vacuity witness on `LinearPMap.harmonicMulOp` for the contrapositive zero-limit
obstruction at $\alpha = 1/2$, $T = 1$, $f = \psi = e_0$, and $p(t) = t$: $u_{p, 1/2}(t) \to 0$,
$\partial_t^{1/2} \langle e_0, u_{p, 1/2} \rangle_{\mathbb{R}}$ agrees a.e. with a function
tending to $0$ as $t \to 0^+$, $p \ne 0$, and $p(0) = 0$. -/
theorem harmonicMulOp_tendsto_rlDeriv_id_witness :
    let A := LinearPMap.harmonicMulOp
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let p : ℝ → ℝ := id
    ∃ (hψ : e₀ ∈ A.domain) (g : ℝ → ℝ),
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
      ⟪e₀, e₀⟫_ℝ ≠ 0 ∧ ContinuousOn p (Icc 0 1) ∧ p ≠ 0 ∧ p 0 = 0 ∧
      Tendsto (fractionalEvolutionSol A LinearPMap.isSelfAdjoint_harmonicMulOp
        LinearPMap.isPositiveDefinite_harmonicMulOp LinearPMap.hasCompactInverse_harmonicMulOp
        (1 / 2) e₀ p) (𝓝[>] 0) (𝓝 0) ∧
      rlDeriv (1 / 2 : ℝ) 1 (fun t ↦
        ⟪(⟨e₀, hψ⟩ : A.domain).1, fractionalEvolutionSol A LinearPMap.isSelfAdjoint_harmonicMulOp
          LinearPMap.isPositiveDefinite_harmonicMulOp LinearPMap.hasCompactInverse_harmonicMulOp
          (1 / 2) e₀ p t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)] g ∧
      Tendsto g (𝓝[>] 0) (𝓝 0) := by
  intro A e₀ p
  have hA := LinearPMap.isSelfAdjoint_harmonicMulOp
  have hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
  have hinv := LinearPMap.hasCompactInverse_harmonicMulOp
  have hψ := harmonicMulOp_single_mem_domain 0
  let ψ : A.domain := ⟨e₀, hψ⟩
  have hp_cont : ContinuousOn p (Icc 0 1) := continuous_id.continuousOn
  let u := fractionalEvolutionSol A hA hpos hinv (1 / 2) e₀ p
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 0) :=
    tendsto_fractionalEvolutionSol_nhdsGT_zero_of_continuousOn A hA hpos hinv
      (by norm_num) (by norm_num) zero_lt_one e₀ hp_cont
  let g : ℝ → ℝ := fun t ↦ -⟪A ψ, u t⟫_ℝ + ⟪e₀, e₀⟫_ℝ * p t
  have hsol := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) zero_le_one e₀
    (memLp_two_of_continuousOn hp_cont)
  rw [isFractionalEvolutionSol_iff] at hsol
  obtain ⟨hu_sob, w, _, hw_dom, hrl_u⟩ := hsol
  have hg_ae : rlDeriv (1 / 2 : ℝ) 1 (fun t ↦ ⟪(ψ : lp (fun _ : ℕ ↦ ℝ) 2), u t⟫_ℝ)
      =ᵐ[volume.restrict (Ioo 0 1)] g := by
    filter_upwards [rlDeriv_inner_ae (𝕜 := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      (ψ : lp (fun _ : ℕ ↦ ℝ) 2) hu_sob, hrl_u, hw_dom] with t ht1 ht2 ⟨ht_dom, hAt⟩
    rw [ht1, ht2, inner_add_right, inner_neg_right, inner_smul_right,
      ← hAt, (hA.isFormalAdjoint ψ ⟨u t, ht_dom⟩).symm]
    dsimp only [g]; ring
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ⟪A ψ, u t⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, innerSL_apply_apply, inner_zero_right] using
        ((innerSL ℝ (A ψ)).continuous.tendsto 0).comp hu_lim
    have hid : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ ⟪e₀, e₀⟫_ℝ * p t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul ⟪e₀, e₀⟫_ℝ
    simpa only [g, neg_zero, zero_add] using h1.neg.add h2
  exact ⟨hψ, g, by norm_num, by norm_num, zero_lt_one, harmonicMulOp_single_zero_inner_ne_zero,
    hp_cont, fun h ↦ one_ne_zero (congrFun h 1), rfl, hu_lim, hg_ae, hg_lim⟩

end FixedOrderAndClassP0

end Papers.arxiv_2606_31113
