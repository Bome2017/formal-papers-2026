module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2606_01011.CrossFittingRates
public import Papers.arxiv_2606_01011.WitnessAndErrata
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality, Wald Test Level, and Confidence Interval Coverage

This module formalizes unconditional completeness of the GANM nuisance tangent space,
the oracle CLT \eqref{eq:oracle-clt}, Theorem 2 (`thm:asymp-dist`), and the Wald hypothesis test
and confidence interval guarantees from Sections 2.2 and 3.3–3.4 of Tang, Ma, and Li
(`arXiv:2606.01011`):

- Closedness and unconditional orthogonal projection for `nuisanceTangentSpace M`
  (`isClosed_nuisanceTangentSpace`, `efficientScoreLp_eq_starProjection_uncond`).
- Oracle influence expansion and CLT (`oracle_if`, `oracle_clt`, `oracle_null_clt`).
- Theorem 2 (`thm_asymp_dist`, `thm_asymp_dist_null`, `thm_asymp_dist_from_condIndep`).
- Wald test rejection rule, $p$-value equivalence (`waldPValue_lt_iff_waldReject`), asymptotic
  Type I error control (`waldTest_asymptotic_level`), consistency of `rhoHatCrossFit`,
  Studentized convergence (`studentized_rhoHatCrossFit_tendstoInDistribution`), and asymptotic
  confidence interval coverage (`waldConfInterval_asymptotic_coverage`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2606_01011

section TangentSpaceCompleteness

private lemma isClosed_orthogonal_sup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S₁ S₂ : Submodule ℝ E}
    (hs₁ : IsClosed (S₁ : Set E)) (hs₂ : IsClosed (S₂ : Set E))
    (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, ⟪u, v⟫_ℝ = 0) :
    IsClosed ((S₁ ⊔ S₂ : Submodule ℝ E) : Set E) := by
  have : S₁.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hs₁
  have heq : ((S₁ ⊔ S₂ : Submodule ℝ E) : Set E) =
      (fun x : E ↦ x - S₁.starProjection x) ⁻¹' (S₂ : Set E) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hu' : S₁.starProjection u = u := S₁.starProjection_mem_subspace_eq_self ⟨u, hu⟩
      have hv_orth : v ∈ S₁ᗮ := (Submodule.mem_orthogonal S₁ v).mpr fun w hw ↦ horth w hw v hv
      have hv' : S₁.starProjection v = 0 :=
        Submodule.eq_starProjection_of_mem_orthogonal' S₁.zero_mem
          (by simpa [sub_zero] using hv_orth) (zero_add v).symm
      rw [map_add, hu', hv', add_zero, add_sub_cancel_left]
      exact hv
    · intro hx
      exact ⟨S₁.starProjection x, Submodule.starProjection_apply_mem S₁ x,
        x - S₁.starProjection x, hx, add_sub_cancel _ _⟩
  rw [heq]
  exact hs₂.preimage (continuous_id.sub S₁.starProjection.continuous)

private lemma lp_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Lp ℝ 2 P) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂P := by
  have h1 : ⟪f, f⟫_ℝ = ‖f‖ ^ 2 := by simp
  rw [← h1, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, RCLike.conj_to_real, sq]

private lemma isClosed_dirSubmodule_via_map {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    (S : Submodule ℝ (Lp ℝ 2 P)) {d : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (mk : ∀ (B : 𝒵 → ℝ), Measurable B → MemLp (fun ω ↦ B (M.Z ω)) 2 P → Lp ℝ 2 P)
    (hae : ∀ {B : 𝒵 → ℝ} (hm : Measurable B) (hL2 : MemLp (fun ω ↦ B (M.Z ω)) 2 P),
      (mk B hm hL2 : Ω → ℝ) =ᵐ[P] fun ω ↦ d ω * B (M.Z ω))
    (hnorm : ∀ {B₁ B₂ : 𝒵 → ℝ}, Measurable B₁ → MemLp (fun ω ↦ B₁ (M.Z ω)) 2 P →
      Measurable B₂ → MemLp (fun ω ↦ B₂ (M.Z ω)) 2 P →
      ∫ ω, (d ω * (B₁ (M.Z ω) - B₂ (M.Z ω))) ^ 2 ∂P =
        c * ∫ ω, (B₁ (M.Z ω) - B₂ (M.Z ω)) ^ 2 ∂P)
    (hS : ∀ g : Lp ℝ 2 P, g ∈ S ↔
      ∃ (B : 𝒵 → ℝ) (hm : Measurable B) (hL2 : MemLp (fun ω ↦ B (M.Z ω)) 2 P),
        g = mk B hm hL2) :
    IsClosed (S : Set (Lp ℝ 2 P)) := by
  refine isSeqClosed_iff_isClosed.mp fun gseq g hg_mem hg_tend ↦ ?_
  choose B hmB hL2B hgeq using fun n ↦ (hS (gseq n)).mp (hg_mem n)
  let u : ℕ → Lp ℝ 2 P := fun n ↦ (hL2B n).toLp (fun ω ↦ B n (M.Z ω))
  have hdist_eq (n m : ℕ) : dist (gseq n) (gseq m) ^ 2 = c * dist (u n) (u m) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, hgeq n, hgeq m]
    have hL : (fun ω ↦ (mk (B n) (hmB n) (hL2B n) - mk (B m) (hmB m) (hL2B m)) ω ^ 2) =ᵐ[P]
        fun ω ↦ (d ω * (B n (M.Z ω) - B m (M.Z ω))) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (mk (B n) (hmB n) (hL2B n)) (mk (B m) (hmB m) (hL2B m)),
        hae (hmB n) (hL2B n), hae (hmB m) (hL2B m)] with ω hs hn hm
      rw [hs, Pi.sub_apply, hn, hm]; ring
    have hR : (fun ω ↦ (u n - u m) ω ^ 2) =ᵐ[P] fun ω ↦ (B n (M.Z ω) - B m (M.Z ω)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (u n) (u m), (hL2B n).coeFn_toLp,
        (hL2B m).coeFn_toLp] with ω hs hn hm
      rw [hs, Pi.sub_apply, hn, hm]
    rw [integral_congr_ae hL, integral_congr_ae hR, hnorm (hmB n) (hL2B n) (hmB m) (hL2B m)]
  have hg_cauchy : CauchySeq gseq := hg_tend.cauchySeq
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg_cauchy (Real.sqrt c * ε)
      (mul_pos (Real.sqrt_pos.mpr hc) hε)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have h1 := hN n hn m hm
    have hsq : c * dist (u n) (u m) ^ 2 < c * ε ^ 2 := by
      rw [← hdist_eq n m]
      calc dist (gseq n) (gseq m) ^ 2
          < (Real.sqrt c * ε) ^ 2 :=
            pow_lt_pow_left₀ h1 dist_nonneg two_ne_zero
        _ = c * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
    have hsq2 : dist (u n) (u m) ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ hc).mp hsq
    nlinarith [dist_nonneg (x := u n) (y := u m)]
  obtain ⟨uInf, hu_tend⟩ := CompleteSpace.complete hu_cauchy
  have hu_meas : TendstoInMeasure P (fun n ω ↦ (u n : Ω → ℝ) ω) atTop (uInf : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hu_tend
  obtain ⟨φ, _, hφ_ae⟩ := hu_meas.exists_seq_tendsto_ae
  have hu_ae : ∀ k : ℕ, (u (φ k) : Ω → ℝ) =ᵐ[P] fun ω ↦ B (φ k) (M.Z ω) :=
    fun k ↦ (hL2B (φ k)).coeFn_toLp
  have hB_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ B (φ k) (M.Z ω)) atTop (𝓝 (uInf ω)) := by
    filter_upwards [hφ_ae, ae_all_iff.mpr hu_ae] with ω h1 h2
    exact h1.congr fun k ↦ h2 k
  let BInf : 𝒵 → ℝ := fun z ↦ (Filter.limsup (fun k ↦ (B (φ k) z : EReal)) atTop).toReal
  have hBInf_m : Measurable BInf :=
    measurable_ereal_toReal.comp (Measurable.limsup fun k ↦ (hmB (φ k)).coe_real_ereal)
  have hBInf_ae : (fun ω ↦ BInf (M.Z ω)) =ᵐ[P] (uInf : Ω → ℝ) := by
    filter_upwards [hB_ae] with ω hω
    have he : Tendsto (fun k ↦ (B (φ k) (M.Z ω) : EReal)) atTop (𝓝 (uInf ω : EReal)) :=
      (continuous_coe_real_ereal.tendsto (uInf ω)).comp hω
    dsimp only [BInf]
    rw [he.limsup_eq, EReal.toReal_coe]
  have hBInf_L2 : MemLp (fun ω ↦ BInf (M.Z ω)) 2 P :=
    (Lp.memLp uInf).ae_eq hBInf_ae.symm
  have huInf_eq : hBInf_L2.toLp (fun ω ↦ BInf (M.Z ω)) = uInf :=
    Lp.ext (hBInf_L2.coeFn_toLp.trans hBInf_ae)
  have hg_tend2 : Tendsto gseq atTop (𝓝 (mk BInf hBInf_m hBInf_L2)) := by
    change Tendsto u atTop (𝓝 uInf) at hu_tend
    rw [Metric.tendsto_atTop] at hu_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_tend (ε / Real.sqrt c) (div_pos hε (Real.sqrt_pos.mpr hc))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn := hN n hn
    have hL : (fun ω ↦ (mk (B n) (hmB n) (hL2B n) - mk BInf hBInf_m hBInf_L2) ω ^ 2) =ᵐ[P]
        fun ω ↦ (d ω * (B n (M.Z ω) - BInf (M.Z ω))) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (mk (B n) (hmB n) (hL2B n)) (mk BInf hBInf_m hBInf_L2),
        hae (hmB n) (hL2B n), hae hBInf_m hBInf_L2] with ω hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; ring
    have hR : (fun ω ↦ (u n - uInf) ω ^ 2) =ᵐ[P]
        fun ω ↦ (B n (M.Z ω) - BInf (M.Z ω)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (u n) uInf, (hL2B n).coeFn_toLp,
        huInf_eq ▸ hBInf_L2.coeFn_toLp] with ω hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    have hdeq : dist (gseq n) (mk BInf hBInf_m hBInf_L2) ^ 2 = c * dist (u n) uInf ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, hgeq n,
        integral_congr_ae hL, integral_congr_ae hR, hnorm (hmB n) (hL2B n) hBInf_m hBInf_L2]
    have hsq : dist (gseq n) (mk BInf hBInf_m hBInf_L2) ^ 2 < ε ^ 2 := by
      rw [hdeq]
      calc c * dist (u n) uInf ^ 2
          < c * (ε / Real.sqrt c) ^ 2 :=
            (mul_lt_mul_iff_right₀ hc).mpr (pow_lt_pow_left₀ hdn dist_nonneg two_ne_zero)
        _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne']
    nlinarith [dist_nonneg (x := gseq n) (y := mk BInf hBInf_m hBInf_L2)]
  have hg_eq : g = mk BInf hBInf_m hBInf_L2 := tendsto_nhds_unique hg_tend hg_tend2
  exact (hS g).mpr ⟨BInf, hBInf_m, hBInf_L2, hg_eq⟩

private lemma isClosed_nuisanceTangentMx {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    IsClosed (nuisanceTangentMx M : Set (Lp ℝ 2 P)) := by
  let a₁ := (1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹
  let a₂ := -((1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹ * M.ρ)
  let c := (1 - M.ρ ^ 2)⁻¹ * M.σx⁻¹ ^ 2
  have hc : 0 < c := by
    have := M.one_sub_ρ_sq_pos; have := M.σx_pos; dsimp only [c]; positivity
  refine isClosed_dirSubmodule_via_map M (nuisanceTangentMx M) hc (scoreMxLp M)
    (scoreMxLp_ae_eq_stdErr M) (fun {B₁ B₂} hm₁ _ hm₂ _ ↦ ?_)
    (fun _ ↦ mem_nuisanceTangentMx_iff M)
  let gd : ℝ × ℝ → ℝ := fun p ↦ (a₁ * p.1 + a₂ * p.2) ^ 2
  have hgd_eq : ∫ p : ℝ × ℝ, gd p ∂bivariateStdGaussian M.ρ = c := by
    have heq : gd = fun p : ℝ × ℝ ↦ a₁ ^ 2 * p.1 ^ 2 + (2 * a₁ * a₂) * (p.1 * p.2) +
        a₂ ^ 2 * p.2 ^ 2 := funext fun p ↦ by dsimp only [gd]; ring
    have hx : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (bivariateStdGaussian M.ρ) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp (by
        rw [map_fst_bivariateStdGaussian]; exact memLp_id_gaussianReal 2)
    have hy : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (bivariateStdGaussian M.ρ) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp (by
        rw [map_snd_bivariateStdGaussian M.ρ_mem_Icc]; exact memLp_id_gaussianReal 2)
    rw [heq, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_fst_sq_bivariateStdGaussian,
      integral_fst_mul_snd_bivariateStdGaussian, integral_snd_sq_bivariateStdGaussian M.ρ_mem_Icc]
    · dsimp only [a₁, a₂, c]; field_simp [M.one_sub_ρ_sq_ne_zero, M.σx_ne_zero]; ring
    · exact hx.integrable_sq.const_mul _
    · exact (hx.integrable_mul hy).const_mul _
    · exact (hx.integrable_sq.const_mul _).add ((hx.integrable_mul hy).const_mul _)
    · exact hy.integrable_sq.const_mul _
  have h1 : (fun ω ↦ ((a₁ * M.stdEpsX ω + a₂ * M.stdEpsY ω) *
        (B₁ (M.Z ω) - B₂ (M.Z ω))) ^ 2) =
      fun ω ↦ gd (M.stdEpsX ω, M.stdEpsY ω) * (B₁ - B₂) (M.Z ω) ^ 2 := by
    ext ω; dsimp only [gd, Pi.sub_apply]; ring
  rw [h1, M.integral_comp_stdErr_mul_comp_Z (by dsimp only [gd]; fun_prop)
    ((hm₁.sub hm₂).pow_const 2), hgd_eq]
  rfl

private lemma isClosed_nuisanceTangentMyOrth {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    IsClosed (nuisanceTangentMyOrth M : Set (Lp ℝ 2 P)) := by
  let c := M.σy⁻¹ ^ 2
  have hc : 0 < c := by have := M.σy_pos; positivity
  refine isClosed_dirSubmodule_via_map M (nuisanceTangentMyOrth M) hc (scoreMyOrthLp M)
    (scoreMyOrthLp_ae_eq_stdErr M) (fun {B₁ B₂} hm₁ _ hm₂ _ ↦ ?_)
    (fun _ ↦ mem_nuisanceTangentMyOrth_iff M)
  let gd : ℝ × ℝ → ℝ := fun p ↦ (M.σy⁻¹ * p.2) ^ 2
  have hgd_eq : ∫ p : ℝ × ℝ, gd p ∂bivariateStdGaussian M.ρ = c := by
    have heq : gd = fun p : ℝ × ℝ ↦ M.σy⁻¹ ^ 2 * p.2 ^ 2 := funext fun p ↦ by dsimp [gd]; ring
    rw [heq, integral_const_mul, integral_snd_sq_bivariateStdGaussian M.ρ_mem_Icc, mul_one]
  have h1 : (fun ω ↦ (M.σy⁻¹ * M.stdEpsY ω * (B₁ (M.Z ω) - B₂ (M.Z ω))) ^ 2) =
      fun ω ↦ gd (M.stdEpsX ω, M.stdEpsY ω) * (B₁ - B₂) (M.Z ω) ^ 2 := by
    ext ω; dsimp only [gd, Pi.sub_apply]; ring
  rw [h1, M.integral_comp_stdErr_mul_comp_Z (by dsimp only [gd]; fun_prop)
    ((hm₁.sub hm₂).pow_const 2), hgd_eq]
  rfl

private lemma isClosed_nuisanceTangentFZ {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    IsClosed (nuisanceTangentFZ M : Set (Lp ℝ 2 P)) := by
  let S₀ : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {g | ∃ (a : 𝒵 → ℝ) (ham : Measurable a)
        (haL2 : MemLp (fun ω ↦ a (M.Z ω)) 2 P), g = scoreFZLp M a ham haL2}
      zero_mem' := ⟨0, measurable_zero, MemLp.zero, Lp.ext <| by
        filter_upwards [Lp.coeFn_zero ℝ 2 P, scoreFZLp_ae_eq M measurable_zero MemLp.zero] with
          ω h0 h1
        rw [h0, h1]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨a₁, hm₁, hL₁, rfl⟩ ⟨a₂, hm₂, hL₂, rfl⟩
        refine ⟨a₁ + a₂, hm₁.add hm₂, hL₁.add hL₂, Lp.ext ?_⟩
        filter_upwards [Lp.coeFn_add (scoreFZLp M a₁ hm₁ hL₁) (scoreFZLp M a₂ hm₂ hL₂),
          scoreFZLp_ae_eq M hm₁ hL₁, scoreFZLp_ae_eq M hm₂ hL₂,
          scoreFZLp_ae_eq M (hm₁.add hm₂) (hL₁.add hL₂)] with ω hadd h1 h2 h3
        rw [hadd, Pi.add_apply, h1, h2, h3]; rfl
      smul_mem' := by
        rintro r _ ⟨a, hm, hL, rfl⟩
        let k : 𝒵 → ℝ := fun z ↦ r * a z
        have hk_m : Measurable k := measurable_const.mul hm
        have hk_L2 : MemLp (fun ω ↦ k (M.Z ω)) 2 P := hL.const_mul r
        refine ⟨k, hk_m, hk_L2, Lp.ext ?_⟩
        filter_upwards [Lp.coeFn_smul r (scoreFZLp M a hm hL), scoreFZLp_ae_eq M hm hL,
          scoreFZLp_ae_eq M hk_m hk_L2] with ω hs h1 h2
        rw [show (r • scoreFZLp M a hm hL : Lp ℝ 2 P) ω = r * (scoreFZLp M a hm hL : Ω → ℝ) ω
            from hs, h1, h2] }
  have hS₀_closed : IsClosed (S₀ : Set (Lp ℝ 2 P)) :=
    isClosed_dirSubmodule_via_map M S₀ one_pos (scoreFZLp M)
      (fun hm hL ↦ (scoreFZLp_ae_eq M hm hL).trans (ae_of_all _ fun _ ↦ (one_mul _).symm))
      (fun _ _ _ _ ↦ by simp only [one_mul]) (fun _ ↦ Iff.rfl)
  have hEq : (nuisanceTangentFZ M : Set (Lp ℝ 2 P)) =
      (S₀ : Set (Lp ℝ 2 P)) ∩ (zeroMeanL2 P : Set (Lp ℝ 2 P)) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, mem_nuisanceTangentFZ_iff, mem_zeroMeanL2_iff]
    constructor
    · rintro ⟨a, ham, haL2, ha0, rfl⟩
      exact ⟨⟨a, ham, haL2, rfl⟩,
        (integral_congr_ae (scoreFZLp_ae_eq M ham haL2)).trans ha0⟩
    · rintro ⟨⟨a, ham, haL2, rfl⟩, hg0⟩
      exact ⟨a, ham, haL2, (integral_congr_ae (scoreFZLp_ae_eq M ham haL2)).symm.trans hg0, rfl⟩
  rw [hEq]
  exact hS₀_closed.inter (isClosed_zeroMeanL2 P)

/-- The nuisance tangent space `nuisanceTangentSpace M` is closed in $L^2(P)$. -/
theorem isClosed_nuisanceTangentSpace {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    IsClosed (nuisanceTangentSpace M : Set (Lp ℝ 2 P)) := by
  have hp := pairwise_orthogonal_nuisanceTangent M
  have hc1 : IsClosed (nuisanceTangentSigmaX M : Set (Lp ℝ 2 P)) := by
    rw [nuisanceTangentSigmaX_eq_span]; exact Submodule.isClosed_of_finiteDimensional _
  have hc2 : IsClosed (nuisanceTangentSigmaYOrth M : Set (Lp ℝ 2 P)) := by
    rw [nuisanceTangentSigmaYOrth_eq_span]; exact Submodule.isClosed_of_finiteDimensional _
  have hc3 := isClosed_nuisanceTangentMx M
  have hc4 := isClosed_nuisanceTangentMyOrth M
  have hc5 := isClosed_nuisanceTangentFZ M
  have hc12 : IsClosed ((nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M :
      Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) :=
    isClosed_orthogonal_sup hc1 hc2 hp.1
  have ho123 : ∀ u ∈ nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M,
      ∀ v ∈ nuisanceTangentMx M, ⟪u, v⟫_ℝ = 0 := by
    intro x hx v hv
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨u, hu, w, hw, rfl⟩
    rw [inner_add_left, hp.2.1 u hu v hv, hp.2.2.2.2.1 w hw v hv, add_zero]
  have hc123 : IsClosed ((nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M ⊔
      nuisanceTangentMx M : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) :=
    isClosed_orthogonal_sup hc12 hc3 ho123
  have ho1234 : ∀ u ∈ nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M ⊔
      nuisanceTangentMx M, ∀ v ∈ nuisanceTangentMyOrth M, ⟪u, v⟫_ℝ = 0 := by
    intro x hx v hv
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨x12, hx12, u3, hu3, rfl⟩
    rw [Submodule.mem_sup] at hx12
    rcases hx12 with ⟨u1, hu1, u2, hu2, rfl⟩
    rw [inner_add_left, inner_add_left, hp.2.2.1 u1 hu1 v hv, hp.2.2.2.2.2.1 u2 hu2 v hv,
      hp.2.2.2.2.2.2.2.1 u3 hu3 v hv, add_zero, add_zero]
  have hc1234 : IsClosed ((nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M ⊔
      nuisanceTangentMx M ⊔ nuisanceTangentMyOrth M : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) :=
    isClosed_orthogonal_sup hc123 hc4 ho1234
  have ho12345 : ∀ u ∈ nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaYOrth M ⊔
      nuisanceTangentMx M ⊔ nuisanceTangentMyOrth M, ∀ v ∈ nuisanceTangentFZ M, ⟪u, v⟫_ℝ = 0 := by
    intro x hx v hv
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨x123, hx123, u4, hu4, rfl⟩
    rw [Submodule.mem_sup] at hx123
    rcases hx123 with ⟨x12, hx12, u3, hu3, rfl⟩
    rw [Submodule.mem_sup] at hx12
    rcases hx12 with ⟨u1, hu1, u2, hu2, rfl⟩
    rw [inner_add_left, inner_add_left, inner_add_left, hp.2.2.2.1 u1 hu1 v hv,
      hp.2.2.2.2.2.2.1 u2 hu2 v hv, hp.2.2.2.2.2.2.2.2.1 u3 hu3 v hv,
      hp.2.2.2.2.2.2.2.2.2 u4 hu4 v hv, add_zero, add_zero, add_zero]
  rw [nuisanceTangentSpace_eq_ortho_sup M]
  exact isClosed_orthogonal_sup hc1234 hc5 ho12345

/-- Orthogonal projection instance for `nuisanceTangentSpace M` in $L^2(P)$. -/
noncomputable instance instHasOrthogonalProjectionNuisanceTangentSpace {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) : (nuisanceTangentSpace M).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_nuisanceTangentSpace M)

/-- Completeness of `nuisanceTangentSpace M` as a subspace of $L^2(P)$. -/
noncomputable instance instCompleteSpaceNuisanceTangentSpace {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) : CompleteSpace (nuisanceTangentSpace M) :=
  Submodule.completeSpace_coe_of_hasOrthogonalProjection (nuisanceTangentSpace M)

/-- Unconditional form of Proposition 3 (`prop:eif`): `efficientScoreLp M` equals the
orthogonal projection `efficientScore (nuisanceTangentSpace M) (fun _ : Fin 1 ↦ scoreRhoLp M) 0`
without an explicit `HasOrthogonalProjection` assumption. -/
theorem efficientScoreLp_eq_starProjection_uncond {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    efficientScoreLp M =
      efficientScore (nuisanceTangentSpace M) (fun _ : Fin 1 ↦ scoreRhoLp M) 0 :=
  efficientScoreLp_eq_starProjection M

end TangentSpaceCompleteness

section AsymptoticDistributionAndOracle

variable {Ω 𝒵 Ω' Ω'' : Type*}

private lemma eif_measurable {M_Z : MeasurableSpace 𝒵} (M_ρ M_σx M_σy : ℝ)
    {mx my : 𝒵 → ℝ} (hmx : Measurable mx) (hmy : Measurable my)
    {Xi Yi : Ω → ℝ} {Zi : Ω → 𝒵} [MeasurableSpace Ω]
    (hXi : Measurable Xi) (hYi : Measurable Yi) (hZi : Measurable Zi) :
    Measurable (fun ω ↦ efficientInfluenceFormula M_ρ M_σx M_σy mx my (Xi ω) (Yi ω) (Zi ω)) := by
  simp only [efficientInfluenceFormula_apply]
  have hx : Measurable fun ω ↦ (Xi ω - mx (Zi ω)) / M_σx :=
    (hXi.sub (hmx.comp hZi)).div_const M_σx
  have hy : Measurable fun ω ↦ (Yi ω - my (Zi ω)) / M_σy :=
    (hYi.sub (hmy.comp hZi)).div_const M_σy
  exact measurable_const.mul
    (((measurable_const.mul (hx.pow_const 2)).sub
      ((measurable_const.mul hx).mul hy)).add (measurable_const.mul (hy.pow_const 2)))

private lemma eif_sum_tendstoInDistribution [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω))
      atTop Z' (fun _ ↦ P) P' := by
  let ψ : ℝ × ℝ × 𝒵 → ℝ := fun q ↦
    efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my q.1 q.2.1 q.2.2
  have hψ : Measurable ψ := eif_measurable M.ρ M.σx M.σy M.measurable_mx M.measurable_my
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  let W : ℕ → Ω → ℝ := fun i ω ↦ ψ (X i ω, Y i ω, Z i ω)
  have hW_id : ∀ i, IdentDistrib (W i)
      (fun ω ↦ ψ (M.X ω, M.Y ω, M.Z ω)) P P := fun i ↦ (hid i).comp hψ
  have hW0_Lp : MemLp (W 0) 2 P :=
    (hW_id 0).memLp_iff.mpr (memLp_efficientInfluenceFormula M)
  have hW0_mean : ∫ ω, W 0 ω ∂P = 0 :=
    (hW_id 0).integral_eq.trans (integral_efficientInfluenceFormula M)
  have hW0_sq_int : ∫ ω, (W 0 ω) ^ 2 ∂P = ∫ ω, (ψ (M.X ω, M.Y ω, M.Z ω)) ^ 2 ∂P :=
    ((hW_id 0).comp (measurable_id.pow_const 2)).integral_eq
  have hW0_var : Var[W 0; P] = (1 - M.ρ ^ 2) ^ 2 := by
    rw [variance_of_integral_eq_zero ((hW_id 0).aemeasurable_fst) hW0_mean, hW0_sq_int,
      integral_efficientInfluenceFormula_sq M]; rfl
  have hZ'_var : HasLaw Z' (gaussianReal 0 Var[W 0; P].toNNReal) P' := by
    rw [show Var[W 0; P].toNNReal = ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩ from
      NNReal.coe_injective (by rw [Real.coe_toNNReal _ (variance_nonneg _ _), hW0_var]; rfl)]
    exact hZ'
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ'_var hW0_Lp
    (hiid.comp (fun _ ↦ ψ) (fun _ ↦ hψ))
    (fun i ↦ ((hid i).trans (hid 0).symm).comp hψ)
  rw [hW0_mean] at hclt
  simpa only [mul_zero, sub_zero, W, ψ] using hclt

private lemma rhoHat1_measurable [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    {𝒯 : Type*} [MeasurableSpace 𝒯] {T : Ω → 𝒯} (hT : Measurable T)
    {gx gy : 𝒯 → 𝒵 → ℝ} (hgx : Measurable (Function.uncurry gx))
    (hgy : Measurable (Function.uncurry gy)) (m n2 : ℕ) :
    Measurable (rhoHat1 m n2 X Y Z (fun ω ↦ gx (T ω)) (fun ω ↦ gy (T ω))) := by
  have hx (i : ℕ) : Measurable (fun ω ↦ residX2 X Z (fun ω ↦ gx (T ω)) i ω) := by
    change Measurable fun ω ↦ X i ω - gx (T ω) (Z i ω)
    exact (hX i).sub (hgx.comp (hT.prodMk (hZ i)))
  have hy (i : ℕ) : Measurable (fun ω ↦ residY2 Y Z (fun ω ↦ gy (T ω)) i ω) := by
    change Measurable fun ω ↦ Y i ω - gy (T ω) (Z i ω)
    exact (hY i).sub (hgy.comp (hT.prodMk (hZ i)))
  change Measurable fun ω ↦
    sigmaHatXY1 m X Y Z (fun ω ↦ gx (T ω)) (fun ω ↦ gy (T ω)) ω /
      (Real.sqrt (sigmaHatX1Sq m X Z (fun ω ↦ gx (T ω)) ω) *
        Real.sqrt (sigmaHatY1Sq m Y Z (fun ω ↦ gy (T ω)) ω))
  simp only [sigmaHatXY1_apply, sigmaHatX1Sq_apply, sigmaHatY1Sq_apply]
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hx i).mul (hy i))).div
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hx i).pow_const 2)).sqrt.mul
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hy i).pow_const 2)).sqrt)

private lemma rhoHat2_measurable [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    {𝒯 : Type*} [MeasurableSpace 𝒯] {T : Ω → 𝒯} (hT : Measurable T)
    {gx gy : 𝒯 → 𝒵 → ℝ} (hgx : Measurable (Function.uncurry gx))
    (hgy : Measurable (Function.uncurry gy)) (n1 n2 : ℕ) :
    Measurable (rhoHat2 n1 n2 X Y Z (fun ω ↦ gx (T ω)) (fun ω ↦ gy (T ω))) := by
  have hx (i : ℕ) : Measurable (fun ω ↦ residX1 X Z (fun ω ↦ gx (T ω)) i ω) := by
    change Measurable fun ω ↦ X i ω - gx (T ω) (Z i ω)
    exact (hX i).sub (hgx.comp (hT.prodMk (hZ i)))
  have hy (i : ℕ) : Measurable (fun ω ↦ residY1 Y Z (fun ω ↦ gy (T ω)) i ω) := by
    change Measurable fun ω ↦ Y i ω - gy (T ω) (Z i ω)
    exact (hY i).sub (hgy.comp (hT.prodMk (hZ i)))
  change Measurable fun ω ↦
    sigmaHatXY2 n1 n2 X Y Z (fun ω ↦ gx (T ω)) (fun ω ↦ gy (T ω)) ω /
      (Real.sqrt (sigmaHatX2Sq n1 n2 X Z (fun ω ↦ gx (T ω)) ω) *
        Real.sqrt (sigmaHatY2Sq n1 n2 Y Z (fun ω ↦ gy (T ω)) ω))
  simp only [sigmaHatXY2_apply, sigmaHatX2Sq_apply, sigmaHatY2Sq_apply]
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hx i).mul (hy i))).div
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hx i).pow_const 2)).sqrt.mul
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hy i).pow_const 2)).sqrt)

private lemma rhoHatCrossFit_measurable [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂]
    {T1 : Ω → 𝒯₁} (hT1 : Measurable T1) {gx1 gy1 : 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : Measurable (Function.uncurry gx1)) (hgy1 : Measurable (Function.uncurry gy1))
    {T2 : Ω → 𝒯₂} (hT2 : Measurable T2) {gx2 gy2 : 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : Measurable (Function.uncurry gx2)) (hgy2 : Measurable (Function.uncurry gy2))
    (n1 n2 : ℕ) :
    Measurable (rhoHatCrossFit n1 n2 X Y Z
      (fun ω ↦ gx1 (T1 ω)) (fun ω ↦ gy1 (T1 ω)) (fun ω ↦ gx2 (T2 ω)) (fun ω ↦ gy2 (T2 ω))) := by
  change Measurable fun ω ↦
    (rhoHat1 n1 n2 X Y Z (fun ω ↦ gx2 (T2 ω)) (fun ω ↦ gy2 (T2 ω)) ω +
      rhoHat2 n1 n2 X Y Z (fun ω ↦ gx1 (T1 ω)) (fun ω ↦ gy1 (T1 ω)) ω) / 2
  exact ((rhoHat1_measurable hX hY hZ hT2 hgx2 hgy2 n1 n2).add
    (rhoHat2_measurable hX hY hZ hT1 hgx1 hgy1 n1 n2)).div_const 2

private lemma rhoHatOracle_measurable [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    {mx my : 𝒵 → ℝ} (hmx : Measurable mx) (hmy : Measurable my) (n : ℕ) :
    Measurable (rhoHatOracle n X Y Z mx my) := by
  have h1 := rhoHat1_measurable hX hY hZ (measurable_const (a := ()))
    (gx := fun (_ : Unit) ↦ mx) (gy := fun (_ : Unit) ↦ my)
    (hmx.comp measurable_snd) (hmy.comp measurable_snd) n n
  have heq : rhoHatOracle n X Y Z mx my =
      rhoHat1 n n X Y Z (fun _ ↦ mx) (fun _ ↦ my) :=
    funext fun ω ↦ (rhoHat1_oracle_eq n n X Y Z mx my ω).symm
  rwa [heq]

/-- Asymptotic linear expansion of the oracle residual correlation estimator
`rhoHatOracle` (`sec:estimator`). -/
theorem oracle_if [MeasurableSpace Ω] [MeasurableSpace 𝒵] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |Real.sqrt (m : ℝ) *
      (rhoHatOracle m X Y Z M.mx M.my ω - M.ρ) -
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m,
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|})
      atTop (𝓝 0) := by
  have hrate (f : 𝒵 → ℝ) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun m : ℕ ↦ P.real {ω : Ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (f z - f z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    have hemp (m : ℕ) : {ω : Ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (f z - f z) ^ 2 ∂(P.map M.Z))} = ∅ := by
      ext ω; simp [hδ]
    simp_rw [hemp, measureReal_empty]; exact tendsto_const_nhds
  have h := thm_rho1_if_fold (𝒯₂ := Unit) M hX hY hZ hid hiid
    (T2 := fun _ _ ↦ ()) (fun _ ↦ measurable_const)
    (gx2 := fun _ _ ↦ M.mx) (gy2 := fun _ _ ↦ M.my)
    (fun _ ↦ M.measurable_mx.comp measurable_snd)
    (fun _ ↦ M.measurable_my.comp measurable_snd)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ ↦ indepFun_const_left () _)
    (hrate M.mx) (hrate M.my)
  intro ε hε
  exact (h ε hε).congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ by
    simp only [rhoHat1_oracle_eq])

/-- Oracle CLT \eqref{eq:oracle-clt}:
$m^{1/2}(\hat\rho_{\mathrm{orc}} - \rho) \xrightarrow{d} N(0, (1 - \rho^2)^2)$. -/
theorem oracle_clt [MeasurableSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩) P') :
    TendstoInDistribution (fun (m : ℕ) ω ↦
        Real.sqrt (m : ℝ) * (rhoHatOracle m X Y Z M.mx M.my ω - M.ρ))
      atTop Z' (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (eif_sum_tendstoInDistribution M hid hiid hZ')
    (fun m ↦ ((rhoHatOracle_measurable hX hY hZ M.measurable_mx M.measurable_my m).sub_const
      M.ρ).const_mul _ |>.aemeasurable)
    (fun ε hε ↦ (oracle_if M hX hY hZ hid hiid ε hε).congr fun m ↦ congrArg P.real (Set.ext
      fun ω ↦ by simp [Real.dist_eq]))

/-- Oracle null asymptotic normality (`sec:estimator`): when $\rho = 0$,
$m^{1/2}\hat\rho_{\mathrm{orc}} \xrightarrow{d} N(0, 1)$. -/
theorem oracle_null_clt [MeasurableSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M : GANMModel Ω 𝒵 P) (hρ : M.ρ = 0) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (m : ℕ) ω ↦
        Real.sqrt (m : ℝ) * rhoHatOracle m X Y Z M.mx M.my ω)
      atTop Z' (fun _ ↦ P) P' := by
  have hZ'' : HasLaw Z' (gaussianReal 0 ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩) P' := by
    rw [show (⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 from Subtype.ext (by simp [hρ])]
    exact hZ'
  simpa [hρ] using oracle_clt M hX hY hZ hid hiid hZ''

/-- Theorem 2 (`thm:asymp-dist`, \eqref{eq:asymp-dist}): under i.i.d. GANM observations and
$o_p(m^{-1/4})$ $L^2(P_{\mathbf{Z}})$ convergence of both cross-fitted nuisance estimators,
$(2m)^{1/2}(\hat\rho - \rho) \xrightarrow{d} N(0, (1 - \rho^2)^2)$. -/
theorem thm_asymp_dist {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩) P') :
    TendstoInDistribution (fun m ω ↦ Real.sqrt ((2 * m : ℕ) : ℝ) *
        (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ))
      atTop Z' (fun _ ↦ P) P' := by
  have hclt0 := eif_sum_tendstoInDistribution M hid hiid hZ'
  have hsubseq : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hclt_sub : TendstoInDistribution (fun (m : ℕ) ω ↦
        (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
          efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω))
      atTop Z' (fun _ ↦ P) P' :=
    ⟨fun m ↦ hclt0.forall_aemeasurable (2 * m), hclt0.aemeasurable_limit,
      hclt0.tendsto.comp hsubseq⟩
  have hif := thm_rho2_if M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int hind1
    hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_sub
    (fun m ↦ ((rhoHatCrossFit_measurable hX hY hZ (hT1 m) (hgx1 m) (hgy1 m)
      (hT2 m) (hgx2 m) (hgy2 m) m m).sub_const M.ρ).const_mul _ |>.aemeasurable)
    (fun ε hε ↦ (hif ε hε).congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ by
      simp [Real.dist_eq]))

/-- Null specialization of Theorem 2 (`sec:efficiency`): under $H_0: \rho = 0$,
$(2m)^{1/2}\hat\rho \xrightarrow{d} N(0, 1)$. -/
theorem thm_asymp_dist_null {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M : GANMModel Ω 𝒵 P) (hρ : M.ρ = 0) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 1) P') :
    TendstoInDistribution (fun m ω ↦ Real.sqrt ((2 * m : ℕ) : ℝ) *
        rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω)
      atTop Z' (fun _ ↦ P) P' := by
  have hZ'' : HasLaw Z' (gaussianReal 0 ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩) P' := by
    rw [show (⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 from Subtype.ext (by simp [hρ])]
    exact hZ'
  simpa [hρ] using thm_asymp_dist M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int hind1
    hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2 hZ''

/-- Conditional independence form of the null CLT (`thm:asymp-dist` and \eqref{eq:h0-ci}):
under $X \perp\!\!\!\perp Y \mid \mathbf{Z}$, $(2m)^{1/2}\hat\rho \xrightarrow{d} N(0, 1)$. -/
theorem thm_asymp_dist_from_condIndep {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (M : GANMModel Ω 𝒵 P)
    (hci : CondIndepFun (MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›)
      M.measurable_Z.comap_le M.X M.Y P)
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {Z' : Ω' → ℝ} (hZ' : HasLaw Z' (gaussianReal 0 1) P') :
    TendstoInDistribution (fun m ω ↦ Real.sqrt ((2 * m : ℕ) : ℝ) *
        rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω)
      atTop Z' (fun _ ↦ P) P' :=
  thm_asymp_dist_null M (M.condIndep_iff_corr_eq_zero.mp hci) hX hY hZ hid hiid hT1 hgx1 hgy1
    hgx1_int hgy1_int hind1 hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2
    hrate_x2 hrate_y2 hZ'

end AsymptoticDistributionAndOracle

section WaldTestAndConfidenceInterval

variable {Ω 𝒵 Ω' Ω'' : Type*}

/-- Two-sided standard normal critical value $z_{1 - \alpha / 2}$ (`sec:efficiency`). -/
@[expose] noncomputable def waldCriticalValue (α : ℝ) : ℝ :=
  stdNormalQuantile (1 - α / 2)

@[simp] theorem waldCriticalValue_apply (α : ℝ) :
    waldCriticalValue α = stdNormalQuantile (1 - α / 2) := rfl

/-- Level-$\alpha$ Wald test rejection rule $n^{1/2}|\hat\rho| > z_{1 - \alpha/2}$
(`sec:efficiency`). -/
@[expose] def waldReject (n : ℕ) (α : ℝ) (rhoHat : Ω → ℝ) (ω : Ω) : Prop :=
  waldCriticalValue α < Real.sqrt (n : ℝ) * |rhoHat ω|

@[simp] theorem waldReject_apply (n : ℕ) (α : ℝ) (rhoHat : Ω → ℝ) (ω : Ω) :
    waldReject n α rhoHat ω ↔ waldCriticalValue α < Real.sqrt (n : ℝ) * |rhoHat ω| := Iff.rfl

/-- Two-sided Wald test $p$-value $2\Phi(-n^{1/2}|\hat\rho|)$ (`sec:efficiency`). -/
@[expose] noncomputable def waldPValue (n : ℕ) (rhoHat : Ω → ℝ) (ω : Ω) : ℝ :=
  2 * cdf (gaussianReal 0 1) (-(Real.sqrt (n : ℝ) * |rhoHat ω|))

@[simp] theorem waldPValue_apply (n : ℕ) (rhoHat : Ω → ℝ) (ω : Ω) :
    waldPValue n rhoHat ω = 2 * cdf (gaussianReal 0 1) (-(Real.sqrt (n : ℝ) * |rhoHat ω|)) := rfl

/-- Asymptotic $100(1-\alpha)\%$ Wald confidence interval
$\hat\rho \pm n^{-1/2} z_{1 - \alpha/2}(1 - \hat\rho^2)$ (`sec:efficiency`). -/
@[expose] noncomputable def waldConfInterval (n : ℕ) (α : ℝ) (rhoHat : Ω → ℝ) (ω : Ω) : Set ℝ :=
  Set.Icc
    (rhoHat ω - (Real.sqrt (n : ℝ))⁻¹ * waldCriticalValue α * (1 - rhoHat ω ^ 2))
    (rhoHat ω + (Real.sqrt (n : ℝ))⁻¹ * waldCriticalValue α * (1 - rhoHat ω ^ 2))

@[simp] theorem waldConfInterval_apply (n : ℕ) (α : ℝ) (rhoHat : Ω → ℝ) (ω : Ω) :
    waldConfInterval n α rhoHat ω = Set.Icc
      (rhoHat ω - (Real.sqrt (n : ℝ))⁻¹ * waldCriticalValue α * (1 - rhoHat ω ^ 2))
      (rhoHat ω + (Real.sqrt (n : ℝ))⁻¹ * waldCriticalValue α * (1 - rhoHat ω ^ 2)) := rfl

/-- Equivalence between the $p$-value decision rule $2\Phi(-n^{1/2}|\hat\rho|) < \alpha$ and
the critical-value rejection rule $n^{1/2}|\hat\rho| > z_{1 - \alpha/2}$ for $\alpha \in (0, 1)$. -/
theorem waldPValue_lt_iff_waldReject {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (rhoHat : Ω → ℝ) (ω : Ω) :
    waldPValue n rhoHat ω < α ↔ waldReject n α rhoHat ω := by
  have h1a0 : 0 < 1 - α / 2 := by linarith [hα.1, hα.2]
  have h1a1 : 1 - α / 2 < 1 := by linarith [hα.1, hα.2]
  have hq : cdf (gaussianReal 0 1) (waldCriticalValue α) = 1 - α / 2 := by
    rw [waldCriticalValue_apply]
    exact cdf_gaussianReal_stdNormalQuantile h1a0 h1a1
  have hsm := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  simp only [waldPValue_apply, waldReject_apply]
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  constructor
  · intro h
    have hlt : cdf (gaussianReal 0 1) (waldCriticalValue α) <
        cdf (gaussianReal 0 1) (Real.sqrt (n : ℝ) * |rhoHat ω|) := by linarith
    exact hsm.lt_iff_lt.mp hlt
  · intro h
    have hlt : cdf (gaussianReal 0 1) (waldCriticalValue α) <
        cdf (gaussianReal 0 1) (Real.sqrt (n : ℝ) * |rhoHat ω|) := hsm h
    linarith

private lemma waldCriticalValue_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < waldCriticalValue α := by
  rw [waldCriticalValue_apply, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith [hα.2])

private lemma tendsto_measureReal_abs_le_of_tendstoInDistribution_stdNormal
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (hS_meas : ∀ m, Measurable (S m)) (hW : HasLaw W (gaussianReal 0 1) P')
    (hdist : TendstoInDistribution S atTop W (fun _ ↦ P) P') {z : ℝ} (hz : 0 < z) :
    Tendsto (fun m : ℕ ↦ P.real {ω | |S m ω| ≤ z}) atTop
      (𝓝 (2 * cdf (gaussianReal 0 1) z - 1)) := by
  have hunif := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
    (fun m ↦ (hS_meas m).aemeasurable) hW).mp hdist
  have hcdf (x : ℝ) : Tendsto (fun m : ℕ ↦ P.real {ω | S m ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hunif)
    rw [Real.norm_eq_abs]
    refine le_csSup ?_ ⟨x, rfl⟩
    refine ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
    · linarith [measureReal_nonneg (μ := P) (s := {ω | S m ω ≤ y}),
        cdf_nonneg (gaussianReal 0 1) y, measureReal_le_one (μ := P) (s := {ω | S m ω ≤ y})]
    · linarith [cdf_le_one (gaussianReal 0 1) y,
        measureReal_nonneg (μ := P) (s := {ω | S m ω ≤ y})]
  have hcont : ContinuousAt (cdf (gaussianReal 0 1)) (-z) :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-z)).continuousAt
  have hlt : Tendsto (fun m : ℕ ↦ P.real {ω | S m ω < -z}) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-z))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    have hlo_dist := hδ_le (x := -z - δ / 2) (by
      rw [Real.dist_eq, show -z - δ / 2 - -z = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      linarith)
    have h1 := (Metric.tendsto_atTop.mp (hcdf (-z - δ / 2))) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_atTop.mp (hcdf (-z))) (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have hm1 := hN₁ m (le_trans (le_max_left _ _) hm)
    have hm2 := hN₂ m (le_trans (le_max_right _ _) hm)
    have hsub1 : {ω | S m ω ≤ -z - δ / 2} ⊆ {ω | S m ω < -z} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hsub2 : {ω | S m ω < -z} ⊆ {ω | S m ω ≤ -z} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
    have hp1 : P.real {ω | S m ω ≤ -z - δ / 2} ≤ P.real {ω | S m ω < -z} :=
      measureReal_mono hsub1
    have hp2 : P.real {ω | S m ω < -z} ≤ P.real {ω | S m ω ≤ -z} :=
      measureReal_mono hsub2
    rw [Real.dist_eq] at hlo_dist hm1 hm2 ⊢
    rw [abs_lt] at hlo_dist hm1 hm2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hdiff_eq (m : ℕ) :
      P.real {ω | |S m ω| ≤ z} = P.real {ω | S m ω ≤ z} - P.real {ω | S m ω < -z} := by
    have hset : {ω | |S m ω| ≤ z} = {ω | S m ω ≤ z} \ {ω | S m ω < -z} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, abs_le, not_lt]; tauto
    have hsub : {ω | S m ω < -z} ⊆ {ω | S m ω ≤ z} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    rw [hset, measureReal_sdiff hsub (measurableSet_lt (hS_meas m) measurable_const)
      (measure_ne_top P _)]
  simp_rw [hdiff_eq]
  have hlim_eq : cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z) =
      2 * cdf (gaussianReal 0 1) z - 1 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring
  rw [← hlim_eq]
  exact (hcdf z).sub hlt

/-- Asymptotic Type I error control of the cross-fitted Wald test (`sec:efficiency`): under
$H_0 : \rho = 0$ and $\alpha \in (0, 1)$,
$\Pr(n^{1/2}|\hat\rho| > z_{1 - \alpha / 2}) \to \alpha$. -/
theorem waldTest_asymptotic_level {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) (hρ : M.ρ = 0) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ P.real {ω | waldReject (2 * m) α
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω))) ω}) atTop (𝓝 α) := by
  let S : ℕ → Ω → ℝ := fun m ω ↦ Real.sqrt ((2 * m : ℕ) : ℝ) *
    rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
      (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω
  have hS_meas (m : ℕ) : Measurable (S m) := measurable_const.mul
    (rhoHatCrossFit_measurable hX hY hZ (hT1 m) (hgx1 m) (hgy1 m) (hT2 m) (hgx2 m) (hgy2 m) m m)
  have hdist : TendstoInDistribution S atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    thm_asymp_dist_null M hρ hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int hind1
      hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2
      (HasLaw.id (μ := gaussianReal 0 1))
  have hle := tendsto_measureReal_abs_le_of_tendstoInDistribution_stdNormal hS_meas
    (HasLaw.id (μ := gaussianReal 0 1)) hdist (waldCriticalValue_pos hα)
  have hcdf_z : cdf (gaussianReal 0 1) (waldCriticalValue α) = 1 - α / 2 := by
    rw [waldCriticalValue_apply]
    exact cdf_gaussianReal_stdNormalQuantile (by linarith [hα.1, hα.2]) (by linarith [hα.1, hα.2])
  rw [hcdf_z, show 2 * (1 - α / 2) - 1 = 1 - α by ring] at hle
  have hcomp (m : ℕ) : P.real {ω | waldReject (2 * m) α
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω))) ω} =
      1 - P.real {ω | |S m ω| ≤ waldCriticalValue α} := by
    have hset : {ω | waldReject (2 * m) α
        (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω))) ω} =
        {ω | |S m ω| ≤ waldCriticalValue α}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, waldReject_apply, S, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmeas : MeasurableSet {ω | |S m ω| ≤ waldCriticalValue α} :=
      measurableSet_le (measurable_norm.comp (hS_meas m)) measurable_const
    rw [hset, measureReal_compl hmeas, probReal_univ]
  simp_rw [hcomp]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hle

/-- Consistency in probability $\hat\rho \xrightarrow{P} \rho$ for the cross-fitted residual
correlation estimator under the hypotheses of Theorem 1 (`thm:rho2-if`). -/
theorem rhoHatCrossFit_tendsto_prob {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ|}) atTop (𝓝 0) := by
  let W : ℕ → Ω → ℝ := fun i ω ↦
    efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)
  have hW_m (i : ℕ) : Measurable (W i) := eif_measurable M.ρ M.σx M.σy M.measurable_mx
    M.measurable_my (hX i) (hY i) (hZ i)
  let φ : ℝ × ℝ × 𝒵 → ℝ := fun q ↦
    efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my q.1 q.2.1 q.2.2
  have hφ : Measurable φ := eif_measurable M.ρ M.σx M.σy M.measurable_mx M.measurable_my
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hW_id (i : ℕ) : IdentDistrib (W i) (W 0) P P :=
    ((hid i).trans (hid 0).symm).comp hφ
  have hW0_int : Integrable (W 0) P :=
    ((hid 0).comp hφ).integrable_iff.mpr ((memLp_efficientInfluenceFormula M).integrable one_le_two)
  have hW0_mean : ∫ ω, W 0 ω ∂P = 0 :=
    ((hid 0).comp hφ).integral_eq.trans (integral_efficientInfluenceFormula M)
  have hslln_ae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), W i ω) atTop (𝓝 0) := by
    have hlaw := ProbabilityTheory.strong_law_ae_real W hW0_int
      (fun i j hij ↦ (hiid.indepFun hij).comp hφ hφ) hW_id
    rw [hW0_mean] at hlaw
    have hsubseq : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      (tendsto_atTop_atTop (α := ℕ) (β := ℕ)).mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    refine hlaw.mono fun ω hω ↦ (hω.comp hsubseq).congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [div_eq_inv_mul]
  have hslln_prob : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), W i ω|}) atTop (𝓝 0) := by
    have hm := tendstoInMeasure_of_tendsto_ae (fun m ↦
      ((Finset.measurable_sum _ fun i _ ↦ hW_m i).const_mul _).aestronglyMeasurable) hslln_ae
    simpa only [sub_zero, Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.mp hm
  have hif := thm_rho2_if M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int hind1
    hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2
  intro ε hε
  let r_m (m : ℕ) (ω : Ω) : ℝ :=
    rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
      (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ
  let A_m (m : ℕ) (ω : Ω) : ℝ := ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), W i ω
  have h1 : Tendsto (fun m : ℕ ↦ P.real {ω | ε / 2 ≤ |r_m m ω - A_m m ω|}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hif (ε / 2) (half_pos hε))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsqrt_ge : 1 ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 2 * m))
    have hsqrt_pos : 0 < Real.sqrt ((2 * m : ℕ) : ℝ) := by positivity
    have heq : Real.sqrt ((2 * m : ℕ) : ℝ) * r_m m ω -
        (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m), W i ω =
        Real.sqrt ((2 * m : ℕ) : ℝ) * (r_m m ω - A_m m ω) := by
      dsimp only [A_m]
      have hsq : Real.sqrt ((2 * m : ℕ) : ℝ) ^ 2 = ((2 * m : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      field_simp [hsqrt_pos.ne']; rw [hsq]; ring
    rw [heq, abs_mul, abs_of_pos hsqrt_pos]
    exact hω.trans (le_mul_of_one_le_left (abs_nonneg _) hsqrt_ge)
  have h2 : Tendsto (fun m : ℕ ↦ P.real {ω | ε / 2 ≤ |A_m m ω|}) atTop (𝓝 0) :=
    hslln_prob (ε / 2) (half_pos hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
    (by simpa only [add_zero] using h1.add h2)
  refine (measureReal_mono (s₂ := {ω | ε / 2 ≤ |r_m m ω - A_m m ω|} ∪
    {ω | ε / 2 ≤ |A_m m ω|}) (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra h; push Not at h
  have := abs_add_le (r_m m ω - A_m m ω) (A_m m ω)
  rw [sub_add_cancel] at this; linarith

/-- Plug-in asymptotic variance estimator consistency $1 - \hat\rho^2 \xrightarrow{P} 1 - \rho^2$
(`sec:efficiency`). -/
theorem one_sub_rhoHatCrossFit_sq_tendsto_prob {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |(1 - rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω ^ 2) - (1 - M.ρ ^ 2)|})
      atTop (𝓝 0) := by
  have hcons := rhoHatCrossFit_tendsto_prob M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int
    hind1 hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2) M.ρ) ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
    (hcons δ hδ)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt; rw [not_le] at hlt
  have h1 := hδ_lt (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at h1
  exact not_le_of_gt h1 hω

/-- Studentized cross-fitted asymptotic normality (`sec:efficiency`):
$(2m)^{1/2}(\hat\rho - \rho) / (1 - \hat\rho^2) \xrightarrow{d} N(0, 1)$. -/
theorem studentized_rhoHatCrossFit_tendstoInDistribution {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {W : Ω'' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution (fun m ω ↦ (Real.sqrt ((2 * m : ℕ) : ℝ) *
        (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ)) /
        (1 - rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω ^ 2))
      atTop W (fun _ ↦ P) P'' := by
  let v : ℝ≥0 := ⟨(1 - M.ρ ^ 2) ^ 2, sq_nonneg _⟩
  have hclt := thm_asymp_dist M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int hind1
    hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2
    (HasLaw.id (μ := gaussianReal 0 v))
  have hs := one_sub_rhoHatCrossFit_sq_tendsto_prob M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int
    hgy1_int hind1 hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2
  exact tendstoInDistribution_div_gaussianReal_std M.one_sub_ρ_sq_pos hclt
    (HasLaw.id (μ := gaussianReal 0 v)) hW
    (fun m ↦ (measurable_const.sub ((rhoHatCrossFit_measurable hX hY hZ (hT1 m) (hgx1 m) (hgy1 m)
      (hT2 m) (hgx2 m) (hgy2 m) m m).pow_const 2)).aemeasurable)
    hs

/-- Asymptotic $100(1 - \alpha)\%$ coverage of the plug-in Wald confidence interval
`waldConfInterval` (`sec:efficiency`): for all $\rho \in (-1, 1)$ and $\alpha \in (0, 1)$,
$\Pr(\rho \in \hat\rho \pm (2m)^{-1/2} z_{1 - \alpha / 2}(1 - \hat\rho^2)) \to 1 - \alpha$. -/
theorem waldConfInterval_asymptotic_coverage {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ P.real {ω | M.ρ ∈ waldConfInterval (2 * m) α
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω))) ω}) atTop (𝓝 (1 - α)) := by
  let rHat (m : ℕ) (ω : Ω) : ℝ := rhoHatCrossFit m m X Y Z
    (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
    (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω
  let S (m : ℕ) (ω : Ω) : ℝ :=
    Real.sqrt ((2 * m : ℕ) : ℝ) * (rHat m ω - M.ρ) / (1 - rHat m ω ^ 2)
  have hrHat_m (m : ℕ) : Measurable (rHat m) :=
    rhoHatCrossFit_measurable hX hY hZ (hT1 m) (hgx1 m) (hgy1 m) (hT2 m) (hgx2 m) (hgy2 m) m m
  have hS_m (m : ℕ) : Measurable (S m) :=
    ((measurable_const.mul ((hrHat_m m).sub_const M.ρ))).div
      (measurable_const.sub ((hrHat_m m).pow_const 2))
  have hstud := studentized_rhoHatCrossFit_tendstoInDistribution M hX hY hZ hid hiid hT1 hgx1 hgy1
    hgx1_int hgy1_int hind1 hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2
    hrate_y2 (HasLaw.id (μ := gaussianReal 0 1))
  have hpivot := tendsto_measureReal_abs_le_of_tendstoInDistribution_stdNormal hS_m
    (HasLaw.id (μ := gaussianReal 0 1)) hstud (waldCriticalValue_pos hα)
  have hcdf_z : cdf (gaussianReal 0 1) (waldCriticalValue α) = 1 - α / 2 := by
    rw [waldCriticalValue_apply]
    exact cdf_gaussianReal_stdNormalQuantile (by linarith [hα.1, hα.2]) (by linarith [hα.1, hα.2])
  rw [hcdf_z, show 2 * (1 - α / 2) - 1 = 1 - α by ring] at hpivot
  have hbad : Tendsto (fun m : ℕ ↦ P.real {ω | 1 - rHat m ω ^ 2 ≤ 0}) atTop (𝓝 0) := by
    let c := 1 - M.ρ ^ 2
    have hc : 0 < c := M.one_sub_ρ_sq_pos
    have h1 := one_sub_rhoHatCrossFit_sq_tendsto_prob M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int
      hgy1_int hind1 hrate_x1 hrate_y1 hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2 c
      hc
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_) h1
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hIcc (a b δ : ℝ) : b ∈ Set.Icc (a - δ) (a + δ) ↔ |a - b| ≤ δ := by
    simp only [Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heqv {m : ℕ} (hm : 1 ≤ m) {ω : Ω} (hpos : 0 < 1 - rHat m ω ^ 2) :
      M.ρ ∈ waldConfInterval (2 * m) α (rHat m) ω ↔ |S m ω| ≤ waldCriticalValue α := by
    have hsqrt_pos : 0 < Real.sqrt ((2 * m : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [waldConfInterval_apply, hIcc]
    simp only [S, abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos hpos, div_le_iff₀ hpos]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h hsqrt_pos.le
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at h1
      exact h1
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsqrt_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at h1
      simpa only [mul_assoc] using h1
  have hnorm_lim : Tendsto (fun m : ℕ ↦
      |P.real {ω | M.ρ ∈ waldConfInterval (2 * m) α (rHat m) ω} -
        P.real {ω | |S m ω| ≤ waldCriticalValue α}|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hbad
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    let A := {ω | M.ρ ∈ waldConfInterval (2 * m) α (rHat m) ω}
    let B := {ω | |S m ω| ≤ waldCriticalValue α}
    let E := {ω | 1 - rHat m ω ^ 2 ≤ 0}
    have hAB : A ⊆ B ∪ E := fun ω hω ↦ by
      rcases lt_or_ge 0 (1 - rHat m ω ^ 2) with hp | hn
      · exact Or.inl ((heqv hm hp).mp hω)
      · exact Or.inr hn
    have hBA : B ⊆ A ∪ E := fun ω hω ↦ by
      rcases lt_or_ge 0 (1 - rHat m ω ^ 2) with hp | hn
      · exact Or.inl ((heqv hm hp).mpr hω)
      · exact Or.inr hn
    have h1 := (measureReal_mono (μ := P) hAB).trans (measureReal_union_le B E)
    have h2 := (measureReal_mono (μ := P) hBA).trans (measureReal_union_le A E)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdiff : Tendsto (fun m : ℕ ↦
      P.real {ω | M.ρ ∈ waldConfInterval (2 * m) α (rHat m) ω} -
        P.real {ω | |S m ω| ≤ waldCriticalValue α}) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm_lim)
  simpa only [add_sub_cancel, add_zero] using hpivot.add hdiff

end WaldTestAndConfidenceInterval

end Papers.arxiv_2606_01011
