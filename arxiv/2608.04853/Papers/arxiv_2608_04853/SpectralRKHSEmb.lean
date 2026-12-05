module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2608_04853.StationaryKernelRKHS

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Hilbert Structure, Embedding Properties, and Feature Realization of `StationaryRKHS`

This module equips the spectral reproducing kernel Hilbert space associated with a stationary
kernel `k` (`prelim.tex` §2.2) with its Hilbert space and Mathlib `RKHS` structures, and
formalizes Lemmas `lem:RKHSProperties` and `lem:Scalarproduct` from Appendix A (`appendix.tex`):

1. **Hilbert and RKHS structure**: `StationaryRKHS hk` wrapping `SpectralRKHS sys kHat` with
   `NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace` (via Hermitian Plancherel
   converse `exists_plancherelReal_eq_of_inv_ae_eq_star`), and `RKHS ℝ (StationaryRKHS hk) A ℝ`.
2. **`lem:RKHSProperties`**: Fourier integrability `f.fHat ∈ L¹(μDual) ∩ L²(μDual)`, `L²(A)`
   continuous embedding `‖f.toLp‖ ≤ √‖kHat‖_∞ · ‖f‖`, and bounded continuous representative
   `evalBCF f : BoundedContinuousFunction A ℝ` with `‖evalBCF f‖ ≤ √(∫ kHat) · ‖f‖` and
   `f.toLp =ᵐ[μA] evalBCF f`.
3. **Reproducing kernel identification & `lem:Scalarproduct`**: explicit reproducing kernel vector
   `kerVec y`, `RKHS.kernel (StationaryRKHS hk) x y 1 = k x y`, exact norm formula
   `‖f‖² = ∫ ‖f̂(ξ)‖² / k̂(ξ) dξ`, isomorphism with any `RKHS` having kernel `k`, and Steinwart's
   variational feature-map characterization `‖f‖ = inf {‖w‖_{H₀} | ∀ x, ⟪w, Φ₀ x⟫ = f x}`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_04853

section SpectralEmbeddings

universe u v

variable {A : Type u} {Dual : Type v}
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} {sys : FourierDualityPair A Dual pair}
  {k : A → A → ℝ} {kHat : Dual → ℝ}

namespace SpectralRKHS

private lemma integrable_sqrt_kHat_sq (hk : IsStationaryKernel sys k kHat) :
    MemLp (fun ξ ↦ (Real.sqrt (kHat ξ) : ℂ)) 2 sys.μDual := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ (Real.sqrt (kHat ξ) : ℂ)) sys.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hk.memLp_one.aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine hk.integrable_kHat.congr ?_
  filter_upwards [hk.ae_nonneg] with ξ hξ
  rw [Pi.zero_apply] at hξ
  simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hξ]

private lemma memLp_sqrt_kHat_real (hk : IsStationaryKernel sys k kHat) :
    MemLp (fun ξ ↦ Real.sqrt (kHat ξ)) 2 sys.μDual := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ Real.sqrt (kHat ξ)) sys.μDual :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hk.memLp_one.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine hk.integrable_kHat.congr ?_
  filter_upwards [hk.ae_nonneg] with ξ hξ
  rw [Pi.zero_apply] at hξ
  exact (Real.sq_sqrt hξ).symm

/-- Fourier transform `f.fHat` belongs to `L¹(μDual)` with the Cauchy–Schwarz bound
(`lem:RKHSProperties`). -/
theorem integrable_fHat (hk : IsStationaryKernel sys k kHat) (f : SpectralRKHS sys kHat) :
    Integrable f.fHat sys.μDual := by
  have h1 := memLp_weightedFun hk f
  have h2 := integrable_sqrt_kHat_sq hk
  refine (h1.integrable_mul h2).congr ?_
  filter_upwards [f.vanish_ae, hk.ae_nonneg] with ξ hvan hnn
  rw [Pi.zero_apply] at hnn
  dsimp only [Pi.mul_apply]
  rw [weightedFun_def, fHat_def]
  by_cases hk0 : kHat ξ = 0
  · rw [hk0, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, hvan hk0]
  · have hpos : 0 < Real.sqrt (kHat ξ) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hk0))
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')

theorem integral_norm_fHat_le (hk : IsStationaryKernel sys k kHat) (f : SpectralRKHS sys kHat) :
    ∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual ≤
      ‖toWeightedLp hk f‖ * Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual) := by
  have h1 : MemLp (fun ξ ↦ ‖weightedFun f ξ‖) 2 sys.μDual := (memLp_weightedFun hk f).norm
  have h2 : MemLp (fun ξ ↦ Real.sqrt (kHat ξ)) 2 sys.μDual := memLp_sqrt_kHat_real hk
  let u : Lp ℝ 2 sys.μDual := h1.toLp _
  let v : Lp ℝ 2 sys.μDual := h2.toLp _
  have hu_norm : ‖u‖ = ‖toWeightedLp hk f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) <| by
      filter_upwards [h1.coeFn_toLp, toWeightedLp_ae_eq hk f] with ξ ha hb
      rw [ha, hb, Real.norm_of_nonneg (norm_nonneg _)]
  have hv_norm : ‖v‖ = Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual) := by
    have hsq : ‖v‖ ^ 2 = ∫ ξ, kHat ξ ∂sys.μDual := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp, hk.ae_nonneg] with ξ hξ hnn
      rw [Pi.zero_apply] at hnn
      rw [hξ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnn]
    rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
  have hinner : ⟪u, v⟫_ℝ = ∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, f.vanish_ae, hk.ae_nonneg]
      with ξ ha hb hvan hnn
    rw [Pi.zero_apply] at hnn
    rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm, weightedFun_def, fHat_def]
    by_cases hk0 : kHat ξ = 0
    · rw [hk0, Real.sqrt_zero, mul_zero, hvan hk0, norm_zero]
    · have hpos : 0 < Real.sqrt (kHat ξ) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hk0))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_mul_cancel₀ _ hpos.ne']
  rw [← hinner, ← hu_norm, ← hv_norm]
  exact real_inner_le_norm u v

/-- `L²(A)` norm bound `‖f.toLp‖ ≤ √(essSup kHat) · ‖toWeightedLp hk f‖`
(`lem:RKHSProperties`). -/
theorem norm_toLp_le (hk : IsStationaryKernel sys k kHat) (f : SpectralRKHS sys kHat) :
    ‖f.toLp‖ ≤ Real.sqrt ((eLpNormEssSup kHat sys.μDual).toReal) * ‖toWeightedLp hk f‖ := by
  let C : ℝ := (eLpNormEssSup kHat sys.μDual).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hlt : eLpNormEssSup kHat sys.μDual < ⊤ := by
    rw [← eLpNorm_exponent_top hk.memLp_one.aestronglyMeasurable]
    exact hk.memLp_top.eLpNorm_lt_top
  have hC_ae : ∀ᵐ ξ ∂sys.μDual, kHat ξ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := kHat) (μ := sys.μDual)] with ξ hξ
    exact (le_abs_self (kHat ξ)).trans
      ((ENNReal.toReal_le_toReal (ne_of_lt (hξ.trans_lt hlt)) hlt.ne).mpr hξ)
  have hhat_sq_int : Integrable (fun ξ ↦ ‖f.fHat ξ‖ ^ 2) sys.μDual :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (sys.plancherelReal f.toLp))).congr
      (Filter.Eventually.of_forall fun ξ ↦ by rw [fHat_def])
  have hw_sq_int : Integrable (fun ξ ↦ ‖weightedFun f ξ‖ ^ 2) sys.μDual :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (toWeightedLp hk f))).congr
      ((toWeightedLp_ae_eq hk f).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hsq : ‖f.toLp‖ ^ 2 ≤ C * ‖toWeightedLp hk f‖ ^ 2 := by
    have hhat_sq : ‖f.toLp‖ ^ 2 = ∫ ξ, ‖f.fHat ξ‖ ^ 2 ∂sys.μDual := by
      rw [← sys.plancherelReal.norm_map f.toLp, norm_sq_eq_re_inner (𝕜 := ℂ),
        MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ), fHat_def]
    have hw_sq : ‖toWeightedLp hk f‖ ^ 2 = ∫ ξ, ‖weightedFun f ξ‖ ^ 2 ∂sys.μDual := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
        ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [toWeightedLp_ae_eq hk f] with ξ hξ
      rw [hξ, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [hhat_sq, hw_sq, ← integral_const_mul]
    refine integral_mono_ae hhat_sq_int (hw_sq_int.const_mul C) ?_
    filter_upwards [hC_ae, f.vanish_ae, hk.ae_nonneg] with ξ hle hvan hnn
    rw [Pi.zero_apply] at hnn
    rw [weightedFun_def, fHat_def]
    by_cases hk0 : kHat ξ = 0
    · simp only [hvan hk0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hC0 (sq_nonneg _)
    · have hkpos : 0 < kHat ξ := lt_of_le_of_ne hnn (Ne.symm hk0)
      have heq : ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 =
          kHat ξ * ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ /
            (Real.sqrt (kHat ξ) : ℂ)‖ ^ 2 := by
        simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          div_pow, Real.sq_sqrt hnn]
        rw [mul_div_cancel₀ _ hkpos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hrhs : C * ‖toWeightedLp hk f‖ ^ 2 = (Real.sqrt C * ‖toWeightedLp hk f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
  rw [hrhs] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Complex Fourier-inversion pointwise representative of `f : SpectralRKHS sys kHat`. -/
def evalRepComplex (f : SpectralRKHS sys kHat) (x : A) : ℂ :=
  ∫ ξ, f.fHat ξ * (pair x ξ : ℂ) ∂sys.μDual

theorem evalRepComplex_def (f : SpectralRKHS sys kHat) (x : A) :
    f.evalRepComplex x = ∫ ξ, f.fHat ξ * (pair x ξ : ℂ) ∂sys.μDual := by rfl

/-- Real-valued pointwise representative `x ↦ Re ∫ f̂(ξ) ⟨x, ξ⟩ dξ`
of `f : SpectralRKHS sys kHat`. -/
def evalRep (f : SpectralRKHS sys kHat) (x : A) : ℝ :=
  (f.evalRepComplex x).re

theorem evalRep_def (f : SpectralRKHS sys kHat) (x : A) :
    f.evalRep x = (f.evalRepComplex x).re := by rfl

theorem evalRepComplex_ofReal (_hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) (x : A) :
    (f.evalRep x : ℂ) = f.evalRepComplex x := by
  let _ := sys.instInvInvariantDual
  have hstar : star (f.evalRepComplex x) = f.evalRepComplex x := by
    rw [evalRepComplex_def, RCLike.star_def, ← integral_conj]
    have hconj : (fun ξ ↦ (starRingEnd ℂ) (f.fHat ξ * (pair x ξ : ℂ))) =ᵐ[sys.μDual]
        fun ξ ↦ f.fHat ξ⁻¹ * (pair x ξ⁻¹ : ℂ) := by
      filter_upwards [sys.plancherelReal_inv_ae_eq_star f.toLp] with ξ hξ
      rw [map_mul, ← RCLike.star_def]
      have hp : (starRingEnd ℂ) (pair x ξ : ℂ) = (pair x ξ⁻¹ : ℂ) := by
        rw [sys.pair_inv_right, Circle.coe_inv_eq_conj]
      rw [fHat_def]
      change star ((sys.plancherelReal f.toLp : Dual → ℂ) ξ) * (starRingEnd ℂ) (pair x ξ : ℂ) =
        (sys.plancherelReal f.toLp : Dual → ℂ) ξ⁻¹ * (pair x ξ⁻¹ : ℂ)
      rw [hξ, hp]
    rw [integral_congr_ae hconj,
      integral_inv_eq_self (fun ξ ↦ f.fHat ξ * (pair x ξ : ℂ)) sys.μDual]
  have him : (f.evalRepComplex x).im = 0 := by
    have hi := congrArg Complex.im hstar
    rw [RCLike.star_def, Complex.conj_im] at hi
    linarith
  exact Complex.ext rfl him.symm

@[fun_prop]
theorem continuous_evalRep
    (hk : IsStationaryKernel sys k kHat) (f : SpectralRKHS sys kHat) :
    Continuous f.evalRep := by
  let _ := sys.instInnerRegularDual
  refine Complex.continuous_re.comp ?_
  have hF : Integrable f.fHat sys.μDual := integrable_fHat hk f
  have hint_char (x : A) : Integrable (fun ξ ↦ f.fHat ξ * (pair x ξ : ℂ)) sys.μDual :=
    hF.norm.mono' (hF.aestronglyMeasurable.mul (sys.continuous_pair_right x).aestronglyMeasurable)
      (.of_forall fun ξ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε8 : ENNReal.ofReal (ε / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨s, hs_meas, hs_fin, hs_tail⟩ := exists_setLIntegral_compl_lt hF.2.ne hε8
  obtain ⟨δm, hδm_pos, hδm⟩ := exists_pos_setLIntegral_lt_of_measure_lt hF.2.ne hε8
  obtain ⟨K, _, hKc, hKcl, hdiff_lt⟩ :=
    hs_meas.exists_isCompact_isClosed_sdiff_lt hs_fin.ne hδm_pos.ne'
  have hK_meas : MeasurableSet K := hKcl.measurableSet
  have htail_lt : ∫ ξ in Kᶜ, ‖f.fHat ξ‖ ∂sys.μDual < ε / 4 := by
    have hlint : ∫⁻ ξ in Kᶜ, ‖f.fHat ξ‖ₑ ∂sys.μDual < ENNReal.ofReal (ε / 4) := calc
      _ ≤ ∫⁻ ξ in sᶜ ∪ (s \ K), ‖f.fHat ξ‖ₑ ∂sys.μDual := lintegral_mono_set fun ξ hξ ↦ by
            by_cases h : ξ ∈ s; exacts [Or.inr ⟨h, hξ⟩, Or.inl h]
      _ ≤ (∫⁻ ξ in sᶜ, ‖f.fHat ξ‖ₑ ∂sys.μDual) + ∫⁻ ξ in s \ K, ‖f.fHat ξ‖ₑ ∂sys.μDual :=
            lintegral_union_le _ _ _
      _ < ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
            ENNReal.add_lt_add hs_tail (hδm (s \ K) hdiff_lt)
      _ = ENNReal.ofReal (ε / 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [integral_norm_eq_lintegral_eNorm hF.aestronglyMeasurable.restrict]
    simpa [ENNReal.toReal_ofReal (show 0 ≤ ε / 4 by positivity)] using
      (ENNReal.toReal_lt_toReal (hlint.trans_le le_top).ne ENNReal.ofReal_ne_top).mpr hlint
  let M : ℝ := (∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by positivity
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ ξ ∈ K, ‖(pair x ξ : ℂ) - (pair x₀ ξ : ℂ)‖ < δ := by
    have hcont : Continuous (fun p : A × Dual ↦ ‖(pair p.1 p.2 : ℂ) - (pair x₀ p.2 : ℂ)‖) := by
      have hp := sys.continuous_pair
      exact (hp.sub ((sys.continuous_pair_right x₀).comp continuous_snd)).norm
    exact hKc.eventually_forall_of_forall_eventually fun ξ _ ↦
      hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hδ))
  filter_upwards [hnear] with x hx
  rw [dist_eq_norm, evalRepComplex_def, evalRepComplex_def,
    ← integral_sub (hint_char x) (hint_char x₀)]
  have hdiff_int : Integrable (fun ξ ↦ f.fHat ξ * ((pair x ξ : ℂ) - (pair x₀ ξ : ℂ))) sys.μDual :=
    ((hint_char x).sub (hint_char x₀)).congr (.of_forall fun ξ ↦ (mul_sub _ _ _).symm)
  rw [show (fun ξ ↦ f.fHat ξ * (pair x ξ : ℂ) - f.fHat ξ * (pair x₀ ξ : ℂ)) =
      fun ξ ↦ f.fHat ξ * ((pair x ξ : ℂ) - (pair x₀ ξ : ℂ)) by ext ξ; ring,
    ← integral_add_compl hK_meas hdiff_int]
  have hK_part : ‖∫ ξ in K, f.fHat ξ * ((pair x ξ : ℂ) - (pair x₀ ξ : ℂ)) ∂sys.μDual‖ ≤ ε / 4 :=
    calc
      _ ≤ ∫ ξ in K, ‖f.fHat ξ * ((pair x ξ : ℂ) - (pair x₀ ξ : ℂ))‖ ∂sys.μDual :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in K, δ * ‖f.fHat ξ‖ ∂sys.μDual := setIntegral_mono_on hdiff_int.norm.integrableOn
            (hF.norm.const_mul δ).integrableOn hK_meas fun ξ hξ ↦ by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hx ξ hξ).le (norm_nonneg _)
      _ ≤ ∫ ξ, δ * ‖f.fHat ξ‖ ∂sys.μDual :=
            setIntegral_le_integral (hF.norm.const_mul δ) (.of_forall fun _ ↦ by positivity)
      _ = δ * ∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual := integral_const_mul δ _
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 4 := by dsimp [δ]; field_simp [hM.ne']
  have hKc_part : ‖∫ ξ in Kᶜ, f.fHat ξ * ((pair x ξ : ℂ) - (pair x₀ ξ : ℂ)) ∂sys.μDual‖ ≤ ε / 2 :=
    calc
      _ ≤ ∫ ξ in Kᶜ, ‖f.fHat ξ * ((pair x ξ : ℂ) - (pair x₀ ξ : ℂ))‖ ∂sys.μDual :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Kᶜ, 2 * ‖f.fHat ξ‖ ∂sys.μDual := setIntegral_mono_on hdiff_int.norm.integrableOn
            (hF.norm.const_mul 2).integrableOn hK_meas.compl fun ξ _ ↦ by
              rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have h2 := norm_sub_le (pair x ξ : ℂ) (pair x₀ ξ : ℂ)
              rw [Circle.norm_coe, Circle.norm_coe] at h2; linarith
      _ = 2 * ∫ ξ in Kᶜ, ‖f.fHat ξ‖ ∂sys.μDual := integral_const_mul 2 _
      _ ≤ ε / 2 := by linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem norm_evalRep_le (hk : IsStationaryKernel sys k kHat) (f : SpectralRKHS sys kHat) (x : A) :
    ‖f.evalRep x‖ ≤ ‖toWeightedLp hk f‖ * Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual) := by
  have h1 : ‖f.evalRep x‖ ≤ ‖f.evalRepComplex x‖ := Complex.abs_re_le_norm _
  have hn (ξ : Dual) : ‖f.fHat ξ * (pair x ξ : ℂ)‖ = ‖f.fHat ξ‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one]
  have h2 : ‖f.evalRepComplex x‖ ≤ ∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual := by
    calc ‖∫ ξ, f.fHat ξ * (pair x ξ : ℂ) ∂sys.μDual‖
        ≤ ∫ ξ, ‖f.fHat ξ * (pair x ξ : ℂ)‖ ∂sys.μDual := norm_integral_le_integral_norm _
      _ = ∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual := integral_congr_ae (Filter.Eventually.of_forall hn)
  exact h1.trans (h2.trans (integral_norm_fHat_le hk f))

/-- Canonical bounded continuous representative `evalBCF f : BoundedContinuousFunction A ℝ`
(`lem:RKHSProperties`). -/
def evalBCF (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) : BoundedContinuousFunction A ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f.evalRep (continuous_evalRep hk f)
    (‖toWeightedLp hk f‖ * Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual)) (norm_evalRep_le hk f)

@[simp]
theorem evalBCF_apply (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) (x : A) :
    evalBCF hk f x = f.evalRep x := by
  unfold evalBCF
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]

theorem norm_evalBCF_le (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) :
    ‖evalBCF hk f‖ ≤ ‖toWeightedLp hk f‖ * Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual) :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_evalRep_le hk f)

theorem evalRep_ae_eq_toLp (hk : IsStationaryKernel sys k kHat) (f : SpectralRKHS sys kHat) :
    f.evalRep =ᵐ[sys.μA] (f.toLp : A → ℝ) := by
  have hint : Integrable (sys.plancherelReal f.toLp : Dual → ℂ) sys.μDual :=
    (integrable_fHat hk f).congr (Filter.Eventually.of_forall fun ξ ↦ by rw [fHat_def])
  have hinv := sys.ae_eq_inverseFourier_of_integrable (sys.plancherelReal f.toLp) hint
  have hsymm : sys.plancherel.symm (sys.plancherelReal f.toLp) = sys.lpRealToComplex f.toLp := by
    rw [FourierDualityPair.plancherelReal_def, LinearIsometryEquiv.symm_apply_apply]
  rw [hsymm] at hinv
  filter_upwards [sys.lpRealToComplex_ae_eq f.toLp, hinv] with x h1 h2
  have h3 : ((f.toLp : A → ℝ) x : ℂ) = f.evalRepComplex x := by
    rw [evalRepComplex_def]
    simp_rw [fHat_def]
    exact h1.symm.trans h2
  rw [← evalRepComplex_ofReal hk f x] at h3
  exact (Complex.ofReal_injective h3).symm

theorem evalRep_injective (hk : IsStationaryKernel sys k kHat) :
    Function.Injective (fun f : SpectralRKHS sys kHat ↦ f.evalRep) := by
  intro f g hfg
  have hae : (f.toLp : A → ℝ) =ᵐ[sys.μA] (g.toLp : A → ℝ) := by
    have hx : ∀ x, f.evalRep x = g.evalRep x := fun x ↦ congrFun hfg x
    filter_upwards [evalRep_ae_eq_toLp hk f, evalRep_ae_eq_toLp hk g] with x hf hg
    rw [← hf, ← hg, hx x]
  exact ext_toLp (Lp.ext hae)

theorem evalRep_zero : (0 : SpectralRKHS sys kHat).evalRep = 0 := by
  ext x
  rw [Pi.zero_apply, evalRep_def, evalRepComplex_def]
  have h0 : (fun ξ ↦ (0 : SpectralRKHS sys kHat).fHat ξ * (pair x ξ : ℂ)) =ᵐ[sys.μDual]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 sys.μDual] with ξ hξ
    rw [fHat_def, toLp_zero, map_zero, hξ, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h0, integral_zero, Complex.zero_re]

theorem evalRep_add (hk : IsStationaryKernel sys k kHat) (f g : SpectralRKHS sys kHat) :
    (f + g).evalRep = f.evalRep + g.evalRep := by
  ext x
  rw [Pi.add_apply, evalRep_def, evalRep_def, evalRep_def, evalRepComplex_def, evalRepComplex_def,
    evalRepComplex_def, ← Complex.add_re]
  congr 1
  have hm (u : SpectralRKHS sys kHat) :
      AEStronglyMeasurable (fun ξ ↦ u.fHat ξ * (pair x ξ : ℂ)) sys.μDual :=
    ((Lp.aestronglyMeasurable _).congr
      (Filter.Eventually.of_forall fun ξ ↦ by rw [fHat_def])).mul
      (sys.continuous_pair_right x).aestronglyMeasurable
  have hf_int : Integrable (fun ξ ↦ f.fHat ξ * (pair x ξ : ℂ)) sys.μDual :=
    (integrable_fHat hk f).norm.mono' (hm f)
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  have hg_int : Integrable (fun ξ ↦ g.fHat ξ * (pair x ξ : ℂ)) sys.μDual :=
    (integrable_fHat hk g).norm.mono' (hm g)
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  rw [← integral_add hf_int hg_int]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp)] with ξ hsum
  simp only [fHat_def, toLp_add, map_add, hsum, Pi.add_apply, add_mul]

theorem evalRep_smul (_hk : IsStationaryKernel sys k kHat) (c : ℝ) (f : SpectralRKHS sys kHat) :
    (c • f).evalRep = c • f.evalRep := by
  ext x
  rw [Pi.smul_apply, smul_eq_mul, evalRep_def, evalRep_def, evalRepComplex_def, evalRepComplex_def]
  have heq : (c • f).evalRepComplex x = (c : ℂ) * f.evalRepComplex x := by
    rw [evalRepComplex_def, evalRepComplex_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (sys.plancherelReal f.toLp)] with ξ hsm
    simp only [fHat_def, toLp_smul, map_smul, hsm, Pi.smul_apply, Complex.real_smul, mul_assoc]
  change ((c • f).evalRepComplex x).re = c * (f.evalRepComplex x).re
  rw [heq, Complex.re_ofReal_mul]

end SpectralRKHS

/-! ### 2. Bundled Stationary RKHS with Hilbert and `RKHS` Instances -/

/-- Bundled reproducing kernel Hilbert space `𝒩(A)` associated with a stationary kernel
`hk : IsStationaryKernel sys k kHat`, wrapping `SpectralRKHS sys kHat` with its canonical
weighted-`L²` inner product and `RKHS ℝ (StationaryRKHS hk) A ℝ` instance (`prelim.tex` §2.2). -/
structure StationaryRKHS (hk : IsStationaryKernel sys k kHat) where
  /-- Underlying `SpectralRKHS sys kHat` element. -/
  toSpectral : SpectralRKHS sys kHat

namespace StationaryRKHS

variable {hk : IsStationaryKernel sys k kHat}

@[ext]
theorem ext_toSpectral {f g : StationaryRKHS hk} (h : f.toSpectral = g.toSpectral) : f = g := by
  cases f; cases g; cases h; rfl

theorem toSpectral_injective : Function.Injective (toSpectral (hk := hk)) :=
  fun _ _ h ↦ ext_toSpectral h

/-- Underlying real-valued `L²(A)` function `f.toLp`. -/
def toLp (f : StationaryRKHS hk) : Lp ℝ 2 sys.μA := f.toSpectral.toLp

/-- Complex Plancherel Fourier transform representative `f.fHat`. -/
def fHat (f : StationaryRKHS hk) : Dual → ℂ := f.toSpectral.fHat

theorem toLp_def (f : StationaryRKHS hk) : f.toLp = f.toSpectral.toLp := by rfl

theorem fHat_def (f : StationaryRKHS hk) : f.fHat = f.toSpectral.fHat := by rfl

instance instZero : Zero (StationaryRKHS hk) where zero := ⟨0⟩
instance instAdd : Add (StationaryRKHS hk) where add f g := ⟨f.toSpectral + g.toSpectral⟩
instance instNeg : Neg (StationaryRKHS hk) where neg f := ⟨-f.toSpectral⟩
instance instSub : Sub (StationaryRKHS hk) where sub f g := ⟨f.toSpectral - g.toSpectral⟩
instance instSMul : SMul ℝ (StationaryRKHS hk) where smul c f := ⟨c • f.toSpectral⟩

@[simp] theorem toSpectral_zero : ((0 : StationaryRKHS hk).toSpectral) = 0 := by rfl
@[simp] theorem toSpectral_add (f g : StationaryRKHS hk) :
    (f + g).toSpectral = f.toSpectral + g.toSpectral := by rfl
@[simp] theorem toSpectral_neg (f : StationaryRKHS hk) :
    (-f).toSpectral = -f.toSpectral := by rfl
@[simp] theorem toSpectral_sub (f g : StationaryRKHS hk) :
    (f - g).toSpectral = f.toSpectral - g.toSpectral := by rfl
@[simp] theorem toSpectral_smul (c : ℝ) (f : StationaryRKHS hk) :
    (c • f).toSpectral = c • f.toSpectral := by rfl

@[simp] theorem toLp_zero : ((0 : StationaryRKHS hk).toLp) = 0 := by
  rw [toLp_def, toSpectral_zero, SpectralRKHS.toLp_zero]
@[simp] theorem toLp_add (f g : StationaryRKHS hk) : (f + g).toLp = f.toLp + g.toLp := by
  simp [toLp_def, SpectralRKHS.toLp_add]
@[simp] theorem toLp_neg (f : StationaryRKHS hk) : (-f).toLp = -f.toLp := by
  simp [toLp_def, SpectralRKHS.toLp_neg]
@[simp] theorem toLp_sub (f g : StationaryRKHS hk) : (f - g).toLp = f.toLp - g.toLp := by
  simp [toLp_def, SpectralRKHS.toLp_sub]
@[simp] theorem toLp_smul (c : ℝ) (f : StationaryRKHS hk) : (c • f).toLp = c • f.toLp := by
  simp [toLp_def, SpectralRKHS.toLp_smul]

instance instAddCommGroup : AddCommGroup (StationaryRKHS hk) where
  add_assoc a b c := ext_toSpectral (add_assoc a.toSpectral b.toSpectral c.toSpectral)
  zero_add a := ext_toSpectral (zero_add a.toSpectral)
  add_zero a := ext_toSpectral (add_zero a.toSpectral)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_toSpectral (neg_add_cancel a.toSpectral)
  add_comm a b := ext_toSpectral (add_comm a.toSpectral b.toSpectral)
  sub_eq_add_neg a b := ext_toSpectral (sub_eq_add_neg a.toSpectral b.toSpectral)

instance instModule : Module ℝ (StationaryRKHS hk) where
  one_smul a := ext_toSpectral (one_smul ℝ a.toSpectral)
  mul_smul c d a := ext_toSpectral (mul_smul c d a.toSpectral)
  smul_zero c := ext_toSpectral (smul_zero c)
  smul_add c a b := ext_toSpectral (smul_add c a.toSpectral b.toSpectral)
  add_smul c d a := ext_toSpectral (add_smul c d a.toSpectral)
  zero_smul a := ext_toSpectral (zero_smul ℝ a.toSpectral)

/-- Real Hilbert inner product core on `StationaryRKHS hk` via `toWeightedLp`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (StationaryRKHS hk) where
  inner f g := RCLike.re ⟪SpectralRKHS.toWeightedLp hk f.toSpectral,
    SpectralRKHS.toWeightedLp hk g.toSpectral⟫_ℂ
  conj_inner_symm f g := by
    simp only [conj_trivial]
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  definite f hf := by
    have hnorm0 : ‖SpectralRKHS.toWeightedLp hk f.toSpectral‖ = 0 := by
      have hsq : ‖SpectralRKHS.toWeightedLp hk f.toSpectral‖ ^ 2 = 0 := by
        rwa [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact sq_eq_zero_iff.mp hsq
    have hzero : SpectralRKHS.toWeightedLp hk f.toSpectral =
        SpectralRKHS.toWeightedLp hk (0 : SpectralRKHS sys kHat) := by
      rw [norm_eq_zero.mp hnorm0, ← SpectralRKHS.toWeightedLpLinear_apply,
        (SpectralRKHS.toWeightedLpLinear hk).map_zero]
    exact ext_toSpectral (SpectralRKHS.toWeightedLp_injective hk hzero)
  add_left f g h := by
    simp only [toSpectral_add, ← SpectralRKHS.toWeightedLpLinear_apply, map_add,
      inner_add_left]
  smul_left f g c := by
    simp only [toSpectral_smul, ← SpectralRKHS.toWeightedLpLinear_apply, map_smul,
      RCLike.re_to_complex, conj_trivial]
    have hc : c • SpectralRKHS.toWeightedLpLinear hk f.toSpectral =
        (c : ℂ) • SpectralRKHS.toWeightedLpLinear hk f.toSpectral := by
      rw [← algebraMap_smul ℂ c]; rfl
    rw [hc, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

instance instNormedAddCommGroup : NormedAddCommGroup (StationaryRKHS hk) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ (StationaryRKHS hk) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

theorem inner_def (f g : StationaryRKHS hk) :
    ⟪f, g⟫_ℝ = RCLike.re ⟪SpectralRKHS.toWeightedLp hk f.toSpectral,
      SpectralRKHS.toWeightedLp hk g.toSpectral⟫_ℂ := by rfl

theorem norm_eq_toWeightedLp (f : StationaryRKHS hk) :
    ‖f‖ = ‖SpectralRKHS.toWeightedLp hk f.toSpectral‖ := by
  have hsq : ‖f‖ ^ 2 = ‖SpectralRKHS.toWeightedLp hk f.toSpectral‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_def, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric embedding `StationaryRKHS hk →ₗᵢ[ℝ] Lp ℂ 2 sys.μDual` sending `f ↦ f̂ / √k̂`. -/
def toWeightedLpIsometry : StationaryRKHS hk →ₗᵢ[ℝ] Lp ℂ 2 sys.μDual where
  toLinearMap :=
    { toFun f := SpectralRKHS.toWeightedLp hk f.toSpectral
      map_add' f g := by
        simp only [toSpectral_add, ← SpectralRKHS.toWeightedLpLinear_apply, map_add]
      map_smul' c f := by
        simp only [toSpectral_smul, ← SpectralRKHS.toWeightedLpLinear_apply, map_smul,
          RingHom.id_apply] }
  norm_map' f := by
    change ‖SpectralRKHS.toWeightedLp hk f.toSpectral‖ = ‖f‖
    exact (norm_eq_toWeightedLp f).symm

theorem toWeightedLpIsometry_apply (f : StationaryRKHS hk) :
    toWeightedLpIsometry (hk := hk) f = SpectralRKHS.toWeightedLp hk f.toSpectral := by rfl

/-- Exact spectral-integral formula for the squared RKHS norm (`lem:Scalarproduct`). -/
theorem norm_sq_eq_integral (f : StationaryRKHS hk) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f.fHat ξ‖ ^ 2 / kHat ξ ∂sys.μDual := by
  rw [norm_eq_toWeightedLp, norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [SpectralRKHS.toWeightedLp_ae_eq hk f.toSpectral, hk.ae_nonneg] with ξ hξ hnn
  rw [Pi.zero_apply] at hnn
  rw [hξ, ← norm_sq_eq_re_inner (𝕜 := ℂ), SpectralRKHS.weightedFun_def, fHat_def,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hnn]

private lemma memLp_mulSqrt (hk : IsStationaryKernel sys k kHat) (g : Lp ℂ 2 sys.μDual) :
    MemLp (fun ξ ↦ (Real.sqrt (kHat ξ) : ℂ) * (g : Dual → ℂ) ξ) 2 sys.μDual := by
  obtain ⟨C, hC0, hC_ae⟩ := hk.exists_ae_le
  have hm_sqrt : AEStronglyMeasurable (fun ξ ↦ (Real.sqrt (kHat ξ) : ℂ)) sys.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hk.memLp_one.aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq_norm (hm_sqrt.mul (Lp.aestronglyMeasurable g))).mpr ?_
  have hg_int : Integrable (fun ξ ↦ ‖(g : Dual → ℂ) ξ‖ ^ 2) sys.μDual :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  refine (hg_int.const_mul C).mono' ((hm_sqrt.mul (Lp.aestronglyMeasurable g)).norm.pow 2) ?_
  filter_upwards [hC_ae, hk.ae_nonneg] with ξ hle hnn
  rw [Pi.zero_apply] at hnn
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.mul_apply]
  rw [norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

instance instCompleteSpace : CompleteSpace (StationaryRKHS hk) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hwc : CauchySeq (fun n ↦ toWeightedLpIsometry (hk := hk) (f n)) :=
    toWeightedLpIsometry.isometry.uniformContinuous.comp_cauchySeq hf
  obtain ⟨ψ, hψ_lim⟩ := cauchySeq_tendsto_of_complete hwc
  obtain ⟨C, hC0, hC_ae⟩ := hk.exists_ae_le
  let mulSqrtFun (g : Lp ℂ 2 sys.μDual) : Lp ℂ 2 sys.μDual := (memLp_mulSqrt hk g).toLp _
  let mulSqrt : Lp ℂ 2 sys.μDual →L[ℝ] Lp ℂ 2 sys.μDual :=
    LinearMap.mkContinuous
      { toFun := mulSqrtFun
        map_add' g₁ g₂ := by
          ext1
          filter_upwards [(memLp_mulSqrt hk (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add (mulSqrtFun g₁) (mulSqrtFun g₂),
            (memLp_mulSqrt hk g₁).coeFn_toLp, (memLp_mulSqrt hk g₂).coeFn_toLp,
            Lp.coeFn_add g₁ g₂] with ξ h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, mul_add, h2, Pi.add_apply, h3, h4]
        map_smul' c g := by
          ext1
          filter_upwards [(memLp_mulSqrt hk (c • g)).coeFn_toLp,
            Lp.coeFn_smul c (mulSqrtFun g),
            (memLp_mulSqrt hk g).coeFn_toLp, Lp.coeFn_smul c g] with ξ h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h4, Pi.smul_apply, Complex.real_smul, mul_left_comm, h2,
            Pi.smul_apply, h3, Complex.real_smul] }
      (Real.sqrt C) (fun g ↦ by
        have hsq : ‖mulSqrtFun g‖ ^ 2 ≤ (Real.sqrt C * ‖g‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC0, norm_sq_eq_re_inner (𝕜 := ℂ),
            norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
            MeasureTheory.L2.inner_def,
            ← integral_re (MeasureTheory.L2.integrable_inner _ _),
            ← integral_re (MeasureTheory.L2.integrable_inner _ _), ← integral_const_mul]
          refine integral_mono_ae (MeasureTheory.L2.integrable_inner _ _).re
            ((MeasureTheory.L2.integrable_inner _ _).re.const_mul C) ?_
          filter_upwards [(memLp_mulSqrt hk g).coeFn_toLp, hC_ae, hk.ae_nonneg] with ξ hξ hle hnn
          rw [Pi.zero_apply] at hnn
          rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]
          change ‖(mulSqrtFun g : Dual → ℂ) ξ‖ ^ 2 ≤ C * ‖(g : Dual → ℂ) ξ‖ ^ 2
          rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt hnn]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq)
  have hmul_lim : Filter.Tendsto (fun n ↦ mulSqrt (toWeightedLpIsometry (hk := hk) (f n)))
      Filter.atTop (𝓝 (mulSqrt ψ)) :=
    (mulSqrt.continuous.tendsto ψ).comp hψ_lim
  have hmul_eq (n : ℕ) : mulSqrt (toWeightedLpIsometry (hk := hk) (f n)) =
      sys.plancherelReal (f n).toLp := by
    ext1
    change (mulSqrtFun (toWeightedLpIsometry (hk := hk) (f n)) : Dual → ℂ) =ᵐ[sys.μDual] _
    filter_upwards [(memLp_mulSqrt hk (toWeightedLpIsometry (hk := hk) (f n))).coeFn_toLp,
      SpectralRKHS.toWeightedLp_ae_eq hk (f n).toSpectral,
      (f n).toSpectral.vanish_ae, hk.ae_nonneg] with ξ h1 h2 hvan hnn
    rw [Pi.zero_apply] at hnn
    rw [h1, toWeightedLpIsometry_apply, h2, SpectralRKHS.weightedFun_def, SpectralRKHS.fHat_def]
    by_cases hk0 : kHat ξ = 0
    · rw [hk0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, toLp_def, hvan hk0]
    · have hpos : 0 < Real.sqrt (kHat ξ) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hk0))
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  simp_rw [hmul_eq] at hmul_lim
  obtain ⟨ns, -, hns_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hmul_lim).exists_seq_tendsto_ae
  let _ := sys.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  have hns_inv_ae : ∀ᵐ ξ ∂sys.μDual,
      Filter.Tendsto (fun k ↦ (sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ⁻¹)
        Filter.atTop (𝓝 ((mulSqrt ψ : Dual → ℂ) ξ⁻¹)) :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually hns_ae
  have hinv_symm : (fun ξ ↦ (mulSqrt ψ : Dual → ℂ) ξ⁻¹) =ᵐ[sys.μDual]
      fun ξ ↦ star ((mulSqrt ψ : Dual → ℂ) ξ) := by
    have hae_step : ∀ᵐ ξ ∂sys.μDual, ∀ k : ℕ,
        (sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ⁻¹ =
          star ((sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ) :=
      ae_all_iff.mpr fun k ↦ sys.plancherelReal_inv_ae_eq_star (f (ns k)).toLp
    filter_upwards [hns_ae, hns_inv_ae, hae_step] with ξ h1 h2 hk_eq
    have h2' : Filter.Tendsto
        (fun k ↦ star ((sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ))
        Filter.atTop (𝓝 ((mulSqrt ψ : Dual → ℂ) ξ⁻¹)) := by
      simpa only [hk_eq] using h2
    exact tendsto_nhds_unique h2' (continuous_star.tendsto _ |>.comp h1)
  obtain ⟨ms, -, hms_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hψ_lim).exists_seq_tendsto_ae
  have hvan_ψ : ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 → (ψ : Dual → ℂ) ξ = 0 := by
    have hae_v : ∀ᵐ ξ ∂sys.μDual, ∀ k : ℕ,
        kHat ξ = 0 → (toWeightedLpIsometry (hk := hk) (f (ms k)) : Dual → ℂ) ξ = 0 :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [SpectralRKHS.toWeightedLp_ae_eq hk (f (ms k)).toSpectral,
          (f (ms k)).toSpectral.vanish_ae] with ξ hξ hv hk0
        rw [toWeightedLpIsometry_apply, hξ, SpectralRKHS.weightedFun_def, SpectralRKHS.fHat_def,
          hv hk0, zero_div]
    filter_upwards [hms_ae, hae_v] with ξ h1 h2 hk0
    have h0 : (fun k ↦ (toWeightedLpIsometry (hk := hk) (f (ms k)) : Dual → ℂ) ξ) =
        fun _ ↦ 0 := funext fun k ↦ h2 k hk0
    rw [h0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨u, hu⟩ := sys.exists_plancherelReal_eq_of_inv_ae_eq_star (mulSqrt ψ) hinv_symm
  have hvan : ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 → (sys.plancherelReal u : Dual → ℂ) ξ = 0 := by
    filter_upwards [(memLp_mulSqrt hk ψ).coeFn_toLp] with ξ hξ hk0
    rw [hu]
    change (mulSqrtFun ψ : Dual → ℂ) ξ = 0
    rw [hξ, hk0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
  have hdiv : Integrable (fun ξ ↦ ‖(sys.plancherelReal u : Dual → ℂ) ξ‖ ^ 2 / kHat ξ)
      sys.μDual := by
    have hψ_sq : Integrable (fun ξ ↦ ‖(ψ : Dual → ℂ) ξ‖ ^ 2) sys.μDual :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
    refine hψ_sq.congr ?_
    filter_upwards [(memLp_mulSqrt hk ψ).coeFn_toLp, hvan_ψ, hk.ae_nonneg] with ξ hξ hv hnn
    rw [Pi.zero_apply] at hnn
    rw [hu]
    change ‖(ψ : Dual → ℂ) ξ‖ ^ 2 = ‖(mulSqrtFun ψ : Dual → ℂ) ξ‖ ^ 2 / kHat ξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hnn]
    by_cases hk0 : kHat ξ = 0
    · simp [hk0, hv hk0]
    · rw [mul_div_cancel_left₀ _ hk0]
  let f₀ : StationaryRKHS hk := ⟨⟨u, hvan, hdiv⟩⟩
  have hf₀_w : toWeightedLpIsometry (hk := hk) f₀ = ψ := by
    ext1
    filter_upwards [SpectralRKHS.toWeightedLp_ae_eq hk f₀.toSpectral,
      (memLp_mulSqrt hk ψ).coeFn_toLp, hvan_ψ, hk.ae_nonneg] with ξ h1 h2 hv hnn
    rw [Pi.zero_apply] at hnn
    rw [toWeightedLpIsometry_apply, h1, SpectralRKHS.weightedFun_def, SpectralRKHS.fHat_def]
    change (sys.plancherelReal u : Dual → ℂ) ξ / (Real.sqrt (kHat ξ) : ℂ) = (ψ : Dual → ℂ) ξ
    rw [hu]
    change (mulSqrtFun ψ : Dual → ℂ) ξ / (Real.sqrt (kHat ξ) : ℂ) = (ψ : Dual → ℂ) ξ
    rw [h2]
    by_cases hk0 : kHat ξ = 0
    · rw [hk0, Real.sqrt_zero, Complex.ofReal_zero, div_zero, hv hk0]
    · have hpos : 0 < Real.sqrt (kHat ξ) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hk0))
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  refine ⟨f₀, ?_⟩
  simpa only [Metric.tendsto_nhds, dist_eq_norm, ← map_sub,
    toWeightedLpIsometry.norm_map, ← hf₀_w] using hψ_lim

/-- Bounded linear embedding `StationaryRKHS hk →L[ℝ] Lp ℝ 2 sys.μA` (`lem:RKHSProperties`). -/
def toLpCLM : StationaryRKHS hk →L[ℝ] Lp ℝ 2 sys.μA :=
  LinearMap.mkContinuous
    { toFun := toLp
      map_add' := toLp_add
      map_smul' := toLp_smul }
    (Real.sqrt ((eLpNormEssSup kHat sys.μDual).toReal))
    (fun f ↦ by
      change ‖f.toLp‖ ≤ _
      rw [norm_eq_toWeightedLp, toLp_def]
      exact SpectralRKHS.norm_toLp_le hk f.toSpectral)

@[simp]
theorem toLpCLM_apply (f : StationaryRKHS hk) : toLpCLM (hk := hk) f = f.toLp := by rfl

theorem norm_toLpCLM_le :
    ‖(toLpCLM (hk := hk) : StationaryRKHS hk →L[ℝ] Lp ℝ 2 sys.μA)‖ ≤
      Real.sqrt ((eLpNormEssSup kHat sys.μDual).toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Bounded linear embedding `StationaryRKHS hk →L[ℝ] BoundedContinuousFunction A ℝ`
(`lem:RKHSProperties`). -/
def evalBCFCLM :
    StationaryRKHS hk →L[ℝ] BoundedContinuousFunction A ℝ :=
  LinearMap.mkContinuous
    { toFun f := SpectralRKHS.evalBCF hk f.toSpectral
      map_add' f g := BoundedContinuousFunction.ext fun x ↦
        congrFun (SpectralRKHS.evalRep_add hk f.toSpectral g.toSpectral) x
      map_smul' c f := BoundedContinuousFunction.ext fun x ↦
        congrFun (SpectralRKHS.evalRep_smul hk c f.toSpectral) x }
    (Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual))
    (fun f ↦ by
      change ‖SpectralRKHS.evalBCF hk f.toSpectral‖ ≤ _
      rw [norm_eq_toWeightedLp, mul_comm]
      exact SpectralRKHS.norm_evalBCF_le hk f.toSpectral)

@[simp]
theorem evalBCFCLM_apply (f : StationaryRKHS hk) (x : A) :
    evalBCFCLM (hk := hk) f x = f.toSpectral.evalRep x := by
  change SpectralRKHS.evalBCF hk f.toSpectral x = f.toSpectral.evalRep x
  exact SpectralRKHS.evalBCF_apply hk f.toSpectral x

theorem toLp_ae_eq_evalBCF (f : StationaryRKHS hk) :
    (f.toLp : A → ℝ) =ᵐ[sys.μA] evalBCFCLM (hk := hk) f :=
  (SpectralRKHS.evalRep_ae_eq_toLp hk f.toSpectral).symm.trans
    (Filter.Eventually.of_forall fun x ↦ (evalBCFCLM_apply f x).symm)

/-- Continuous point evaluation `x ↦ f.evalRep x` on `StationaryRKHS hk`. -/
def evalCLM (x : A) : StationaryRKHS hk →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := f.toSpectral.evalRep x
      map_add' f g := congrFun (SpectralRKHS.evalRep_add hk f.toSpectral g.toSpectral) x
      map_smul' c f := congrFun (SpectralRKHS.evalRep_smul hk c f.toSpectral) x }
    (Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual))
    (fun f ↦ by
      change ‖f.toSpectral.evalRep x‖ ≤ _
      rw [norm_eq_toWeightedLp, mul_comm]
      exact SpectralRKHS.norm_evalRep_le hk f.toSpectral x)

@[simp]
theorem evalCLM_apply (x : A) (f : StationaryRKHS hk) :
    evalCLM (hk := hk) x f = f.toSpectral.evalRep x := by rfl

instance instRKHS : RKHS ℝ (StationaryRKHS hk) A ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦ evalCLM (hk := hk) x
  coeCLM_injective f g hfg :=
    ext_toSpectral (SpectralRKHS.evalRep_injective hk (funext fun x ↦ by
      have hx := congrFun hfg x
      simpa only [ContinuousLinearMap.pi_apply, evalCLM_apply] using hx))

@[simp]
theorem coe_apply (f : StationaryRKHS hk) (x : A) : f x = f.toSpectral.evalRep x := by rfl

theorem continuous_coe (f : StationaryRKHS hk) :
    Continuous (f : A → ℝ) := by
  have heq : (f : A → ℝ) = evalBCFCLM (hk := hk) f :=
    funext fun x ↦ (evalBCFCLM_apply f x).symm
  rw [heq]
  exact (evalBCFCLM (hk := hk) f).continuous

theorem norm_coe_le (f : StationaryRKHS hk) (x : A) :
    ‖f x‖ ≤ Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual) * ‖f‖ := by
  rw [coe_apply, norm_eq_toWeightedLp, mul_comm]
  exact SpectralRKHS.norm_evalRep_le hk f.toSpectral x

theorem integrable_fHat (f : StationaryRKHS hk) : Integrable f.fHat sys.μDual :=
  SpectralRKHS.integrable_fHat hk f.toSpectral

theorem integral_norm_fHat_le (f : StationaryRKHS hk) :
    ∫ ξ, ‖f.fHat ξ‖ ∂sys.μDual ≤ ‖f‖ * Real.sqrt (∫ ξ, kHat ξ ∂sys.μDual) := by
  rw [norm_eq_toWeightedLp]
  exact SpectralRKHS.integral_norm_fHat_le hk f.toSpectral

theorem toLp_ae_eq_coe (f : StationaryRKHS hk) : (f.toLp : A → ℝ) =ᵐ[sys.μA] f :=
  (SpectralRKHS.evalRep_ae_eq_toLp hk f.toSpectral).symm

private lemma memLp_kerHat (hk : IsStationaryKernel sys k kHat) (y : A) :
    MemLp (fun ξ ↦ (kHat ξ : ℂ) * star (pair y ξ : ℂ)) 2 sys.μDual := by
  have hm : AEStronglyMeasurable (fun ξ ↦ (kHat ξ : ℂ) * star (pair y ξ : ℂ)) sys.μDual :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hk.memLp_one.aestronglyMeasurable).mul
      (continuous_star.comp (sys.continuous_pair_right y)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine ((memLp_two_iff_integrable_sq hk.memLp_one.aestronglyMeasurable).mp
    hk.memLp_two_kHat).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_mul, norm_star, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma kerHat_inv_ae_eq_star (hk : IsStationaryKernel sys k kHat) (y : A) :
    (fun ξ ↦ ((memLp_kerHat hk y).toLp _ : Dual → ℂ) ξ⁻¹) =ᵐ[sys.μDual]
      fun ξ ↦ star (((memLp_kerHat hk y).toLp _ : Dual → ℂ) ξ) := by
  let _ := sys.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  have hinv_toLp :=
    (memLp_kerHat hk y).coeFn_toLp.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hinv_toLp, (memLp_kerHat hk y).coeFn_toLp, hk.ae_inv] with ξ h1 h2 hkinv
  dsimp only [Function.comp_def] at h1
  have hp : (pair y ξ⁻¹ : ℂ) = star (pair y ξ : ℂ) := by
    rw [sys.pair_inv_right, Circle.coe_inv_eq_conj, RCLike.star_def]
  rw [h1, h2, hkinv, hp, star_star, RCLike.star_def, map_mul, Complex.conj_ofReal,
    ← RCLike.star_def, star_star]

/-- Explicit reproducing kernel vector `K_y ∈ StationaryRKHS hk` with Fourier transform
`ξ ↦ kHat ξ * star (pair y ξ : ℂ)`. -/
def kerVec (y : A) : StationaryRKHS hk := by
  let φ : Dual → ℂ := fun ξ ↦ (kHat ξ : ℂ) * star (pair y ξ : ℂ)
  let hφ2 := memLp_kerHat hk y
  let hφ_inv := kerHat_inv_ae_eq_star hk y
  let u := Classical.choose (sys.exists_plancherelReal_eq_of_inv_ae_eq_star (hφ2.toLp φ) hφ_inv)
  have hu : sys.plancherelReal u = hφ2.toLp φ :=
    Classical.choose_spec (sys.exists_plancherelReal_eq_of_inv_ae_eq_star (hφ2.toLp φ) hφ_inv)
  have hvan : ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 → (sys.plancherelReal u : Dual → ℂ) ξ = 0 := by
    filter_upwards [hφ2.coeFn_toLp] with ξ hξ hk0
    rw [hu, hξ]
    simp [hk0]
  have hdiv : Integrable (fun ξ ↦ ‖(sys.plancherelReal u : Dual → ℂ) ξ‖ ^ 2 / kHat ξ)
      sys.μDual := by
    refine hk.integrable_kHat.congr ?_
    filter_upwards [hφ2.coeFn_toLp, hk.ae_nonneg] with ξ hξ hnn
    rw [Pi.zero_apply] at hnn
    rw [hu, hξ, norm_mul, norm_star, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hnn, sq]
    by_cases hk0 : kHat ξ = 0
    · simp [hk0]
    · rw [mul_div_cancel_right₀ _ hk0]
  exact ⟨⟨u, hvan, hdiv⟩⟩

theorem kerVec_fHat_ae (y : A) :
    (kerVec (hk := hk) y).fHat =ᵐ[sys.μDual]
      fun ξ ↦ (kHat ξ : ℂ) * star (pair y ξ : ℂ) := by
  let φ : Dual → ℂ := fun ξ ↦ (kHat ξ : ℂ) * star (pair y ξ : ℂ)
  let hφ2 := memLp_kerHat hk y
  let hφ_inv := kerHat_inv_ae_eq_star hk y
  have hu : sys.plancherelReal (kerVec (hk := hk) y).toLp = hφ2.toLp φ :=
    Classical.choose_spec (sys.exists_plancherelReal_eq_of_inv_ae_eq_star (hφ2.toLp φ) hφ_inv)
  rw [fHat_def, SpectralRKHS.fHat_def, ← toLp_def, hu]
  exact hφ2.coeFn_toLp

theorem inner_kerVec (y : A) (f : StationaryRKHS hk) :
    ⟪kerVec (hk := hk) y, f⟫_ℝ = f y := by
  rw [inner_def, MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
  have hae : (fun ξ ↦ RCLike.re ⟪(SpectralRKHS.toWeightedLp hk (kerVec (hk := hk) y).toSpectral :
      Dual → ℂ) ξ, (SpectralRKHS.toWeightedLp hk f.toSpectral : Dual → ℂ) ξ⟫_ℂ) =ᵐ[sys.μDual]
      fun ξ ↦ RCLike.re (f.fHat ξ * (pair y ξ : ℂ)) := by
    filter_upwards [SpectralRKHS.toWeightedLp_ae_eq hk (kerVec (hk := hk) y).toSpectral,
      SpectralRKHS.toWeightedLp_ae_eq hk f.toSpectral, kerVec_fHat_ae (hk := hk) y,
      f.toSpectral.vanish_ae, hk.ae_nonneg] with ξ h1 h2 hker hvan hnn
    rw [Pi.zero_apply] at hnn
    congr 1
    rw [h1, h2, RCLike.inner_apply', SpectralRKHS.weightedFun_def, SpectralRKHS.weightedFun_def,
      ← fHat_def, ← fHat_def, hker]
    by_cases hk0 : kHat ξ = 0
    · rw [fHat_def, SpectralRKHS.fHat_def, hk0, Complex.ofReal_zero, zero_mul, zero_div, map_zero,
        zero_mul, hvan hk0, zero_mul]
    · have hsq : (Real.sqrt (kHat ξ) : ℂ) * (Real.sqrt (kHat ξ) : ℂ) = (kHat ξ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      have hc : (kHat ξ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_of_le_of_ne hnn (Ne.symm hk0)).ne'
      rw [map_div₀, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
        ← RCLike.star_def, star_star, div_mul_div_comm, hsq, mul_assoc ((kHat ξ : ℂ)),
        mul_div_cancel_left₀ _ hc, mul_comm (pair y ξ : ℂ)]
  rw [integral_congr_ae hae]
  have hm : AEStronglyMeasurable (fun ξ ↦ f.fHat ξ * (pair y ξ : ℂ)) sys.μDual :=
    ((Lp.aestronglyMeasurable _).congr
      (Filter.Eventually.of_forall fun ξ ↦ by rw [fHat_def, SpectralRKHS.fHat_def])).mul
      (sys.continuous_pair_right y).aestronglyMeasurable
  have hint : Integrable (fun ξ ↦ f.fHat ξ * (pair y ξ : ℂ)) sys.μDual :=
    (integrable_fHat f).norm.mono' hm
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  rw [integral_re hint, RCLike.re_to_complex, coe_apply, SpectralRKHS.evalRep_def,
    SpectralRKHS.evalRepComplex_def, fHat_def]

theorem kerFun_one_eq_kerVec (y : A) :
    RKHS.kerFun (StationaryRKHS hk) y 1 = kerVec (hk := hk) y := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, inner_kerVec]

/-- Exact reproducing kernel identification `RKHS.kernel (StationaryRKHS hk) x y 1 = k x y`. -/
@[simp]
theorem kernel_one_eq (x y : A) :
    RKHS.kernel (StationaryRKHS hk) x y 1 = k x y := by
  rw [← RKHS.kerFun_apply, kerFun_one_eq_kerVec, coe_apply, SpectralRKHS.evalRep_def,
    SpectralRKHS.evalRepComplex_def, ← fHat_def]
  have hae : (fun ξ ↦ (kerVec (hk := hk) y).fHat ξ * (pair x ξ : ℂ)) =ᵐ[sys.μDual]
      fun ξ ↦ (kHat ξ : ℂ) * (pair (x - y) ξ : ℂ) := by
    filter_upwards [kerVec_fHat_ae (hk := hk) y] with ξ hξ
    rw [hξ, mul_assoc]
    congr 1
    have h1 : (pair (x - y) ξ : ℂ) = (pair x ξ : ℂ) * star (pair y ξ : ℂ) := by
      rw [sub_eq_add_neg, sys.pair_add_left, sys.pair_neg_left, Circle.coe_mul,
        Circle.coe_inv_eq_conj, RCLike.star_def]
    rw [h1, mul_comm]
  rw [integral_congr_ae hae, ← hk.integral_eq x y, Complex.ofReal_re]

/-- Any reproducing kernel Hilbert space `H` over `ℝ` on `A` with kernel `k` is canonically
linearly isometric (preserving pointwise functions) to `StationaryRKHS hk`. -/
theorem exists_linearIsometryEquiv_of_rkhs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H A ℝ]
    (hker : ∀ x y : A, RKHS.kernel H x y 1 = k x y) :
    ∃ U : H ≃ₗᵢ[ℝ] StationaryRKHS hk, ∀ (f : H) (x : A), U f x = f x := by
  refine (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℝ) (X := A) (V := ℝ)
    (H₁ := H) (H₂ := StationaryRKHS hk)).mpr ?_
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun r ↦ ?_
  have hr₁ : RKHS.kernel H x y r = r * RKHS.kernel H x y 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul (RKHS.kernel H x y) r (1 : ℝ)
  have hr₂ : RKHS.kernel (StationaryRKHS hk) x y r = r * RKHS.kernel (StationaryRKHS hk) x y 1 := by
    simpa only [smul_eq_mul, mul_one] using
      map_smul (RKHS.kernel (StationaryRKHS hk) x y) r (1 : ℝ)
  rw [hr₁, hr₂, hker x y, kernel_one_eq]

open scoped ComplexOrder in
/-- **Steinwart feature-map and `L²(k̂)` norm characterization (`lem:Scalarproduct`, `prelim.tex`
§2.2)**: for any Hilbert space `(H₀, Φ₀)` realizing `k(x, y) = ⟪Φ₀ x, Φ₀ y⟫`, a function `g : A → ℝ`
belongs to `{x ↦ ⟪w, Φ₀ x⟫ | w ∈ H₀}` if and only if it is represented by some
`f : StationaryRKHS hk`, and in that case `‖f‖` equals `inf {‖w‖_{H₀} | ∀ x, ⟪w, Φ₀ x⟫ = g x}`. -/
theorem exists_eq_and_norm_eq_sInf_of_featureMap {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] (Φ₀ : A → H₀)
    (hΦ₀ : ∀ x y : A, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) :
    (∀ g : A → ℝ, (∃ w : H₀, ∀ x, g x = ⟪w, Φ₀ x⟫_ℝ) ↔
      ∃ f : StationaryRKHS hk, ∀ x, f x = g x) ∧
    (∀ (f : StationaryRKHS hk) (g : A → ℝ), (∀ x, f x = g x) →
      ‖f‖ = sInf {r : ℝ | ∃ w : H₀, (∀ x, ⟪w, Φ₀ x⟫_ℝ = g x) ∧ r = ‖w‖}) := by
  have hsymm (x y : A) : k y x = k x y := by rw [← hΦ₀ y x, ← hΦ₀ x y, real_inner_comm]
  have hinner_ker (x y : A) :
      ⟪RKHS.kerFun (StationaryRKHS hk) x 1, RKHS.kerFun (StationaryRKHS hk) y 1⟫_ℝ = k x y := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, RKHS.kerFun_apply,
      kernel_one_eq]
  let E₀ : (A →₀ ℝ) →ₗ[ℝ] StationaryRKHS hk :=
    Finsupp.lsum ℝ fun x ↦ (RKHS.kerFun (StationaryRKHS hk) x).toLinearMap
  let F₀ : (A →₀ ℝ) →ₗ[ℝ] H₀ :=
    Finsupp.lsum ℝ fun x ↦ LinearMap.toSpanSingleton ℝ H₀ (Φ₀ x)
  have hnorm_E₀ (vv : A →₀ ℝ) :
      ‖E₀ vv‖ ^ 2 = vv.sum fun x r ↦ vv.sum fun y s ↦ r * s * k x y := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [E₀, Finsupp.lsum_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      ContinuousLinearMap.coe_coe]
    refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun y _ ↦ ?_
    have hsm : (RKHS.kerFun (StationaryRKHS hk) x) (vv x) =
        vv x • RKHS.kerFun (StationaryRKHS hk) x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (RKHS.kerFun (StationaryRKHS hk) x).map_smul (vv x) (1 : ℝ)
    have hsm' : (RKHS.kerFun (StationaryRKHS hk) y) (vv y) =
        vv y • RKHS.kerFun (StationaryRKHS hk) y 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (RKHS.kerFun (StationaryRKHS hk) y).map_smul (vv y) (1 : ℝ)
    rw [hsm, hsm', inner_smul_left, inner_smul_right, conj_trivial, hinner_ker, hsymm y x]
    ring
  have hnorm_F₀ (vv : A →₀ ℝ) :
      ‖F₀ vv‖ ^ 2 = vv.sum fun x r ↦ vv.sum fun y s ↦ r * s * k x y := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [F₀, Finsupp.lsum_apply, LinearMap.toSpanSingleton_apply, Finsupp.sum_inner,
      Finsupp.inner_sum]
    refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun y _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial, hΦ₀, hsymm y x]
    ring
  have hnorm_eq (vv : A →₀ ℝ) : ‖F₀ vv‖ = ‖E₀ vv‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hnorm_F₀ vv).trans (hnorm_E₀ vv).symm)
  let V : Submodule ℝ (StationaryRKHS hk) := LinearMap.range E₀
  have hdense : DenseRange V.subtype := by
    have hd : Dense {x : StationaryRKHS hk | x ∈ V} := by
      change Dense (V : Set (StationaryRKHS hk))
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      have hsub : Submodule.span ℝ
          {RKHS.kerFun (StationaryRKHS hk) x v | (x : A) (v : ℝ)} ≤ V := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, v, rfl⟩
        exact ⟨Finsupp.single x v, by simp [E₀]⟩
      exact top_unique ((RKHS.kerFun_dense (StationaryRKHS hk)).symm ▸
        Submodule.topologicalClosure_mono hsub)
    rw [Submodule.coe_subtype]
    exact denseRange_subtype_val.mpr hd
  let S : V →ₗ[ℝ] H₀ :=
    { toFun z := F₀ (Classical.choose z.2)
      map_add' z₁ z₂ := by
        have hker : E₀ (Classical.choose (z₁ + z₂).2 - (Classical.choose z₁.2 +
            Classical.choose z₂.2)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (z₁ + z₂).2, Classical.choose_spec z₁.2,
            Classical.choose_spec z₂.2]
          exact sub_self _
        have hfn : ‖F₀ (Classical.choose (z₁ + z₂).2 - (Classical.choose z₁.2 +
            Classical.choose z₂.2))‖ = 0 := by
          rw [hnorm_eq, hker, norm_zero]
        rw [norm_eq_zero, map_sub, map_add, sub_eq_zero] at hfn
        exact hfn
      map_smul' c z := by
        have hker : E₀ (Classical.choose (c • z).2 - c • Classical.choose z.2) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (c • z).2, Classical.choose_spec z.2]
          exact sub_self _
        have hfn : ‖F₀ (Classical.choose (c • z).2 - c • Classical.choose z.2)‖ = 0 := by
          rw [hnorm_eq, hker, norm_zero]
        rw [norm_eq_zero, map_sub, map_smul, sub_eq_zero] at hfn
        exact hfn }
  have hS_norm (z : V) : ‖S z‖ = ‖V.subtype z‖ := by
    calc ‖S z‖ = ‖F₀ (Classical.choose z.2)‖ := rfl
      _ = ‖E₀ (Classical.choose z.2)‖ := hnorm_eq _
      _ = ‖V.subtype z‖ := congrArg norm (Classical.choose_spec z.2)
  let T : StationaryRKHS hk →ₗᵢ[ℝ] H₀ := S.extendOfIsometry hdense hS_norm
  have hT_ker (x : A) : T (RKHS.kerFun (StationaryRKHS hk) x 1) = Φ₀ x := by
    have hmem : RKHS.kerFun (StationaryRKHS hk) x 1 ∈ V :=
      ⟨Finsupp.single x 1, by simp [E₀]⟩
    let z : V := ⟨RKHS.kerFun (StationaryRKHS hk) x 1, hmem⟩
    have hT_eq : T (V.subtype z) = S z := S.extendOfIsometry_eq hdense hS_norm z
    have hker : E₀ (Classical.choose z.2 - Finsupp.single x 1) = 0 := by
      rw [map_sub, Classical.choose_spec z.2]
      simp [E₀, z]
    have hfn : ‖F₀ (Classical.choose z.2 - Finsupp.single x 1)‖ = 0 := by
      rw [hnorm_eq, hker, norm_zero]
    rw [norm_eq_zero, map_sub, sub_eq_zero] at hfn
    calc T (RKHS.kerFun (StationaryRKHS hk) x 1) = S z := hT_eq
      _ = F₀ (Finsupp.single x 1) := hfn
      _ = Φ₀ x := by simp [F₀]
  have h_fwd (w : H₀) (g : A → ℝ) (hw : ∀ x, g x = ⟪w, Φ₀ x⟫_ℝ) :
      ∃ f : StationaryRKHS hk, (∀ x, f x = g x) ∧ ‖f‖ ≤ ‖w‖ := by
    refine (RKHS.exists_coe_eq_and_norm_le_iff_posSemidef (𝕜 := ℝ) (X := A) (V := ℝ)
      (H := StationaryRKHS hk) (norm_nonneg w)).mpr ?_
    refine (RKHS.posSemidef_iff_re_sum_kernel').mpr ⟨?_, fun vv ↦ ?_⟩
    · exact ((RKHS.isHermitian_kernel (StationaryRKHS hk)).smul
        (IsSelfAdjoint.of_nonneg (sq_nonneg ‖w‖))).sub
        (RKHS.posSemidef_outerKernel ℝ g).isHermitian
    · have h1 : vv.sum (fun x r ↦ vv.sum fun y s ↦
          ⟪(((RCLike.ofReal (K := ℝ) ‖w‖) ^ 2 • RKHS.kernel (StationaryRKHS hk) -
            RKHS.outerKernel ℝ g) y x) r, s⟫_ℝ) =
          ‖w‖ ^ 2 * ‖F₀ vv‖ ^ 2 - ⟪w, F₀ vv⟫_ℝ ^ 2 := by
        simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.sub_apply, Matrix.smul_apply,
          FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, inner_sub_left,
          inner_smul_left, conj_trivial]
        have hsum1 : (vv.sum fun x r ↦ vv.sum fun y s ↦
            ‖w‖ ^ 2 * ⟪RKHS.kernel (StationaryRKHS hk) y x r, s⟫_ℝ -
            ⟪RKHS.outerKernel ℝ g y x r, s⟫_ℝ) =
            ‖w‖ ^ 2 * (vv.sum fun x r ↦ vv.sum fun y s ↦
              ⟪RKHS.kernel (StationaryRKHS hk) y x r, s⟫_ℝ) -
            (vv.sum fun x r ↦ vv.sum fun y s ↦ ⟪RKHS.outerKernel ℝ g y x r, s⟫_ℝ) := by
          simp only [Finsupp.sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum1]
        have hA : (vv.sum fun x r ↦ vv.sum fun y s ↦
            ⟪RKHS.kernel (StationaryRKHS hk) y x r, s⟫_ℝ) = ‖F₀ vv‖ ^ 2 := by
          rw [hnorm_F₀]
          refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun y _ ↦ ?_
          have hr : RKHS.kernel (StationaryRKHS hk) y x (vv x) =
              vv x • RKHS.kernel (StationaryRKHS hk) y x 1 := by
            simpa only [smul_eq_mul, mul_one] using
              (RKHS.kernel (StationaryRKHS hk) y x).map_smul (vv x) (1 : ℝ)
          rw [hr, inner_smul_left, RCLike.inner_apply, conj_trivial, conj_trivial, kernel_one_eq,
            hsymm y x]
          ring
        have hB : (vv.sum fun x r ↦ vv.sum fun y s ↦
            ⟪RKHS.outerKernel ℝ g y x r, s⟫_ℝ) = ⟪w, F₀ vv⟫_ℝ ^ 2 := by
          simp only [F₀, Finsupp.lsum_apply, LinearMap.toSpanSingleton_apply, inner_sum,
            inner_smul_right, sq, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [RKHS.outerKernel_inner, RCLike.inner_apply, RCLike.inner_apply, conj_trivial,
            conj_trivial, conj_trivial, ← hw x, ← hw y]
          ring
        rw [hA, hB]
      rw [RCLike.re_to_real, h1, sub_nonneg]
      have hcs := abs_real_inner_le_norm w (F₀ vv)
      have hsq :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg w) (norm_nonneg (F₀ vv)))).mpr hcs
      simpa only [sq_abs, mul_pow] using hsq
  have h_rev (f : StationaryRKHS hk) :
      ∃ w : H₀, (∀ x, ⟪w, Φ₀ x⟫_ℝ = f x) ∧ ‖w‖ = ‖f‖ := by
    refine ⟨T f, fun x ↦ ?_, T.norm_map f⟩
    rw [← hT_ker x, T.inner_map_map, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
  refine ⟨fun g ↦ ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩, fun f g hfg ↦ ?_⟩
  · obtain ⟨f, hf, _⟩ := h_fwd w g hw
    exact ⟨f, hf⟩
  · obtain ⟨w, hw, _⟩ := h_rev f
    exact ⟨w, fun x ↦ (hf x).symm.trans (hw x).symm⟩
  · obtain ⟨w₀, hw₀, hw₀_norm⟩ := h_rev f
    have hmem : ‖f‖ ∈ {r : ℝ | ∃ w : H₀, (∀ x, ⟪w, Φ₀ x⟫_ℝ = g x) ∧ r = ‖w‖} :=
      ⟨w₀, fun x ↦ (hw₀ x).trans (hfg x), hw₀_norm.symm⟩
    refine le_antisymm ?_ (csInf_le ⟨0, by rintro r ⟨w, _, rfl⟩; exact norm_nonneg w⟩ hmem)
    refine le_csInf ⟨‖f‖, hmem⟩ ?_
    rintro r ⟨w, hw, rfl⟩
    obtain ⟨f', hf', hle⟩ := h_fwd w g (fun x ↦ (hw x).symm)
    rwa [show f' = f from RKHS.ext fun x ↦ (hf' x).trans (hfg x).symm] at hle

end StationaryRKHS

end SpectralEmbeddings

end Papers.arxiv_2608_04853
