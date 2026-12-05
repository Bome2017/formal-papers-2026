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

public import Papers.arxiv_2606_31113.ForwardProblem

import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Spectral Remainder Estimates and Fractional Differentiation for Evolution Solutions

Develops the spectral remainder decompositions $R_{p, \alpha}$ and $S_{p, \alpha}$ and the
fractional differentiation / $H_\gamma$ regularity theory for scalar-product observations
$t \mapsto \langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}}$ of the forward evolution
solution `fractionalEvolutionSol` for $0 < \alpha < 2$.

## Main declarations

- `Papers.«arxiv-2606.31113».remOrderOne`, `Papers.«arxiv-2606.31113».remOrderOne_def`,
  `Papers.«arxiv-2606.31113».remOrderOne_zero`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderOne_of_memLp_top`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderOne`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderOne_ae`,
  `Papers.«arxiv-2606.31113».norm_remOrderOne_le`,
  `Papers.«arxiv-2606.31113».norm_remOrderOne_le_of_memLp_top`: first-order spectral remainder
  $R_{p, \alpha}$, exact decomposition of $\langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}}$,
  and uniform $O(t^{2\alpha})$ bound.
- `Papers.«arxiv-2606.31113».eLpNorm_rlDeriv_remOrderOne_le`,
  `Papers.«arxiv-2606.31113».memRLSobolev_remOrderOne`,
  `Papers.«arxiv-2606.31113».rlDeriv_remOrderOne_ae`,
  `Papers.«arxiv-2606.31113».eLpNorm_rlDeriv_remOrderOne_le_of_memLp_top`,
  `Papers.«arxiv-2606.31113».norm_tsum_rpow_mul_mittagLeffler_inner_le`,
  `Papers.«arxiv-2606.31113».memRLSobolev_inner_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».rlDeriv_inner_fractionalEvolutionSol_ae`,
  `Papers.«arxiv-2606.31113».rlDeriv_self_inner_fractionalEvolutionSol_ae`: fractional
  differentiation and $H_\gamma$ regularity of $\langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}}$
  and $R_{p, \alpha}$ for $0 < \alpha < 2$.
- `Papers.«arxiv-2606.31113».remOrderTwo`, `Papers.«arxiv-2606.31113».remOrderTwo_def`,
  `Papers.«arxiv-2606.31113».remOrderTwo_zero`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderTwo_of_memLp_top`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderTwo`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderTwo_ae`,
  `Papers.«arxiv-2606.31113».norm_remOrderTwo_le`,
  `Papers.«arxiv-2606.31113».norm_remOrderTwo_le_of_memLp_top`: second-order spectral remainder
  $S_{p, \alpha}$ and uniform $O(t^{3\alpha})$ bound for $\psi \in \mathcal{D}(A^2)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, Section `\ref{sec2}`):
- `\ref{lem31}`, `\eqref{R}` (lines 545--557): `Papers.«arxiv-2606.31113».remOrderOne`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderOne`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderOne_ae`,
  `Papers.«arxiv-2606.31113».norm_remOrderOne_le`,
  `Papers.«arxiv-2606.31113».norm_remOrderOne_le_of_memLp_top`.
- `\ref{lem3}` (lines 592--611, generalized from $0 < \gamma \le \alpha < 1$ to $0 < \alpha < 2$):
  `Papers.«arxiv-2606.31113».rlDeriv_inner_fractionalEvolutionSol_ae`,
  `Papers.«arxiv-2606.31113».rlDeriv_self_inner_fractionalEvolutionSol_ae`,
  `Papers.«arxiv-2606.31113».norm_tsum_rpow_mul_mittagLeffler_inner_le`,
  `Papers.«arxiv-2606.31113».eLpNorm_rlDeriv_remOrderOne_le`,
  `Papers.«arxiv-2606.31113».eLpNorm_rlDeriv_remOrderOne_le_of_memLp_top` (with the $\gamma =
  \alpha$ endpoint stated separately in `rlDeriv_self_inner_fractionalEvolutionSol_ae` to avoid
  Mathlib's totalized `riemannLiouvilleIntegral 0 = 0`).
- `\ref{lem311}`, `\eqref{S}` (lines 669--703): `Papers.«arxiv-2606.31113».remOrderTwo`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderTwo`,
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_eq_add_remOrderTwo_ae`,
  `Papers.«arxiv-2606.31113».norm_remOrderTwo_le`,
  `Papers.«arxiv-2606.31113».norm_remOrderTwo_le_of_memLp_top`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### Shared $L^2$ Series and Essential-Bound Helpers -/

section SharedHelpers

private lemma eLpNorm_tsum_le_of_bound {𝕜 : Type*} [RCLike 𝕜] {T : ℝ}
    {d : ℕ → ℝ → 𝕜} {p : ℝ → 𝕜} {b : ℕ → ℝ}
    (hd_mem : ∀ n, MemLp (d n) 2 (volume.restrict (Ioo 0 T)))
    (hb_nn : ∀ n, 0 ≤ b n) (hb_sum : Summable b)
    (hd_le : ∀ n, eLpNorm (d n) 2 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (b n) * eLpNorm p 2 (volume.restrict (Ioo 0 T)))
    (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    let μ := volume.restrict (Ioo 0 T)
    let D : ℝ → 𝕜 := fun t ↦ ∑' n : ℕ, d n t
    let S : ℕ → ℝ → 𝕜 := fun N t ↦ ∑ n ∈ Finset.range N, d n t
    MemLp D 2 μ ∧ (∀ᵐ t ∂μ, HasSum (fun n ↦ d n t) (D t)) ∧
      eLpNorm D 2 μ ≤ ENNReal.ofReal (∑' n : ℕ, b n) * eLpNorm p 2 μ ∧
      Tendsto (fun N ↦ eLpNorm (S N - D) 2 μ) atTop (𝓝 0) := by
  intro μ D S
  let f_lp : ℕ → Lp 𝕜 2 μ := fun n ↦ (hd_mem n).toLp (d n)
  have hnorm_le : ∀ n : ℕ, ‖f_lp n‖ ≤ b n * (eLpNorm p 2 μ).toReal := fun n ↦ by
    have h1 : ‖f_lp n‖ = (eLpNorm (d n) 2 μ).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hd_mem n).coeFn_toLp]
    rw [h1]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_lt_top.ne) (hd_le n)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb_nn n)] at hto
  have hf_norm_sum : Summable (fun n ↦ ‖f_lp n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
      (hb_sum.mul_right (eLpNorm p 2 μ).toReal)
  have hf_sum : Summable f_lp := hf_norm_sum.of_norm
  let D_lp : Lp 𝕜 2 μ := ∑' n : ℕ, f_lp n
  have hD_hasSum : HasSum f_lp D_lp := hf_sum.hasSum
  have hae_enorm : ∀ᵐ t ∂μ, ∑' n : ℕ, ‖d n t‖ₑ < ⊤ := by
    have hm : ∀ n : ℕ, AEMeasurable (fun t ↦ ‖d n t‖ₑ) μ := fun n ↦
      (hd_mem n).aestronglyMeasurable.eNorm
    have htsum_eLp : eLpNorm (fun t ↦ ∑' n : ℕ, ‖d n t‖ₑ) 2 μ ≤
        ENNReal.ofReal (∑' n : ℕ, b n) * eLpNorm p 2 μ := by
      have h_le : eLpNorm (fun t ↦ ∑' n : ℕ, ‖d n t‖ₑ) 2 μ ≤
          ∑' n : ℕ, eLpNorm (d n) 2 μ := by
        refine (TauCeti.eLpNorm_ennreal_le_of_ae_tendsto (u := atTop)
          (fun N ↦ (Finset.range N).aemeasurable_fun_sum fun n _ ↦ hm n)
          (Eventually.of_forall fun t ↦ ENNReal.tendsto_nat_tsum fun n ↦ ‖d n t‖ₑ)
          ((Eventually.of_forall fun N ↦ ?_).frequently))
        have hsum_eq : (fun t ↦ ∑ n ∈ Finset.range N, ‖d n t‖ₑ) =
            ∑ n ∈ Finset.range N, fun t ↦ ‖d n t‖ₑ := by ext t; simp
        rw [hsum_eq]
        refine (eLpNorm_sum_le one_le_two).trans ?_
        have hterm : ∀ n, eLpNorm (fun t ↦ ‖d n t‖ₑ) 2 μ = eLpNorm (d n) 2 μ := fun n ↦
          eLpNorm_eNorm (d n) (hd_mem n).aestronglyMeasurable
        simp_rw [hterm]
        exact sum_le_tsum (Finset.range N)
      refine h_le.trans ?_
      calc ∑' n : ℕ, eLpNorm (d n) 2 μ
          ≤ ∑' n : ℕ, ENNReal.ofReal (b n) * eLpNorm p 2 μ := tsum_le_tsum hd_le
        _ = (∑' n : ℕ, ENNReal.ofReal (b n)) * eLpNorm p 2 μ := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (∑' n : ℕ, b n) * eLpNorm p 2 μ := by
            rw [ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum]
    exact TauCeti.ae_lt_top_of_eLpNorm_ne_top two_ne_zero
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_lt_top.ne)
        htsum_eLp)
  have hae_hasSum_d : ∀ᵐ t ∂μ, HasSum (fun n ↦ d n t) (D t) := by
    filter_upwards [hae_enorm] with t ht
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖d n t‖) := by
      have hC : 0 ≤ (∑' n : ℕ, ENNReal.ofReal ‖d n t‖).toReal := ENNReal.toReal_nonneg
      refine summable_of_sum_le (c := (∑' n : ℕ, ENNReal.ofReal ‖d n t‖).toReal)
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_
      have hs_le : ENNReal.ofReal (∑ n ∈ s, ‖d n t‖) ≤ ∑' n : ℕ, ENNReal.ofReal ‖d n t‖ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact sum_le_tsum s
      have hne : ∑' n : ℕ, ENNReal.ofReal ‖d n t‖ ≠ ⊤ := by
        refine ne_of_lt (lt_of_eq_of_lt ?_ ht)
        congr 1 with n; exact ofReal_norm (d n t)
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hs_le.trans_eq (ENNReal.ofReal_toReal hne).symm)
    exact hnorm_sum.of_norm.hasSum
  have hae_hasSum_lp : ∀ᵐ t ∂μ, HasSum (fun n ↦ f_lp n t) (D t) := by
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, (⇑(f_lp n) : ℝ → 𝕜) t = d n t :=
      ae_all_iff.mpr fun n ↦ (hd_mem n).coeFn_toLp
    filter_upwards [hall, hae_hasSum_d] with t ht1 ht2
    exact ht2.congr_fun fun n ↦ ht1 n
  have hDD : (D_lp : ℝ → 𝕜) =ᵐ[μ] D :=
    MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum hD_hasSum hae_hasSum_lp
  have hD_mem : MemLp D 2 μ := (Lp.memLp D_lp).ae_eq hDD
  have hD_eLp : eLpNorm D 2 μ ≤ ENNReal.ofReal (∑' n : ℕ, b n) * eLpNorm p 2 μ := by
    have hD_norm : ‖D_lp‖ ≤ (∑' n : ℕ, b n) * (eLpNorm p 2 μ).toReal := by
      calc ‖D_lp‖ ≤ ∑' n : ℕ, ‖f_lp n‖ := norm_tsum_le_tsum_norm hf_norm_sum
        _ ≤ ∑' n : ℕ, b n * (eLpNorm p 2 μ).toReal :=
            hf_norm_sum.tsum_le_tsum hnorm_le (hb_sum.mul_right _)
        _ = (∑' n : ℕ, b n) * (eLpNorm p 2 μ).toReal := tsum_mul_right
    have h1 : eLpNorm D 2 μ = ENNReal.ofReal ‖D_lp‖ := by
      rw [← eLpNorm_congr_ae hDD, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [h1]
    calc ENNReal.ofReal ‖D_lp‖
        ≤ ENNReal.ofReal ((∑' n : ℕ, b n) * (eLpNorm p 2 μ).toReal) :=
          ENNReal.ofReal_le_ofReal hD_norm
      _ = ENNReal.ofReal (∑' n : ℕ, b n) * ENNReal.ofReal (eLpNorm p 2 μ).toReal :=
          ENNReal.ofReal_mul (tsum_nonneg hb_nn)
      _ = ENNReal.ofReal (∑' n : ℕ, b n) * eLpNorm p 2 μ := by
          rw [ENNReal.ofReal_toReal hp.eLpNorm_lt_top.ne]
  refine ⟨hD_mem, hae_hasSum_d, hD_eLp, ?_⟩
  have h_eLp_eq : ∀ N : ℕ, eLpNorm (S N - D) 2 μ =
      ENNReal.ofReal ‖∑ n ∈ Finset.range N, f_lp n - D_lp‖ := fun N ↦ by
    have hcoe_sub : (⇑(∑ n ∈ Finset.range N, f_lp n - D_lp) : ℝ → 𝕜) =ᵐ[μ] S N - D := by
      have h1 := Lp.coeFn_sub (∑ n ∈ Finset.range N, f_lp n) D_lp
      have h2 := Lp.coeFn_finsetSum (Finset.range N) f_lp
      have h3 : ∀ᵐ t ∂μ, ∀ n : ℕ, (⇑(f_lp n) : ℝ → 𝕜) t = d n t :=
        ae_all_iff.mpr fun n ↦ (hd_mem n).coeFn_toLp
      filter_upwards [h1, h2, h3, hDD] with t ht1 ht2 ht3 ht4
      simp only [Pi.sub_apply, Finset.sum_apply, S] at ht1 ht2 ⊢
      rw [ht1, ht2, ht4]
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ ht3 n
    rw [← eLpNorm_congr_ae hcoe_sub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  simp_rw [h_eLp_eq]
  have htend_lp : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, f_lp n - D_lp‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hD_hasSum.tendsto_sum_nat
  have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_lp
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp

private lemma ae_bound_of_memLp_top_Ioo {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {p : ℝ → E} (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T))) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖p s‖ ≤ (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal := by
  have h_ess := eNorm_ae_le_eLpNormEssSup p (volume.restrict (Ioo 0 T))
  rw [← eLpNorm_exponent_top hp.aestronglyMeasurable] at h_ess
  filter_upwards [h_ess] with s hs
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hp.eLpNorm_lt_top.ne hs

private lemma memLp_two_of_memLp_top_Ioo {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) {p : ℝ → E} (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T))) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) ∧
      eLpNorm p 2 (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (Real.sqrt T) * eLpNorm p ⊤ (volume.restrict (Ioo 0 T)) := by
  let μ := volume.restrict (Ioo 0 T)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := p) (μ := μ)
    (p := 2) (q := ⊤) le_top hp.aestronglyMeasurable
  have hμ : μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt T) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat,
      ENNReal.toReal_top, _root_.div_zero, sub_zero, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hT (by positivity), one_div]
  rw [hμ, mul_comm] at h1
  refine ⟨h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top), h1⟩

private lemma causalConv_integrableOn_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {g : ℝ → ℝ} {p : ℝ → E}
    (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hg : IntegrableOn g (Ioo 0 t)) :
    IntegrableOn (fun s ↦ g (t - s) • p s) (Ioo 0 t) := by
  have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun s ↦ t - s)
      (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
    simpa only [hpre] using
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
        (s := Ioo 0 t) measurableSet_Ioo
  have hg_rev : IntegrableOn (fun s ↦ g (t - s)) (Ioo 0 t) :=
    hmp.integrable_comp_of_integrable hg
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Ioo 0 t)) :=
    hp.aestronglyMeasurable.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
  refine (hg_rev.abs.mul_const (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal).mono'
    (hg_rev.aestronglyMeasurable.smul hp_meas) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
    (ae_bound_of_memLp_top_Ioo hp)] with s hs
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

private lemma memRLSobolev_const_mul {𝕜 : Type*} [RCLike 𝕜] {γ T : ℝ} (hγ : 0 < γ) (c : 𝕜)
    {g : ℝ → 𝕜} (hg : MemRLSobolev γ T g) :
    MemRLSobolev γ T (fun t ↦ c * g t) := by
  let L : 𝕜 →L[ℝ] 𝕜 := (c • ContinuousLinearMap.id 𝕜 𝕜).restrictScalars ℝ
  exact hg.clm_comp hγ L

private lemma rlDeriv_const_mul_ae {𝕜 : Type*} [RCLike 𝕜] {γ T : ℝ} (hγ : 0 < γ) (c : 𝕜)
    {g : ℝ → 𝕜} (hg : MemRLSobolev γ T g) :
    rlDeriv γ T (fun t ↦ c * g t) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ c * rlDeriv γ T g t := by
  let L : 𝕜 →L[ℝ] 𝕜 := (c • ContinuousLinearMap.id 𝕜 𝕜).restrictScalars ℝ
  exact rlDeriv_clm_comp_ae hγ L hg

private lemma riemannLiouvilleIntegral_const_mul_𝕜_ae {𝕜 : Type*} [RCLike 𝕜] {γ T : ℝ}
    (hγ : 0 < γ) (hT : 0 ≤ T) (c : 𝕜) {g : ℝ → 𝕜} (hg : IntegrableOn g (Ioo 0 T)) :
    (fun t ↦ c * riemannLiouvilleIntegral γ 0 g t) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral γ 0 (fun t ↦ c * g t) := by
  let L : 𝕜 →L[ℝ] 𝕜 := (c • ContinuousLinearMap.id 𝕜 𝕜).restrictScalars ℝ
  have hk_int : IntegrableOn (fun u : ℝ ↦ u ^ (γ - 1) / Real.Gamma γ) (Ioo 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
  have hL_comm := causalConv_clm_comp_ae L hk_int hg
  have hL_eq : (fun s ↦ L (g s)) = L ∘ g := rfl
  rw [hL_eq] at hL_comm
  filter_upwards [hL_comm] with t ht
  change L (riemannLiouvilleIntegral γ 0 g t) = riemannLiouvilleIntegral γ 0 (L ∘ g) t
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral, ← ht,
    causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]

end SharedHelpers

/-! ### 1. First-Order Remainder $R_{p, \alpha}$ and $O(t^{2\alpha})$ Estimate (`\ref{lem31}`) -/

section FirstOrderRemainder

/-- First-order spectral remainder $R_{p, \alpha}(t) = -\sum_{n=0}^\infty
(t^{2\alpha - 1} E_{\alpha, 2\alpha}(-\lambda_n t^\alpha) * p)(t)
\langle \psi, \lambda_n P_n f \rangle_{\mathbb{k}}$. -/
noncomputable def remOrderOne {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (p : ℝ → 𝕜)
    (f ψ : X) (t : ℝ) : 𝕜 :=
  -∑' n : ℕ,
    causalConv (fun u : ℝ ↦ u ^ (2 * α - 1) *
      Real.mittagLeffler α (2 * α)
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
      ⟪ψ, (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».remOrderOne`. -/
lemma remOrderOne_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (p : ℝ → 𝕜)
    (f ψ : X) (t : ℝ) :
    remOrderOne A hA hpos hinv α p f ψ t =
      -∑' n : ℕ,
        causalConv (fun u : ℝ ↦ u ^ (2 * α - 1) *
          Real.mittagLeffler α (2 * α)
            (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
          ⟪ψ, (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 :=
  rfl

/-- At $t = 0$, the first-order remainder vanishes identically. -/
@[simp, grind =] theorem remOrderOne_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (p : ℝ → 𝕜)
    (f ψ : X) :
    remOrderOne A hA hpos hinv α p f ψ 0 = 0 := by
  simp [remOrderOne_def]

private lemma inner_fractionalEvolutionSol_eq_add_remOrderOne_at {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α : ℝ} (hα : 0 < α) (f ψ : X) {p : ℝ → 𝕜} {t : ℝ}
    (hu_hasSum : HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f)
      (fractionalEvolutionSol A hA hpos hinv α f p t))
    (h_rl_int : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • p s) (Ioo 0 t))
    (h_rem_int : ∀ n : ℕ, IntegrableOn (fun s ↦
      ((t - s) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α)
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * (t - s) ^ α)) • p s)
      (Ioo 0 t)) :
    ⟪ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪ψ, f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t +
        remOrderOne A hA hpos hinv α p f ψ t := by
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let Lψ : X →L[𝕜] 𝕜 := innerSL 𝕜 ψ
  have h1 : HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * ⟪ψ, P n f⟫_𝕜)
      ⟪ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 := by
    simpa only [Lψ, innerSL_apply_apply, map_smul, smul_eq_mul] using Lψ.hasSum hu_hasSum
  have h2 : HasSum (fun n : ℕ ↦ riemannLiouvilleIntegral α 0 p t * ⟪ψ, P n f⟫_𝕜)
      (⟪ψ, f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t) := by
    have hf_sum : HasSum (fun n : ℕ ↦ ⟪ψ, P n f⟫_𝕜) ⟪ψ, f⟫_𝕜 := by
      simpa only [Lψ, innerSL_apply_apply] using
        Lψ.hasSum (LinearPMap.hasSum_compactInverseEigProj A hA hpos hinv f)
    simpa only [mul_comm] using hf_sum.mul_left (riemannLiouvilleIntegral α 0 p t)
  have hterm : ∀ n : ℕ,
      riemannLiouvilleIntegral α 0 p t * ⟪ψ, P n f⟫_𝕜 -
        causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * ⟪ψ, P n f⟫_𝕜 =
      causalConv (fun u : ℝ ↦ u ^ (2 * α - 1) *
        Real.mittagLeffler α (2 * α) (-lam n * u ^ α)) p t *
        ⟪ψ, (lam n : 𝕜) • P n f⟫_𝕜 := by
    intro n
    let g₂ : ℝ → ℝ := fun u ↦ u ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (-lam n * u ^ α)
    have hrem_lam : IntegrableOn (fun s ↦ (lam n * g₂ (t - s)) • p s) (Ioo 0 t) := by
      have h_eq : (fun s ↦ (lam n * g₂ (t - s)) • p s) =
          fun s ↦ lam n • (g₂ (t - s) • p s) := by ext s; rw [smul_smul]
      rw [h_eq]
      exact (h_rem_int n).smul (lam n)
    have hconv_sub := causalConv_sub_left
      (g₁ := fun u ↦ u ^ (α - 1) / Real.Gamma α) (g₂ := fun u ↦ lam n * g₂ u) h_rl_int hrem_lam
    have hker_eq : causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t =
        causalConv ((fun u ↦ u ^ (α - 1) / Real.Gamma α) - fun u ↦ lam n * g₂ u) p t := by
      refine causalConv_congr (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      rw [fractionalEvolutionKernel_def, Pi.sub_apply]
      dsimp only [g₂]
      rw [Real.rpow_mul_mittagLeffler_self_decomp hα hu.1 (lam n)]
      ring
    rw [hker_eq, hconv_sub, causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
      causalConv_const_mul_left, RCLike.real_smul_eq_coe_mul, inner_smul_right]
    ring
  have hrem_sum := h2.sub h1
  simp_rw [hterm] at hrem_sum
  have htsum := hrem_sum.tsum_eq
  rw [remOrderOne_def]
  change _ = _ + -∑' n : ℕ, causalConv (fun u ↦ u ^ (2 * α - 1) *
    Real.mittagLeffler α (2 * α) (-lam n * u ^ α)) p t * ⟪ψ, (lam n : 𝕜) • P n f⟫_𝕜
  rw [htsum]
  ring

/-- First-order remainder identity (Lemma `\ref{lem31}`) for $p \in L^\infty(0, T; \mathbb{k})$:
for every $t \in [0, T]$ and $0 < \alpha < 2$,
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi, f \rangle_{\mathbb{k}} I_{0^+}^\alpha p(t) + R_{p, \alpha}(t)$. -/
theorem inner_fractionalEvolutionSol_eq_add_remOrderOne_of_memLp_top {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (f ψ : X)
    {p : ℝ → 𝕜} (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪ψ, f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t +
        remOrderOne A hA hpos hinv α p f ψ t := by
  refine inner_fractionalEvolutionSol_eq_add_remOrderOne_at A hA hpos hinv hα f ψ
    (hasSum_fractionalEvolutionSol_of_memLp_top A hA hpos hinv hα hα2 f hp ht) ?_ fun n ↦ ?_
  · have hk : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) (Ioo 0 t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simp
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
    exact causalConv_integrableOn_of_memLp_top hp ht hk
  · exact causalConv_integrableOn_of_memLp_top hp ht
      (integrableOn_rpow_mul_mittagLeffler hα (by positivity) _ t)

/-- First-order remainder identity (Lemma `\ref{lem31}`) on $[0, T]$ for measurable bounded
$p$ ($0 < \alpha < 2$). -/
theorem inner_fractionalEvolutionSol_eq_add_remOrderOne {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (f ψ : X)
    {p : ℝ → 𝕜} {M : ℝ} (hp_meas : AEStronglyMeasurable p (volume.restrict (Ioo 0 T)))
    (hp_bd : ∀ s ∈ Ioo 0 T, ‖p s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪ψ, f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t +
        remOrderOne A hA hpos hinv α p f ψ t := by
  have hp_top : MemLp p ⊤ (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound hp_meas M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                                 exact hp_bd s hs)
  exact inner_fractionalEvolutionSol_eq_add_remOrderOne_of_memLp_top A hA hpos hinv hα hα2 f ψ
    hp_top ht

/-- Almost-everywhere first-order remainder identity (Lemma `\ref{lem31}`) on $(0, T)$ for
$p \in L^2(0, T; \mathbb{k})$ ($0 < \alpha < 2$, $0 \le T$). -/
theorem inner_fractionalEvolutionSol_eq_add_remOrderOne_ae {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f ψ : X) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    (fun t ↦ ⟪ψ, fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ⟪ψ, f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t +
        remOrderOne A hA hpos hinv α p f ψ t := by
  have hp_int : IntegrableOn p (Ioo 0 T) := by
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact hp.integrable one_le_two
  have hk_int : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) (Ioo 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
  have hrl_ae := ae_integrableOn_causalConv_of_integrableOn hk_int hp_int
  have hrem_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ, IntegrableOn (fun s ↦
      ((t - s) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α)
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * (t - s) ^ α)) • p s) (Ioo 0 t) :=
    ae_all_iff.mpr fun n ↦ ae_integrableOn_causalConv_of_integrableOn
      (integrableOn_rpow_mul_mittagLeffler hα (by positivity) _ T) hp_int
  have hu_ae := ae_hasSum_fractionalEvolutionSol A hA hpos hinv hα hα2 hT f hp
  filter_upwards [hu_ae, hrl_ae, hrem_ae] with t ht_u ht_rl ht_rem
  exact inner_fractionalEvolutionSol_eq_add_remOrderOne_at A hA hpos hinv hα f ψ ht_u ht_rl ht_rem

private lemma norm_remOrderOne_le_of_ae_bound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (T : ℝ) (p : ℝ → 𝕜) (f : X) (ψ : A.domain)
      {M : ℝ}, 0 ≤ M → (∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖p s‖ ≤ M) → ∀ t ∈ Icc 0 T,
      ‖remOrderOne A hA hpos hinv α p f (ψ : X) t‖ ≤
        C * t ^ (2 * α) * M * ‖f‖ * ‖A ψ‖ := by
  obtain ⟨C₀, hC₀, _, hint_bd⟩ :=
    exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 (by positivity : 0 < 2 * α)
  refine ⟨C₀ / (2 * α), by positivity, fun A hA hpos hinv T p f ψ M hM hp t ht ↦ ?_⟩
  rw [remOrderOne_def, norm_neg]
  let g₂ : ℕ → ℝ → ℝ := fun n u ↦ u ^ (2 * α - 1) *
    Real.mittagLeffler α (2 * α) (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)
  have hterm_le : ∀ n : ℕ,
      ‖causalConv (g₂ n) p t *
        ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
      (C₀ / (2 * α) * t ^ (2 * α) * M) *
        ‖⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
    intro n
    have hbd_t := norm_causalConv_le_integral_abs_mul_ae ht.1
      (integrableOn_rpow_mul_mittagLeffler (β := 2 * α) hα (by positivity)
        (LinearPMap.compactInverseEigval A hA hpos hinv n) t)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hp)
    have hint_n := hint_bd (LinearPMap.compactInverseEigval A hA hpos hinv n) t
      (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht.1
    have hc_le : ‖causalConv (g₂ n) p t‖ ≤ C₀ / (2 * α) * t ^ (2 * α) * M :=
      hbd_t.trans (mul_le_mul_of_nonneg_right hint_n hM)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖causalConv (g₂ n) p t *
        ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f).mul_left _)
  calc ‖∑' n : ℕ, causalConv (g₂ n) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖
      ≤ ∑' n : ℕ, ‖causalConv (g₂ n) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (C₀ / (2 * α) * t ^ (2 * α) * M) *
          ‖⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ :=
        hsum_norm.tsum_le_tsum hterm_le
          ((LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv
            ψ f).mul_left _)
    _ = (C₀ / (2 * α) * t ^ (2 * α) * M) *
          ∑' n : ℕ, ‖⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := tsum_mul_left
    _ ≤ (C₀ / (2 * α) * t ^ (2 * α) * M) * (‖f‖ * ‖A ψ‖) := by
        exact mul_le_mul_of_nonneg_left
          (LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f)
          (mul_nonneg (mul_nonneg (div_nonneg hC₀.le (by positivity))
            (Real.rpow_nonneg ht.1 _)) hM)
    _ = C₀ / (2 * α) * t ^ (2 * α) * M * ‖f‖ * ‖A ψ‖ := by ring

/-- Uniform $O(t^{2\alpha})$ remainder bound `\eqref{R}` (Lemma `\ref{lem31}`): for
$0 < \alpha < 2$, there exists $C > 0$ depending only on $\alpha$ such that whenever
$\|p(s)\| \le M$ on $(0, T)$ ($M \ge 0$),
$\|R_{p, \alpha}(t)\| \le C t^{2\alpha} M \|f\| \|A\psi\|$ for all $t \in [0, T]$. -/
theorem norm_remOrderOne_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (T : ℝ) (p : ℝ → 𝕜) (f : X) (ψ : A.domain)
      {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioo 0 T, ‖p s‖ ≤ M) → ∀ t ∈ Icc 0 T,
      ‖remOrderOne A hA hpos hinv α p f (ψ : X) t‖ ≤
        C * t ^ (2 * α) * M * ‖f‖ * ‖A ψ‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_remOrderOne_le_of_ae_bound (𝕜 := 𝕜) (X := X) hα hα2
  refine ⟨C, hC, fun A hA hpos hinv T p f ψ M hM hp t ht ↦ hbd A hA hpos hinv T p f ψ hM ?_ t ht⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hp s hs

/-- Uniform $O(t^{2\alpha})$ remainder bound `\eqref{R}` guarded by $p \in L^\infty(0, T;
\mathbb{k})$, using `(eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal`. -/
theorem norm_remOrderOne_le_of_memLp_top {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (T : ℝ) (p : ℝ → 𝕜) (f : X) (ψ : A.domain),
      MemLp p ⊤ (volume.restrict (Ioo 0 T)) → ∀ t ∈ Icc 0 T,
      ‖remOrderOne A hA hpos hinv α p f (ψ : X) t‖ ≤
        C * t ^ (2 * α) * (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal * ‖f‖ * ‖A ψ‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_remOrderOne_le_of_ae_bound (𝕜 := 𝕜) (X := X) hα hα2
  exact ⟨C, hC, fun A hA hpos hinv T p f ψ hp t ht ↦
    hbd A hA hpos hinv T p f ψ ENNReal.toReal_nonneg (ae_bound_of_memLp_top_Ioo hp) t ht⟩

end FirstOrderRemainder

/-! ### 2. Fractional Differentiation and $H_\gamma$ Regularity (`\ref{lem3}`) -/

section FractionalDiffInner

/-- Lemma `\ref{lem3}` (iii): for $0 < \alpha < 2$, $0 < \gamma < 2\alpha$, and $0 \le T$,
there exists $C > 0$ depending only on $\alpha, \gamma, T$ such that for all
$p \in L^2(0, T; \mathbb{k})$ and $\psi \in \mathcal{D}(A)$, $R_{p, \alpha} \in H_\gamma(0, T;
\mathbb{k})$, $\partial_t^\gamma R_{p, \alpha}$ equals the termwise differentiated series a.e.,
and $\| \partial_t^\gamma R_{p, \alpha} \|_{L^2} \le C \|f\| \|A\psi\| \|p\|_{L^2}$. -/
theorem eLpNorm_rlDeriv_remOrderOne_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α γ T : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hγ : 0 < γ) (hγα2 : γ < 2 * α) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (p : ℝ → 𝕜) (f : X) (ψ : A.domain),
      MemLp p 2 (volume.restrict (Ioo 0 T)) →
      MemRLSobolev γ T (remOrderOne A hA hpos hinv α p f (ψ : X)) ∧
      rlDeriv γ T (remOrderOne A hA hpos hinv α p f (ψ : X)) =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t ↦ -∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (2 * α - γ - 1) *
          Real.mittagLeffler α (2 * α - γ)
            (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) ∧
      eLpNorm (rlDeriv γ T (remOrderOne A hA hpos hinv α p f (ψ : X))) 2
        (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (C * ‖f‖ * ‖A ψ‖) * eLpNorm p 2 (volume.restrict (Ioo 0 T)) := by
  let β : ℝ := 2 * α - γ
  have hβ : 0 < β := sub_pos.mpr hγα2
  obtain ⟨C₁, hC₁, _, hbd₁⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hβ
  obtain ⟨C₂, hC₂, _, hbd₂⟩ :=
    exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 (by positivity : 0 < 2 * α)
  let C : ℝ := max 1 (C₁ / β * T ^ β)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun A hA hpos hinv p f ψ hp ↦ ?_⟩
  let μ := volume.restrict (Ioo 0 T)
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let a : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜
  let g_n : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (-lam n * u ^ α)
  let G_n : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (β - 1) * Real.mittagLeffler α β (-lam n * u ^ α)
  let r_n : ℕ → ℝ → 𝕜 := fun n t ↦ -(causalConv (g_n n) p t * a n)
  let d_n : ℕ → ℝ → 𝕜 := fun n t ↦ -(causalConv (G_n n) p t * a n)
  have hr_mem : ∀ n : ℕ, MemLp (r_n n) 2 μ := fun n ↦ by
    have hc := MemLp.causalConv one_le_two
      (integrableOn_rpow_mul_mittagLeffler (β := 2 * α) hα (by positivity) (lam n) T) hp
    let L : 𝕜 →L[ℝ] 𝕜 := ((-a n) • ContinuousLinearMap.id 𝕜 𝕜).restrictScalars ℝ
    have hr_eq : r_n n = L ∘ causalConv (g_n n) p := by
      ext t; dsimp only [r_n]
      change -(causalConv (g_n n) p t * a n) = (-a n) * causalConv (g_n n) p t
      ring
    rw [hr_eq]; exact L.comp_memLp' hc
  have hd_mem : ∀ n : ℕ, MemLp (d_n n) 2 μ := fun n ↦ by
    have hc := MemLp.causalConv one_le_two (integrableOn_rpow_mul_mittagLeffler hα hβ (lam n) T) hp
    let L : 𝕜 →L[ℝ] 𝕜 := ((-a n) • ContinuousLinearMap.id 𝕜 𝕜).restrictScalars ℝ
    have hd_eq : d_n n = L ∘ causalConv (G_n n) p := by
      ext t; dsimp only [d_n]
      change -(causalConv (G_n n) p t * a n) = (-a n) * causalConv (G_n n) p t
      ring
    rw [hd_eq]; exact L.comp_memLp' hc
  have hr_le : ∀ n : ℕ, eLpNorm (r_n n) 2 μ ≤
      ENNReal.ofReal (‖a n‖ * (C₂ / (2 * α) * T ^ (2 * α))) * eLpNorm p 2 μ := fun n ↦ by
    have hr_smul : r_n n = (-a n) • causalConv (g_n n) p := by
      ext t; dsimp only [r_n, Pi.smul_apply]; rw [smul_eq_mul, mul_comm, neg_mul]
    have heq : eLpNorm (r_n n) 2 μ = ENNReal.ofReal ‖a n‖ * eLpNorm (causalConv (g_n n) p) 2 μ := by
      rw [hr_smul, eLpNorm_const_smul, eNorm_neg, ofReal_norm]
    rw [heq]
    have hconv := eLpNorm_causalConv_le one_le_two
      (integrableOn_rpow_mul_mittagLeffler (β := 2 * α) hα (by positivity) (lam n) T) hp
    have hint := hbd₂ (lam n) T (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le hT
    calc ENNReal.ofReal ‖a n‖ * eLpNorm (causalConv (g_n n) p) 2 μ
        ≤ ENNReal.ofReal ‖a n‖ * (ENNReal.ofReal (∫ s in Ioo 0 T, |g_n n s|) * eLpNorm p 2 μ) :=
          mul_le_mul_of_nonneg_left hconv zero_le
      _ ≤ ENNReal.ofReal ‖a n‖ * (ENNReal.ofReal (C₂ / (2 * α) * T ^ (2 * α)) * eLpNorm p 2 μ) := by
          gcongr
      _ = ENNReal.ofReal (‖a n‖ * (C₂ / (2 * α) * T ^ (2 * α))) * eLpNorm p 2 μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
  have hd_le : ∀ n : ℕ, eLpNorm (d_n n) 2 μ ≤ ENNReal.ofReal (‖a n‖ * C) * eLpNorm p 2 μ := by
    intro n
    have hd_smul : d_n n = (-a n) • causalConv (G_n n) p := by
      ext t; dsimp only [d_n, Pi.smul_apply]; rw [smul_eq_mul, mul_comm, neg_mul]
    have heq : eLpNorm (d_n n) 2 μ = ENNReal.ofReal ‖a n‖ * eLpNorm (causalConv (G_n n) p) 2 μ := by
      rw [hd_smul, eLpNorm_const_smul, eNorm_neg, ofReal_norm]
    rw [heq]
    have hconv := eLpNorm_causalConv_le one_le_two
      (integrableOn_rpow_mul_mittagLeffler hα hβ (lam n) T) hp
    have hint := (hbd₁ (lam n) T (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le hT).trans
      (le_max_right 1 _)
    calc ENNReal.ofReal ‖a n‖ * eLpNorm (causalConv (G_n n) p) 2 μ
        ≤ ENNReal.ofReal ‖a n‖ * (ENNReal.ofReal (∫ s in Ioo 0 T, |G_n n s|) * eLpNorm p 2 μ) :=
          mul_le_mul_of_nonneg_left hconv zero_le
      _ ≤ ENNReal.ofReal ‖a n‖ * (ENNReal.ofReal C * eLpNorm p 2 μ) := by gcongr
      _ = ENNReal.ofReal (‖a n‖ * C) * eLpNorm p 2 μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  obtain ⟨hR_mem, _, _, hR_tend⟩ := eLpNorm_tsum_le_of_bound hr_mem
    (fun n ↦ mul_nonneg (norm_nonneg _) (by positivity)) (ha_sum.mul_right _) hr_le hp
  obtain ⟨hD_mem, _, hD_eLp, hD_tend⟩ := eLpNorm_tsum_le_of_bound hd_mem
    (fun n ↦ mul_nonneg (norm_nonneg _) hC.le) (ha_sum.mul_right C) hd_le hp
  have hr_rl : ∀ n : ℕ, r_n n =ᵐ[μ] riemannLiouvilleIntegral γ 0 (d_n n) := by
    intro n
    have hg_eq : g_n n =ᵐ[μ] riemannLiouvilleIntegral γ 0 (G_n n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hrl := Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα hγ hβ (-lam n) hu.1
      rw [show γ + β - 1 = 2 * α - 1 by dsimp only [β]; ring,
        show γ + β = 2 * α by dsimp only [β]; ring] at hrl
      exact hrl.symm
    obtain ⟨hsob_c, hderiv_c⟩ := rlDeriv_causalConv_ae_of_memLp hγ
      (integrableOn_rpow_mul_mittagLeffler hα hβ (lam n) T) hg_eq hp
    have h_eq : r_n n = fun t ↦ (-a n) * causalConv (g_n n) p t := by
      ext t; dsimp only [r_n]; ring
    have hsob_neg_a : MemRLSobolev γ T (r_n n) := by
      rw [h_eq]; exact memRLSobolev_const_mul hγ (-a n) hsob_c
    have hd_rl : rlDeriv γ T (r_n n) =ᵐ[μ] d_n n := by
      rw [h_eq]
      filter_upwards [rlDeriv_const_mul_ae hγ (-a n) hsob_c, hderiv_c] with t ht1 ht2
      rw [ht1, ht2]
      dsimp only [d_n]; ring
    exact (riemannLiouvilleIntegral_rlDeriv_ae hsob_neg_a).symm.trans
      (riemannLiouvilleIntegral_congr_ae hd_rl)
  let R : ℝ → 𝕜 := fun t ↦ ∑' n : ℕ, r_n n t
  let D : ℝ → 𝕜 := fun t ↦ ∑' n : ℕ, d_n n t
  let RN : ℕ → ℝ → 𝕜 := fun N t ↦ ∑ n ∈ Finset.range N, r_n n t
  let DN : ℕ → ℝ → 𝕜 := fun N t ↦ ∑ n ∈ Finset.range N, d_n n t
  have hRN_rl : ∀ N : ℕ, RN N =ᵐ[μ] riemannLiouvilleIntegral γ 0 (DN N) := fun N ↦ by
    have hsum_int : ∀ n ∈ Finset.range N, IntegrableOn (d_n n) (Ioo 0 T) := fun n _ ↦ by
      have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
      exact (hd_mem n).integrable one_le_two
    have hsum_rl := riemannLiouvilleIntegral_finset_sum_ae hγ (Finset.range N) hsum_int
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, r_n n t = riemannLiouvilleIntegral γ 0 (d_n n) t :=
      ae_all_iff.mpr hr_rl
    have hsum_fun : (∑ n ∈ Finset.range N, d_n n) = DN N := by ext t; simp [DN]
    filter_upwards [hsum_rl, hall] with t ht1 ht2
    dsimp only [RN]
    rw [← hsum_fun, ht1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ ht2 n
  have hRN_rlD_tend : Tendsto (fun N ↦ eLpNorm (RN N - riemannLiouvilleIntegral γ 0 D) 2 μ)
      atTop (𝓝 0) := by
    have h_le : ∀ N : ℕ, eLpNorm (RN N - riemannLiouvilleIntegral γ 0 D) 2 μ ≤
        ENNReal.ofReal (T ^ γ / Real.Gamma (γ + 1)) * eLpNorm (DN N - D) 2 μ := fun N ↦ by
      have hDN_mem : MemLp (DN N) 2 μ := by
        have hsum_fun : DN N = ∑ n ∈ Finset.range N, d_n n := by ext t; simp [DN]
        rw [hsum_fun]; exact memLp_finsetSum' (Finset.range N) fun n _ ↦ hd_mem n
      have hdiff_ae : RN N - riemannLiouvilleIntegral γ 0 D =ᵐ[μ]
          riemannLiouvilleIntegral γ 0 (DN N - D) := by
        have hsub := riemannLiouvilleIntegral_sub_ae hγ
          (by have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
              exact hDN_mem.integrable one_le_two)
          (by have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
              exact hD_mem.integrable one_le_two)
        filter_upwards [hRN_rl N, hsub] with t ht1 ht2
        simp only [Pi.sub_apply] at ht1 ht2 ⊢
        rw [ht1, ht2]
      rw [eLpNorm_congr_ae hdiff_ae]
      exact eLpNorm_riemannLiouvilleIntegral_le hγ hT (hDN_mem.sub hD_mem)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) h_le
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hD_tend (Or.inr ENNReal.ofReal_ne_top)
  have hR_eq_rl : R =ᵐ[μ] riemannLiouvilleIntegral γ 0 D := by
    have h0 : eLpNorm (R - riemannLiouvilleIntegral γ 0 D) 2 μ = 0 := by
      have h_le : ∀ N : ℕ, eLpNorm (R - riemannLiouvilleIntegral γ 0 D) 2 μ ≤
          eLpNorm (RN N - R) 2 μ + eLpNorm (RN N - riemannLiouvilleIntegral γ 0 D) 2 μ := fun N ↦ by
        have heq : R - riemannLiouvilleIntegral γ 0 D =
            -(RN N - R) + (RN N - riemannLiouvilleIntegral γ 0 D) := by ext t; simp
        rw [heq]
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_neg]
      have hlim : Tendsto (fun N ↦ eLpNorm (RN N - R) 2 μ +
          eLpNorm (RN N - riemannLiouvilleIntegral γ 0 D) 2 μ) atTop (𝓝 0) := by
        simpa only [add_zero] using hR_tend.add hRN_rlD_tend
      exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall h_le)) zero_le
    have h_ae := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
    filter_upwards [h_ae] with t ht; exact sub_eq_zero.mp ht
  have hrem_eq_R : remOrderOne A hA hpos hinv α p f (ψ : X) = R := by
    ext t
    rw [remOrderOne_def]
    exact (tsum_neg (f := fun n ↦ causalConv (g_n n) p t * a n)).symm
  have hD_eq_neg : D = fun t ↦ -∑' n : ℕ, causalConv (G_n n) p t * a n := by
    ext t
    exact tsum_neg (f := fun n ↦ causalConv (G_n n) p t * a n)
  rw [hrem_eq_R]
  have hsob : MemRLSobolev γ T R := ⟨D, hD_mem, hR_eq_rl⟩
  have hderiv : rlDeriv γ T R =ᵐ[μ] D := (rlDeriv_eq_iff_ae hγ hsob hD_mem).mpr hR_eq_rl
  refine ⟨hsob, hderiv.trans (Eventually.of_forall fun t ↦ congrFun hD_eq_neg t), ?_⟩
  rw [eLpNorm_congr_ae hderiv]
  refine hD_eLp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  have htsum_bd : ∑' n : ℕ, ‖a n‖ * C ≤ C * ‖f‖ * ‖A ψ‖ := by
    rw [tsum_mul_right]
    calc (∑' n : ℕ, ‖a n‖) * C ≤ (‖f‖ * ‖A ψ‖) * C :=
          mul_le_mul_of_nonneg_right
            (LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f) hC.le
      _ = C * ‖f‖ * ‖A ψ‖ := by ring
  exact ENNReal.ofReal_le_ofReal htsum_bd

/-- Membership of the first-order remainder $R_{p, \alpha}$ in $H_\gamma(0, T; \mathbb{k})$ for
$0 < \gamma < 2\alpha$ ($0 < \alpha < 2$, $0 \le T$, $p \in L^2(0, T; \mathbb{k})$). -/
theorem memRLSobolev_remOrderOne {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α γ T : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hγ : 0 < γ) (hγα2 : γ < 2 * α) (hT : 0 ≤ T)
    (p : ℝ → 𝕜) (f : X) (ψ : A.domain) (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev γ T (remOrderOne A hA hpos hinv α p f (ψ : X)) :=
  (eLpNorm_rlDeriv_remOrderOne_le (𝕜 := 𝕜) (X := X) hα hα2 hγ hγα2 hT).choose_spec.2
    A hA hpos hinv p f ψ hp |>.1

/-- Termwise formula for $\partial_t^\gamma R_{p, \alpha}$ a.e. on $(0, T)$ for
$0 < \gamma < 2\alpha$ ($0 < \alpha < 2$, $0 \le T$, $p \in L^2(0, T; \mathbb{k})$). -/
theorem rlDeriv_remOrderOne_ae {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α γ T : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hγ : 0 < γ) (hγα2 : γ < 2 * α) (hT : 0 ≤ T)
    (p : ℝ → 𝕜) (f : X) (ψ : A.domain) (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv γ T (remOrderOne A hA hpos hinv α p f (ψ : X)) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t ↦ -∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (2 * α - γ - 1) *
        Real.mittagLeffler α (2 * α - γ)
          (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
        ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) :=
  (eLpNorm_rlDeriv_remOrderOne_le (𝕜 := 𝕜) (X := X) hα hα2 hγ hγα2 hT).choose_spec.2
    A hA hpos hinv p f ψ hp |>.2.1

/-- Lemma `\ref{lem3}` (iii) $L^\infty$-norm corollary guarded by $p \in L^\infty(0, T;
\mathbb{k})$. -/
theorem eLpNorm_rlDeriv_remOrderOne_le_of_memLp_top {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {α γ T : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hγ : 0 < γ) (hγα2 : γ < 2 * α) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (p : ℝ → 𝕜) (f : X) (ψ : A.domain),
      MemLp p ⊤ (volume.restrict (Ioo 0 T)) →
      MemRLSobolev γ T (remOrderOne A hA hpos hinv α p f (ψ : X)) ∧
      eLpNorm (rlDeriv γ T (remOrderOne A hA hpos hinv α p f (ψ : X))) 2
        (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (C * (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal *
          ‖f‖ * ‖A ψ‖) := by
  obtain ⟨C₀, hC₀, hbd⟩ := eLpNorm_rlDeriv_remOrderOne_le (𝕜 := 𝕜) (X := X) hα hα2 hγ hγα2 hT
  refine ⟨C₀ * (Real.sqrt T + 1), by positivity, fun A hA hpos hinv p f ψ hp_top ↦ ?_⟩
  obtain ⟨hp2, hp_le⟩ := memLp_two_of_memLp_top_Ioo hT hp_top
  obtain ⟨hsob, _, heLp⟩ := hbd A hA hpos hinv p f ψ hp2
  refine ⟨hsob, ?_⟩
  have heLp_top : eLpNorm p 2 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal ((Real.sqrt T + 1) *
        (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal) := by
    refine hp_le.trans ?_
    calc ENNReal.ofReal (Real.sqrt T) * eLpNorm p ⊤ (volume.restrict (Ioo 0 T))
        = ENNReal.ofReal (Real.sqrt T) *
            ENNReal.ofReal (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal := by
          rw [ENNReal.ofReal_toReal hp_top.eLpNorm_lt_top.ne]
      _ = ENNReal.ofReal (Real.sqrt T *
            (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal ((Real.sqrt T + 1) *
            (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal) := by
          gcongr; linarith
  calc eLpNorm (rlDeriv γ T (remOrderOne A hA hpos hinv α p f (ψ : X))) 2
          (volume.restrict (Ioo 0 T))
      ≤ ENNReal.ofReal (C₀ * ‖f‖ * ‖A ψ‖) * eLpNorm p 2 (volume.restrict (Ioo 0 T)) := heLp
    _ ≤ ENNReal.ofReal (C₀ * ‖f‖ * ‖A ψ‖) * ENNReal.ofReal ((Real.sqrt T + 1) *
          (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal) := by gcongr
    _ = ENNReal.ofReal (C₀ * (Real.sqrt T + 1) *
          (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal * ‖f‖ * ‖A ψ‖) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Lemma `\ref{lem3}` (ii): for $0 < \alpha < 2$ and $\gamma \le \alpha$, there exists
$C > 0$ depending only on $\alpha, \gamma$ such that for all $s < t$,
$\left\| \sum_{n=0}^\infty (t - s)^{2\alpha - \gamma - 1} E_{\alpha, 2\alpha - \gamma}
(-\lambda_n (t - s)^\alpha) \langle \psi, \lambda_n P_n f \rangle_{\mathbb{k}} \right\| \le
C (t - s)^{2\alpha - \gamma - 1} \|f\| \|A\psi\|$. -/
theorem norm_tsum_rpow_mul_mittagLeffler_inner_le {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {α γ : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hγα : γ ≤ α) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) {s t : ℝ}, s < t →
      ‖∑' n : ℕ, (((t - s) ^ (2 * α - γ - 1) *
          Real.mittagLeffler α (2 * α - γ)
            (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * (t - s) ^ α) : ℝ) : 𝕜) *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
        C * (t - s) ^ (2 * α - γ - 1) * ‖f‖ * ‖A ψ‖ := by
  have hβ : 0 < 2 * α - γ := by linarith
  obtain ⟨C, hC, hml_bd, _⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hβ
  refine ⟨C, hC, fun A hA hpos hinv f ψ s t hst ↦ ?_⟩
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  have hts : 0 < t - s := sub_pos.mpr hst
  have hterm_le : ∀ n : ℕ,
      ‖(((t - s) ^ (2 * α - γ - 1) * Real.mittagLeffler α (2 * α - γ)
          (-lam n * (t - s) ^ α) : ℝ) : 𝕜) * ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ ≤
        C * (t - s) ^ (2 * α - γ - 1) * ‖⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ := fun n ↦ by
    have hξ : 0 ≤ lam n * (t - s) ^ α :=
      mul_nonneg (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le
        (Real.rpow_nonneg hts.le _)
    have hml := hml_bd (lam n * (t - s) ^ α) hξ
    rw [show -(lam n * (t - s) ^ α) = -lam n * (t - s) ^ α by ring] at hml
    rw [norm_mul, RCLike.norm_ofReal, abs_mul, abs_of_nonneg (Real.rpow_nonneg hts.le _)]
    calc (t - s) ^ (2 * α - γ - 1) * |Real.mittagLeffler α (2 * α - γ) (-lam n * (t - s) ^ α)| *
          ‖⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖
        ≤ (t - s) ^ (2 * α - γ - 1) * C * ‖⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ := by gcongr
      _ = C * (t - s) ^ (2 * α - γ - 1) * ‖⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ := by ring
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  have hsum : Summable (fun n : ℕ ↦
      ‖(((t - s) ^ (2 * α - γ - 1) * Real.mittagLeffler α (2 * α - γ)
          (-lam n * (t - s) ^ α) : ℝ) : 𝕜) * ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha_sum.mul_left _)
  calc ‖∑' n : ℕ, (((t - s) ^ (2 * α - γ - 1) *
          Real.mittagLeffler α (2 * α - γ) (-lam n * (t - s) ^ α) : ℝ) : 𝕜) *
          ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖
      ≤ ∑' n : ℕ, ‖(((t - s) ^ (2 * α - γ - 1) *
          Real.mittagLeffler α (2 * α - γ) (-lam n * (t - s) ^ α) : ℝ) : 𝕜) *
          ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, C * (t - s) ^ (2 * α - γ - 1) * ‖⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ :=
        hsum.tsum_le_tsum hterm_le (ha_sum.mul_left _)
    _ = C * (t - s) ^ (2 * α - γ - 1) * ∑' n : ℕ, ‖⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜‖ :=
        tsum_mul_left
    _ ≤ C * (t - s) ^ (2 * α - γ - 1) * (‖f‖ * ‖A ψ‖) := by
        exact mul_le_mul_of_nonneg_left
          (LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f)
          (mul_nonneg hC.le (Real.rpow_nonneg hts.le _))
    _ = C * (t - s) ^ (2 * α - γ - 1) * ‖f‖ * ‖A ψ‖ := by ring

/-- Regularity of $\langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}}$ in $H_\gamma(0, T;
\mathbb{k})$ for $0 < \gamma \le \alpha < 2$ and $p \in L^2(0, T; \mathbb{k})$. -/
theorem memRLSobolev_inner_fractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α γ T : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hγ : 0 < γ) (hγα : γ ≤ α) (hT : 0 ≤ T) (f : X) (ψ : A.domain)
    {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev γ T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜) := by
  have h1_ae := inner_fractionalEvolutionSol_eq_add_remOrderOne_ae A hA hpos hinv hα hα2 hT
    f (ψ : X) hp
  have hrem_sob := memRLSobolev_remOrderOne A hA hpos hinv hα hα2 hγ (by linarith) hT p f ψ hp
  have hmain_sob : MemRLSobolev γ T
      (fun t ↦ ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t) := by
    have hp_int : IntegrableOn p (Ioo 0 T) := by
      have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
      exact hp.integrable one_le_two
    rcases hγα.eq_or_lt with rfl | hlt
    · exact ⟨fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t, hp.const_mul _,
        riemannLiouvilleIntegral_const_mul_𝕜_ae hγ hT ⟪(ψ : X), f⟫_𝕜 hp_int⟩
    · have hsub : 0 < α - γ := sub_pos.mpr hlt
      refine ⟨fun t ↦ ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral (α - γ) 0 p t,
        (hp.riemannLiouvilleIntegral hsub).const_mul _, ?_⟩
      have hcomp := riemannLiouvilleIntegral_comp_ae hγ hsub hp_int
      rw [show γ + (α - γ) = α by ring] at hcomp
      have hL_comm := riemannLiouvilleIntegral_const_mul_𝕜_ae hγ hT ⟪(ψ : X), f⟫_𝕜
        (hp_int.riemannLiouvilleIntegral hsub)
      filter_upwards [hcomp, hL_comm] with t ht1 ht2
      rw [← ht2, ht1]
  exact (hmain_sob.add hγ hrem_sob).congr_ae h1_ae.symm

/-- Lemma `\ref{lem3}` (i) for $0 < \gamma < \alpha < 2$:
$\partial_t^\gamma \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} =
\langle \psi, f \rangle_{\mathbb{k}} I_{0^+}^{\alpha - \gamma} p -
\sum_{n=0}^\infty (u^{2\alpha - \gamma - 1} E_{\alpha, 2\alpha - \gamma}(-\lambda_n u^\alpha) * p)
\langle \psi, \lambda_n P_n f \rangle_{\mathbb{k}}$ a.e. on $(0, T)$. -/
theorem rlDeriv_inner_fractionalEvolutionSol_ae {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α γ T : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hγ : 0 < γ) (hγα : γ < α) (hT : 0 ≤ T) (f : X) (ψ : A.domain)
    {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv γ T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
        ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral (α - γ) 0 p t -
          ∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (2 * α - γ - 1) *
            Real.mittagLeffler α (2 * α - γ)
              (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
            ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
              LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
  have hsub : 0 < α - γ := sub_pos.mpr hγα
  have hp_int : IntegrableOn p (Ioo 0 T) := by
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact hp.integrable one_le_two
  let w₁ : ℝ → 𝕜 := fun t ↦ ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral (α - γ) 0 p t
  let g₁ : ℝ → 𝕜 := fun t ↦ ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Ioo 0 T)) :=
    (hp.riemannLiouvilleIntegral hsub).const_mul _
  have hg₁_eq : g₁ =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 w₁ := by
    have hcomp := riemannLiouvilleIntegral_comp_ae hγ hsub hp_int
    rw [show γ + (α - γ) = α by ring] at hcomp
    have hL_comm := riemannLiouvilleIntegral_const_mul_𝕜_ae hγ hT ⟪(ψ : X), f⟫_𝕜
      (hp_int.riemannLiouvilleIntegral hsub)
    filter_upwards [hcomp, hL_comm] with t ht1 ht2
    dsimp only [g₁, w₁]
    rw [← ht1, ht2]
  have hg₁_sob : MemRLSobolev γ T g₁ := ⟨w₁, hw₁_mem, hg₁_eq⟩
  have hg₁_deriv : rlDeriv γ T g₁ =ᵐ[volume.restrict (Ioo 0 T)] w₁ :=
    (rlDeriv_eq_iff_ae hγ hg₁_sob hw₁_mem).mpr hg₁_eq
  have hrem_sob := memRLSobolev_remOrderOne A hA hpos hinv hα hα2 hγ (by linarith) hT p f ψ hp
  have hrem_deriv := rlDeriv_remOrderOne_ae A hA hpos hinv hα hα2 hγ (by linarith) hT p f ψ hp
  have h1_ae := inner_fractionalEvolutionSol_eq_add_remOrderOne_ae A hA hpos hinv hα hα2 hT
    f (ψ : X) hp
  have hcongr := rlDeriv_congr_ae hγ h1_ae
  have hadd := rlDeriv_add_ae hγ hg₁_sob hrem_sob
  filter_upwards [hcongr, hadd, hg₁_deriv, hrem_deriv] with t ht1 ht2 ht3 ht4
  rw [ht1]
  change rlDeriv γ T (g₁ + remOrderOne A hA hpos hinv α p f (ψ : X)) t = _
  rw [ht2, Pi.add_apply, ht3, ht4]
  dsimp only [w₁]
  exact (sub_eq_add_neg _ _).symm

/-- Lemma `\ref{lem3}` (i) at the endpoint $\gamma = \alpha$ ($0 < \alpha < 2$, stated directly
without $I_{0^+}^0$):
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} =
\langle \psi, f \rangle_{\mathbb{k}} p -
\sum_{n=0}^\infty (u^{\alpha - 1} E_{\alpha, \alpha}(-\lambda_n u^\alpha) * p)
\langle \psi, \lambda_n P_n f \rangle_{\mathbb{k}}$ a.e. on $(0, T)$. -/
theorem rlDeriv_self_inner_fractionalEvolutionSol_ae {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) (ψ : A.domain) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
        ⟪(ψ : X), f⟫_𝕜 * p t -
          ∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (α - 1) *
            Real.mittagLeffler α α
              (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
            ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
              LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
  have hp_int : IntegrableOn p (Ioo 0 T) := by
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact hp.integrable one_le_two
  let w₁ : ℝ → 𝕜 := fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t
  let g₁ : ℝ → 𝕜 := fun t ↦ ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Ioo 0 T)) := hp.const_mul _
  have hg₁_eq : g₁ =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 w₁ :=
    riemannLiouvilleIntegral_const_mul_𝕜_ae hα hT ⟪(ψ : X), f⟫_𝕜 hp_int
  have hg₁_sob : MemRLSobolev α T g₁ := ⟨w₁, hw₁_mem, hg₁_eq⟩
  have hg₁_deriv : rlDeriv α T g₁ =ᵐ[volume.restrict (Ioo 0 T)] w₁ :=
    (rlDeriv_eq_iff_ae hα hg₁_sob hw₁_mem).mpr hg₁_eq
  have hrem_sob := memRLSobolev_remOrderOne A hA hpos hinv hα hα2 hα (by linarith) hT p f ψ hp
  have hrem_deriv := rlDeriv_remOrderOne_ae A hA hpos hinv hα hα2 hα (by linarith) hT p f ψ hp
  have h1_ae := inner_fractionalEvolutionSol_eq_add_remOrderOne_ae A hA hpos hinv hα hα2 hT
    f (ψ : X) hp
  have hcongr := rlDeriv_congr_ae hα h1_ae
  have hadd := rlDeriv_add_ae hα hg₁_sob hrem_sob
  filter_upwards [hcongr, hadd, hg₁_deriv, hrem_deriv] with t ht1 ht2 ht3 ht4
  rw [ht1]
  change rlDeriv α T (g₁ + remOrderOne A hA hpos hinv α p f (ψ : X)) t = _
  rw [ht2, Pi.add_apply, ht3, ht4]
  dsimp only [w₁]
  have htsum_eq : (∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (2 * α - α - 1) *
      Real.mittagLeffler α (2 * α - α)
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
      ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) =
    (∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (α - 1) *
      Real.mittagLeffler α α
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
      ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) := by
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * α - α - 1 = α - 1 by ring, show 2 * α - α = α by ring]
  rw [htsum_eq]
  exact (sub_eq_add_neg _ _).symm

end FractionalDiffInner

/-! ### 3. Second-Order Remainder $S_{p, \alpha}$ and $O(t^{3\alpha})$ Estimate (`\ref{lem311}`) -/

section SecondOrderRemainder

/-- Second-order spectral remainder $S_{p, \alpha}(t) = \sum_{n=0}^\infty
(t^{3\alpha - 1} E_{\alpha, 3\alpha}(-\lambda_n t^\alpha) * p)(t)
\langle \psi, \lambda_n^2 P_n f \rangle_{\mathbb{k}}$. -/
noncomputable def remOrderTwo {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (p : ℝ → 𝕜)
    (f ψ : X) (t : ℝ) : 𝕜 :=
  ∑' n : ℕ,
    causalConv (fun u : ℝ ↦ u ^ (3 * α - 1) *
      Real.mittagLeffler α (3 * α)
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
      ⟪ψ, ((LinearPMap.compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».remOrderTwo`. -/
lemma remOrderTwo_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (p : ℝ → 𝕜)
    (f ψ : X) (t : ℝ) :
    remOrderTwo A hA hpos hinv α p f ψ t =
      ∑' n : ℕ,
        causalConv (fun u : ℝ ↦ u ^ (3 * α - 1) *
          Real.mittagLeffler α (3 * α)
            (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
          ⟪ψ, ((LinearPMap.compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 :=
  rfl

/-- At $t = 0$, the second-order remainder vanishes identically. -/
@[simp, grind =] theorem remOrderTwo_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (p : ℝ → 𝕜)
    (f ψ : X) :
    remOrderTwo A hA hpos hinv α p f ψ 0 = 0 := by
  simp [remOrderTwo_def]

private lemma inner_fractionalEvolutionSol_eq_add_remOrderTwo_at_of_bound {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (f : X) (ψ : A.domain)
    (hψ₂ : A ψ ∈ A.domain) {p : ℝ → 𝕜} {t : ℝ} (ht : 0 ≤ t)
    (hu_hasSum : HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f)
      (fractionalEvolutionSol A hA hpos hinv α f p t))
    (h_rl₁_int : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • p s) (Ioo 0 t))
    (h_rl₂_int : IntegrableOn (fun s ↦ ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • p s)
      (Ioo 0 t))
    (h_rem_int : ∀ n : ℕ, IntegrableOn (fun s ↦
      ((t - s) ^ (3 * α - 1) * Real.mittagLeffler α (3 * α)
        (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * (t - s) ^ α)) • p s)
      (Ioo 0 t))
    {M : ℝ} (hp_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖p s‖ ≤ M) :
    ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t -
        ⟪A ψ, f⟫_𝕜 * riemannLiouvilleIntegral (2 * α) 0 p t +
        remOrderTwo A hA hpos hinv α p f (ψ : X) t := by
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let Lψ : X →L[𝕜] 𝕜 := innerSL 𝕜 (ψ : X)
  let LAψ : X →L[𝕜] 𝕜 := innerSL 𝕜 (A ψ)
  have h1 : HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * ⟪(ψ : X), P n f⟫_𝕜)
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 := by
    simpa only [Lψ, innerSL_apply_apply, map_smul, smul_eq_mul] using Lψ.hasSum hu_hasSum
  have h2 : HasSum (fun n : ℕ ↦ riemannLiouvilleIntegral α 0 p t * ⟪(ψ : X), P n f⟫_𝕜)
      (⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t) := by
    have hf_sum : HasSum (fun n : ℕ ↦ ⟪(ψ : X), P n f⟫_𝕜) ⟪(ψ : X), f⟫_𝕜 := by
      simpa only [Lψ, innerSL_apply_apply] using
        Lψ.hasSum (LinearPMap.hasSum_compactInverseEigProj A hA hpos hinv f)
    simpa only [mul_comm] using hf_sum.mul_left (riemannLiouvilleIntegral α 0 p t)
  have h3 : HasSum (fun n : ℕ ↦
      riemannLiouvilleIntegral (2 * α) 0 p t * ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜)
      (⟪A ψ, f⟫_𝕜 * riemannLiouvilleIntegral (2 * α) 0 p t) := by
    have hAψ_sum : HasSum (fun n : ℕ ↦ ⟪A ψ, P n f⟫_𝕜) ⟪A ψ, f⟫_𝕜 := by
      simpa only [LAψ, innerSL_apply_apply] using
        LAψ.hasSum (LinearPMap.hasSum_compactInverseEigProj A hA hpos hinv f)
    dsimp only [lam, P]
    simp_rw [LinearPMap.inner_smul_compactInverseEigProj_eq A hA hpos hinv ψ f]
    simpa only [mul_comm] using hAψ_sum.mul_left (riemannLiouvilleIntegral (2 * α) 0 p t)
  let g₃ : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (3 * α - 1) * Real.mittagLeffler α (3 * α) (-lam n * u ^ α)
  have h4 : HasSum (fun n : ℕ ↦ causalConv (g₃ n) p t * ⟪(ψ : X), ((lam n) ^ 2 : 𝕜) • P n f⟫_𝕜)
      (remOrderTwo A hA hpos hinv α p f (ψ : X) t) := by
    obtain ⟨C₀, hC₀, _, hint_bd⟩ :=
      exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 (by positivity : 0 < 3 * α)
    have hsum_norm : Summable (fun n : ℕ ↦
        ‖causalConv (g₃ n) p t * ⟪(ψ : X), ((lam n) ^ 2 : 𝕜) • P n f⟫_𝕜‖) := by
      have h_le : ∀ n : ℕ, ‖causalConv (g₃ n) p t * ⟪(ψ : X), ((lam n) ^ 2 : 𝕜) • P n f⟫_𝕜‖ ≤
          (C₀ / (3 * α) * t ^ (3 * α) * max M 0) * ‖⟪A ⟨A ψ, hψ₂⟩, P n f⟫_𝕜‖ := fun n ↦ by
        have hbd_t := norm_causalConv_le_integral_abs_mul_ae ht
          (integrableOn_rpow_mul_mittagLeffler (β := 3 * α) hα (by positivity) (lam n) t)
          (by filter_upwards [hp_ae] with s hs; exact hs.trans (le_max_left M 0))
        have hint_n := hint_bd (lam n) t
          (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht
        have hc_le : ‖causalConv (g₃ n) p t‖ ≤ C₀ / (3 * α) * t ^ (3 * α) * max M 0 :=
          hbd_t.trans (mul_le_mul_of_nonneg_right hint_n (le_max_right M 0))
        rw [norm_mul, LinearPMap.inner_sq_smul_compactInverseEigProj_eq A hA hpos hinv ψ hψ₂ f n]
        exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le
        ((LinearPMap.summable_norm_inner_apply_sq_compactInverseEigProj A hA hpos hinv ψ hψ₂
          f).mul_left _)
    exact hsum_norm.of_norm.hasSum
  have hterm : ∀ n : ℕ,
      riemannLiouvilleIntegral α 0 p t * ⟪(ψ : X), P n f⟫_𝕜 -
        riemannLiouvilleIntegral (2 * α) 0 p t * ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜 +
        causalConv (g₃ n) p t * ⟪(ψ : X), ((lam n) ^ 2 : 𝕜) • P n f⟫_𝕜 =
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * ⟪(ψ : X), P n f⟫_𝕜 := by
    intro n
    have hlam_rl₂ : IntegrableOn (fun s ↦ (lam n * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α))) •
        p s) (Ioo 0 t) := by
      have h_eq : (fun s ↦ (lam n * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α))) • p s) =
          fun s ↦ lam n • (((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • p s) := by
        ext s; rw [smul_smul]
      rw [h_eq]; exact h_rl₂_int.smul (lam n)
    have hlam_rem : IntegrableOn (fun s ↦ (lam n ^ 2 * g₃ n (t - s)) • p s) (Ioo 0 t) := by
      have h_eq : (fun s ↦ (lam n ^ 2 * g₃ n (t - s)) • p s) =
          fun s ↦ (lam n ^ 2) • (g₃ n (t - s) • p s) := by ext s; rw [smul_smul]
      rw [h_eq]; exact (h_rem_int n).smul (lam n ^ 2)
    have h_sub_int : IntegrableOn (fun s ↦ ((fun u ↦ u ^ (α - 1) / Real.Gamma α) -
        fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α))) (t - s) • p s) (Ioo 0 t) :=
      (h_rl₁_int.sub hlam_rl₂).congr_fun (fun s _ ↦ (sub_smul _ _ _).symm) measurableSet_Ioo
    have hker_eq : causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t =
        causalConv ((fun u ↦ u ^ (α - 1) / Real.Gamma α) -
          (fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α))) +
          (fun u ↦ lam n ^ 2 * g₃ n u)) p t := by
      refine causalConv_congr (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      rw [fractionalEvolutionKernel_def, Pi.add_apply, Pi.sub_apply]
      dsimp only [g₃]
      rw [Real.rpow_mul_mittagLeffler_self_two_decomp hα hu.1 (lam n)]
      ring
    have hconv_add := causalConv_add_left
      (g₁ := (fun u ↦ u ^ (α - 1) / Real.Gamma α) -
        fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α)))
      (g₂ := fun u ↦ lam n ^ 2 * g₃ n u) h_sub_int hlam_rem
    have hconv_sub := causalConv_sub_left (g₁ := fun u ↦ u ^ (α - 1) / Real.Gamma α)
      (g₂ := fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α))) h_rl₁_int hlam_rl₂
    rw [hker_eq, hconv_add, hconv_sub,
      causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
      causalConv_const_mul_left, causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
      causalConv_const_mul_left, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      inner_smul_right, inner_smul_right]
    push_cast
    ring
  have hsum_comb := ((h2.sub h3).add h4).congr_fun fun n ↦ (hterm n).symm
  exact h1.unique hsum_comb

/-- Second-order remainder identity (Lemma `\ref{lem311}`) on $[0, T]$ for
$p \in L^\infty(0, T; \mathbb{k})$ and $\psi \in \mathcal{D}(A^2)$ ($0 < \alpha < 2$). -/
theorem inner_fractionalEvolutionSol_eq_add_remOrderTwo_of_memLp_top {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (f : X) (ψ : A.domain)
    (hψ₂ : A ψ ∈ A.domain) {p : ℝ → 𝕜} (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t -
        ⟪A ψ, f⟫_𝕜 * riemannLiouvilleIntegral (2 * α) 0 p t +
        remOrderTwo A hA hpos hinv α p f (ψ : X) t := by
  refine inner_fractionalEvolutionSol_eq_add_remOrderTwo_at_of_bound A hA hpos hinv hα hα2 f ψ
    hψ₂ ht.1 (hasSum_fractionalEvolutionSol_of_memLp_top A hA hpos hinv hα hα2 f hp ht)
    ?_ ?_ (fun n ↦ ?_)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
      (ae_bound_of_memLp_top_Ioo hp))
  · have hk : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) (Ioo 0 t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simp
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
    exact causalConv_integrableOn_of_memLp_top hp ht hk
  · have hk₂ : IntegrableOn (fun u : ℝ ↦ u ^ (2 * α - 1) / Real.Gamma (2 * α)) (Ioo 0 t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simp
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
    exact causalConv_integrableOn_of_memLp_top hp ht hk₂
  · exact causalConv_integrableOn_of_memLp_top hp ht
      (integrableOn_rpow_mul_mittagLeffler hα (by positivity) _ t)

/-- Second-order remainder identity (Lemma `\ref{lem311}`) on $[0, T]$ for measurable bounded
$p$ and $\psi \in \mathcal{D}(A^2)$ ($0 < \alpha < 2$). -/
theorem inner_fractionalEvolutionSol_eq_add_remOrderTwo {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (f : X) (ψ : A.domain)
    (hψ₂ : A ψ ∈ A.domain) {p : ℝ → 𝕜} {M : ℝ}
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Ioo 0 T)))
    (hp_bd : ∀ s ∈ Ioo 0 T, ‖p s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t -
        ⟪A ψ, f⟫_𝕜 * riemannLiouvilleIntegral (2 * α) 0 p t +
        remOrderTwo A hA hpos hinv α p f (ψ : X) t := by
  have hp_top : MemLp p ⊤ (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound hp_meas M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                                 exact hp_bd s hs)
  exact inner_fractionalEvolutionSol_eq_add_remOrderTwo_of_memLp_top A hA hpos hinv hα hα2 f ψ
    hψ₂ hp_top ht

/-- Almost-everywhere second-order remainder identity (Lemma `\ref{lem311}`) on $(0, T)$ for
$p \in L^2(0, T; \mathbb{k})$ and $\psi \in \mathcal{D}(A)$ ($0 < \alpha < 2$, $0 \le T$). -/
theorem inner_fractionalEvolutionSol_eq_add_remOrderTwo_ae {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) (ψ : A.domain) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
        ⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t -
          ⟪A ψ, f⟫_𝕜 * riemannLiouvilleIntegral (2 * α) 0 p t +
          remOrderTwo A hA hpos hinv α p f (ψ : X) t := by
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let Lψ : X →L[𝕜] 𝕜 := innerSL 𝕜 (ψ : X)
  let LAψ : X →L[𝕜] 𝕜 := innerSL 𝕜 (A ψ)
  have hp_int : IntegrableOn p (Ioo 0 T) := by
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact hp.integrable one_le_two
  have hk₁ : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) (Ioo 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
  have hk₂ : IntegrableOn (fun u : ℝ ↦ u ^ (2 * α - 1) / Real.Gamma (2 * α)) (Ioo 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
  have hrl₁_ae := ae_integrableOn_causalConv_of_integrableOn hk₁ hp_int
  have hrl₂_ae := ae_integrableOn_causalConv_of_integrableOn hk₂ hp_int
  have hrem_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ, IntegrableOn (fun s ↦
      ((t - s) ^ (3 * α - 1) * Real.mittagLeffler α (3 * α)
        (-lam n * (t - s) ^ α)) • p s) (Ioo 0 t) :=
    ae_all_iff.mpr fun n ↦ ae_integrableOn_causalConv_of_integrableOn
      (integrableOn_rpow_mul_mittagLeffler hα (by positivity) _ T) hp_int
  have hu_ae := ae_hasSum_fractionalEvolutionSol A hA hpos hinv hα hα2 hT f hp
  filter_upwards [hu_ae, hrl₁_ae, hrl₂_ae, hrem_ae] with t ht_u ht_rl₁ ht_rl₂ ht_rem
  have h1 : HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * ⟪(ψ : X), P n f⟫_𝕜)
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 := by
    simpa only [Lψ, innerSL_apply_apply, map_smul, smul_eq_mul] using Lψ.hasSum ht_u
  have h2 : HasSum (fun n : ℕ ↦ riemannLiouvilleIntegral α 0 p t * ⟪(ψ : X), P n f⟫_𝕜)
      (⟪(ψ : X), f⟫_𝕜 * riemannLiouvilleIntegral α 0 p t) := by
    have hf_sum : HasSum (fun n : ℕ ↦ ⟪(ψ : X), P n f⟫_𝕜) ⟪(ψ : X), f⟫_𝕜 := by
      simpa only [Lψ, innerSL_apply_apply] using
        Lψ.hasSum (LinearPMap.hasSum_compactInverseEigProj A hA hpos hinv f)
    simpa only [mul_comm] using hf_sum.mul_left (riemannLiouvilleIntegral α 0 p t)
  have h3 : HasSum (fun n : ℕ ↦
      riemannLiouvilleIntegral (2 * α) 0 p t * ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜)
      (⟪A ψ, f⟫_𝕜 * riemannLiouvilleIntegral (2 * α) 0 p t) := by
    have hAψ_sum : HasSum (fun n : ℕ ↦ ⟪A ψ, P n f⟫_𝕜) ⟪A ψ, f⟫_𝕜 := by
      simpa only [LAψ, innerSL_apply_apply] using
        LAψ.hasSum (LinearPMap.hasSum_compactInverseEigProj A hA hpos hinv f)
    dsimp only [lam, P]
    simp_rw [LinearPMap.inner_smul_compactInverseEigProj_eq A hA hpos hinv ψ f]
    simpa only [mul_comm] using hAψ_sum.mul_left (riemannLiouvilleIntegral (2 * α) 0 p t)
  let g₃ : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (3 * α - 1) * Real.mittagLeffler α (3 * α) (-lam n * u ^ α)
  have hterm : ∀ n : ℕ,
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * ⟪(ψ : X), P n f⟫_𝕜 -
        (riemannLiouvilleIntegral α 0 p t * ⟪(ψ : X), P n f⟫_𝕜 -
          riemannLiouvilleIntegral (2 * α) 0 p t * ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜) =
      causalConv (g₃ n) p t * ⟪(ψ : X), ((lam n) ^ 2 : 𝕜) • P n f⟫_𝕜 := by
    intro n
    have hlam_rl₂ : IntegrableOn (fun s ↦ (lam n * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α))) •
        p s) (Ioo 0 t) := by
      have h_eq : (fun s ↦ (lam n * ((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α))) • p s) =
          fun s ↦ lam n • (((t - s) ^ (2 * α - 1) / Real.Gamma (2 * α)) • p s) := by
        ext s; rw [smul_smul]
      rw [h_eq]; exact ht_rl₂.smul (lam n)
    have hlam_rem : IntegrableOn (fun s ↦ (lam n ^ 2 * g₃ n (t - s)) • p s) (Ioo 0 t) := by
      have h_eq : (fun s ↦ (lam n ^ 2 * g₃ n (t - s)) • p s) =
          fun s ↦ (lam n ^ 2) • (g₃ n (t - s) • p s) := by ext s; rw [smul_smul]
      rw [h_eq]; exact (ht_rem n).smul (lam n ^ 2)
    have h_sub_int : IntegrableOn (fun s ↦ ((fun u ↦ u ^ (α - 1) / Real.Gamma α) -
        fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α))) (t - s) • p s) (Ioo 0 t) :=
      (ht_rl₁.sub hlam_rl₂).congr_fun (fun s _ ↦ (sub_smul _ _ _).symm) measurableSet_Ioo
    have hker_eq : causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t =
        causalConv ((fun u ↦ u ^ (α - 1) / Real.Gamma α) -
          (fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α))) +
          (fun u ↦ lam n ^ 2 * g₃ n u)) p t := by
      refine causalConv_congr (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      rw [fractionalEvolutionKernel_def, Pi.add_apply, Pi.sub_apply]
      dsimp only [g₃]
      rw [Real.rpow_mul_mittagLeffler_self_two_decomp hα hu.1 (lam n)]
      ring
    have hconv_add := causalConv_add_left
      (g₁ := (fun u ↦ u ^ (α - 1) / Real.Gamma α) -
        fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α)))
      (g₂ := fun u ↦ lam n ^ 2 * g₃ n u) h_sub_int hlam_rem
    have hconv_sub := causalConv_sub_left (g₁ := fun u ↦ u ^ (α - 1) / Real.Gamma α)
      (g₂ := fun u ↦ lam n * (u ^ (2 * α - 1) / Real.Gamma (2 * α))) ht_rl₁ hlam_rl₂
    rw [hker_eq, hconv_add, hconv_sub,
      causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
      causalConv_const_mul_left, causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
      causalConv_const_mul_left, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      inner_smul_right, inner_smul_right]
    push_cast
    ring
  have hrem_sum := (h1.sub (h2.sub h3)).congr_fun fun n ↦ (hterm n).symm
  have hrem_eq : remOrderTwo A hA hpos hinv α p f (ψ : X) t =
      ∑' n : ℕ, causalConv (g₃ n) p t * ⟪(ψ : X), ((lam n) ^ 2 : 𝕜) • P n f⟫_𝕜 :=
    remOrderTwo_def A hA hpos hinv α p f (ψ : X) t
  rw [hrem_eq, hrem_sum.tsum_eq]
  ring

private lemma norm_remOrderTwo_le_of_ae_bound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (T : ℝ) (p : ℝ → 𝕜) (f : X) (ψ : A.domain)
      (hψ₂ : A ψ ∈ A.domain) {M : ℝ}, 0 ≤ M →
      (∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖p s‖ ≤ M) → ∀ t ∈ Icc 0 T,
      ‖remOrderTwo A hA hpos hinv α p f (ψ : X) t‖ ≤
        C * t ^ (3 * α) * M * ‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖ := by
  obtain ⟨C₀, hC₀, _, hint_bd⟩ :=
    exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 (by positivity : 0 < 3 * α)
  refine ⟨C₀ / (3 * α), by positivity, fun A hA hpos hinv T p f ψ hψ₂ M hM hp t ht ↦ ?_⟩
  rw [remOrderTwo_def]
  let g₃ : ℕ → ℝ → ℝ := fun n u ↦ u ^ (3 * α - 1) *
    Real.mittagLeffler α (3 * α) (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)
  have hterm_le : ∀ n : ℕ,
      ‖causalConv (g₃ n) p t *
        ⟪(ψ : X), ((LinearPMap.compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
      (C₀ / (3 * α) * t ^ (3 * α) * M) *
        ‖⟪A ⟨A ψ, hψ₂⟩, LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
    intro n
    have hbd_t := norm_causalConv_le_integral_abs_mul_ae ht.1
      (integrableOn_rpow_mul_mittagLeffler (β := 3 * α) hα (by positivity)
        (LinearPMap.compactInverseEigval A hA hpos hinv n) t)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hp)
    have hint_n := hint_bd (LinearPMap.compactInverseEigval A hA hpos hinv n) t
      (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht.1
    have hc_le : ‖causalConv (g₃ n) p t‖ ≤ C₀ / (3 * α) * t ^ (3 * α) * M :=
      hbd_t.trans (mul_le_mul_of_nonneg_right hint_n hM)
    rw [norm_mul, LinearPMap.inner_sq_smul_compactInverseEigProj_eq A hA hpos hinv ψ hψ₂ f n]
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have ha_sum :=
    LinearPMap.summable_norm_inner_apply_sq_compactInverseEigProj A hA hpos hinv ψ hψ₂ f
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖causalConv (g₃ n) p t *
        ⟪(ψ : X), ((LinearPMap.compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha_sum.mul_left _)
  calc ‖∑' n : ℕ, causalConv (g₃ n) p t *
          ⟪(ψ : X), ((LinearPMap.compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖
      ≤ ∑' n : ℕ, ‖causalConv (g₃ n) p t *
          ⟪(ψ : X), ((LinearPMap.compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (C₀ / (3 * α) * t ^ (3 * α) * M) *
          ‖⟪A ⟨A ψ, hψ₂⟩, LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ :=
        hsum_norm.tsum_le_tsum hterm_le (ha_sum.mul_left _)
    _ = (C₀ / (3 * α) * t ^ (3 * α) * M) *
          ∑' n : ℕ, ‖⟪A ⟨A ψ, hψ₂⟩, LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ :=
        tsum_mul_left
    _ ≤ (C₀ / (3 * α) * t ^ (3 * α) * M) * (‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖) := by
        exact mul_le_mul_of_nonneg_left
          (LinearPMap.tsum_norm_inner_apply_sq_compactInverseEigProj_le A hA hpos hinv ψ hψ₂ f)
          (mul_nonneg (mul_nonneg (div_nonneg hC₀.le (by positivity))
            (Real.rpow_nonneg ht.1 _)) hM)
    _ = C₀ / (3 * α) * t ^ (3 * α) * M * ‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖ := by ring

/-- Uniform $O(t^{3\alpha})$ remainder bound `\eqref{S}` (Lemma `\ref{lem311}`): for
$0 < \alpha < 2$, there exists $C > 0$ depending only on $\alpha$ such that whenever
$\|p(s)\| \le M$ on $(0, T)$ ($M \ge 0$) and $\psi \in \mathcal{D}(A^2)$,
$\|S_{p, \alpha}(t)\| \le C t^{3\alpha} M \|f\| \|A^2\psi\|$ for all $t \in [0, T]$. -/
theorem norm_remOrderTwo_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (T : ℝ) (p : ℝ → 𝕜) (f : X) (ψ : A.domain)
      (hψ₂ : A ψ ∈ A.domain) {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioo 0 T, ‖p s‖ ≤ M) →
      ∀ t ∈ Icc 0 T,
      ‖remOrderTwo A hA hpos hinv α p f (ψ : X) t‖ ≤
        C * t ^ (3 * α) * M * ‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_remOrderTwo_le_of_ae_bound (𝕜 := 𝕜) (X := X) hα hα2
  refine ⟨C, hC, fun A hA hpos hinv T p f ψ hψ₂ M hM hp t ht ↦
    hbd A hA hpos hinv T p f ψ hψ₂ hM ?_ t ht⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hp s hs

/-- Uniform $O(t^{3\alpha})$ remainder bound `\eqref{S}` guarded by $p \in L^\infty(0, T;
\mathbb{k})$, using `(eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal`. -/
theorem norm_remOrderTwo_le_of_memLp_top {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) (T : ℝ) (p : ℝ → 𝕜) (f : X) (ψ : A.domain)
      (hψ₂ : A ψ ∈ A.domain), MemLp p ⊤ (volume.restrict (Ioo 0 T)) → ∀ t ∈ Icc 0 T,
      ‖remOrderTwo A hA hpos hinv α p f (ψ : X) t‖ ≤
        C * t ^ (3 * α) * (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal * ‖f‖ *
          ‖A ⟨A ψ, hψ₂⟩‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_remOrderTwo_le_of_ae_bound (𝕜 := 𝕜) (X := X) hα hα2
  exact ⟨C, hC, fun A hA hpos hinv T p f ψ hψ₂ hp t ht ↦
    hbd A hA hpos hinv T p f ψ hψ₂ ENNReal.toReal_nonneg (ae_bound_of_memLp_top_Ioo hp) t ht⟩

end SecondOrderRemainder

end Papers.arxiv_2606_31113
