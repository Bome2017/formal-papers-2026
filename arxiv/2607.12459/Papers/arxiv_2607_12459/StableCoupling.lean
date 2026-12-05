module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2607_12459.StableDomain
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile.Map

/-!
# Quantile Coupling, Negative Stable Moments, and Graph-Law Transcription

Formalizes Appendix A (`App`) of `arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`, L1413–1547)
under standard Lean axioms: `lem:ht.coupling`, `lem:ht.negmom`, and `lem:ht.graph-laws`.
Errata: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

open TauCeti.Probability (uniformMeasure)

/-! ### Uniform sequence, CDF continuity, and quantile convergence (`lem:ht.coupling`) -/

section UniformAndQuantileConvergence

/-- Canonical space `(ℕ → ℝ, unifSeqMeasure)` of i.i.d. `uniformMeasure 0 1` random variables. -/
def unifSeqMeasure : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1

/-- Definitional unfolding of `unifSeqMeasure`. -/
lemma unifSeqMeasure_def :
    unifSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1 := (rfl)

/-- `unifSeqMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnifSeqMeasure : IsProbabilityMeasure unifSeqMeasure := by
  rw [unifSeqMeasure_def]; infer_instance

/-- `uniformMeasure 0 1` equals Lebesgue measure restricted to `Set.Ioo 0 1`. -/
lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

/-- Almost every draw under `uniformMeasure 0 1` lies in `Set.Ioo 0 1`. -/
lemma ae_mem_Ioo_uniformMeasure : ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact ae_restrict_mem measurableSet_Ioo

/-- Inverse transform sampling on `uniformMeasure 0 1`. -/
theorem map_quantile_uniformMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (uniformMeasure 0 1).map ν.quantile = ν := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact Measure.map_quantile_volume_Ioo ν

/-- **Lemma `lem:ht.coupling`(i)**: `F_ℓ` and `F` are continuous distribution functions. -/
theorem lem_ht_coupling_i {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) {m : ℕ} (hm : 2 ≤ m) (ℓ : ℕ) :
    Continuous (cdf (rescaledBlockPowerLaw μ β (α / β) m ℓ)) ∧
      Continuous (cdf (scaledPosStableMeasure A (α / β))) := by
  have hβ := hα.trans hαβ; have hm0 : 0 < m := by omega
  let _ : NullSingletonClass (rescaledBlockPowerLaw μ β (α / β) m ℓ) :=
    nullSingletonClass_rescaledBlockPowerLaw hac hμ0 hβ (α / β) hm0 ℓ
  let _ := isProbabilityMeasure_scaledPosStableMeasure (A := A) (div_pos hα hβ)
    ((div_lt_one hβ).mpr hαβ)
  let _ := nullSingletonClass_scaledPosStableMeasure hA (div_pos hα hβ) ((div_lt_one hβ).mpr hαβ)
  exact ⟨Measure.continuous_cdf_of_noAtoms _, Measure.continuous_cdf_of_noAtoms _⟩

/-- Scaling identity `(scaledPosStableMeasure A γ).quantile u =
σ_γ * (stdPosStableMeasure γ).quantile u` for `u ∈ (0, 1)`. -/
theorem scaledPosStableMeasure_quantile_eq {A γ u : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (scaledPosStableMeasure A γ).quantile u =
      stableAttractorScale A γ * (stdPosStableMeasure γ).quantile u := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1; rw [scaledPosStableMeasure_def]
  exact Measure.quantile_map_const_mul (stableAttractorScale_pos hA hγ1).le hu.1 hu.2

/-- Quantile convergence at a continuity point `u ∈ (0, 1)` of `ν₀.quantile` from pointwise
CDF convergence `cdf (ν n) x → cdf ν₀ x`. -/
theorem tendsto_quantile_of_tendsto_cdf_of_continuousWithinAt
    (ν : ℕ → Measure ℝ) (ν₀ : Measure ℝ)
    (hcdf : ∀ x : ℝ, Tendsto (fun n ↦ cdf (ν n) x) atTop (𝓝 (cdf ν₀ x)))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt ν₀.quantile (Set.Ioo (0 : ℝ) 1) u) :
    Tendsto (fun n ↦ (ν n).quantile u) atTop (𝓝 (ν₀.quantile u)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ((hcdf y).eventually (eventually_lt_nhds
      ((Measure.lt_quantile_iff ν₀ hu.1 hu.2).mp hy))).mono fun n hn ↦
        (Measure.lt_quantile_iff (ν n) hu.1 hu.2).mpr hn, fun x hx ↦ ?_⟩
  obtain ⟨x', hqx', hx'x⟩ := exists_between hx
  obtain ⟨t, htq, htu, ht1⟩ := ((((hcont.continuousAt (Ioo_mem_nhds hu.1 hu.2)).eventually
    (eventually_lt_nhds hqx')).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.2)).exists
  exact ((hcdf x').eventually (eventually_gt_nhds (htu.trans_le
    ((Measure.le_cdf_quantile ν₀ ht1).trans (monotone_cdf ν₀ htq.le))))).mono fun n hn ↦
      ((Measure.quantile_le_iff (ν n) hu.1 hu.2).mpr hn.le).trans_lt hx'x

/-- Pointwise convergence `cdf (ν n) x → cdf ν₀ x` implies `uniformMeasure 0 1`-a.e. quantile
convergence `(ν n).quantile u → ν₀.quantile u`. -/
theorem ae_tendsto_quantile_of_tendsto_cdf (ν : ℕ → Measure ℝ) (ν₀ : Measure ℝ)
    (hcdf : ∀ x : ℝ, Tendsto (fun n ↦ cdf (ν n) x) atTop (𝓝 (cdf ν₀ x))) :
    ∀ᵐ u ∂uniformMeasure 0 1, Tendsto (fun n ↦ (ν n).quantile u) atTop (𝓝 (ν₀.quantile u)) := by
  filter_upwards [ae_mem_Ioo_uniformMeasure, show ∀ᵐ u ∂uniformMeasure 0 1,
      ContinuousWithinAt ν₀.quantile (Set.Ioo (0 : ℝ) 1) u by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, ae_restrict_iff' measurableSet_Ioo, ae_iff]
    simpa [not_imp, and_assoc] using (Measure.monotoneOn_quantile
      ν₀).countable_not_continuousWithinAt.measure_zero volume] with u hu hcont
  exact tendsto_quantile_of_tendsto_cdf_of_continuousWithinAt ν ν₀ hcdf hu hcont

/-- **Lemma `lem:ht.coupling`(iii)**: `F_ℓ^←(u) → F^←(u)` for `uniformMeasure 0 1`-a.e. `u`. -/
theorem lem_ht_coupling_iii {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ u ∂uniformMeasure 0 1,
      Tendsto (fun ℓ ↦ (rescaledBlockPowerLaw μ β (α / β) m ℓ).quantile u) atTop
        (𝓝 ((scaledPosStableMeasure A (α / β)).quantile u)) :=
  ae_tendsto_quantile_of_tendsto_cdf (fun ℓ ↦ rescaledBlockPowerLaw μ β (α / β) m ℓ) _
    (tendsto_cdf_rescaledBlockPowerLaw hμ0 hA hα hαβ htail hm)

/-- Almost-sure convergence along `unifSeqMeasure` for fixed `I : ℕ` (`lem:ht.coupling`(iii)). -/
theorem lem_ht_coupling_iii_eval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m) (I : ℕ) :
    ∀ᵐ u ∂unifSeqMeasure, Tendsto (fun ℓ ↦ (rescaledBlockPowerLaw μ β (α / β) m ℓ).quantile (u I)
      - stableAttractorScale A (α / β) * ((stableAttractorScale A (α / β))⁻¹ *
        (scaledPosStableMeasure A (α / β)).quantile (u I))) atTop (𝓝 0) := by
  have hσ_ne := (stableAttractorScale_pos hA ((div_lt_one (hα.trans hαβ)).mpr hαβ)).ne'
  refine (ae_of_ae_map (measurable_pi_apply I).aemeasurable (by
    rw [unifSeqMeasure_def, Measure.infinitePi_map_eval _ I]
    exact lem_ht_coupling_iii hμ0 hA hα hαβ htail hm)).mono fun u hu ↦ ?_
  rw [mul_inv_cancel_left₀ hσ_ne]
  simpa only [sub_self] using hu.sub
    (tendsto_const_nhds (x := (scaledPosStableMeasure A (α / β)).quantile (u I)))

end UniformAndQuantileConvergence

/-! ### Coupled realizations (`lem:ht.coupling`(ii), `lem:ht.graph-laws`) -/

section CoupledRealizations

private lemma map_pi_comp_of_map_pi {α β₁ β₂ : Type*} {mα : MeasurableSpace α}
    {mβ₁ : MeasurableSpace β₁} {mβ₂ : MeasurableSpace β₂} {N : ℕ}
    {ρ : Measure β₁} {ν : Measure β₂} [IsProbabilityMeasure ρ]
    {μ₀ : Measure α} {φ : α → Fin N → β₁} (g : β₁ → β₂) (hφ : Measurable φ) (hg : Measurable g)
    (hμ : μ₀.map φ = Measure.pi fun _ ↦ ρ) (hρ : ρ.map g = ν) :
    μ₀.map (fun a I ↦ g (φ a I)) = Measure.pi fun _ ↦ ν := by
  let _ : IsProbabilityMeasure (ρ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hmm := Measure.map_map (μ := μ₀) (measurable_pi_iff.mpr fun I : Fin N ↦
    hg.comp (measurable_pi_apply I) : Measurable fun z : Fin N → β₁ ↦ fun I ↦ g (z I)) hφ
  rw [hμ, Measure.pi_map_pi fun _ ↦ hg.aemeasurable] at hmm
  rw [show (fun a (I : Fin N) ↦ g (φ a I)) =
      (fun (z : Fin N → β₁) (I : Fin N) ↦ g (z I)) ∘ φ from rfl, ← hmm]
  congr 1; funext _; exact hρ

private lemma unifSeqMeasure_map_pi_eval (N : ℕ) :
    unifSeqMeasure.map (fun u (I : Fin N) ↦ u I.val) =
      Measure.pi fun _ : Fin N ↦ uniformMeasure 0 1 := by
  rw [unifSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

private lemma map_eval_of_map_pi {f : (ℕ → ℝ) → ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {I : ℕ} (hf : ∀ k, Measurable (fun u ↦ f u k))
    (hpi : unifSeqMeasure.map (fun u (J : Fin (I + 1)) ↦ f u J.val) = Measure.pi fun _ ↦ ρ) :
    unifSeqMeasure.map (fun u ↦ f u I) = ρ := by
  have hmm := Measure.map_map (μ := unifSeqMeasure) (measurable_pi_apply ⟨I, Nat.lt_succ_self I⟩)
    (measurable_pi_iff.mpr fun J : Fin (I + 1) ↦ hf J.val)
  rw [hpi, (measurePreserving_eval (fun _ : Fin (I + 1) ↦ ρ)
    ⟨I, Nat.lt_succ_self I⟩).map_eq] at hmm; exact hmm.symm

private lemma map_pair_of_map_pi {f : (ℕ → ℝ) → ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {I J : ℕ} (hIJ : I ≠ J) (hf : ∀ k, Measurable (fun u ↦ f u k))
    (hpi : unifSeqMeasure.map (fun u (K : Fin (max I J + 1)) ↦ f u K.val) =
      Measure.pi fun _ ↦ ρ) : unifSeqMeasure.map (fun u ↦ (f u I, f u J)) = ρ.prod ρ := by
  have hmm := Measure.map_map (μ := unifSeqMeasure)
    ((measurable_pi_apply (⟨I, Nat.lt_succ_of_le (le_max_left I J)⟩ : Fin (max I J + 1))).prodMk
      (measurable_pi_apply ⟨J, Nat.lt_succ_of_le (le_max_right I J)⟩))
    (measurable_pi_iff.mpr fun K : Fin (max I J + 1) ↦ hf K.val)
  rw [hpi, (TauCeti.measurePreserving_eval_pair (fun _ : Fin (max I J + 1) ↦ ρ)
    (fun h ↦ hIJ (congrArg Fin.val h))).map_eq] at hmm; exact hmm.symm

private lemma quantile_nonneg_of_Iio_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) (t : ℝ) : 0 ≤ ν.quantile t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [Measure.quantile_of_nonpos _ ht0]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · exact ordConnected_Ici.quantile_mem (by rw [ae_iff]; simpa [Set.Iio] using hν0) ht0 ht1
    · rw [Measure.quantile_def]; by_cases hne : {x : ℝ | 1 ≤ cdf ν x}.Nonempty
      · refine le_csInf hne fun x hx ↦ by_contra fun hlt ↦ absurd hx.out (not_le.mpr ?_)
        rw [cdf_eq_real, measureReal_mono_null (Set.Iic_subset_Iio.mpr (not_le.mp hlt))
          (by simp [Measure.real, hν0])]; exact zero_lt_one
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    · rw [Measure.quantile_of_one_lt _ ht1]

/-- Coupled level-0 microscopic vertex weight `X_i(u) = μ.quantile (u i)`. -/
def coupledMicroWeights (μ : Measure ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ := μ.quantile (u i)

/-- Unapplied definitional unfolding of `coupledMicroWeights`. -/
lemma coupledMicroWeights_def (μ : Measure ℝ) :
    coupledMicroWeights μ = fun u i ↦ μ.quantile (u i) := (rfl)

/-- Pointwise evaluation of `coupledMicroWeights`. -/
@[simp] lemma coupledMicroWeights_apply (μ : Measure ℝ) (u : ℕ → ℝ) (i : ℕ) :
    coupledMicroWeights μ u i = μ.quantile (u i) := (rfl)

/-- Measurability of `u ↦ coupledMicroWeights μ u i`. -/
lemma measurable_coupledMicroWeights (μ : Measure ℝ) (i : ℕ) :
    Measurable (fun u : ℕ → ℝ ↦ coupledMicroWeights μ u i) :=
  (Measure.measurable_quantile μ).comp (measurable_pi_apply i)

/-- Any finite prefix `(coupledMicroWeights μ u i.val)_{i : Fin N}` has law `Measure.pi _`. -/
theorem map_coupledMicroWeights (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    unifSeqMeasure.map (fun u (i : Fin N) ↦ coupledMicroWeights μ u i.val) =
      Measure.pi fun _ : Fin N ↦ μ :=
  map_pi_comp_of_map_pi μ.quantile (measurable_pi_iff.mpr fun i : Fin N ↦
      measurable_pi_apply i.val) (Measure.measurable_quantile μ)
    (unifSeqMeasure_map_pi_eval N) (map_quantile_uniformMeasure μ)

/-- Coupled rescaled level-`ℓ` block-power weight `X̂_I^{(ℓ)}(u)`. -/
def coupledBlockWeight (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) : ℝ :=
  ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) *
    ∑ k : Fin (m ^ ℓ), (coupledMicroWeights μ u (I * m ^ ℓ + k.val)) ^ β

/-- Unapplied definitional unfolding of `coupledBlockWeight`. -/
lemma coupledBlockWeight_def (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) :
    coupledBlockWeight μ β γ m ℓ = fun u I ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) *
      ∑ k : Fin (m ^ ℓ), (coupledMicroWeights μ u (I * m ^ ℓ + k.val)) ^ β := (rfl)

/-- Pointwise evaluation of `coupledBlockWeight`. -/
@[simp] lemma coupledBlockWeight_apply (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) :
    coupledBlockWeight μ β γ m ℓ u I = ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) *
      ∑ k : Fin (m ^ ℓ), (coupledMicroWeights μ u (I * m ^ ℓ + k.val)) ^ β := (rfl)

/-- Measurability of `u ↦ coupledBlockWeight μ β γ m ℓ u I`. -/
lemma measurable_coupledBlockWeight (μ : Measure ℝ) (β γ : ℝ) (m ℓ I : ℕ) :
    Measurable (fun u : ℕ → ℝ ↦ coupledBlockWeight μ β γ m ℓ u I) := by
  simp_rw [coupledBlockWeight_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_coupledMicroWeights μ (I * m ^ ℓ + k.val)).pow_const β)

/-- Nonnegativity of `coupledBlockWeight` when `μ` is supported on `[0, ∞)`. -/
lemma coupledBlockWeight_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) :
    0 ≤ coupledBlockWeight μ β γ m ℓ u I :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (quantile_nonneg_of_Iio_zero hμ0 _) β)

/-- Identification of `coupledBlockWeight` with rescaled `blockWeightSum` along `blockAgg`. -/
lemma coupledBlockWeight_eq_rescaled_blockWeightSum (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (μ : Measure ℝ) (β γ : ℝ) (u : ℕ → ℝ) (I : Fin (m ^ (L - ℓ))) :
    ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * blockWeightSum (blockAgg m L ℓ hℓ hm)
        (fun i : Fin (m ^ L) ↦ (coupledMicroWeights μ u i.val) ^ β) I =
      coupledBlockWeight μ β γ m ℓ u I.val := by
  rw [blockWeightSum_def, coupledBlockWeight_apply]; congr 1
  have hm_pos : 0 < m ^ ℓ := pow_pos (by omega) ℓ
  have hlt : ∀ k : Fin (m ^ ℓ), I.val * m ^ ℓ + k.val < m ^ L := fun k ↦ by
    nlinarith [k.isLt, I.isLt, show m ^ (L - ℓ) * m ^ ℓ = m ^ L by
      rw [mul_comm, ← pow_add, Nat.add_sub_of_le hℓ]]
  refine (Finset.sum_bij (fun (k : Fin (m ^ ℓ)) _ ↦ (⟨I.val * m ^ ℓ + k.val, hlt k⟩ : _))
    (fun k _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, val_blockAgg]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt k.isLt, zero_add])
    (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, val_blockAgg] at hv
      exact ⟨⟨v.val % m ^ ℓ, Nat.mod_lt _ hm_pos⟩, Finset.mem_univ _,
        Fin.ext (by dsimp only; rw [← hv, mul_comm, Nat.div_add_mod])⟩) (fun _ _ ↦ rfl)).symm

/-- Under `unifSeqMeasure`, `(coupledBlockWeight μ β γ m ℓ u I.val)_{I : Fin N}` are i.i.d.
`rescaledBlockPowerLaw μ β γ m ℓ`. -/
theorem map_coupledBlockWeight {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (β γ : ℝ) (m ℓ N : ℕ) :
    unifSeqMeasure.map (fun u (I : Fin N) ↦ coupledBlockWeight μ β γ m ℓ u I.val) =
      Measure.pi fun _ : Fin N ↦ rescaledBlockPowerLaw μ β γ m ℓ := by
  have hidx_map : unifSeqMeasure.map (fun u (I : Fin N) (k : Fin (m ^ ℓ)) ↦
        u (I.val * m ^ ℓ + k.val)) =
      Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin (m ^ ℓ) ↦ uniformMeasure 0 1 := by
    have hm2 := Measure.map_map (μ := unifSeqMeasure)
      (MeasurableEquiv.curry (Fin N) (Fin (m ^ ℓ)) ℝ).measurable
      (measurable_pi_iff.mpr fun p : Fin N × Fin (m ^ ℓ) ↦
        measurable_pi_apply ((Fin.val ∘ finProdFinEquiv) p))
    rw [unifSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj
      (Fin.val_injective.comp finProdFinEquiv.injective), Measure.infinitePi_map_curry
      (μ := fun (_ : Fin N) (_ : Fin (m ^ ℓ)) ↦ uniformMeasure 0 1),
      Measure.infinitePi_eq_pi] at hm2
    rw [show (fun (u : ℕ → ℝ) (I : Fin N) (k : Fin (m ^ ℓ)) ↦ u (I.val * m ^ ℓ + k.val)) =
      ⇑(MeasurableEquiv.curry (Fin N) (Fin (m ^ ℓ)) ℝ) ∘ fun (u : ℕ → ℝ)
        (p : Fin N × Fin (m ^ ℓ)) ↦ u ((Fin.val ∘ finProdFinEquiv) p) from by
          ext u I k; simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm],
      unifSeqMeasure_def, ← hm2]; congr 1; funext _; exact Measure.infinitePi_eq_pi _
  let inner : (Fin (m ^ ℓ) → ℝ) → ℝ := fun w ↦
    ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * ∑ k : Fin (m ^ ℓ), (μ.quantile (w k)) ^ β
  have hinner_law : (Measure.pi fun _ : Fin (m ^ ℓ) ↦ uniformMeasure 0 1).map inner =
      rescaledBlockPowerLaw μ β γ m ℓ := by
    let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hpi : (Measure.pi fun _ : Fin (m ^ ℓ) ↦ uniformMeasure 0 1).map
          (fun (w : Fin (m ^ ℓ) → ℝ) k ↦ (μ.quantile (w k)) ^ β) =
        Measure.pi fun _ : Fin (m ^ ℓ) ↦ μ.map (fun x : ℝ ↦ x ^ β) := by
      rw [Measure.pi_map_pi fun _ ↦ ((Measure.measurable_quantile μ).pow_const β).aemeasurable]
      congr 1; funext _
      have h := Measure.map_map (μ := uniformMeasure 0 1)
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ β) (Measure.measurable_quantile μ)
      rw [map_quantile_uniformMeasure] at h; exact h.symm
    rw [rescaledBlockPowerLaw_def, rescaledBlockSumLaw_def, ← hpi,
      Measure.map_map (by fun_prop) (measurable_pi_iff.mpr fun k : Fin (m ^ ℓ) ↦
        ((Measure.measurable_quantile μ).pow_const β).comp (measurable_pi_apply k) :
        Measurable fun (w : Fin (m ^ ℓ) → ℝ) (k : Fin (m ^ ℓ)) ↦ (μ.quantile (w k)) ^ β)]; rfl
  exact map_pi_comp_of_map_pi inner (measurable_pi_iff.mpr fun I : Fin N ↦
      measurable_pi_iff.mpr fun k : Fin (m ^ ℓ) ↦ measurable_pi_apply (I.val * m ^ ℓ + k.val))
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      ((Measure.measurable_quantile μ).comp (measurable_pi_apply k)).pow_const β))
    hidx_map hinner_law

/-- Coupled uniform variable `U_I^{(ℓ)}(u) = F_ℓ(X̂_I^{(ℓ)}(u))`. -/
def coupledBlockUnif (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) : ℝ :=
  cdf (rescaledBlockPowerLaw μ β γ m ℓ) (coupledBlockWeight μ β γ m ℓ u I)

/-- Unapplied definitional unfolding of `coupledBlockUnif`. -/
lemma coupledBlockUnif_def (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) :
    coupledBlockUnif μ β γ m ℓ = fun u I ↦
      cdf (rescaledBlockPowerLaw μ β γ m ℓ) (coupledBlockWeight μ β γ m ℓ u I) := (rfl)

/-- Pointwise evaluation of `coupledBlockUnif`. -/
@[simp] lemma coupledBlockUnif_apply (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) :
    coupledBlockUnif μ β γ m ℓ u I =
      cdf (rescaledBlockPowerLaw μ β γ m ℓ) (coupledBlockWeight μ β γ m ℓ u I) := (rfl)

/-- Measurability of `u ↦ coupledBlockUnif μ β γ m ℓ u I`. -/
lemma measurable_coupledBlockUnif (μ : Measure ℝ) (β γ : ℝ) (m ℓ I : ℕ) :
    Measurable (fun u : ℕ → ℝ ↦ coupledBlockUnif μ β γ m ℓ u I) :=
  (cdf _).mono.measurable.comp (measurable_coupledBlockWeight μ β γ m ℓ I)

/-- Under `unifSeqMeasure`, `(coupledBlockUnif μ β γ m ℓ u I.val)_{I : Fin N}` are i.i.d.
`uniformMeasure 0 1`. -/
theorem map_coupledBlockUnif {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) (γ : ℝ) {m : ℕ}
    (hm : 0 < m) (ℓ N : ℕ) :
    unifSeqMeasure.map (fun u (I : Fin N) ↦ coupledBlockUnif μ β γ m ℓ u I.val) =
      Measure.pi fun _ : Fin N ↦ uniformMeasure 0 1 := by
  let _ := nullSingletonClass_rescaledBlockPowerLaw hac hμ0 hβ γ hm ℓ
  exact map_pi_comp_of_map_pi (cdf (rescaledBlockPowerLaw μ β γ m ℓ))
    (measurable_pi_iff.mpr fun I : Fin N ↦ measurable_coupledBlockWeight μ β γ m ℓ I.val)
    (cdf _).mono.measurable (map_coupledBlockWeight β γ m ℓ N) (by
      rw [Measure.cdf_map_eq_volume_restrict _, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
        uniformMeasure_zero_one_eq_restrict_Ioo])

private lemma map_coupledBlockUnif_eval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) (γ : ℝ) {m : ℕ}
    (hm : 0 < m) (ℓ I : ℕ) :
    unifSeqMeasure.map (fun u ↦ coupledBlockUnif μ β γ m ℓ u I) = uniformMeasure 0 1 :=
  map_eval_of_map_pi (measurable_coupledBlockUnif μ β γ m ℓ)
    (map_coupledBlockUnif hac hμ0 hβ γ hm ℓ (I + 1))

/-- Almost-sure quantile identity `X̂_I^{(ℓ)}(u) = F_ℓ^←(U_I^{(ℓ)}(u))`. -/
lemma ae_coupledBlockWeight_eq_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (β γ : ℝ) (m ℓ I : ℕ) :
    ∀ᵐ u ∂unifSeqMeasure, coupledBlockWeight μ β γ m ℓ u I =
      (rescaledBlockPowerLaw μ β γ m ℓ).quantile (coupledBlockUnif μ β γ m ℓ u I) := by
  have hae : ∀ᵐ x ∂unifSeqMeasure.map (fun u ↦ coupledBlockWeight μ β γ m ℓ u I),
      (rescaledBlockPowerLaw μ β γ m ℓ).quantile
        (cdf (rescaledBlockPowerLaw μ β γ m ℓ) x) = x := by
    rw [map_eval_of_map_pi (measurable_coupledBlockWeight μ β γ m ℓ)
      (map_coupledBlockWeight (μ := μ) β γ m ℓ (I + 1))]
    exact Measure.quantile_cdf_ae (rescaledBlockPowerLaw μ β γ m ℓ)
  exact (ae_of_ae_map (measurable_coupledBlockWeight μ β γ m ℓ I).aemeasurable hae).mono
    fun _ hu ↦ hu.symm

/-- Coupled standard positive `γ`-stable weight `Ŷ_I^{(ℓ)}(u) = σ_γ⁻¹ * F^←(U_I^{(ℓ)}(u))`. -/
def coupledStableWeight (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) : ℝ :=
  (stableAttractorScale A γ)⁻¹ *
    (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u I)

/-- Unapplied definitional unfolding of `coupledStableWeight`. -/
lemma coupledStableWeight_def (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) :
    coupledStableWeight μ A β γ m ℓ = fun u I ↦ (stableAttractorScale A γ)⁻¹ *
      (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u I) := (rfl)

/-- Pointwise evaluation of `coupledStableWeight`. -/
@[simp] lemma coupledStableWeight_apply (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) (u : ℕ → ℝ)
    (I : ℕ) : coupledStableWeight μ A β γ m ℓ u I = (stableAttractorScale A γ)⁻¹ *
      (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u I) := (rfl)

/-- Measurability of `u ↦ coupledStableWeight μ A β γ m ℓ u I`. -/
lemma measurable_coupledStableWeight (μ : Measure ℝ) (A β γ : ℝ) (m ℓ I : ℕ) :
    Measurable (fun u : ℕ → ℝ ↦ coupledStableWeight μ A β γ m ℓ u I) :=
  measurable_const.mul ((Measure.measurable_quantile (scaledPosStableMeasure A γ)).comp
    (measurable_coupledBlockUnif μ β γ m ℓ I))

/-- Deterministic nonnegativity of `coupledStableWeight` for `A > 0` and `γ ∈ (0, 1)`. -/
lemma coupledStableWeight_nonneg (μ : Measure ℝ) {A : ℝ} (β : ℝ) {γ : ℝ} (hA : 0 < A)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (m ℓ : ℕ) (u : ℕ → ℝ) (I : ℕ) :
    0 ≤ coupledStableWeight μ A β γ m ℓ u I := by
  let _ := isProbabilityMeasure_scaledPosStableMeasure (A := A) hγ0 hγ1
  exact mul_nonneg (inv_nonneg.mpr (stableAttractorScale_pos hA hγ1).le)
    (quantile_nonneg_of_Iio_zero (scaledPosStableMeasure_Iio_zero hA hγ0 hγ1) _)

/-- Almost surely under `unifSeqMeasure`, `coupledStableWeight` equals
`(stdPosStableMeasure γ).quantile (coupledBlockUnif ...)`. -/
lemma ae_coupledStableWeight_eq_std_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ} (hm : 0 < m) (ℓ I : ℕ) :
    ∀ᵐ u ∂unifSeqMeasure, coupledStableWeight μ A β γ m ℓ u I =
      (stdPosStableMeasure γ).quantile (coupledBlockUnif μ β γ m ℓ u I) :=
  (ae_of_ae_map (measurable_coupledBlockUnif μ β γ m ℓ I).aemeasurable (by
    rw [map_coupledBlockUnif_eval hac hμ0 hβ γ hm ℓ I]; exact ae_mem_Ioo_uniformMeasure)).mono
      fun _ hu ↦ by
    rw [coupledStableWeight_apply, scaledPosStableMeasure_quantile_eq hA hγ0 hγ1 hu,
      inv_mul_cancel_left₀ (stableAttractorScale_pos hA hγ1).ne']

private lemma map_scaledPosStable_quantile_uniform {A γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) : (uniformMeasure 0 1).map
      (fun v ↦ (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile v) =
      stdPosStableMeasure γ := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  exact (Measure.map_congr (ae_mem_Ioo_uniformMeasure.mono fun v hv ↦ by
    rw [scaledPosStableMeasure_quantile_eq hA hγ0 hγ1 hv,
      inv_mul_cancel_left₀ (stableAttractorScale_pos hA hγ1).ne'])).trans
    (map_quantile_uniformMeasure _)

/-- Under `unifSeqMeasure`, `(coupledStableWeight μ A β γ m ℓ u I.val)_{I : Fin N}` are i.i.d.
`stdPosStableMeasure γ`. -/
theorem map_coupledStableWeight {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ} (hm : 0 < m) (ℓ N : ℕ) :
    unifSeqMeasure.map (fun u (I : Fin N) ↦ coupledStableWeight μ A β γ m ℓ u I.val) =
      Measure.pi fun _ : Fin N ↦ stdPosStableMeasure γ := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  exact map_pi_comp_of_map_pi
    (fun v ↦ (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile v)
    (measurable_pi_iff.mpr fun I : Fin N ↦ measurable_coupledBlockUnif μ β γ m ℓ I.val)
    (measurable_const.mul (Measure.measurable_quantile _))
    (map_coupledBlockUnif hac hμ0 hβ γ hm ℓ N) (map_scaledPosStable_quantile_uniform hA hγ0 hγ1)

/-- Marginal law of `coupledStableWeight μ A β γ m ℓ u I`. -/
lemma map_coupledStableWeight_eval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ} (hm : 0 < m) (ℓ I : ℕ) :
    unifSeqMeasure.map (fun u ↦ coupledStableWeight μ A β γ m ℓ u I) = stdPosStableMeasure γ := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  exact map_eval_of_map_pi (measurable_coupledStableWeight μ A β γ m ℓ)
    (map_coupledStableWeight hac hμ0 hA hβ hγ0 hγ1 hm ℓ (I + 1))

/-- Pairwise joint law of `(coupledStableWeight ... I, coupledStableWeight ... J)` (`I ≠ J`). -/
lemma map_coupledStableWeight_pair {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ} (hm : 0 < m) (ℓ : ℕ) {I J : ℕ} (hIJ : I ≠ J) :
    unifSeqMeasure.map (fun u ↦ (coupledStableWeight μ A β γ m ℓ u I,
        coupledStableWeight μ A β γ m ℓ u J)) =
      (stdPosStableMeasure γ).prod (stdPosStableMeasure γ) := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  exact map_pair_of_map_pi hIJ (measurable_coupledStableWeight μ A β γ m ℓ)
    (map_coupledStableWeight hac hμ0 hA hβ hγ0 hγ1 hm ℓ (max I J + 1))

/-- Almost sure strict positivity of `coupledStableWeight μ A β γ m ℓ u I`. -/
lemma ae_pos_coupledStableWeight {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ} (hm : 0 < m) (ℓ I : ℕ) :
    ∀ᵐ u ∂unifSeqMeasure, 0 < coupledStableWeight μ A β γ m ℓ u I :=
  ae_of_ae_map (measurable_coupledStableWeight μ A β γ m ℓ I).aemeasurable (by
    rw [map_coupledStableWeight_eval hac hμ0 hA hβ hγ0 hγ1 hm ℓ I]
    exact ae_pos_stdPosStableMeasure hγ0 hγ1)

/-- **Lemma `lem:ht.coupling`(ii)** (direct quantile coupling on `unifSeqMeasure`). -/
theorem lem_ht_coupling_ii_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A β γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (m ℓ N : ℕ) :
    unifSeqMeasure.map (fun u (I : Fin N) ↦
        (rescaledBlockPowerLaw μ β γ m ℓ).quantile (u I.val)) =
      (Measure.pi fun _ : Fin N ↦ rescaledBlockPowerLaw μ β γ m ℓ) ∧
    unifSeqMeasure.map (fun u (I : Fin N) ↦
        (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile (u I.val)) =
      Measure.pi fun _ : Fin N ↦ stdPosStableMeasure γ := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  have hU_m : Measurable (fun u : ℕ → ℝ ↦ fun I : Fin N ↦ u I.val) :=
    measurable_pi_iff.mpr fun I ↦ measurable_pi_apply I.val
  exact ⟨map_pi_comp_of_map_pi (rescaledBlockPowerLaw μ β γ m ℓ).quantile hU_m
      (Measure.measurable_quantile _) (unifSeqMeasure_map_pi_eval N)
      (map_quantile_uniformMeasure _),
    map_pi_comp_of_map_pi
      (fun v ↦ (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile v) hU_m
      (measurable_const.mul (Measure.measurable_quantile _)) (unifSeqMeasure_map_pi_eval N)
      (map_scaledPosStable_quantile_uniform hA hγ0 hγ1)⟩

/-- Coupled 1-block quantile pair `(F_ℓ^←(v), σ_γ⁻¹ * F^←(v))`. -/
def coupledQuantilePair (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) (v : ℝ) : ℝ × ℝ :=
  ((rescaledBlockPowerLaw μ β γ m ℓ).quantile v,
    (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile v)

/-- Definitional unfolding of `coupledQuantilePair`. -/
lemma coupledQuantilePair_def (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) :
    coupledQuantilePair μ A β γ m ℓ = fun v ↦ ((rescaledBlockPowerLaw μ β γ m ℓ).quantile v,
      (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile v) := (rfl)

/-- Pointwise evaluation of `coupledQuantilePair`. -/
@[simp] lemma coupledQuantilePair_apply (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) (v : ℝ) :
    coupledQuantilePair μ A β γ m ℓ v = ((rescaledBlockPowerLaw μ β γ m ℓ).quantile v,
      (stableAttractorScale A γ)⁻¹ * (scaledPosStableMeasure A γ).quantile v) := (rfl)

private lemma measurable_coupledQuantilePair (μ : Measure ℝ) (A β γ : ℝ) (m ℓ : ℕ) :
    Measurable (coupledQuantilePair μ A β γ m ℓ) :=
  (Measure.measurable_quantile _).prodMk (measurable_const.mul (Measure.measurable_quantile _))

private lemma measurable_coupledPair (μ : Measure ℝ) (A β γ : ℝ) (m ℓ I : ℕ) :
    Measurable fun u : ℕ → ℝ ↦
      (coupledBlockWeight μ β γ m ℓ u I, coupledStableWeight μ A β γ m ℓ u I) :=
  (measurable_coupledBlockWeight μ β γ m ℓ I).prodMk
    (measurable_coupledStableWeight μ A β γ m ℓ I)

/-- Pushforward law of the 1-block coupled pair `(X̂_I^{(ℓ)}, Ŷ_I^{(ℓ)})`. -/
lemma map_coupledBlockPair {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m) (ℓ I : ℕ) :
    unifSeqMeasure.map (fun u ↦
        (coupledBlockWeight μ β γ m ℓ u I, coupledStableWeight μ A β γ m ℓ u I)) =
      (uniformMeasure 0 1).map (coupledQuantilePair μ A β γ m ℓ) := by
  have hmm := Measure.map_map (μ := unifSeqMeasure) (measurable_coupledQuantilePair μ A β γ m ℓ)
    (measurable_coupledBlockUnif μ β γ m ℓ I)
  rw [map_coupledBlockUnif_eval hac hμ0 hβ γ hm ℓ I] at hmm
  exact (Measure.map_congr ((ae_coupledBlockWeight_eq_quantile (μ := μ) β γ m ℓ I).mono
    fun _ hu ↦ by simp only [Function.comp_apply, coupledQuantilePair_apply, hu,
      coupledStableWeight_apply])).trans hmm.symm

/-- Pushforward law of the 2-block coupled pairs `((X̂_I, Ŷ_I), (X̂_J, Ŷ_J))` (`I ≠ J`). -/
lemma map_coupledBlockPairs {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m) (ℓ : ℕ)
    {I J : ℕ} (hIJ : I ≠ J) :
    unifSeqMeasure.map (fun u ↦
        ((coupledBlockWeight μ β γ m ℓ u I, coupledStableWeight μ A β γ m ℓ u I),
         (coupledBlockWeight μ β γ m ℓ u J, coupledStableWeight μ A β γ m ℓ u J))) =
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map fun p : ℝ × ℝ ↦
        (coupledQuantilePair μ A β γ m ℓ p.1, coupledQuantilePair μ A β γ m ℓ p.2) := by
  have hφ := measurable_coupledQuantilePair μ A β γ m ℓ
  have hmm := Measure.map_map (μ := unifSeqMeasure)
    ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd))
    ((measurable_coupledBlockUnif μ β γ m ℓ I).prodMk (measurable_coupledBlockUnif μ β γ m ℓ J))
  rw [map_pair_of_map_pi hIJ (measurable_coupledBlockUnif μ β γ m ℓ)
    (map_coupledBlockUnif hac hμ0 hβ γ hm ℓ (max I J + 1))] at hmm
  refine (Measure.map_congr ?_).trans hmm.symm
  filter_upwards [ae_coupledBlockWeight_eq_quantile (μ := μ) β γ m ℓ I,
    ae_coupledBlockWeight_eq_quantile (μ := μ) β γ m ℓ J] with _ huI huJ
  simp only [Function.comp_apply, coupledQuantilePair_apply, huI, huJ, coupledStableWeight_apply]

/-- 1-block `unifSeqMeasure` integral reduction to `uniformMeasure 0 1` independent of `L`. -/
theorem integral_coupledBlockPair_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m) (ℓ I : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f (coupledBlockWeight μ β γ m ℓ u I,
        coupledStableWeight μ A β γ m ℓ u I) ∂unifSeqMeasure =
      ∫ v, f (coupledQuantilePair μ A β γ m ℓ v) ∂uniformMeasure 0 1 := by
  have h1 := integral_map (μ := unifSeqMeasure)
    (measurable_coupledPair μ A β γ m ℓ I).aemeasurable hf.aestronglyMeasurable
  rw [map_coupledBlockPair hac hμ0 hβ hm ℓ I] at h1
  exact h1.symm.trans (integral_map (μ := uniformMeasure 0 1)
    (measurable_coupledQuantilePair μ A β γ m ℓ).aemeasurable hf.aestronglyMeasurable)

/-- 2-block `unifSeqMeasure` integral reduction (`I ≠ J`) independent of `L`. -/
theorem integral_coupledBlockPairs_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m) (ℓ : ℕ)
    {I J : ℕ} (hIJ : I ≠ J) {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : Measurable f) :
    ∫ u, f ((coupledBlockWeight μ β γ m ℓ u I, coupledStableWeight μ A β γ m ℓ u I),
        (coupledBlockWeight μ β γ m ℓ u J, coupledStableWeight μ A β γ m ℓ u J))
        ∂unifSeqMeasure =
      ∫ p : ℝ × ℝ, f (coupledQuantilePair μ A β γ m ℓ p.1, coupledQuantilePair μ A β γ m ℓ p.2)
        ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)) := by
  have hφ := measurable_coupledQuantilePair μ A β γ m ℓ
  have h1 := integral_map (μ := unifSeqMeasure) ((measurable_coupledPair μ A β γ m ℓ I).prodMk
    (measurable_coupledPair μ A β γ m ℓ J)).aemeasurable hf.aestronglyMeasurable
  rw [map_coupledBlockPairs hac hμ0 hβ hm ℓ hIJ] at h1
  exact h1.symm.trans (integral_map (μ := (uniformMeasure 0 1).prod (uniformMeasure 0 1))
    ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd)).aemeasurable
    hf.aestronglyMeasurable)

private lemma measurable_invConnKernel (V : Type*) [Fintype V] (a b : ℝ) :
    Measurable (fun x : V → ℝ ↦ loopyGraphMeasure V (connProbOfIntensity (invEdgeIntensity a)
      (invEdgeIntensity_symm a) (invLoopIntensity b) x)) := by
  refine (measurable_loopyGraphMeasure V).comp (measurable_connProbOfIntensity _ _ _ ?_ ?_)
  · rw [show Function.uncurry (invEdgeIntensity a) = fun p : ℝ × ℝ ↦ a * p.1 * p.2 from
      funext fun ⟨x, y⟩ ↦ invEdgeIntensity_def a x y]; fun_prop
  · rw [show invLoopIntensity b = fun x : ℝ ↦ b * x from funext (invLoopIntensity_def b)]
    fun_prop

/-- **Lemma `lem:ht.graph-laws` (measure bind form)**: binding the conditional coupled graph laws
over `unifSeqMeasure` yields the annealed block-power and annealed stable-law graph measures. -/
theorem lem_ht_graph_laws_bind {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (B C δ η : ℝ) {m : ℕ} (hm : 2 ≤ m) (L ℓ : ℕ) :
    unifSeqMeasure.bind (fun u ↦ loopyGraphMeasure (Fin (m ^ (L - ℓ)))
        (connProbOfIntensity (invEdgeIntensity B) (invEdgeIntensity_symm B)
          (invLoopIntensity C) (fun I ↦ coupledBlockWeight μ β (α / β) m ℓ u I.val))) =
      annealedLoopyGraphMeasure (Fin (m ^ (L - ℓ))) (rescaledBlockPowerLaw μ β (α / β) m ℓ)
        (invEdgeIntensity B) (invEdgeIntensity_symm B) (invLoopIntensity C) ∧
    unifSeqMeasure.bind (fun u ↦ loopyGraphMeasure (Fin (m ^ (L - ℓ)))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (fun I ↦ coupledStableWeight μ A β (α / β) m ℓ u I.val))) =
      annealedLoopyGraphMeasure (Fin (m ^ (L - ℓ))) (stdPosStableMeasure (α / β))
        (invEdgeIntensity δ) (invEdgeIntensity_symm δ) (invLoopIntensity η) := by
  have hβ := hα.trans hαβ; have hm0 : 0 < m := by omega
  let V := Fin (m ^ (L - ℓ))
  exact ⟨by rw [annealedLoopyGraphMeasure_def, ← map_coupledBlockWeight (μ := μ) β (α / β) m ℓ
        (m ^ (L - ℓ)), Measure.bind_map (measurable_pi_iff.mpr fun I : V ↦
        measurable_coupledBlockWeight μ β (α / β) m ℓ I.val).aemeasurable
        (measurable_invConnKernel V B C).aemeasurable],
    by rw [annealedLoopyGraphMeasure_def, ← map_coupledStableWeight hac hμ0 hA hβ (div_pos hα hβ)
        ((div_lt_one hβ).mpr hαβ) hm0 ℓ (m ^ (L - ℓ)), Measure.bind_map (measurable_pi_iff.mpr
        fun I : V ↦ measurable_coupledStableWeight μ A β (α / β) m ℓ I.val).aemeasurable
        (measurable_invConnKernel V δ η).aemeasurable]⟩

/-- **Lemma `lem:ht.graph-laws`**: expectations over `unifSeqMeasure` of the conditional graph
probabilities equal the corresponding annealed graph probabilities. -/
theorem lem_ht_graph_laws {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (B C δ η : ℝ) {m : ℕ} (hm : 2 ≤ m) (L ℓ : ℕ)
    {s : Set (Sym2 (Fin (m ^ (L - ℓ))) → Bool)} (hs : MeasurableSet s) :
    (∫ u, (loopyGraphMeasure (Fin (m ^ (L - ℓ)))
        (connProbOfIntensity (invEdgeIntensity B) (invEdgeIntensity_symm B)
          (invLoopIntensity C)
          (fun I ↦ coupledBlockWeight μ β (α / β) m ℓ u I.val))).real s ∂unifSeqMeasure =
      (annealedLoopyGraphMeasure (Fin (m ^ (L - ℓ))) (rescaledBlockPowerLaw μ β (α / β) m ℓ)
        (invEdgeIntensity B) (invEdgeIntensity_symm B) (invLoopIntensity C)).real s) ∧
    (∫ u, (loopyGraphMeasure (Fin (m ^ (L - ℓ)))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η)
          (fun I ↦ coupledStableWeight μ A β (α / β) m ℓ u I.val))).real s ∂unifSeqMeasure =
      (annealedLoopyGraphMeasure (Fin (m ^ (L - ℓ))) (stdPosStableMeasure (α / β))
        (invEdgeIntensity δ) (invEdgeIntensity_symm δ) (invLoopIntensity η)).real s) := by
  let V := Fin (m ^ (L - ℓ))
  rcases lem_ht_graph_laws_bind hac hμ0 hA hα hαβ B C δ η hm L ℓ with ⟨hb1, hb2⟩
  have heval : ∀ (K : (ℕ → ℝ) → Measure (Sym2 V → Bool)), Measurable K →
      (∀ u, IsProbabilityMeasure (K u)) →
      ∫ u, (K u).real s ∂unifSeqMeasure = (unifSeqMeasure.bind K).real s := fun K hKm hKp ↦ by
    rw [Measure.real, Measure.bind_apply (m := unifSeqMeasure) hs hKm.aemeasurable]
    exact MeasureTheory.integral_toReal ((Measure.measurable_coe hs).comp hKm).aemeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        let _ := hKp u; exact (prob_le_one (s := s)).trans_lt ENNReal.one_lt_top)
  refine ⟨(heval _ ((measurable_invConnKernel V B C).comp (measurable_pi_iff.mpr fun I ↦
    measurable_coupledBlockWeight μ β (α / β) m ℓ I.val)) fun _ ↦ by dsimp; infer_instance).trans
      (congrArg (fun M ↦ Measure.real M s) hb1),
    (heval _ ((measurable_invConnKernel V δ η).comp (measurable_pi_iff.mpr fun I ↦
    measurable_coupledStableWeight μ A β (α / β) m ℓ I.val)) fun _ ↦ by
      dsimp; infer_instance).trans (congrArg (fun M ↦ Measure.real M s) hb2)⟩

end CoupledRealizations

/-! ### Exact negative moments of `stdPosStableMeasure γ` (`lem:ht.negmom`) -/

section NegativeStableMoments

/-- Extended negative `r`-th moment `∫⁻ y, ofReal (y ^ (-r)) ∂stdPosStableMeasure γ`. -/
theorem lintegral_rpow_neg_stdPosStableMeasure {γ r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : 0 < r) : ∫⁻ y, ENNReal.ofReal (y ^ (-r)) ∂stdPosStableMeasure γ =
      ENNReal.ofReal (Real.Gamma (r / γ) / (γ * Real.Gamma r)) := by
  let ν := stdPosStableMeasure γ; let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  have hae_pos : ∀ᵐ y ∂ν, 0 < y := ae_pos_stdPosStableMeasure hγ0 hγ1
  have hG : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hlhs : ENNReal.ofReal (Real.Gamma r) * ∫⁻ y, ENNReal.ofReal (y ^ (-r)) ∂ν =
      ∫⁻ y, (∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam * y)))) ∂ν := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (hae_pos.mono fun y hy ↦ ?_); dsimp only
    have hint : IntegrableOn (fun lam : ℝ ↦ lam ^ (r - 1) * Real.exp (-(y * lam)))
        (Set.Ioi 0) volume := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := r - 1)
        (b := y) (by linarith) zero_lt_one hy).congr_fun
        (fun _ _ ↦ by dsimp only; rw [Real.rpow_one, neg_mul]) measurableSet_Ioi
    have hlint := (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem
      measurableSet_Ioi fun _ hlam ↦ mul_nonneg (Real.rpow_nonneg hlam.out.le _)
        (Real.exp_nonneg _))).symm
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hr hy, one_div, Real.inv_rpow hy.le,
      ← Real.rpow_neg hy.le, ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), mul_comm] at hlint
    rw [← hlint]
    exact setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by rw [mul_comm y lam]
  have hswap : ENNReal.ofReal (Real.Gamma r) * ∫⁻ y, ENNReal.ofReal (y ^ (-r)) ∂ν =
      ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam ^ γ))) := by
    rw [hlhs, MeasureTheory.lintegral_lintegral_swap (f := fun y lam ↦
      ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam * y)))) (ENNReal.measurable_ofReal.comp
        ((measurable_snd.pow_const (r - 1)).mul (Real.measurable_exp.comp
          (measurable_snd.mul measurable_fst).neg))).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
    have hint_ν := Integrable.of_bound (μ := ν) (by fun_prop : Measurable fun y : ℝ ↦
      Real.exp (-(lam * y))).aestronglyMeasurable 1 (hae_pos.mono fun _ hy ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith))
    rw [show (fun y : ℝ ↦ ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam * y)))) =
        fun y ↦ ENNReal.ofReal (lam ^ (r - 1)) * ENNReal.ofReal (Real.exp (-(lam * y))) from
        funext fun _ ↦ ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hint_ν
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
      laplace_stdPosStableMeasure hγ0 hγ1 hlam.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
  have hrhs : ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam ^ γ))) =
      ENNReal.ofReal (Real.Gamma (r / γ) / γ) := by
    rw [← show ∫ lam in Set.Ioi (0 : ℝ), lam ^ (r - 1) * Real.exp (-(lam ^ γ)) =
        Real.Gamma (r / γ) / γ by simpa [one_div, neg_one_mul, sub_add_cancel, div_eq_inv_mul]
          using integral_rpow_mul_exp_neg_mul_rpow hγ0 (by linarith : -1 < r - 1) zero_lt_one]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := γ)
      (s := r - 1) (b := 1) (by linarith) hγ0 zero_lt_one).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_one_mul]) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hlam ↦
        mul_nonneg (Real.rpow_nonneg hlam.out.le _) (Real.exp_nonneg _))).symm
  rw [hrhs] at hswap
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hG).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [hswap, ← ENNReal.ofReal_mul hG.le]; congr 1; field_simp [hγ0.ne', hG.ne']

/-- Integrability of `y ↦ y ^ (-r)` under `stdPosStableMeasure γ` for `γ ∈ (0, 1)`, `r > 0`. -/
theorem integrable_rpow_neg_stdPosStableMeasure {γ r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : 0 < r) : Integrable (fun y : ℝ ↦ y ^ (-r)) (stdPosStableMeasure γ) := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  refine ⟨(measurable_id.pow_const (-r)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae ((ae_pos_stdPosStableMeasure hγ0 hγ1).mono
    fun _ hy ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg hy.le _)),
    lintegral_rpow_neg_stdPosStableMeasure hγ0 hγ1 hr]; exact ENNReal.ofReal_lt_top

/-- **Lemma `lem:ht.negmom` (exact negative moments)**:
`∫ y, y ^ (-r) ∂stdPosStableMeasure γ = Γ(r / γ) / (γ * Γ(r))`. -/
theorem integral_rpow_neg_stdPosStableMeasure {γ r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : 0 < r) :
    ∫ y, y ^ (-r) ∂stdPosStableMeasure γ = Real.Gamma (r / γ) / (γ * Real.Gamma r) := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_pos_stdPosStableMeasure hγ0 hγ1).mono fun _ hy ↦
    Real.rpow_nonneg hy.le _) (measurable_id.pow_const (-r)).aestronglyMeasurable,
    lintegral_rpow_neg_stdPosStableMeasure hγ0 hγ1 hr, ENNReal.toReal_ofReal (by positivity)]

/-- Integrability of `(δ * Y₁ * Y₂)⁻¹` on the product law `(stdPosStableMeasure γ).prod ...`. -/
theorem integrable_inv_edge_stdPosStableMeasure {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Integrable (fun p : ℝ × ℝ ↦ (δ * p.1 * p.2)⁻¹)
      ((stdPosStableMeasure γ).prod (stdPosStableMeasure γ)) := by
  have hint1 : Integrable (fun y : ℝ ↦ y⁻¹) (stdPosStableMeasure γ) := by
    simpa [Real.rpow_neg_one] using integrable_rpow_neg_stdPosStableMeasure hγ0 hγ1 one_pos
  exact ((hint1.mul_prod hint1).const_mul δ⁻¹).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_inv, mul_inv]; ring)

/-- Integrability of `((δ * Y ^ 2 + η * Y) / 2)⁻¹` under `stdPosStableMeasure γ`. -/
theorem integrable_inv_loop_stdPosStableMeasure {γ δ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ : 0 < δ) (hη : 0 ≤ η) :
    Integrable (fun y : ℝ ↦ ((δ * y ^ 2 + η * y) / 2)⁻¹) (stdPosStableMeasure γ) := by
  refine ((integrable_rpow_neg_stdPosStableMeasure hγ0 hγ1 two_pos).const_mul (2 / δ)).mono'
    (by fun_prop) ((ae_pos_stdPosStableMeasure hγ0 hγ1).mono fun y hy ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc ((δ * y ^ 2 + η * y) / 2)⁻¹ ≤ ((δ * y ^ 2) / 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
    _ = (2 / δ) * y ^ (-2 : ℝ) := by rw [inv_div, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy.le, Real.rpow_natCast]; ring

/-- **Lemma `lem:ht.negmom`**: finite negative moments and inverse-intensity integrability for
`stdPosStableMeasure γ`. -/
theorem lem_ht_negmom {γ r δ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r)
    (hδ : 0 < δ) (hη : 0 ≤ η) :
    Integrable (fun y : ℝ ↦ y ^ (-r)) (stdPosStableMeasure γ) ∧
    (∫ y, y ^ (-r) ∂stdPosStableMeasure γ = Real.Gamma (r / γ) / (γ * Real.Gamma r)) ∧
    Integrable (fun p : ℝ × ℝ ↦ (δ * p.1 * p.2)⁻¹)
      ((stdPosStableMeasure γ).prod (stdPosStableMeasure γ)) ∧
    Integrable (fun y : ℝ ↦ ((δ * y ^ 2 + η * y) / 2)⁻¹) (stdPosStableMeasure γ) :=
  ⟨integrable_rpow_neg_stdPosStableMeasure hγ0 hγ1 hr,
    integral_rpow_neg_stdPosStableMeasure hγ0 hγ1 hr,
    integrable_inv_edge_stdPosStableMeasure hγ0 hγ1,
    integrable_inv_loop_stdPosStableMeasure hγ0 hγ1 hδ hη⟩

end NegativeStableMoments

end Papers.arxiv_2607_12459
