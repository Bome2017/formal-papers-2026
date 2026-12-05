module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2609_08794.PosThetaSmall
public import Papers.arxiv_2609_08794.PosThetaLarge
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stationary AR(1) Laws and Uniform Eigenfunction Bounds for $\theta > 0$

Defines the i.i.d. $\mathrm{Exp}(1)$ sequence law `expSeqMeasure` and the AR(1) stationary
measures `posSmallAR1Law` and `posLargeAR1Law`, establishes the recursive and infinite-product
characteristic-function identities for `posSmallAR1Law`, and deduces uniform upper bounds on the
right eigenfunctions `hPosSmall` and `hPosLarge` from the persistence asymptotics of
`arXiv:2609.08794`.

## Main declarations

- `expSeqMeasure`, `posSmallAR1Law`, `posLargeAR1Law`: i.i.d. $\mathrm{Exp}(1)$ product measure and
  AR(1) stationary laws for $0 < \theta < 1$ and $\theta > 1$.
- `charFun_posSmallAR1Law_recur`, `charFun_posSmallAR1Law`: recursive and infinite-product
  characteristic-function formulas for `posSmallAR1Law θ`.
- `exists_bound_hPosSmall`, `exists_bound_hPosLarge`: uniform upper bounds on `hPosSmall` and
  `hPosLarge`.

## Source correspondence

Corresponds to the AR(1) characteristic-function analysis and boundedness step of Section 3.4
`\ref{invariant distributions}` (lines 1034--1150) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### 1. Canonical i.i.d. $\mathrm{Exp}(1)$ sequence and AR(1) stationary laws -/

/-- Canonical probability measure of an i.i.d. sequence $(E_{k+1})_{k \ge 0}$ of standard
$\mathrm{Exp}(1)$ random variables on `ℕ → ℝ`. -/
noncomputable def expSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)

lemma expSeqMeasure_def :
    expSeqMeasure = Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) := by
  rfl

lemma isProbabilityMeasure_expSeqMeasure : IsProbabilityMeasure expSeqMeasure := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [expSeqMeasure_def]
  infer_instance

/-- Stationary AR(1) law
$\mathbb{P}\!\left((1 - \theta) \sum_{k=0}^\infty \theta^k E_{k+1} \in \cdot\right)$ on
$\mathbb{R}$ for $0 < \theta < 1$. -/
noncomputable def posSmallAR1Law (θ : ℝ) : Measure ℝ :=
  expSeqMeasure.map (fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * ω k)

lemma posSmallAR1Law_def (θ : ℝ) :
    posSmallAR1Law θ = expSeqMeasure.map (fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * ω k) := by
  rfl

/-- Reflected AR(1) stationary law
$\mathbb{P}\!\left(-(1 - \theta^{-1}) \sum_{k=0}^\infty \theta^{-k} E_{k+1} \in \cdot\right)$ on
$\mathbb{R}$ for $\theta > 1$. -/
noncomputable def posLargeAR1Law (θ : ℝ) : Measure ℝ :=
  (posSmallAR1Law θ⁻¹).map Neg.neg

lemma posLargeAR1Law_def (θ : ℝ) :
    posLargeAR1Law θ = (posSmallAR1Law θ⁻¹).map Neg.neg := by
  rfl

private lemma expSeqMeasure_ae_pos :
    ∀ᵐ ω ∂expSeqMeasure, ∀ k : ℕ, 0 < ω k := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_all_iff]
  intro k
  have hmap : expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k) = ProbabilityTheory.expMeasure 1 := by
    rw [expSeqMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k
  have hae : ∀ᵐ x ∂(expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k)), 0 < x := by
    rw [hmap]
    exact TauCeti.Probability.ae_pos_expMeasure 1
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ioi).mp hae

private lemma expSeqMeasure_ae_summable {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᵐ ω ∂expSeqMeasure, Summable fun k : ℕ ↦ θ ^ k * ω k := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure expSeqMeasure := isProbabilityMeasure_expSeqMeasure
  let f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (θ ^ k * |ω k|)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    (measurable_const.mul
      (continuous_abs.measurable.comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) k))).ennreal_ofReal
  have hid_int : ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ProbabilityTheory.expMeasure 1 = 1 := by
    have hcongr : (fun x : ℝ ↦ ENNReal.ofReal |x|) =ᵐ[ProbabilityTheory.expMeasure 1]
        fun x : ℝ ↦ ENNReal.ofReal x := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      rw [abs_of_pos hx]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1)
        (by
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
          exact hx.le),
      TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one, ENNReal.ofReal_one]
  have hterm : ∀ k : ℕ, ∫⁻ ω, f k ω ∂expSeqMeasure = ENNReal.ofReal (θ ^ k) := by
    intro k
    have hmap : expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k) = ProbabilityTheory.expMeasure 1 := by
      rw [expSeqMeasure_def]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k
    have hle : (fun ω : ℕ → ℝ ↦ f k ω) =
        fun ω ↦ ENNReal.ofReal (θ ^ k) * ENNReal.ofReal |ω k| := by
      ext ω
      simp [f, ENNReal.ofReal_mul (pow_nonneg hθ0.le k)]
    have hmeas_g : Measurable fun x : ℝ ↦ ENNReal.ofReal |x| :=
      continuous_abs.measurable.ennreal_ofReal
    rw [hle, ← lintegral_map (hmeas_g.const_mul (ENNReal.ofReal (θ ^ k)))
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) k),
      hmap, lintegral_const_mul _ hmeas_g, hid_int, mul_one]
  have hlint_fin : ∫⁻ ω, ∑' k : ℕ, f k ω ∂expSeqMeasure ≠ ⊤ := by
    rw [lintegral_tsum (fun k ↦ (hf_meas k).aemeasurable)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hθ0.le k)
      (summable_geometric_of_lt_one hθ0.le hθ1)]
    exact ENNReal.ofReal_ne_top
  have hlt_top := ae_lt_top (Measurable.tsum hf_meas) hlint_fin
  filter_upwards [hlt_top, expSeqMeasure_ae_pos] with ω hω hpos
  have hs_abs : Summable fun k : ℕ ↦ θ ^ k * |ω k| := by
    refine summable_of_sum_le (fun k ↦ mul_nonneg (pow_nonneg hθ0.le k) (abs_nonneg _))
      (c := (∑' k : ℕ, f k ω).toReal) fun u ↦ ?_
    have hsum_le : ∑ k ∈ u, f k ω ≤ ∑' k : ℕ, f k ω := sum_le_tsum u
    have hsum_eq : ∑ k ∈ u, f k ω = ENNReal.ofReal (∑ k ∈ u, θ ^ k * |ω k|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hθ0.le k) (abs_nonneg _)]
    rw [hsum_eq] at hsum_le
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hsum_le
  refine hs_abs.congr fun k ↦ ?_
  rw [abs_of_pos (hpos k)]

private lemma aemeasurable_posSmall_sum {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    AEMeasurable (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * ω k) expSeqMeasure := by
  have hpartial : ∀ N : ℕ,
      AEMeasurable (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑ k ∈ Finset.range N, θ ^ k * ω k)
        expSeqMeasure := fun N ↦
    (measurable_const.mul
      (Finset.measurable_sum (Finset.range N) fun k _ ↦
        measurable_const.mul (measurable_pi_apply k))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hpartial ?_
  filter_upwards [expSeqMeasure_ae_summable hθ0 hθ1] with ω hω
  exact (hω.hasSum.tendsto_sum_nat).const_mul (1 - θ)

lemma isProbabilityMeasure_posSmallAR1Law {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsProbabilityMeasure (posSmallAR1Law θ) := by
  have : IsProbabilityMeasure expSeqMeasure := isProbabilityMeasure_expSeqMeasure
  rw [posSmallAR1Law_def]
  exact (Measure.isProbabilityMeasure_map_iff (aemeasurable_posSmall_sum hθ0 hθ1)).mpr inferInstance

lemma posSmallAR1Law_ae_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᵐ x ∂(posSmallAR1Law θ), 0 < x := by
  rw [posSmallAR1Law_def,
    ae_map_iff (aemeasurable_posSmall_sum hθ0 hθ1) measurableSet_Ioi]
  filter_upwards [expSeqMeasure_ae_pos, expSeqMeasure_ae_summable hθ0 hθ1] with ω hpos hsum
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h0_lt : 0 < ∑' k : ℕ, θ ^ k * ω k := by
    have hle : θ ^ 0 * ω 0 ≤ ∑' k : ℕ, θ ^ k * ω k :=
      hsum.le_tsum 0 fun k _ ↦ mul_nonneg (pow_nonneg hθ0.le k) (hpos k).le
    have h0 : 0 < θ ^ 0 * ω 0 := by simpa using hpos 0
    exact lt_of_lt_of_le h0 hle
  exact mul_pos h1θ h0_lt

lemma posLargeAR1Law_eq_map_neg_tsum {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : 1 < θ) :
    posLargeAR1Law θ = expSeqMeasure.map (fun ω ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * ω k) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ1
  have hae := aemeasurable_posSmall_sum hinv0 hinv1
  have heq : (fun ω : ℕ → ℝ ↦ -((1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * ω k)) =
      fun ω : ℕ → ℝ ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * ω k :=
    funext fun ω ↦ by ring
  have hcomp : AEMeasurable (fun ω : ℕ → ℝ ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * ω k)
      expSeqMeasure :=
    (measurable_neg.comp_aemeasurable hae).congr (ae_of_all _ fun ω ↦ congrFun heq ω)
  ext s hs
  rw [posLargeAR1Law_def, posSmallAR1Law_def, Measure.map_apply measurable_neg hs,
    Measure.map_apply_of_aemeasurable hae (measurable_neg hs),
    Measure.map_apply_of_aemeasurable hcomp hs, ← Set.preimage_comp,
    show Neg.neg ∘ (fun ω : ℕ → ℝ ↦ (1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * ω k) =
      fun ω : ℕ → ℝ ↦ -(1 - θ⁻¹) * ∑' k : ℕ, θ⁻¹ ^ k * ω k from heq]

lemma isProbabilityMeasure_posLargeAR1Law {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : 1 < θ) :
    IsProbabilityMeasure (posLargeAR1Law θ) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ1
  have : IsProbabilityMeasure (posSmallAR1Law θ⁻¹) :=
    isProbabilityMeasure_posSmallAR1Law hinv0 hinv1
  rw [posLargeAR1Law_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

lemma posLargeAR1Law_ae_neg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : 1 < θ) :
    ∀ᵐ x ∂(posLargeAR1Law θ), x < 0 := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ1
  rw [posLargeAR1Law_def, ae_map_iff measurable_neg.aemeasurable measurableSet_Iio]
  filter_upwards [posSmallAR1Law_ae_pos hinv0 hinv1] with x hx
  exact neg_lt_zero.mpr hx

private lemma charFun_partialSum_expSeqMeasure (θ : ℝ) (N : ℕ) (t : ℝ) :
    charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑ k ∈ Finset.range N, θ ^ k * ω k))
        t =
      ∏ k ∈ Finset.range N, (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * t : ℝ)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ θ ^ k * ω k
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ measurable_const.mul (measurable_pi_apply k)
  have hindep : iIndepFun X expSeqMeasure := by
    rw [expSeqMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun k (x : ℝ) ↦ θ ^ k * x)
      fun k ↦ measurable_const.mul measurable_id
  have hsum_meas : Measurable fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, X k ω :=
    Finset.measurable_sum (Finset.range N) fun k _ ↦ hX_meas k
  have hmap_mul :
      charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑ k ∈ Finset.range N, X k ω)) t =
        charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, X k ω))
          ((1 - θ) * t) :=
    charFun_map_mul_comp hsum_meas.aemeasurable (1 - θ) t
  have hindep_s : iIndepFun ((Finset.range N).restrict X) expSeqMeasure :=
    hindep.precomp (g := (Subtype.val : Finset.range N → ℕ)) Subtype.coe_injective
  have hprod := congrArg (fun f : ℝ → ℂ ↦ f ((1 - θ) * t))
    (iIndepFun.charFun_map_fun_finsetSum_eq_prod
      (fun k _ ↦ (hX_meas k).aemeasurable) hindep_s)
  simp only [Finset.prod_apply] at hprod
  rw [hmap_mul, hprod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmap_k : expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k) = ProbabilityTheory.expMeasure 1 := by
    rw [expSeqMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k
  have hX_k :
      charFun (expSeqMeasure.map (X k)) ((1 - θ) * t) =
        charFun (ProbabilityTheory.expMeasure 1) ((1 - θ) * θ ^ k * t) := by
    have hcomp : charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ θ ^ k * ω k)) ((1 - θ) * t) =
        charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k)) (θ ^ k * ((1 - θ) * t)) :=
      charFun_map_mul_comp (measurable_pi_apply k).aemeasurable (θ ^ k) ((1 - θ) * t)
    change charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ θ ^ k * ω k)) ((1 - θ) * t) = _
    rw [hcomp, hmap_k]
    congr 1
    ring
  rw [hX_k, TauCeti.Probability.charFun_expMeasure zero_lt_one]
  simp only [Complex.ofReal_one]

private lemma tendsto_charFun_partialSum_posSmall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑ k ∈ Finset.range N, θ ^ k * ω k))
          t)
      atTop (𝓝 (charFun (posSmallAR1Law θ) t)) := by
  have : IsProbabilityMeasure expSeqMeasure := isProbabilityMeasure_expSeqMeasure
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ (1 - θ) * ∑ k ∈ Finset.range N, θ ^ k * ω k
  let S_inf : (ℕ → ℝ) → ℝ := fun ω ↦ (1 - θ) * ∑' k : ℕ, θ ^ k * ω k
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N ↦
    measurable_const.mul (Finset.measurable_sum (Finset.range N) fun k _ ↦
      measurable_const.mul (measurable_pi_apply k))
  have hcont : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul_const Complex.I)
  have hrew : ∀ N : ℕ,
      charFun (expSeqMeasure.map (S N)) t =
        ∫ ω : ℕ → ℝ, Complex.exp ((t : ℂ) * (S N ω : ℂ) * Complex.I) ∂expSeqMeasure := fun N ↦ by
    rw [charFun_apply_real, integral_map (hS_meas N).aemeasurable hcont.aestronglyMeasurable]
  have hlim_eq :
      charFun (posSmallAR1Law θ) t =
        ∫ ω : ℕ → ℝ, Complex.exp ((t : ℂ) * (S_inf ω : ℂ) * Complex.I) ∂expSeqMeasure := by
    rw [posSmallAR1Law_def, charFun_apply_real,
      integral_map (aemeasurable_posSmall_sum hθ0 hθ1) hcont.aestronglyMeasurable]
  have hrew' :
      (fun N : ℕ ↦
        charFun (expSeqMeasure.map (fun ω : ℕ → ℝ ↦ (1 - θ) * ∑ k ∈ Finset.range N, θ ^ k * ω k))
          t) =
        fun N : ℕ ↦
          ∫ ω : ℕ → ℝ, Complex.exp ((t : ℂ) * (S N ω : ℂ) * Complex.I) ∂expSeqMeasure :=
    funext hrew
  rw [hrew', hlim_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro N
    exact (hcont.measurable.comp (hS_meas N)).aestronglyMeasurable
  · intro N
    refine ae_of_all _ fun ω ↦ ?_
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [expSeqMeasure_ae_summable hθ0 hθ1] with ω hω
    have htend : Tendsto (fun N : ℕ ↦ S N ω) atTop (𝓝 (S_inf ω)) :=
      (hω.hasSum.tendsto_sum_nat).const_mul (1 - θ)
    exact hcont.continuousAt.tendsto.comp htend

/-- Recursive characteristic-function identity for `posSmallAR1Law θ` when $0 < \theta < 1$:
$\varphi(t) = \varphi(\theta t) \cdot \frac{1}{1 - i (1 - \theta) t}$. -/
theorem charFun_posSmallAR1Law_recur {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℝ) :
    charFun (posSmallAR1Law θ) t =
      charFun (posSmallAR1Law θ) (θ * t) *
        ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))) := by
  have hLHS : Tendsto
      (fun N : ℕ ↦
        ∏ k ∈ Finset.range (N + 1),
          (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * t : ℝ)))
      atTop (𝓝 (charFun (posSmallAR1Law θ) t)) := by
    have h := (tendsto_charFun_partialSum_posSmall hθ0 hθ1 t).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    exact charFun_partialSum_expSeqMeasure θ (N + 1) t
  have hRHS : Tendsto
      (fun N : ℕ ↦
        (∏ k ∈ Finset.range N,
          (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * (θ * t) : ℝ))) *
          ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))))
      atTop
      (𝓝 (charFun (posSmallAR1Law θ) (θ * t) *
        ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))))) := by
    have h := (tendsto_charFun_partialSum_posSmall hθ0 hθ1 (θ * t)).mul_const
      ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ)))
    refine h.congr fun N ↦ ?_
    rw [charFun_partialSum_expSeqMeasure θ N (θ * t)]
  have hEq : (fun N : ℕ ↦
        ∏ k ∈ Finset.range (N + 1),
          (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * t : ℝ))) =
      fun N : ℕ ↦
        (∏ k ∈ Finset.range N,
          (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * (θ * t) : ℝ))) *
          ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))) := by
    ext N
    rw [Finset.prod_range_succ']
    simp only [pow_zero, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show (1 - θ) * θ ^ (k + 1) * t = (1 - θ) * θ ^ k * (θ * t) by rw [pow_succ']; ring]
  rw [hEq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Infinite-product characteristic function of `posSmallAR1Law θ` for $0 < \theta < 1$. -/
theorem charFun_posSmallAR1Law {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℝ) :
    charFun (posSmallAR1Law θ) t =
      ∏' k : ℕ, (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * t : ℝ)) := by
  let f : ℕ → ℂ := fun k ↦ (1 : ℂ) / (1 - Complex.I * ((1 - θ) * θ ^ k * t : ℝ))
  have hsum : Summable fun k : ℕ ↦ ‖f k - 1‖ := by
    refine (summable_geometric_of_lt_one hθ0.le hθ1 |>.mul_left ((1 - θ) * |t|)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hden_ge : 1 ≤ ‖1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)‖ := by
      have hre : (1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)).re = 1 := by
        rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.ofReal_re]
        ring
      calc (1 : ℝ) = |(1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)).re| := by rw [hre, abs_one]
        _ ≤ ‖1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    have hden_ne : 1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hden_ge
      linarith
    have hsub : f k - 1 =
        (Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)) /
          (1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)) := by
      dsimp only [f]
      field_simp [hden_ne]
      ring
    rw [hsub, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hθ1), abs_of_nonneg (pow_nonneg hθ0.le k)]
    calc (1 - θ) * θ ^ k * |t| / ‖1 - Complex.I * (((1 - θ) * θ ^ k * t : ℝ) : ℂ)‖
        ≤ (1 - θ) * θ ^ k * |t| / 1 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (sub_pos.mpr hθ1).le (pow_nonneg hθ0.le k)) (abs_nonneg t))
            zero_lt_one hden_ge
      _ = (1 - θ) * |t| * θ ^ k := by rw [div_one]; ring
  have hmult : Multipliable f := by
    have hsum1 : Summable fun k : ℕ ↦ f k - 1 := Summable.of_norm hsum
    have h1 := Complex.multipliable_one_add_of_summable hsum1
    refine h1.congr fun k ↦ ?_
    ring
  have htend : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, f k) atTop
      (𝓝 (charFun (posSmallAR1Law θ) t)) := by
    refine (tendsto_charFun_partialSum_posSmall hθ0 hθ1 t).congr fun N ↦ ?_
    exact charFun_partialSum_expSeqMeasure θ N t
  exact ((hmult.hasProd_iff_tendsto_nat.mpr htend).tprod_eq).symm

/-! ### 2. Boundedness of `hPosSmall` and `hPosLarge` -/

/-- Explicit uniform upper bound on $h_{\theta, \xi}$ for $0 < \theta < 1$ and $\xi \in [0, 1)$,
deduced from the persistence probability asymptotics. -/
lemma hPosSmall_le_bound {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (x : ℝ) :
    hPosSmall θ ξ x ≤ (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re := by
  have hlam : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hQ : 0 < TauCeti.qPochhammerInf θ θ := by
    have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
    have hnn : 0 ≤ TauCeti.qPochhammerInf θ θ :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hq θ)
        (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hθ1 hθ0.le hθ1.le m).le)
    have hne : TauCeti.qPochhammerInf θ θ ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero hq fun k heq ↦ ?_
      have hlt : θ * θ ^ k < 1 :=
        (mul_le_of_le_one_right hθ0.le (pow_le_one₀ hθ0.le hθ1.le)).trans_lt hθ1
      linarith
    exact lt_of_le_of_ne hnn hne.symm
  have hE : 0 < (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re := by
    have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
    have hlt : -(ξ / ((1 - ξ) * (1 - θ))) < (1 - θ)⁻¹ :=
      (neg_nonpos.mpr (div_nonneg hξ0 hlam.le)).trans_lt (inv_pos.mpr (sub_pos.mpr hθ1))
    have hre_pos : 0 < (qExp θ ((-(ξ / ((1 - ξ) * (1 - θ))) : ℝ) : ℂ)).re :=
      qExp_re_pos_of_lt_one hθ0 hθ1 hlt
    have him0 : (qExp θ ((-(ξ / ((1 - ξ) * (1 - θ))) : ℝ) : ℂ)).im = 0 :=
      qExp_real_im_zero hθ0 _
    have hinv : qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ) =
        ((qExp θ ((-(ξ / ((1 - ξ) * (1 - θ))) : ℝ) : ℂ)).re : ℂ)⁻¹ := by
      have h1 := qExp_eq_inv_qExp_inv hinv0 ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)
      rw [inv_inv] at h1
      rw [h1, ← Complex.ofReal_neg]
      congr 1
      exact Complex.ext rfl (by simpa using him0)
    rw [hinv, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr hre_pos
  have hc : 0 < (((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ :=
    inv_pos.mpr (mul_pos hlam hQ)
  have hc₂ : 0 < (TauCeti.qPochhammerInf θ θ)⁻¹ *
      (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re :=
    mul_pos (inv_pos.mpr hQ) hE
  have hle := le_of_persistence_asymptotics hξ0 hξ1.le hlam hc hc₂
    (tendsto_persistenceProbStarted_div_of_lt_one hθ0 hθ1 hξ0 hξ1)
    (tendsto_persistenceProb_div_of_lt_one hθ0 hθ1 hξ0 hξ1) x
  refine hle.trans_eq ?_
  field_simp [hlam.ne', hQ.ne']

/-- Uniform upper bound on $h_{\theta, \xi}$ for $0 < \theta < 1$ and $\xi \in [0, 1)$. -/
theorem exists_bound_hPosSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ∃ M ≥ 0, ∀ x : ℝ, hPosSmall θ ξ x ≤ M :=
  ⟨(qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re,
    (hPosSmall_pos hθ0 hθ1 hξ0 hξ1 0).le.trans (hPosSmall_le_bound hθ0 hθ1 hξ0 hξ1 0),
    hPosSmall_le_bound hθ0 hθ1 hξ0 hξ1⟩

/-- Explicit uniform upper bound on $h_{\theta, \xi}$ for $\theta > 1$ and $\xi \in (0, 1]$,
deduced from the persistence probability asymptotics. -/
lemma hPosLarge_le_bound {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x : ℝ) :
    hPosLarge θ ξ x ≤ (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr hinv1) hξ0
  have hQ : 0 < TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ := by
    have hq : ‖θ⁻¹‖ < 1 := by rw [Real.norm_of_nonneg hinv0.le]; exact hinv1
    have hnn : 0 ≤ TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hq θ⁻¹)
        (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hinv1 hinv0.le hinv1.le m).le)
    have hne : TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero hq fun k heq ↦ ?_
      have hlt : θ⁻¹ * θ⁻¹ ^ k < 1 :=
        (mul_le_of_le_one_right hinv0.le (pow_le_one₀ hinv0.le hinv1.le)).trans_lt hinv1
      linarith
    exact lt_of_le_of_ne hnn hne.symm
  have hc : 0 < (((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ :=
    inv_pos.mpr (mul_pos hlam hQ)
  obtain ⟨hc₂, h2⟩ := tendsto_persistenceProb_div_of_gt_one hθ hξ0 hξ1
  have hle := le_of_persistence_asymptotics hξ0.le hξ1 hlam hc hc₂
    (tendsto_persistenceProbStarted_div_of_gt_one hθ hξ0 hξ1) h2 x
  refine hle.trans_eq ?_
  field_simp [hlam.ne', hQ.ne']

/-- Uniform upper bound on $h_{\theta, \xi}$ for $\theta > 1$ and $\xi \in (0, 1]$. -/
theorem exists_bound_hPosLarge {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ M ≥ 0, ∀ x : ℝ, hPosLarge θ ξ x ≤ M :=
  ⟨(qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re,
    (hPosLarge_nonneg hθ hξ0 hξ1 0).trans (hPosLarge_le_bound hθ hξ0 hξ1 0),
    hPosLarge_le_bound hθ hξ0 hξ1⟩

end Papers.arxiv_2609_08794
