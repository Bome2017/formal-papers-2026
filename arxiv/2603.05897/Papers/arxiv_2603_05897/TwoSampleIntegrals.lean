module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.TwoSampleUpperBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_05897.RateAnalysis

/-!
# Two-Sample Region Integrals

Formalization under standard Lean axioms of the wedge-regime and acceleration-regime
four-region integral bounds from Section 3.1 (multi-source remark) and Appendix A.6
(`\label{th.rates.local.k.two.sample.proof}`) of Petr Zamolodtchikov's preprint *A Minimax Theory
of Nonparametric Regression Under Covariate Shift* (`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».twoSample_wedge_integrals`: wedge-regime integral bound combining
  `Δ`, `Γ₁`, `Γ₂`, and `Θ`.
* `Papers.«arxiv-2603.05897».twoSample_accel_integrals`: acceleration-regime Hölder integral bound
  combining `Δ`, `Γ₁`, `Γ₂`, and `Θ`.

## Source correspondence

From `main.tex`: Section 3.1 (multi-source remark at line 462) and
Appendix A.6 (`\label{th.rates.local.k.two.sample.proof}`, lines 1687–1826).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_05897

section RegionIntegrals

private lemma setIntegral_split_four {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))}
    {Δ₁ Δ₂ : Set (EuclideanSpace ℝ (Fin d))} (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f Q) :
    ∫ x, f x ∂Q =
      (∫ x in Δ₁ ∩ Δ₂, f x ∂Q) + (∫ x in Δ₁ ∩ Δ₂ᶜ, f x ∂Q) +
        (∫ x in Δ₁ᶜ ∩ Δ₂, f x ∂Q) + ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, f x ∂Q := by
  have h1 : ∫ x in Δ₁, f x ∂Q =
      (∫ x in Δ₁ ∩ Δ₂, f x ∂Q) + ∫ x in Δ₁ ∩ Δ₂ᶜ, f x ∂Q := by
    have hunion : Δ₁ ∩ Δ₂ ∪ Δ₁ ∩ Δ₂ᶜ = Δ₁ := Set.inter_union_compl Δ₁ Δ₂
    have hdisj : Disjoint (Δ₁ ∩ Δ₂) (Δ₁ ∩ Δ₂ᶜ) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have h := MeasureTheory.setIntegral_union hdisj
      (hΔ₁.inter hΔ₂.compl) hf.integrableOn hf.integrableOn
    rwa [hunion] at h
  have h2 : ∫ x in Δ₁ᶜ, f x ∂Q =
      (∫ x in Δ₁ᶜ ∩ Δ₂, f x ∂Q) + ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, f x ∂Q := by
    have hunion : Δ₁ᶜ ∩ Δ₂ ∪ Δ₁ᶜ ∩ Δ₂ᶜ = Δ₁ᶜ := Set.inter_union_compl Δ₁ᶜ Δ₂
    have hdisj : Disjoint (Δ₁ᶜ ∩ Δ₂) (Δ₁ᶜ ∩ Δ₂ᶜ) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have h := MeasureTheory.setIntegral_union hdisj
      (hΔ₁.compl.inter hΔ₂.compl) hf.integrableOn hf.integrableOn
    rwa [hunion] at h
  have hsplit := integral_add_compl hΔ₁ hf
  linarith

private lemma setIntegral_congr_compl_null {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_null : Q Tᶜ = 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in S ∩ T, f x ∂Q = ∫ x in S, f x ∂Q := by
  have hae : (S ∩ T : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[Q] S := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
    · exact measure_mono_null (fun x ⟨hxS, hnot⟩ ↦ fun hxT ↦ hnot ⟨hxS, hxT⟩) hT_null
  rw [Measure.restrict_congr_set hae]

private lemma integrableOn_inv_localDensity_rpow_on_highDensity {d n ℓ : ℕ}
    {D θ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) [IsProbabilityMeasure Q]
    {C : ℝ} (hC : 0 < C) (hℓ1 : 1 ≤ ℓ) (hn1 : 1 ≤ n) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    IntegrableOn (fun x ↦ (localDensity hP x) ^ (-r₀))
      (highDensityLevel (localDensity hP) n C ℓ) Q := by
  have hc_pos : 0 < C * (ℓ : ℝ) / (n : ℝ) :=
    div_pos (mul_pos hC (Nat.cast_pos.mpr hℓ1)) (Nat.cast_pos.mpr hn1)
  exact integrableOn_localDensity_rpow_neg hP hc_pos hr₀

private lemma wedge_density_integral_le {d n ℓ : ℕ}
    {D θ r rBeta C : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hr : 0 ≤ r) (hrr : r ≤ rBeta) (hC : 0 < C) (hℓ1 : 1 ≤ ℓ) (hn1 : 1 ≤ n)
    {logArg V_τ : ℝ} (hlog_pos : 0 < logArg)
    (hℓ_lo : V_τ * logArg ≤ (ℓ : ℝ)) (hV_ge : 1 ≤ V_τ)
    (hfin : transferFn P Q r < ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_sub : S ⊆ highDensityLevel (localDensity hP) n C ℓ) :
    logArg ^ rBeta * ∫ x in S, ((n : ℝ) * localDensity hP x) ^ (-rBeta) ∂Q ≤
      (C * V_τ) ^ (r - rBeta) * (transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  have hc_pos : 0 < C * (ℓ : ℝ) / (n : ℝ) := div_pos (mul_pos hC hℓ_pos) hn_pos
  have hint_large : IntegrableOn (fun x ↦ (localDensity hP x) ^ (-rBeta))
      (highDensityLevel (localDensity hP) n C ℓ) Q :=
    integrableOn_localDensity_rpow_neg hP hc_pos (hr.trans hrr)
  have hmono_int : ∫ x in S, (localDensity hP x) ^ (-rBeta) ∂Q ≤
      ∫ x in highDensityLevel (localDensity hP) n C ℓ, (localDensity hP x) ^ (-rBeta) ∂Q :=
    setIntegral_mono_set hint_large (ae_of_all _ fun x ↦ Real.rpow_nonneg
      (localDensity_nonneg hP x) _) hS_sub.eventuallySubset
  have hset : ∫ x in highDensityLevel (localDensity hP) n C ℓ, (localDensity hP x) ^ (-rBeta) ∂Q ≤
      (C * (ℓ : ℝ) / (n : ℝ)) ^ (r - rBeta) * (transferFn P Q r).toReal :=
    setIntegral_localDensity_rpow_neg_le hP hQ.absolutelyContinuous hc_pos hr hrr hfin
  have hfactor : ∀ x, ((n : ℝ) * localDensity hP x) ^ (-rBeta) =
      (n : ℝ) ^ (-rBeta) * (localDensity hP x) ^ (-rBeta) := fun x ↦
    Real.mul_rpow hn_pos.le (localDensity_nonneg hP x)
  rw [show (fun x ↦ ((n : ℝ) * localDensity hP x) ^ (-rBeta)) =
      fun x ↦ (n : ℝ) ^ (-rBeta) * (localDensity hP x) ^ (-rBeta) from funext hfactor,
    integral_const_mul]
  have hCℓ_ge : C * V_τ * (logArg / (n : ℝ)) ≤ C * (ℓ : ℝ) / (n : ℝ) := by
    rw [show C * V_τ * (logArg / (n : ℝ)) = C * (V_τ * logArg) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_lo hC.le) hn_pos.le
  have hpow_Cℓ : (C * (ℓ : ℝ) / (n : ℝ)) ^ (r - rBeta) ≤
      (C * V_τ * (logArg / (n : ℝ))) ^ (r - rBeta) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hCℓ_ge (sub_nonpos.mpr hrr)
  have hCV_pos : 0 < C * V_τ := mul_pos hC (zero_lt_one.trans_le hV_ge)
  have halg : logArg ^ rBeta * ((n : ℝ) ^ (-rBeta) *
      (C * V_τ * (logArg / (n : ℝ))) ^ (r - rBeta)) =
      (C * V_τ) ^ (r - rBeta) * (logArg / (n : ℝ)) ^ r := by
    rw [Real.mul_rpow hCV_pos.le (div_nonneg hlog_pos.le hn_pos.le),
      Real.div_rpow hlog_pos.le hn_pos.le, Real.div_rpow hlog_pos.le hn_pos.le]
    calc logArg ^ rBeta * ((n : ℝ) ^ (-rBeta) *
          ((C * V_τ) ^ (r - rBeta) * (logArg ^ (r - rBeta) / (n : ℝ) ^ (r - rBeta))))
        = (C * V_τ) ^ (r - rBeta) *
            ((logArg ^ rBeta * logArg ^ (r - rBeta)) /
              ((n : ℝ) ^ rBeta * (n : ℝ) ^ (r - rBeta))) := by
            rw [Real.rpow_neg hn_pos.le]; ring
      _ = (C * V_τ) ^ (r - rBeta) * (logArg ^ r / (n : ℝ) ^ r) := by
          rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hn_pos, add_sub_cancel]
  calc logArg ^ rBeta * ((n : ℝ) ^ (-rBeta) * ∫ x in S, (localDensity hP x) ^ (-rBeta) ∂Q)
      ≤ logArg ^ rBeta * ((n : ℝ) ^ (-rBeta) *
          ((C * (ℓ : ℝ) / (n : ℝ)) ^ (r - rBeta) * (transferFn P Q r).toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono_int.trans hset)
          (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hlog_pos.le _)
    _ ≤ logArg ^ rBeta * ((n : ℝ) ^ (-rBeta) *
          ((C * V_τ * (logArg / (n : ℝ))) ^ (r - rBeta) * (transferFn P Q r).toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_Cℓ ENNReal.toReal_nonneg)
          (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hlog_pos.le _)
    _ = (logArg ^ rBeta * ((n : ℝ) ^ (-rBeta) *
          (C * V_τ * (logArg / (n : ℝ))) ^ (r - rBeta))) * (transferFn P Q r).toReal := by ring
    _ = (C * V_τ) ^ (r - rBeta) * (transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r := by
        rw [halg]; ring

private lemma wedge_low_measure_le {d n ℓ : ℕ}
    {D θ r C : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hr : 0 ≤ r) (hC : 0 < C) (hℓ1 : 1 ≤ ℓ) (hn1 : 1 ≤ n)
    {logArg V_τ : ℝ} (hlog_pos : 0 < logArg)
    (hℓ_2V : (ℓ : ℝ) ≤ 2 * V_τ * logArg) (hV_pos : 0 < V_τ)
    (hfin : transferFn P Q r < ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_sub : S ⊆ (highDensityLevel (localDensity hP) n C ℓ)ᶜ) :
    Q.real S ≤ (2 * C * V_τ) ^ r * (transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  have hc_pos : 0 < C * (ℓ : ℝ) / (n : ℝ) := div_pos (mul_pos hC hℓ_pos) hn_pos
  have hsub : S ⊆ {x | localDensity hP x ≤ C * (ℓ : ℝ) / (n : ℝ)} := fun x hx ↦ by
    have hxc := hS_sub hx
    rw [Set.mem_compl_iff, mem_highDensityLevel_iff, not_le] at hxc
    exact hxc.le
  have hQ_le := (measureReal_mono hsub (measure_ne_top Q _)).trans
    (measureReal_localDensity_le_mul_transferFn hP hQ.absolutelyContinuous hc_pos hr hfin)
  have hCℓ_le : C * (ℓ : ℝ) / (n : ℝ) ≤ 2 * C * V_τ * (logArg / (n : ℝ)) := by
    calc C * (ℓ : ℝ) / (n : ℝ)
        ≤ C * (2 * V_τ * logArg) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_2V hC.le) hn_pos.le
      _ = 2 * C * V_τ * (logArg / (n : ℝ)) := by ring
  have hpow : (C * (ℓ : ℝ) / (n : ℝ)) ^ r ≤ (2 * C * V_τ * (logArg / (n : ℝ))) ^ r :=
    Real.rpow_le_rpow hc_pos.le hCℓ_le hr
  calc Q.real S ≤ (C * (ℓ : ℝ) / (n : ℝ)) ^ r * (transferFn P Q r).toReal := hQ_le
    _ ≤ (2 * C * V_τ * (logArg / (n : ℝ))) ^ r * (transferFn P Q r).toReal :=
        mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
    _ = ((2 * C * V_τ) ^ r * (logArg / (n : ℝ)) ^ r) * (transferFn P Q r).toReal := by
        rw [Real.mul_rpow (by positivity) (div_nonneg hlog_pos.le hn_pos.le)]
    _ = (2 * C * V_τ) ^ r * (transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r := by ring

private lemma wedge_high_density_side_integral_le {d n ℓ : ℕ}
    {D θ r rBeta C coeff : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hr : 0 ≤ r) (hrr : r ≤ rBeta) (hC : 0 < C) (hC1 : 1 ≤ C)
    (hℓ1 : 1 ≤ ℓ) (hn1 : 1 ≤ n)
    {logArg V_τ : ℝ} (hlog_pos : 0 < logArg)
    (hℓ_lo : V_τ * logArg ≤ (ℓ : ℝ)) (hV_ge : 1 ≤ V_τ)
    (hfin : transferFn P Q r < ⊤)
    (hcoeff : 0 ≤ coeff)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ highDensityLevel (localDensity hP) n C ℓ)
    {err : EuclideanSpace ℝ (Fin d) → ℝ} (herr_int : Integrable err Q)
    (hpt : ∀ x ∈ S, err x ≤ coeff * logArg ^ rBeta * ((n : ℝ) * localDensity hP x) ^ (-rBeta)) :
    ∫ x in S, err x ∂Q ≤ coeff * ((transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r) := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrBeta_nn : 0 ≤ rBeta := hr.trans hrr
  have hint_g : IntegrableOn
      (fun x ↦ coeff * logArg ^ rBeta * ((n : ℝ) * localDensity hP x) ^ (-rBeta)) S Q := by
    have h1 := (@integrableOn_inv_localDensity_rpow_on_highDensity d n ℓ D θ P Q hP
      hQ.isProbabilityMeasure C hC hℓ1 hn1 rBeta hrBeta_nn).mono_set hS_sub
    have hmul : (fun x ↦ coeff * logArg ^ rBeta * ((n : ℝ) * localDensity hP x) ^ (-rBeta)) =
        fun x ↦ (coeff * logArg ^ rBeta * (n : ℝ) ^ (-rBeta)) * (localDensity hP x) ^ (-rBeta) := by
      ext x; rw [Real.mul_rpow hn_pos.le (localDensity_nonneg hP x)]; ring
    rw [hmul]
    exact h1.const_mul _
  have hmono : ∫ x in S, err x ∂Q ≤
      coeff * (logArg ^ rBeta * ∫ x in S, ((n : ℝ) * localDensity hP x) ^ (-rBeta) ∂Q) := by
    calc ∫ x in S, err x ∂Q
        ≤ ∫ x in S, coeff * logArg ^ rBeta * ((n : ℝ) * localDensity hP x) ^ (-rBeta) ∂Q :=
          setIntegral_mono_on herr_int.integrableOn hint_g hS_meas hpt
      _ = coeff * logArg ^ rBeta * ∫ x in S, ((n : ℝ) * localDensity hP x) ^ (-rBeta) ∂Q :=
          integral_const_mul _ _
      _ = coeff * (logArg ^ rBeta * ∫ x in S, ((n : ℝ) * localDensity hP x) ^ (-rBeta) ∂Q) := by
          ring
  have hdens := wedge_density_integral_le hP hQ hr hrr hC hℓ1 hn1 hlog_pos hℓ_lo hV_ge hfin hS_sub
  have hCV_neg : (C * V_τ) ^ (r - rBeta) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le hC1 hV_ge)
      (sub_nonpos.mpr hrr)
  have hW_nn : 0 ≤ (transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (div_nonneg hlog_pos.le hn_pos.le) _)
  calc ∫ x in S, err x ∂Q
      ≤ coeff * (logArg ^ rBeta * ∫ x in S, ((n : ℝ) * localDensity hP x) ^ (-rBeta) ∂Q) :=
        hmono
    _ ≤ coeff * ((C * V_τ) ^ (r - rBeta) * (transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_left hdens hcoeff
    _ ≤ coeff * (1 * ((transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r)) :=
        mul_le_mul_of_nonneg_left (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hCV_neg hW_nn) hcoeff
    _ = coeff * ((transferFn P Q r).toReal * (logArg / (n : ℝ)) ^ r) := by ring

private lemma wedge_mixed_other_side_integral_le {d n m ℓ₁ ℓ₂ : ℕ}
    {D θ r₂ rBeta C₁ C₂ coeff : ℝ} {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂)
    (hQ : HasLebesgueDensity d Q)
    (hr₂ : 0 ≤ r₂) (hrr₂ : r₂ ≤ rBeta) (hC₁ : 0 < C₁) (hC₁_1 : 1 ≤ C₁)
    (hC₂ : 0 < C₂) (hC₂_1 : 1 ≤ C₂) (hℓ₂1 : 1 ≤ ℓ₂) (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    {logArg V_τ : ℝ} (hlog_pos : 0 < logArg)
    (hℓ₁_lo : V_τ * logArg ≤ (ℓ₁ : ℝ)) (hℓ₂_2V : (ℓ₂ : ℝ) ≤ 2 * V_τ * logArg)
    (hV_ge : 1 ≤ V_τ) (hfin₂ : transferFn P₂ Q r₂ < ⊤) (hcoeff : 0 ≤ coeff)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_sub₁ : S ⊆ highDensityLevel (localDensity hP₁) n C₁ ℓ₁)
    (hS_sub₂ : S ⊆ (highDensityLevel (localDensity hP₂) m C₂ ℓ₂)ᶜ)
    {err : EuclideanSpace ℝ (Fin d) → ℝ} (herr_int : Integrable err Q)
    (hpt : ∀ x ∈ S, err x ≤ coeff * logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) :
    ∫ x in S, err x ∂Q ≤
      coeff * (1 + (2 * C₂ * V_τ) ^ rBeta) *
        ((transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂) := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hV_pos : 0 < V_τ := zero_lt_one.trans_le hV_ge
  have hCV_ge1 : 1 ≤ C₁ * V_τ := one_le_mul_of_one_le_of_one_le hC₁_1 hV_ge
  have hpt_const : ∀ x ∈ S, err x ≤ coeff := fun x hx ↦ by
    have hxΔ₁ := hS_sub₁ hx
    rw [mem_highDensityLevel_iff] at hxΔ₁
    have hnp_ge : C₁ * V_τ * logArg ≤ (n : ℝ) * localDensity hP₁ x := by
      have hx' := mul_le_mul_of_nonneg_left hxΔ₁ hn_pos.le
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hx'
      calc C₁ * V_τ * logArg = C₁ * (V_τ * logArg) := by ring
        _ ≤ C₁ * (ℓ₁ : ℝ) := mul_le_mul_of_nonneg_left hℓ₁_lo hC₁.le
        _ ≤ (n : ℝ) * localDensity hP₁ x := hx'
    have hlog_le_np : logArg ≤ (n : ℝ) * localDensity hP₁ x :=
      (le_mul_of_one_le_left hlog_pos.le hCV_ge1).trans hnp_ge
    have hrpow_le : ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta) ≤ logArg ^ (-rBeta) :=
      Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le_np (neg_nonpos.mpr (hr₂.trans hrr₂))
    have hprod_le : logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta) ≤ 1 := by
      calc logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)
          ≤ logArg ^ rBeta * logArg ^ (-rBeta) :=
            mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hlog_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero]
    calc err x ≤ coeff * (logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) := by
          linarith [hpt x hx]
      _ ≤ coeff * 1 := mul_le_mul_of_nonneg_left hprod_le hcoeff
      _ = coeff := mul_one _
  have hmono : ∫ x in S, err x ∂Q ≤ coeff * Q.real S := by
    calc ∫ x in S, err x ∂Q
        ≤ ∫ _ in S, coeff ∂Q :=
          setIntegral_mono_on herr_int.integrableOn
            (integrableOn_const (hs := measure_ne_top Q _)) hS_meas hpt_const
      _ = Q.real S * coeff := by rw [setIntegral_const, smul_eq_mul]
      _ = coeff * Q.real S := mul_comm _ _
  have hQ_le := wedge_low_measure_le hP₂ hQ hr₂ hC₂ hℓ₂1 hm1 hlog_pos hℓ₂_2V hV_pos hfin₂ hS_sub₂
  have h2CV_ge1 : 1 ≤ 2 * C₂ * V_τ := one_le_mul_of_one_le_of_one_le (by linarith) hV_ge
  have hpow_le : (2 * C₂ * V_τ) ^ r₂ ≤ 1 + (2 * C₂ * V_τ) ^ rBeta :=
    (Real.rpow_le_rpow_of_exponent_le h2CV_ge1 hrr₂).trans (le_add_of_nonneg_left zero_le_one)
  have hW_nn : 0 ≤ (transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂ :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (div_nonneg hlog_pos.le hm_pos.le) _)
  calc ∫ x in S, err x ∂Q ≤ coeff * Q.real S := hmono
    _ ≤ coeff * ((2 * C₂ * V_τ) ^ r₂ *
          ((transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂)) :=
        mul_le_mul_of_nonneg_left (by linarith [hQ_le]) hcoeff
    _ ≤ coeff * ((1 + (2 * C₂ * V_τ) ^ rBeta) *
          ((transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hW_nn) hcoeff
    _ = coeff * (1 + (2 * C₂ * V_τ) ^ rBeta) *
          ((transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂) := by ring

/-- Wedge-regime integrated excess-risk bound combining the four regions `Δ₁ ∩ Δ₂`,
`Δ₁ ∩ Δ₂ᶜ`, `Δ₁ᶜ ∩ Δ₂`, and `Δ₁ᶜ ∩ Δ₂ᶜ`. -/
theorem twoSample_wedge_integrals {d n m ℓ₁ ℓ₂ : ℕ}
    {D θ L α ν β τ κ₁ κ₂ γ s logArg : ℝ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂) (hQ : HasLebesgueDensity d Q)
    (hτ : 0 < τ) (hβ : 0 < β) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (_hlog_eq : logArg = Real.log ((n : ℝ) * m)) (hlog_pos : 0 < logArg)
    (hℓ₁_lo : constV d τ * logArg ≤ (ℓ₁ : ℝ)) (hℓ₁_2V : (ℓ₁ : ℝ) ≤ 2 * constV d τ * logArg)
    (hℓ₂_lo : constV d τ * logArg ≤ (ℓ₂ : ℝ)) (hℓ₂_2V : (ℓ₂ : ℝ) ≤ 2 * constV d τ * logArg)
    (hSupp₁ : Q P₁.supportᶜ = 0) (hSupp₂ : Q P₂.supportᶜ = 0)
    (hfin₁ : transferFn P₁ Q (min γ (smoothnessRate d β)) < ⊤)
    (hfin₂ : transferFn P₂ Q (min s (smoothnessRate d β)) < ⊤)
    {err : EuclideanSpace ℝ (Fin d) → ℝ} (herr_int : Integrable err Q)
    (hΔ : ∀ x ∈ highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁ ∩
        highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂,
      err x ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ smoothnessRate d β *
        min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-smoothnessRate d β))
          (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-smoothnessRate d β)))
    (hΓ₁ : ∀ x ∈ highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁ ∩
        (highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂)ᶜ,
      x ∈ P₂.support →
      err x ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * logArg ^ smoothnessRate d β *
        ((n : ℝ) * localDensity hP₁ x) ^ (-smoothnessRate d β))
    (hΓ₂ : ∀ x ∈ (highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁)ᶜ ∩
        highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂,
      x ∈ P₁.support →
      err x ≤ constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * logArg ^ smoothnessRate d β *
        ((m : ℝ) * localDensity hP₂ x) ^ (-smoothnessRate d β))
    (hΘ : ∀ x ∈ (highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁)ᶜ ∩
        (highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂)ᶜ,
      err x ≤ constTwoSampleTheta d α ν L τ) :
    ∫ x, err x ∂Q ≤
      constTwoSampleWedge d θ L α ν β τ κ₁ κ₂ *
        min ((transferFn P₁ Q (min γ (smoothnessRate d β))).toReal *
              (logArg / (n : ℝ)) ^ (min γ (smoothnessRate d β)))
            ((transferFn P₂ Q (min s (smoothnessRate d β))).toReal *
              (logArg / (m : ℝ)) ^ (min s (smoothnessRate d β))) := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hθ := hP₁.theta_pos
  have h1θ : 1 ≤ θ := one_le_theta_of_inLocalMassClass hP₁
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hV_pos : 0 < constV d τ := constV_pos d hτ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let rBeta := smoothnessRate d β
  let r₁ := min γ rBeta
  let r₂ := min s rBeta
  let C₁ := constThresh d θ β τ κ₁
  let C₂ := constThresh d θ β τ κ₂
  let V_τ := constV d τ
  let Δ₁ := highDensityLevel (localDensity hP₁) n C₁ ℓ₁
  let Δ₂ := highDensityLevel (localDensity hP₂) m C₂ ℓ₂
  have hΔ₁_meas : MeasurableSet Δ₁ :=
    measurableSet_highDensityLevel (measurable_localDensity hP₁) n C₁ ℓ₁
  have hΔ₂_meas : MeasurableSet Δ₂ :=
    measurableSet_highDensityLevel (measurable_localDensity hP₂) m C₂ ℓ₂
  have hC₁_pos : 0 < C₁ := constThresh_pos d β κ₁ hθ hτ
  have hC₂_pos : 0 < C₂ := constThresh_pos d β κ₂ hθ hτ
  have hC₁_ge : 1 ≤ C₁ := (one_le_constS_and_constThresh d h1θ hτ).2
  have hC₂_ge : 1 ≤ C₂ := (one_le_constS_and_constThresh d h1θ hτ).2
  have hr₁_nn : 0 ≤ r₁ := le_min hγ (smoothnessRate_pos hβ).le
  have hr₂_nn : 0 ≤ r₂ := le_min hs (smoothnessRate_pos hβ).le
  have hr₁_le : r₁ ≤ rBeta := min_le_right _ _
  have hr₂_le : r₂ ≤ rBeta := min_le_right _ _
  have hℓ₁1 : 1 ≤ ℓ₁ := by
    by_contra hlt
    have hℓ0 : ℓ₁ = 0 := by omega
    have hpos_rhs : 0 < V_τ * logArg := mul_pos hV_pos hlog_pos
    rw [hℓ0, Nat.cast_zero] at hℓ₁_lo
    linarith
  have hℓ₂1 : 1 ≤ ℓ₂ := by
    by_contra hlt
    have hℓ0 : ℓ₂ = 0 := by omega
    have hpos_rhs : 0 < V_τ * logArg := mul_pos hV_pos hlog_pos
    rw [hℓ0, Nat.cast_zero] at hℓ₂_lo
    linarith
  have hDelta_nn := constTwoSampleDelta_nonneg d (L := L) (α := α) (ν := ν) (β := β) hθ hτ hκ₁ hκ₂
  have hG₁_nn := constTwoSampleGamma_nonneg d (L := L) (α := α) (ν := ν) (β := β) (κ₂ := κ₂)
    hθ hτ hκ₁
  have hG₂_nn := constTwoSampleGamma_nonneg d (L := L) (α := α) (ν := ν) (β := β) (κ₂ := κ₁)
    hθ hτ hκ₂
  have hTheta_nn := constTwoSampleTheta_nonneg d α ν L τ
  let W₁ : ℝ := (transferFn P₁ Q r₁).toReal * (logArg / (n : ℝ)) ^ r₁
  let W₂ : ℝ := (transferFn P₂ Q r₂).toReal * (logArg / (m : ℝ)) ^ r₂
  have hW₁_nn : 0 ≤ W₁ := mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (div_nonneg hlog_pos.le hn_pos.le) _)
  have hW₂_nn : 0 ≤ W₂ := mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (div_nonneg hlog_pos.le hm_pos.le) _)
  have hsplit := setIntegral_split_four hΔ₁_meas hΔ₂_meas herr_int
  have hΔ_bd : ∫ x in Δ₁ ∩ Δ₂, err x ∂Q ≤
      constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹ * min W₁ W₂ := by
    rw [mul_min_of_nonneg _ _ (mul_nonneg hDelta_nn (le_trans (by positivity) (le_max_left _ _)))]
    refine le_min ?_ ?_
    · have hpt₁ : ∀ x ∈ Δ₁ ∩ Δ₂, err x ≤
          (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * κ₁⁻¹) * logArg ^ rBeta *
            ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta) := fun x hx ↦ by
        calc err x
            ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
                min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta))
                  (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) := hΔ x hx
          _ ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
                (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _)
                (mul_nonneg hDelta_nn (Real.rpow_nonneg hlog_pos.le _))
          _ = (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * κ₁⁻¹) * logArg ^ rBeta *
                ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta) := by ring
      have hint₁ := wedge_high_density_side_integral_le hP₁ hQ hr₁_nn hr₁_le hC₁_pos hC₁_ge hℓ₁1
        hn1 hlog_pos hℓ₁_lo hV_ge hfin₁ (mul_nonneg hDelta_nn (by positivity))
        (hΔ₁_meas.inter hΔ₂_meas) Set.inter_subset_left herr_int hpt₁
      calc ∫ x in Δ₁ ∩ Δ₂, err x ∂Q
          ≤ (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * κ₁⁻¹) * W₁ := hint₁
        _ ≤ (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹) * W₁ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hDelta_nn) hW₁_nn
    · have hpt₂ : ∀ x ∈ Δ₁ ∩ Δ₂, err x ≤
          (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * κ₂⁻¹) * logArg ^ rBeta *
            ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta) := fun x hx ↦ by
        calc err x
            ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
                min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta))
                  (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) := hΔ x hx
          _ ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
                (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _)
                (mul_nonneg hDelta_nn (Real.rpow_nonneg hlog_pos.le _))
          _ = (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * κ₂⁻¹) * logArg ^ rBeta *
                ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta) := by ring
      have hint₂ := wedge_high_density_side_integral_le hP₂ hQ hr₂_nn hr₂_le hC₂_pos hC₂_ge hℓ₂1
        hm1 hlog_pos hℓ₂_lo hV_ge hfin₂ (mul_nonneg hDelta_nn (by positivity))
        (hΔ₁_meas.inter hΔ₂_meas) Set.inter_subset_right herr_int hpt₂
      calc ∫ x in Δ₁ ∩ Δ₂, err x ∂Q
          ≤ (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * κ₂⁻¹) * W₂ := hint₂
        _ ≤ (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹) * W₂ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hDelta_nn) hW₂_nn
  have hΓ₁_bd : ∫ x in Δ₁ ∩ Δ₂ᶜ, err x ∂Q ≤
      constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (1 + (2 * C₂ * V_τ) ^ rBeta) * min W₁ W₂ := by
    rw [← setIntegral_congr_compl_null hSupp₂ err]
    have hS_meas : MeasurableSet ((Δ₁ ∩ Δ₂ᶜ) ∩ P₂.support) :=
      (hΔ₁_meas.inter hΔ₂_meas.compl).inter P₂.isClosed_support.measurableSet
    have h2C_ge0 : 0 ≤ (1 + (2 * C₂ * V_τ) ^ rBeta) := by positivity
    have h2C_ge1 : 1 ≤ 1 + (2 * C₂ * V_τ) ^ rBeta := by
      linarith [Real.rpow_nonneg
        (mul_nonneg (mul_nonneg zero_le_two hC₂_pos.le) hV_pos.le) rBeta]
    rw [mul_min_of_nonneg _ _ (mul_nonneg hG₁_nn h2C_ge0)]
    refine le_min ?_ ?_
    · have h1 := wedge_high_density_side_integral_le hP₁ hQ hr₁_nn hr₁_le hC₁_pos hC₁_ge hℓ₁1 hn1
        hlog_pos hℓ₁_lo hV_ge hfin₁ hG₁_nn hS_meas
        (Set.inter_subset_left.trans Set.inter_subset_left) herr_int
        fun x ⟨hx12, hx2s⟩ ↦ hΓ₁ x hx12 hx2s
      exact h1.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW₁_nn h2C_ge1) hG₁_nn)
    · exact wedge_mixed_other_side_integral_le hP₁ hP₂ hQ hr₂_nn hr₂_le hC₁_pos hC₁_ge hC₂_pos
        hC₂_ge hℓ₂1 hn1 hm1 hlog_pos hℓ₁_lo hℓ₂_2V hV_ge hfin₂ hG₁_nn hS_meas
        (Set.inter_subset_left.trans Set.inter_subset_left)
        (Set.inter_subset_left.trans Set.inter_subset_right) herr_int
        fun x ⟨hx12, hx2s⟩ ↦ hΓ₁ x hx12 hx2s
  have hΓ₂_bd : ∫ x in Δ₁ᶜ ∩ Δ₂, err x ∂Q ≤
      constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (1 + (2 * C₁ * V_τ) ^ rBeta) * min W₁ W₂ := by
    rw [← setIntegral_congr_compl_null hSupp₁ err]
    have hS_meas : MeasurableSet ((Δ₁ᶜ ∩ Δ₂) ∩ P₁.support) :=
      (hΔ₁_meas.compl.inter hΔ₂_meas).inter P₁.isClosed_support.measurableSet
    have h2C_ge0 : 0 ≤ (1 + (2 * C₁ * V_τ) ^ rBeta) := by positivity
    have h2C_ge1 : 1 ≤ 1 + (2 * C₁ * V_τ) ^ rBeta := by
      linarith [Real.rpow_nonneg
        (mul_nonneg (mul_nonneg zero_le_two hC₁_pos.le) hV_pos.le) rBeta]
    rw [mul_min_of_nonneg _ _ (mul_nonneg hG₂_nn h2C_ge0)]
    refine le_min ?_ ?_
    · exact wedge_mixed_other_side_integral_le hP₂ hP₁ hQ hr₁_nn hr₁_le hC₂_pos hC₂_ge hC₁_pos
        hC₁_ge hℓ₁1 hm1 hn1 hlog_pos hℓ₂_lo hℓ₁_2V hV_ge hfin₁ hG₂_nn hS_meas
        (Set.inter_subset_left.trans Set.inter_subset_right)
        (Set.inter_subset_left.trans Set.inter_subset_left) herr_int
        fun x ⟨hx12, hx1s⟩ ↦ hΓ₂ x hx12 hx1s
    · have h2 := wedge_high_density_side_integral_le hP₂ hQ hr₂_nn hr₂_le hC₂_pos hC₂_ge hℓ₂1 hm1
        hlog_pos hℓ₂_lo hV_ge hfin₂ hG₂_nn hS_meas
        (Set.inter_subset_left.trans Set.inter_subset_right) herr_int
        fun x ⟨hx12, hx1s⟩ ↦ hΓ₂ x hx12 hx1s
      exact h2.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW₂_nn h2C_ge1) hG₂_nn)
  have hΘ_bd : ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q ≤
      constTwoSampleTheta d α ν L τ * max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) *
        min W₁ W₂ := by
    have hmono : ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q ≤
        constTwoSampleTheta d α ν L τ * Q.real (Δ₁ᶜ ∩ Δ₂ᶜ) := by
      calc ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q
          ≤ ∫ _ in Δ₁ᶜ ∩ Δ₂ᶜ, constTwoSampleTheta d α ν L τ ∂Q :=
            setIntegral_mono_on herr_int.integrableOn
              (integrableOn_const (hs := measure_ne_top Q _)) (hΔ₁_meas.compl.inter hΔ₂_meas.compl)
              hΘ
        _ = Q.real (Δ₁ᶜ ∩ Δ₂ᶜ) * constTwoSampleTheta d α ν L τ := by
            rw [setIntegral_const, smul_eq_mul]
        _ = constTwoSampleTheta d α ν L τ * Q.real (Δ₁ᶜ ∩ Δ₂ᶜ) := mul_comm _ _
    have h2C₁V : 1 ≤ 2 * C₁ * V_τ := one_le_mul_of_one_le_of_one_le (by linarith) hV_ge
    have h2C₂V : 1 ≤ 2 * C₂ * V_τ := one_le_mul_of_one_le_of_one_le (by linarith) hV_ge
    have hQ₁ := wedge_low_measure_le hP₁ hQ hr₁_nn hC₁_pos hℓ₁1 hn1 hlog_pos hℓ₁_2V hV_pos hfin₁
      (Set.inter_subset_left : Δ₁ᶜ ∩ Δ₂ᶜ ⊆ Δ₁ᶜ)
    have hQ₂ := wedge_low_measure_le hP₂ hQ hr₂_nn hC₂_pos hℓ₂1 hm1 hlog_pos hℓ₂_2V hV_pos hfin₂
      (Set.inter_subset_right : Δ₁ᶜ ∩ Δ₂ᶜ ⊆ Δ₂ᶜ)
    have hpow₁ : (2 * C₁ * V_τ) ^ r₁ ≤ (2 * C₁ * V_τ) ^ rBeta :=
      Real.rpow_le_rpow_of_exponent_le h2C₁V hr₁_le
    have hpow₂ : (2 * C₂ * V_τ) ^ r₂ ≤ (2 * C₂ * V_τ) ^ rBeta :=
      Real.rpow_le_rpow_of_exponent_le h2C₂V hr₂_le
    have hmax_nn : 0 ≤ max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) :=
      le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    rw [mul_min_of_nonneg _ _ (mul_nonneg hTheta_nn hmax_nn)]
    refine le_min ?_ ?_
    · calc ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q
          ≤ constTwoSampleTheta d α ν L τ * Q.real (Δ₁ᶜ ∩ Δ₂ᶜ) := hmono
        _ ≤ constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ r₁ * W₁) :=
            mul_le_mul_of_nonneg_left
              (hQ₁.trans_eq (by dsimp [W₁, C₁, V_τ]; ring)) hTheta_nn
        _ ≤ constTwoSampleTheta d α ν L τ *
              (max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) * W₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hpow₁.trans (le_max_left _ _)) hW₁_nn) hTheta_nn
        _ = constTwoSampleTheta d α ν L τ *
              max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) * W₁ := by ring
    · calc ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q
          ≤ constTwoSampleTheta d α ν L τ * Q.real (Δ₁ᶜ ∩ Δ₂ᶜ) := hmono
        _ ≤ constTwoSampleTheta d α ν L τ * ((2 * C₂ * V_τ) ^ r₂ * W₂) :=
            mul_le_mul_of_nonneg_left
              (hQ₂.trans_eq (by dsimp [W₂, C₂, V_τ]; ring)) hTheta_nn
        _ ≤ constTwoSampleTheta d α ν L τ *
              (max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) * W₂) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hpow₂.trans (le_max_right _ _)) hW₂_nn) hTheta_nn
        _ = constTwoSampleTheta d α ν L τ *
              max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) * W₂ := by ring
  calc ∫ x, err x ∂Q
      = (∫ x in Δ₁ ∩ Δ₂, err x ∂Q) + (∫ x in Δ₁ ∩ Δ₂ᶜ, err x ∂Q) +
          (∫ x in Δ₁ᶜ ∩ Δ₂, err x ∂Q) + ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q := hsplit
    _ ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * max κ₁⁻¹ κ₂⁻¹ * min W₁ W₂ +
          constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (1 + (2 * C₂ * V_τ) ^ rBeta) * min W₁ W₂ +
          constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (1 + (2 * C₁ * V_τ) ^ rBeta) * min W₁ W₂ +
          constTwoSampleTheta d α ν L τ *
            max ((2 * C₁ * V_τ) ^ rBeta) ((2 * C₂ * V_τ) ^ rBeta) * min W₁ W₂ :=
        add_le_add (add_le_add (add_le_add hΔ_bd hΓ₁_bd) hΓ₂_bd) hΘ_bd
    _ = constTwoSampleWedge d θ L α ν β τ κ₁ κ₂ * min W₁ W₂ := by
        rw [constTwoSampleWedge_def]
        dsimp [rBeta, C₁, C₂, V_τ]; ring

private lemma lintegral_rpow_inv_prod_le {d : ℕ} {D θ : ℝ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂)
    (hQ : HasLebesgueDensity d Q)
    (hSupp₁ : Q P₁.supportᶜ = 0) (hSupp₂ : Q P₂.supportᶜ = 0)
    {γ s rBeta : ℝ} (_hγ : 0 ≤ γ) (_hs : 0 ≤ s)
    (hsup : (γ - rBeta) * (s - rBeta) < 0)
    (hfin₁ : transferFn P₁ Q γ < ⊤) (hfin₂ : transferFn P₂ Q s < ⊤) :
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    Integrable (fun x ↦ (localDensity hP₁ x) ^ (-(γ * a)) * (localDensity hP₂ x) ^ (-(s * b))) Q ∧
      ∫ x, (localDensity hP₁ x) ^ (-(γ * a)) * (localDensity hP₂ x) ^ (-(s * b)) ∂Q ≤
        (transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b := by
  intro a b
  have _hQ_prob := hQ.isProbabilityMeasure
  have hw := accelWeight_mem_Ioo hsup
  have ha0 : 0 < a := hw.1
  have hb0 : 0 < b := hw.2.2.1
  have hab : a + b = 1 := hw.2.2.2.2
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (localDensity hP₁ x))⁻¹ ^ γ
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (localDensity hP₂ x))⁻¹ ^ s
  have hm₁ : AEMeasurable g₁ Q :=
    ((ENNReal.measurable_ofReal.comp (measurable_localDensity hP₁)).inv.pow_const γ).aemeasurable
  have hm₂ : AEMeasurable g₂ Q :=
    ((ENNReal.measurable_ofReal.comp (measurable_localDensity hP₂)).inv.pow_const s).aemeasurable
  have hT₁_eq : transferFn P₁ Q γ = ∫⁻ x, g₁ x ∂Q :=
    transferFn_eq_lintegral_localDensity hP₁ hQ.absolutelyContinuous γ
  have hT₂_eq : transferFn P₂ Q s = ∫⁻ x, g₂ x ∂Q :=
    transferFn_eq_lintegral_localDensity hP₂ hQ.absolutelyContinuous s
  have hlint_holder :
      (∫⁻ x, g₁ x ^ a * g₂ x ^ b ∂Q) ≤ transferFn P₁ Q γ ^ a * transferFn P₂ Q s ^ b := by
    rw [hT₁_eq, hT₂_eq]
    exact ENNReal.lintegral_mul_norm_pow_le hm₁ hm₂ ha0.le hb0.le hab
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (localDensity hP₁ x) ^ (-(γ * a)) * (localDensity hP₂ x) ^ (-(s * b))
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (localDensity_nonneg hP₁ x) _)
      (Real.rpow_nonneg (localDensity_nonneg hP₂ x) _)
  have hf_meas : Measurable f :=
    ((measurable_localDensity hP₁).pow_const (-(γ * a))).mul
      ((measurable_localDensity hP₂).pow_const (-(s * b)))
  have hpt_ae : ∀ᵐ x ∂Q, ENNReal.ofReal (f x) ≤ g₁ x ^ a * g₂ x ^ b := by
    have hae₁ : ∀ᵐ x ∂Q, x ∈ P₁.support := ae_iff.mpr hSupp₁
    have hae₂ : ∀ᵐ x ∂Q, x ∈ P₂.support := ae_iff.mpr hSupp₂
    filter_upwards [hae₁.and hae₂] with x ⟨hx₁, hx₂⟩
    have hp₁ : 0 < localDensity hP₁ x := localDensity_pos_of_mem_support hP₁ hx₁
    have hp₂ : 0 < localDensity hP₂ x := localDensity_pos_of_mem_support hP₂ hx₂
    have hg₁ : g₁ x ^ a = ENNReal.ofReal ((localDensity hP₁ x) ^ (-(γ * a))) := by
      dsimp [g₁]
      rw [← ENNReal.ofReal_inv_of_pos hp₁, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hp₁),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hp₁) _),
        ← Real.rpow_mul (inv_pos.mpr hp₁).le, Real.inv_rpow hp₁.le, ← Real.rpow_neg hp₁.le]
    have hg₂ : g₂ x ^ b = ENNReal.ofReal ((localDensity hP₂ x) ^ (-(s * b))) := by
      dsimp [g₂]
      rw [← ENNReal.ofReal_inv_of_pos hp₂, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hp₂),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hp₂) _),
        ← Real.rpow_mul (inv_pos.mpr hp₂).le, Real.inv_rpow hp₂.le, ← Real.rpow_neg hp₂.le]
    dsimp [f]
    rw [hg₁, hg₂, ENNReal.ofReal_mul (Real.rpow_nonneg hp₁.le _)]
  have hlint_f : (∫⁻ x, ENNReal.ofReal (f x) ∂Q) ≤
      transferFn P₁ Q γ ^ a * transferFn P₂ Q s ^ b :=
    (lintegral_mono_ae hpt_ae).trans hlint_holder
  have hrhs_ne : transferFn P₁ Q γ ^ a * transferFn P₂ Q s ^ b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha0.le hfin₁.ne)
      (ENNReal.rpow_ne_top_of_nonneg hb0.le hfin₂.ne)
  have hint_f : Integrable f Q := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ x, ‖f x‖ₑ ∂Q) = ∫⁻ x, ENNReal.ofReal (f x) ∂Q :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hf_nn x)
    rw [hasFiniteIntegral_iff_eNorm, heq]
    exact hlint_f.trans_lt (lt_top_iff_ne_top.mpr hrhs_ne)
  have hto := ENNReal.toReal_mono hrhs_ne hlint_f
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
  exact ⟨hint_f, hto⟩

private lemma accel_high_low_side_integral_le {d n m ℓ₁ ℓ₂ : ℕ}
    {D θ u v rBeta C₁ C₂ coeff : ℝ} {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂)
    (hQ : HasLebesgueDensity d Q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = rBeta)
    (hC₁ : 0 < C₁) (hC₁_1 : 1 ≤ C₁) (hC₂ : 0 < C₂) (hC₂_1 : 1 ≤ C₂)
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    {logArg V_τ : ℝ} (hlog_pos : 0 < logArg)
    (hℓ₁_lo : V_τ * logArg ≤ (ℓ₁ : ℝ)) (hℓ₂_2V : (ℓ₂ : ℝ) ≤ 2 * V_τ * logArg)
    (hV_ge : 1 ≤ V_τ) (hcoeff : 0 ≤ coeff)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_sub₁ : S ⊆ highDensityLevel (localDensity hP₁) n C₁ ℓ₁)
    (hS_sub₂ : S ⊆ (highDensityLevel (localDensity hP₂) m C₂ ℓ₂)ᶜ)
    (hS_supp₂ : S ⊆ P₂.support)
    (hint_prod : Integrable (fun x ↦ (localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) Q)
    {err : EuclideanSpace ℝ (Fin d) → ℝ} (herr_int : Integrable err Q)
    (hpt : ∀ x ∈ S, err x ≤ coeff * logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) :
    ∫ x in S, err x ∂Q ≤
      coeff * (2 * C₂ * V_τ) ^ rBeta * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v) *
        ∫ x in S, (localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v) ∂Q := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hV_pos : 0 < V_τ := zero_lt_one.trans_le hV_ge
  have hCV₁_ge1 : 1 ≤ C₁ * V_τ := one_le_mul_of_one_le_of_one_le hC₁_1 hV_ge
  have h2CV₂_ge1 : 1 ≤ 2 * C₂ * V_τ := one_le_mul_of_one_le_of_one_le (by linarith) hV_ge
  have hv_le : v ≤ rBeta := by linarith
  have hpt_bd : ∀ x ∈ S, err x ≤
      (coeff * (2 * C₂ * V_τ) ^ rBeta * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v)) *
        ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) := fun x hx ↦ by
    have hxΔ₁ := hS_sub₁ hx
    have hxΔ₂ := hS_sub₂ hx
    rw [mem_highDensityLevel_iff] at hxΔ₁
    rw [Set.mem_compl_iff, mem_highDensityLevel_iff, not_le] at hxΔ₂
    have hpx_pos : 0 < localDensity hP₁ x := by
      have hCℓ : 0 < C₁ * V_τ * logArg := mul_pos (mul_pos hC₁ hV_pos) hlog_pos
      have hx' := mul_le_mul_of_nonneg_left hxΔ₁ hn_pos.le
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hx'
      have hnp_ge : C₁ * V_τ * logArg ≤ (n : ℝ) * localDensity hP₁ x :=
        (mul_le_mul_of_nonneg_left hℓ₁_lo hC₁.le).trans_eq' (by ring) |>.trans hx'
      exact pos_of_mul_pos_right (hCℓ.trans_le hnp_ge) hn_pos.le
    have hnp_ge_log : logArg ≤ (n : ℝ) * localDensity hP₁ x := by
      have hx' := mul_le_mul_of_nonneg_left hxΔ₁ hn_pos.le
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hx'
      have hnp_ge : C₁ * V_τ * logArg ≤ (n : ℝ) * localDensity hP₁ x :=
        (mul_le_mul_of_nonneg_left hℓ₁_lo hC₁.le).trans_eq' (by ring) |>.trans hx'
      exact (le_mul_of_one_le_left hlog_pos.le hCV₁_ge1).trans hnp_ge
    have hlog_np_le_1 : logArg / ((n : ℝ) * localDensity hP₁ x) ≤ 1 :=
      (div_le_one (mul_pos hn_pos hpx_pos)).mpr hnp_ge_log
    have hstep₁ : (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ rBeta ≤
        (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ u :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hlog_pos (mul_pos hn_pos hpx_pos)) hlog_np_le_1
        (by linarith)
    have hqx_pos : 0 < localDensity hP₂ x := localDensity_pos_of_mem_support hP₂ (hS_supp₂ hx)
    have hmq_le : (m : ℝ) * localDensity hP₂ x ≤ 2 * C₂ * V_τ * logArg := by
      have hx' := mul_le_mul_of_nonneg_left hxΔ₂.le hm_pos.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at hx'
      calc (m : ℝ) * localDensity hP₂ x ≤ C₂ * (ℓ₂ : ℝ) := hx'
        _ ≤ C₂ * (2 * V_τ * logArg) := mul_le_mul_of_nonneg_left hℓ₂_2V hC₂.le
        _ = 2 * C₂ * V_τ * logArg := by ring
    have h1_le_ratio : 1 ≤ (2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x) :=
      (one_le_div (mul_pos hm_pos hqx_pos)).mpr hmq_le
    have hstep₂ : 1 ≤ ((2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x)) ^ v :=
      Real.one_le_rpow h1_le_ratio hv
    have h2CV_pow : (2 * C₂ * V_τ) ^ v ≤ (2 * C₂ * V_τ) ^ rBeta :=
      Real.rpow_le_rpow_of_exponent_le h2CV₂_ge1 hv_le
    have halg_split :
        (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ rBeta =
          logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta) := by
      rw [Real.div_rpow hlog_pos.le (mul_nonneg hn_pos.le hpx_pos.le),
        div_eq_mul_inv, Real.rpow_neg (mul_nonneg hn_pos.le hpx_pos.le)]
    have halg_comb :
        (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ u *
            ((2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x)) ^ v =
          (2 * C₂ * V_τ) ^ v * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v) *
            ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) := by
      rw [Real.div_rpow hlog_pos.le (mul_nonneg hn_pos.le hpx_pos.le),
        Real.mul_rpow hn_pos.le hpx_pos.le,
        Real.div_rpow (mul_nonneg (by positivity) hlog_pos.le) (mul_nonneg hm_pos.le hqx_pos.le),
        Real.mul_rpow (by positivity) hlog_pos.le,
        Real.mul_rpow hm_pos.le hqx_pos.le,
        Real.div_rpow hlog_pos.le hn_pos.le, Real.div_rpow hlog_pos.le hm_pos.le,
        Real.rpow_neg hpx_pos.le, Real.rpow_neg hqx_pos.le]
      ring
    have hcore_le :
        logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta) ≤
          (2 * C₂ * V_τ) ^ rBeta * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v) *
            ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) := by
      calc logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)
          = (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ rBeta := halg_split.symm
        _ ≤ (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ u := hstep₁
        _ ≤ (logArg / ((n : ℝ) * localDensity hP₁ x)) ^ u *
              ((2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x)) ^ v :=
            le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hstep₂
        _ = (2 * C₂ * V_τ) ^ v * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v) *
              ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) := halg_comb
        _ ≤ (2 * C₂ * V_τ) ^ rBeta * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v) *
              ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2CV_pow (by positivity))
              (mul_nonneg (Real.rpow_nonneg hpx_pos.le _) (Real.rpow_nonneg hqx_pos.le _))
    calc err x ≤ coeff * (logArg ^ rBeta * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta)) := by
          linarith [hpt x hx]
      _ ≤ coeff * ((2 * C₂ * V_τ) ^ rBeta * ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v) *
            ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v))) :=
          mul_le_mul_of_nonneg_left hcore_le hcoeff
      _ = _ := by ring
  calc ∫ x in S, err x ∂Q
      ≤ ∫ x in S, (coeff * (2 * C₂ * V_τ) ^ rBeta *
            ((logArg / (n : ℝ)) ^ u * (logArg / (m : ℝ)) ^ v)) *
            ((localDensity hP₁ x) ^ (-u) * (localDensity hP₂ x) ^ (-v)) ∂Q :=
        setIntegral_mono_on herr_int.integrableOn (hint_prod.integrableOn.const_mul _) hS_meas
          hpt_bd
    _ = _ := integral_const_mul _ _

/-- Acceleration-regime integrated excess-risk bound combining `Δ`, `Γ₁`, `Γ₂`, and `Θ`. -/
theorem twoSample_accel_integrals {d n m ℓ₁ ℓ₂ : ℕ}
    {D θ L α ν β τ κ₁ κ₂ γ s logArg : ℝ}
    {P₁ P₂ Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₁ : InLocalMassClass D θ P₁) (hP₂ : InLocalMassClass D θ P₂) (hQ : HasLebesgueDensity d Q)
    (hτ : 0 < τ) (hβ : 0 < β) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (_hlog_eq : logArg = Real.log ((n : ℝ) * m)) (hlog_pos : 0 < logArg)
    (hℓ₁_lo : constV d τ * logArg ≤ (ℓ₁ : ℝ)) (hℓ₁_2V : (ℓ₁ : ℝ) ≤ 2 * constV d τ * logArg)
    (hℓ₂_lo : constV d τ * logArg ≤ (ℓ₂ : ℝ)) (hℓ₂_2V : (ℓ₂ : ℝ) ≤ 2 * constV d τ * logArg)
    (hSupp₁ : Q P₁.supportᶜ = 0) (hSupp₂ : Q P₂.supportᶜ = 0)
    (hacc : isAccelRegime (smoothnessRate d β) γ s n m)
    (hfin₁ : transferFn P₁ Q γ < ⊤) (hfin₂ : transferFn P₂ Q s < ⊤)
    {err : EuclideanSpace ℝ (Fin d) → ℝ} (herr_int : Integrable err Q)
    (hΔ : ∀ x ∈ highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁ ∩
        highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂,
      err x ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ smoothnessRate d β *
        min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-smoothnessRate d β))
          (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-smoothnessRate d β)))
    (hΓ₁ : ∀ x ∈ highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁ ∩
        (highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂)ᶜ,
      x ∈ P₂.support →
      err x ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * logArg ^ smoothnessRate d β *
        ((n : ℝ) * localDensity hP₁ x) ^ (-smoothnessRate d β))
    (hΓ₂ : ∀ x ∈ (highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁)ᶜ ∩
        highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂,
      x ∈ P₁.support →
      err x ≤ constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * logArg ^ smoothnessRate d β *
        ((m : ℝ) * localDensity hP₂ x) ^ (-smoothnessRate d β))
    (hΘ : ∀ x ∈ (highDensityLevel (localDensity hP₁) n (constThresh d θ β τ κ₁) ℓ₁)ᶜ ∩
        (highDensityLevel (localDensity hP₂) m (constThresh d θ β τ κ₂) ℓ₂)ᶜ,
      err x ≤ constTwoSampleTheta d α ν L τ) :
    let rBeta := smoothnessRate d β
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    ∫ x, err x ∂Q ≤
      constTwoSampleAccel d θ L α ν β τ κ₁ κ₂ *
        ((transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b *
          (logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hθ := hP₁.theta_pos
  have h1θ : 1 ≤ θ := one_le_theta_of_inLocalMassClass hP₁
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hV_pos : 0 < constV d τ := constV_pos d hτ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let rBeta := smoothnessRate d β
  let a := (rBeta - s) / (γ - s)
  let b := (γ - rBeta) / (γ - s)
  let C₁ := constThresh d θ β τ κ₁
  let C₂ := constThresh d θ β τ κ₂
  let V_τ := constV d τ
  let Δ₁ := highDensityLevel (localDensity hP₁) n C₁ ℓ₁
  let Δ₂ := highDensityLevel (localDensity hP₂) m C₂ ℓ₂
  have hΔ₁_meas : MeasurableSet Δ₁ :=
    measurableSet_highDensityLevel (measurable_localDensity hP₁) n C₁ ℓ₁
  have hΔ₂_meas : MeasurableSet Δ₂ :=
    measurableSet_highDensityLevel (measurable_localDensity hP₂) m C₂ ℓ₂
  have hC₁_pos : 0 < C₁ := constThresh_pos d β κ₁ hθ hτ
  have hC₂_pos : 0 < C₂ := constThresh_pos d β κ₂ hθ hτ
  have hC₁_ge : 1 ≤ C₁ := (one_le_constS_and_constThresh d h1θ hτ).2
  have hC₂_ge : 1 ≤ C₂ := (one_le_constS_and_constThresh d h1θ hτ).2
  have hrBeta_pos : 0 < rBeta := smoothnessRate_pos hβ
  have hw := accelWeight_mem_Ioo hacc.2.2.1
  have ha0 : 0 < a := hw.1
  have hb0 : 0 < b := hw.2.2.1
  have hga_nn : 0 ≤ γ * a := mul_nonneg hγ ha0.le
  have hsb_nn : 0 ≤ s * b := mul_nonneg hs hb0.le
  have hexp_sum : γ * a + s * b = rBeta := by
    have hne : γ - s ≠ 0 := sub_ne_zero.mpr hacc.ne
    dsimp [a, b]; field_simp [hne]; ring
  let θ_w : ℝ := γ * a / rBeta
  let θ_w' : ℝ := s * b / rBeta
  have hθ_nn : 0 ≤ θ_w := div_nonneg hga_nn hrBeta_pos.le
  have hθ'_nn : 0 ≤ θ_w' := div_nonneg hsb_nn hrBeta_pos.le
  have hθ_sum : θ_w + θ_w' = 1 := by
    dsimp [θ_w, θ_w']; rw [← add_div, hexp_sum, div_self hrBeta_pos.ne']
  have hθ_r : rBeta * θ_w = γ * a := by
    dsimp [θ_w]; field_simp [hrBeta_pos.ne']
  have hθ'_r : rBeta * θ_w' = s * b := by
    dsimp [θ_w']; field_simp [hrBeta_pos.ne']
  have hθ_mem : θ_w ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_nn, by linarith⟩
  have h1θ_eq : 1 - θ_w = θ_w' := by linarith
  have hlog_pow_split :
      (logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b) =
        logArg ^ rBeta * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)) := by
    rw [Real.div_rpow hlog_pos.le hn_pos.le, Real.div_rpow hlog_pos.le hm_pos.le,
      div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hm_pos.le]
    calc logArg ^ (γ * a) * (n : ℝ) ^ (-(γ * a)) * (logArg ^ (s * b) * (m : ℝ) ^ (-(s * b)))
        = (logArg ^ (γ * a) * logArg ^ (s * b)) * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)) := by
            ring
      _ = logArg ^ (γ * a + s * b) * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)) := by
            rw [← Real.rpow_add hlog_pos]
      _ = logArg ^ rBeta * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)) := by rw [hexp_sum]
  let fprod : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (localDensity hP₁ x) ^ (-(γ * a)) * (localDensity hP₂ x) ^ (-(s * b))
  have hfprod_nn : ∀ x, 0 ≤ fprod x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (localDensity_nonneg hP₁ x) _)
      (Real.rpow_nonneg (localDensity_nonneg hP₂ x) _)
  obtain ⟨hint_prod, hlin_bd⟩ := lintegral_rpow_inv_prod_le hP₁ hP₂ hQ hSupp₁ hSupp₂ hγ hs
    hacc.2.2.1 hfin₁ hfin₂
  have hset_mono : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      ∫ x in S, fprod x ∂Q ≤ (transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b :=
    fun S ↦ (setIntegral_le_integral hint_prod (ae_of_all _ hfprod_nn)).trans hlin_bd
  let R_acc : ℝ := (transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b *
    (logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)
  have hDelta_nn := constTwoSampleDelta_nonneg d (L := L) (α := α) (ν := ν) (β := β) hθ hτ hκ₁ hκ₂
  have hG₁_nn := constTwoSampleGamma_nonneg d (L := L) (α := α) (ν := ν) (β := β) (κ₂ := κ₂)
    hθ hτ hκ₁
  have hG₂_nn := constTwoSampleGamma_nonneg d (L := L) (α := α) (ν := ν) (β := β) (κ₂ := κ₁)
    hθ hτ hκ₂
  have hTheta_nn := constTwoSampleTheta_nonneg d α ν L τ
  have hsplit := setIntegral_split_four hΔ₁_meas hΔ₂_meas herr_int
  have hΔ_bd : ∫ x in Δ₁ ∩ Δ₂, err x ∂Q ≤
      constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) * R_acc := by
    rw [← setIntegral_congr_compl_null hSupp₁ err, ← setIntegral_congr_compl_null hSupp₂ err]
    have hS_meas : MeasurableSet (((Δ₁ ∩ Δ₂) ∩ P₁.support) ∩ P₂.support) :=
      ((hΔ₁_meas.inter hΔ₂_meas).inter P₁.isClosed_support.measurableSet).inter
        P₂.isClosed_support.measurableSet
    have hpt_Δ : ∀ x ∈ ((Δ₁ ∩ Δ₂) ∩ P₁.support) ∩ P₂.support, err x ≤
        (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) *
          (logArg ^ rBeta * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)))) * fprod x := by
      rintro x ⟨⟨hxΔ, hx₁⟩, hx₂⟩
      have hpx_pos : 0 < localDensity hP₁ x := localDensity_pos_of_mem_support hP₁ hx₁
      have hqx_pos : 0 < localDensity hP₂ x := localDensity_pos_of_mem_support hP₂ hx₂
      have hmin_le := min_le_rpow_interp
        (mul_pos (inv_pos.mpr hκ₁) (Real.rpow_pos_of_pos (mul_pos hn_pos hpx_pos) (-rBeta)))
        (mul_pos (inv_pos.mpr hκ₂) (Real.rpow_pos_of_pos (mul_pos hm_pos hqx_pos) (-rBeta)))
        hθ_mem
      rw [h1θ_eq,
        Real.mul_rpow (inv_nonneg.mpr hκ₁.le) (Real.rpow_nonneg (by positivity) _),
        Real.mul_rpow (inv_nonneg.mpr hκ₂.le) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        show -rBeta * θ_w = -(rBeta * θ_w) by ring,
        show -rBeta * θ_w' = -(rBeta * θ_w') by ring, hθ_r, hθ'_r] at hmin_le
      have hκ₁_le : (κ₁⁻¹) ^ θ_w ≤ max κ₁⁻¹ 1 :=
        (Real.rpow_le_rpow (inv_nonneg.mpr hκ₁.le) (le_max_left _ _) hθ_nn).trans
          ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hθ_mem.2).trans_eq
            (Real.rpow_one _))
      have hκ₂_le : (κ₂⁻¹) ^ θ_w' ≤ max κ₂⁻¹ 1 :=
        (Real.rpow_le_rpow (inv_nonneg.mpr hκ₂.le) (le_max_left _ _) hθ'_nn).trans
          ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
            (by linarith [hθ_mem.1, hθ_sum])).trans_eq (Real.rpow_one _))
      have hmin_fin : min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta))
            (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) ≤
          (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) * ((n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b))) *
            fprod x := by
        calc _ ≤ (κ₁⁻¹) ^ θ_w * ((n : ℝ) * localDensity hP₁ x) ^ (-(γ * a)) *
              ((κ₂⁻¹) ^ θ_w' * ((m : ℝ) * localDensity hP₂ x) ^ (-(s * b))) := hmin_le
          _ = ((κ₁⁻¹) ^ θ_w * (κ₂⁻¹) ^ θ_w') *
                ((n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b))) * fprod x := by
                rw [Real.mul_rpow hn_pos.le hpx_pos.le, Real.mul_rpow hm_pos.le hqx_pos.le]
                dsimp [fprod]; ring
          _ ≤ (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) *
                ((n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b))) * fprod x := by
                have hprod_k : (κ₁⁻¹) ^ θ_w * (κ₂⁻¹) ^ θ_w' ≤ max κ₁⁻¹ 1 * max κ₂⁻¹ 1 :=
                  mul_le_mul hκ₁_le hκ₂_le (Real.rpow_nonneg (inv_nonneg.mpr hκ₂.le) _)
                    (le_trans zero_le_one (le_max_right _ _))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hprod_k (by positivity)) (hfprod_nn x)
      calc err x
          ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
              min (κ₁⁻¹ * ((n : ℝ) * localDensity hP₁ x) ^ (-rBeta))
                (κ₂⁻¹ * ((m : ℝ) * localDensity hP₂ x) ^ (-rBeta)) := hΔ x hxΔ
        _ ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * logArg ^ rBeta *
              ((max κ₁⁻¹ 1 * max κ₂⁻¹ 1) * ((n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b))) *
                fprod x) :=
            mul_le_mul_of_nonneg_left hmin_fin
              (mul_nonneg hDelta_nn (Real.rpow_nonneg hlog_pos.le _))
        _ = _ := by ring
    calc ∫ x in ((Δ₁ ∩ Δ₂) ∩ P₁.support) ∩ P₂.support, err x ∂Q
        ≤ ∫ x in ((Δ₁ ∩ Δ₂) ∩ P₁.support) ∩ P₂.support,
            (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) *
              (logArg ^ rBeta * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)))) * fprod x ∂Q :=
          setIntegral_mono_on herr_int.integrableOn (hint_prod.integrableOn.const_mul _) hS_meas
            hpt_Δ
      _ = (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) *
            (logArg ^ rBeta * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)))) *
            ∫ x in ((Δ₁ ∩ Δ₂) ∩ P₁.support) ∩ P₂.support, fprod x ∂Q := integral_const_mul _ _
      _ ≤ (constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) *
            (logArg ^ rBeta * (n : ℝ) ^ (-(γ * a)) * (m : ℝ) ^ (-(s * b)))) *
            ((transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b) :=
          mul_le_mul_of_nonneg_left (hset_mono _) (by
            have h1 : 0 ≤ max κ₁⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
            have h2 : 0 ≤ max κ₂⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
            positivity)
      _ = constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) * R_acc := by
          dsimp [R_acc]; rw [← hlog_pow_split]; ring
  have hΓ₁_bd : ∫ x in Δ₁ ∩ Δ₂ᶜ, err x ∂Q ≤
      constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta * R_acc := by
    rw [← setIntegral_congr_compl_null hSupp₂ err]
    have hS_meas : MeasurableSet ((Δ₁ ∩ Δ₂ᶜ) ∩ P₂.support) :=
      (hΔ₁_meas.inter hΔ₂_meas.compl).inter P₂.isClosed_support.measurableSet
    have hside := accel_high_low_side_integral_le hP₁ hP₂ hQ hga_nn hsb_nn hexp_sum hC₁_pos hC₁_ge
      hC₂_pos hC₂_ge hn1 hm1 hlog_pos hℓ₁_lo hℓ₂_2V hV_ge hG₁_nn hS_meas
      (Set.inter_subset_left.trans Set.inter_subset_left)
      (Set.inter_subset_left.trans Set.inter_subset_right) Set.inter_subset_right
      hint_prod herr_int (fun x hx ↦ hΓ₁ x hx.1 hx.2)
    have h2C_nn : 0 ≤ (2 * C₂ * V_τ) ^ rBeta := Real.rpow_nonneg (by positivity) _
    have hlog_nn : 0 ≤ (logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b) := by positivity
    calc ∫ x in (Δ₁ ∩ Δ₂ᶜ) ∩ P₂.support, err x ∂Q
        ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta *
            ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) *
            ∫ x in (Δ₁ ∩ Δ₂ᶜ) ∩ P₂.support, fprod x ∂Q := hside
      _ ≤ constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta *
            ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) *
            ((transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b) :=
          mul_le_mul_of_nonneg_left (hset_mono _)
            (mul_nonneg (mul_nonneg hG₁_nn h2C_nn) hlog_nn)
      _ = constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta * R_acc := by
          dsimp [R_acc]; ring
  have hΓ₂_bd : ∫ x in Δ₁ᶜ ∩ Δ₂, err x ∂Q ≤
      constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta * R_acc := by
    rw [← setIntegral_congr_compl_null hSupp₁ err]
    have hS_meas : MeasurableSet ((Δ₁ᶜ ∩ Δ₂) ∩ P₁.support) :=
      (hΔ₁_meas.compl.inter hΔ₂_meas).inter P₁.isClosed_support.measurableSet
    have hint_swap : Integrable
        (fun x ↦ (localDensity hP₂ x) ^ (-(s * b)) * (localDensity hP₁ x) ^ (-(γ * a))) Q := by
      simpa [fprod, mul_comm] using hint_prod
    have hside := accel_high_low_side_integral_le hP₂ hP₁ hQ hsb_nn hga_nn
      (by linarith [hexp_sum]) hC₂_pos hC₂_ge hC₁_pos hC₁_ge hm1 hn1 hlog_pos hℓ₂_lo hℓ₁_2V hV_ge
      hG₂_nn hS_meas (Set.inter_subset_left.trans Set.inter_subset_right)
      (Set.inter_subset_left.trans Set.inter_subset_left) Set.inter_subset_right
      hint_swap herr_int (fun x hx ↦ hΓ₂ x hx.1 hx.2)
    have hswap_int :
        ∫ x in (Δ₁ᶜ ∩ Δ₂) ∩ P₁.support,
          (localDensity hP₂ x) ^ (-(s * b)) * (localDensity hP₁ x) ^ (-(γ * a)) ∂Q =
        ∫ x in (Δ₁ᶜ ∩ Δ₂) ∩ P₁.support, fprod x ∂Q := by
      refine setIntegral_congr_fun hS_meas fun x _ ↦ ?_
      dsimp [fprod]; ring
    rw [hswap_int] at hside
    have h2C_nn : 0 ≤ (2 * C₁ * V_τ) ^ rBeta := Real.rpow_nonneg (by positivity) _
    have hlog_nn : 0 ≤ (logArg / (m : ℝ)) ^ (s * b) * (logArg / (n : ℝ)) ^ (γ * a) := by positivity
    calc ∫ x in (Δ₁ᶜ ∩ Δ₂) ∩ P₁.support, err x ∂Q
        ≤ constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta *
            ((logArg / (m : ℝ)) ^ (s * b) * (logArg / (n : ℝ)) ^ (γ * a)) *
            ∫ x in (Δ₁ᶜ ∩ Δ₂) ∩ P₁.support, fprod x ∂Q := hside
      _ ≤ constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta *
            ((logArg / (m : ℝ)) ^ (s * b) * (logArg / (n : ℝ)) ^ (γ * a)) *
            ((transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b) :=
          mul_le_mul_of_nonneg_left (hset_mono _)
            (mul_nonneg (mul_nonneg hG₂_nn h2C_nn) hlog_nn)
      _ = constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta * R_acc := by
          dsimp [R_acc]; ring
  have hΘ_bd : ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q ≤
      constTwoSampleTheta d α ν L τ *
        ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) * R_acc := by
    rw [← setIntegral_congr_compl_null hSupp₁ err, ← setIntegral_congr_compl_null hSupp₂ err]
    have hS_meas : MeasurableSet (((Δ₁ᶜ ∩ Δ₂ᶜ) ∩ P₁.support) ∩ P₂.support) :=
      ((hΔ₁_meas.compl.inter hΔ₂_meas.compl).inter P₁.isClosed_support.measurableSet).inter
        P₂.isClosed_support.measurableSet
    have h2C₁V : 1 ≤ 2 * C₁ * V_τ := one_le_mul_of_one_le_of_one_le (by linarith) hV_ge
    have h2C₂V : 1 ≤ 2 * C₂ * V_τ := one_le_mul_of_one_le_of_one_le (by linarith) hV_ge
    have hpt_Θ : ∀ x ∈ ((Δ₁ᶜ ∩ Δ₂ᶜ) ∩ P₁.support) ∩ P₂.support, err x ≤
        (constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
          ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b))) * fprod x := by
      rintro x ⟨⟨⟨hx₁c, hx₂c⟩, hx₁s⟩, hx₂s⟩
      have hx₁ := hx₁c
      have hx₂ := hx₂c
      rw [Set.mem_compl_iff, mem_highDensityLevel_iff, not_le] at hx₁ hx₂
      have hpx_pos : 0 < localDensity hP₁ x := localDensity_pos_of_mem_support hP₁ hx₁s
      have hqx_pos : 0 < localDensity hP₂ x := localDensity_pos_of_mem_support hP₂ hx₂s
      have hnp_le : (n : ℝ) * localDensity hP₁ x ≤ 2 * C₁ * V_τ * logArg := by
        have hx' := mul_le_mul_of_nonneg_left hx₁.le hn_pos.le
        rw [mul_div_cancel₀ _ hn_pos.ne'] at hx'
        calc (n : ℝ) * localDensity hP₁ x ≤ C₁ * (ℓ₁ : ℝ) := hx'
          _ ≤ C₁ * (2 * V_τ * logArg) := mul_le_mul_of_nonneg_left hℓ₁_2V hC₁_pos.le
          _ = 2 * C₁ * V_τ * logArg := by ring
      have hmq_le : (m : ℝ) * localDensity hP₂ x ≤ 2 * C₂ * V_τ * logArg := by
        have hx' := mul_le_mul_of_nonneg_left hx₂.le hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne'] at hx'
        calc (m : ℝ) * localDensity hP₂ x ≤ C₂ * (ℓ₂ : ℝ) := hx'
          _ ≤ C₂ * (2 * V_τ * logArg) := mul_le_mul_of_nonneg_left hℓ₂_2V hC₂_pos.le
          _ = 2 * C₂ * V_τ * logArg := by ring
      have h1 : 1 ≤ ((2 * C₁ * V_τ * logArg) / ((n : ℝ) * localDensity hP₁ x)) ^ (γ * a) :=
        Real.one_le_rpow ((one_le_div (mul_pos hn_pos hpx_pos)).mpr hnp_le) hga_nn
      have h2 : 1 ≤ ((2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x)) ^ (s * b) :=
        Real.one_le_rpow ((one_le_div (mul_pos hm_pos hqx_pos)).mpr hmq_le) hsb_nn
      have hpow₁ : (2 * C₁ * V_τ) ^ (γ * a) ≤ (2 * C₁ * V_τ) ^ rBeta :=
        Real.rpow_le_rpow_of_exponent_le h2C₁V (by linarith)
      have hpow₂ : (2 * C₂ * V_τ) ^ (s * b) ≤ (2 * C₂ * V_τ) ^ rBeta :=
        Real.rpow_le_rpow_of_exponent_le h2C₂V (by linarith)
      have hsplit_pow :
          ((2 * C₁ * V_τ * logArg) / ((n : ℝ) * localDensity hP₁ x)) ^ (γ * a) *
              ((2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x)) ^ (s * b) =
            ((2 * C₁ * V_τ) ^ (γ * a) * (2 * C₂ * V_τ) ^ (s * b)) *
              ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) * fprod x := by
        rw [Real.div_rpow (mul_nonneg (by positivity) hlog_pos.le)
            (mul_nonneg hn_pos.le hpx_pos.le),
          Real.mul_rpow (by positivity) hlog_pos.le,
          Real.mul_rpow hn_pos.le hpx_pos.le,
          Real.div_rpow (mul_nonneg (by positivity) hlog_pos.le) (mul_nonneg hm_pos.le hqx_pos.le),
          Real.mul_rpow (by positivity) hlog_pos.le,
          Real.mul_rpow hm_pos.le hqx_pos.le,
          Real.div_rpow hlog_pos.le hn_pos.le, Real.div_rpow hlog_pos.le hm_pos.le]
        dsimp [fprod]
        rw [Real.rpow_neg hpx_pos.le, Real.rpow_neg hqx_pos.le]
        ring
      have h1_le_prod : 1 ≤ ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
          ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) * fprod x := by
        calc (1 : ℝ) ≤ ((2 * C₁ * V_τ * logArg) / ((n : ℝ) * localDensity hP₁ x)) ^ (γ * a) *
              ((2 * C₂ * V_τ * logArg) / ((m : ℝ) * localDensity hP₂ x)) ^ (s * b) :=
                one_le_mul_of_one_le_of_one_le h1 h2
          _ = ((2 * C₁ * V_τ) ^ (γ * a) * (2 * C₂ * V_τ) ^ (s * b)) *
                ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) * fprod x :=
                hsplit_pow
          _ ≤ ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
                ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) * fprod x := by
                gcongr
      calc err x ≤ constTwoSampleTheta d α ν L τ := hΘ x ⟨hx₁c, hx₂c⟩
        _ = constTwoSampleTheta d α ν L τ * 1 := (mul_one _).symm
        _ ≤ constTwoSampleTheta d α ν L τ *
              (((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
                ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) * fprod x) :=
            mul_le_mul_of_nonneg_left h1_le_prod hTheta_nn
        _ = _ := by ring
    have hcoef_nn : 0 ≤ constTwoSampleTheta d α ν L τ *
        ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
        ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b)) := by positivity
    calc ∫ x in ((Δ₁ᶜ ∩ Δ₂ᶜ) ∩ P₁.support) ∩ P₂.support, err x ∂Q
        ≤ ∫ x in ((Δ₁ᶜ ∩ Δ₂ᶜ) ∩ P₁.support) ∩ P₂.support,
            (constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
              ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b))) * fprod x ∂Q :=
          setIntegral_mono_on herr_int.integrableOn (hint_prod.integrableOn.const_mul _) hS_meas
            hpt_Θ
      _ = (constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
            ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b))) *
            ∫ x in ((Δ₁ᶜ ∩ Δ₂ᶜ) ∩ P₁.support) ∩ P₂.support, fprod x ∂Q := integral_const_mul _ _
      _ ≤ (constTwoSampleTheta d α ν L τ * ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) *
            ((logArg / (n : ℝ)) ^ (γ * a) * (logArg / (m : ℝ)) ^ (s * b))) *
            ((transferFn P₁ Q γ).toReal ^ a * (transferFn P₂ Q s).toReal ^ b) :=
          mul_le_mul_of_nonneg_left (hset_mono _) hcoef_nn
      _ = constTwoSampleTheta d α ν L τ *
            ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) * R_acc := by
          dsimp [R_acc]; ring
  calc ∫ x, err x ∂Q
      = (∫ x in Δ₁ ∩ Δ₂, err x ∂Q) + (∫ x in Δ₁ ∩ Δ₂ᶜ, err x ∂Q) +
          (∫ x in Δ₁ᶜ ∩ Δ₂, err x ∂Q) + ∫ x in Δ₁ᶜ ∩ Δ₂ᶜ, err x ∂Q := hsplit
    _ ≤ constTwoSampleDelta d θ α ν L β τ κ₁ κ₂ * (max κ₁⁻¹ 1 * max κ₂⁻¹ 1) * R_acc +
          constTwoSampleGamma d θ α ν L β τ κ₁ κ₂ * (2 * C₂ * V_τ) ^ rBeta * R_acc +
          constTwoSampleGamma d θ α ν L β τ κ₂ κ₁ * (2 * C₁ * V_τ) ^ rBeta * R_acc +
          constTwoSampleTheta d α ν L τ *
            ((2 * C₁ * V_τ) ^ rBeta * (2 * C₂ * V_τ) ^ rBeta) * R_acc :=
        add_le_add (add_le_add (add_le_add hΔ_bd hΓ₁_bd) hΓ₂_bd) hΘ_bd
    _ = constTwoSampleAccel d θ L α ν β τ κ₁ κ₂ * R_acc := by
        rw [constTwoSampleAccel_def]
        dsimp [rBeta, C₁, C₂, V_τ]; ring

end RegionIntegrals

end Papers.arxiv_2603_05897
