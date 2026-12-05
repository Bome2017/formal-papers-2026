module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2609_08783.CertificateBoxes
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.HolderClasses
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectionMatrices
public import Papers.arxiv_2609_08783.WitnessScreen
import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Probability.Moments.Variance

/-!
# Fixed-Sample Certificate Cell Availability via Second-Moment Bounds

Formalizes the de-Poissonization-free second-moment availability proof from Appendix A.3 of
Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`): the normalized cell measure `ν_Q`,
the fixed-sample certificate weight `w_Q(h)` and its uniform scaling bounds, the symmetry-broken
fixed-sample certificate indicator `ξ_Q(h)` and its deterministic containment in
`goodWitnessCells`, exact first and cross moments under `designPiMeasure`, uniform expectation and
covariance bounds, and the Chebyshev/Cantelli finite-sample and asymptotic availability bounds
(`lem:pe-availability-chebyshev`).

## Main declarations

* `Papers.«arxiv-2609.08783».certNormMeasure`, `certWeight`, `certWeight_bounds`: normalized cell
  measure `ν_Q`, certificate weight `w_Q(h)`, and uniform scaling `w_Q(h) ≍ 2^{-r(q+2)} h^d`.
* `Papers.«arxiv-2609.08783».certCellEvent`, `certCellSet`, `certCellIndicator`: symmetry-broken
  certificate event and `{0, 1}`-valued indicator `ξ_Q(h)` (`m.tex:1383--1391`).
* `Papers.«arxiv-2609.08783».certCellIndicator_le_goodWitnessCell`: deterministic verification
  that certified cells satisfy `isGoodWitnessCell` (`m.tex:1480`).
* `Papers.«arxiv-2609.08783».integral_certCellIndicator_eq`,
  `Papers.«arxiv-2609.08783».integral_certCellIndicator_mul_eq`: exact first and cross moments of
  `ξ_Q(h)` (`eq:fixed-certificate-probability`, `m.tex:1401--1423`).
* `Papers.«arxiv-2609.08783».certCellExpectation_bounds`, `certCellCov_le`: uniform bounds
  `α_Q(h) ≍ h^d` and `Cov(ξ_Q, ξ_R) ≤ (C / n) α_Q α_R` (`eq:fixed-certificate-covariance`).
* `Papers.«arxiv-2609.08783».fixed_sample_availability_bound`, `availability_chebyshev`:
  finite-sample and asymptotic `O(1 / (n t_n^d))` availability bounds
  (`lem:pe-availability-chebyshev`).

## Source correspondence

* `m.tex`, Appendix A.3 (`sec:availability-chebyshev`, `lem:pe-availability-chebyshev`,
  `eq:fixed-cell-measure-bounds`--`eq:fixed-certificate-chebyshev`, lines 1348--1481).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_08783

private lemma isProbabilityMeasure_designPiMeasure {c : ModelConstants}
    {θ : RegressionParam c.d} (hθ : InTheta c θ) (n : ℕ) :
    IsProbabilityMeasure (designPiMeasure θ.p n) := by
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  rw [designPiMeasure_def]; infer_instance

/-! ### 1. Normalized cell measure `ν_Q` and certificate weight `w_Q(h)` -/

/-- Normalized cell design measure `ν_Q(A) = P_X({x ∈ Q | A_Q⁻¹(x - b_Q) ∈ A})` (`m.tex:1366`). -/
noncomputable def certNormMeasure {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((designMeasure p).restrict (cellSet hd r Q)).map (normCoord Q)

lemma certNormMeasure_def {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    certNormMeasure hd r Q p = ((designMeasure p).restrict (cellSet hd r Q)).map (normCoord Q) := by
  rfl

lemma certNormMeasure_apply {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    certNormMeasure hd r Q p A = designMeasure p {x ∈ cellSet hd r Q | normCoord Q x ∈ A} := by
  rw [certNormMeasure_def, Measure.map_apply (measurable_normCoord Q) hA,
    Measure.restrict_apply (hA.preimage (measurable_normCoord Q))]
  congr 1; ext x
  simp [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_comm]

lemma certNormMeasure_univ {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    certNormMeasure hd r Q p Set.univ = designMeasure p (cellSet hd r Q) := by
  rw [certNormMeasure_apply hd r Q p MeasurableSet.univ]; simp

/-- Uniform density bounds for `certNormMeasure` on measurable subsets of `[0, 1]^d`
(`eq:fixed-cell-measure-bounds`). -/
theorem certNormMeasure_bounds {c : ModelConstants} {θ : RegressionParam c.d} (hθ : InTheta c θ)
    (hd : 0 < c.d) (r : ℕ) (Q : CellIndex c.d r) {A : Set (EuclideanSpace ℝ (Fin c.d))}
    (hA : MeasurableSet A) (hA_sub : A ⊆ unitCube c.d) :
    ENNReal.ofReal (c.pMin / (2 ^ r : ℝ)) * volume A ≤ certNormMeasure hd r Q θ.p A ∧
      certNormMeasure hd r Q θ.p A ≤ ENNReal.ofReal (c.pMax / (2 ^ r : ℝ)) * volume A := by
  rw [certNormMeasure_apply hd r Q θ.p hA]
  exact designMeasure_cellSet_bounds hθ hd r Q hA hA_sub

private lemma certNormMeasure_real_bounds {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) (Q : CellIndex c.d r)
    {A : Set (EuclideanSpace ℝ (Fin c.d))} (hA : MeasurableSet A) (hA_sub : A ⊆ unitCube c.d)
    (hA_top : volume A ≠ ⊤) :
    (c.pMin / (2 ^ r : ℝ)) * (volume A).toReal ≤ (certNormMeasure hd r Q θ.p).real A ∧
      (certNormMeasure hd r Q θ.p).real A ≤ (c.pMax / (2 ^ r : ℝ)) * (volume A).toReal := by
  have hb := certNormMeasure_bounds hθ hd r Q hA hA_sub
  have htop : ENNReal.ofReal (c.pMax / (2 ^ r : ℝ)) * volume A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_top
  have hfin : certNormMeasure hd r Q θ.p A ≠ ⊤ := ne_top_of_le_ne_top htop hb.2
  have hpMin : 0 ≤ c.pMin / (2 ^ r : ℝ) := div_nonneg c.zero_lt_pMin.le (by positivity)
  have hpMax : 0 ≤ c.pMax / (2 ^ r : ℝ) :=
    div_nonneg (lt_trans c.zero_lt_pMin c.pMin_lt_pMax).le (by positivity)
  rw [measureReal_def]
  exact ⟨by have h := ENNReal.toReal_mono hfin hb.1
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpMin] at h,
         by have h := ENNReal.toReal_mono htop hb.2
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpMax] at h⟩

/-- Fixed-sample certificate weight `w_Q(h)` (`eq:fixed-certificate-weight`, `m.tex:1384--1392`). -/
noncomputable def certWeight {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) : ℝ :=
  let ν := certNormMeasure hd r Q p
  (∏ j : Fin q, ν.real (certBox hd ψ j)) * (1 / 2) *
    (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
      (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂(ν.prod ν)).toReal

lemma certWeight_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    certWeight hd r ψ Q p h =
      (∏ j : Fin q, (certNormMeasure hd r Q p).real (certBox hd ψ j)) * (1 / 2) *
        (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
          (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0)
            ∂((certNormMeasure hd r Q p).prod (certNormMeasure hd r Q p))).toReal := by
  rfl

lemma certWeight_nonneg {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    0 ≤ certWeight hd r ψ Q p h := by
  rw [certWeight_def]
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
    (by positivity)) ENNReal.toReal_nonneg

/-- Uniform lower and upper bounds on `certWeight` (`eq:fixed-certificate-weight-bounds`,
`m.tex:1394--1399`), with constants `0 < c_w ≤ C_w` depending only on `c` and `ψ`. -/
theorem certWeight_bounds {c : ModelConstants} (hd : 0 < c.d) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) :
    ∃ c_w > 0, ∃ C_w ≥ c_w,
      ∀ (r : ℕ) (Q : CellIndex c.d r) (θ : RegressionParam c.d), InTheta c θ →
        ∀ h : ℝ, 0 < h → h ≤ certH0 hd ψ →
          c_w * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ)) * h ^ c.d ≤ certWeight hd r ψ Q θ.p h ∧
          certWeight hd r ψ Q θ.p h ≤ C_w * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ)) * h ^ c.d := by
  let boxVolProd : ℝ := ∏ j : Fin q, (volume (certBox hd ψ j)).toReal
  let v0In : ℝ := (volume (certBox0Inner hd ψ)).toReal
  let v0Out : ℝ := (volume (certBox0 hd ψ)).toReal
  let c_w : ℝ := c.pMin ^ (q + 2) * boxVolProd * (1 / 2) * v0In
  let C_w : ℝ := c.pMax ^ (q + 2) * boxVolProd * (1 / 2) * v0Out
  have hboxVol_pos : 0 < boxVolProd := Finset.prod_pos fun j _ =>
    ENNReal.toReal_pos (volume_certBox_pos hd ψ j).ne' (volume_certBox_ne_top hd ψ j)
  have hv0In_pos : 0 < v0In := ENNReal.toReal_pos (volume_certBox0Inner_pos hd ψ).ne'
    (ne_top_of_le_ne_top (volume_certBox0_ne_top hd ψ)
      (measure_mono (certBox0Inner_subset_certBox0 hd ψ)))
  have hv0_le : v0In ≤ v0Out := ENNReal.toReal_mono (volume_certBox0_ne_top hd ψ)
    (measure_mono (certBox0Inner_subset_certBox0 hd ψ))
  have hc_pMin : 0 < c.pMin := c.zero_lt_pMin
  have hc_pMax : 0 < c.pMax := lt_trans hc_pMin c.pMin_lt_pMax
  have hboxVol_nn : 0 ≤ boxVolProd := hboxVol_pos.le
  have hv0In_nn : 0 ≤ v0In := hv0In_pos.le
  have hc_w_pos : 0 < c_w :=
    mul_pos (mul_pos (mul_pos (pow_pos hc_pMin _) hboxVol_pos) (by norm_num)) hv0In_pos
  have hc_w_le : c_w ≤ C_w := by
    have hpow_p : c.pMin ^ (q + 2) ≤ c.pMax ^ (q + 2) :=
      pow_le_pow_left₀ hc_pMin.le c.pMin_lt_pMax.le _
    dsimp only [c_w, C_w]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_p hboxVol_nn)
      (by norm_num)) hv0_le hv0In_nn (by positivity)
  refine ⟨c_w, hc_w_pos, C_w, hc_w_le, fun r Q θ hθ h hh_pos hh_le => ?_⟩
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsFiniteMeasure (certNormMeasure hd r Q θ.p) := by
    rw [certNormMeasure_def]; infer_instance
  let ν : Measure (EuclideanSpace ℝ (Fin c.d)) := certNormMeasure hd r Q θ.p
  have hpMin : 0 ≤ c.pMin / (2 ^ r : ℝ) := div_nonneg c.zero_lt_pMin.le (by positivity)
  have hpMax : 0 ≤ c.pMax / (2 ^ r : ℝ) := div_nonneg hc_pMax.le (by positivity)
  have hbox := fun j : Fin q => certNormMeasure_real_bounds hθ hd r Q
    (measurableSet_certBox hd ψ j) (certBox_subset_unitCube hd ψ j) (volume_certBox_ne_top hd ψ j)
  have hprod_low :
      (c.pMin / (2 ^ r : ℝ)) ^ q * boxVolProd ≤ ∏ j : Fin q, ν.real (certBox hd ψ j) := by
    have hle := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin q)))
      (fun _ _ => mul_nonneg hpMin ENNReal.toReal_nonneg) fun j _ => (hbox j).1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hprod_upp :
      (∏ j : Fin q, ν.real (certBox hd ψ j)) ≤ (c.pMax / (2 ^ r : ℝ)) ^ q * boxVolProd := by
    have hle := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin q)))
      (fun _ _ => measureReal_nonneg) fun j _ => (hbox j).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hf_meas : Measurable (fun uv : EuclideanSpace ℝ (Fin c.d) × EuclideanSpace ℝ (Fin c.d) =>
      if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_closePairSet c.d (h / 2)) measurable_const measurable_const
  have hprod_int : (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
      (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂(ν.prod ν)) =
      ∫⁻ u in certBox0 hd ψ, ∫⁻ v in certBox0 hd ψ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂ν ∂ν := by
    rw [← Measure.prod_restrict, lintegral_prod _ hf_meas.aemeasurable]
  have hpair := cert_close_pair_lintegral_bounds_of_measure (certCenter0 hd ψ) hh_pos
    (hh_le.trans (certH0_le_certRadius hd ψ)) ν fun hA hA_sub => by
      rw [← certBox0_def hd ψ] at hA_sub
      exact certNormMeasure_bounds hθ hd r Q hA
        (hA_sub.trans (certBox0_subset_unitCube hd ψ))
  simp only [← certBox0_def hd ψ, ← certBox0Inner_def hd ψ] at hpair
  have hpair_top : ENNReal.ofReal (c.pMax / (2 ^ r : ℝ)) ^ 2 * volume (certBox0 hd ψ) *
      ENNReal.ofReal (h ^ c.d) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (volume_certBox0_ne_top hd ψ)) ENNReal.ofReal_ne_top
  have hpair_low : (c.pMin / (2 ^ r : ℝ)) ^ 2 * v0In * h ^ c.d ≤
      (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
        (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂(ν.prod ν)).toReal := by
    have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top hpair_top hpair.2) hpair.1
    rw [← hprod_int] at h1
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hpMin,
      ENNReal.toReal_ofReal (pow_pos hh_pos _).le, v0In] using h1
  have hpair_upp : (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
      (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂(ν.prod ν)).toReal ≤
      (c.pMax / (2 ^ r : ℝ)) ^ 2 * v0Out * h ^ c.d := by
    have h1 := ENNReal.toReal_mono hpair_top hpair.2
    rw [← hprod_int] at h1
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hpMax,
      ENNReal.toReal_ofReal (pow_pos hh_pos _).le, v0Out] using h1
  have hpow2 : ∀ p : ℝ, (p / (2 ^ r : ℝ)) ^ q * (p / (2 ^ r : ℝ)) ^ 2 =
      p ^ (q + 2) * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ)) := fun p => by
    rw [div_pow, div_pow, show -(q + 2 : ℤ) = -((q + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_add p q 2, pow_add (2 ^ r : ℝ) q 2, mul_inv]
    ring
  rw [certWeight_def]
  constructor
  · calc c_w * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ)) * h ^ c.d
        = (c.pMin ^ (q + 2) * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ))) *
            (boxVolProd * (1 / 2) * v0In * h ^ c.d) := by dsimp only [c_w]; ring
      _ = ((c.pMin / (2 ^ r : ℝ)) ^ q * boxVolProd) * (1 / 2) *
            ((c.pMin / (2 ^ r : ℝ)) ^ 2 * v0In * h ^ c.d) := by rw [← hpow2 c.pMin]; ring
      _ ≤ (∏ j : Fin q, ν.real (certBox hd ψ j)) * (1 / 2) *
            (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
              (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂(ν.prod ν)).toReal := by
          gcongr
  · calc (∏ j : Fin q, ν.real (certBox hd ψ j)) * (1 / 2) *
          (∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
            (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂(ν.prod ν)).toReal
        ≤ ((c.pMax / (2 ^ r : ℝ)) ^ q * boxVolProd) * (1 / 2) *
            ((c.pMax / (2 ^ r : ℝ)) ^ 2 * v0Out * h ^ c.d) := by gcongr
      _ = (c.pMax ^ (q + 2) * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ))) *
            (boxVolProd * (1 / 2) * v0Out * h ^ c.d) := by rw [← hpow2 c.pMax]; ring
      _ = C_w * (2 ^ r : ℝ) ^ (-(q + 2 : ℤ)) * h ^ c.d := by dsimp only [C_w]; ring

/-! ### 2. Symmetry-broken fixed-sample certificate indicator `ξ_Q(h)` -/

private noncomputable def certCellNormSubSet {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ) :
    Set (Fin (q + 2) → EuclideanSpace ℝ (Fin d)) :=
  {U | (∀ j : Fin q, U (j.castAdd 2) ∈ cellSet hd r Q ∧
          normCoord Q (U (j.castAdd 2)) ∈ certBox hd ψ j) ∧
       U ⟨q, by omega⟩ ∈ cellSet hd r Q ∧ normCoord Q (U ⟨q, by omega⟩) ∈ certBox0 hd ψ ∧
       U ⟨q + 1, by omega⟩ ∈ cellSet hd r Q ∧ normCoord Q (U ⟨q + 1, by omega⟩) ∈ certBox0 hd ψ ∧
       linfNorm (normCoord Q (U ⟨q, by omega⟩) - normCoord Q (U ⟨q + 1, by omega⟩)) ≤ h / 2}

private lemma measurableSet_certCellNormSubSet {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ) :
    MeasurableSet (certCellNormSubSet hd r ψ Q h) := by
  have hcell : ∀ k : Fin (q + 2), MeasurableSet {U : Fin (q + 2) → EuclideanSpace ℝ (Fin d) |
      U k ∈ cellSet hd r Q} :=
    fun k => (measurableSet_cellSet hd r Q).preimage (measurable_pi_apply k)
  have hbox : ∀ j : Fin q, MeasurableSet {U : Fin (q + 2) → EuclideanSpace ℝ (Fin d) |
      normCoord Q (U (j.castAdd 2)) ∈ certBox hd ψ j} := fun j =>
    (measurableSet_certBox hd ψ j).preimage ((measurable_normCoord Q).comp (measurable_pi_apply _))
  have hbox0 : ∀ a : Fin (q + 2), MeasurableSet {U : Fin (q + 2) → EuclideanSpace ℝ (Fin d) |
      normCoord Q (U a) ∈ certBox0 hd ψ} := fun a =>
    (measurableSet_certBox0 hd ψ).preimage ((measurable_normCoord Q).comp (measurable_pi_apply _))
  have hclose : MeasurableSet {U : Fin (q + 2) → EuclideanSpace ℝ (Fin d) |
      linfNorm (normCoord Q (U ⟨q, by omega⟩) -
        normCoord Q (U ⟨q + 1, by omega⟩)) ≤ h / 2} :=
    measurableSet_le ((measurable_linfNorm d).comp
      (((measurable_normCoord Q).comp
        (measurable_pi_apply (⟨q, by omega⟩ : Fin (q + 2)))).sub
        ((measurable_normCoord Q).comp
          (measurable_pi_apply (⟨q + 1, by omega⟩ : Fin (q + 2))))))
      measurable_const
  rw [certCellNormSubSet]
  exact ((Set.ofPred_forall _).symm ▸ MeasurableSet.iInter fun j =>
      (hcell _).inter (hbox j)).inter
    ((hcell _).inter ((hbox0 _).inter ((hcell _).inter ((hbox0 _).inter hclose))))

/-- Single-embedding fixed-sample certificate event for `π : Fin (q + 2) ↪ Fin n`
(`m.tex:1383--1384`). -/
def certCellEvent {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) (π : Fin (q + 2) ↪ Fin n) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {X | (∀ j : Fin q, X (π (j.castAdd 2)) ∈ cellSet hd r Q ∧
          normCoord Q (X (π (j.castAdd 2))) ∈ certBox hd ψ j) ∧
       X (π ⟨q, by omega⟩) ∈ cellSet hd r Q ∧
       normCoord Q (X (π ⟨q, by omega⟩)) ∈ certBox0 hd ψ ∧
       X (π ⟨q + 1, by omega⟩) ∈ cellSet hd r Q ∧
       normCoord Q (X (π ⟨q + 1, by omega⟩)) ∈ certBox0 hd ψ ∧
       linfNorm (normCoord Q (X (π ⟨q, by omega⟩)) -
         normCoord Q (X (π ⟨q + 1, by omega⟩))) ≤ h / 2 ∧
       ∀ i : Fin n, i ∉ Set.range π → X i ∉ cellSet hd r Q}

lemma certCellEvent_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) (π : Fin (q + 2) ↪ Fin n) :
    certCellEvent hd r ψ Q n h π =
      {X | (∀ j : Fin q, X (π (j.castAdd 2)) ∈ cellSet hd r Q ∧
              normCoord Q (X (π (j.castAdd 2))) ∈ certBox hd ψ j) ∧
           X (π ⟨q, by omega⟩) ∈ cellSet hd r Q ∧
           normCoord Q (X (π ⟨q, by omega⟩)) ∈ certBox0 hd ψ ∧
           X (π ⟨q + 1, by omega⟩) ∈ cellSet hd r Q ∧
           normCoord Q (X (π ⟨q + 1, by omega⟩)) ∈ certBox0 hd ψ ∧
           linfNorm (normCoord Q (X (π ⟨q, by omega⟩)) -
             normCoord Q (X (π ⟨q + 1, by omega⟩))) ≤ h / 2 ∧
           ∀ i : Fin n, i ∉ Set.range π → X i ∉ cellSet hd r Q} := by
  rfl

private lemma mem_certCellEvent_iff {d ℓ q r n : ℕ} {hd : 0 < d}
    {ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)} {Q : CellIndex d r} {h : ℝ}
    {π : Fin (q + 2) ↪ Fin n} {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    X ∈ certCellEvent hd r ψ Q n h π ↔
      (fun j => X (π j)) ∈ certCellNormSubSet hd r ψ Q h ∧
        ∀ i : Fin n, i ∉ Set.range π → X i ∉ cellSet hd r Q := by
  simp only [certCellEvent_def, certCellNormSubSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨a, b, c, d, e, f⟩, g⟩,
    fun ⟨⟨a, b, c, d, e, f⟩, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

private lemma mem_cellSet_of_mem_certCellNormSubSet {d ℓ q r : ℕ} {hd : 0 < d}
    {ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)} {Q : CellIndex d r} {h : ℝ}
    {U : Fin (q + 2) → EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ certCellNormSubSet hd r ψ Q h) (k : Fin (q + 2)) :
    U k ∈ cellSet hd r Q := by
  rw [certCellNormSubSet] at hU
  rcases lt_trichotomy k.1 q with hk | hk | hk
  · rw [show k = (⟨k.1, hk⟩ : Fin q).castAdd 2 from Fin.ext rfl]; exact (hU.1 ⟨k.1, hk⟩).1
  · rw [show k = ⟨q, by omega⟩ from Fin.ext hk]; exact hU.2.1
  · have hklt := k.isLt
    have hk1 : k.1 = q + 1 := by omega
    rw [show k = ⟨q + 1, by omega⟩ from Fin.ext hk1]; exact hU.2.2.2.1

private lemma mem_cellSet_of_mem_certCellEvent {d ℓ q r n : ℕ} {hd : 0 < d}
    {ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)} {Q : CellIndex d r} {h : ℝ}
    {π : Fin (q + 2) ↪ Fin n} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : X ∈ certCellEvent hd r ψ Q n h π) (k : Fin (q + 2)) :
    X (π k) ∈ cellSet hd r Q :=
  mem_cellSet_of_mem_certCellNormSubSet (mem_certCellEvent_iff.mp hX).1 k

lemma measurableSet_certCellEvent {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) (π : Fin (q + 2) ↪ Fin n) :
    MeasurableSet (certCellEvent hd r ψ Q n h π) := by
  have heq : certCellEvent hd r ψ Q n h π =
      {X | (fun j => X (π j)) ∈ certCellNormSubSet hd r ψ Q h} ∩
        ⋂ i : {i : Fin n // i ∉ Set.range π}, {X | X i.1 ∉ cellSet hd r Q} := by
    ext X; rw [mem_certCellEvent_iff]
    simp [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  rw [heq]
  exact ((measurableSet_certCellNormSubSet hd r ψ Q h).preimage
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (π j))).inter
    (MeasurableSet.iInter fun i =>
      (measurableSet_cellSet hd r Q).compl.preimage (measurable_pi_apply i.1))

/-- Symmetry-broken certificate events are pairwise disjoint across ordered embeddings
`π : {π : Fin (q + 2) ↪ Fin n // π q < π (q + 1)}` (`m.tex:1383--1408`). -/
theorem pairwise_disjoint_certCellEvent {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) :
    Set.Pairwise Set.univ
      (fun π₁ π₂ : {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} =>
        Disjoint (certCellEvent hd r ψ Q n h π₁.1) (certCellEvent hd r ψ Q n h π₂.1)) := by
  intro π₁ _ π₂ _ hne; rw [Set.disjoint_left]; intro X hX₁ hX₂; apply hne
  have hmem_range : ∀ k : Fin (q + 2), π₂.1 k ∈ Set.range π₁.1 := fun k => by_contra fun hnot =>
    hX₁.2.2.2.2.2.2 (π₂.1 k) hnot (mem_cellSet_of_mem_certCellEvent hX₂ k)
  have hj_eq : ∀ j : Fin q, π₂.1 (j.castAdd 2) = π₁.1 (j.castAdd 2) := fun j => by
    obtain ⟨k, hk⟩ := hmem_range (j.castAdd 2)
    have hU : normCoord Q (X (π₁.1 k)) ∈ certBox hd ψ j := hk ▸ (hX₂.1 j).2
    rcases lt_trichotomy k.1 q with hkq | hkq | hkq
    · let j' : Fin q := ⟨k.1, hkq⟩
      have hk' : k = j'.castAdd 2 := Fin.ext rfl
      have hU' : normCoord Q (X (π₁.1 k)) ∈ certBox hd ψ j' := hk' ▸ (hX₁.1 j').2
      by_cases hjj : j' = j
      · rw [← hk, hk', hjj]
      · exact absurd hU' (Set.disjoint_right.mp
          (pairwise_disjoint_certBox hd ψ (Set.mem_univ j') (Set.mem_univ j) hjj) hU)
    · have hk_eq : k = ⟨q, by omega⟩ := Fin.ext hkq
      rw [hk_eq] at hU
      exact absurd hU (Set.disjoint_left.mp (disjoint_certBox0_certBox hd ψ j) hX₁.2.2.1)
    · have hklt := k.isLt
      have hk1 : k.1 = q + 1 := by omega
      have hk_eq : k = ⟨q + 1, by omega⟩ := Fin.ext hk1
      rw [hk_eq] at hU
      exact absurd hU (Set.disjoint_left.mp (disjoint_certBox0_certBox hd ψ j) hX₁.2.2.2.2.1)
  have hpair_mem : ∀ a : Fin (q + 2), a = ⟨q, by omega⟩ ∨ a = ⟨q + 1, by omega⟩ →
      π₂.1 a = π₁.1 ⟨q, by omega⟩ ∨ π₂.1 a = π₁.1 ⟨q + 1, by omega⟩ := fun a ha => by
    obtain ⟨k, hk⟩ := hmem_range a
    rcases lt_trichotomy k.1 q with hkq | hkq | hkq
    · let j : Fin q := ⟨k.1, hkq⟩
      have h1 : π₂.1 a = π₂.1 (j.castAdd 2) := by
        rw [← hk, show k = j.castAdd 2 from Fin.ext rfl, hj_eq j]
      have ha_eq := congrArg Fin.val (π₂.1.injective h1)
      exfalso; rcases ha with rfl | rfl <;> exact absurd ha_eq (by simp [j]; omega)
    · exact Or.inl (by rw [← hk, show k = ⟨q, by omega⟩ from Fin.ext hkq])
    · have hklt := k.isLt
      have hk1 : k.1 = q + 1 := by omega
      exact Or.inr (by rw [← hk, show k = ⟨q + 1, by omega⟩ from Fin.ext hk1])
  have hq0 : π₂.1 ⟨q, by omega⟩ = π₁.1 ⟨q, by omega⟩ := by
    rcases hpair_mem ⟨q, by omega⟩ (Or.inl rfl) with h0 | h1
    · exact h0
    · exfalso; rcases hpair_mem ⟨q + 1, by omega⟩ (Or.inr rfl) with h2 | h3
      · have hlt₂ := π₂.2; rw [h1, h2] at hlt₂; exact lt_asymm π₁.2 hlt₂
      · exact absurd (congrArg Fin.val (π₂.1.injective (h1.trans h3.symm))) (by omega)
  have hq1 : π₂.1 ⟨q + 1, by omega⟩ = π₁.1 ⟨q + 1, by omega⟩ := by
    rcases hpair_mem ⟨q + 1, by omega⟩ (Or.inr rfl) with h0 | h1
    · exfalso; exact absurd (congrArg Fin.val (π₂.1.injective (h0.trans hq0.symm))) (by omega)
    · exact h1
  apply Subtype.ext; refine DFunLike.ext _ _ fun k => ?_
  rcases lt_trichotomy k.1 q with hkq | hkq | hkq
  · rw [show k = (⟨k.1, hkq⟩ : Fin q).castAdd 2 from Fin.ext rfl]
    exact (hj_eq ⟨k.1, hkq⟩).symm
  · rw [show k = ⟨q, by omega⟩ from Fin.ext hkq]; exact hq0.symm
  · have hklt := k.isLt
    have hk1 : k.1 = q + 1 := by omega
    rw [show k = ⟨q + 1, by omega⟩ from Fin.ext hk1]; exact hq1.symm

/-- Disjoint union of all symmetry-broken certificate events on cell `Q`. -/
def certCellSet {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  ⋃ π : {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩},
    certCellEvent hd r ψ Q n h π.1

lemma certCellSet_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) :
    certCellSet hd r ψ Q n h =
      ⋃ π : {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩},
        certCellEvent hd r ψ Q n h π.1 := by
  rfl

lemma measurableSet_certCellSet {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (n : ℕ) (h : ℝ) :
    MeasurableSet (certCellSet hd r ψ Q n h) :=
  MeasurableSet.iUnion fun π => measurableSet_certCellEvent hd r ψ Q n h π.1

/-- Symmetry-broken fixed-sample certificate indicator `ξ_Q(h)` (`m.tex:1383`). -/
noncomputable def certCellIndicator {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (certCellSet hd r ψ Q n h).indicator (fun _ => (1 : ℝ)) X

lemma certCellIndicator_def {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    certCellIndicator hd r ψ Q h X =
      (certCellSet hd r ψ Q n h).indicator (fun _ => (1 : ℝ)) X := by
  rfl

lemma certCellIndicator_eq_zero_or_one {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    certCellIndicator hd r ψ Q h X = 0 ∨ certCellIndicator hd r ψ Q h X = 1 := by
  classical
  rw [certCellIndicator_def, Set.indicator_apply]; split_ifs <;> simp

lemma certCellIndicator_eq_one_iff {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    certCellIndicator hd r ψ Q h X = 1 ↔ X ∈ certCellSet hd r ψ Q n h := by
  classical
  rw [certCellIndicator_def, Set.indicator_apply]; split_ifs with hx <;> simp [hx]

lemma measurable_certCellIndicator {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (n : ℕ)
    (h : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) => certCellIndicator hd r ψ Q h X) :=
  measurable_const.indicator (measurableSet_certCellSet hd r ψ Q n h)

lemma memLp_certCellIndicator {c : ModelConstants} {θ : RegressionParam c.d} (hθ : InTheta c θ)
    (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (Q : CellIndex c.d r) (n : ℕ) (h : ℝ) :
    MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) => certCellIndicator hd r ψ Q h X) 2
      (designPiMeasure θ.p n) := by
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := isProbabilityMeasure_designPiMeasure hθ n
  refine MemLp.of_bound (measurable_certCellIndicator hd r ψ Q n h).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun X => ?_)
  rcases certCellIndicator_eq_zero_or_one hd r ψ Q h X with h0 | h1 <;> simp [*]

/-- Deterministic screen verification: whenever `0 < h ≤ certH0` and `certCellIndicator = 1`,
cell `Q` belongs to `goodWitnessCells` (`m.tex:1480`). -/
theorem certCellIndicator_le_goodWitnessCell {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {n : ℕ}
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ certH0 hd ψ)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hcert : certCellIndicator hd r ψ Q h X = 1) :
    isGoodWitnessCell hd r ψ Q X (certKappa hd ψ) h certV0 := by
  rw [certCellIndicator_eq_one_iff, certCellSet_def, Set.mem_iUnion] at hcert
  rcases hcert with ⟨⟨π, hlt⟩, hX⟩
  have hind : cellIndices hd r Q X = Finset.univ.image π := by
    ext i; simp only [mem_cellIndices_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hi => by_contra fun hnot =>
        hX.2.2.2.2.2.2 i (fun ⟨k, hk⟩ => hnot ⟨k, hk⟩) hi,
      fun ⟨k, hk⟩ => hk ▸ mem_cellSet_of_mem_certCellEvent hX k⟩
  have hocc : cellOccupancy hd r Q X = q + 2 := by
    rw [cellOccupancy_def, hind, Finset.card_image_of_injective _ π.injective, Finset.card_fin]
  have hmem : ∀ k : Fin (q + 2), π k ∈ cellIndices hd r Q X := fun k => by
    rw [hind]; exact Finset.mem_image_of_mem π (Finset.mem_univ k)
  let iso := (cellOrderIso hd r Q X).symm
  let S : Fin q → Fin (cellOccupancy hd r Q X) := fun j => iso ⟨π (j.castAdd 2), hmem _⟩
  let r₀ : Fin (cellOccupancy hd r Q X) := iso ⟨π ⟨q, by omega⟩, hmem _⟩
  let s₀ : Fin (cellOccupancy hd r Q X) := iso ⟨π ⟨q + 1, by omega⟩, hmem _⟩
  have heq_val : ∀ k : Fin (q + 2), (cellOrderIso hd r Q X (iso ⟨π k, hmem k⟩)).1 = π k :=
    fun k => congrArg Subtype.val ((cellOrderIso hd r Q X).apply_symm_apply _)
  refine certified_cell_isGoodWitnessCell hd ψ Q X hocc S
    (fun j => by rw [cellNormCoords_apply, heq_val (j.castAdd 2)]; exact (hX.1 j).2)
    (iso.strictMono (Subtype.mk_lt_mk.mpr hlt))
    (by rw [cellNormCoords_apply, heq_val ⟨q, by omega⟩]; exact hX.2.2.1)
    (by rw [cellNormCoords_apply, heq_val ⟨q + 1, by omega⟩]; exact hX.2.2.2.2.1)
    hh_pos hh_le ?_
  rw [cellNormCoords_apply, cellNormCoords_apply, heq_val ⟨q, by omega⟩,
    heq_val ⟨q + 1, by omega⟩]
  exact hX.2.2.2.2.2.1

/-- Pointwise dominance `S_n(h) ≤ |𝒞_n(h)|` (`m.tex:1480`). -/
theorem sum_certCellIndicator_le_card_goodWitnessCells {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ certH0 hd ψ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ Q : CellIndex d r, certCellIndicator hd r ψ Q h X ≤
      ((goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0).card : ℝ) := by
  classical
  have hsum : ∑ Q : CellIndex d r, certCellIndicator hd r ψ Q h X ≤
      ∑ _Q ∈ goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0, (1 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_le_sum fun Q _ => ?_
      rcases certCellIndicator_eq_zero_or_one hd r ψ Q h X with h0 | h1 <;> simp [*]
    · intro Q _ hnot
      rcases certCellIndicator_eq_zero_or_one hd r ψ Q h X with h0 | h1
      · exact h0
      · exact absurd ((mem_goodWitnessCells_iff hd r ψ X (certKappa hd ψ) h certV0 Q).mpr
          (certCellIndicator_le_goodWitnessCell hd r ψ Q hh_pos hh_le h1)) hnot
  simpa using hsum

/-! ### 3. Product-measure splitting and exact first and cross moments -/

private lemma measure_pi_sum_equiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι ι' γ : Type*} [Fintype ι] [Fintype ι'] [Fintype γ]
    (e : ι ⊕ ι' ≃ γ) (E₁ : Set (ι → α)) (E₂ : Set (ι' → α)) :
    Measure.pi (fun _ : γ => μ)
        {X | (fun j => X (e (Sum.inl j))) ∈ E₁ ∧ (fun j => X (e (Sum.inr j))) ∈ E₂} =
      Measure.pi (fun _ : ι => μ) E₁ * Measure.pi (fun _ : ι' => μ) E₂ := by
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : γ => α) e).symm
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι' => α)
  have hmp₁ := (measurePreserving_piCongrLeft (fun _ : γ => μ) e).symm
  have hmp₂ := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' => μ)
  have hpre : {X : γ → α | (fun j => X (e (Sum.inl j))) ∈ E₁ ∧
      (fun j => X (e (Sum.inr j))) ∈ E₂} = (e₁.trans e₂) ⁻¹' (E₁ ×ˢ E₂) := by
    ext X
    change _ ↔ (fun j => X (e (Sum.inl j))) ∈ E₁ ∧ (fun j => X (e (Sum.inr j))) ∈ E₂
    rfl
  rw [hpre, (hmp₂.comp hmp₁).measure_preimage_equiv, Measure.prod_prod]

private lemma measure_pi_embedding_split {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n k : ℕ} (π : Fin k ↪ Fin n)
    (E : Set (Fin k → α)) (B : Set α) :
    Measure.pi (fun _ : Fin n => μ)
        {X : Fin n → α | (fun j : Fin k => X (π j)) ∈ E ∧ ∀ i : Fin n, i ∉ Set.range π → X i ∈ B} =
      Measure.pi (fun _ : Fin k => μ) E * (μ B) ^ (n - k) := by
  classical
  have hcard : Fintype.card {i : Fin n // i ∉ Set.range π} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hsr : Finset.univ.filter (fun i : Fin n => i ∈ Set.range π) = Finset.univ.image π := by
      ext i; simp [Set.mem_range]
    rw [Fintype.card_subtype, hsr, Finset.card_image_of_injective _ π.injective, Finset.card_fin]
  let eC : Fin (n - k) ≃ {i : Fin n // i ∉ Set.range π} := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := Equiv.ofBijective (Sum.elim π (fun j => (eC j).1))
    ⟨by rintro (a | a) (b | b) hab
        · exact congrArg Sum.inl (π.injective hab)
        · exact absurd ⟨a, hab⟩ (eC b).2
        · exact absurd ⟨b, hab.symm⟩ (eC a).2
        · exact congrArg Sum.inr (eC.injective (Subtype.ext hab)),
     fun i => by by_cases hi : i ∈ Set.range π
                 · rcases hi with ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩
                 · exact ⟨Sum.inr (eC.symm ⟨i, hi⟩), congrArg Subtype.val (eC.apply_symm_apply _)⟩⟩
  have hset : {X : Fin n → α | (fun j => X (π j)) ∈ E ∧
      ∀ i : Fin n, i ∉ Set.range π → X i ∈ B} =
      {X | (fun j => X (e (Sum.inl j))) ∈ E ∧
        (fun j => X (e (Sum.inr j))) ∈ Set.univ.pi (fun _ => B)} := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine and_congr_right fun _ => ⟨fun h j => h (e (Sum.inr j)) (eC j).2, fun h i hi => ?_⟩
    have he_r : e (Sum.inr (eC.symm ⟨i, hi⟩)) = i :=
      congrArg Subtype.val (eC.apply_symm_apply ⟨i, hi⟩)
    simpa [he_r] using h (eC.symm ⟨i, hi⟩)
  rw [hset, measure_pi_sum_equiv μ e, Measure.pi_pi, Finset.prod_const, Finset.card_fin]

private lemma measure_pi_certCellNormSubSet {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r) (h : ℝ) :
    (Measure.pi fun _ : Fin (q + 2) => designMeasure θ.p).real
        (certCellNormSubSet hd r ψ Q h) =
      2 * certWeight hd r ψ Q θ.p h := by
  let μ := designMeasure θ.p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_designMeasure_of_inTheta hθ
  let e_pair := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => EuclideanSpace ℝ (Fin c.d))
  have hmp_pair := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  let boxSets : Fin q → Set (EuclideanSpace ℝ (Fin c.d)) := fun j =>
    {x | x ∈ cellSet hd r Q ∧ normCoord Q x ∈ certBox hd ψ j}
  let pairSet : Set (EuclideanSpace ℝ (Fin c.d) × EuclideanSpace ℝ (Fin c.d)) :=
    {uv | uv.1 ∈ cellSet hd r Q ∧ normCoord Q uv.1 ∈ certBox0 hd ψ ∧
      uv.2 ∈ cellSet hd r Q ∧ normCoord Q uv.2 ∈ certBox0 hd ψ ∧
      linfNorm (normCoord Q uv.1 - normCoord Q uv.2) ≤ h / 2}
  have hpre : certCellNormSubSet hd r ψ Q h =
      {U | (fun j : Fin q => U (finSumFinEquiv (Sum.inl j))) ∈ Set.univ.pi boxSets ∧
        (fun a : Fin 2 => U (finSumFinEquiv (Sum.inr a))) ∈ (e_pair ⁻¹' pairSet)} := by
    ext U
    simp only [certCellNormSubSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_preimage, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, boxSets, pairSet]
    exact Iff.rfl
  have hmeas_2 : (μ.prod μ) pairSet = ∫⁻ uv in certBox0 hd ψ ×ˢ certBox0 hd ψ,
      (if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0)
        ∂((certNormMeasure hd r Q θ.p).prod (certNormMeasure hd r Q θ.p)) := by
    let C := cellSet hd r Q; let B₀ := certBox0 hd ψ
    let P : Set (EuclideanSpace ℝ (Fin c.d) × EuclideanSpace ℝ (Fin c.d)) :=
      {uv | linfNorm (uv.1 - uv.2) ≤ h / 2}
    have hC := measurableSet_cellSet hd r Q; have hB₀ := measurableSet_certBox0 hd ψ
    have hP := measurableSet_closePairSet c.d (h / 2)
    have hpair_eq : pairSet =
        (Prod.map (normCoord Q) (normCoord Q) ⁻¹' (B₀ ×ˢ B₀ ∩ P)) ∩ (C ×ˢ C) := by
      ext ⟨u, v⟩; simp only [pairSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_preimage, Prod.map_apply, C, B₀, P]
      exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h2, h4⟩, h5⟩, ⟨h1, h3⟩⟩,
        fun ⟨⟨⟨h2, h4⟩, h5⟩, ⟨h1, h3⟩⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
    rw [hpair_eq, ← Measure.restrict_apply' (hC.prod hC), ← Measure.prod_restrict,
      ← Measure.map_apply ((measurable_normCoord Q).prodMap (measurable_normCoord Q))
        ((hB₀.prod hB₀).inter hP),
      ← Measure.map_prod_map (μ.restrict C) (μ.restrict C) (measurable_normCoord Q)
        (measurable_normCoord Q)]
    have hind_eq : (fun uv : EuclideanSpace ℝ (Fin c.d) × EuclideanSpace ℝ (Fin c.d) =>
        if linfNorm (uv.1 - uv.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) = P.indicator 1 := by
      ext uv; rw [Set.indicator_apply]; simp [P]
    rw [hind_eq, lintegral_indicator_one hP, Measure.restrict_apply hP, Set.inter_comm]
    rfl
  have hbox_prod : ∏ j : Fin q, μ (boxSets j) =
      ∏ j : Fin q, certNormMeasure hd r Q θ.p (certBox hd ψ j) :=
    Finset.prod_congr rfl fun j _ =>
      (certNormMeasure_apply hd r Q θ.p (measurableSet_certBox hd ψ j)).symm
  rw [measureReal_def, hpre, measure_pi_sum_equiv μ finSumFinEquiv, Measure.pi_pi, hbox_prod,
    hmp_pair.measure_preimage_equiv, hmeas_2, ENNReal.toReal_mul, ENNReal.toReal_prod,
    certWeight_def]
  simp only [measureReal_def]
  ring

private lemma measure_pi_certCellEvent {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r) (n : ℕ)
    (h : ℝ) (π : Fin (q + 2) ↪ Fin n) :
    (designPiMeasure θ.p n).real (certCellEvent hd r ψ Q n h π) =
      2 * certWeight hd r ψ Q θ.p h *
        (1 - (designMeasure θ.p).real (cellSet hd r Q)) ^ (n - (q + 2)) := by
  let μ := designMeasure θ.p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_designMeasure_of_inTheta hθ
  have hev : certCellEvent hd r ψ Q n h π =
      {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
        (fun j => X (π j)) ∈ certCellNormSubSet hd r ψ Q h ∧
        ∀ i : Fin n, i ∉ Set.range π → X i ∈ (cellSet hd r Q)ᶜ} :=
    Set.ext fun _ => mem_certCellEvent_iff
  rw [measureReal_def, designPiMeasure_def, hev,
    measure_pi_embedding_split μ π (certCellNormSubSet hd r ψ Q h) (cellSet hd r Q)ᶜ,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def,
    measure_pi_certCellNormSubSet hθ hd r ψ Q h,
    probReal_compl_eq_one_sub (measurableSet_cellSet hd r Q)]

private lemma card_swap_half {α : Type*} [Fintype α] (σ : Equiv.Perm α) (hσ : σ.symm = σ)
    (P : α → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ ¬ P (σ x)) :
    2 * Fintype.card {x // P x} = Fintype.card α := by
  let f : {x // P x} ⊕ {x // P x} → α := Sum.elim Subtype.val (fun x => σ x.1)
  have hσ2 : ∀ x, σ (σ x) = x := fun x => by calc σ (σ x) = σ (σ.symm x) := by rw [hσ]
    _ = x := σ.apply_symm_apply x
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun x => ?_⟩
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (Subtype.ext hab)
      · dsimp [f] at hab; exact absurd a.2 (by rw [hab]; exact (hP b.1).mp b.2)
      · dsimp [f] at hab; exact absurd b.2 (by rw [← hab]; exact (hP a.1).mp a.2)
      · exact congrArg Sum.inr (Subtype.ext (σ.injective hab))
    · by_cases hx : P x
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · refine ⟨Sum.inr ⟨σ x, (hP (σ x)).mpr (by rwa [hσ2])⟩, hσ2 x⟩
  have hc := Fintype.card_of_bijective hbij; rwa [Fintype.card_sum, ← two_mul] at hc

private def swapEmbedPerm (q n : ℕ) : Equiv.Perm (Fin (q + 2) ↪ Fin n) :=
  let σ : Fin (q + 2) ≃ Fin (q + 2) := Equiv.swap ⟨q, by omega⟩ ⟨q + 1, by omega⟩
  { toFun := fun π => σ.toEmbedding.trans π
    invFun := fun π => σ.toEmbedding.trans π
    left_inv := fun π => by ext i; simp [σ]
    right_inv := fun π => by ext i; simp [σ] }

private lemma card_certEmbed (q n : ℕ) :
    2 * Fintype.card {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} =
      n.descFactorial (q + 2) := by
  classical
  let τ := swapEmbedPerm q n
  have hne : (⟨q, by omega⟩ : Fin (q + 2)) ≠ ⟨q + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hP : ∀ π : Fin (q + 2) ↪ Fin n, (π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩) ↔
      ¬ ((τ π) ⟨q, by omega⟩ < (τ π) ⟨q + 1, by omega⟩) := fun π => by
    have h1 : (τ π) ⟨q, by omega⟩ = π ⟨q + 1, by omega⟩ := by simp [τ, swapEmbedPerm]
    have h2 : (τ π) ⟨q + 1, by omega⟩ = π ⟨q, by omega⟩ := by simp [τ, swapEmbedPerm]
    simp only [h1, h2, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (fun heq => hne (π.injective heq))⟩
  have hc := card_swap_half τ rfl (fun π => π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩) hP
  rwa [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at hc

private def twoMulEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

private noncomputable def concatDisjointEmbed {k n : ℕ} (π₁ π₂ : Fin k ↪ Fin n)
    (hdisj : Disjoint (Set.range π₁) (Set.range π₂)) : Fin (2 * k) ↪ Fin n :=
  ⟨Sum.elim π₁ π₂ ∘ (twoMulEquiv k).symm,
    Function.Injective.comp (by
      rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (π₁.injective hab)
      · exact absurd ⟨a, rfl⟩ (Set.disjoint_right.mp hdisj ⟨b, hab.symm⟩)
      · exact absurd ⟨b, rfl⟩ (Set.disjoint_right.mp hdisj ⟨a, hab⟩)
      · exact congrArg Sum.inr (π₂.injective hab)) (twoMulEquiv k).symm.injective⟩

private lemma card_certEmbed_disjoint (q n : ℕ)
    [DecidablePred fun p :
        {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} ×
        {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} =>
        Disjoint (Set.range p.1.1) (Set.range p.2.1)] :
    4 * Fintype.card {p :
        {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} ×
        {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} //
        Disjoint (Set.range p.1.1) (Set.range p.2.1)} =
      n.descFactorial (2 * (q + 2)) := by
  classical
  let k := q + 2
  let D := {p : (Fin k ↪ Fin n) × (Fin k ↪ Fin n) // Disjoint (Set.range p.1) (Set.range p.2)}
  let D₁ := {p : D // p.1.1 ⟨q, by omega⟩ < p.1.1 ⟨q + 1, by omega⟩}
  let D₂ := {p : D₁ // p.1.1.2 ⟨q, by omega⟩ < p.1.1.2 ⟨q + 1, by omega⟩}
  let τ := swapEmbedPerm q n
  have hrange : ∀ π : Fin k ↪ Fin n, Set.range (τ π) = Set.range π := fun π => by
    ext i; simp only [Set.mem_range, τ, swapEmbedPerm, Equiv.coe_fn_mk,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Equiv.swap ⟨q, by omega⟩ ⟨q + 1, by omega⟩ a,
      by simp [ha]⟩⟩
  let τ₁ : Equiv.Perm D :=
    { toFun := fun p => ⟨(τ p.1.1, p.1.2), by simpa [hrange] using p.2⟩
      invFun := fun p => ⟨(τ p.1.1, p.1.2), by simpa [hrange] using p.2⟩
      left_inv := fun p => by apply Subtype.ext; ext1 <;> [exact τ.left_inv _; rfl]
      right_inv := fun p => by apply Subtype.ext; ext1 <;> [exact τ.right_inv _; rfl] }
  let τ₂ : Equiv.Perm D₁ :=
    { toFun := fun p => ⟨⟨(p.1.1.1, τ p.1.1.2), by simpa [hrange] using p.1.2⟩, p.2⟩
      invFun := fun p => ⟨⟨(p.1.1.1, τ p.1.1.2), by simpa [hrange] using p.1.2⟩, p.2⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext; ext1 <;> [rfl; exact τ.left_inv _]
      right_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext; ext1 <;> [rfl; exact τ.right_inv _] }
  have hne : (⟨q, by omega⟩ : Fin k) ≠ ⟨q + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hswap : ∀ π : Fin k ↪ Fin n, (π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩) ↔
      ¬ ((τ π) ⟨q, by omega⟩ < (τ π) ⟨q + 1, by omega⟩) := fun π => by
    have h1 : (τ π) ⟨q, by omega⟩ = π ⟨q + 1, by omega⟩ := by simp [τ, swapEmbedPerm]
    have h2 : (τ π) ⟨q + 1, by omega⟩ = π ⟨q, by omega⟩ := by simp [τ, swapEmbedPerm]
    simp only [h1, h2, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (fun heq => hne (π.injective heq))⟩
  have hc₁ := card_swap_half τ₁ rfl (fun p : D => p.1.1 ⟨q, by omega⟩ < p.1.1 ⟨q + 1, by omega⟩)
    fun p => hswap p.1.1
  have hc₂ := card_swap_half τ₂ rfl
    (fun p : D₁ => p.1.1.2 ⟨q, by omega⟩ < p.1.1.2 ⟨q + 1, by omega⟩)
    fun p => hswap p.1.1.2
  have hD_bij : Function.Bijective (fun p : D => concatDisjointEmbed p.1.1 p.1.2 p.2) := by
    refine ⟨fun p₁ p₂ hp => Subtype.ext (Prod.ext ?_ ?_), fun π => ?_⟩
    · refine DFunLike.ext _ _ fun j => ?_; simpa [concatDisjointEmbed] using
        congrArg (fun f : Fin (2 * k) ↪ Fin n => f (twoMulEquiv k (Sum.inl j))) hp
    · refine DFunLike.ext _ _ fun j => ?_; simpa [concatDisjointEmbed] using
        congrArg (fun f : Fin (2 * k) ↪ Fin n => f (twoMulEquiv k (Sum.inr j))) hp
    · let π₁ : Fin k ↪ Fin n := ⟨fun j => π (twoMulEquiv k (Sum.inl j)),
        fun a b hab => by simpa using π.injective hab⟩
      let π₂ : Fin k ↪ Fin n := ⟨fun j => π (twoMulEquiv k (Sum.inr j)),
        fun a b hab => by simpa using π.injective hab⟩
      have hdisj : Disjoint (Set.range π₁) (Set.range π₂) := by
        rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
        have h := congrArg (twoMulEquiv k).symm (π.injective hb.symm)
        simp at h
      refine ⟨⟨(π₁, π₂), hdisj⟩, ?_⟩
      refine DFunLike.ext _ _ fun i => ?_; obtain ⟨s, rfl⟩ := (twoMulEquiv k).surjective i
      dsimp only [concatDisjointEmbed, π₁, π₂]
      rcases s with j | j <;> (simp; rfl)
  have hord : Fintype.card {p :
      {π : Fin k ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} ×
      {π : Fin k ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} //
      Disjoint (Set.range p.1.1) (Set.range p.2.1)} = Fintype.card D₂ :=
    Fintype.card_of_bijective (f := fun p => ⟨⟨⟨(p.1.1.1, p.1.2.1), p.2⟩, p.1.1.2⟩, p.1.2.2⟩)
      ⟨fun a b hab => Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x : D₂ => x.1.1.1.1) hab))
          (Subtype.ext (congrArg (fun x : D₂ => x.1.1.1.2) hab))),
       fun p => ⟨⟨(⟨p.1.1.1.1, p.1.2⟩, ⟨p.1.1.1.2, p.2⟩), p.1.1.2⟩, rfl⟩⟩
  have hD_card := Fintype.card_of_bijective hD_bij
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at hD_card
  change 2 * Fintype.card D₂ = Fintype.card D₁ at hc₂
  change 2 * Fintype.card D₁ = Fintype.card D at hc₁
  calc 4 * Fintype.card {p :
          {π : Fin k ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} ×
          {π : Fin k ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} //
          Disjoint (Set.range p.1.1) (Set.range p.2.1)}
      = 4 * Fintype.card D₂ := by rw [hord]
    _ = 2 * (2 * Fintype.card D₂) := by ring
    _ = 2 * Fintype.card D₁ := by rw [hc₂]
    _ = Fintype.card D := hc₁
    _ = n.descFactorial (2 * (q + 2)) := hD_card

/-- Exact first moment of `certCellIndicator` (`eq:fixed-certificate-probability`,
`m.tex:1401--1408`). -/
theorem integral_certCellIndicator_eq {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r)
    (n : ℕ) (h : ℝ) :
    ∫ X, certCellIndicator hd r ψ Q h X ∂(designPiMeasure θ.p n) =
      (n.descFactorial (q + 2) : ℝ) * certWeight hd r ψ Q θ.p h *
        (1 - (designMeasure θ.p).real (cellSet hd r Q)) ^ (n - (q + 2)) := by
  classical
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := isProbabilityMeasure_designPiMeasure hθ n
  rw [show (fun X => certCellIndicator hd r ψ Q h X) = (certCellSet hd r ψ Q n h).indicator 1 from
      rfl, integral_indicator_one (measurableSet_certCellSet hd r ψ Q n h), certCellSet_def,
    measureReal_iUnion_fintype (fun a b hab =>
      pairwise_disjoint_certCellEvent hd r ψ Q n h (Set.mem_univ a) (Set.mem_univ b) hab)
      (fun π => measurableSet_certCellEvent hd r ψ Q n h π.1)]
  simp_rw [measure_pi_certCellEvent hθ hd r ψ Q n h _]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card {π : Fin (q + 2) ↪ Fin n //
      π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} : ℝ) = (n.descFactorial (q + 2) : ℝ) / 2 := by
    have hc : ((2 * Fintype.card {π : Fin (q + 2) ↪ Fin n //
        π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩} : ℕ) : ℝ) = (n.descFactorial (q + 2) : ℝ) := by
      exact_mod_cast card_certEmbed q n
    push_cast at hc; linarith
  rw [hcard]; ring

/-- Exact cross moment of `certCellIndicator` for distinct cells `Q₁ ≠ Q₂` (`m.tex:1417--1423`). -/
theorem integral_certCellIndicator_mul_eq {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) {Q₁ Q₂ : CellIndex c.d r}
    (hQ : Q₁ ≠ Q₂) (n : ℕ) (h : ℝ) :
    ∫ X, certCellIndicator hd r ψ Q₁ h X * certCellIndicator hd r ψ Q₂ h X
        ∂(designPiMeasure θ.p n) =
      (n.descFactorial (2 * (q + 2)) : ℝ) * certWeight hd r ψ Q₁ θ.p h *
        certWeight hd r ψ Q₂ θ.p h *
        (1 - (designMeasure θ.p).real (cellSet hd r Q₁) -
          (designMeasure θ.p).real (cellSet hd r Q₂)) ^ (n - 2 * (q + 2)) := by
  classical
  let μ := designMeasure θ.p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := isProbabilityMeasure_designPiMeasure hθ n
  let E := {π : Fin (q + 2) ↪ Fin n // π ⟨q, by omega⟩ < π ⟨q + 1, by omega⟩}
  let D_ord := {p : E × E // Disjoint (Set.range p.1.1) (Set.range p.2.1)}
  have hprod_ind : (fun X => certCellIndicator hd r ψ Q₁ h X * certCellIndicator hd r ψ Q₂ h X) =
      (certCellSet hd r ψ Q₁ n h ∩ certCellSet hd r ψ Q₂ n h).indicator 1 := by
    ext X; simp only [certCellIndicator_def, Set.indicator_apply, Set.mem_inter_iff, Pi.one_apply]
    by_cases h1 : X ∈ certCellSet hd r ψ Q₁ n h <;>
      by_cases h2 : X ∈ certCellSet hd r ψ Q₂ n h <;> simp [h1, h2]
  have hdisj_cells : Disjoint (cellSet hd r Q₁) (cellSet hd r Q₂) :=
    pairwise_disjoint_cellSet hd r (Set.mem_univ Q₁) (Set.mem_univ Q₂) hQ
  have hinter_eq : certCellSet hd r ψ Q₁ n h ∩ certCellSet hd r ψ Q₂ n h =
      ⋃ p : D_ord, certCellEvent hd r ψ Q₁ n h p.1.1.1 ∩ certCellEvent hd r ψ Q₂ n h p.1.2.1 := by
    ext X; simp only [certCellSet_def, Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun ⟨⟨π₁, h₁⟩, ⟨π₂, h₂⟩⟩ => ⟨⟨(π₁, π₂), ?_⟩, h₁, h₂⟩,
      fun ⟨⟨⟨π₁, π₂⟩, _⟩, h₁, h₂⟩ => ⟨⟨π₁, h₁⟩, ⟨π₂, h₂⟩⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
    have hx2 := mem_cellSet_of_mem_certCellEvent h₂ k₂
    rw [hk₂] at hx2
    exact Set.disjoint_left.mp hdisj_cells (mem_cellSet_of_mem_certCellEvent h₁ k₁) hx2
  have hpair_disj : Pairwise (Function.onFun Disjoint fun p : D_ord =>
      certCellEvent hd r ψ Q₁ n h p.1.1.1 ∩ certCellEvent hd r ψ Q₂ n h p.1.2.1) := by
    intro p₁ p₂ hne; rw [Function.onFun, Set.disjoint_left]; intro X hX₁ hX₂; apply hne
    apply Subtype.ext; ext1
    · exact by_contra fun hne1 => Set.disjoint_left.mp
        (pairwise_disjoint_certCellEvent hd r ψ Q₁ n h (Set.mem_univ _) (Set.mem_univ _) hne1)
        hX₁.1 hX₂.1
    · exact by_contra fun hne2 => Set.disjoint_left.mp
        (pairwise_disjoint_certCellEvent hd r ψ Q₂ n h (Set.mem_univ _) (Set.mem_univ _) hne2)
        hX₁.2 hX₂.2
  have hterm : ∀ p : D_ord,
      (designPiMeasure θ.p n).real
          (certCellEvent hd r ψ Q₁ n h p.1.1.1 ∩ certCellEvent hd r ψ Q₂ n h p.1.2.1) =
        4 * certWeight hd r ψ Q₁ θ.p h * certWeight hd r ψ Q₂ θ.p h *
          (1 - μ.real (cellSet hd r Q₁) - μ.real (cellSet hd r Q₂)) ^ (n - 2 * (q + 2)) := by
    intro ⟨⟨π₁, π₂⟩, hdisj_rng⟩
    let k := q + 2
    let π := concatDisjointEmbed π₁.1 π₂.1 hdisj_rng
    let E_comb : Set (Fin (2 * k) → EuclideanSpace ℝ (Fin c.d)) :=
      {W | (fun j : Fin k => W (twoMulEquiv k (Sum.inl j))) ∈ certCellNormSubSet hd r ψ Q₁ h ∧
           (fun j : Fin k => W (twoMulEquiv k (Sum.inr j))) ∈ certCellNormSubSet hd r ψ Q₂ h}
    have hπ_l : ∀ j : Fin k, π (twoMulEquiv k (Sum.inl j)) = π₁.1 j := fun j => by
      simp [π, concatDisjointEmbed, k]
    have hπ_r : ∀ j : Fin k, π (twoMulEquiv k (Sum.inr j)) = π₂.1 j := fun j => by
      simp [π, concatDisjointEmbed, k]
    have hrng_eq : Set.range π = Set.range π₁.1 ∪ Set.range π₂.1 := by
      ext i; simp only [Set.mem_range, Set.mem_union]
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨s, rfl⟩ := (twoMulEquiv k).surjective a
        rcases s with j | j
        · exact Or.inl ⟨j, (hπ_l j).symm⟩
        · exact Or.inr ⟨j, (hπ_r j).symm⟩
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨twoMulEquiv k (Sum.inl j), hπ_l j⟩
        · exact ⟨twoMulEquiv k (Sum.inr j), hπ_r j⟩
    have hmem_comb : ∀ X : Fin n → EuclideanSpace ℝ (Fin c.d),
        (fun j => X (π j)) ∈ E_comb ↔
          (fun j => X (π₁.1 j)) ∈ certCellNormSubSet hd r ψ Q₁ h ∧
          (fun j => X (π₂.1 j)) ∈ certCellNormSubSet hd r ψ Q₂ h := fun X => by
      have h1 : (fun j : Fin k => X (π (twoMulEquiv k (Sum.inl j)))) = fun j => X (π₁.1 j) :=
        funext fun j => congrArg X (hπ_l j)
      have h2 : (fun j : Fin k => X (π (twoMulEquiv k (Sum.inr j)))) = fun j => X (π₂.1 j) :=
        funext fun j => congrArg X (hπ_r j)
      change ((fun j : Fin k => X (π (twoMulEquiv k (Sum.inl j)))) ∈
            certCellNormSubSet hd r ψ Q₁ h ∧
          (fun j : Fin k => X (π (twoMulEquiv k (Sum.inr j)))) ∈
            certCellNormSubSet hd r ψ Q₂ h) ↔ _
      rw [h1, h2]
    have hset_eq : certCellEvent hd r ψ Q₁ n h π₁.1 ∩ certCellEvent hd r ψ Q₂ n h π₂.1 =
        {X : Fin n → EuclideanSpace ℝ (Fin c.d) | (fun j => X (π j)) ∈ E_comb ∧
          ∀ i : Fin n, i ∉ Set.range π → X i ∈ (cellSet hd r Q₁ ∪ cellSet hd r Q₂)ᶜ} := by
      ext X
      simp only [Set.mem_inter_iff, mem_certCellEvent_iff, Set.mem_ofPred_eq,
        Set.mem_compl_iff, Set.mem_union, hmem_comb, hrng_eq]
      constructor
      · rintro ⟨⟨hE₁, hout₁⟩, ⟨hE₂, hout₂⟩⟩
        refine ⟨⟨hE₁, hE₂⟩, fun i hi => ?_⟩
        push Not at hi
        exact fun hmem => hmem.elim (hout₁ i hi.1) (hout₂ i hi.2)
      · rintro ⟨⟨hE₁, hE₂⟩, hout⟩
        have hin₁ : ∀ j : Fin k, X (π₁.1 j) ∈ cellSet hd r Q₁ := fun j =>
          mem_cellSet_of_mem_certCellNormSubSet hE₁ j
        have hin₂ : ∀ j : Fin k, X (π₂.1 j) ∈ cellSet hd r Q₂ := fun j =>
          mem_cellSet_of_mem_certCellNormSubSet hE₂ j
        refine ⟨⟨hE₁, fun i hi => ?_⟩, ⟨hE₂, fun i hi => ?_⟩⟩
        · rcases em (i ∈ Set.range π₂.1) with ⟨j, rfl⟩ | hi₂
          · exact Set.disjoint_right.mp hdisj_cells (hin₂ j)
          · exact fun hmem => hout i (fun hu => hu.elim hi hi₂) (Or.inl hmem)
        · rcases em (i ∈ Set.range π₁.1) with ⟨j, rfl⟩ | hi₁
          · exact Set.disjoint_left.mp hdisj_cells (hin₁ j)
          · exact fun hmem => hout i (fun hu => hu.elim hi₁ hi) (Or.inr hmem)
    have hE_comb_real : (Measure.pi fun _ : Fin (2 * k) => μ).real E_comb =
        (2 * certWeight hd r ψ Q₁ θ.p h) * (2 * certWeight hd r ψ Q₂ θ.p h) := by
      rw [measureReal_def, measure_pi_sum_equiv μ (twoMulEquiv k), ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def,
        measure_pi_certCellNormSubSet hθ hd r ψ Q₁ h,
        measure_pi_certCellNormSubSet hθ hd r ψ Q₂ h]
    have hB_real : μ.real (cellSet hd r Q₁ ∪ cellSet hd r Q₂)ᶜ =
        1 - μ.real (cellSet hd r Q₁) - μ.real (cellSet hd r Q₂) := by
      rw [probReal_compl_eq_one_sub ((measurableSet_cellSet hd r Q₁).union
          (measurableSet_cellSet hd r Q₂)),
        measureReal_union hdisj_cells (measurableSet_cellSet hd r Q₂)]
      ring
    rw [measureReal_def, designPiMeasure_def, hset_eq,
      measure_pi_embedding_split μ π E_comb (cellSet hd r Q₁ ∪ cellSet hd r Q₂)ᶜ,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def,
      hE_comb_real, hB_real]
    ring
  rw [hprod_ind, integral_indicator_one
      ((measurableSet_certCellSet hd r ψ Q₁ n h).inter (measurableSet_certCellSet hd r ψ Q₂ n h)),
    hinter_eq, measureReal_iUnion_fintype hpair_disj fun p =>
      (measurableSet_certCellEvent hd r ψ Q₁ n h p.1.1.1).inter
        (measurableSet_certCellEvent hd r ψ Q₂ n h p.1.2.1)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card D_ord : ℝ) = (n.descFactorial (2 * (q + 2)) : ℝ) / 4 := by
    have hc : ((4 * Fintype.card D_ord : ℕ) : ℝ) = (n.descFactorial (2 * (q + 2)) : ℝ) := by
      exact_mod_cast card_certEmbed_disjoint q n
    push_cast at hc; linarith
  rw [hcard]; ring

/-! ### 4. Uniform expectation and covariance bounds -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hadd := Real.add_one_le_exp (x / (1 - x))
  have hinv : x / (1 - x) + 1 = (1 - x)⁻¹ := by field_simp [h1x.ne']; ring
  rw [hinv] at hadd
  have hrec : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg]; simpa using inv_anti₀ (inv_pos.mpr h1x) hadd
  have hmono : -2 * x ≤ -(x / (1 - x)) := by
    have h2 : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1x]; nlinarith
    linarith
  exact (Real.exp_le_exp.mpr hmono).trans hrec

private lemma descFactorial_bounds {n k : ℕ} (hnk : 2 * k ≤ n) :
    ((n : ℝ) / 2) ^ k ≤ (n.descFactorial k : ℝ) ∧ (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
  have hprod : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi =>
      Nat.cast_sub (by rw [Finset.mem_range] at hi; omega)
  rw [hprod]
  constructor
  · calc ((n : ℝ) / 2) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) / 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, ((n : ℝ) - i) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => by
            rw [Finset.mem_range] at hi
            have : (i : ℝ) ≤ k := by exact_mod_cast hi.le
            have : (2 * k : ℝ) ≤ n := by exact_mod_cast hnk
            linarith
  · calc ∏ i ∈ Finset.range k, ((n : ℝ) - i)
        ≤ ∏ _i ∈ Finset.range k, (n : ℝ) :=
          Finset.prod_le_prod₀
            (fun i hi => by
              rw [Finset.mem_range] at hi
              have : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
              linarith)
            fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = (n : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]

private lemma cellProb_le_div {c : ModelConstants} {θ : RegressionParam c.d} (hθ : InTheta c θ)
    (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0) {n : ℕ} (hlam_n : lam0 ≤ (n : ℝ))
    (Q : CellIndex c.d (dyadicScaleExp lam0 n)) :
    (designMeasure θ.p).real (cellSet hd (dyadicScaleExp lam0 n) Q) ≤ 2 * lam0 * c.pMax / n := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hlam hlam_n
  have hJ_low : (n : ℝ) / (2 * lam0) ≤ (2 ^ dyadicScaleExp lam0 n : ℝ) := by
    simpa [cellCount_def] using (cellCount_asymp hlam hlam_n).1
  calc (designMeasure θ.p).real (cellSet hd (dyadicScaleExp lam0 n) Q)
      ≤ c.pMax / (2 ^ dyadicScaleExp lam0 n : ℝ) :=
        (designMeasure_real_cellSet_bounds hθ hd _ Q).2
    _ ≤ c.pMax / ((n : ℝ) / (2 * lam0)) :=
        div_le_div_of_nonneg_left (lt_trans c.zero_lt_pMin c.pMin_lt_pMax).le (by positivity) hJ_low
    _ = 2 * lam0 * c.pMax / n := by field_simp [hn_pos.ne', hlam.ne']

/-- Uniform certificate expectation bounds `c_α h^d ≤ E[ξ_Q(h)] ≤ C_α h^d`
(`eq:fixed-certificate-probability-bounds`, `m.tex:1410--1415`). -/
theorem certCellExpectation_bounds {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) :
    ∃ c_α > 0, ∃ C_α ≥ c_α, ∃ N₁ : ℕ,
      ∀ n ≥ N₁, ∀ (Q : CellIndex c.d (dyadicScaleExp lam0 n))
        (θ : RegressionParam c.d), InTheta c θ →
        ∀ h : ℝ, 0 < h → h ≤ certH0 hd ψ →
          c_α * h ^ c.d ≤
            ∫ X, certCellIndicator hd (dyadicScaleExp lam0 n) ψ Q h X
              ∂(designPiMeasure θ.p n) ∧
          ∫ X, certCellIndicator hd (dyadicScaleExp lam0 n) ψ Q h X
              ∂(designPiMeasure θ.p n) ≤
            C_α * h ^ c.d := by
  obtain ⟨c_w, hc_w, C_w, hc_w_le, hw_bds⟩ := certWeight_bounds hd ψ
  let k : ℕ := q + 2
  let M : ℝ := 2 * lam0 * c.pMax
  have hM_pos : 0 < M := mul_pos (mul_pos zero_lt_two hlam) (lt_trans c.zero_lt_pMin c.pMin_lt_pMax)
  let N₁ : ℕ := max (2 * k) (max (Nat.ceil lam0) (Nat.ceil (2 * M))) + 1
  let c_α : ℝ := (lam0 / 4) ^ k * c_w * Real.exp (-2 * M)
  let C_α : ℝ := (2 * lam0) ^ k * C_w
  have hc_α_le : c_α ≤ C_α := by
    have hpow : (lam0 / 4) ^ k ≤ (2 * lam0) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have hexp : Real.exp (-2 * M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hCw_nn : 0 ≤ C_w := (lt_of_lt_of_le hc_w hc_w_le).le
    calc c_α = (lam0 / 4) ^ k * c_w * Real.exp (-2 * M) := rfl
      _ ≤ (2 * lam0) ^ k * C_w * 1 :=
          mul_le_mul (mul_le_mul hpow hc_w_le hc_w.le (by positivity))
            hexp (Real.exp_pos _).le (mul_nonneg (by positivity) hCw_nn)
      _ = C_α := mul_one _
  have hc_α_pos : 0 < c_α := mul_pos (mul_pos (pow_pos (by positivity) _) hc_w) (Real.exp_pos _)
  refine ⟨c_α, hc_α_pos, C_α, hc_α_le, N₁, fun n hn Q θ hθ h hh_pos hh_le => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam_n : lam0 ≤ (n : ℝ) :=
    (Nat.le_ceil lam0).trans (by exact_mod_cast (by omega : Nat.ceil lam0 ≤ n))
  have hM_n : 2 * M ≤ (n : ℝ) :=
    (Nat.le_ceil (2 * M)).trans (by exact_mod_cast (by omega : Nat.ceil (2 * M) ≤ n))
  let r := dyadicScaleExp lam0 n
  have hJ_asymp := cellCount_asymp hlam hlam_n
  have hJ_low : (n : ℝ) / (2 * lam0) ≤ (2 ^ r : ℝ) := by simpa [r, cellCount_def] using hJ_asymp.1
  have hJ_upp : (2 ^ r : ℝ) ≤ 2 * (n : ℝ) / lam0 := by simpa [r, cellCount_def] using hJ_asymp.2
  obtain ⟨hdesc_low, hdesc_upp⟩ := descFactorial_bounds (n := n) (k := k) (by omega)
  have hzpow_low : (2 * (n : ℝ) / lam0)⁻¹ ^ k ≤ (2 ^ r : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hJ_upp) k
  have hzpow_upp : (2 ^ r : ℝ) ^ (-(k : ℤ)) ≤ ((n : ℝ) / (2 * lam0))⁻¹ ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hJ_low) k
  have hcomb_low : (lam0 / 4) ^ k ≤ (n.descFactorial k : ℝ) * (2 ^ r : ℝ) ^ (-(k : ℤ)) := by
    calc (lam0 / 4) ^ k = ((n : ℝ) / 2) ^ k * (2 * (n : ℝ) / lam0)⁻¹ ^ k := by
          rw [← mul_pow]; congr 1; field_simp [hn_pos.ne', hlam.ne']; ring
      _ ≤ (n.descFactorial k : ℝ) * (2 ^ r : ℝ) ^ (-(k : ℤ)) := by gcongr
  have hcomb_upp : (n.descFactorial k : ℝ) * (2 ^ r : ℝ) ^ (-(k : ℤ)) ≤ (2 * lam0) ^ k := by
    calc (n.descFactorial k : ℝ) * (2 ^ r : ℝ) ^ (-(k : ℤ))
        ≤ (n : ℝ) ^ k * ((n : ℝ) / (2 * lam0))⁻¹ ^ k := by gcongr
      _ = (2 * lam0) ^ k := by rw [← mul_pow]; congr 1; field_simp [hn_pos.ne', hlam.ne']
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  let πQ := (designMeasure θ.p).real (cellSet hd r Q)
  have hπ_nn : 0 ≤ πQ := measureReal_nonneg
  have hπ_le_Mn : πQ ≤ M / n := cellProb_le_div hθ hd hlam hlam_n Q
  have hπ_half : πQ ≤ 1 / 2 := hπ_le_Mn.trans ((div_le_iff₀ hn_pos).mpr (by linarith))
  have hpow_low : Real.exp (-2 * M) ≤ (1 - πQ) ^ (n - k) := by
    have hpow : (Real.exp (-2 * πQ)) ^ (n - k) ≤ (1 - πQ) ^ (n - k) :=
      pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hπ_nn hπ_half) (n - k)
    rw [← Real.exp_nat_mul] at hpow
    have hnk_le : ((n - k : ℕ) : ℝ) * πQ ≤ M := by
      have : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
      calc ((n - k : ℕ) : ℝ) * πQ ≤ (n : ℝ) * (M / n) := by gcongr
        _ = M := mul_div_cancel₀ M hn_pos.ne'
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hpow
  have hpow_upp : (1 - πQ) ^ (n - k) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨hw_low, hw_upp⟩ := hw_bds r Q θ hθ h hh_pos hh_le
  have hk_eq : -(k : ℤ) = -(q + 2 : ℤ) := rfl
  rw [← hk_eq] at hw_low hw_upp
  have hw_nn : 0 ≤ certWeight hd r ψ Q θ.p h := certWeight_nonneg hd r ψ Q θ.p h
  have h1π_pow_nn : 0 ≤ (1 - πQ) ^ (n - k) := pow_nonneg (by linarith) _
  have hCw_pos : 0 < C_w := lt_of_lt_of_le hc_w hc_w_le
  rw [integral_certCellIndicator_eq hθ hd r ψ Q n h]
  constructor
  · calc c_α * h ^ c.d = (lam0 / 4) ^ k * (c_w * h ^ c.d) * Real.exp (-2 * M) := by
          dsimp [c_α]; ring
      _ ≤ ((n.descFactorial k : ℝ) * (2 ^ r : ℝ) ^ (-(k : ℤ))) * (c_w * h ^ c.d) *
            (1 - πQ) ^ (n - k) := by gcongr
      _ = (n.descFactorial k : ℝ) * (c_w * (2 ^ r : ℝ) ^ (-(k : ℤ)) * h ^ c.d) *
            (1 - πQ) ^ (n - k) := by ring
      _ ≤ (n.descFactorial k : ℝ) * certWeight hd r ψ Q θ.p h * (1 - πQ) ^ (n - k) := by gcongr
  · calc (n.descFactorial k : ℝ) * certWeight hd r ψ Q θ.p h * (1 - πQ) ^ (n - k)
        ≤ (n.descFactorial k : ℝ) * (C_w * (2 ^ r : ℝ) ^ (-(k : ℤ)) * h ^ c.d) * 1 := by gcongr
      _ = ((n.descFactorial k : ℝ) * (2 ^ r : ℝ) ^ (-(k : ℤ))) * (C_w * h ^ c.d) := by ring
      _ ≤ (2 * lam0) ^ k * (C_w * h ^ c.d) := by gcongr
      _ = C_α * h ^ c.d := by dsimp [C_α]; ring

/-- Pairwise off-diagonal covariance bound `Cov(ξ_Q, ξ_R) ≤ (C_cov / n) α_Q α_R` for `Q ≠ R`
(`eq:fixed-certificate-covariance`, `m.tex:1425--1450`). -/
theorem certCellCov_le {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) :
    ∃ C_cov > 0, ∃ N₂ : ℕ,
      ∀ n ≥ N₂, ∀ {Q₁ Q₂ : CellIndex c.d (dyadicScaleExp lam0 n)}, Q₁ ≠ Q₂ →
        ∀ (θ : RegressionParam c.d), InTheta c θ → ∀ h : ℝ,
          cov[certCellIndicator hd (dyadicScaleExp lam0 n) ψ Q₁ h,
              certCellIndicator hd (dyadicScaleExp lam0 n) ψ Q₂ h;
              designPiMeasure θ.p n] ≤
            (C_cov / n) *
              (∫ X, certCellIndicator hd (dyadicScaleExp lam0 n) ψ Q₁ h X
                ∂(designPiMeasure θ.p n)) *
              (∫ X, certCellIndicator hd (dyadicScaleExp lam0 n) ψ Q₂ h X
                ∂(designPiMeasure θ.p n)) := by
  let k : ℕ := q + 2
  let M : ℝ := 2 * lam0 * c.pMax
  have hM_pos : 0 < M := mul_pos (mul_pos zero_lt_two hlam) (lt_trans c.zero_lt_pMin c.pMin_lt_pMax)
  let C_cov : ℝ := 4 * M * k * (2 : ℝ) ^ (2 * k)
  let N₂ : ℕ := max (2 * k) (max (Nat.ceil lam0) (Nat.ceil (4 * M))) + 1
  refine ⟨C_cov, by positivity, N₂, fun n hn Q₁ Q₂ hQ θ hθ h => ?_⟩
  let r := dyadicScaleExp lam0 n
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := isProbabilityMeasure_designPiMeasure hθ n
  rw [covariance_eq_sub (memLp_certCellIndicator hθ hd r ψ Q₁ n h)
    (memLp_certCellIndicator hθ hd r ψ Q₂ n h)]
  change ∫ X, certCellIndicator hd r ψ Q₁ h X * certCellIndicator hd r ψ Q₂ h X
      ∂(designPiMeasure θ.p n) -
    (∫ X, certCellIndicator hd r ψ Q₁ h X ∂(designPiMeasure θ.p n)) *
      (∫ X, certCellIndicator hd r ψ Q₂ h X ∂(designPiMeasure θ.p n)) ≤ _
  rw [integral_certCellIndicator_mul_eq hθ hd r ψ hQ n h,
    integral_certCellIndicator_eq hθ hd r ψ Q₁ n h,
    integral_certCellIndicator_eq hθ hd r ψ Q₂ n h]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam_n : lam0 ≤ (n : ℝ) :=
    (Nat.le_ceil lam0).trans (by exact_mod_cast (by omega : Nat.ceil lam0 ≤ n))
  have hM_n : 4 * M ≤ (n : ℝ) :=
    (Nat.le_ceil (4 * M)).trans (by exact_mod_cast (by omega : Nat.ceil (4 * M) ≤ n))
  let π₁ := (designMeasure θ.p).real (cellSet hd r Q₁)
  let π₂ := (designMeasure θ.p).real (cellSet hd r Q₂)
  have hπ₁_le : π₁ ≤ M / n := cellProb_le_div hθ hd hlam hlam_n Q₁
  have hπ₂_le : π₂ ≤ M / n := cellProb_le_div hθ hd hlam hlam_n Q₂
  have hMn_le : M / n ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have h1π₁₂_nn : 0 ≤ 1 - π₁ - π₂ := by linarith
  have hdesc_le : (n.descFactorial (2 * k) : ℝ) ≤ (n.descFactorial k : ℝ) ^ 2 := by
    have hmul : (n - k).descFactorial k * n.descFactorial k = n.descFactorial (2 * k) := by
      simpa [two_mul] using
        Nat.descFactorial_mul_descFactorial (n := n) (k := k) (m := 2 * k) (by omega)
    have hmul' : n.descFactorial (2 * k) ≤ n.descFactorial k * n.descFactorial k :=
      hmul ▸ Nat.mul_le_mul_right _ (Nat.descFactorial_le k (Nat.sub_le n k))
    have hreal : (n.descFactorial (2 * k) : ℝ) ≤
        (n.descFactorial k : ℝ) * (n.descFactorial k : ℝ) := by exact_mod_cast hmul'
    linarith [sq (n.descFactorial k : ℝ)]
  have hprod_le : 1 - π₁ - π₂ ≤ (1 - π₁) * (1 - π₂) := by
    nlinarith [measureReal_nonneg (μ := designMeasure θ.p) (s := cellSet hd r Q₁),
      measureReal_nonneg (μ := designMeasure θ.p) (s := cellSet hd r Q₂)]
  have hpow_le : (1 - π₁ - π₂) ^ (n - 2 * k) ≤
      (1 - π₁) ^ (n - 2 * k) * (1 - π₂) ^ (n - 2 * k) :=
    mul_pow (1 - π₁) (1 - π₂) (n - 2 * k) ▸ pow_le_pow_left₀ h1π₁₂_nn hprod_le (n - 2 * k)
  let w₁ := certWeight hd r ψ Q₁ θ.p h
  let w₂ := certWeight hd r ψ Q₂ θ.p h
  let α₁ := (n.descFactorial k : ℝ) * w₁ * (1 - π₁) ^ (n - k)
  let α₂ := (n.descFactorial k : ℝ) * w₂ * (1 - π₂) ^ (n - k)
  have hw₁_nn : 0 ≤ w₁ := certWeight_nonneg hd r ψ Q₁ θ.p h
  have hw₂_nn : 0 ≤ w₂ := certWeight_nonneg hd r ψ Q₂ θ.p h
  have hpow_split₁ : (1 - π₁) ^ (n - k) = (1 - π₁) ^ (n - 2 * k) * (1 - π₁) ^ k := by
    rw [← pow_add, show n - 2 * k + k = n - k by omega]
  have hpow_split₂ : (1 - π₂) ^ (n - k) = (1 - π₂) ^ (n - 2 * k) * (1 - π₂) ^ k := by
    rw [← pow_add, show n - 2 * k + k = n - k by omega]
  have h1π₁ : 0 < 1 - π₁ := by linarith
  have h1π₂ : 0 < 1 - π₂ := by linarith
  have hinv_k_pos : 0 < ((1 - π₁) * (1 - π₂)) ^ k := pow_pos (mul_pos h1π₁ h1π₂) k
  have hcross_le :
      (n.descFactorial (2 * k) : ℝ) * w₁ * w₂ * (1 - π₁ - π₂) ^ (n - 2 * k) ≤
        (((1 - π₁) * (1 - π₂)) ^ k)⁻¹ * (α₁ * α₂) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hinv_k_pos]
    calc ((n.descFactorial (2 * k) : ℝ) * w₁ * w₂ * (1 - π₁ - π₂) ^ (n - 2 * k)) *
          ((1 - π₁) * (1 - π₂)) ^ k
        ≤ ((n.descFactorial k : ℝ) ^ 2 * w₁ * w₂ *
            ((1 - π₁) ^ (n - 2 * k) * (1 - π₂) ^ (n - 2 * k))) *
            ((1 - π₁) ^ k * (1 - π₂) ^ k) := by rw [mul_pow]; gcongr
      _ = ((n.descFactorial k : ℝ) * w₁ * ((1 - π₁) ^ (n - 2 * k) * (1 - π₁) ^ k)) *
            ((n.descFactorial k : ℝ) * w₂ * ((1 - π₂) ^ (n - 2 * k) * (1 - π₂) ^ k)) := by ring
      _ = α₁ * α₂ := by rw [← hpow_split₁, ← hpow_split₂]
  have hinv_bound : ∀ π : ℝ, π ≤ M / n → (1 - π)⁻¹ ≤ 1 + 2 * M / n := fun π hπ => by
    rw [inv_le_iff_one_le_mul₀ (by linarith), mul_comm]
    have hA : (1 - M / n) * (1 + 2 * M / n) = 1 + M / n * (1 - 2 * M / n) := by ring
    have hB : 0 ≤ M / n * (1 - 2 * M / n) := mul_nonneg (by positivity) (by linarith)
    calc 1 ≤ (1 - M / n) * (1 + 2 * M / n) := by linarith [hA, hB]
      _ ≤ (1 - π) * (1 + 2 * M / n) := by gcongr
  have hratio_le : (((1 - π₁) * (1 - π₂)) ^ k)⁻¹ - 1 ≤ C_cov / n := by
    have hp1 : (1 - π₁)⁻¹ ^ k ≤ (1 + 2 * M / n) ^ k :=
      pow_le_pow_left₀ (inv_nonneg.mpr h1π₁.le) (hinv_bound π₁ hπ₁_le) k
    have hp2 : (1 - π₂)⁻¹ ^ k ≤ (1 + 2 * M / n) ^ k :=
      pow_le_pow_left₀ (inv_nonneg.mpr h1π₂.le) (hinv_bound π₂ hπ₂_le) k
    have hprod_inv : (((1 - π₁) * (1 - π₂)) ^ k)⁻¹ ≤ (1 + 2 * M / n) ^ (2 * k) := by
      rw [← inv_pow, mul_inv, mul_pow, show (1 + 2 * M / n) ^ (2 * k) =
        (1 + 2 * M / n) ^ k * (1 + 2 * M / n) ^ k from by rw [two_mul k, pow_add _ k k]]
      exact mul_le_mul hp1 hp2 (pow_nonneg (inv_nonneg.mpr h1π₂.le) k) (by positivity)
    have hsum_le : ∑ i ∈ Finset.range (2 * k), (1 + 2 * M / n) ^ i ≤
        (2 * k : ℝ) * (2 : ℝ) ^ (2 * k) := by
      calc ∑ i ∈ Finset.range (2 * k), (1 + 2 * M / n) ^ i
          ≤ ∑ _i ∈ Finset.range (2 * k), (2 : ℝ) ^ (2 * k) :=
            Finset.sum_le_sum fun i hi => by
              rw [Finset.mem_range] at hi
              have hle2 : 1 + 2 * M / n ≤ 2 := by
                linarith [show 2 * M / n = 2 * (M / n) by ring, hMn_le]
              exact (pow_le_pow_left₀ (by positivity) hle2 i).trans
                (pow_le_pow_right₀ one_le_two hi.le)
        _ = (2 * k : ℝ) * (2 : ℝ) ^ (2 * k) := by simp
    have hsub1 : (1 + 2 * M / n) ^ (2 * k) - 1 ≤ C_cov / n := by
      rw [← geom_sum_mul (1 + 2 * M / n) (2 * k), show (1 + 2 * M / n) - 1 = 2 * M / n by ring]
      calc (∑ i ∈ Finset.range (2 * k), (1 + 2 * M / n) ^ i) * (2 * M / n)
          ≤ ((2 * k : ℝ) * (2 : ℝ) ^ (2 * k)) * (2 * M / n) := by gcongr
        _ = C_cov / n := by dsimp [C_cov]; ring
    linarith
  have hα₁_nn : 0 ≤ α₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw₁_nn)
    (pow_nonneg (by linarith) _)
  have hα₂_nn : 0 ≤ α₂ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw₂_nn)
    (pow_nonneg (by linarith) _)
  calc (n.descFactorial (2 * k) : ℝ) * w₁ * w₂ * (1 - π₁ - π₂) ^ (n - 2 * k) - α₁ * α₂
      ≤ (((1 - π₁) * (1 - π₂)) ^ k)⁻¹ * (α₁ * α₂) - α₁ * α₂ := by linarith
    _ = ((((1 - π₁) * (1 - π₂)) ^ k)⁻¹ - 1) * (α₁ * α₂) := by ring
    _ ≤ (C_cov / n) * (α₁ * α₂) := by gcongr
    _ = (C_cov / n) * α₁ * α₂ := by ring

/-! ### 5. Sum variance and Chebyshev availability (`lem:pe-availability-chebyshev`) -/

/-- Uniform finite-sample Chebyshev/Cantelli availability bound for `goodWitnessCells`
(`m.tex:1451--1481`). -/
theorem fixed_sample_availability_bound {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) :
    ∃ c₀ > 0, ∃ C > 0, ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ h : ℝ, 0 < h → h ≤ certH0 hd ψ →
        ∀ θ : RegressionParam c.d, InTheta c θ →
          (designPiMeasure θ.p n).real
            {X | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
              (certKappa hd ψ) h certV0).card : ℝ) < c₀ * n * h ^ c.d} ≤
            C / (n * h ^ c.d) := by
  obtain ⟨c_α, hc_α, C_α, hC_α, N₁, hα_bds⟩ := certCellExpectation_bounds hd hlam ψ
  obtain ⟨C_cov, hC_cov, N₂, hcov_bds⟩ := certCellCov_le hd hlam ψ
  have hC_α_pos : 0 < C_α := lt_of_lt_of_le hc_α hC_α
  let c_μ : ℝ := c_α / (2 * lam0)
  let C_μ : ℝ := 2 * C_α / lam0
  let C_var : ℝ := C_μ + C_cov * C_μ ^ 2
  let c₀ : ℝ := c_μ / 2
  let C : ℝ := 4 * C_var / c_μ ^ 2
  let N₀ : ℕ := max N₁ (max N₂ (Nat.ceil lam0)) + 1
  have hc_μ_pos : 0 < c_μ := by positivity
  have hC_μ_pos : 0 < C_μ := by positivity
  have hC_var_pos : 0 < C_var := by positivity
  refine ⟨c₀, by positivity, C, by positivity, N₀, fun n hn h hh_pos hh_le θ hθ => ?_⟩
  let r := dyadicScaleExp lam0 n
  let P := designPiMeasure θ.p n
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := isProbabilityMeasure_designPiMeasure hθ n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam_n : lam0 ≤ (n : ℝ) :=
    (Nat.le_ceil lam0).trans (by exact_mod_cast (by omega : Nat.ceil lam0 ≤ n))
  have hJ_asymp := cellCount_asymp hlam hlam_n
  have hJ_card : ((Finset.univ : Finset (CellIndex c.d r)).card : ℝ) = (2 ^ r : ℝ) := by
    rw [Finset.card_univ, card_cellIndex hd r]; push_cast; rfl
  let ξ : CellIndex c.d r → (Fin n → EuclideanSpace ℝ (Fin c.d)) → ℝ :=
    fun Q X => certCellIndicator hd r ψ Q h X
  let S : (Fin n → EuclideanSpace ℝ (Fin c.d)) → ℝ := fun X => ∑ Q : CellIndex c.d r, ξ Q X
  have hξ_mem : ∀ Q, MemLp (ξ Q) 2 P := fun Q => memLp_certCellIndicator hθ hd r ψ Q n h
  have hS_mem : MemLp S 2 P := memLp_finsetSum Finset.univ fun Q _ => hξ_mem Q
  have hS_int_eq : P[S] = ∑ Q : CellIndex c.d r, P[ξ Q] :=
    integral_finsetSum Finset.univ fun Q _ => (hξ_mem Q).integrable one_le_two
  have hα_Q : ∀ Q, c_α * h ^ c.d ≤ P[ξ Q] ∧ P[ξ Q] ≤ C_α * h ^ c.d :=
    fun Q => hα_bds n (by omega) Q θ hθ h hh_pos hh_le
  have hμ_low : c_μ * n * h ^ c.d ≤ P[S] := by
    rw [hS_int_eq]
    calc c_μ * n * h ^ c.d = ((n : ℝ) / (2 * lam0)) * (c_α * h ^ c.d) := by dsimp [c_μ]; ring
      _ ≤ (2 ^ r : ℝ) * (c_α * h ^ c.d) := by
          gcongr; simpa [r, cellCount_def] using hJ_asymp.1
      _ = ∑ _Q : CellIndex c.d r, c_α * h ^ c.d := by
          rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
      _ ≤ ∑ Q : CellIndex c.d r, P[ξ Q] := Finset.sum_le_sum fun Q _ => (hα_Q Q).1
  have hμ_upp : P[S] ≤ C_μ * n * h ^ c.d := by
    rw [hS_int_eq]
    calc ∑ Q : CellIndex c.d r, P[ξ Q] ≤ ∑ _Q : CellIndex c.d r, C_α * h ^ c.d :=
          Finset.sum_le_sum fun Q _ => (hα_Q Q).2
      _ = (2 ^ r : ℝ) * (C_α * h ^ c.d) := by rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
      _ ≤ (2 * (n : ℝ) / lam0) * (C_α * h ^ c.d) := by
          gcongr; simpa [r, cellCount_def] using hJ_asymp.2
      _ = C_μ * n * h ^ c.d := by dsimp [C_μ]; ring
  have hS_var_le : Var[S; P] ≤ C_var * n * h ^ c.d := by
    have hvar_sum : Var[S; P] = ∑ Q₁ : CellIndex c.d r, ∑ Q₂ : CellIndex c.d r,
        cov[ξ Q₁, ξ Q₂; P] := variance_fun_sum (μ := P) hξ_mem
    have hdiag : ∀ Q : CellIndex c.d r, cov[ξ Q, ξ Q; P] ≤ P[ξ Q] := fun Q => by
      rw [covariance_self (hξ_mem Q).aemeasurable, variance_eq_sub (hξ_mem Q)]
      have hsq : (ξ Q ^ 2) = ξ Q := by
        ext X; simp only [Pi.pow_apply]
        rcases certCellIndicator_eq_zero_or_one hd r ψ Q h X with h0 | h1 <;> simp [ξ, *]
      rw [hsq]; linarith [sq_nonneg P[ξ Q]]
    have hξ_nn : ∀ Q : CellIndex c.d r, 0 ≤ P[ξ Q] := fun Q => integral_nonneg fun X => by
      rcases certCellIndicator_eq_zero_or_one hd r ψ Q h X with h0 | h1 <;> simp [ξ, *]
    have hsplit : ∑ Q₁ : CellIndex c.d r, ∑ Q₂ : CellIndex c.d r, cov[ξ Q₁, ξ Q₂; P] ≤
        P[S] + (C_cov / n) * P[S] ^ 2 := by
      have h1 : ∑ Q₁ : CellIndex c.d r, ∑ Q₂ : CellIndex c.d r, cov[ξ Q₁, ξ Q₂; P] ≤
          ∑ Q₁ : CellIndex c.d r, ∑ Q₂ : CellIndex c.d r,
            ((if Q₁ = Q₂ then P[ξ Q₁] else 0) + (C_cov / n) * P[ξ Q₁] * P[ξ Q₂]) := by
        refine Finset.sum_le_sum fun Q₁ _ => Finset.sum_le_sum fun Q₂ _ => ?_
        have hnn : 0 ≤ (C_cov / n) * P[ξ Q₁] * P[ξ Q₂] :=
          mul_nonneg (mul_nonneg (by positivity) (hξ_nn Q₁)) (hξ_nn Q₂)
        by_cases heq : Q₁ = Q₂
        · subst heq; simp only [↓reduceIte]; linarith [hdiag Q₁, hnn]
        · simp only [heq, ↓reduceIte, zero_add]; exact hcov_bds n (by omega) heq θ hθ h
      have h2 : ∑ Q₁ : CellIndex c.d r, ∑ Q₂ : CellIndex c.d r,
          ((if Q₁ = Q₂ then P[ξ Q₁] else 0) + (C_cov / n) * P[ξ Q₁] * P[ξ Q₂]) =
          P[S] + (C_cov / n) * P[S] ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hS_int_eq, sq, Finset.sum_mul_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun Q₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q₂ _ => by ring
      exact h1.trans_eq h2
    have hh_le_one : h ^ c.d ≤ 1 := pow_le_one₀ hh_pos.le (hh_le.trans (certH0_le_one hd ψ))
    have hμ_sq : (C_cov / n) * P[S] ^ 2 ≤ C_cov * C_μ ^ 2 * n * h ^ c.d := by
      have hμ_nn : 0 ≤ P[S] := le_trans (by positivity) hμ_low
      calc (C_cov / n) * P[S] ^ 2 ≤ (C_cov / n) * (C_μ * n * h ^ c.d) ^ 2 := by gcongr
        _ = (C_cov * C_μ ^ 2 * n * h ^ c.d) * h ^ c.d := by field_simp [hn_pos.ne']
        _ ≤ (C_cov * C_μ ^ 2 * n * h ^ c.d) * 1 := by gcongr
        _ = C_cov * C_μ ^ 2 * n * h ^ c.d := mul_one _
    rw [hvar_sum]
    calc ∑ Q₁ : CellIndex c.d r, ∑ Q₂ : CellIndex c.d r, cov[ξ Q₁, ξ Q₂; P]
        ≤ P[S] + (C_cov / n) * P[S] ^ 2 := hsplit
      _ ≤ C_μ * n * h ^ c.d + C_cov * C_μ ^ 2 * n * h ^ c.d := add_le_add hμ_upp hμ_sq
      _ = C_var * n * h ^ c.d := by dsimp [C_var]; ring
  have hsub : {X | ((goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0).card : ℝ) <
        c₀ * n * h ^ c.d} ⊆ {X | S X ≤ (1 / 2 : ℝ) * P[S]} := by
    intro X hX; simp only [Set.mem_ofPred_eq] at hX ⊢
    have hle_card := sum_certCellIndicator_le_card_goodWitnessCells hd r ψ hh_pos hh_le X
    have hc₀_le : c₀ * n * h ^ c.d ≤ (1 / 2 : ℝ) * P[S] := by dsimp [c₀]; linarith [hμ_low]
    exact (hle_card.trans hX.le).trans hc₀_le
  have hcant := ProbabilityTheory.measureReal_le_mul_integral_le_variance_div hS_mem
    (lt_of_lt_of_le (by positivity) hμ_low) (θ := (1 / 2 : ℝ)) (by norm_num)
  have hdiv_le : Var[S; P] / (Var[S; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[S] ^ 2) ≤
      C / (n * h ^ c.d) := by
    have hden_le : (1 / 4 : ℝ) * (c_μ * n * h ^ c.d) ^ 2 ≤
        Var[S; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[S] ^ 2 := by
      have hp_sq : (c_μ * n * h ^ c.d) ^ 2 ≤ P[S] ^ 2 := pow_le_pow_left₀ (by positivity) hμ_low 2
      linarith [variance_nonneg S P, show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    calc Var[S; P] / (Var[S; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[S] ^ 2)
        ≤ (C_var * n * h ^ c.d) / ((1 / 4 : ℝ) * (c_μ * n * h ^ c.d) ^ 2) :=
          div_le_div₀ (by positivity) hS_var_le (by positivity) hden_le
      _ = C / (n * h ^ c.d) := by
          have hhd_ne : h ^ c.d ≠ 0 := (pow_pos hh_pos _).ne'
          dsimp [C]; field_simp [hn_pos.ne', hhd_ne, hc_μ_pos.ne']
  exact (measureReal_mono hsub).trans (hcant.trans hdiv_le)

/-- Asymptotic Chebyshev/Cantelli availability bound for positive bandwidth sequences
`t_n > 0` with `t_n → 0` (`lem:pe-availability-chebyshev`). -/
theorem availability_chebyshev_of_pos {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    {t_n : ℕ → ℝ} (ht_pos : ∀ᶠ n in atTop, 0 < t_n n) (ht_zero : Tendsto t_n atTop (𝓝 0)) :
    ∃ c₀ > 0, ∃ C > 0, ∀ᶠ n in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      (designPiMeasure θ.p n).real
        {X | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
          (certKappa hd ψ) (t_n n) certV0).card : ℝ) < c₀ * n * t_n n ^ c.d} ≤
        C / (n * t_n n ^ c.d) := by
  obtain ⟨c₀, hc₀, C, hC, N₀, hbound⟩ := fixed_sample_availability_bound hd hlam ψ
  refine ⟨c₀, hc₀, C, hC, ?_⟩
  have hle_h0 : ∀ᶠ n in atTop, t_n n ≤ certH0 hd ψ :=
    ht_zero.eventually (eventually_le_nhds (certH0_pos hd ψ))
  filter_upwards [eventually_ge_atTop N₀, ht_pos, hle_h0] with n hn ht0 hth0 θ hθ
  exact hbound n hn (t_n n) ht0 hth0 θ hθ

/-- Fixed-sample availability by a second-moment argument (`lem:pe-availability-chebyshev`,
`eq:pe-availability-chebyshev`, `m.tex:1352--1361`): whenever `t_n ≥ 0`, `t_n → 0`, and
`n t_n^d → ∞`, `P(|𝒞_n(t_n)| < c₀ n t_n^d) ≤ C / (n t_n^d)` eventually, uniformly over
`θ ∈ Θ(β_b, β_g, d)`. -/
theorem availability_chebyshev {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    {t_n : ℕ → ℝ} (ht_nn : ∀ᶠ n in atTop, 0 ≤ t_n n) (ht_zero : Tendsto t_n atTop (𝓝 0))
    (ht_scale : Tendsto (fun n : ℕ => (n : ℝ) * t_n n ^ c.d) atTop atTop) :
    ∃ c₀ > 0, ∃ C > 0, ∀ᶠ n in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      (designPiMeasure θ.p n).real
        {X | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
          (certKappa hd ψ) (t_n n) certV0).card : ℝ) < c₀ * n * t_n n ^ c.d} ≤
        C / (n * t_n n ^ c.d) := by
  have ht_pos : ∀ᶠ n in atTop, 0 < t_n n := by
    have hgt : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) * t_n n ^ c.d :=
      ht_scale.eventually (eventually_gt_atTop 0)
    filter_upwards [ht_nn, hgt] with n hnn hpos
    by_contra hle
    have h0 : t_n n = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0, zero_pow hd.ne', mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact availability_chebyshev_of_pos hd hlam ψ ht_pos ht_zero

end Papers.arxiv_2609_08783
