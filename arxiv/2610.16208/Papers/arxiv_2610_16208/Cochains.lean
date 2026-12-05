module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16208.Defs
public import Papers.arxiv_2610_16208.LatticeTrace
public import Papers.arxiv_2610_16208.CochainKubo
public import Papers.arxiv_2610_16208.Mollifier
public import Papers.arxiv_2610_16208.DeRhamSimplex
public import Papers.arxiv_2610_16208.PrismHomotopy

/-!
# Prism homotopy lemma and smoothing of the Kubo cochain

This module packages the prism homotopy lemma (`lem:prism`) and proves Proposition
`prop:smoothing` from Section 3 of Alexis Drouot, *Geometric bulk conductances in even dimensions*
(`arXiv:2610.16208v1`), under standard Lean axioms: the smoothed cochain decomposition
`φ_U = I[J_U ω] + δ Q_U`, controlled decay of `Q_U` and `I[J_U ω]`, and the smoothed pairing
identity `c_U(P) = τ_P(I[J_U ω])`.

## Main declarations

* `Papers.«arxiv-2610.16208».exists_isAlternating_simplexIntegral_comp_eq_add_coboundary`
* `Papers.«arxiv-2610.16208».cochainPhi_eq_simplexIntegral_smoothedJacobian_add_coboundary_succ`
* `Papers.«arxiv-2610.16208».isControlled_prismCochain_smoothed`
* `Papers.«arxiv-2610.16208».isControlled_simplexIntegral_smoothedJacobian`
* `Papers.«arxiv-2610.16208».geometricKubo_eq_tauP_simplexIntegral_smoothedJacobian`

## Source correspondence

* `cochain_note.tex:598-633` (`\label{lem:prism}`):
  `exists_isAlternating_simplexIntegral_comp_eq_add_coboundary`
* `cochain_note.tex:638-688` (`\label{prop:smoothing}`, `\label{eq:cU-smooth}`,
  `\label{eq:smoothing}`): `cochainPhi_eq_simplexIntegral_smoothedJacobian_add_coboundary_succ`,
  `isControlled_prismCochain_smoothed`, `isControlled_simplexIntegral_smoothedJacobian`,
  `geometricKubo_eq_tauP_simplexIntegral_smoothedJacobian`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2610_16208

/-! ### Prism homotopy lemma (`lem:prism`) -/

/-- Prism homotopy lemma (`lem:prism`): for `0 < d`, any `C²` map `F : ℝ^d → ℝ^d`, and any map
`G : ℤ^d → ℝ^d`, there exists an alternating `(d - 1)`-cochain `q` such that
`G^* I[ω] = I[F^* ω] + δ q`. -/
theorem exists_isAlternating_simplexIntegral_comp_eq_add_coboundary {d : ℕ} (hd0 : 0 < d)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 2 F)
    (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    ∃ q : Cochain d (d - 1), IsAlternating q ∧
      ∀ x : Fin (d + 1) → (Fin d → ℤ),
        (simplexIntegralReal (fun _ ↦ stdVolumeForm d) (fun i ↦ G (x i)) : ℂ) =
          simplexIntegral
              (fun y ↦ (stdVolumeForm d).compContinuousLinearMap (fderiv ℝ F y)) x +
            coboundary q (x ∘ Fin.cast (by omega)) := by
  refine ⟨prismCochain hd0 F G,
    isAlternating_prismCochain hd0 (hF.of_le (by simp)) G, fun x ↦ ?_⟩
  rw [simplexIntegral_pullback_stdVolumeForm]
  exact simplexIntegral_comp_eq_add_coboundary_prism hd0 hF G x

/-! ### Smoothed Kubo cochain decomposition and decay (`prop:smoothing`) -/

/-- Smoothed decomposition of the Kubo cochain in dimension `d = m + 1`:
`φ_U = I[J_U ω] + δ Q_U`. -/
theorem cochainPhi_eq_simplexIntegral_smoothedJacobian_add_coboundary_succ {m : ℕ}
    {η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : ∀ j, MeasurableSet (U j)) :
    cochainPhi U =
      simplexIntegral (fun y ↦ smoothedJacobian η U y • stdVolumeForm (m + 1)) +
        coboundary (k := m)
          (prismCochain (Nat.succ_pos m) (smoothedMap η U) (vecG U)) := by
  ext x
  rw [Pi.add_apply, ← simplexIntegralReal_stdVolumeForm_vecG_eq_cochainPhi U x]
  simpa only [smoothedJacobian_def] using
    simplexIntegral_comp_eq_add_coboundary_prism_succ
      ((contDiff_smoothedMap hη hU).of_le (by simp)) (vecG U) x

private lemma norm_simplexAffine_zToEuc_sub_zero_le {d k : ℕ}
    (y : Fin (k + 1) → (Fin d → ℤ)) {t : EuclideanSpace ℝ (Fin k)}
    (ht : t ∈ TauCeti.fullSimplex k) :
    ‖simplexAffine (fun i ↦ zToEuc d (y i)) t - zToEuc d (y 0)‖ ≤ cochainDiam y := by
  rw [TauCeti.mem_fullSimplex_iff] at ht
  rw [simplexAffine_apply, add_sub_cancel_left]
  calc ‖∑ j : Fin k, t j • (zToEuc d (y j.succ) - zToEuc d (y 0))‖
      ≤ ∑ j : Fin k, ‖t j • (zToEuc d (y j.succ) - zToEuc d (y 0))‖ := norm_sum_le _ _
    _ = ∑ j : Fin k, t j * ‖zToEuc d (y j.succ - y 0)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (ht.1 j), zToEuc_sub]
    _ ≤ ∑ j : Fin k, t j * cochainDiam y :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_sub_le_cochainDiam y j.succ 0) (ht.1 j)
    _ = (∑ j : Fin k, t j) * cochainDiam y := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * cochainDiam y := mul_le_mul_of_nonneg_right ht.2 (cochainDiam_nonneg y)
    _ = cochainDiam y := one_mul _

/-- For `0 < d`, a radial mollifier `η`, and a transverse family `U`, the prism homotopy
`(d - 1)`-cochain `Q_U` comparing `G_U^* I[ω]` and `I[F_U^* ω]` is controlled. -/
theorem isControlled_prismCochain_smoothed {d : ℕ} (hd0 : 0 < d)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    IsControlled (prismCochain hd0 (smoothedMap η U) (vecG U)) := by
  rcases (isTransverse_iff U).mp hU with ⟨hopen, c, hc0, hc1, htrans⟩
  have hUm : ∀ j, MeasurableSet (U j) := fun j ↦ (hopen j).measurableSet
  obtain ⟨C₀, hC₀, hdiam_bd⟩ := norm_prismCochain_le hd0
    ((contDiff_smoothedMap hη hUm).of_le (by simp))
    (lipschitzWith_smoothedMap hη hUm) (norm_smoothedMap_le hη U) (norm_vecG_le U)
  let M₀ : ℝ := ((d : ℝ) + 1) / c
  have hM₀ : 1 ≤ M₀ := (one_le_div hc0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  let C₁ : ℝ := max ((2 ^ c * (2 * (d : ℝ) + 1)) ^ M₀) ((1 + c⁻¹) ^ ((d : ℝ) + 1))
  have hC₁ : 1 ≤ C₁ := by
    refine le_trans ?_ (le_max_right _ _)
    exact Real.one_le_rpow (by linarith [inv_pos.mpr hc0]) (by positivity)
  refine (isControlled_iff _).mpr ⟨C₀ * C₁, (d : ℝ) + M₀,
    one_le_mul_of_one_le_of_one_le hC₀ hC₁, by linarith [Nat.cast_nonneg (α := ℝ) d], fun y ↦ ?_⟩
  by_cases hy0 : prismCochain hd0 (smoothedMap η U) (vecG U) y = 0
  · rw [hy0, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (Real.rpow_nonneg (jBracketReal_pos _).le _)) (Real.rpow_nonneg (jBracket_pos _).le _)
  · have hjb_le_one_add : jBracket (zToEuc d (y 0)) ≤ 1 + ‖zToEuc d (y 0)‖ := by
      rw [jBracket_def]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (zToEuc d (y 0))]⟩
    have hpow_bound :
        (jBracket (zToEuc d (y 0))) ^ ((d : ℝ) + 1) ≤
          C₁ * (jBracketReal (cochainDiam y)) ^ M₀ := by
      by_cases hlarge : c⁻¹ ≤ ‖zToEuc d (y 0)‖
      · have hnear (j : Fin d) :
            ∃ t ∈ TauCeti.fullSimplex (d - 1),
              Metric.infEDist (simplexAffine (fun i ↦ zToEuc d (y i)) t)
                (frontier (U j)) < 1 := by
          by_contra! hsep
          exact hy0 (prismCochain_smoothed_eq_zero_of_infEdist_ge_one hd0 hη hUm hsep)
        have hinf (j : Fin d) :
            Metric.infEDist (zToEuc d (y 0)) (frontier (U j)) ≤
              ENNReal.ofReal (cochainDiam y) + 1 := by
          obtain ⟨t, ht, ht_lt⟩ := hnear j
          have htri : Metric.infEDist (zToEuc d (y 0)) (frontier (U j)) ≤
              edist (zToEuc d (y 0)) (simplexAffine (fun i ↦ zToEuc d (y i)) t) +
                Metric.infEDist (simplexAffine (fun i ↦ zToEuc d (y i)) t) (frontier (U j)) :=
            Metric.infEDist_le_edist_add_infEDist
          have hed : edist (zToEuc d (y 0)) (simplexAffine (fun i ↦ zToEuc d (y i)) t) ≤
              ENNReal.ofReal (cochainDiam y) := by
            rw [edist_dist, dist_comm, dist_eq_norm]
            exact ENNReal.ofReal_le_ofReal (norm_simplexAffine_zToEuc_sub_zero_le y ht)
          exact htri.trans (add_le_add hed ht_lt.le)
        have hpsi : psiU U (zToEuc d (y 0)) ≤
            ENNReal.ofReal (1 + (d : ℝ) * (cochainDiam y + 1)) := by
          rw [psiU_def]
          have hsum : ∑ j : Fin d, Metric.infEDist (zToEuc d (y 0)) (frontier (U j)) ≤
              (d : ℝ≥0∞) * ENNReal.ofReal (cochainDiam y + 1) := by
            calc ∑ j : Fin d, Metric.infEDist (zToEuc d (y 0)) (frontier (U j))
                ≤ ∑ _ : Fin d, (ENNReal.ofReal (cochainDiam y) + 1) :=
                  Finset.sum_le_sum fun j _ ↦ hinf j
              _ = (d : ℝ≥0∞) * (ENNReal.ofReal (cochainDiam y) + 1) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = (d : ℝ≥0∞) * ENNReal.ofReal (cochainDiam y + 1) := by
                  rw [ENNReal.ofReal_add (cochainDiam_nonneg y) zero_le_one, ENNReal.ofReal_one]
          calc 1 + ∑ j : Fin d, Metric.infEDist (zToEuc d (y 0)) (frontier (U j))
              ≤ 1 + (d : ℝ≥0∞) * ENNReal.ofReal (cochainDiam y + 1) := add_le_add_right hsum 1
            _ = ENNReal.ofReal (1 + (d : ℝ) * (cochainDiam y + 1)) := by
                rw [ENNReal.ofReal_add zero_le_one
                    (mul_nonneg (Nat.cast_nonneg d) (by linarith [cochainDiam_nonneg y])),
                  ENNReal.ofReal_one,
                  ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        have hnorm_c : ‖zToEuc d (y 0)‖ ^ c ≤ 1 + (d : ℝ) * (cochainDiam y + 1) := by
          have hle := (htrans (zToEuc d (y 0)) hlarge).trans hpsi
          exact (ENNReal.ofReal_le_ofReal_iff
            (add_nonneg zero_le_one
              (mul_nonneg (Nat.cast_nonneg d) (by linarith [cochainDiam_nonneg y])))).mp hle
        have h1_le_norm : 1 ≤ ‖zToEuc d (y 0)‖ := (one_le_inv₀ hc0 |>.mpr hc1.le).trans hlarge
        have hjb_c : (jBracket (zToEuc d (y 0))) ^ c ≤
            (2 ^ c * (2 * (d : ℝ) + 1)) * jBracketReal (cochainDiam y) := by
          have hjb2 : jBracket (zToEuc d (y 0)) ≤ 2 * ‖zToEuc d (y 0)‖ := by linarith
          have hpow1 : (jBracket (zToEuc d (y 0))) ^ c ≤ (2 * ‖zToEuc d (y 0)‖) ^ c :=
            Real.rpow_le_rpow (jBracket_pos _).le hjb2 hc0.le
          rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at hpow1
          have hdiam_le : 1 + (d : ℝ) * (cochainDiam y + 1) ≤
              (2 * (d : ℝ) + 1) * jBracketReal (cochainDiam y) := by
            have h1 := one_le_jBracketReal (cochainDiam y)
            have h2 := (abs_of_nonneg (cochainDiam_nonneg y)) ▸ abs_le_jBracketReal (cochainDiam y)
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          calc (jBracket (zToEuc d (y 0))) ^ c
              ≤ 2 ^ c * ‖zToEuc d (y 0)‖ ^ c := hpow1
            _ ≤ 2 ^ c * (1 + (d : ℝ) * (cochainDiam y + 1)) :=
                mul_le_mul_of_nonneg_left hnorm_c (Real.rpow_nonneg zero_le_two _)
            _ ≤ 2 ^ c * ((2 * (d : ℝ) + 1) * jBracketReal (cochainDiam y)) :=
                mul_le_mul_of_nonneg_left hdiam_le (Real.rpow_nonneg zero_le_two _)
            _ = (2 ^ c * (2 * (d : ℝ) + 1)) * jBracketReal (cochainDiam y) := by ring
        have hpowM := Real.rpow_le_rpow (Real.rpow_nonneg (jBracket_pos _).le _) hjb_c
          (by linarith : 0 ≤ M₀)
        rw [← Real.rpow_mul (jBracket_pos _).le,
          show c * M₀ = (d : ℝ) + 1 from mul_div_cancel₀ _ hc0.ne',
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity))
            (jBracketReal_pos _).le] at hpowM
        exact hpowM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (jBracketReal_pos _).le _))
      · have hlt : ‖zToEuc d (y 0)‖ < c⁻¹ := lt_of_not_ge hlarge
        have hjb_c : jBracket (zToEuc d (y 0)) ≤ 1 + c⁻¹ := by linarith
        have hpow1 : (jBracket (zToEuc d (y 0))) ^ ((d : ℝ) + 1) ≤ (1 + c⁻¹) ^ ((d : ℝ) + 1) :=
          Real.rpow_le_rpow (jBracket_pos _).le hjb_c (by positivity)
        have hdiam_ge : 1 ≤ (jBracketReal (cochainDiam y)) ^ M₀ :=
          Real.one_le_rpow (one_le_jBracketReal _) (by linarith)
        calc (jBracket (zToEuc d (y 0))) ^ ((d : ℝ) + 1)
            ≤ (1 + c⁻¹) ^ ((d : ℝ) + 1) := hpow1
          _ ≤ C₁ := le_max_right _ _
          _ = C₁ * 1 := (mul_one C₁).symm
          _ ≤ C₁ * (jBracketReal (cochainDiam y)) ^ M₀ :=
              mul_le_mul_of_nonneg_left hdiam_ge (by linarith)
    have hjb_inv :
        (1 : ℝ) = (jBracket (zToEuc d (y 0))) ^ ((d : ℝ) + 1) *
          (jBracket (zToEuc d (y 0))) ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_add (jBracket_pos _), add_neg_cancel, Real.rpow_zero]
    have hdiam_rpow :
        (jBracketReal (cochainDiam y)) ^ d * (jBracketReal (cochainDiam y)) ^ M₀ =
          (jBracketReal (cochainDiam y)) ^ ((d : ℝ) + M₀) := by
      rw [← Real.rpow_natCast (jBracketReal (cochainDiam y)) d,
        ← Real.rpow_add (jBracketReal_pos _)]
    calc ‖prismCochain hd0 (smoothedMap η U) (vecG U) y‖
        ≤ C₀ * (jBracketReal (cochainDiam y)) ^ d := hdiam_bd y
      _ = C₀ * (jBracketReal (cochainDiam y)) ^ d *
            ((jBracket (zToEuc d (y 0))) ^ ((d : ℝ) + 1) *
              (jBracket (zToEuc d (y 0))) ^ (-((d : ℝ) + 1))) := by
          rw [← hjb_inv, mul_one]
      _ ≤ C₀ * (jBracketReal (cochainDiam y)) ^ d *
            ((C₁ * (jBracketReal (cochainDiam y)) ^ M₀) *
              (jBracket (zToEuc d (y 0))) ^ (-((d : ℝ) + 1))) := by
          gcongr
          · exact mul_nonneg (by linarith) (pow_nonneg (jBracketReal_pos _).le _)
          · exact Real.rpow_nonneg (jBracket_pos _).le _
      _ = (C₀ * C₁) * (jBracketReal (cochainDiam y)) ^ ((d : ℝ) + M₀) *
            (jBracket (zToEuc d (y 0))) ^ (-((d : ℝ) + 1)) := by
          rw [← hdiam_rpow]; ring

/-- For a radial mollifier `η` and a transverse family `U`, the smoothed volume-form integral
cochain `I[J_U ω]` is controlled. -/
theorem isControlled_simplexIntegral_smoothedJacobian {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    IsControlled (simplexIntegral (fun y ↦ smoothedJacobian η U y • stdVolumeForm d)) := by
  have hUm : ∀ j, MeasurableSet (U j) := fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
  exact isControlled_simplexIntegral_of_hasCompactSupport
    ((contDiff_smoothedJacobian hη hUm).smul contDiff_const)
    ((hasCompactSupport_smoothedJacobian hη hU).comp_left
      (g := fun c : ℝ ↦ c • stdVolumeForm d) (zero_smul ℝ _))

/-- Smoothing proposition (`prop:smoothing`): for `Even d`, `0 < d`, a short-range projector `P`,
a radial mollifier `η`, and a transverse family `U`,
`c_U(P) = τ_P(I[J_U ω])`. -/
theorem geometricKubo_eq_tauP_simplexIntegral_smoothedJacobian {d m : ℕ}
    (hd : Even d) (hd0 : 0 < d)
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    geometricKubo P U =
      tauP P (simplexIntegral (fun y ↦ smoothedJacobian η U y • stdVolumeForm d)) := by
  rcases d with _ | k
  · exact absurd hd0 (lt_irrefl 0)
  · have hUm : ∀ j, MeasurableSet (U j) :=
      fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
    let Q : Cochain (k + 1) k :=
      prismCochain (d := k + 1) (Nat.succ_pos k) (smoothedMap η U) (vecG U)
    have hI_ctrl :
        IsControlled (simplexIntegral (fun y ↦ smoothedJacobian η U y • stdVolumeForm (k + 1))) :=
      isControlled_simplexIntegral_smoothedJacobian hη hU
    have hQ_alt : IsAlternating Q :=
      isAlternating_prismCochain (Nat.succ_pos k)
        ((contDiff_smoothedMap hη hUm).of_le (by simp)) (vecG U)
    have hQ_ctrl : IsControlled Q :=
      isControlled_prismCochain_smoothed (Nat.succ_pos k) hη hU
    have hδQ_ctrl : IsControlled (coboundary Q) := isControlled_coboundary hQ_ctrl
    have hδQ_zero : tauP P (coboundary Q) = 0 :=
      (tauP_coboundary_and_self_eq_zero hd hd0 hP hQ_alt hQ_ctrl).1
    rw [geometricKubo_eq_tauP_cochainPhi hP hU,
      cochainPhi_eq_simplexIntegral_smoothedJacobian_add_coboundary_succ hη hUm,
      tauP_add hP hI_ctrl hδQ_ctrl, hδQ_zero, add_zero]

end Papers.arxiv_2610_16208

end
