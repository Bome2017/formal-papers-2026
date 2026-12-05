module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interpolation.RestrictedWeakType.Basic
public import Papers.arxiv_2610_39502.RadialTransforms

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Endpoint Indicator Lemmas and Radial `L^{p,1} → L^∞` Lorentz Upgrade

This module proves the one-dimensional indicator inequalities from Section 6 of Datta, Deshmukh,
and Kumar (`arXiv:2610.39502v1`) together with the radial pushforward and restricted weak-type
upgrade from indicator bounds to general radial `L^{p,1}_{μ₁, μ₂}(ℍ^{m+1})` functions, under
standard Lean axioms:

1. **Lemma 6.2 (`\label{MainLemmaEuclidean}`, Eqs. `(6.3)`–`(6.4)`)**:
   `lintegral_indicator_rpow_le` / `mainLemmaEuclidean_rpow` and
   `lintegral_indicator_exp_le` / `mainLemmaEuclidean_exp`.
2. **Lemma 6.3 (`\label{MainLemma}`, Eq. `(6.5)`)**:
   `lintegral_indicator_sinh_le` / `mainLemma_sinh`.
3. **Lemma 6.4 (`\label{MainLemma2}`, Eqs. `(6.6)`–`(6.7)`)**:
   `lintegral_indicator_sub_one_rpow_le_succ` / `mainLemma2_eq1` and
   `lintegral_indicator_sub_one_rpow_le` / `mainLemma2_eq2`.
4. **Radial pushforward measure & restricted weak-type `L^{p,1} → L^∞` upgrade**:
   `radialCoshWeightMeasure`, `measurePreserving_cosh_hypDist_hypWeightMeasure`, and
   `eLpNorm_top_weightedKPlaneTransform_le_of_radial_indicator_bound` (built directly via
   `MeasureTheory.eLpNorm_top_le_eLorentzNorm_one_of_hasRestrictedWeakType` and
   `MeasureTheory.EquimeasurableENorm.eLorentzNorm_eq`).

## Source correspondence

* Section 6 (`\label{EndPointEstimateSection}`, lines 975–1042):
  * Lemma 6.2 (`\label{MainLemmaEuclidean}`, Eqs. `(6.3)`–`(6.4)`).
  * Lemma 6.3 (`\label{MainLemma}`, Eq. `(6.5)`).
  * Lemma 6.4 (`\label{MainLemma2}`, Eqs. `(6.6)`–`(6.7)`).
  * Upgrade from indicator functions to `L^{p,1}_{μ₁, μ₂}(ℍ^{m+1})` (lines 975–977).
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal Manifold Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Hyperbolic Growth & Comparison Helpers -/

private lemma self_le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t :=
  Real.self_le_sinh_iff.mpr ht

private lemma sinh_le_cosh_one_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sinh t ≤ Real.cosh 1 * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have hmvt : ∃ c ∈ Ioo (0 : ℝ) t, Real.cosh c = (Real.sinh t - Real.sinh 0) / (t - 0) :=
    exists_hasDerivAt_eq_slope Real.sinh Real.cosh ht_pos Real.continuous_sinh.continuousOn
      (fun x _ ↦ Real.hasDerivAt_sinh x)
  obtain ⟨c, ⟨hc0, hct⟩, hc_eq⟩ := hmvt
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hc_eq
  have hcosh_le : Real.cosh c ≤ Real.cosh 1 := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hc0.le, abs_of_nonneg zero_le_one]
    exact hct.le.trans ht1
  nlinarith

private lemma exp_le_two_mul_cosh {t : ℝ} : Real.exp t ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

private lemma cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_le_exp {t : ℝ} : Real.sinh t ≤ Real.exp t := by
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (-t), Real.exp_pos t]

private lemma exp_le_sinh_mul_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.exp t ≤ (2 / (1 - Real.exp (-2))) * Real.sinh t := by
  have h12 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : 0 < 1 - Real.exp (-2 : ℝ) := sub_pos.mpr h12
  have hexp_neg : Real.exp (-t) ≤ Real.exp (-2 : ℝ) * Real.exp t := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsh : Real.sinh t = (Real.exp t - Real.exp (-t)) / 2 := Real.sinh_eq t
  have hlow : (1 - Real.exp (-2 : ℝ)) / 2 * Real.exp t ≤ Real.sinh t := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

private lemma rpow_le_const_mul_rpow_of_bounds {x y a b s : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) :
    x ^ s ≤ max (a ^ s) (b ^ s) * y ^ s := by
  have hy_s : 0 < y ^ s := Real.rpow_pos_of_pos hy s
  by_cases hs : 0 ≤ s
  · calc x ^ s ≤ (b * y) ^ s := Real.rpow_le_rpow hx.le hhi hs
      _ = b ^ s * y ^ s := Real.mul_rpow hb.le hy.le
      _ ≤ max (a ^ s) (b ^ s) * y ^ s :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hy_s.le
  · have hs' : s ≤ 0 := le_of_not_ge hs
    calc x ^ s ≤ (a * y) ^ s := Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) hlo hs'
      _ = a ^ s * y ^ s := Real.mul_rpow ha.le hy.le
      _ ≤ max (a ^ s) (b ^ s) * y ^ s :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hy_s.le

private lemma setLIntegral_ofReal_le_of_integrableOn {E : Set ℝ} (hE : MeasurableSet E)
    {g : ℝ → ℝ} (hgnn : ∀ t ∈ E, 0 ≤ g t) (hg_int : IntegrableOn g E) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∫⁻ t in E, ENNReal.ofReal (g t) ≤ ENNReal.ofReal c) :
    ∫ t in E, g t ≤ c := by
  have hof : ENNReal.ofReal (∫ t in E, g t) = ∫⁻ t in E, ENNReal.ofReal (g t) :=
    ofReal_integral_eq_lintegral_ofReal hg_int ((ae_restrict_mem hE).mono hgnn)
  rw [← ENNReal.ofReal_le_ofReal_iff hc, hof]
  exact hbd

private lemma real_integral_le_of_lintegral_ofReal_le {E : Set ℝ} (hE : MeasurableSet E)
    {f g : ℝ → ℝ} {C p : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf_meas : Measurable f) (hf_nn : ∀ t ∈ E, 0 ≤ f t) (hg_nn : ∀ t ∈ E, 0 ≤ g t)
    (hg_int : IntegrableOn g E)
    (hbd_enn : ∫⁻ t in E, ENNReal.ofReal (f t) ≤
      ENNReal.ofReal C * (∫⁻ t in E, ENNReal.ofReal (g t)) ^ (1 / p)) :
    ∫ t in E, f t ≤ C * (∫ t in E, g t) ^ (1 / p) := by
  have hI_nn : 0 ≤ ∫ t in E, g t := setIntegral_nonneg hE hg_nn
  have hof_I : ∫⁻ t in E, ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in E, g t) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int ((ae_restrict_mem hE).mono hg_nn)).symm
  have hbd : ∫⁻ t in E, ENNReal.ofReal (f t) ≤
      ENNReal.ofReal (C * (∫ t in E, g t) ^ (1 / p)) := by
    refine hbd_enn.trans_eq ?_
    rw [hof_I, ENNReal.ofReal_rpow_of_nonneg hI_nn (one_div_nonneg.mpr hp.le),
      ← ENNReal.ofReal_mul hC]
  have hfin : ∫⁻ t in E, ENNReal.ofReal (f t) < ∞ := hbd.trans_lt ENNReal.ofReal_lt_top
  have hint_f : IntegrableOn f E := by
    refine ⟨hf_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr_ae ((ae_restrict_mem hE).mono fun t ht ↦ ?_)).trans_lt hfin
    rw [Real.eNorm_of_nonneg (hf_nn t ht)]
  exact setLIntegral_ofReal_le_of_integrableOn hE hf_nn hint_f (by positivity) hbd

private lemma lintegral_const_rpow_Ioo_or_split {E : Set ℝ} (hE : MeasurableSet E)
    {F : ℝ → ℝ≥0∞} {A B : Set ℝ} (hB : MeasurableSet B)
    (hsplit : E = (E ∩ A) ∪ (E ∩ B)) (hdisj : Disjoint (E ∩ A) (E ∩ B))
    {c₁ c₂ M : ℝ≥0∞} (h₁ : ∫⁻ t in E ∩ A, F t ≤ c₁ * M) (h₂ : ∫⁻ t in E ∩ B, F t ≤ c₂ * M) :
    ∫⁻ t in E, F t ≤ (c₁ + c₂) * M := by
  conv_lhs => rw [hsplit]
  rw [lintegral_union (hE.inter hB) hdisj, add_mul]
  exact add_le_add h₁ h₂

private lemma lintegral_split_Ioo_Ici {a b : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (hE_sub : E ⊆ Ioi a) {F : ℝ → ℝ≥0∞} {c₁ c₂ M : ℝ≥0∞}
    (h₁ : ∫⁻ t in E ∩ Ioo a b, F t ≤ c₁ * M) (h₂ : ∫⁻ t in E ∩ Ici b, F t ≤ c₂ * M) :
    ∫⁻ t in E, F t ≤ (c₁ + c₂) * M := by
  have hsplit : E = (E ∩ Ioo a b) ∪ (E ∩ Ici b) := by
    ext t
    simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Ici]
    exact ⟨fun ht ↦ (lt_or_ge t b).elim (fun h ↦ Or.inl ⟨ht, hE_sub ht, h⟩)
      (fun h ↦ Or.inr ⟨ht, h⟩), by rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht⟩
  exact lintegral_const_rpow_Ioo_or_split hE measurableSet_Ici hsplit
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_ge h2.2) h₁ h₂

/-! ### 2. Lemma 6.2: Euclidean Power & Exponential Inequalities -/

/-- Extended nonnegative Euclidean power indicator inequality: for any measurable `E ⊆ (0, ∞)`,
`γ > 0`, and `p ≥ 1`,
`∫⁻ t in E, ofReal (t ^ (γ - 1)) ≤
  ofReal (1 / γ + 1) * (∫⁻ t in E, ofReal (t ^ (p * γ - 1))) ^ (1 / p)`. -/
theorem lintegral_indicator_rpow_le {γ p : ℝ} (hγ : 0 < γ) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 0) :
    ∫⁻ t in E, ENNReal.ofReal (t ^ (γ - 1)) ≤
      ENNReal.ofReal (1 / γ + 1) *
        (∫⁻ t in E, ENNReal.ofReal (t ^ (p * γ - 1))) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpγ : 0 < p * γ := mul_pos hp_pos hγ
  set I : ℝ≥0∞ := ∫⁻ t in E, ENNReal.ofReal (t ^ (p * γ - 1))
  rcases eq_or_ne I ∞ with htop | hntop
  · have hc_pos : 0 < ENNReal.ofReal (1 / γ + 1) := ENNReal.ofReal_pos.mpr (by positivity)
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos), ENNReal.mul_top hc_pos.ne']
    exact le_top
  rcases eq_or_ne I 0 with h0 | hn0
  · have hmeas_p : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p * γ - 1))) := by fun_prop
    have hae0 : ∀ᵐ t ∂volume.restrict E, ENNReal.ofReal (t ^ (p * γ - 1)) = 0 :=
      (lintegral_eq_zero_iff' hmeas_p.aemeasurable).mp h0
    have hE0 : volume E = 0 := by
      have hae_sub : ∀ᵐ t ∂volume.restrict E, False := by
        filter_upwards [ae_restrict_mem hE, hae0] with t htE ht0
        have hpos : 0 < ENNReal.ofReal (t ^ (p * γ - 1)) :=
          ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hE_sub htE) _)
        exact hpos.ne' ht0
      have hAE := ae_iff.mp hae_sub
      simpa [Measure.restrict_apply_univ] using hAE
    rw [Measure.restrict_eq_zero.mpr hE0, lintegral_zero_measure]
    exact bot_le
  set r : ℝ := I.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hn0 hntop
  have hr_eq : ENNReal.ofReal r = I := ENNReal.ofReal_toReal hntop
  set R : ℝ := r ^ (1 / (p * γ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr_pos _
  have hR_pow : R ^ γ = r ^ (1 / p) := by
    dsimp only [R]
    rw [← Real.rpow_mul hr_pos.le]
    congr 1
    field_simp [hp_pos.ne', hγ.ne']
  have hR_neg : R ^ ((1 - p) * γ) = r ^ (1 / p - 1) := by
    dsimp only [R]
    rw [← Real.rpow_mul hr_pos.le]
    congr 1
    field_simp [hp_pos.ne', hγ.ne']
  have hsplit : E = (E ∩ Ioo 0 R) ∪ (E ∩ Ici R) := by
    ext t
    simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Ici]
    constructor
    · intro ht
      rcases lt_or_ge t R with hlt | hge
      · exact Or.inl ⟨ht, hE_sub ht, hlt⟩
      · exact Or.inr ⟨ht, hge⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hdisj : Disjoint (E ∩ Ioo 0 R) (E ∩ Ici R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_ge h2.2
  have h1 : ∫⁻ t in E ∩ Ioo 0 R, ENNReal.ofReal (t ^ (γ - 1)) ≤
      ENNReal.ofReal (1 / γ) * ENNReal.ofReal (r ^ (1 / p)) := by
    calc ∫⁻ t in E ∩ Ioo 0 R, ENNReal.ofReal (t ^ (γ - 1))
        ≤ ∫⁻ t in Ioo 0 R, ENNReal.ofReal (t ^ (γ - 1)) :=
          lintegral_mono_set inter_subset_right
      _ = ENNReal.ofReal (R ^ γ / γ) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hR_pos.le, sub_add_cancel]
      _ = ENNReal.ofReal (1 / γ) * ENNReal.ofReal (r ^ (1 / p)) := by
          rw [hR_pow, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h2 : ∫⁻ t in E ∩ Ici R, ENNReal.ofReal (t ^ (γ - 1)) ≤ ENNReal.ofReal (r ^ (1 / p)) := by
    have hpt : ∀ t ∈ E ∩ Ici R, ENNReal.ofReal (t ^ (γ - 1)) ≤
        ENNReal.ofReal (r ^ (1 / p - 1)) * ENNReal.ofReal (t ^ (p * γ - 1)) := by
      intro t ⟨_, htR⟩
      have ht_pos : 0 < t := hR_pos.trans_le htR
      have hexp : (1 - p) * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      have hpow_le : t ^ ((1 - p) * γ) ≤ R ^ ((1 - p) * γ) :=
        Real.rpow_le_rpow_of_nonpos hR_pos htR hexp
      rw [hR_neg] at hpow_le
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc t ^ (γ - 1) = t ^ ((1 - p) * γ + (p * γ - 1)) := by congr 1; ring
        _ = t ^ ((1 - p) * γ) * t ^ (p * γ - 1) := Real.rpow_add ht_pos _ _
        _ ≤ r ^ (1 / p - 1) * t ^ (p * γ - 1) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ht_pos.le _)
    have hm_p : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p * γ - 1))) := by fun_prop
    calc ∫⁻ t in E ∩ Ici R, ENNReal.ofReal (t ^ (γ - 1))
        ≤ ∫⁻ t in E ∩ Ici R, ENNReal.ofReal (r ^ (1 / p - 1)) *
            ENNReal.ofReal (t ^ (p * γ - 1)) :=
          setLIntegral_mono' (hE.inter measurableSet_Ici) hpt
      _ ≤ ∫⁻ t in E, ENNReal.ofReal (r ^ (1 / p - 1)) * ENNReal.ofReal (t ^ (p * γ - 1)) :=
          lintegral_mono_set inter_subset_left
      _ = ENNReal.ofReal (r ^ (1 / p - 1)) * I := lintegral_const_mul _ hm_p
      _ = ENNReal.ofReal (r ^ (1 / p - 1)) * ENNReal.ofReal r := by rw [hr_eq]
      _ = ENNReal.ofReal (r ^ (1 / p)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
          congr 1
          nth_rw 2 [← Real.rpow_one r]
          rw [← Real.rpow_add hr_pos]
          congr 1; ring
  calc ∫⁻ t in E, ENNReal.ofReal (t ^ (γ - 1))
      = (∫⁻ t in E ∩ Ioo 0 R, ENNReal.ofReal (t ^ (γ - 1))) +
          (∫⁻ t in E ∩ Ici R, ENNReal.ofReal (t ^ (γ - 1))) := by
        conv_lhs => rw [hsplit]
        rw [lintegral_union (hE.inter measurableSet_Ici) hdisj]
    _ ≤ ENNReal.ofReal (1 / γ) * ENNReal.ofReal (r ^ (1 / p)) +
          ENNReal.ofReal (r ^ (1 / p)) := add_le_add h1 h2
    _ = ENNReal.ofReal (1 / γ + 1) * ENNReal.ofReal (r ^ (1 / p)) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    _ = ENNReal.ofReal (1 / γ + 1) * I ^ (1 / p) := by
        rw [← hr_eq, ENNReal.ofReal_rpow_of_pos hr_pos]

/-- Real-valued Euclidean power indicator inequality on measurable subsets of `(0, ∞)`. -/
theorem mainLemmaEuclidean_rpow {γ p : ℝ} (hγ : 0 < γ) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 0)
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (p * γ - 1)) E) :
    ∫ t in E, t ^ (γ - 1) ≤ (1 / γ + 1) * (∫ t in E, t ^ (p * γ - 1)) ^ (1 / p) :=
  real_integral_le_of_lintegral_ofReal_le hE (zero_lt_one.trans_le hp) (by positivity)
    (measurable_id.pow_const _) (fun t ht ↦ Real.rpow_nonneg (hE_sub ht).le _)
    (fun t ht ↦ Real.rpow_nonneg (hE_sub ht).le _) hint
    (lintegral_indicator_rpow_le hγ hp hE hE_sub)

/-- Extended nonnegative exponential indicator inequality: for any measurable `E ⊆ ℝ`,
`γ > 0`, and `p ≥ 1`,
`∫⁻ t in E, ofReal (exp (γ * t)) ≤
  ofReal (1 / γ + 1) * (∫⁻ t in E, ofReal (exp (p * γ * t))) ^ (1 / p)`. -/
theorem lintegral_indicator_exp_le {γ p : ℝ} (hγ : 0 < γ) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ t in E, ENNReal.ofReal (Real.exp (γ * t)) ≤
      ENNReal.ofReal (1 / γ + 1) *
        (∫⁻ t in E, ENNReal.ofReal (Real.exp (p * γ * t))) ^ (1 / p) := by
  let E' : Set ℝ := Real.exp '' E
  have hE'_eq : E' = Ioi (0 : ℝ) ∩ Real.log ⁻¹' E := by
    ext u
    simp only [E', mem_image, mem_inter_iff, mem_Ioi, mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos t, by rwa [Real.log_exp]⟩
    · rintro ⟨hu, hlog⟩
      exact ⟨Real.log u, hlog, Real.exp_log hu⟩
  have hE' : MeasurableSet E' := by
    rw [hE'_eq]
    exact measurableSet_Ioi.inter (hE.preimage Real.measurable_log)
  have hE'_sub : E' ⊆ Ioi 0 := fun _ h ↦ by
    rw [hE'_eq] at h
    exact h.1
  have hchg : ∀ c : ℝ,
      ∫⁻ u in E', ENNReal.ofReal (u ^ (c - 1)) =
        ∫⁻ t in E, ENNReal.ofReal (Real.exp (c * t)) :=
    fun c ↦ by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hE
        (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
        (Real.exp_strictMono.monotone.monotoneOn E)]
      refine setLIntegral_congr_fun hE fun t _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos t).le, Real.rpow_def_of_pos (Real.exp_pos t),
        Real.log_exp, ← Real.exp_add]
      congr 2; ring
  simpa only [hchg γ, hchg (p * γ)] using lintegral_indicator_rpow_le hγ hp hE' hE'_sub

/-- Real-valued exponential indicator inequality on measurable subsets of `ℝ`. -/
theorem mainLemmaEuclidean_exp {γ p : ℝ} (hγ : 0 < γ) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (p * γ * t)) E) :
    ∫ t in E, Real.exp (γ * t) ≤
      (1 / γ + 1) * (∫ t in E, Real.exp (p * γ * t)) ^ (1 / p) :=
  real_integral_le_of_lintegral_ofReal_le hE (zero_lt_one.trans_le hp) (by positivity)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le) hint
    (lintegral_indicator_exp_le hγ hp hE)

/-! ### 3. Lemma 6.3: Hyperbolic `sinh/cosh` Indicator Inequality -/

/-- Explicit constant in the hyperbolic `sinh`/`cosh` indicator inequality. -/
def mainLemmaSinhConst (γ a p : ℝ) : ℝ :=
  (Real.cosh 1) ^ γ * (1 / (γ + 1) + 1) *
      (max ((Real.cosh 1) ^ (-(p * γ - a))) (1 ^ (p * γ - a)) *
        max 1 ((Real.cosh 1) ^ (-a))) ^ (1 / p) +
    (1 / γ + 1) *
      (max (1 ^ (p * γ - a)) ((2 / (1 - Real.exp (-2))) ^ (p * γ - a)) *
        max (1 ^ a) (2 ^ a)) ^ (1 / p)

theorem mainLemmaSinhConst_def (γ a p : ℝ) :
    mainLemmaSinhConst γ a p =
      (Real.cosh 1) ^ γ * (1 / (γ + 1) + 1) *
          (max ((Real.cosh 1) ^ (-(p * γ - a))) (1 ^ (p * γ - a)) *
            max 1 ((Real.cosh 1) ^ (-a))) ^ (1 / p) +
        (1 / γ + 1) *
          (max (1 ^ (p * γ - a)) ((2 / (1 - Real.exp (-2))) ^ (p * γ - a)) *
            max (1 ^ a) (2 ^ a)) ^ (1 / p) := by rfl

theorem mainLemmaSinhConst_nonneg {γ a p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    0 ≤ mainLemmaSinhConst γ a p := by
  dsimp only [mainLemmaSinhConst]
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  have hc1 : 0 ≤ Real.cosh 1 := (Real.cosh_pos 1).le
  have h12 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : 0 < 1 - Real.exp (-2 : ℝ) := sub_pos.mpr h12
  positivity

/-- Extended nonnegative hyperbolic `sinh`/`cosh` indicator inequality: for any measurable
`E ⊆ (0, ∞)`, `γ > 0`, `a : ℝ`, and `p ≥ max 1 (1 - a)`,
`∫⁻ t in E, ofReal (sinh t ^ γ) ≤
  C * (∫⁻ t in E, ofReal (sinh t ^ (p * γ - a) * cosh t ^ a)) ^ (1 / p)`. -/
theorem lintegral_indicator_sinh_le {γ a p : ℝ} (hγ : 0 < γ) (hp : max 1 (1 - a) ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 0) :
    ∫⁻ t in E, ENNReal.ofReal (Real.sinh t ^ γ) ≤
      ENNReal.ofReal (mainLemmaSinhConst γ a p) *
        (∫⁻ t in E, ENNReal.ofReal (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a)) ^ (1 / p) := by
  have hp1 : 1 ≤ p := (le_max_left 1 (1 - a)).trans hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hpa : 1 ≤ p + a := by linarith [le_max_right 1 (1 - a)]
  have h12 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : 0 < 1 - Real.exp (-2 : ℝ) := sub_pos.mpr h12
  have hch1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hch1_nn : 0 ≤ Real.cosh 1 := zero_le_one.trans hch1.le
  let K1 : ℝ := max ((Real.cosh 1) ^ (-(p * γ - a))) (1 ^ (p * γ - a)) *
    max 1 ((Real.cosh 1) ^ (-a))
  have hK1_nn : 0 ≤ K1 := by positivity
  let K2 : ℝ := max (1 ^ (p * γ - a)) ((2 / (1 - Real.exp (-2))) ^ (p * γ - a)) *
    max (1 ^ a) (2 ^ a)
  have hK2_nn : 0 ≤ K2 := by positivity
  let I : ℝ≥0∞ := ∫⁻ t in E, ENNReal.ofReal (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a)
  have hm_rhs : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a)) := by fun_prop
  have hpart1 : ∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (Real.sinh t ^ γ) ≤
      ENNReal.ofReal ((Real.cosh 1) ^ γ * (1 / (γ + 1) + 1) * K1 ^ (1 / p)) * I ^ (1 / p) := by
    have hE1 : MeasurableSet (E ∩ Ioo 0 1) := hE.inter measurableSet_Ioo
    have hE1_sub : E ∩ Ioo 0 1 ⊆ Ioi 0 := fun _ h ↦ h.2.1
    have hc_le : ∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (Real.sinh t ^ γ) ≤
        ENNReal.ofReal ((Real.cosh 1) ^ γ) *
          ∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (t ^ ((γ + 1) - 1)) := by
      have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ ((γ + 1) - 1))) := by fun_prop
      rw [← lintegral_const_mul _ hm1]
      refine setLIntegral_mono' hE1 fun t ht ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hch1_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_sub_cancel_right, ← Real.mul_rpow hch1_nn ht.2.1.le]
      exact Real.rpow_le_rpow (Real.sinh_pos_iff.mpr ht.2.1).le
        (sinh_le_cosh_one_mul ht.2.1.le ht.2.2.le) hγ.le
    have hlem := lintegral_indicator_rpow_le (γ := γ + 1) (p := p) (by linarith) hp1 hE1 hE1_sub
    have hrhs1 : ∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (t ^ (p * (γ + 1) - 1)) ≤
        ENNReal.ofReal K1 * I := by
      have hsub_le : ∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (t ^ (p * (γ + 1) - 1)) ≤
          ∫⁻ t in E ∩ Ioo 0 1,
            ENNReal.ofReal K1 * ENNReal.ofReal (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a) := by
        refine setLIntegral_mono' hE1 fun t ht ↦ ?_
        have ht0 : 0 < t := ht.2.1
        have ht1 : t < 1 := ht.2.2
        have hsh0 : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
        have hch0 : 0 < Real.cosh t := Real.cosh_pos t
        have hexp_le : t ^ (p * (γ + 1) - 1) ≤ t ^ (p * γ - a) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith)
        have hlo1 : (Real.cosh 1)⁻¹ * Real.sinh t ≤ t := by
          rw [inv_mul_le_iff₀ (zero_lt_one.trans hch1)]
          exact sinh_le_cosh_one_mul ht0.le ht1.le
        have hhi1 : t ≤ 1 * Real.sinh t := by rw [one_mul]; exact self_le_sinh_of_nonneg ht0.le
        have hb1 := rpow_le_const_mul_rpow_of_bounds ht0 hsh0 (inv_pos.mpr (zero_lt_one.trans hch1))
          one_pos hlo1 hhi1 (s := p * γ - a)
        have hch_inv : ((Real.cosh 1)⁻¹) ^ (p * γ - a) = (Real.cosh 1) ^ (-(p * γ - a)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul hch1_nn]; ring_nf
        rw [hch_inv] at hb1
        have hch_le1 : Real.cosh t ≤ Real.cosh 1 * 1 := by
          rw [mul_one, Real.cosh_le_cosh, abs_of_nonneg ht0.le, abs_of_nonneg zero_le_one]
          exact ht1.le
        have hb2 := rpow_le_const_mul_rpow_of_bounds hch0 one_pos one_pos
          (zero_lt_one.trans hch1) (by rw [mul_one]; exact Real.one_le_cosh t) hch_le1 (s := -a)
        rw [Real.one_rpow, mul_one, Real.rpow_neg hch0.le] at hb2
        have h1_le_ch : 1 ≤ max 1 ((Real.cosh 1) ^ (-a)) * Real.cosh t ^ a := by
          have hpos_ca : 0 < Real.cosh t ^ a := Real.rpow_pos_of_pos hch0 a
          calc (1 : ℝ) = (Real.cosh t ^ a)⁻¹ * Real.cosh t ^ a := (inv_mul_cancel₀ hpos_ca.ne').symm
            _ ≤ max 1 ((Real.cosh 1) ^ (-a)) * Real.cosh t ^ a :=
              mul_le_mul_of_nonneg_right hb2 hpos_ca.le
        rw [← ENNReal.ofReal_mul hK1_nn]
        refine ENNReal.ofReal_le_ofReal (hexp_le.trans ?_)
        calc t ^ (p * γ - a) = t ^ (p * γ - a) * 1 := (mul_one _).symm
          _ ≤ (max ((Real.cosh 1) ^ (-(p * γ - a))) (1 ^ (p * γ - a)) * Real.sinh t ^ (p * γ - a)) *
                (max 1 ((Real.cosh 1) ^ (-a)) * Real.cosh t ^ a) :=
              mul_le_mul hb1 h1_le_ch zero_le_one (by positivity)
          _ = K1 * (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a) := by dsimp [K1]; ring
      refine hsub_le.trans ?_
      rw [lintegral_const_mul _ hm_rhs]
      exact mul_le_mul_right (lintegral_mono_set inter_subset_left) _
    calc ∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (Real.sinh t ^ γ)
        ≤ ENNReal.ofReal ((Real.cosh 1) ^ γ) *
            (ENNReal.ofReal (1 / (γ + 1) + 1) *
              (∫⁻ t in E ∩ Ioo 0 1, ENNReal.ofReal (t ^ (p * (γ + 1) - 1))) ^ (1 / p)) :=
          hc_le.trans (mul_le_mul_right hlem _)
      _ ≤ ENNReal.ofReal ((Real.cosh 1) ^ γ) *
            (ENNReal.ofReal (1 / (γ + 1) + 1) * (ENNReal.ofReal K1 * I) ^ (1 / p)) :=
          mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hrhs1
            (one_div_nonneg.mpr hp_pos.le)) _) _
      _ = ENNReal.ofReal ((Real.cosh 1) ^ γ * (1 / (γ + 1) + 1) * K1 ^ (1 / p)) * I ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
            ENNReal.ofReal_rpow_of_nonneg hK1_nn (one_div_nonneg.mpr hp_pos.le),
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hch1_nn _),
            ← ENNReal.ofReal_mul (by positivity)]
  have hpart2 : ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.sinh t ^ γ) ≤
      ENNReal.ofReal ((1 / γ + 1) * K2 ^ (1 / p)) * I ^ (1 / p) := by
    have hE2 : MeasurableSet (E ∩ Ici 1) := hE.inter measurableSet_Ici
    have hc_le : ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.sinh t ^ γ) ≤
        ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.exp (γ * t)) := by
      refine setLIntegral_mono' hE2 fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 ≤ t := zero_le_one.trans ht.2
      rw [mul_comm γ t, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.sinh_nonneg_iff.mpr ht0) sinh_le_exp hγ.le
    have hlem := lintegral_indicator_exp_le (γ := γ) (p := p) hγ hp1 hE2
    have hrhs2 : ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.exp (p * γ * t)) ≤
        ENNReal.ofReal K2 * I := by
      have hsub_le : ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.exp (p * γ * t)) ≤
          ∫⁻ t in E ∩ Ici 1,
            ENNReal.ofReal K2 * ENNReal.ofReal (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a) := by
        refine setLIntegral_mono' hE2 fun t ht ↦ ?_
        have ht1 : 1 ≤ t := ht.2
        have hsh0 : 0 < Real.sinh t := Real.sinh_pos_iff.mpr (zero_lt_one.trans_le ht1)
        have hch0 : 0 < Real.cosh t := Real.cosh_pos t
        have hexp0 : 0 < Real.exp t := Real.exp_pos t
        have hb1 := rpow_le_const_mul_rpow_of_bounds hexp0 hsh0 one_pos (by positivity)
          (by rw [one_mul]; exact sinh_le_exp)
          (exp_le_sinh_mul_of_one_le ht1) (s := p * γ - a)
        have hb2 := rpow_le_const_mul_rpow_of_bounds hexp0 hch0 one_pos zero_lt_two
          (by rw [one_mul]; exact cosh_le_exp_of_nonneg (zero_le_one.trans ht1))
          exp_le_two_mul_cosh (s := a)
        rw [← ENNReal.ofReal_mul hK2_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp (p * γ * t) = Real.exp ((p * γ - a) * t + a * t) := by ring_nf
          _ = Real.exp t ^ (p * γ - a) * Real.exp t ^ a := by
              rw [Real.exp_add, mul_comm (p * γ - a) t, mul_comm a t, Real.exp_mul, Real.exp_mul]
          _ ≤ (max (1 ^ (p * γ - a)) ((2 / (1 - Real.exp (-2))) ^ (p * γ - a)) *
                  Real.sinh t ^ (p * γ - a)) *
                (max (1 ^ a) (2 ^ a) * Real.cosh t ^ a) :=
              mul_le_mul hb1 hb2 (Real.rpow_nonneg hexp0.le _) (by positivity)
          _ = K2 * (Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a) := by dsimp [K2]; ring
      refine hsub_le.trans ?_
      rw [lintegral_const_mul _ hm_rhs]
      exact mul_le_mul_right (lintegral_mono_set inter_subset_left) _
    calc ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.sinh t ^ γ)
        ≤ ENNReal.ofReal (1 / γ + 1) *
            (∫⁻ t in E ∩ Ici 1, ENNReal.ofReal (Real.exp (p * γ * t))) ^ (1 / p) :=
          hc_le.trans hlem
      _ ≤ ENNReal.ofReal (1 / γ + 1) * (ENNReal.ofReal K2 * I) ^ (1 / p) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hrhs2 (one_div_nonneg.mpr hp_pos.le)) _
      _ = ENNReal.ofReal ((1 / γ + 1) * K2 ^ (1 / p)) * I ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
            ENNReal.ofReal_rpow_of_nonneg hK2_nn (one_div_nonneg.mpr hp_pos.le),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine (lintegral_split_Ioo_Ici hE hE_sub hpart1 hpart2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

/-- Real-valued hyperbolic `sinh`/`cosh` indicator inequality on measurable subsets of `(0, ∞)`. -/
theorem mainLemma_sinh {γ a p : ℝ} (hγ : 0 < γ) (hp : max 1 (1 - a) ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 0)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a) E) :
    ∫ t in E, Real.sinh t ^ γ ≤
      mainLemmaSinhConst γ a p *
        (∫ t in E, Real.sinh t ^ (p * γ - a) * Real.cosh t ^ a) ^ (1 / p) :=
  real_integral_le_of_lintegral_ofReal_le hE
    (zero_lt_one.trans_le ((le_max_left 1 (1 - a)).trans hp))
    (mainLemmaSinhConst_nonneg hγ (zero_lt_one.trans_le ((le_max_left 1 (1 - a)).trans hp)))
    (Real.continuous_sinh.measurable.pow_const γ)
    (fun _ ht ↦ Real.rpow_nonneg (Real.sinh_pos_iff.mpr (hE_sub ht)).le _)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (Real.sinh_pos_iff.mpr (hE_sub ht)).le _)
      (Real.rpow_nonneg (Real.cosh_pos t).le _))
    hint (lintegral_indicator_sinh_le hγ hp hE hE_sub)

/-! ### 4. Lemma 6.4: `(t - 1)`/`t` Indicator Inequalities on `(1, ∞)` -/

/-- Explicit constant in the `(t - 1)`/`t` indicator inequalities on `(1, ∞)`. -/
def mainLemma2Const (γ₁ γ₂ p : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ ((γ₂ - 1) / 2)) * (1 / ((γ₁ + 1) / 2) + 1) *
      (max 1 ((2 : ℝ) ^ (-(p * γ₂ - 1) / 2))) ^ (1 / p) +
    max 1 ((2 : ℝ) ^ (-((γ₁ - 1) / 2))) * (1 / ((γ₁ + γ₂) / 2) + 1) *
      (max ((2 : ℝ) ^ ((p * γ₁ - 1) / 2)) 1) ^ (1 / p)

theorem mainLemma2Const_def (γ₁ γ₂ p : ℝ) :
    mainLemma2Const γ₁ γ₂ p =
      max 1 ((2 : ℝ) ^ ((γ₂ - 1) / 2)) * (1 / ((γ₁ + 1) / 2) + 1) *
          (max 1 ((2 : ℝ) ^ (-(p * γ₂ - 1) / 2))) ^ (1 / p) +
        max 1 ((2 : ℝ) ^ (-((γ₁ - 1) / 2))) * (1 / ((γ₁ + γ₂) / 2) + 1) *
          (max ((2 : ℝ) ^ ((p * γ₁ - 1) / 2)) 1) ^ (1 / p) := by rfl

theorem mainLemma2Const_nonneg {γ₁ γ₂ p : ℝ} (hγ₁ : -1 < γ₁) (hγ : 0 < γ₁ + γ₂)
    (hp : 0 < p) : 0 ≤ mainLemma2Const γ₁ γ₂ p := by
  dsimp only [mainLemma2Const]
  have h1 : 0 < (γ₁ + 1) / 2 := by linarith
  have h2 : 0 < (γ₁ + γ₂) / 2 := by linarith
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  positivity

private lemma lintegral_sub_one_Ioo_1_2 {γ₁ γ₂ p : ℝ} (hγ₁ : -1 < γ₁) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((γ₂ - 1) / 2)) * (1 / ((γ₁ + 1) / 2) + 1) *
        (max 1 ((2 : ℝ) ^ (-(p * γ₂ - 1) / 2))) ^ (1 / p)) *
        (∫⁻ t in E ∩ Ioo 1 2,
          ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2))) ^
          (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hγ₁' : 0 < (γ₁ + 1) / 2 := by linarith
  have hE1 : MeasurableSet (E ∩ Ioo 1 2) := hE.inter measurableSet_Ioo
  let A : ℝ := max 1 ((2 : ℝ) ^ ((γ₂ - 1) / 2))
  let B : ℝ := max 1 ((2 : ℝ) ^ (-(p * γ₂ - 1) / 2))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hlhs_le : ∫⁻ t in E ∩ Ioo 1 2,
      ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal A * ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2)) := by
    have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2))) := by fun_prop
    rw [← lintegral_const_mul _ hm1]
    refine setLIntegral_mono' hE1 fun t ⟨_, ht1, ht2⟩ ↦ ?_
    rw [← ENNReal.ofReal_mul hA_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have ht_pow : t ^ ((γ₂ - 1) / 2) ≤ A := by
      have h := rpow_le_const_mul_rpow_of_bounds ht_pos one_pos one_pos zero_lt_two
        (by rw [one_mul]; exact ht1.le) (by rw [mul_one]; exact ht2.le) (s := (γ₂ - 1) / 2)
      simpa [A] using h
    rw [mul_comm A _]
    exact mul_le_mul_of_nonneg_left ht_pow (Real.rpow_nonneg (sub_nonneg.mpr ht1.le) _)
  let E₁ : Set ℝ := (fun t : ℝ ↦ t - 1) '' (E ∩ Ioo 1 2)
  have hE₁_eq : E₁ = Ioo (0 : ℝ) 1 ∩ (fun u ↦ u + 1) ⁻¹' E := by
    ext u
    simp only [E₁, mem_image, mem_inter_iff, mem_Ioo, mem_preimage]
    constructor
    · rintro ⟨t, ⟨htE, ht1, ht2⟩, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, by simpa [sub_add_cancel] using htE⟩
    · rintro ⟨⟨hu0, hu1⟩, huE⟩
      exact ⟨u + 1, ⟨huE, by linarith, by linarith⟩, by ring⟩
  have hE₁ : MeasurableSet E₁ := by
    rw [hE₁_eq]
    exact measurableSet_Ioo.inter (hE.preimage (measurable_id.add_const 1))
  have hE₁_sub : E₁ ⊆ Ioi 0 := fun u hu ↦ by rw [hE₁_eq] at hu; exact hu.1.1
  have hmono_sub : MonotoneOn (fun t : ℝ ↦ t - 1) (E ∩ Ioo 1 2) :=
    fun _ _ _ _ hle ↦ sub_le_sub_right hle 1
  have hchg1 : ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2)) =
      ∫⁻ u in E₁, ENNReal.ofReal (u ^ ((γ₁ + 1) / 2 - 1)) := by
    have himg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      (f := fun t : ℝ ↦ t - 1) (f' := fun _ ↦ 1) hE1
      (fun t _ ↦ ((hasDerivAt_id t).sub_const 1).hasDerivWithinAt) hmono_sub
      (fun u ↦ ENNReal.ofReal (u ^ ((γ₁ + 1) / 2 - 1)))
    change ∫⁻ u in E₁, ENNReal.ofReal (u ^ ((γ₁ + 1) / 2 - 1)) = _ at himg
    rw [himg]
    refine setLIntegral_congr_fun hE1 fun t _ ↦ ?_
    rw [ENNReal.ofReal_one, one_mul]
    congr 2; ring
  have hchg2 : ∫⁻ u in E₁, ENNReal.ofReal (u ^ (p * ((γ₁ + 1) / 2) - 1)) =
      ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1)) := by
    have himg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      (f := fun t : ℝ ↦ t - 1) (f' := fun _ ↦ 1) hE1
      (fun t _ ↦ ((hasDerivAt_id t).sub_const 1).hasDerivWithinAt) hmono_sub
      (fun u ↦ ENNReal.ofReal (u ^ (p * ((γ₁ + 1) / 2) - 1)))
    change ∫⁻ u in E₁, ENNReal.ofReal (u ^ (p * ((γ₁ + 1) / 2) - 1)) = _ at himg
    rw [himg]
    refine setLIntegral_congr_fun hE1 fun t _ ↦ ?_
    rw [ENNReal.ofReal_one, one_mul]
    congr 2; ring
  have hlem := lintegral_indicator_rpow_le (γ := (γ₁ + 1) / 2) (p := p) hγ₁' hp hE₁ hE₁_sub
  rw [← hchg1, hchg2] at hlem
  have hrhs_le : ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1)) ≤
      ENNReal.ofReal B *
        ∫⁻ t in E ∩ Ioo 1 2,
          ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2)) := by
    have hm2 : Measurable (fun t : ℝ ↦
        ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2))) := by fun_prop
    rw [← lintegral_const_mul _ hm2]
    refine setLIntegral_mono' hE1 fun t ⟨_, ht1, ht2⟩ ↦ ?_
    rw [← ENNReal.ofReal_mul hB_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hpow_neg := rpow_le_const_mul_rpow_of_bounds ht_pos one_pos one_pos zero_lt_two
      (by rw [one_mul]; exact ht1.le) (by rw [mul_one]; exact ht2.le) (s := -((p * γ₂ - 1) / 2))
    rw [Real.one_rpow, mul_one, Real.rpow_neg ht_pos.le] at hpow_neg
    have hpos_t : 0 < t ^ ((p * γ₂ - 1) / 2) := Real.rpow_pos_of_pos ht_pos _
    have h1_le : 1 ≤ B * t ^ ((p * γ₂ - 1) / 2) := by
      have hB_eq : B = max 1 ((2 : ℝ) ^ (-((p * γ₂ - 1) / 2))) := by dsimp [B]; ring_nf
      rw [hB_eq]
      calc (1 : ℝ) = (t ^ ((p * γ₂ - 1) / 2))⁻¹ * t ^ ((p * γ₂ - 1) / 2) :=
            (inv_mul_cancel₀ hpos_t.ne').symm
        _ ≤ max 1 ((2 : ℝ) ^ (-((p * γ₂ - 1) / 2))) * t ^ ((p * γ₂ - 1) / 2) :=
            mul_le_mul_of_nonneg_right hpow_neg hpos_t.le
    calc (t - 1) ^ (p * (γ₁ + 1) / 2 - 1) = (t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * 1 := (mul_one _).symm
      _ ≤ (t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * (B * t ^ ((p * γ₂ - 1) / 2)) :=
          mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg (sub_nonneg.mpr ht1.le) _)
      _ = B * ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2)) := by ring
  calc ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2))
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (1 / ((γ₁ + 1) / 2) + 1) *
          (∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1))) ^ (1 / p)) :=
        hlhs_le.trans (mul_le_mul_right hlem _)
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (1 / ((γ₁ + 1) / 2) + 1) *
          (ENNReal.ofReal B * ∫⁻ t in E ∩ Ioo 1 2,
            ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2))) ^
            (1 / p)) :=
        mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hrhs_le
          (one_div_nonneg.mpr hp_pos.le)) _) _
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ENNReal.ofReal_rpow_of_nonneg hB_nn (one_div_nonneg.mpr hp_pos.le), ← mul_assoc,
          ← mul_assoc, ← ENNReal.ofReal_mul hA_nn, ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_sub_one_Ici_2 {γ₁ γ₂ p : ℝ} (hγ : 0 < γ₁ + γ₂) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-((γ₁ - 1) / 2))) *
        (1 / ((γ₁ + γ₂) / 2) + 1) * (max ((2 : ℝ) ^ ((p * γ₁ - 1) / 2)) 1) ^ (1 / p)) *
        (∫⁻ t in E ∩ Ici 2,
          ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2))) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hγ' : 0 < (γ₁ + γ₂) / 2 := by linarith
  have hE2 : MeasurableSet (E ∩ Ici 2) := hE.inter measurableSet_Ici
  have hE2_sub : E ∩ Ici 2 ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le (by norm_num) h.2
  let A : ℝ := max 1 ((2 : ℝ) ^ (-((γ₁ - 1) / 2)))
  let B : ℝ := max ((2 : ℝ) ^ ((p * γ₁ - 1) / 2)) 1
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hlhs_le : ∫⁻ t in E ∩ Ici 2,
      ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal A * ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal (t ^ ((γ₁ + γ₂) / 2 - 1)) := by
    have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ ((γ₁ + γ₂) / 2 - 1))) := by fun_prop
    rw [← lintegral_const_mul _ hm1]
    refine setLIntegral_mono' hE2 fun t ⟨_, (ht2 : 2 ≤ t)⟩ ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht2
    have htm1 : 0 < t - 1 := by linarith
    have hb := rpow_le_const_mul_rpow_of_bounds htm1 ht0 (by norm_num : (0 : ℝ) < 1 / 2) one_pos
      (by linarith) (by linarith) (s := (γ₁ - 1) / 2)
    have h2inv : ((1 / 2 : ℝ)) ^ ((γ₁ - 1) / 2) = (2 : ℝ) ^ (-((γ₁ - 1) / 2)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two]; ring_nf
    rw [h2inv, Real.one_rpow, max_comm] at hb
    rw [← ENNReal.ofReal_mul hA_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)
        ≤ (A * t ^ ((γ₁ - 1) / 2)) * t ^ ((γ₂ - 1) / 2) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht0.le _)
      _ = A * (t ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) := by ring
      _ = A * t ^ ((γ₁ + γ₂) / 2 - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  have hlem := lintegral_indicator_rpow_le (γ := (γ₁ + γ₂) / 2) (p := p) hγ' hp hE2 hE2_sub
  have hrhs_le : ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal (t ^ (p * ((γ₁ + γ₂) / 2) - 1)) ≤
      ENNReal.ofReal B *
        ∫⁻ t in E ∩ Ici 2,
          ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2)) := by
    have hm2 : Measurable (fun t : ℝ ↦
        ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2))) := by fun_prop
    rw [← lintegral_const_mul _ hm2]
    refine setLIntegral_mono' hE2 fun t ⟨_, (ht2 : 2 ≤ t)⟩ ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht2
    have htm1 : 0 < t - 1 := by linarith
    have hb := rpow_le_const_mul_rpow_of_bounds ht0 htm1 one_pos zero_lt_two
      (by linarith) (by linarith) (s := (p * γ₁ - 1) / 2)
    rw [Real.one_rpow, max_comm] at hb
    rw [← ENNReal.ofReal_mul hB_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc t ^ (p * ((γ₁ + γ₂) / 2) - 1) = t ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
      _ ≤ (B * (t - 1) ^ ((p * γ₁ - 1) / 2)) * t ^ ((p * γ₂ - 1) / 2) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht0.le _)
      _ = B * ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2)) := by ring
  calc ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2))
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (1 / ((γ₁ + γ₂) / 2) + 1) *
          (∫⁻ t in E ∩ Ici 2, ENNReal.ofReal (t ^ (p * ((γ₁ + γ₂) / 2) - 1))) ^ (1 / p)) :=
        hlhs_le.trans (mul_le_mul_right hlem _)
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (1 / ((γ₁ + γ₂) / 2) + 1) *
          (ENNReal.ofReal B * ∫⁻ t in E ∩ Ici 2,
            ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2))) ^ (1 / p)) :=
        mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hrhs_le
          (one_div_nonneg.mpr hp_pos.le)) _) _
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ENNReal.ofReal_rpow_of_nonneg hB_nn (one_div_nonneg.mpr hp_pos.le),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA_nn,
          ← ENNReal.ofReal_mul (by positivity)]

/-- `ℝ≥0∞` `(t - 1)`/`t` indicator inequality with shifted exponent `p(γ₁ + 1)/2 - 1`. -/
theorem lintegral_indicator_sub_one_rpow_le_succ {γ₁ γ₂ p : ℝ} (hγ₁ : -1 < γ₁)
    (hγ : 0 < γ₁ + γ₂) (hp : 1 ≤ p) {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 1) :
    ∫⁻ t in E, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (mainLemma2Const γ₁ γ₂ p) *
        (∫⁻ t in E, ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2))) ^
          (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1_pos : 0 < (γ₁ + 1) / 2 := by linarith
  have h2_pos : 0 < (γ₁ + γ₂) / 2 := by linarith
  let I := ∫⁻ t in E, ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2))
  have h1 : ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((γ₂ - 1) / 2)) * (1 / ((γ₁ + 1) / 2) + 1) *
        (max 1 ((2 : ℝ) ^ (-(p * γ₂ - 1) / 2))) ^ (1 / p)) * I ^ (1 / p) :=
    (lintegral_sub_one_Ioo_1_2 hγ₁ hp hE).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_set inter_subset_left)
        (one_div_nonneg.mpr hp_pos.le)) _)
  have hmono_exp : ∫⁻ t in E ∩ Ici 2,
        ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2)) ≤ I := by
    refine (setLIntegral_mono' (hE.inter measurableSet_Ici) fun t ⟨_, (ht2 : 2 ≤ t)⟩ ↦ ?_).trans
      (lintegral_mono_set inter_subset_left)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith) _))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-((γ₁ - 1) / 2))) *
        (1 / ((γ₁ + γ₂) / 2) + 1) * (max ((2 : ℝ) ^ ((p * γ₁ - 1) / 2)) 1) ^ (1 / p)) *
        I ^ (1 / p) :=
    (lintegral_sub_one_Ici_2 hγ hp hE).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow hmono_exp (one_div_nonneg.mpr hp_pos.le)) _)
  refine (lintegral_split_Ioo_Ici hE hE_sub h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

/-- Real-valued `(t - 1)`/`t` indicator inequality with shifted exponent `p(γ₁ + 1)/2 - 1`. -/
theorem mainLemma2_eq1 {γ₁ γ₂ p : ℝ} (hγ₁ : -1 < γ₁) (hγ : 0 < γ₁ + γ₂) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 1)
    (hint : IntegrableOn
      (fun t : ℝ ↦ (t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2)) E) :
    ∫ t in E, (t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2) ≤
      mainLemma2Const γ₁ γ₂ p *
        (∫ t in E, (t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2)) ^ (1 / p) :=
  real_integral_le_of_lintegral_ofReal_le hE (zero_lt_one.trans_le hp)
    (mainLemma2Const_nonneg hγ₁ hγ (zero_lt_one.trans_le hp)) (by fun_prop)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _))
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _))
    hint (lintegral_indicator_sub_one_rpow_le_succ hγ₁ hγ hp hE hE_sub)

/-- `ℝ≥0∞` `(t - 1)`/`t` indicator inequality with unshifted exponent `(pγ₁ - 1)/2`. -/
theorem lintegral_indicator_sub_one_rpow_le {γ₁ γ₂ p : ℝ} (hγ₁ : -1 < γ₁)
    (hγ : 0 < γ₁ + γ₂) (hp : 1 ≤ p) {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 1) :
    ∫⁻ t in E, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (mainLemma2Const γ₁ γ₂ p) *
        (∫⁻ t in E, ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2))) ^
          (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1_pos : 0 < (γ₁ + 1) / 2 := by linarith
  have h2_pos : 0 < (γ₁ + γ₂) / 2 := by linarith
  let I := ∫⁻ t in E, ENNReal.ofReal ((t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2))
  have hmono_exp : ∫⁻ t in E ∩ Ioo 1 2,
        ENNReal.ofReal ((t - 1) ^ (p * (γ₁ + 1) / 2 - 1) * t ^ ((p * γ₂ - 1) / 2)) ≤ I := by
    refine (setLIntegral_mono' (hE.inter measurableSet_Ioo) fun t ⟨_, ht1, ht2⟩ ↦ ?_).trans
      (lintegral_mono_set inter_subset_left)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith) _))
    exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
  have h1 : ∫⁻ t in E ∩ Ioo 1 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((γ₂ - 1) / 2)) * (1 / ((γ₁ + 1) / 2) + 1) *
        (max 1 ((2 : ℝ) ^ (-(p * γ₂ - 1) / 2))) ^ (1 / p)) * I ^ (1 / p) :=
    (lintegral_sub_one_Ioo_1_2 hγ₁ hp hE).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow hmono_exp (one_div_nonneg.mpr hp_pos.le)) _)
  have h2 : ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal ((t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2)) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-((γ₁ - 1) / 2))) *
        (1 / ((γ₁ + γ₂) / 2) + 1) * (max ((2 : ℝ) ^ ((p * γ₁ - 1) / 2)) 1) ^ (1 / p)) *
        I ^ (1 / p) :=
    (lintegral_sub_one_Ici_2 hγ hp hE).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_set inter_subset_left)
        (one_div_nonneg.mpr hp_pos.le)) _)
  refine (lintegral_split_Ioo_Ici hE hE_sub h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

/-- Real-valued `(t - 1)`/`t` indicator inequality with unshifted exponent `(pγ₁ - 1)/2`. -/
theorem mainLemma2_eq2 {γ₁ γ₂ p : ℝ} (hγ₁ : -1 < γ₁) (hγ : 0 < γ₁ + γ₂) (hp : 1 ≤ p)
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioi 1)
    (hint : IntegrableOn
      (fun t : ℝ ↦ (t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2)) E) :
    ∫ t in E, (t - 1) ^ ((γ₁ - 1) / 2) * t ^ ((γ₂ - 1) / 2) ≤
      mainLemma2Const γ₁ γ₂ p *
        (∫ t in E, (t - 1) ^ ((p * γ₁ - 1) / 2) * t ^ ((p * γ₂ - 1) / 2)) ^ (1 / p) :=
  real_integral_le_of_lintegral_ofReal_le hE (zero_lt_one.trans_le hp)
    (mainLemma2Const_nonneg hγ₁ hγ (zero_lt_one.trans_le hp)) (by fun_prop)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _))
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp (hE_sub ht)]) _))
    hint (lintegral_indicator_sub_one_rpow_le hγ₁ hγ hp hE hE_sub)

/-! ### 5. Radial Pushforward Measure and `L^{p,1} → L^∞` Restricted Weak-Type Upgrade -/

/-- One-dimensional radial weight density in `t = cosh d(0, x) ∈ (1, ∞)` corresponding to
`hypWeightMeasure m μ₁ μ₂`. -/
def radialCoshWeightMeasure (m : ℕ) (μ₁ μ₂ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (1 : ℝ))).withDensity
    (fun t ↦ ENNReal.ofReal
      (sphereArea (m + 1) * (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂))

theorem radialCoshWeightMeasure_def (m : ℕ) (μ₁ μ₂ : ℝ) :
    radialCoshWeightMeasure m μ₁ μ₂ =
      (volume.restrict (Ioi (1 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal
          (sphereArea (m + 1) * (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) := by rfl

private lemma measurable_radialCoshDensity (m : ℕ) (μ₁ μ₂ : ℝ) :
    Measurable (fun t : ℝ ↦
      ENNReal.ofReal
        (sphereArea (m + 1) * (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) :=
  ((measurable_const.mul (((continuous_id.pow 2).sub continuous_const).measurable.pow_const _)).mul
    (measurable_id.pow_const _)).ennreal_ofReal

private lemma measurable_cosh_hypDist_origin (m : ℕ) :
    Measurable (fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) := by
  simp_rw [hypDist_hypOrigin]
  exact Real.continuous_cosh.measurable.comp
    (Real.continuous_arsinh.measurable.comp WithMetric.continuous_ofWithMetric.norm.measurable)

theorem lintegral_radialCoshWeightMeasure {m : ℕ} (μ₁ μ₂ : ℝ) {F₀ : ℝ → ℝ≥0∞}
    (hF₀ : Measurable F₀) :
    ∫⁻ t, F₀ t ∂radialCoshWeightMeasure m μ₁ μ₂ =
      ENNReal.ofReal (sphereArea (m + 1)) *
        ∫⁻ t in Ioi (1 : ℝ),
          F₀ t * ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) := by
  rw [radialCoshWeightMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀' (measurable_radialCoshDensity m μ₁ μ₂).aemeasurable
      hF₀.aemeasurable]
  have hm : Measurable (fun t : ℝ ↦
      F₀ t * ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) :=
    hF₀.mul (((((continuous_id.pow 2).sub continuous_const).measurable.pow_const _).mul
      (measurable_id.pow_const _)).ennreal_ofReal)
  rw [← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hnn : 0 ≤ (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ :=
    mul_nonneg (Real.rpow_nonneg ht2.le _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  rw [Pi.mul_apply, mul_assoc (sphereArea (m + 1)), ENNReal.ofReal_mul (sphereArea_nonneg _)]
  ring

/-- Pushing `hypWeightMeasure m μ₁ μ₂` forward along `x ↦ cosh d(0, x)` yields
`radialCoshWeightMeasure m μ₁ μ₂`. -/
theorem measurePreserving_cosh_hypDist_hypWeightMeasure (m : ℕ) (μ₁ μ₂ : ℝ) :
    MeasurePreserving (fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x))
      (hypWeightMeasure m μ₁ μ₂) (radialCoshWeightMeasure m μ₁ μ₂) where
  measurable := measurable_cosh_hypDist_origin m
  map_eq := by
    ext s hs
    rw [Measure.map_apply (measurable_cosh_hypDist_origin m) hs]
    have hlin := lintegral_hypWeightMeasure_radialHypOf (m := m) μ₁ μ₂
      (F₀ := s.indicator 1) (measurable_const.indicator hs)
    have hrad := lintegral_radialCoshWeightMeasure (m := m) μ₁ μ₂
      (F₀ := s.indicator 1) (measurable_const.indicator hs)
    have hlhs : ∫⁻ x, radialHypOf m (s.indicator 1) x ∂hypWeightMeasure m μ₁ μ₂ =
        hypWeightMeasure m μ₁ μ₂
          ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' s) := by
      have heq : radialHypOf m (s.indicator (1 : ℝ → ℝ≥0∞)) =
          ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' s).indicator 1 := by
        ext x; by_cases hx : Real.cosh (hypDist (hypOrigin m) x) ∈ s <;> simp [hx]
      rw [heq, lintegral_indicator_one (hs.preimage (measurable_cosh_hypDist_origin m))]
    have hrhs : ∫⁻ t, s.indicator (1 : ℝ → ℝ≥0∞) t ∂radialCoshWeightMeasure m μ₁ μ₂ =
        radialCoshWeightMeasure m μ₁ μ₂ s := lintegral_indicator_one hs
    rw [hlhs] at hlin
    rw [hrhs] at hrad
    exact hlin.trans hrad.symm

private lemma radialCoshWeightMeasure_null_iff_volume {m : ℕ} {μ₁ μ₂ : ℝ} {N : Set ℝ}
    (hN : MeasurableSet N) (hN_sub : N ⊆ Ioi 1) :
    radialCoshWeightMeasure m μ₁ μ₂ N = 0 ↔ volume N = 0 := by
  have hI : radialCoshWeightMeasure m μ₁ μ₂ N =
      ENNReal.ofReal (sphereArea (m + 1)) * ∫⁻ t in N,
        ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) := by
    have hN_ind : Measurable (N.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hN
    rw [← lintegral_indicator_one hN, lintegral_radialCoshWeightMeasure μ₁ μ₂ hN_ind]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hN]
    refine lintegral_congr fun t ↦ ?_
    by_cases htN : t ∈ N
    · simp [htN, hN_sub htN]
    · simp [htN]
  rw [hI, mul_eq_zero]
  have hs_pos : ENNReal.ofReal (sphereArea (m + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sphereArea_pos (Nat.le_add_left 1 m))).ne'
  simp only [hs_pos, false_or]
  constructor
  · intro hzero
    rw [lintegral_eq_zero_iff' (by fun_prop : Measurable fun t : ℝ ↦
        ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)).aemeasurable]
      at hzero
    have hsub : N ⊆
        {t | ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) ≠ 0} :=
      fun t ht ↦ (ENNReal.ofReal_pos.mpr (by
        have ht1 : 1 < t := hN_sub ht
        exact mul_pos (Real.rpow_pos_of_pos (by nlinarith) _)
          (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) _))).ne'
    have hae' : ∀ᵐ t ∂volume.restrict N, False :=
      (ae_restrict_mem hN).mp (hzero.mono fun t ht0 htN ↦ hsub htN ht0)
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae'
  · intro h0
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]

private lemma ae_zero_distOriginXiK_xiKMeasure {m k : ℕ} (hk : k ≤ m) :
    ∀ᵐ ξ ∂xiKMeasure m k hk, 0 < distOriginXiK ξ := by
  have hmeas : MeasurableSet {ξ : XiK m k | distOriginXiK ξ = 0} :=
    (isClosed_eq (continuous_distOriginXiK m k) continuous_const).measurableSet
  have h0 : xiKMeasure m k hk {ξ : XiK m k | distOriginXiK ξ = 0} = 0 := by
    have h_ind : Measurable
        ({ξ : XiK m k | distOriginXiK ξ = 0}.indicator (1 : XiK m k → ℝ≥0∞)) :=
      measurable_const.indicator hmeas
    have hl := lintegral_xiKMeasure m k hk h_ind
    rw [lintegral_indicator_one hmeas] at hl
    rw [hl]
    have hzero : ∀ Q, ∫⁻ θ in Ioi (0 : ℝ),
        ({ξ : XiK m k | distOriginXiK ξ = 0}.indicator (1 : XiK m k → ℝ≥0∞)
          (orthActXiK Q (stdXiKAt m k hk θ))) *
          ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) = 0 := fun Q ↦ by
      have heq : ∀ θ ∈ Ioi (0 : ℝ),
          ({ξ : XiK m k | distOriginXiK ξ = 0}.indicator (1 : XiK m k → ℝ≥0∞)
            (orthActXiK Q (stdXiKAt m k hk θ))) *
            ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) = 0 :=
        fun θ (hθ : 0 < θ) ↦ by
          have hnot : orthActXiK Q (stdXiKAt m k hk θ) ∉
              {ξ : XiK m k | distOriginXiK ξ = 0} := by
            simp only [Set.mem_ofPred_eq, distOriginXiK_orthActXiK,
              distOriginXiK_stdXiKAt m k hk hθ.le]
            exact hθ.ne'
          rw [Set.indicator_of_notMem hnot, zero_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_zero]
    simp_rw [hzero, lintegral_zero, mul_zero]
  rw [ae_iff]
  convert h0 using 2
  ext ξ
  simp [not_lt, le_antisymm_iff, distOriginXiK_nonneg]

private lemma xiKSubmanifoldMeasure_preimage_cosh_null {m k : ℕ} (hk1 : 1 ≤ k) (ξ : XiK m k)
    {N : Set ℝ} (hN : MeasurableSet N) (hN_vol : volume N = 0) :
    xiKSubmanifoldMeasure hk1 ξ
      {x : HypSpace m | Real.cosh (hypDist (hypOrigin m) x) ∈ N} = 0 := by
  have hpre : MeasurableSet {x : HypSpace m | Real.cosh (hypDist (hypOrigin m) x) ∈ N} :=
    hN.preimage (measurable_cosh_hypDist_origin m)
  rw [← lintegral_indicator_one hpre]
  have heq : {x : HypSpace m | Real.cosh (hypDist (hypOrigin m) x) ∈ N}.indicator
      (1 : HypSpace m → ℝ≥0∞) = radialHypOf m (N.indicator (fun _ ↦ 1)) := by
    ext x; by_cases hx : Real.cosh (hypDist (hypOrigin m) x) ∈ N <;> simp [hx]
  rw [heq, ← eWeightedKPlaneTransform_natCast_self hk1 _ ξ,
    eWeightedKPlaneTransform_radialHypOf hk1 (k : ℝ) (measurable_const.indicator hN) ξ]
  have hae : (fun t ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
      ENNReal.ofReal ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ ((k : ℝ) / 2 - 1))) =ᵐ[volume]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [compl_mem_ae_iff.mpr hN_vol] with t ht
    simp [show t ∉ N from ht]
  rw [lintegral_congr_ae (ae_restrict_of_ae hae), lintegral_zero, mul_zero]

private lemma exists_stronglyMeasurable_radialProfile_ae_eq {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (μ₁ μ₂ : ℝ) {f₀ : ℝ → E}
    (hf : AEStronglyMeasurable (radialHypOf m f₀) (hypWeightMeasure m μ₁ μ₂)) :
    ∃ g₀ : ℝ → E, StronglyMeasurable g₀ ∧
      ∃ N : Set ℝ, MeasurableSet N ∧ N ⊆ Ioi 1 ∧ volume N = 0 ∧
        ∀ t ∈ Ioi 1, t ∉ N → f₀ t = g₀ t := by
  obtain ⟨f', hf'_sm, hf'_ae⟩ := hf
  obtain ⟨M, hNM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf'_ae)
  have hpol : ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω)) *
          M.indicator 1 (hypPolarOrigin r ω)) * ENNReal.ofReal (Real.sinh r ^ m))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere = 0 := by
    have hF_meas : Measurable (fun x : HypSpace m ↦
        ENNReal.ofReal (hypWeight m μ₁ μ₂ x) * M.indicator 1 x) :=
      (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.mul (measurable_const.indicator hM_meas)
    have hl := lintegral_hypSpace_polar (hypOrigin m) hF_meas
    simp_rw [hypPolarAt_hypOrigin] at hl
    rw [← hl]
    have hlin : ∫⁻ x, ENNReal.ofReal (hypWeight m μ₁ μ₂ x) * M.indicator 1 x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = hypWeightMeasure m μ₁ μ₂ M := by
      rw [hypWeightMeasure_def, ← lintegral_indicator_one hM_meas]
      symm
      exact lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.aemeasurable
        (measurable_const.indicator hM_meas).aemeasurable
    rw [hlin, hM_zero]
  have hjoint_meas :
      Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
        (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin p.2 p.1)) *
            M.indicator 1 (hypPolarOrigin p.2 p.1)) *
          ENNReal.ofReal (Real.sinh p.2 ^ m)) := by
    have hcont :
        Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
          hypPolarOrigin p.2 p.1) := by
      simp_rw [← hypPolarAt_hypOrigin]
      exact (contMDiff_hypPolarAt (hypOrigin m)).continuous.comp
        (continuous_snd.prodMk continuous_fst)
    exact (((measurable_hypWeight m μ₁ μ₂).comp hcont.measurable).ennreal_ofReal.mul
      ((measurable_const.indicator hM_meas).comp hcont.measurable)).mul
      ((Real.continuous_sinh.pow m).measurable.comp measurable_snd).ennreal_ofReal
  have hae_ω : ∀ᵐ ω ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere,
      (∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω)) *
          M.indicator 1 (hypPolarOrigin r ω)) * ENNReal.ofReal (Real.sinh r ^ m)) = 0 :=
    (lintegral_eq_zero_iff (hjoint_meas.lintegral_prod_right')).mp hpol
  have hS_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ := by
    rw [← ofReal_sphereArea (m + 1)]
    exact ENNReal.ofReal_pos.mpr (sphereArea_pos (Nat.le_add_left 1 m))
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀)) *
          M.indicator 1 (hypPolarOrigin r ω₀)) * ENNReal.ofReal (Real.sinh r ^ m)) = 0 := by
    by_contra! hne
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ = 0 := by
      rw [← compl_empty]
      exact ae_iff.mp (hae_ω.mono fun ω h0 ↦ hne ω h0)
    exact hS_pos.ne' hnull
  have hmeas_r : Measurable (fun r : ℝ ↦
      (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀)) *
        M.indicator 1 (hypPolarOrigin r ω₀)) * ENNReal.ofReal (Real.sinh r ^ m)) :=
    hjoint_meas.comp (measurable_const.prodMk measurable_id)
  have hae_r := (lintegral_eq_zero_iff' hmeas_r.aemeasurable).mp hω₀
  have hc_r : Continuous (fun r : ℝ ↦ hypPolarOrigin r ω₀) := by
    simp_rw [← hypPolarAt_hypOrigin]
    exact (contMDiff_hypPolarAt (hypOrigin m)).continuous.comp
      (continuous_id.prodMk continuous_const)
  let N_r : Set ℝ := Ioi 0 ∩ {r : ℝ | hypPolarOrigin r ω₀ ∈ M}
  have hN_r_meas : MeasurableSet N_r := measurableSet_Ioi.inter (hM_meas.preimage hc_r.measurable)
  have hr_null : volume N_r = 0 := by
    have hae_sub : ∀ᵐ r ∂volume.restrict N_r, False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_r,
        ae_restrict_mem hN_r_meas] with r hr0 ⟨hr_pos, hrM⟩
      have hw_pos : 0 < hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀) := by
        rw [hypWeight_def, hypDist_hypOrigin_hypPolarOrigin (le_of_lt hr_pos) ω₀]
        exact mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hr_pos) _)
          (Real.rpow_pos_of_pos (Real.cosh_pos r) _)
      have hs_pos : 0 < Real.sinh r ^ m := pow_pos (Real.sinh_pos_iff.mpr hr_pos) m
      have hrM' : hypPolarOrigin r ω₀ ∈ M := hrM
      have hpos : 0 < (ENNReal.ofReal (hypWeight m μ₁ μ₂ (hypPolarOrigin r ω₀)) *
          M.indicator 1 (hypPolarOrigin r ω₀)) * ENNReal.ofReal (Real.sinh r ^ m) := by
        rw [indicator_of_mem hrM', Pi.one_apply, mul_one]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw_pos).ne'
          (ENNReal.ofReal_pos.mpr hs_pos).ne'
      exact hpos.ne' hr0
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_sub
  let N : Set ℝ := Real.cosh '' N_r
  have hN_eq : N = Ioi 1 ∩ Real.arcosh ⁻¹' N_r := by
    ext t
    simp only [N, N_r, mem_image, mem_inter_iff, mem_Ioi, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hr0, hrM⟩, rfl⟩
      have ht1 : 1 < Real.cosh r := by
        rw [← Real.cosh_zero]
        exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr0.le) hr0
      refine ⟨ht1, ?_⟩
      rw [Real.arcosh_cosh hr0.le]
      exact ⟨hr0, hrM⟩
    · rintro ⟨ht1, hr0, hrM⟩
      exact ⟨Real.arcosh t, ⟨hr0, hrM⟩, Real.cosh_arcosh ht1.le⟩
  have har : Measurable Real.arcosh := by
    rw [show Real.arcosh = fun x ↦ Real.log (x + Real.sqrt (x ^ 2 - 1)) from funext fun _ ↦ rfl]
    exact Real.measurable_log.comp
      (measurable_id.add
        (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const)))
  have hN_meas : MeasurableSet N := by
    rw [hN_eq]; exact measurableSet_Ioi.inter (hN_r_meas.preimage har)
  have hN_sub : N ⊆ Ioi 1 := fun _ ht ↦ by rw [hN_eq] at ht; exact ht.1
  have hN_vol : volume N = 0 := by
    rw [← setLIntegral_one]
    have heq : (∫⁻ _ in N, (1 : ℝ≥0∞)) =
        ∫⁻ r in N_r, ENNReal.ofReal (Real.sinh r) * (fun _ ↦ (1 : ℝ≥0∞)) (Real.cosh r) := by
      rw [show N = Real.cosh '' N_r from rfl,
        lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hN_r_meas
          (fun r _ ↦ (Real.hasDerivAt_cosh r).hasDerivWithinAt)
          (Real.cosh_strictMonoOn.monotoneOn.mono fun r hr ↦ Set.mem_Ici.mpr hr.1.le)
          (fun _ ↦ (1 : ℝ≥0∞))]
    rw [heq, Measure.restrict_eq_zero.mpr hr_null, lintegral_zero_measure]
  let g₀ : ℝ → E := (Ioi (1 : ℝ)).indicator (fun t ↦ f' (hypPolarOrigin (Real.arcosh t) ω₀))
  have hg₀_sm : StronglyMeasurable g₀ :=
    (hf'_sm.comp_measurable (hc_r.measurable.comp har)).indicator measurableSet_Ioi
  refine ⟨g₀, hg₀_sm, N, hN_meas, hN_sub, hN_vol, fun t ht1 htN ↦ ?_⟩
  have hnot_mem : hypPolarOrigin (Real.arcosh t) ω₀ ∉ M := fun hmem ↦
    htN (by rw [hN_eq]; exact ⟨ht1, Real.arcosh_pos ht1, hmem⟩)
  have heq_f : radialHypOf m f₀ (hypPolarOrigin (Real.arcosh t) ω₀) =
      f' (hypPolarOrigin (Real.arcosh t) ω₀) := by
    by_contra hne; exact hnot_mem (hNM hne)
  rw [radialHypOf_hypPolarOrigin, Real.cosh_arcosh (le_of_lt ht1)] at heq_f
  simpa [g₀, ht1] using heq_f

private def radialRWTExact (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    (G : ℝ → ℝ≥0∞) (ξ : XiK m k) : ℝ≥0∞ :=
  ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ) *
    eWeightedKPlaneTransform hk1 α (radialHypOf m G) ξ

private def radialRWTEnv (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    (G : ℝ → ℝ≥0∞) (ξ : XiK m k) : ℝ≥0∞ :=
  ⨅ (H : ℝ → ℝ≥0∞) (_ : Measurable H) (_ : G ≤ H), radialRWTExact m k hk1 α ν₁ ν₂ H ξ

private lemma radialRWTExact_mono (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    {G₁ G₂ : ℝ → ℝ≥0∞} (hG : G₁ ≤ G₂) :
    radialRWTExact m k hk1 α ν₁ ν₂ G₁ ≤ radialRWTExact m k hk1 α ν₁ ν₂ G₂ := fun ξ ↦ by
  rw [radialRWTExact, radialRWTExact, eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
  refine mul_le_mul_right (lintegral_mono fun x ↦ mul_le_mul_left ?_ _) _
  rw [radialHypOf_apply, radialHypOf_apply]
  exact hG _

private lemma radialRWTExact_const_mul (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    (c : ℝ≥0∞) {H : ℝ → ℝ≥0∞} (hH : Measurable H) (ξ : XiK m k) :
    radialRWTExact m k hk1 α ν₁ ν₂ (fun t ↦ c * H t) ξ =
      c * radialRWTExact m k hk1 α ν₁ ν₂ H ξ := by
  rw [radialRWTExact, radialRWTExact, eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
  have hm : Measurable (fun x : HypSpace m ↦
      radialHypOf m H x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) := by
    have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
      simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
    exact (measurable_radialHypOf m hH).mul
      (((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _).ennreal_ofReal)
  have heq : (fun x : HypSpace m ↦
      radialHypOf m (fun t ↦ c * H t) x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) =
      fun x ↦ c * (radialHypOf m H x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) := by
    ext x; simp [radialHypOf_apply, mul_assoc]
  rw [heq, lintegral_const_mul _ hm]
  ring

private lemma radialRWTEnv_eq_exact (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    radialRWTEnv m k hk1 α ν₁ ν₂ G = radialRWTExact m k hk1 α ν₁ ν₂ G := by
  ext ξ
  exact le_antisymm (iInf₂_le_of_le G hG (iInf_le _ le_rfl))
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hGH ↦ radialRWTExact_mono m k hk1 α ν₁ ν₂ hGH ξ)

private lemma radialRWTEnv_mono (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ) :
    Monotone (radialRWTEnv m k hk1 α ν₁ ν₂) := fun _ _ hG _ ↦
  le_iInf fun H ↦ le_iInf fun hH ↦ le_iInf fun hGH ↦ iInf₂_le_of_le H hH (iInf_le _ (hG.trans hGH))

private lemma radialRWTEnv_smul (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    (c : ℝ≥0∞) (G : ℝ → ℝ≥0∞) :
    radialRWTEnv m k hk1 α ν₁ ν₂ (fun t ↦ c * G t) ≤
      fun ξ ↦ c * radialRWTEnv m k hk1 α ν₁ ν₂ G ξ := by
  intro ξ; dsimp only
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]
    rw [radialRWTEnv_eq_exact m k hk1 α ν₁ ν₂ measurable_const,
      radialRWTExact, eWeightedKPlaneTransform_def]
    simp
  rcases eq_or_ne c ∞ with rfl | hctop
  · by_cases h0 : radialRWTEnv m k hk1 α ν₁ ν₂ G ξ = 0
    · have hex : ∀ n : ℕ, ∃ H : ℝ → ℝ≥0∞, Measurable H ∧ G ≤ H ∧
          radialRWTExact m k hk1 α ν₁ ν₂ H ξ < ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
        have hlt : radialRWTEnv m k hk1 α ν₁ ν₂ G ξ < ((n : ℝ≥0∞) + 1)⁻¹ := by
          rw [h0]
          exact ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n,
            ENNReal.one_ne_top⟩)
        dsimp only [radialRWTEnv] at hlt
        simp only [iInf_lt_iff] at hlt
        obtain ⟨H, hH, hGH, hval⟩ := hlt
        exact ⟨H, hH, hGH, hval⟩
      choose Hn hHn_meas hHn_ge hHn_lt using hex
      let H : ℝ → ℝ≥0∞ := fun t ↦ ⨅ n : ℕ, Hn n t
      have hH_meas : Measurable H := Measurable.iInf hHn_meas
      have hGH : G ≤ H := fun t ↦ le_iInf fun n ↦ hHn_ge n t
      have hEx0 : radialRWTExact m k hk1 α ν₁ ν₂ H ξ = 0 := by
        refine le_antisymm ?_ zero_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        rw [zero_add]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
        have hle1 : radialRWTExact m k hk1 α ν₁ ν₂ H ξ ≤
            radialRWTExact m k hk1 α ν₁ ν₂ (Hn n) ξ :=
          radialRWTExact_mono m k hk1 α ν₁ ν₂ (fun t ↦ iInf_le (fun j ↦ Hn j t) n) ξ
        refine hle1.trans (hHn_lt n).le |>.trans ?_
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
              rw [ENNReal.ofReal_inv_of_pos hpos,
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
                ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by simpa [one_div] using hn.le)
          _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      have hH'_meas : Measurable (fun t ↦ ∞ * H t) := measurable_const.mul hH_meas
      have hGH' : (fun t ↦ ∞ * G t) ≤ fun t ↦ ∞ * H t := fun t ↦ mul_le_mul_right (hGH t) _
      refine (iInf₂_le_of_le (fun t ↦ ∞ * H t) hH'_meas (iInf_le _ hGH')).trans_eq ?_
      rw [radialRWTExact_const_mul m k hk1 α ν₁ ν₂ ∞ hH_meas ξ, hEx0, mul_zero, h0, mul_zero]
    · rw [ENNReal.top_mul h0]
      exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hlt_env : radialRWTEnv m k hk1 α ν₁ ν₂ G ξ <
      radialRWTEnv m k hk1 α ν₁ ν₂ G ξ + (ε : ℝ≥0∞) / c := by
    have hεc : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / c :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hctop
    have hne_top : radialRWTEnv m k hk1 α ν₁ ν₂ G ξ ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.mul_top hc0] at hfin; exact hfin.ne rfl
    exact ENNReal.lt_add_right hne_top hεc.ne'
  dsimp only [radialRWTEnv] at hlt_env
  simp only [iInf_lt_iff] at hlt_env
  obtain ⟨H, hH_meas, hGH, hH_lt⟩ := hlt_env
  have hcH_meas : Measurable (fun t ↦ c * H t) := measurable_const.mul hH_meas
  have hGcH : (fun t ↦ c * G t) ≤ fun t ↦ c * H t := fun t ↦ mul_le_mul_right (hGH t) _
  refine (iInf₂_le_of_le (fun t ↦ c * H t) hcH_meas (iInf_le _ hGcH)).trans ?_
  rw [radialRWTExact_const_mul m k hk1 α ν₁ ν₂ c hH_meas ξ]
  calc c * radialRWTExact m k hk1 α ν₁ ν₂ H ξ
      ≤ c * (radialRWTEnv m k hk1 α ν₁ ν₂ G ξ + (ε : ℝ≥0∞) / c) :=
        mul_le_mul_right hH_lt.le c
    _ = c * radialRWTEnv m k hk1 α ν₁ ν₂ G ξ + (ε : ℝ≥0∞) := by
        rw [mul_add, ENNReal.mul_div_cancel hc0 hctop]

private lemma radialRWTEnv_tsum (m k : ℕ) (hk1 : 1 ≤ k) (α ν₁ ν₂ : ℝ)
    (g : ℕ → ℝ → ℝ≥0∞) (ξ : XiK m k) :
    radialRWTEnv m k hk1 α ν₁ ν₂ (fun t ↦ ∑' n, g n t) ξ ≤
      ∑' n, radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ := by
  by_cases htop : ∑' n, radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ = ∞
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hex : ∀ n : ℕ, ∃ H : ℝ → ℝ≥0∞, Measurable H ∧ g n ≤ H ∧
      radialRWTExact m k hk1 α ν₁ ν₂ H ξ <
        radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ +
          (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n ↦ by
    have hgn_ne : radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ ≠ ∞ :=
      (le_tsum (fun j ↦ radialRWTEnv m k hk1 α ν₁ ν₂ (g j) ξ) n |>.trans_lt
        (lt_top_iff_ne_top.mpr htop)).ne
    have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne')
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hlt := ENNReal.lt_add_right hgn_ne hpos.ne'
    dsimp only [radialRWTEnv] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨H, hH, hGH, hval⟩ := hlt
    exact ⟨H, hH, hGH, hval⟩
  choose Hn hHn_meas hHn_ge hHn_lt using hex
  let H : ℝ → ℝ≥0∞ := fun t ↦ ∑' n, Hn n t
  have hH_meas : Measurable H := Measurable.tsum hHn_meas
  have hGH : (fun t ↦ ∑' n, g n t) ≤ H := fun t ↦ tsum_le_tsum fun n ↦ hHn_ge n t
  refine (iInf₂_le_of_le H hH_meas (iInf_le _ hGH)).trans ?_
  have hexact_sum : radialRWTExact m k hk1 α ν₁ ν₂ H ξ =
      ∑' n, radialRWTExact m k hk1 α ν₁ ν₂ (Hn n) ξ := by
    rw [radialRWTExact]
    simp_rw [radialRWTExact, eWeightedKPlaneTransform_def]
    have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
      simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
    have hw_meas : Measurable (fun x : HypSpace m ↦
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) :=
      ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _).ennreal_ofReal
    have heq : (fun x : HypSpace m ↦ radialHypOf m H x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) =
        fun x ↦ ∑' n : ℕ, radialHypOf m (Hn n) x *
          ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) := by
      ext x; simp only [radialHypOf_apply, H, ENNReal.tsum_mul_right]
    rw [heq,
      lintegral_tsum
        (f := fun n x ↦ radialHypOf m (Hn n) x *
          ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))))
        (fun n ↦ ((measurable_radialHypOf m (hHn_meas n)).mul hw_meas).aemeasurable),
      ENNReal.tsum_mul_left]
  rw [hexact_sum]
  calc ∑' n, radialRWTExact m k hk1 α ν₁ ν₂ (Hn n) ξ
      ≤ ∑' n, (radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) :=
        tsum_le_tsum fun n ↦ (hHn_lt n).le
    _ = (∑' n, radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ) +
          ∑' n, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := tsum_add
    _ = (∑' n, radialRWTEnv m k hk1 α ν₁ ν₂ (g n) ξ) + (ε : ℝ≥0∞) := by
        congr 1
        simp_rw [pow_succ', ← mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have h2 : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
          rw [show (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ by
            rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]]
          exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr (by norm_num))
        rw [h2, inv_inv, mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma radialHypOf_ae_eq_of_null {E : Type*} {m : ℕ} {μ : Measure (HypSpace m)}
    {N : Set ℝ} (h0 : μ {hypOrigin m} = 0)
    (hN : μ ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' N) = 0)
    {f₀ g₀ : ℝ → E} (hf₀_eq : ∀ t ∈ Ioi 1, t ∉ N → f₀ t = g₀ t) :
    radialHypOf m f₀ =ᵐ[μ] radialHypOf m g₀ := by
  filter_upwards [compl_mem_ae_iff.mpr hN, compl_mem_ae_iff.mpr h0] with x hxN hx0
  have hxne : x ≠ hypOrigin m := by simpa using hx0
  have hd : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hxne (hypDist_eq_zero.mp h.symm).symm
  rw [radialHypOf_apply, radialHypOf_apply]
  exact hf₀_eq _ (Real.one_lt_cosh.mpr hd.ne') (by simpa using hxN)

/-- **Radial `L^{p,1} → L^∞` upgrade**: any uniform indicator bound on `(1, ∞)` against
`radialCoshWeightMeasure m μ₁ μ₂` upgrades via
`eLpNorm_top_le_eLorentzNorm_one_of_hasRestrictedWeakType` and `EquimeasurableENorm.eLorentzNorm_eq`
to every radial function `f ∈ L^{p,1}_{μ₁, μ₂}(ℍ^{m+1})`. -/
theorem eLpNorm_top_weightedKPlaneTransform_le_of_radial_indicator_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ C₀ : ℝ} (hp : 0 < p)
    (hind : ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Ioi 1 →
      radialCoshWeightMeasure m μ₁ μ₂ S < ∞ →
      ∀ h : ℝ, 0 < h →
        ENNReal.ofReal (Real.sinh h ^ ν₁ * Real.cosh h ^ ν₂) *
          (ENNReal.ofReal (sphereArea k / Real.cosh h ^ (α - 1)) *
            ∫⁻ t in Ioi (Real.cosh h),
              S.indicator (1 : ℝ → ℝ≥0∞) t *
                ENNReal.ofReal ((t ^ 2 - Real.cosh h ^ 2) ^ (α / 2 - 1))) ≤
          ENNReal.ofReal C₀ * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p))
    {f : HypSpace m → E} (hf_rad : IsRadialHyp f)
    (hf_lor : MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
      (xiKMeasure m k hk) ≤
      ENNReal.ofReal ((4 / p) * C₀) * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f := by
  rw [isRadialHyp_def] at hf_rad
  obtain ⟨f₀, rfl⟩ := hf_rad
  obtain ⟨hf_sm, hf_fin⟩ := memLorentz_iff.mp hf_lor
  obtain ⟨g₀, hg₀_sm, N, hN_meas, hN_sub, hN_vol, hf₀_eq⟩ :=
    exists_stronglyMeasurable_radialProfile_ae_eq μ₁ μ₂ hf_sm
  let F₀ : ℝ → ℝ≥0∞ := fun t ↦ ‖g₀ t‖ₑ
  have hF₀_meas : Measurable F₀ := hg₀_sm.eNorm
  have hT_rwt : HasRestrictedWeakType (radialRWTEnv m k hk1 α ν₁ ν₂)
      (radialCoshWeightMeasure m μ₁ μ₂) (xiKMeasure m k hk) (ENNReal.ofReal p) ∞
      (ENNReal.ofReal C₀) := by
    rw [hasRestrictedWeakType_top_right_iff]
    intro S hS hS_fin
    have hS_ind : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hS
    rw [radialRWTEnv_eq_exact m k hk1 α ν₁ ν₂ hS_ind, ENNReal.toReal_ofReal hp.le]
    have hmeas_S : AEStronglyMeasurable
        (radialRWTExact m k hk1 α ν₁ ν₂ (S.indicator 1)) (xiKMeasure m k hk) :=
      ((measurable_xiKWeight m k ν₁ ν₂).ennreal_ofReal.mul
        (measurable_eWeightedKPlaneTransform hk1 α
          (measurable_radialHypOf m hS_ind))).aemeasurable.aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeas_S, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ((ae_zero_distOriginXiK_xiKMeasure hk).mono fun ξ hξ_pos ↦ ?_)
    have hSI_meas : MeasurableSet (S ∩ Ioi 1) := hS.inter measurableSet_Ioi
    have hrad_eq : radialCoshWeightMeasure m μ₁ μ₂ (S ∩ Ioi 1) =
        radialCoshWeightMeasure m μ₁ μ₂ S := by
      have hSI_ind : Measurable ((S ∩ Ioi 1).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_const.indicator hSI_meas
      rw [← lintegral_indicator_one hSI_meas, ← lintegral_indicator_one hS,
        lintegral_radialCoshWeightMeasure μ₁ μ₂ hSI_ind,
        lintegral_radialCoshWeightMeasure μ₁ μ₂ hS_ind]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht1 : 1 < t) ↦ ?_
      by_cases htS : t ∈ S <;> simp [htS, ht1]
    have h1 := hind (S ∩ Ioi 1) hSI_meas inter_subset_right
      ((measure_mono inter_subset_left).trans_lt hS_fin) (distOriginXiK ξ) hξ_pos
    rw [hrad_eq] at h1
    dsimp only [radialRWTExact]
    rw [xiKWeight_def, eWeightedKPlaneTransform_radialHypOf hk1 α hS_ind ξ]
    have hint_eq : ∫⁻ t in Ioi (Real.cosh (distOriginXiK ξ)),
        S.indicator (1 : ℝ → ℝ≥0∞) t *
          ENNReal.ofReal ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) =
        ∫⁻ t in Ioi (Real.cosh (distOriginXiK ξ)),
          (S ∩ Ioi 1).indicator (1 : ℝ → ℝ≥0∞) t *
            ENNReal.ofReal ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht1 : 1 < t := (Real.one_lt_cosh.mpr hξ_pos.ne').trans ht
      by_cases htS : t ∈ S <;> simp [htS, ht1]
    rwa [hint_eq]
  have hF₀_lor_eq : eLorentzNorm F₀ (ENNReal.ofReal p) 1 (radialCoshWeightMeasure m μ₁ μ₂) =
      weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ (radialHypOf m f₀) := by
    have hN_hyp : hypWeightMeasure m μ₁ μ₂
        ((fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' N) = 0 := by
      rw [(measurePreserving_cosh_hypDist_hypWeightMeasure m μ₁ μ₂).measure_preimage
        hN_meas.nullMeasurableSet, (radialCoshWeightMeasure_null_iff_volume hN_meas hN_sub).mpr
        hN_vol]
    have hsing_hyp : hypWeightMeasure m μ₁ μ₂ {hypOrigin m} = 0 := by
      rw [hypWeightMeasure_def, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (riemannianVolume_singleton_hypSpace m (hypOrigin m)),
        lintegral_zero_measure]
    have hae_hyp := radialHypOf_ae_eq_of_null hsing_hyp hN_hyp hf₀_eq
    have hF₀_eq : eLorentzNorm F₀ (ENNReal.ofReal p) 1 (radialCoshWeightMeasure m μ₁ μ₂) =
        eLorentzNorm g₀ (ENNReal.ofReal p) 1 (radialCoshWeightMeasure m μ₁ μ₂) :=
      (EquimeasurableENorm.of_ae_eq_enorm (Filter.Eventually.of_forall fun t ↦ by
        simp only [F₀, eNorm_eq_self])).eLorentzNorm_eq (ENNReal.ofReal p) 1
    have hcomp_eq : eLorentzNorm g₀ (ENNReal.ofReal p) 1 (radialCoshWeightMeasure m μ₁ μ₂) =
        eLorentzNorm (radialHypOf m g₀) (ENNReal.ofReal p) 1 (hypWeightMeasure m μ₁ μ₂) := by
      rw [radialHypOf_def]
      exact ((measurePreserving_cosh_hypDist_hypWeightMeasure m μ₁ μ₂).equimeasurableENorm_comp
        hg₀_sm.aestronglyMeasurable).symm.eLorentzNorm_eq (ENNReal.ofReal p) 1
    rw [hF₀_eq, hcomp_eq]
    exact eLorentzNorm_congr_ae hae_hyp.symm (ENNReal.ofReal p) 1
  have hTF₀_meas : Measurable (radialRWTEnv m k hk1 α ν₁ ν₂ F₀) := by
    rw [radialRWTEnv_eq_exact m k hk1 α ν₁ ν₂ hF₀_meas]
    exact (measurable_xiKWeight m k ν₁ ν₂).ennreal_ofReal.mul
      (measurable_eWeightedKPlaneTransform hk1 α (measurable_radialHypOf m hF₀_meas))
  have h_up := eLpNorm_top_le_eLorentzNorm_one_of_hasRestrictedWeakType
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (radialRWTEnv_mono m k hk1 α ν₁ ν₂) (radialRWTEnv_smul m k hk1 α ν₁ ν₂)
    (radialRWTEnv_tsum m k hk1 α ν₁ ν₂) hT_rwt hF₀_meas hTF₀_meas.aemeasurable
    (hF₀_lor_eq.symm ▸ hf_fin)
  rw [ENNReal.toReal_ofReal hp.le, hF₀_lor_eq, ← ENNReal.ofReal_mul (by positivity)] at h_up
  have hR_eq : ∀ ξ : XiK m k,
      weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ =
        weightedKPlaneTransform hk1 α (radialHypOf m g₀) ξ := fun ξ ↦ by
    have hae_xi := radialHypOf_ae_eq_of_null (xiKSubmanifoldMeasure_singleton hk1 ξ (hypOrigin m))
      (xiKSubmanifoldMeasure_preimage_cosh_null hk1 ξ hN_meas hN_vol) hf₀_eq
    rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def]
    exact integral_congr_ae (hae_xi.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsm_lhs : AEStronglyMeasurable
      (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ)
      (xiKMeasure m k hk) := by
    simp_rw [hR_eq]
    exact ((measurable_xiKWeight m k ν₁ ν₂).stronglyMeasurable.smul
      (StronglyMeasurable.weightedKPlaneTransform hk1 α
        (stronglyMeasurable_radialHypOf hg₀_sm))).aestronglyMeasurable
  have hF₀_rad : (fun x : HypSpace m ↦ ‖radialHypOf m g₀ x‖ₑ) = radialHypOf m F₀ := by
    ext x; simp [F₀, radialHypOf_apply]
  have hpt : ∀ ξ : XiK m k,
      ‖xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ‖ₑ ≤
        ‖radialRWTEnv m k hk1 α ν₁ ν₂ F₀ ξ‖ₑ := fun ξ ↦ by
    rw [eNorm_eq_self, radialRWTEnv_eq_exact m k hk1 α ν₁ ν₂ hF₀_meas, radialRWTExact, hR_eq ξ,
      eNorm_smul, Real.eNorm_of_nonneg (xiKWeight_nonneg _ _ _), ← hF₀_rad]
    exact mul_le_mul_right
      (enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α (radialHypOf m g₀) ξ) _
  exact (eLpNorm_mono_eNorm hsm_lhs hpt).trans h_up

/-- **`ℝ`-valued `.toReal` corollary of the radial `L^{p,1} → L^∞` upgrade**. -/
theorem toReal_eLpNorm_top_weightedKPlaneTransform_le_of_radial_indicator_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ C₀ : ℝ} (hp : 0 < p) (hC₀ : 0 < C₀)
    (hind : ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Ioi 1 →
      radialCoshWeightMeasure m μ₁ μ₂ S < ∞ →
      ∀ h : ℝ, 0 < h →
        ENNReal.ofReal (Real.sinh h ^ ν₁ * Real.cosh h ^ ν₂) *
          (ENNReal.ofReal (sphereArea k / Real.cosh h ^ (α - 1)) *
            ∫⁻ t in Ioi (Real.cosh h),
              S.indicator (1 : ℝ → ℝ≥0∞) t *
                ENNReal.ofReal ((t ^ 2 - Real.cosh h ^ 2) ^ (α / 2 - 1))) ≤
          ENNReal.ofReal C₀ * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p))
    {f : HypSpace m → E} (hf_rad : IsRadialHyp f)
    (hf_lor : MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    (eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
      (xiKMeasure m k hk)).toReal ≤
      ((4 / p) * C₀) * (weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f).toReal := by
  have hbd := eLpNorm_top_weightedKPlaneTransform_le_of_radial_indicator_bound hk1 hk hp
    hind hf_rad hf_lor
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLorentz_iff.mp hf_lor).2.ne) hbd
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr

end Papers.arxiv_2610_39502

end
