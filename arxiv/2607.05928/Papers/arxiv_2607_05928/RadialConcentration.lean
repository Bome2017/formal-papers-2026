module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import PaperLib.MeasureTheory.Integral.FunkHeckeSlice
import PaperLib.MeasureTheory.Integral.ReverseYoung
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2607_05928.ReversedHerbstInequality
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Radial Concentration Estimate for the Reversed Herbst Potential

Formalization of the Dou–Zhu radial concentration lower bound for the weighted Herbst potential
`V_α(h)` on `ℝⁿ` (`1 ≤ n`), proved under standard Lean axioms by reducing both `n = 1` (via even
folding onto `(0, ∞)`) and `n ≥ 2` (via the Funk–Hecke axial slice formula) to multiplicative
convolution on `(0, ∞)` with Haar measure `haarPosReal` and applying the reversed Young
inequality at interpolated exponent `t ∈ (0, p)`.

## Main declarations

- `Papers.«arxiv-2607.05928».dou_zhu_radial_concentration`: radial concentration lower bound
  `C * ε^{1 - p/t} * ‖h‖_{L^p(ℝⁿ)}^{p/t} ≤ ‖V_α(h)‖_{L^q(ℝⁿ)}` (`1 / q + 1 / q' = 1`, `0 < t < p`)
  for nonnegative radially symmetric `h ∈ L^p(ℝⁿ)` satisfying `h(x) ≤ ε ‖x‖^{-n/p}` on `ℝⁿ \ {0}`.
- `Papers.«arxiv-2607.05928».dou_zhu_radial_concentration_negConjugate`: companion statement
  directly on `negConjugate q'`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Lemma 3.1 (`\label{Rlem2}`, `L763-770`, adapting Theorem 3.2 of Dou and Zhu):
    `dou_zhu_radial_concentration`, `dou_zhu_radial_concentration_negConjugate`.

## Formalization notes

None in Lemma 3.1; see `Papers/arxiv-2607.05928/ExtremalExistence.lean` and
`README.md#formalization-notes` for the weighted rearrangement repair in Step 1 of
Theorem 1.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

private def finOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl

private lemma ennreal_mul_rpow {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (z : ℝ) :
    (x * y) ^ z = x ^ z * y ^ z := by
  simp [ENNReal.mul_rpow_eq_ite, hx0, hxt]

private lemma ennreal_rpow_lt_top_of_neg {x : ℝ≥0∞} {r : ℝ} (hr : r < 0) (hx : x ≠ 0) :
    x ^ r < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff, ENNReal.rpow_eq_top_iff] at htop
  rcases htop with ⟨h0, _⟩ | ⟨_, hpos⟩
  · exact hx h0
  · exact hr.not_gt hpos

private lemma lintegral_comp_neg_real (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, f (-x)) = ∫⁻ x : ℝ, f x := by
  simpa [Module.finrank_self] using Measure.lintegral_comp_smul (μ := (volume : Measure ℝ)) f
    (show (-1 : ℝ) ≠ 0 by norm_num)

private lemma setLIntegral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a c, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioo b c, f x := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioc b c) ↦ h1.2.not_gt h2.1),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]

private lemma setLIntegral_Ioi_split {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi a, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioi b, f x := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, lintegral_union measurableSet_Ioi
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioi b) ↦ h1.2.not_gt h2),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]

private lemma lintegral_haarPosReal {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂haarPosReal = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * f r := by
  rw [haarPosReal_def, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal r⁻¹) hf]; rfl

private lemma sphere_measure_pos_and_lt_top (m : ℕ) (hm : 1 ≤ m) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  exact ⟨ENNReal.mul_pos (Nat.cast_pos.2 hm).ne'
      (measure_ball_pos volume (0 : E) zero_lt_one).ne',
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) measure_ball_lt_top⟩

private lemma exists_measurable_radial_profile {n : ℕ} (hn : 1 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hh_meas : AEMeasurable h volume) (hh_nn : ∀ x, 0 ≤ h x) (hh_rad : IsRadiallySymmetric h)
    (hh_bd : ∀ x, x ≠ 0 → h x ≤ B ‖x‖) :
    ∃ H : ℝ → ℝ, Measurable H ∧ H 0 = 0 ∧ (∀ r, 0 ≤ H r) ∧
      (∀ r, 0 < r → H r ≤ B r) ∧ (h =ᵐ[volume] fun x ↦ H ‖x‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ :=
    exists_measurable_superset_of_null (s := {x : E | h x ≠ hh_meas.mk h x}) hh_meas.ae_eq_mk
  have hpol : (∫⁻ u : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * M.indicator 1 (r • (u : E)))
      ∂(volume : Measure E).toSphere) = 0 := by
    have h1 := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (μ := (volume : Measure E)) (f := M.indicator (1 : E → ℝ≥0∞))
      (measurable_one.indicator hM_meas)
    rw [finrank_euclideanSpace_fin, lintegral_indicator_one hM_meas, hM_zero] at h1
    exact h1.symm
  have hinner_meas : Measurable fun u : sphere (0 : E) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * M.indicator 1 (r • (u : E)) := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun p : sphere (0 : E) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (n - 1)) * M.indicator 1 (p.2 • (p.1 : E))) ?_
    exact (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      ((measurable_one.indicator hM_meas).comp
        (measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)))
  have hae_sph := (lintegral_eq_zero_iff hinner_meas).1 hpol
  obtain ⟨hSn_pos, _⟩ := sphere_measure_pos_and_lt_top n hn
  have : NeBot (ae (volume : Measure E).toSphere) := ae_neBot.2 fun h0 ↦ by
    simp [h0] at hSn_pos
  obtain ⟨u₀, hu₀⟩ := hae_sph.exists
  let A : Set ℝ := {r : ℝ | 0 < r ∧ r • (u₀ : E) ∈ M}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioi.inter (hM_meas.preimage (measurable_id.smul_const (u₀ : E)))
  have hA_slice : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n - 1)) * M.indicator 1 (r • (u₀ : E)) = 0 ↔ r ∉ A := by
    intro r hr
    have hr0 : 0 < r := mem_Ioi.1 hr
    by_cases hrm : r • (u₀ : E) ∈ M
    · have hpos : 0 < ENNReal.ofReal (r ^ (n - 1)) :=
        ENNReal.ofReal_pos.2 (pow_pos hr0 (n - 1))
      simp [A, hr0, hrm, hpos.ne']
    · simp [A, hrm]
  have hr_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∉ A := by
    have h0 := (lintegral_eq_zero_iff (by fun_prop)).1 hu₀
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with r hr0 hr
    exact (hA_slice r hr).1 hr0
  let N_E : Set E := {x : E | ‖x‖ ∈ A}
  have hNE_meas : MeasurableSet N_E := hA_meas.preimage continuous_norm.measurable
  have hNE_zero : (volume : Measure E) N_E = 0 := by
    rw [← lintegral_indicator_one hNE_meas,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hNE_meas),
      finrank_euclideanSpace_fin]
    have hzero_u : ∀ u : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * N_E.indicator 1 (r • (u : E))) =
        0 := fun u ↦ by
      refine (lintegral_eq_zero_iff (by fun_prop)).2 ?_
      filter_upwards [hr_ae, ae_restrict_mem measurableSet_Ioi] with r hrA (hr : 0 < r)
      have hnrm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hnmem : r • (u : E) ∉ N_E := by simp [N_E, hnrm, hrA]
      simp [hnmem]
    simp [hzero_u]
  let H_raw : ℝ → ℝ := fun r ↦ hh_meas.mk h (r • (u₀ : E))
  have hH_raw_meas : Measurable H_raw :=
    hh_meas.measurable_mk.comp (measurable_id.smul_const (u₀ : E))
  let H : ℝ → ℝ := fun r ↦ if 0 < r then min (max 0 (H_raw r)) (B r) else 0
  have hH_meas : Measurable H :=
    Measurable.ite measurableSet_Ioi ((measurable_const.max hH_raw_meas).min hB_meas)
      measurable_const
  refine ⟨H, hH_meas, by simp [H], fun r ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · by_cases hr : 0 < r
    · have hB_pos : 0 ≤ B r := by
        have hx0 : r • (u₀ : E) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_smul, norm_eq_of_mem_sphere u₀, mul_one,
            Real.norm_of_nonneg hr.le]
          exact hr.ne'
        have hnrm : ‖r • (u₀ : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere u₀, mul_one, Real.norm_of_nonneg hr.le]
        have hbd := hh_bd (r • (u₀ : E)) hx0
        rw [hnrm] at hbd
        exact (hh_nn (r • (u₀ : E))).trans hbd
      simp only [H, hr, ↓reduceIte]
      exact le_min (le_max_left 0 _) hB_pos
    · simp [H, hr]
  · simp [H, hr]
  · have hNE_ae : ∀ᵐ x ∂(volume : Measure E), x ∉ N_E :=
      ae_iff.2 (by simpa using hNE_zero)
    filter_upwards [(volume : Measure E).ae_ne 0, hNE_ae] with x hx0 hxN
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hnotM : ‖x‖ • (u₀ : E) ∉ M := fun hm ↦ hxN ⟨hx_pos, hm⟩
    have hmk_eq : h (‖x‖ • (u₀ : E)) = H_raw ‖x‖ := by
      by_contra hne
      exact hnotM (hM_sub hne)
    have hrad_eq : h x = h (‖x‖ • (u₀ : E)) :=
      (isRadiallySymmetric_iff h).1 hh_rad x (‖x‖ • (u₀ : E)) (by
        rw [norm_smul, norm_eq_of_mem_sphere u₀, mul_one, Real.norm_of_nonneg hx_pos.le])
    have hhx_eq : H_raw ‖x‖ = h x := hmk_eq.symm.trans hrad_eq.symm
    dsimp only [H]
    simp only [hx_pos, ↓reduceIte]
    rw [hhx_eq, max_eq_right (hh_nn x), min_eq_left (hh_bd x hx0)]

private def radialPotentialKernel (n : ℕ) (α q' ρ : ℝ) : ℝ≥0∞ :=
  if n = 1 then
    ENNReal.ofReal (ρ ^ (1 / negConjugate q') *
      (|ρ - 1| ^ (α / q' - 1) + |ρ + 1| ^ (α / q' - 1)))
  else
    (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ *
      ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) * herbstAxialKernel n α q' ρ

private lemma measurable_radialPotentialKernel (n : ℕ) (α q' : ℝ) :
    Measurable (radialPotentialKernel n α q') := by
  unfold radialPotentialKernel
  split_ifs
  · exact ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
      ((((continuous_id.sub continuous_const).abs.measurable).pow_const _).add
        (((continuous_id.add continuous_const).abs.measurable).pow_const _)))
  · exact (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))).mul
      (measurable_herbstAxialKernel n α q')

private lemma radialPotentialKernel_lt_top {n : ℕ} (hn : 1 ≤ n) {α q' : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) (ρ : ℝ) :
    radialPotentialKernel n α q' ρ < ⊤ := by
  unfold radialPotentialKernel
  split_ifs with hn1
  · exact ENNReal.ofReal_lt_top
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨_, hSn1_top⟩ := sphere_measure_pos_and_lt_top (n - 1) (by omega)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hSn1_top ENNReal.ofReal_ne_top.lt_top)
      (herbstAxialKernel_lt_top hn2 hq'0 hq'1 hα ρ)

private lemma radialPotentialKernel_bounds {n : ℕ} (hn : 1 ≤ n) {α q' : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) :
    ∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₁ < ⊤ ∧ 0 < c₂ ∧ c₂ < ⊤ ∧
      ∀ ρ : ℝ, 0 < ρ →
        c₁ * ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q') *
            max 1 ρ ^ (α / q' - (n : ℝ))) ≤
          radialPotentialKernel n α q' ρ ∧
        radialPotentialKernel n α q' ρ ≤
          c₂ * ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q') *
            (1 + ρ) ^ (α / q' - (n : ℝ))) := by
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one] at hγ_pos
    refine ⟨1, ENNReal.ofReal 2, zero_lt_one, ENNReal.one_lt_top,
      ENNReal.ofReal_pos.2 zero_lt_two, ENNReal.ofReal_lt_top, fun ρ hρ ↦ ?_⟩
    simp only [radialPotentialKernel, ↓reduceIte, Nat.cast_one, one_mul]
    have h1 : max 1 ρ ≤ |ρ + 1| := by
      rw [abs_of_pos (by linarith)]
      exact max_le (by linarith) (by linarith)
    have hlb : max 1 ρ ^ (α / q' - 1) ≤ |ρ - 1| ^ (α / q' - 1) + |ρ + 1| ^ (α / q' - 1) :=
      (Real.rpow_le_rpow (by positivity) h1 hγ_pos.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg (ρ - 1)) _))
    have hub1 : |ρ - 1| ≤ 1 + ρ := abs_le.2 ⟨by linarith, by linarith⟩
    have hub2 : |ρ + 1| = 1 + ρ := by rw [abs_of_pos (by linarith)]; ring
    have hub : |ρ - 1| ^ (α / q' - 1) + |ρ + 1| ^ (α / q' - 1) ≤
        2 * (1 + ρ) ^ (α / q' - 1) := by
      have hle1 := Real.rpow_le_rpow (abs_nonneg _) hub1 hγ_pos.le
      rw [hub2]
      linarith
    refine ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlb
      (Real.rpow_nonneg hρ.le _)), ?_⟩
    rw [← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by
      calc ρ ^ (1 / negConjugate q') * (|ρ - 1| ^ (α / q' - 1) + |ρ + 1| ^ (α / q' - 1))
          ≤ ρ ^ (1 / negConjugate q') * (2 * (1 + ρ) ^ (α / q' - 1)) :=
            mul_le_mul_of_nonneg_left hub (Real.rpow_nonneg hρ.le _)
        _ = 2 * (ρ ^ (1 / negConjugate q') * (1 + ρ) ^ (α / q' - 1)) := by ring)
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨hSn1_pos, hSn1_top⟩ := sphere_measure_pos_and_lt_top (n - 1) (by omega)
    let ω_n2 : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ
    let J_half : ℝ≥0∞ :=
      ∫⁻ t in Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    let J_sph : ℝ≥0∞ :=
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    have hJ_sph : 0 < J_sph ∧ J_sph < ⊤ := by
      let E := EuclideanSpace ℝ (Fin n)
      have : Nontrivial E :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
      obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
      let u₀ : sphere (0 : E) 1 := ⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩
      have hrel : (volume : Measure E).toSphere univ = ω_n2 * J_sph := by
        have h1 := lintegral_toSphere_inner hn2 u₀ (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
        rw [lintegral_one] at h1
        simpa only [one_mul, ω_n2, J_sph] using h1
      obtain ⟨hSn_pos, hSn_top⟩ := sphere_measure_pos_and_lt_top n (by omega)
      refine ⟨by
          by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
          rw [h0, mul_zero] at hrel; exact hSn_pos.ne' hrel,
        by
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.mul_top hSn1_pos.ne'] at hrel; exact hSn_top.ne hrel⟩
    have hsymm : J_sph = J_half + J_half := by
      dsimp only [J_sph, J_half]
      rw [setLIntegral_Ioo_split (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]; congr 1
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_comp_neg_real ((Ioo (0 : ℝ) 1)
        |>.indicator fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)))]
      have hcongr : (fun t : ℝ ↦ (Ioo (0 : ℝ) 1).indicator
          (fun u ↦ ENNReal.ofReal ((1 - u ^ 2) ^ (((n : ℝ) - 3) / 2))) (-t)) =
          (Ioo (-1 : ℝ) 0).indicator
            (fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))) := by
        ext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 0
        · simp [ht, show -t ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        · simp [ht, show -t ∉ Ioo (0 : ℝ) 1 from
            fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩]
      rw [hcongr, lintegral_indicator measurableSet_Ioo]
    have hJh_pos : 0 < J_half := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, add_zero] at hsymm; exact hJ_sph.1.ne' hsymm
    have hJh_top : J_half < ⊤ := (le_self_add.trans_eq hsymm.symm).trans_lt hJ_sph.2
    refine ⟨ω_n2 * J_half, ω_n2 * J_sph,
      ENNReal.mul_pos hSn1_pos.ne' hJh_pos.ne', ENNReal.mul_lt_top hSn1_top hJh_top,
      ENNReal.mul_pos hSn1_pos.ne' hJ_sph.1.ne', ENNReal.mul_lt_top hSn1_top hJ_sph.2,
      fun ρ hρ ↦ ?_⟩
    simp only [radialPotentialKernel, hn1, ↓reduceIte]
    have hI_lb : ENNReal.ofReal (max 1 ρ ^ (α / q' - (n : ℝ))) * J_half ≤
        herbstAxialKernel n α q' ρ := by
      rw [herbstAxialKernel_apply, ← lintegral_const_mul _ (by fun_prop)]
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
        (lintegral_mono_set (fun t (ht : t ∈ Ioo (-1 : ℝ) 0) ↦ ⟨ht.1, by linarith [ht.2]⟩))
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hq : max 1 ρ ^ 2 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by
        rcases le_total 1 ρ with h1 | h1
        · rw [max_eq_right h1]; nlinarith [ht.2]
        · rw [max_eq_left h1]; nlinarith [ht.2]
      have hpow : max 1 ρ ^ (α / q' - (n : ℝ)) ≤
          (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) := by
        calc max 1 ρ ^ (α / q' - (n : ℝ))
            = (max 1 ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ ≤ (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) hq (by linarith)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm (max 1 ρ ^ _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht2.le _))
    have hI_ub : herbstAxialKernel n α q' ρ ≤
        ENNReal.ofReal ((1 + ρ) ^ (α / q' - (n : ℝ))) * J_sph := by
      rw [herbstAxialKernel_apply, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hrt : ρ * t ≤ ρ := by nlinarith [ht.2.le]
      have hrt' : -ρ ≤ ρ * t := by nlinarith [ht.1.le]
      have hq_nn : 0 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by nlinarith [sq_nonneg (1 - ρ)]
      have hq_le : 1 - 2 * ρ * t + ρ ^ 2 ≤ (1 + ρ) ^ 2 := by nlinarith
      have hpow : (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) ≤
          (1 + ρ) ^ (α / q' - (n : ℝ)) := by
        calc (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2)
            ≤ ((1 + ρ) ^ 2) ^ ((α / q' - (n : ℝ)) / 2) :=
              Real.rpow_le_rpow hq_nn hq_le (by linarith)
          _ = (1 + ρ) ^ (α / q' - (n : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm ((1 + ρ) ^ _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht2.le _))
    refine ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
      calc ω_n2 * J_half * (ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) *
              ENNReal.ofReal (max 1 ρ ^ (α / q' - (n : ℝ))))
          = ω_n2 * ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) *
              (ENNReal.ofReal (max 1 ρ ^ (α / q' - (n : ℝ))) * J_half) := by ring
        _ ≤ ω_n2 * ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) *
              herbstAxialKernel n α q' ρ := mul_le_mul_right hI_lb _
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
      calc ω_n2 * ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) *
              herbstAxialKernel n α q' ρ
          ≤ ω_n2 * ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) *
              (ENNReal.ofReal ((1 + ρ) ^ (α / q' - (n : ℝ))) * J_sph) :=
            mul_le_mul_right hI_ub _
        _ = ω_n2 * J_sph * (ENNReal.ofReal (ρ ^ ((n : ℝ) / negConjugate q')) *
              ENNReal.ofReal ((1 + ρ) ^ (α / q' - (n : ℝ)))) := by ring

private lemma radialPotentialKernel_norm_pos_and_lt_top {n : ℕ} (hn : 1 ≤ n) {α q' s : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) (hs : s < 0) :
    0 < signedLpNorm (radialPotentialKernel n α q') s haarPosReal ∧
      signedLpNorm (radialPotentialKernel n α q') s haarPosReal < ⊤ := by
  let q := negConjugate q'
  have hq_neg : q < 0 := negConjugate_neg hq'0 hq'1
  have h1q : 1 / q = 1 - 1 / q' := by
    have := one_div_negConjugate_add q'; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hinf_exp : (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s < 0 := by
    have hfac : (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s = s * ((α - (n : ℝ)) / q') := by
      rw [show (n : ℝ) * s / q = (n : ℝ) * s * (1 - 1 / q') by
        rw [div_eq_mul_inv, ← one_div, h1q]]
      field_simp [hq'0.ne']; ring
    rw [hfac]; exact mul_neg_of_neg_of_pos hs (div_pos (sub_pos.2 hα) hq'0)
  obtain ⟨c₁, c₂, hc₁_pos, hc₁_top, hc₂_pos, hc₂_top, hbds⟩ :=
    radialPotentialKernel_bounds hn hq'0 hq'1 hα
  let K := radialPotentialKernel n α q'
  have hK_meas : Measurable K := measurable_radialPotentialKernel n α q'
  have hpos_int : 0 < ∫⁻ ρ, K ρ ^ s ∂haarPosReal := by
    rw [lintegral_haarPosReal (hK_meas.pow_const s)]
    refine lt_of_lt_of_le ?_
      (lintegral_mono_set (fun ρ (hρ : ρ ∈ Ioo (1 : ℝ) 2) ↦ zero_lt_one.trans hρ.1))
    let m₀ : ℝ := min ((1 : ℝ) ^ ((n : ℝ) * s / q - 1)) ((2 : ℝ) ^ ((n : ℝ) * s / q - 1))
    have hlb : ∀ ρ ∈ Ioo (1 : ℝ) 2,
        c₂ ^ s * ENNReal.ofReal (m₀ * ((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s) ≤
          ENNReal.ofReal ρ⁻¹ * K ρ ^ s := fun ρ hρ ↦ by
      have hρ0 : 0 < ρ := zero_lt_one.trans hρ.1
      have h3_le : (1 + ρ) ^ (α / q' - (n : ℝ)) ≤ (3 : ℝ) ^ (α / q' - (n : ℝ)) :=
        Real.rpow_le_rpow (by linarith) (by linarith [hρ.2]) hγ_pos.le
      have hub := (hbds ρ hρ0).2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h3_le (Real.rpow_nonneg hρ0.le _))) c₂)
      have hKs := ENNReal.rpow_le_rpow_of_nonpos hub hs.le
      rw [ennreal_mul_rpow hc₂_pos.ne' hc₂_top.ne s,
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hρ0 _)
          (Real.rpow_pos_of_pos (by norm_num) _)),
        Real.mul_rpow (Real.rpow_nonneg hρ0.le _) (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul hρ0.le] at hKs
      have hm₀_pos : 0 < m₀ := lt_min (Real.rpow_pos_of_pos zero_lt_one _)
        (Real.rpow_pos_of_pos (by norm_num) _)
      have hm₀_le : m₀ ≤ ρ ^ ((n : ℝ) * s / q - 1) := by
        rcases le_total 0 ((n : ℝ) * s / q - 1) with he | he
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow zero_le_one hρ.1.le he)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hρ0 hρ.2.le he)
      have hρ_split : ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q - 1)) *
          ENNReal.ofReal (((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s) =
          ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (ρ ^ ((n : ℝ) / q * s) *
            ((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _),
          ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le), ← mul_assoc,
          ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0,
          show (n : ℝ) * s / q - 1 = -1 + (n : ℝ) / q * s by ring]
      calc c₂ ^ s * ENNReal.ofReal (m₀ * ((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s)
          ≤ c₂ ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q - 1) *
              ((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hm₀_le (Real.rpow_nonneg (by positivity) _))) _
        _ = c₂ ^ s * (ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q - 1)) *
              ENNReal.ofReal (((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s)) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _)]
        _ = ENNReal.ofReal ρ⁻¹ * (c₂ ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) / q * s) *
              ((3 : ℝ) ^ (α / q' - (n : ℝ))) ^ s)) := by
            rw [hρ_split]; ring
        _ ≤ ENNReal.ofReal ρ⁻¹ * K ρ ^ s := mul_le_mul_right hKs _
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_Ioo hlb)
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.rpow_pos hc₂_pos hc₂_top.ne).ne'
      (ENNReal.ofReal_pos.2 (mul_pos (lt_min (Real.rpow_pos_of_pos zero_lt_one _)
        (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _))).ne').ne' (by norm_num)
  have hfin_int : (∫⁻ ρ, K ρ ^ s ∂haarPosReal) < ⊤ := by
    rw [lintegral_haarPosReal (hK_meas.pow_const s), setLIntegral_Ioi_split zero_le_one]
    have hc₁s_top : c₁ ^ s < ⊤ := ennreal_rpow_lt_top_of_neg hs hc₁_pos.ne'
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · refine (setLIntegral_mono'
        (g := fun ρ ↦ c₁ ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q - 1)))
        measurableSet_Ioo fun ρ hρ ↦ ?_).trans_lt ?_
      · have hlb := (hbds ρ hρ.1).1
        rw [max_eq_left hρ.2.le, Real.one_rpow, mul_one] at hlb
        have hKs := ENNReal.rpow_le_rpow_of_nonpos hlb hs.le
        rw [ennreal_mul_rpow hc₁_pos.ne' hc₁_top.ne s,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ.1 _),
          ← Real.rpow_mul hρ.1.le] at hKs
        calc ENNReal.ofReal ρ⁻¹ * K ρ ^ s
            ≤ ENNReal.ofReal ρ⁻¹ * (c₁ ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) / q * s))) :=
              mul_le_mul_right hKs _
          _ = c₁ ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q - 1)) := by
              rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hρ.1.le),
                ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ.1,
                show -1 + (n : ℝ) / q * s = (n : ℝ) * s / q - 1 by ring]
      · rw [lintegral_const_mul _ (by fun_prop),
          TauCeti.lintegral_ofReal_rpow_Ioo (by
            have : 0 < (n : ℝ) * s / q :=
              div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hn_pos hs) hq_neg
            linarith) zero_le_one]
        exact ENNReal.mul_lt_top hc₁s_top ENNReal.ofReal_lt_top
    · refine (setLIntegral_mono' (g := fun ρ ↦ c₁ ^ s *
          ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q + (α / q' - (n : ℝ)) * s - 1)))
        measurableSet_Ioi fun ρ (hρ : 1 < ρ) ↦ ?_).trans_lt ?_
      · have hρ0 : 0 < ρ := zero_lt_one.trans hρ
        have hlb := (hbds ρ hρ0).1
        rw [max_eq_right hρ.le, ← Real.rpow_add hρ0] at hlb
        have hKs := ENNReal.rpow_le_rpow_of_nonpos hlb hs.le
        rw [ennreal_mul_rpow hc₁_pos.ne' hc₁_top.ne s,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ0 _),
          ← Real.rpow_mul hρ0.le] at hKs
        calc ENNReal.ofReal ρ⁻¹ * K ρ ^ s
            ≤ ENNReal.ofReal ρ⁻¹ * (c₁ ^ s *
                ENNReal.ofReal (ρ ^ (((n : ℝ) / q + (α / q' - (n : ℝ))) * s))) :=
              mul_le_mul_right hKs _
          _ = c₁ ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q + (α / q' - (n : ℝ)) * s - 1)) := by
              rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le),
                ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0,
                show -1 + ((n : ℝ) / q + (α / q' - (n : ℝ))) * s =
                  (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s - 1 by ring]
      · rw [lintegral_const_mul _ (by fun_prop),
          TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) zero_lt_one]
        exact ENNReal.mul_lt_top hc₁s_top ENNReal.ofReal_lt_top
  rw [signedLpNorm_def]
  exact ⟨ENNReal.rpow_pos hpos_int hfin_int.ne,
    ennreal_rpow_lt_top_of_neg (one_div_neg.2 hs) hpos_int.ne'⟩

private lemma radial_herbstPotential_eq_haarPosReal_conv {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hcri : IsReversedHerbstCritical n α p q')
    {H : ℝ → ℝ} (hH_meas : Measurable H) (hH_nn : ∀ r, 0 ≤ H r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let w : ℝ → ℝ≥0∞ := fun r ↦
      if 0 < r then ENNReal.ofReal (r ^ ((n : ℝ) / p) * H r) else 0
    herbstPotential n α q' (fun y ↦ ENNReal.ofReal (H ‖y‖)) x =
      ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / negConjugate q'))) *
        ∫⁻ r, w r * radialPotentialKernel n α q' (‖x‖ / r) ∂haarPosReal := by
  intro w
  let q := negConjugate q'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1q : 1 / q = 1 - 1 / q' := by have := one_div_negConjugate_add q'; linarith
  have hcri' := (isReversedHerbstCritical_iff n α p q').1 hcri
  have hexp_id : -1 + (n : ℝ) / p - (n : ℝ) / q = 2 * α / q' - 1 := by
    have hmul : (n : ℝ) / p + (n : ℝ) / q' - 2 * α / q' = (n : ℝ) := by
      calc (n : ℝ) / p + (n : ℝ) / q' - 2 * α / q'
          = (n : ℝ) * (1 / p + 1 / q' - 2 * α / (q' * (n : ℝ))) := by
              field_simp [hp0.ne', hq'0.ne', hn_pos.ne']
        _ = (n : ℝ) := by rw [hcri', mul_one]
    have hnq : (n : ℝ) / q = (n : ℝ) - (n : ℝ) / q' := by
      calc (n : ℝ) / q = (n : ℝ) * (1 / q) := by ring
        _ = (n : ℝ) - (n : ℝ) / q' := by rw [h1q]; ring
    linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hw_meas : Measurable w :=
    Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul hH_meas)) measurable_const
  have hK_meas : Measurable (radialPotentialKernel n α q') :=
    measurable_radialPotentialKernel n α q'
  by_cases hn1 : n = 1
  · subst hn1
    let u : ℝ := finOneToReal x
    have hu_norm : ‖x‖ = |u| := by
      rw [← finOneToReal.norm_map x, Real.norm_eq_abs]
    rw [herbstPotential_apply,
      ← finOneToReal.symm.measurePreserving.lintegral_comp_emb
        finOneToReal.symm.toHomeomorph.measurableEmbedding]
    have hne0_univ : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] univ :=
      ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton (0 : ℝ))
    have hsplit_zero : ({0} : Set ℝ)ᶜ = Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
      ext r; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    let gℝ : ℝ → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (|u - y| ^ (α / q' - 1) * H |y| * |y| ^ (α / q'))
    have hpt1 : (fun y : ℝ ↦
        ENNReal.ofReal (‖x - finOneToReal.symm y‖ ^ (α / q' - ((1 : ℕ) : ℝ))) *
          ENNReal.ofReal (H ‖finOneToReal.symm y‖) *
          ENNReal.ofReal (‖finOneToReal.symm y‖ ^ (α / q'))) = gℝ := by
      ext y
      have hxy : ‖x - finOneToReal.symm y‖ = |u - y| := by
        rw [← finOneToReal.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
          Real.norm_eq_abs]
      have hy : ‖finOneToReal.symm y‖ = |y| := by
        rw [finOneToReal.symm.norm_map, Real.norm_eq_abs]
      simp only [Nat.cast_one, hxy, hy, gℝ]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hH_nn _))]
    rw [hpt1, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
      ← setLIntegral_congr hne0_univ, hsplit_zero,
      lintegral_union measurableSet_Ioi
        (Set.disjoint_left.2 fun _ (h1 : _ ∈ Iio 0) (h2 : _ ∈ Ioi 0) ↦ h1.not_gt h2)]
    have hneg_fold : (∫⁻ y in Iio (0 : ℝ), gℝ y) = ∫⁻ r in Ioi (0 : ℝ), gℝ (-r) := by
      rw [← lintegral_indicator measurableSet_Iio,
        ← lintegral_comp_neg_real ((Iio (0 : ℝ)).indicator gℝ)]
      have hc : (fun r : ℝ ↦ (Iio (0 : ℝ)).indicator gℝ (-r)) = (Ioi (0 : ℝ)).indicator
          (fun r ↦ gℝ (-r)) := by
        ext r; by_cases hr : 0 < r
        · simp [hr, neg_lt_zero.2 hr]
        · simp [hr, show ¬(-r < 0) by linarith]
      rw [hc, lintegral_indicator measurableSet_Ioi]
    have hg_meas : Measurable gℝ := ENNReal.measurable_ofReal.comp
      (((((continuous_const.sub continuous_id).abs.measurable).pow_const _).mul
        (hH_meas.comp continuous_abs.measurable)).mul
        ((continuous_abs.measurable).pow_const _))
    have hprod_meas1 : Measurable fun r ↦ w r * radialPotentialKernel 1 α q' (‖x‖ / r) :=
      hw_meas.mul (hK_meas.comp (measurable_const.div measurable_id))
    have hg_neg_meas : Measurable fun r : ℝ ↦ gℝ (-r) := hg_meas.comp measurable_neg
    rw [hneg_fold, show (∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (|u - a| ^ (α / q' - 1) * H |a| * |a| ^ (α / q'))) =
        ∫⁻ a in Ioi (0 : ℝ), gℝ a from rfl,
      ← lintegral_add_left hg_neg_meas,
      lintegral_haarPosReal hprod_meas1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp only [Nat.cast_one, one_div] at hexp_id ⊢
    have habs_sum : |u - r| ^ (α / q' - 1) + |u - (-r)| ^ (α / q' - 1) =
        r ^ (α / q' - 1) *
          (|‖x‖ / r - 1| ^ (α / q' - 1) + |‖x‖ / r + 1| ^ (α / q' - 1)) := by
      have hsum1 : |u - r| ^ (α / q' - 1) + |u - (-r)| ^ (α / q' - 1) =
          |‖x‖ - r| ^ (α / q' - 1) + |‖x‖ + r| ^ (α / q' - 1) := by
        rw [hu_norm, sub_neg_eq_add]
        rcases le_or_gt 0 u with hu0 | hu0
        · rw [abs_of_nonneg hu0]
        · rw [abs_of_neg hu0, show -u - r = -(u + r) by ring,
            show -u + r = -(u - r) by ring, abs_neg, abs_neg]
          ring
      have hf1 : |‖x‖ - r| ^ (α / q' - 1) =
          r ^ (α / q' - 1) * |‖x‖ / r - 1| ^ (α / q' - 1) := by
        rw [show ‖x‖ - r = r * (‖x‖ / r - 1) by field_simp [hr.ne'], abs_mul, abs_of_pos hr,
          Real.mul_rpow hr.le (abs_nonneg _)]
      have hf2 : |‖x‖ + r| ^ (α / q' - 1) =
          r ^ (α / q' - 1) * |‖x‖ / r + 1| ^ (α / q' - 1) := by
        rw [show ‖x‖ + r = r * (‖x‖ / r + 1) by field_simp [hr.ne'], abs_mul, abs_of_pos hr,
          Real.mul_rpow hr.le (abs_nonneg _)]
      rw [hsum1, hf1, hf2, mul_add]
    dsimp only [gℝ, w, radialPotentialKernel]
    simp only [hr, ↓reduceIte, abs_neg, abs_of_pos hr]
    rw [← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hH_nn r))
        (Real.rpow_nonneg hr.le _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hH_nn r))
        (Real.rpow_nonneg hr.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (hH_nn r)),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _)]
    congr 1
    simp only [Nat.cast_one, one_div] at hexp_id ⊢
    have hdiv_q : (‖x‖ / r) ^ q⁻¹ = ‖x‖ ^ q⁻¹ * r ^ (-q⁻¹) := by
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.2 hr.le),
        ← Real.rpow_neg_one r, ← Real.rpow_mul hr.le]; ring_nf
    have hr_pow : r ^ (-1 : ℝ) * (r ^ p⁻¹ * r ^ (-q⁻¹)) = r ^ (α / q' - 1) * r ^ (α / q') := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1; linarith [show 2 * α / q' = α / q' + α / q' by ring]
    calc |u - -r| ^ (α / q' - 1) * H r * r ^ (α / q') +
            |u - r| ^ (α / q' - 1) * H r * r ^ (α / q')
        = (|u - r| ^ (α / q' - 1) + |u - -r| ^ (α / q' - 1)) * H r * r ^ (α / q') := by ring
      _ = H r * (r ^ (α / q' - 1) * r ^ (α / q')) *
            (|‖x‖ / r - 1| ^ (α / q' - 1) + |‖x‖ / r + 1| ^ (α / q' - 1)) := by
          rw [habs_sum]; ring
      _ = H r * (r ^ (-1 : ℝ) * (r ^ p⁻¹ * r ^ (-q⁻¹))) *
            (|‖x‖ / r - 1| ^ (α / q' - 1) + |‖x‖ / r + 1| ^ (α / q' - 1)) := by rw [← hr_pow]
      _ = (‖x‖ ^ (-q⁻¹) * ‖x‖ ^ q⁻¹) * (r⁻¹ * (r ^ p⁻¹ * H r *
            (r ^ (-q⁻¹) * (|‖x‖ / r - 1| ^ (α / q' - 1) + |‖x‖ / r + 1| ^ (α / q' - 1))))) := by
          rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul,
            Real.rpow_neg_one]; ring
      _ = ‖x‖ ^ (-q⁻¹) * (r⁻¹ * (r ^ p⁻¹ * H r * ((‖x‖ / r) ^ q⁻¹ *
            (|‖x‖ / r - 1| ^ (α / q' - 1) + |‖x‖ / r + 1| ^ (α / q' - 1))))) := by
          rw [hdiv_q]; ring
  · have hn2 : 2 ≤ n := by omega
    let E := EuclideanSpace ℝ (Fin n)
    let ω_n2 : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ
    let F : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (H r) * ENNReal.ofReal (r ^ (α / q'))
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.comp hH_meas).mul
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    have hpot_rad : herbstPotential n α q' (fun y ↦ ENNReal.ofReal (H ‖y‖)) x =
        ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * F ‖y‖ := by
      rw [herbstPotential_apply]
      exact lintegral_congr fun y ↦ by dsimp only [F]; ring
    have hprod_meas : Measurable fun r ↦ w r * radialPotentialKernel n α q' (‖x‖ / r) :=
      hw_meas.mul (hK_meas.comp (measurable_const.div measurable_id))
    rw [hpot_rad, lintegral_rpow_norm_sub_mul_radial_factored hn2 (α / q' - (n : ℝ)) hF_meas x,
      ← lintegral_const_mul _ (by fun_prop), lintegral_haarPosReal hprod_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    dsimp only [F, w, radialPotentialKernel, ω_n2]
    simp only [hn1, ↓reduceIte, hr, ← herbstAxialKernel_apply]
    have hdiv_q : (‖x‖ / r) ^ ((n : ℝ) / q) = ‖x‖ ^ ((n : ℝ) / q) * r ^ (-((n : ℝ) / q)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.2 hr.le),
        ← Real.rpow_neg_one r, ← Real.rpow_mul hr.le]; ring_nf
    have hpow_id : ENNReal.ofReal (H r) * ENNReal.ofReal (r ^ (α / q')) *
          ENNReal.ofReal (r ^ (n - 1) * r ^ (α / q' - (n : ℝ))) =
        ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) * ENNReal.ofReal r⁻¹ *
          ENNReal.ofReal (r ^ ((n : ℝ) / p) * H r) *
          ENNReal.ofReal ((‖x‖ / r) ^ ((n : ℝ) / q)) := by
      rw [hdiv_q, ← ENNReal.ofReal_mul (hH_nn r),
        ← ENNReal.ofReal_mul (mul_nonneg (hH_nn r) (Real.rpow_nonneg hr.le _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (inv_nonneg.2 hr.le)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
          (inv_nonneg.2 hr.le)) (mul_nonneg (Real.rpow_nonneg hr.le _) (hH_nn r)))]
      congr 1
      have hn1_cast : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hr_eq : r ^ (α / q') * (r ^ (n - 1) * r ^ (α / q' - (n : ℝ))) =
          r⁻¹ * (r ^ ((n : ℝ) / p) * r ^ (-((n : ℝ) / q))) := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_neg_one r,
          ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 1; linarith [show 2 * α / q' = α / q' + α / q' by ring]
      calc H r * r ^ (α / q') * (r ^ (n - 1) * r ^ (α / q' - (n : ℝ)))
          = H r * (r ^ (α / q') * (r ^ (n - 1) * r ^ (α / q' - (n : ℝ)))) := by ring
        _ = (‖x‖ ^ (-((n : ℝ) / q)) * ‖x‖ ^ ((n : ℝ) / q)) *
              (H r * (r⁻¹ * (r ^ ((n : ℝ) / p) * r ^ (-((n : ℝ) / q))))) := by
            rw [hr_eq, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ = ‖x‖ ^ (-((n : ℝ) / q)) * r⁻¹ * (r ^ ((n : ℝ) / p) * H r) *
              (‖x‖ ^ ((n : ℝ) / q) * r ^ (-((n : ℝ) / q))) := by ring
    calc ω_n2 * (ENNReal.ofReal (H r) * ENNReal.ofReal (r ^ (α / q')) *
            ENNReal.ofReal (r ^ (n - 1) * r ^ (α / q' - (n : ℝ))) *
            herbstAxialKernel n α q' (‖x‖ / r))
        = ω_n2 * ((ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) * ENNReal.ofReal r⁻¹ *
            ENNReal.ofReal (r ^ ((n : ℝ) / p) * H r) *
            ENNReal.ofReal ((‖x‖ / r) ^ ((n : ℝ) / q))) *
            herbstAxialKernel n α q' (‖x‖ / r)) := by rw [hpow_id]
      _ = ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) * (ENNReal.ofReal r⁻¹ *
            (ENNReal.ofReal (r ^ ((n : ℝ) / p) * H r) *
              (ω_n2 * ENNReal.ofReal ((‖x‖ / r) ^ ((n : ℝ) / q)) *
                herbstAxialKernel n α q' (‖x‖ / r)))) := by ring

/-- Radial concentration lower bound for the Herbst potential: for `1 ≤ n`, `p ∈ (0, 1)`,
`q' ∈ (0, 1)`, `n < α` satisfying `IsReversedHerbstCritical n α p q'`, `1 / q + 1 / q' = 1`,
and `0 < t < p`, there exists a positive constant `C` independent of `h` and `ε` such that
every nonnegative radially symmetric `h ∈ L^p(ℝⁿ)` bounded by `ε ‖x‖^{-n/p}` on `ℝⁿ \ {0}`
satisfies `C * ε^{1 - p/t} * ‖h‖_{L^p(ℝⁿ)}^{p/t} ≤ ‖V_α(h)‖_{L^q(ℝⁿ)}`. -/
theorem dou_zhu_radial_concentration {n : ℕ} (hn : 1 ≤ n) {α p q' q t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') (hqq' : 1 / q + 1 / q' = 1)
    (ht0 : 0 < t) (htp : t < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ε →
        (∀ x, 0 ≤ h x) →
        IsRadiallySymmetric h →
        MemLp h (ENNReal.ofReal p) volume →
        (∀ x, x ≠ 0 → h x ≤ ε * ‖x‖ ^ (-(n : ℝ) / p)) →
        ENNReal.ofReal (C * ε ^ (1 - p / t)) * realSignedLpNorm h p volume ^ (p / t) ≤
          signedLpNorm (realHerbstPotential n α q' h) q volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hq_eq : q = negConjugate q' := eq_negConjugate_of_one_div_add hqq'
  subst hq_eq
  let q₀ := negConjugate q'
  have hq_neg : q₀ < 0 := negConjugate_neg hq'0 hq'1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hst_inv_neg : 1 / q₀ + 1 - 1 / t < 0 := by
    have hcri' := (isReversedHerbstCritical_iff n α p q').1 hcri
    have h2α_gt : 2 < 2 * α / (q' * (n : ℝ)) := by
      rw [lt_div_iff₀ (mul_pos hq'0 hn_pos)]; nlinarith
    have hp_lt : 1 / p < 1 / t := one_div_lt_one_div_of_lt ht0 htp
    linarith [one_div_negConjugate_add q']
  let s_t : ℝ := (1 / q₀ + 1 - 1 / t)⁻¹
  have hst_neg : s_t < 0 := inv_lt_zero.2 hst_inv_neg
  have htqs : 1 / q₀ + 1 = 1 / t + 1 / s_t := by
    change 1 / q₀ + 1 = 1 / t + 1 / (1 / q₀ + 1 - 1 / t)⁻¹
    rw [one_div (_⁻¹), inv_inv]; ring
  let K := radialPotentialKernel n α q'
  obtain ⟨hK_pos, hK_top⟩ := radialPotentialKernel_norm_pos_and_lt_top hn hq'0 hq'1 hα hst_neg
  obtain ⟨hSn_pos, hSn_top⟩ := sphere_measure_pos_and_lt_top n hn
  let S_n1 : ℝ≥0∞ := (volume : Measure E).toSphere univ
  let C_enn : ℝ≥0∞ := S_n1 ^ (1 / q₀) * signedLpNorm K s_t haarPosReal * S_n1 ^ (-(1 / t))
  have hC_pos : 0 < C_enn :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.rpow_pos hSn_pos hSn_top.ne).ne' hK_pos.ne').ne'
      (ENNReal.rpow_pos hSn_pos hSn_top.ne).ne'
  have hC_top : C_enn < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ennreal_rpow_lt_top_of_neg (one_div_neg.2 hq_neg) hSn_pos.ne') hK_top)
      (ennreal_rpow_lt_top_of_neg (neg_lt_zero.2 (one_div_pos.2 ht0)) hSn_pos.ne')
  let C : ℝ := C_enn.toReal
  have hC_real_pos : 0 < C := ENNReal.toReal_pos hC_pos.ne' hC_top.ne
  have hC_eq : ENNReal.ofReal C = C_enn := ENNReal.ofReal_toReal hC_top.ne
  have : SigmaFinite haarPosReal := by
    rw [haarPosReal_def]
    exact SigmaFinite.withDensity_of_ne_top
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  refine ⟨C, hC_real_pos, fun ε h hε hh_nn hh_rad hh_lp hh_bd ↦ ?_⟩
  obtain ⟨H, hH_meas, _, hH_nn, hH_bd, hh_ae⟩ := exists_measurable_radial_profile hn
    (measurable_const.mul (measurable_id.pow_const _))
    hh_lp.aestronglyMeasurable.aemeasurable hh_nn hh_rad hh_bd
  let hH : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (H ‖y‖)
  have hhH_meas : Measurable hH :=
    ENNReal.measurable_ofReal.comp (hH_meas.comp continuous_norm.measurable)
  have hh_ae_enn : (fun y : E ↦ ENNReal.ofReal (h y)) =ᵐ[volume] hH :=
    hh_ae.mono fun y hy ↦ by dsimp only [hH]; rw [hy]
  have hh_norm_eq : realSignedLpNorm h p volume = signedLpNorm hH p volume := by
    rw [realSignedLpNorm_def]
    exact signedLpNorm_congr_ae (hh_ae.mono fun y hy ↦ by
      dsimp only [hH]; rw [abs_of_nonneg (hh_nn y), hy])
  have hV_eq : realHerbstPotential n α q' h = herbstPotential n α q' hH :=
    funext fun x ↦ (realHerbstPotential_apply n α q' h x).trans
      (herbstPotential_congr_ae α q' hh_ae_enn x)
  let w : ℝ → ℝ≥0∞ := fun r ↦
    if 0 < r then ENNReal.ofReal (r ^ ((n : ℝ) / p) * H r) else 0
  have hw_meas : Measurable w :=
    Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul hH_meas)) measurable_const
  have hK_meas : Measurable K := measurable_radialPotentialKernel n α q'
  have hw_norm_p : signedLpNorm hH p volume = S_n1 ^ (1 / p) * signedLpNorm w p haarPosReal := by
    rw [signedLpNorm_def, signedLpNorm_def,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hhH_meas.pow_const p),
      finrank_euclideanSpace_fin, lintegral_haarPosReal (hw_meas.pow_const p),
      ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le)]
    congr 1
    have hsph : ∀ ω : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * hH (r • (ω : E)) ^ p) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * w r ^ p := fun ω ↦
      setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        have hnrm : ‖r • (ω : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
        dsimp only [hH, w]; rw [hnrm]
        simp only [hr, ↓reduceIte]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
          ← Real.rpow_mul hr.le, div_mul_cancel₀ _ hp0.ne',
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
          ← Real.rpow_neg_one r, ← Real.rpow_add hr, ← Real.rpow_natCast r (n - 1)]
        have hn1_cast : (↑(n - 1) : ℝ) = -1 + (n : ℝ) := by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring
        rw [hn1_cast]
    rw [lintegral_congr hsph, lintegral_const, mul_comm _ S_n1]
  have hw_le_eps : ∀ r : ℝ, w r ≤ ENNReal.ofReal ε := fun r ↦ by
    by_cases hr : 0 < r
    · dsimp only [w]; simp only [hr, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      calc r ^ ((n : ℝ) / p) * H r
          ≤ r ^ ((n : ℝ) / p) * (ε * r ^ (-(n : ℝ) / p)) :=
            mul_le_mul_of_nonneg_left (hH_bd r hr) (Real.rpow_nonneg hr.le _)
        _ = ε * (r ^ ((n : ℝ) / p) * r ^ (-((n : ℝ) / p))) := by
            rw [show -(n : ℝ) / p = -((n : ℝ) / p) by ring]; ring
        _ = ε := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
    · simp [w, hr]
  have hw_interp : ENNReal.ofReal (ε ^ (1 - p / t)) * signedLpNorm w p haarPosReal ^ (p / t) ≤
      signedLpNorm w t haarPosReal := by
    have hpt_pos : 0 < p - t := sub_pos.2 htp
    have hpt_int : (∫⁻ r, w r ^ p ∂haarPosReal) ≤
        ENNReal.ofReal ε ^ (p - t) * ∫⁻ r, w r ^ t ∂haarPosReal := by
      rw [← lintegral_const_mul _ (hw_meas.pow_const t)]
      refine lintegral_mono fun r ↦ ?_
      rcases eq_or_ne (w r) 0 with h0 | hne0
      · simp [h0, ENNReal.zero_rpow_of_pos hp0]
      · have hne_top : w r ≠ ⊤ := ((hw_le_eps r).trans_lt ENNReal.ofReal_lt_top).ne
        conv_lhs => rw [show p = (p - t) + t by ring, ENNReal.rpow_add _ _ hne0 hne_top]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (hw_le_eps r) hpt_pos.le) (w r ^ t)
    have hrpow := ENNReal.rpow_le_rpow hpt_int (one_div_nonneg.2 ht0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ht0.le), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_pos hε, show (p - t) * (1 / t) = p / t - 1 by field_simp [ht0.ne']]
      at hrpow
    have hlhs_eq : (∫⁻ r, w r ^ p ∂haarPosReal) ^ (1 / t) =
        signedLpNorm w p haarPosReal ^ (p / t) := by
      rw [signedLpNorm_def, ← ENNReal.rpow_mul,
        show 1 / p * (p / t) = 1 / t by field_simp [hp0.ne']]
    rw [hlhs_eq, ← signedLpNorm_def] at hrpow
    calc ENNReal.ofReal (ε ^ (1 - p / t)) * signedLpNorm w p haarPosReal ^ (p / t)
        ≤ ENNReal.ofReal (ε ^ (1 - p / t)) *
            (ENNReal.ofReal (ε ^ (p / t - 1)) * signedLpNorm w t haarPosReal) :=
          mul_le_mul_right hrpow _
      _ = (ENNReal.ofReal (ε ^ (1 - p / t)) * ENNReal.ofReal (ε ^ (p / t - 1))) *
            signedLpNorm w t haarPosReal := by ring
      _ = signedLpNorm w t haarPosReal := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), ← Real.rpow_add hε,
            show (1 - p / t) + (p / t - 1) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one,
            one_mul]
  have hconv_meas : Measurable (fun ρ : ℝ ↦ ∫⁻ r, w r * K (ρ / r) ∂haarPosReal) :=
    Measurable.lintegral_prod_right'
      ((hw_meas.comp measurable_snd).mul (hK_meas.comp (measurable_fst.div measurable_snd)))
  have hV_norm : signedLpNorm (herbstPotential n α q' hH) q₀ volume = S_n1 ^ (1 / q₀) *
      signedLpNorm (fun ρ ↦ ∫⁻ r, w r * K (ρ / r) ∂haarPosReal) q₀ haarPosReal := by
    rw [signedLpNorm_def, signedLpNorm_def,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        ((measurable_herbstPotential α q' hhH_meas).pow_const q₀),
      finrank_euclideanSpace_fin, lintegral_haarPosReal (hconv_meas.pow_const q₀)]
    have hsph : ∀ ω : sphere (0 : E) 1,
        (∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (n - 1)) * herbstPotential n α q' hH (ρ • (ω : E)) ^ q₀) =
        ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal ρ⁻¹ * (∫⁻ r, w r * K (ρ / r) ∂haarPosReal) ^ q₀ := fun ω ↦
      setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
        have hnrm : ‖ρ • (ω : E)‖ = ρ := by
          rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hρ.le]
        have hx0 : ρ • (ω : E) ≠ 0 := by rw [← norm_ne_zero_iff, hnrm]; exact hρ.ne'
        rw [radial_herbstPotential_eq_haarPosReal_conv hn hp0 hq'0 hcri hH_meas hH_nn hx0, hnrm,
          ennreal_mul_rpow (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hρ _)).ne'
            ENNReal.ofReal_ne_top q₀,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ _),
          ← Real.rpow_mul hρ.le, neg_mul, div_mul_cancel₀ _ hq_neg.ne,
          ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ.le _),
          ← Real.rpow_natCast ρ (n - 1), ← Real.rpow_add hρ]
        have hexp : (↑(n - 1) : ℝ) + -(n : ℝ) = -1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring
        rw [hexp, Real.rpow_neg_one]
    rw [lintegral_congr hsph, lintegral_const, mul_comm _ S_n1,
      ennreal_mul_rpow hSn_pos.ne' hSn_top.ne (1 / q₀)]
  have hyoung := signedLpNorm_mul_le_signedLpNorm_conv_haarPosReal
    ht0 (htp.trans hp1) hq_neg hst_neg htqs hw_meas.aemeasurable hK_meas.aemeasurable
    (Filter.Eventually.of_forall fun ρ ↦ (radialPotentialKernel_lt_top hn hq'0 hq'1 hα ρ).ne)
  have hSn_cancel : S_n1 ^ (-(1 / t)) *
      (S_n1 ^ (1 / p) * signedLpNorm w p haarPosReal) ^ (p / t) =
      signedLpNorm w p haarPosReal ^ (p / t) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp0.le ht0.le), ← ENNReal.rpow_mul,
      show 1 / p * (p / t) = 1 / t by field_simp [hp0.ne'], ← mul_assoc,
      ← ENNReal.rpow_add _ _ hSn_pos.ne' hSn_top.ne, neg_add_cancel, ENNReal.rpow_zero, one_mul]
  rw [ENNReal.ofReal_mul hC_real_pos.le, hC_eq, hh_norm_eq, hw_norm_p, hV_eq, hV_norm]
  dsimp only [C_enn]
  calc S_n1 ^ (1 / q₀) * signedLpNorm K s_t haarPosReal * S_n1 ^ (-(1 / t)) *
        ENNReal.ofReal (ε ^ (1 - p / t)) *
        (S_n1 ^ (1 / p) * signedLpNorm w p haarPosReal) ^ (p / t)
      = S_n1 ^ (1 / q₀) * signedLpNorm K s_t haarPosReal *
          (ENNReal.ofReal (ε ^ (1 - p / t)) *
            (S_n1 ^ (-(1 / t)) * (S_n1 ^ (1 / p) * signedLpNorm w p haarPosReal) ^ (p / t))) := by
        ring
    _ = S_n1 ^ (1 / q₀) * signedLpNorm K s_t haarPosReal *
          (ENNReal.ofReal (ε ^ (1 - p / t)) * signedLpNorm w p haarPosReal ^ (p / t)) := by
        rw [hSn_cancel]
    _ ≤ S_n1 ^ (1 / q₀) * signedLpNorm K s_t haarPosReal * signedLpNorm w t haarPosReal :=
        mul_le_mul_right hw_interp _
    _ = S_n1 ^ (1 / q₀) * (signedLpNorm w t haarPosReal * signedLpNorm K s_t haarPosReal) := by
        ring
    _ ≤ S_n1 ^ (1 / q₀) *
          signedLpNorm (fun ρ ↦ ∫⁻ r, w r * K (ρ / r) ∂haarPosReal) q₀ haarPosReal :=
        mul_le_mul_right hyoung _

/-- Radial concentration lower bound for the Herbst potential stated directly on the negative
conjugate exponent `negConjugate q'`. -/
theorem dou_zhu_radial_concentration_negConjugate {n : ℕ} (hn : 1 ≤ n) {α p q' t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') (ht0 : 0 < t) (htp : t < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ε →
        (∀ x, 0 ≤ h x) →
        IsRadiallySymmetric h →
        MemLp h (ENNReal.ofReal p) volume →
        (∀ x, x ≠ 0 → h x ≤ ε * ‖x‖ ^ (-(n : ℝ) / p)) →
        ENNReal.ofReal (C * ε ^ (1 - p / t)) * realSignedLpNorm h p volume ^ (p / t) ≤
          signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume :=
  dou_zhu_radial_concentration hn hp0 hp1 hq'0 hq'1 hα hcri (one_div_negConjugate_add q') ht0 htp

end Papers.arxiv_2607_05928

end
