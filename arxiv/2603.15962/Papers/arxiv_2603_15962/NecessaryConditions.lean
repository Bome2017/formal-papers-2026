module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2603_15962.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Necessary Conditions and Exponent Geometry for Bilinear Bessel Potentials

Section 3 necessary exponent strip from Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel
Potentials* (`arXiv:2603.15962v1`), proved under standard Lean axioms:

1. **Large-scale necessary upper exponent bound**:
   testing `𝒥_s` against smooth compactly supported radial Schwartz bumps at large radius `R` and
   integrating `G_s` over the fixed annulus `{1 / 2 ≤ ‖y‖ ≤ 1}` forces `1 / r ≤ 1 / p + 1 / q`
   whenever `𝒥_s` maps `𝓢(E, ℝ) × 𝓢(E, ℝ) → L^{r, ∞}(E)` boundedly with respect to `L^p × L^q`
   (`inv_r_le_inv_p_add_inv_q_of_schwartz_weak_bound`).
2. **Small-scale necessary lower exponent bound**:
   testing `𝒥_s` against `L^p`- and `L^q`-normalized short-scale Schwartz dilates `f_λ, g_λ` as
   `λ → ∞` and using the Riesz singularity lower bound `G_s(y) ≥ c ‖y‖^{s - dim E}` on `‖y‖ ≤ 1`
   forces `1 / p + 1 / q - s / dim E ≤ 1 / r`
   (`inv_p_add_inv_q_sub_div_le_inv_r_of_schwartz_weak_bound`).
3. **Admissible exponent strip**:
   combining both scaling regimes yields
   `IsAdmissibleExponentStrip (Module.finrank ℝ E : ℝ) s p q r` under weak-type boundedness on
   `𝓢(E, ℝ)` (`isAdmissibleExponentStrip_of_schwartz_weak_bound`), together with immediate
   corollaries for weak-type (`L^p × L^q → L^{r, ∞}`) and strong-type (`L^p × L^q → L^r`)
   boundedness on `MemLp` inputs.

## Main declarations

* `Papers.arxiv_2603_15962.inv_r_le_inv_p_add_inv_q_of_schwartz_weak_bound`.
* `Papers.arxiv_2603_15962.inv_p_add_inv_q_sub_div_le_inv_r_of_schwartz_weak_bound`.
* `Papers.arxiv_2603_15962.isAdmissibleExponentStrip_of_schwartz_weak_bound`.
* `Papers.arxiv_2603_15962.isAdmissibleExponentStrip_of_memLp_weak_bound`.
* `Papers.arxiv_2603_15962.isAdmissibleExponentStrip_of_memLp_strong_bound`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 3, `\label{prop:necessary-conds-weak}` and `\label{eq:necessary-strip}` (lines 227–333):
    `inv_r_le_inv_p_add_inv_q_of_schwartz_weak_bound`,
    `inv_p_add_inv_q_sub_div_le_inv_r_of_schwartz_weak_bound`,
    `isAdmissibleExponentStrip_of_schwartz_weak_bound`,
    `isAdmissibleExponentStrip_of_memLp_weak_bound`,
    `isAdmissibleExponentStrip_of_memLp_strong_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real SchwartzMap

section NecessaryConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Asymptotic power-comparison helper: if `K₁ * R ^ α ≤ K₂ * R ^ β` for all sufficiently large
real `R` with `K₁, K₂ > 0`, then `α ≤ β`. -/
private lemma le_of_forall_rpow_le {K₁ K₂ R₀ α β : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h : ∀ R : ℝ, R₀ ≤ R → K₁ * R ^ α ≤ K₂ * R ^ β) :
    α ≤ β := by
  by_contra hlt
  push Not at hlt
  have hδ : 0 < α - β := sub_pos.mpr hlt
  set base : ℝ := K₂ / K₁ + 1
  have hbase_gt : 1 < base := by simp only [base]; linarith [div_pos hK₂ hK₁]
  have hbase_pos : 0 < base := zero_lt_one.trans hbase_gt
  set M : ℝ := max (max R₀ 1) (base ^ (α - β)⁻¹)
  have hM_R₀ : R₀ ≤ M := (le_max_left R₀ 1).trans (le_max_left _ _)
  have hM_one : 1 ≤ M := (le_max_right R₀ 1).trans (le_max_left _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_one
  have hpow_ge : base ≤ M ^ (α - β) :=
    (Real.rpow_inv_rpow hbase_pos.le hδ.ne').symm.trans_le
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ.le)
  have hmul : K₁ * base * M ^ β ≤ K₁ * M ^ α := by
    calc K₁ * base * M ^ β
        ≤ K₁ * M ^ (α - β) * M ^ β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hK₁.le) (by positivity)
      _ = K₁ * M ^ α := by rw [mul_assoc, ← Real.rpow_add hM_pos, sub_add_cancel]
  have hstrict : K₂ * M ^ β < K₁ * base * M ^ β := by
    have h1 : K₁ * base = K₂ + K₁ := by simp only [base]; field_simp [hK₁.ne']
    nlinarith [Real.rpow_pos_of_pos hM_pos β]
  linarith [h M hM_R₀]

/-- Integrability of `y ↦ G_s(y) f(x - y) g(x + y)` for continuous bounded inputs `f, g` when
`0 < s`. -/
private lemma integrable_besselKernel_mul_shifts {s : ℝ} (hs : 0 < s) {f g : E → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) {Mf Mg : ℝ}
    (hf_bdd : ∀ z, ‖f z‖ ≤ Mf) (hg_bdd : ∀ z, ‖g z‖ ≤ Mg) (x : E) :
    Integrable (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) volume := by
  have hM_nonneg : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hf_bdd 0)
  refine ((integrable_besselKernel (E := E) hs).mul_const (Mf * Mg)).mono' ?_ ?_
  · exact (((integrable_besselKernel (E := E) hs).aestronglyMeasurable.mul
      (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
  · filter_upwards with y
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (besselKernel_nonneg hs y), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hf_bdd _) (hg_bdd _) (norm_nonneg _) hM_nonneg) (besselKernel_nonneg hs y)

private lemma volume_real_unitBall_pos : 0 < volume.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne

/-- Weak-`L^r` lower bound from a uniform pointwise lower bound `m ≤ h x` on an open ball
`ball 0 ρ` (`m > 0`, `ρ > 0`). -/
private lemma ofReal_ball_lower_le_eLorentzNorm {h : E → ℝ} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞) {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hpt : ∀ x ∈ ball (0 : E) ρ, m ≤ h x) :
    ENNReal.ofReal ((m / 2) *
        (ρ ^ (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1)) ^ (r⁻¹).toReal) ≤
      eLorentzNorm h r ∞ volume := by
  have hm2 : 0 < m / 2 := half_pos hm
  have hsub : ball (0 : E) ρ ⊆ {x : E | ENNReal.ofReal (m / 2) < ‖h x‖ₑ} := fun x hx ↦ by
    have hlt : m / 2 < ‖h x‖ :=
      ((half_lt_self hm).trans_le (hpt x hx)).trans_le (Real.le_norm_self (h x))
    rw [mem_ofPred_eq, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hm2.trans hlt)).mpr hlt
  have hv1_pos : 0 < volume.real (ball (0 : E) 1) := volume_real_unitBall_pos
  have hvol : volume (ball (0 : E) ρ) =
      ENNReal.ofReal (ρ ^ (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1)) := by
    rw [volume.addHaar_ball_of_pos (0 : E) hρ, ← Real.rpow_natCast,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def,
      ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((m / 2) *
          (ρ ^ (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1)) ^ (r⁻¹).toReal)
      = ENNReal.ofReal (m / 2) * volume (ball (0 : E) ρ) ^ (r⁻¹).toReal := by
        rw [ENNReal.ofReal_mul hm2.le, ← ENNReal.ofReal_rpow_of_pos (by positivity), ← hvol]
    _ ≤ ENNReal.ofReal (m / 2) *
          volume {x : E | ENNReal.ofReal (m / 2) < ‖h x‖ₑ} ^ (r⁻¹).toReal :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono hsub) ENNReal.toReal_nonneg)
    _ ≤ eLorentzNorm h r ∞ volume := by
        rw [eLorentzNorm_top_right_eq_iSup_meas_lt h hr0 hrtop volume]
        exact le_iSup₂_of_le (m / 2) (mem_Ioi.2 hm2) le_rfl

/-- Strict positivity of `∫ y in A, G_s(y) dy` on the fixed annulus
`A = {y : E | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1}` when `E` is nontrivial and `0 < s`. -/
private lemma setIntegral_annulus_besselKernel_pos [Nontrivial E] {s : ℝ} (hs : 0 < s) :
    0 < ∫ y in {y : E | (1 / 2 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 1}, besselKernel s y := by
  obtain ⟨v, hv⟩ := exists_norm_eq (E := E) (c := (3 / 4 : ℝ)) (by norm_num)
  have hsub : ball v (1 / 4) ⊆ {y : E | (1 / 2 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 1} := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    have htri1 : ‖y‖ ≤ ‖v‖ + ‖y - v‖ := by simpa [add_sub_cancel] using norm_add_le v (y - v)
    have htri2 : ‖v‖ ≤ ‖y‖ + ‖y - v‖ := by simpa [sub_sub_cancel] using norm_sub_le y (y - v)
    exact ⟨by linarith, by linarith⟩
  exact setIntegral_besselKernel_pos hs
    ((measure_ball_pos volume v (by norm_num : (0 : ℝ) < 1 / 4)).trans_le (measure_mono hsub))

/-- Uniform `L^p` upper bound for a smooth bump `φ : ContDiffBump (0 : E)` (`p ≠ 0`). -/
private lemma eLpNorm_contDiffBump_le (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) :
    eLpNorm (φ : E → ℝ) p volume ≤
      ENNReal.ofReal ((φ.rOut ^ (Module.finrank ℝ E : ℝ) *
        volume.real (ball (0 : E) 1)) ^ (p⁻¹).toReal) := by
  set S : Set E := closedBall (0 : E) φ.rOut
  have hS_pos : 0 < volume S :=
    (measure_ball_pos volume (0 : E) φ.rOut_pos).trans_le (measure_mono ball_subset_closedBall)
  have hdom : ∀ x : E, ‖(φ : E → ℝ) x‖ ≤ ‖S.indicator (fun _ : E ↦ (1 : ℝ)) x‖ := fun x ↦ by
    by_cases hx : x ∈ S
    · simp [hx, Real.norm_of_nonneg φ.nonneg, φ.le_one]
    · simp [hx, φ.zero_of_le_dist (not_le.mp (hx ∘ mem_closedBall.mpr)).le]
  have hrOut_pos : 0 < φ.rOut := φ.rOut_pos
  have hv1_pos : 0 < volume.real (ball (0 : E) 1) := volume_real_unitBall_pos
  have hvol : volume S =
      ENNReal.ofReal (φ.rOut ^ (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1)) := by
    rw [volume.addHaar_closedBall (0 : E) hrOut_pos.le, ← Real.rpow_natCast,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def,
      ← ENNReal.ofReal_mul (by positivity)]
  calc eLpNorm (φ : E → ℝ) p volume
      ≤ eLpNorm (S.indicator (fun _ : E ↦ (1 : ℝ))) p volume :=
        eLpNorm_mono φ.continuous.aestronglyMeasurable hdom
    _ = ‖(1 : ℝ)‖ₑ * volume S ^ (1 / p.toReal) :=
        eLpNorm_indicator_const' measurableSet_closedBall.nullMeasurableSet hS_pos.ne' hp0
    _ = ENNReal.ofReal ((φ.rOut ^ (Module.finrank ℝ E : ℝ) *
          volume.real (ball (0 : E) 1)) ^ (p⁻¹).toReal) := by
        rw [eNorm_one, one_mul, one_div, ← ENNReal.toReal_inv, hvol,
          ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- **Large-scale necessary upper exponent bound:**
for `0 < s < dim E`, `1 ≤ p, q ≤ ∞`, and `0 < r < ∞`, if `𝒥_s` satisfies a weak-type
`L^p × L^q → L^{r, ∞}` estimate on `𝓢(E, ℝ)`, then `1 / r ≤ 1 / p + 1 / q`. -/
theorem inv_r_le_inv_p_add_inv_q_of_schwartz_weak_bound
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ f g : 𝓢(E, ℝ),
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm (f : E → ℝ) p volume * eLpNorm (g : E → ℝ) q volume) :
    (r⁻¹).toReal ≤ (p⁻¹).toReal + (q⁻¹).toReal := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd_pos)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  obtain ⟨C, hC, hC_bound⟩ := hbound
  set A : Set E := {y : E | (1 / 2 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  set c₀ : ℝ := ∫ y in A, besselKernel s y
  have hc₀ : 0 < c₀ := setIntegral_annulus_besselKernel_pos hs
  set v₀ : ℝ := volume.real (ball (0 : E) 1)
  have hv₀ : 0 < v₀ := volume_real_unitBall_pos
  set K₁ : ℝ := (c₀ / 2) * ((2⁻¹ : ℝ) ^ d * v₀) ^ (r⁻¹).toReal
  set K₂ : ℝ := C * ((2 : ℝ) ^ d * v₀) ^ (p⁻¹).toReal * ((2 : ℝ) ^ d * v₀) ^ (q⁻¹).toReal
  have hscale : ∀ R : ℝ, 4 ≤ R →
      K₁ * R ^ (d * (r⁻¹).toReal) ≤ K₂ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal)) := by
    intro R hR4
    have hR_pos : 0 < R := by linarith
    let φ : ContDiffBump (0 : E) := ⟨R, 2 * R, hR_pos, by linarith⟩
    let F : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    have hF_bdd : ∀ z : E, ‖F z‖ ≤ 1 := fun z ↦ (Real.norm_of_nonneg φ.nonneg).trans_le φ.le_one
    have hpt : ∀ x ∈ ball (0 : E) (R / 2), c₀ ≤ bilinearBesselPotential s F F x := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx
      rw [bilinearBesselPotential_def]
      have hint := integrable_besselKernel_mul_shifts hs F.continuous F.continuous hF_bdd hF_bdd x
      have hnonneg : ∀ y : E, 0 ≤ besselKernel s y * F (x - y) * F (x + y) := fun y ↦
        mul_nonneg (mul_nonneg (besselKernel_nonneg hs y) φ.nonneg) φ.nonneg
      have hshift : ∀ z : E, ‖z‖ ≤ 1 → (F : E → ℝ) (x + z) = 1 := fun z hz ↦
        φ.one_of_mem_closedBall
          (mem_closedBall_zero_iff.mpr ((norm_add_le x z).trans (by linarith)))
      have hset_eq : ∫ y in A, besselKernel s y * F (x - y) * F (x + y) = c₀ :=
        setIntegral_congr_fun hA_meas fun y hy ↦ by
          rw [sub_eq_add_neg, hshift (-y) ((norm_neg y).trans_le hy.2), hshift y hy.2,
            mul_one, mul_one]
      exact hset_eq ▸ setIntegral_le_integral hint (ae_of_all _ hnonneg)
    have hlow : ENNReal.ofReal (K₁ * R ^ (d * (r⁻¹).toReal)) ≤
        eLorentzNorm (bilinearBesselPotential s F F) r ∞ volume := by
      refine (le_of_eq ?_).trans
        (ofReal_ball_lower_le_eLorentzNorm hr0 hrtop hc₀ (half_pos hR_pos) hpt)
      congr 1
      have hrew : (R / 2) ^ d * v₀ = ((2⁻¹ : ℝ) ^ d * v₀) * R ^ d := by
        rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by positivity)]; ring
      rw [hrew, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le]
      simp only [K₁]; ring
    have hup : eLorentzNorm (bilinearBesselPotential s F F) r ∞ volume ≤
        ENNReal.ofReal (K₂ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal))) := by
      have hp_le := eLpNorm_contDiffBump_le φ hp0
      have hq_le := eLpNorm_contDiffBump_le φ hq0
      refine (hC_bound F F).trans ((mul_le_mul' (mul_le_mul' le_rfl hp_le) hq_le).trans ?_)
      rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      change C * ((2 * R) ^ d * v₀) ^ (p⁻¹).toReal * ((2 * R) ^ d * v₀) ^ (q⁻¹).toReal = _
      have hpow : ∀ t : ℝ,
          ((2 * R) ^ d * v₀) ^ t = ((2 : ℝ) ^ d * v₀) ^ t * R ^ (d * t) := fun t ↦ by
        have hrew : (2 * R) ^ d * v₀ = ((2 : ℝ) ^ d * v₀) * R ^ d := by
          rw [Real.mul_rpow zero_le_two hR_pos.le]; ring
        rw [hrew, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le]
      rw [hpow (p⁻¹).toReal, hpow (q⁻¹).toReal]
      calc C * (((2 : ℝ) ^ d * v₀) ^ (p⁻¹).toReal * R ^ (d * (p⁻¹).toReal)) *
              (((2 : ℝ) ^ d * v₀) ^ (q⁻¹).toReal * R ^ (d * (q⁻¹).toReal))
          = K₂ * (R ^ (d * (p⁻¹).toReal) * R ^ (d * (q⁻¹).toReal)) := by simp only [K₂]; ring
        _ = K₂ * R ^ (d * ((p⁻¹).toReal + (q⁻¹).toReal)) := by rw [← Real.rpow_add hR_pos, mul_add]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hup)
  exact le_of_mul_le_mul_left (le_of_forall_rpow_le (by positivity) (by positivity) hscale) hd_pos

/-- Smooth `L^p`-normalized dilation `(x ↦ lam ^ (dim E * (p⁻¹).toReal) * φ₁(lam • x))` lifted to
`𝓢(E, ℝ)` for `1 ≤ lam`. -/
private def schwartzNormalizedDilate (φ₁ : ContDiffBump (0 : E)) (hφ₁ : φ₁.rOut ≤ 1)
    (p : ℝ≥0∞) {lam : ℝ} (hlam1 : 1 ≤ lam) : 𝓢(E, ℝ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : E ↦ lam ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) * φ₁ (lam • x))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hx_ball
      rw [mem_closedBall_zero_iff, not_le] at hx_ball
      have hdist : φ₁.rOut ≤ dist (lam • x) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hlam1)]
        exact hφ₁.trans (by nlinarith)
      exact hx (by simp [φ₁.zero_of_le_dist hdist]))
    (contDiff_const.mul (φ₁.contDiff.comp (contDiff_const.smul contDiff_id)))

/-- Exact `L^p` norm preservation for `schwartzNormalizedDilate` across all `p : ℝ≥0∞`. -/
private lemma eLpNorm_schwartzNormalizedDilate (φ₁ : ContDiffBump (0 : E)) (hφ₁ : φ₁.rOut ≤ 1)
    (p : ℝ≥0∞) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    eLpNorm (schwartzNormalizedDilate φ₁ hφ₁ p hlam1 : E → ℝ) p volume =
      eLpNorm (φ₁ : E → ℝ) p volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  set c : ℝ := lam ^ (d * (p⁻¹).toReal)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam_pos _
  have hfun : (schwartzNormalizedDilate φ₁ hφ₁ p hlam1 : E → ℝ) =
      c • fun x : E ↦ (φ₁ : E → ℝ) ((lam⁻¹)⁻¹ • x) := by
    ext x; simp [schwartzNormalizedDilate, c, d, inv_inv, smul_eq_mul]
  rw [hfun, eLpNorm_const_smul,
    Measure.eLpNorm_comp_inv_smul volume (φ₁ : E → ℝ) (inv_ne_zero hlam_pos.ne') p, ← mul_assoc]
  have hprod : ‖c‖ₑ * ENNReal.ofReal (|lam⁻¹| ^ (d / p.toReal)) = 1 := by
    rw [Real.eNorm_eq_ofReal hc_pos.le, abs_of_pos (inv_pos.mpr hlam_pos), div_eq_mul_inv,
      ← ENNReal.toReal_inv, Real.inv_rpow hlam_pos.le, ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
  rw [hprod, one_mul]

/-- Strict positivity and finiteness of `eLpNorm (φ₁ : E → ℝ) p volume` for `p ≠ 0`. -/
private lemma toReal_eLpNorm_contDiffBump_pos (φ₁ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    0 < (eLpNorm (φ₁ : E → ℝ) p volume).toReal := by
  let Φ : 𝓢(E, ℝ) := φ₁.hasCompactSupport.toSchwartzMap φ₁.contDiff
  set S : Set E := closedBall (0 : E) φ₁.rIn
  have hS_pos : 0 < volume S :=
    (measure_ball_pos volume (0 : E) φ₁.rIn_pos).trans_le (measure_mono ball_subset_closedBall)
  have hdom : ∀ x : E, ‖S.indicator (fun _ : E ↦ (1 : ℝ)) x‖ ≤ ‖(φ₁ : E → ℝ) x‖ := fun x ↦ by
    by_cases hx : x ∈ S
    · simp [hx, φ₁.one_of_mem_closedBall hx]
    · simp [hx]
  have hind_pos : 0 < eLpNorm (S.indicator (fun _ : E ↦ (1 : ℝ))) p volume := by
    rw [eLpNorm_indicator_const' measurableSet_closedBall.nullMeasurableSet hS_pos.ne' hp0,
      eNorm_one, one_mul]
    exact ENNReal.rpow_pos hS_pos measure_closedBall_lt_top.ne
  have hmeas_ind : AEStronglyMeasurable (S.indicator (fun _ : E ↦ (1 : ℝ))) volume :=
    (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable
  exact ENNReal.toReal_pos (hind_pos.trans_le (eLpNorm_mono hmeas_ind hdom)).ne'
    (Φ.memLp p volume).eLpNorm_lt_top.ne

/-- Small-scale pointwise Riesz lower bound for `𝒥_s(F_lam, G_lam)` on `ball 0 (4 * lam)⁻¹`. -/
private lemma besselPotential_schwartzNormalizedDilate_ge [Nontrivial E]
    {s : ℝ} (hs : 0 < s) {c_riesz : ℝ}
    (hriesz : ∀ y : E, y ≠ 0 → ‖y‖ ≤ 1 →
      c_riesz * ‖y‖ ^ (s - (Module.finrank ℝ E : ℝ)) ≤ besselKernel s y)
    (φ₁ : ContDiffBump (0 : E)) (hrIn : 1 / 2 ≤ φ₁.rIn) (hrOut : φ₁.rOut ≤ 1)
    (p q : ℝ≥0∞) {lam : ℝ} (hlam1 : 1 ≤ lam)
    {x : E} (hx : x ∈ ball (0 : E) (4 * lam)⁻¹) :
    let d : ℝ := (Module.finrank ℝ E : ℝ)
    c_riesz * (d * volume.real (ball (0 : E) 1) / s * (4⁻¹ : ℝ) ^ s) *
        lam ^ (d * (p⁻¹).toReal + d * (q⁻¹).toReal - s) ≤
      bilinearBesselPotential s
        (schwartzNormalizedDilate φ₁ hrOut p hlam1)
        (schwartzNormalizedDilate φ₁ hrOut q hlam1) x := by
  intro d
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  let F_lam : 𝓢(E, ℝ) := schwartzNormalizedDilate φ₁ hrOut p hlam1
  let G_lam : 𝓢(E, ℝ) := schwartzNormalizedDilate φ₁ hrOut q hlam1
  set ρ : ℝ := (4 * lam)⁻¹
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_one : ρ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [mem_ball_zero_iff] at hx
  rw [bilinearBesselPotential_def]
  have hnorm_le : ∀ (q' : ℝ≥0∞) (z : E),
      ‖schwartzNormalizedDilate φ₁ hrOut q' hlam1 z‖ ≤ lam ^ (d * (q'⁻¹).toReal) := fun q' z ↦ by
    change ‖lam ^ (d * (q'⁻¹).toReal) * φ₁ (lam • z)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg φ₁.nonneg]
    exact mul_le_of_le_one_right (by positivity) φ₁.le_one
  have hint := integrable_besselKernel_mul_shifts hs F_lam.continuous G_lam.continuous
    (hnorm_le p) (hnorm_le q) x
  have hnonneg : ∀ y : E, 0 ≤ besselKernel s y * F_lam (x - y) * G_lam (x + y) := fun y ↦
    mul_nonneg
      (mul_nonneg (besselKernel_nonneg hs y) (mul_nonneg (by positivity) φ₁.nonneg))
      (mul_nonneg (by positivity) φ₁.nonneg)
  have hset_le := setIntegral_le_integral (s := ball (0 : E) ρ) hint (ae_of_all _ hnonneg)
  have hshift_one : ∀ z : E, ‖z‖ < ρ → φ₁ (lam • (x + z)) = 1 := fun z hz ↦ by
    refine φ₁.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hsum : ‖x + z‖ ≤ 2 * ρ := (norm_add_le x z).trans (by linarith)
    have h12 : lam * (2 * ρ) = 1 / 2 := by simp only [ρ]; field_simp [hlam_pos.ne']; ring
    exact ((mul_le_mul_of_nonneg_left hsum hlam_pos.le).trans_eq h12).trans hrIn
  have hset_eq : ∫ y in ball (0 : E) ρ, besselKernel s y * F_lam (x - y) * G_lam (x + y) =
      lam ^ (d * (p⁻¹).toReal + d * (q⁻¹).toReal) * ∫ y in ball (0 : E) ρ, besselKernel s y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    rw [mem_ball_zero_iff] at hy
    change besselKernel s y * (lam ^ (d * (p⁻¹).toReal) * φ₁ (lam • (x - y))) *
        (lam ^ (d * (q⁻¹).toReal) * φ₁ (lam • (x + y))) = _
    rw [sub_eq_add_neg, hshift_one (-y) ((norm_neg y).trans_lt hy), hshift_one y hy,
      mul_one, mul_one, Real.rpow_add hlam_pos]
    ring
  have hriesz_int : c_riesz * ∫ y in ball (0 : E) ρ, ‖y‖ ^ (s - d) ≤
      ∫ y in ball (0 : E) ρ, besselKernel s y := by
    rw [← integral_const_mul]
    refine integral_mono_ae
      ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := s - d) (by linarith)
        (R := ρ)).const_mul c_riesz)
      (integrable_besselKernel (E := E) hs).integrableOn ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E))),
      self_mem_ae_restrict measurableSet_ball] with y hy0 hy_mem
    exact hriesz y hy0 ((mem_ball_zero_iff.mp hy_mem).le.trans hρ_le_one)
  have hrpow_eval : ∫ y in ball (0 : E) ρ, ‖y‖ ^ (s - d) =
      (d * volume.real (ball (0 : E) 1) / s * (4⁻¹ : ℝ) ^ s) * lam ^ (-s) := by
    rw [TauCeti.integral_norm_rpow_ball (mu := volume) (s := s - d) (by linarith) hρ_pos.le]
    have hρ_pow : ρ ^ s = (4⁻¹ : ℝ) ^ s * lam ^ (-s) := by
      simp only [ρ, mul_inv_rev]
      rw [mul_comm, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
    rw [show d + (s - d) = s by ring, hρ_pow]
    ring
  calc c_riesz * (d * volume.real (ball (0 : E) 1) / s * (4⁻¹ : ℝ) ^ s) *
          lam ^ (d * (p⁻¹).toReal + d * (q⁻¹).toReal - s)
      = lam ^ (d * (p⁻¹).toReal + d * (q⁻¹).toReal) *
          (c_riesz * ∫ y in ball (0 : E) ρ, ‖y‖ ^ (s - d)) := by
        rw [hrpow_eval, sub_eq_add_neg, Real.rpow_add hlam_pos]; ring
    _ ≤ lam ^ (d * (p⁻¹).toReal + d * (q⁻¹).toReal) *
          ∫ y in ball (0 : E) ρ, besselKernel s y :=
        mul_le_mul_of_nonneg_left hriesz_int (by positivity)
    _ ≤ ∫ y : E, besselKernel s y * F_lam (x - y) * G_lam (x + y) := hset_eq ▸ hset_le

/-- **Small-scale necessary lower exponent bound:**
for `0 < s < dim E`, `1 ≤ p, q ≤ ∞`, and `0 < r < ∞`, if `𝒥_s` satisfies a weak-type
`L^p × L^q → L^{r, ∞}` estimate on `𝓢(E, ℝ)`, then `1 / p + 1 / q - s / dim E ≤ 1 / r`. -/
theorem inv_p_add_inv_q_sub_div_le_inv_r_of_schwartz_weak_bound
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ f g : 𝓢(E, ℝ),
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm (f : E → ℝ) p volume * eLpNorm (g : E → ℝ) q volume) :
    (p⁻¹).toReal + (q⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) ≤ (r⁻¹).toReal := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd_pos)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  obtain ⟨C, hC, hC_bound⟩ := hbound
  obtain ⟨c_riesz, hc_riesz, hriesz⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  let φ₁ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let Φ₁ : 𝓢(E, ℝ) := φ₁.hasCompactSupport.toSchwartzMap φ₁.contDiff
  have hNp_top : eLpNorm (φ₁ : E → ℝ) p volume < ∞ := (Φ₁.memLp p volume).eLpNorm_lt_top
  have hNq_top : eLpNorm (φ₁ : E → ℝ) q volume < ∞ := (Φ₁.memLp q volume).eLpNorm_lt_top
  have hNp_pos : 0 < (eLpNorm (φ₁ : E → ℝ) p volume).toReal :=
    toReal_eLpNorm_contDiffBump_pos φ₁ hp0
  have hNq_pos : 0 < (eLpNorm (φ₁ : E → ℝ) q volume).toReal :=
    toReal_eLpNorm_contDiffBump_pos φ₁ hq0
  set v₀ : ℝ := volume.real (ball (0 : E) 1)
  have hv₀ : 0 < v₀ := volume_real_unitBall_pos
  set c₁ : ℝ := c_riesz * (d * v₀ / s * (4⁻¹ : ℝ) ^ s)
  have hc₁ : 0 < c₁ := by positivity
  set K₁ : ℝ := (c₁ / 2) * ((4⁻¹ : ℝ) ^ d * v₀) ^ (r⁻¹).toReal
  set K₂ : ℝ := C * (eLpNorm (φ₁ : E → ℝ) p volume).toReal *
    (eLpNorm (φ₁ : E → ℝ) q volume).toReal
  set γ : ℝ := d * (p⁻¹).toReal + d * (q⁻¹).toReal - s
  have hscale : ∀ lam : ℝ, 1 ≤ lam →
      K₁ * lam ^ (γ - d * (r⁻¹).toReal) ≤ K₂ * lam ^ (0 : ℝ) := by
    intro lam hlam1
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
    let F_lam : 𝓢(E, ℝ) := schwartzNormalizedDilate φ₁ le_rfl p hlam1
    let G_lam : 𝓢(E, ℝ) := schwartzNormalizedDilate φ₁ le_rfl q hlam1
    set ρ : ℝ := (4 * lam)⁻¹
    have hρ_pos : 0 < ρ := by positivity
    have hpt : ∀ x ∈ ball (0 : E) ρ, c₁ * lam ^ γ ≤ bilinearBesselPotential s F_lam G_lam x :=
      fun x hx ↦ besselPotential_schwartzNormalizedDilate_ge hs hriesz φ₁ le_rfl le_rfl p q hlam1 hx
    have hlow : ENNReal.ofReal (K₁ * lam ^ (γ - d * (r⁻¹).toReal)) ≤
        eLorentzNorm (bilinearBesselPotential s F_lam G_lam) r ∞ volume := by
      refine (le_of_eq ?_).trans
        (ofReal_ball_lower_le_eLorentzNorm hr0 hrtop (mul_pos hc₁ (Real.rpow_pos_of_pos hlam_pos γ))
          hρ_pos hpt)
      congr 1
      have hρ_pow : ρ ^ d * v₀ = ((4⁻¹ : ℝ) ^ d * v₀) * lam ^ (-d) := by
        simp only [ρ, mul_inv_rev]
        rw [mul_comm, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
        ring
      rw [hρ_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlam_pos.le]
      calc K₁ * lam ^ (γ - d * (r⁻¹).toReal)
          = (c₁ / 2) * ((4⁻¹ : ℝ) ^ d * v₀) ^ (r⁻¹).toReal *
              (lam ^ γ * lam ^ (-d * (r⁻¹).toReal)) := by
            simp only [K₁]
            rw [show γ - d * (r⁻¹).toReal = γ + (-d * (r⁻¹).toReal) by ring,
              Real.rpow_add hlam_pos, mul_assoc]
        _ = c₁ * lam ^ γ / 2 * (((4⁻¹ : ℝ) ^ d * v₀) ^ (r⁻¹).toReal *
              lam ^ (-d * (r⁻¹).toReal)) := by ring
    have hup : eLorentzNorm (bilinearBesselPotential s F_lam G_lam) r ∞ volume ≤
        ENNReal.ofReal (K₂ * lam ^ (0 : ℝ)) := by
      refine (hC_bound F_lam G_lam).trans (le_of_eq ?_)
      rw [eLpNorm_schwartzNormalizedDilate, eLpNorm_schwartzNormalizedDilate, Real.rpow_zero,
        mul_one, ← ENNReal.ofReal_toReal hNp_top.ne, ← ENNReal.ofReal_toReal hNq_top.ne,
        ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hup)
  have hexp_le := le_of_forall_rpow_le (by positivity) (by positivity) hscale
  have hmul_le : d * ((p⁻¹).toReal + (q⁻¹).toReal - s / d) ≤ d * (r⁻¹).toReal := by
    have hrew : d * ((p⁻¹).toReal + (q⁻¹).toReal - s / d) = γ := by
      simp only [γ]; field_simp [hd_pos.ne']
    linarith
  exact le_of_mul_le_mul_left hmul_le hd_pos

/-- **Necessary exponent strip for Schwartz weak-type boundedness:**
for `0 < s < dim E`, `1 ≤ p, q ≤ ∞`, and `0 < r < ∞`, if there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^{r, ∞}} ≤ C ‖f‖_{L^p} ‖g‖_{L^q}` for all `f, g ∈ 𝓢(E, ℝ)`, then
`1 / p + 1 / q - s / dim E ≤ 1 / r ≤ 1 / p + 1 / q`. -/
theorem isAdmissibleExponentStrip_of_schwartz_weak_bound
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ f g : 𝓢(E, ℝ),
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm (f : E → ℝ) p volume * eLpNorm (g : E → ℝ) q volume) :
    IsAdmissibleExponentStrip (Module.finrank ℝ E : ℝ) s p q r :=
  (isAdmissibleExponentStrip_iff _ _ _ _ _).mpr
    ⟨inv_p_add_inv_q_sub_div_le_inv_r_of_schwartz_weak_bound hs hsd hp hq hr0 hrtop hbound,
      inv_r_le_inv_p_add_inv_q_of_schwartz_weak_bound hs hsd hp hq hr0 hrtop hbound⟩

/-- **Necessary exponent strip for weak-type `L^p × L^q → L^{r, ∞}` boundedness on `MemLp`
inputs:** if `𝒥_s` satisfies a weak-type `L^{r, ∞}` bound
for all `MemLp f p volume` and `MemLp g q volume`, then `(p, q, r)` lies in the admissible strip
`1 / p + 1 / q - s / dim E ≤ 1 / r ≤ 1 / p + 1 / q`. -/
theorem isAdmissibleExponentStrip_of_memLp_weak_bound
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume) :
    IsAdmissibleExponentStrip (Module.finrank ℝ E : ℝ) s p q r := by
  obtain ⟨C, hC, hC_bound⟩ := hbound
  exact isAdmissibleExponentStrip_of_schwartz_weak_bound hs hsd hp hq hr0 hrtop
    ⟨C, hC, fun f g ↦ hC_bound f g (f.memLp p volume) (g.memLp q volume)⟩

/-- **Necessary exponent strip for strong-type `L^p × L^q → L^r` boundedness on `MemLp`
inputs:** if `𝒥_s` satisfies a strong-type `L^r` bound for
all `MemLp f p volume` and `MemLp g q volume`, then `(p, q, r)` lies in the admissible strip
`1 / p + 1 / q - s / dim E ≤ 1 / r ≤ 1 / p + 1 / q`. -/
theorem isAdmissibleExponentStrip_of_memLp_strong_bound
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume) :
    IsAdmissibleExponentStrip (Module.finrank ℝ E : ℝ) s p q r := by
  obtain ⟨C, hC, hC_bound⟩ := hbound
  refine isAdmissibleExponentStrip_of_memLp_weak_bound hs hsd hp hq hr0 hrtop
    ⟨C, hC, fun f g hf hg ↦ ?_⟩
  have hmeas :=
    aestronglyMeasurable_bilinearBesselPotential hs hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact (eLorentzNorm_top_right_le_same _ r volume).trans
    ((eLorentzNorm_same_eq_eLpNorm hmeas r).le.trans (hC_bound f g hf hg))

end NecessaryConditions

end Papers.arxiv_2603_15962
