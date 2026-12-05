module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.PhaseProfile
public import Papers.arxiv_2608_19886.ReturnMap

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Local Phase Densities and Logarithmic-Density Integrals

Exact piecewise affine formulas for the first-order local phase densities `g_{1, m}(θ)`
(`m ∈ {1, 2, 3, 5}`) on `J = [α, β]`, their nonvanishing and nonconstancy on `J`, and the
closed-form evaluation of the four logarithmic-density integrals
`∫_α^β g_{1, m}(θ) / (θ * (1 - θ)) dθ` from the proof of Corollary `cor:first-density` of
Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **First-return cell identity**: `phaseEvent_one_eq_firstReturnTime`.
* **Piecewise affine table on `J = [α, β]`**:
  `localDensity_one_one_of_le_inv_sq`, `localDensity_one_two_of_le_inv_sq`,
  `localDensity_one_three_of_le_inv_sq`, `localDensity_one_five_of_le_inv_sq`,
  `localDensity_one_one_of_inv_sq_le`, `localDensity_one_two_of_inv_sq_le`,
  `localDensity_one_three_of_inv_sq_le`, `localDensity_one_five_of_inv_sq_le`,
  `localDensity_one_one_of_inv_le`, `localDensity_one_two_of_inv_le`,
  `localDensity_one_three_of_inv_le`, `localDensity_one_five_of_inv_le`.
* **Nonvanishing and nonconstancy on `J`**: `localDensity_one_ne_zero_on_J`,
  `localDensity_one_not_const_on_J`.
* **Exact antiderivative and closed-form integrals**:
  `intervalIntegral_affine_div_mul_sub`, `integral_localDensity_one_one`,
  `integral_localDensity_one_two`, `integral_localDensity_one_three`,
  `integral_localDensity_one_five`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Proof of Corollary `\label{cor:first-density}`: first-return cell identification
    `phaseEvent_one_eq_firstReturnTime`, piecewise affine table of `g_m = g_{1, m}` on `J`,
    nonvanishing and nonconstancy on `J`, affine antiderivative
    `intervalIntegral_affine_div_mul_sub`, and exact integrals `integral_localDensity_one_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter MeasureTheory Set
open scoped Topology goldenRatio

/-! ### 1. Golden-ratio breakpoint inequalities and first-return cell identity -/
section FirstReturnCell

private lemma inv_phi_pos : (0 : ℝ) < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private lemma inv_phi_pow_pos (k : ℕ) : (0 : ℝ) < φ⁻¹ ^ k := pow_pos inv_phi_pos k

private lemma inv_phi_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma inv_phi_pow_add (k : ℕ) : φ⁻¹ ^ (k + 2) + φ⁻¹ ^ (k + 1) = φ⁻¹ ^ k := by
  calc φ⁻¹ ^ (k + 2) + φ⁻¹ ^ (k + 1) = φ⁻¹ ^ k * (φ⁻¹ ^ 2 + φ⁻¹) := by ring
    _ = φ⁻¹ ^ k * 1 := by rw [inv_goldenRatio_sq]; ring
    _ = φ⁻¹ ^ k := mul_one _

private lemma inv_phi_pow_cube_lt_alpha : φ⁻¹ ^ 3 < alphaConst := by
  have hsqrt : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : √5 < φ ^ 2 := by rw [Real.goldenRatio_sq, Real.goldenRatio]; linarith
  rw [alphaConst_def, show φ⁻¹ ^ 3 = φ⁻¹ / φ ^ 2 by field_simp [Real.goldenRatio_ne_zero]]
  exact div_lt_div_of_pos_left inv_phi_pos (by positivity) hphi2

private lemma inv_phi_pow_four_lt_alpha : φ⁻¹ ^ 4 < alphaConst := by
  have h43 : φ⁻¹ ^ 4 < φ⁻¹ ^ 3 := by linarith [inv_phi_pow_add 3, inv_phi_pow_pos 5]
  exact h43.trans inv_phi_pow_cube_lt_alpha

private lemma alphaConst_lt_inv_phi_sq : alphaConst < φ⁻¹ ^ 2 := by
  have h1 : (1 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hphi : φ < √5 := by rw [Real.goldenRatio]; linarith
  rw [alphaConst_def, show φ⁻¹ ^ 2 = φ⁻¹ / φ by field_simp [Real.goldenRatio_ne_zero]]
  exact div_lt_div_of_pos_left inv_phi_pos Real.goldenRatio_pos hphi

private lemma inv_phi_sq_lt_inv_phi : φ⁻¹ ^ 2 < φ⁻¹ := by
  linarith [inv_phi_pow_add 1, inv_phi_pow_pos 3]

private lemma inv_phi_lt_betaConst : φ⁻¹ < betaConst := by
  have hsqrt : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : √5 < φ ^ 2 := by rw [Real.goldenRatio_sq, Real.goldenRatio]; linarith
  rw [betaConst_def, lt_div_iff₀ (by positivity)]
  calc φ⁻¹ * √5 < φ⁻¹ * φ ^ 2 := mul_lt_mul_of_pos_left hphi2 inv_phi_pos
    _ = φ := by field_simp [Real.goldenRatio_ne_zero]

private lemma mem_rotInterval_zero_iff {θ z : ℝ} (hθ1 : θ ≤ 1) :
    z ∈ rotInterval 0 θ ↔ z ∈ Set.Ico (0 : ℝ) θ := by
  rw [mem_rotInterval_iff, Set.mem_Ico, Set.mem_Ico, Nat.cast_zero, zero_mul, add_zero]
  constructor
  · rintro ⟨⟨hz0, hz1⟩, hlt⟩
    rw [Int.fract_eq_self.mpr ⟨hz0, hz1⟩] at hlt; exact ⟨hz0, hlt⟩
  · rintro ⟨hz0, hzθ⟩
    have hz1 : z < 1 := hzθ.trans_le hθ1
    exact ⟨⟨hz0, hz1⟩, by rwa [Int.fract_eq_self.mpr ⟨hz0, hz1⟩]⟩

/-- For `α < θ < β` and `m ≥ 1`, the first-order phase event `phaseEvent 1 m θ` equals the
first-return cell `{z ∈ [0, θ) | firstReturnTime θ z = m}`. -/
theorem phaseEvent_one_eq_firstReturnTime {θ : ℝ} {m : ℕ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < betaConst) (hm : 1 ≤ m) :
    phaseEvent 1 m θ = {z ∈ Set.Ico 0 θ | firstReturnTime θ z = m} := by
  have hθ_lt1 : θ < 1 := hθ2.trans betaConst_lt_one
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  ext z
  rw [mem_phaseEvent_iff, mem_rotInterval_zero_iff hθ_lt1.le, Set.mem_sep_iff]
  constructor
  · rintro ⟨hzIco, hzm, hsum⟩
    refine ⟨hzIco, ?_⟩
    have hz1 : z < 1 := hzIco.2.trans hθ_lt1
    have hsplit : (∑ h ∈ Finset.range (k + 1 + 1),
        (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) =
        (rotInterval 0 θ).indicator (fun _ ↦ (1 : ℕ)) z +
        (∑ h ∈ Finset.range k, (rotInterval (h + 1) θ).indicator (fun _ ↦ (1 : ℕ)) z) +
        (rotInterval (k + 1) θ).indicator (fun _ ↦ (1 : ℕ)) z := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring
    have hz0_mem : z ∈ rotInterval 0 θ := (mem_rotInterval_zero_iff hθ_lt1.le).mpr hzIco
    rw [hsplit, Set.indicator_of_mem hz0_mem, Set.indicator_of_mem hzm] at hsum
    have hmid : (∑ h ∈ Finset.range k,
        (rotInterval (h + 1) θ).indicator (fun _ ↦ (1 : ℕ)) z) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hmid
    have hret_m : rotPhi^[k + 1] z < θ := by
      rw [rotPhi_iterate hzIco.1 hz1 (k + 1)]; exact (mem_rotInterval_iff.mp hzm).2
    have hmin : ∀ j, 1 ≤ j → j < k + 1 → θ ≤ rotPhi^[j] z := by
      intro j hj1 hjk
      have hj0 := hmid (j - 1) (Finset.mem_range.mpr (by omega))
      rw [show j - 1 + 1 = j by omega] at hj0
      by_contra hlt; push Not at hlt
      have hjmem : z ∈ rotInterval j θ := by
        rw [mem_rotInterval_iff]
        exact ⟨⟨hzIco.1, hz1⟩, by rwa [← rotPhi_iterate hzIco.1 hz1 j]⟩
      rw [Set.indicator_of_mem hjmem] at hj0; exact one_ne_zero hj0
    obtain ⟨hr1, hrm, hrmin⟩ := firstReturnTime_spec hθ1 hθ2 hzIco.1 hzIco.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr (hmin _ hr1 hlt) hrm
    · exact not_lt.mpr (hrmin (k + 1) (by omega) hgt) hret_m
  · rintro ⟨hzIco, hret⟩
    have hz1 : z < 1 := hzIco.2.trans hθ_lt1
    obtain ⟨_, hrm, hrmin⟩ := firstReturnTime_spec hθ1 hθ2 hzIco.1 hzIco.2
    rw [hret] at hrm hrmin
    have hz0_mem : z ∈ rotInterval 0 θ := (mem_rotInterval_zero_iff hθ_lt1.le).mpr hzIco
    have hzm : z ∈ rotInterval (k + 1) θ := by
      rw [mem_rotInterval_iff]
      exact ⟨⟨hzIco.1, hz1⟩, by rwa [← rotPhi_iterate hzIco.1 hz1 (k + 1)]⟩
    refine ⟨hzIco, hzm, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Set.indicator_of_mem hz0_mem,
      Set.indicator_of_mem hzm]
    have hmid : (∑ h ∈ Finset.range k,
        (rotInterval (h + 1) θ).indicator (fun _ ↦ (1 : ℕ)) z) = 0 := by
      refine Finset.sum_eq_zero fun h hh ↦ Set.indicator_of_notMem ?_ _
      intro hmem
      have hge := hrmin (h + 1) (by omega) (by rw [Finset.mem_range] at hh; omega)
      rw [rotPhi_iterate hzIco.1 hz1 (h + 1)] at hge
      exact not_lt.mpr hge (mem_rotInterval_iff.mp hmem).2
    rw [hmid]

end FirstReturnCell

/-! ### 2. Exact piecewise affine formulas for `localDensity 1 m θ` on `J = [α, β]` -/
section PiecewiseTable

private lemma volume_Ico_toReal {a b : ℝ} (hab : a ≤ b) :
    (MeasureTheory.volume (Set.Ico a b)).toReal = b - a := by
  rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma eqOn_Icc_of_eqOn_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∀ x ∈ Set.Icc a b, f x = g x := by
  intro x hx
  have hcl : x ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
  have : (𝓝[Set.Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf' : Tendsto f (𝓝[Set.Ioo a b] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)
  have hg' : Tendsto g (𝓝[Set.Ioo a b] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)
  exact tendsto_nhds_unique hf'
    (hg'.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hfg y hy).symm))

private lemma localDensity_contOn_sub {a b : ℝ} (m : ℕ)
    (ha : alphaConst ≤ a) (hb : b ≤ betaConst) :
    ContinuousOn (localDensity 1 m) (Set.Icc a b) :=
  (localDensity_continuousOn_J 1 m).mono fun _ hx ↦
    mem_JInterval_iff.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩

private lemma localDensity_one_eq_zero_of_ne {θ : ℝ} {m : ℕ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < betaConst) (hm : 1 ≤ m)
    (hne : ∀ z, 0 ≤ z → z < θ → firstReturnTime θ z ≠ m) :
    localDensity 1 m θ = 0 := by
  rw [localDensity_def, phaseEvent_one_eq_firstReturnTime hθ1 hθ2 hm]
  have hempty : {z ∈ Set.Ico (0 : ℝ) θ | firstReturnTime θ z = m} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hz ↦ hne z hz.1 hz.2
  rw [hempty, measure_empty, ENNReal.toReal_zero]

private lemma localDensity_one_eq_sub_of_Ico (m : ℕ) {θ a b : ℝ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < betaConst) (hm : 1 ≤ m) (hab : a ≤ b)
    (hset : {z ∈ Set.Ico (0 : ℝ) θ | firstReturnTime θ z = m} = Set.Ico a b) :
    localDensity 1 m θ = b - a := by
  rw [localDensity_def, phaseEvent_one_eq_firstReturnTime hθ1 hθ2 hm, hset, volume_Ico_toReal hab]

private lemma localDensity_one_one_Ioo_case1 {θ : ℝ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < φ⁻¹ ^ 2) : localDensity 1 1 θ = 0 :=
  localDensity_one_eq_zero_of_ne hθ1 (hθ2.trans (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst))
    le_rfl fun z hz0 hzθ ↦ by rw [firstReturnTime_case1 hθ1 hθ2.le hz0 hzθ]; split_ifs <;> decide

private lemma localDensity_one_two_Ioo_case1 {θ : ℝ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < φ⁻¹ ^ 2) : localDensity 1 2 θ = θ - φ⁻¹ ^ 3 := by
  have h := localDensity_one_eq_sub_of_Ico 2 hθ1
    (hθ2.trans (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst)) (by decide)
    (by linarith [inv_phi_pow_cube_lt_alpha] : (0 : ℝ) ≤ θ - φ⁻¹ ^ 3) (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
      · rintro ⟨hz, hr⟩
        rw [firstReturnTime_case1 hθ1 hθ2.le hz.1 hz.2] at hr
        split_ifs at hr with h1 h2
        · exact ⟨hz.1, h1⟩
        · exact absurd hr (by decide)
        · exact absurd hr (by decide)
      · rintro ⟨hz0, hlt⟩
        have hzθ : z < θ := by linarith [inv_phi_pow_pos 3]
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case1 hθ1 hθ2.le hz0 hzθ, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)])
  linarith

private lemma localDensity_one_three_Ioo_case1 {θ : ℝ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < φ⁻¹ ^ 2) : localDensity 1 3 θ = θ - φ⁻¹ ^ 4 := by
  have hle4 : θ - φ⁻¹ ^ 3 ≤ φ⁻¹ ^ 4 := by linarith [inv_phi_pow_add 2]
  exact localDensity_one_eq_sub_of_Ico 3 hθ1
    (hθ2.trans (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst)) (by decide)
    (by linarith [inv_phi_pow_four_lt_alpha]) (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
      · rintro ⟨hz, hr⟩
        rw [firstReturnTime_case1 hθ1 hθ2.le hz.1 hz.2] at hr
        split_ifs at hr with h1 h2
        · exact absurd hr (by decide)
        · exact absurd hr (by decide)
        · exact ⟨le_of_not_gt h2, hz.2⟩
      · rintro ⟨hz4, hzθ⟩
        have hz0 : 0 ≤ z := (inv_phi_pow_pos 4).le.trans hz4
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case1 hθ1 hθ2.le hz0 hzθ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hle4.trans hz4))),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hz4))])

private lemma localDensity_one_five_Ioo_case1 {θ : ℝ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < φ⁻¹ ^ 2) : localDensity 1 5 θ = φ⁻¹ ^ 2 - θ := by
  have hle4 : θ - φ⁻¹ ^ 3 ≤ φ⁻¹ ^ 4 := by linarith [inv_phi_pow_add 2]
  have h := localDensity_one_eq_sub_of_Ico 5 hθ1
    (hθ2.trans (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst)) (by decide) hle4 (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
      · rintro ⟨hz, hr⟩
        rw [firstReturnTime_case1 hθ1 hθ2.le hz.1 hz.2] at hr
        split_ifs at hr with h1 h2
        · exact absurd hr (by decide)
        · exact ⟨le_of_not_gt h1, h2⟩
        · exact absurd hr (by decide)
      · rintro ⟨hzlo, hz4⟩
        have hz0 : 0 ≤ z := by linarith [inv_phi_pow_cube_lt_alpha]
        have hzθ : z < θ := hz4.trans (inv_phi_pow_four_lt_alpha.trans hθ1)
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case1 hθ1 hθ2.le hz0 hzθ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hzlo)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hz4 h)])
  linarith [inv_phi_pow_add 2]

private lemma localDensity_one_one_Ioo_case2 {θ : ℝ}
    (hθ1 : φ⁻¹ ^ 2 < θ) (hθ2 : θ < φ⁻¹) : localDensity 1 1 θ = θ - φ⁻¹ ^ 2 := by
  have hle2 : θ - φ⁻¹ ^ 3 ≤ φ⁻¹ ^ 2 := by linarith [inv_phi_pow_add 1]
  exact localDensity_one_eq_sub_of_Ico 1 (alphaConst_lt_inv_phi_sq.trans hθ1)
    (hθ2.trans inv_phi_lt_betaConst) le_rfl hθ1.le (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
      · rintro ⟨hz, hr⟩
        rw [firstReturnTime_case2 hθ1 hθ2.le hz.1 hz.2] at hr
        split_ifs at hr with h1 h2
        · exact absurd hr (by decide)
        · exact absurd hr (by decide)
        · exact ⟨le_of_not_gt h2, hz.2⟩
      · rintro ⟨hz2, hzθ⟩
        have hz0 : 0 ≤ z := (inv_phi_pow_pos 2).le.trans hz2
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case2 hθ1 hθ2.le hz0 hzθ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hle2.trans hz2))),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hz2))])

private lemma localDensity_one_two_Ioo_case2 {θ : ℝ}
    (hθ1 : φ⁻¹ ^ 2 < θ) (hθ2 : θ < φ⁻¹) : localDensity 1 2 θ = θ - φ⁻¹ ^ 3 := by
  have h := localDensity_one_eq_sub_of_Ico 2 (alphaConst_lt_inv_phi_sq.trans hθ1)
    (hθ2.trans inv_phi_lt_betaConst) (by decide)
    (by linarith [inv_phi_pow_cube_lt_alpha, alphaConst_lt_inv_phi_sq] : (0 : ℝ) ≤ θ - φ⁻¹ ^ 3) (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
      · rintro ⟨hz, hr⟩
        rw [firstReturnTime_case2 hθ1 hθ2.le hz.1 hz.2] at hr
        split_ifs at hr with h1 h2
        · exact ⟨hz.1, h1⟩
        · exact absurd hr (by decide)
        · exact absurd hr (by decide)
      · rintro ⟨hz0, hlt⟩
        have hzθ : z < θ := by linarith [inv_phi_pow_pos 3]
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case2 hθ1 hθ2.le hz0 hzθ, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)])
  linarith

private lemma localDensity_one_three_Ioo_case2 {θ : ℝ}
    (hθ1 : φ⁻¹ ^ 2 < θ) (hθ2 : θ < φ⁻¹) : localDensity 1 3 θ = φ⁻¹ - θ := by
  have hle2 : θ - φ⁻¹ ^ 3 ≤ φ⁻¹ ^ 2 := by linarith [inv_phi_pow_add 1]
  have h := localDensity_one_eq_sub_of_Ico 3 (alphaConst_lt_inv_phi_sq.trans hθ1)
    (hθ2.trans inv_phi_lt_betaConst) (by decide) hle2 (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
      · rintro ⟨hz, hr⟩
        rw [firstReturnTime_case2 hθ1 hθ2.le hz.1 hz.2] at hr
        split_ifs at hr with h1 h2
        · exact absurd hr (by decide)
        · exact ⟨le_of_not_gt h1, h2⟩
        · exact absurd hr (by decide)
      · rintro ⟨hzlo, hz2⟩
        have hz0 : 0 ≤ z := by linarith [inv_phi_pow_cube_lt_alpha, alphaConst_lt_inv_phi_sq]
        have hzθ : z < θ := hz2.trans hθ1
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case2 hθ1 hθ2.le hz0 hzθ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hzlo)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hz2 h)])
  linarith [inv_phi_pow_add 1]

private lemma localDensity_one_five_Ioo_case2 {θ : ℝ}
    (hθ1 : φ⁻¹ ^ 2 < θ) (hθ2 : θ < φ⁻¹) : localDensity 1 5 θ = 0 :=
  localDensity_one_eq_zero_of_ne (alphaConst_lt_inv_phi_sq.trans hθ1)
    (hθ2.trans inv_phi_lt_betaConst) (by decide) fun z hz0 hzθ ↦ by
      rw [firstReturnTime_case2 hθ1 hθ2.le hz0 hzθ]; split_ifs <;> decide

private lemma localDensity_one_one_Ioo_case3 {θ : ℝ}
    (hθ1 : φ⁻¹ < θ) (hθ2 : θ < betaConst) : localDensity 1 1 θ = 2 * θ - 1 := by
  have hθa : alphaConst < θ := (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).trans hθ1
  have hgap : θ - φ⁻¹ < φ⁻¹ ^ 2 := by linarith [hθ2.trans betaConst_lt_one, inv_goldenRatio_sq]
  rw [localDensity_def, phaseEvent_one_eq_firstReturnTime hθa hθ2 le_rfl]
  have hset : {z ∈ Set.Ico (0 : ℝ) θ | firstReturnTime θ z = 1} =
      Set.Ico 0 (θ - φ⁻¹) ∪ Set.Ico (φ⁻¹ ^ 2) θ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]; constructor
    · rintro ⟨hz, hr⟩
      rw [firstReturnTime_case3 hθ1 hθ2 hz.1 hz.2] at hr
      split_ifs at hr with h1
      · rcases h1 with ha | hb
        · exact Or.inl ⟨hz.1, ha⟩
        · exact Or.inr ⟨hb, hz.2⟩
      · exact absurd hr (by decide)
    · rintro (⟨hz0, hz⟩ | ⟨hz2, hzθ⟩)
      · have hzθ : z < θ := by linarith [inv_phi_pos]
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case3 hθ1 hθ2 hz0 hzθ,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hz) h)]
      · have hz0 : 0 ≤ z := (inv_phi_pow_pos 2).le.trans hz2
        refine ⟨⟨hz0, hzθ⟩, ?_⟩
        rw [firstReturnTime_case3 hθ1 hθ2 hz0 hzθ,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hz2) h)]
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (θ - φ⁻¹)) (Set.Ico (φ⁻¹ ^ 2) θ) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [hset, measure_union hdisj measurableSet_Ico,
    ENNReal.toReal_add (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
    volume_Ico_toReal (sub_nonneg.mpr hθ1.le),
    volume_Ico_toReal (inv_phi_sq_lt_inv_phi.trans hθ1).le]
  linarith [inv_goldenRatio_sq]

private lemma localDensity_one_two_Ioo_case3 {θ : ℝ}
    (hθ1 : φ⁻¹ < θ) (hθ2 : θ < betaConst) : localDensity 1 2 θ = 1 - θ := by
  have hθa : alphaConst < θ := (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).trans hθ1
  have hgap : θ - φ⁻¹ ≤ φ⁻¹ ^ 2 := by linarith [hθ2.trans betaConst_lt_one, inv_goldenRatio_sq]
  have h := localDensity_one_eq_sub_of_Ico 2 hθa hθ2 (by decide) hgap (by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
    · rintro ⟨hz, hr⟩
      rw [firstReturnTime_case3 hθ1 hθ2 hz.1 hz.2] at hr
      split_ifs at hr with h1
      · exact absurd hr (by decide)
      · push Not at h1; exact h1
    · rintro ⟨hzlo, hz2⟩
      have hz0 : 0 ≤ z := (sub_nonneg.mpr hθ1.le).trans hzlo
      have hzθ : z < θ := hz2.trans (inv_phi_sq_lt_inv_phi.trans hθ1)
      refine ⟨⟨hz0, hzθ⟩, ?_⟩
      rw [firstReturnTime_case3 hθ1 hθ2 hz0 hzθ,
        ite_eq_right_iff.mpr fun h ↦ by rcases h with ha | hb <;> linarith])
  linarith [inv_goldenRatio_sq]

private lemma localDensity_one_three_Ioo_case3 {θ : ℝ}
    (hθ1 : φ⁻¹ < θ) (hθ2 : θ < betaConst) : localDensity 1 3 θ = 0 :=
  localDensity_one_eq_zero_of_ne ((alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).trans hθ1)
    hθ2 (by decide) fun z hz0 hzθ ↦ by
      rw [firstReturnTime_case3 hθ1 hθ2 hz0 hzθ]; split_ifs <;> decide

private lemma localDensity_one_five_Ioo_case3 {θ : ℝ}
    (hθ1 : φ⁻¹ < θ) (hθ2 : θ < betaConst) : localDensity 1 5 θ = 0 :=
  localDensity_one_eq_zero_of_ne ((alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).trans hθ1)
    hθ2 (by decide) fun z hz0 hzθ ↦ by
      rw [firstReturnTime_case3 hθ1 hθ2 hz0 hzθ]; split_ifs <;> decide

/-- On `[α, φ⁻¹ ^ 2]`, `g_{1, 1}(θ) = 0`. -/
theorem localDensity_one_one_of_le_inv_sq {θ : ℝ}
    (h1 : alphaConst ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹ ^ 2) :
    localDensity 1 1 θ = 0 :=
  eqOn_Icc_of_eqOn_Ioo alphaConst_lt_inv_phi_sq
    (localDensity_contOn_sub 1 le_rfl (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst).le)
    continuousOn_const (fun _ hx ↦ localDensity_one_one_Ioo_case1 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[α, φ⁻¹ ^ 2]`, `g_{1, 2}(θ) = θ - φ⁻¹ ^ 3`. -/
theorem localDensity_one_two_of_le_inv_sq {θ : ℝ}
    (h1 : alphaConst ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹ ^ 2) :
    localDensity 1 2 θ = θ - Real.goldenRatio⁻¹ ^ 3 :=
  eqOn_Icc_of_eqOn_Ioo alphaConst_lt_inv_phi_sq
    (localDensity_contOn_sub 2 le_rfl (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst).le)
    (continuous_id.sub continuous_const).continuousOn
    (fun _ hx ↦ localDensity_one_two_Ioo_case1 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[α, φ⁻¹ ^ 2]`, `g_{1, 3}(θ) = θ - φ⁻¹ ^ 4`. -/
theorem localDensity_one_three_of_le_inv_sq {θ : ℝ}
    (h1 : alphaConst ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹ ^ 2) :
    localDensity 1 3 θ = θ - Real.goldenRatio⁻¹ ^ 4 :=
  eqOn_Icc_of_eqOn_Ioo alphaConst_lt_inv_phi_sq
    (localDensity_contOn_sub 3 le_rfl (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst).le)
    (continuous_id.sub continuous_const).continuousOn
    (fun _ hx ↦ localDensity_one_three_Ioo_case1 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[α, φ⁻¹ ^ 2]`, `g_{1, 5}(θ) = φ⁻¹ ^ 2 - θ`. -/
theorem localDensity_one_five_of_le_inv_sq {θ : ℝ}
    (h1 : alphaConst ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹ ^ 2) :
    localDensity 1 5 θ = Real.goldenRatio⁻¹ ^ 2 - θ :=
  eqOn_Icc_of_eqOn_Ioo alphaConst_lt_inv_phi_sq
    (localDensity_contOn_sub 5 le_rfl (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst).le)
    (continuous_const.sub continuous_id).continuousOn
    (fun _ hx ↦ localDensity_one_five_Ioo_case1 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹ ^ 2, φ⁻¹]`, `g_{1, 1}(θ) = θ - φ⁻¹ ^ 2`. -/
theorem localDensity_one_one_of_inv_sq_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ^ 2 ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹) :
    localDensity 1 1 θ = θ - Real.goldenRatio⁻¹ ^ 2 :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_sq_lt_inv_phi
    (localDensity_contOn_sub 1 alphaConst_lt_inv_phi_sq.le inv_phi_lt_betaConst.le)
    (continuous_id.sub continuous_const).continuousOn
    (fun _ hx ↦ localDensity_one_one_Ioo_case2 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹ ^ 2, φ⁻¹]`, `g_{1, 2}(θ) = θ - φ⁻¹ ^ 3`. -/
theorem localDensity_one_two_of_inv_sq_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ^ 2 ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹) :
    localDensity 1 2 θ = θ - Real.goldenRatio⁻¹ ^ 3 :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_sq_lt_inv_phi
    (localDensity_contOn_sub 2 alphaConst_lt_inv_phi_sq.le inv_phi_lt_betaConst.le)
    (continuous_id.sub continuous_const).continuousOn
    (fun _ hx ↦ localDensity_one_two_Ioo_case2 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹ ^ 2, φ⁻¹]`, `g_{1, 3}(θ) = φ⁻¹ - θ`. -/
theorem localDensity_one_three_of_inv_sq_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ^ 2 ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹) :
    localDensity 1 3 θ = Real.goldenRatio⁻¹ - θ :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_sq_lt_inv_phi
    (localDensity_contOn_sub 3 alphaConst_lt_inv_phi_sq.le inv_phi_lt_betaConst.le)
    (continuous_const.sub continuous_id).continuousOn
    (fun _ hx ↦ localDensity_one_three_Ioo_case2 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹ ^ 2, φ⁻¹]`, `g_{1, 5}(θ) = 0`. -/
theorem localDensity_one_five_of_inv_sq_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ^ 2 ≤ θ) (h2 : θ ≤ Real.goldenRatio⁻¹) :
    localDensity 1 5 θ = 0 :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_sq_lt_inv_phi
    (localDensity_contOn_sub 5 alphaConst_lt_inv_phi_sq.le inv_phi_lt_betaConst.le)
    continuousOn_const (fun _ hx ↦ localDensity_one_five_Ioo_case2 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹, β]`, `g_{1, 1}(θ) = 2 * θ - 1`. -/
theorem localDensity_one_one_of_inv_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ≤ θ) (h2 : θ ≤ betaConst) :
    localDensity 1 1 θ = 2 * θ - 1 :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_lt_betaConst
    (localDensity_contOn_sub 1 (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le le_rfl)
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
    (fun _ hx ↦ localDensity_one_one_Ioo_case3 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹, β]`, `g_{1, 2}(θ) = 1 - θ`. -/
theorem localDensity_one_two_of_inv_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ≤ θ) (h2 : θ ≤ betaConst) :
    localDensity 1 2 θ = 1 - θ :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_lt_betaConst
    (localDensity_contOn_sub 2 (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le le_rfl)
    (continuous_const.sub continuous_id).continuousOn
    (fun _ hx ↦ localDensity_one_two_Ioo_case3 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹, β]`, `g_{1, 3}(θ) = 0`. -/
theorem localDensity_one_three_of_inv_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ≤ θ) (h2 : θ ≤ betaConst) :
    localDensity 1 3 θ = 0 :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_lt_betaConst
    (localDensity_contOn_sub 3 (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le le_rfl)
    continuousOn_const (fun _ hx ↦ localDensity_one_three_Ioo_case3 hx.1 hx.2) θ ⟨h1, h2⟩

/-- On `[φ⁻¹, β]`, `g_{1, 5}(θ) = 0`. -/
theorem localDensity_one_five_of_inv_le {θ : ℝ}
    (h1 : Real.goldenRatio⁻¹ ≤ θ) (h2 : θ ≤ betaConst) :
    localDensity 1 5 θ = 0 :=
  eqOn_Icc_of_eqOn_Ioo inv_phi_lt_betaConst
    (localDensity_contOn_sub 5 (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le le_rfl)
    continuousOn_const (fun _ hx ↦ localDensity_one_five_Ioo_case3 hx.1 hx.2) θ ⟨h1, h2⟩

end PiecewiseTable

/-! ### 3. Nonvanishing and nonconstancy of `g_{1, m}` on `J` -/
section NonzeroNonconst

private lemma alphaConst_mem_J : alphaConst ∈ JInterval :=
  mem_JInterval_iff.mpr ⟨le_rfl, alphaConst_lt_betaConst.le⟩

private lemma inv_phi_sq_mem_J : φ⁻¹ ^ 2 ∈ JInterval :=
  mem_JInterval_iff.mpr
    ⟨alphaConst_lt_inv_phi_sq.le, (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst).le⟩

private lemma inv_phi_mem_J : φ⁻¹ ∈ JInterval :=
  mem_JInterval_iff.mpr
    ⟨(alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le, inv_phi_lt_betaConst.le⟩

/-- For each `m ∈ {1, 2, 3, 5}`, the first-order local density `g_{1, m}` is nonzero on `J`. -/
theorem localDensity_one_ne_zero_on_J {m : ℕ} (hm : m ∈ ({1, 2, 3, 5} : Set ℕ)) :
    ∃ θ ∈ JInterval, localDensity 1 m θ ≠ 0 := by
  rcases hm with rfl | rfl | rfl | rfl
  · refine ⟨φ⁻¹, inv_phi_mem_J, ?_⟩
    rw [localDensity_one_one_of_inv_sq_le inv_phi_sq_lt_inv_phi.le le_rfl]
    exact sub_ne_zero.mpr inv_phi_sq_lt_inv_phi.ne'
  · refine ⟨φ⁻¹, inv_phi_mem_J, ?_⟩
    rw [localDensity_one_two_of_inv_le le_rfl inv_phi_lt_betaConst.le]
    exact sub_ne_zero.mpr inv_phi_lt_one.ne'
  · refine ⟨φ⁻¹ ^ 2, inv_phi_sq_mem_J, ?_⟩
    rw [localDensity_one_three_of_inv_sq_le le_rfl inv_phi_sq_lt_inv_phi.le]
    exact sub_ne_zero.mpr inv_phi_sq_lt_inv_phi.ne'
  · refine ⟨alphaConst, alphaConst_mem_J, ?_⟩
    rw [localDensity_one_five_of_le_inv_sq le_rfl alphaConst_lt_inv_phi_sq.le]
    exact sub_ne_zero.mpr alphaConst_lt_inv_phi_sq.ne'

/-- For each `m ∈ {1, 2, 3, 5}`, the first-order local density `g_{1, m}` is nonconstant on `J`. -/
theorem localDensity_one_not_const_on_J {m : ℕ} (hm : m ∈ ({1, 2, 3, 5} : Set ℕ)) :
    ∃ θ₁ ∈ JInterval, ∃ θ₂ ∈ JInterval, localDensity 1 m θ₁ ≠ localDensity 1 m θ₂ := by
  rcases hm with rfl | rfl | rfl | rfl
  · refine ⟨alphaConst, alphaConst_mem_J, φ⁻¹, inv_phi_mem_J, ?_⟩
    rw [localDensity_one_one_of_le_inv_sq le_rfl alphaConst_lt_inv_phi_sq.le,
      localDensity_one_one_of_inv_sq_le inv_phi_sq_lt_inv_phi.le le_rfl]
    exact (sub_pos.mpr inv_phi_sq_lt_inv_phi).ne
  · refine ⟨φ⁻¹ ^ 2, inv_phi_sq_mem_J, φ⁻¹, inv_phi_mem_J, ?_⟩
    rw [localDensity_one_two_of_inv_sq_le le_rfl inv_phi_sq_lt_inv_phi.le,
      localDensity_one_two_of_inv_sq_le inv_phi_sq_lt_inv_phi.le le_rfl]
    exact ne_of_lt (sub_lt_sub_right inv_phi_sq_lt_inv_phi _)
  · refine ⟨φ⁻¹ ^ 2, inv_phi_sq_mem_J, φ⁻¹, inv_phi_mem_J, ?_⟩
    rw [localDensity_one_three_of_inv_sq_le le_rfl inv_phi_sq_lt_inv_phi.le,
      localDensity_one_three_of_inv_le le_rfl inv_phi_lt_betaConst.le]
    exact sub_ne_zero.mpr inv_phi_sq_lt_inv_phi.ne'
  · refine ⟨alphaConst, alphaConst_mem_J, φ⁻¹ ^ 2, inv_phi_sq_mem_J, ?_⟩
    rw [localDensity_one_five_of_le_inv_sq le_rfl alphaConst_lt_inv_phi_sq.le,
      localDensity_one_five_of_inv_sq_le le_rfl inv_phi_sq_lt_inv_phi.le]
    exact sub_ne_zero.mpr alphaConst_lt_inv_phi_sq.ne'

end NonzeroNonconst

/-! ### 4. Affine antiderivative and closed-form logarithmic-density integrals -/
section ExactIntegrals

/-- Exact antiderivative formula on `[a, b] ⊂ (0, 1)`:
`∫_a^b (A θ + B) / (θ (1 - θ)) dθ = [B log θ - (A + B) log (1 - θ)]_a^b`. -/
theorem intervalIntegral_affine_div_mul_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (A B : ℝ) :
    ∫ θ in a..b, (A * θ + B) / (θ * (1 - θ)) =
      (B * Real.log b - (A + B) * Real.log (1 - b)) -
        (B * Real.log a - (A + B) * Real.log (1 - a)) := by
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ B * Real.log x - (A + B) * Real.log (1 - x))
        ((A * θ + B) / (θ * (1 - θ))) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hab] at hθ
    have hθ0 : θ ≠ 0 := (ha.trans_le hθ.1).ne'
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr (hθ.2.trans_lt hb).ne'
    have hd1 : HasDerivAt (fun x ↦ B * Real.log x) (B * θ⁻¹) θ :=
      (Real.hasDerivAt_log hθ0).const_mul B
    have hd2 : HasDerivAt (fun x ↦ (A + B) * Real.log (1 - x))
        ((A + B) * ((1 - θ)⁻¹ * (-1))) θ :=
      ((Real.hasDerivAt_log h1θ).comp θ ((hasDerivAt_id' θ).const_sub (1 : ℝ))).const_mul (A + B)
    convert hd1.sub hd2 using 1
    field_simp [hθ0, h1θ]; ring
  have hint : IntervalIntegrable (fun θ ↦ (A * θ + B) / (θ * (1 - θ))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hab] at hθ
    exact mul_ne_zero (ha.trans_le hθ.1).ne' (sub_ne_zero.mpr (hθ.2.trans_lt hb).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma localDensity_div_intervalIntegrable (m : ℕ) {a b : ℝ}
    (ha : alphaConst ≤ a) (hab : a ≤ b) (hb : b ≤ betaConst) :
    IntervalIntegrable (fun θ ↦ localDensity 1 m θ / (θ * (1 - θ))) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine (localDensity_contOn_sub m ha hb).div
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) fun θ hθ ↦ ?_
  exact mul_ne_zero (alphaConst_pos.trans_le (ha.trans hθ.1)).ne'
    (sub_ne_zero.mpr ((hθ.2.trans hb).trans_lt betaConst_lt_one).ne')

private lemma integral_J_split (m : ℕ) :
    (∫ θ in alphaConst..betaConst, localDensity 1 m θ / (θ * (1 - θ))) =
      (∫ θ in alphaConst..(φ⁻¹ ^ 2), localDensity 1 m θ / (θ * (1 - θ))) +
      (∫ θ in (φ⁻¹ ^ 2)..φ⁻¹, localDensity 1 m θ / (θ * (1 - θ))) +
      (∫ θ in φ⁻¹..betaConst, localDensity 1 m θ / (θ * (1 - θ))) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (localDensity_div_intervalIntegrable m le_rfl alphaConst_lt_inv_phi_sq.le
      (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_betaConst).le)
    (localDensity_div_intervalIntegrable m alphaConst_lt_inv_phi_sq.le inv_phi_sq_lt_inv_phi.le
      inv_phi_lt_betaConst.le)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (localDensity_div_intervalIntegrable m le_rfl
      (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le inv_phi_lt_betaConst.le)
    (localDensity_div_intervalIntegrable m
      (alphaConst_lt_inv_phi_sq.trans inv_phi_sq_lt_inv_phi).le inv_phi_lt_betaConst.le le_rfl)
  rw [← h2, ← h1]

private lemma integral_affine_piece {m : ℕ} {a b A B : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hfg : ∀ θ, a ≤ θ → θ ≤ b → localDensity 1 m θ = A * θ + B) :
    ∫ θ in a..b, localDensity 1 m θ / (θ * (1 - θ)) =
      (B * Real.log b - (A + B) * Real.log (1 - b)) -
        (B * Real.log a - (A + B) * Real.log (1 - a)) := by
  have hc : ∀ θ ∈ Set.uIcc a b,
      localDensity 1 m θ / (θ * (1 - θ)) = (A * θ + B) / (θ * (1 - θ)) := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hab] at hθ; rw [hfg θ hθ.1 hθ.2]
  rw [intervalIntegral.integral_congr hc]
  exact intervalIntegral_affine_div_mul_sub ha hab hb A B

private lemma integral_zero_piece {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ θ, a ≤ θ → θ ≤ b → localDensity 1 m θ = 0) :
    ∫ θ in a..b, localDensity 1 m θ / (θ * (1 - θ)) = 0 := by
  have hc : ∀ θ ∈ Set.uIcc a b, localDensity 1 m θ / (θ * (1 - θ)) = 0 := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hab] at hθ; rw [hfg θ hθ.1 hθ.2, zero_div]
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]

private lemma log_alphaConst : Real.log alphaConst = -Real.log φ - Real.log √5 := by
  rw [alphaConst_def, Real.log_div inv_phi_pos.ne' (by positivity), Real.log_inv]

private lemma log_betaConst : Real.log betaConst = Real.log φ - Real.log √5 := by
  rw [betaConst_def, Real.log_div Real.goldenRatio_pos.ne' (by positivity)]

private lemma log_one_sub_alphaConst : Real.log (1 - alphaConst) = Real.log φ - Real.log √5 := by
  rw [show (1 : ℝ) - alphaConst = betaConst by linarith [alphaConst_add_betaConst], log_betaConst]

private lemma log_one_sub_betaConst : Real.log (1 - betaConst) = -Real.log φ - Real.log √5 := by
  rw [show (1 : ℝ) - betaConst = alphaConst by linarith [alphaConst_add_betaConst], log_alphaConst]

private lemma log_inv_phi : Real.log φ⁻¹ = -Real.log φ := Real.log_inv φ

private lemma log_inv_phi_sq : Real.log (φ⁻¹ ^ 2) = -2 * Real.log φ := by
  rw [Real.log_pow, Real.log_inv]; push_cast; ring

private lemma log_one_sub_inv_phi : Real.log (1 - φ⁻¹) = -2 * Real.log φ := by
  rw [← inv_goldenRatio_sq, log_inv_phi_sq]

private lemma log_one_sub_inv_phi_sq : Real.log (1 - φ⁻¹ ^ 2) = -Real.log φ := by
  rw [show (1 : ℝ) - φ⁻¹ ^ 2 = φ⁻¹ by linarith [inv_goldenRatio_sq], log_inv_phi]

private lemma inv_phi_eq_sqrt5 : φ⁻¹ = (√5 - 1) / 2 := by
  have h := goldenRatio_eq_one_add_inv
  rw [Real.goldenRatio] at h; linarith

private lemma inv_phi_sq_eq_sqrt5 : φ⁻¹ ^ 2 = (3 - √5) / 2 := by
  linarith [inv_goldenRatio_sq, inv_phi_eq_sqrt5]

private lemma inv_phi_cube_eq_sqrt5 : φ⁻¹ ^ 3 = √5 - 2 := by
  linarith [inv_phi_pow_add 1, inv_phi_eq_sqrt5, inv_phi_sq_eq_sqrt5]

private lemma inv_phi_four_eq_sqrt5 : φ⁻¹ ^ 4 = (7 - 3 * √5) / 2 := by
  linarith [inv_phi_pow_add 2, inv_phi_sq_eq_sqrt5, inv_phi_cube_eq_sqrt5]

/-- Exact logarithmic-density integral for `m = 1`:
`∫_α^β g_{1, 1}(θ) / (θ (1 - θ)) dθ = 2 log √5 + (√5 - 5) log φ`. -/
theorem integral_localDensity_one_one :
    ∫ θ in alphaConst..betaConst, localDensity 1 1 θ / (θ * (1 - θ)) =
      2 * Real.log √5 + (√5 - 5) * Real.log Real.goldenRatio := by
  rw [integral_J_split 1,
    integral_zero_piece alphaConst_lt_inv_phi_sq.le (fun _ h1 h2 ↦
      localDensity_one_one_of_le_inv_sq h1 h2),
    integral_affine_piece (inv_phi_pow_pos 2) inv_phi_sq_lt_inv_phi.le inv_phi_lt_one (A := 1)
      (B := -φ⁻¹ ^ 2) (fun _ h1 h2 ↦ by rw [localDensity_one_one_of_inv_sq_le h1 h2]; ring),
    integral_affine_piece inv_phi_pos inv_phi_lt_betaConst.le betaConst_lt_one (A := 2) (B := -1)
      (fun _ h1 h2 ↦ by rw [localDensity_one_one_of_inv_le h1 h2]; ring),
    log_betaConst, log_one_sub_betaConst, log_inv_phi, log_one_sub_inv_phi, log_inv_phi_sq,
    log_one_sub_inv_phi_sq, inv_phi_sq_eq_sqrt5]
  ring

/-- Exact logarithmic-density integral for `m = 2`:
`∫_α^β g_{1, 2}(θ) / (θ (1 - θ)) dθ = -2 log √5 + (11 - 3 √5) log φ`. -/
theorem integral_localDensity_one_two :
    ∫ θ in alphaConst..betaConst, localDensity 1 2 θ / (θ * (1 - θ)) =
      -2 * Real.log √5 + (11 - 3 * √5) * Real.log Real.goldenRatio := by
  rw [integral_J_split 2,
    integral_affine_piece alphaConst_pos alphaConst_lt_inv_phi_sq.le
      (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_one) (A := 1) (B := -φ⁻¹ ^ 3)
      (fun _ h1 h2 ↦ by rw [localDensity_one_two_of_le_inv_sq h1 h2]; ring),
    integral_affine_piece (inv_phi_pow_pos 2) inv_phi_sq_lt_inv_phi.le inv_phi_lt_one (A := 1)
      (B := -φ⁻¹ ^ 3) (fun _ h1 h2 ↦ by rw [localDensity_one_two_of_inv_sq_le h1 h2]; ring),
    integral_affine_piece inv_phi_pos inv_phi_lt_betaConst.le betaConst_lt_one (A := -1) (B := 1)
      (fun _ h1 h2 ↦ by rw [localDensity_one_two_of_inv_le h1 h2]; ring),
    log_alphaConst, log_one_sub_alphaConst, log_betaConst, log_one_sub_betaConst, log_inv_phi,
    log_one_sub_inv_phi, log_inv_phi_sq, log_one_sub_inv_phi_sq, inv_phi_cube_eq_sqrt5]
  ring

/-- Exact logarithmic-density integral for `m = 3`:
`∫_α^β g_{1, 3}(θ) / (θ (1 - θ)) dθ = -log √5 + ((5 √5 - 7) / 2) log φ`. -/
theorem integral_localDensity_one_three :
    ∫ θ in alphaConst..betaConst, localDensity 1 3 θ / (θ * (1 - θ)) =
      -Real.log √5 + ((5 * √5 - 7) / 2) * Real.log Real.goldenRatio := by
  rw [integral_J_split 3,
    integral_affine_piece alphaConst_pos alphaConst_lt_inv_phi_sq.le
      (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_one) (A := 1) (B := -φ⁻¹ ^ 4)
      (fun _ h1 h2 ↦ by rw [localDensity_one_three_of_le_inv_sq h1 h2]; ring),
    integral_affine_piece (inv_phi_pow_pos 2) inv_phi_sq_lt_inv_phi.le inv_phi_lt_one (A := -1)
      (B := φ⁻¹) (fun _ h1 h2 ↦ by rw [localDensity_one_three_of_inv_sq_le h1 h2]; ring),
    integral_zero_piece inv_phi_lt_betaConst.le (fun _ h1 h2 ↦
      localDensity_one_three_of_inv_le h1 h2),
    log_alphaConst, log_one_sub_alphaConst, log_inv_phi, log_one_sub_inv_phi, log_inv_phi_sq,
    log_one_sub_inv_phi_sq, inv_phi_four_eq_sqrt5, inv_phi_eq_sqrt5]
  ring

/-- Exact logarithmic-density integral for `m = 5`:
`∫_α^β g_{1, 5}(θ) / (θ (1 - θ)) dθ = log √5 - φ log φ`. -/
theorem integral_localDensity_one_five :
    ∫ θ in alphaConst..betaConst, localDensity 1 5 θ / (θ * (1 - θ)) =
      Real.log √5 - Real.goldenRatio * Real.log Real.goldenRatio := by
  have hsq : φ⁻¹ ^ 2 = 2 - φ := by linarith [inv_goldenRatio_sq, goldenRatio_eq_one_add_inv]
  rw [integral_J_split 5,
    integral_affine_piece alphaConst_pos alphaConst_lt_inv_phi_sq.le
      (inv_phi_sq_lt_inv_phi.trans inv_phi_lt_one) (A := -1) (B := φ⁻¹ ^ 2)
      (fun _ h1 h2 ↦ by rw [localDensity_one_five_of_le_inv_sq h1 h2]; ring),
    integral_zero_piece inv_phi_sq_lt_inv_phi.le (fun _ h1 h2 ↦
      localDensity_one_five_of_inv_sq_le h1 h2),
    integral_zero_piece inv_phi_lt_betaConst.le (fun _ h1 h2 ↦
      localDensity_one_five_of_inv_le h1 h2),
    log_alphaConst, log_one_sub_alphaConst, log_inv_phi_sq, log_one_sub_inv_phi_sq, hsq]
  ring

end ExactIntegrals

end Papers.arxiv_2608_19886
