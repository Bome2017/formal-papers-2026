module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2608_27491.Gamma

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Same-Side and Adjacent-Side Boundary Arclength Integrals

Formalization of the boundary arclength measure calculations in Section 3 (`\label{sec:formula}`,
equations (10)–(20)) of Stanley Rabinowitz, *The Probability That the Incenter of a Triangle Lies
in a Random Diameter Disk* (`arXiv:2608.27491v1`), under standard Lean axioms:

* **Same-side favorable arclength measure (`\eqref{eq:sameside}`, `\eqref{eq:samesidesum}`)**:
  `volume_real_sameSide_favorable` evaluates the 2D Lebesgue measure of
  `{(t, u) ∈ [-y, z]² | 1 + t * u ≤ 0}` as `2 * (y * z - 1 - log (y * z))` for `y, z > 0` with
  `y * z > 1`, and `sum_sameSide_favorable` derives the cyclic sum `2 * q - 6 - 4 * log p`.
* **Adjacent-side integral `J_C` (`\eqref{eq:JC}`, `\eqref{eq:JCgamma}`)**:
  `two_mul_log_cot_half_sub_two_mul_gamma_cos` relates `2 * log (cot (C / 2)) - 2 * Γ(cos C)` to
  the trigonometric expression `-2 / cos C + 2 / cos C ^ 2 * log (cot (C / 2))` for `C ≠ π / 2`,
  and `integral_JC_eq` evaluates
  `∫ φ in (-C / 2)..(π / 2 - C / 2), (cos φ)⁻¹ ^ 2 * tan (π / 2 - C - φ)`.
* **Adjacent-side favorable arclength measure (`\eqref{eq:angularcondition}`, `\eqref{eq:adjacent}`,
  `\eqref{eq:adjacentsum}`)**:
  `adjacentSide_dot_nonpos_iff_arctan_le` reduces the Thales inner-product condition on adjacent
  sides to `arctan t + arctan u ≤ π / 2 - C`, `volume_real_adjacentSide_favorable` computes
  `M_{BC,CA} = x * y + y * z + z * x - 1 + 2 * log (cot (C / 2)) - 2 * Γ(cos C)`, and
  `sum_adjacentSide_favorable` sums over all six ordered adjacent pairs.
-/

@[expose] public section

namespace Papers.arxiv_2608_27491

open Filter Set MeasureTheory
open scoped Topology ENNReal

/-! ### Trigonometric Helpers -/

section TrigHelpers

private lemma cot_eq_tan_inv (θ : ℝ) : Real.cot θ = (Real.tan θ)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

private lemma cot_pos_of_pos_of_lt_pi {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi / 2) :
    0 < Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))

private lemma sin_pi_div_two_add (θ : ℝ) : Real.sin (Real.pi / 2 + θ) = Real.cos θ := by
  rw [← Real.sin_pi_sub, show Real.pi - (Real.pi / 2 + θ) = Real.pi / 2 - θ by ring,
    Real.sin_pi_div_two_sub]

private lemma tan_neg_half_eq_neg_cot_inv (C : ℝ) :
    Real.tan (-C / 2) = -(Real.cot (C / 2))⁻¹ := by
  rw [show -C / 2 = -(C / 2) by ring, Real.tan_neg, cot_eq_tan_inv, inv_inv]

private lemma tan_pi_div_two_sub_half (C : ℝ) :
    Real.tan (Real.pi / 2 - C / 2) = Real.cot (C / 2) := by
  rw [Real.tan_pi_div_two_sub, ← cot_eq_tan_inv]

private lemma tan_sub_pi_div_two_eq_neg_cot (α : ℝ) :
    Real.tan (α / 2 - Real.pi / 2) = -Real.cot (α / 2) := by
  rw [show α / 2 - Real.pi / 2 = -(Real.pi / 2 - α / 2) by ring, Real.tan_neg,
    Real.tan_pi_div_two_sub, ← cot_eq_tan_inv]

private lemma tan_le_tan_of_Ioo {α β : ℝ}
    (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hle : α ≤ β) :
    Real.tan α ≤ Real.tan β := by
  rw [← Real.arctan_le_arctan_iff, Real.arctan_tan hα.1 hα.2, Real.arctan_tan hβ.1 hβ.2]
  exact hle

private lemma tan_lt_tan_of_Ioo {α β : ℝ}
    (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hlt : α < β) :
    Real.tan α < Real.tan β := by
  rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan hα.1 hα.2, Real.arctan_tan hβ.1 hβ.2]
  exact hlt

private lemma arctan_le_iff_le_tan_of_Ioo {x y : ℝ}
    (hy : y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.arctan x ≤ y ↔ x ≤ Real.tan y := by
  conv_lhs => rw [← Real.arctan_tan hy.1 hy.2]
  exact Real.arctan_le_arctan_iff

end TrigHelpers

/-! ### Part 1: Two Points on the Same Side -/

section SameSide

private lemma sameSide_slice_upper {y z t : ℝ} (hy : 0 < y) (hz : 0 < z)
    (ht : t ∈ Ioc 0 z) :
    volume {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + t * u ≤ 0} =
      ENNReal.ofReal (if t ∈ Ioc (1 / y) z then y - 1 / t else 0) := by
  have ht0 : 0 < t := ht.1
  have ht_mem : t ∈ Icc (-y) z := ⟨by linarith, ht.2⟩
  have h_eq : {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + t * u ≤ 0} =
      Icc (-y) (-1 / t) := by
    ext u
    dsimp only [mem_ofPred_eq]
    simp only [ht_mem, true_and, mem_Icc]
    constructor
    · rintro ⟨⟨huy, -⟩, htu⟩
      refine ⟨huy, ?_⟩
      rw [le_div_iff₀ ht0]
      linarith
    · rintro ⟨huy, hut⟩
      have hut' : t * u ≤ -1 := by
        have := (le_div_iff₀ ht0).mp hut
        linarith
      have hneg : -1 / t ≤ z := by
        have : -1 / t < 0 := div_neg_of_neg_of_pos (by norm_num) ht0
        linarith
      exact ⟨⟨huy, hut.trans hneg⟩, by linarith⟩
  rw [h_eq, Real.volume_Icc]
  split_ifs with hty
  · congr 1
    ring
  · have htle : t ≤ 1 / y := by
      simp only [mem_Ioc, not_and] at hty
      by_contra hlt
      exact hty (not_le.mp hlt) ht.2
    have hsub : -1 / t - -y ≤ 0 := by
      have hyt : y * t ≤ 1 := by
        have := (le_div_iff₀ hy).mp htle
        linarith
      have hy_le : y ≤ 1 / t := (le_div_iff₀ ht0).mpr hyt
      have hneg : -1 / t = -(1 / t) := by ring
      linarith
    rw [ENNReal.ofReal_of_nonpos hsub, ENNReal.ofReal_zero]

private lemma sameSide_slice_lower {y z t : ℝ} (hy : 0 < y) (hz : 0 < z)
    (ht : t ∈ Ico (-y) 0) :
    volume {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + t * u ≤ 0} =
      ENNReal.ofReal (if t ∈ Ico (-y) (-1 / z) then z + 1 / t else 0) := by
  have ht0 : t < 0 := ht.2
  have hnt0 : 0 < -t := neg_pos.mpr ht0
  have ht_mem : t ∈ Icc (-y) z := ⟨ht.1, by linarith⟩
  have h_eq : {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + t * u ≤ 0} =
      Icc (-1 / t) z := by
    ext u
    dsimp only [mem_ofPred_eq]
    simp only [ht_mem, true_and, mem_Icc]
    constructor
    · rintro ⟨⟨-, huz⟩, htu⟩
      refine ⟨?_, huz⟩
      have h1 : 1 ≤ u * (-t) := by linarith
      have h2 : 1 / (-t) ≤ u := (div_le_iff₀ hnt0).mpr h1
      calc -1 / t = 1 / (-t) := by ring
        _ ≤ u := h2
    · rintro ⟨hut, huz⟩
      have h1 : 1 / (-t) ≤ u := by
        calc 1 / (-t) = -1 / t := by ring
          _ ≤ u := hut
      have h2 : 1 ≤ u * (-t) := (div_le_iff₀ hnt0).mp h1
      have hpos : -y ≤ -1 / t := by
        have hpos1 : (0 : ℝ) < 1 / (-t) := div_pos zero_lt_one hnt0
        have hneg : -1 / t = 1 / (-t) := by ring
        linarith
      exact ⟨⟨hpos.trans hut, huz⟩, by linarith⟩
  rw [h_eq, Real.volume_Icc]
  split_ifs with htz
  · congr 1
    ring
  · have htge : -1 / z ≤ t := by
      simp only [mem_Ico, not_and, not_lt] at htz
      exact htz ht.1
    have hsub : z - -1 / t ≤ 0 := by
      have hntle : -t ≤ 1 / z := by
        have : -1 / z = -(1 / z) := by ring
        linarith
      have hzt : z * (-t) ≤ 1 := by
        have := (le_div_iff₀ hz).mp hntle
        linarith
      have hz_le : z ≤ 1 / (-t) := (le_div_iff₀ hnt0).mpr hzt
      have h3 : -1 / t = 1 / (-t) := by ring
      linarith
    rw [ENNReal.ofReal_of_nonpos hsub, ENNReal.ofReal_zero]

private lemma sameSide_slice_eq {y z t : ℝ} (hy : 0 < y) (hz : 0 < z) :
    volume {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + t * u ≤ 0} =
      ENNReal.ofReal
        (if t ∈ Ioc (1 / y) z then y - 1 / t
         else if t ∈ Ico (-y) (-1 / z) then z + 1 / t
         else 0) := by
  by_cases hmem : t ∈ Icc (-y) z
  · rcases lt_trichotomy t 0 with htneg | rfl | htpos
    · have h1 : t ∉ Ioc (1 / y) z := by
        simp only [mem_Ioc, not_and]
        intro h
        exfalso
        have : 0 < 1 / y := one_div_pos.mpr hy
        linarith
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
      exact sameSide_slice_lower hy hz ⟨hmem.1, htneg⟩
    · have hemp : {u : ℝ | (0 : ℝ) ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + 0 * u ≤ 0} = ∅ := by
        ext u
        simp
      have h1 : (0 : ℝ) ∉ Ioc (1 / y) z := by
        simp only [mem_Ioc, not_and]
        intro h
        exfalso
        have : 0 < 1 / y := one_div_pos.mpr hy
        linarith
      have h2 : (0 : ℝ) ∉ Ico (-y) (-1 / z) := by
        simp only [mem_Ico, not_and, not_lt]
        intro _
        have : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
        linarith
      rw [hemp, measure_empty, ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd h h2), ENNReal.ofReal_zero]
    · have h2 : t ∉ Ico (-y) (-1 / z) := by
        simp only [mem_Ico, not_and, not_lt]
        intro _
        have : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
        linarith
      rw [sameSide_slice_upper hy hz ⟨htpos, hmem.2⟩,
        ite_eq_right_iff.mpr (fun h => absurd h h2)]
  · have hemp : {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-y) z ∧ 1 + t * u ≤ 0} = ∅ := by
      ext u
      simp [hmem]
    have h1 : t ∉ Ioc (1 / y) z := by
      intro h
      apply hmem
      have : 0 < 1 / y := one_div_pos.mpr hy
      exact ⟨by linarith [h.1], h.2⟩
    have h2 : t ∉ Ico (-y) (-1 / z) := by
      intro h
      apply hmem
      have : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
      exact ⟨h.1, by linarith [h.2]⟩
    rw [hemp, measure_empty, ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_right_iff.mpr (fun h => absurd h h2), ENNReal.ofReal_zero]

private lemma integral_sameSide_upper {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hyz : 1 < y * z) :
    (∫ t in Ioc (1 / y) z, (y - 1 / t)) = y * z - 1 - Real.log (y * z) := by
  have hyinv : 0 < 1 / y := one_div_pos.mpr hy
  have hle : 1 / y ≤ z := (div_le_iff₀ hy).mpr (by linarith)
  rw [← intervalIntegral.integral_of_le hle]
  have h0 : (0 : ℝ) ∉ uIcc (1 / y) z := by
    rw [uIcc_of_le hle, mem_Icc, not_and_or]
    exact Or.inl (not_le.mpr hyinv)
  have hint1 : IntervalIntegrable (fun _ : ℝ => y) volume (1 / y) z :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / t) volume (1 / y) z :=
    intervalIntegral.intervalIntegrable_one_div (fun x hx h => h0 (h ▸ hx)) continuousOn_id
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    smul_eq_mul, integral_one_div h0]
  have hdiv : z / (1 / y) = y * z := by
    field_simp [hy.ne']
  rw [hdiv]
  field_simp [hy.ne']

private lemma integral_sameSide_lower {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hyz : 1 < y * z) :
    (∫ t in Ico (-y) (-1 / z), (z + 1 / t)) = y * z - 1 - Real.log (y * z) := by
  have hle : -y ≤ -1 / z := by
    have h1 : 1 / z ≤ y := (div_le_iff₀ hz).mpr (by linarith)
    have h2 : -1 / z = -(1 / z) := by ring
    linarith
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have h0 : (0 : ℝ) ∉ uIcc (-y) (-1 / z) := by
    rw [uIcc_of_le hle, mem_Icc, not_and_or]
    have : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
    exact Or.inr (not_le.mpr this)
  have hint1 : IntervalIntegrable (fun _ : ℝ => z) volume (-y) (-1 / z) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / t) volume (-y) (-1 / z) :=
    intervalIntegral.intervalIntegrable_one_div (fun x hx h => h0 (h ▸ hx)) continuousOn_id
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    smul_eq_mul, integral_one_div h0]
  have hdiv : (-1 / z) / (-y) = (y * z)⁻¹ := by
    field_simp [hy.ne', hz.ne']
  rw [hdiv, Real.log_inv]
  field_simp [hz.ne']
  ring

/-- **Same-side favorable arclength measure (`\eqref{eq:sameside}`)**: for `y, z > 0` with
`y * z > 1`, the 2D Lebesgue measure of `{(t, u) ∈ [-y, z]² | 1 + t * u ≤ 0}` equals
`2 * (y * z - 1 - log (y * z))`. -/
theorem volume_real_sameSide_favorable {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hyz : 1 < y * z) :
    (volume.prod volume).real
      {p : ℝ × ℝ | p.1 ∈ Icc (-y) z ∧ p.2 ∈ Icc (-y) z ∧ 1 + p.1 * p.2 ≤ 0} =
    2 * (y * z - 1 - Real.log (y * z)) := by
  set S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc (-y) z ∧ p.2 ∈ Icc (-y) z ∧ 1 + p.1 * p.2 ≤ 0}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet ((Icc (-y) z) ×ˢ (Icc (-y) z)) :=
      measurableSet_Icc.prod measurableSet_Icc
    have h2 : MeasurableSet {p : ℝ × ℝ | 1 + p.1 * p.2 ≤ 0} :=
      isClosed_le (continuous_const.add (continuous_fst.mul continuous_snd)) continuous_const
        |>.measurableSet
    have hS_eq : S = ((Icc (-y) z) ×ˢ (Icc (-y) z)) ∩ {p : ℝ × ℝ | 1 + p.1 * p.2 ≤ 0} := by
      ext p
      simp only [S, mem_inter_iff, mem_prod, mem_ofPred_eq, and_assoc]
    rw [hS_eq]
    exact h1.inter h2
  set s₁ : Set ℝ := Ioc (1 / y) z
  set s₂ : Set ℝ := Ico (-y) (-1 / z)
  set f : ℝ → ℝ := fun t =>
    if t ∈ s₁ then y - 1 / t else if t ∈ s₂ then z + 1 / t else 0
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := by
    intro t
    dsimp [f]
    split_ifs with h1 h2
    · have : 1 / t ≤ y := by
        rw [div_le_iff₀ (lt_trans (one_div_pos.mpr hy) h1.1)]
        have := (div_lt_iff₀ hy).mp h1.1
        linarith
      linarith
    · have hnt : 0 < -t := by
        have : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
        linarith [h2.2]
      have h1' : 1 / (-t) ≤ z := by
        rw [div_le_iff₀ hnt]
        have : 1 < (-t) * z := by
          have := (lt_div_iff₀ hz).mp h2.2
          linarith
        linarith
      have h2' : -1 / t = 1 / (-t) := by ring
      linarith
    · exact le_rfl
  have hdisj : Disjoint s₁ s₂ := by
    rw [Set.disjoint_left]
    intro t h1 h2
    have hpos : 0 < 1 / y := one_div_pos.mpr hy
    have hneg : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
    linarith [h1.1, h2.2]
  have hf_ind : f = s₁.indicator (fun t => y - 1 / t) + s₂.indicator (fun t => z + 1 / t) := by
    ext t
    simp only [Pi.add_apply, indicator_apply]
    by_cases h1 : t ∈ s₁
    · have h2 : t ∉ s₂ := Set.disjoint_left.mp hdisj h1
      simp [f, h1, h2]
    · by_cases h2 : t ∈ s₂
      · simp [f, h1, h2]
      · simp [f, h1, h2]
  have hint1 : IntegrableOn (fun t => y - 1 / t) s₁ volume := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    refine continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_)
    intro t ht
    exact (lt_of_lt_of_le (one_div_pos.mpr hy) ht.1).ne'
  have hint2 : IntegrableOn (fun t => z + 1 / t) s₂ volume := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ico_subset_Icc_self
    refine continuousOn_const.add (continuousOn_const.div continuousOn_id ?_)
    intro t ht
    have hneg : -1 / z < 0 := div_neg_of_neg_of_pos (by norm_num) hz
    exact (lt_of_le_of_lt ht.2 hneg).ne
  have hf_int : Integrable f volume := by
    rw [hf_ind]
    exact (hint1.integrable_indicator measurableSet_Ioc).add
      (hint2.integrable_indicator measurableSet_Ico)
  rw [Measure.real_def, Measure.prod_apply hS_meas]
  have h_lint : (∫⁻ t, volume (Prod.mk t ⁻¹' S)) = ∫⁻ t, ENNReal.ofReal (f t) := by
    refine lintegral_congr fun t => ?_
    exact sameSide_slice_eq hy hz
  rw [h_lint, ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg)
    hf_int.aestronglyMeasurable, hf_ind]
  simp only [Pi.add_apply]
  rw [integral_add (hint1.integrable_indicator measurableSet_Ioc)
      (hint2.integrable_indicator measurableSet_Ico),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ico,
    integral_sameSide_upper hy hz hyz, integral_sameSide_lower hy hz hyz]
  ring

/-- **Cyclic sum of same-side favorable measures (`\eqref{eq:samesidesum}`)**: for positive
half-angle cotangents `x, y, z` satisfying `x * y * z = p` and `q = x * y + y * z + z * x`,
the total same-side favorable arclength measure is `2 * q - 6 - 4 * log p`. -/
theorem sum_sameSide_favorable {x y z p q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : x * y * z = p) (hq : q = x * y + y * z + z * x) :
    2 * (y * z - 1 - Real.log (y * z)) + 2 * (z * x - 1 - Real.log (z * x)) +
      2 * (x * y - 1 - Real.log (x * y)) = 2 * q - 6 - 4 * Real.log p := by
  have hlog : Real.log (y * z) + Real.log (z * x) + Real.log (x * y) = 2 * Real.log p := by
    rw [Real.log_mul hy.ne' hz.ne', Real.log_mul hz.ne' hx.ne', Real.log_mul hx.ne' hy.ne',
      ← hxyz, Real.log_mul (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne']
    ring
  rw [hq]
  linarith

end SameSide

/-! ### Part 2: The Adjacent-Side Integral `J_C` -/

section IntegralJC

/-- **Algebraic identity relating `J_C` to `Γ(cos C)` (`\eqref{eq:JC}` → `\eqref{eq:JCgamma}`)**:
for `C ∈ (0, π)`, `2 * log (cot (C / 2)) - 2 * Γ(cos C)` equals `0` at `C = π / 2` and
`-2 / cos C + 2 / cos C ^ 2 * log (cot (C / 2))` otherwise. -/
theorem two_mul_log_cot_half_sub_two_mul_gamma_cos {C : ℝ} (hC0 : 0 < C) (hCπ : C < Real.pi) :
    2 * Real.log (Real.cot (C / 2)) - 2 * gamma (Real.cos C) =
      if C = Real.pi / 2 then 0
      else -2 / Real.cos C + 2 / Real.cos C ^ 2 * Real.log (Real.cot (C / 2)) := by
  split_ifs with hC2
  · subst hC2
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, cot_eq_tan_inv, Real.tan_pi_div_four,
      inv_one, Real.log_one, Real.cos_pi_div_two, gamma_zero]
    ring
  · set x := Real.cot (C / 2)
    have hsin : 0 < Real.sin (C / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos : 0 < Real.cos (C / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hx_def : x = Real.cos (C / 2) / Real.sin (C / 2) := Real.cot_eq_cos_div_sin (C / 2)
    have hxpos : 0 < x := hx_def ▸ div_pos hcos hsin
    have hcos_eq : Real.cos C = (x ^ 2 - 1) / (x ^ 2 + 1) := by
      have h1 : Real.cos C = 2 * Real.cos (C / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (C / 2)
        ring_nf at this ⊢
        linarith
      have h2 : Real.sin (C / 2) ^ 2 + Real.cos (C / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (C / 2)
      rw [h1, hx_def]
      field_simp [hsin.ne']
      nlinarith
    have hx1 : x ≠ 1 := by
      intro hx1
      have hcos0 : Real.cos C = 0 := by rw [hcos_eq, hx1]; norm_num
      have hC_eq : C = Real.pi / 2 := by
        rcases lt_trichotomy C (Real.pi / 2) with hlt | rfl | hgt
        · exact absurd hcos0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'
        · rfl
        · exact absurd hcos0 (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)).ne
      exact hC2 hC_eq
    have hx2_ne : x ^ 2 - 1 ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp (by linear_combination h : (x - 1) * (x + 1) = 0) with hsub | hadd
      · exact hx1 (sub_eq_zero.mp hsub)
      · linarith
    have hx2p1_pos : 0 < x ^ 2 + 1 := by positivity
    have ht0 : Real.cos C ≠ 0 := hcos_eq ▸ div_ne_zero hx2_ne hx2p1_pos.ne'
    have ht1 : Real.cos C ≠ 1 := by
      rw [hcos_eq, ne_eq, div_eq_one_iff_eq hx2p1_pos.ne']
      linarith
    have htm1 : Real.cos C ≠ -1 := by
      rw [hcos_eq]
      intro h
      have h1 := (div_eq_iff hx2p1_pos.ne').mp h
      nlinarith
    have hratio : (1 + Real.cos C) / (1 - Real.cos C) = x ^ 2 := by
      rw [hcos_eq]
      field_simp [hx2p1_pos.ne']
      ring
    have hartanh : Real.artanh (Real.cos C) = Real.log x := by
      rw [Real.artanh_eq_half_log ⟨Real.neg_one_le_cos C, Real.cos_le_one C⟩, hratio, sq,
        Real.log_mul hxpos.ne' hxpos.ne']
      ring
    rw [gamma_of_ne ht0 ht1 htm1, hartanh]
    field_simp [ht0]
    ring

private lemma hasDerivAt_JC_primitive {C φ : ℝ} (hC : Real.cos C ≠ 0) (hsinC : Real.sin C ≠ 0)
    (hcosφ : 0 < Real.cos φ) (hsinCφ : 0 < Real.sin (C + φ)) :
    HasDerivAt
      (fun θ => -Real.tan θ / Real.cot C +
        ((1 + Real.cot C ^ 2) / Real.cot C ^ 2) * Real.log (Real.sin (C + θ) / Real.cos θ))
      ((Real.cos φ)⁻¹ ^ 2 * Real.tan (Real.pi / 2 - C - φ)) φ := by
  have htan : HasDerivAt Real.tan (1 / Real.cos φ ^ 2) φ := Real.hasDerivAt_tan hcosφ.ne'
  have h1 : HasDerivAt (fun θ => -Real.tan θ / Real.cot C)
      (-(1 / Real.cos φ ^ 2) / Real.cot C) φ := (htan.neg).div_const (Real.cot C)
  have hCφ : HasDerivAt (fun θ => C + θ) 1 φ := (hasDerivAt_id φ).const_add C
  have hsin_d : HasDerivAt (fun θ => Real.sin (C + θ)) (Real.cos (C + φ) * 1) φ :=
    (Real.hasDerivAt_sin (C + φ)).comp φ hCφ
  have hcos_d : HasDerivAt Real.cos (-Real.sin φ) φ := Real.hasDerivAt_cos φ
  have hquot : HasDerivAt (fun θ => Real.sin (C + θ) / Real.cos θ)
      ((Real.cos (C + φ) * 1 * Real.cos φ - Real.sin (C + φ) * (-Real.sin φ)) / Real.cos φ ^ 2)
      φ := hsin_d.div hcos_d hcosφ.ne'
  have hquot_pos : 0 < Real.sin (C + φ) / Real.cos φ := div_pos hsinCφ hcosφ
  have hlog_d : HasDerivAt (fun θ => Real.log (Real.sin (C + θ) / Real.cos θ))
      (((Real.cos (C + φ) * 1 * Real.cos φ - Real.sin (C + φ) * (-Real.sin φ)) /
        Real.cos φ ^ 2) / (Real.sin (C + φ) / Real.cos φ)) φ :=
    hquot.log hquot_pos.ne'
  have h2 := hlog_d.const_mul ((1 + Real.cot C ^ 2) / Real.cot C ^ 2)
  refine (h1.add h2).congr_deriv ?_
  have hcot_def : Real.cot C = Real.cos C / Real.sin C := Real.cot_eq_cos_div_sin C
  have hcoeff : (1 + Real.cot C ^ 2) / Real.cot C ^ 2 = 1 / Real.cos C ^ 2 := by
    rw [hcot_def]
    field_simp [hC, hsinC]
    linarith [Real.sin_sq_add_cos_sq C]
  have hnum : Real.cos (C + φ) * 1 * Real.cos φ - Real.sin (C + φ) * (-Real.sin φ) =
      Real.cos C := by
    have := Real.cos_sub (C + φ) φ
    ring_nf at this ⊢
    linarith
  have htan_rew : Real.tan (Real.pi / 2 - C - φ) = Real.cos (C + φ) / Real.sin (C + φ) := by
    rw [show Real.pi / 2 - C - φ = Real.pi / 2 - (C + φ) by ring, Real.tan_pi_div_two_sub,
      ← cot_eq_tan_inv, Real.cot_eq_cos_div_sin]
  have hcos_diff : Real.cos φ - Real.sin C * Real.sin (C + φ) =
      Real.cos C * Real.cos (C + φ) := by
    have := Real.cos_sub (C + φ) C
    ring_nf at this ⊢
    linarith
  rw [hcoeff, hnum, hcot_def, htan_rew]
  field_simp [hC, hsinC, hcosφ.ne', hsinCφ.ne']
  linarith

/-- **Evaluation of the adjacent-side integral `J_C` (`\eqref{eq:JC}`, `\eqref{eq:JCgamma}`)**:
for every angle `C ∈ (0, π)`,
`∫ φ in (-C / 2)..(π / 2 - C / 2), (cos φ)⁻¹ ^ 2 * tan (π / 2 - C - φ)` equals
`2 * log (cot (C / 2)) - 2 * Γ(cos C)`. -/
theorem integral_JC_eq {C : ℝ} (hC0 : 0 < C) (hCπ : C < Real.pi) :
    (∫ φ in (-C / 2)..(Real.pi / 2 - C / 2),
      (Real.cos φ)⁻¹ ^ 2 * Real.tan (Real.pi / 2 - C - φ)) =
    2 * Real.log (Real.cot (C / 2)) - 2 * gamma (Real.cos C) := by
  rw [two_mul_log_cot_half_sub_two_mul_gamma_cos hC0 hCπ]
  have hab : -C / 2 ≤ Real.pi / 2 - C / 2 := by linarith [Real.pi_pos]
  split_ifs with hC2
  · subst hC2
    have hderiv : ∀ φ ∈ uIcc (-(Real.pi / 2) / 2) (Real.pi / 2 - (Real.pi / 2) / 2),
        HasDerivAt (fun θ => -(1 / 2 : ℝ) * Real.tan θ ^ 2)
          ((Real.cos φ)⁻¹ ^ 2 * Real.tan (Real.pi / 2 - Real.pi / 2 - φ)) φ := by
      intro φ hφ
      rw [uIcc_of_le hab, mem_Icc] at hφ
      have hcosφ : Real.cos φ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
      have hd : HasDerivAt (fun θ => -(1 / 2 : ℝ) * Real.tan θ ^ 2)
          (-(1 / 2 : ℝ) * (2 * Real.tan φ ^ 1 * (1 / Real.cos φ ^ 2))) φ :=
        ((Real.hasDerivAt_tan hcosφ).pow 2).const_mul (-(1 / 2 : ℝ))
      refine hd.congr_deriv ?_
      rw [show Real.pi / 2 - Real.pi / 2 - φ = -φ by ring, Real.tan_neg]
      field_simp [hcosφ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · have h1 : Real.pi / 2 - (Real.pi / 2) / 2 = Real.pi / 4 := by ring
      have h2 : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
      rw [h1, h2, Real.tan_neg]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine (ContinuousOn.inv₀ Real.continuous_cos.continuousOn ?_).pow 2 |>.mul ?_
      · intro φ hφ
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩).ne'
      · refine Real.continuousOn_tan.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro φ hφ
        dsimp only [mem_ofPred_eq]
        rw [show Real.pi / 2 - Real.pi / 2 - φ = -φ by ring, Real.cos_neg]
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩).ne'
  · have hsinC : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC0 hCπ
    have hcosC : Real.cos C ≠ 0 := by
      rcases lt_trichotomy C (Real.pi / 2) with hlt | rfl | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'
      · exact absurd rfl hC2
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)).ne
    have hderiv : ∀ φ ∈ uIcc (-C / 2) (Real.pi / 2 - C / 2),
        HasDerivAt
          (fun θ => -Real.tan θ / Real.cot C +
            ((1 + Real.cot C ^ 2) / Real.cot C ^ 2) * Real.log (Real.sin (C + θ) / Real.cos θ))
          ((Real.cos φ)⁻¹ ^ 2 * Real.tan (Real.pi / 2 - C - φ)) φ := by
      intro φ hφ
      rw [uIcc_of_le hab, mem_Icc] at hφ
      have hcosφ : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsinCφ : 0 < Real.sin (C + φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact hasDerivAt_JC_primitive hcosC hsinC.ne' hcosφ hsinCφ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · set z := Real.cot (C / 2)
      have hsin2 : 0 < Real.sin (C / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos2 : 0 < Real.cos (C / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hz_def : z = Real.cos (C / 2) / Real.sin (C / 2) := Real.cot_eq_cos_div_sin (C / 2)
      have htan_hi : Real.tan (Real.pi / 2 - C / 2) = z := tan_pi_div_two_sub_half C
      have htan_lo : Real.tan (-C / 2) = -z⁻¹ := tan_neg_half_eq_neg_cot_inv C
      have hsin_hi : Real.sin (C + (Real.pi / 2 - C / 2)) = Real.cos (C / 2) := by
        rw [show C + (Real.pi / 2 - C / 2) = Real.pi / 2 + C / 2 by ring,
          sin_pi_div_two_add]
      have hcos_hi : Real.cos (Real.pi / 2 - C / 2) = Real.sin (C / 2) :=
        Real.cos_pi_div_two_sub (C / 2)
      have hsin_lo : Real.sin (C + -C / 2) = Real.sin (C / 2) := by
        rw [show C + -C / 2 = C / 2 by ring]
      have hcos_lo : Real.cos (-C / 2) = Real.cos (C / 2) := by
        rw [show -C / 2 = -(C / 2) by ring, Real.cos_neg]
      have hratio_hi :
          Real.sin (C + (Real.pi / 2 - C / 2)) / Real.cos (Real.pi / 2 - C / 2) = z := by
        rw [hsin_hi, hcos_hi, hz_def]
      have hratio_lo : Real.sin (C + -C / 2) / Real.cos (-C / 2) = z⁻¹ := by
        rw [hsin_lo, hcos_lo, hz_def, inv_div]
      have hcotC : Real.cot C = Real.cos C / Real.sin C := Real.cot_eq_cos_div_sin C
      have hcoeff : (1 + Real.cot C ^ 2) / Real.cot C ^ 2 = 1 / Real.cos C ^ 2 := by
        rw [hcotC]
        field_simp [hcosC, hsinC.ne']
        linarith [Real.sin_sq_add_cos_sq C]
      have hsum_z : z + z⁻¹ = 2 / Real.sin C := by
        have hsinC_half : Real.sin C = 2 * Real.sin (C / 2) * Real.cos (C / 2) := by
          have := Real.sin_two_mul (C / 2)
          ring_nf at this ⊢
          exact this
        rw [hz_def, hsinC_half]
        field_simp [hsin2.ne', hcos2.ne']
        linarith [Real.sin_sq_add_cos_sq (C / 2)]
      rw [htan_hi, htan_lo, hratio_hi, hratio_lo, Real.log_inv, hcoeff]
      have hlin : -z / Real.cot C + 1 / Real.cos C ^ 2 * Real.log z -
          (-(-z⁻¹) / Real.cot C + 1 / Real.cos C ^ 2 * -Real.log z) =
          -(z + z⁻¹) / Real.cot C + 2 / Real.cos C ^ 2 * Real.log z := by ring
      rw [hlin, hsum_z, hcotC]
      field_simp [hcosC, hsinC.ne']
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine (ContinuousOn.inv₀ Real.continuous_cos.continuousOn ?_).pow 2 |>.mul ?_
      · intro φ hφ
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩).ne'
      · refine Real.continuousOn_tan.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro φ hφ
        dsimp only [mem_ofPred_eq]
        rw [show Real.pi / 2 - C - φ = Real.pi / 2 - (C + φ) by ring, Real.cos_pi_div_two_sub]
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])).ne'

end IntegralJC

/-! ### Part 3: Two Points on Adjacent Sides -/

section AdjacentSide

private lemma arctan_mem_Icc_of_cot_Icc {α C t : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hC0 : 0 < C) (hCπ : C < Real.pi)
    (ht : t ∈ Icc (-Real.cot (α / 2)) (Real.cot (C / 2))) :
    Real.arctan t ∈ Icc (α / 2 - Real.pi / 2) (Real.pi / 2 - C / 2) := by
  constructor
  · rw [← tan_sub_pi_div_two_eq_neg_cot α] at ht
    have htan_mono := Real.arctan_le_arctan_iff.mpr ht.1
    rwa [Real.arctan_tan (by linarith) (by linarith)] at htan_mono
  · rw [← tan_pi_div_two_sub_half C] at ht
    have htan_mono := Real.arctan_le_arctan_iff.mpr ht.2
    rwa [Real.arctan_tan (by linarith) (by linarith)] at htan_mono

private lemma cos_pi_sub_angle_nonpos_iff {θ : ℝ} (h0 : 0 ≤ θ) (h3 : θ < 3 * Real.pi / 2) :
    Real.cos θ ≤ 0 ↔ Real.pi / 2 ≤ θ := by
  constructor
  · intro hcos
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hcos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)
  · intro hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)).le

/-- **Adjacent-side angular Thales condition (`\eqref{eq:angularcondition}`)**: for triangle angles
`A + B + C = π` and parameters `t ∈ [-cot (B / 2), cot (C / 2)]`,
`u ∈ [-cot (A / 2), cot (C / 2)]`, the dot-product inequality
`-cos C + sin C * (t + u) + cos C * t * u ≤ 0` holds if and only if
`arctan t + arctan u ≤ π / 2 - C`. -/
theorem adjacentSide_dot_nonpos_iff_arctan_le {A B C t u : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C = Real.pi)
    (ht : t ∈ Icc (-Real.cot (B / 2)) (Real.cot (C / 2)))
    (hu : u ∈ Icc (-Real.cot (A / 2)) (Real.cot (C / 2))) :
    -Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0 ↔
      Real.arctan t + Real.arctan u ≤ Real.pi / 2 - C := by
  set φ := Real.arctan t
  set ψ := Real.arctan u
  have hφ : φ ∈ Icc (B / 2 - Real.pi / 2) (Real.pi / 2 - C / 2) :=
    arctan_mem_Icc_of_cot_Icc hB (by linarith) hC (by linarith) ht
  have hψ : ψ ∈ Icc (A / 2 - Real.pi / 2) (Real.pi / 2 - C / 2) :=
    arctan_mem_Icc_of_cot_Icc hA (by linarith) hC (by linarith) hu
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  have ht_tan : t = Real.tan φ := (Real.tan_arctan t).symm
  have hu_tan : u = Real.tan ψ := (Real.tan_arctan u).symm
  have hcos_id : Real.cos (Real.pi - C - φ - ψ) =
      Real.cos φ * Real.cos ψ * (-Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u) := by
    rw [show Real.pi - C - φ - ψ = Real.pi - (C + (φ + ψ)) by ring, Real.cos_pi_sub,
      Real.cos_add, Real.cos_add, Real.sin_add, ht_tan, hu_tan,
      Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosφ.ne', hcosψ.ne']
    ring
  have hθ0 : 0 ≤ Real.pi - C - φ - ψ := by linarith [hφ.2, hψ.2]
  have hθ3 : Real.pi - C - φ - ψ < 3 * Real.pi / 2 := by linarith [hφ.1, hψ.1]
  have hpos_prod : 0 < Real.cos φ * Real.cos ψ := mul_pos hcosφ hcosψ
  have hmul_iff : (-Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0) ↔
      Real.cos (Real.pi - C - φ - ψ) ≤ 0 := by
    rw [hcos_id]
    exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos hpos_prod.le h,
      fun h => nonpos_of_mul_nonpos_right h hpos_prod⟩
  rw [hmul_iff, cos_pi_sub_angle_nonpos_iff hθ0 hθ3]
  dsimp only [φ, ψ]
  constructor <;> intro h <;> linarith

private lemma adjacentSide_slice_eq {A B C t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C = Real.pi) :
    volume {u : ℝ | t ∈ Icc (-Real.cot (B / 2)) (Real.cot (C / 2)) ∧
      u ∈ Icc (-Real.cot (A / 2)) (Real.cot (C / 2)) ∧
      -Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0} =
    ENNReal.ofReal
      (if t ∈ Icc (-Real.cot (B / 2)) (-(Real.cot (C / 2))⁻¹) then
        Real.cot (A / 2) + Real.cot (C / 2)
       else if t ∈ Ioc (-(Real.cot (C / 2))⁻¹) (Real.cot (C / 2)) then
        Real.cot (A / 2) + Real.tan (Real.pi / 2 - C - Real.arctan t)
       else 0) := by
  set x := Real.cot (A / 2)
  set y := Real.cot (B / 2)
  set z := Real.cot (C / 2)
  have htan_neg_half : Real.tan (-C / 2) = -z⁻¹ := tan_neg_half_eq_neg_cot_inv C
  have htan_pos_half : Real.tan (Real.pi / 2 - C / 2) = z := tan_pi_div_two_sub_half C
  have htan_lo_x : Real.tan (A / 2 - Real.pi / 2) = -x := tan_sub_pi_div_two_eq_neg_cot A
  by_cases ht : t ∈ Icc (-y) z
  · have hφ : Real.arctan t ∈ Icc (B / 2 - Real.pi / 2) (Real.pi / 2 - C / 2) :=
      arctan_mem_Icc_of_cot_Icc hB (by linarith) hC (by linarith) ht
    have h_iff : ∀ u ∈ Icc (-x) z,
        (-Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0) ↔
          Real.arctan t + Real.arctan u ≤ Real.pi / 2 - C :=
      fun u hu => adjacentSide_dot_nonpos_iff_arctan_le hA hB hC hsum ht hu
    by_cases ht_lo : t ≤ -z⁻¹
    · have h1 : t ∈ Icc (-y) (-z⁻¹) := ⟨ht.1, ht_lo⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      have h_all : {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-x) z ∧
          -Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0} = Icc (-x) z := by
        ext u
        dsimp only [mem_ofPred_eq]
        simp only [ht, true_and]
        refine ⟨fun h => h.1, fun hu => ⟨hu, (h_iff u hu).mpr ?_⟩⟩
        have hψ : Real.arctan u ∈ Icc (A / 2 - Real.pi / 2) (Real.pi / 2 - C / 2) :=
          arctan_mem_Icc_of_cot_Icc hA (by linarith) hC (by linarith) hu
        have hφ_le : Real.arctan t ≤ -C / 2 := by
          rw [← htan_neg_half] at ht_lo
          have := Real.arctan_le_arctan_iff.mpr ht_lo
          rwa [Real.arctan_tan (by linarith) (by linarith)] at this
        linarith [hψ.2]
      rw [h_all, Real.volume_Icc]
      congr 1
      ring
    · push Not at ht_lo
      have h1 : t ∉ Icc (-y) (-z⁻¹) := fun h => not_lt_of_ge h.2 ht_lo
      have h2 : t ∈ Ioc (-z⁻¹) z := ⟨ht_lo, ht.2⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      have hφ_gt : -C / 2 < Real.arctan t := by
        rw [← htan_neg_half] at ht_lo
        have := Real.arctan_lt_arctan_iff.mpr ht_lo
        rwa [Real.arctan_tan (by linarith) (by linarith)] at this
      have harg_mem : Real.pi / 2 - C - Real.arctan t ∈
          Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hφ.2], by linarith⟩
      have hu_hi_lt : Real.tan (Real.pi / 2 - C - Real.arctan t) < z := by
        rw [← htan_pos_half]
        exact tan_lt_tan_of_Ioo harg_mem ⟨by linarith, by linarith⟩ (by linarith)
      have hu_lo_le : -x ≤ Real.tan (Real.pi / 2 - C - Real.arctan t) := by
        rw [← htan_lo_x]
        exact tan_le_tan_of_Ioo ⟨by linarith [hA, hB, hC, hsum], by linarith⟩ harg_mem
          (by linarith [hφ.2, hA, hB, hC, hsum])
      have h_eq : {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-x) z ∧
          -Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0} =
          Icc (-x) (Real.tan (Real.pi / 2 - C - Real.arctan t)) := by
        ext u
        dsimp only [mem_ofPred_eq]
        simp only [ht, true_and, mem_Icc]
        constructor
        · rintro ⟨⟨hux, huz⟩, hdot⟩
          have harc := (h_iff u ⟨hux, huz⟩).mp hdot
          refine ⟨hux, (arctan_le_iff_le_tan_of_Ioo harg_mem).mp ?_⟩
          linarith
        · rintro ⟨hux, hule⟩
          have hu_mem : u ∈ Icc (-x) z := ⟨hux, hule.trans hu_hi_lt.le⟩
          refine ⟨hu_mem, (h_iff u hu_mem).mpr ?_⟩
          have := (arctan_le_iff_le_tan_of_Ioo harg_mem).mpr hule
          linarith
      rw [h_eq, Real.volume_Icc]
      congr 1
      ring
  · have hzpos : 0 < z := cot_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hy_lt : -y ≤ -z⁻¹ := by
      rw [← tan_sub_pi_div_two_eq_neg_cot B, ← tan_neg_half_eq_neg_cot_inv C]
      exact tan_le_tan_of_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h1 : t ∉ Icc (-y) (-z⁻¹) := fun h =>
      ht ⟨h.1, h.2.trans (by linarith [inv_pos.mpr hzpos])⟩
    have h2 : t ∉ Ioc (-z⁻¹) z := fun h => ht ⟨by linarith [hy_lt, h.1], h.2⟩
    have hemp : {u : ℝ | t ∈ Icc (-y) z ∧ u ∈ Icc (-x) z ∧
        -Real.cos C + Real.sin C * (t + u) + Real.cos C * t * u ≤ 0} = ∅ := by
      ext u
      simp [ht]
    rw [hemp, measure_empty, ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_right_iff.mpr (fun h => absurd h h2), ENNReal.ofReal_zero]

private lemma integral_tan_pi_div_two_sub_C_sub_arctan {C : ℝ} (hC0 : 0 < C) (hCπ : C < Real.pi) :
    (∫ t in (-(Real.cot (C / 2))⁻¹)..(Real.cot (C / 2)),
      Real.tan (Real.pi / 2 - C - Real.arctan t)) =
    2 * Real.log (Real.cot (C / 2)) - 2 * gamma (Real.cos C) := by
  have hab : -C / 2 ≤ Real.pi / 2 - C / 2 := by linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun t => Real.tan (Real.pi / 2 - C - Real.arctan t)
  let f : ℝ → ℝ := Real.tan
  let f' : ℝ → ℝ := fun φ => (Real.cos φ)⁻¹ ^ 2
  have hsub :
      (∫ φ in (-C / 2)..(Real.pi / 2 - C / 2), (g ∘ f) φ * f' φ) =
      ∫ t in (f (-C / 2))..(f (Real.pi / 2 - C / 2)), g t := by
    refine intervalIntegral.integral_comp_mul_deriv' ?_ ?_ ?_
    · intro φ hφ
      rw [uIcc_of_le hab, mem_Icc] at hφ
      have hcosφ : Real.cos φ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
      exact (Real.hasDerivAt_tan hcosφ).congr_deriv (by dsimp [f']; field_simp [hcosφ])
    · rw [uIcc_of_le hab]
      refine (ContinuousOn.inv₀ Real.continuous_cos.continuousOn ?_).pow 2
      intro φ hφ
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩).ne'
    · refine Real.continuousOn_tan.comp
        (continuous_const.sub Real.continuous_arctan).continuousOn ?_
      rintro _ ⟨φ, hφ, rfl⟩
      rw [uIcc_of_le hab, mem_Icc] at hφ
      dsimp only [mem_ofPred_eq, f]
      rw [Real.arctan_tan (by linarith) (by linarith),
        show Real.pi / 2 - C - φ = Real.pi / 2 - (C + φ) by ring, Real.cos_pi_div_two_sub]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])).ne'
  have hf_lo : f (-C / 2) = -(Real.cot (C / 2))⁻¹ := tan_neg_half_eq_neg_cot_inv C
  have hf_hi : f (Real.pi / 2 - C / 2) = Real.cot (C / 2) := tan_pi_div_two_sub_half C
  rw [hf_lo, hf_hi] at hsub
  rw [← hsub, ← integral_JC_eq hC0 hCπ]
  refine intervalIntegral.integral_congr fun φ hφ => ?_
  rw [uIcc_of_le hab, mem_Icc] at hφ
  dsimp only [Function.comp_apply, g, f, f']
  rw [Real.arctan_tan (by linarith) (by linarith), mul_comm]

/-- **Adjacent-side favorable arclength measure (`\eqref{eq:adjacent}`)**: for triangle angles
`A + B + C = π`, the 2D Lebesgue measure of
`{(t, u) ∈ [-cot (B / 2), cot (C / 2)] × [-cot (A / 2), cot (C / 2)] |`
`-cos C + sin C * (t + u) + cos C * t * u ≤ 0}` equals
`cot(A/2)*cot(B/2) + cot(B/2)*cot(C/2) + cot(C/2)*cot(A/2) - 1 + 2*log(cot(C/2)) - 2*Γ(cos C)`. -/
theorem volume_real_adjacentSide_favorable {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C = Real.pi) :
    (volume.prod volume).real
      {p : ℝ × ℝ | p.1 ∈ Icc (-Real.cot (B / 2)) (Real.cot (C / 2)) ∧
        p.2 ∈ Icc (-Real.cot (A / 2)) (Real.cot (C / 2)) ∧
        -Real.cos C + Real.sin C * (p.1 + p.2) + Real.cos C * p.1 * p.2 ≤ 0} =
    (Real.cot (A / 2) * Real.cot (B / 2) + Real.cot (B / 2) * Real.cot (C / 2) +
      Real.cot (C / 2) * Real.cot (A / 2)) - 1 +
      2 * Real.log (Real.cot (C / 2)) - 2 * gamma (Real.cos C) := by
  set x := Real.cot (A / 2)
  set y := Real.cot (B / 2)
  set z := Real.cot (C / 2)
  have hxpos : 0 < x := cot_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hypos : 0 < y := cot_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hzpos : 0 < z := cot_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htan_neg : Real.tan (-C / 2) = -z⁻¹ := tan_neg_half_eq_neg_cot_inv C
  have htan_pos : Real.tan (Real.pi / 2 - C / 2) = z := tan_pi_div_two_sub_half C
  have htan_lo : Real.tan (A / 2 - Real.pi / 2) = -x := tan_sub_pi_div_two_eq_neg_cot A
  have hy_lt : -y ≤ -z⁻¹ := by
    rw [← tan_sub_pi_div_two_eq_neg_cot B, ← htan_neg]
    exact tan_le_tan_of_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hz_lt : -z⁻¹ ≤ z := by linarith [inv_pos.mpr hzpos]
  set S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc (-y) z ∧ p.2 ∈ Icc (-x) z ∧
      -Real.cos C + Real.sin C * (p.1 + p.2) + Real.cos C * p.1 * p.2 ≤ 0}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet ((Icc (-y) z) ×ˢ (Icc (-x) z)) :=
      measurableSet_Icc.prod measurableSet_Icc
    have h2 : MeasurableSet
        {p : ℝ × ℝ | -Real.cos C + Real.sin C * (p.1 + p.2) + Real.cos C * p.1 * p.2 ≤ 0} :=
      isClosed_le
        ((continuous_const.add (continuous_const.mul (continuous_fst.add continuous_snd))).add
          ((continuous_const.mul continuous_fst).mul continuous_snd))
        continuous_const |>.measurableSet
    have hS_eq : S = ((Icc (-y) z) ×ˢ (Icc (-x) z)) ∩
        {p : ℝ × ℝ | -Real.cos C + Real.sin C * (p.1 + p.2) + Real.cos C * p.1 * p.2 ≤ 0} := by
      ext p
      simp only [S, mem_inter_iff, mem_prod, mem_ofPred_eq, and_assoc]
    rw [hS_eq]
    exact h1.inter h2
  set s₁ : Set ℝ := Icc (-y) (-z⁻¹)
  set s₂ : Set ℝ := Ioc (-z⁻¹) z
  set g₁ : ℝ → ℝ := fun _ => x + z
  set g₂ : ℝ → ℝ := fun t => x + Real.tan (Real.pi / 2 - C - Real.arctan t)
  set f : ℝ → ℝ := fun t => if t ∈ s₁ then g₁ t else if t ∈ s₂ then g₂ t else 0
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := by
    intro t
    dsimp [f, g₁, g₂]
    split_ifs with h1 h2
    · linarith
    · have h2_lo : -z⁻¹ < t := h2.1
      have h2_hi : t ≤ z := h2.2
      have hφ_gt : -C / 2 < Real.arctan t := by
        rw [← htan_neg] at h2_lo
        have := Real.arctan_lt_arctan_iff.mpr h2_lo
        rwa [Real.arctan_tan (by linarith) (by linarith)] at this
      have hφ_le : Real.arctan t ≤ Real.pi / 2 - C / 2 := by
        rw [← htan_pos] at h2_hi
        have := Real.arctan_le_arctan_iff.mpr h2_hi
        rwa [Real.arctan_tan (by linarith) (by linarith)] at this
      have hle : -x ≤ Real.tan (Real.pi / 2 - C - Real.arctan t) := by
        rw [← htan_lo]
        exact tan_le_tan_of_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    · exact le_rfl
  have hdisj : Disjoint s₁ s₂ := by
    rw [Set.disjoint_left]
    intro t h1 h2
    linarith [h1.2, h2.1]
  have hf_ind : f = s₁.indicator g₁ + s₂.indicator g₂ := by
    ext t
    simp only [Pi.add_apply, indicator_apply]
    by_cases h1 : t ∈ s₁
    · simp [f, h1, Set.disjoint_left.mp hdisj h1]
    · by_cases h2 : t ∈ s₂
      · simp [f, h1, h2]
      · simp [f, h1, h2]
  have hg₂_cont : ContinuousOn g₂ (Icc (-z⁻¹) z) := by
    refine continuousOn_const.add (Real.continuousOn_tan.comp
      (continuous_const.sub Real.continuous_arctan).continuousOn ?_)
    intro t ht
    have ht_lo : -z⁻¹ ≤ t := ht.1
    have ht_hi : t ≤ z := ht.2
    have hφ1 : -C / 2 ≤ Real.arctan t := by
      rw [← htan_neg] at ht_lo
      have := Real.arctan_le_arctan_iff.mpr ht_lo
      rwa [Real.arctan_tan (by linarith) (by linarith)] at this
    have hφ2 : Real.arctan t ≤ Real.pi / 2 - C / 2 := by
      rw [← htan_pos] at ht_hi
      have := Real.arctan_le_arctan_iff.mpr ht_hi
      rwa [Real.arctan_tan (by linarith) (by linarith)] at this
    dsimp only [mem_ofPred_eq]
    rw [show Real.pi / 2 - C - Real.arctan t = Real.pi / 2 - (C + Real.arctan t) by ring,
      Real.cos_pi_div_two_sub]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hint1 : IntegrableOn g₁ s₁ volume := continuousOn_const.integrableOn_Icc
  have hint2 : IntegrableOn g₂ s₂ volume := hg₂_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_int : Integrable f volume := by
    rw [hf_ind]
    exact (hint1.integrable_indicator measurableSet_Icc).add
      (hint2.integrable_indicator measurableSet_Ioc)
  rw [Measure.real_def, Measure.prod_apply hS_meas]
  have h_lint : (∫⁻ t, volume (Prod.mk t ⁻¹' S)) = ∫⁻ t, ENNReal.ofReal (f t) := by
    refine lintegral_congr fun t => ?_
    exact adjacentSide_slice_eq hA hB hC hsum
  rw [h_lint, ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg)
    hf_int.aestronglyMeasurable, hf_ind]
  simp only [Pi.add_apply]
  rw [integral_add (hint1.integrable_indicator measurableSet_Icc)
      (hint2.integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy_lt,
    ← intervalIntegral.integral_of_le hz_lt, intervalIntegral.integral_const, smul_eq_mul]
  have htan_cont : ContinuousOn (fun t => Real.tan (Real.pi / 2 - C - Real.arctan t))
      (Icc (-z⁻¹) z) :=
    (hg₂_cont.sub (continuousOn_const (c := x))).congr (fun t _ => by simp [g₂])
  dsimp only [g₁, g₂]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (htan_cont.intervalIntegrable_of_Icc hz_lt),
    intervalIntegral.integral_const, smul_eq_mul,
    integral_tan_pi_div_two_sub_C_sub_arctan hC (by linarith)]
  field_simp [hzpos.ne']
  ring

/-- **Cyclic sum of adjacent-side favorable measures (`\eqref{eq:adjacentsum}`)**: summing the
six ordered adjacent-side favorable measures yields
`6 * q - 6 + 4 * log p - 4 * (Γ(cos A) + Γ(cos B) + Γ(cos C))`. -/
theorem sum_adjacentSide_favorable {A B C x y z p q : ℝ}
    (hx : x = Real.cot (A / 2)) (hy : y = Real.cot (B / 2)) (hz : z = Real.cot (C / 2))
    (hxpos : 0 < x) (hypos : 0 < y) (hzpos : 0 < z)
    (hxyz : x * y * z = p) (hq : q = x * y + y * z + z * x) :
    2 * ((x * y + y * z + z * x) - 1 + 2 * Real.log (Real.cot (C / 2)) -
      2 * gamma (Real.cos C)) +
    2 * ((y * z + z * x + x * y) - 1 + 2 * Real.log (Real.cot (A / 2)) -
      2 * gamma (Real.cos A)) +
    2 * ((z * x + x * y + y * z) - 1 + 2 * Real.log (Real.cot (B / 2)) -
      2 * gamma (Real.cos B)) =
    6 * q - 6 + 4 * Real.log p -
      4 * (gamma (Real.cos A) + gamma (Real.cos B) + gamma (Real.cos C)) := by
  rw [← hx, ← hy, ← hz, ← hq]
  have hlog : Real.log z + Real.log x + Real.log y = Real.log p := by
    rw [← hxyz, Real.log_mul (mul_pos hxpos hypos).ne' hzpos.ne',
      Real.log_mul hxpos.ne' hypos.ne']
    ring
  linarith

end AdjacentSide

end Papers.arxiv_2608_27491
