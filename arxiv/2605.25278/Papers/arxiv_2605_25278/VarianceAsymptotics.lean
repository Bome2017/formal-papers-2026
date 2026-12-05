module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25278.VarianceIntegrability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Symmetric Variance Reduction, Tail Asymptotic Bounds, and Pure-DCT Convergence

Bridges finite-horizon variance integrals and long-time CLT asymptotics:
1. Symmetric triangle-integral Fubini identity (`integral_Icc_prod_sub_eq`).
2. Uniform tail decay bounds in `|r t| + |r' t| + |r'' t|` assuming only `r, r', r'' → 0`.
3. Global `L¹(0, ∞)` and first-moment integrability from `L¹` components or Piterbarg.
4. Pure-DCT Cesàro convergence (`tendsto_cesaro_integral_of_integrableOn`,
   `cesaro_integral_split_of_mul_integrableOn`).

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `section:variance_derivation1`, `eq:variance_formula_triple_integral`, `eq:pieterbarg_condition`,
  `eq:variance_formula_triple_integral_CLT`, `section:crossings`,
  `eq:variance_formula_triple_integral_crossing`,
  `eq:variance_formula_triple_integral_CLT_crossing`.

## Formalization Notes

None.
-/

public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace Papers.arxiv_2605_25278

/-! ### 1. Symmetric Triangle-Integral Fubini Identity -/

section TriangleFubini

private def shearEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - p.1)
  invFun q := (q.1, q.1 + q.2)
  left_inv p := by simp
  right_inv q := by simp
  measurable_toFun := (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_fst.add continuous_snd)).measurable

private lemma measurePreserving_shearEquiv : MeasurePreserving shearEquiv volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product (continuous_snd.sub continuous_fst).measurable
    (Eventually.of_forall fun x ↦ (measurePreserving_sub_right volume x).map_eq)

private def triSet (T : ℝ) : Set (ℝ × ℝ) := (Set.Ioi 0 ×ˢ Set.Ioi 0) ∩ {q | q.1 + q.2 ≤ T}

private lemma triSet_subset_prod_Ioc (T : ℝ) : triSet T ⊆ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := by
  intro ⟨_, _⟩ h; simp only [triSet, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
    Set.mem_ofPred_eq] at h; exact ⟨⟨h.1.1, by linarith⟩, ⟨h.1.2, by linarith⟩⟩

private lemma shearEquiv_preimage_tri (T : ℝ) :
    shearEquiv ⁻¹' triSet T = {p : ℝ × ℝ | p.1 < p.2} ∩ (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) := by
  ext ⟨x, y⟩; simp only [triSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
    Set.mem_ofPred_eq, Set.mem_Ioc, shearEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact ⟨fun ⟨⟨hx, hyx⟩, _⟩ ↦ let hxy := sub_pos.mp hyx
      ⟨hxy, ⟨hx, hxy.le.trans (by linarith)⟩, ⟨hx.trans hxy, by linarith⟩⟩,
    fun ⟨hxy, ⟨hx, _⟩, _⟩ ↦ ⟨⟨hx, sub_pos.mpr hxy⟩, by linarith⟩⟩

private lemma integrableOn_snd_Ioc {f : ℝ → ℝ} {T : ℝ}
    (hf_int : IntegrableOn f (Set.Ioc 0 T) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ f q.2) (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) volume := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact hf_int.integrable.comp_snd _

private lemma integrableOn_upper_and_swap {f : ℝ → ℝ} {T : ℝ}
    (hf_int : IntegrableOn f (Set.Ioc 0 T) volume) :
    let F₁ : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 < p.2}).indicator fun p ↦ f (p.2 - p.1)
    IntegrableOn F₁ (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) volume ∧
      IntegrableOn (F₁ ∘ Prod.swap) (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) volume := by
  intro F₁
  have hF₁ : IntegrableOn F₁ (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) volume :=
    (integrableOn_indicator_iff
      (measurableSet_lt measurable_fst measurable_snd).nullMeasurableSet).mpr <| by
      rw [← shearEquiv_preimage_tri T]
      exact (measurePreserving_shearEquiv.integrableOn_comp_preimage
        shearEquiv.measurableEmbedding).mpr
        ((integrableOn_snd_Ioc hf_int).mono_set (triSet_subset_prod_Ioc T))
  refine ⟨hF₁, ?_⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF₁ ⊢; exact hF₁.swap

private lemma prod_sub_eq_add_swap {f : ℝ → ℝ} (hf_even : ∀ t, f (-t) = f t) :
    (fun p : ℝ × ℝ ↦ if p.1 = p.2 then 0 else f (p.2 - p.1)) =
      fun p ↦ (({p : ℝ × ℝ | p.1 < p.2}).indicator fun p ↦ f (p.2 - p.1)) p +
        ((({p : ℝ × ℝ | p.1 < p.2}).indicator fun p ↦ f (p.2 - p.1)) ∘ Prod.swap) p := by
  ext ⟨x, y⟩; rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [hlt.ne, hlt, not_lt_of_gt hlt]
  · simp
  · simp [hgt.ne', hgt, not_lt_of_gt hgt, show f (x - y) = f (y - x) by
      rw [← hf_even (x - y), neg_sub]]

/-- For an even function `f` integrable on `(0, T]`, the off-diagonal kernel
`(s, t) ↦ if s = t then 0 else f (t - s)` is integrable on `[0, T] × [0, T]`. -/
theorem integrableOn_Icc_prod_sub_of_even {f : ℝ → ℝ} {T : ℝ}
    (hf_even : ∀ t, f (-t) = f t) (hf_int : IntegrableOn f (Set.Ioc 0 T) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ if p.1 = p.2 then 0 else f (p.2 - p.1))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) volume := by
  obtain ⟨hF₁, hF₂⟩ := integrableOn_upper_and_swap hf_int
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioc_eq_restrict_Icc,
    Measure.prod_restrict, ← Measure.volume_eq_prod, prod_sub_eq_add_swap hf_even]
  exact hF₁.add hF₂

/-- **Symmetric triangle-integral Fubini identity**: for `0 < T`, even `f`, and
`IntegrableOn f (Set.Ioc 0 T) volume`, the square integral of `(s, t) ↦ 1_{s ≠ t} f (t - s)`
equals `2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * f t`. -/
theorem integral_Icc_prod_sub_eq {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_even : ∀ t, f (-t) = f t) (hf_int : IntegrableOn f (Set.Ioc 0 T) volume) :
    ∫ p in Set.Icc 0 T ×ˢ Set.Icc 0 T, (if p.1 = p.2 then 0 else f (p.2 - p.1)) =
      2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * f t := by
  let F₁ : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 < p.2}).indicator fun p ↦ f (p.2 - p.1)
  obtain ⟨hF₁, hF₂⟩ := integrableOn_upper_and_swap hf_int
  have htri_meas : MeasurableSet (triSet T) := (measurableSet_Ioi.prod measurableSet_Ioi).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have htri_int : Integrable ((triSet T).indicator fun q : ℝ × ℝ ↦ f q.2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (integrableOn_snd_Ioc hf_int).indicator htri_meas
  have hF₁_val : ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, F₁ p =
      T * ∫ τ in Set.Ioc 0 T, (1 - τ / T) * f τ := by
    calc ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, F₁ p
        = ∫ p in {p : ℝ × ℝ | p.1 < p.2} ∩ (Set.Ioc 0 T ×ˢ Set.Ioc 0 T), f (p.2 - p.1) := by
          rw [setIntegral_indicator (measurableSet_lt measurable_fst measurable_snd),
            Set.inter_comm]
      _ = ∫ q in triSet T, f q.2 := by
          rw [← shearEquiv_preimage_tri T]
          exact measurePreserving_shearEquiv.setIntegral_preimage_emb
            shearEquiv.measurableEmbedding (fun q : ℝ × ℝ ↦ f q.2) (triSet T)
      _ = ∫ q in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, (triSet T).indicator (fun q ↦ f q.2) q := by
          rw [setIntegral_indicator htri_meas,
            Set.inter_eq_self_of_subset_right (triSet_subset_prod_Ioc T)]
      _ = ∫ x in Set.Ioc 0 T, ∫ τ in Set.Ioc 0 T, (triSet T).indicator (fun q ↦ f q.2) (x, τ) :=
          by rw [Measure.volume_eq_prod, setIntegral_prod _ (by
            rwa [IntegrableOn, ← Measure.prod_restrict])]
      _ = ∫ τ in Set.Ioc 0 T, ∫ x in Set.Ioc 0 T, (triSet T).indicator (fun q ↦ f q.2) (x, τ) :=
          integral_integral_swap htri_int
      _ = ∫ τ in Set.Ioc 0 T, T * ((1 - τ / T) * f τ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
          have hslice : Set.Ioc (0 : ℝ) T ∩ {x : ℝ | (x, τ) ∈ triSet T} = Set.Ioc 0 (T - τ) := by
            ext x; simp only [triSet, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_prod, Set.mem_Ioi,
              Set.mem_ofPred_eq]
            exact ⟨fun h ↦ ⟨h.1.1, by linarith [h.2.2]⟩,
              fun h ↦ ⟨⟨h.1, by linarith [hτ.1]⟩, ⟨h.1, hτ.1⟩, by linarith⟩⟩
          have hslice_meas : MeasurableSet {x : ℝ | (x, τ) ∈ triSet T} :=
            htri_meas.preimage (measurable_id.prodMk measurable_const)
          rw [show (fun x : ℝ ↦ (triSet T).indicator (fun q ↦ f q.2) (x, τ)) =
              ({x : ℝ | (x, τ) ∈ triSet T}).indicator (fun _ ↦ f τ) from funext fun x ↦ by
              by_cases hx : (x, τ) ∈ triSet T <;> simp [hx],
            setIntegral_indicator hslice_meas, hslice, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le (sub_nonneg.mpr hτ.2)]; field_simp [hT.ne']; ring
      _ = T * ∫ τ in Set.Ioc 0 T, (1 - τ / T) * f τ := integral_const_mul T _
  rw [prod_sub_eq_add_swap hf_even, show ∫ p in Set.Icc 0 T ×ˢ Set.Icc 0 T, F₁ p +
      (F₁ ∘ Prod.swap) p = ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, F₁ p + (F₁ ∘ Prod.swap) p by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioc_eq_restrict_Icc,
        Measure.prod_restrict, ← Measure.volume_eq_prod], integral_add hF₁ hF₂,
    show ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, (F₁ ∘ Prod.swap) p =
      ∫ p in Set.Ioc 0 T ×ˢ Set.Ioc 0 T, F₁ p by
      rw [Measure.volume_eq_prod]; exact setIntegral_prod_swap _ _ F₁, hF₁_val]; ring

end TriangleFubini

/-! ### 2. Uniform Asymptotic Decay Bounds -/

section TailBounds

private def tailA (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))

private def tailB (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (Real.exp (-corrAlpha r t * corrGamma r u t ^ 2) / (2 * √(corrAlpha r t * corrBeta r t))) *
    (1 + √Real.pi * corrGamma r u t * √(corrAlpha r t + corrBeta r t) *
      Real.exp (corrAlpha r t ^ 2 * corrGamma r u t ^ 2 / (corrAlpha r t + corrBeta r t)) *
      TauCeti.Real.erf (corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t)))

private def tailD (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (corrAlpha r t - corrBeta r t - 2 * corrAlpha r t * corrBeta r t * corrGamma r u t ^ 2) /
    (corrAlpha r t * corrBeta r t)

private def tailT (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  Real.owensT (corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
    (corrAlpha r t + corrBeta r t))) √(corrAlpha r t / corrBeta r t)

private def tailL₀ (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0)

private lemma abs_mul_sub_mul_le {x₁ x₀ y₁ y₀ Mx My : ℝ}
    (hx₀ : |x₀| ≤ Mx) (hy₁ : |y₁| ≤ My) :
    |x₁ * y₁ - x₀ * y₀| ≤ My * |x₁ - x₀| + Mx * |y₁ - y₀| := by
  rw [show x₁ * y₁ - x₀ * y₀ = (x₁ - x₀) * y₁ + x₀ * (y₁ - y₀) by ring]
  calc |(x₁ - x₀) * y₁ + x₀ * (y₁ - y₀)|
      ≤ |(x₁ - x₀) * y₁| + |x₀ * (y₁ - y₀)| := abs_add_le _ _
    _ = |x₁ - x₀| * |y₁| + |x₀| * |y₁ - y₀| := by rw [abs_mul, abs_mul]
    _ ≤ |x₁ - x₀| * My + Mx * |y₁ - y₀| := by gcongr
    _ = My * |x₁ - x₀| + Mx * |y₁ - y₀| := by ring

private lemma abs_exp_sub_exp_le {a b M : ℝ} (hdiff : |a - b| ≤ M) :
    |Real.exp a - Real.exp b| ≤ (Real.exp b * Real.exp M) * |a - b| := by
  rw [show Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel], abs_mul, abs_of_pos (Real.exp_pos b)]
  calc Real.exp b * |Real.exp (a - b) - 1|
      ≤ Real.exp b * (|a - b| * Real.exp |a - b|) := mul_le_mul_of_nonneg_left
        (TauCeti.abs_exp_sub_one_le_mul_exp_abs (a - b)) (Real.exp_pos b).le
    _ ≤ Real.exp b * (|a - b| * Real.exp M) := by gcongr
    _ = (Real.exp b * Real.exp M) * |a - b| := by ring

private lemma abs_owensT_le_quarter (h a : ℝ) : |Real.owensT h a| ≤ 1 / 4 := by
  have harctan : |Real.arctan a| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩
  have hexp : Real.exp (-h ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg h)) zero_le_two)
  calc |Real.owensT h a|
      ≤ |Real.arctan a| * Real.exp (-h ^ 2 / 2) / (2 * Real.pi) := Real.abs_owensT_le h a
    _ ≤ (Real.pi / 2) * 1 / (2 * Real.pi) := by gcongr
    _ = 1 / 4 := by field_simp [Real.pi_pos.ne']; ring

private lemma tail_bound_A {r₀ u : ℝ} (hr₀ : 0 < r₀) :
    ∃ M_A > 0, ∃ C_A > 0, ∀ rt : ℝ, |rt| ≤ r₀ / 4 →
      |Real.exp (-(1 / (rt + r₀)) * u ^ 2) / (4 * Real.pi ^ 2 * √(r₀ ^ 2 - rt ^ 2))| ≤ M_A ∧
        |Real.exp (-(1 / (rt + r₀)) * u ^ 2) / (4 * Real.pi ^ 2 * √(r₀ ^ 2 - rt ^ 2)) -
          (4 * Real.pi ^ 2)⁻¹ * r₀⁻¹ * Real.exp (-u ^ 2 / r₀)| ≤ C_A * |rt| := by
  let C_expδ :=
    Real.exp (-u ^ 2 / r₀) * Real.exp (u ^ 2 / (3 * r₀)) * (4 * u ^ 2 / (3 * r₀ ^ 2))
  refine ⟨(4 * Real.pi ^ 2)⁻¹ * (4 / (3 * r₀)), by positivity,
    (4 * Real.pi ^ 2)⁻¹ * ((3 * r₀ ^ 2)⁻¹ + 4 / (3 * r₀) * C_expδ), by positivity, fun rt hrt ↦ ?_⟩
  have ⟨_, _⟩ := abs_le.mp hrt; have hr_sum_lo : 3 / 4 * r₀ ≤ rt + r₀ := by linarith
  have hsq_lo : 3 / 4 * r₀ ≤ √(r₀ ^ 2 - rt ^ 2) :=
    (Real.sqrt_sq (by positivity : 0 ≤ 3 / 4 * r₀)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_abs rt]))
  have hs_pos : 0 < √(r₀ ^ 2 - rt ^ 2) := by linarith
  have hinv_rs_err : |(√(r₀ ^ 2 - rt ^ 2))⁻¹ - r₀⁻¹| ≤ (3 * r₀ ^ 2)⁻¹ * |rt| := by
    have hden : 3 / 4 * r₀ ^ 3 ≤ r₀ * √(r₀ ^ 2 - rt ^ 2) * (r₀ + √(r₀ ^ 2 - rt ^ 2)) :=
      (by ring : 3 / 4 * r₀ ^ 3 = r₀ * (3 / 4 * r₀) * r₀).trans_le
        (mul_le_mul (mul_le_mul_of_nonneg_left hsq_lo hr₀.le) (by linarith) hr₀.le (by positivity))
    have hid : (√(r₀ ^ 2 - rt ^ 2))⁻¹ - r₀⁻¹ =
        rt ^ 2 / (r₀ * √(r₀ ^ 2 - rt ^ 2) * (r₀ + √(r₀ ^ 2 - rt ^ 2))) := by
      field_simp [hs_pos.ne', hr₀.ne', (by linarith : 0 < r₀ + √(r₀ ^ 2 - rt ^ 2)).ne']
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by nlinarith : 0 ≤ r₀ ^ 2 - rt ^ 2)]; ring
    rw [hid, abs_div, abs_of_pos (mul_pos (mul_pos hr₀ hs_pos) (by linarith)), abs_pow, sq]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hrt (abs_nonneg _))
      (by positivity) hden).trans_eq (by field_simp [hr₀.ne'])
  have hexpδ_bd : |Real.exp (-(1 / (rt + r₀)) * u ^ 2)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (div_nonneg zero_le_one (by linarith))) (sq_nonneg u)
  have hdiff_le : |-(1 / (rt + r₀)) * u ^ 2 - (-u ^ 2 / r₀)| ≤
      (4 * u ^ 2 / (3 * r₀ ^ 2)) * |rt| := by
    rw [show -(1 / (rt + r₀)) * u ^ 2 - (-u ^ 2 / r₀) = u ^ 2 * rt / (r₀ * (rt + r₀)) by
        field_simp [hr₀.ne', (by linarith : 0 < rt + r₀).ne']; ring, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg u), abs_of_pos (mul_pos hr₀ (by linarith : 0 < rt + r₀))]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith : 3 / 4 * r₀ ^ 2 ≤ r₀ * (rt + r₀))).trans_eq (by ring)
  have hexpδ_err :
      |Real.exp (-(1 / (rt + r₀)) * u ^ 2) - Real.exp (-u ^ 2 / r₀)| ≤ C_expδ * |rt| :=
    (abs_exp_sub_exp_le (M := u ^ 2 / (3 * r₀)) (hdiff_le.trans
      ((mul_le_mul_of_nonneg_left hrt (by positivity)).trans_eq (by field_simp [hr₀.ne'])))).trans
      ((mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq (by dsimp [C_expδ]; ring))
  have hA_eq : Real.exp (-(1 / (rt + r₀)) * u ^ 2) / (4 * Real.pi ^ 2 * √(r₀ ^ 2 - rt ^ 2)) =
      (4 * Real.pi ^ 2)⁻¹ * ((√(r₀ ^ 2 - rt ^ 2))⁻¹ * Real.exp (-(1 / (rt + r₀)) * u ^ 2)) := by
    ring
  have hinv_bd : |(√(r₀ ^ 2 - rt ^ 2))⁻¹| ≤ 4 / (3 * r₀) := by
    rw [abs_of_nonneg (by positivity)]
    exact (inv_anti₀ (by positivity) hsq_lo).trans_eq (by field_simp [hr₀.ne'])
  refine ⟨?_, ?_⟩
  · rw [hA_eq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi ^ 2)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hinv_bd hexpδ_bd (abs_nonneg _) (by positivity))
      (by positivity)).trans_eq (by ring)
  · have hmul := abs_mul_sub_mul_le (x₁ := (√(r₀ ^ 2 - rt ^ 2))⁻¹) (x₀ := r₀⁻¹)
      (y₁ := Real.exp (-(1 / (rt + r₀)) * u ^ 2)) (y₀ := Real.exp (-u ^ 2 / r₀))
      (Mx := 4 / (3 * r₀)) (My := 1)
      (by rw [abs_of_pos (inv_pos.mpr hr₀)]; field_simp [hr₀.ne']; linarith) hexpδ_bd
    rw [hA_eq, show (4 * Real.pi ^ 2)⁻¹ * r₀⁻¹ * Real.exp (-u ^ 2 / r₀) =
        (4 * Real.pi ^ 2)⁻¹ * (r₀⁻¹ * Real.exp (-u ^ 2 / r₀)) by ring,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi ^ 2)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hmul.trans (add_le_add (mul_le_mul_of_nonneg_left
      hinv_rs_err zero_le_one) (mul_le_mul_of_nonneg_left hexpδ_err (by positivity))))
      (by positivity)).trans_eq (by ring)

private lemma tail_bound_corr_branch {r₀ q₀ s pt q' : ℝ} (hr₀ : 0 < r₀) (hq₀ : 0 < q₀)
    (hs : |s| ≤ r₀ / 4) (hpt1 : |pt| ≤ 1) (hpt2 : pt ^ 2 ≤ r₀ * q₀ / 8) (hq' : |q'| ≤ q₀ / 4) :
    let d := pt ^ 2 + (q' - q₀) * (s + r₀)
    let val := -(s + r₀) / (2 * d)
    let C_α := (1 + 5 / 4 * r₀) / (1 / 2 * r₀ * q₀ ^ 2)
    3 / (16 * q₀) ≤ val ∧ val ≤ 5 / (2 * q₀) ∧ |val - (2 * q₀)⁻¹| ≤ C_α * (|pt| + |q'|) := by
  intro d val C_α
  have ⟨hs1, hs2⟩ := abs_le.mp hs; have ⟨hq1, hq2⟩ := abs_le.mp hq'
  have hd_lo : 1 / 4 * r₀ * q₀ ≤ -d := by
    have hmul := mul_le_mul (by linarith : 3 / 4 * q₀ ≤ q₀ - q') (by linarith : 3 / 4 * r₀ ≤ s + r₀)
      (by linarith) (by linarith)
    calc 1 / 4 * r₀ * q₀ = 4 / 16 * (r₀ * q₀) := by ring
      _ ≤ 7 / 16 * (r₀ * q₀) := by gcongr; norm_num
      _ = 3 / 4 * q₀ * (3 / 4 * r₀) - r₀ * q₀ / 8 := by ring
      _ ≤ (q₀ - q') * (s + r₀) - pt ^ 2 := sub_le_sub hmul hpt2
      _ = -d := by dsimp [d]; ring
  have hd_hi : -d ≤ 2 * r₀ * q₀ := by dsimp [d]; nlinarith [sq_nonneg pt, mul_pos hr₀ hq₀]
  have hd_neg : d < 0 := by linarith [mul_pos hr₀ hq₀]
  have hval_eq : val = (s + r₀) / (2 * (-d)) := by dsimp [val]; field_simp [hd_neg.ne]
  refine ⟨hval_eq ▸ (by field_simp [hr₀.ne', hq₀.ne']; ring : 3 / (16 * q₀) = (3 / 4 * r₀) /
    (2 * (2 * r₀ * q₀))).trans_le (div_le_div₀ (by linarith) (by linarith) (by linarith)
    (by linarith)), hval_eq ▸ (div_le_div₀ (by linarith) (by linarith : s + r₀ ≤ 5 / 4 * r₀)
    (by positivity) (by linarith) : (s + r₀) / (2 * (-d)) ≤ (5 / 4 * r₀) /
    (2 * (1 / 4 * r₀ * q₀))).trans_eq (by field_simp [hr₀.ne', hq₀.ne']), ?_⟩
  have hid : val - (2 * q₀)⁻¹ = -(pt ^ 2 + q' * (s + r₀)) / (2 * q₀ * d) := by
    dsimp [val]; field_simp [hq₀.ne', hd_neg.ne]; dsimp [d]; ring
  have hp_sq : pt ^ 2 ≤ |pt| := by
    rw [← sq_abs pt, sq]; exact mul_le_of_le_one_right (abs_nonneg _) hpt1
  have hnum : |pt ^ 2 + q' * (s + r₀)| ≤ (1 + 5 / 4 * r₀) * (|pt| + |q'|) :=
    (abs_add_le _ _).trans <| by
      rw [abs_of_nonneg (sq_nonneg pt), abs_mul, abs_of_pos (by linarith : 0 < s + r₀)]
      exact (add_le_add hp_sq (mul_le_mul_of_nonneg_left (by linarith : s + r₀ ≤ 5 / 4 * r₀)
        (abs_nonneg _))).trans (by nlinarith [abs_nonneg pt, abs_nonneg q'])
  rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * q₀), abs_of_neg hd_neg]
  exact (div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul_of_nonneg_left hd_lo (by positivity))).trans_eq (by dsimp [C_α]; ring)

private lemma tail_bound_B_and_D {q₀ C_α M_γ : ℝ} (hq₀ : 0 < q₀) (hC_α : 0 < C_α)
    (hM_γ : 0 ≤ M_γ) :
    ∃ M_B > 0, ∃ C_B > 0, ∃ C_D > 0, ∀ {α β γ ε : ℝ}, 0 ≤ ε →
      3 / (16 * q₀) ≤ α → α ≤ 5 / (2 * q₀) → 3 / (16 * q₀) ≤ β → β ≤ 5 / (2 * q₀) →
      |α - (2 * q₀)⁻¹| ≤ C_α * ε → |β - (2 * q₀)⁻¹| ≤ C_α * ε →
      |γ| ≤ M_γ → |γ| ≤ M_γ * ε → γ ^ 2 ≤ M_γ ^ 2 * ε →
      let B := (Real.exp (-α * γ ^ 2) / (2 * √(α * β))) *
        (1 + √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
          TauCeti.Real.erf (α * γ / √(α + β)))
      |B| ≤ M_B ∧ |B - q₀| ≤ C_B * ε ∧
        |(α - β - 2 * α * β * γ ^ 2) / (α * β)| ≤ C_D * ε := by
  let C_inv := 32 * q₀ ^ 3 / 3 * ((5 / (2 * q₀) + (2 * q₀)⁻¹) * C_α)
  let C_expαγ := 5 / (2 * q₀) * M_γ ^ 2
  let C_E := √Real.pi * √(5 / q₀) * Real.exp (5 / (2 * q₀) * M_γ ^ 2) * M_γ
  let M_B := (8 * q₀ / 3) * (1 + C_E); let C_B := (1 + C_E) * (q₀ * C_expαγ + C_inv) + q₀ * C_E
  let C_D := (256 * q₀ ^ 2 / 9) * (2 * C_α + 2 * (5 / (2 * q₀)) ^ 2 * M_γ ^ 2)
  refine ⟨M_B, by positivity, C_B, by positivity, C_D, by positivity,
    fun {α β γ ε} hε hα_lo hα_hi hβ_lo hβ_hi hα_err hβ_err hγ_bd hγ_err hγ_sq_err ↦ ?_⟩
  have hα_lo' : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hβ_lo' : 0 < β := lt_of_lt_of_le (by positivity) hβ_lo
  have hαβ_lo : 9 / (256 * q₀ ^ 2) ≤ α * β :=
    (by ring : 9 / (256 * q₀ ^ 2) = 3 / (16 * q₀) * (3 / (16 * q₀))).trans_le
      (mul_le_mul hα_lo hβ_lo (by positivity) hα_lo'.le)
  have h2s_lo : 3 / (8 * q₀) ≤ 2 * √(α * β) := by
    have hsq := (Real.sqrt_sq (by positivity : 0 ≤ 3 / (16 * q₀))).symm.trans_le
      (Real.sqrt_le_sqrt ((by ring : (3 / (16 * q₀)) ^ 2 = 9 / (256 * q₀ ^ 2)).trans_le hαβ_lo))
    linarith [show (3 : ℝ) / (8 * q₀) = 2 * (3 / (16 * q₀)) by ring]
  have h2s_bd : |(2 * √(α * β))⁻¹| ≤ 8 * q₀ / 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact (inv_anti₀ (by positivity) h2s_lo).trans_eq (by field_simp [hq₀.ne'])
  have h2s_err : |(2 * √(α * β))⁻¹ - q₀| ≤ C_inv * ε := by
    have hprod_err :
        |α * β - (2 * q₀)⁻¹ * (2 * q₀)⁻¹| ≤ (5 / (2 * q₀) + (2 * q₀)⁻¹) * C_α * ε :=
      ((abs_mul_sub_mul_le (x₁ := α) (x₀ := (2 * q₀)⁻¹) (y₁ := β) (y₀ := (2 * q₀)⁻¹)
        (Mx := (2 * q₀)⁻¹) (My := 5 / (2 * q₀)) (abs_of_pos (inv_pos.mpr (by positivity))).le
        (by rwa [abs_of_pos hβ_lo'])).trans (add_le_add (mul_le_mul_of_nonneg_left hα_err
        (by positivity)) (mul_le_mul_of_nonneg_left hβ_err (by positivity)))).trans_eq (by ring)
    have hden : 3 / (32 * q₀ ^ 3) ≤ 2 * √(α * β) * (2 * q₀)⁻¹ * (√(α * β) + (2 * q₀)⁻¹) :=
      (by field_simp [hq₀.ne']; norm_num : 3 / (32 * q₀ ^ 3) =
        (3 / (8 * q₀)) * (2 * q₀)⁻¹ * (2 * q₀)⁻¹).trans_le (mul_le_mul
        (mul_le_mul_of_nonneg_right h2s_lo (by positivity))
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity) (by positivity))
    have hs_pos : 0 < √(α * β) := Real.sqrt_pos.mpr (mul_pos hα_lo' hβ_lo')
    have hid : (2 * √(α * β))⁻¹ - q₀ = ((2 * q₀)⁻¹ * (2 * q₀)⁻¹ - α * β) /
        (2 * √(α * β) * (2 * q₀)⁻¹ * (√(α * β) + (2 * q₀)⁻¹)) := by
      field_simp [hs_pos.ne', hq₀.ne', (by positivity : 0 < √(α * β) + (2 * q₀)⁻¹).ne']
      rw [show (1 - 2 * √(α * β) * q₀) * (2 * √(α * β) * q₀ + 1) =
        1 - 4 * (√(α * β)) ^ 2 * q₀ ^ 2 by ring, Real.sq_sqrt (mul_pos hα_lo' hβ_lo').le]; ring
    rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos (mul_pos (mul_pos two_pos hs_pos)
      (by positivity)) (by positivity))]
    exact (div_le_div₀ (by positivity) hprod_err (by positivity) hden).trans_eq
      (by dsimp [C_inv]; field_simp [hq₀.ne'])
  have hexpαγ_bd : |Real.exp (-α * γ ^ 2)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_lo'.le) (sq_nonneg γ)
  have hexpαγ_err : |Real.exp (-α * γ ^ 2) - 1| ≤ C_expαγ * ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr (by rwa [abs_of_pos (Real.exp_pos _)] at hexpαγ_bd)), neg_sub]
    exact (by linarith [Real.add_one_le_exp (-α * γ ^ 2)] : 1 - Real.exp (-α * γ ^ 2) ≤
      α * γ ^ 2).trans ((mul_le_mul hα_hi hγ_sq_err (sq_nonneg _) (by positivity)).trans_eq
      (by dsimp [C_expαγ]; ring))
  let E := √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
    TauCeti.Real.erf (α * γ / √(α + β))
  have hE_pre : √Real.pi * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
      |TauCeti.Real.erf (α * γ / √(α + β))| ≤
      √Real.pi * √(5 / q₀) * Real.exp (5 / (2 * q₀) * M_γ ^ 2) * 1 := by
    have h1 : α ^ 2 * γ ^ 2 / (α + β) ≤ α * γ ^ 2 := (div_le_iff₀ (add_pos hα_lo' hβ_lo')).mpr
      (by nlinarith [mul_pos hα_lo' hβ_lo', sq_nonneg γ])
    have hγ_sq_bd : γ ^ 2 ≤ M_γ ^ 2 := by
      rw [← sq_abs γ]; exact pow_le_pow_left₀ (abs_nonneg _) hγ_bd 2
    have hexp_arg := h1.trans (mul_le_mul hα_hi hγ_sq_bd (sq_nonneg _) (by positivity))
    have herf : |TauCeti.Real.erf (α * γ / √(α + β))| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
    gcongr; linarith [show 5 / q₀ = 5 / (2 * q₀) + 5 / (2 * q₀) by ring]
  have hE_le (k : ℝ) (hk : |γ| ≤ k) :
      |E| ≤ √Real.pi * √(5 / q₀) * Real.exp (5 / (2 * q₀) * M_γ ^ 2) * k := by
    rw [show |E| = √Real.pi * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
        |TauCeti.Real.erf (α * γ / √(α + β))| * |γ| by dsimp [E]; simp only [abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]; ring]
    exact (mul_le_mul hE_pre hk (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hE_err : |E| ≤ C_E * ε := (hE_le _ hγ_err).trans_eq (by dsimp [C_E]; ring)
  have hE_bd : |E| ≤ C_E := hE_le _ hγ_bd
  have h1E : |1 + E| ≤ 1 + C_E := (abs_add_le 1 E).trans (by rw [abs_one]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [show (Real.exp (-α * γ ^ 2) / (2 * √(α * β))) * (1 + E) =
        (Real.exp (-α * γ ^ 2) * (2 * √(α * β))⁻¹) * (1 + E) by ring, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hexpαγ_bd h2s_bd (abs_nonneg _) zero_le_one) h1E
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp [M_B]; ring)
  · set X₁ := (2 * √(α * β))⁻¹ * Real.exp (-α * γ ^ 2)
    have hX₁_err : |X₁ - q₀| ≤ (q₀ * C_expαγ + C_inv) * ε := by
      have hm := (abs_mul_sub_mul_le (x₁ := (2 * √(α * β))⁻¹) (x₀ := q₀)
        (y₁ := Real.exp (-α * γ ^ 2)) (y₀ := 1) (Mx := q₀) (My := 1)
        (abs_of_pos hq₀).le hexpαγ_bd).trans (add_le_add (by simpa using h2s_err)
        (mul_le_mul_of_nonneg_left hexpαγ_err hq₀.le))
      rw [mul_one] at hm; exact hm.trans_eq (by ring)
    have hm2 := abs_mul_sub_mul_le (x₁ := X₁) (x₀ := q₀) (y₁ := 1 + E) (y₀ := 1)
      (Mx := q₀) (My := 1 + C_E) (abs_of_pos hq₀).le h1E
    rw [mul_one, add_sub_cancel_left] at hm2
    rw [show (Real.exp (-α * γ ^ 2) / (2 * √(α * β))) * (1 + E) = X₁ * (1 + E) by dsimp [X₁]; ring]
    exact (hm2.trans (add_le_add (mul_le_mul_of_nonneg_left hX₁_err (by positivity))
      (mul_le_mul_of_nonneg_left hE_err hq₀.le))).trans_eq (by dsimp [C_B]; ring)
  · have h1 : |α - β| ≤ 2 * C_α * ε := by
      rw [show α - β = (α - (2 * q₀)⁻¹) - (β - (2 * q₀)⁻¹) by ring]
      exact (abs_sub _ _).trans ((add_le_add hα_err hβ_err).trans_eq (by ring))
    have h2 : |2 * α * β * γ ^ 2| ≤ 2 * (5 / (2 * q₀)) ^ 2 * M_γ ^ 2 * ε := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hα_hi zero_le_two)
        hβ_hi hβ_lo'.le (by positivity)) hγ_sq_err (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum : |α - β - 2 * α * β * γ ^ 2| ≤ (2 * C_α + 2 * (5 / (2 * q₀)) ^ 2 * M_γ ^ 2) * ε :=
      (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    rw [abs_div, abs_of_pos (mul_pos hα_lo' hβ_lo')]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hαβ_lo).trans_eq
      (by dsimp [C_D]; field_simp [hq₀.ne'])

private lemma tail_bound_linear_comb
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (u c₁ c₂ c₃ M_T : ℝ) {f : ℝ → ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hMT : 0 ≤ M_T)
    (hf_eq : ∀ t, f t = c₁ * (tailA r u t * tailB r u t - tailL₀ r u) +
      c₂ * (tailA r u t * tailD r u t) * (tailT r u t - c₃))
    (hT_bd : ∀ t, |tailT r u t - c₃| ≤ M_T) :
    ∃ T₁ > 0, ∃ C > 0, ∀ t ≥ T₁, |f t| ≤ C * (|r t| + |deriv r t| + |deriv^[2] r t|) := by
  set r₀ := r 0; set q₀ := -deriv^[2] r 0
  have hq₀ : 0 < q₀ := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  set m := min 1 √(r₀ * q₀ / 8)
  obtain ⟨Tr, hTr⟩ := Metric.tendsto_atTop.mp hr_tendsto (r₀ / 4) (by positivity)
  obtain ⟨Tp, hTp⟩ := Metric.tendsto_atTop.mp hdr_tendsto m (by positivity)
  obtain ⟨Tq, hTq⟩ := Metric.tendsto_atTop.mp hd2r_tendsto (q₀ / 4) (by positivity)
  let T₁ := max 1 (max Tr (max Tp Tq))
  let C_α := (1 + 5 / 4 * r₀) / (1 / 2 * r₀ * q₀ ^ 2); let M_γ := 4 * √2 * |u| / (3 * r₀) + 1
  obtain ⟨M_A, hMA, C_A, hCA, hA_gen⟩ := tail_bound_A (u := u) hr_pos
  obtain ⟨M_B, hMB, C_B, hCB, C_D, hCD, hBD_gen⟩ :=
    tail_bound_B_and_D (C_α := C_α) (M_γ := M_γ) hq₀ (by positivity) (by positivity)
  let A₀ := (4 * Real.pi ^ 2)⁻¹ * r₀⁻¹ * Real.exp (-u ^ 2 / r₀)
  let C₁ := M_B * C_A + |A₀| * C_B; let C₂ := M_A * C_D
  refine ⟨T₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), c₁ * C₁ + c₂ * M_T * C₂,
    by positivity, fun t ht ↦ ?_⟩
  have hrt : |r t| ≤ r₀ / 4 := by
    simpa [Real.dist_eq] using (hTr t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))).le
  have hp_bd : |deriv r t| ≤ m := by simpa [Real.dist_eq] using
    (hTp t ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).le
  have hqt : |(-deriv^[2] r t)| ≤ q₀ / 4 := by rw [abs_neg]; simpa [Real.dist_eq] using
    (hTq t ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).le
  have hp2 : (deriv r t) ^ 2 ≤ r₀ * q₀ / 8 := by
    rw [← sq_abs (deriv r t)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hp_bd.trans (min_le_right _ _)) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  set ε := |r t| + |deriv r t| + |deriv^[2] r t|
  have hε_pq : |deriv r t| + |(-deriv^[2] r t)| ≤ ε := by rw [abs_neg]; linarith [abs_nonneg (r t)]
  obtain ⟨hA_bd, hA_err⟩ := hA_gen (r t) hrt
  have hA_err' : |tailA r u t - A₀| ≤ C_A * ε := by
    rw [tailA, corrDelta_def]; exact hA_err.trans (mul_le_mul_of_nonneg_left
      (by linarith [abs_nonneg (deriv r t), abs_nonneg (deriv^[2] r t)]) hCA.le)
  obtain ⟨hα_lo, hα_hi, hα_err⟩ :=
    tail_bound_corr_branch hr_pos hq₀ hrt (hp_bd.trans (min_le_left _ _)) hp2 hqt
  rw [← corrAlpha_def r t] at hα_lo hα_hi hα_err
  obtain ⟨hβ_lo, hβ_hi, hβ_err⟩ := tail_bound_corr_branch hr_pos hq₀
    (by rw [abs_neg]; exact hrt) (hp_bd.trans (min_le_left _ _)) hp2 (by rw [abs_neg]; exact hqt)
  rw [← show corrBeta r t = -(-r t + r 0) /
    (2 * ((deriv r t) ^ 2 + (-(-deriv^[2] r t) - (-deriv^[2] r 0)) * (-r t + r 0))) from by
    rw [corrBeta_def]; ring] at hβ_lo hβ_hi hβ_err; rw [abs_neg] at hβ_err
  have hγ_le : |corrGamma r u t| ≤ (4 * √2 * |u| / (3 * r₀)) * |deriv r t| := by
    rw [corrGamma_def, abs_mul, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos),
      abs_of_pos (by linarith [(abs_le.mp hrt).1] : 0 < r t + r₀)]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [(abs_le.mp hrt).1] : 3 / 4 * r₀ ≤ r t + r₀)) (abs_nonneg u)).trans_eq (by ring)
  have hγ_bd : |corrGamma r u t| ≤ M_γ := hγ_le.trans <| by
    dsimp [M_γ]
    nlinarith [hp_bd.trans (min_le_left _ _), show 0 ≤ 4 * √2 * |u| / (3 * r₀) by positivity]
  have hγ_err : |corrGamma r u t| ≤ M_γ * ε := hγ_le.trans <| mul_le_mul (by dsimp [M_γ]; linarith)
    (by linarith [abs_nonneg (r t), abs_nonneg (deriv^[2] r t)]) (abs_nonneg _) (by positivity)
  have hγ_sq_err : corrGamma r u t ^ 2 ≤ M_γ ^ 2 * ε := by
    rw [← sq_abs (corrGamma r u t), sq M_γ, mul_assoc, sq (|corrGamma r u t|)]
    exact mul_le_mul hγ_bd hγ_err (abs_nonneg _) (by positivity)
  obtain ⟨hB_bd, hB_err, hD_err⟩ := hBD_gen (by positivity) hα_lo hα_hi hβ_lo hβ_hi
    (hα_err.trans (mul_le_mul_of_nonneg_left hε_pq (by positivity)))
    (hβ_err.trans (mul_le_mul_of_nonneg_left hε_pq (by positivity))) hγ_bd hγ_err hγ_sq_err
  have h1 : |tailA r u t * tailB r u t - tailL₀ r u| ≤ C₁ * ε := by
    rw [show tailL₀ r u = A₀ * q₀ by rw [tailL₀]; dsimp [A₀, r₀, q₀]; ring]
    exact ((abs_mul_sub_mul_le (x₁ := tailA r u t) (x₀ := A₀) (y₁ := tailB r u t) (y₀ := q₀)
      (Mx := |A₀|) (My := M_B) le_rfl hB_bd).trans (add_le_add
      (mul_le_mul_of_nonneg_left hA_err' hMB.le)
      (mul_le_mul_of_nonneg_left hB_err (abs_nonneg _)))).trans_eq (by ring)
  have h2 : |tailA r u t * tailD r u t| ≤ C₂ * ε :=
    abs_mul (tailA r u t) (tailD r u t) ▸ (mul_le_mul (by rw [tailA, corrDelta_def]; exact hA_bd)
      hD_err (abs_nonneg _) hMA.le).trans_eq (by ring)
  have h3 := hT_bd t; rw [hf_eq t]
  calc |c₁ * (tailA r u t * tailB r u t - tailL₀ r u) +
          c₂ * (tailA r u t * tailD r u t) * (tailT r u t - c₃)|
      ≤ c₁ * |tailA r u t * tailB r u t - tailL₀ r u| +
          c₂ * |tailA r u t * tailD r u t| * |tailT r u t - c₃| := by
        simpa only [abs_mul, abs_of_pos hc₁, abs_of_nonneg hc₂] using abs_add_le
          (c₁ * (tailA r u t * tailB r u t - tailL₀ r u))
          (c₂ * (tailA r u t * tailD r u t) * (tailT r u t - c₃))
    _ ≤ c₁ * (C₁ * ε) + c₂ * (C₂ * ε) * M_T := by gcongr
    _ = (c₁ * C₁ + c₂ * M_T * C₂) * ε := by ring

/-- Uniform tail decay bound on `integrandUpcrossing r u t` in terms of
`|r t| + |deriv r t| + |deriv^[2] r t|` assuming only `r, r', r'' → 0` as `t → +∞`. -/
theorem exists_tail_bound_integrandUpcrossing {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0)) (u : ℝ) :
    ∃ T₁ > 0, ∃ C > 0, ∀ t ≥ T₁,
      |integrandUpcrossing r u t| ≤ C * (|r t| + |deriv r t| + |deriv^[2] r t|) :=
  tail_bound_linear_comb hX hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto hd2r_tendsto u 1
    Real.pi 0 (1 / 4) zero_lt_one Real.pi_pos.le (by norm_num)
    (fun t ↦ by rw [integrandUpcrossing_def, tailA, tailB, tailD, tailT, tailL₀]; ring)
    (fun t ↦ by rw [sub_zero]; exact abs_owensT_le_quarter _ _)

/-- Uniform tail decay bound on `integrandCrossing r u t` in terms of
`|r t| + |deriv r t| + |deriv^[2] r t|` assuming only `r, r', r'' → 0` as `t → +∞`. -/
theorem exists_tail_bound_integrandCrossing {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0)) (u : ℝ) :
    ∃ T₁ > 0, ∃ C > 0, ∀ t ≥ T₁,
      |integrandCrossing r u t| ≤ C * (|r t| + |deriv r t| + |deriv^[2] r t|) :=
  tail_bound_linear_comb hX hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto hd2r_tendsto u 4
    (4 * Real.pi) (1 / 8) (3 / 8) (by norm_num) (by positivity) (by norm_num)
    (fun t ↦ by rw [integrandCrossing_def, tailA, tailB, tailD, tailT, tailL₀]; ring)
    (fun t ↦ (abs_sub _ _).trans (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith [show |tailT r u t| ≤ 1 / 4 from abs_owensT_le_quarter _ _]))

end TailBounds

/-! ### 3. Global `L¹(0, ∞)` and First-Moment Integrability -/

section GlobalIntegrability

private lemma Ioi_zero_eq_union {T₁ : ℝ} (hT₁ : 0 < T₁) :
    Set.Ioi (0 : ℝ) = Set.Ioc 0 T₁ ∪ Set.Ioi T₁ :=
  Set.ext fun _ ↦ by simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; exact
    ⟨fun ht ↦ (le_or_gt _ T₁).imp (⟨ht, ·⟩) id, fun h ↦ h.elim And.left hT₁.trans⟩

private lemma aestronglyMeasurable_Ioi_of_Ioc {f : ℝ → ℝ}
    (hf_ioc : ∀ {L : ℝ}, 0 < L → IntegrableOn f (Set.Ioc 0 L) volume) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [show Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n : ℝ) + 1) from Set.ext fun t ↦ by
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, by linarith⟩, fun ⟨_, ht, _⟩ ↦ ht⟩]
  exact AEStronglyMeasurable.iUnion fun n ↦ (hf_ioc (by positivity)).aestronglyMeasurable

private lemma integrableOn_of_geman_tail_L1 {r f : ℝ → ℝ}
    (hf_ioc : ∀ {L : ℝ}, 0 < L → IntegrableOn f (Set.Ioc 0 L) volume)
    (hf_tail : ∃ T₁ > 0, ∃ C > 0, ∀ t ≥ T₁, |f t| ≤ C * (|r t| + |deriv r t| + |deriv^[2] r t|))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) :
    IntegrableOn f (Set.Ioi 0) volume := by
  obtain ⟨T₁, hT₁, C, _, hbd⟩ := hf_tail
  have hC : IntegrableOn (fun t : ℝ ↦ C * (‖r t‖ + ‖deriv r t‖ + ‖deriv^[2] r t‖))
      (Set.Ioi 0) volume := ((hr_L1.norm.add hdr_L1.norm).add hd2r_L1.norm).const_mul C
  have hsum : IntegrableOn (fun t : ℝ ↦ C * (|r t| + |deriv r t| + |deriv^[2] r t|))
      (Set.Ioi 0) volume := hC.congr_fun (fun _ _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Ioi
  rw [Ioi_zero_eq_union hT₁]
  exact (hf_ioc hT₁).union ((hsum.mono_set (Set.Ioi_subset_Ioi hT₁.le)).mono'
    ((aestronglyMeasurable_Ioi_of_Ioc hf_ioc).mono_set (Set.Ioi_subset_Ioi hT₁.le))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ Real.norm_eq_abs _ ▸ hbd t ht.le))

private lemma integrableOn_mul_of_geman_tail_piterbarg {r f : ℝ → ℝ}
    (hf_ioc : ∀ {L : ℝ}, 0 < L → IntegrableOn f (Set.Ioc 0 L) volume)
    (hf_tail : ∃ T₁ > 0, ∃ C > 0, ∀ t ≥ T₁, |f t| ≤ C * (|r t| + |deriv r t| + |deriv^[2] r t|))
    (hpit : IsPiterbargIntegrable r) :
    IntegrableOn (fun t : ℝ ↦ t * f t) (Set.Ioi 0) volume := by
  obtain ⟨T₁, hT₁, C, _, hbd⟩ := hf_tail
  have h_ae : AEStronglyMeasurable (fun t : ℝ ↦ t * f t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    continuous_id.aestronglyMeasurable.mul (aestronglyMeasurable_Ioi_of_Ioc hf_ioc)
  rw [Ioi_zero_eq_union hT₁]; rw [isPiterbargIntegrable_iff] at hpit
  exact IntegrableOn.union
    (((hf_ioc hT₁).norm.const_mul T₁).mono' (h_ae.mono_set Set.Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)))
    (((hpit.mono_set (Set.Ioi_subset_Ioi hT₁.le)).const_mul C).mono'
      (h_ae.mono_set (Set.Ioi_subset_Ioi hT₁.le))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hT₁.trans ht)]
        exact (mul_le_mul_of_nonneg_left (hbd t ht.le) (hT₁.trans ht).le).trans_eq (by ring)))

private lemma integrableOn_Ioi_components_of_piterbarg {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r)
    (hpit : IsPiterbargIntegrable r) :
    IntegrableOn r (Set.Ioi 0) volume ∧ IntegrableOn (deriv r) (Set.Ioi 0) volume ∧
      IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume := by
  have hdr_cont : Continuous (deriv r) := ((contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) r from hr_smooth)).2.2.differentiable one_ne_zero).continuous
  have hd2r_cont : Continuous (deriv^[2] r) := by
    simpa [iteratedDeriv_eq_iterate] using hr_smooth.continuous_iteratedDeriv' 2
  obtain ⟨hr_t, hdr_t, hd2r_t⟩ := integrableOn_components_of_piterbarg hr_smooth hpit one_pos
  rw [Ioi_zero_eq_union one_pos]
  exact ⟨(hr_smooth.continuous.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).union hr_t, (hdr_cont.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).union hdr_t, (hd2r_cont.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).union hd2r_t⟩

/-- Global `L¹(0, ∞)` integrability of `integrandCrossing r u` from local Geman integrability,
vanishing of `r, r', r''` at `+∞`, and `L¹(0, ∞)` integrability of `r, r', r''`. -/
theorem integrableOn_integrandCrossing_of_L1 {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    IntegrableOn (integrandCrossing r u) (Set.Ioi 0) volume :=
  integrableOn_of_geman_tail_L1 (fun hL ↦ integrableOn_Ioc_integrandCrossing_of_geman
      hX hr_smooth hr_pos hr_lt hr_tendsto hT₀ hgeman u hL) (exists_tail_bound_integrandCrossing
      hX hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto hd2r_tendsto u) hr_L1 hdr_L1 hd2r_L1

/-- Global `L¹(0, ∞)` integrability of `integrandUpcrossing r u` from local Geman integrability,
vanishing of `r, r', r''` at `+∞`, and `L¹(0, ∞)` integrability of `r, r', r''`. -/
theorem integrableOn_integrandUpcrossing_of_L1 {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    IntegrableOn (integrandUpcrossing r u) (Set.Ioi 0) volume :=
  integrableOn_of_geman_tail_L1
    (fun hL ↦ integrableOn_Ioc_integrandUpcrossing_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
      hT₀ hgeman u hL) (exists_tail_bound_integrandUpcrossing hX hr_smooth hr_pos hr_lt hr_tendsto
      hdr_tendsto hd2r_tendsto u) hr_L1 hdr_L1 hd2r_L1

/-- Global `L¹(0, ∞)` integrability of `integrandCrossing r u` under Geman + Piterbarg. -/
theorem integrableOn_integrandCrossing_of_piterbarg {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀)
    (hpit : IsPiterbargIntegrable r) (u : ℝ) :
    IntegrableOn (integrandCrossing r u) (Set.Ioi 0) volume := by
  obtain ⟨hr_lim, hdr_lim, hd2r_lim⟩ := tendsto_zero_of_piterbarg hX hr_smooth hpit
  obtain ⟨hr_L1, hdr_L1, hd2r_L1⟩ := integrableOn_Ioi_components_of_piterbarg hr_smooth hpit
  exact integrableOn_integrandCrossing_of_L1 hX hr_smooth hr_pos hr_lt hr_lim hdr_lim hd2r_lim
    hr_L1 hdr_L1 hd2r_L1 hT₀ hgeman u

/-- Global `L¹(0, ∞)` integrability of `integrandUpcrossing r u` under Geman + Piterbarg. -/
theorem integrableOn_integrandUpcrossing_of_piterbarg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀)
    (hpit : IsPiterbargIntegrable r) (u : ℝ) :
    IntegrableOn (integrandUpcrossing r u) (Set.Ioi 0) volume := by
  obtain ⟨hr_lim, hdr_lim, hd2r_lim⟩ := tendsto_zero_of_piterbarg hX hr_smooth hpit
  obtain ⟨hr_L1, hdr_L1, hd2r_L1⟩ := integrableOn_Ioi_components_of_piterbarg hr_smooth hpit
  exact integrableOn_integrandUpcrossing_of_L1 hX hr_smooth hr_pos hr_lt hr_lim hdr_lim hd2r_lim
    hr_L1 hdr_L1 hd2r_L1 hT₀ hgeman u

/-- First-moment tail integrability `IntegrableOn (fun t ↦ t * integrandCrossing r u t) (Ioi 0)`
under Geman + Piterbarg integrability. -/
theorem integrableOn_mul_integrandCrossing_of_piterbarg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀)
    (hpit : IsPiterbargIntegrable r) (u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t * integrandCrossing r u t) (Set.Ioi 0) volume := by
  obtain ⟨hr_lim, hdr_lim, hd2r_lim⟩ := tendsto_zero_of_piterbarg hX hr_smooth hpit
  exact integrableOn_mul_of_geman_tail_piterbarg (fun hL ↦
    integrableOn_Ioc_integrandCrossing_of_geman hX hr_smooth hr_pos hr_lt hr_lim hT₀ hgeman u hL)
    (exists_tail_bound_integrandCrossing hX hr_smooth hr_pos hr_lt hr_lim hdr_lim hd2r_lim u) hpit

/-- First-moment tail integrability `IntegrableOn (fun t ↦ t * integrandUpcrossing r u t) (Ioi 0)`
under Geman + Piterbarg integrability. -/
theorem integrableOn_mul_integrandUpcrossing_of_piterbarg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀)
    (hpit : IsPiterbargIntegrable r) (u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t * integrandUpcrossing r u t) (Set.Ioi 0) volume := by
  obtain ⟨hr_lim, hdr_lim, hd2r_lim⟩ := tendsto_zero_of_piterbarg hX hr_smooth hpit
  exact integrableOn_mul_of_geman_tail_piterbarg
    (fun hL ↦ integrableOn_Ioc_integrandUpcrossing_of_geman hX hr_smooth hr_pos hr_lt hr_lim
      hT₀ hgeman u hL)
    (exists_tail_bound_integrandUpcrossing hX hr_smooth hr_pos hr_lt hr_lim hdr_lim hd2r_lim u) hpit

end GlobalIntegrability

/-! ### 4. Pure-DCT Cesàro Convergence -/

section CesaroDCT

private lemma setIntegral_Iic_restrict_Ioi (g : ℝ → ℝ) (T : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (Set.Iic T).indicator g t = ∫ t in Set.Ioc 0 T, g t := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic T ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 T from by ext _; simp [and_comm]]

/-- **Pure-DCT Cesàro convergence**: if `f` is integrable on `(0, ∞)`, then
`∫ t in Set.Ioc 0 T, (1 - t / T) * f t → ∫ t in Set.Ioi 0, f t` as `T → +∞`. -/
theorem tendsto_cesaro_integral_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0) volume) :
    Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioc 0 T, (1 - t / T) * f t) atTop
      (𝓝 (∫ t in Set.Ioi 0, f t)) := by
  let F : ℝ → ℝ → ℝ := fun T t ↦ (Set.Iic T).indicator (fun s ↦ (1 - s / T) * f s) t
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F) (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun T ↦ ((continuous_const.sub (continuous_id.div_const T)
      ).aestronglyMeasurable.mul hf.aestronglyMeasurable).indicator measurableSet_Iic) ?_
    hf.norm ?_).congr' (Eventually.of_forall fun T ↦ setIntegral_Iic_restrict_Ioi _ T)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [F]; by_cases htT : t ≤ T
    · rw [Set.indicator_of_mem htT, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr htT))]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 (div_nonneg ht.le hT.le))
    · rw [Set.indicator_of_notMem htT, norm_zero]; exact norm_nonneg _
  · exact Eventually.of_forall fun t ↦ (by simpa using ((tendsto_const_nhds
      (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)).mul_const (f t) :
      Tendsto (fun T : ℝ ↦ (1 - t / T) * f t) atTop (𝓝 (f t))).congr'
      (by filter_upwards [eventually_ge_atTop t] with T htT; simp [F, htT])

/-- Tail truncation convergence: if `f` is integrable on `(0, ∞)`, then
`∫ t in Set.Ioc 0 T, f t → ∫ t in Set.Ioi 0, f t` as `T → +∞`. -/
theorem tendsto_integral_Ioc_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0) volume) :
    Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioc 0 T, f t) atTop (𝓝 (∫ t in Set.Ioi 0, f t)) := by
  let F : ℝ → ℝ → ℝ := fun T t ↦ (Set.Iic T).indicator f t
  exact (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F) (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun T ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun t ↦ by
      dsimp only [F]; by_cases htT : t ≤ T <;> simp [htT]) hf.norm (Eventually.of_forall fun t ↦
      (tendsto_const_nhds (x := f t)).congr' (by
        filter_upwards [eventually_ge_atTop t] with T htT; simp [F, htT]))).congr'
    (Eventually.of_forall fun T ↦ setIntegral_Iic_restrict_Ioi f T)

/-- **Explicit Cesàro split and vanishing remainder** when both `f` and `t ↦ t * f t` are
integrable on `(0, ∞)`. -/
theorem cesaro_integral_split_of_mul_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0) volume)
    (htf : IntegrableOn (fun t ↦ t * f t) (Set.Ioi 0) volume) :
    (∀ T : ℝ, ∫ t in Set.Ioc 0 T, (1 - t / T) * f t =
      (∫ t in Set.Ioc 0 T, f t) - T⁻¹ * ∫ t in Set.Ioc 0 T, t * f t) ∧
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in Set.Ioc 0 T, t * f t) atTop (𝓝 0) := by
  refine ⟨fun T ↦ ?_, squeeze_zero_norm' (a := fun T : ℝ ↦ T⁻¹ * ∫ t in Set.Ioi (0 : ℝ), |t * f t|)
    ?_ (by simpa using tendsto_inv_atTop_zero.mul_const (∫ t in Set.Ioi (0 : ℝ), |t * f t|))⟩
  · rcases le_or_gt T 0 with hT | hT
    · simp [Set.Ioc_eq_empty_of_le hT]
    · rw [show (fun t : ℝ ↦ (1 - t / T) * f t) = fun t ↦ f t - T⁻¹ * (t * f t) by ext t; ring,
        integral_sub (hf.mono_set Set.Ioc_subset_Ioi_self)
          ((htf.mono_set Set.Ioc_subset_Ioi_self).const_mul T⁻¹), integral_const_mul]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hT).le
    have hnorm : |∫ t in Set.Ioc 0 T, t * f t| ≤ ∫ t in Set.Ioc 0 T, |t * f t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioc 0 T)) (fun t ↦ t * f t)
    exact hnorm.trans (setIntegral_mono_set htf.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ ht ↦ Set.Ioc_subset_Ioi_self ht))

end CesaroDCT

end Papers.arxiv_2605_25278

end
