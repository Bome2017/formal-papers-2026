module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.FluctuationFormulas.EinsteinAndCLR

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Double-Simplex Wick Asymptotics Helpers for Generalized Einstein Formulas (§5.4)

This module proves the deterministic double-simplex Wick asymptotic main-term limit
`einstein_wick_main_term_limit` and exponential majorant/integrability bounds used by
`FluctuationFormulas.EinsteinVariance` to establish `einstein_double_simplex_wick_limit` and the
finite-$T \to +\infty$ asymptotic variance limit (L1528–1533) of `einsteinEstimator` from Section
5.4 (`\label{sec:alternative_fluctuation}`, `noneq_review.tex`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2605.10507».einstein_wick_main_term_limit`:
  For any bounded measurable weight $w : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$ and
  integrable correlation kernels $c_R, c_S$ on $(0, +\infty)$,
  $$\lim_{T \to +\infty} \frac{1}{T^2}
    \int_0^T \int_0^t \int_0^T \int_0^{t'}
      w\!\left(\frac{t - s}{T}\right) w\!\left(\frac{t' - s'}{T}\right)
      c_R(|t - t'|) c_S(|s - s'|)\,\mathrm{d}s'\,\mathrm{d}t'\,\mathrm{d}s\,\mathrm{d}t$$
  equals $4\bigl(\int_0^1 (1 - u) w(u)^2\,\mathrm{d}u\bigr)
  \bigl(\int_0^{+\infty} c_R(u)\,\mathrm{d}u\bigr)
  \bigl(\int_0^{+\infty} c_S(u)\,\mathrm{d}u\bigr)$.
* `Papers.«arxiv-2605.10507».exp_crossed_pairing_bound`
* `Papers.«arxiv-2605.10507».double_simplex_exp_bound_tendsto_zero`
* `Papers.«arxiv-2605.10507».clipped_pairing_intervalIntegrable`

## Source correspondence

* `noneq_review.tex` §5.4 (`\label{sec:alternative_fluctuation}`, L1528–1533):
  analytic core for the asymptotic variance of `einsteinEstimator`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2605_10507

/-! ### 1. Double-Simplex Wick Asymptotics -/

section WickAsymptotics

private lemma integral_symm_abs_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Integrable (fun x : ℝ ↦ f |x|) ∧
      ∫ x : ℝ, f |x| = 2 * ∫ u in Set.Ioi (0 : ℝ), f u := by
  have hneg_emb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpos : IntegrableOn (fun x : ℝ ↦ f |x|) (Set.Ioi 0) :=
    hf.congr_fun (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ f |x|) (Set.Iio 0) := by
    have hpre : IntegrableOn (fun x : ℝ ↦ f (-x)) (Set.Iio 0) := by
      have hp : IntegrableOn (fun x : ℝ ↦ f (-x)) (Neg.neg ⁻¹' Set.Ioi 0) :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          hneg_emb |>.mpr hf
      have hset : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext x; simp
      rwa [hset] at hp
    exact hpre.congr_fun (fun x (hx : x < 0) ↦ by rw [abs_of_neg hx]) measurableSet_Iio
  have hint_pos : (∫ x in Set.Ioi (0 : ℝ), f |x|) = ∫ u in Set.Ioi (0 : ℝ), f u :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]
  have hint_neg : (∫ x in Set.Iio (0 : ℝ), f |x|) = ∫ u in Set.Ioi (0 : ℝ), f u := by
    rw [setIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) ↦ by rw [abs_of_neg hx]]
    have hpres := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      hneg_emb f (Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpre] at hpres
    exact hpres
  have hic : IntegrableOn (fun x : ℝ ↦ f |x|) (Set.Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg
  have huniv : IntegrableOn (fun x : ℝ ↦ f |x|) Set.univ := by
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hic.union hpos
  refine ⟨integrableOn_univ.mp huniv, ?_⟩
  have h0_eq : ∫ x in Set.Iic (0 : ℝ), f |x| = ∫ x in Set.Iio (0 : ℝ), f |x| := by
    rw [← Set.Iio_union_right, setIntegral_union (by simp) (measurableSet_singleton (0 : ℝ)) hneg
      (integrableOn_singleton (by simp) (by simp)),
      setIntegral_measure_zero _ Real.volume_singleton, add_zero]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hic hpos,
    h0_eq, hint_neg, hint_pos, two_mul]

/-- Rescaled triangular weight identity:
$\int_0^1 \int_0^y w(y - x)^2\,\mathrm{d}x\,\mathrm{d}y =
\int_0^1 (1 - u) w(u)^2\,\mathrm{d}u$. -/
private lemma integral_tri_weight_sq_eq {w : ℝ → ℝ} (hw_meas : Measurable w)
    {M_w : ℝ} (_hMw : 0 ≤ M_w) (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, w (y - x) ^ 2) =
      ∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2 := by
  let μ1 := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let Tri : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hTri_meas : MeasurableSet Tri := measurableSet_le measurable_fst measurable_snd
  have hg_int : Integrable (fun u : ℝ ↦ w u ^ 2) μ1 := by
    refine Integrable.mono' ((integrable_const (M_w ^ 2) : Integrable _ μ1))
      (hw_meas.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs (w u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw_bdd u ⟨hu.1.le, hu.2⟩) 2
  have hTri_int : Integrable (Tri.indicator (fun p : ℝ × ℝ ↦ w p.1 ^ 2)) (μ1.prod μ1) := by
    have : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
    exact (hg_int.comp_fst μ1).indicator hTri_meas
  have h1 : ∫ q, Tri.indicator (fun p : ℝ × ℝ ↦ w p.1 ^ 2) q ∂(μ1.prod μ1) =
      ∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2 := by
    rw [integral_prod _ hTri_int, intervalIntegral.integral_of_le zero_le_one]
    dsimp only [μ1]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hpt : (fun t : ℝ ↦ Tri.indicator (fun p : ℝ × ℝ ↦ w p.1 ^ 2) (u, t)) =
        (Set.Ici u).indicator (fun _ ↦ w u ^ 2) := by
      ext t; by_cases h : u ≤ t <;> simp [Tri, h]
    have hinter : Set.Ioc 0 1 ∩ Set.Ici u = Set.Icc u 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [hpt, setIntegral_indicator measurableSet_Ici, hinter, setIntegral_const,
      Real.volume_real_Icc_of_le hu.2, smul_eq_mul]
  have h2 : ∫ q, Tri.indicator (fun p : ℝ × ℝ ↦ w p.1 ^ 2) q ∂(μ1.prod μ1) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, w (y - x) ^ 2 := by
    rw [integral_prod_symm _ hTri_int, intervalIntegral.integral_of_le zero_le_one]
    dsimp only [μ1]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hpt : (fun u : ℝ ↦ Tri.indicator (fun p : ℝ × ℝ ↦ w p.1 ^ 2) (u, y)) =
        (Set.Iic y).indicator (fun u ↦ w u ^ 2) := by
      ext u; by_cases h : u ≤ y <;> simp [Tri, h]
    have hinter : Set.Ioc 0 1 ∩ Set.Iic y = Set.Ioc 0 y := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hy.2⟩, h.2⟩⟩
    rw [hpt, setIntegral_indicator measurableSet_Iic, hinter,
      ← intervalIntegral.integral_of_le hy.1.le]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ w u ^ 2) y (a := 0) (b := y)
    simp only [sub_self, sub_zero] at hsub
    exact hsub.symm
  exact h2.symm.trans h1

/-- Integrability and domination of the inner two-simplex integral
`F_inner T x y = ∫ t' in 0..T, ∫ s' in 0..t', w (y - x) * w ((t'-s')/T) * cR |T*y-t'| * cS |T*x-s'|`
for fixed `T > 0` and `(x, y)` with `0 < x ≤ y ≤ 1`. -/
private lemma inner_simplex_eq_and_bound {w cR cS : ℝ → ℝ}
    (hcR : IntegrableOn cR (Set.Ioi 0)) (hcS : IntegrableOn cS (Set.Ioi 0))
    {M_w : ℝ} (hMw : 0 ≤ M_w) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    {T : ℝ} (hT : 0 < T) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    let IR_abs : ℝ := ∫ τ : ℝ, abs (cR |τ|)
    let IS_abs : ℝ := ∫ τ : ℝ, abs (cS |τ|)
    (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w (y - x) * w ((t' - s') / T) * cR |T * y - t'| * cS |T * x - s'|) =
      (∫ τ : ℝ × ℝ,
        (if 0 < T * x + τ.1 ∧ T * x + τ.1 ≤ T * y + τ.2 ∧ T * y + τ.2 ≤ T then
          w (y - x) * w ((T * (y - x) + (τ.2 - τ.1)) / T) * cR |τ.2| * cS |τ.1|
        else 0)) ∧
      abs (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w (y - x) * w ((t' - s') / T) * cR |T * y - t'| * cS |T * x - s'|) ≤
        M_w ^ 2 * IR_abs * IS_abs := by
  intro IR_abs IS_abs
  obtain ⟨hcR_abs, _⟩ := integral_symm_abs_eq_two_mul_Ioi hcR
  obtain ⟨hcS_abs, _⟩ := integral_symm_abs_eq_two_mul_Ioi hcS
  let fR : ℝ → ℝ := fun τ ↦ cR |τ|
  let fS : ℝ → ℝ := fun τ ↦ cS |τ|
  let g (q : ℝ × ℝ) : ℝ :=
    if 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T then
      w (y - x) * w ((q.2 - q.1) / T) * fR (q.2 - T * y) * fS (q.1 - T * x)
    else 0
  let Φ (τ : ℝ × ℝ) : ℝ := g (τ.1 + T * x, τ.2 + T * y)
  have hS_meas : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hfR_shift : Integrable (fun q2 : ℝ ↦ fR (q2 - T * y)) volume := by
    have hadd := ((measurePreserving_add_right (volume : Measure ℝ) (-(T * y))).integrable_comp_emb
      (MeasurableEquiv.addRight (-(T * y))).measurableEmbedding (g := fR)).mpr hcR_abs
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hadd
  have hfS_shift : Integrable (fun q1 : ℝ ↦ fS (q1 - T * x)) volume := by
    have hadd := ((measurePreserving_add_right (volume : Measure ℝ) (-(T * x))).integrable_comp_emb
      (MeasurableEquiv.addRight (-(T * x))).measurableEmbedding (g := fS)).mpr hcS_abs
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hadd
  have hprod_f : Integrable (fun q : ℝ × ℝ ↦ fS (q.1 - T * x) * fR (q.2 - T * y))
      (volume.prod volume) :=
    hfS_shift.mul_prod hfR_shift
  have hg_meas : AEStronglyMeasurable g (volume.prod volume) := by
    have hm_w : Measurable (fun q : ℝ × ℝ ↦ w (y - x) * w ((q.2 - q.1) / T)) :=
      measurable_const.mul (hw_meas.comp ((measurable_snd.sub measurable_fst).div_const T))
    have hm_f : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ fR (q.2 - T * y) * fS (q.1 - T * x))
        (volume.prod volume) :=
      hprod_f.aestronglyMeasurable.congr (.of_forall fun q ↦ mul_comm _ _)
    refine (hm_w.aestronglyMeasurable.mul hm_f).indicator hS_meas |>.congr (.of_forall fun q ↦ ?_)
    dsimp only [g, Set.indicator]
    by_cases hq : 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T
    · have hqS : q ∈ ({q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T} : Set (ℝ × ℝ)) := hq
      simp [hq, hqS, mul_assoc]
    · have hqS : q ∉ ({q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T} : Set (ℝ × ℝ)) := hq
      simp [hq, hqS]
  have hg_bd : ∀ q : ℝ × ℝ, ‖g q‖ ≤ M_w ^ 2 * ‖fR (q.2 - T * y)‖ * ‖fS (q.1 - T * x)‖ := by
    intro q
    dsimp only [g]
    by_cases hq : 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have harg : (q.2 - q.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hq.2.1) hT.le, (div_le_one hT).mpr (by linarith [hq.1, hq.2.2])⟩
      have hyx : y - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hxy, by linarith⟩
      rw [sq, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (hw_bdd _ hyx) (hw_bdd _ harg) (abs_nonneg _) hMw) (abs_nonneg _))
        (abs_nonneg _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg M_w) (norm_nonneg _)) (norm_nonneg _)
  have hg_int : Integrable g (volume.prod volume) := by
    refine ((hprod_f.norm.const_mul (M_w ^ 2)).congr (.of_forall fun q ↦ by
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |fS _|]
      ring)).mono' hg_meas (.of_forall hg_bd)
  have hshift_eq : (∫ τ : ℝ × ℝ, Φ τ) = ∫ q : ℝ × ℝ, g q := by
    have hΦ_eq : (∫ τ : ℝ × ℝ, Φ τ) = ∫ τ₂ : ℝ, ∫ τ₁ : ℝ, g (τ₁ + T * x, τ₂ + T * y) := by
      refine integral_prod_symm Φ ?_
      have hmap : MeasurePreserving (fun τ : ℝ × ℝ ↦ (τ.1 + T * x, τ.2 + T * y))
          (volume.prod volume) (volume.prod volume) :=
        ((measurePreserving_add_right volume (T * x)).prod
          (measurePreserving_add_right volume (T * y)))
      exact hmap.integrable_comp_emb
        ((MeasurableEquiv.addRight (T * x)).prodCongr
          (MeasurableEquiv.addRight (T * y))).measurableEmbedding |>.mpr hg_int
    rw [hΦ_eq]
    simp_rw [fun τ₂ : ℝ ↦
        integral_add_right_eq_self (μ := volume) (fun a ↦ g (a, τ₂ + T * y)) (T * x),
      integral_add_right_eq_self (μ := volume) (fun τ₂ ↦ ∫ τ₁ : ℝ, g (τ₁, τ₂)) (T * y)]
    exact (integral_prod_symm g hg_int).symm
  have hΦ_rew : (fun τ : ℝ × ℝ ↦ Φ τ) = fun τ : ℝ × ℝ ↦
      if 0 < T * x + τ.1 ∧ T * x + τ.1 ≤ T * y + τ.2 ∧ T * y + τ.2 ≤ T then
        w (y - x) * w ((T * (y - x) + (τ.2 - τ.1)) / T) * cR |τ.2| * cS |τ.1|
      else 0 := by
    ext τ
    dsimp only [Φ, g, fR, fS]
    have h1 : (τ.1 + T * x) = T * x + τ.1 := add_comm _ _
    have h2 : (τ.2 + T * y) = T * y + τ.2 := add_comm _ _
    simp only [h1, h2]
    split_ifs with hmem
    · congr 2
      · congr 1; congr 1; congr 1; ring
      · congr 1; simp [add_sub_cancel_left]
      · simp [add_sub_cancel_left]
    · rfl
  have hg_iter : (∫ q : ℝ × ℝ, g q) =
      ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        w (y - x) * w ((t' - s') / T) * cR |T * y - t'| * cS |T * x - s'| := by
    change (∫ q : ℝ × ℝ, g q ∂(volume.prod volume)) = _
    rw [integral_prod_symm g hg_int]
    have hzero_out : ∀ q2 ∉ Set.Ioc (0 : ℝ) T, (∫ q1 : ℝ, g (q1, q2)) = 0 := by
      intro q2 hq2
      have h0 : (fun q1 : ℝ ↦ g (q1, q2)) = fun _ ↦ 0 := by
        ext q1
        dsimp only [g]
        rw [ite_eq_right_iff]
        intro hmem
        exfalso
        exact hq2 ⟨lt_of_lt_of_le hmem.1 hmem.2.1, hmem.2.2⟩
      rw [h0, integral_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ ?_
    rw [intervalIntegral.integral_of_le ht'.1.le]
    have hzero_s : ∀ s' ∉ Set.Ioc (0 : ℝ) t', g (s', t') = 0 := by
      intro s' hs'
      dsimp only [g]
      rw [ite_eq_right_iff]
      intro hmem
      exfalso
      exact hs' ⟨hmem.1, hmem.2.1⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_s]
    refine setIntegral_congr_fun measurableSet_Ioc fun s' hs' ↦ ?_
    dsimp only [g, fR, fS]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs'.1, hs'.2, ht'.2⟩ h,
      abs_sub_comm t' (T * y), abs_sub_comm s' (T * x)]
  have heq : (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      w (y - x) * w ((t' - s') / T) * cR |T * y - t'| * cS |T * x - s'|) =
      ∫ τ : ℝ × ℝ,
        (if 0 < T * x + τ.1 ∧ T * x + τ.1 ≤ T * y + τ.2 ∧ T * y + τ.2 ≤ T then
          w (y - x) * w ((T * (y - x) + (τ.2 - τ.1)) / T) * cR |τ.2| * cS |τ.1|
        else 0) := by
    rw [← hΦ_rew, hshift_eq, hg_iter]
  refine ⟨heq, ?_⟩
  rw [← hg_iter, ← Real.norm_eq_abs]
  calc ‖∫ q : ℝ × ℝ, g q‖ ≤ ∫ q : ℝ × ℝ, ‖g q‖ := norm_integral_le_integral_norm g
    _ ≤ ∫ q : ℝ × ℝ, M_w ^ 2 * ‖fR (q.2 - T * y)‖ * ‖fS (q.1 - T * x)‖ := by
        refine integral_mono hg_int.norm ?_ hg_bd
        refine (hprod_f.norm.const_mul (M_w ^ 2)).congr (.of_forall fun q ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |fS _|]; ring
    _ = M_w ^ 2 * IR_abs * IS_abs := by
        have hrew : (fun q : ℝ × ℝ ↦ M_w ^ 2 * ‖fR (q.2 - T * y)‖ * ‖fS (q.1 - T * x)‖) =
            fun q ↦ M_w ^ 2 * (‖fS (q.1 - T * x)‖ * ‖fR (q.2 - T * y)‖) := funext fun q ↦ by ring
        rw [hrew, integral_const_mul]
        change M_w ^ 2 *
          ∫ a : ℝ × ℝ, ‖fS (a.1 - T * x)‖ * ‖fR (a.2 - T * y)‖ ∂(volume.prod volume) =
          M_w ^ 2 * IR_abs * IS_abs
        rw [integral_prod_mul (f := fun q1 ↦ ‖fS (q1 - T * x)‖) (g := fun q2 ↦ ‖fR (q2 - T * y)‖),
          integral_sub_right_eq_self (fun q1 ↦ ‖fS q1‖) (T * x),
          integral_sub_right_eq_self (fun q2 ↦ ‖fR q2‖) (T * y)]
        dsimp only [IR_abs, IS_abs, fR, fS]
        simp only [Real.norm_eq_abs]
        ring

/-- Rescaled outer integral limit for the main Wick pairing on $(0, T]^4$. -/
lemma einstein_wick_main_term_limit {w cR cS : ℝ → ℝ}
    (hcR : IntegrableOn cR (Set.Ioi 0)) (hcS : IntegrableOn cS (Set.Ioi 0))
    {M_w : ℝ} (hMw : 0 ≤ M_w) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_cont : ContinuousOn w (Set.Icc 0 1)) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((t - s) / T) * w ((t' - s') / T) * cR |t - t'| * cS |s - s'|)
      atTop
      (𝓝 (4 * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
        (∫ u in Set.Ioi (0 : ℝ), cR u) * (∫ u in Set.Ioi (0 : ℝ), cS u))) := by
  obtain ⟨hcR_abs, hcR_val⟩ := integral_symm_abs_eq_two_mul_Ioi hcR
  obtain ⟨hcS_abs, hcS_val⟩ := integral_symm_abs_eq_two_mul_Ioi hcS
  let fR : ℝ → ℝ := fun τ ↦ cR |τ|
  let fS : ℝ → ℝ := fun τ ↦ cS |τ|
  let IR := 2 * ∫ u in Set.Ioi (0 : ℝ), cR u
  let IS := 2 * ∫ u in Set.Ioi (0 : ℝ), cS u
  let IR_abs : ℝ := ∫ τ : ℝ, |fR τ|
  let IS_abs : ℝ := ∫ τ : ℝ, |fS τ|
  let F_in (T x y : ℝ) : ℝ :=
    ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      w (y - x) * w ((t' - s') / T) * cR |T * y - t'| * cS |T * x - s'|
  let μ1 := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let Tri : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hTri_meas : MeasurableSet Tri := measurableSet_le measurable_fst measurable_snd
  let G (T : ℝ) (p : ℝ × ℝ) : ℝ := Tri.indicator (fun q ↦ F_in T q.1 q.2) p
  have hpt_lim : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1),
      Tendsto (fun T : ℝ ↦ G T p) atTop
        (𝓝 (Tri.indicator (fun q ↦ w (q.2 - q.1) ^ 2 * (IR * IS)) p)) := by
    have hdiag0 : (μ1.prod μ1) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      have h1 : (μ1.prod μ1) {q : ℝ × ℝ | q.1 = q.2} ≤
          (volume.prod volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = q.2} := by
        dsimp only [μ1]; rw [Measure.prod_restrict]; exact Measure.restrict_le_self _
      have hvol0 : (volume.prod volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
        rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
        have hsec (x : ℝ) : volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
          have hsing : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
          rw [hsing, Real.volume_singleton]
        simp_rw [hsec]; simp
      exact le_antisymm (h1.trans_eq hvol0) bot_le
    have h1_top : (μ1.prod μ1) {q : ℝ × ℝ | q.2 = 1} = 0 := by
      have h1 : (μ1.prod μ1) {q : ℝ × ℝ | q.2 = 1} ≤ μ1 Set.univ * μ1 {1} := by
        have : {q : ℝ × ℝ | q.2 = 1} = Set.univ ×ˢ {1} := by ext q; simp
        rw [this, Measure.prod_prod]
      have hsingle : μ1 {1} = 0 := by
        dsimp only [μ1]; rw [Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]; simp
      rw [hsingle, mul_zero] at h1
      exact le_antisymm h1 bot_le
    have hae_box : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1),
        p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 ∧ p.1 ≠ p.2 ∧ p.2 ≠ 1 := by
      have hm : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 := by
        dsimp only [μ1]; rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      have hne1 : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ≠ p.2 := by
        simpa [ae_iff] using hdiag0
      have hne2 : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.2 ≠ 1 := by
        simpa [ae_iff] using h1_top
      filter_upwards [hm, hne1, hne2] with p hp h1 h2
      exact ⟨hp.1, hp.2, h1, h2⟩
    filter_upwards [hae_box] with p ⟨hp1, hp2, hne, hne1⟩
    by_cases hp_tri : p ∈ Tri
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hp_tri hne
      have hy_lt : p.2 < 1 := lt_of_le_of_ne hp2.2 hne1
      simp only [G, Tri, Set.indicator_of_mem hp_tri]
      let Φ (T : ℝ) (τ : ℝ × ℝ) : ℝ :=
        if 0 < T * p.1 + τ.1 ∧ T * p.1 + τ.1 ≤ T * p.2 + τ.2 ∧ T * p.2 + τ.2 ≤ T then
          w (p.2 - p.1) * w ((T * (p.2 - p.1) + (τ.2 - τ.1)) / T) * fR τ.2 * fS τ.1
        else 0
      have hdom : Integrable (fun τ : ℝ × ℝ ↦ M_w * M_w * ‖fR τ.2‖ * ‖fS τ.1‖)
          (volume.prod volume) := by
        refine ((hcS_abs.norm.mul_prod hcR_abs.norm).const_mul (M_w * M_w)).congr
          (.of_forall fun τ ↦ by dsimp only [fR, fS]; ring)
      have hΦ_meas (T : ℝ) : AEStronglyMeasurable (Φ T) (volume.prod volume) := by
        let S_T : Set (ℝ × ℝ) :=
          {τ | 0 < T * p.1 + τ.1 ∧ T * p.1 + τ.1 ≤ T * p.2 + τ.2 ∧ T * p.2 + τ.2 ≤ T}
        have hmS : MeasurableSet S_T :=
          (measurableSet_lt measurable_const (measurable_const.add measurable_fst)).inter
            ((measurableSet_le (measurable_const.add measurable_fst)
              (measurable_const.add measurable_snd)).inter
              (measurableSet_le (measurable_const.add measurable_snd) measurable_const))
        have hm_w : Measurable (fun τ : ℝ × ℝ ↦
            w (p.2 - p.1) * w ((T * (p.2 - p.1) + (τ.2 - τ.1)) / T)) :=
          measurable_const.mul (hw_meas.comp ((measurable_const.add
            (measurable_snd.sub measurable_fst)).div_const T))
        have hm_f : AEStronglyMeasurable (fun τ : ℝ × ℝ ↦ fR τ.2 * fS τ.1) (volume.prod volume) :=
          (hcS_abs.aestronglyMeasurable.comp_fst.mul
            hcR_abs.aestronglyMeasurable.comp_snd).congr (.of_forall fun τ ↦ mul_comm _ _)
        refine ((hm_w.aestronglyMeasurable.mul hm_f).indicator hmS).congr (.of_forall fun τ ↦ ?_)
        dsimp only [Φ, S_T, Set.indicator]
        by_cases hτ : 0 < T * p.1 + τ.1 ∧ T * p.1 + τ.1 ≤ T * p.2 + τ.2 ∧ T * p.2 + τ.2 ≤ T
        · have hτS : τ ∈ S_T := hτ
          simp [hτ, mul_assoc]
        · have hτS : τ ∉ S_T := hτ
          simp [hτ]
      have hΦ_bd : ∀ᶠ T : ℝ in atTop, ∀ᵐ τ ∂(volume.prod volume),
          ‖Φ T τ‖ ≤ M_w * M_w * ‖fR τ.2‖ * ‖fS τ.1‖ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        refine .of_forall fun τ ↦ ?_
        dsimp only [Φ]
        by_cases hmem : 0 < T * p.1 + τ.1 ∧ T * p.1 + τ.1 ≤ T * p.2 + τ.2 ∧ T * p.2 + τ.2 ≤ T
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have harg : (T * (p.2 - p.1) + (τ.2 - τ.1)) / T ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [hmem.2.1]) hT.le,
              (div_le_one hT).mpr (by linarith [hmem.1, hmem.2.2])⟩
          have hyx : p.2 - p.1 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr hp_tri, by linarith [hp1.1, hp2.2]⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (hw_bdd _ hyx) (hw_bdd _ harg) (abs_nonneg _) hMw) (abs_nonneg _))
            (abs_nonneg _)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg hMw hMw) (norm_nonneg _)) (norm_nonneg _)
      have hΦ_lim : ∀ᵐ τ ∂(volume.prod volume),
          Tendsto (fun T : ℝ ↦ Φ T τ) atTop (𝓝 (w (p.2 - p.1) ^ 2 * fR τ.2 * fS τ.1)) := by
        refine .of_forall fun τ ↦ ?_
        have hevent : ∀ᶠ T : ℝ in atTop,
            0 < T * p.1 + τ.1 ∧ T * p.1 + τ.1 ≤ T * p.2 + τ.2 ∧ T * p.2 + τ.2 ≤ T := by
          have h1 : ∀ᶠ T : ℝ in atTop, 0 < T * p.1 + τ.1 := by
            filter_upwards [eventually_gt_atTop ((-τ.1) / p.1)] with T hT
            have := (div_lt_iff₀ hp1.1).mp hT; linarith
          have h2 : ∀ᶠ T : ℝ in atTop, T * p.1 + τ.1 ≤ T * p.2 + τ.2 := by
            filter_upwards [eventually_ge_atTop ((τ.1 - τ.2) / (p.2 - p.1))] with T hT
            have := (div_le_iff₀ (sub_pos.mpr hlt)).mp hT; linarith
          have h3 : ∀ᶠ T : ℝ in atTop, T * p.2 + τ.2 ≤ T := by
            filter_upwards [eventually_ge_atTop (τ.2 / (1 - p.2))] with T hT
            have := (div_le_iff₀ (sub_pos.mpr hy_lt)).mp hT; linarith
          exact h1.and (h2.and h3)
        have harg_lim : Tendsto (fun T : ℝ ↦ (T * (p.2 - p.1) + (τ.2 - τ.1)) / T)
            atTop (𝓝 (p.2 - p.1)) := by
          have hdiv0 : Tendsto (fun T : ℝ ↦ (τ.2 - τ.1) / T) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (τ.2 - τ.1)
          have hsum := (tendsto_const_nhds (x := p.2 - p.1)).add hdiv0
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          field_simp [hT.ne']
        have harg_mem : ∀ᶠ T : ℝ in atTop,
            (T * (p.2 - p.1) + (τ.2 - τ.1)) / T ∈ Set.Icc (0 : ℝ) 1 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ), hevent] with T hT hmem
          exact ⟨div_nonneg (by linarith [hmem.2.1]) hT.le,
            (div_le_one hT).mpr (by linarith [hmem.1, hmem.2.2])⟩
        have hw_lim : Tendsto (fun T : ℝ ↦ w ((T * (p.2 - p.1) + (τ.2 - τ.1)) / T)) atTop
            (𝓝 (w (p.2 - p.1))) :=
          (hw_cont (p.2 - p.1) ⟨by linarith [hp_tri], by linarith [hp1.1, hp2.2]⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_lim harg_mem)
        have hprod_lim : Tendsto (fun T : ℝ ↦
            w (p.2 - p.1) * w ((T * (p.2 - p.1) + (τ.2 - τ.1)) / T) * fR τ.2 * fS τ.1)
            atTop (𝓝 (w (p.2 - p.1) ^ 2 * fR τ.2 * fS τ.1)) := by
          have h := ((tendsto_const_nhds (x := w (p.2 - p.1))).mul hw_lim).mul_const (fR τ.2)
            |>.mul_const (fS τ.1)
          simpa [sq] using h
        refine hprod_lim.congr' ?_
        filter_upwards [hevent] with T hmem
        dsimp only [Φ]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hmem h).symm
      have hdct := tendsto_integral_filter_of_dominated_convergence
        (fun τ : ℝ × ℝ ↦ M_w * M_w * ‖fR τ.2‖ * ‖fS τ.1‖)
        (Eventually.of_forall hΦ_meas) hΦ_bd hdom hΦ_lim
      have hlim_eq : (∫ τ : ℝ × ℝ, w (p.2 - p.1) ^ 2 * fR τ.2 * fS τ.1 ∂(volume.prod volume)) =
          w (p.2 - p.1) ^ 2 * (IR * IS) := by
        have hrew : (fun τ : ℝ × ℝ ↦ w (p.2 - p.1) ^ 2 * fR τ.2 * fS τ.1) =
            fun τ ↦ w (p.2 - p.1) ^ 2 * (fS τ.1 * fR τ.2) := funext fun τ ↦ by ring
        rw [hrew, integral_const_mul, integral_prod_mul (f := fS) (g := fR)]
        dsimp only [IR, IS, fR, fS]
        rw [hcR_val, hcS_val]
        ring
      rw [hlim_eq] at hdct
      refine hdct.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (inner_simplex_eq_and_bound hcR hcS hMw hw_meas hw_bdd hT hp1.1 hp_tri hp2.2).1.symm
    · simp only [G, Set.indicator_of_notMem hp_tri]
      exact tendsto_const_nhds
  have hG_meas_pos : ∀ T : ℝ, 0 < T → AEStronglyMeasurable (G T) (μ1.prod μ1) := by
    intro T hT
    let μT := volume.restrict (Set.Ioc (0 : ℝ) T)
    let Ker (p : ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
      if q.1 ≤ q.2 then
        w (p.2 - p.1) * w ((q.2 - q.1) / T) * fR (T * p.2 - q.2) * fS (T * p.1 - q.1)
      else 0
    have hqmp_sub : QuasiMeasurePreserving (fun ab : ℝ × ℝ ↦ T * ab.1 - ab.2)
        (μ1.prod μT) volume :=
      QuasiMeasurePreserving.prod_of_right
        ((((measurable_const (a := T)).mul measurable_fst).sub measurable_snd).aemeasurable)
        (.of_forall fun a ↦
          (Measure.measurePreserving_sub_left
            (volume : Measure ℝ) (T * a)).quasiMeasurePreserving.mono_left
            Measure.restrict_le_self.absolutelyContinuous)
    have hqmp_12 : QuasiMeasurePreserving
        (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ (r.1.2, r.2.2))
        ((μ1.prod μ1).prod (μT.prod μT)) (μ1.prod μT) :=
      (Measure.quasiMeasurePreserving_snd (μ := μ1) (ν := μ1)).prodMap
        (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μT))
    have hqmp_11 : QuasiMeasurePreserving
        (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ (r.1.1, r.2.1))
        ((μ1.prod μ1).prod (μT.prod μT)) (μ1.prod μT) :=
      (Measure.quasiMeasurePreserving_fst (μ := μ1) (ν := μ1)).prodMap
        (Measure.quasiMeasurePreserving_fst (μ := μT) (ν := μT))
    have hR_comp : AEStronglyMeasurable
        (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ fR (T * r.1.2 - r.2.2))
        ((μ1.prod μ1).prod (μT.prod μT)) :=
      hcR_abs.aestronglyMeasurable.comp_quasiMeasurePreserving (hqmp_sub.comp hqmp_12)
    have hS_comp : AEStronglyMeasurable
        (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ fS (T * r.1.1 - r.2.1))
        ((μ1.prod μ1).prod (μT.prod μT)) :=
      hcS_abs.aestronglyMeasurable.comp_quasiMeasurePreserving (hqmp_sub.comp hqmp_11)
    have hm_w : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦
        w (r.1.2 - r.1.1) * w ((r.2.2 - r.2.1) / T)) :=
      (hw_meas.comp (measurable_fst.snd.sub measurable_fst.fst)).mul
        (hw_meas.comp ((measurable_snd.snd.sub measurable_snd.fst).div_const T))
    have hS_tri : MeasurableSet {r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.1 ≤ r.2.2} :=
      measurableSet_le measurable_snd.fst measurable_snd.snd
    have hKer_meas : AEStronglyMeasurable (Function.uncurry Ker)
        ((μ1.prod μ1).prod (μT.prod μT)) := by
      have hprod := (hm_w.aestronglyMeasurable.mul (hR_comp.mul hS_comp)).indicator hS_tri
      refine hprod.congr (.of_forall fun r ↦ ?_)
      dsimp only [Function.uncurry, Ker, Set.indicator]
      by_cases hq : r.2.1 ≤ r.2.2
      · have hrS : r ∈ ({r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.1 ≤ r.2.2} : Set ((ℝ × ℝ) × (ℝ × ℝ))) := hq
        simp [hq, hrS, mul_assoc]
      · have hrS : r ∉ ({r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.1 ≤ r.2.2} : Set ((ℝ × ℝ) × (ℝ × ℝ))) := hq
        simp [hq, hrS]
    have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ q : ℝ × ℝ, Ker p q ∂(μT.prod μT))
        (μ1.prod μ1) :=
      hKer_meas.integral_prod_right'
    have hF_eq : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1),
        (p ∈ Tri → (∫ q : ℝ × ℝ, Ker p q ∂(μT.prod μT)) = F_in T p.1 p.2) := by
      have hm : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 := by
        dsimp only [μ1]; rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hm] with p hp hptri
      have h1R : Integrable (fun q2 : ℝ ↦ fR (T * p.2 - q2)) μT := by
        have heq : (fun q2 : ℝ ↦ fR (T * p.2 - q2)) = fun q2 ↦ fR (q2 + (-T * p.2)) := by
          ext q2; dsimp only [fR]; rw [abs_sub_comm]; ring_nf
        rw [heq]
        exact ((measurePreserving_add_right (volume : Measure ℝ)
          (-T * p.2)).integrable_comp_emb
          (MeasurableEquiv.addRight (-T * p.2)).measurableEmbedding).mpr hcR_abs |>.mono_measure
            Measure.restrict_le_self
      have h1S : Integrable (fun q1 : ℝ ↦ fS (T * p.1 - q1)) μT := by
        have heq : (fun q1 : ℝ ↦ fS (T * p.1 - q1)) = fun q1 ↦ fS (q1 + (-T * p.1)) := by
          ext q1; dsimp only [fS]; rw [abs_sub_comm]; ring_nf
        rw [heq]
        exact ((measurePreserving_add_right (volume : Measure ℝ)
          (-T * p.1)).integrable_comp_emb
          (MeasurableEquiv.addRight (-T * p.1)).measurableEmbedding).mpr hcS_abs |>.mono_measure
            Measure.restrict_le_self
      have hker_p_meas : AEStronglyMeasurable (Ker p) (μT.prod μT) := by
        have hm_wp : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ w (p.2 - p.1) * w ((q.2 - q.1) / T)) (μT.prod μT) :=
          (measurable_const.mul (hw_meas.comp
            ((measurable_snd.sub measurable_fst).div_const T))).aestronglyMeasurable
        have h1 := (hm_wp.mul ((h1R.aestronglyMeasurable.comp_snd).mul
            (h1S.aestronglyMeasurable.comp_fst))).indicator
            (measurableSet_le measurable_fst measurable_snd)
        refine h1.congr (.of_forall fun q ↦ ?_)
        dsimp only [Ker, Set.indicator]
        by_cases hq : q.1 ≤ q.2
        · have hqS : q ∈ ({q : ℝ × ℝ | q.1 ≤ q.2} : Set (ℝ × ℝ)) := hq
          simp [hq, hqS, mul_assoc]
        · have hqS : q ∉ ({q : ℝ × ℝ | q.1 ≤ q.2} : Set (ℝ × ℝ)) := hq
          simp [hq, hqS]
      have hker_p_int : Integrable (Ker p) (μT.prod μT) := by
        have hbox : μT.prod μT = (volume.prod volume).restrict (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) := by
          dsimp only [μT]; rw [← Measure.prod_restrict]
        refine ((h1S.norm.mul_prod h1R.norm).const_mul (M_w * M_w)).mono' hker_p_meas ?_
        rw [hbox]
        refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun q hq ↦ ?_
        dsimp only [Ker]
        by_cases hq_le : q.1 ≤ q.2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_le h, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_mul]
          have hp_int : p.2 - p.1 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr hptri, by linarith [hp.1.1, hp.2.2]⟩
          have hq_int : (q.2 - q.1) / T ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr hq_le) hT.le,
              (div_le_one hT).mpr (by linarith [hq.1.1, hq.2.2])⟩
          have h1 := mul_le_mul (hw_bdd _ hp_int) (hw_bdd _ hq_int) (abs_nonneg _) hMw
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          calc |w (p.2 - p.1)| * |w ((q.2 - q.1) / T)| * |fR (T * p.2 - q.2)| * |fS (T * p.1 - q.1)|
              ≤ M_w * M_w * |fR (T * p.2 - q.2)| * |fS (T * p.1 - q.1)| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
            _ = M_w * M_w * (|fS (T * p.1 - q.1)| * |fR (T * p.2 - q.2)|) := by ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_le, norm_zero]
          exact mul_nonneg (mul_nonneg hMw hMw) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      dsimp only [F_in, μT]
      rw [integral_prod_symm _ hker_p_int, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ ?_
      rw [intervalIntegral.integral_of_le ht'.1.le]
      have hpt : (fun s' : ℝ ↦ Ker p (s', t')) = (Set.Iic t').indicator (fun s' ↦
          w (p.2 - p.1) * w ((t' - s') / T) * cR |T * p.2 - t'| * cS |T * p.1 - s'|) := by
        ext s'; dsimp only [Ker, fR, fS, Set.indicator]
        by_cases hs : s' ≤ t' <;> simp [hs]
      have hinter : Set.Ioc 0 T ∩ Set.Iic t' = Set.Ioc 0 t' := by
        ext s'; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht'.2⟩, h.2⟩⟩
      rw [hpt, setIntegral_indicator measurableSet_Iic, hinter]
    refine (hF_meas.indicator hTri_meas).congr ?_
    filter_upwards [hF_eq] with p hp
    dsimp only [G, Set.indicator]
    by_cases hptri : p ∈ Tri
    · simp [hptri, hp hptri]
    · simp [hptri]
  have hG_meas : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (G T) (μ1.prod μ1) :=
    eventually_gt_atTop (0 : ℝ) |>.mono hG_meas_pos
  have hG_bd : ∀ᶠ T : ℝ in atTop, ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1),
      ‖G T p‖ ≤ M_w ^ 2 * IR_abs * IS_abs := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hm : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 := by
      dsimp only [μ1]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hm] with p hp
    dsimp only [G, Set.indicator]
    by_cases hptri : p ∈ Tri
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hptri h, Real.norm_eq_abs]
      exact (inner_simplex_eq_and_bound hcR hcS hMw hw_meas hw_bdd hT hp.1.1 hptri hp.2.2).2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hptri, norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg M_w) (integral_nonneg fun _ ↦ abs_nonneg _))
        (integral_nonneg fun _ ↦ abs_nonneg _)
  have : IsFiniteMeasure (μ1.prod μ1) := by
    have : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
    infer_instance
  have hdom_outer : Integrable (fun _ : ℝ × ℝ ↦ M_w ^ 2 * IR_abs * IS_abs) (μ1.prod μ1) :=
    integrable_const _
  have hdct_outer := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ × ℝ ↦ M_w ^ 2 * IR_abs * IS_abs) hG_meas hG_bd hdom_outer hpt_lim
  have hlim_outer : (∫ p : ℝ × ℝ, Tri.indicator (fun q ↦ w (q.2 - q.1) ^ 2 * (IR * IS)) p
        ∂(μ1.prod μ1)) =
      4 * (∫ u in (0 : ℝ)..1, (1 - u) * w u ^ 2) *
        (∫ u in Set.Ioi (0 : ℝ), cR u) * (∫ u in Set.Ioi (0 : ℝ), cS u) := by
    have htri_int : Integrable (Tri.indicator (fun q : ℝ × ℝ ↦ w (q.2 - q.1) ^ 2 * (IR * IS)))
        (μ1.prod μ1) := by
      have hm_w : Measurable (fun q : ℝ × ℝ ↦ w (q.2 - q.1) ^ 2 * (IR * IS)) :=
        ((hw_meas.comp (measurable_snd.sub measurable_fst)).pow_const 2).mul measurable_const
      refine (integrable_const (M_w ^ 2 * |IR * IS|)).mono'
        (hm_w.aestronglyMeasurable.indicator hTri_meas) ?_
      have hm : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 := by
        dsimp only [μ1]; rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hm] with p hp
      dsimp only [Set.indicator]
      by_cases hptri : p ∈ Tri
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hptri h, Real.norm_eq_abs, abs_mul, abs_sq,
          ← sq_abs (w (p.2 - p.1))]
        have hp_int : p.2 - p.1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hptri, by linarith [hp.1.1, hp.2.2]⟩
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hw_bdd _ hp_int) 2) (abs_nonneg _)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hptri, norm_zero]
        exact mul_nonneg (sq_nonneg M_w) (abs_nonneg _)
    rw [integral_prod_symm _ htri_int, intervalIntegral.integral_of_le zero_le_one]
    dsimp only [μ1]
    have hy_eq : (∫ y in Set.Ioc (0 : ℝ) 1, ∫ x in Set.Ioc 0 1,
          Tri.indicator (fun q ↦ w (q.2 - q.1) ^ 2 * (IR * IS)) (x, y)) =
        (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, w (y - x) ^ 2) * (IR * IS) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hpt : (fun x : ℝ ↦
            Tri.indicator (fun q : ℝ × ℝ ↦ w (q.2 - q.1) ^ 2 * (IR * IS)) (x, y)) =
          (Set.Iic y).indicator (fun x ↦ w (y - x) ^ 2 * (IR * IS)) := by
        ext x; by_cases h : x ≤ y <;> simp [Tri, h]
      have hinter : Set.Ioc 0 1 ∩ Set.Iic y = Set.Ioc 0 y := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hy.2⟩, h.2⟩⟩
      rw [hpt, setIntegral_indicator measurableSet_Iic, hinter,
        ← intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_mul_const]
    rw [hy_eq, integral_tri_weight_sq_eq hw_meas hMw hw_bdd,
      intervalIntegral.integral_of_le zero_le_one]
    dsimp only [IR, IS]
    ring
  rw [hlim_outer] at hdct_outer
  refine hdct_outer.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hG_int : Integrable (G T) (μ1.prod μ1) := by
    refine hdom_outer.mono' (hG_meas_pos T hT) ?_
    have hm : ∀ᵐ p : ℝ × ℝ ∂(μ1.prod μ1), p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 := by
      dsimp only [μ1]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hm] with p hp
    dsimp only [G, Set.indicator]
    by_cases hptri : p ∈ Tri
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hptri h, Real.norm_eq_abs]
      exact (inner_simplex_eq_and_bound hcR hcS hMw hw_meas hw_bdd hT hp.1.1 hptri hp.2.2).2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hptri, norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg M_w) (integral_nonneg fun _ ↦ abs_nonneg _))
        (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [integral_prod_symm _ hG_int, intervalIntegral.integral_of_le hT.le]
  have hy_scale : (∫ y in Set.Ioc (0 : ℝ) 1, ∫ x in Set.Ioc 0 1, G T (x, y)) =
      T⁻¹ * T⁻¹ * ∫ t in Set.Ioc (0 : ℝ) T, ∫ s in (0 : ℝ)..t,
        ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((t - s) / T) * w ((t' - s') / T) * cR |t - t'| * cS |s - s'| := by
    have hy_in : ∀ y ∈ Set.Ioc (0 : ℝ) 1, (∫ x in Set.Ioc 0 1, G T (x, y)) =
        T⁻¹ * ∫ s in (0 : ℝ)..(T * y), ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((T * y - s) / T) * w ((t' - s') / T) * cR |T * y - t'| * cS |s - s'| := by
      intro y hy
      have hpt : (fun x : ℝ ↦ G T (x, y)) = (Set.Iic y).indicator (fun x ↦ F_in T x y) := by
        ext x; dsimp only [G, Set.indicator]
        by_cases h : x ≤ y <;> simp [Tri, h]
      have hinter : Set.Ioc 0 1 ∩ Set.Iic y = Set.Ioc 0 y := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hy.2⟩, h.2⟩⟩
      rw [hpt, setIntegral_indicator measurableSet_Iic, hinter,
        ← intervalIntegral.integral_of_le hy.1.le]
      have heq_in : (fun x : ℝ ↦ F_in T x y) = fun x : ℝ ↦
          ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
            w ((T * y - T * x) / T) * w ((t' - s') / T) * cR |T * y - t'| * cS |T * x - s'| := by
        ext x; dsimp only [F_in]
        refine intervalIntegral.integral_congr fun t' _ ↦
          intervalIntegral.integral_congr fun s' _ ↦ ?_
        have harg : (T * y - T * x) / T = y - x := by field_simp [hT.ne']
        rw [harg]
      rw [heq_in]
      have hsub := intervalIntegral.integral_comp_mul_left (fun s ↦
          ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
            w ((T * y - s) / T) * w ((t' - s') / T) * cR |T * y - t'| * cS |s - s'|) hT.ne'
        (a := 0) (b := y)
      rw [mul_zero, smul_eq_mul] at hsub
      exact hsub
    rw [setIntegral_congr_fun measurableSet_Ioc hy_in,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, ← intervalIntegral.integral_of_le hT.le, mul_assoc]
    congr 1
    have hsub_y := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦
        ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          w ((t - s) / T) * w ((t' - s') / T) * cR |t - t'| * cS |s - s'|) hT.ne'
      (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hsub_y
    exact hsub_y
  exact hy_scale

private lemma intervalIntegral_exp_neg_sub_le {lam t : ℝ} (hlam : 0 < lam) (_ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) ≤ lam⁻¹ := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-lam * (t - s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ lam⁻¹ * Real.exp (-lam * (t - x)))
        (Real.exp (-lam * (t - s))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -lam * (t - x)) lam s :=
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)).congr_deriv (by ring)
    exact (h1.exp.const_mul lam⁻¹).congr_deriv (by field_simp [hlam.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, mul_zero,
    Real.exp_zero, mul_one, sub_zero]
  linarith [show 0 ≤ lam⁻¹ * Real.exp (-lam * t) by positivity]

private lemma intervalIntegral_exp_neg_abs_le {lam t T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    ∫ t' in (0 : ℝ)..T, Real.exp (-lam * |t - t'|) ≤ 2 * lam⁻¹ := by
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-lam * |u|)) volume := by
    have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hlam).congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
    exact (integral_symm_abs_eq_two_mul_Ioi hpos).1
  have hint_val : ∫ u : ℝ, Real.exp (-lam * |u|) = 2 * lam⁻¹ := by
    have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hlam).congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
    rw [(integral_symm_abs_eq_two_mul_Ioi hpos).2]
    congr 1
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-lam * x)) (Real.exp (-lam * u)) u :=
      fun u _ ↦ (((hasDerivAt_id u).const_mul (-lam)).exp.const_mul (-lam⁻¹)).congr_deriv
        (by simp only [id_eq, mul_one]; field_simp [hlam.ne'])
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-lam * x)) (Set.Ici 0) 0 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousWithinAt
    have hlim : Tendsto (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-lam * x)) atTop (𝓝 0) := by
      have he : Tendsto (fun x : ℝ ↦ Real.exp (-lam * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
      simpa [mul_zero] using he.const_mul (-lam⁻¹)
    simpa [mul_one, Real.exp_zero] using
      integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hpos hlim
  have hint_shift : Integrable (fun t' : ℝ ↦ Real.exp (-lam * |t - t'|)) volume := by
    have heq : (fun t' : ℝ ↦ Real.exp (-lam * |t - t'|)) =
        fun t' ↦ Real.exp (-lam * |t' - t|) := funext fun t' ↦ by rw [abs_sub_comm]
    rw [heq]
    have hadd := ((measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_emb
      (MeasurableEquiv.addRight (-t)).measurableEmbedding
      (g := fun u : ℝ ↦ Real.exp (-lam * |u|))).mpr hint
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hadd
  calc ∫ t' in (0 : ℝ)..T, Real.exp (-lam * |t - t'|)
      = ∫ t' in Set.Ioc 0 T, Real.exp (-lam * |t - t'|) := intervalIntegral.integral_of_le hT
    _ ≤ ∫ t' : ℝ, Real.exp (-lam * |t - t'|) :=
        setIntegral_le_integral hint_shift (.of_forall fun _ ↦ (Real.exp_pos _).le)
    _ = ∫ u : ℝ, Real.exp (-lam * |u|) := by
        have heq : (fun t' : ℝ ↦ Real.exp (-lam * |t - t'|)) =
            fun t' ↦ Real.exp (-lam * |t' - t|) := funext fun t' ↦ by rw [abs_sub_comm]
        rw [heq]; exact integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-lam * |u|)) t
    _ = 2 * lam⁻¹ := hint_val

lemma exp_crossed_pairing_bound {κR κS t s t' s' : ℝ} (hκR : 0 < κR) (hκS : 0 < κS)
    (hst : s ≤ t) (hs't' : s' ≤ t') :
    let lam : ℝ := min κR κS / 3
    Real.exp (-κR * |t - s'|) * Real.exp (-κS * |s - t'|) ≤
      Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s')) := by
  intro lam
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hsum : |t - t'| + (t - s) + (t' - s') ≤ 3 * (|t - s'| + |s - t'|) := by
    have hsum12 : (t - s) + (t' - s') ≤ |t - s'| + |s - t'| := by
      rw [show (t - s) + (t' - s') = (t - s') + (t' - s) by ring]
      exact add_le_add (le_abs_self _) (by rw [abs_sub_comm]; exact le_abs_self _)
    have htri' : |t - t'| ≤ |t - s'| + |s - t'| + ((t - s) + (t' - s')) := by
      have h0 : |t - t'| ≤ |t - s| + |s - t'| := by
        simpa [sub_add_sub_cancel] using abs_sub_le t s t'
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h0
      linarith [abs_nonneg (t - s'), sub_nonneg.mpr hs't']
    linarith
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmin : 3 * lam ≤ min κR κS := by dsimp only [lam]; linarith
  have hminR : 3 * lam ≤ κR := hmin.trans (min_le_left _ _)
  have hminS : 3 * lam ≤ κS := hmin.trans (min_le_right _ _)
  have hlam_sum : lam * (|t - t'| + (t - s) + (t' - s')) ≤ 3 * lam * (|t - s'| + |s - t'|) := by
    nlinarith
  nlinarith [abs_nonneg (t - s'), abs_nonneg (s - t')]

private lemma continuous_exp_sub_primitive (lam : ℝ) :
    Continuous (fun t' : ℝ ↦ ∫ s' in (0 : ℝ)..t', Real.exp (-lam * (t' - s'))) := by
  have hcomp : Continuous (fun t' : ℝ ↦ ∫ u in (0 : ℝ)..t', Real.exp (-lam * u)) :=
    intervalIntegral.continuous_primitive (fun a b ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b) 0
  refine hcomp.congr fun t' ↦ ?_
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ Real.exp (-lam * u)) t' (a := 0) (b := t')
  simpa only [sub_self, sub_zero] using hsub.symm

private lemma integral_quad_exp_crossed_le {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s')) ≤
      (2 * lam⁻¹ ^ 3) * T := by
  have hc_in := continuous_exp_sub_primitive lam
  have hinner_t' (t s : ℝ) :
      ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s')) ≤
      (2 * lam⁻¹ ^ 2) * Real.exp (-lam * (t - s)) := by
    have hpt (t' : ℝ) (ht' : t' ∈ Set.Icc (0 : ℝ) T) :
        (∫ s' in (0 : ℝ)..t',
          Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))) ≤
        lam⁻¹ * Real.exp (-lam * (t - s)) * Real.exp (-lam * |t - t'|) := by
      rw [show (fun s' ↦ Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) *
            Real.exp (-lam * (t' - s'))) =
          fun s' ↦ (Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s))) *
            Real.exp (-lam * (t' - s')) from rfl, intervalIntegral.integral_const_mul]
      calc (Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s))) *
            ∫ s' in (0 : ℝ)..t', Real.exp (-lam * (t' - s'))
          ≤ (Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s))) * lam⁻¹ :=
            mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_sub_le hlam ht'.1) (by positivity)
        _ = lam⁻¹ * Real.exp (-lam * (t - s)) * Real.exp (-lam * |t - t'|) := by ring
    have hint_lhs : IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) *
          Real.exp (-lam * (t' - s'))) volume 0 T := by
      simp_rw [intervalIntegral.integral_const_mul]
      exact (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id).abs)).mul continuous_const).mul
          hc_in).intervalIntegrable 0 T
    have hint_rhs : IntervalIntegrable (fun t' ↦
        lam⁻¹ * Real.exp (-lam * (t - s)) * Real.exp (-lam * |t - t'|)) volume 0 T :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id).abs))).intervalIntegrable 0 T
    calc ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))
        ≤ ∫ t' in (0 : ℝ)..T, lam⁻¹ * Real.exp (-lam * (t - s)) * Real.exp (-lam * |t - t'|) :=
          intervalIntegral.integral_mono_on hT.le hint_lhs hint_rhs fun t' ht' ↦ hpt t' ht'
      _ = (lam⁻¹ * Real.exp (-lam * (t - s))) * ∫ t' in (0 : ℝ)..T, Real.exp (-lam * |t - t'|) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (lam⁻¹ * Real.exp (-lam * (t - s))) * (2 * lam⁻¹) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_abs_le hlam hT.le) (by positivity)
      _ = (2 * lam⁻¹ ^ 2) * Real.exp (-lam * (t - s)) := by ring
  have hinner_s (t : ℝ) (ht : 0 ≤ t) :
      ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s')) ≤
      2 * lam⁻¹ ^ 3 := by
    have hcont_t' : Continuous (fun s : ℝ ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))) := by
      have heq : (fun s : ℝ ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))) =
          fun s ↦ Real.exp (-lam * (t - s)) * ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
            Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t' - s')) := by
        ext s; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t' _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s' _ ↦ by ring
      rw [heq]
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul continuous_const
    have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (2 * lam⁻¹ ^ 2) * Real.exp (-lam * (t - s)))
        volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
    calc ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))
        ≤ ∫ s in (0 : ℝ)..t, (2 * lam⁻¹ ^ 2) * Real.exp (-lam * (t - s)) :=
          intervalIntegral.integral_mono_on ht (hcont_t'.intervalIntegrable 0 t) hint_rhs
            fun s _ ↦ hinner_t' t s
      _ = (2 * lam⁻¹ ^ 2) * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * lam⁻¹ ^ 2) * lam⁻¹ :=
          mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_sub_le hlam ht) (by positivity)
      _ = 2 * lam⁻¹ ^ 3 := by ring
  have hcont_t : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T,
      ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))) := by
    let g_ker (t t' : ℝ) : ℝ :=
      Real.exp (-lam * |t - t'|) * ∫ s' in (0 : ℝ)..t', Real.exp (-lam * (t' - s'))
    let k_mat (t s : ℝ) : ℝ := Real.exp (-lam * (t - s)) * ∫ t' in (0 : ℝ)..T, g_ker t t'
    have hg_ker_cont : Continuous (fun t : ℝ ↦ ∫ t' in (0 : ℝ)..T, g_ker t t') :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := g_ker)
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd).abs)).mul (hc_in.comp continuous_snd)) 0 T
    have hK_cont : Continuous (Function.uncurry k_mat) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_fst.sub continuous_snd))).mul (hg_ker_cont.comp continuous_fst)
    have hK_eq : ∀ t s : ℝ, k_mat t s = ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) *
          Real.exp (-lam * (t' - s')) := fun t s ↦ by
      dsimp only [k_mat, g_ker]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t' _ ↦ ?_
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s' _ ↦ ?_
      ring
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) (μ := (volume : Measure ℝ))
      (f := k_mat) hK_cont continuous_id).congr fun t ↦ ?_
    exact intervalIntegral.integral_congr fun s _ ↦ hK_eq t s
  calc ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))
      ≤ ∫ _ in (0 : ℝ)..T, (2 * lam⁻¹ ^ 3) :=
        intervalIntegral.integral_mono_on hT.le (hcont_t.intervalIntegrable 0 T)
          intervalIntegrable_const fun t ht ↦ hinner_s t ht.1
    _ = (2 * lam⁻¹ ^ 3) * T := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Shared exponential majorant decay lemma on the double simplex `(0, T]^4`. -/
lemma double_simplex_exp_bound_tendsto_zero {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {C₀ lam : ℝ} (hC0 : 0 ≤ C₀) (hlam : 0 < lam)
    (hF_bd : ∀ T > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ t' ∈ Set.Icc (0 : ℝ) T, ∀ s' ∈ Set.Icc (0 : ℝ) t',
        |F T t s t' s'| ≤ C₀ *
          (Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s'))))
    (hint4 : ∀ T > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ t' ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable (F T t s t') volume 0 t')
    (hint3 : ∀ T > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t', F T t s t' s') volume 0 T)
    (hint2 : ∀ T > 0, ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', F T t s t' s')
        volume 0 t)
    (hint1 : ∀ T > 0,
      IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T,
        ∫ s' in (0 : ℝ)..t', F T t s t' s') volume 0 T) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          F T t s t' s') atTop (𝓝 0) := by
  let B : ℝ := C₀ * (2 * lam⁻¹ ^ 3)
  have hB : 0 ≤ B := by positivity
  have hc_in := continuous_exp_sub_primitive lam
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul B)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  let G4 (t s t' s' : ℝ) : ℝ := C₀ *
    (Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s')))
  have hG_s'_int (t s t' : ℝ) : IntervalIntegrable (G4 t s t') volume 0 t' :=
    (continuous_const.mul ((continuous_const.mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))))).intervalIntegrable 0 t'
  have hG_t'_int (t s : ℝ) :
      IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t', G4 t s t' s') volume 0 T := by
    have heq : (fun t' ↦ ∫ s' in (0 : ℝ)..t', G4 t s t' s') =
        fun t' ↦ (C₀ * Real.exp (-lam * (t - s))) * Real.exp (-lam * |t - t'|) *
          ∫ s' in (0 : ℝ)..t', Real.exp (-lam * (t' - s')) := by
      ext t'
      have h1 : G4 t s t' = fun s' ↦
          (C₀ * Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s))) *
            Real.exp (-lam * (t' - s')) := funext fun s' ↦ by dsimp [G4]; ring
      rw [h1, intervalIntegral.integral_const_mul]; ring
    rw [heq]
    exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id).abs))).mul hc_in).intervalIntegrable 0 T
  have hG_s_int (t : ℝ) :
      IntervalIntegrable (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G4 t s t' s')
        volume 0 t := by
    have heq : (fun s : ℝ ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G4 t s t' s') =
        fun s ↦ Real.exp (-lam * (t - s)) *
          ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
            C₀ * Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t' - s')) := by
      ext s; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t' _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s' _ ↦ by dsimp [G4]; ring
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 t
  have hG_t_int :
      IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T,
        ∫ s' in (0 : ℝ)..t', G4 t s t' s') volume 0 T := by
    let g_outer (t : ℝ) : ℝ := ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      C₀ * Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t' - s'))
    have hg_cont : Continuous g_outer := by
      have heq : g_outer = fun t : ℝ ↦ ∫ t' in (0 : ℝ)..T,
          (C₀ * Real.exp (-lam * |t - t'|)) * ∫ s' in (0 : ℝ)..t', Real.exp (-lam * (t' - s')) := by
        ext t; refine intervalIntegral.integral_congr fun t' _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
      rw [heq]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t t' ↦ (C₀ * Real.exp (-lam * |t - t'|)) *
          ∫ s' in (0 : ℝ)..t', Real.exp (-lam * (t' - s')))
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd).abs))).mul (hc_in.comp continuous_snd)) 0 T
    have heq : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T,
          ∫ s' in (0 : ℝ)..t', G4 t s t' s') =
        fun t ↦ g_outer t * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) := by
      ext t
      have h_in (s : ℝ) :
          (∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G4 t s t' s') =
            g_outer t * Real.exp (-lam * (t - s)) := by
        dsimp only [g_outer]; rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t' _ ↦ ?_
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s' _ ↦ by dsimp only [G4]; ring
      simp_rw [h_in]; rw [intervalIntegral.integral_const_mul]
    rw [heq]
    exact (hg_cont.mul hc_in).intervalIntegrable 0 T
  have h4_le : |∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      F T t s t' s'| ≤
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        G4 t s t' s' := by
    calc |∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
          F T t s t' s'|
        ≤ ∫ t in (0 : ℝ)..T, |∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
            F T t s t' s'| := intervalIntegral.abs_integral_le_integral_abs hT.le
      _ ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
            G4 t s t' s' := by
          refine intervalIntegral.integral_mono_on hT.le (hint1 T hT).abs hG_t_int fun t ht ↦ ?_
          calc |∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', F T t s t' s'|
              ≤ ∫ s in (0 : ℝ)..t, |∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', F T t s t' s'| :=
                intervalIntegral.abs_integral_le_integral_abs ht.1
            _ ≤ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G4 t s t' s' := by
                refine intervalIntegral.integral_mono_on ht.1 (hint2 T hT t ht).abs (hG_s_int t)
                  fun s hs ↦ ?_
                calc |∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', F T t s t' s'|
                    ≤ ∫ t' in (0 : ℝ)..T, |∫ s' in (0 : ℝ)..t', F T t s t' s'| :=
                      intervalIntegral.abs_integral_le_integral_abs hT.le
                  _ ≤ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', G4 t s t' s' := by
                      refine intervalIntegral.integral_mono_on hT.le (hint3 T hT t ht s hs).abs
                        (hG_t'_int t s) fun t' ht' ↦ ?_
                      calc |∫ s' in (0 : ℝ)..t', F T t s t' s'|
                          ≤ ∫ s' in (0 : ℝ)..t', |F T t s t' s'| :=
                            intervalIntegral.abs_integral_le_integral_abs ht'.1
                        _ ≤ ∫ s' in (0 : ℝ)..t', G4 t s t' s' :=
                            intervalIntegral.integral_mono_on ht'.1
                              (hint4 T hT t ht s hs t' ht').abs (hG_s'_int t s t')
                              fun s' hs' ↦ hF_bd T hT t ht s hs t' ht' s' hs'
  have hG_eq : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
      G4 t s t' s' =
      C₀ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        Real.exp (-lam * |t - t'|) * Real.exp (-lam * (t - s)) * Real.exp (-lam * (t' - s')) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t' _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hT)]
  calc T⁻¹ * T⁻¹ * |∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t',
        F T t s t' s'|
      ≤ T⁻¹ * T⁻¹ * (C₀ * ((2 * lam⁻¹ ^ 3) * T)) :=
        mul_le_mul_of_nonneg_left ((h4_le.trans_eq hG_eq).trans
          (mul_le_mul_of_nonneg_left (integral_quad_exp_crossed_le hlam hT) hC0)) (by positivity)
    _ = B * T⁻¹ := by dsimp [B]; field_simp [hT.ne']

/-- Helper proving 4-level `IntervalIntegrable` on `(0, T]^4` for bounded measurable kernels
modulated by a clipped lag weight `w₀`. -/
lemma clipped_pairing_intervalIntegrable {w : ℝ → ℝ} {M_w C_g : ℝ}
    (hMw : 0 ≤ M_w) (hCg : 0 ≤ C_g) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hg_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ g p.1.1 p.1.2 p.2.1 p.2.2))
    (hg_bd : ∀ t s t' s' : ℝ, |g t s t' s'| ≤ C_g)
    (T : ℝ) (hT : 0 < T) :
    let w₀ : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc (0 : ℝ) 1 then w u else 0
    let K : ℝ → ℝ → ℝ → ℝ → ℝ := fun t s t' s' ↦
      w₀ ((t - s) / T) * w₀ ((t' - s') / T) * g t s t' s'
    (∀ t s, ∀ t' ≥ (0 : ℝ), IntervalIntegrable (K t s t') volume 0 t') ∧
    (∀ t s, IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t', K t s t' s') volume 0 T) ∧
    (∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦
      ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s') volume 0 t) ∧
    (IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T,
      ∫ s' in (0 : ℝ)..t', K t s t' s') volume 0 T) := by
  intro w₀ K
  have hw₀_meas : Measurable w₀ := Measurable.ite measurableSet_Icc hw_meas measurable_const
  have hw₀_bd (u : ℝ) : |w₀ u| ≤ M_w := by
    dsimp only [w₀]; split_ifs with h
    · exact hw_bdd u h
    · rw [abs_zero]; exact hMw
  have hK_bd (t s t' s' : ℝ) : |K t s t' s'| ≤ M_w ^ 2 * C_g := by
    dsimp only [K]; rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul (hw₀_bd _) (hw₀_bd _) (abs_nonneg _) hMw)
      (hg_bd t s t' s') (abs_nonneg _) (by positivity)
  have hg_s' (t s t' : ℝ) : Measurable (K t s t') :=
    (measurable_const.mul (hw₀_meas.comp ((measurable_const.sub measurable_id).div_const T))).mul
      (hg_meas.comp (((measurable_const (a := t)).prodMk (measurable_const (a := s))).prodMk
        ((measurable_const (a := t')).prodMk measurable_id)))
  have hg_t's' (t s : ℝ) : Measurable (fun p : ℝ × ℝ ↦ K t s p.1 p.2) :=
    (measurable_const.mul
      (hw₀_meas.comp ((measurable_fst.sub measurable_snd).div_const T))).mul
      (hg_meas.comp (((measurable_const (a := t)).prodMk (measurable_const (a := s))).prodMk
        (measurable_fst.prodMk measurable_snd)))
  have hint4 (t s t' : ℝ) (_ : 0 ≤ t') : IntervalIntegrable (K t s t') volume 0 t' :=
    IntervalIntegrable.mono_fun' intervalIntegrable_const (hg_s' t s t').aestronglyMeasurable
      (.of_forall fun s' ↦ (Real.norm_eq_abs _).trans_le (hK_bd t s t' s'))
  let μT := volume.restrict (Set.Ioc (0 : ℝ) T)
  have hfinT : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hsub_t' (t s t' : ℝ) (ht' : 0 ≤ t') (ht'T : t' ≤ T) :
      (∫ s' in Set.Ioc (0 : ℝ) T, if s' ≤ t' then K t s t' s' else 0) =
        ∫ s' in (0 : ℝ)..t', K t s t' s' := by
    have hpt : (fun s' ↦ if s' ≤ t' then K t s t' s' else 0) =
        (Set.Iic t').indicator (K t s t') := by
      ext s'; simp [Set.indicator]
    have hinter : Set.Ioc 0 T ∩ Set.Iic t' = Set.Ioc 0 t' := by
      ext s'; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht'T⟩, h.2⟩⟩
    rw [hpt, setIntegral_indicator measurableSet_Iic, hinter, intervalIntegral.integral_of_le ht']
  have hinner_bd (t s t' : ℝ) (ht' : 0 ≤ t') :
      |∫ s' in (0 : ℝ)..t', K t s t' s'| ≤ M_w ^ 2 * C_g * t' := by
    calc |∫ s' in (0 : ℝ)..t', K t s t' s'|
        ≤ ∫ s' in (0 : ℝ)..t', |K t s t' s'| := intervalIntegral.abs_integral_le_integral_abs ht'
      _ ≤ ∫ _ in (0 : ℝ)..t', (M_w ^ 2 * C_g) :=
          intervalIntegral.integral_mono_on ht' (hint4 t s t' ht').abs intervalIntegrable_const
            fun s' _ ↦ hK_bd t s t' s'
      _ = M_w ^ 2 * C_g * t' := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hint3 (t s : ℝ) :
      IntervalIntegrable (fun t' ↦ ∫ s' in (0 : ℝ)..t', K t s t' s') volume 0 T := by
    let Φ : ℝ → ℝ → ℝ := fun t' s' ↦ if s' ≤ t' then K t s t' s' else 0
    have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μT.prod μT) :=
      ((hg_t's' t s).aestronglyMeasurable.indicator
        (measurableSet_le measurable_snd measurable_fst)).congr
        (.of_forall fun p ↦ by
          dsimp only [Function.uncurry, Φ, Set.indicator]
          by_cases hp : p.2 ≤ p.1 <;> simp [hp])
    have hcongr : (fun t' : ℝ ↦ ∫ s' in Set.Ioc (0 : ℝ) T, Φ t' s') =ᵐ[μT]
        fun t' ↦ ∫ s' in (0 : ℝ)..t', K t s t' s' :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t' ht' ↦ hsub_t' t s t' ht'.1.le ht'.2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn]
    refine (integrable_const (M_w ^ 2 * C_g * T)).mono'
      (hΦ_meas.integral_prod_right'.congr hcongr) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t' ht' ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hinner_bd t s t' ht'.1.le).trans (by have := ht'.2; gcongr)
  have hint2 (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable
      (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s') volume 0 t := by
    let μt := volume.restrict (Set.Ioc (0 : ℝ) t)
    have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    let Φ : ℝ → ℝ × ℝ → ℝ := fun s q ↦ if q.2 ≤ q.1 then K t s q.1 q.2 else 0
    have hm1 : Measurable (fun r : ℝ × (ℝ × ℝ) ↦ K t r.1 r.2.1 r.2.2) :=
      ((hw₀_meas.comp ((measurable_const.sub measurable_fst).div_const T)).mul
        (hw₀_meas.comp ((measurable_snd.fst.sub measurable_snd.snd).div_const T))).mul
        (hg_meas.comp (((measurable_const (a := t)).prodMk measurable_fst).prodMk
          (measurable_snd.fst.prodMk measurable_snd.snd)))
    have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μt.prod (μT.prod μT)) :=
      (hm1.aestronglyMeasurable.indicator
        (measurableSet_le measurable_snd.snd measurable_snd.fst)).congr
        (.of_forall fun r ↦ by
          dsimp only [Function.uncurry, Φ, Set.indicator]
          by_cases hr : r.2.2 ≤ r.2.1 <;> simp [hr])
    have hcongr : (fun s : ℝ ↦ ∫ q : ℝ × ℝ, Φ s q ∂(μT.prod μT)) =ᵐ[μt]
        fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s' := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_
      have hΦ_s_int : Integrable (Φ s) (μT.prod μT) := by
        refine (integrable_const (M_w ^ 2 * C_g)).mono'
          (((hg_t's' t s).aestronglyMeasurable.indicator
            (measurableSet_le measurable_snd measurable_fst)).congr
            (.of_forall fun q ↦ by simp [Φ, Set.indicator])) (.of_forall fun q ↦ ?_)
        dsimp only [Φ]; split_ifs
        · exact (Real.norm_eq_abs _).trans_le (hK_bd t s q.1 q.2)
        · rw [norm_zero]; positivity
      dsimp only
      rw [integral_prod _ hΦ_s_int, intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ hsub_t' t s t' ht'.1.le ht'.2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, IntegrableOn]
    refine (integrable_const (M_w ^ 2 * C_g * T ^ 2)).mono'
      (hΦ_meas.integral_prod_right'.congr hcongr) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_
    rw [Real.norm_eq_abs]
    calc |∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s'|
        ≤ ∫ t' in (0 : ℝ)..T, |∫ s' in (0 : ℝ)..t', K t s t' s'| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
      _ ≤ ∫ _ in (0 : ℝ)..T, (M_w ^ 2 * C_g * T) :=
          intervalIntegral.integral_mono_on hT.le (hint3 t s).abs intervalIntegrable_const
            fun t' ht' ↦ (hinner_bd t s t' ht'.1).trans (by have := ht'.2; gcongr)
      _ = M_w ^ 2 * C_g * T ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hint1 : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T,
      ∫ s' in (0 : ℝ)..t', K t s t' s') volume 0 T := by
    let Φ : ℝ → ℝ × ℝ × ℝ → ℝ := fun t q ↦
      if q.1 ≤ t ∧ q.2.2 ≤ q.2.1 then K t q.1 q.2.1 q.2.2 else 0
    have hm_all : Measurable (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ K r.1 r.2.1 r.2.2.1 r.2.2.2) :=
      ((hw₀_meas.comp ((measurable_fst.sub measurable_snd.fst).div_const T)).mul
        (hw₀_meas.comp ((measurable_snd.snd.fst.sub measurable_snd.snd.snd).div_const T))).mul
        (hg_meas.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
          (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))
    have hmS_all : MeasurableSet {r : ℝ × (ℝ × ℝ × ℝ) | r.2.1 ≤ r.1 ∧ r.2.2.2 ≤ r.2.2.1} :=
      (measurableSet_le measurable_snd.fst measurable_fst).inter
        (measurableSet_le measurable_snd.snd.snd measurable_snd.snd.fst)
    have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ)
        (μT.prod (μT.prod (μT.prod μT))) :=
      (hm_all.aestronglyMeasurable.indicator hmS_all).congr
        (.of_forall fun r ↦ by
          dsimp only [Function.uncurry, Φ, Set.indicator]
          by_cases hr : r.2.1 ≤ r.1 ∧ r.2.2.2 ≤ r.2.2.1 <;> simp [hr])
    have hcongr : (fun t : ℝ ↦ ∫ q : ℝ × ℝ × ℝ, Φ t q ∂(μT.prod (μT.prod μT))) =ᵐ[μT]
        fun t ↦ ∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s' := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      have hΦ_t_int : Integrable (Φ t) (μT.prod (μT.prod μT)) := by
        have hm1 : Measurable (fun q : ℝ × ℝ × ℝ ↦ K t q.1 q.2.1 q.2.2) :=
          ((hw₀_meas.comp ((measurable_const.sub measurable_fst).div_const T)).mul
            (hw₀_meas.comp ((measurable_snd.fst.sub measurable_snd.snd).div_const T))).mul
            (hg_meas.comp (((measurable_const (a := t)).prodMk measurable_fst).prodMk
              (measurable_snd.fst.prodMk measurable_snd.snd)))
        have hmS : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ t ∧ q.2.2 ≤ q.2.1} :=
          (measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_le measurable_snd.snd measurable_snd.fst)
        refine (integrable_const (M_w ^ 2 * C_g)).mono'
          ((hm1.aestronglyMeasurable.indicator hmS).congr
            (.of_forall fun q ↦ by simp [Φ, Set.indicator])) (.of_forall fun q ↦ ?_)
        dsimp only [Φ]; split_ifs
        · exact (Real.norm_eq_abs _).trans_le (hK_bd t q.1 q.2.1 q.2.2)
        · rw [norm_zero]; positivity
      dsimp only
      rw [integral_prod _ hΦ_t_int, intervalIntegral.integral_of_le ht.1.le]
      have hpt_s : (fun s ↦ ∫ q' : ℝ × ℝ, Φ t (s, q') ∂(μT.prod μT)) =
          (Set.Iic t).indicator (fun s ↦ ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s') := by
        ext s; by_cases hs : s ≤ t
        · rw [Set.indicator_of_mem hs]
          have hΦ_ts_int : Integrable (fun q' : ℝ × ℝ ↦ Φ t (s, q')) (μT.prod μT) := by
            refine (integrable_const (M_w ^ 2 * C_g)).mono'
              (((hg_t's' t s).aestronglyMeasurable.indicator
                (measurableSet_le measurable_snd measurable_fst)).congr
                (.of_forall fun q' ↦ by simp [Φ, Set.indicator, hs])) (.of_forall fun q' ↦ ?_)
            dsimp only [Φ]; split_ifs
            · exact (Real.norm_eq_abs _).trans_le (hK_bd t s q'.1 q'.2)
            · rw [norm_zero]; positivity
          rw [integral_prod _ hΦ_ts_int, intervalIntegral.integral_of_le hT.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ ?_
          simpa [Φ, hs] using hsub_t' t s t' ht'.1.le ht'.2
        · rw [Set.indicator_of_notMem hs]
          have h0 : (fun q' : ℝ × ℝ ↦ Φ t (s, q')) = fun _ ↦ 0 := by ext q'; simp [Φ, hs]
          rw [h0, integral_zero]
      have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
      rw [hpt_s, setIntegral_indicator measurableSet_Iic, hinter]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn]
    refine (integrable_const (M_w ^ 2 * C_g * T ^ 3)).mono'
      (hΦ_meas.integral_prod_right'.congr hcongr) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    calc |∫ s in (0 : ℝ)..t, ∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s'|
        ≤ ∫ s in (0 : ℝ)..t, |∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s'| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1.le
      _ ≤ ∫ _ in (0 : ℝ)..t, (M_w ^ 2 * C_g * T ^ 2) := by
          refine intervalIntegral.integral_mono_on ht.1.le (hint2 t ht.1.le).abs
            intervalIntegrable_const fun s _ ↦ ?_
          calc |∫ t' in (0 : ℝ)..T, ∫ s' in (0 : ℝ)..t', K t s t' s'|
              ≤ ∫ t' in (0 : ℝ)..T, |∫ s' in (0 : ℝ)..t', K t s t' s'| :=
                intervalIntegral.abs_integral_le_integral_abs hT.le
            _ ≤ ∫ _ in (0 : ℝ)..T, (M_w ^ 2 * C_g * T) :=
                intervalIntegral.integral_mono_on hT.le (hint3 t s).abs intervalIntegrable_const
                  fun t' ht' ↦ (hinner_bd t s t' ht'.1).trans (by have := ht'.2; gcongr)
            _ = M_w ^ 2 * C_g * T ^ 2 := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ = M_w ^ 2 * C_g * T ^ 2 * t := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ M_w ^ 2 * C_g * T ^ 2 * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = M_w ^ 2 * C_g * T ^ 3 := by ring
  exact ⟨hint4, hint3, hint2, hint1⟩

end WickAsymptotics

end Papers.arxiv_2605_10507
