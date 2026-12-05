module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.Model
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! # Small-Degree Asymptotics of the Limiting Annealed Clustering Function

Formalizes the single-variable Laplace–Pareto integral (`single-integral`), boundedness
(`lem-annealed-bd-1`), and small-degree limit (`lem-annealed-small-a`) from Supplementary
Information Section II (`app:asymptotics`, lines 555–625 of
`draft_short.tex`) for the limiting annealed clustering function
`barC(a)` of Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`).

## Main declarations

* `single_integral_eq`: evaluation of the single-variable Laplace–Pareto integral
  (`single-integral`).
* `integrableOn_annealedClusteringLimit`, `annealedClusteringLimit_nonneg`,
  `annealedClusteringLimit_le_one`: integrability and `0 ≤ barC(a) ≤ 1` (`lem-annealed-bd-1`).
* `tendsto_annealedClusteringLimit_zero`, `annealedClusteringLimit_small_a_isLittleO`:
  small-degree limit `barC(a) = 1 + o(1)` as `a ↘ 0` (`lem-annealed-small-a`).

## Source correspondence

* Supplementary Information Section II (`app:asymptotics`), equations (561)–(624) in
  `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped Topology Asymptotics ENNReal
open MeasureTheory Real Set Filter

namespace Papers.arxiv_2603_13159

/-! ### Elementary Exponential and Power Integral Helpers -/

private lemma one_sub_exp_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

private lemma one_sub_exp_le_one (t : ℝ) : 1 - Real.exp (-t) ≤ 1 := by
  linarith [Real.exp_pos (-t)]

private lemma one_sub_exp_le_self (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  linarith [Real.add_one_le_exp (-t)]

private lemma integral_exp_neg_Ioc_zero {u : ℝ} (hu : 0 ≤ u) :
    ∫ y in Ioc (0 : ℝ) u, Real.exp (-y) = 1 - Real.exp (-u) := by
  rw [← intervalIntegral.integral_of_le hu]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    simpa only [Pi.neg_def, mul_neg_one, neg_neg] using ((hasDerivAt_neg x).exp).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 u)]
  simp only [neg_zero, Real.exp_zero]
  ring

private lemma lintegral_exp_neg_Ioi_lt_of {z : ℝ} (hz : 0 ≤ z) :
    (∫⁻ y in Ioi (0 : ℝ),
      Set.indicator (Iio z) (fun y ↦ ENNReal.ofReal (Real.exp (-y))) y) =
      ENNReal.ofReal (1 - Real.exp (-z)) := by
  have hset : (Ioi (0 : ℝ)) ∩ Iio z = Ioo (0 : ℝ) z := by
    ext y; simp [and_comm]
  rw [lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_of_all _ fun y ↦ (Real.exp_pos (-y)).le),
    integral_exp_neg_Ioc_zero hz]

private lemma lintegral_rpow_Ioi_of_lt {p c : ℝ} (hp : p < -1) (hc : 0 < c) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (x ^ p) = ENNReal.ofReal (-c ^ (p + 1) / (p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hc)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
      Real.rpow_nonneg (hc.trans hx).le _)),
    integral_Ioi_rpow_of_lt hp hc]

private lemma lintegral_gamma_rpow {α : ℝ} (hα1 : α < 1) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y) * y ^ (-α)) =
      ENNReal.ofReal (Real.Gamma (1 - α)) := by
  have hpos : 0 < 1 - α := by linarith
  have hint : IntegrableOn (fun y ↦ Real.exp (-y) * y ^ (-α)) (Ioi (0 : ℝ)) := by
    refine (Real.GammaIntegral_convergent hpos).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))),
    Real.Gamma_eq_integral hpos]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring_nf

/-- General Laplace–Pareto single integral: for `0 < α < 1` and `0 < c`,
`∫_0^∞ (1 - exp(-c x)) x^{-(α + 1)} dx = c^α Γ(1 - α) / α`. -/
private lemma integrableOn_and_integral_one_sub_exp_mul_rpow {α c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    IntegrableOn (fun x ↦ (1 - Real.exp (-(c * x))) * x ^ (-(α + 1))) (Ioi (0 : ℝ)) ∧
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(c * x))) * x ^ (-(α + 1)) =
        c ^ α * Real.Gamma (1 - α) / α := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    Set.indicator {q : ℝ × ℝ | q.2 < c * q.1}
      (fun q ↦ ENNReal.ofReal (Real.exp (-q.2) * q.1 ^ (-(α + 1)))) p
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_
      (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
    fun_prop
  have hlint_eq : (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - Real.exp (-(c * x))) * x ^ (-(α + 1)))) =
      ENNReal.ofReal (c ^ α * Real.Gamma (1 - α) / α) := by
    have h1 : (∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-(c * x))) * x ^ (-(α + 1)))) =
        ∫⁻ x, (∫⁻ y, F (x, y) ∂μ) ∂μ := by
      refine lintegral_congr_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_))
      dsimp only
      have hcx : 0 ≤ c * x := mul_nonneg hc.le hx.le
      have hxp : 0 ≤ x ^ (-(α + 1)) := Real.rpow_nonneg hx.le _
      rw [ENNReal.ofReal_mul (one_sub_exp_nonneg hcx), ← lintegral_exp_neg_Ioi_lt_of hcx,
        ← lintegral_mul_const _ (Measurable.indicator (by fun_prop) measurableSet_Iio)]
      refine lintegral_congr fun y ↦ ?_
      simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio]
      split_ifs
      · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      · simp
    rw [h1, lintegral_lintegral_swap hF_meas.aemeasurable]
    have h2 : (∫⁻ y, (∫⁻ x, F (x, y) ∂μ) ∂μ) =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) *
          ENNReal.ofReal ((c ^ α / α) * y ^ (-α)) := by
      refine lintegral_congr_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦ ?_))
      dsimp only
      have hset : (Ioi (0 : ℝ)) ∩ {x : ℝ | y < c * x} = Ioi (y / c) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, div_lt_iff₀ hc]
        constructor
        · rintro ⟨_, h⟩; linarith
        · intro h
          exact ⟨lt_trans (div_pos hy hc) ((div_lt_iff₀ hc).mpr (by linarith)), by linarith⟩
      have hinner : (∫⁻ x, F (x, y) ∂μ) =
          ENNReal.ofReal (Real.exp (-y)) *
            ∫⁻ x in Ioi (y / c), ENNReal.ofReal (x ^ (-(α + 1))) := by
        have hrew : (∫⁻ x, F (x, y) ∂μ) =
            ∫⁻ x in Ioi (0 : ℝ), Set.indicator {x : ℝ | y < c * x}
              (fun x ↦ ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (x ^ (-(α + 1)))) x := by
          refine lintegral_congr fun x ↦ ?_
          simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs
          · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          · rfl
        have hmeas_lt : MeasurableSet {x : ℝ | y < c * x} :=
          measurableSet_lt measurable_const (measurable_const.mul measurable_id)
        rw [hrew, lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt,
          Set.inter_comm, hset, lintegral_const_mul _ (by fun_prop)]
      rw [hinner, lintegral_rpow_Ioi_of_lt (by linarith) (div_pos hy hc)]
      congr 2
      have hpow : (y / c) ^ (-(α + 1) + 1) = c ^ α * y ^ (-α) := by
        have h1' : -(α + 1) + 1 = -α := by ring
        rw [h1', Real.div_rpow hy.le hc.le, Real.rpow_neg hy.le, Real.rpow_neg hc.le,
          div_inv_eq_mul, mul_comm]
      rw [hpow]
      have hden : -(α + 1) + 1 = -α := by ring
      rw [hden]
      field_simp [hα0.ne']
    rw [h2]
    have hc_nonneg : 0 ≤ c ^ α / α := div_nonneg (Real.rpow_nonneg hc.le _) hα0.le
    have h3 : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y)) *
        ENNReal.ofReal ((c ^ α / α) * y ^ (-α))) =
        ENNReal.ofReal (c ^ α / α) *
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-y) * y ^ (-α)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦ ?_))
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc_nonneg]
      congr 1; ring
    rw [h3, lintegral_gamma_rpow hα1, ← ENNReal.ofReal_mul hc_nonneg]
    congr 1; ring
  have hfin : HasFiniteIntegral (fun x ↦ (1 - Real.exp (-(c * x))) * x ^ (-(α + 1))) μ := by
    rw [hasFiniteIntegral_iff_ofReal
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
        mul_nonneg (one_sub_exp_nonneg (mul_nonneg hc.le hx.le)) (Real.rpow_nonneg hx.le _))),
      hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun x ↦ (1 - Real.exp (-(c * x))) * x ^ (-(α + 1))) (Ioi (0 : ℝ)) :=
    ⟨by fun_prop, hfin⟩
  refine ⟨hint, ?_⟩
  have hval := ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
      mul_nonneg (one_sub_exp_nonneg (mul_nonneg hc.le hx.le)) (Real.rpow_nonneg hx.le _)))
  rw [hlint_eq] at hval
  have hrhs : 0 ≤ c ^ α * Real.Gamma (1 - α) / α :=
    div_nonneg
      (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.Gamma_pos_of_pos (by linarith)).le) hα0.le
  have hlhs : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(c * x))) * x ^ (-(α + 1)) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (one_sub_exp_nonneg (mul_nonneg hc.le hx.le)) (Real.rpow_nonneg hx.le _)
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs hrhs).mp hval

/-! ### Single-Variable Integral (`single-integral`) and Boundedness (`lem-annealed-bd-1`) -/

/-- Evaluation of the single-variable Laplace–Pareto integral (eq. `single-integral`):
for `0 < α < 1` and `0 < a`,
`∫_0^∞ (1 - exp(-x a^{1/α} τ_α)) x^{-(α + 1)} dx = a / α`. -/
theorem single_integral_eq {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) * x ^ (-(α + 1)) =
      a / α := by
  let c : ℝ := a ^ (1 / α) * tauConst α
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos ha _) (tauConst_pos hα1)
  have heq : ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) * x ^ (-(α + 1)) =
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(c * x))) * x ^ (-(α + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp [c]; ring_nf
  rw [heq, (integrableOn_and_integral_one_sub_exp_mul_rpow hα0 hα1 hc).2]
  have hc_pow : c ^ α = a * (Real.Gamma (1 - α))⁻¹ := by
    dsimp [c]
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (tauConst_pos hα1).le,
      ← Real.rpow_mul ha.le, one_div_mul_cancel hα0.ne', Real.rpow_one,
      tauConst_rpow_alpha hα0 hα1]
  rw [hc_pow]
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hα0.ne', hG]

/-- One-dimensional Laplace–Pareto integrand `(1 - exp(-c x)) x^{-(α + 1)}`. -/
@[expose] noncomputable def singleFactor (α c x : ℝ) : ℝ :=
  (1 - Real.exp (-(c * x))) * x ^ (-(α + 1))

theorem singleFactor_def (α c : ℝ) :
    singleFactor α c = fun x ↦ (1 - Real.exp (-(c * x))) * x ^ (-(α + 1)) := rfl

@[simp]
theorem singleFactor_apply (α c x : ℝ) :
    singleFactor α c x = (1 - Real.exp (-(c * x))) * x ^ (-(α + 1)) := rfl

/-- Nonnegativity of `singleFactor α c x` for `0 ≤ c` and `0 ≤ x`. -/
lemma singleFactor_nonneg {α c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ singleFactor α c x :=
  mul_nonneg (one_sub_exp_nonneg (mul_nonneg hc hx)) (Real.rpow_nonneg hx _)

/-- Integrability of `singleFactor α c` on `(0, ∞)` for `0 < α < 1` and `0 < c`. -/
lemma integrableOn_singleFactor {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    IntegrableOn (singleFactor α c) (Ioi (0 : ℝ)) :=
  (integrableOn_and_integral_one_sub_exp_mul_rpow hα0 hα1 hc).1

/-- Value of `∫_0^∞ singleFactor α c x dx` for `0 < α < 1` and `0 < c`. -/
lemma integral_singleFactor {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), singleFactor α c x = c ^ α * Real.Gamma (1 - α) / α :=
  (integrableOn_and_integral_one_sub_exp_mul_rpow hα0 hα1 hc).2

private lemma integral_singleFactor_scale {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), singleFactor α (a ^ (1 / α) * tauConst α) x = a / α := by
  have heq : ∫ x in Ioi (0 : ℝ), singleFactor α (a ^ (1 / α) * tauConst α) x =
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) * x ^ (-(α + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [singleFactor_apply]; ring_nf
  rw [heq, single_integral_eq hα0 hα1 ha]

/-- Two-dimensional integrand defining `annealedClusteringLimit α a`. -/
@[expose] noncomputable def limitIntegrand (α a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - Real.exp (-(p.1 * a ^ (1 / α) * tauConst α))) *
    (1 - Real.exp (-(p.2 * a ^ (1 / α) * tauConst α))) *
    (1 - Real.exp (-(p.1 * p.2))) *
    (p.1 * p.2) ^ (-(α + 1))

theorem limitIntegrand_def (α a : ℝ) :
    limitIntegrand α a = fun p : ℝ × ℝ ↦
      (1 - Real.exp (-(p.1 * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(p.2 * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(p.1 * p.2))) *
        (p.1 * p.2) ^ (-(α + 1)) := rfl

@[simp]
theorem limitIntegrand_apply (α a : ℝ) (p : ℝ × ℝ) :
    limitIntegrand α a p =
      (1 - Real.exp (-(p.1 * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(p.2 * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(p.1 * p.2))) *
        (p.1 * p.2) ^ (-(α + 1)) := rfl

private lemma limitIntegrand_eq_singleFactor {α a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitIntegrand α a (x, y) =
      singleFactor α (a ^ (1 / α) * tauConst α) x *
        singleFactor α (a ^ (1 / α) * tauConst α) y *
        (1 - Real.exp (-(x * y))) := by
  simp only [limitIntegrand_apply, singleFactor_apply]
  rw [Real.mul_rpow hx hy]
  ring_nf

/-- Nonnegativity of `limitIntegrand α a (x, y)` on `[0, ∞) × [0, ∞)`. -/
lemma limitIntegrand_nonneg {α a x y : ℝ} (ha : 0 ≤ a) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ limitIntegrand α a (x, y) := by
  rw [limitIntegrand_eq_singleFactor hx hy]
  have hc : 0 ≤ a ^ (1 / α) * tauConst α :=
    mul_nonneg (Real.rpow_nonneg ha _) (tauConst_pos hα1).le
  exact mul_nonneg (mul_nonneg (singleFactor_nonneg hc hx) (singleFactor_nonneg hc hy))
    (one_sub_exp_nonneg (mul_nonneg hx hy))

private lemma limitIntegrand_le_prod {α a x y : ℝ} (ha : 0 ≤ a) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    limitIntegrand α a (x, y) ≤
      singleFactor α (a ^ (1 / α) * tauConst α) x *
        singleFactor α (a ^ (1 / α) * tauConst α) y := by
  rw [limitIntegrand_eq_singleFactor hx hy]
  have hc : 0 ≤ a ^ (1 / α) * tauConst α :=
    mul_nonneg (Real.rpow_nonneg ha _) (tauConst_pos hα1).le
  have hprod : 0 ≤ singleFactor α (a ^ (1 / α) * tauConst α) x *
      singleFactor α (a ^ (1 / α) * tauConst α) y :=
    mul_nonneg (singleFactor_nonneg hc hx) (singleFactor_nonneg hc hy)
  calc singleFactor α (a ^ (1 / α) * tauConst α) x *
        singleFactor α (a ^ (1 / α) * tauConst α) y * (1 - Real.exp (-(x * y)))
      ≤ singleFactor α (a ^ (1 / α) * tauConst α) x *
          singleFactor α (a ^ (1 / α) * tauConst α) y * 1 :=
        mul_le_mul_of_nonneg_left (one_sub_exp_le_one _) hprod
    _ = _ := mul_one _

/-- Product integrability of `(x, y) ↦ f x * g y` on `s ×ˢ t`. -/
lemma integrableOn_mul_prod {f g : ℝ → ℝ} {s t : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g t) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s ×ˢ t) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.mul_prod hg

/-- Fubini theorem for `Set.prod` on `ℝ × ℝ` with respect to `volume`. -/
lemma setIntegral_prod_volume {f : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hf : IntegrableOn f (s ×ˢ t)) :
    ∫ p : ℝ × ℝ in s ×ˢ t, f p = ∫ x in s, ∫ y in t, f (x, y) := by
  have hf' : IntegrableOn f (s ×ˢ t) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, setIntegral_prod f hf']

private lemma integrableOn_prod_singleFactor_scale {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      singleFactor α (a ^ (1 / α) * tauConst α) p.1 *
        singleFactor α (a ^ (1 / α) * tauConst α) p.2)
      ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
  have hc : 0 < a ^ (1 / α) * tauConst α :=
    mul_pos (Real.rpow_pos_of_pos ha _) (tauConst_pos hα1)
  exact integrableOn_mul_prod (integrableOn_singleFactor hα0 hα1 hc)
    (integrableOn_singleFactor hα0 hα1 hc)

/-- Product integrability of the two-dimensional integrand defining `annealedClusteringLimit`
on `(0, ∞) × (0, ∞)` for `0 < α < 1` and `0 < a`. -/
theorem integrableOn_annealedClusteringLimit {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 < a) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (1 - Real.exp (-(p.1 * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(p.2 * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(p.1 * p.2))) *
        (p.1 * p.2) ^ (-(α + 1)))
      ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
  refine (integrableOn_prod_singleFactor_scale hα0 hα1 ha).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    (ae_of_all _ fun p hp ↦ ?_)
  rcases hp with ⟨hx, hy⟩
  change ‖limitIntegrand α a (p.1, p.2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (limitIntegrand_nonneg ha.le hα1 hx.le hy.le)]
  exact limitIntegrand_le_prod ha.le hα1 hx.le hy.le

private lemma integral_prod_singleFactor_scale {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)),
      singleFactor α (a ^ (1 / α) * tauConst α) p.1 *
        singleFactor α (a ^ (1 / α) * tauConst α) p.2 =
      (a / α) ^ 2 := by
  rw [setIntegral_prod_volume (integrableOn_prod_singleFactor_scale hα0 hα1 ha)]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, integral_singleFactor_scale hα0 hα1 ha]
  ring

/-- Nonnegativity of `annealedClusteringLimit α a` for `0 < α < 1` and `0 < a`. -/
theorem annealedClusteringLimit_nonneg {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    0 ≤ annealedClusteringLimit α a := by
  rw [annealedClusteringLimit_def,
    ← setIntegral_prod_volume (integrableOn_annealedClusteringLimit hα0 hα1 ha)]
  refine mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  refine setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
  exact limitIntegrand_nonneg ha.le hα1 hp.1.le hp.2.le

/-- Upper bound `barC(a) ≤ 1` for all `a > 0` (`lem-annealed-bd-1`). -/
theorem annealedClusteringLimit_le_one {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    annealedClusteringLimit α a ≤ 1 := by
  rw [annealedClusteringLimit_def,
    ← setIntegral_prod_volume (integrableOn_annealedClusteringLimit hα0 hα1 ha)]
  have hle : (∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), limitIntegrand α a p) ≤
      (a / α) ^ 2 := by
    rw [← integral_prod_singleFactor_scale hα0 hα1 ha]
    refine setIntegral_mono_on (integrableOn_annealedClusteringLimit hα0 hα1 ha)
      (integrableOn_prod_singleFactor_scale hα0 hα1 ha)
      (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
    exact limitIntegrand_le_prod ha.le hα1 hp.1.le hp.2.le
  calc (α ^ 2 / a ^ 2) *
        ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), limitIntegrand α a p
      ≤ (α ^ 2 / a ^ 2) * (a / α) ^ 2 :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = 1 := by field_simp [hα0.ne', ha.ne']

/-! ### Small-`a` Asymptotics (`lem-annealed-small-a`) -/

/-- Evaluation of `∫_0^b x^p dx = b^{p + 1} / (p + 1)` for `0 < b` and `-1 < p`. -/
lemma integral_rpow_Ioc_zero {b p : ℝ} (hb : 0 < b) (hp : -1 < p) :
    ∫ x in Ioc (0 : ℝ) b, x ^ p = b ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl hp)]
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [Real.zero_rpow hp1, sub_zero]

/-- Integrability of `x ↦ x^p` on `(0, b]` for `-1 < p`. -/
lemma integrableOn_rpow_Ioc_zero {p : ℝ} (b : ℝ) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p) (Ioc (0 : ℝ) b) :=
  (intervalIntegral.intervalIntegrable_rpow' hp).1

private lemma setIntegral_nonneg_le_union_three {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ} {A B C : Set E}
    (hf_int : IntegrableOn f (A ∪ B ∪ C) μ) (hf_nn : ∀ x ∈ A ∪ B ∪ C, 0 ≤ f x)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    ∫ x in A ∪ B ∪ C, f x ∂μ ≤ (∫ x in A, f x ∂μ) + (∫ x in B, f x ∂μ) + (∫ x in C, f x ∂μ) := by
  have h1 : A ∪ B ∪ C = (A ∪ B) ∪ (C \ (A ∪ B)) := (Set.union_sdiff_self).symm
  have h2 : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  have hintAB : IntegrableOn f (A ∪ B) μ := hf_int.mono_set Set.subset_union_left
  have hintC : IntegrableOn f C μ := hf_int.mono_set Set.subset_union_right
  have hintA : IntegrableOn f A μ := hintAB.mono_set Set.subset_union_left
  have hintB : IntegrableOn f B μ := hintAB.mono_set Set.subset_union_right
  rw [h1, setIntegral_union disjoint_sdiff_self_right (hC.diff (hA.union hB))
      hintAB (hintC.mono_set Set.sdiff_subset),
    h2, setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
      hintA (hintB.mono_set Set.sdiff_subset)]
  have hle1 : ∫ x in B \ A, f x ∂μ ≤ ∫ x in B, f x ∂μ :=
    setIntegral_mono_set hintB
      ((ae_restrict_iff' hB).mpr (ae_of_all _ fun x hx ↦ hf_nn x (Or.inl (Or.inr hx))))
      (ae_of_all _ fun _ hx ↦ hx.1)
  have hle2 : ∫ x in C \ (A ∪ B), f x ∂μ ≤ ∫ x in C, f x ∂μ :=
    setIntegral_mono_set hintC
      ((ae_restrict_iff' hC).mpr (ae_of_all _ fun x hx ↦ hf_nn x (Or.inr hx)))
      (ae_of_all _ fun _ hx ↦ hx.1)
  have hAB' : A ∪ (B \ A) = A ∪ B := Set.union_sdiff_self
  rw [hAB']
  linarith

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun a : ℝ ↦ a ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun a : ℝ ↦ a ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_exp_neg_rpow_neg_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun a : ℝ ↦ Real.exp (-(a ^ (-q)))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ ↦ a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun u : ℝ ↦ u ^ q) atTop atTop := tendsto_rpow_atTop hq
  have h3 : Tendsto (fun a : ℝ ↦ a ^ (-q)) (𝓝[>] 0) atTop := by
    refine (h2.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [Function.comp_apply]
    rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le]
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h3)

private lemma annealedClusteringLimit_lower_bound_small_a {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 < a) :
    1 - (2 * (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) +
      Real.exp (-(a ^ (-(1 / α))))) ≤ annealedClusteringLimit α a := by
  let c : ℝ := a ^ (1 / α) * tauConst α
  let ε : ℝ := 1 / (2 * α)
  let R : ℝ := a ^ (-ε)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos ha0 _) (tauConst_pos hα1)
  have hR : 0 < R := Real.rpow_pos_of_pos ha0 _
  let rem : ℝ × ℝ → ℝ := fun p ↦
    singleFactor α c p.1 * singleFactor α c p.2 * Real.exp (-(p.1 * p.2))
  have hrem_nn : ∀ p ∈ (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), 0 ≤ rem p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact mul_nonneg (mul_nonneg (singleFactor_nonneg hc.le hx.le)
      (singleFactor_nonneg hc.le hy.le)) (Real.exp_pos _).le
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ singleFactor α c p.1 * singleFactor α c p.2)
      ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) :=
    integrableOn_mul_prod (integrableOn_singleFactor hα0 hα1 hc)
      (integrableOn_singleFactor hα0 hα1 hc)
  have hint_rem : IntegrableOn rem ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
    have haesm : AEStronglyMeasurable rem (volume.restrict ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)))) := by
      dsimp [rem, singleFactor]; fun_prop
    refine hint_prod.mono' haesm ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hrem_nn p hp)]
    have hprod : 0 ≤ singleFactor α c p.1 * singleFactor α c p.2 :=
      mul_nonneg (singleFactor_nonneg hc.le hp.1.le) (singleFactor_nonneg hc.le hp.2.le)
    calc singleFactor α c p.1 * singleFactor α c p.2 * Real.exp (-(p.1 * p.2))
        ≤ singleFactor α c p.1 * singleFactor α c p.2 * 1 :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.1.le hp.2.le))) hprod
      _ = _ := mul_one _
  have hsplit_eq : (∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), limitIntegrand α a p) =
      (a / α) ^ 2 - ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), rem p := by
    rw [← integral_prod_singleFactor_scale hα0 hα1 ha0,
      ← integral_sub hint_prod hint_rem]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hlim := limitIntegrand_eq_singleFactor (α := α) (a := a) hp.1.le hp.2.le
    change limitIntegrand α a (p.1, p.2) =
      singleFactor α c p.1 * singleFactor α c p.2 - rem p
    rw [hlim]
    dsimp [rem, c]
    ring
  let A : Set (ℝ × ℝ) := (Ioc (0 : ℝ) R) ×ˢ (Ioi (0 : ℝ))
  let B : Set (ℝ × ℝ) := (Ioi (0 : ℝ)) ×ˢ (Ioc (0 : ℝ) R)
  let C : Set (ℝ × ℝ) := (Ioi R) ×ˢ (Ioi R)
  have hunion : A ∪ B ∪ C = (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp only [A, B, C, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ((⟨⟨hx0, _⟩, hy0⟩ | ⟨hx0, ⟨hy0, _⟩⟩) | ⟨hxR, hyR⟩)
      · exact ⟨hx0, hy0⟩
      · exact ⟨hx0, hy0⟩
      · exact ⟨hR.trans hxR, hR.trans hyR⟩
    · rintro ⟨hx0, hy0⟩
      by_cases hxR : x ≤ R
      · exact Or.inl (Or.inl ⟨⟨hx0, hxR⟩, hy0⟩)
      · by_cases hyR : y ≤ R
        · exact Or.inl (Or.inr ⟨hx0, ⟨hy0, hyR⟩⟩)
        · exact Or.inr ⟨not_le.mp hxR, not_le.mp hyR⟩
  have hrem_union : (∫ p in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), rem p) ≤
      (∫ p in A, rem p) + (∫ p in B, rem p) + (∫ p in C, rem p) := by
    have hint_u : IntegrableOn rem (A ∪ B ∪ C) := by rwa [hunion]
    have hnn_u : ∀ p ∈ A ∪ B ∪ C, 0 ≤ rem p := fun p hp ↦ hrem_nn p (hunion ▸ hp)
    rw [← hunion]
    exact setIntegral_nonneg_le_union_three hint_u hnn_u
      (measurableSet_Ioc.prod measurableSet_Ioi)
      (measurableSet_Ioi.prod measurableSet_Ioc)
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have h1α : 0 < 1 - α := by linarith
  have hA_bound : (∫ p in A, rem p) ≤ (c * (R ^ (1 - α) / (1 - α))) * (a / α) := by
    have hintA : IntegrableOn rem A :=
      hint_rem.mono_set (hunion ▸ Set.subset_union_left.trans Set.subset_union_left)
    have hint_domA : IntegrableOn (fun p : ℝ × ℝ ↦ (c * p.1 ^ (-α)) * singleFactor α c p.2) A :=
      integrableOn_mul_prod ((integrableOn_rpow_Ioc_zero R (by linarith)).const_mul c)
        (integrableOn_singleFactor hα0 hα1 hc)
    calc (∫ p in A, rem p)
        ≤ ∫ p in A, (c * p.1 ^ (-α)) * singleFactor α c p.2 := by
          refine setIntegral_mono_on hintA hint_domA (measurableSet_Ioc.prod measurableSet_Ioi)
            fun p hp ↦ ?_
          rcases hp with ⟨⟨hx0, _⟩, hy0⟩
          have hsf : singleFactor α c p.1 ≤ c * p.1 ^ (-α) := by
            dsimp [singleFactor]
            calc (1 - Real.exp (-(c * p.1))) * p.1 ^ (-(α + 1))
                ≤ (c * p.1) * p.1 ^ (-(α + 1)) :=
                  mul_le_mul_of_nonneg_right (one_sub_exp_le_self _) (Real.rpow_nonneg hx0.le _)
              _ = c * (p.1 ^ (1 : ℝ) * p.1 ^ (-(α + 1))) := by rw [Real.rpow_one]; ring
              _ = c * p.1 ^ (1 + -(α + 1)) := by rw [← Real.rpow_add hx0]
              _ = c * p.1 ^ (-α) := by congr 2; ring
          have hexp : Real.exp (-(p.1 * p.2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx0.le hy0.le))
          have hprod_nn : 0 ≤ singleFactor α c p.1 * singleFactor α c p.2 :=
            mul_nonneg (singleFactor_nonneg hc.le hx0.le) (singleFactor_nonneg hc.le hy0.le)
          calc singleFactor α c p.1 * singleFactor α c p.2 * Real.exp (-(p.1 * p.2))
              ≤ singleFactor α c p.1 * singleFactor α c p.2 * 1 :=
                mul_le_mul_of_nonneg_left hexp hprod_nn
            _ = singleFactor α c p.1 * singleFactor α c p.2 := mul_one _
            _ ≤ (c * p.1 ^ (-α)) * singleFactor α c p.2 :=
                mul_le_mul_of_nonneg_right hsf (singleFactor_nonneg hc.le hy0.le)
      _ = (c * (R ^ (1 - α) / (1 - α))) * (a / α) := by
          change (∫ p in (Ioc (0 : ℝ) R) ×ˢ (Ioi (0 : ℝ)),
              (c * p.1 ^ (-α)) * singleFactor α c p.2) = _
          rw [setIntegral_prod_volume hint_domA]
          simp_rw [integral_const_mul]
          rw [integral_mul_const, integral_const_mul, integral_singleFactor_scale hα0 hα1 ha0,
            integral_rpow_Ioc_zero hR (by linarith)]
          have hpow : -α + 1 = 1 - α := by ring
          rw [hpow]
  have hB_eq_A : (∫ p in B, rem p) = ∫ p in A, rem p := by
    have hintB : IntegrableOn rem B :=
      hint_rem.mono_set (hunion ▸ Set.subset_union_right.trans Set.subset_union_left)
    have hintA : IntegrableOn rem A :=
      hint_rem.mono_set (hunion ▸ Set.subset_union_left.trans Set.subset_union_left)
    dsimp [A, B]
    rw [setIntegral_prod_volume hintB, setIntegral_prod_volume hintA,
      integral_integral_swap (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp [rem]; ring_nf
  have hB_bound : (∫ p in B, rem p) ≤ (c * (R ^ (1 - α) / (1 - α))) * (a / α) :=
    hB_eq_A ▸ hA_bound
  have hC_bound : (∫ p in C, rem p) ≤ Real.exp (-(a ^ (-(1 / α)))) * (a / α) ^ 2 := by
    have hCsub : C ⊆ (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)) :=
      hunion ▸ Set.subset_union_right
    have hintC : IntegrableOn rem C := hint_rem.mono_set hCsub
    have hint_domC : IntegrableOn
        (fun p : ℝ × ℝ ↦
          Real.exp (-(a ^ (-(1 / α)))) * (singleFactor α c p.1 * singleFactor α c p.2))
        C :=
      (hint_prod.mono_set hCsub).const_mul _
    calc (∫ p in C, rem p)
        ≤ ∫ p in C,
            Real.exp (-(a ^ (-(1 / α)))) * (singleFactor α c p.1 * singleFactor α c p.2) := by
          refine setIntegral_mono_on hintC hint_domC (measurableSet_Ioi.prod measurableSet_Ioi)
            fun p hp ↦ ?_
          rcases hp with ⟨hxR, hyR⟩
          have hx0 : 0 < p.1 := hR.trans hxR
          have hy0 : 0 < p.2 := hR.trans hyR
          have hRR : a ^ (-(1 / α)) = R * R := by
            dsimp [R, ε]
            rw [← Real.rpow_add ha0]
            congr 1; ring
          have hxy : a ^ (-(1 / α)) ≤ p.1 * p.2 := by
            rw [hRR]
            exact mul_le_mul hxR.le hyR.le hR.le hx0.le
          have hprod_nn : 0 ≤ singleFactor α c p.1 * singleFactor α c p.2 :=
            mul_nonneg (singleFactor_nonneg hc.le hx0.le) (singleFactor_nonneg hc.le hy0.le)
          calc singleFactor α c p.1 * singleFactor α c p.2 * Real.exp (-(p.1 * p.2))
              ≤ singleFactor α c p.1 * singleFactor α c p.2 * Real.exp (-(a ^ (-(1 / α)))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) hprod_nn
            _ = Real.exp (-(a ^ (-(1 / α)))) * (singleFactor α c p.1 * singleFactor α c p.2) :=
                mul_comm _ _
      _ ≤ ∫ p in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)),
            Real.exp (-(a ^ (-(1 / α)))) * (singleFactor α c p.1 * singleFactor α c p.2) := by
          refine setIntegral_mono_set (hint_prod.const_mul _)
            ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
              (ae_of_all _ fun p hp ↦ mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (singleFactor_nonneg hc.le hp.1.le)
                  (singleFactor_nonneg hc.le hp.2.le))))
            (ae_of_all _ fun _ hp ↦ hCsub hp)
      _ = Real.exp (-(a ^ (-(1 / α)))) * (a / α) ^ 2 := by
          rw [integral_const_mul, integral_prod_singleFactor_scale hα0 hα1 ha0]
  have hAB_simp : (α ^ 2 / a ^ 2) * ((c * (R ^ (1 - α) / (1 - α))) * (a / α)) =
      (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) := by
    have hpow : a ^ (1 / α) * R ^ (1 - α) = a * a ^ ((1 - α) / (2 * α)) := by
      dsimp [R, ε]
      rw [← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
      have hexp_eq : 1 / α + -(1 / (2 * α)) * (1 - α) = 1 + (1 - α) / (2 * α) := by
        field_simp [hα0.ne']; ring
      rw [hexp_eq, Real.rpow_add ha0, Real.rpow_one]
    dsimp [c]
    calc (α ^ 2 / a ^ 2) * ((a ^ (1 / α) * tauConst α * (R ^ (1 - α) / (1 - α))) * (a / α))
        = (α * tauConst α / (a * (1 - α))) * (a ^ (1 / α) * R ^ (1 - α)) := by
          field_simp [hα0.ne', ha0.ne', h1α.ne']
      _ = (α * tauConst α / (a * (1 - α))) * (a * a ^ ((1 - α) / (2 * α))) := by rw [hpow]
      _ = (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) := by
          field_simp [ha0.ne', h1α.ne']
  rw [annealedClusteringLimit_def,
    ← setIntegral_prod_volume (integrableOn_annealedClusteringLimit hα0 hα1 ha0)]
  change 1 - (2 * (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) +
      Real.exp (-(a ^ (-(1 / α))))) ≤
    (α ^ 2 / a ^ 2) * ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), limitIntegrand α a p
  rw [hsplit_eq, mul_sub]
  have hmain : (α ^ 2 / a ^ 2) * (a / α) ^ 2 = 1 := by field_simp [hα0.ne', ha0.ne']
  rw [hmain]
  have hrem_scaled : (α ^ 2 / a ^ 2) *
      (∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), rem p) ≤
      2 * (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) +
        Real.exp (-(a ^ (-(1 / α)))) := by
    have hC_simp : (α ^ 2 / a ^ 2) * (Real.exp (-(a ^ (-(1 / α)))) * (a / α) ^ 2) =
        Real.exp (-(a ^ (-(1 / α)))) := by field_simp [hα0.ne', ha0.ne']
    calc (α ^ 2 / a ^ 2) * (∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), rem p)
        ≤ (α ^ 2 / a ^ 2) *
            ((c * (R ^ (1 - α) / (1 - α))) * (a / α) +
              (c * (R ^ (1 - α) / (1 - α))) * (a / α) +
              Real.exp (-(a ^ (-(1 / α)))) * (a / α) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
          linarith
      _ = 2 * ((α ^ 2 / a ^ 2) * ((c * (R ^ (1 - α) / (1 - α))) * (a / α))) +
            (α ^ 2 / a ^ 2) * (Real.exp (-(a ^ (-(1 / α)))) * (a / α) ^ 2) := by ring
      _ = 2 * (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) +
            Real.exp (-(a ^ (-(1 / α)))) := by rw [hAB_simp, hC_simp]; ring
  linarith

/-- Small-degree limit `barC(a) → 1` as `a ↘ 0` (`lem-annealed-small-a`). -/
theorem tendsto_annealedClusteringLimit_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (annealedClusteringLimit α) (𝓝[>] 0) (𝓝 1) := by
  have hp : 0 < (1 - α) / (2 * α) := div_pos (by linarith) (by positivity)
  have hq : 0 < 1 / α := div_pos zero_lt_one hα0
  have hlow : Tendsto (fun a : ℝ ↦
      1 - (2 * (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) +
        Real.exp (-(a ^ (-(1 / α)))))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun a : ℝ ↦
        2 * (α * tauConst α / (1 - α)) * a ^ ((1 - α) / (2 * α)) +
          Real.exp (-(a ^ (-(1 / α))))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_rpow_pos_nhdsGT_zero hp).const_mul
        (2 * (α * tauConst α / (1 - α)))).add (tendsto_exp_neg_rpow_neg_nhdsGT_zero hq)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact annealedClusteringLimit_lower_bound_small_a hα0 hα1 ha
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact annealedClusteringLimit_le_one hα0 hα1 ha

/-- Little-o formulation `barC(a) - 1 = o(1)` as `a ↘ 0` (`lem-annealed-small-a`). -/
theorem annealedClusteringLimit_small_a_isLittleO {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun a ↦ annealedClusteringLimit α a - 1) =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by simp)]
  simpa using tendsto_sub_nhds_zero_iff.mpr (tendsto_annealedClusteringLimit_zero hα0 hα1)

end Papers.arxiv_2603_13159
