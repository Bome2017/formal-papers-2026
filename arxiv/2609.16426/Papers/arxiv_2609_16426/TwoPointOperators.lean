module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2609_16426.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Two-Point Probability Space $L^p(X_\theta, \mu_\theta)$ and Projection Operator

This module formalizes the two-point probability space $X_\theta = \{0, 1\}$ with measure
$\mu_\theta(\{0\}) = \theta$, $\mu_\theta(\{1\}) = 1 - \theta$ using Mathlib's
`MeasureTheory.Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ)` and lifts $I - \mathbb{E}_\theta$
to `twoPointSubAvgCLM`.

## Main declarations

- `Papers.arxiv_2609_16426.twoPointMeasure`, `Papers.arxiv_2609_16426.twoPointLpNorm`.
- `Papers.arxiv_2609_16426.twoPointToLp`, `Papers.arxiv_2609_16426.norm_twoPointToLp`.
- `Papers.arxiv_2609_16426.twoPointAvgLM`, `Papers.arxiv_2609_16426.twoPointSubAvgLM`,
  `Papers.arxiv_2609_16426.twoPointSubAvgCLM`,
  `Papers.arxiv_2609_16426.twoPointSubAvgOpNorm`.

## Source correspondence

- `main.tex` (Section 5, `sec:lower bound`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators ENNReal
open MeasureTheory

public section

/-- The probability measure $\mu_\theta$ on $X_\theta = \{0, 1\}$ (`Fin 2`) with
$\mu_\theta(\{0\}) = \theta$ and $\mu_\theta(\{1\}) = 1 - \theta$. -/
noncomputable def twoPointMeasure (θ : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal θ • Measure.dirac 0 + ENNReal.ofReal (1 - θ) • Measure.dirac 1

/-- The $L^p(X_\theta)$ norm $(\theta |f(0)|^p + (1 - \theta) |f(1)|^p)^{1/p}$. -/
noncomputable def twoPointLpNorm (θ p : ℝ) (f : Fin 2 → ℂ) : ℝ :=
  (θ * ‖f 0‖ ^ p + (1 - θ) * ‖f 1‖ ^ p) ^ (1 / p)

lemma twoPointLpNorm_def (θ p : ℝ) (f : Fin 2 → ℂ) :
    twoPointLpNorm θ p f = (θ * ‖f 0‖ ^ p + (1 - θ) * ‖f 1‖ ^ p) ^ (1 / p) := by
  rfl

lemma twoPointLpNorm_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : ℝ) (f : Fin 2 → ℂ) :
    0 ≤ twoPointLpNorm θ p f := by
  rw [twoPointLpNorm_def]
  exact Real.rpow_nonneg (add_nonneg (mul_nonneg hθ0 (Real.rpow_nonneg (norm_nonneg _) p))
    (mul_nonneg (sub_nonneg.mpr hθ1) (Real.rpow_nonneg (norm_nonneg _) p))) _

lemma twoPointLpNorm_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (p : ℝ) {f : Fin 2 → ℂ}
    (hf : f ≠ 0) : 0 < twoPointLpNorm θ p f := by
  rw [twoPointLpNorm_def]
  refine Real.rpow_pos_of_pos ?_ _
  rcases Function.ne_iff.mp hf with ⟨i, hi⟩
  fin_cases i
  · have ht0 : 0 < θ * ‖f 0‖ ^ p := mul_pos hθ0 (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) p)
    have ht1 : 0 ≤ (1 - θ) * ‖f 1‖ ^ p :=
      mul_nonneg (sub_nonneg.mpr hθ1.le) (Real.rpow_nonneg (norm_nonneg _) p)
    linarith
  · have ht0 : 0 ≤ θ * ‖f 0‖ ^ p := mul_nonneg hθ0.le (Real.rpow_nonneg (norm_nonneg _) p)
    have ht1 : 0 < (1 - θ) * ‖f 1‖ ^ p :=
      mul_pos (sub_pos.mpr hθ1) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) p)
    linarith

lemma isProbabilityMeasure_twoPointMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure θ) := by
  refine ⟨?_⟩
  rw [twoPointMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ 0), Measure.dirac_apply_of_mem (Set.mem_univ 1),
    mul_one, mul_one, ← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1), add_sub_cancel,
    ENNReal.ofReal_one]

lemma twoPointLp_ae_eq_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f g : Fin 2 → ℂ} :
    f =ᵐ[twoPointMeasure θ] g ↔ ∀ i, f i = g i := by
  constructor
  · intro h i
    by_contra hne
    have hpos : 0 < twoPointMeasure θ {i} := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [twoPointMeasure, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_singleton (0 : Fin 2)), mul_one]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hθ0) le_self_add
      · simp only [Fin.mk_one, Fin.isValue]
        rw [twoPointMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_singleton (1 : Fin 2)), mul_one]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hθ1)) le_add_self
    have hle : twoPointMeasure θ {i} ≤ twoPointMeasure θ {y | f y ≠ g y} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp h] at hle
    exact not_lt_of_ge hle hpos
  · exact Filter.Eventually.of_forall

lemma twoPointLp_memLp {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : ℝ) (f : Fin 2 → ℂ) :
    MemLp f (ENNReal.ofReal p) (twoPointMeasure θ) := by
  have _ : IsProbabilityMeasure (twoPointMeasure θ) :=
    isProbabilityMeasure_twoPointMeasure hθ0 hθ1
  refine MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (‖f 0‖ + ‖f 1‖) (Filter.Eventually.of_forall fun i ↦ ?_)
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg (f 1))
  · exact le_add_of_nonneg_left (norm_nonneg (f 0))

/-- Embeds `f : Fin 2 → ℂ` into Mathlib's `Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ)`. -/
noncomputable def twoPointToLp {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : ℝ) (f : Fin 2 → ℂ) :
    Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ) :=
  (twoPointLp_memLp hθ0 hθ1 p f).toLp f

lemma twoPointToLp_apply {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (p : ℝ) (f : Fin 2 → ℂ)
    (i : Fin 2) :
    (twoPointToLp hθ0.le hθ1.le p f : Fin 2 → ℂ) i = f i :=
  (twoPointLp_ae_eq_iff hθ0 hθ1).mp (MemLp.coeFn_toLp (twoPointLp_memLp hθ0.le hθ1.le p f)) i

lemma norm_twoPointToLp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {p : ℝ} (hp : 1 ≤ p)
    (f : Fin 2 → ℂ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖twoPointToLp hθ0.le hθ1.le p f‖ = twoPointLpNorm θ p f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [Lp.norm_def, twoPointLpNorm_def]
  have hae : eLpNorm ((twoPointToLp hθ0.le hθ1.le p f : Lp ℂ (ENNReal.ofReal p)
      (twoPointMeasure θ)) : Fin 2 → ℂ) (ENNReal.ofReal p) (twoPointMeasure θ) =
      eLpNorm f (ENNReal.ofReal p) (twoPointMeasure θ) :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (twoPointLp_memLp hθ0.le hθ1.le p f))
  rw [hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop
    (measurable_of_countable f).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ i : Fin 2, ‖f i‖ₑ ^ p ∂twoPointMeasure θ =
      ENNReal.ofReal (θ * ‖f 0‖ ^ p + (1 - θ) * ‖f 1‖ ^ p) := by
    rw [twoPointMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _),
      smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_add (mul_nonneg hθ0.le (Real.rpow_nonneg (norm_nonneg _) p))
        (mul_nonneg (sub_nonneg.mpr hθ1.le) (Real.rpow_nonneg (norm_nonneg _) p)),
      ENNReal.ofReal_mul hθ0.le, ENNReal.ofReal_mul (sub_nonneg.mpr hθ1.le),
      ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]

/-- Expectation operator $\mathbb{E}_\theta f = \theta f(0) + (1 - \theta) f(1)$ on
$X_\theta = \{0, 1\}$. -/
noncomputable def twoPointAvgLM (θ : ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun f _ := (θ : ℂ) * f 0 + ((1 - θ : ℝ) : ℂ) * f 1
  map_add' f g := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Operator $I - \mathbb{E}_\theta$ on $X_\theta = \{0, 1\}$. -/
noncomputable def twoPointSubAvgLM (θ : ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.id - twoPointAvgLM θ

@[simp]
lemma twoPointSubAvgLM_apply (θ : ℝ) (f : Fin 2 → ℂ) :
    twoPointSubAvgLM θ f 0 = ((1 - θ : ℝ) : ℂ) * (f 0 - f 1) ∧
      twoPointSubAvgLM θ f 1 = -((θ : ℂ) * (f 0 - f 1)) := by
  simp only [twoPointSubAvgLM, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply, twoPointAvgLM,
    LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sub, Complex.ofReal_one]
  constructor <;> ring

/-- Bounded linear operator $I - \mathbb{E}_\theta$ on `Lp ℂ (ENNReal.ofReal p)
(twoPointMeasure θ)`. -/
noncomputable def twoPointSubAvgCLM (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (p : ℝ)
    [hp : Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ) :=
  let hp_real : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  let C : ℝ := θ ^ (-1 / p) + (1 - θ) ^ (-1 / p)
  LinearMap.mkContinuous
    { toFun := fun f ↦ twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ fun i ↦ (f : Fin 2 → ℂ) i)
      map_add' := fun f g ↦ by
        have hfg : (fun i ↦ ((f + g : Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ)) :
            Fin 2 → ℂ) i) =
            (fun i ↦ (f : Fin 2 → ℂ) i) + (fun i ↦ (g : Fin 2 → ℂ) i) := by
          ext i
          exact (twoPointLp_ae_eq_iff hθ0 hθ1).mp (Lp.coeFn_add f g) i
        rw [hfg, (twoPointSubAvgLM θ).map_add]
        refine Lp.ext ((twoPointLp_ae_eq_iff hθ0 hθ1).mpr fun i ↦ ?_)
        have hadd := (twoPointLp_ae_eq_iff hθ0 hθ1).mp (Lp.coeFn_add
          (twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ fun i ↦ (f : Fin 2 → ℂ) i))
          (twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ fun i ↦ (g : Fin 2 → ℂ) i))) i
        rw [twoPointToLp_apply hθ0 hθ1, hadd]
        simp only [Pi.add_apply, twoPointToLp_apply hθ0 hθ1]
      map_smul' := fun c f ↦ by
        have hcf : (fun i ↦ ((c • f : Lp ℂ (ENNReal.ofReal p) (twoPointMeasure θ)) :
            Fin 2 → ℂ) i) = c • fun i ↦ (f : Fin 2 → ℂ) i := by
          ext i
          exact (twoPointLp_ae_eq_iff hθ0 hθ1).mp (Lp.coeFn_smul c f) i
        rw [hcf, (twoPointSubAvgLM θ).map_smul, RingHom.id_apply]
        refine Lp.ext ((twoPointLp_ae_eq_iff hθ0 hθ1).mpr fun i ↦ ?_)
        have hsmul := (twoPointLp_ae_eq_iff hθ0 hθ1).mp (Lp.coeFn_smul c
          (twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ fun i ↦ (f : Fin 2 → ℂ) i))) i
        rw [twoPointToLp_apply hθ0 hθ1, hsmul]
        simp only [Pi.smul_apply, twoPointToLp_apply hθ0 hθ1] }
    C
    fun f ↦ by
      let F : Fin 2 → ℂ := fun i ↦ (f : Fin 2 → ℂ) i
      have hF_norm : ‖f‖ = twoPointLpNorm θ p F := by
        have hf_eq : twoPointToLp hθ0.le hθ1.le p F = f := by
          refine Lp.ext ((twoPointLp_ae_eq_iff hθ0 hθ1).mpr fun i ↦ ?_)
          exact twoPointToLp_apply hθ0 hθ1 p F i
        rw [← hf_eq, norm_twoPointToLp hθ0 hθ1 hp_real]
      change ‖twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ F)‖ ≤ C * ‖f‖
      rw [hF_norm, norm_twoPointToLp hθ0 hθ1 hp_real]
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp_real
      have hsub0 : ‖F 0‖ ≤ θ ^ (-1 / p) * twoPointLpNorm θ p F := by
        have h1 : θ * ‖F 0‖ ^ p ≤ θ * ‖F 0‖ ^ p + (1 - θ) * ‖F 1‖ ^ p :=
          le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hθ1.le)
            (Real.rpow_nonneg (norm_nonneg _) p))
        have h2 : (θ * ‖F 0‖ ^ p) ^ (1 / p) ≤ twoPointLpNorm θ p F := by
          rw [twoPointLpNorm_def]
          exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
        rw [Real.mul_rpow hθ0.le (Real.rpow_nonneg (norm_nonneg _) p),
          one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', ← one_div] at h2
        calc ‖F 0‖ = θ ^ (-1 / p) * θ ^ (1 / p) * ‖F 0‖ := by
              rw [← Real.rpow_add hθ0, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ θ ^ (-1 / p) * twoPointLpNorm θ p F := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hsub1 : ‖F 1‖ ≤ (1 - θ) ^ (-1 / p) * twoPointLpNorm θ p F := by
        have h1 : (1 - θ) * ‖F 1‖ ^ p ≤ θ * ‖F 0‖ ^ p + (1 - θ) * ‖F 1‖ ^ p :=
          le_add_of_nonneg_left (mul_nonneg hθ0.le (Real.rpow_nonneg (norm_nonneg _) p))
        have h2 : ((1 - θ) * ‖F 1‖ ^ p) ^ (1 / p) ≤ twoPointLpNorm θ p F := by
          rw [twoPointLpNorm_def]
          exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
        rw [Real.mul_rpow (sub_nonneg.mpr hθ1.le) (Real.rpow_nonneg (norm_nonneg _) p),
          one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', ← one_div] at h2
        calc ‖F 1‖ = (1 - θ) ^ (-1 / p) * (1 - θ) ^ (1 / p) * ‖F 1‖ := by
              rw [← Real.rpow_add (sub_pos.mpr hθ1), neg_div, neg_add_cancel,
                Real.rpow_zero, one_mul]
          _ ≤ (1 - θ) ^ (-1 / p) * twoPointLpNorm θ p F := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hdiff : ‖F 0 - F 1‖ ≤ C * twoPointLpNorm θ p F := by
        calc ‖F 0 - F 1‖ ≤ ‖F 0‖ + ‖F 1‖ := norm_sub_le _ _
          _ ≤ θ ^ (-1 / p) * twoPointLpNorm θ p F + (1 - θ) ^ (-1 / p) * twoPointLpNorm θ p F :=
              add_le_add hsub0 hsub1
          _ = C * twoPointLpNorm θ p F := (add_mul _ _ _).symm
      rw [twoPointLpNorm_def, (twoPointSubAvgLM_apply θ F).1, (twoPointSubAvgLM_apply θ F).2,
        norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hθ1.le), Real.norm_of_nonneg hθ0.le]
      have hpow : θ * ((1 - θ) * ‖F 0 - F 1‖) ^ p + (1 - θ) * (θ * ‖F 0 - F 1‖) ^ p ≤
          ‖F 0 - F 1‖ ^ p := by
        rw [Real.mul_rpow (sub_nonneg.mpr hθ1.le) (norm_nonneg _),
          Real.mul_rpow hθ0.le (norm_nonneg _)]
        have hsum_coeff : θ * (1 - θ) ^ p + (1 - θ) * θ ^ p ≤ 1 := by
          have h1 : (1 - θ) ^ p ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr hθ1.le) (by linarith) hp0.le
          have h2 : θ ^ p ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le hp0.le
          nlinarith [hθ0.le, sub_nonneg.mpr hθ1.le]
        calc θ * ((1 - θ) ^ p * ‖F 0 - F 1‖ ^ p) + (1 - θ) * (θ ^ p * ‖F 0 - F 1‖ ^ p)
            = (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) * ‖F 0 - F 1‖ ^ p := by ring
          _ ≤ 1 * ‖F 0 - F 1‖ ^ p :=
              mul_le_mul_of_nonneg_right hsum_coeff (Real.rpow_nonneg (norm_nonneg _) p)
          _ = ‖F 0 - F 1‖ ^ p := one_mul _
      calc (θ * ((1 - θ) * ‖F 0 - F 1‖) ^ p + (1 - θ) * (θ * ‖F 0 - F 1‖) ^ p) ^ (1 / p)
          ≤ (‖F 0 - F 1‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
        _ = ‖F 0 - F 1‖ := by rw [one_div]; exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
        _ ≤ C * twoPointLpNorm θ p F := hdiff

/-- Operator norm of $I - \mathbb{E}_\theta$ on Mathlib's `Lp ℂ (ENNReal.ofReal p)
(twoPointMeasure θ)`. -/
noncomputable def twoPointSubAvgOpNorm (θ p : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 ≤ p) :
    ℝ :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  ‖twoPointSubAvgCLM θ hθ0 hθ1 p‖

lemma twoPointSubAvgOpNorm_nonneg (θ p : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 ≤ p) :
    0 ≤ twoPointSubAvgOpNorm θ p hθ0 hθ1 hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact norm_nonneg (twoPointSubAvgCLM θ hθ0 hθ1 p)

lemma le_twoPointSubAvgOpNorm_of_witness {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 ≤ p)
    {f : Fin 2 → ℂ} (hf : f ≠ 0) :
    twoPointLpNorm θ p (twoPointSubAvgLM θ f) / twoPointLpNorm θ p f ≤
      twoPointSubAvgOpNorm θ p hθ0 hθ1 hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hpos : 0 < twoPointLpNorm θ p f := twoPointLpNorm_pos hθ0 hθ1 p hf
  have happly : twoPointSubAvgCLM θ hθ0 hθ1 p (twoPointToLp hθ0.le hθ1.le p f) =
      twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ f) := by
    refine Lp.ext ((twoPointLp_ae_eq_iff hθ0 hθ1).mpr fun i ↦ ?_)
    have hfn : (fun j ↦ ((twoPointToLp hθ0.le hθ1.le p f : Lp ℂ (ENNReal.ofReal p)
        (twoPointMeasure θ)) : Fin 2 → ℂ) j) = f := funext (twoPointToLp_apply hθ0 hθ1 p f)
    change (twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ fun j ↦
        (twoPointToLp hθ0.le hθ1.le p f : Fin 2 → ℂ) j) : Fin 2 → ℂ) i =
      (twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ f) : Fin 2 → ℂ) i
    rw [hfn]
  rw [← norm_twoPointToLp hθ0 hθ1 hp (twoPointSubAvgLM θ f), ← norm_twoPointToLp hθ0 hθ1 hp f,
    ← happly]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm
      (twoPointSubAvgCLM θ hθ0 hθ1 p) (twoPointToLp hθ0.le hθ1.le p f))

lemma twoPointSubAvgOpNorm_le_of_bound {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 ≤ p)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Fin 2 → ℂ,
      twoPointLpNorm θ p (twoPointSubAvgLM θ f) ≤ C * twoPointLpNorm θ p f) :
    twoPointSubAvgOpNorm θ p hθ0 hθ1 hp ≤ C := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine ContinuousLinearMap.opNorm_le_bound (twoPointSubAvgCLM θ hθ0 hθ1 p) hC fun f ↦ ?_
  let F : Fin 2 → ℂ := fun i ↦ (f : Fin 2 → ℂ) i
  have hf_eq : twoPointToLp hθ0.le hθ1.le p F = f := by
    refine Lp.ext ((twoPointLp_ae_eq_iff hθ0 hθ1).mpr fun i ↦ ?_)
    exact twoPointToLp_apply hθ0 hθ1 p F i
  have happly : twoPointSubAvgCLM θ hθ0 hθ1 p f =
      twoPointToLp hθ0.le hθ1.le p (twoPointSubAvgLM θ F) := by
    rfl
  rw [happly, norm_twoPointToLp hθ0 hθ1 hp, ← hf_eq, norm_twoPointToLp hθ0 hθ1 hp]
  exact hbound F

end

end Papers.arxiv_2609_16426
