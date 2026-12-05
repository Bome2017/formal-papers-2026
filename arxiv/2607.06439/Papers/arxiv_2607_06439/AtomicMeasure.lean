module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, Â. Macedo, "On a
   measure-theoretic reading of $\beta$-Gr\"uss-type inequalities", arXiv:2607.06439,
   https://arxiv.org/abs/2607.06439, DOI: https://doi.org/10.1007/s40324-026-00441-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.06439/README.md.
-/

public import Papers.arxiv_2607_06439.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Moments.Gruss
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Atomic Measure Representation of the Positive $\beta$-Integral

This module formalizes Section 3 of `beta_revised.tex`
(lines 677--740 and 930--971): the representation of the positive $\beta$-integral on $[a, b]$ as
Bochner integration against the finite purely atomic measure $\mu_\beta$, normalization to the
probability measure $P_\beta = (b - a)^{-1} \mu_\beta$, automatic measurability of every real
function on the countable grid $[a, b]_\beta$, and identification of the $\beta$-Chebyshev
functional $T_\beta(f, g)$ with the covariance $\mathrm{Cov}_{P_\beta}(f, g)$.

## Main declarations

- `Papers.«arxiv-2607.06439».BetaGrid.betaMeasure`: the finite purely atomic measure
  $\mu_\beta = \sum_{k=0}^\infty w_{b,k} \delta_{x_{b,k}} +
  \sum_{k=0}^\infty w_{a,k} \delta_{x_{a,k}}$.
- `Papers.«arxiv-2607.06439».BetaGrid.betaProbMeasure`: the normalized $\beta$-probability
  measure $P_\beta := (b - a)^{-1} \mu_\beta$.
- `Papers.«arxiv-2607.06439».BetaGrid.betaIntegral`: the $\beta$-integral
  $\int_a^b f(x)\,d_\beta x := \int f\,d\mu_\beta$.
- `Papers.«arxiv-2607.06439».BetaGrid.betaChebyshev`: the $\beta$-Chebyshev functional
  $T_\beta(f, g)$.
- `Papers.«arxiv-2607.06439».BetaGrid.betaChebyshev_eq_covariance`,
  `Papers.«arxiv-2607.06439».BetaGrid.betaChebyshev_self_eq_variance`:
  Proposition `prop:Tbeta-covariance` identifying $T_\beta(f, g) = \mathrm{Cov}_{P_\beta}(f, g)$
  and $T_\beta(f, f) = \mathrm{Var}_{P_\beta}(f)$.

## Source correspondence

Source file: `beta_revised.tex` (Section 3, lines 677--740,
Definition at lines 930--945, and Proposition `prop:Tbeta-covariance` at lines 947--971).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2607_06439

namespace BetaGrid

variable (G : BetaGrid)

/-- Right-orbit atomic measure $\sum_{k=0}^\infty w_{b,k} \delta_{\beta^k(b)}$. -/
noncomputable def rightMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (G.rightWeight k) • Measure.dirac (G.rightNode k)

/-- Left-orbit atomic measure $\sum_{k=0}^\infty w_{a,k} \delta_{\beta^k(a)}$. -/
noncomputable def leftMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (G.leftWeight k) • Measure.dirac (G.leftNode k)

/-- Finite purely atomic $\beta$-measure $\mu_\beta$ on $[a, b]_\beta$. -/
noncomputable def betaMeasure : Measure ℝ :=
  G.rightMeasure + G.leftMeasure

/-- Normalized $\beta$-probability measure $P_\beta = (b - a)^{-1} \mu_\beta$. -/
noncomputable def betaProbMeasure : Measure ℝ :=
  (ENNReal.ofReal (G.b - G.a))⁻¹ • G.betaMeasure

/-- The positive $\beta$-integral $\int_a^b f(x)\,d_\beta x = \int f\,d\mu_\beta$. -/
noncomputable def betaIntegral (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ∂G.betaMeasure

/-- The $\beta$-Chebyshev functional $T_\beta(f, g)$. -/
noncomputable def betaChebyshev (f g : ℝ → ℝ) : ℝ :=
  (1 / (G.b - G.a)) * G.betaIntegral (f * g) -
    ((1 / (G.b - G.a)) * G.betaIntegral f) * ((1 / (G.b - G.a)) * G.betaIntegral g)

theorem betaIntegral_def (f : ℝ → ℝ) : G.betaIntegral f = ∫ x, f x ∂G.betaMeasure := rfl

theorem betaChebyshev_def (f g : ℝ → ℝ) :
    G.betaChebyshev f g =
      (1 / (G.b - G.a)) * G.betaIntegral (f * g) -
        ((1 / (G.b - G.a)) * G.betaIntegral f) * ((1 / (G.b - G.a)) * G.betaIntegral g) := rfl

theorem rightMeasure_apply (s : Set ℝ) :
    G.rightMeasure s =
      ∑' k : ℕ, ENNReal.ofReal (G.rightWeight k) * Measure.dirac (G.rightNode k) s := by
  simp [rightMeasure, Measure.sum_apply_of_countable]

theorem leftMeasure_apply (s : Set ℝ) :
    G.leftMeasure s =
      ∑' k : ℕ, ENNReal.ofReal (G.leftWeight k) * Measure.dirac (G.leftNode k) s := by
  simp [leftMeasure, Measure.sum_apply_of_countable]

theorem betaMeasure_apply (s : Set ℝ) :
    G.betaMeasure s =
      (∑' k : ℕ, ENNReal.ofReal (G.rightWeight k) * Measure.dirac (G.rightNode k) s) +
        (∑' k : ℕ, ENNReal.ofReal (G.leftWeight k) * Measure.dirac (G.leftNode k) s) := by
  simp [betaMeasure, rightMeasure_apply, leftMeasure_apply]

theorem rightMeasure_univ : G.rightMeasure Set.univ = ENNReal.ofReal (G.b - G.s₀) := by
  rw [rightMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg G.rightWeight_nonneg G.summable_rightWeight,
    G.tsum_rightWeight]

theorem leftMeasure_univ : G.leftMeasure Set.univ = ENNReal.ofReal (G.s₀ - G.a) := by
  rw [leftMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg G.leftWeight_nonneg G.summable_leftWeight,
    G.tsum_leftWeight]

/-- Total mass identity $\mu_\beta(\mathbb{R}) = b - a$. -/
@[simp]
theorem betaMeasure_univ : G.betaMeasure Set.univ = ENNReal.ofReal (G.b - G.a) := by
  simp only [betaMeasure, add_apply, rightMeasure_univ, leftMeasure_univ]
  have h1 : 0 ≤ G.b - G.s₀ := sub_nonneg.mpr G.s₀_le_b
  have h2 : 0 ≤ G.s₀ - G.a := sub_nonneg.mpr G.a_le_s₀
  have hsplit : G.b - G.a = (G.b - G.s₀) + (G.s₀ - G.a) := by ring
  rw [hsplit, ENNReal.ofReal_add h1 h2]

/-- The measure $\mu_\beta$ is concentrated on $[a, b]_\beta$. -/
@[simp]
theorem betaMeasure_compl_gridSet : G.betaMeasure G.gridSetᶜ = 0 := by
  rw [betaMeasure_apply]
  have hr : ∀ k : ℕ, Measure.dirac (G.rightNode k) G.gridSetᶜ = 0 := fun k ↦ by
    rw [Measure.dirac_apply' _ G.measurableSet_gridSet.compl]
    simp [G.rightNode_mem_gridSet k]
  have hl : ∀ k : ℕ, Measure.dirac (G.leftNode k) G.gridSetᶜ = 0 := fun k ↦ by
    rw [Measure.dirac_apply' _ G.measurableSet_gridSet.compl]
    simp [G.leftNode_mem_gridSet k]
  simp [hr, hl]

/-- Total mass on the $\beta$-grid: $\mu_\beta([a, b]_\beta) = b - a$. -/
@[simp]
theorem betaMeasure_gridSet : G.betaMeasure G.gridSet = ENNReal.ofReal (G.b - G.a) := by
  have hcompl := measure_add_measure_compl (μ := G.betaMeasure) G.measurableSet_gridSet
  rw [G.betaMeasure_compl_gridSet, add_zero, G.betaMeasure_univ] at hcompl
  exact hcompl

/-- Real-valued total mass on the $\beta$-grid: $\mu_\beta([a, b]_\beta) = b - a$. -/
@[simp]
theorem betaMeasure_real_gridSet : G.betaMeasure.real G.gridSet = G.b - G.a := by
  rw [Measure.real, betaMeasure_gridSet, ENNReal.toReal_ofReal (sub_nonneg.mpr G.a_lt_b.le)]

/-- The fixed point $s_0$ has zero $\mu_\beta$-mass: $\mu_\beta(\{s_0\}) = 0$. -/
@[simp]
theorem betaMeasure_singleton_s₀ : G.betaMeasure {G.s₀} = 0 := by
  rw [betaMeasure_apply]
  have hr : ∀ k : ℕ,
      ENNReal.ofReal (G.rightWeight k) * Measure.dirac (G.rightNode k) {G.s₀} = 0 := by
    intro k
    by_cases hk : k ∈ G.rightActiveIdx
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [G.rightNode_ne_s₀_of_active hk]
    · have hle : G.rightWeight k ≤ 0 := not_lt.mp hk
      simp [ENNReal.ofReal_of_nonpos hle]
  have hl : ∀ k : ℕ,
      ENNReal.ofReal (G.leftWeight k) * Measure.dirac (G.leftNode k) {G.s₀} = 0 := by
    intro k
    by_cases hk : k ∈ G.leftActiveIdx
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [G.leftNode_ne_s₀_of_active hk]
    · have hle : G.leftWeight k ≤ 0 := not_lt.mp hk
      simp [ENNReal.ofReal_of_nonpos hle]
  rw [tsum_congr hr, tsum_congr hl]
  simp

instance isFiniteMeasure_betaMeasure : IsFiniteMeasure G.betaMeasure where
  measure_univ_lt_top := by
    rw [betaMeasure_univ]
    exact ENNReal.ofReal_lt_top

instance isProbabilityMeasure_betaProbMeasure : IsProbabilityMeasure G.betaProbMeasure where
  measure_univ := by
    have hpos : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
    have hne0 : ENNReal.ofReal (G.b - G.a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    simp only [betaProbMeasure, smul_apply, betaMeasure_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

/-- Every real-valued function on $\mathbb{R}$ is $\mu_\beta$-almost-everywhere measurable,
because $[a, b]_\beta$ is countable and carries all mass of $\mu_\beta$. -/
theorem aemeasurable_betaMeasure (f : ℝ → ℝ) : AEMeasurable f G.betaMeasure := by
  classical
  have hs_meas : Measurable (G.gridSet.indicator f) := by
    intro s hs
    have hpre : G.gridSet.indicator f ⁻¹' s =
        (if (0 : ℝ) ∈ s then G.gridSetᶜ else ∅) ∪ (G.gridSet ∩ f ⁻¹' s) := by
      ext x
      by_cases hx : x ∈ G.gridSet <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp [hx, h0]
    rw [hpre]
    split_ifs
    · exact G.measurableSet_gridSet.compl.union
        (G.measurableSet_of_subset_gridSet inter_subset_left)
    · exact MeasurableSet.empty.union
        (G.measurableSet_of_subset_gridSet inter_subset_left)
  refine ⟨G.gridSet.indicator f, hs_meas, ?_⟩
  rw [EventuallyEq, ae_iff]
  have hsub : {x | ¬f x = G.gridSet.indicator f x} ⊆ G.gridSetᶜ := by
    intro x hx hmem
    exact hx (indicator_of_mem hmem f).symm
  exact measure_mono_null hsub G.betaMeasure_compl_gridSet

theorem aestronglyMeasurable_betaMeasure (f : ℝ → ℝ) : AEStronglyMeasurable f G.betaMeasure :=
  (G.aemeasurable_betaMeasure f).aestronglyMeasurable

theorem aemeasurable_betaProbMeasure (f : ℝ → ℝ) : AEMeasurable f G.betaProbMeasure :=
  (G.aemeasurable_betaMeasure f).smul_measure _

theorem aestronglyMeasurable_betaProbMeasure (f : ℝ → ℝ) :
    AEStronglyMeasurable f G.betaProbMeasure :=
  (G.aemeasurable_betaProbMeasure f).aestronglyMeasurable

theorem integrable_rightMeasure_iff {f : ℝ → ℝ} :
    Integrable f G.rightMeasure ↔ Summable fun k ↦ G.rightWeight k * |f (G.rightNode k)| := by
  rw [rightMeasure, integrable_sum_measure_iff]
  have hall : ∀ k, Integrable f
      (ENNReal.ofReal (G.rightWeight k) • Measure.dirac (G.rightNode k)) := fun k ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [hall, implies_true, true_and, Real.norm_eq_abs, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (G.rightWeight_nonneg _), smul_eq_mul]

theorem integrable_leftMeasure_iff {f : ℝ → ℝ} :
    Integrable f G.leftMeasure ↔ Summable fun k ↦ G.leftWeight k * |f (G.leftNode k)| := by
  rw [leftMeasure, integrable_sum_measure_iff]
  have hall : ∀ k, Integrable f
      (ENNReal.ofReal (G.leftWeight k) • Measure.dirac (G.leftNode k)) := fun k ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [hall, implies_true, true_and, Real.norm_eq_abs, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (G.leftWeight_nonneg _), smul_eq_mul]

/-- Characterization of absolute $\beta$-integrability $f \in L^1(\mu_\beta)$ via summability
along the two atomic orbits. -/
theorem integrable_betaMeasure_iff {f : ℝ → ℝ} :
    Integrable f G.betaMeasure ↔
      Summable (fun k ↦ G.rightWeight k * |f (G.rightNode k)|) ∧
        Summable (fun k ↦ G.leftWeight k * |f (G.leftNode k)|) := by
  rw [betaMeasure, integrable_add_measure, integrable_rightMeasure_iff, integrable_leftMeasure_iff]

/-- Series evaluation of the positive $\beta$-integral for $f \in L^1(\mu_\beta)$. -/
theorem betaIntegral_eq_tsum {f : ℝ → ℝ} (hf : Integrable f G.betaMeasure) :
    G.betaIntegral f =
      (∑' k : ℕ, G.rightWeight k * f (G.rightNode k)) +
        (∑' k : ℕ, G.leftWeight k * f (G.leftNode k)) := by
  rw [betaMeasure, integrable_add_measure] at hf
  rw [betaIntegral_def, betaMeasure, integral_add_measure hf.1 hf.2]
  have hr : ∫ x, f x ∂G.rightMeasure = ∑' k : ℕ, G.rightWeight k * f (G.rightNode k) := by
    rw [rightMeasure, integral_sum_measure hf.1]
    refine tsum_congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (G.rightWeight_nonneg k), smul_eq_mul]
  have hl : ∫ x, f x ∂G.leftMeasure = ∑' k : ℕ, G.leftWeight k * f (G.leftNode k) := by
    rw [leftMeasure, integral_sum_measure hf.2]
    refine tsum_congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (G.leftWeight_nonneg k), smul_eq_mul]
  rw [hr, hl]

/-- Constant evaluation $\int_a^b c\,d_\beta x = c(b - a)$. -/
@[simp]
theorem betaIntegral_const (c : ℝ) : G.betaIntegral (fun _ ↦ c) = c * (G.b - G.a) := by
  rw [betaIntegral_def, integral_const, Measure.real, betaMeasure_univ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr G.a_lt_b.le), smul_eq_mul, mul_comm]

/-- Normalization identity $\int h\,dP_\beta = \frac{1}{b - a} \int_a^b h(x)\,d_\beta x$. -/
theorem integral_betaProbMeasure_eq (h : ℝ → ℝ) :
    ∫ x, h x ∂G.betaProbMeasure = (1 / (G.b - G.a)) * G.betaIntegral h := by
  have hpos : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  rw [betaProbMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le, smul_eq_mul, one_div, betaIntegral_def]

theorem integrable_betaProbMeasure_iff {f : ℝ → ℝ} :
    Integrable f G.betaProbMeasure ↔ Integrable f G.betaMeasure := by
  have hpos : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  have hne0 : ENNReal.ofReal (G.b - G.a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  constructor
  · intro hf
    have hsmul : ENNReal.ofReal (G.b - G.a) • G.betaProbMeasure = G.betaMeasure := by
      rw [betaProbMeasure, smul_smul, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
    rw [← hsmul]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  · intro hf
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr hne0)

/-- Proposition `prop:Tbeta-covariance` (first part): for every $f, g \in L^1(P_\beta)$ with
$f g \in L^1(P_\beta)$, the $\beta$-Chebyshev functional equals the covariance under $P_\beta$:
$T_\beta(f, g) = \mathrm{Cov}_{P_\beta}(f, g)$. -/
theorem betaChebyshev_eq_covariance {f g : ℝ → ℝ}
    (hf : Integrable f G.betaProbMeasure) (hg : Integrable g G.betaProbMeasure)
    (hfg : Integrable (f * g) G.betaProbMeasure) :
    G.betaChebyshev f g = cov[f, g; G.betaProbMeasure] := by
  rw [ProbabilityTheory.covariance_eq_sub_of_integrable_mul hf hg hfg,
    betaChebyshev_def, ← G.integral_betaProbMeasure_eq (f * g),
    ← G.integral_betaProbMeasure_eq f, ← G.integral_betaProbMeasure_eq g]

/-- Proposition `prop:Tbeta-covariance` (second part): for every $f \in L^2(P_\beta)$,
$T_\beta(f, f) = \mathrm{Var}_{P_\beta}(f)$. -/
theorem betaChebyshev_self_eq_variance {f : ℝ → ℝ} (hf : MemLp f 2 G.betaProbMeasure) :
    G.betaChebyshev f f = Var[f; G.betaProbMeasure] := by
  have hf1 : Integrable f G.betaProbMeasure := hf.integrable one_le_two
  have hff : Integrable (f * f) G.betaProbMeasure :=
    hf.integrable_sq.congr (.of_forall fun x ↦ sq (f x))
  rw [G.betaChebyshev_eq_covariance hf1 hf1 hff,
    ProbabilityTheory.covariance_self hf.aemeasurable]

end BetaGrid

end Papers.arxiv_2607_06439
