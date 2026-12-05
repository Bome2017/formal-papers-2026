module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Qi Zhang, "Revisiting Positive Exponent
   power weighted Stein-Weiss inequalities in $L^1$", arXiv:2610.11048,
   https://arxiv.org/abs/2610.11048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Preliminaries for $L^1$ Power-Weighted Stein--Weiss Inequalities

This module develops foundational measure-theoretic and analytic infrastructure for
power-weighted $L^1$ Stein--Weiss inequalities for Riesz potentials $\mathcal{I}_\lambda$:

1. **Test functions and Riesz potentials (`IsSmoothCompactSupp`, `rieszPotentialReal`)**:
   closure under linear and continuous-linear maps, integrability, continuity, and Hahn--Banach
   transfer of $\mathcal{I}_\lambda$.
2. **Power-weighted $L^q$ seminorms (`powerWeightedLpNorm`)**: monotonicity, dilation scaling on
   dyadic annuli, positivity and finiteness on the unit annulus, Minkowski triangle inequalities,
   radial power integral bounds on balls, annuli, and exterior complements, and null-set pullback
   under radial inversion `x ↦ c / ‖x‖`.

## Main declarations

* `Papers.arxiv_2610_11048.IsSmoothCompactSupp`, `Papers.arxiv_2610_11048.rieszPotentialReal`,
  `Papers.arxiv_2610_11048.integrable_norm_sub_rpow_smul`,
  `Papers.arxiv_2610_11048.continuous_rieszPotentialReal`
* `Papers.arxiv_2610_11048.powerWeightedLpNorm`,
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_add_le`,
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_finset_sum_le`,
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_annulus_of_homogeneous`,
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_annulus_one_pos_and_lt_top`
* `Papers.arxiv_2610_11048.setLIntegral_norm_rpow_annulus_le`,
  `Papers.arxiv_2610_11048.setLIntegral_norm_rpow_ball`,
  `Papers.arxiv_2610_11048.setLIntegral_norm_rpow_compl_ball`,
  `Papers.arxiv_2610_11048.ae_div_norm_mem_null`

## Source correspondence

* Source: `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`, Wen Qi Zhang).
* Introduction Riesz potential convention: `Papers.arxiv_2610_11048.rieszPotentialReal`.
* Section 2 & Lemma `asymptotic_L^q` scaling:
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_annulus_of_homogeneous`,
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_annulus_one_pos_and_lt_top`,
  `Papers.arxiv_2610_11048.setLIntegral_norm_rpow_annulus_le`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory TauCeti
open scoped ContDiff Distributions ENNReal Topology

namespace Papers.arxiv_2610_11048

/-! ### Section 1: Smooth Compactly Supported Functions and Riesz Potentials -/

section SmoothCompactSupp

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Predicate characterizing smooth compactly supported maps `f : EuclideanSpace ℝ (Fin n) → E`
(i.e., `f ∈ C^∞_c(ℝ^n, E)`). -/
def IsSmoothCompactSupp (f : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Characterization of `IsSmoothCompactSupp`. -/
theorem isSmoothCompactSupp_iff {f : EuclideanSpace ℝ (Fin n) → E} :
    IsSmoothCompactSupp f ↔ ContDiff ℝ ∞ f ∧ HasCompactSupport f := Iff.rfl

/-- Smoothness extracted from `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.contDiff {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : ContDiff ℝ ∞ f := hf.1

/-- Compact support extracted from `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.hasCompactSupport {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : HasCompactSupport f := hf.2

/-- Any smooth compactly supported map is continuous. -/
@[fun_prop]
theorem IsSmoothCompactSupp.continuous {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : Continuous f := hf.1.continuous

/-- Any smooth compactly supported map is strongly a.e. measurable for Lebesgue volume. -/
@[fun_prop]
theorem IsSmoothCompactSupp.aestronglyMeasurable {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : AEStronglyMeasurable f volume :=
  hf.continuous.aestronglyMeasurable

/-- The zero function is smooth and compactly supported. -/
@[simp]
theorem isSmoothCompactSupp_zero :
    IsSmoothCompactSupp (0 : EuclideanSpace ℝ (Fin n) → E) :=
  ⟨contDiff_zero_fun, HasCompactSupport.zero⟩

/-- Negation preserves `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.neg {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : IsSmoothCompactSupp (-f) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- Pointwise sums preserve `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.add {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (hg : IsSmoothCompactSupp g) :
    IsSmoothCompactSupp (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Pointwise differences preserve `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.sub {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (hg : IsSmoothCompactSupp g) :
    IsSmoothCompactSupp (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Scalar multiples preserve `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.smul (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : IsSmoothCompactSupp (c • f) :=
  ⟨hf.1.const_smul c, hf.2.comp_left (smul_zero c)⟩

/-- Post-composition with a continuous linear map preserves `IsSmoothCompactSupp`. -/
theorem IsSmoothCompactSupp.comp_clm {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (L : E →L[ℝ] F) :
    IsSmoothCompactSupp (fun x ↦ L (f x)) :=
  ⟨L.contDiff.comp hf.1, hf.2.comp_left L.map_zero⟩

/-- Any smooth compactly supported map is Bochner integrable with respect to Lebesgue volume. -/
theorem IsSmoothCompactSupp.integrable {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : Integrable f volume :=
  hf.continuous.integrable_of_hasCompactSupport hf.2

/-- Any smooth compactly supported map has topological support contained in a positive-radius
open ball centered at the origin. -/
theorem IsSmoothCompactSupp.exists_tsupport_subset_ball {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) :
    ∃ r : ℝ, 0 < r ∧ tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
  obtain ⟨r, hr⟩ := hf.2.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  exact ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1),
    hr.trans (Metric.ball_subset_ball (le_max_left r 1))⟩

/-- Any smooth compactly supported map induces a Mathlib `TestFunction` on `⊤`. -/
noncomputable def IsSmoothCompactSupp.toTestFunction {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) :
    TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) E ⊤ :=
  ⟨f, hf.1, hf.2, Set.subset_univ _⟩

/-- Coercion of `IsSmoothCompactSupp.toTestFunction` recovers the underlying function. -/
@[simp]
theorem IsSmoothCompactSupp.coe_toTestFunction {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) : ⇑hf.toTestFunction = f := rfl

/-- Weighted integrability of `x ↦ ‖x‖ ^ s • f x` when `-n < s`. -/
theorem IsSmoothCompactSupp.integrable_norm_rpow_smul {s : ℝ} (hs : -(n : ℝ) < s)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s • f x) volume := by
  obtain ⟨r, _, hr⟩ := hf.exists_tsupport_subset_ball
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hf.2
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s := by
    simpa [finrank_euclideanSpace_fin] using hs
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ C * ‖x‖ ^ s)
      (Metric.ball 0 r) volume :=
    (TauCeti.integrableOn_norm_rpow_ball hs').const_mul C
  have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s • f x) ⊆
      Metric.ball 0 r :=
    (Function.support_smul_subset_right _ f).trans ((subset_tsupport f).trans hr)
  refine (integrableOn_iff_integrable_of_support_subset hsub).mp ?_
  exact hint_ball.mono'
    ((measurable_norm.pow_const s).aestronglyMeasurable.smul hf.aestronglyMeasurable).restrict
    (ae_of_all _ fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (norm_nonneg _) _))

end SmoothCompactSupp

section RieszPotential

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Riesz potential of order `λ` on `ℝ^n`:
`\mathcal{I}_λ f(x) = ∫ y, ‖x - y‖ ^ (λ - n) • f y`. -/
noncomputable def rieszPotentialReal (n : ℕ) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) : E :=
  ∫ y : EuclideanSpace ℝ (Fin n), (‖x - y‖ ^ (lam - (n : ℝ))) • f y

/-- Definitional expansion of `rieszPotentialReal`. -/
theorem rieszPotentialReal_def (n : ℕ) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal n lam f x =
      ∫ y : EuclideanSpace ℝ (Fin n), (‖x - y‖ ^ (lam - (n : ℝ))) • f y := rfl

/-- The Riesz potential of the zero function is zero. -/
@[simp]
theorem rieszPotentialReal_zero (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal n lam (0 : EuclideanSpace ℝ (Fin n) → E) x = 0 := by
  simp [rieszPotentialReal_def]

/-- The Riesz potential commutes with negation. -/
@[simp]
theorem rieszPotentialReal_neg (n : ℕ) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal n lam (-f) x = -rieszPotentialReal n lam f x := by
  simp [rieszPotentialReal_def, integral_neg]

/-- The Riesz potential commutes with scalar multiplication. -/
@[simp]
theorem rieszPotentialReal_smul (n : ℕ) (lam c : ℝ) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal n lam (c • f) x = c • rieszPotentialReal n lam f x := by
  simp only [rieszPotentialReal_def, Pi.smul_apply, smul_comm _ c]
  exact integral_smul c _

/-- The Riesz kernel integrand `y ↦ ‖x - y‖ ^ (λ - n) • f y` is integrable for every
`f ∈ C^∞_c(ℝ^n, E)` whenever `0 < λ`. -/
theorem integrable_norm_sub_rpow_smul {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖x - y‖ ^ (lam - (n : ℝ))) • f y) volume := by
  obtain ⟨r, _, hr⟩ := hf.exists_tsupport_subset_ball
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hf.2
  have hsub : Function.support
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖x - y‖ ^ (lam - (n : ℝ))) • f y) ⊆
      Metric.ball x (r + ‖x‖) := by
    intro y hy
    have hfy : y ∈ tsupport f := subset_tsupport f fun h0 ↦ hy (by simp [h0])
    have hyr : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hfy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ < r + ‖x‖ := by linarith
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < lam - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hint_ball : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ C * ‖x - y‖ ^ (lam - (n : ℝ)))
      (Metric.ball x (r + ‖x‖)) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball hs x).const_mul C
  refine (integrableOn_iff_integrable_of_support_subset hsub).mp ?_
  exact hint_ball.mono'
    (((measurable_const.sub measurable_id).norm.pow_const _).aestronglyMeasurable.smul
      hf.aestronglyMeasurable).restrict
    (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC y) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Additivity of `rieszPotentialReal` on `C^∞_c(ℝ^n, E)` whenever `0 < λ`. -/
theorem rieszPotentialReal_add {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (hg : IsSmoothCompactSupp g)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal n lam (f + g) x =
      rieszPotentialReal n lam f x + rieszPotentialReal n lam g x := by
  simp only [rieszPotentialReal_def, Pi.add_apply, smul_add]
  exact integral_add (integrable_norm_sub_rpow_smul hlam hf x)
    (integrable_norm_sub_rpow_smul hlam hg x)

/-- Linearity of `rieszPotentialReal` under subtraction on `C^∞_c(ℝ^n, E)` for `0 < λ`. -/
theorem rieszPotentialReal_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : IsSmoothCompactSupp f) (hg : IsSmoothCompactSupp g)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal n lam (f - g) x =
      rieszPotentialReal n lam f x - rieszPotentialReal n lam g x := by
  rw [sub_eq_add_neg, rieszPotentialReal_add hlam hf hg.neg, rieszPotentialReal_neg,
    ← sub_eq_add_neg]

/-- Continuous `ℝ`-linear maps commute with `rieszPotentialReal` on `C^∞_c(ℝ^n, E)` when `0 < λ`
and `E, F` are Banach spaces. -/
theorem ContinuousLinearMap.map_rieszPotentialReal {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (x : EuclideanSpace ℝ (Fin n)) :
    L (rieszPotentialReal n lam f x) = rieszPotentialReal n lam (fun y ↦ L (f y)) x := by
  rw [rieszPotentialReal_def, rieszPotentialReal_def,
    ← L.integral_comp_comm (integrable_norm_sub_rpow_smul hlam hf x)]
  simp_rw [L.map_smul]

/-- For `0 < λ` and `f ∈ C^∞_c(ℝ^n, E)`, the Riesz potential `rieszPotentialReal n lam f` is
globally continuous. -/
theorem continuous_rieszPotentialReal {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    Continuous (rieszPotentialReal n lam f) := by
  obtain ⟨r, _, hr⟩ := hf.exists_tsupport_subset_ball
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hf.2
  have heq : rieszPotentialReal n lam f =
      fun x ↦ ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ (lam - (n : ℝ)) • f (x - z) := by
    ext x
    rw [rieszPotentialReal_def,
      ← integral_sub_left_eq_self (fun y ↦ ‖x - y‖ ^ (lam - (n : ℝ)) • f y) volume x]
    simp only [sub_sub_cancel]
  rw [heq, continuous_iff_continuousAt]
  intro x₀
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < lam - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball 0 (r + ‖x₀‖ + 1)).indicator (fun z ↦ C * ‖z‖ ^ (lam - (n : ℝ)))
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (TauCeti.integrableOn_norm_rpow_ball hs).const_mul C
  refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (measurable_norm.pow_const _).aestronglyMeasurable.smul
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hz : x - z ∈ tsupport f
    · have hzx : ‖x - z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hz
      have hx0 : ‖x‖ < ‖x₀‖ + 1 := by
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by simp
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
          _ < ‖x₀‖ + 1 := by
            linarith [show ‖x - x₀‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hx]
      have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + ‖x₀‖ + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖z‖ = ‖x - (x - z)‖ := by simp
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          _ < (‖x₀‖ + 1) + r := add_lt_add hx0 hzx
          _ = r + ‖x₀‖ + 1 := by ring
      dsimp only [bound]
      rw [Set.indicator_of_mem hz_mem, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC (x - z)) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hfz : f (x - z) = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [hfz, norm_zero, mul_zero]
      dsimp only [bound]
      exact Set.indicator_nonneg (fun w _ ↦ mul_nonneg (le_trans (norm_nonneg _) (hC w))
        (Real.rpow_nonneg (norm_nonneg _) _)) _
  · filter_upwards with z
    exact ((hf.continuous.comp (continuous_id.sub continuous_const)).const_smul
      (‖z‖ ^ (lam - (n : ℝ)))).continuousAt

/-- For `0 < λ` and `f ∈ C^∞_c(ℝ^n, E)`, the Riesz potential `rieszPotentialReal n lam f` is
strongly a.e. measurable with respect to Lebesgue volume. -/
theorem aestronglyMeasurable_rieszPotentialReal {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    AEStronglyMeasurable (rieszPotentialReal n lam f) volume :=
  (continuous_rieszPotentialReal hlam hf).aestronglyMeasurable

end RieszPotential

/-! ### Section 2: Power-Weighted $L^q$ Norms, Radial Integrals, and Scaling -/

section PowerWeightedLpNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Power-weighted `L^q` seminorm on a subset `s ⊆ ℝ^n`:
`powerWeightedLpNorm q b g s = (∫⁻ x in s, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) ^ q⁻¹`. -/
noncomputable def powerWeightedLpNorm {n : ℕ} (q b : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → E) (s : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (∫⁻ x in s, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) ^ q⁻¹

/-- Definitional expansion of `powerWeightedLpNorm`. -/
theorem powerWeightedLpNorm_def {n : ℕ} (q b : ℝ) (g : EuclideanSpace ℝ (Fin n) → E)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    powerWeightedLpNorm q b g s = (∫⁻ x in s, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) ^ q⁻¹ := rfl

/-- The power-weighted `L^q` seminorm of the zero function vanishes for `0 < q`. -/
@[simp]
theorem powerWeightedLpNorm_zero {n : ℕ} {q : ℝ} (hq : 0 < q) (b : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    powerWeightedLpNorm q b (0 : EuclideanSpace ℝ (Fin n) → E) s = 0 := by
  simp [powerWeightedLpNorm_def, ENNReal.zero_rpow_of_pos hq,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

/-- The power-weighted `L^q` seminorm over the empty set vanishes for `0 < q`. -/
@[simp]
theorem powerWeightedLpNorm_empty {n : ℕ} {q : ℝ} (hq : 0 < q) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → E) :
    powerWeightedLpNorm q b g ∅ = 0 := by
  simp [powerWeightedLpNorm_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

/-- Set monotonicity of `powerWeightedLpNorm` for `0 < q`. -/
theorem powerWeightedLpNorm_mono_set {n : ℕ} {q : ℝ} (hq : 0 < q) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → E) {s t : Set (EuclideanSpace ℝ (Fin n))} (hst : s ⊆ t) :
    powerWeightedLpNorm q b g s ≤ powerWeightedLpNorm q b g t :=
  ENNReal.rpow_le_rpow (lintegral_mono_set hst) (inv_nonneg.mpr hq.le)

/-- Pointwise a.e. norm monotonicity of `powerWeightedLpNorm` for `0 < q`. -/
theorem powerWeightedLpNorm_mono_ae {n : ℕ} {q : ℝ} (hq : 0 < q) (b : ℝ)
    {g₁ : EuclideanSpace ℝ (Fin n) → E} {g₂ : EuclideanSpace ℝ (Fin n) → F}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (hle : ∀ᵐ x ∂volume.restrict s, ‖g₁ x‖ ≤ ‖g₂ x‖) :
    powerWeightedLpNorm q b g₁ s ≤ powerWeightedLpNorm q b g₂ s := by
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hle.mono fun x hx ↦ ?_)) (inv_nonneg.mpr hq.le)
  gcongr
  simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx

/-- Congruence of `powerWeightedLpNorm` under a.e. pointwise norm equality on `s`. -/
theorem powerWeightedLpNorm_congr_ae {n : ℕ} (q b : ℝ)
    {g₁ : EuclideanSpace ℝ (Fin n) → E} {g₂ : EuclideanSpace ℝ (Fin n) → F}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (heq : ∀ᵐ x ∂volume.restrict s, ‖g₁ x‖ = ‖g₂ x‖) :
    powerWeightedLpNorm q b g₁ s = powerWeightedLpNorm q b g₂ s := by
  rw [powerWeightedLpNorm_def, powerWeightedLpNorm_def]
  congr 1
  refine lintegral_congr_ae (heq.mono fun x hx ↦ ?_)
  dsimp only
  rw [show ‖g₁ x‖ₑ = ‖g₂ x‖ₑ by simpa only [← ofReal_norm] using congrArg ENNReal.ofReal hx]

/-- Congruence of `powerWeightedLpNorm` under a.e. equality of integration domains. -/
theorem powerWeightedLpNorm_congr_set_ae {n : ℕ} (q b : ℝ) (g : EuclideanSpace ℝ (Fin n) → E)
    {s t : Set (EuclideanSpace ℝ (Fin n))} (hst : s =ᵐ[volume] t) :
    powerWeightedLpNorm q b g s = powerWeightedLpNorm q b g t := by
  rw [powerWeightedLpNorm_def, powerWeightedLpNorm_def, Measure.restrict_congr_set hst]

/-- Positive homogeneity of `powerWeightedLpNorm` under real scalar multiplication for `0 < q`. -/
theorem powerWeightedLpNorm_smul {n : ℕ} {q : ℝ} (hq : 0 < q) (b c : ℝ)
    [NormedSpace ℝ E] (g : EuclideanSpace ℝ (Fin n) → E)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    powerWeightedLpNorm q b (c • g) s = ENNReal.ofReal |c| * powerWeightedLpNorm q b g s := by
  rw [powerWeightedLpNorm_def, powerWeightedLpNorm_def]
  have hterm : ∀ x, ‖x‖ₑ ^ b * ‖(c • g) x‖ₑ ^ q =
      ENNReal.ofReal |c| ^ q * (‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) := fun x ↦ by
    rw [Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    ring
  simp_rw [hterm]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

/-- Contractive continuous `ℝ`-linear maps do not increase `powerWeightedLpNorm` for `0 < q`. -/
theorem powerWeightedLpNorm_comp_clm_le {n : ℕ} {q : ℝ} (hq : 0 < q) (b : ℝ)
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (g : EuclideanSpace ℝ (Fin n) → E) (s : Set (EuclideanSpace ℝ (Fin n))) :
    powerWeightedLpNorm q b (fun x ↦ L (g x)) s ≤ powerWeightedLpNorm q b g s :=
  powerWeightedLpNorm_mono_ae hq b (ae_of_all _ fun x ↦
    (L.le_opNorm (g x)).trans (mul_le_of_le_one_left (norm_nonneg _) hL))

private lemma enorm_rpow_div_rpow (a : ℝ≥0∞) (b : ℝ) {q : ℝ} (hq : 0 < q) :
    (a ^ (b / q)) ^ q = a ^ b := by
  rw [← ENNReal.rpow_mul, div_mul_cancel₀ b hq.ne']

/-- Minkowski triangle inequality for `powerWeightedLpNorm` on `s` when `1 ≤ q`. -/
theorem powerWeightedLpNorm_add_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (b : ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → E} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hg₁ : AEStronglyMeasurable g₁ (volume.restrict s))
    (hg₂ : AEStronglyMeasurable g₂ (volume.restrict s)) :
    powerWeightedLpNorm q b (g₁ + g₂) s ≤
      powerWeightedLpNorm q b g₁ s + powerWeightedLpNorm q b g₂ s := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ‖x‖ₑ ^ (b / q)
  have hw : Measurable w := measurable_eNorm.pow_const (b / q)
  have hm₁ : AEMeasurable (fun x ↦ w x * ‖g₁ x‖ₑ) (volume.restrict s) :=
    hw.aemeasurable.mul hg₁.eNorm
  have hm₂ : AEMeasurable (fun x ↦ w x * ‖g₂ x‖ₑ) (volume.restrict s) :=
    hw.aemeasurable.mul hg₂.eNorm
  have hrewrite : ∀ (g : EuclideanSpace ℝ (Fin n) → E),
      powerWeightedLpNorm q b g s = (∫⁻ x in s, (w x * ‖g x‖ₑ) ^ q) ^ (1 / q) := fun g ↦ by
    rw [powerWeightedLpNorm_def, one_div]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, enorm_rpow_div_rpow _ b hq0]
  rw [hrewrite (g₁ + g₂), hrewrite g₁, hrewrite g₂]
  have hpoint : ∫⁻ x in s, (w x * ‖(g₁ + g₂) x‖ₑ) ^ q ≤
      ∫⁻ x in s, ((fun x ↦ w x * ‖g₁ x‖ₑ) + (fun x ↦ w x * ‖g₂ x‖ₑ)) x ^ q := by
    refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hq0.le
    calc w x * ‖g₁ x + g₂ x‖ₑ
        ≤ w x * (‖g₁ x‖ₑ + ‖g₂ x‖ₑ) := by gcongr; exact eNorm_add_le _ _
      _ = w x * ‖g₁ x‖ₑ + w x * ‖g₂ x‖ₑ := mul_add _ _ _
  calc (∫⁻ x in s, (w x * ‖(g₁ + g₂) x‖ₑ) ^ q) ^ (1 / q)
      ≤ (∫⁻ x in s, ((fun x ↦ w x * ‖g₁ x‖ₑ) +
          (fun x ↦ w x * ‖g₂ x‖ₑ)) x ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hpoint (by positivity)
    _ ≤ (∫⁻ x in s, (w x * ‖g₁ x‖ₑ) ^ q) ^ (1 / q) +
          (∫⁻ x in s, (w x * ‖g₂ x‖ₑ) ^ q) ^ (1 / q) :=
        ENNReal.lintegral_Lp_add_le hm₁ hm₂ hq

/-- Minkowski triangle inequality for differences in `powerWeightedLpNorm` when `1 ≤ q`. -/
theorem powerWeightedLpNorm_sub_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (b : ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → E} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hg₁ : AEStronglyMeasurable g₁ (volume.restrict s))
    (hg₂ : AEStronglyMeasurable g₂ (volume.restrict s)) :
    powerWeightedLpNorm q b (g₁ - g₂) s ≤
      powerWeightedLpNorm q b g₁ s + powerWeightedLpNorm q b g₂ s := by
  have hsub : powerWeightedLpNorm q b (g₁ - g₂) s = powerWeightedLpNorm q b (g₁ + (-g₂)) s := by
    rw [sub_eq_add_neg]
  have hneg : powerWeightedLpNorm q b (-g₂) s = powerWeightedLpNorm q b g₂ s :=
    powerWeightedLpNorm_congr_ae q b (g₁ := -g₂) (g₂ := g₂) (ae_of_all _ fun x ↦ by simp)
  rw [hsub, ← hneg]
  exact powerWeightedLpNorm_add_le hq b hg₁ hg₂.neg

/-- Minkowski triangle inequality for finite sums in `powerWeightedLpNorm` when `1 ≤ q`. -/
theorem powerWeightedLpNorm_finset_sum_le {n : ℕ} {ι : Type*} (u : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    (b : ℝ) {g : ι → EuclideanSpace ℝ (Fin n) → E} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hg : ∀ i ∈ u, AEStronglyMeasurable (g i) (volume.restrict s)) :
    powerWeightedLpNorm q b (fun x ↦ ∑ i ∈ u, g i x) s ≤
      ∑ i ∈ u, powerWeightedLpNorm q b (g i) s := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (powerWeightedLpNorm_zero (E := E) hq0 b s).le
  | insert j u hj ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert j u, g i x) = g j + fun x ↦ ∑ i ∈ u, g i x := by
      ext x; exact Finset.sum_insert hj
    have hgm : AEStronglyMeasurable (fun x ↦ ∑ i ∈ u, g i x) (volume.restrict s) :=
      Finset.aestronglyMeasurable_fun_sum u fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert hj]
    exact (powerWeightedLpNorm_add_le hq b (hg j (Finset.mem_insert_self j u)) hgm).trans
      (add_le_add le_rfl (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- Vanishing of `powerWeightedLpNorm` when the integrand vanishes a.e. on `s` and `0 < q`. -/
theorem powerWeightedLpNorm_eq_zero_of_ae_zero {n : ℕ} {q : ℝ} (hq : 0 < q) (b : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → E} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hg : ∀ᵐ x ∂volume.restrict s, g x = 0) :
    powerWeightedLpNorm q b g s = 0 := by
  rw [powerWeightedLpNorm_def]
  have hint : ∫⁻ x in s, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hg] with x hx
    simp [hx, ENNReal.zero_rpow_of_pos hq]
  rw [hint, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

/-- Dilation scaling of `powerWeightedLpNorm` on dyadic annuli `ball 0 (2 * R) \ ball 0 R` for
a positively homogeneous map `g` of degree `d` on `{0}ᶜ`. -/
theorem powerWeightedLpNorm_annulus_of_homogeneous {n : ℕ} {q : ℝ} (hq : 0 < q)
    (b d : ℝ) {g : EuclideanSpace ℝ (Fin n) → E} [NormedSpace ℝ E]
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ d • g x)
    {R : ℝ} (hR : 0 < R) :
    powerWeightedLpNorm q b g (Metric.ball 0 (2 * R) \ Metric.ball 0 R) =
      ENNReal.ofReal (R ^ ((n + b) / q + d)) *
        powerWeightedLpNorm q b g (Metric.ball 0 2 \ Metric.ball 0 1) := by
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 2 \ Metric.ball 0 1
  let SR : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  have hS₁ : MeasurableSet S₁ := measurableSet_ball.diff measurableSet_ball
  have hSR : MeasurableSet SR := measurableSet_ball.diff measurableSet_ball
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    SR.indicator (fun x ↦ ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q)
  have hdil := (volume : Measure (EuclideanSpace ℝ (Fin n))).lintegral_comp_smul F hR.ne'
  have hF_comp : ∀ u : EuclideanSpace ℝ (Fin n),
      F (R • u) = ENNReal.ofReal (R ^ (b + q * d)) *
        S₁.indicator (fun y ↦ ‖y‖ₑ ^ b * ‖g y‖ₑ ^ q) u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      have h1 : (0 : EuclideanSpace ℝ (Fin n)) ∉ S₁ := by simp [S₁]
      have hR0 : R • (0 : EuclideanSpace ℝ (Fin n)) ∉ SR := by simp [SR]
      change SR.indicator (fun x ↦ ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) (R • 0) = _
      rw [Set.indicator_of_notMem hR0, Set.indicator_of_notMem h1, mul_zero]
    · have hmem : R • u ∈ SR ↔ u ∈ S₁ := by
        simp only [SR, S₁, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hR.le]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by nlinarith, fun h ↦ h2 (by nlinarith)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨by nlinarith, fun h ↦ h2 ?_⟩
          exact lt_of_mul_lt_mul_left (by simpa [mul_one] using h) hR.le
      change SR.indicator (fun x ↦ ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q) (R • u) = _
      by_cases hu : u ∈ S₁
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hRu_pos : 0 < ‖R • u‖ := norm_pos_iff.mpr (smul_ne_zero hR.ne' hu0)
        rw [hhom R hR u hu0, eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, abs_of_pos hR, abs_of_pos (Real.rpow_pos_of_pos hR d),
          ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul hR.le, ENNReal.ofReal_rpow_of_pos (mul_pos hR hu_pos),
          Real.mul_rpow hR.le hu_pos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le b),
          ← ENNReal.ofReal_rpow_of_pos hu_pos, ofReal_norm,
          ENNReal.mul_rpow_of_nonneg _ _ hq.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR d),
          ← Real.rpow_mul hR.le, mul_comm d q,
          Real.rpow_add hR, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
        ring
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu, mul_zero]
  simp_rw [hF_comp] at hdil
  rw [lintegral_const_mul' _ _ (by simp [ENNReal.ofReal_ne_top])] at hdil
  have hlhs : ∫⁻ x, F x = ∫⁻ x in SR, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q :=
    lintegral_indicator hSR _
  have hrhs1 : ∫⁻ u, S₁.indicator (fun y ↦ ‖y‖ₑ ^ b * ‖g y‖ₑ ^ q) u =
      ∫⁻ u in S₁, ‖u‖ₑ ^ b * ‖g u‖ₑ ^ q :=
    lintegral_indicator hS₁ _
  rw [hlhs, hrhs1] at hdil
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hjac : ENNReal.ofReal |(R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| =
      ENNReal.ofReal (R ^ (-(n : ℝ))) := by
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hR n)), ← Real.rpow_natCast R n,
      ← Real.rpow_neg hR.le]
  have hpow_cancel : ENNReal.ofReal (R ^ (n : ℝ)) * ENNReal.ofReal (R ^ (-(n : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hscale : ∫⁻ x in SR, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q =
      ENNReal.ofReal (R ^ (n + b + q * d)) * ∫⁻ u in S₁, ‖u‖ₑ ^ b * ‖g u‖ₑ ^ q := by
    have hstep := congrArg (ENNReal.ofReal (R ^ (n : ℝ)) * ·) hdil
    rw [hjac, ← mul_assoc (ENNReal.ofReal (R ^ (n : ℝ))) (ENNReal.ofReal (R ^ (-(n : ℝ)))),
      hpow_cancel, one_mul] at hstep
    rw [← hstep, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← Real.rpow_add hR]
    ring_nf
  rw [powerWeightedLpNorm_def, powerWeightedLpNorm_def, hscale,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
  congr 3
  field_simp

/-- On the unit annulus `ball 0 2 \ ball 0 1`, a continuous nonzero homogeneous function on `{0}ᶜ`
has strictly positive and finite power-weighted `L^q` norm. -/
theorem powerWeightedLpNorm_annulus_one_pos_and_lt_top {n : ℕ} {q : ℝ} (hq : 0 < q)
    (b d : ℝ) {g : EuclideanSpace ℝ (Fin n) → E} [NormedSpace ℝ E] (hg : ContinuousOn g {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ d • g x)
    (hne : ∃ x ≠ 0, g x ≠ 0) :
    0 < powerWeightedLpNorm q b g (Metric.ball 0 2 \ Metric.ball 0 1) ∧
      powerWeightedLpNorm q b g (Metric.ball 0 2 \ Metric.ball 0 1) < ⊤ := by
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 2 \ Metric.ball 0 1
  have hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S₁, ‖g x‖ ≤ M := by
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 \ Metric.ball 0 1) :=
      (isCompact_closedBall _ _).diff Metric.isOpen_ball
    have hsub_comp : S₁ ⊆ Metric.closedBall 0 2 \ Metric.ball 0 1 :=
      Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (hg.mono fun x hx h0 ↦ by
        have hx0 : x = 0 := h0
        simp [hx0] at hx)
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x (hsub_comp hx)).trans (le_max_left _ _)⟩
  obtain ⟨M, _, hM⟩ := hg_bdd
  have hlt : powerWeightedLpNorm q b g S₁ < ⊤ := by
    rw [powerWeightedLpNorm_def]
    refine ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq.le) ?_
    have hpt : ∀ x ∈ S₁, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q ≤
        ENNReal.ofReal (max (1 ^ b) (2 ^ b) * M ^ q) := by
      intro x hx
      have hx1 : 1 ≤ ‖x‖ := by
        simpa [S₁, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
      have hx2 : ‖x‖ < 2 := by simpa [S₁, Metric.mem_ball, dist_zero_right] using hx.1
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
      have hxb : ‖x‖ₑ ^ b ≤ ENNReal.ofReal (max (1 ^ b) (2 ^ b)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxpos]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total 0 b with hb | hb
        · exact (Real.rpow_le_rpow hxpos.le hx2.le hb).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hx1 hb).trans (le_max_left _ _)
      have hgx : ‖g x‖ₑ ^ q ≤ ENNReal.ofReal (M ^ q) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hM x hx) hq.le)
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' hxb hgx
    have hvol : volume S₁ < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
    have hint_lt : ∫⁻ x in S₁, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q < ⊤ :=
      calc ∫⁻ x in S₁, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q
          ≤ ∫⁻ _ in S₁, ENNReal.ofReal (max (1 ^ b) (2 ^ b) * M ^ q) :=
            lintegral_mono_ae
              (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) hpt)
        _ = ENNReal.ofReal (max (1 ^ b) (2 ^ b) * M ^ q) * volume S₁ := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
    exact hint_lt.ne
  refine ⟨?_, hlt⟩
  obtain ⟨x₀, hx₀, hgx₀⟩ := hne
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let t₀ : ℝ := (3 / 2) / ‖x₀‖
  have ht₀ : 0 < t₀ := div_pos (by norm_num) hx₀_pos
  let u₀ : EuclideanSpace ℝ (Fin n) := t₀ • x₀
  have hu₀_norm : ‖u₀‖ = 3 / 2 := by
    simp [u₀, t₀, norm_smul, div_mul_cancel₀ _ hx₀_pos.ne']
  have hu₀_open : u₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ Metric.closedBall 0 1 := by
    simp [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, hu₀_norm]; norm_num
  have hgu₀_ne : g u₀ ≠ 0 := by
    rw [hhom t₀ ht₀ x₀ hx₀]
    exact smul_ne_zero (Real.rpow_pos_of_pos ht₀ d).ne' hgx₀
  let c : ℝ := ‖g u₀‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hgu₀_ne)
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Metric.ball 0 2 \ Metric.closedBall 0 1) ∩ {u | u ≠ 0 ∧ c < ‖g u‖}
  have hopen : IsOpen U := by
    have h1 : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 \ Metric.closedBall 0 1) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have h2 : ContinuousOn (fun u ↦ ‖g u‖) {0}ᶜ := hg.norm
    have h2' : IsOpen ({u : EuclideanSpace ℝ (Fin n) | u ≠ 0} ∩ {u | c < ‖g u‖}) :=
      h2.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
    have hUeq : U = (Metric.ball 0 2 \ Metric.closedBall 0 1) ∩
        ({u : EuclideanSpace ℝ (Fin n) | u ≠ 0} ∩ {u | c < ‖g u‖}) := by
      ext u; simp [U, and_assoc]
    rw [hUeq]
    exact h1.inter h2'
  have hu₀_mem : u₀ ∈ U :=
    ⟨hu₀_open, norm_pos_iff.mp (by rw [hu₀_norm]; norm_num), by simp [c, norm_pos_iff.mpr hgu₀_ne]⟩
  have hpos_meas : 0 < volume U := hopen.measure_pos volume ⟨u₀, hu₀_mem⟩
  have hU_sub : U ⊆ S₁ := fun u hu ↦
    ⟨hu.1.1, fun h ↦ hu.1.2 (Metric.ball_subset_closedBall h)⟩
  have hlower_const : ∀ u ∈ U, ENNReal.ofReal (min (1 ^ b) (2 ^ b) * c ^ q) ≤
      ‖u‖ₑ ^ b * ‖g u‖ₑ ^ q := by
    intro u hu
    have hu1 : 1 ≤ ‖u‖ := by
      have := hu.1.2
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this
      exact this.le
    have hu2 : ‖u‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu.1.1
    have hupos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
    have hub : ENNReal.ofReal (min (1 ^ b) (2 ^ b)) ≤ ‖u‖ₑ ^ b := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hupos]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total 0 b with hb | hb
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow zero_le_one hu1 hb)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hupos hu2.le hb)
    have hgu : ENNReal.ofReal (c ^ q) ≤ ‖g u‖ₑ ^ q := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc.le hu.2.2.le hq.le)
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' hub hgu
  have hpos_int : 0 < ∫⁻ x in S₁, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q := by
    have hc_pos : 0 < ENNReal.ofReal (min (1 ^ b) (2 ^ b) * c ^ q) :=
      ENNReal.ofReal_pos.mpr (mul_pos (lt_min (Real.rpow_pos_of_pos zero_lt_one b)
        (Real.rpow_pos_of_pos zero_lt_two b)) (Real.rpow_pos_of_pos hc q))
    calc 0 < ENNReal.ofReal (min (1 ^ b) (2 ^ b) * c ^ q) * volume U :=
          ENNReal.mul_pos hc_pos.ne' hpos_meas.ne'
      _ = ∫⁻ _ in U, ENNReal.ofReal (min (1 ^ b) (2 ^ b) * c ^ q) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in U, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hopen.measurableSet hlower_const)
      _ ≤ ∫⁻ x in S₁, ‖x‖ₑ ^ b * ‖g x‖ₑ ^ q := lintegral_mono_set hU_sub
  rw [powerWeightedLpNorm_def]
  exact ENNReal.rpow_pos hpos_int (ne_of_lt (by
    rwa [← ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)]))

/-- Annulus integral bound for `∫⁻ x in ball 0 (2 * R) \ ball 0 R, ‖x‖ₑ ^ b`. -/
theorem setLIntegral_norm_rpow_annulus_le {n : ℕ} (b : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R,
        ‖x‖ₑ ^ b ≤
      ENNReal.ofReal (max (1 ^ b) (2 ^ b)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) *
        ENNReal.ofReal (R ^ (n + b)) := by
  let SR : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  have hSR : MeasurableSet SR := measurableSet_ball.diff measurableSet_ball
  have hpt : ∀ x ∈ SR, ‖x‖ₑ ^ b ≤ ENNReal.ofReal (max (1 ^ b) (2 ^ b) * R ^ b) := by
    intro x hx
    have hx1 : R ≤ ‖x‖ := by
      simpa [SR, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
    have hx2 : ‖x‖ < 2 * R := by simpa [SR, Metric.mem_ball, dist_zero_right] using hx.1
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hR hx1
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total 0 b with hb | hb
    · calc ‖x‖ ^ b ≤ (2 * R) ^ b := Real.rpow_le_rpow hxpos.le hx2.le hb
        _ = 2 ^ b * R ^ b := Real.mul_rpow zero_le_two hR.le
        _ ≤ max (1 ^ b) (2 ^ b) * R ^ b :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le _)
    · calc ‖x‖ ^ b ≤ R ^ b := Real.rpow_le_rpow_of_nonpos hR hx1 hb
        _ = 1 ^ b * R ^ b := by simp
        _ ≤ max (1 ^ b) (2 ^ b) * R ^ b :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _)
  have hvol : volume SR ≤ ENNReal.ofReal (R ^ (n : ℝ)) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) := by
    refine (measure_mono Set.sdiff_subset).trans_eq ?_
    rw [mul_comm 2 R, Measure.addHaar_ball_mul_of_pos volume 0 hR 2,
      finrank_euclideanSpace_fin, Real.rpow_natCast]
  calc ∫⁻ x in SR, ‖x‖ₑ ^ b
      ≤ ∫⁻ _ in SR, ENNReal.ofReal (max (1 ^ b) (2 ^ b) * R ^ b) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hSR hpt)
    _ = ENNReal.ofReal (max (1 ^ b) (2 ^ b) * R ^ b) * volume SR := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (max (1 ^ b) (2 ^ b) * R ^ b) *
          (ENNReal.ofReal (R ^ (n : ℝ)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) :=
        by gcongr
    _ = ENNReal.ofReal (max (1 ^ b) (2 ^ b)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) *
          ENNReal.ofReal (R ^ (n + b)) := by
        rw [ENNReal.ofReal_mul (by positivity), Real.rpow_add hR,
          ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
        ring

/-- Exact `lintegral` of `‖x‖ₑ ^ s` on `Metric.ball 0 R` when `-n < s` and `0 ≤ R`. -/
theorem setLIntegral_norm_rpow_ball {n : ℕ} {s : ℝ} (hs : -(n : ℝ) < s) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ₑ ^ s =
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
        ((n : ℝ) + s) * R ^ ((n : ℝ) + s)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : 0 < s := by simpa using hs
    have h0 : ∀ x : EuclideanSpace ℝ (Fin 0), ‖x‖ₑ ^ s = 0 := fun x ↦ by
      rw [Subsingleton.elim x 0]; simp [ENNReal.zero_rpow_of_pos hs0]
    simp [lintegral_congr_ae (ae_of_all _ fun x ↦ h0 x)]
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s := by
    simpa [finrank_euclideanSpace_fin] using hs
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s)
      (Metric.ball 0 R) volume :=
    TauCeti.integrableOn_norm_rpow_ball hs'
  have hval := TauCeti.integral_norm_rpow_ball (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hs' hR
  rw [show ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
      ((n : ℝ) + s) * R ^ ((n : ℝ) + s)) =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (R ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + s) /
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + s)) by
      rw [finrank_euclideanSpace_fin]; ring,
    ← hval, ofReal_integral_eq_lintegral_ofReal hint_ball
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
    (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with x hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxpos]

/-- Scaling and finiteness for `∫⁻ x in (Metric.ball 0 R)ᶜ, ‖x‖ₑ ^ s` when `s < -n`,
`0 < n`, and `0 < R`. -/
theorem setLIntegral_norm_rpow_compl_ball {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s < -(n : ℝ))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖x‖ₑ ^ s =
      ENNReal.ofReal (R ^ ((n : ℝ) + s)) *
        ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖u‖ₑ ^ s ∧
      ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖u‖ₑ ^ s < ⊤ := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hs' : s < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
    simpa [finrank_euclideanSpace_fin] using hs
  have hint_compl : IntegrableOn (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ s)
      (Metric.closedBall 0 (1 / 2 : ℝ))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (by norm_num)).mpr hs'
  have hsub : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ⊆
      (Metric.closedBall 0 (1 / 2 : ℝ))ᶜ :=
    fun u hu hmem ↦ hu (Metric.closedBall_subset_ball (by norm_num) hmem)
  have hfin : ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, ‖u‖ₑ ^ s < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
    have hle : ∫⁻ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ))ᶜ,
        ‖u‖ₑ ^ s =
        ∫⁻ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ))ᶜ,
          ‖‖u‖ ^ s‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with u hu
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hupos.le _),
        ← ENNReal.ofReal_rpow_of_pos hupos, ofReal_norm]
    rw [hle]
    exact hint_compl.2
  refine ⟨?_, hfin⟩
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := (Metric.ball 0 1)ᶜ
  let SR : Set (EuclideanSpace ℝ (Fin n)) := (Metric.ball 0 R)ᶜ
  have hS₁ : MeasurableSet S₁ := measurableSet_ball.compl
  have hSR : MeasurableSet SR := measurableSet_ball.compl
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := SR.indicator (fun x ↦ ‖x‖ₑ ^ s)
  have hdil := (volume : Measure (EuclideanSpace ℝ (Fin n))).lintegral_comp_smul F hR.ne'
  have hF_comp : ∀ u : EuclideanSpace ℝ (Fin n),
      F (R • u) = ENNReal.ofReal (R ^ s) * S₁.indicator (fun y ↦ ‖y‖ₑ ^ s) u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      have h1 : (0 : EuclideanSpace ℝ (Fin n)) ∉ S₁ := by simp [S₁]
      have hR0 : R • (0 : EuclideanSpace ℝ (Fin n)) ∉ SR := by simp [SR, hR]
      change SR.indicator (fun x ↦ ‖x‖ₑ ^ s) (R • 0) = _
      rw [Set.indicator_of_notMem hR0, Set.indicator_of_notMem h1, mul_zero]
    · have hmem : R • u ∈ SR ↔ u ∈ S₁ := by
        simp only [SR, S₁, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hR.le]
        exact not_congr (mul_lt_iff_lt_one_right hR)
      change SR.indicator (fun x ↦ ‖x‖ₑ ^ s) (R • u) = _
      by_cases hu : u ∈ S₁
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
        have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hR, ← ofReal_norm,
          ← ENNReal.ofReal_mul hR.le, ENNReal.ofReal_rpow_of_pos (mul_pos hR hupos),
          Real.mul_rpow hR.le hupos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le s),
          ENNReal.ofReal_rpow_of_pos hupos]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu, mul_zero]
  simp_rw [hF_comp] at hdil
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hdil
  have hlhs : ∫⁻ x, F x = ∫⁻ x in SR, ‖x‖ₑ ^ s := lintegral_indicator hSR _
  have hrhs1 : ∫⁻ u, S₁.indicator (fun y ↦ ‖y‖ₑ ^ s) u = ∫⁻ u in S₁, ‖u‖ₑ ^ s :=
    lintegral_indicator hS₁ _
  rw [hlhs, hrhs1] at hdil
  have hjac : ENNReal.ofReal |(R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| =
      ENNReal.ofReal (R ^ (-(n : ℝ))) := by
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR n)),
      ← Real.rpow_natCast R n, ← Real.rpow_neg hR.le]
  have hpow_cancel : ENNReal.ofReal (R ^ (n : ℝ)) * ENNReal.ofReal (R ^ (-(n : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hstep := congrArg (ENNReal.ofReal (R ^ (n : ℝ)) * ·) hdil
  rw [hjac, ← mul_assoc (ENNReal.ofReal (R ^ (n : ℝ))) (ENNReal.ofReal (R ^ (-(n : ℝ)))),
    hpow_cancel, one_mul] at hstep
  rw [← hstep, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    ← Real.rpow_add hR]

/-- Null subsets of `ℝ` pull back to volume-null subsets of `ℝ^n \ {0}` under `x ↦ c / ‖x‖`
for any `c > 0` and `n > 0`. -/
theorem ae_div_norm_mem_null {n : ℕ} (hn : 0 < n) {N : Set ℝ} (hN : volume N = 0)
    {c : ℝ} (hc : 0 < c) :
    volume {x : EuclideanSpace ℝ (Fin n) | x ≠ 0 ∧ c / ‖x‖ ∈ N} = 0 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨S, hNS, hSm, hS0⟩ := exists_measurable_superset_of_null hN
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | x ≠ 0 ∧ c / ‖x‖ ∈ S}
  have hA_meas : MeasurableSet A :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl.inter
      (hSm.preimage (measurable_const.div measurable_norm))
  have hA0 : volume A = 0 := by
    apply (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_eq_zero_of_ae_ray_notMem hA_meas
    apply Filter.Eventually.of_forall
    intro u
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsub : {t : ℝ | 0 < t ∧ t • (u : EuclideanSpace ℝ (Fin n)) ∈ A} ⊆
        (fun s : ℝ ↦ c / s) '' (S ∩ Set.Ioi 0) := by
      rintro t ⟨ht, _, hmem⟩
      have hnt : ‖t • (u : EuclideanSpace ℝ (Fin n))‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one]
      rw [hnt] at hmem
      refine ⟨c / t, ⟨hmem, div_pos hc ht⟩, ?_⟩
      field_simp
    refine measure_mono_null hsub ?_
    have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ c / s) (Set.Ioi 0) :=
      (differentiableOn_const c).div differentiableOn_id fun s hs ↦ ne_of_gt hs
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hdiff.mono Set.inter_subset_right) (measure_mono_null Set.inter_subset_left hS0)
  refine measure_mono_null ?_ hA0
  rintro x ⟨hx1, hx2⟩
  exact ⟨hx1, hNS hx2⟩

end PowerWeightedLpNorm

end Papers.arxiv_2610_11048
