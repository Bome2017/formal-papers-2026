module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Suijie Wang, "Log-Concavity of
   Conic Intrinsic Volumes", arXiv:2607.17278 (v1), https://arxiv.org/abs/2607.17278. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic
public import Papers.arxiv_2607_17278.GammaDuplication

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Circular Cone Counterexample and Limits of Ultra-Log-Concavity

This module formalizes the circular-cone counterexample to Poisson and binomial
ultra-log-concavity and its polyhedral stability from Houshan Fu and Suijie Wang, *Log-Concavity of
Conic Intrinsic Volumes* (`arXiv:2607.17278v1`, Section 4, "Limits of ultra-log-concavity"):

1. **Ultra-log-concavity predicates**: `IsPoissonULC` and `IsBinomialULC`, together with
   nonnegative implication `IsBinomialULC.isPoissonULC`.
2. **Circular cones and Moreau decomposition**: `circCone`, its polar cone
   `mem_polar_circCone_iff`, explicit Moreau projections `proj_circCone_of_mem`,
   `proj_circCone_of_mem_polar`, `proj_circCone_of_between`, `proj_circCone_eq`,
   `polar_proj_circCone_eq`, and unit-sphere squared-projection formula `circProjSq`.
3. **Intrinsic volume evaluation of `\mathrm{Circ}_4(\pi / 3)`**: computes the bivariate Laplace
   transform of `(‖C.proj z‖², ‖C.polar.proj z‖²)` under `stdGaussian` via polar-chi
   factorization, symmetric `Beta(3/2, 3/2)` coordinate law, trigonometric substitution, and
   improper rational integration, identifying `v_0, v_1, v_2, v_3, v_4`.
4. **Counterexamples and polyhedral approximation**: proves that `\mathrm{Circ}_4(\pi / 3)` violates
   both `IsPoissonULC 4` and `IsBinomialULC 4`, and extends both violations to every sufficiently
   close cone and inscribed finitely generated polyhedral subcone `ProperCone.fgSpan g`.

## Main declarations

- `Papers.arxiv_2607_17278.IsPoissonULC`, `Papers.arxiv_2607_17278.IsBinomialULC`,
  `Papers.arxiv_2607_17278.IsBinomialULC.isPoissonULC`
- `Papers.arxiv_2607_17278.circCone`, `Papers.arxiv_2607_17278.circFourThirdPi`,
  `Papers.arxiv_2607_17278.mem_polar_circCone_iff`,
  `Papers.arxiv_2607_17278.proj_circCone_eq`,
  `Papers.arxiv_2607_17278.polar_proj_circCone_eq`,
  `Papers.arxiv_2607_17278.norm_sq_proj_circCone_unit`
- `Papers.arxiv_2607_17278.laplace_circFourThirdPi`,
  `Papers.arxiv_2607_17278.conicIntrinsicVolume_circFourThirdPi_zero`,
  `Papers.arxiv_2607_17278.conicIntrinsicVolume_circFourThirdPi_one`,
  `Papers.arxiv_2607_17278.conicIntrinsicVolume_circFourThirdPi_two`,
  `Papers.arxiv_2607_17278.conicIntrinsicVolume_circFourThirdPi_three`,
  `Papers.arxiv_2607_17278.conicIntrinsicVolume_circFourThirdPi_four`
- `Papers.arxiv_2607_17278.not_isPoissonULC_circFourThirdPi`,
  `Papers.arxiv_2607_17278.not_isBinomialULC_circFourThirdPi`,
  `Papers.arxiv_2607_17278.eventually_not_ulc_of_tendsto_conicDist_circFourThirdPi`,
  `Papers.arxiv_2607_17278.exists_delta_not_ulc_of_conicDist_lt`,
  `Papers.arxiv_2607_17278.exists_polyhedral_subcone_not_ulc`,
  `Papers.arxiv_2607_17278.exists_fgSpan_polyhedralIntrinsicVolume_not_ulc`

## Source correspondence

Formalizes `Manuscript.tex` Section 4 ("Limits of ultra-log-concavity"), proved in Lean with
standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2607_17278

/-! ### Ultra-log-concavity predicates -/

section UltraLogConcavity

/-- Poisson ultra-log-concavity for a sequence `a : ℕ → ℝ` up to index `n`:
`a_k^2 ≥ (1 + 1 / k) a_{k - 1} a_{k + 1}` for all `1 ≤ k` with `k + 1 ≤ n`. -/
def IsPoissonULC (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
    a k ^ 2 ≥ (1 + 1 / (k : ℝ)) * a (k - 1) * a (k + 1)

/-- Definitional unfolding of `IsPoissonULC`. -/
lemma isPoissonULC_def (n : ℕ) (a : ℕ → ℝ) :
    IsPoissonULC n a =
      ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
        a k ^ 2 ≥ (1 + 1 / (k : ℝ)) * a (k - 1) * a (k + 1) :=
  rfl

/-- Characterization of `IsPoissonULC`. -/
@[grind =]
lemma isPoissonULC_iff (n : ℕ) (a : ℕ → ℝ) :
    IsPoissonULC n a ↔
      ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
        a k ^ 2 ≥ (1 + 1 / (k : ℝ)) * a (k - 1) * a (k + 1) :=
  Iff.rfl

/-- Binomial ultra-log-concavity `\mathrm{ULC}(n)` for a sequence `a : ℕ → ℝ`:
`a_k^2 ≥ (1 + 1 / k)(1 + 1 / (n - k)) a_{k - 1} a_{k + 1}` for all `1 ≤ k` with `k + 1 ≤ n`. -/
def IsBinomialULC (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
    a k ^ 2 ≥
      (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) * a (k - 1) * a (k + 1)

/-- Definitional unfolding of `IsBinomialULC`. -/
lemma isBinomialULC_def (n : ℕ) (a : ℕ → ℝ) :
    IsBinomialULC n a =
      ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
        a k ^ 2 ≥
          (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) * a (k - 1) * a (k + 1) :=
  rfl

/-- Characterization of `IsBinomialULC`. -/
@[grind =]
lemma isBinomialULC_iff (n : ℕ) (a : ℕ → ℝ) :
    IsBinomialULC n a ↔
      ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
        a k ^ 2 ≥
          (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) * a (k - 1) * a (k + 1) :=
  Iff.rfl

/-- For sequences nonnegative on `{0, …, n}`, binomial ultra-log-concavity implies Poisson
ultra-log-concavity. -/
theorem IsBinomialULC.isPoissonULC {n : ℕ} {a : ℕ → ℝ} (h : IsBinomialULC n a)
    (ha : ∀ k ≤ n, 0 ≤ a k) : IsPoissonULC n a := by
  intro k hk1 hkn
  have hle := poisson_le_binomialULC hk1 hkn (ha (k - 1) (by omega)) (ha (k + 1) (by omega))
  exact hle.trans (h k hk1 hkn)

end UltraLogConcavity

/-! ### Circular cones, polar cone, and Moreau decomposition -/

section CircularConeGeometry

/-- The `d`-dimensional circular cone `\mathrm{Circ}_d(\alpha)` of half-angle
`\alpha \in (0, \pi / 2)` around the first coordinate axis:
`{x : EuclideanSpace ℝ (Fin d) | ‖x‖ * cos α ≤ x_0}`. -/
def circCone (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ‖x‖ * Real.cos α ≤ x.ofLp ⟨0, hd⟩}
  add_mem' {a b} ha hb := by
    have hcos : 0 ≤ Real.cos α :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩).le
    have ha' : ‖a‖ * Real.cos α ≤ a.ofLp ⟨0, hd⟩ := ha
    have hb' : ‖b‖ * Real.cos α ≤ b.ofLp ⟨0, hd⟩ := hb
    calc
      ‖a + b‖ * Real.cos α ≤ (‖a‖ + ‖b‖) * Real.cos α :=
        mul_le_mul_of_nonneg_right (norm_add_le a b) hcos
      _ = ‖a‖ * Real.cos α + ‖b‖ * Real.cos α := add_mul _ _ _
      _ ≤ a.ofLp ⟨0, hd⟩ + b.ofLp ⟨0, hd⟩ := add_le_add ha' hb'
      _ = (a + b).ofLp ⟨0, hd⟩ := by simp
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    have ha' : ‖a‖ * Real.cos α ≤ a.ofLp ⟨0, hd⟩ := ha
    change ‖(c : ℝ) • a‖ * Real.cos α ≤ (c : ℝ) * a.ofLp ⟨0, hd⟩
    calc
      ‖(c : ℝ) • a‖ * Real.cos α = (c : ℝ) * (‖a‖ * Real.cos α) := by
        rw [norm_smul, Real.norm_of_nonneg c.2, mul_assoc]
      _ ≤ (c : ℝ) * a.ofLp ⟨0, hd⟩ := mul_le_mul_of_nonneg_left ha' c.2
  isClosed' :=
    isClosed_le (continuous_norm.mul continuous_const)
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩)

/-- Definitional carrier equality for `circCone`. -/
lemma circCone_def (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    (circCone d hd α hα : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ‖x‖ * Real.cos α ≤ x.ofLp ⟨0, hd⟩} :=
  rfl

/-- Membership in `circCone d hd α hα` means `‖x‖ * cos α ≤ x.ofLp ⟨0, hd⟩`. -/
@[simp, grind =]
lemma mem_circCone_iff {d : ℕ} {hd : 1 ≤ d} {α : ℝ} {hα : α ∈ Set.Ioo 0 (Real.pi / 2)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ circCone d hd α hα ↔ ‖x‖ * Real.cos α ≤ x.ofLp ⟨0, hd⟩ :=
  Iff.rfl

/-- Verification that `\pi / 3 \in (0, \pi / 2)`. -/
lemma pi_div_three_mem_Ioo : Real.pi / 3 ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- The 4-dimensional circular cone `\mathrm{Circ}_4(\pi / 3)`. -/
def circFourThirdPi : ProperCone ℝ (EuclideanSpace ℝ (Fin 4)) :=
  circCone 4 (by omega) (Real.pi / 3) pi_div_three_mem_Ioo

/-- Definitional unfolding of `circFourThirdPi`. -/
lemma circFourThirdPi_def :
    circFourThirdPi =
      circCone 4 (by omega) (Real.pi / 3) pi_div_three_mem_Ioo :=
  rfl

/-- Membership in `circFourThirdPi` means `‖x‖ / 2 ≤ x.ofLp 0`. -/
@[simp, grind =]
lemma mem_circFourThirdPi_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ circFourThirdPi ↔ ‖x‖ / 2 ≤ x.ofLp 0 := by
  rw [circFourThirdPi_def]
  change ‖x‖ * Real.cos (Real.pi / 3) ≤ x.ofLp 0 ↔ ‖x‖ / 2 ≤ x.ofLp 0
  rw [Real.cos_pi_div_three, mul_one_div]

private def axisUnit {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma axisUnit_apply {d : ℕ} (hd : 1 ≤ d) : (axisUnit hd).ofLp ⟨0, hd⟩ = 1 := by
  simp [axisUnit]

private lemma norm_axisUnit {d : ℕ} (hd : 1 ≤ d) : ‖axisUnit hd‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩

private lemma inner_axisUnit_left {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (axisUnit hd) x = x.ofLp ⟨0, hd⟩ := by
  rw [real_inner_comm, axisUnit, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]

private def orthPart {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - x.ofLp ⟨0, hd⟩ • axisUnit hd

private lemma orthPart_apply_zero {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    (orthPart hd x).ofLp ⟨0, hd⟩ = 0 := by
  simp [orthPart, axisUnit_apply]

private lemma inner_axisUnit_orthPart {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (axisUnit hd) (orthPart hd x) = 0 := by
  rw [inner_axisUnit_left, orthPart_apply_zero]

private lemma eq_axisUnit_add_orthPart {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⟨0, hd⟩ • axisUnit hd + orthPart hd x = x := by
  simp [orthPart]

private lemma norm_sq_eq_zero_coord_add_orthPart {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = x.ofLp ⟨0, hd⟩ ^ 2 + ‖orthPart hd x‖ ^ 2 := by
  conv_lhs => rw [← eq_axisUnit_add_orthPart hd x]
  rw [norm_add_sq_real, norm_smul, norm_axisUnit, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, inner_axisUnit_orthPart, mul_zero, mul_zero, add_zero]

private lemma inner_eq_coord_mul_add_orthPart {d : ℕ} (hd : 1 ≤ d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = x.ofLp ⟨0, hd⟩ * y.ofLp ⟨0, hd⟩ + inner ℝ (orthPart hd x) (orthPart hd y) := by
  have horth : inner ℝ (orthPart hd x) (axisUnit hd) = 0 := by
    rw [real_inner_comm, inner_axisUnit_orthPart]
  conv_lhs => rw [← eq_axisUnit_add_orthPart hd x, ← eq_axisUnit_add_orthPart hd y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_axisUnit, one_pow, mul_one, inner_axisUnit_orthPart,
    horth, mul_zero, add_zero, zero_add]
  ring

private lemma norm_linComb_axisUnit_orth {d : ℕ} (hd : 1 ≤ d) {v : EuclideanSpace ℝ (Fin d)}
    (hv_norm : ‖v‖ = 1) (hv_orth : inner ℝ (axisUnit hd) v = 0) (a b : ℝ) :
    ‖a • axisUnit hd + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_axisUnit, hv_norm, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, hv_orth]
  ring

/-- Polar cone membership characterization for `circCone`:
`y ∈ (circCone d hd α hα).polar ↔ y.ofLp ⟨0, hd⟩ ≤ -‖y‖ * Real.sin α`. -/
theorem mem_polar_circCone_iff {d : ℕ} {hd : 1 ≤ d} {α : ℝ} {hα : α ∈ Set.Ioo 0 (Real.pi / 2)}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ (circCone d hd α hα).polar ↔ y.ofLp ⟨0, hd⟩ ≤ -‖y‖ * Real.sin α := by
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin α ≤ 1 := Real.sin_le_one α
  have htrig : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  rw [ProperCone.mem_polar_iff]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · by_cases hy' : orthPart hd y = 0
    · have hyn : ‖y‖ ^ 2 = y.ofLp ⟨0, hd⟩ ^ 2 := by
        rw [norm_sq_eq_zero_coord_add_orthPart hd y, hy', norm_zero, zero_pow two_ne_zero, add_zero]
      have hy_abs : ‖y‖ = |y.ofLp ⟨0, hd⟩| := by
        rw [← Real.sqrt_sq (norm_nonneg y), hyn, Real.sqrt_sq_eq_abs]
      have he0_mem : axisUnit hd ∈ circCone d hd α hα := by
        rw [mem_circCone_iff, norm_axisUnit, one_mul, axisUnit_apply]
        exact Real.cos_le_one α
      have hle0 : y.ofLp ⟨0, hd⟩ ≤ 0 := by
        simpa [inner_axisUnit_left] using hy (axisUnit hd) he0_mem
      rw [hy_abs, abs_of_nonpos hle0]
      nlinarith [abs_nonneg (y.ofLp ⟨0, hd⟩)]
    · have hyn_pos : 0 < ‖orthPart hd y‖ := norm_pos_iff.mpr hy'
      let v : EuclideanSpace ℝ (Fin d) := ‖orthPart hd y‖⁻¹ • orthPart hd y
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn_pos.le), inv_mul_cancel₀ hyn_pos.ne']
      have hv_orth : inner ℝ (axisUnit hd) v = 0 := by
        rw [real_inner_smul_right, inner_axisUnit_orthPart, mul_zero]
      let x : EuclideanSpace ℝ (Fin d) := Real.cos α • axisUnit hd + Real.sin α • v
      have hx_norm : ‖x‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg x), norm_linComb_axisUnit_orth hd hv_norm hv_orth,
          Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have hx_zero : x.ofLp ⟨0, hd⟩ = Real.cos α := by
        rw [← inner_axisUnit_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_axisUnit, hv_orth]
        ring
      have hxy := hy x (by rw [mem_circCone_iff, hx_norm, one_mul, hx_zero])
      have hxy_eq : inner ℝ x y = Real.cos α * y.ofLp ⟨0, hd⟩ + Real.sin α * ‖orthPart hd y‖ := by
        have hvy : inner ℝ v (orthPart hd y) = ‖orthPart hd y‖ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hyn_pos.ne', one_mul]
        have hx0 : orthPart hd x = Real.sin α • v := by
          dsimp [orthPart]; rw [hx_zero]; dsimp [x]; abel
        rw [inner_eq_coord_mul_add_orthPart hd x y, hx_zero, hx0, real_inner_smul_left, hvy]
      rw [hxy_eq] at hxy
      have hy0_nonpos : y.ofLp ⟨0, hd⟩ ≤ 0 := by nlinarith
      have hsq1 : (Real.sin α * ‖orthPart hd y‖) ^ 2 ≤ (-Real.cos α * y.ofLp ⟨0, hd⟩) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hsin.le hyn_pos.le) (by linarith) 2
      have hsq2 : (‖y‖ * Real.sin α) ^ 2 ≤ (-y.ofLp ⟨0, hd⟩) ^ 2 := by
        nlinarith [norm_sq_eq_zero_coord_add_orthPart hd y, htrig]
      have hle : ‖y‖ * Real.sin α ≤ -y.ofLp ⟨0, hd⟩ := by
        nlinarith [sq_nonneg (‖y‖ * Real.sin α - (-y.ofLp ⟨0, hd⟩)),
          mul_nonneg (norm_nonneg y) hsin.le, neg_nonneg.mpr hy0_nonpos]
      linarith
  · rw [mem_circCone_iff] at hx
    have hx_nn : 0 ≤ x.ofLp ⟨0, hd⟩ := (mul_nonneg (norm_nonneg x) hcos.le).trans hx
    have hy_np : y.ofLp ⟨0, hd⟩ ≤ 0 := by linarith [mul_nonneg (norm_nonneg y) hsin.le]
    have hx_orth : ‖orthPart hd x‖ ≤ ‖x‖ * Real.sin α := by
      have hxsq : (‖x‖ * Real.cos α) ^ 2 ≤ x.ofLp ⟨0, hd⟩ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg x) hcos.le) hx 2
      have hsq : ‖orthPart hd x‖ ^ 2 ≤ (‖x‖ * Real.sin α) ^ 2 := by
        nlinarith [norm_sq_eq_zero_coord_add_orthPart hd x, htrig]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg x) hsin.le)]
      exact Real.sqrt_le_sqrt hsq
    have hy_orth : ‖orthPart hd y‖ ≤ ‖y‖ * Real.cos α := by
      have hysq : (‖y‖ * Real.sin α) ^ 2 ≤ (-y.ofLp ⟨0, hd⟩) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg y) hsin.le) (by linarith) 2
      have hsq : ‖orthPart hd y‖ ^ 2 ≤ (‖y‖ * Real.cos α) ^ 2 := by
        nlinarith [norm_sq_eq_zero_coord_add_orthPart hd y, htrig]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg y) hcos.le)]
      exact Real.sqrt_le_sqrt hsq
    have h1 : inner ℝ (orthPart hd x) (orthPart hd y) ≤
        (‖x‖ * Real.sin α) * (‖y‖ * Real.cos α) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hx_orth hy_orth (norm_nonneg _) (mul_nonneg (norm_nonneg x) hsin.le))
    have h2 : x.ofLp ⟨0, hd⟩ * y.ofLp ⟨0, hd⟩ ≤ (‖x‖ * Real.cos α) * (-‖y‖ * Real.sin α) :=
      (mul_le_mul_of_nonpos_right hx hy_np).trans
        (mul_le_mul_of_nonneg_left hy (mul_nonneg (norm_nonneg x) hcos.le))
    rw [inner_eq_coord_mul_add_orthPart hd x y]
    linarith

/-- Explicit Moreau decomposition for `circCone` when `z ∈ circCone d hd α hα`. -/
theorem proj_circCone_of_mem {d : ℕ} {hd : 1 ≤ d} {α : ℝ}
    {hα : α ∈ Set.Ioo 0 (Real.pi / 2)}
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ * Real.cos α ≤ z.ofLp ⟨0, hd⟩) :
    (circCone d hd α hα).proj z = z ∧ (circCone d hd α hα).polar.proj z = 0 := by
  have h1 : (circCone d hd α hα).proj z = z := ProperCone.proj_of_mem (mem_circCone_iff.mpr hz)
  have h2 : (circCone d hd α hα).polar.proj z = 0 := by
    have hadd := (circCone d hd α hα).add_polar_proj_eq_self z
    rw [h1] at hadd
    exact add_left_cancel (hadd.trans (add_zero z).symm)
  exact ⟨h1, h2⟩

/-- Explicit Moreau decomposition for `circCone` when `z ∈ (circCone d hd α hα).polar`. -/
theorem proj_circCone_of_mem_polar {d : ℕ} {hd : 1 ≤ d} {α : ℝ}
    {hα : α ∈ Set.Ioo 0 (Real.pi / 2)} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z.ofLp ⟨0, hd⟩ ≤ -‖z‖ * Real.sin α) :
    (circCone d hd α hα).proj z = 0 ∧ (circCone d hd α hα).polar.proj z = z := by
  have hpol : z ∈ (circCone d hd α hα).polar := mem_polar_circCone_iff.mpr hz
  exact ⟨ProperCone.proj_eq_zero_iff.mpr hpol, ProperCone.proj_of_mem hpol⟩

private lemma between_orthPart_pos {d : ℕ} {hd : 1 ≤ d} {α : ℝ}
    {hα : α ∈ Set.Ioo 0 (Real.pi / 2)} {z : EuclideanSpace ℝ (Fin d)}
    (hlo : -‖z‖ * Real.sin α < z.ofLp ⟨0, hd⟩)
    (hhi : z.ofLp ⟨0, hd⟩ < ‖z‖ * Real.cos α) :
    0 < ‖orthPart hd z‖ := by
  by_contra hle
  have hzero : ‖orthPart hd z‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
  have hnsq : ‖z‖ ^ 2 = z.ofLp ⟨0, hd⟩ ^ 2 := by
    rw [norm_sq_eq_zero_coord_add_orthPart hd z, hzero, zero_pow two_ne_zero, add_zero]
  have hz_abs : ‖z‖ = |z.ofLp ⟨0, hd⟩| := by
    rw [← Real.sqrt_sq (norm_nonneg z), hnsq, Real.sqrt_sq_eq_abs]
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hsin_le : Real.sin α ≤ 1 := Real.sin_le_one α
  have hcos_nn : 0 ≤ Real.cos α :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩).le
  have hsin_nn : 0 ≤ Real.sin α :=
    (Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos]))).le
  rcases le_total 0 (z.ofLp ⟨0, hd⟩) with hz0 | hz0
  · rw [hz_abs, abs_of_nonneg hz0] at hhi; nlinarith
  · rw [hz_abs, abs_of_nonpos hz0] at hlo; nlinarith

/-- Explicit Moreau decomposition for `circCone` in the interior angular regime
`-‖z‖ * sin α < z₀ < ‖z‖ * cos α`. -/
theorem proj_circCone_of_between {d : ℕ} {hd : 1 ≤ d} {α : ℝ}
    {hα : α ∈ Set.Ioo 0 (Real.pi / 2)} {z : EuclideanSpace ℝ (Fin d)}
    (hlo : -‖z‖ * Real.sin α < z.ofLp ⟨0, hd⟩)
    (hhi : z.ofLp ⟨0, hd⟩ < ‖z‖ * Real.cos α) :
    let e₀ := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    let z' := z - z.ofLp ⟨0, hd⟩ • e₀
    let a := z.ofLp ⟨0, hd⟩ * Real.cos α + ‖z'‖ * Real.sin α
    let b := -z.ofLp ⟨0, hd⟩ * Real.sin α + ‖z'‖ * Real.cos α
    0 < ‖z'‖ ∧ 0 < a ∧ 0 < b ∧
      (circCone d hd α hα).proj z =
        a • (Real.cos α • e₀ + Real.sin α • (‖z'‖⁻¹ • z')) ∧
      (circCone d hd α hα).polar.proj z =
        b • (-Real.sin α • e₀ + Real.cos α • (‖z'‖⁻¹ • z')) := by
  intro e₀ z' a b
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have htrig : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hz'_eq : z' = orthPart hd z := rfl
  have hz'_pos : 0 < ‖z'‖ := by rw [hz'_eq]; exact between_orthPart_pos (hα := hα) hlo hhi
  have hz_sq : ‖z‖ ^ 2 = z.ofLp ⟨0, hd⟩ ^ 2 + ‖z'‖ ^ 2 :=
    norm_sq_eq_zero_coord_add_orthPart hd z
  have ha_pos : 0 < a := by
    rcases le_total 0 (z.ofLp ⟨0, hd⟩) with hz0 | hz0
    · dsimp [a]; nlinarith
    · have hsq : (-z.ofLp ⟨0, hd⟩) ^ 2 < (‖z‖ * Real.sin α) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      have hsq2 : (-(z.ofLp ⟨0, hd⟩) * Real.cos α) ^ 2 < (‖z'‖ * Real.sin α) ^ 2 := by
        nlinarith [hz_sq, htrig]
      have hlt : -(z.ofLp ⟨0, hd⟩) * Real.cos α < ‖z'‖ * Real.sin α := by
        nlinarith [sq_nonneg (‖z'‖ * Real.sin α - (-(z.ofLp ⟨0, hd⟩) * Real.cos α)),
          mul_nonneg (neg_nonneg.mpr hz0) hcos.le, mul_nonneg hz'_pos.le hsin.le]
      dsimp [a]; linarith
  have hb_pos : 0 < b := by
    rcases le_total (z.ofLp ⟨0, hd⟩) 0 with hz0 | hz0
    · dsimp [b]; nlinarith
    · have hsq : z.ofLp ⟨0, hd⟩ ^ 2 < (‖z‖ * Real.cos α) ^ 2 :=
        pow_lt_pow_left₀ hhi hz0 two_ne_zero
      have hsq2 : (z.ofLp ⟨0, hd⟩ * Real.sin α) ^ 2 < (‖z'‖ * Real.cos α) ^ 2 := by
        nlinarith [hz_sq, htrig]
      have hlt : z.ofLp ⟨0, hd⟩ * Real.sin α < ‖z'‖ * Real.cos α := by
        nlinarith [sq_nonneg (‖z'‖ * Real.cos α - z.ofLp ⟨0, hd⟩ * Real.sin α),
          mul_nonneg hz0 hsin.le, mul_nonneg hz'_pos.le hcos.le]
      dsimp [b]; linarith
  let v : EuclideanSpace ℝ (Fin d) := ‖z'‖⁻¹ • z'
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz'_pos.le), inv_mul_cancel₀ hz'_pos.ne']
  have hv_orth : inner ℝ (axisUnit hd) v = 0 := by
    rw [real_inner_smul_right, hz'_eq, inner_axisUnit_orthPart, mul_zero]
  let u : EuclideanSpace ℝ (Fin d) := Real.cos α • axisUnit hd + Real.sin α • v
  let w : EuclideanSpace ℝ (Fin d) := -Real.sin α • axisUnit hd + Real.cos α • v
  have hu_norm : ‖u‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg u), norm_linComb_axisUnit_orth hd hv_norm hv_orth,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hw_norm : ‖w‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg w), norm_linComb_axisUnit_orth hd hv_norm hv_orth,
      neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hu_zero : u.ofLp ⟨0, hd⟩ = Real.cos α := by
    rw [← inner_axisUnit_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_axisUnit, hv_orth]; ring
  have hw_zero : w.ofLp ⟨0, hd⟩ = -Real.sin α := by
    rw [← inner_axisUnit_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_axisUnit, hv_orth]; ring
  have hp_mem : a • u ∈ circCone d hd α hα := by
    rw [mem_circCone_iff, norm_smul, Real.norm_of_nonneg ha_pos.le, hu_norm, mul_one,
      ← inner_axisUnit_left, real_inner_smul_right, inner_axisUnit_left, hu_zero]
  have hq_mem : b • w ∈ (circCone d hd α hα).polar := by
    rw [mem_polar_circCone_iff, norm_smul, Real.norm_of_nonneg hb_pos.le, hw_norm, mul_one,
      ← inner_axisUnit_left, real_inner_smul_right, inner_axisUnit_left, hw_zero]
    linarith
  have horth : inner ℝ (a • u) (b • w) = 0 := by
    have hv_orth' : inner ℝ v (axisUnit hd) = 0 := by rw [real_inner_comm, hv_orth]
    have huw : inner ℝ u w = 0 := by
      simp only [u, w, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_axisUnit, hv_norm, hv_orth,
        hv_orth']
      ring
    rw [real_inner_smul_left, real_inner_smul_right, huw, mul_zero, mul_zero]
  have hsum : z = a • u + b • w := by
    have hv_smul : ‖z'‖ • v = z' := smul_inv_smul₀ hz'_pos.ne' z'
    have hca : a * Real.cos α - b * Real.sin α = z.ofLp ⟨0, hd⟩ := by
      dsimp [a, b]
      calc
        (z.ofLp ⟨0, hd⟩ * Real.cos α + ‖z'‖ * Real.sin α) * Real.cos α -
            (-z.ofLp ⟨0, hd⟩ * Real.sin α + ‖z'‖ * Real.cos α) * Real.sin α
          = z.ofLp ⟨0, hd⟩ * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
        _ = z.ofLp ⟨0, hd⟩ := by rw [htrig, mul_one]
    have hcb : a * Real.sin α + b * Real.cos α = ‖z'‖ := by
      dsimp [a, b]
      calc
        (z.ofLp ⟨0, hd⟩ * Real.cos α + ‖z'‖ * Real.sin α) * Real.sin α +
            (-z.ofLp ⟨0, hd⟩ * Real.sin α + ‖z'‖ * Real.cos α) * Real.cos α
          = ‖z'‖ * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
        _ = ‖z'‖ := by rw [htrig, mul_one]
    calc
      z = z.ofLp ⟨0, hd⟩ • axisUnit hd + z' := (eq_axisUnit_add_orthPart hd z).symm
      _ = (a * Real.cos α - b * Real.sin α) • axisUnit hd +
            (a * Real.sin α + b * Real.cos α) • v := by rw [hca, hcb, hv_smul]
      _ = a • u + b • w := by dsimp [u, w]; module
  have hmoreau := (ProperCone.eq_proj_and_polar_proj_iff).mpr ⟨hp_mem, hq_mem, horth, hsum⟩
  exact ⟨hz'_pos, ha_pos, hb_pos, hmoreau.1.symm, hmoreau.2.symm⟩

/-- Piecewise formula for metric projection onto `circCone d hd α hα`. -/
theorem proj_circCone_eq {d : ℕ} {hd : 1 ≤ d} {α : ℝ} {hα : α ∈ Set.Ioo 0 (Real.pi / 2)}
    (z : EuclideanSpace ℝ (Fin d)) :
    (circCone d hd α hα).proj z =
      if ‖z‖ * Real.cos α ≤ z.ofLp ⟨0, hd⟩ then z
      else if z.ofLp ⟨0, hd⟩ ≤ -‖z‖ * Real.sin α then 0
      else
        let e₀ := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
        let z' := z - z.ofLp ⟨0, hd⟩ • e₀
        (z.ofLp ⟨0, hd⟩ * Real.cos α + ‖z'‖ * Real.sin α) •
          (Real.cos α • e₀ + Real.sin α • (‖z'‖⁻¹ • z')) := by
  by_cases h1 : ‖z‖ * Real.cos α ≤ z.ofLp ⟨0, hd⟩
  · rw [ite_eq_left h1]; exact (proj_circCone_of_mem h1).1
  · rw [ite_eq_right h1]
    by_cases h2 : z.ofLp ⟨0, hd⟩ ≤ -‖z‖ * Real.sin α
    · rw [ite_eq_left h2]; exact (proj_circCone_of_mem_polar h2).1
    · rw [ite_eq_right h2]
      exact (proj_circCone_of_between (lt_of_not_ge h2) (lt_of_not_ge h1)).2.2.2.1

/-- Piecewise formula for metric projection onto the polar cone `(circCone d hd α hα).polar`. -/
theorem polar_proj_circCone_eq {d : ℕ} {hd : 1 ≤ d} {α : ℝ} {hα : α ∈ Set.Ioo 0 (Real.pi / 2)}
    (z : EuclideanSpace ℝ (Fin d)) :
    (circCone d hd α hα).polar.proj z =
      if ‖z‖ * Real.cos α ≤ z.ofLp ⟨0, hd⟩ then 0
      else if z.ofLp ⟨0, hd⟩ ≤ -‖z‖ * Real.sin α then z
      else
        let e₀ := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
        let z' := z - z.ofLp ⟨0, hd⟩ • e₀
        (-z.ofLp ⟨0, hd⟩ * Real.sin α + ‖z'‖ * Real.cos α) •
          (-Real.sin α • e₀ + Real.cos α • (‖z'‖⁻¹ • z')) := by
  by_cases h1 : ‖z‖ * Real.cos α ≤ z.ofLp ⟨0, hd⟩
  · rw [ite_eq_left h1]; exact (proj_circCone_of_mem h1).2
  · rw [ite_eq_right h1]
    by_cases h2 : z.ofLp ⟨0, hd⟩ ≤ -‖z‖ * Real.sin α
    · rw [ite_eq_left h2]; exact (proj_circCone_of_mem_polar h2).2
    · rw [ite_eq_right h2]
      exact (proj_circCone_of_between (lt_of_not_ge h2) (lt_of_not_ge h1)).2.2.2.2

/-- Squared norm of the projection of a unit vector with first coordinate `t` onto
`\mathrm{Circ}_d(\alpha)`. -/
def circProjSq (α t : ℝ) : ℝ :=
  if Real.cos α ≤ t then 1
  else if t ≤ -Real.sin α then 0
  else (t * Real.cos α + Real.sqrt (1 - t ^ 2) * Real.sin α) ^ 2

/-- Definitional unfolding of `circProjSq`. -/
lemma circProjSq_def (α t : ℝ) :
    circProjSq α t =
      if Real.cos α ≤ t then 1
      else if t ≤ -Real.sin α then 0
      else (t * Real.cos α + Real.sqrt (1 - t ^ 2) * Real.sin α) ^ 2 :=
  rfl

/-- On the unit sphere, the squared norm of the projection onto `circCone d hd α hα` depends only
on the first coordinate `u.val ⟨0, hd⟩`. -/
theorem norm_sq_proj_circCone_unit {d : ℕ} {hd : 1 ≤ d} {α : ℝ}
    {hα : α ∈ Set.Ioo 0 (Real.pi / 2)} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖(circCone d hd α hα).proj (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      circProjSq α ((u : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, hd⟩) := by
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
  let t : ℝ := (u : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, hd⟩
  rw [circProjSq_def]
  by_cases h1 : Real.cos α ≤ t
  · have h1' : ‖(u : EuclideanSpace ℝ (Fin d))‖ * Real.cos α ≤ t := by simpa [hu_norm] using h1
    rw [ite_eq_left h1, (proj_circCone_of_mem h1').1, hu_norm, one_pow]
  · rw [ite_eq_right h1]
    by_cases h2 : t ≤ -Real.sin α
    · have h2' : t ≤ -‖(u : EuclideanSpace ℝ (Fin d))‖ * Real.sin α := by
        simpa [hu_norm] using h2
      rw [ite_eq_left h2, (proj_circCone_of_mem_polar h2').1, norm_zero, zero_pow two_ne_zero]
    · rw [ite_eq_right h2]
      have h1' : t < ‖(u : EuclideanSpace ℝ (Fin d))‖ * Real.cos α := by
        simpa [hu_norm] using lt_of_not_ge h1
      have h2' : -‖(u : EuclideanSpace ℝ (Fin d))‖ * Real.sin α < t := by
        simpa [hu_norm] using lt_of_not_ge h2
      have hb := proj_circCone_of_between (hα := hα) h2' h1'
      set z' := (u : EuclideanSpace ℝ (Fin d)) - t • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have hz'_pos : 0 < ‖z'‖ := hb.1
      have hz'_sqrt : ‖z'‖ = Real.sqrt (1 - t ^ 2) := by
        have hnsq := norm_sq_eq_zero_coord_add_orthPart hd (u : EuclideanSpace ℝ (Fin d))
        rw [hu_norm, one_pow] at hnsq
        rw [← Real.sqrt_sq (norm_nonneg z'), show ‖z'‖ ^ 2 = 1 - t ^ 2 by
          change ‖orthPart hd _‖ ^ 2 = _; linarith]
      have hv_norm : ‖‖z'‖⁻¹ • z'‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz'_pos.le), inv_mul_cancel₀ hz'_pos.ne']
      have hv_orth : inner ℝ (axisUnit hd) (‖z'‖⁻¹ • z') = 0 := by
        rw [real_inner_smul_right]
        change ‖z'‖⁻¹ * inner ℝ (axisUnit hd) (orthPart hd (u : EuclideanSpace ℝ (Fin d))) = 0
        rw [inner_axisUnit_orthPart, mul_zero]
      have huw_norm : ‖Real.cos α • axisUnit hd + Real.sin α • (‖z'‖⁻¹ • z')‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_linComb_axisUnit_orth hd hv_norm hv_orth,
          Real.cos_sq_add_sin_sq, Real.sqrt_one]
      rw [hb.2.2.2.1]
      change ‖(t * Real.cos α + ‖z'‖ * Real.sin α) •
          (Real.cos α • axisUnit hd + Real.sin α • (‖z'‖⁻¹ • z'))‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg hb.2.1.le, huw_norm, mul_one, hz'_sqrt]

/-- On the unit sphere, the squared norm of the polar projection of `circCone d hd α hα` equals
`1 - circProjSq α (u.val ⟨0, hd⟩)`. -/
theorem norm_sq_polar_proj_circCone_unit {d : ℕ} {hd : 1 ≤ d} {α : ℝ}
    {hα : α ∈ Set.Ioo 0 (Real.pi / 2)} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖(circCone d hd α hα).polar.proj (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      1 - circProjSq α ((u : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, hd⟩) := by
  have hpyth := (circCone d hd α hα).norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq
    (u : EuclideanSpace ℝ (Fin d))
  rw [norm_eq_of_mem_sphere u, one_pow, norm_sq_proj_circCone_unit] at hpyth
  linarith

end CircularConeGeometry

/-! ### Laplace evaluation and intrinsic volumes of `\mathrm{Circ}_4(\pi / 3)` -/

section CircularConeIntrinsicVolumes

private lemma circProjSq_mem_Icc {α t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    circProjSq α t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [circProjSq_def]
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨sq_nonneg _, ?_⟩
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hcs :
        (t * Real.cos α + Real.sqrt (1 - t ^ 2) * Real.sin α) ^ 2 ≤
          (t ^ 2 + Real.sqrt (1 - t ^ 2) ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
      nlinarith [sq_nonneg (t * Real.sin α - Real.sqrt (1 - t ^ 2) * Real.cos α)]
    rw [Real.sq_sqrt h1t, Real.cos_sq_add_sin_sq] at hcs
    linarith

private lemma measurable_circProjSq (α : ℝ) : Measurable (circProjSq α) := by
  have heq : circProjSq α = fun t ↦
      if Real.cos α ≤ t then 1
      else if t ≤ -Real.sin α then 0
      else (t * Real.cos α + Real.sqrt (1 - t ^ 2) * Real.sin α) ^ 2 := rfl
  rw [heq]
  refine Measurable.ite measurableSet_Ici measurable_const
    (Measurable.ite measurableSet_Iic measurable_const ?_)
  fun_prop

private lemma intervalIntegral_sin_sq (a b : ℝ) :
    ∫ θ in a..b, Real.sin θ ^ 2 = (b - a) / 2 - (Real.sin (2 * b) - Real.sin (2 * a)) / 4 := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt F (Real.sin θ ^ 2) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      (((Real.hasDerivAt_sin (2 * θ)).comp θ
        ((hasDerivAt_id θ).const_mul 2)).div_const 4).congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [two_mul, Real.cos_add, ← sq, ← sq, Real.cos_sq']; ring
    rw [hcos2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 2).intervalIntegrable a b)]
  dsimp [F]; ring

private lemma sqrt_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
  calc
    a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by
      rw [Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a * b) := by congr 1; field_simp [ha.ne']

private lemma tendsto_w_div_add_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun w : ℝ ↦ w / (c * (a + b * w ^ 2))) atTop (𝓝 0) := by
  have hbw : Tendsto (fun w : ℝ ↦ b * w) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hb tendsto_id
  have haw : Tendsto (fun w : ℝ ↦ a * w⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul a)
  have hden : Tendsto (fun w : ℝ ↦ c * (a * w⁻¹ + b * w)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (Filter.Tendsto.add_atTop haw hbw)
  refine (tendsto_inv_atTop_zero.comp hden).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  dsimp only [Function.comp_apply]
  field_simp [hw.ne']

private lemma integral_Ioi_inv_add_sq_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun w : ℝ ↦ 1 / (a + b * w ^ 2) ^ 2) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), 1 / (a + b * w ^ 2) ^ 2 = Real.pi / (4 * a * Real.sqrt (a * b)) := by
  let c : ℝ := Real.sqrt (b / a)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hb ha)
  have hc_sq : c ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
  have hcs : a * c = Real.sqrt (a * b) := sqrt_mul_sqrt_div ha hb
  have hc_eq : c / (2 * a * Real.sqrt (a * b)) = 1 / (2 * a ^ 2) := by
    have hsqrt_ab : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
    field_simp [ha.ne', hsqrt_ab]
    nlinarith [hcs]
  let F : ℝ → ℝ := fun w ↦
    w / (2 * a * (a + b * w ^ 2)) + (2 * a * Real.sqrt (a * b))⁻¹ * Real.arctan (c * w)
  have hden : ∀ w : ℝ, a + b * w ^ 2 ≠ 0 := fun w ↦ by positivity
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (1 / (a + b * w ^ 2) ^ 2) w := fun w _ ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ 2 * a * (a + b * x ^ 2)) (4 * a * b * w) w := by
      have h0 : HasDerivAt (fun x : ℝ ↦ a + b * x ^ 2) (2 * b * w) w :=
        (((hasDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
      exact (h0.const_mul (2 * a)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x : ℝ ↦ x / (2 * a * (a + b * x ^ 2)))
        ((1 * (2 * a * (a + b * w ^ 2)) - w * (4 * a * b * w)) /
          (2 * a * (a + b * w ^ 2)) ^ 2) w :=
      (hasDerivAt_id w).div hq (by positivity)
    have h2 : HasDerivAt (fun x : ℝ ↦ (2 * a * Real.sqrt (a * b))⁻¹ * Real.arctan (c * x))
        ((2 * a * Real.sqrt (a * b))⁻¹ * (c * (1 + (c * w) ^ 2)⁻¹)) w :=
      (((Real.hasDerivAt_arctan (c * w)).comp w
        ((hasDerivAt_id w).const_mul c)).congr_deriv (by simp; ring)).const_mul _
    refine (h1.add h2).congr_deriv ?_
    have hcw : 1 + (c * w) ^ 2 = (a + b * w ^ 2) / a := by
      rw [mul_pow, hc_sq]; field_simp [ha.ne']
    rw [hcw, inv_div]
    have h1s : (1 * (2 * a * (a + b * w ^ 2)) - w * (4 * a * b * w)) /
        (2 * a * (a + b * w ^ 2)) ^ 2 = (a - b * w ^ 2) / (2 * a * (a + b * w ^ 2) ^ 2) := by
      field_simp [ha.ne', hden w]; ring
    have h2s : (2 * a * Real.sqrt (a * b))⁻¹ * (c * (a / (a + b * w ^ 2))) =
        (a + b * w ^ 2) / (2 * a * (a + b * w ^ 2) ^ 2) := by
      calc
        (2 * a * Real.sqrt (a * b))⁻¹ * (c * (a / (a + b * w ^ 2)))
          = (c / (2 * a * Real.sqrt (a * b))) * (a / (a + b * w ^ 2)) := by ring
        _ = (1 / (2 * a ^ 2)) * (a / (a + b * w ^ 2)) := by rw [hc_eq]
        _ = (a + b * w ^ 2) / (2 * a * (a + b * w ^ 2) ^ 2) := by field_simp [ha.ne', hden w]
    rw [h1s, h2s]; field_simp [ha.ne', hden w]; ring
  have hnonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (a + b * w ^ 2) ^ 2 := fun _ _ ↦ by positivity
  have hlim1 := tendsto_w_div_add_sq ha hb (by positivity : 0 < 2 * a)
  have hlim2 : Tendsto (fun w : ℝ ↦ (2 * a * Real.sqrt (a * b))⁻¹ * Real.arctan (c * w)) atTop
      (𝓝 ((2 * a * Real.sqrt (a * b))⁻¹ * (Real.pi / 2))) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (Filter.Tendsto.const_mul_atTop hc_pos tendsto_id)).const_mul _
  have hlim : Tendsto F atTop (𝓝 (Real.pi / (4 * a * Real.sqrt (a * b)))) := by
    have hadd := hlim1.add hlim2
    rw [show (0 : ℝ) + (2 * a * Real.sqrt (a * b))⁻¹ * (Real.pi / 2) =
      Real.pi / (4 * a * Real.sqrt (a * b)) by ring] at hadd
    exact hadd
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim]
  simp [F]

private lemma integral_Ioi_id_div_add_sq_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun w : ℝ ↦ w / (a + b * w ^ 2) ^ 2) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), w / (a + b * w ^ 2) ^ 2 = (2 * a * b)⁻¹ := by
  let F : ℝ → ℝ := fun w ↦ -(2 * b * (a + b * w ^ 2))⁻¹
  have hden : ∀ w : ℝ, a + b * w ^ 2 ≠ 0 := fun w ↦ by positivity
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (w / (a + b * w ^ 2) ^ 2) w :=
    fun w _ ↦ by
      have hq : HasDerivAt (fun x : ℝ ↦ 2 * b * (a + b * x ^ 2)) (4 * b ^ 2 * w) w := by
        have h0 : HasDerivAt (fun x : ℝ ↦ a + b * x ^ 2) (2 * b * w) w :=
          (((hasDerivAt_pow 2 w).const_mul b).const_add a).congr_deriv (by simp; ring)
        exact (h0.const_mul (2 * b)).congr_deriv (by ring)
      refine (hq.inv (by positivity)).neg.congr_deriv ?_
      field_simp [hb.ne', hden w]; ring
  have hnonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ w / (a + b * w ^ 2) ^ 2 :=
    fun w (hw : 0 < w) ↦ div_nonneg hw.le (sq_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun w : ℝ ↦ 2 * b * (a + b * w ^ 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_left _ a
          (Filter.Tendsto.const_mul_atTop hb (tendsto_pow_atTop two_ne_zero)))
    simpa [F] using (tendsto_inv_atTop_zero.comp hpow).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim]
  simp only [F, zero_pow two_ne_zero, mul_zero, add_zero, sub_neg_eq_add, zero_add]
  ring

private lemma integral_Ioi_sq_div_add_sq_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun w : ℝ ↦ w ^ 2 / (a + b * w ^ 2) ^ 2) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), w ^ 2 / (a + b * w ^ 2) ^ 2 =
        Real.pi / (4 * b * Real.sqrt (a * b)) := by
  let φ : ℝ → ℝ := fun u ↦ (a / b) * u⁻¹
  have himg : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨(a / b) * w⁻¹, Set.mem_Ioi.mpr (mul_pos (div_pos ha hb)
      (inv_pos.mpr (Set.mem_Ioi.mp hw))), ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact Set.mem_Ioi.mpr (mul_pos (div_pos ha hb) (inv_pos.mpr (Set.mem_Ioi.mp hu)))
    · dsimp [φ]; field_simp [ha.ne', hb.ne', (Set.mem_Ioi.mp hw).ne']
  have hinj : InjOn φ (Set.Ioi 0) := fun u₁ (hu₁ : 0 < u₁) u₂ (hu₂ : 0 < u₂) h ↦ by
    dsimp [φ] at h
    exact inv_injective (mul_left_cancel₀ (div_pos ha hb).ne' h)
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-(a / b) * (u ^ 2)⁻¹) (Set.Ioi 0) u :=
    fun u (hu : 0 < u) ↦ by
      have hd := (hasDerivAt_inv hu.ne').const_mul (a / b)
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hcongr :
      Set.EqOn (fun u : ℝ ↦ |-(a / b) * (u ^ 2)⁻¹| • (φ u ^ 2 / (a + b * φ u ^ 2) ^ 2))
        (fun u : ℝ ↦ (a / b) * (1 / (a + b * u ^ 2) ^ 2)) (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
    have hden1 : a + b * u ^ 2 ≠ 0 := by positivity
    have hden2 : a + b * ((a / b) * u⁻¹) ^ 2 ≠ 0 := by positivity
    have hpos_val : 0 < (a / b) * (u ^ 2)⁻¹ :=
      mul_pos (div_pos ha hb) (inv_pos.mpr (sq_pos_of_pos hu))
    have habs : |-(a / b) * (u ^ 2)⁻¹| = (a / b) * (u ^ 2)⁻¹ := by
      rw [neg_mul, abs_neg, abs_of_pos hpos_val]
    dsimp [φ]
    rw [habs]
    field_simp [ha.ne', hb.ne', hu.ne', hden1, hden2]
    ring
  have hbase := integral_Ioi_inv_add_sq_sq ha hb
  have hint_eq : IntegrableOn (fun w : ℝ ↦ w ^ 2 / (a + b * w ^ 2) ^ 2) (Set.Ioi 0) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact (hbase.1.const_mul (a / b)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ (hcongr hu).symm)
  refine ⟨hint_eq, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hbase.2]
  field_simp [ha.ne', hb.ne']

private lemma image_pi_div_three_add_arctan_Ioi :
    (fun w : ℝ ↦ Real.pi / 3 + Real.arctan w) '' Set.Ioi 0 =
      Set.Ioo (Real.pi / 3) (5 * Real.pi / 6) := by
  ext θ
  constructor
  · rintro ⟨w, hw : 0 < w, rfl⟩
    have h1 : 0 < Real.arctan w := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono hw
    exact ⟨by linarith, by linarith [Real.arctan_lt_pi_div_two w]⟩
  · rintro ⟨h1, h2⟩
    let φ : ℝ := θ - Real.pi / 3
    have hφ1 : 0 < φ := by dsimp [φ]; linarith
    have hφ2 : φ < Real.pi / 2 := by dsimp [φ]; linarith
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ1 (hφ2.trans (by linarith [Real.pi_pos]))
    refine ⟨Real.tan φ, by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos, ?_⟩
    dsimp only; rw [Real.arctan_tan (by linarith [Real.pi_pos]) hφ2]; dsimp [φ]; ring

private lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = (x * Real.sqrt x)⁻¹ := by
  have h1 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring, Real.rpow_neg hx.le, h1]

private lemma rpow_neg_one_half {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

private lemma circFourThirdPi_middle_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ θ in Set.Ioo (Real.pi / 3) (5 * Real.pi / 6),
        Real.sin θ ^ 2 *
          (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
            t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ) =
      ∫ w in Set.Ioi (0 : ℝ),
        ((1 / 4 : ℝ) * (w ^ 2 / ((1 + 2 * s) + (1 + 2 * t) * w ^ 2) ^ 2) +
          (Real.sqrt 3 / 2) * (w / ((1 + 2 * s) + (1 + 2 * t) * w ^ 2) ^ 2) +
          (3 / 4 : ℝ) * (1 / ((1 + 2 * s) + (1 + 2 * t) * w ^ 2) ^ 2)) := by
  let a : ℝ := 1 + 2 * s
  let b : ℝ := 1 + 2 * t
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hcos_5pi6 : Real.cos (5 * Real.pi / 6) = -Real.sin (Real.pi / 3) := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi / 3 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hmiddle :
      Set.EqOn
        (fun θ ↦ Real.sin θ ^ 2 *
          (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
            t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ))
        (fun θ ↦ Real.sin θ ^ 2 *
          (1 + 2 * (s * Real.cos (θ - Real.pi / 3) ^ 2 +
            t * Real.sin (θ - Real.pi / 3) ^ 2)) ^ (-2 : ℝ))
        (Set.Ioo (Real.pi / 3) (5 * Real.pi / 6)) := fun θ hθ ↦ by
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have hlt1 : Real.cos θ < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_icc hθ.1
    have hlt2 : -Real.sin (Real.pi / 3) < Real.cos θ := by
      rw [← hcos_5pi6]
      exact Real.strictAntiOn_cos hθ_icc ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
    have hsin_θ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1])
        (by linarith [Real.pi_pos, hθ.2])
    have hproj_eq : circProjSq (Real.pi / 3) (Real.cos θ) = Real.cos (θ - Real.pi / 3) ^ 2 := by
      rw [circProjSq_def, ite_eq_right (not_le_of_gt hlt1), ite_eq_right (not_le_of_gt hlt2)]
      have h1cos : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1cos, Real.sqrt_sq hsin_θ_pos.le, Real.cos_sub]
    have h1sub : 1 - Real.cos (θ - Real.pi / 3) ^ 2 = Real.sin (θ - Real.pi / 3) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ - Real.pi / 3)]
    dsimp only; rw [hproj_eq, h1sub]
  rw [setIntegral_congr_fun measurableSet_Ioo hmiddle, ← image_pi_div_three_add_arctan_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun w _ ↦ ((Real.hasDerivAt_arctan w).const_add (Real.pi / 3)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ Real.arctan_injective (add_left_cancel h))]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  have hp : 0 < 1 + w ^ 2 := by positivity
  have hq : 0 < a + b * w ^ 2 := by positivity
  have hsin_sq : Real.sin (Real.pi / 3 + Real.arctan w) ^ 2 =
      (w / 2 + Real.sqrt 3 / 2) ^ 2 / (1 + w ^ 2) := by
    have hsin_add : Real.sin (Real.pi / 3 + Real.arctan w) =
        (w / 2 + Real.sqrt 3 / 2) / Real.sqrt (1 + w ^ 2) := by
      rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three,
        Real.cos_arctan, Real.sin_arctan]; ring
    rw [hsin_add, div_pow, Real.sq_sqrt hp.le]
  have hrpow :
      (1 + 2 * (s * Real.cos (Real.arctan w) ^ 2 + t * Real.sin (Real.arctan w) ^ 2)) ^
        (-2 : ℝ) = (1 + w ^ 2) ^ 2 / (a + b * w ^ 2) ^ 2 := by
    rw [Real.cos_sq_arctan, Real.sin_sq_arctan]
    have hrat :
        1 + 2 * (s * (1 / (1 + w ^ 2)) + t * (w ^ 2 / (1 + w ^ 2))) =
          (a + b * w ^ 2) / (1 + w ^ 2) := by
      dsimp [a, b]; field_simp [hp.ne']; ring
    rw [hrat, Real.rpow_neg (div_pos hq hp).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, inv_div]
  rw [smul_eq_mul, abs_of_pos (div_pos zero_lt_one hp), add_sub_cancel_left, hsin_sq, hrpow]
  field_simp [hp.ne', hq.ne']
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma integral_circFourThirdPi_middle {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (2 / Real.pi) *
        ∫ θ in Set.Ioo (Real.pi / 3) (5 * Real.pi / 6),
          Real.sin θ ^ 2 *
            (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
              t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ) =
      (1 / 8 : ℝ) * (1 + 2 * s) ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(3 : ℝ) / 2) +
        circFourThirdPiV2 * (1 + 2 * s) ^ (-(2 : ℝ) / 2) * (1 + 2 * t) ^ (-(2 : ℝ) / 2) +
        (3 / 8 : ℝ) * (1 + 2 * s) ^ (-(3 : ℝ) / 2) * (1 + 2 * t) ^ (-(1 : ℝ) / 2) := by
  let a : ℝ := 1 + 2 * s
  let b : ℝ := 1 + 2 * t
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  rw [circFourThirdPi_middle_sub hs ht]
  have hi2 := integral_Ioi_sq_div_add_sq_sq ha hb
  have hi1 := integral_Ioi_id_div_add_sq_sq ha hb
  have hi0 := integral_Ioi_inv_add_sq_sq ha hb
  have h12 :
      ∫ w in Set.Ioi (0 : ℝ),
          ((1 / 4 : ℝ) * (w ^ 2 / (a + b * w ^ 2) ^ 2) +
            (Real.sqrt 3 / 2) * (w / (a + b * w ^ 2) ^ 2)) =
        (1 / 4 : ℝ) * (∫ w in Set.Ioi (0 : ℝ), w ^ 2 / (a + b * w ^ 2) ^ 2) +
          (Real.sqrt 3 / 2) * (∫ w in Set.Ioi (0 : ℝ), w / (a + b * w ^ 2) ^ 2) := by
    simpa only [Pi.add_apply, integral_const_mul] using
      integral_add (hi2.1.const_mul (1 / 4)) (hi1.1.const_mul (Real.sqrt 3 / 2))
  have h123 :
      ∫ w in Set.Ioi (0 : ℝ),
          ((1 / 4 : ℝ) * (w ^ 2 / (a + b * w ^ 2) ^ 2) +
            (Real.sqrt 3 / 2) * (w / (a + b * w ^ 2) ^ 2) +
            (3 / 4 : ℝ) * (1 / (a + b * w ^ 2) ^ 2)) =
        (∫ w in Set.Ioi (0 : ℝ),
            ((1 / 4 : ℝ) * (w ^ 2 / (a + b * w ^ 2) ^ 2) +
              (Real.sqrt 3 / 2) * (w / (a + b * w ^ 2) ^ 2))) +
          (3 / 4 : ℝ) * (∫ w in Set.Ioi (0 : ℝ), 1 / (a + b * w ^ 2) ^ 2) := by
    simpa only [Pi.add_apply, integral_const_mul] using
      integral_add ((hi2.1.const_mul (1 / 4)).add (hi1.1.const_mul (Real.sqrt 3 / 2)))
        (hi0.1.const_mul (3 / 4))
  change (2 / Real.pi) *
      (∫ w in Set.Ioi (0 : ℝ),
        ((1 / 4 : ℝ) * (w ^ 2 / (a + b * w ^ 2) ^ 2) +
          (Real.sqrt 3 / 2) * (w / (a + b * w ^ 2) ^ 2) +
          (3 / 4 : ℝ) * (1 / (a + b * w ^ 2) ^ 2))) =
    (1 / 8 : ℝ) * a ^ (-(1 : ℝ) / 2) * b ^ (-(3 : ℝ) / 2) +
      circFourThirdPiV2 * a ^ (-(2 : ℝ) / 2) * b ^ (-(2 : ℝ) / 2) +
      (3 / 8 : ℝ) * a ^ (-(3 : ℝ) / 2) * b ^ (-(1 : ℝ) / 2)
  rw [h123, h12, hi2.2, hi1.2, hi0.2]
  have hsqrt_ab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hk1 : a ^ (-(1 : ℝ) / 2) * b ^ (-(3 : ℝ) / 2) = (b * Real.sqrt (a * b))⁻¹ := by
    rw [rpow_neg_one_half ha, rpow_neg_three_halves hb, hsqrt_ab]; simp only [mul_inv_rev]; ring
  have hk2 : a ^ (-(2 : ℝ) / 2) * b ^ (-(2 : ℝ) / 2) = (a * b)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    simp only [mul_inv_rev]; ring
  have hk3 : a ^ (-(3 : ℝ) / 2) * b ^ (-(1 : ℝ) / 2) = (a * Real.sqrt (a * b))⁻¹ := by
    rw [rpow_neg_three_halves ha, rpow_neg_one_half hb, hsqrt_ab]; simp only [mul_inv_rev]; ring
  rw [mul_assoc (1 / 8 : ℝ), hk1, mul_assoc circFourThirdPiV2, hk2, mul_assoc (3 / 8 : ℝ), hk3,
    circFourThirdPiV2_def]
  have hsq : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  field_simp [Real.pi_ne_zero, ha.ne', hb.ne', hsq]; ring

private lemma arccos_mem_Ioo_pi {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    Real.arccos y ∈ Set.Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (Real.arccos_nonneg y) fun h ↦ ?_,
    lt_of_le_of_ne (Real.arccos_le_pi y) fun h ↦ ?_⟩
  · have hc := congrArg Real.cos h
    rw [Real.cos_arccos hy1.le hy2.le, Real.cos_zero] at hc; linarith
  · have hc := congrArg Real.cos h
    rw [Real.cos_arccos hy1.le hy2.le, Real.cos_pi] at hc; linarith

private lemma image_one_add_cos_div_two_Ioo :
    (fun θ : ℝ ↦ (1 + Real.cos θ) / 2) '' Set.Ioo 0 Real.pi = Set.Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
    have hlt1 : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hθ_icc hθ.1
    have hlt2 : -1 < Real.cos θ := by
      simpa using Real.strictAntiOn_cos hθ_icc ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨Real.arccos (2 * x - 1), arccos_mem_Ioo_pi (by linarith) (by linarith), ?_⟩
    dsimp only; rw [Real.cos_arccos (by linarith) (by linarith)]; ring

private lemma integral_circFourThirdPi_gaussian_to_sphere {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin 4),
        Real.exp (-s * ‖circFourThirdPi.proj z‖ ^ 2 - t * ‖circFourThirdPi.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (1 + 2 * (s * circProjSq (Real.pi / 3) ((u : EuclideanSpace ℝ (Fin 4)).ofLp 0) +
          t * (1 - circProjSq (Real.pi / 3) ((u : EuclideanSpace ℝ (Fin 4)).ofLp 0)))) ^ (-2 : ℝ)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨axisUnit (by omega : 1 ≤ 4), by
    rw [mem_sphere_zero_iff_norm, norm_axisUnit]⟩
  let Φ₁ : EuclideanSpace ℝ (Fin 4) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ :=
    fun z ↦ (TauCeti.sphereDirection e z, ‖z‖)
  let Φ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ := Prod.map id (fun r : ℝ ↦ r ^ 2)
  have hΦ₁ : Measurable Φ₁ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  have hΦ₂ : Measurable Φ₂ := measurable_id.prodMap (measurable_id.pow_const 2)
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (4 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) zero_lt_one
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (4 : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hmap_sq :
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 4))).map (Φ₂ ∘ Φ₁) =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).prod
          (TauCeti.Probability.chiSquaredMeasure (4 : ℝ)) := by
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = (4 : ℝ) := by simp
    have hmp :
        Measure.map Φ₂
            ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).prod
              (TauCeti.Probability.chiMeasure (4 : ℝ) 1)) =
          ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).map id).prod
            ((TauCeti.Probability.chiMeasure (4 : ℝ) 1).map fun r : ℝ ↦ r ^ 2) :=
      (Measure.map_prod_map _ _ measurable_id (measurable_id.pow_const 2)).symm
    rw [← Measure.map_map hΦ₂ hΦ₁,
      TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e, hfin, hmp, Measure.map_id,
      TauCeti.Probability.chiMeasure_map_sq zero_lt_one]
    simp only [one_pow, one_mul, Measure.map_id']
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → ℝ := fun p ↦
    Real.exp (-p.2 * (s * ‖circFourThirdPi.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      t * ‖circFourThirdPi.polar.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2))
  have hg_meas : Measurable g := by
    refine Real.continuous_exp.measurable.comp (measurable_snd.neg.mul ?_)
    have h1 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ ↦
        ‖circFourThirdPi.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 :=
      ((circFourThirdPi.continuous_proj.comp continuous_subtype_val).norm.pow 2).comp
        continuous_fst |>.measurable
    have h2 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ ↦
        ‖circFourThirdPi.polar.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 :=
      ((circFourThirdPi.polar.continuous_proj.comp continuous_subtype_val).norm.pow 2).comp
        continuous_fst |>.measurable
    exact (measurable_const.mul h1).add (measurable_const.mul h2)
  have hg_int :
      Integrable g ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).prod
        (TauCeti.Probability.chiSquaredMeasure (4 : ℝ))) := by
    refine Integrable.of_mem_Icc (a := -1) (b := 1) hg_meas.aemeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_nonneg_chiSquaredMeasure (4 : ℝ))] with p hp
    have hle1 : Real.exp (-p.2 * (s * ‖circFourThirdPi.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
        t * ‖circFourThirdPi.polar.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ p.2 * (s * ‖circFourThirdPi.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
          t * ‖circFourThirdPi.polar.proj (p.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2) :=
        mul_nonneg hp (by positivity)
      linarith
    have hge0 : 0 ≤ g p := Real.exp_nonneg _
    exact ⟨by linarith, hle1⟩
  have hfn :
      (fun z : EuclideanSpace ℝ (Fin 4) ↦
        Real.exp (-s * ‖circFourThirdPi.proj z‖ ^ 2 - t * ‖circFourThirdPi.polar.proj z‖ ^ 2)) =
        fun z ↦ g ((Φ₂ ∘ Φ₁) z) := by
    funext z
    have hz := TauCeti.norm_smul_sphereDirection e z
    have hp1 : circFourThirdPi.proj z =
        ‖z‖ • circFourThirdPi.proj (TauCeti.sphereDirection e z : EuclideanSpace ℝ (Fin 4)) := by
      conv_lhs => rw [← hz]
      exact circFourThirdPi.proj_smul_of_nonneg (norm_nonneg z) _
    have hp2 : circFourThirdPi.polar.proj z =
        ‖z‖ • circFourThirdPi.polar.proj
          (TauCeti.sphereDirection e z : EuclideanSpace ℝ (Fin 4)) := by
      conv_lhs => rw [← hz]
      exact circFourThirdPi.polar.proj_smul_of_nonneg (norm_nonneg z) _
    dsimp [g, Φ₁, Φ₂]
    rw [hp1, hp2, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg z), mul_pow, mul_pow]
    congr 1; ring
  rw [hfn, ← integral_map (hΦ₂.comp hΦ₁).aemeasurable hg_meas.aestronglyMeasurable, hmap_sq,
    integral_prod _ hg_int]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hc : 0 ≤ s * ‖circFourThirdPi.proj (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      t * ‖circFourThirdPi.polar.proj (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by positivity
  have hchi := ProbabilityTheory.integral_exp_neg_mul_chiSquaredMeasure 4 hc
  simp only [Nat.cast_ofNat] at hchi
  dsimp only
  have hproj1 :
      ‖circFourThirdPi.proj (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        circProjSq (Real.pi / 3) ((u : EuclideanSpace ℝ (Fin 4)).ofLp 0) :=
    norm_sq_proj_circCone_unit (hd := by omega) (hα := pi_div_three_mem_Ioo) u
  have hproj2 :
      ‖circFourThirdPi.polar.proj (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        1 - circProjSq (Real.pi / 3) ((u : EuclideanSpace ℝ (Fin 4)).ofLp 0) :=
    norm_sq_polar_proj_circCone_unit (hd := by omega) (hα := pi_div_three_mem_Ioo) u
  rw [show (fun y : ℝ ↦ g (u, y)) = fun y : ℝ ↦
      Real.exp (-(s * ‖circFourThirdPi.proj (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
        t * ‖circFourThirdPi.polar.proj (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2) * y) from by
      funext y; dsimp [g]; rw [neg_mul, neg_mul, mul_comm y], hchi, hproj1, hproj2]
  norm_num

private lemma integral_circFourThirdPi_sphere {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin 4),
        Real.exp (-s * ‖circFourThirdPi.proj z‖ ^ 2 - t * ‖circFourThirdPi.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      (2 / Real.pi) *
        ∫ θ in Set.Ioo 0 Real.pi,
          Real.sin θ ^ 2 *
            (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
              t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ) := by
  let F : ℝ → ℝ := fun v ↦
    (1 + 2 * (s * circProjSq (Real.pi / 3) v + t * (1 - circProjSq (Real.pi / 3) v))) ^ (-2 : ℝ)
  have hF_meas : Measurable F := by
    refine Measurable.pow_const ?_ (-2 : ℝ)
    exact measurable_const.add (measurable_const.mul ((measurable_const.mul
      (measurable_circProjSq (Real.pi / 3))).add
        (measurable_const.mul (measurable_const.sub (measurable_circProjSq (Real.pi / 3))))))
  have hstep2 :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F (u.val 0)
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)))) =
        (8 / Real.pi) *
          ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ)) * F (-1 + 2 * x) := by
    have hcoord := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin 4) (0 : Fin 4)
    have hcard : ((Fintype.card (Fin 4) : ℝ) - 1) / 2 = (3 / 2 : ℝ) := by norm_num
    rw [hcard] at hcoord
    rw [← integral_map (by fun_prop) hF_meas.aestronglyMeasurable, hcoord,
      integral_map (by fun_prop) hF_meas.aestronglyMeasurable,
      TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul
        (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3 / 2),
      ProbabilityTheory.beta_three_halves_three_halves, one_div_div, smul_eq_mul]
    simp only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, smul_eq_mul]
  have hstep3 :
      (8 / Real.pi) *
          ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ)) * F (-1 + 2 * x) =
        (2 / Real.pi) *
          ∫ θ in Set.Ioo 0 Real.pi, Real.sin θ ^ 2 * F (Real.cos θ) := by
    have hinj_φ : InjOn (fun θ : ℝ ↦ (1 + Real.cos θ) / 2) (Set.Ioo 0 Real.pi) :=
      fun θ₁ hθ₁ θ₂ hθ₂ h ↦ Real.injOn_cos (Set.Ioo_subset_Icc_self hθ₁)
        (Set.Ioo_subset_Icc_self hθ₂) (by linarith)
    rw [← image_one_add_cos_div_two_Ioo,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun θ _ ↦ (((Real.hasDerivAt_cos θ).const_add 1).div_const 2).hasDerivWithinAt)
        hinj_φ
        (fun x ↦ (x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ)) * F (-1 + 2 * x))]
    have hcongr :
        Set.EqOn
          (fun θ : ℝ ↦
            |(-Real.sin θ) / 2| •
              (((1 + Real.cos θ) / 2) ^ (1 / 2 : ℝ) *
                (1 - (1 + Real.cos θ) / 2) ^ (1 / 2 : ℝ) *
                F (-1 + 2 * ((1 + Real.cos θ) / 2))))
          (fun θ : ℝ ↦ (1 / 4 : ℝ) * (Real.sin θ ^ 2 * F (Real.cos θ)))
          (Set.Ioo 0 Real.pi) := fun θ hθ ↦ by
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have h1 : |(-Real.sin θ) / 2| = Real.sin θ / 2 := by
        rw [neg_div, abs_neg, abs_of_pos (div_pos hsin_pos zero_lt_two)]
      have h2 : ((1 + Real.cos θ) / 2) ^ (1 / 2 : ℝ) *
          (1 - (1 + Real.cos θ) / 2) ^ (1 / 2 : ℝ) = Real.sin θ / 2 := by
        have hx0 : 0 ≤ (1 + Real.cos θ) / 2 := by linarith [Real.neg_one_le_cos θ]
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hx0]
        have hmul : (1 + Real.cos θ) / 2 * (1 - (1 + Real.cos θ) / 2) = (Real.sin θ / 2) ^ 2 := by
          have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
          ring_nf; rw [hsc]; ring
        rw [hmul, Real.sqrt_sq (div_nonneg hsin_pos.le zero_le_two)]
      dsimp only
      rw [smul_eq_mul, h1, h2, show -1 + 2 * ((1 + Real.cos θ) / 2) = Real.cos θ by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    ring
  exact (integral_circFourThirdPi_gaussian_to_sphere hs ht).trans (hstep2.trans hstep3)

private lemma integrableOn_circFourThirdPi_theta {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntegrableOn
      (fun θ : ℝ ↦ Real.sin θ ^ 2 *
        (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
          t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ))
      (Set.Ioo 0 Real.pi) := by
  let p : ℝ → ℝ := fun θ ↦ circProjSq (Real.pi / 3) (Real.cos θ)
  have hp_meas : Measurable p :=
    (measurable_circProjSq (Real.pi / 3)).comp Real.continuous_cos.measurable
  let h : ℝ → ℝ := fun θ ↦
    Real.sin θ ^ 2 * (1 + 2 * (s * p θ + t * (1 - p θ))) ^ (-2 : ℝ)
  have h_meas : Measurable h :=
    (Real.continuous_sin.pow 2).measurable.mul
      ((measurable_const.add (measurable_const.mul ((measurable_const.mul hp_meas).add
        (measurable_const.mul (measurable_const.sub hp_meas))))).pow_const (-2 : ℝ))
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  refine Integrable.of_mem_Icc (a := -1) (b := 1) h_meas.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
  have hp_icc := circProjSq_mem_Icc (α := Real.pi / 3)
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hbase : 1 ≤ 1 + 2 * (s * p θ + t * (1 - p θ)) := by
    have hnn : 0 ≤ s * p θ + t * (1 - p θ) :=
      add_nonneg (mul_nonneg hs hp_icc.1) (mul_nonneg ht (sub_nonneg.mpr hp_icc.2))
    linarith
  have hrpow_le : (1 + 2 * (s * p θ + t * (1 - p θ))) ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg (by linarith), inv_le_one_iff₀]
    exact Or.inr (Real.one_le_rpow hbase (by norm_num))
  have hrpow_nn : 0 ≤ (1 + 2 * (s * p θ + t * (1 - p θ))) ^ (-2 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hsin_le : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hval_le : h θ ≤ 1 := by dsimp [h]; nlinarith [sq_nonneg (Real.sin θ)]
  exact ⟨by linarith [mul_nonneg (sq_nonneg (Real.sin θ)) hrpow_nn], hval_le⟩

/-- Exact 4th-degree conic intrinsic volume `v_3(\mathrm{Circ}_4(\pi / 3)) = 3 / 8`. -/
def circFourThirdPiV3 : ℝ := 3 / 8

/-- Definitional unfolding of `circFourThirdPiV3`. -/
lemma circFourThirdPiV3_def : circFourThirdPiV3 = 3 / 8 := rfl

/-- Exact 4th-degree conic intrinsic volume
`v_4(\mathrm{Circ}_4(\pi / 3)) = 1 / 3 - \sqrt{3} / (4 \pi)`. -/
def circFourThirdPiV4 : ℝ := 1 / 3 - Real.sqrt 3 / (4 * Real.pi)

/-- Definitional unfolding of `circFourThirdPiV4`. -/
lemma circFourThirdPiV4_def :
    circFourThirdPiV4 = 1 / 3 - Real.sqrt 3 / (4 * Real.pi) := rfl

private lemma integral_circFourThirdPi_left (s t : ℝ) :
    (2 / Real.pi) * ∫ θ in Set.Ioo 0 (Real.pi / 3),
        Real.sin θ ^ 2 *
          (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
            t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ) =
      circFourThirdPiV4 * (1 + 2 * s) ^ (-(4 : ℝ) / 2) * (1 + 2 * t) ^ (-(0 : ℝ) / 2) := by
  have hpi3 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have heq : Set.EqOn
      (fun θ ↦ Real.sin θ ^ 2 *
        (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
          t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ))
      (fun θ ↦ Real.sin θ ^ 2 * (1 + 2 * s) ^ (-2 : ℝ))
      (Set.Ioo 0 (Real.pi / 3)) := fun θ hθ ↦ by
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, by linarith [Real.pi_pos, hθ.2]⟩
    have hcos_gt : Real.cos (Real.pi / 3) < Real.cos θ :=
      Real.strictAntiOn_cos hθ_icc ⟨hpi3, by linarith [Real.pi_pos]⟩ hθ.2
    dsimp only; rw [circProjSq_def, ite_eq_left hcos_gt.le]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi3, intervalIntegral_sin_sq]
  have hsin_2pi3 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hsin_2pi3, mul_zero, Real.sin_zero, sub_zero, sub_zero, circFourThirdPiV4_def,
    show (1 + 2 * s) ^ (-(4 : ℝ) / 2) = (1 + 2 * s) ^ (-2 : ℝ) by norm_num,
    show (1 + 2 * t) ^ (-(0 : ℝ) / 2) = 1 by norm_num, mul_one]
  field_simp [Real.pi_ne_zero]

private lemma integral_circFourThirdPi_right (s t : ℝ) :
    (2 / Real.pi) * ∫ θ in Set.Ioo (5 * Real.pi / 6) Real.pi,
        Real.sin θ ^ 2 *
          (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
            t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ) =
      circFourThirdPiV0 * (1 + 2 * s) ^ (-(0 : ℝ) / 2) * (1 + 2 * t) ^ (-(4 : ℝ) / 2) := by
  have hpi : 5 * Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_5pi6 : Real.cos (5 * Real.pi / 6) = -Real.sin (Real.pi / 3) := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi / 3 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hlt_5pi6 : -Real.sin (Real.pi / 3) < Real.cos (Real.pi / 3) := by
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have heq : Set.EqOn
      (fun θ ↦ Real.sin θ ^ 2 *
        (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
          t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ))
      (fun θ ↦ Real.sin θ ^ 2 * (1 + 2 * t) ^ (-2 : ℝ))
      (Set.Ioo (5 * Real.pi / 6) Real.pi) := fun θ hθ ↦ by
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
    have hcos_lt : Real.cos θ < -Real.sin (Real.pi / 3) := by
      rw [← hcos_5pi6]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_icc hθ.1
    have hnot : ¬ Real.cos (Real.pi / 3) ≤ Real.cos θ := by linarith
    dsimp only; rw [circProjSq_def, ite_eq_right hnot, ite_eq_left hcos_lt.le]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi, intervalIntegral_sin_sq]
  have hsin_5pi3 : Real.sin (2 * (5 * Real.pi / 6)) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * (5 * Real.pi / 6) = (2 * Real.pi / 3) + Real.pi by ring, Real.sin_add_pi,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [Real.sin_two_pi, hsin_5pi3, circFourThirdPiV0_def,
    show (1 + 2 * t) ^ (-(4 : ℝ) / 2) = (1 + 2 * t) ^ (-2 : ℝ) by norm_num,
    show (1 + 2 * s) ^ (-(0 : ℝ) / 2) = 1 by norm_num, mul_one]
  field_simp [Real.pi_ne_zero]; ring

/-- Exact bivariate Laplace identity for `\mathrm{Circ}_4(\pi / 3)` under `stdGaussian`:
equals the chi-squared Laplace mixture with weights
`(v_0, v_1, v_2, v_3, v_4) = (1/6 - √3/(4π), 1/8, √3/(2π), 3/8, 1/3 - √3/(4π))`. -/
theorem laplace_circFourThirdPi {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin 4),
        Real.exp (-s * ‖circFourThirdPi.proj z‖ ^ 2 - t * ‖circFourThirdPi.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      circFourThirdPiV0 * (1 + 2 * s) ^ (-(0 : ℝ) / 2) * (1 + 2 * t) ^ (-(4 : ℝ) / 2) +
        circFourThirdPiV1 * (1 + 2 * s) ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(3 : ℝ) / 2) +
        circFourThirdPiV2 * (1 + 2 * s) ^ (-(2 : ℝ) / 2) * (1 + 2 * t) ^ (-(2 : ℝ) / 2) +
        circFourThirdPiV3 * (1 + 2 * s) ^ (-(3 : ℝ) / 2) * (1 + 2 * t) ^ (-(1 : ℝ) / 2) +
        circFourThirdPiV4 * (1 + 2 * s) ^ (-(4 : ℝ) / 2) * (1 + 2 * t) ^ (-(0 : ℝ) / 2) := by
  rw [integral_circFourThirdPi_sphere hs ht]
  let h : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2 *
    (1 + 2 * (s * circProjSq (Real.pi / 3) (Real.cos θ) +
      t * (1 - circProjSq (Real.pi / 3) (Real.cos θ)))) ^ (-2 : ℝ)
  have h_int := integrableOn_circFourThirdPi_theta hs ht
  have hpi3 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have h5pi6 : Real.pi / 3 ≤ 5 * Real.pi / 6 := by linarith [Real.pi_pos]
  have hpi : 5 * Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
  have hi_0_pi3 : IntervalIntegrable h volume 0 (Real.pi / 3) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi3).mpr
      (h_int.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos])))
  have hi_pi3_5pi6 : IntervalIntegrable h volume (Real.pi / 3) (5 * Real.pi / 6) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h5pi6).mpr
      (h_int.mono_set (Set.Ioo_subset_Ioo hpi3 (by linarith [Real.pi_pos])))
  have hi_5pi6_pi : IntervalIntegrable h volume (5 * Real.pi / 6) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).mpr
      (h_int.mono_set (Set.Ioo_subset_Ioo (by positivity) le_rfl))
  have hsplit :
      ∫ θ in Set.Ioo 0 Real.pi, h θ =
        (∫ θ in Set.Ioo 0 (Real.pi / 3), h θ) +
          (∫ θ in Set.Ioo (Real.pi / 3) (5 * Real.pi / 6), h θ) +
          (∫ θ in Set.Ioo (5 * Real.pi / 6) Real.pi, h θ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hi_0_pi3.trans hi_pi3_5pi6) hi_5pi6_pi,
      ← intervalIntegral.integral_add_adjacent_intervals hi_0_pi3 hi_pi3_5pi6,
      intervalIntegral.integral_of_le hpi3, intervalIntegral.integral_of_le h5pi6,
      intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  change (2 / Real.pi) * ∫ θ in Set.Ioo 0 Real.pi, h θ = _
  rw [hsplit, mul_add, mul_add, integral_circFourThirdPi_left s t,
    integral_circFourThirdPi_middle hs ht, integral_circFourThirdPi_right s t,
    ← circFourThirdPiV1_def, ← circFourThirdPiV3_def]
  ring

private theorem conicIntrinsicVolume_circFourThirdPi_all (k : ℕ) (hk : k ≤ 4) :
    circFourThirdPi.conicIntrinsicVolume k =
      (if k = 0 then circFourThirdPiV0
      else if k = 1 then circFourThirdPiV1
      else if k = 2 then circFourThirdPiV2
      else if k = 3 then circFourThirdPiV3
      else if k = 4 then circFourThirdPiV4
      else 0) := by
  let w : ℕ → ℝ := fun j ↦
    if j = 0 then circFourThirdPiV0
    else if j = 1 then circFourThirdPiV1
    else if j = 2 then circFourThirdPiV2
    else if j = 3 then circFourThirdPiV3
    else if j = 4 then circFourThirdPiV4
    else 0
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  symm
  refine circFourThirdPi.eq_conicIntrinsicVolume_of_laplace_eq (w := w)
    (fun s t hs ht ↦ ?_) k (by rw [hfin]; exact hk)
  rw [laplace_circFourThirdPi hs ht, hfin, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [w]; norm_num

/-- Zeroth conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`:
`v_0(\mathrm{Circ}_4(\pi / 3)) = 1 / 6 - \sqrt{3} / (4 \pi)`. -/
theorem conicIntrinsicVolume_circFourThirdPi_zero :
    circFourThirdPi.conicIntrinsicVolume 0 = circFourThirdPiV0 := by
  simpa using conicIntrinsicVolume_circFourThirdPi_all 0 (by omega)

/-- First conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`:
`v_1(\mathrm{Circ}_4(\pi / 3)) = 1 / 8`. -/
theorem conicIntrinsicVolume_circFourThirdPi_one :
    circFourThirdPi.conicIntrinsicVolume 1 = circFourThirdPiV1 := by
  simpa using conicIntrinsicVolume_circFourThirdPi_all 1 (by omega)

/-- Second conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`:
`v_2(\mathrm{Circ}_4(\pi / 3)) = \sqrt{3} / (2 \pi)`. -/
theorem conicIntrinsicVolume_circFourThirdPi_two :
    circFourThirdPi.conicIntrinsicVolume 2 = circFourThirdPiV2 := by
  simpa using conicIntrinsicVolume_circFourThirdPi_all 2 (by omega)

/-- Third conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`:
`v_3(\mathrm{Circ}_4(\pi / 3)) = 3 / 8`. -/
theorem conicIntrinsicVolume_circFourThirdPi_three :
    circFourThirdPi.conicIntrinsicVolume 3 = circFourThirdPiV3 := by
  simpa using conicIntrinsicVolume_circFourThirdPi_all 3 (by omega)

/-- Fourth conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`:
`v_4(\mathrm{Circ}_4(\pi / 3)) = 1 / 3 - \sqrt{3} / (4 \pi)`. -/
theorem conicIntrinsicVolume_circFourThirdPi_four :
    circFourThirdPi.conicIntrinsicVolume 4 = circFourThirdPiV4 := by
  simpa using conicIntrinsicVolume_circFourThirdPi_all 4 (by omega)

end CircularConeIntrinsicVolumes

/-! ### ULC violations and polyhedral approximation -/

section CounterexamplesAndApproximation

/-- The circular cone `\mathrm{Circ}_4(\pi / 3)` violates Poisson ultra-log-concavity at
`k = 1`. -/
theorem not_isPoissonULC_circFourThirdPi :
    ¬ IsPoissonULC 4 circFourThirdPi.conicIntrinsicVolume := by
  intro h
  have h1 := h 1 (by omega) (by omega)
  rw [conicIntrinsicVolume_circFourThirdPi_zero, conicIntrinsicVolume_circFourThirdPi_one,
    conicIntrinsicVolume_circFourThirdPi_two] at h1
  norm_num only [Nat.cast_one, one_div, inv_one] at h1
  linarith [circFourThirdPi_poisson_violation]

/-- The circular cone `\mathrm{Circ}_4(\pi / 3)` violates binomial `\mathrm{ULC}(4)` at `k = 1`. -/
theorem not_isBinomialULC_circFourThirdPi :
    ¬ IsBinomialULC 4 circFourThirdPi.conicIntrinsicVolume := by
  intro h
  exact not_isPoissonULC_circFourThirdPi
    (h.isPoissonULC fun k _ ↦ circFourThirdPi.conicIntrinsicVolume_nonneg k)

/-- Any family of proper cones converging to `\mathrm{Circ}_4(\pi / 3)` in `ProperCone.conicDist`
eventually violates both Poisson ultra-log-concavity and binomial `\mathrm{ULC}(4)`. -/
theorem eventually_not_ulc_of_tendsto_conicDist_circFourThirdPi {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ (EuclideanSpace ℝ (Fin 4))}
    (h : Tendsto (fun i ↦ ProperCone.conicDist (C i) circFourThirdPi) l (nhds 0)) :
    ∀ᶠ i in l,
      ¬ IsPoissonULC 4 (C i).conicIntrinsicVolume ∧
        ¬ IsBinomialULC 4 (C i).conicIntrinsicVolume := by
  have ht0 : Tendsto (fun i ↦ (C i).conicIntrinsicVolume 0) l (nhds circFourThirdPiV0) := by
    simpa only [conicIntrinsicVolume_circFourThirdPi_zero] using
      ProperCone.tendsto_conicIntrinsicVolume_of_tendsto_conicDist h 0
  have ht1 : Tendsto (fun i ↦ (C i).conicIntrinsicVolume 1) l (nhds circFourThirdPiV1) := by
    simpa only [conicIntrinsicVolume_circFourThirdPi_one] using
      ProperCone.tendsto_conicIntrinsicVolume_of_tendsto_conicDist h 1
  have ht2 : Tendsto (fun i ↦ (C i).conicIntrinsicVolume 2) l (nhds circFourThirdPiV2) := by
    simpa only [conicIntrinsicVolume_circFourThirdPi_two] using
      ProperCone.tendsto_conicIntrinsicVolume_of_tendsto_conicDist h 2
  have hdef : Tendsto
      (fun i ↦ 2 * (C i).conicIntrinsicVolume 0 * (C i).conicIntrinsicVolume 2 -
        (C i).conicIntrinsicVolume 1 ^ 2)
      l (nhds (2 * circFourThirdPiV0 * circFourThirdPiV2 - circFourThirdPiV1 ^ 2)) :=
    (((tendsto_const_nhds.mul ht0).mul ht2).sub (ht1.pow 2))
  have hpos : 0 < 2 * circFourThirdPiV0 * circFourThirdPiV2 - circFourThirdPiV1 ^ 2 :=
    sub_pos.mpr circFourThirdPi_poisson_violation
  filter_upwards [hdef.eventually (lt_mem_nhds hpos)] with i hi
  have hnot_poisson : ¬ IsPoissonULC 4 (C i).conicIntrinsicVolume := by
    intro hp
    have hp1 := hp 1 (by omega) (by omega)
    norm_num only [Nat.cast_one, one_div, inv_one] at hp1
    linarith
  have hnot_binom : ¬ IsBinomialULC 4 (C i).conicIntrinsicVolume := fun hb ↦
    hnot_poisson (hb.isPoissonULC fun k _ ↦ (C i).conicIntrinsicVolume_nonneg k)
  exact ⟨hnot_poisson, hnot_binom⟩

/-- There is a positive conic Hausdorff radius `\delta > 0` around `\mathrm{Circ}_4(\pi / 3)`
such that every proper cone `P` within distance `\delta` violates both Poisson ultra-log-concavity
and binomial `\mathrm{ULC}(4)`. -/
theorem exists_delta_not_ulc_of_conicDist_lt :
    ∃ δ > 0, ∀ P : ProperCone ℝ (EuclideanSpace ℝ (Fin 4)),
      ProperCone.conicDist P circFourThirdPi < δ →
        ¬ IsPoissonULC 4 P.conicIntrinsicVolume ∧ ¬ IsBinomialULC 4 P.conicIntrinsicVolume := by
  have hev := Filter.eventually_comap.mp
    (eventually_not_ulc_of_tendsto_conicDist_circFourThirdPi
      (Filter.tendsto_comap (f := fun P : ProperCone ℝ (EuclideanSpace ℝ (Fin 4)) ↦
        ProperCone.conicDist P circFourThirdPi) (x := nhds (0 : ℝ))))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun P hP ↦ ?_⟩
  refine hball (y := ProperCone.conicDist P circFourThirdPi) ?_ P rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ProperCone.conicDist_nonneg P circFourThirdPi)]
  exact hP

/-- Arbitrarily close inscribed finitely generated polyhedral subcones of
`\mathrm{Circ}_4(\pi / 3)` violate both Poisson ultra-log-concavity and binomial
`\mathrm{ULC}(4)`. -/
theorem exists_polyhedral_subcone_not_ulc :
    ∀ ε > 0, ∃ (m : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin 4)),
      (∀ i, g i ∈ circFourThirdPi) ∧
      ProperCone.conicDist (ProperCone.fgSpan g) circFourThirdPi < ε ∧
      ¬ IsPoissonULC 4 (ProperCone.fgSpan g).conicIntrinsicVolume ∧
      ¬ IsBinomialULC 4 (ProperCone.fgSpan g).conicIntrinsicVolume := by
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := exists_delta_not_ulc_of_conicDist_lt
  obtain ⟨m, g, hg_mem, hdist⟩ :=
    circFourThirdPi.exists_fgSpan_le_conicDist_lt (lt_min hε hδ)
  have hnot := hclose (ProperCone.fgSpan g) (lt_of_lt_of_le hdist (min_le_right ε δ))
  exact ⟨m, g, hg_mem, lt_of_lt_of_le hdist (min_le_left ε δ), hnot.1, hnot.2⟩

/-- Polyhedral intrinsic-volume formulation: arbitrarily close inscribed finitely generated subcones
`ProperCone.fgSpan g ≤ circFourThirdPi` fail both Poisson ultra-log-concavity and binomial
`\mathrm{ULC}(4)` on `PointedCone.FG.polyhedralIntrinsicVolume`. -/
theorem exists_fgSpan_polyhedralIntrinsicVolume_not_ulc :
    ∀ ε > 0, ∃ (m : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin 4)),
      (∀ i, g i ∈ circFourThirdPi) ∧
      ProperCone.conicDist (ProperCone.fgSpan g) circFourThirdPi < ε ∧
      ¬ IsPoissonULC 4
        (PointedCone.FG.polyhedralIntrinsicVolume (ProperCone.fg_toPointedCone_fgSpan g)) ∧
      ¬ IsBinomialULC 4
        (PointedCone.FG.polyhedralIntrinsicVolume (ProperCone.fg_toPointedCone_fgSpan g)) := by
  intro ε hε
  obtain ⟨m, g, hg_mem, hdist, hnot1, hnot2⟩ := exists_polyhedral_subcone_not_ulc ε hε
  have hcongr :
      (ProperCone.fgSpan g).conicIntrinsicVolume =
        PointedCone.FG.polyhedralIntrinsicVolume (ProperCone.fg_toPointedCone_fgSpan g) := by
    funext k
    exact ProperCone.conicIntrinsicVolume_fgSpan g k
  rw [hcongr] at hnot1 hnot2
  exact ⟨m, g, hg_mem, hdist, hnot1, hnot2⟩

end CounterexamplesAndApproximation

end Papers.arxiv_2607_17278
