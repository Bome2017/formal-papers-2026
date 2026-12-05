module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import PaperLib.Probability.Concentration.SphereInnerProduct
import Mathlib.Probability.ProductMeasure

/-!
# Spherical Concentration of the Minimal Discrete Lipschitz Constant

High-probability upper bounds on the minimal discrete Lipschitz constant `L(D_ξ)` of a
stochastically lifted trajectory dataset when auxiliary labels are sampled independently and
uniformly from the unit sphere `𝕊^{d-1} ⊆ ℝ^d` (equivalently by normalizing standard Gaussian
draws in `ℝ^d`), together with Kirszbraun global Lipschitz interpolation into the normalized state
cube `[0, 1]^n` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29194.norm_sub_sq_eq_two_sub_two_inner_of_mem_sphere`,
  `Papers.arxiv_2605_29194.half_mul_norm_sub_sq_eq_one_sub_inner_of_mem_sphere`,
  `Papers.arxiv_2605_29194.sqrt_two_mul_one_sub_abs_inner_le_norm_sub`: Euclidean chord-length
  identities and inner-product separation bound on the unit sphere of `LabelSpace d`.
* `Papers.arxiv_2605_29194.stdGaussian_map_sphereDirection_labelSpace`,
  `Papers.arxiv_2605_29194.hasLaw_sphereDirection_of_stdGaussian`,
  `Papers.arxiv_2605_29194.iIndepFun_sphereDirection_of_iIndepFun`: equivalence between
  normalizing independent standard Gaussian vectors in `LabelSpace d` and sampling independently
  from `uniformSphereMeasure (LabelSpace d)`.
* `Papers.arxiv_2605_29194.measureReal_abs_inner_ge_uniformSphere`,
  `Papers.arxiv_2605_29194.measureReal_sqrt_two_mul_one_sub_abs_inner_le_uniformSphere`:
  pairwise sub-Gaussian inner-product and spherical separation tail bounds at `c = 1 / 32`.
* `Papers.arxiv_2605_29194.sphereSeparationThreshold`,
  `Papers.arxiv_2605_29194.log_choose_add_log_le`,
  `Papers.arxiv_2605_29194.sphereSeparationThreshold_le_half_lambda`,
  `Papers.arxiv_2605_29194.inv_one_add_sq_le_one_sub_half`: inner-product threshold `ε_δ` and
  combinatorial-algebraic estimates controlling `√(2 (1 - ε_δ))`.
* `Papers.arxiv_2605_29194.measureReal_discreteLipschitzConst_le_of_sphereConcentration`,
  `Papers.arxiv_2605_29194.measureReal_discreteLipschitzConst_le_uniformSphere`,
  `Papers.arxiv_2605_29194.exists_lipschitzSlackConst_discreteLipschitzConst_le`: parametric and
  unconditional high-probability bounds on `discreteLipschitzConst` for spherical labels.
* `Papers.arxiv_2605_29194.measureReal_exists_kirszbraun_interpolant_le`,
  `Papers.arxiv_2605_29194.exists_nonvacuous_spherical_lipschitz_concentration`: high-probability
  existence of a globally Lipschitz range-preserving interpolant via Kirszbraun's theorem and
  concrete non-vacuity witness on product sphere space.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  `\label{eq:LipschitzXi}`, `\label{eq:appendix:lambda}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_29194

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### Unit-sphere norm vs. inner-product geometry and quotient reduction -/

/-- Cauchy-Schwarz bound `|⟪ξ, η⟫| ≤ 1` for unit-norm labels in `LabelSpace d`. -/
theorem abs_inner_le_one_of_mem_sphere {d : ℕ} (ξ η : Metric.sphere (0 : LabelSpace d) 1) :
    |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ| ≤ 1 := by
  calc |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ|
      ≤ ‖(ξ : LabelSpace d)‖ * ‖(η : LabelSpace d)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere η, mul_one]

/-- Squared Euclidean distance between unit-sphere labels equals `2 - 2 ⟪ξ, η⟫`. -/
theorem norm_sub_sq_eq_two_sub_two_inner_of_mem_sphere {d : ℕ}
    (ξ η : Metric.sphere (0 : LabelSpace d) 1) :
    ‖(ξ : LabelSpace d) - (η : LabelSpace d)‖ ^ 2 =
      2 - 2 * ⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere η]
  ring

/-- Half the squared Euclidean distance between unit-sphere labels equals `1 - ⟪ξ, η⟫`. -/
theorem half_mul_norm_sub_sq_eq_one_sub_inner_of_mem_sphere {d : ℕ}
    (ξ η : Metric.sphere (0 : LabelSpace d) 1) :
    (1 / 2 : ℝ) * ‖(ξ : LabelSpace d) - (η : LabelSpace d)‖ ^ 2 =
      1 - ⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ := by
  rw [norm_sub_sq_eq_two_sub_two_inner_of_mem_sphere]
  ring

/-- Euclidean separation between unit-sphere labels is at least `√(2 (1 - |⟪ξ, η⟫|))`. -/
theorem sqrt_two_mul_one_sub_abs_inner_le_norm_sub {d : ℕ}
    (ξ η : Metric.sphere (0 : LabelSpace d) 1) :
    √(2 * (1 - |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ|)) ≤
      ‖(ξ : LabelSpace d) - (η : LabelSpace d)‖ := by
  have hle : 2 * (1 - |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ|) ≤
      ‖(ξ : LabelSpace d) - (η : LabelSpace d)‖ ^ 2 := by
    rw [norm_sub_sq_eq_two_sub_two_inner_of_mem_sphere]
    linarith [le_abs_self ⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ]
  calc √(2 * (1 - |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ|))
      ≤ √(‖(ξ : LabelSpace d) - (η : LabelSpace d)‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖(ξ : LabelSpace d) - (η : LabelSpace d)‖ := Real.sqrt_sq (norm_nonneg _)

/-- For target states in `unitCube n` and distinct labels, the pairwise difference quotient is at
most `√n / ‖ξ_u - ξ_v‖`. -/
theorem datasetPairQuotient_le_sqrt_div_norm_sub {M T n d : ℕ}
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    {xi : Fin M → Fin T → LabelSpace d} {u v : Fin M × Fin T}
    (hx₁ : xNext u.1 u.2 ∈ unitCube n) (hx₂ : xNext v.1 v.2 ∈ unitCube n)
    (hxi : xi u.1 u.2 ≠ xi v.1 v.2) :
    datasetPairQuotient xCurr xNext xi u v ≤
      √(n : ℝ) / ‖xi u.1 u.2 - xi v.1 v.2‖ := by
  have hpos : 0 < ‖xi u.1 u.2 - xi v.1 v.2‖ := norm_sub_pos_iff.mpr hxi
  have hnum : ‖xNext u.1 u.2 - xNext v.1 v.2‖ ≤ √(n : ℝ) :=
    norm_sub_le_sqrt_of_mem_unitCube hx₁ hx₂
  have hden : ‖xi u.1 u.2 - xi v.1 v.2‖ ≤
      √(‖xCurr u.1 u.2 - xCurr v.1 v.2‖ ^ 2 + ‖xi u.1 u.2 - xi v.1 v.2‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖xCurr u.1 u.2 - xCurr v.1 v.2‖])
  rw [datasetPairQuotient_def]
  exact div_le_div₀ (Real.sqrt_nonneg _) hnum hpos hden

/-- A uniform positive lower bound `r ≤ ‖ξ_u - ξ_v‖` across all distinct dataset indices implies
`discreteLipschitzConst xCurr xNext xi ≤ √n / r`. -/
theorem discreteLipschitzConst_le_of_forall_norm_sub_ge {M T n d : ℕ}
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    {xi : Fin M → Fin T → LabelSpace d} {r : ℝ}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n) (hr : 0 < r)
    (hsep : ∀ u v : Fin M × Fin T, u ≠ v → r ≤ ‖xi u.1 u.2 - xi v.1 v.2‖) :
    discreteLipschitzConst xCurr xNext xi ≤ √(n : ℝ) / r := by
  rw [discreteLipschitzConst_le_iff (div_nonneg (Real.sqrt_nonneg _) hr.le)]
  intro u v huv
  have hnorm_ge : r ≤ ‖xi u.1 u.2 - xi v.1 v.2‖ := hsep u v huv
  have hne : xi u.1 u.2 ≠ xi v.1 v.2 := norm_sub_pos_iff.mp (lt_of_lt_of_le hr hnorm_ge)
  exact (datasetPairQuotient_le_sqrt_div_norm_sub xCurr (hxNext u.1 u.2) (hxNext v.1 v.2) hne).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr hnorm_ge)

/-! ### Standard Gaussian normalization yields uniform sphere labels -/

/-- Pushing the standard Gaussian law on `LabelSpace d` forward along radial normalization yields
the uniform probability measure on the unit sphere `Metric.sphere (0 : LabelSpace d) 1`. -/
theorem stdGaussian_map_sphereDirection_labelSpace {d : ℕ}
    (e : Metric.sphere (0 : LabelSpace d) 1) :
    (ProbabilityTheory.stdGaussian (LabelSpace d)).map (TauCeti.sphereDirection e) =
      TauCeti.Probability.uniformSphereMeasure (LabelSpace d) :=
  TauCeti.Probability.stdGaussian_map_sphereDirection e

/-- Normalizing a standard Gaussian random vector `Z` in `LabelSpace d` produces a uniformly
distributed unit-sphere label that agrees almost surely with `NormedSpace.normalize ∘ Z` when
`d ≥ 1`. -/
theorem hasLaw_sphereDirection_of_stdGaussian {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → LabelSpace d}
    (hZ : HasLaw Z (ProbabilityTheory.stdGaussian (LabelSpace d)) P)
    (e : Metric.sphere (0 : LabelSpace d) 1) :
    HasLaw (fun ω ↦ TauCeti.sphereDirection e (Z ω))
        (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P ∧
      ∀ᵐ ω ∂P, (TauCeti.sphereDirection e (Z ω) : LabelSpace d) = NormedSpace.normalize (Z ω) := by
  refine ⟨hZ.sphereDirection_stdGaussian e, ?_⟩
  have hzero : P (Z ⁻¹' ({0} : Set (LabelSpace d))) = 0 := by
    have : Nontrivial (LabelSpace d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_neZero d)
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton 0),
      hZ.map_eq, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hzero
  by_contra hne
  exact hω (TauCeti.coe_sphereDirection_of_ne_zero e hne)

/-- Radial projection preserves joint independence across an `M × T` array of Gaussian labels. -/
theorem iIndepFun_sphereDirection_of_iIndepFun {M T d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin M → Fin T → Ω → LabelSpace d}
    (hindep : iIndepFun (fun u : Fin M × Fin T ↦ Z u.1 u.2) P)
    (e : Metric.sphere (0 : LabelSpace d) 1) :
    iIndepFun (fun u : Fin M × Fin T ↦ fun ω ↦ TauCeti.sphereDirection e (Z u.1 u.2 ω)) P :=
  hindep.comp (fun _ ↦ TauCeti.sphereDirection e) (fun _ ↦ TauCeti.measurable_sphereDirection e)

/-! ### Pairwise spherical inner-product and separation tail bounds -/

/-- Pairwise sub-Gaussian inner-product concentration (`c = 1 / 32`) for two independent uniformly
distributed unit-sphere labels in `LabelSpace d` (`d ≥ 1`). -/
theorem measureReal_abs_inner_ge_uniformSphere {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Metric.sphere (0 : LabelSpace d) 1} (hindep : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) * ε ^ 2) := by
  have : Nontrivial (LabelSpace d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_neZero d)
  simpa [finrank_euclideanSpace_fin] using
    hindep.measureReal_abs_inner_ge_uniformSphereMeasure_le hX hY hε

/-- Equivalence between the square-root separation event `√(2 (1 - |⟪ξ, η⟫|)) ≤ √(2 (1 - ε))`
and the inner-product tail `ε ≤ |⟪ξ, η⟫|` when `ε ≤ 1`. -/
theorem sqrt_two_mul_one_sub_abs_inner_le_iff {d : ℕ}
    (ξ η : Metric.sphere (0 : LabelSpace d) 1) {ε : ℝ} (hε : ε ≤ 1) :
    √(2 * (1 - |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ|)) ≤ √(2 * (1 - ε)) ↔
      ε ≤ |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ| := by
  have habs : |⟪(ξ : LabelSpace d), (η : LabelSpace d)⟫_ℝ| ≤ 1 :=
    abs_inner_le_one_of_mem_sphere ξ η
  rw [Real.sqrt_le_sqrt_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Pairwise tail bound for the lower bound `√(2 (1 - |⟪X, Y⟫|))` on spherical label distance when
`ε ∈ [0, 1]`. -/
theorem measureReal_sqrt_two_mul_one_sub_abs_inner_le_uniformSphere {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Metric.sphere (0 : LabelSpace d) 1} (hindep : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω |
        √(2 * (1 - |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|)) ≤ √(2 * (1 - ε))} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) * ε ^ 2) := by
  have hset :
      {ω | √(2 * (1 - |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|)) ≤ √(2 * (1 - ε))} =
        {ω | ε ≤ |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|} := by
    ext ω
    exact sqrt_two_mul_one_sub_abs_inner_le_iff (X ω) (Y ω) hε.2
  rw [hset]
  exact measureReal_abs_inner_ge_uniformSphere hindep hX hY hε.1

/-- Strict spherical chord-separation failure implies strict inner-product exceedance when `ε ≤ 1`.
-/
theorem norm_sub_lt_sqrt_subset_lt_abs_inner {d : ℕ} {Ω : Type*}
    (X Y : Ω → Metric.sphere (0 : LabelSpace d) 1) {ε : ℝ} (hε : ε ≤ 1) :
    {ω | ‖(X ω : LabelSpace d) - (Y ω : LabelSpace d)‖ < √(2 * (1 - ε))} ⊆
      {ω | ε < |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|} := by
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hsq : ‖(X ω : LabelSpace d) - (Y ω : LabelSpace d)‖ ^ 2 < 2 * (1 - ε) := by
    calc ‖(X ω : LabelSpace d) - (Y ω : LabelSpace d)‖ ^ 2
        < √(2 * (1 - ε)) ^ 2 := pow_lt_pow_left₀ hω (norm_nonneg _) (by decide)
      _ = 2 * (1 - ε) := Real.sq_sqrt (by linarith [hε])
  rw [norm_sub_sq_eq_two_sub_two_inner_of_mem_sphere] at hsq
  linarith [le_abs_self ⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ]

/-- Strict inner-product exceedance is contained in weak inner-product exceedance. -/
theorem lt_abs_inner_subset_le_abs_inner {d : ℕ} {Ω : Type*}
    (X Y : Ω → Metric.sphere (0 : LabelSpace d) 1) (ε : ℝ) :
    {ω | ε < |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|} ⊆
      {ω | ε ≤ |⟪(X ω : LabelSpace d), (Y ω : LabelSpace d)⟫_ℝ|} := by
  intro ω hω
  rw [mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-! ### Combinatorial and algebraic estimates for `ε_δ` and `c_δ` -/

/-- Spherical inner-product threshold
`ε_δ = √((1 / (c d)) (ln(choose (M T) 2) + ln(2 / δ)))` used in the union bound over all unordered
pairs of distinct dataset indices. -/
noncomputable def sphereSeparationThreshold (c : ℝ) (M T d : ℕ) (δ : ℝ) : ℝ :=
  √((1 / (c * (d : ℝ))) * (Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ)))

theorem sphereSeparationThreshold_def (c : ℝ) (M T d : ℕ) (δ : ℝ) :
    sphereSeparationThreshold c M T d δ =
      √((1 / (c * (d : ℝ))) * (Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ))) := by
  rfl

@[simp]
theorem sphereSeparationThreshold_nonneg (c : ℝ) (M T d : ℕ) (δ : ℝ) :
    0 ≤ sphereSeparationThreshold c M T d δ :=
  Real.sqrt_nonneg _

/-- Positivity of the high-probability slack constant `c_δ` for `c > 0` and `δ ∈ (0, 1)`. -/
theorem lipschitzSlackConst_pos {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < lipschitzSlackConst c δ := by
  rw [lipschitzSlackConst_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_δ : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hterm1 : 0 < √2 / √c := div_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr hc)
  have hterm2 : 0 ≤ √(Real.log (2 / δ) / (c * Real.log 2)) := Real.sqrt_nonneg _
  linarith

private lemma one_le_choose_mul_of_two_le {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T) :
    1 ≤ Nat.choose (M * T) 2 := by
  have hMT : 2 ≤ M * T := by
    calc 2 = 2 * 1 := by ring
      _ ≤ M * T := Nat.mul_le_mul hM hT
  simpa using Nat.choose_le_choose 2 hMT

private lemma two_le_succ_mul_of_two_le {M T : ℕ} (hM : 2 ≤ M) :
    (2 : ℝ) ≤ (((T + 1) * M : ℕ) : ℝ) := by
  have hnat : 2 ≤ (T + 1) * M := by
    calc 2 = 1 * 2 := by ring
      _ ≤ (T + 1) * M := Nat.mul_le_mul (Nat.succ_pos T) hM
  exact_mod_cast hnat

/-- Combinatorial logarithm bound
`ln(choose (M T) 2) + ln(2 / δ) ≤ 2 ln((T + 1) M) + ln(2 / δ)` for `M ≥ 2` and `T ≥ 1`. -/
theorem log_choose_add_log_le {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T) (δ : ℝ) :
    Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ) ≤
      2 * Real.log (((T + 1) * M : ℕ) : ℝ) + Real.log (2 / δ) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose (M * T) 2 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_choose_mul_of_two_le hM hT)
  have hchoose_le_sq : Nat.choose (M * T) 2 ≤ ((T + 1) * M) ^ 2 := by
    have h1 : Nat.choose (M * T) 2 ≤ (M * T) * (M * T) := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left (M * T) (Nat.sub_le (M * T) 1))
    have h2 : M * T ≤ (T + 1) * M := by
      rw [Nat.mul_comm M T]
      exact Nat.mul_le_mul_right M (Nat.le_succ T)
    calc Nat.choose (M * T) 2 ≤ (M * T) * (M * T) := h1
      _ ≤ ((T + 1) * M) * ((T + 1) * M) := Nat.mul_le_mul h2 h2
      _ = ((T + 1) * M) ^ 2 := ( sq ((T + 1) * M) ).symm
  have hlog : Real.log (Nat.choose (M * T) 2 : ℝ) ≤ 2 * Real.log (((T + 1) * M : ℕ) : ℝ) := by
    have hcast : (Nat.choose (M * T) 2 : ℝ) ≤ (((T + 1) * M : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hchoose_le_sq
    calc Real.log (Nat.choose (M * T) 2 : ℝ)
        ≤ Real.log ((((T + 1) * M : ℕ) : ℝ) ^ 2) := Real.log_le_log hchoose_pos hcast
      _ = 2 * Real.log (((T + 1) * M : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
  linarith

/-- Upper bound `ε_δ ≤ (c_δ √(ln((T + 1) M) / d)) / 2` via `√(a + b) ≤ √a + √b` and
`(T + 1) M ≥ 2`. -/
theorem sphereSeparationThreshold_le_half_lambda {c : ℝ} {M T d : ℕ} {δ : ℝ}
    (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) (hd : 0 < d) :
    sphereSeparationThreshold c M T d δ ≤
      (lipschitzSlackConst c δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ))) / 2 := by
  set L : ℝ := Real.log (((T + 1) * M : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcd_pos : 0 < c * (d : ℝ) := mul_pos hc hd_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2_le : (2 : ℝ) ≤ (((T + 1) * M : ℕ) : ℝ) := two_le_succ_mul_of_two_le hM
  have hlog2_le_L : Real.log 2 ≤ L := Real.log_le_log two_pos h2_le
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hlog2_le_L
  have hlog_δ_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h1 : (1 / (c * (d : ℝ))) * (Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ)) ≤
      (2 * L) / (c * (d : ℝ)) + Real.log (2 / δ) / (c * (d : ℝ)) := by
    have hlog := log_choose_add_log_le hM hT δ
    calc (1 / (c * (d : ℝ))) * (Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ))
        ≤ (1 / (c * (d : ℝ))) * (2 * L + Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * L) / (c * (d : ℝ)) + Real.log (2 / δ) / (c * (d : ℝ)) := by ring
  have hsqrt_add :
      √((2 * L) / (c * (d : ℝ)) + Real.log (2 / δ) / (c * (d : ℝ))) ≤
        √((2 * L) / (c * (d : ℝ))) + √(Real.log (2 / δ) / (c * (d : ℝ))) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq]
    have ha : √((2 * L) / (c * (d : ℝ))) ^ 2 = (2 * L) / (c * (d : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hb : √(Real.log (2 / δ) / (c * (d : ℝ))) ^ 2 = Real.log (2 / δ) / (c * (d : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hprod : 0 ≤ 2 * √((2 * L) / (c * (d : ℝ))) * √(Real.log (2 / δ) / (c * (d : ℝ))) := by
      positivity
    linarith
  have hterm1 : √((2 * L) / (c * (d : ℝ))) = (√2 / √c) * √(L / (d : ℝ)) := by
    rw [show (2 * L) / (c * (d : ℝ)) = (2 / c) * (L / (d : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two]
  have hterm2 : √(Real.log (2 / δ) / (c * (d : ℝ))) ≤
      √(Real.log (2 / δ) / (c * Real.log 2)) * √(L / (d : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hratio : 1 ≤ L / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le_L
    calc Real.log (2 / δ) / (c * (d : ℝ))
        = (Real.log (2 / δ) / (c * (d : ℝ))) * 1 := (mul_one _).symm
      _ ≤ (Real.log (2 / δ) / (c * (d : ℝ))) * (L / Real.log 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (Real.log (2 / δ) / (c * Real.log 2)) * (L / (d : ℝ)) := by field_simp
  rw [sphereSeparationThreshold_def, lipschitzSlackConst_def]
  calc √((1 / (c * (d : ℝ))) * (Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ)))
      ≤ √((2 * L) / (c * (d : ℝ)) + Real.log (2 / δ) / (c * (d : ℝ))) := Real.sqrt_le_sqrt h1
    _ ≤ √((2 * L) / (c * (d : ℝ))) + √(Real.log (2 / δ) / (c * (d : ℝ))) := hsqrt_add
    _ ≤ (√2 / √c) * √(L / (d : ℝ)) +
          √(Real.log (2 / δ) / (c * Real.log 2)) * √(L / (d : ℝ)) := by
        rw [hterm1]; gcongr
    _ = (2 * (√2 / √c + √(Real.log (2 / δ) / (c * Real.log 2))) * √(L / (d : ℝ))) / 2 := by ring

/-- Under the dimension condition `d ≥ max(c_δ² ln((T + 1) M), 2)`, the relative slack
`λ = c_δ √(ln((T + 1) M) / d)` satisfies `λ ≤ 1` and `ε_δ ≤ 1 / 2`. -/
theorem sphereSeparationThreshold_le_one_half {c : ℝ} {M T d : ℕ} {δ : ℝ}
    (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c)
    (hd : max (lipschitzSlackConst c δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤ (d : ℝ)) :
    lipschitzSlackConst c δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ)) ≤ 1 ∧
      sphereSeparationThreshold c M T d δ ≤ 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_pos : 0 < d := Nat.cast_pos.mp hd_pos_real
  have hcδ_pos : 0 < lipschitzSlackConst c δ := lipschitzSlackConst_pos hc hδ0 hδ1
  set L : ℝ := Real.log (((T + 1) * M : ℕ) : ℝ)
  have hL_nonneg : 0 ≤ L :=
    (Real.log_pos one_lt_two).le.trans (Real.log_le_log two_pos (two_le_succ_mul_of_two_le hM))
  have hd_main : lipschitzSlackConst c δ ^ 2 * L ≤ (d : ℝ) := (le_max_left _ _).trans hd
  have hlam_sq : (lipschitzSlackConst c δ * √(L / (d : ℝ))) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hL_nonneg hd_pos_real.le)]
    rw [← mul_div_assoc, div_le_one hd_pos_real]
    exact hd_main
  have hlam_nonneg : 0 ≤ lipschitzSlackConst c δ * √(L / (d : ℝ)) :=
    mul_nonneg hcδ_pos.le (Real.sqrt_nonneg _)
  have hlam_le : lipschitzSlackConst c δ * √(L / (d : ℝ)) ≤ 1 := by
    nlinarith
  have hhalf := sphereSeparationThreshold_le_half_lambda hM hT hδ0 hδ1 hc hd_pos
  exact ⟨hlam_le, hhalf.trans (by linarith)⟩

/-- Rational-quadratic comparison `1 / (1 + λ)² ≤ 1 - λ / 2` for `λ ∈ [0, 1]`. -/
theorem inv_one_add_sq_le_one_sub_half {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    1 / (1 + lam) ^ 2 ≤ 1 - lam / 2 := by
  have hpos : 0 < (1 + lam) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg lam]

/-- Lower bound `√2 / (1 + λ) ≤ √(2 (1 - ε_δ))` under `d ≥ max(c_δ² ln((T + 1) M), 2)`. -/
theorem sqrt_two_div_one_add_le_sqrt_two_mul_one_sub {c : ℝ} {M T d : ℕ} {δ : ℝ}
    (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c)
    (hd : max (lipschitzSlackConst c δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤ (d : ℝ)) :
    let lam := lipschitzSlackConst c δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ))
    √2 / (1 + lam) ≤ √(2 * (1 - sphereSeparationThreshold c M T d δ)) := by
  intro lam
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (d : ℝ))
  have hcδ_pos : 0 < lipschitzSlackConst c δ := lipschitzSlackConst_pos hc hδ0 hδ1
  have hlam_nonneg : 0 ≤ lam := mul_nonneg hcδ_pos.le (Real.sqrt_nonneg _)
  have hlam_le_one : lam ≤ 1 := (sphereSeparationThreshold_le_one_half hM hT hδ0 hδ1 hc hd).1
  have hε_le_half : sphereSeparationThreshold c M T d δ ≤ lam / 2 :=
    sphereSeparationThreshold_le_half_lambda hM hT hδ0 hδ1 hc hd_pos
  have hinv : 1 / (1 + lam) ^ 2 ≤ 1 - sphereSeparationThreshold c M T d δ :=
    (inv_one_add_sq_le_one_sub_half hlam_nonneg hlam_le_one).trans (by linarith)
  have hsq : (√2 / (1 + lam)) ^ 2 ≤ 2 * (1 - sphereSeparationThreshold c M T d δ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two, show 2 / (1 + lam) ^ 2 = 2 * (1 / (1 + lam) ^ 2) by ring]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-! ### High-probability spherical separation, Proposition A.1, Proposition 3.3, and Kirszbraun -/

private lemma measureReal_badPair_le {M T d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1} {c ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ u v : Fin M × Fin T, u ≠ v → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      P.real {ω | r ≤ |⟪(xi u.1 u.2 ω : LabelSpace d), (xi v.1 v.2 ω : LabelSpace d)⟫_ℝ|} ≤
        2 * Real.exp (-c * (d : ℝ) * r ^ 2))
    {s : Finset (Fin M × Fin T)} (hs : s.card = 2) :
    P.real {ω | ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧
        ‖(xi u.1 u.2 ω : LabelSpace d) - (xi v.1 v.2 ω : LabelSpace d)‖ < √(2 * (1 - ε))} ≤
      2 * Real.exp (-c * (d : ℝ) * ε ^ 2) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs
  have hsub :
      {ω | ∃ a ∈ ({u, v} : Finset (Fin M × Fin T)), ∃ b ∈ ({u, v} : Finset (Fin M × Fin T)),
          a ≠ b ∧ ‖(xi a.1 a.2 ω : LabelSpace d) - (xi b.1 b.2 ω : LabelSpace d)‖ <
            √(2 * (1 - ε))} ⊆
        {ω | ε ≤ |⟪(xi u.1 u.2 ω : LabelSpace d), (xi v.1 v.2 ω : LabelSpace d)⟫_ℝ|} := by
    rintro ω ⟨a, ha, b, hb, hab, hlt⟩
    have hnorm_eq :
        ‖(xi a.1 a.2 ω : LabelSpace d) - (xi b.1 b.2 ω : LabelSpace d)‖ =
          ‖(xi u.1 u.2 ω : LabelSpace d) - (xi v.1 v.2 ω : LabelSpace d)‖ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact norm_sub_rev _ _
      · exact absurd rfl hab
    rw [hnorm_eq] at hlt
    exact lt_abs_inner_subset_le_abs_inner (xi u.1 u.2) (xi v.1 v.2) ε
      (norm_sub_lt_sqrt_subset_lt_abs_inner (xi u.1 u.2) (xi v.1 v.2) hε.2 hlt)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (htail u v huv ε hε)

/-- Union-bound lower bound on simultaneous spherical separation across all distinct dataset pairs:
with probability at least `1 - δ`, every distinct pair `(u, v)` satisfies
`√(2 (1 - ε_δ)) ≤ ‖ξ_u - ξ_v‖`. -/
theorem measureReal_forall_norm_sub_ge_sphereSeparationThreshold {M T d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hLaw : ∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {c δ : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c)
    (hd : max (lipschitzSlackConst c δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤ (d : ℝ))
    (htail : ∀ u v : Fin M × Fin T, u ≠ v → ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      P.real {ω | ε ≤ |⟪(xi u.1 u.2 ω : LabelSpace d), (xi v.1 v.2 ω : LabelSpace d)⟫_ℝ|} ≤
        2 * Real.exp (-c * (d : ℝ) * ε ^ 2)) :
    1 - δ ≤ P.real {ω | ∀ u v : Fin M × Fin T, u ≠ v →
      √(2 * (1 - sphereSeparationThreshold c M T d δ)) ≤
        ‖(xi u.1 u.2 ω : LabelSpace d) - (xi v.1 v.2 ω : LabelSpace d)‖} := by
  classical
  set ε : ℝ := sphereSeparationThreshold c M T d δ
  have hε_half : ε ≤ 1 / 2 := (sphereSeparationThreshold_le_one_half hM hT hδ0 hδ1 hc hd).2
  have hε_mem : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨sphereSeparationThreshold_nonneg c M T d δ, by linarith⟩
  let E : Set Ω := {ω | ∀ u v : Fin M × Fin T, u ≠ v →
    √(2 * (1 - ε)) ≤ ‖(xi u.1 u.2 ω : LabelSpace d) - (xi v.1 v.2 ω : LabelSpace d)‖}
  have hE_null : NullMeasurableSet E P := by
    have hE_eq : E = ⋂ u : Fin M × Fin T, ⋂ v : Fin M × Fin T, ⋂ (_ : u ≠ v),
        (fun ω ↦ (xi u.1 u.2 ω, xi v.1 v.2 ω)) ⁻¹'
          {q : Metric.sphere (0 : LabelSpace d) 1 × Metric.sphere (0 : LabelSpace d) 1 |
            √(2 * (1 - ε)) ≤ ‖(q.1 : LabelSpace d) - (q.2 : LabelSpace d)‖} := by
      ext ω
      simp [E]
    rw [hE_eq]
    refine NullMeasurableSet.iInter fun u ↦ NullMeasurableSet.iInter fun v ↦
      NullMeasurableSet.iInter fun _ ↦ ?_
    have hclosed : IsClosed
        {q : Metric.sphere (0 : LabelSpace d) 1 × Metric.sphere (0 : LabelSpace d) 1 |
          √(2 * (1 - ε)) ≤ ‖(q.1 : LabelSpace d) - (q.2 : LabelSpace d)‖} :=
      isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm
    exact ((hLaw u.1 u.2).aemeasurable.prodMk (hLaw v.1 v.2).aemeasurable).nullMeasurable
      hclosed.measurableSet
  let pairs : Finset (Finset (Fin M × Fin T)) :=
    (Finset.univ : Finset (Fin M × Fin T)).powersetCard 2
  let bad : Finset (Fin M × Fin T) → Set Ω := fun s ↦
    {ω | ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧
      ‖(xi u.1 u.2 ω : LabelSpace d) - (xi v.1 v.2 ω : LabelSpace d)‖ < √(2 * (1 - ε))}
  have hcompl_sub : Eᶜ ⊆ ⋃ s ∈ pairs, bad s := by
    intro ω hω
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨u, v, huv, hlt⟩ := hω
    refine mem_iUnion₂.mpr ⟨{u, v}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩
    · exact ⟨u, Finset.mem_insert_self _ _, v,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huv, hlt⟩
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hcd_pos : 0 < c * (d : ℝ) := mul_pos hc (by linarith)
  have hchoose_pos : (0 : ℝ) < (Nat.choose (M * T) 2 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_choose_mul_of_two_le hM hT)
  have h2δ_pos : 0 < 2 / δ := div_pos two_pos hδ0
  have hlog_sum_nonneg : 0 ≤ Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ) := by
    have h1 : 0 ≤ Real.log (Nat.choose (M * T) 2 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast one_le_choose_mul_of_two_le hM hT)
    have h2 : 0 ≤ Real.log (2 / δ) :=
      (Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)).le
    linarith
  have hexp_eq : 2 * Real.exp (-c * (d : ℝ) * ε ^ 2) = δ / (Nat.choose (M * T) 2 : ℝ) := by
    have hε_sq : c * (d : ℝ) * ε ^ 2 =
        Real.log (Nat.choose (M * T) 2 : ℝ) + Real.log (2 / δ) := by
      dsimp [ε]
      rw [sphereSeparationThreshold_def,
        Real.sq_sqrt (mul_nonneg (by positivity) hlog_sum_nonneg)]
      field_simp [hcd_pos.ne']
    rw [show -c * (d : ℝ) * ε ^ 2 = -(c * (d : ℝ) * ε ^ 2) by ring, hε_sq, Real.exp_neg,
      Real.exp_add, Real.exp_log hchoose_pos, Real.exp_log h2δ_pos]
    field_simp [hchoose_pos.ne', hδ0.ne']
  have hcard_pairs : (pairs.card : ℝ) = (Nat.choose (M * T) 2 : ℝ) := by
    simp [pairs]
  have hcompl_le : P.real Eᶜ ≤ δ := by
    calc P.real Eᶜ
        ≤ P.real (⋃ s ∈ pairs, bad s) := measureReal_mono hcompl_sub (measure_ne_top P _)
      _ ≤ ∑ s ∈ pairs, P.real (bad s) := measureReal_biUnion_finset_le pairs bad
      _ ≤ ∑ _s ∈ pairs, (2 * Real.exp (-c * (d : ℝ) * ε ^ 2)) :=
          Finset.sum_le_sum fun s hs ↦
            measureReal_badPair_le hε_mem htail (Finset.mem_powersetCard.mp hs).2
      _ = (pairs.card : ℝ) * (δ / (Nat.choose (M * T) 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hexp_eq]
      _ = δ := by rw [hcard_pairs, mul_div_cancel₀ _ hchoose_pos.ne']
  have hsum : P.real E + P.real Eᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl₀ (μ := P) hE_null
  linarith

/-- Joint high-probability bound and input-uniqueness theorem under parametric spherical
concentration: with probability at least `1 - δ`, the lifted dataset inputs are pairwise distinct
and `discreteLipschitzConst` is bounded by `(√n / √2) (1 + c_δ √(ln((T + 1) M) / d))`. -/
theorem measureReal_discreteLipschitzConst_le_and_injective_of_sphereConcentration
    {M T n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n)
    {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hLaw : ∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {c δ : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c)
    (hd : max (lipschitzSlackConst c δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤ (d : ℝ))
    (htail : ∀ u v : Fin M × Fin T, u ≠ v → ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      P.real {ω | ε ≤ |⟪(xi u.1 u.2 ω : LabelSpace d), (xi v.1 v.2 ω : LabelSpace d)⟫_ℝ|} ≤
        2 * Real.exp (-c * (d : ℝ) * ε ^ 2)) :
    1 - δ ≤ P.real {ω |
      discreteLipschitzConst xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d)) ≤
        (√(n : ℝ) / √2) *
          (1 + lipschitzSlackConst c δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ))) ∧
      Function.Injective (fun u : Fin M × Fin T ↦
        mkLifted (xCurr u.1 u.2) (xi u.1 u.2 ω : LabelSpace d))} := by
  set ε : ℝ := sphereSeparationThreshold c M T d δ
  set lam : ℝ := lipschitzSlackConst c δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ))
  have hcδ_pos : 0 < lipschitzSlackConst c δ := lipschitzSlackConst_pos hc hδ0 hδ1
  have hlam_nonneg : 0 ≤ lam := mul_nonneg hcδ_pos.le (Real.sqrt_nonneg _)
  have hr_pos : 0 < √2 / (1 + lam) := div_pos (Real.sqrt_pos.mpr two_pos) (by linarith)
  have hr_le : √2 / (1 + lam) ≤ √(2 * (1 - ε)) :=
    sqrt_two_div_one_add_le_sqrt_two_mul_one_sub hM hT hδ0 hδ1 hc hd
  have hε_half : ε ≤ 1 / 2 := (sphereSeparationThreshold_le_one_half hM hT hδ0 hδ1 hc hd).2
  have hone_le : (1 : ℝ) ≤ √(2 * (1 - ε)) := Real.le_sqrt_of_sq_le (by linarith)
  have hprob := measureReal_forall_norm_sub_ge_sphereSeparationThreshold
    hLaw hM hT hδ0 hδ1 hc hd htail
  refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [mem_ofPred_eq] at hω ⊢
  refine ⟨?_, ?_⟩
  · have hlip := discreteLipschitzConst_le_of_forall_norm_sub_ge xCurr
      (xi := fun i t ↦ (xi i t ω : LabelSpace d)) (r := √(2 * (1 - ε)))
      hxNext (lt_of_lt_of_le hr_pos hr_le) hω
    calc discreteLipschitzConst xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d))
        ≤ √(n : ℝ) / √(2 * (1 - ε)) := hlip
      _ ≤ √(n : ℝ) / (√2 / (1 + lam)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr_pos hr_le
      _ = (√(n : ℝ) / √2) * (1 + lam) := by rw [div_div_eq_mul_div, mul_div_right_comm]
  · intro u v heq
    by_contra huv
    have hxi_eq : (xi u.1 u.2 ω : LabelSpace d) = (xi v.1 v.2 ω : LabelSpace d) := by
      simpa using congrArg sndLifted heq
    have hnorm := hone_le.trans (hω u v huv)
    rw [hxi_eq, sub_self, norm_zero] at hnorm
    linarith

/-- **Parametric spherical discrete Lipschitz bound**: for any sub-Gaussian inner-product constant
`c > 0` and `d ≥ max(c_δ² ln((T + 1) M), 2)`, with probability at least `1 - δ` the minimal
discrete Lipschitz constant `L(D_ξ)` is bounded by `(√n / √2) (1 + c_δ √(ln((T + 1) M) / d))`. -/
theorem measureReal_discreteLipschitzConst_le_of_sphereConcentration
    {M T n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n)
    {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hLaw : ∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {c δ : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c)
    (hd : max (lipschitzSlackConst c δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤ (d : ℝ))
    (htail : ∀ u v : Fin M × Fin T, u ≠ v → ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      P.real {ω | ε ≤ |⟪(xi u.1 u.2 ω : LabelSpace d), (xi v.1 v.2 ω : LabelSpace d)⟫_ℝ|} ≤
        2 * Real.exp (-c * (d : ℝ) * ε ^ 2)) :
    1 - δ ≤ P.real {ω |
      discreteLipschitzConst xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d)) ≤
        (√(n : ℝ) / √2) *
          (1 + lipschitzSlackConst c δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ)))} :=
  (measureReal_discreteLipschitzConst_le_and_injective_of_sphereConcentration
    xCurr hxNext hLaw hM hT hδ0 hδ1 hc hd htail).trans
      (measureReal_mono (fun _ h ↦ h.1) (measure_ne_top P _))

/-- **Unconditional spherical discrete Lipschitz bound (`c = 1 / 32`)**: for independent uniformly
distributed unit-sphere labels `ξ_t^i` and `d ≥ max(c_δ² ln((T + 1) M), 2)` with
`c_δ = lipschitzSlackConst (1 / 32) δ`, the discrete Lipschitz constant satisfies
`L(D_ξ) ≤ (√n / √2) (1 + c_δ √(ln((T + 1) M) / d))` with probability at least `1 - δ`. -/
theorem measureReal_discreteLipschitzConst_le_uniformSphere
    {M T n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n)
    {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hindep : iIndepFun (fun u : Fin M × Fin T ↦ xi u.1 u.2) P)
    (hLaw : ∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {δ : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : max (lipschitzSlackConst (1 / 32) δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤
      (d : ℝ)) :
    1 - δ ≤ P.real {ω |
      discreteLipschitzConst xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d)) ≤
        (√(n : ℝ) / √2) *
          (1 + lipschitzSlackConst (1 / 32) δ *
            √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ)))} := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (d : ℝ))
  have : NeZero d := ⟨hd_pos.ne'⟩
  refine measureReal_discreteLipschitzConst_le_of_sphereConcentration
    xCurr hxNext hLaw hM hT hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 32) hd fun u v huv ε hε ↦ ?_
  simpa using measureReal_abs_inner_ge_uniformSphere (hindep.indepFun huv)
    (hLaw u.1 u.2) (hLaw v.1 v.2) hε.1

/-- Gaussian-normalized formulation of the spherical discrete Lipschitz bound: normalizing
independent standard Gaussian draws `Z_t^i ~ N(0, I_d)` yields the same `1 - δ` high-probability
discrete Lipschitz bound. -/
theorem measureReal_discreteLipschitzConst_le_of_stdGaussian
    {M T n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n)
    {Z : Fin M → Fin T → Ω → LabelSpace d}
    (hindep : iIndepFun (fun u : Fin M × Fin T ↦ Z u.1 u.2) P)
    (hZ : ∀ i t, HasLaw (Z i t) (ProbabilityTheory.stdGaussian (LabelSpace d)) P)
    (e : Metric.sphere (0 : LabelSpace d) 1)
    {δ : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : max (lipschitzSlackConst (1 / 32) δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤
      (d : ℝ)) :
    1 - δ ≤ P.real {ω |
      discreteLipschitzConst xCurr xNext
          (fun i t ↦ (TauCeti.sphereDirection e (Z i t ω) : LabelSpace d)) ≤
        (√(n : ℝ) / √2) *
          (1 + lipschitzSlackConst (1 / 32) δ *
            √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ)))} :=
  measureReal_discreteLipschitzConst_le_uniformSphere xCurr hxNext
    (iIndepFun_sphereDirection_of_iIndepFun hindep e)
    (fun i t ↦ (hZ i t).sphereDirection_stdGaussian e) hM hT hδ0 hδ1 hd

/-- **Dimension-independent constant existence**: for every `δ ∈ (0, 1)`, there exists a strictly
positive constant `c_δ > 0` independent of `n, M, T, d` such that whenever `M ≥ 2`, `T ≥ 1`, and
`d ≥ max(c_δ² ln((T + 1) M), 2)`, any normalized-target dataset with independent uniform spherical
labels satisfies `L(D_ξ) ≤ (√n / √2) (1 + c_δ √(ln((T + 1) M) / d))` with probability at least
`1 - δ`. -/
theorem exists_lipschitzSlackConst_discreteLipschitzConst_le.{u}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c_δ : ℝ, 0 < c_δ ∧
      ∀ {M T n d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n},
        (∀ i t, xNext i t ∈ unitCube n) →
        ∀ {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1},
        iIndepFun (fun u : Fin M × Fin T ↦ xi u.1 u.2) P →
        (∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P) →
        2 ≤ M → 1 ≤ T →
        max (c_δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤ (d : ℝ) →
        1 - δ ≤ P.real {ω |
          discreteLipschitzConst xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d)) ≤
            (√(n : ℝ) / √2) * (1 + c_δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ)))} := by
  refine ⟨lipschitzSlackConst (1 / 32) δ, lipschitzSlackConst_pos (by norm_num) hδ.1 hδ.2, ?_⟩
  intro M T n d Ω _ P _ xCurr xNext hxNext xi hindep hLaw hM hT hd
  exact measureReal_discreteLipschitzConst_le_uniformSphere xCurr hxNext hindep hLaw hM hT
    hδ.1 hδ.2 hd

private lemma exists_kirszbraun_interpolant_of_discreteLipschitzConst_le
    {M T n d : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n)
    {xi : Fin M → Fin T → LabelSpace d} {B : ℝ} (hB : 0 ≤ B)
    (hlip_const : discreteLipschitzConst xCurr xNext xi ≤ B)
    (hinj : Function.Injective (fun u : Fin M × Fin T ↦ mkLifted (xCurr u.1 u.2) (xi u.1 u.2))) :
    ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesDataset F xCurr xNext xi ∧
      Set.range F ⊆ unitCube n ∧
      LipschitzWith (Real.toNNReal B) F := by
  classical
  let z : Fin M × Fin T → LiftedSpace n d := fun u ↦ mkLifted (xCurr u.1 u.2) (xi u.1 u.2)
  let s : Set (LiftedSpace n d) := Set.range z
  have hs_ne : s.Nonempty := ⟨z (⟨0, by omega⟩, ⟨0, by omega⟩), ⟨_, rfl⟩⟩
  let f : LiftedSpace n d → StateSpace n := fun w ↦
    if hw : w ∈ s then xNext (Classical.choose hw).1 (Classical.choose hw).2 else 0
  have hf_at : ∀ u : Fin M × Fin T, f (z u) = xNext u.1 u.2 := by
    intro u
    have hmem : z u ∈ s := ⟨u, rfl⟩
    have hu_eq : Classical.choose hmem = u := hinj (Classical.choose_spec hmem)
    simp only [f, hmem, ↓reduceDIte, hu_eq]
  have hf_lip : LipschitzOnWith (Real.toNNReal B) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    obtain ⟨u, rfl⟩ := hw₁
    obtain ⟨v, rfl⟩ := hw₂
    rw [Real.coe_toNNReal B hB, hf_at u, hf_at v]
    rcases eq_or_ne u v with rfl | huv
    · simp
    · have hpos : 0 < dist (z u) (z v) := dist_pos.mpr (hinj.ne huv)
      have hq : datasetPairQuotient xCurr xNext xi u v ≤ B :=
        (discreteLipschitzConst_le_iff hB).mp hlip_const u v huv
      rw [datasetPairQuotient_def, ← dist_mkLifted] at hq
      change dist (xNext u.1 u.2) (xNext v.1 v.2) ≤ B * dist (z u) (z v)
      rwa [dist_eq_norm, ← div_le_iff₀ hpos]
  obtain ⟨F, hF_lip, hF_eq, hF_range⟩ := hf_lip.exists_kirszbraun_extension_range_subset hs_ne
  refine ⟨F, ?_, ?_, hF_lip⟩
  · rw [interpolatesDataset_iff]
    intro i t
    calc F (z (i, t)) = f (z (i, t)) := hF_eq ⟨(i, t), rfl⟩
      _ = xNext i t := hf_at (i, t)
  · have himg : f '' s ⊆ unitCube n := by
      rintro _ ⟨w, ⟨u, rfl⟩, rfl⟩
      rw [hf_at u]
      exact hxNext u.1 u.2
    exact hF_range.trans
      ((isClosed_unitCube n).closure_subset_iff.mpr (convexHull_min himg (convex_unitCube n)))

/-- **High-probability Kirszbraun smooth interpolant**: under the hypotheses of the spherical
discrete Lipschitz bound, with probability at least `1 - δ` there exists a globally Lipschitz map
`F : LiftedSpace n d → StateSpace n` that interpolates the entire dataset `D_ξ`, maps into
`unitCube n`, and has Lipschitz constant at most
`(√n / √2) (1 + c_δ √(ln((T + 1) M) / d))`. -/
theorem measureReal_exists_kirszbraun_interpolant_le
    {M T n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (xCurr : Fin M → Fin T → StateSpace n) {xNext : Fin M → Fin T → StateSpace n}
    (hxNext : ∀ i t, xNext i t ∈ unitCube n)
    {xi : Fin M → Fin T → Ω → Metric.sphere (0 : LabelSpace d) 1}
    (hindep : iIndepFun (fun u : Fin M × Fin T ↦ xi u.1 u.2) P)
    (hLaw : ∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    {δ : ℝ} (hM : 2 ≤ M) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : max (lipschitzSlackConst (1 / 32) δ ^ 2 * Real.log (((T + 1) * M : ℕ) : ℝ)) 2 ≤
      (d : ℝ)) :
    let B := (√(n : ℝ) / √2) *
      (1 + lipschitzSlackConst (1 / 32) δ * √(Real.log (((T + 1) * M : ℕ) : ℝ) / (d : ℝ)))
    1 - δ ≤ P.real {ω | ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesDataset F xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d)) ∧
      Set.range F ⊆ unitCube n ∧
      LipschitzWith (Real.toNNReal B) F} := by
  intro B
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (d : ℝ))
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hcδ : 0 ≤ lipschitzSlackConst (1 / 32) δ :=
      (lipschitzSlackConst_pos (by norm_num) hδ0 hδ1).le
    positivity
  have hjoint := measureReal_discreteLipschitzConst_le_and_injective_of_sphereConcentration
    xCurr hxNext hLaw hM hT hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 32) hd fun u v huv ε hε ↦ by
      simpa using measureReal_abs_inner_ge_uniformSphere (hindep.indepFun huv)
        (hLaw u.1 u.2) (hLaw v.1 v.2) hε.1
  exact hjoint.trans (measureReal_mono (fun ω hω ↦
    exists_kirszbraun_interpolant_of_discreteLipschitzConst_le hM hT xCurr hxNext hB_nonneg
      hω.1 hω.2) (measure_ne_top P _))

/-! ### Concrete intended-domain non-vacuity witness -/

/-- Exact evaluation `lipschitzSlackConst (1 / 32) (1 / 2) = 32`. -/
theorem lipschitzSlackConst_one_div_32_half :
    lipschitzSlackConst (1 / 32) (1 / 2) = 32 := by
  rw [lipschitzSlackConst_def]
  have h1 : √2 / √(1 / 32 : ℝ) = 8 := by
    rw [← Real.sqrt_div zero_le_two, show (2 : ℝ) / (1 / 32) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2 : √(Real.log (2 / (1 / 2 : ℝ)) / ((1 / 32 : ℝ) * Real.log 2)) = 8 := by
    have harg : Real.log (2 / (1 / 2 : ℝ)) / ((1 / 32 : ℝ) * Real.log 2) = 8 ^ 2 := by
      rw [show (2 : ℝ) / (1 / 2) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      field_simp [hlog2_ne]
      norm_num
    rw [harg, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  norm_num

/-- Concrete non-vacuity witness on the product sphere probability space
`Ω = (Fin 2 × Fin 2) → Metric.sphere (0 : LabelSpace 5120) 1` at `n = 2`, `M = 2`, `T = 2`,
`δ = 1 / 2`, and `d = 5120` with non-constant current and target states in `unitCube 2`. -/
theorem exists_nonvacuous_spherical_lipschitz_concentration :
    let d : ℕ := 5120
    let Ω := (Fin 2 × Fin 2) → Metric.sphere (0 : LabelSpace d) 1
    let P : Measure Ω :=
      Measure.pi fun _ : Fin 2 × Fin 2 ↦ TauCeti.Probability.uniformSphereMeasure (LabelSpace d)
    ∃ xCurr xNext : Fin 2 → Fin 2 → StateSpace 2,
      (∀ i t, xCurr i t ∈ unitCube 2) ∧
      (∀ i t, xNext i t ∈ unitCube 2) ∧
      xCurr 0 0 ≠ xCurr 1 0 ∧
      xNext 0 0 ≠ xNext 1 0 ∧
      (1 / 2 : ℝ) ≤ P.real {ω : Ω |
        0 < discreteLipschitzConst xCurr xNext (fun i t ↦ (ω (i, t) : LabelSpace d)) ∧
        discreteLipschitzConst xCurr xNext (fun i t ↦ (ω (i, t) : LabelSpace d)) ≤
          1 + 32 * √(Real.log 6 / 5120) ∧
        ∃ F : LiftedSpace 2 d → StateSpace 2,
          InterpolatesDataset F xCurr xNext (fun i t ↦ (ω (i, t) : LabelSpace d)) ∧
          Set.range F ⊆ unitCube 2 ∧
          LipschitzWith (Real.toNNReal (1 + 32 * √(Real.log 6 / 5120))) F} := by
  intro d Ω P
  have : Nontrivial (LabelSpace d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; simp [d])
  let xCurr : Fin 2 → Fin 2 → StateSpace 2 := fun i t ↦
    if i = 0 then 0 else EuclideanSpace.single (0 : Fin 2) (if t = 0 then (1 / 2 : ℝ) else 1)
  let xNext : Fin 2 → Fin 2 → StateSpace 2 := fun i t ↦
    if t = 0 then EuclideanSpace.single (0 : Fin 2) (if i = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ))
    else EuclideanSpace.single (1 : Fin 2) 1
  have hxCurr : ∀ i t, xCurr i t ∈ unitCube 2 := by
    intro i t
    rw [mem_unitCube_iff]
    intro k
    fin_cases i <;> fin_cases t <;> fin_cases k <;> simp [xCurr]; norm_num
  have hxNext : ∀ i t, xNext i t ∈ unitCube 2 := by
    intro i t
    rw [mem_unitCube_iff]
    intro k
    fin_cases i <;> fin_cases t <;> fin_cases k <;> simp [xNext] <;> norm_num
  have hxCurr_ne : xCurr 0 0 ≠ xCurr 1 0 := by
    intro h
    have h0 := congrArg (fun v : StateSpace 2 ↦ v 0) h
    simp [xCurr] at h0
  have hxNext_ne : xNext 0 0 ≠ xNext 1 0 := by
    intro h
    have h0 := congrArg (fun v : StateSpace 2 ↦ v 0) h
    simp [xNext] at h0
    norm_num at h0
  let xi : Fin 2 → Fin 2 → Ω → Metric.sphere (0 : LabelSpace d) 1 := fun i t ω ↦ ω (i, t)
  have hindep : iIndepFun (fun u : Fin 2 × Fin 2 ↦ xi u.1 u.2) P := by
    simpa [xi, P] using
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 × Fin 2 ↦
        TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) (fun _ ↦ aemeasurable_id)
  have hLaw : ∀ i t, HasLaw (xi i t) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P :=
    fun i t ↦ ⟨(measurable_pi_apply (i, t)).aemeasurable,
      (MeasureTheory.measurePreserving_eval _ (i, t)).map_eq⟩
  have hd_bound :
      max (lipschitzSlackConst (1 / 32) (1 / 2) ^ 2 * Real.log (((2 + 1) * 2 : ℕ) : ℝ)) 2 ≤
        (d : ℝ) := by
    rw [lipschitzSlackConst_one_div_32_half]
    have hlog6 : Real.log 6 ≤ 5 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
    norm_num [d]
    linarith
  have hpos_lip : ∀ ω : Ω,
      0 < discreteLipschitzConst xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d)) := by
    intro ω
    have huv : ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (0 : Fin 2)) := by decide
    have hnum_pos : 0 < ‖xNext 0 0 - xNext 1 0‖ := norm_sub_pos_iff.mpr hxNext_ne
    have hden_pos : 0 < √(‖xCurr 0 0 - xCurr 1 0‖ ^ 2 +
        ‖(xi 0 0 ω : LabelSpace d) - (xi 1 0 ω : LabelSpace d)‖ ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have hx_pos : 0 < ‖xCurr 0 0 - xCurr 1 0‖ ^ 2 :=
        sq_pos_of_pos (norm_sub_pos_iff.mpr hxCurr_ne)
      positivity
    have hq_pos : 0 < datasetPairQuotient xCurr xNext (fun i t ↦ (xi i t ω : LabelSpace d))
        (0, 0) (1, 0) := by
      rw [datasetPairQuotient_def]
      exact div_pos hnum_pos hden_pos
    exact lt_of_lt_of_le hq_pos (datasetPairQuotient_le_discreteLipschitzConst xCurr xNext _ huv)
  have hB_eq : (√((2 : ℕ) : ℝ) / √2) *
      (1 + lipschitzSlackConst (1 / 32) (1 / 2) *
        √(Real.log (((2 + 1) * 2 : ℕ) : ℝ) / (d : ℝ))) =
      1 + 32 * √(Real.log 6 / 5120) := by
    norm_num [d, lipschitzSlackConst_one_div_32_half]
  have hjoint := measureReal_discreteLipschitzConst_le_and_injective_of_sphereConcentration
    xCurr hxNext hLaw (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 32) hd_bound fun u v huv ε hε ↦ by
      simpa using measureReal_abs_inner_ge_uniformSphere (hindep.indepFun huv)
        (hLaw u.1 u.2) (hLaw v.1 v.2) hε.1
  refine ⟨xCurr, xNext, hxCurr, hxNext, hxCurr_ne, hxNext_ne, ?_⟩
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, hB_eq] at hjoint
  refine hjoint.trans (measureReal_mono (fun ω hω ↦ ⟨hpos_lip ω, hω.1, ?_⟩) (measure_ne_top P _))
  have hB_nonneg : 0 ≤ 1 + 32 * √(Real.log 6 / 5120) := by positivity
  exact exists_kirszbraun_interpolant_of_discreteLipschitzConst_le (by decide) (by decide)
    xCurr hxNext hB_nonneg hω.1 hω.2

end Papers.arxiv_2605_29194
