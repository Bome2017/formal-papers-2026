module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2605_23556.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Self-Khatri-Rao Spherical Construction for Restricted-Dimension Margin

Formalization of Section 4 (`Construction.tex`) and Appendix B (`AppendixMissingConstruction.tex`)
from Bangachev, Bresler, Kogan, and Polyanskiy ("Is Dimensionality a Barrier for Retrieval
Models?", `arXiv:2605.23556v1`), proved under standard Lean axioms:

1. **Spherical squared-coordinate laws (`fact:betadistandpsherical`)**: the Beta law of the sum of
   the first `s < r` squared coordinates of a uniform random vector on `S^{r-1}`, the explicit
   Gamma-ratio Beta density formula, and a counterexample showing that the `s = r` boundary case
   (`z₁² + z₂² = 1` on `S¹`) is a point mass at `1` and admits no Lebesgue density.
2. **Beta tail estimate (`prop:betaconcentration`)**: the upper bound on `P[X ≤ δ]` for
   `X ~ Beta(s / 2, (r - s) / 2)` when `2 ≤ s ≤ r - 2` and `0 < δ ≤ 1`.
3. **Stirling Gamma-ratio asymptotics**: uniform two-sided bounds
   `(Γ(x) * Γ(y) / Γ(x + y)) ^ (1 / y) = Θ(y / (x + y))` for `x, y ≥ 1 / 2`.
4. **Symmetric vectorization & self-Khatri-Rao construction (`thm:main_construction`)**: isometric
   upper-triangular vectorization `symmVec`, Borel-measurable Gram-Schmidt orthogonal projection
   matrices `projMatrixOfTuple`, Fubini and union-bound argument on the product sphere, and the
   resulting lower bound on `restrictedMargin d A` for exact `k`-sparse matrices `A` together with
   two-sided `Θ` asymptotics for `constructionDelta N n k d`.
-/

public section

namespace Papers.arxiv_2605_23556

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix

/-! ## 1. Spherical Squared Coordinates & Beta Concentration -/

section BetaAndSphere

/-- **Fact `fact:betadistandpsherical` (`Construction.tex:5-11`)**: the sum of the first `s < r`
squared coordinates of a uniform vector on `S^{r-1}` has law `Beta(s / 2, (r - s) / 2)`. -/
theorem map_sum_sq_first_coords_uniformSphereMeasure {r s : ℕ} (hs : 1 ≤ s) (hsr : s < r) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r))).map
        (fun z ↦ ∑ i : Fin s, (z.val (Fin.castLE hsr.le i)) ^ 2) =
      ProbabilityTheory.betaMeasure ((s : ℝ) / 2) (((r - s : ℕ) : ℝ) / 2) := by
  let emb : Fin s ↪ Fin r := Fin.castLEEmb hsr.le
  let S : Finset (Fin r) := Finset.univ.map emb
  have hS_ne : S.Nonempty := ⟨emb ⟨0, by omega⟩, Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hSc_ne : Sᶜ.Nonempty := by
    refine ⟨⟨s, hsr⟩, Finset.mem_compl.mpr ?_⟩
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
    intro i hi
    have hlt : i.val < s := i.isLt
    have hval : i.val = s := congrArg Fin.val hi
    omega
  have hS_card : S.card = s := by simp [S]
  have hSc_card : Sᶜ.card = r - s := by rw [Finset.card_compl, Fintype.card_fin, hS_card]
  have hsum : (fun z : sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
      ∑ i : Fin s, (z.val (Fin.castLE hsr.le i)) ^ 2) =
      fun z ↦ ∑ j ∈ S, (z.val j) ^ 2 := by
    ext z; rw [Finset.sum_map]; rfl
  rw [hsum, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hS_ne hSc_ne, hS_card, hSc_card]

/-- **Fact `fact:betadistandpsherical` (`Construction.tex:8-10`)**: explicit Gamma-ratio formula
for `Beta(s / 2, (r - s) / 2)` density on `(0, 1)` when `s < r` (in particular for `1 ≤ s < r`). -/
theorem betaPDFReal_half_eq {r s : ℕ} (hsr : s < r) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    ProbabilityTheory.betaPDFReal ((s : ℝ) / 2) (((r - s : ℕ) : ℝ) / 2) x =
      (Real.Gamma ((r : ℝ) / 2) /
        (Real.Gamma ((s : ℝ) / 2) * Real.Gamma (((r - s : ℕ) : ℝ) / 2))) *
        x ^ ((s : ℝ) / 2 - 1) * (1 - x) ^ (((r - s : ℕ) : ℝ) / 2 - 1) := by
  have hsum : (s : ℝ) / 2 + ((r - s : ℕ) : ℝ) / 2 = (r : ℝ) / 2 := by
    rw [Nat.cast_sub hsr.le]; ring
  rw [ProbabilityTheory.betaPDFReal, ProbabilityTheory.beta, hsum]
  split_ifs with hx
  · rw [one_div_div]
  · exact absurd ⟨hx0, hx1⟩ hx

/-- **Errata counterexample (`Construction.tex:7`, `s = r`)**: at `s = r = 2`, the sum of all
squared coordinates of a point on `S¹` is identically `1`, so its law has mass `1` at `{1}` and
cannot admit a Lebesgue density `volume.withDensity f`. -/
theorem not_hasDensity_sum_sq_all_coords_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map
        (fun z ↦ ∑ i : Fin 2, (z.val i) ^ 2) {1} = 1 ∧
      ∀ f : ℝ → ℝ≥0∞, (MeasureTheory.volume.withDensity f) {1} = 0 := by
  refine ⟨?_, fun f ↦ ?_⟩
  · let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun z ↦ ∑ i : Fin 2, (z.val i) ^ 2
    have hg_meas : Measurable g := by fun_prop
    have hpre : g ⁻¹' {1} = Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true, g]
      have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
      rw [← EuclideanSpace.real_norm_sq_eq z.val, hz, one_pow]
    rw [Measure.map_apply hg_meas (MeasurableSet.singleton 1), hpre, measure_univ]
  · rw [withDensity_apply f (MeasurableSet.singleton 1),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

/-- **Proposition `prop:betaconcentration` (`Construction.tex:13-20`)**: tail estimate for
`Beta(s / 2, (r - s) / 2)` when `2 ≤ s` and `s + 2 ≤ r`. -/
theorem betaMeasure_Iic_le {r s : ℕ} (hs : 2 ≤ s) (hsr : s + 2 ≤ r) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (ProbabilityTheory.betaMeasure ((s : ℝ) / 2) (((r - s : ℕ) : ℝ) / 2)).real (Set.Iic δ) ≤
      (Real.Gamma ((r : ℝ) / 2) /
        (Real.Gamma ((s : ℝ) / 2) * Real.Gamma (((r - s : ℕ) : ℝ) / 2))) *
        δ ^ ((s : ℝ) / 2) := by
  let α : ℝ := (s : ℝ) / 2
  let β : ℝ := ((r - s : ℕ) : ℝ) / 2
  let C : ℝ := Real.Gamma ((r : ℝ) / 2) / (Real.Gamma α * Real.Gamma β)
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hrs_real : (2 : ℝ) ≤ ((r - s : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - s by omega)
  have hα_ge : 1 ≤ α := by dsimp [α]; linarith
  have hβ_ge : 1 ≤ β := by dsimp [β]; linarith
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hint_lhs : Integrable (fun x : ℝ ↦ betaPDFReal α β x * (Set.Iic δ).indicator 1 x)
      volume := by
    simp_rw [← smul_eq_mul]
    rw [← TauCeti.Probability.integrable_betaMeasure_iff hα_pos hβ_pos]
    have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα_pos hβ_pos
    exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable_indicator
      measurableSet_Iic
  have hint_rhs : Integrable ((Set.Ioo (0 : ℝ) δ).indicator fun _ ↦ C * δ ^ (α - 1)) volume :=
    (integrableOn_const (C := C * δ ^ (α - 1)) (hs := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Ioo
  have hmono : ∀ᵐ x ∂volume, betaPDFReal α β x * (Set.Iic δ).indicator 1 x ≤
      (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ C * δ ^ (α - 1)) x := by
    filter_upwards [(volume : Measure ℝ).ae_ne δ] with x hxne
    by_cases hx_gt : δ < x
    · rw [Set.indicator_of_notMem (by simpa using hx_gt), mul_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
    · have hx_le : x ≤ δ := le_of_not_gt hx_gt
      have hx_lt : x < δ := lt_of_le_of_ne hx_le hxne
      by_cases hx_pos : 0 < x
      · have hx_mem : x ∈ Set.Ioo (0 : ℝ) δ := ⟨hx_pos, hx_lt⟩
        rw [Set.indicator_of_mem (mem_Iic.mpr hx_le), Set.indicator_of_mem hx_mem, Pi.one_apply,
          mul_one, betaPDFReal_half_eq (by omega) hx_pos (lt_of_lt_of_le hx_lt hδ1)]
        have h1x : (1 - x) ^ (β - 1) ≤ 1 :=
          Real.rpow_le_one (by linarith [lt_of_lt_of_le hx_lt hδ1]) (by linarith) (by linarith)
        have hxα : x ^ (α - 1) ≤ δ ^ (α - 1) :=
          Real.rpow_le_rpow hx_pos.le hx_le (by linarith)
        calc C * x ^ (α - 1) * (1 - x) ^ (β - 1) ≤ C * x ^ (α - 1) * 1 :=
              mul_le_mul_of_nonneg_left h1x (mul_nonneg hC_nonneg (Real.rpow_nonneg hx_pos.le _))
          _ ≤ C * δ ^ (α - 1) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hxα hC_nonneg
      · have hpdf0 : betaPDFReal α β x = 0 := by
          rw [betaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx_pos]
        have hx_not : x ∉ Set.Ioo (0 : ℝ) δ := fun h ↦ hx_pos h.1
        rw [hpdf0, zero_mul, Set.indicator_of_notMem hx_not]
  have hcalc : (betaMeasure α β).real (Set.Iic δ) =
      ∫ x, betaPDFReal α β x * (Set.Iic δ).indicator 1 x ∂volume := by
    rw [← integral_indicator_one measurableSet_Iic,
      TauCeti.Probability.integral_betaMeasure_eq hα_pos hβ_pos]
    rfl
  calc (betaMeasure α β).real (Set.Iic δ)
      = ∫ x, betaPDFReal α β x * (Set.Iic δ).indicator 1 x ∂volume := hcalc
    _ ≤ ∫ x, (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ C * δ ^ (α - 1)) x ∂volume :=
        integral_mono_ae hint_lhs hint_rhs hmono
    _ = (volume.real (Set.Ioo (0 : ℝ) δ)) * (C * δ ^ (α - 1)) := by
        rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul]
    _ = C * δ ^ α := by
        rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hδ0.le]
        have hrpow : δ * δ ^ (α - 1) = δ ^ α := by
          nth_rewrite 1 [← Real.rpow_one δ]
          rw [← Real.rpow_add hδ0, add_sub_cancel]
        calc δ * (C * δ ^ (α - 1)) = C * (δ * δ ^ (α - 1)) := by ring
          _ = C * δ ^ α := by rw [hrpow]

end BetaAndSphere

/-! ## 2. Gamma Function Ratio Asymptotics -/

section GammaAsymptotics

private lemma stirling_ratio_rpow_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ^ (x - 1 / 2) * y ^ (y - 1 / 2) / (x + y) ^ (x + y - 1 / 2)) ^ (1 / y) =
      (y / (x + y)) * (x / (x + y)) ^ (x / y) * ((1 / x + 1 / y) ^ (1 / (2 * y))) := by
  have hxy : 0 < x + y := by linarith
  have hsplit : x ^ (x - 1 / 2) * y ^ (y - 1 / 2) / (x + y) ^ (x + y - 1 / 2) =
      (y / (x + y)) ^ y * (x / (x + y)) ^ x * ((1 / x + 1 / y) ^ (1 / 2 : ℝ)) := by
    have hx_eq : x ^ (x - 1 / 2 : ℝ) = x ^ x * x ^ (-(1 / 2) : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hx]
    have hy_eq : y ^ (y - 1 / 2 : ℝ) = y ^ y * y ^ (-(1 / 2) : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hy]
    have hxy_eq : (x + y) ^ (x + y - 1 / 2 : ℝ) =
        (x + y) ^ x * (x + y) ^ y * (x + y) ^ (-(1 / 2) : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hxy, Real.rpow_add hxy]
    have hpow_half : (1 / x + 1 / y) ^ (1 / 2 : ℝ) =
        x ^ (-(1 / 2) : ℝ) * y ^ (-(1 / 2) : ℝ) / (x + y) ^ (-(1 / 2) : ℝ) := by
      have hfrac : 1 / x + 1 / y = (x + y) / (x * y) := by field_simp [hx.ne', hy.ne']; ring
      rw [hfrac, Real.div_rpow hxy.le (mul_pos hx hy).le, Real.mul_rpow hx.le hy.le,
        Real.rpow_neg hx.le, Real.rpow_neg hy.le, Real.rpow_neg hxy.le]
      field_simp [(Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hy _).ne',
        (Real.rpow_pos_of_pos hxy _).ne']
    rw [hx_eq, hy_eq, hxy_eq, Real.div_rpow hy.le hxy.le, Real.div_rpow hx.le hxy.le, hpow_half]
    field_simp [(Real.rpow_pos_of_pos hxy _).ne']
  rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_one_div_cancel hy.ne',
    Real.rpow_one, mul_one_div, one_div_mul_one_div]

/-- **Gamma Function Asymptotics Lemma (`AppendixMissingConstruction.tex:17-64`)**: for all
`x, y ≥ 1 / 2`, `(Γ(x) * Γ(y) / Γ(x + y)) ^ (1 / y)` lies within constant positive multiples of
`y / (x + y)`. -/
theorem exists_gamma_ratio_rpow_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {x y : ℝ}, 1 / 2 ≤ x → 1 / 2 ≤ y →
      c₁ * (y / (x + y)) ≤ (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y) ∧
        (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y) ≤ c₂ * (y / (x + y)) := by
  let c₁ : ℝ := Real.exp (-(1 / 6)) * (Real.exp 1)⁻¹ * Real.exp (-(1 / (2 * Real.exp 1)))
  let c₂ : ℝ := 2 * Real.pi * Real.exp (2 / 3) * 4
  refine ⟨c₁, c₂, by positivity, by positivity, fun {x y} hx hy ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy0 : 0 < x + y := by linarith
  let S : ℝ → ℝ := fun t ↦ Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)
  have hSx_pos : 0 < S x := by positivity
  have hSy_pos : 0 < S y := by positivity
  have hSxy_pos : 0 < S (x + y) := by positivity
  let R : ℝ := x ^ (x - 1 / 2) * y ^ (y - 1 / 2) / (x + y) ^ (x + y - 1 / 2)
  have hR_pos : 0 < R := by positivity
  have hS_ratio : S x * S y / S (x + y) = Real.sqrt (2 * Real.pi) * R := by
    have hexp : Real.exp (-x) * Real.exp (-y) / Real.exp (-(x + y)) = 1 := by
      rw [← Real.exp_add, show -x + -y = -(x + y) by ring, div_self (Real.exp_pos _).ne']
    calc S x * S y / S (x + y)
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) * R *
            (Real.exp (-x) * Real.exp (-y) / Real.exp (-(x + y))) := by dsimp [S, R]; ring
      _ = Real.sqrt (2 * Real.pi) * R := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne', hexp, mul_one]
  have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
    simpa using Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)
  have hexp_12x : Real.exp (1 / (12 * x)) ≤ Real.exp (1 / 6) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hexp_12y : Real.exp (1 / (12 * y)) ≤ Real.exp (1 / 6) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hexp_12xy : Real.exp (1 / (12 * (x + y))) ≤ Real.exp (1 / 12) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hG_upper : Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) ≤
      Real.sqrt (2 * Real.pi) * Real.exp (1 / 3) * R := by
    have hnum : Real.Gamma x * Real.Gamma y ≤ S x * S y * Real.exp (1 / 3) := by
      calc Real.Gamma x * Real.Gamma y
          ≤ (S x * Real.exp (1 / (12 * x))) * (S y * Real.exp (1 / (12 * y))) :=
            mul_le_mul (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hx0).le
              (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hy0).le
              (Real.Gamma_pos_of_pos hy0).le (by positivity)
        _ ≤ (S x * Real.exp (1 / 6)) * (S y * Real.exp (1 / 6)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_12x hSx_pos.le)
              (mul_le_mul_of_nonneg_left hexp_12y hSy_pos.le) (by positivity) (by positivity)
        _ = S x * S y * Real.exp (1 / 3) := by
            rw [show (1 : ℝ) / 3 = 1 / 6 + 1 / 6 by norm_num, Real.exp_add]; ring
    calc Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)
        ≤ (S x * S y * Real.exp (1 / 3)) / S (x + y) :=
          div_le_div₀ (by positivity) hnum hSxy_pos (Real.sqrt_two_pi_mul_rpow_lt_Gamma hxy0).le
      _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 3) * R := by
          rw [mul_div_right_comm, hS_ratio]; ring
  have hG_lower :
      Real.exp (-(1 / 12)) * R ≤ Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
    have hden : Real.Gamma (x + y) ≤ S (x + y) * Real.exp (1 / 12) :=
      (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hxy0).le.trans
        (mul_le_mul_of_nonneg_left hexp_12xy hSxy_pos.le)
    calc Real.exp (-(1 / 12)) * R
        ≤ Real.exp (-(1 / 12)) * (Real.sqrt (2 * Real.pi) * R) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR_pos.le hsqrt_ge) (by positivity)
      _ = (S x * S y) / (S (x + y) * Real.exp (1 / 12)) := by
          rw [← hS_ratio, Real.exp_neg]; field_simp [hSxy_pos.ne']
      _ ≤ (Real.Gamma x * Real.Gamma y) / Real.Gamma (x + y) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (Real.sqrt_two_pi_mul_rpow_lt_Gamma hx0).le
              (Real.sqrt_two_pi_mul_rpow_lt_Gamma hy0).le hSy_pos.le
              (Real.Gamma_pos_of_pos hx0).le)
            (Real.Gamma_pos_of_pos hxy0) hden
  have hy_inv_pos : 0 < 1 / y := div_pos zero_lt_one hy0
  have hy_inv_le : 1 / y ≤ 2 := by rw [div_le_iff₀ hy0]; linarith
  have hsqrt_pow_le : (Real.sqrt (2 * Real.pi)) ^ (1 / y) ≤ 2 * Real.pi := by
    calc (Real.sqrt (2 * Real.pi)) ^ (1 / y) ≤ (Real.sqrt (2 * Real.pi)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hsqrt_ge hy_inv_le
      _ = 2 * Real.pi := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
  have hexp3_pow_le : (Real.exp (1 / 3)) ^ (1 / y) ≤ Real.exp (2 / 3) := by
    rw [← Real.exp_mul, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hy_inv_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hexp12_pow_ge : Real.exp (-(1 / 6)) ≤ (Real.exp (-(1 / 12))) ^ (1 / y) := by
    rw [← Real.exp_mul, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonpos_left hy_inv_le (by norm_num : -(1 / 12 : ℝ) ≤ 0)]
  have hratio_lower : (Real.exp 1)⁻¹ ≤ (x / (x + y)) ^ (x / y) := by
    have h1 : (1 + y / x) ^ (x / y) ≤ Real.exp 1 := by
      have hadd := Real.add_one_le_exp (y / x)
      rw [add_comm] at hadd
      calc (1 + y / x) ^ (x / y) ≤ (Real.exp (y / x)) ^ (x / y) :=
            Real.rpow_le_rpow (by positivity) hadd (div_pos hx0 hy0).le
        _ = Real.exp 1 := by
            rw [← Real.exp_mul, mul_comm (y / x), div_mul_div_cancel₀ hy0.ne', div_self hx0.ne']
    have hinv_eq : x / (x + y) = (1 + y / x)⁻¹ := by field_simp [hx0.ne']
    rw [hinv_eq, Real.inv_rpow (by positivity), inv_le_inv₀ (Real.exp_pos 1) (by positivity)]
    exact h1
  have hratio_upper : (x / (x + y)) ^ (x / y) ≤ 1 :=
    Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      (by positivity)
  have hsum_inv_lower : Real.exp (-(1 / (2 * Real.exp 1))) ≤ (1 / x + 1 / y) ^ (1 / (2 * y)) := by
    have hlog_y : Real.log y ≤ y / Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hy0 (Real.exp_pos 1))
      rw [Real.log_div hy0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
      linarith
    have hinv_y : Real.exp (-(1 / (2 * Real.exp 1))) ≤ (y⁻¹) ^ (1 / (2 * y)) := by
      rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, Real.rpow_def_of_pos hy0, Real.exp_le_exp]
      have hdiv : Real.log y / (2 * y) ≤ 1 / (2 * Real.exp 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc Real.log y * (2 * Real.exp 1) ≤ (y / Real.exp 1) * (2 * Real.exp 1) :=
              mul_le_mul_of_nonneg_right hlog_y (by positivity)
          _ = 1 * (2 * y) := by field_simp [(Real.exp_pos 1).ne']
      linarith [show Real.log y * -(1 / (2 * y)) = -(Real.log y / (2 * y)) by ring]
    exact hinv_y.trans (Real.rpow_le_rpow (by positivity)
      (by linarith [div_pos one_pos hx0, one_div y]) (by positivity))
  have hsum_inv_upper : (1 / x + 1 / y) ^ (1 / (2 * y)) ≤ 4 := by
    have hx2 : 1 / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith
    have hy2 : 1 / y ≤ 2 := by rw [div_le_iff₀ hy0]; linarith
    have hexp1 : 1 / (2 * y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc (1 / x + 1 / y) ^ (1 / (2 * y)) ≤ (4 : ℝ) ^ (1 / (2 * y)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
      _ = 4 := Real.rpow_one 4
  have hR_eq := stirling_ratio_rpow_eq hx0 hy0
  constructor
  · calc c₁ * (y / (x + y))
        = Real.exp (-(1 / 6)) * ((y / (x + y)) * (Real.exp 1)⁻¹ *
            Real.exp (-(1 / (2 * Real.exp 1)))) := by dsimp [c₁]; ring
      _ ≤ (Real.exp (-(1 / 12))) ^ (1 / y) * R ^ (1 / y) := by
          refine mul_le_mul hexp12_pow_ge ?_ (by positivity) (by positivity)
          rw [hR_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hratio_lower (by positivity))
            hsum_inv_lower (by positivity) (by positivity)
      _ = (Real.exp (-(1 / 12)) * R) ^ (1 / y) := by rw [Real.mul_rpow (by positivity) hR_pos.le]
      _ ≤ (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y) :=
          Real.rpow_le_rpow (by positivity) hG_lower hy_inv_pos.le
  · calc (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y)
        ≤ (Real.sqrt (2 * Real.pi) * Real.exp (1 / 3) * R) ^ (1 / y) :=
          Real.rpow_le_rpow (by positivity) hG_upper hy_inv_pos.le
      _ = (Real.sqrt (2 * Real.pi)) ^ (1 / y) * (Real.exp (1 / 3)) ^ (1 / y) * R ^ (1 / y) := by
          rw [Real.mul_rpow (by positivity) hR_pos.le,
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (2 * Real.pi) * Real.exp (2 / 3) * ((y / (x + y)) * 1 * 4) := by
          refine mul_le_mul (mul_le_mul hsqrt_pow_le hexp3_pow_le (by positivity) (by positivity))
            ?_ (by positivity) (by positivity)
          rw [hR_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hratio_upper (by positivity))
            hsum_inv_upper (by positivity) (by positivity)
      _ = c₂ * (y / (x + y)) := by dsimp [c₂]; ring

end GammaAsymptotics

/-! ## 3. Symmetric Vectorization and Gram-Schmidt Projections -/

section SymmVecAndProjection

private lemma card_upperTri (r : ℕ) :
    Fintype.card {p : Fin r × Fin r // p.1 ≤ p.2} = r * (r + 1) / 2 := by
  let U : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  let D : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 = p.2
  let G : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hLD : Disjoint L D := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [L, D, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h1.ne h2
  have hU : U = L ∪ D := by
    ext p; simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      le_iff_lt_or_eq]
  have hD_card : D.card = r := by
    have hD_eq : D = Finset.univ.image (fun i : Fin r ↦ (i, i)) := by
      ext p; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ ↦ by cases hi; rfl⟩
    rw [hD_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_fin]
  have hLG_card : L.card = G.card := by
    have hG_eq : G = L.image Prod.swap := by
      ext p; simp only [G, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk]
      exact ⟨fun h ↦ ⟨p.2, p.1, h, rfl⟩, fun ⟨a, b, h, hab⟩ ↦ by cases hab; exact h⟩
    rw [hG_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have huniv : Finset.univ = (L ∪ D) ∪ G := by
    ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      L, D, G]; rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
  have hLDG : Disjoint (L ∪ D) G := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, L, D, G, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h <;> omega
  have hsum : r * r = L.card + D.card + G.card := by
    have := congrArg Finset.card huniv
    rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.card_union_of_disjoint hLDG, Finset.card_union_of_disjoint hLD] at this
  have hU_card : U.card = L.card + D.card := by rw [hU, Finset.card_union_of_disjoint hLD]
  have hr : r * (r + 1) = r * r + r := by ring
  rw [Fintype.card_subtype]; change U.card = r * (r + 1) / 2; omega

/-- Canonical enumeration of upper-triangular pairs `{(i, j) : Fin r × Fin r // i ≤ j}`. -/
noncomputable def upperTriEquiv (r : ℕ) :
    Fin (r * (r + 1) / 2) ≃ {p : Fin r × Fin r // p.1 ≤ p.2} :=
  (Fintype.equivFinOfCardEq (card_upperTri r)).symm

/-- Isometric vectorization of an `r × r` symmetric matrix into `ℝ^{r(r+1)/2}` using diagonal
entries `M i i` and scaled upper-triangular off-diagonal entries `√2 * M i j` (`i < j`). -/
noncomputable def symmVec (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin (r * (r + 1) / 2)) :=
  WithLp.toLp 2 fun k ↦
    if (upperTriEquiv r k).1.1 = (upperTriEquiv r k).1.2 then
      M (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.1
    else Real.sqrt 2 * M (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.2

/-- Definitional unfolding of `symmVec`. -/
theorem symmVec_def (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    symmVec r M = WithLp.toLp 2 fun k ↦
      if (upperTriEquiv r k).1.1 = (upperTriEquiv r k).1.2 then
        M (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.1
      else Real.sqrt 2 * M (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.2 := by rfl

/-- Coordinatewise evaluation of `symmVec`. -/
@[simp] theorem symmVec_apply (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ)
    (k : Fin (r * (r + 1) / 2)) :
    symmVec r M k =
      if (upperTriEquiv r k).1.1 = (upperTriEquiv r k).1.2 then
        M (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.1
      else Real.sqrt 2 * M (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.2 := by rfl

/-- For two symmetric matrices `M₁, M₂`, `⟪symmVec r M₁, symmVec r M₂⟫_ℝ` equals the Frobenius
inner product `∑ i, ∑ j, M₁ i j * M₂ i j`. -/
theorem inner_symmVec_eq_frobenius {r : ℕ} {M₁ M₂ : Matrix (Fin r) (Fin r) ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) :
    ⟪symmVec r M₁, symmVec r M₂⟫_ℝ = ∑ i : Fin r, ∑ j : Fin r, M₁ i j * M₂ i j := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, symmVec_apply]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let f : Fin r × Fin r → ℝ := fun p ↦ M₁ p.1 p.2 * M₂ p.1 p.2
  have hequiv : (∑ k : Fin (r * (r + 1) / 2),
      (if (upperTriEquiv r k).1.1 = (upperTriEquiv r k).1.2 then
          M₂ (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.1
        else Real.sqrt 2 * M₂ (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.2) *
      (if (upperTriEquiv r k).1.1 = (upperTriEquiv r k).1.2 then
          M₁ (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.1
        else Real.sqrt 2 * M₁ (upperTriEquiv r k).1.1 (upperTriEquiv r k).1.2)) =
      ∑ p : {p : Fin r × Fin r // p.1 ≤ p.2},
        if p.1.1 = p.1.2 then f p.1 else 2 * f p.1 := by
    refine Fintype.sum_equiv (upperTriEquiv r) _ _ fun k ↦ ?_
    split_ifs with h
    · dsimp [f]; rw [h]; ring
    · calc Real.sqrt 2 * M₂ _ _ * (Real.sqrt 2 * M₁ _ _)
          = (Real.sqrt 2 * Real.sqrt 2) * (M₁ _ _ * M₂ _ _) := by ring
        _ = 2 * f (upperTriEquiv r k).1 := by rw [hsq2]
  rw [hequiv]
  have hsub : (∑ p : {p : Fin r × Fin r // p.1 ≤ p.2},
      if p.1.1 = p.1.2 then f p.1 else 2 * f p.1) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≤ p.2),
        (if p.1 = p.2 then f p else 2 * f p) :=
    (Finset.sum_subtype (Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≤ p.2))
      (fun _ ↦ by simp) (fun p ↦ if p.1 = p.2 then f p else 2 * f p)).symm
  have hD : Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2) ∪
      Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2) =
      Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≤ p.2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      le_iff_eq_or_lt]
  have hdisj1 : Disjoint (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 = p.2)
      (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 < p.2) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.ne h1
  have hsplit_upper : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≤ p.2),
      (if p.1 = p.2 then f p else 2 * f p) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2), f p) +
        2 * ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), f p := by
    rw [← hD, Finset.sum_union hdisj1, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp.ne]
  have hgt_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.2 < p.1), f p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), f p := by
    have hG_eq : Finset.univ.filter (fun p : Fin r × Fin r ↦ p.2 < p.1) =
        (Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2)).image Prod.swap := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk]
      exact ⟨fun h ↦ ⟨p.2, p.1, h, rfl⟩, fun ⟨a, b, h, hab⟩ ↦ by cases hab; exact h⟩
    rw [hG_eq, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun p _ ↦ by simp [f, h₁.apply p.2 p.1, h₂.apply p.2 p.1]
  have hfull : ∑ i : Fin r, ∑ j : Fin r, M₁ i j * M₂ i j =
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2), f p) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2), f p) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.2 < p.1), f p := by
    rw [← Fintype.sum_prod_type']
    have huniv : (Finset.univ : Finset (Fin r × Fin r)) =
        Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≤ p.2) ∪
          Finset.univ.filter (fun p : Fin r × Fin r ↦ p.2 < p.1) := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact le_or_gt p.1 p.2
    have hdisj2 : Disjoint (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≤ p.2)
        (Finset.univ.filter fun p : Fin r × Fin r ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    nth_rewrite 1 [huniv]; rw [Finset.sum_union hdisj2, ← hD, Finset.sum_union hdisj1]
  rw [hsub, hsplit_upper, hfull, hgt_eq]; ring

private noncomputable def gsResid {r m : ℕ} (prev : Fin m → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  w - ∑ j : Fin m, ⟪prev j, w⟫_ℝ • prev j

private noncomputable def gsPickFallback (r m : ℕ) (prev : Fin m → EuclideanSpace ℝ (Fin r)) :
    ℕ → EuclideanSpace ℝ (Fin r)
  | 0 => 0
  | i + 1 =>
    if hi : i < r then
      let cand := gsResid prev (EuclideanSpace.single ⟨i, hi⟩ 1)
      if cand ≠ 0 then cand else gsPickFallback r m prev i
    else gsPickFallback r m prev i

private noncomputable def gsNext (r k m : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin r))
    (prev : Fin m → EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  let cand := if hmk : m < k then gsResid prev (v ⟨m, hmk⟩) else 0
  let raw := if cand ≠ 0 then cand else gsPickFallback r m prev r
  ‖raw‖⁻¹ • raw

private noncomputable def gsPrefix (r k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin r))
  | 0 => Fin.elim0
  | m + 1 =>
    let prev := gsPrefix r k v m
    if _hm : m < r then Fin.snoc prev (gsNext r k m v prev) else Fin.snoc prev 0

private lemma gsPrefix_succ_of_lt {r k m : ℕ} (hm : m < r)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    gsPrefix r k v (m + 1) = Fin.snoc (gsPrefix r k v m) (gsNext r k m v (gsPrefix r k v m)) := by
  simp [gsPrefix, hm]

private lemma gsPrefix_succ_of_ge {r k m : ℕ} (hm : r ≤ m)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    gsPrefix r k v (m + 1) = Fin.snoc (gsPrefix r k v m) 0 := by
  simp [gsPrefix, hm.not_gt]

private lemma inner_gsResid_eq_zero {r m : ℕ} {prev : Fin m → EuclideanSpace ℝ (Fin r)}
    (hprev : Orthonormal ℝ prev) (w : EuclideanSpace ℝ (Fin r)) (i : Fin m) :
    ⟪prev i, gsResid prev w⟫_ℝ = 0 := by
  classical
  rw [gsResid, inner_sub_right, inner_sum]
  have hsum : ∑ j : Fin m, ⟪prev i, ⟪prev j, w⟫_ℝ • prev j⟫_ℝ = ⟪prev i, w⟫_ℝ := by
    simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp hprev i]; simp
  rw [hsum, sub_self]

private lemma mem_span_of_gsResid_eq_zero {r m : ℕ} (prev : Fin m → EuclideanSpace ℝ (Fin r))
    {w : EuclideanSpace ℝ (Fin r)} (hw : gsResid prev w = 0) :
    w ∈ Submodule.span ℝ (Set.range prev) := by
  rw [sub_eq_zero.mp hw]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma exists_gsResid_single_ne_zero {r m : ℕ} (hm : m < r)
    (prev : Fin m → EuclideanSpace ℝ (Fin r)) :
    ∃ i : Fin r, gsResid prev (EuclideanSpace.single i 1) ≠ 0 := by
  by_contra h; push Not at h
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range prev) := by
    intro x _
    have hrange : Set.range (⇑(PiLp.basisFun 2 ℝ (Fin r))) =
        Set.range fun i : Fin r ↦ EuclideanSpace.single i (1 : ℝ) := by
      ext y; simp [PiLp.basisFun_apply]
    have hx : x ∈ Submodule.span ℝ (Set.range fun i : Fin r ↦ EuclideanSpace.single i (1 : ℝ)) :=
      hrange ▸ (PiLp.basisFun 2 ℝ (Fin r)).mem_span x
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨i, rfl⟩; exact mem_span_of_gsResid_eq_zero prev (h i)
  have hle : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range prev)) := by
    simpa only [finrank_top] using Submodule.finrank_mono hspan
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range prev)) ≤ m := by
    refine (finrank_span_le_card (Set.range prev)).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  omega

private lemma gsPickFallback_spec {r m : ℕ} (prev : Fin m → EuclideanSpace ℝ (Fin r)) :
    ∀ idx : ℕ, (∃ i : Fin r, i.val < idx ∧ gsResid prev (EuclideanSpace.single i 1) ≠ 0) →
      gsPickFallback r m prev idx ≠ 0 ∧
        ∃ i : Fin r, gsPickFallback r m prev idx = gsResid prev (EuclideanSpace.single i 1)
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | idx + 1, ⟨i, hi, hne⟩ => by
    by_cases hidx : idx < r
    · simp only [gsPickFallback, hidx, ↓reduceDIte]
      split_ifs with hcand
      · exact ⟨hcand, ⟨⟨idx, hidx⟩, rfl⟩⟩
      · have hcand0 : gsResid prev (EuclideanSpace.single ⟨idx, hidx⟩ 1) = 0 := not_not.mp hcand
        have hlt : i.val < idx := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | heq
          · exact h
          · have hi_eq : i = ⟨idx, hidx⟩ := Fin.ext heq
            exact absurd hcand0 (hi_eq ▸ hne)
        exact gsPickFallback_spec prev idx ⟨i, hlt, hne⟩
    · simp only [gsPickFallback, hidx, ↓reduceDIte]
      exact gsPickFallback_spec prev idx ⟨i, by have := i.isLt; omega, hne⟩

private lemma gsNext_spec {r k m : ℕ} (hm : m < r) (v : Fin k → EuclideanSpace ℝ (Fin r))
    (prev : Fin m → EuclideanSpace ℝ (Fin r)) :
    ∃ w : EuclideanSpace ℝ (Fin r),
      gsResid prev w ≠ 0 ∧ gsNext r k m v prev = ‖gsResid prev w‖⁻¹ • gsResid prev w := by
  dsimp [gsNext]
  by_cases hmk : m < k
  · by_cases hne : gsResid prev (v ⟨m, hmk⟩) = 0
    · obtain ⟨i, hi⟩ := exists_gsResid_single_ne_zero hm prev
      obtain ⟨hfb, j, hj⟩ := gsPickFallback_spec prev r ⟨i, i.isLt, hi⟩
      refine ⟨EuclideanSpace.single j 1, hj ▸ hfb, ?_⟩
      simp [hmk, hne, hj]
    · refine ⟨v ⟨m, hmk⟩, hne, ?_⟩
      simp [hmk, hne]
  · obtain ⟨i, hi⟩ := exists_gsResid_single_ne_zero hm prev
    obtain ⟨hfb, j, hj⟩ := gsPickFallback_spec prev r ⟨i, i.isLt, hi⟩
    refine ⟨EuclideanSpace.single j 1, hj ▸ hfb, ?_⟩
    simp [hmk, hj]

private lemma orthonormal_gsPrefix {r k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    ∀ m : ℕ, m ≤ r → Orthonormal ℝ (gsPrefix r k v m)
  | 0, _ => by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i
  | m + 1, hmr => by
    have hm : m < r := Nat.lt_of_succ_le hmr
    have hprev := orthonormal_gsPrefix v m hm.le
    obtain ⟨w, hw_ne, hw_eq⟩ := gsNext_spec hm v (gsPrefix r k v m)
    have hnorm : ‖gsNext r k m v (gsPrefix r k v m)‖ = 1 := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have horth : ∀ i : Fin m, ⟪gsPrefix r k v m i, gsNext r k m v (gsPrefix r k v m)⟫_ℝ = 0 :=
      fun i ↦ by rw [hw_eq, real_inner_smul_right, inner_gsResid_eq_zero hprev w i, mul_zero]
    rw [orthonormal_iff_ite, gsPrefix_succ_of_lt hm v]
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.snoc_last, ↓reduceIte, real_inner_self_eq_norm_sq, hnorm, one_pow]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte]
      rw [real_inner_comm]; exact horth j'
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne, ↓reduceIte]
      exact horth i'
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact orthonormal_iff_ite.mp hprev i' j'

private lemma gsPrefix_castLE {r k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      gsPrefix r k v n (Fin.castLE hmn i) = gsPrefix r k v m i
  | m, 0, hmn, i => by
    have hm : m = 0 := Nat.le_zero.mp hmn; subst hm; exact Fin.elim0 i
  | m, n + 1, hmn, i => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hm : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hcast : Fin.castLE hmn i = Fin.castSucc (Fin.castLE hm i) := rfl
      rw [hcast]
      by_cases hn : n < r
      · rw [gsPrefix_succ_of_lt hn v, Fin.snoc_castSucc, gsPrefix_castLE v hm i]
      · rw [gsPrefix_succ_of_ge (not_lt.mp hn) v, Fin.snoc_castSucc, gsPrefix_castLE v hm i]

private lemma mem_span_gsPrefix_of_lt {r k : ℕ} (hkr : k ≤ r)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) (t : Fin k) :
    v t ∈ Submodule.span ℝ (Set.range (gsPrefix r k v k)) := by
  have hsub : Submodule.span ℝ (Set.range (gsPrefix r k v (t.val + 1))) ≤
      Submodule.span ℝ (Set.range (gsPrefix r k v k)) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
    rw [← gsPrefix_castLE v (by omega : t.val + 1 ≤ k) j]
    exact Submodule.subset_span ⟨_, rfl⟩
  refine hsub ?_
  set m := t.val
  have hmk : m < k := t.isLt
  have hmr : m < r := lt_of_lt_of_le hmk hkr
  set prev := gsPrefix r k v m
  set cand := gsResid prev (v t)
  have hprev_sub : Submodule.span ℝ (Set.range prev) ≤
      Submodule.span ℝ (Set.range (gsPrefix r k v (m + 1))) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
    dsimp [prev]; rw [← gsPrefix_castLE v (Nat.le_succ m) j]
    exact Submodule.subset_span ⟨_, rfl⟩
  by_cases hcand : cand = 0
  · exact hprev_sub (mem_span_of_gsResid_eq_zero prev hcand)
  · have hlast : gsPrefix r k v (m + 1) (Fin.last m) = ‖cand‖⁻¹ • cand := by
      have hcand' : gsResid (gsPrefix r k v m) (v ⟨m, hmk⟩) ≠ 0 := hcand
      rw [gsPrefix_succ_of_lt hmr v, Fin.snoc_last, gsNext]
      simp [hmk, hcand', prev, cand]; rfl
    have hcand_mem : cand ∈ Submodule.span ℝ (Set.range (gsPrefix r k v (m + 1))) := by
      have hunit : ‖cand‖⁻¹ • cand ∈ Submodule.span ℝ (Set.range (gsPrefix r k v (m + 1))) := by
        rw [← hlast]; exact Submodule.subset_span ⟨Fin.last m, rfl⟩
      have hsmul := Submodule.smul_mem _ ‖cand‖ hunit
      rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hcand), one_smul] at hsmul
    have hrem : ∑ j : Fin m, ⟪prev j, v t⟫_ℝ • prev j ∈
        Submodule.span ℝ (Set.range (gsPrefix r k v (m + 1))) :=
      hprev_sub (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hsum : v t = cand + ∑ j : Fin m, ⟪prev j, v t⟫_ℝ • prev j := by
      dsimp [cand, gsResid]; abel
    rw [hsum]
    exact Submodule.add_mem _ hcand_mem hrem

private lemma measurable_gsResid {r m : ℕ} {α : Type*} [MeasurableSpace α]
    {prev : α → Fin m → EuclideanSpace ℝ (Fin r)} (hprev : Measurable prev)
    {w : α → EuclideanSpace ℝ (Fin r)} (hw : Measurable w) :
    Measurable fun a ↦ gsResid (prev a) (w a) := by
  have hpi : ∀ j : Fin m, Measurable fun a ↦ ⟪prev a j, w a⟫_ℝ • prev a j := fun j ↦ by
    have hj : Measurable fun a ↦ prev a j := (measurable_pi_apply j).comp hprev
    exact ((continuous_inner (𝕜 := ℝ)).measurable.comp (hj.prodMk hw)).smul hj
  exact hw.sub (Finset.measurable_sum _ fun j _ ↦ hpi j)

private lemma measurable_gsPickFallback (r m : ℕ) {α : Type*} [MeasurableSpace α]
    {prev : α → Fin m → EuclideanSpace ℝ (Fin r)} (hprev : Measurable prev) :
    ∀ idx : ℕ, Measurable fun a ↦ gsPickFallback r m (prev a) idx
  | 0 => measurable_const
  | idx + 1 => by
    classical
    by_cases hidx : idx < r
    · simp only [gsPickFallback, hidx, ↓reduceDIte]
      have hcand := measurable_gsResid hprev
        (measurable_const (a := EuclideanSpace.single ⟨idx, hidx⟩ 1))
      exact Measurable.ite (hcand (measurableSet_singleton 0).compl) hcand
        (measurable_gsPickFallback r m hprev idx)
    · simp only [gsPickFallback, hidx, ↓reduceDIte]
      exact measurable_gsPickFallback r m hprev idx

private lemma measurable_gsPrefix (r k : ℕ) :
    ∀ m : ℕ, Measurable fun v : Fin k → EuclideanSpace ℝ (Fin r) ↦ gsPrefix r k v m
  | 0 => measurable_const
  | m + 1 => by
    classical
    have hprev := measurable_gsPrefix r k m
    by_cases hmr : m < r
    · have hcand : Measurable fun v ↦
          if hmk : m < k then gsResid (gsPrefix r k v m) (v ⟨m, hmk⟩) else 0 := by
        by_cases hmk : m < k
        · simp only [hmk, ↓reduceDIte]
          exact measurable_gsResid hprev (measurable_pi_apply (⟨m, hmk⟩ : Fin k))
        · simp only [hmk, ↓reduceDIte]; exact measurable_const
      have hraw : Measurable fun v : Fin k → EuclideanSpace ℝ (Fin r) ↦
          let cand := if hmk : m < k then gsResid (gsPrefix r k v m) (v ⟨m, hmk⟩) else 0
          if cand ≠ 0 then cand else gsPickFallback r m (gsPrefix r k v m) r :=
        Measurable.ite (hcand (measurableSet_singleton 0).compl) hcand
          (measurable_gsPickFallback r m hprev r)
      have hnext : Measurable fun v : Fin k → EuclideanSpace ℝ (Fin r) ↦
          gsNext r k m v (gsPrefix r k v m) :=
        (continuous_norm.measurable.comp hraw).inv.smul hraw
      rw [measurable_pi_iff]
      intro i
      simp_rw [gsPrefix_succ_of_lt hmr]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact hnext
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hprev
    · rw [measurable_pi_iff]
      intro i
      simp_rw [gsPrefix_succ_of_ge (not_lt.mp hmr)]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact measurable_const
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hprev

/-- Borel-measurable rank-`k` orthogonal projection matrix onto the `k`-dimensional subspace
obtained by deterministic Gram-Schmidt orthogonalization (with standard-basis fallback) of
`v : Fin k → EuclideanSpace ℝ (Fin r)`. -/
noncomputable def projMatrixOfTuple (r k : ℕ)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ t : Fin k, Matrix.vecMulVec (gsPrefix r k v k t).ofLp (gsPrefix r k v k t).ofLp

private lemma vecMulVec_self_isSymm {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) :
    (Matrix.vecMulVec x.ofLp x.ofLp).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- `projMatrixOfTuple r k v` is symmetric for every `v`. -/
theorem projMatrixOfTuple_isSymm (r k : ℕ)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    (projMatrixOfTuple r k v).IsSymm := by
  ext i j
  simp [projMatrixOfTuple, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    mul_comm]

private lemma inner_symmVec_projMatrixOfTuple_vecMulVec {r k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin r)) (a : EuclideanSpace ℝ (Fin r)) :
    ⟪symmVec r (projMatrixOfTuple r k v),
      symmVec r (Matrix.vecMulVec a.ofLp a.ofLp)⟫_ℝ =
      ∑ t : Fin k, ⟪gsPrefix r k v k t, a⟫_ℝ ^ 2 := by
  rw [inner_symmVec_eq_frobenius (projMatrixOfTuple_isSymm r k v) (vecMulVec_self_isSymm a)]
  simp only [projMatrixOfTuple, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hterm : ∀ t : Fin k, ⟪gsPrefix r k v k t, a⟫_ℝ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, (gsPrefix r k v k t i * gsPrefix r k v k t j) * (a i * a j) := by
    intro t; rw [PiLp.inner_apply, sq]
    simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, Finset.sum_mul]
  calc ∑ i : Fin r, ∑ j : Fin r, ∑ t : Fin k,
        (gsPrefix r k v k t i * gsPrefix r k v k t j) * (a i * a j)
      = ∑ i : Fin r, ∑ t : Fin k, ∑ j : Fin r,
          (gsPrefix r k v k t i * gsPrefix r k v k t j) * (a i * a j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : Fin k, ∑ i : Fin r, ∑ j : Fin r,
          (gsPrefix r k v k t i * gsPrefix r k v k t j) * (a i * a j) := Finset.sum_comm

/-- `‖symmVec r (projMatrixOfTuple r k v)‖ = √k` whenever `k ≤ r`. -/
theorem norm_symmVec_projMatrixOfTuple (r k : ℕ) (hkr : k ≤ r)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    ‖symmVec r (projMatrixOfTuple r k v)‖ = Real.sqrt k := by
  have horth := orthonormal_gsPrefix v k hkr
  have hsymm := projMatrixOfTuple_isSymm r k v
  have hsq : ‖symmVec r (projMatrixOfTuple r k v)‖ ^ 2 = (k : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_symmVec_eq_frobenius hsymm hsymm]
    simp only [projMatrixOfTuple, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hterm : ∀ t s : Fin k, ⟪gsPrefix r k v k t, gsPrefix r k v k s⟫_ℝ ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r,
          (gsPrefix r k v k t i * gsPrefix r k v k t j) *
            (gsPrefix r k v k s i * gsPrefix r k v k s j) := fun t s ↦ by
      rw [PiLp.inner_apply, sq]
      simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ i : Fin r, (∑ j : Fin r, ∑ t : Fin k, ∑ s : Fin k,
        (gsPrefix r k v k t i * gsPrefix r k v k t j) *
          (gsPrefix r k v k s i * gsPrefix r k v k s j)) =
        ∑ t : Fin k, ∑ s : Fin k, ∑ j : Fin r,
          (gsPrefix r k v k t i * gsPrefix r k v k t j) *
            (gsPrefix r k v k s i * gsPrefix r k v k s j) := fun i ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Fin k, (∑ i : Fin r, ∑ s : Fin k, ∑ j : Fin r,
        (gsPrefix r k v k t i * gsPrefix r k v k t j) *
          (gsPrefix r k v k s i * gsPrefix r k v k s j)) =
        ∑ s : Fin k, ∑ i : Fin r, ∑ j : Fin r,
          (gsPrefix r k v k t i * gsPrefix r k v k t j) *
            (gsPrefix r k v k s i * gsPrefix r k v k s j) := fun _ ↦ Finset.sum_comm
    simp_rw [h2, ← hterm]
    classical
    simp_rw [orthonormal_iff_ite.mp horth]
    simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For `t : Fin k` and `k ≤ r`,
`⟪symmVec r (projMatrixOfTuple r k v), symmVec r (v_t v_tᵀ)⟫ = ‖v_t‖^2`. -/
theorem inner_symmVec_projMatrixOfTuple_self (r k : ℕ) (hkr : k ≤ r)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) (t : Fin k) :
    ⟪symmVec r (projMatrixOfTuple r k v),
      symmVec r (Matrix.vecMulVec (v t).ofLp (v t).ofLp)⟫_ℝ = ‖v t‖ ^ 2 := by
  classical
  rw [inner_symmVec_projMatrixOfTuple_vecMulVec]
  have horth := orthonormal_gsPrefix v k hkr
  have hmem := mem_span_gsPrefix_of_lt hkr v t
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hcoeff : ∀ s : Fin k, ⟪gsPrefix r k v k s, v t⟫_ℝ = c s := fun s ↦ by
    rw [← hc, inner_sum]; simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp horth s]; simp
  simp_rw [hcoeff]
  rw [← real_inner_self_eq_norm_sq, ← hc, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_inner]
  simp_rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp horth _ s]
  simp [sq]

/-- Extending the orthonormal `k`-tuple of `projMatrixOfTuple` to a linear isometry `Q` expresses
`1 - ⟪symmVec r P, symmVec r (a aᵀ)⟫` as the sum of the last `r - k` squared coordinates of
`Q a`. -/
theorem exists_linearIsometryEquiv_sub_inner_projMatrixOfTuple (r k : ℕ) (hkr : k ≤ r)
    (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    ∃ Q : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r),
      ∀ a : EuclideanSpace ℝ (Fin r), ‖a‖ = 1 →
        1 - ⟪symmVec r (projMatrixOfTuple r k v),
          symmVec r (Matrix.vecMulVec a.ofLp a.ofLp)⟫_ℝ =
          ∑ t : Fin (r - k), (Q a ⟨k + t.val, by omega⟩) ^ 2 := by
  let u := gsPrefix r k v k
  have hu : Orthonormal ℝ u := orthonormal_gsPrefix v k hkr
  let S : Set (Fin r) := {i : Fin r | i.val < k}
  let v' : Fin r → EuclideanSpace ℝ (Fin r) := fun i ↦ if hi : i.val < k then u ⟨i.val, hi⟩ else 0
  have hv' : Orthonormal ℝ (S.domRestrict v') := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1.val < k := i.2
    have hj : j.1.val < k := j.2
    simp only [Set.domRestrict_apply, v', hi, hj, ↓reduceDIte]
    rw [orthonormal_iff_ite.mp hu]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1.val, hi⟩ : Fin k) ≠ ⟨j.1.val, hj⟩ := fun h ↦
        hij (Subtype.ext (Fin.ext (Fin.mk.inj h)))
      simp [hij, hne]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r)) (ι := Fin r) (by simp) hv'
  refine ⟨b.repr, fun a ha ↦ ?_⟩
  rw [inner_symmVec_projMatrixOfTuple_vecMulVec]
  have hnorm_Q : ∑ i : Fin r, (b.repr a i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq (b.repr a), LinearIsometryEquiv.norm_map, ha, one_pow]
  let eSplit : Fin k ⊕ Fin (r - k) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkr))
  have hsplit : ∑ i : Fin r, (b.repr a i) ^ 2 =
      (∑ t : Fin k, (b.repr a (Fin.castLE hkr t)) ^ 2) +
        ∑ t : Fin (r - k), (b.repr a ⟨k + t.val, by omega⟩) ^ 2 := by
    rw [← Fintype.sum_equiv eSplit (fun x ↦ (b.repr a (eSplit x)) ^ 2)
      (fun i ↦ (b.repr a i) ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
  have hfirst : ∀ t : Fin k, ⟪gsPrefix r k v k t, a⟫_ℝ = b.repr a (Fin.castLE hkr t) :=
    fun t ↦ by
      change ⟪u t, a⟫_ℝ = b.repr a (Fin.castLE hkr t)
      rw [OrthonormalBasis.repr_apply_apply, hb (Fin.castLE hkr t) t.isLt]
      simp [v', t.isLt]
  simp_rw [hfirst]
  linarith [hnorm_Q, hsplit]

/-- `projMatrixOfTuple r k` is Borel measurable. -/
theorem measurable_projMatrixOfTuple (r k : ℕ) :
    Measurable (projMatrixOfTuple r k) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [projMatrixOfTuple, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hcoord : ∀ idx : Fin r, Measurable fun v : Fin k → EuclideanSpace ℝ (Fin r) ↦
      gsPrefix r k v k t idx := fun idx ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) idx).measurable.comp
      ((measurable_pi_apply t).comp (measurable_gsPrefix r k k))
  exact (hcoord i).mul (hcoord j)

end SymmVecAndProjection

/-! ## 4. Main Construction Theorem (`thm:main_construction`) -/

section MainConstruction

/-- Rank parameter `r = ⌊(√(8d - 7) - 1) / 2⌋` used in the self-Khatri-Rao construction. -/
noncomputable def constructionRank (d : ℕ) : ℕ :=
  Nat.floor ((Real.sqrt (8 * (d : ℝ) - 7) - 1) / 2)

/-- Definitional unfolding of `constructionRank`. -/
theorem constructionRank_def (d : ℕ) :
    constructionRank d = Nat.floor ((Real.sqrt (8 * (d : ℝ) - 7) - 1) / 2) := by rfl

/-- Margin parameter `Δ` in the self-Khatri-Rao construction. -/
noncomputable def constructionDelta (N n k d : ℕ) : ℝ :=
  (Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((constructionRank d - k : ℕ) : ℝ) / 2) /
    (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((constructionRank d : ℝ) / 2))) ^
    (2 / ((constructionRank d - k : ℕ) : ℝ))

/-- Definitional unfolding of `constructionDelta`. -/
theorem constructionDelta_def (N n k d : ℕ) :
    constructionDelta N n k d =
      (Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((constructionRank d - k : ℕ) : ℝ) / 2) /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((constructionRank d : ℝ) / 2))) ^
        (2 / ((constructionRank d - k : ℕ) : ℝ)) := by rfl

private lemma constructionRank_bounds {k d : ℕ} (hk : 2 ≤ k) (hd : k ^ 2 + 5 * k + 7 ≤ 2 * d) :
    k + 2 ≤ constructionRank d ∧ constructionRank d * (constructionRank d + 1) / 2 + 1 ≤ d := by
  have heven : Even (k ^ 2 + 5 * k) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨2 * m ^ 2 + 5 * m, by ring⟩
    · exact ⟨2 * m ^ 2 + 7 * m + 3, by ring⟩
  rcases heven with ⟨q, hq⟩
  have hd8 : k ^ 2 + 5 * k + 8 ≤ 2 * d := by omega
  have h8d_ge : ((2 * k + 5 : ℕ) : ℝ) ^ 2 ≤ 8 * (d : ℝ) - 7 := by
    have hnat : (2 * k + 5) ^ 2 + 7 ≤ 8 * d := by nlinarith
    have hreal : ((2 * k + 5 : ℕ) : ℝ) ^ 2 + 7 ≤ 8 * (d : ℝ) := by exact_mod_cast hnat
    linarith
  have hsqrt_ge : (2 * k + 5 : ℝ) ≤ Real.sqrt (8 * (d : ℝ) - 7) := by
    calc (2 * k + 5 : ℝ) = Real.sqrt (((2 * k + 5 : ℕ) : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]; push_cast; ring
      _ ≤ Real.sqrt (8 * (d : ℝ) - 7) := Real.sqrt_le_sqrt h8d_ge
  have hkr : k + 2 ≤ constructionRank d := by
    rw [constructionRank_def]
    exact Nat.le_floor (by push_cast; linarith)
  have hfloor_le : (constructionRank d : ℝ) ≤ (Real.sqrt (8 * (d : ℝ) - 7) - 1) / 2 := by
    rw [constructionRank_def]
    exact Nat.floor_le (by linarith)
  have hsq_le : (2 * (constructionRank d : ℝ) + 1) ^ 2 ≤ 8 * (d : ℝ) - 7 := by
    calc (2 * (constructionRank d : ℝ) + 1) ^ 2 ≤ (Real.sqrt (8 * (d : ℝ) - 7)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 8 * (d : ℝ) - 7 :=
          Real.sq_sqrt (by linarith [h8d_ge, sq_nonneg ((2 * k + 5 : ℕ) : ℝ)])
  have hnat_sq : (2 * constructionRank d + 1) ^ 2 + 7 ≤ 8 * d := by exact_mod_cast (by linarith :
    (2 * (constructionRank d : ℝ) + 1) ^ 2 + 7 ≤ 8 * (d : ℝ))
  have hmul : 4 * (constructionRank d * (constructionRank d + 1)) + 8 ≤ 8 * d := by nlinarith
  rcases Nat.even_mul_succ_self (constructionRank d) with ⟨t, ht⟩
  exact ⟨hkr, by rw [ht]; omega⟩

private lemma constructionDelta_pos_and_le_one {N n k d : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k)
    (hkn : k < n) (hd : k ^ 2 + 5 * k + 7 ≤ 2 * d) :
    0 < constructionDelta N n k d ∧ constructionDelta N n k d ≤ 1 := by
  have hkr : k + 2 ≤ constructionRank d := (constructionRank_bounds hk hd).1
  let r := constructionRank d
  let α : ℝ := (k : ℝ) / 2
  let β : ℝ := ((r - k : ℕ) : ℝ) / 2
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrk_real : (2 : ℝ) ≤ ((r - k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - k by omega)
  have hα1 : 1 ≤ α := by dsimp [α]; linarith
  have hβ1 : 1 ≤ β := by dsimp [β]; linarith
  have hsum : α + β = (r : ℝ) / 2 := by
    dsimp [α, β]; rw [Nat.cast_sub (by omega : k ≤ r)]; ring
  have hbeta_le_one : ProbabilityTheory.beta α β ≤ 1 := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]
    calc ∫ t in (0 : ℝ)..1, t ^ (α - 1) * (1 - t) ^ (β - 1)
        ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith) (by linarith)
              ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
            intervalIntegrable_const fun t ht ↦ ?_
          have h1 : t ^ (α - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
          have h2 : (1 - t) ^ (β - 1) ≤ 1 :=
            Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
          simpa only [mul_one] using
            mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [ht.2]) _) zero_le_one
      _ = 1 := by simp
  have hden_ge : (2 : ℝ) ≤ 2 * (N : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - k by omega)
    nlinarith
  have hr_pos : 0 < (r : ℝ) / 2 := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    linarith
  have hbase_pos : 0 < Real.Gamma α * Real.Gamma β /
      (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (by linarith) (Real.Gamma_pos_of_pos hr_pos))
  have hbase_le : Real.Gamma α * Real.Gamma β /
      (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)) ≤ 1 := by
    have heq : Real.Gamma α * Real.Gamma β /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)) =
        ProbabilityTheory.beta α β / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ)) := by
      rw [ProbabilityTheory.beta, hsum]; ring
    rw [heq, div_le_one (by linarith)]
    linarith
  rw [constructionDelta_def]
  exact ⟨Real.rpow_pos_of_pos hbase_pos _, Real.rpow_le_one hbase_pos.le hbase_le (by positivity)⟩

private lemma continuous_symmVec (r : ℕ) : Continuous (symmVec r) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (r * (r + 1) / 2) ↦ ℝ)).comp
    (continuous_pi fun m ↦ ?_)
  split_ifs <;> fun_prop

private lemma good_sphere_fiber_le {N n k r : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (hkn : k < n)
    (hkr : k ≤ r) (hkr2 : k + 2 ≤ r) {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ 1)
    (hΔ_pow : Δ ^ (((r - k : ℕ) : ℝ) / 2) =
      Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((r - k : ℕ) : ℝ) / 2) /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)))
    (vw : Fin k → EuclideanSpace ℝ (Fin r)) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r))
      {z : sphere (0 : EuclideanSpace ℝ (Fin r)) 1 |
        1 - Δ ≤ ⟪symmVec r (projMatrixOfTuple r k vw),
          symmVec r (Matrix.vecMulVec z.val.ofLp z.val.ofLp)⟫_ℝ} ≤
      ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin r)
  let S := sphere (0 : E) 1
  have : Nontrivial E := by
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact inferInstance
  let μ₀ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_sub_inner_projMatrixOfTuple r k hkr vw
  let gQ : S → S := Subtype.map Q fun x hx ↦ by
    simpa only [S, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hx
  let hsum : S → ℝ := fun u ↦ ∑ t : Fin (r - k), (u.val ⟨k + t.val, by omega⟩) ^ 2
  have hset_eq : {z : S | 1 - Δ ≤ ⟪symmVec r (projMatrixOfTuple r k vw),
      symmVec r (Matrix.vecMulVec z.val.ofLp z.val.ofLp)⟫_ℝ} = (hsum ∘ gQ) ⁻¹' Set.Iic Δ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Set.mem_Iic]
    have hz_norm : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hQ_eq := hQ z.val hz_norm
    have hsum_eq : hsum (gQ z) = ∑ t : Fin (r - k), (Q z.val ⟨k + t.val, by omega⟩) ^ 2 := rfl
    rw [hsum_eq, ← hQ_eq]
    constructor <;> intro h <;> linarith
  have hgQ_meas : Measurable gQ := Q.continuous.measurable.subtype_map _
  have hhsum_meas : Measurable hsum := Finset.measurable_sum _ fun t _ ↦
    ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).measurable.pow_const 2
  have hlaw : μ₀.map (hsum ∘ gQ) =
      ProbabilityTheory.betaMeasure (((r - k : ℕ) : ℝ) / 2) ((k : ℝ) / 2) := by
    rw [← Measure.map_map hhsum_meas hgQ_meas, LinearIsometryEquiv.map_uniformSphereMeasure Q]
    let emb : Fin (r - k) ↪ Fin r := ⟨fun t ↦ ⟨k + t.val, by omega⟩, fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
    let Trk : Finset (Fin r) := Finset.univ.map emb
    have hTrk_ne : Trk.Nonempty :=
      ⟨emb ⟨0, by omega⟩, Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    have hTrkc_ne : Trkᶜ.Nonempty := by
      refine ⟨⟨0, by omega⟩, Finset.mem_compl.mpr ?_⟩
      simp only [Trk, Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
      intro t ht; have : k + t.val = 0 := congrArg Fin.val ht; omega
    have hTrk_card : Trk.card = r - k := by simp [Trk]
    have hTrkc_card : Trkᶜ.card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hTrk_card]; omega
    have hhsum_eq : hsum = fun u : S ↦ ∑ j ∈ Trk, (u.val j) ^ 2 := by
      ext u; rw [Finset.sum_map]; rfl
    rw [hhsum_eq, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hTrk_ne hTrkc_ne,
      hTrk_card, hTrkc_card]
  rw [hset_eq, ← Measure.map_apply (hhsum_meas.comp hgQ_meas) measurableSet_Iic, hlaw]
  have hconc := betaMeasure_Iic_le (r := r) (s := r - k) (by omega) (by omega) hΔ_pos hΔ_le
  rw [show r - (r - k) = k by omega] at hconc
  have hrk_real : (2 : ℝ) ≤ ((r - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - k)
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have hrk_pos : (0 : ℝ) < ((r - k : ℕ) : ℝ) / 2 := by linarith
  have hk_half_pos : (0 : ℝ) < (k : ℝ) / 2 := by linarith
  have hr_half_pos : (0 : ℝ) < (r : ℝ) / 2 := by linarith
  have : IsProbabilityMeasure
      (ProbabilityTheory.betaMeasure (((r - k : ℕ) : ℝ) / 2) ((k : ℝ) / 2)) :=
    isProbabilityMeasureBeta hrk_pos hk_half_pos
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Set.Iic Δ))]
  refine ENNReal.ofReal_le_ofReal (hconc.trans_eq ?_)
  rw [hΔ_pow]
  have hG1 := (Real.Gamma_pos_of_pos hk_half_pos).ne'
  have hG2 := (Real.Gamma_pos_of_pos hrk_pos).ne'
  have hG3 := (Real.Gamma_pos_of_pos hr_half_pos).ne'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
  field_simp [hG1, hG2, hG3, hN0, hnk0]

private lemma pi_bad_events_avoidable {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {N n k : ℕ} (hN : 1 ≤ N) (hkn : k < n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsExactKSparseMatrix k A)
    (bad : Fin N → Fin n → Set (Fin n → α))
    (hmeas : ∀ j i, MeasurableSet (bad j i))
    (hfiber : ∀ j i, A j i = 0 → ∀ w : Fin n → α,
      μ₀ {z : α | Function.update w i z ∈ bad j i} ≤
        ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ)))) :
    ∃ a : Fin n → α, ∀ j i, A j i = 0 → a ∉ bad j i := by
  let μ : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μ₀)
  have : IsProbabilityMeasure μ := inferInstance
  have hbad_le : ∀ j i, A j i = 0 →
      μ (bad j i) ≤ ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) := fun j i hij ↦ by
    let upd : (Fin n → α) × α → (Fin n → α) := fun q ↦ Function.update q.1 i q.2
    have hupd : Measurable upd := measurable_update'
    have hpre : μ (bad j i) = (μ.prod μ₀) (upd ⁻¹' bad j i) :=
      ((TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ↦ μ₀) i).measure_preimage
        (hmeas j i).nullMeasurableSet).symm
    rw [hpre, Measure.prod_apply (hupd (hmeas j i))]
    calc ∫⁻ w : Fin n → α, μ₀ (Prod.mk w ⁻¹' (upd ⁻¹' bad j i)) ∂μ
        ≤ ∫⁻ _ : Fin n → α, ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) ∂μ :=
          lintegral_mono fun w ↦ hfiber j i hij w
      _ = ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) := by
          rw [lintegral_const, measure_univ, mul_one]
  let zeroPairs : Finset (Fin N × Fin n) := Finset.univ.filter fun p ↦ A p.1 p.2 = 0
  have hzero_card : zeroPairs.card = N * (n - k) := by
    have hsum_card : zeroPairs.card =
        ∑ j : Fin N, (Finset.univ.filter fun i : Fin n ↦ A j i = 0).card := by
      simp only [zeroPairs, Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ j : Fin N, (Finset.univ.filter fun i : Fin n ↦ A j i = 0).card = n - k :=
      fun j ↦ by
        have hcomp : Finset.univ.filter (fun i : Fin n ↦ A j i = 0) = (rowSupport A j)ᶜ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            mem_rowSupport_iff]
          rcases ((isBinaryMatrix_iff A).mp ((isExactKSparseMatrix_iff k A).mp hA).1) j i with
            h | h <;> simp [h]
        rw [hcomp, Finset.card_compl, Fintype.card_fin,
          ((isExactKSparseMatrix_iff k A).mp hA).2 j]
    simp [hsum_card, hrow]
  have hunion_lt : μ (⋃ p ∈ zeroPairs, bad p.1 p.2) < 1 := by
    calc μ (⋃ p ∈ zeroPairs, bad p.1 p.2)
        ≤ ∑ p ∈ zeroPairs, μ (bad p.1 p.2) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ zeroPairs, ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun p hp ↦ hbad_le p.1 p.2 (by simpa [zeroPairs] using hp)
      _ = ((N * (n - k) : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) := by
          rw [Finset.sum_const, hzero_card, nsmul_eq_mul]
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_natCast (N * (n - k)), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
          push_cast; field_simp [hN0, hnk0]
      _ < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  have hgood_ne : (⋃ p ∈ zeroPairs, bad p.1 p.2)ᶜ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    rw [hne, measure_univ] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  rcases hgood_ne with ⟨a, ha⟩
  exact ⟨a, fun j i hij hmem ↦
    ha (Set.mem_iUnion₂.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hmem⟩)⟩

private lemma exists_good_sphere_family {N n k r : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (hkn : k < n)
    (hkr : k ≤ r) (hkr2 : k + 2 ≤ r) {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ 1)
    (hΔ_pow : Δ ^ (((r - k : ℕ) : ℝ) / 2) =
      Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((r - k : ℕ) : ℝ) / 2) /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)))
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsExactKSparseMatrix k A)
    (idx : ∀ j : Fin N, Fin k ≃ rowSupport A j) :
    ∃ a : Fin n → sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      ∀ j i, A j i = 0 →
        ⟪symmVec r (projMatrixOfTuple r k fun t ↦ (a (idx j t).1).val),
          symmVec r (Matrix.vecMulVec (a i).val.ofLp (a i).val.ofLp)⟫_ℝ ≤ 1 - Δ := by
  let E := EuclideanSpace ℝ (Fin r)
  let S := sphere (0 : E) 1
  have : Nontrivial E := by
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact inferInstance
  let μ₀ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let badSet : Fin N → Fin n → Set (Fin n → S) := fun j i ↦
    {a : Fin n → S | 1 - Δ ≤ ⟪symmVec r (projMatrixOfTuple r k fun t ↦ (a (idx j t).1).val),
      symmVec r (Matrix.vecMulVec (a i).val.ofLp (a i).val.ofLp)⟫_ℝ}
  have hbad_meas : ∀ j i, MeasurableSet (badSet j i) := fun j i ↦ by
    have htU_meas : Measurable fun a : Fin n → S ↦
        symmVec r (projMatrixOfTuple r k fun t ↦ (a (idx j t).1).val) :=
      (continuous_symmVec r).measurable.comp ((measurable_projMatrixOfTuple r k).comp
        (measurable_pi_iff.mpr fun t ↦
          continuous_subtype_val.measurable.comp (measurable_pi_apply (idx j t).1)))
    have htV_meas : Measurable fun a : Fin n → S ↦
        symmVec r (Matrix.vecMulVec (a i).val.ofLp (a i).val.ofLp) := by
      have hmat : Continuous fun x : S ↦ Matrix.vecMulVec x.val.ofLp x.val.ofLp :=
        continuous_matrix fun p q ↦
          ((PiLp.continuous_apply 2 _ p).comp continuous_subtype_val).mul
            ((PiLp.continuous_apply 2 _ q).comp continuous_subtype_val)
      exact ((continuous_symmVec r).comp hmat).measurable.comp (measurable_pi_apply i)
    exact ((continuous_inner (𝕜 := ℝ)).measurable.comp
      (htU_meas.prodMk htV_meas)) measurableSet_Ici
  have hfiber : ∀ j i, A j i = 0 → ∀ w : Fin n → S,
      μ₀ {z : S | Function.update w i z ∈ badSet j i} ≤
        ENNReal.ofReal (1 / (2 * (N : ℝ) * ((n - k : ℕ) : ℝ))) := fun j i hij w ↦ by
    have hnot_mem : ∀ t : Fin k, (idx j t).1 ≠ i := fun t ht ↦ by
      have h1 : A j i = 1 := (mem_rowSupport_iff A j i).mp (ht ▸ (idx j t).2)
      linarith
    let vw : Fin k → E := fun t ↦ (w (idx j t).1).val
    have hvw_eq : ∀ z : S, (fun t : Fin k ↦ (Function.update w i z (idx j t).1).val) = vw :=
      fun z ↦ funext fun t ↦ by simp [vw, Function.update_of_ne (hnot_mem t)]
    have hset_eq : {z : S | Function.update w i z ∈ badSet j i} =
        {z : S | 1 - Δ ≤ ⟪symmVec r (projMatrixOfTuple r k vw),
          symmVec r (Matrix.vecMulVec z.val.ofLp z.val.ofLp)⟫_ℝ} := by
      ext z
      change (1 - Δ ≤ ⟪symmVec r (projMatrixOfTuple r k fun t ↦
          (Function.update w i z (idx j t).1).val),
          symmVec r (Matrix.vecMulVec (Function.update w i z i).val.ofLp
            (Function.update w i z i).val.ofLp)⟫_ℝ) ↔ _
      rw [hvw_eq, Function.update_self]; rfl
    rw [hset_eq]
    exact good_sphere_fiber_le hN hk hkn hkr hkr2 hΔ_pos hΔ_le hΔ_pow vw
  obtain ⟨a, ha⟩ := pi_bad_events_avoidable μ₀ hN hkn hA badSet hbad_meas hfiber
  refine ⟨a, fun j i hij ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact ha j i hij hlt.le

private noncomputable def appendCoord {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp t)

private lemma inner_appendCoord {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ⟪appendCoord u s, appendCoord v t⟫_ℝ = ⟪u, v⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc (n := d)]
  simp only [appendCoord, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm t s]

private lemma norm_sq_appendCoord {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖appendCoord u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_appendCoord, real_inner_self_eq_norm_sq]; ring

/-- **Main Construction Theorem (`thm:main_construction`, `Introduction.tex:273-282`,
`Construction.tex:22-53`)**: for any exact `k`-sparse matrix `A ∈ {0, 1}^{N × n}` with `N ≥ 1`,
`k ≥ 2`, `k < n`, and `2d ≥ k² + 5k + 7`, the self-Khatri-Rao spherical construction yields a
margin-`Δ / (2(√k + 1) - Δ)` embedding in dimension `d`. -/
theorem restrictedMargin_ge_khatriRao {N n k d : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (hkn : k < n)
    (hd : k ^ 2 + 5 * k + 7 ≤ 2 * d) {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsExactKSparseMatrix k A) :
    constructionDelta N n k d /
      (2 * (Real.sqrt (k : ℝ) + 1) - constructionDelta N n k d) ≤ restrictedMargin d A := by
  obtain ⟨hkr2, hdr⟩ := constructionRank_bounds hk hd
  let r := constructionRank d
  have hkr : k ≤ r := by omega
  let Δ := constructionDelta N n k d
  obtain ⟨hΔ_pos, hΔ_le⟩ := constructionDelta_pos_and_le_one hN hk hkn hd
  have hΔ_pow : Δ ^ (((r - k : ℕ) : ℝ) / 2) =
      Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((r - k : ℕ) : ℝ) / 2) /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)) := by
    have hrk_pos : (0 : ℝ) < ((r - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - k by omega)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hbase_nonneg : 0 ≤ Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((r - k : ℕ) : ℝ) / 2) /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma ((r : ℝ) / 2)) := by
      have hG1 := (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) / 2)).le
      have hG2 := (Real.Gamma_pos_of_pos (by positivity : 0 < ((r - k : ℕ) : ℝ) / 2)).le
      have hG3 := (Real.Gamma_pos_of_pos (by positivity : 0 < (r : ℝ) / 2)).le
      positivity
    dsimp [Δ, constructionDelta]
    rw [← Real.rpow_mul hbase_nonneg,
      show (2 : ℝ) / ((r - k : ℕ) : ℝ) * (((r - k : ℕ) : ℝ) / 2) = 1 by
        field_simp [hrk_pos.ne'], Real.rpow_one]
  let idx : ∀ j : Fin N, Fin k ≃ rowSupport A j := fun j ↦
    (Fintype.equivFinOfCardEq
      ((Fintype.card_coe _).trans (((isExactKSparseMatrix_iff k A).mp hA).2 j))).symm
  obtain ⟨a, ha_good⟩ :=
    exists_good_sphere_family hN hk hkn hkr hkr2 hΔ_pos hΔ_le hΔ_pow hA idx
  let tV : Fin n → EuclideanSpace ℝ (Fin (r * (r + 1) / 2)) :=
    fun i ↦ symmVec r (Matrix.vecMulVec (a i).val.ofLp (a i).val.ofLp)
  let tU : Fin N → EuclideanSpace ℝ (Fin (r * (r + 1) / 2)) :=
    fun j ↦ symmVec r (projMatrixOfTuple r k fun t ↦ (a (idx j t).1).val)
  have htV_norm : ∀ i, ‖tV i‖ = 1 := fun i ↦ by
    have hai : ‖(a i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (a i).property
    have hsq : ‖tV i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        inner_symmVec_eq_frobenius (vecMulVec_self_isSymm _) (vecMulVec_self_isSymm _)]
      simp only [Matrix.vecMulVec_apply]
      calc ∑ x : Fin r, ∑ y : Fin r, ((a i).val x * (a i).val y) * ((a i).val x * (a i).val y)
          = (∑ x : Fin r, (a i).val x ^ 2) * (∑ y : Fin r, (a i).val y ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hai]; norm_num
    nlinarith [norm_nonneg (tV i)]
  have htU_norm : ∀ j, ‖tU j‖ = Real.sqrt k := fun j ↦ norm_symmVec_projMatrixOfTuple r k hkr _
  have hinner_one : ∀ j i, A j i = 1 → ⟪tU j, tV i⟫_ℝ = 1 := fun j i hij ↦ by
    have himem : i ∈ rowSupport A j := (mem_rowSupport_iff A j i).mpr hij
    let t := (idx j).symm ⟨i, himem⟩
    have ht_val : (idx j t).1 = i := congrArg Subtype.val ((idx j).apply_symm_apply ⟨i, himem⟩)
    have hinner := inner_symmVec_projMatrixOfTuple_self r k hkr
      (fun s : Fin k ↦ (a (idx j s).1).val) t
    have hai : ‖(a i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (a i).property
    simpa only [tU, tV, ht_val, hai, one_pow] using hinner
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdenom_pos : 0 < 2 * (Real.sqrt (k : ℝ) + 1) - Δ := by
    linarith [Real.sqrt_nonneg (k : ℝ)]
  let β : ℝ := Real.sqrt (2 * Real.sqrt (k : ℝ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ))
  have hβ_sq : β ^ 2 = 2 * Real.sqrt (k : ℝ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ) :=
    Real.sq_sqrt (div_nonneg (by positivity) hdenom_pos.le)
  have hβ_le_one : β ^ 2 ≤ 1 := by rw [hβ_sq, div_le_one hdenom_pos]; linarith
  let tail : ℝ := Real.sqrt (1 - β ^ 2)
  have htail_sq : tail ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  let V : Fin n → EuclideanSpace ℝ (Fin (r * (r + 1) / 2 + 1)) :=
    fun i ↦ appendCoord (β • tV i) tail
  let U : Fin N → EuclideanSpace ℝ (Fin (r * (r + 1) / 2 + 1)) :=
    fun j ↦ appendCoord ((β / Real.sqrt (k : ℝ)) • tU j) (-tail)
  let m : ℝ := Δ / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)
  have hEmb : IsMarginEmbedding A m 0 U V := by
    rw [isMarginEmbedding_iff A m 0 U V]
    refine ⟨div_nonneg hΔ_pos.le hdenom_pos.le, fun j ↦ ?_, fun i ↦ ?_, fun j i ↦ ?_⟩
    · have hsq : ‖U j‖ ^ 2 = 1 := by
        rw [norm_sq_appendCoord, norm_smul, htU_norm j, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), neg_sq, htail_sq,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hk_pos).ne']
        ring
      nlinarith [norm_nonneg (U j)]
    · have hsq : ‖V i‖ ^ 2 = 1 := by
        rw [norm_sq_appendCoord, norm_smul, htV_norm i, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_one, htail_sq]; ring
      nlinarith [norm_nonneg (V i)]
    · have hinner_eq : ⟪U j, V i⟫_ℝ =
          (2 / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)) * ⟪tU j, tV i⟫_ℝ -
            (2 - Δ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ) := by
        rw [inner_appendCoord, real_inner_smul_left, real_inner_smul_right]
        have hcoef : β / Real.sqrt (k : ℝ) * β = 2 / (2 * (Real.sqrt (k : ℝ) + 1) - Δ) := by
          calc β / Real.sqrt (k : ℝ) * β = β ^ 2 / Real.sqrt (k : ℝ) := by ring
            _ = 2 / (2 * (Real.sqrt (k : ℝ) + 1) - Δ) := by
                rw [hβ_sq]; field_simp [(Real.sqrt_pos.mpr hk_pos).ne', hdenom_pos.ne']
        have htail_eq : -tail * tail = -((2 - Δ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)) := by
          calc -tail * tail = -(1 - β ^ 2) := by rw [← htail_sq]; ring
            _ = -((2 - Δ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)) := by
                rw [hβ_sq]; field_simp [hdenom_pos.ne']; ring
        linear_combination ⟪tU j, tV i⟫_ℝ * hcoef + htail_eq
      refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
      · rw [zero_add, hinner_eq, hinner_one j i h1, mul_one]
        exact le_of_eq (by dsimp [m]; field_simp [hdenom_pos.ne']; ring)
      · rw [zero_sub, hinner_eq]
        have hle := mul_le_mul_of_nonneg_left (ha_good j i h0)
          (div_nonneg (by norm_num) hdenom_pos.le : 0 ≤ 2 / (2 * (Real.sqrt (k : ℝ) + 1) - Δ))
        calc (2 / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)) * ⟪tU j, tV i⟫_ℝ -
              (2 - Δ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)
            ≤ (2 / (2 * (Real.sqrt (k : ℝ) + 1) - Δ)) * (1 - Δ) -
                (2 - Δ) / (2 * (Real.sqrt (k : ℝ) + 1) - Δ) := sub_le_sub_right hle _
          _ = -m := by dsimp [m]; field_simp [hdenom_pos.ne']; ring
  exact le_restrictedMargin_of_hasMarginEmbedding hN (by omega)
    ((isExactKSparseMatrix_iff k A).mp hA).1
    (HasMarginEmbedding.mono_dim hdr ((hasMarginEmbedding_iff _ A m 0).mpr ⟨U, V, hEmb⟩))

/-- Two-sided `Θ` asymptotics for `constructionDelta N n k d` from
`exists_gamma_ratio_rpow_bounds`. -/
theorem exists_constructionDelta_theta_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {N n k d : ℕ},
      1 ≤ N → 2 ≤ k → k < n → k ^ 2 + 5 * k + 7 ≤ 2 * d →
      let r := constructionRank d
      c₁ * (((r - k : ℕ) : ℝ) / (r : ℝ) *
        (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (2 / ((r - k : ℕ) : ℝ))) ≤
          constructionDelta N n k d ∧
        constructionDelta N n k d ≤ c₂ * (((r - k : ℕ) : ℝ) / (r : ℝ) *
          (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (2 / ((r - k : ℕ) : ℝ))) := by
  obtain ⟨c₁', c₂', hc₁', hc₂', hbounds⟩ := exists_gamma_ratio_rpow_bounds
  refine ⟨c₁' / 2, c₂', by positivity, hc₂', fun {N n k d} hN hk hkn hd ↦ ?_⟩
  have hkr : k + 2 ≤ constructionRank d := (constructionRank_bounds hk hd).1
  set r := constructionRank d
  let x : ℝ := (k : ℝ) / 2
  let y : ℝ := ((r - k : ℕ) : ℝ) / 2
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrk_real : (2 : ℝ) ≤ ((r - k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - k by omega)
  have hx : 1 / 2 ≤ x := by dsimp [x]; linarith
  have hy1 : 1 ≤ y := by dsimp [y]; linarith
  have hy : 1 / 2 ≤ y := by linarith
  obtain ⟨hlow, hupp⟩ := hbounds hx hy
  have hxy : x + y = (r : ℝ) / 2 := by
    dsimp [x, y]; rw [Nat.cast_sub (by omega : k ≤ r)]; ring
  have h1_y : 1 / y = 2 / ((r - k : ℕ) : ℝ) := by dsimp [y]; field_simp
  have hy_xy : y / (x + y) = ((r - k : ℕ) : ℝ) / (r : ℝ) := by rw [hxy]; dsimp [y]; field_simp
  have hG_pos : 0 < Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  have hNk_pos : 0 < ((n - k : ℕ) : ℝ) * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - k by omega)
    positivity
  have hdelta_eq : constructionDelta N n k d =
      (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y) *
        (1 / 2 : ℝ) ^ (1 / y) * (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y) := by
    rw [constructionDelta_def, ← hxy, h1_y]
    have hsplit : Real.Gamma x * Real.Gamma y /
        (2 * (N : ℝ) * ((n - k : ℕ) : ℝ) * Real.Gamma (x + y)) =
        (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) * (1 / 2) *
          (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) := by
      field_simp [hNk_pos.ne', (Real.Gamma_pos_of_pos (by linarith : 0 < x + y)).ne']
    dsimp [x] at hsplit ⊢
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hG_pos.le (by positivity)]
  have hhalf_lo : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / y) := by
    have h1 : 1 / y ≤ 1 := by rw [div_le_one (by linarith)]; exact hy1
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (1 / y) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
  have hhalf_hi : (1 / 2 : ℝ) ^ (1 / y) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  dsimp only
  rw [hdelta_eq, ← h1_y, ← hy_xy]
  constructor
  · calc c₁' / 2 * (y / (x + y) * (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y))
        = (c₁' * (y / (x + y))) * (1 / 2) *
            (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y) := by ring
      _ ≤ (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y) *
            (1 / 2 : ℝ) ^ (1 / y) * (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hlow hhalf_lo (by positivity) (by positivity)) (by positivity)
  · calc (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) ^ (1 / y) *
          (1 / 2 : ℝ) ^ (1 / y) * (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y)
        ≤ (c₂' * (y / (x + y))) * 1 * (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hupp hhalf_hi (by positivity) (by positivity)) (by positivity)
      _ = c₂' * (y / (x + y) * (1 / (((n - k : ℕ) : ℝ) * (N : ℝ))) ^ (1 / y)) := by ring

end MainConstruction

end Papers.arxiv_2605_23556
