module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.CentralLimit
public import Papers.arxiv_2609_20961.FourierBound
public import Papers.arxiv_2609_20961.FourierInversion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Characteristic Function Convergence and Gaussian Decay for Standardized Forest Sizes

Formalization of the characteristic-function half of Section 6.2 of `arXiv:2609.20961`:
1. Exact formula relating the characteristic function of `standardizedSizeLaw F lam` to that of
   `hardCoreSizeLaw F lam`.
2. Uniform convergence of `charFun (standardizedSizeLaw F lam) t` to `exp (-t^2 / 2)` on compact
   intervals `[-T, T]` across all finite forests and all fugacities `lam ∈ fugacityInterval`,
   deduced from `exists_uniform_standardized_cdf_clt` and `norm_charFun_sub_le_of_cdf_bound`.
3. Uniform Gaussian decay bound `‖charFun (standardizedSizeLaw F lam) t‖ ≤ exp (-c' * t^2)` for
   `|t| ≤ π * σ`, deduced from `exists_forest_charFun_bound` and `exists_linear_variance_bounds`.

## Main declarations

- `Papers.arxiv_2609_20961.charFun_standardizedSizeLaw_eq`
- `Papers.arxiv_2609_20961.exists_uniform_compact_charFun_convergence`
- `Papers.arxiv_2609_20961.exists_standardized_charFun_gaussian_bound`

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 6.2
  (Proof of Proposition , Equation ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph

/-- Characteristic function of the standardized independent-set size `(X - μ) / σ` expressed in
terms of the characteristic function of `X`. -/
lemma charFun_standardizedSizeLaw_eq {V : Type*} [Fintype V] [Nonempty V] (F : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    charFun (standardizedSizeLaw F lam) t =
      Complex.exp (-(((t : ℂ) * (hardCoreMean F lam : ℂ) /
        (Real.sqrt (hardCoreVar F lam) : ℂ)) * Complex.I)) *
      charFun (hardCoreSizeLaw F lam) (t / Real.sqrt (hardCoreVar F lam)) := by
  let μ : ℝ := hardCoreMean F lam
  let σ : ℝ := Real.sqrt (hardCoreVar F lam)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (hardCoreVar_pos F hlam)
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  rw [charFun_apply_real, standardizedSizeLaw_def,
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ (x - μ) / σ).aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
  have h_integrand :
      (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (((x - μ) / σ : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦
          Complex.exp (-(((t : ℂ) * (μ : ℂ) / (σ : ℂ)) * Complex.I)) *
            Complex.exp (((t / σ : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hσ_ne]
    ring
  rw [h_integrand, integral_const_mul, ← charFun_apply_real]

/-- Uniform convergence of the characteristic function of the standardized independent-set size
to the standard Gaussian characteristic function $\exp(-t^2 / 2)$ on compact intervals $[-T, T]$,
uniformly over all finite forests on $n$ vertices and all fugacities in `fugacityInterval`. -/
theorem exists_uniform_compact_charFun_convergence :
    ∀ T : ℝ, 0 < T → ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ lam ∈ fugacityInterval, ∀ t ∈ Set.Icc (-T) T,
        ‖charFun (standardizedSizeLaw F lam) t - Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ < ε := by
  intro T hT ε hε
  have htend : Filter.Tendsto
      (fun R : ℝ ↦ 2 * (1 - (cdf (gaussianReal 0 1) R - cdf (gaussianReal 0 1) (-R))))
      Filter.atTop (nhds 0) := by
    have htop := tendsto_cdf_atTop (gaussianReal 0 1)
    have hbot : Filter.Tendsto (fun R : ℝ ↦ cdf (gaussianReal 0 1) (-R))
        Filter.atTop (nhds 0) :=
      (tendsto_cdf_atBot (gaussianReal 0 1)).comp Filter.tendsto_neg_atTop_atBot
    have hlim : Filter.Tendsto
        (fun R : ℝ ↦ 2 * (1 - (cdf (gaussianReal 0 1) R - cdf (gaussianReal 0 1) (-R))))
        Filter.atTop (nhds (2 * (1 - (1 - 0)))) :=
      ((htop.sub hbot).const_sub 1).const_mul 2
    simpa using hlim
  obtain ⟨R, hR_tail, hR_pos⟩ :=
    ((htend.eventually (gt_mem_nhds (half_pos hε))).and (Filter.eventually_gt_atTop 0)).exists
  have hden_pos : 0 < 4 + 4 * R * T := by positivity
  let δ : ℝ := ε / (2 * (4 + 4 * R * T))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₀, hN₀, hclt⟩ := exists_uniform_standardized_cdf_clt δ hδ_pos
  refine ⟨N₀, hN₀, fun {V} _ hN F hF lam hlam t ht ↦ ?_⟩
  have hgauss : charFun (gaussianReal 0 1) t = Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hcmp := norm_charFun_sub_le_of_cdf_bound (standardizedSizeLaw F lam) (gaussianReal 0 1)
    hR_pos hδ_pos.le (fun x ↦ (hclt hN F hF lam hlam x).le) t
  have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
  have hcoef_le : 4 + 4 * R * |t| ≤ 4 + 4 * R * T := by gcongr
  have hprod_le : (4 + 4 * R * |t|) * δ ≤ ε / 2 := by
    calc
      (4 + 4 * R * |t|) * δ ≤ (4 + 4 * R * T) * δ :=
        mul_le_mul_of_nonneg_right hcoef_le hδ_pos.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hden_pos.ne']
  rw [← hgauss]
  linarith

/-- Uniform Gaussian decay bound on the characteristic function of the standardized independent-set
size over $|t| \le \pi \sigma$, uniformly across finite forests and `fugacityInterval`. -/
theorem exists_standardized_charFun_gaussian_bound :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type*} [Fintype V] (F : SimpleGraph V),
      F.IsAcyclic → ∀ lam ∈ fugacityInterval, ∀ t : ℝ,
        |t| ≤ Real.pi * Real.sqrt (hardCoreVar F lam) →
        ‖charFun (standardizedSizeLaw F lam) t‖ ≤ Real.exp (-c' * t ^ 2) := by
  obtain ⟨c₁, hc₁, hcf⟩ := exists_forest_charFun_bound
  obtain ⟨c, C, hc, hcC, hlinvar⟩ := exists_linear_variance_bounds
  have hC_pos : 0 < C := lt_trans hc hcC
  let c' : ℝ := c₁ / (Real.pi ^ 2 * C)
  have hc'_pos : 0 < c' := div_pos hc₁ (mul_pos (sq_pos_of_pos Real.pi_pos) hC_pos)
  refine ⟨c', hc'_pos, fun {V} _ F hF lam hlam t ht ↦ ?_⟩
  have hlam0 : 0 ≤ lam := nonneg_of_mem_fugacityInterval hlam
  have hlam_pos : 0 < lam := pos_of_mem_fugacityInterval hlam
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hcard0 | hcard_pos
  · have hvar_le : hardCoreVar F lam ≤ 0 := by
      have hup := (hlinvar F hF lam hlam).2
      rwa [hcard0, Nat.cast_zero, mul_zero] at hup
    have hvar0 : hardCoreVar F lam = 0 := le_antisymm hvar_le (hardCoreVar_nonneg F hlam0)
    rw [hvar0, Real.sqrt_zero, mul_zero] at ht
    have ht0 : t = 0 := abs_nonpos_iff.mp ht
    subst ht0
    simp
  · have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
    let μ : ℝ := hardCoreMean F lam
    let σsq : ℝ := hardCoreVar F lam
    let σ : ℝ := Real.sqrt σsq
    have hσsq_pos : 0 < σsq := hardCoreVar_pos F hlam_pos
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσsq_pos
    have hσ_sq : σ ^ 2 = σsq := Real.sq_sqrt hσsq_pos.le
    have hcf_eq : ‖charFun (standardizedSizeLaw F lam) t‖ =
        ‖charFun (hardCoreSizeLaw F lam) (t / σ)‖ := by
      rw [charFun_standardizedSizeLaw_eq F hlam_pos t, norm_mul]
      have hexp :
          Complex.exp (-(((t : ℂ) * (μ : ℂ) / (σ : ℂ)) * Complex.I)) =
            Complex.exp (((-(t * μ / σ) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcf_dec := hcf F hF lam hlam (t / σ)
    have harg_le : |t / (2 * σ)| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two hσ_pos),
        div_le_iff₀ (mul_pos zero_lt_two hσ_pos)]
      calc
        |t| ≤ Real.pi * σ := ht
        _ = Real.pi / 2 * (2 * σ) := by ring
    have hsin_le : 2 / Real.pi * |t / (2 * σ)| ≤ |Real.sin (t / (2 * σ))| :=
      Real.mul_abs_le_abs_sin harg_le
    have hsin_sq : t ^ 2 / (Real.pi ^ 2 * σsq) ≤ Real.sin (t / σ / 2) ^ 2 := by
      have hsq : (2 / Real.pi * |t / (2 * σ)|) ^ 2 ≤ |Real.sin (t / (2 * σ))| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_le 2
      rw [sq_abs] at hsq
      have hlhs : (2 / Real.pi * |t / (2 * σ)|) ^ 2 = t ^ 2 / (Real.pi ^ 2 * σsq) := by
        rw [mul_pow, div_pow, sq_abs, div_pow, mul_pow, hσ_sq]
        field_simp [Real.pi_ne_zero, hσsq_pos.ne']
      rwa [hlhs, show t / (2 * σ) = t / σ / 2 by ring] at hsq
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
    have hvar_up : σsq ≤ C * (Fintype.card V : ℝ) := (hlinvar F hF lam hlam).2
    have hexp_bound : -c₁ * (Fintype.card V : ℝ) * Real.sin (t / σ / 2) ^ 2 ≤ -c' * t ^ 2 := by
      have hstep1 : c₁ * (Fintype.card V : ℝ) * (t ^ 2 / (Real.pi ^ 2 * σsq)) ≤
          c₁ * (Fintype.card V : ℝ) * Real.sin (t / σ / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsin_sq (mul_nonneg hc₁.le hn_pos.le)
      have hstep2 : c' * t ^ 2 ≤ c₁ * (Fintype.card V : ℝ) * (t ^ 2 / (Real.pi ^ 2 * σsq)) := by
        have hinv : (Real.pi ^ 2 * (C * (Fintype.card V : ℝ)))⁻¹ ≤ (Real.pi ^ 2 * σsq)⁻¹ := by
          refine inv_anti₀ (mul_pos (sq_pos_of_pos Real.pi_pos) hσsq_pos) ?_
          exact mul_le_mul_of_nonneg_left hvar_up (sq_nonneg Real.pi)
        have hmul := mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (mul_nonneg hc₁.le hn_pos.le) (sq_nonneg t))
        have heq_l : c₁ * (Fintype.card V : ℝ) * t ^ 2 *
            (Real.pi ^ 2 * (C * (Fintype.card V : ℝ)))⁻¹ = c' * t ^ 2 := by
          dsimp [c']
          field_simp [Real.pi_ne_zero, hC_pos.ne', hn_pos.ne']
        have heq_r : c₁ * (Fintype.card V : ℝ) * t ^ 2 * (Real.pi ^ 2 * σsq)⁻¹ =
            c₁ * (Fintype.card V : ℝ) * (t ^ 2 / (Real.pi ^ 2 * σsq)) := by
          ring
        linarith
      linarith
    calc
      ‖charFun (standardizedSizeLaw F lam) t‖ = ‖charFun (hardCoreSizeLaw F lam) (t / σ)‖ :=
        hcf_eq
      _ ≤ Real.exp (-c₁ * (Fintype.card V : ℝ) * Real.sin (t / σ / 2) ^ 2) := hcf_dec
      _ ≤ Real.exp (-c' * t ^ 2) := Real.exp_le_exp.mpr hexp_bound

end Papers.arxiv_2609_20961
