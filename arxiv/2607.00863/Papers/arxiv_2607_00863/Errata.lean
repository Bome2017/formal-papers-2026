module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Lee, "A generalized Liouville theorem via
division", arXiv:2607.00863 (v1), https://arxiv.org/abs/2607.00863v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_00863.Defs

/-!
# Anisotropic Polynomial Symbol and Radial-Dipole Witness for Flatness Quantifier Order

This module analyzes the quantifier-order distinction between the literal global flatness condition
`HasLiteralMaxFlatnessOrder` (`\label{eqn:flatness_condition}` in `\label{thm:main-intro}` of
`arXiv:2607.00863v1`) and the pointwise-uniform flatness condition `HasUniformFlatnessOrder` used
in Section 2, Step 4 (`main.tex:421`).

For any unit vector `e ∈ S^{d-1}` on a nontrivial finite-dimensional real inner product space `E`
(and in particular on `Euc d = EuclideanSpace ℝ (Fin d)` for every `d ≥ 1`), the smooth polynomial
symbol
`P_e(ξ) = (‖ξ‖² - 1) * ((‖ξ‖² - 1)² + ‖ξ - e‖²)`
belongs to Kurokawa's class `SchwartzMap.IsAdmissibleSymbol`, has zero set equal to the unit sphere
`Metric.sphere 0 1` (`HasSphereZeroSet`), and satisfies `HasLiteralMaxFlatnessOrder P_e 0` because
it vanishes simply at `-e` (`lim_{r → 1} P_e(-r e) / (r - 1) = 8 ≠ 0`). At `+e`, however, `P_e`
vanishes to third order (`lim_{r → 1} P_e(r e) / (r - 1)² = 0` and
`lim_{r → 1} P_e(r e) / (r - 1)³ = 10`), so the smooth radial Taylor quotient `Q(r, ω)` vanishes at
`(1, e)` (`radialSymbolQuotient_zero_anisotropicSphereSymbol_self`) and `P_e` admits no uniform
flatness order (`not_hasUniformFlatnessOrder_anisotropicSphereSymbol`). Consequently, the canonical
tempered radial-dipole distribution `v_e = 𝓕_phys⁻¹ (∂_r δ_{-e})` solves `P_e(i∇) v_e = 0` in the
canonical Lizorkin sense (`IsCanonicalSolution`), yet `𝓕_phys v_e ∉ 𝓜𝓛_0(S^{d-1})` and
`(1 + Δ) v_e ≠ 0` in `𝓢'(E, ℂ)`.

## Main declarations

* `Papers.arxiv_2607_00863.anisotropicSphereSymbol`,
  `Papers.arxiv_2607_00863.anisotropicSphereSymbol_def`,
  `Papers.arxiv_2607_00863.anisotropicSphereSymbol_apply`,
  `Papers.arxiv_2607_00863.continuous_anisotropicSphereSymbol`: the smooth polynomial symbol
  `ξ ↦ (‖ξ‖² - 1) * ((‖ξ‖² - 1)² + ‖ξ - e‖²)`.
* `Papers.arxiv_2607_00863.hasSphereZeroSet_anisotropicSphereSymbol`,
  `Papers.arxiv_2607_00863.hasTemperateGrowth_anisotropicSphereSymbol`,
  `Papers.arxiv_2607_00863.isAdmissibleSymbol_anisotropicSphereSymbol`: exact unit-sphere zero
  set,
  temperate growth, and admissibility of `anisotropicSphereSymbol e`.
* `Papers.arxiv_2607_00863.anisotropicSphereSymbol_smul_neg_self`,
  `Papers.arxiv_2607_00863.anisotropicSphereSymbol_smul_self`,
  `Papers.arxiv_2607_00863.tendsto_anisotropicSphereSymbol_div_sub_one_neg`,
  `Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol`,
  `Papers.arxiv_2607_00863.tendsto_anisotropicSphereSymbol_div_sub_one_pow_self`,
  `Papers.arxiv_2607_00863.not_hasUniformFlatnessOrder_anisotropicSphereSymbol`: directional
  radial
  factorizations at `-e` (order `1`, slope `8`) and `+e` (order `3`, cubic coefficient `10`),
  `HasLiteralMaxFlatnessOrder (anisotropicSphereSymbol e) 0`, and failure of
  `HasUniformFlatnessOrder (anisotropicSphereSymbol e) N` for all `N : ℕ`.
* `Papers.arxiv_2607_00863.radialSymbolQuotient_zero_anisotropicSphereSymbol_neg_self`,
  `Papers.arxiv_2607_00863.radialSymbolQuotient_zero_anisotropicSphereSymbol_self`: evaluation of
  Step 4's smooth radial Taylor quotient `radialSymbolQuotient 0 (anisotropicSphereSymbol e)` to
  `8` at `-e` and `0` at `+e`.
* `Papers.arxiv_2607_00863.dipoleCounterexampleSol`,
  `Papers.arxiv_2607_00863.dipoleCounterexampleSol_def`,
  `Papers.arxiv_2607_00863.fourierPhysCLM_dipoleCounterexampleSol`,
  `Papers.arxiv_2607_00863.isCanonicalSolution_dipoleCounterexampleSol`,
  `Papers.arxiv_2607_00863.not_isMultiLayer_zero_fourierPhysCLM_dipoleCounterexampleSol`,
  `Papers.arxiv_2607_00863.one_add_laplacian_dipoleCounterexampleSol_ne_zero`: the canonical
  radial-dipole solution `𝓕_phys⁻¹ (∂_r δ_{-e})` refuting `𝓕_phys v ∈ 𝓜𝓛_0(S^{d-1})` and
  `(1 + Δ) v = 0` under `HasLiteralMaxFlatnessOrder P 0`.
* `Papers.arxiv_2607_00863.exists_counterexample_literal_flatness`,
  `Papers.arxiv_2607_00863.not_forall_isMultiLayer_of_hasLiteralMaxFlatnessOrder`,
  `Papers.arxiv_2607_00863.not_forall_one_add_laplacian_eq_zero_of_hasLiteralMaxFlatnessOrder`,
  `Papers.arxiv_2607_00863.exists_counterexample_literal_flatness_euclidean`: existential and
  universal-statement witnesses on arbitrary nontrivial finite-dimensional real inner product spaces
  and on `Euc d` for every `d ≥ 1` (`[NeZero d]`).

## Source correspondence

* `main.tex` (`arXiv:2607.00863v1`):
  * `\label{thm:main-intro}` condition (ii) (`\label{eqn:flatness_condition}`, `main.tex:231–238`),
    Remark 2 (`main.tex:240–242`), and Section 2, Step 4 (`main.tex:414–421`).

## Formalization Notes

* Documents and certifies under standard Lean axioms the quantifier-order discrepancy between
  `\eqref{eqn:flatness_condition}` (`main.tex:231–235`, `HasLiteralMaxFlatnessOrder`) and Step 4
  (`main.tex:421`, `HasUniformFlatnessOrder`) in `arXiv:2607.00863v1`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric
open scoped ContDiff SchwartzMap Topology

namespace Papers.arxiv_2607_00863

open TemperedDistribution

/-! ### Smooth anisotropic polynomial symbol with unit-sphere zero set -/

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Anisotropic polynomial symbol `ξ ↦ (‖ξ‖² - 1) * ((‖ξ‖² - 1)² + ‖ξ - e‖²)` whose zero set is the
unit sphere `Metric.sphere (0 : E) 1`, vanishing to radial order `1` away from `e` on the sphere and
to radial order `3` at `e` when `‖e‖ = 1`. -/
def anisotropicSphereSymbol (e : E) (ξ : E) : ℂ :=
  ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) * (((‖ξ‖ ^ 2 - 1) ^ 2 + ‖ξ - e‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `anisotropicSphereSymbol e` as a function `E → ℂ`. -/
theorem anisotropicSphereSymbol_def (e : E) :
    anisotropicSphereSymbol e =
      fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) * (((‖ξ‖ ^ 2 - 1) ^ 2 + ‖ξ - e‖ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem anisotropicSphereSymbol_apply (e ξ : E) :
    anisotropicSphereSymbol e ξ =
      ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) * (((‖ξ‖ ^ 2 - 1) ^ 2 + ‖ξ - e‖ ^ 2 : ℝ) : ℂ) := rfl

/-- `anisotropicSphereSymbol e` is continuous on any normed additive commutative group `E`. -/
theorem continuous_anisotropicSphereSymbol (e : E) : Continuous (anisotropicSphereSymbol e) := by
  rw [anisotropicSphereSymbol_def]
  have h1 : Continuous (fun ξ : E ↦ ‖ξ‖ ^ 2 - 1) := (continuous_norm.pow 2).sub continuous_const
  have h2 : Continuous (fun ξ : E ↦ ‖ξ - e‖ ^ 2) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
  exact (Complex.continuous_ofReal.comp h1).mul
    (Complex.continuous_ofReal.comp ((h1.pow 2).add h2))

/-- On any normed additive commutative group `E` and for any `e : E`, the zero set of
`anisotropicSphereSymbol e` is `Metric.sphere (0 : E) 1`. -/
theorem hasSphereZeroSet_anisotropicSphereSymbol (e : E) :
    HasSphereZeroSet (anisotropicSphereSymbol e) := by
  rw [hasSphereZeroSet_iff]
  ext ξ
  simp only [Set.mem_ofPred_eq, anisotropicSphereSymbol_apply, mem_sphere_zero_iff_norm,
    mul_eq_zero, Complex.ofReal_eq_zero]
  constructor
  · rintro (h1 | h2)
    · nlinarith [norm_nonneg ξ]
    · have hsq : ‖ξ‖ ^ 2 - 1 = 0 := by
        nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1), sq_nonneg ‖ξ - e‖]
      nlinarith [norm_nonneg ξ]
  · intro hξ
    left
    rw [hξ, one_pow, sub_self]

end NormedAddCommGroup

/-! ### Directional radial asymptotics and flatness-order separation -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along the antipodal ray `r ↦ r • (-e)` of a unit vector `e ∈ Metric.sphere (0 : E) 1`,
`anisotropicSphereSymbol e (r • (-e))` factors as `(r - 1) * ((r + 1) * ((r² - 1)² + (r + 1)²))`. -/
theorem anisotropicSphereSymbol_smul_neg_self {e : E} (he : e ∈ Metric.sphere (0 : E) 1)
    (r : ℝ) :
    anisotropicSphereSymbol e (r • (-e)) =
      ((r - 1 : ℝ) : ℂ) * (((r + 1) * ((r ^ 2 - 1) ^ 2 + (r + 1) ^ 2) : ℝ) : ℂ) := by
  have he_norm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he
  have hnorm1 : ‖r • (-e)‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, norm_neg, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hsub : r • (-e) - e = (-(r + 1)) • e := by
    rw [smul_neg, neg_smul, add_smul, one_smul, neg_add, sub_eq_add_neg]
  have hnorm2 : ‖r • (-e) - e‖ ^ 2 = (r + 1) ^ 2 := by
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_neg, sq_abs]
  rw [anisotropicSphereSymbol_apply, hnorm1, hnorm2]
  push_cast
  ring

/-- Along the ray `r ↦ r • e` of a unit vector `e ∈ Metric.sphere (0 : E) 1`,
`anisotropicSphereSymbol e (r • e)` factors to third order as
`(r - 1)³ * ((r + 1) * ((r + 1)² + 1))`. -/
theorem anisotropicSphereSymbol_smul_self {e : E} (he : e ∈ Metric.sphere (0 : E) 1) (r : ℝ) :
    anisotropicSphereSymbol e (r • e) =
      ((r - 1 : ℝ) : ℂ) ^ 3 * (((r + 1) * ((r + 1) ^ 2 + 1) : ℝ) : ℂ) := by
  have he_norm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he
  have hnorm1 : ‖r • e‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hsub : r • e - e = (r - 1) • e := by rw [sub_smul, one_smul]
  have hnorm2 : ‖r • e - e‖ ^ 2 = (r - 1) ^ 2 := by
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
  rw [anisotropicSphereSymbol_apply, hnorm1, hnorm2]
  push_cast
  ring

/-- At `-e ∈ Metric.sphere (0 : E) 1`, the first-order radial difference quotient
`anisotropicSphereSymbol e (r • (-e)) / (r - 1)` converges to `8` as `r → 1` (`r ≠ 1`). -/
theorem tendsto_anisotropicSphereSymbol_div_sub_one_neg {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    Tendsto (fun r : ℝ ↦ anisotropicSphereSymbol e (r • (-e)) / ((r - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ)) (𝓝 (8 : ℂ)) := by
  let q : ℝ → ℂ := fun r ↦ (((r + 1) * ((r ^ 2 - 1) ^ 2 + (r + 1) ^ 2) : ℝ) : ℂ)
  have hq_cont : Continuous q :=
    Complex.continuous_ofReal.comp
      ((continuous_id.add continuous_const).mul
        ((((continuous_id.pow 2).sub continuous_const).pow 2).add
          ((continuous_id.add continuous_const).pow 2)))
  have hq1 : q 1 = 8 := by dsimp [q]; norm_num
  have ht : Tendsto q (𝓝[≠] (1 : ℝ)) (𝓝 (8 : ℂ)) :=
    hq1 ▸ hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 1)
  have hne : ((r - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr)
  rw [anisotropicSphereSymbol_smul_neg_self he r, mul_div_cancel_left₀ _ hne]

/-- For every unit vector `e ∈ Metric.sphere (0 : E) 1` on a real normed space `E`,
`anisotropicSphereSymbol e` satisfies `HasLiteralMaxFlatnessOrder (anisotropicSphereSymbol e) 0`. -/
theorem hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    HasLiteralMaxFlatnessOrder (anisotropicSphereSymbol e) 0 := by
  rw [hasLiteralMaxFlatnessOrder_iff_vanishes_and_not_succ]
  refine ⟨?_, ?_⟩
  · rw [vanishesToOrderOnSphere_zero_iff (continuous_anisotropicSphereSymbol e).continuousOn]
    intro u hu
    exact (hasSphereZeroSet_anisotropicSphereSymbol e).eq_zero_of_mem_sphere hu
  · intro hvan1
    have hne_mem : -e ∈ Metric.sphere (0 : E) 1 := by simpa using he
    have ht0 : Tendsto (fun r : ℝ ↦ anisotropicSphereSymbol e (r • (-e)) / ((r - 1 : ℝ) : ℂ))
        (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
      simpa only [zero_add, pow_one] using hvan1 (-e) hne_mem
    have h80 : (8 : ℂ) = 0 :=
      tendsto_nhds_unique (tendsto_anisotropicSphereSymbol_div_sub_one_neg he) ht0
    norm_num at h80

/-- Along `e ∈ Metric.sphere (0 : E) 1`, `anisotropicSphereSymbol e (r • e) / (r - 1)² → 0` while
`anisotropicSphereSymbol e (r • e) / (r - 1)³ → 10` as `r → 1` (`r ≠ 1`). -/
theorem tendsto_anisotropicSphereSymbol_div_sub_one_pow_self {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    Tendsto (fun r : ℝ ↦ anisotropicSphereSymbol e (r • e) / (((r - 1 : ℝ) : ℂ) ^ 2))
        (𝓝[≠] (1 : ℝ)) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ anisotropicSphereSymbol e (r • e) / (((r - 1 : ℝ) : ℂ) ^ 3))
        (𝓝[≠] (1 : ℝ)) (𝓝 (10 : ℂ)) := by
  let q : ℝ → ℂ := fun r ↦ (((r + 1) * ((r + 1) ^ 2 + 1) : ℝ) : ℂ)
  have hq_cont : Continuous q :=
    Complex.continuous_ofReal.comp
      ((continuous_id.add continuous_const).mul
        (((continuous_id.add continuous_const).pow 2).add continuous_const))
  have hq1 : q 1 = 10 := by dsimp [q]; norm_num
  have ht_q : Tendsto q (𝓝[≠] (1 : ℝ)) (𝓝 (10 : ℂ)) :=
    hq1 ▸ hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht_sub : Tendsto (fun r : ℝ ↦ ((r - 1 : ℝ) : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
    have h0 : (((1 : ℝ) - 1 : ℝ) : ℂ) = 0 := by norm_num
    exact h0 ▸ ((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  constructor
  · have hmul : Tendsto (fun r : ℝ ↦ ((r - 1 : ℝ) : ℂ) * q r) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using ht_sub.mul ht_q
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 1)
    have hne : (((r - 1 : ℝ) : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr))
    rw [anisotropicSphereSymbol_smul_self he r, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, mul_assoc,
      mul_div_cancel_left₀ _ hne]
  · refine ht_q.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 1)
    have hne : (((r - 1 : ℝ) : ℂ) ^ 3) ≠ 0 :=
      pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr))
    rw [anisotropicSphereSymbol_smul_self he r, mul_div_cancel_left₀ _ hne]

private theorem tendsto_anisotropicSphereSymbol_div_sub_one_self {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    Tendsto (fun r : ℝ ↦ anisotropicSphereSymbol e (r • e) / (((r - 1 : ℝ) : ℂ) ^ 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
  have hsq := (tendsto_anisotropicSphereSymbol_div_sub_one_pow_self he).1
  have hsub : Tendsto (fun r : ℝ ↦ ((r - 1 : ℝ) : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
    have h0 : (((1 : ℝ) - 1 : ℝ) : ℂ) = 0 := by norm_num
    exact h0 ▸ ((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine (by simpa only [zero_mul] using hsq.mul hsub :
    Tendsto (fun r : ℝ ↦
      (anisotropicSphereSymbol e (r • e) / (((r - 1 : ℝ) : ℂ) ^ 2)) * ((r - 1 : ℝ) : ℂ))
      (𝓝[≠] (1 : ℝ)) (𝓝 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 1)
  have hne : ((r - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr)
  rw [pow_two, pow_one]
  field_simp [hne]

/-- For every unit vector `e ∈ Metric.sphere (0 : E) 1` on a real normed space `E`,
`anisotropicSphereSymbol e` does not satisfy `HasUniformFlatnessOrder` for any order `N : ℕ`. -/
theorem not_hasUniformFlatnessOrder_anisotropicSphereSymbol {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ¬ HasUniformFlatnessOrder (anisotropicSphereSymbol e) N := by
  intro hU
  have he_ne : e ≠ 0 := by rintro rfl; simp at he
  have hnt : Nontrivial E := ⟨⟨e, 0, he_ne⟩⟩
  have hN0 : N = 0 :=
    hU.hasLiteralMaxFlatnessOrder.unique (hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol he)
  subst hN0
  obtain ⟨-, hnot⟩ :=
    (hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto (anisotropicSphereSymbol e) 0).mp
      hU
  exact hnot e he (tendsto_anisotropicSphereSymbol_div_sub_one_self he)

end NormedSpace

/-! ### Temperate growth, admissibility, and vanishing of the radial Taylor quotient -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space `E`, `anisotropicSphereSymbol e` has temperate growth. -/
theorem hasTemperateGrowth_anisotropicSphereSymbol (e : E) :
    (anisotropicSphereSymbol e).HasTemperateGrowth := by
  rw [anisotropicSphereSymbol_def]
  have h1 : (fun ξ : E ↦ ‖ξ‖ ^ 2 - 1).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq E).sub (Function.HasTemperateGrowth.const 1)
  have h2 : (fun ξ : E ↦ ‖ξ - e‖ ^ 2).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq E).comp
      (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const e))
  exact (Complex.hasTemperateGrowth_ofReal.comp h1).mul
    (Complex.hasTemperateGrowth_ofReal.comp ((h1.pow 2).add h2))

/-- On any real inner product space `E`, `anisotropicSphereSymbol e` belongs to Kurokawa's class of
admissible symbols `SchwartzMap.IsAdmissibleSymbol`. -/
theorem isAdmissibleSymbol_anisotropicSphereSymbol (e : E) :
    SchwartzMap.IsAdmissibleSymbol (anisotropicSphereSymbol e) :=
  (hasTemperateGrowth_anisotropicSphereSymbol e).isAdmissibleSymbol

/-- At the antipodal point `-e` of `e ∈ Metric.sphere (0 : E) 1`, the order-`0` smooth radial Taylor
quotient `radialSymbolQuotient 0 (anisotropicSphereSymbol e)` evaluates to `8`. -/
theorem radialSymbolQuotient_zero_anisotropicSphereSymbol_neg_self {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    radialSymbolQuotient 0 (anisotropicSphereSymbol e) (-e) = 8 := by
  have hne_mem : -e ∈ Metric.sphere (0 : E) 1 := by simpa using he
  have hvan : VanishesToOrderOnSphere (anisotropicSphereSymbol e) 0 :=
    (hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol he).vanishesToOrderOnSphere
  have ht1 := tendsto_div_pow_succ_of_vanishesToOrderOnSphere
    (isAdmissibleSymbol_anisotropicSphereSymbol e).contDiffOn hvan hne_mem
  rw [zero_add] at ht1
  have ht2 : Tendsto
      (fun r : ℝ ↦ anisotropicSphereSymbol e (r • (-e)) / (((r - 1 : ℝ) : ℂ) ^ 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 (8 : ℂ)) := by
    simpa only [pow_one] using tendsto_anisotropicSphereSymbol_div_sub_one_neg he
  rw [radialSymbolQuotient_of_mem_sphere 0 (anisotropicSphereSymbol e) hne_mem, zero_add]
  exact tendsto_nhds_unique ht1 ht2

/-- At `e ∈ Metric.sphere (0 : E) 1`, the order-`0` smooth radial Taylor quotient
`radialSymbolQuotient 0 (anisotropicSphereSymbol e)` vanishes on the unit sphere, obstructing
smooth division by `Q` on any neighborhood of `Metric.sphere (0 : E) 1`. -/
theorem radialSymbolQuotient_zero_anisotropicSphereSymbol_self {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    radialSymbolQuotient 0 (anisotropicSphereSymbol e) e = 0 := by
  have hvan : VanishesToOrderOnSphere (anisotropicSphereSymbol e) 0 :=
    (hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol he).vanishesToOrderOnSphere
  have ht1 := tendsto_div_pow_succ_of_vanishesToOrderOnSphere
    (isAdmissibleSymbol_anisotropicSphereSymbol e).contDiffOn hvan he
  rw [zero_add] at ht1
  rw [radialSymbolQuotient_of_mem_sphere 0 (anisotropicSphereSymbol e) he, zero_add]
  exact tendsto_nhds_unique ht1 (tendsto_anisotropicSphereSymbol_div_sub_one_self he)

end InnerProductSpace

/-! ### Canonical radial-dipole solution refuting order-`0` multi-layer rigidity -/

section DipoleSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tempered distribution `𝓕_phys⁻¹ (∂_r δ_{-e})` whose physics Fourier transform is the radial
dipole `sphereRadialDerivCLM E (delta (-e))` supported at `-e`. -/
def dipoleCounterexampleSol (e : E) : 𝓢'(E, ℂ) :=
  TemperedDistribution.fourierPhysInvCLM E ℂ
    (TemperedDistribution.sphereRadialDerivCLM E (TemperedDistribution.delta (-e)))

/-- Definitional unfolding of `dipoleCounterexampleSol`. -/
theorem dipoleCounterexampleSol_def (e : E) :
    dipoleCounterexampleSol e =
      TemperedDistribution.fourierPhysInvCLM E ℂ
        (TemperedDistribution.sphereRadialDerivCLM E (TemperedDistribution.delta (-e))) := rfl

@[simp, grind =]
theorem fourierPhysCLM_dipoleCounterexampleSol (e : E) :
    TemperedDistribution.fourierPhysCLM E ℂ (dipoleCounterexampleSol e) =
      TemperedDistribution.sphereRadialDerivCLM E (TemperedDistribution.delta (-e)) := by
  rw [dipoleCounterexampleSol_def, TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM]

/-- For every `e ∈ Metric.sphere (0 : E) 1`, `dipoleCounterexampleSol e` is a canonical solution of
`P(i∇) v = 0` for `P = anisotropicSphereSymbol e`: its physics Fourier transform avoids `0` in its
distributional support and its Lizorkin projection satisfies `P(i∇) (toLizorkin v) = 0`. -/
theorem isCanonicalSolution_dipoleCounterexampleSol {e : E} (he : e ∈ Metric.sphere (0 : E) 1) :
    IsCanonicalSolution (isAdmissibleSymbol_anisotropicSphereSymbol e)
      (dipoleCounterexampleSol e) := by
  have hne : -e ∈ Metric.sphere (0 : E) 1 := by simpa using he
  rw [dipoleCounterexampleSol_def, isCanonicalSolution_fourierPhysInvCLM_iff]
  refine ⟨?_, fun ψ ↦ ?_⟩
  · simpa only [Function.iterate_one] using
      (TemperedDistribution.isMultiLayer_iterate_sphereRadialDerivCLM_delta hne 1
        ).zero_notMem_dsupport
  · let g : 𝓢(E, ℂ) :=
      ((SchwartzMap.admissibleMulCLM (isAdmissibleSymbol_anisotropicSphereSymbol e).comp_neg ψ :
        SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ))
    have hsupp_delta :
        Distribution.dsupport (TemperedDistribution.delta (-e) : 𝓢'(E, ℂ)) ⊆
          Metric.sphere (0 : E) 1 :=
      (Distribution.TemperedDistribution.dsupport_delta (-e)).subset.trans (by simpa using hne)
    have hpair :=
      TemperedDistribution.iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_sphere
        hsupp_delta 1 g
    simp only [Function.iterate_one, TemperedDistribution.delta_apply,
      SchwartzMap.sphereCutoffRadialDerivAdjointCLM_apply, sphereCutoff_eq_one_of_mem_sphere hne,
      Complex.ofReal_one, one_mul] at hpair
    change (TemperedDistribution.sphereRadialDerivCLM E (TemperedDistribution.delta (-e))) g = 0
    rw [hpair, radialDerivAdjoint_def]
    have hg_eval : ∀ ξ : E, g ξ = anisotropicSphereSymbol e (-ξ) * (ψ : 𝓢(E, ℂ)) ξ :=
      fun ξ ↦ SchwartzMap.admissibleMulCLM_apply_coe
        (isAdmissibleSymbol_anisotropicSphereSymbol e).comp_neg ψ ξ
    have hg_neg_e : g (-e) = 0 := by
      rw [hg_eval (-e), neg_neg,
        (hasSphereZeroSet_anisotropicSphereSymbol e).eq_zero_of_mem_sphere he, zero_mul]
    have hrad_neg_e : radialDeriv (g : E → ℂ) (-e) = 0 := by
      have hray := deriv_comp_smul_eq_radialDeriv hne one_pos g.differentiableAt
      rw [one_smul] at hray
      rw [← hray]
      let h : ℝ → ℂ := fun s ↦ g (s • (-e))
      have hh_diff : DifferentiableAt ℝ h 1 := by
        have hcd : ContDiff ℝ ∞ h := (g.smooth ⊤).comp (contDiff_id.smul contDiff_const)
        exact hcd.contDiffAt.differentiableAt (by simp)
      have hh1 : h 1 = 0 := by dsimp [h]; rw [one_smul, hg_neg_e]
      let φ₂ : ℝ → ℂ := fun s ↦
        (((s + 1) * ((s + 1) ^ 2 + 1) : ℝ) : ℂ) * (ψ : 𝓢(E, ℂ)) (s • (-e))
      have hφ₂_cont : Continuous φ₂ :=
        (Complex.continuous_ofReal.comp
          ((continuous_id.add continuous_const).mul
            (((continuous_id.add continuous_const).pow 2).add continuous_const))).mul
          ((ψ : 𝓢(E, ℂ)).continuous.comp (continuous_id.smul continuous_const))
      have hsq0 : Tendsto (fun s : ℝ ↦ (((s - 1 : ℝ) : ℂ) ^ 2) * φ₂ s)
          (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
        have hsub0 : (((1 : ℝ) - 1 : ℝ) : ℂ) ^ 2 * φ₂ 1 = 0 := by norm_num
        exact hsub0 ▸ ((((Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).pow 2).mul
          hφ₂_cont).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hslope0 : Tendsto (slope h 1) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
        refine hsq0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
        have hs_ne : ((s - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
        have hneg_smul : -(s • (-e)) = s • e := by rw [smul_neg, neg_neg]
        have hhs : h s = ((s - 1 : ℝ) : ℂ) ^ 3 * φ₂ s := by
          dsimp [h, φ₂]
          rw [hg_eval (s • (-e)), hneg_smul, anisotropicSphereSymbol_smul_self he s, mul_assoc]
        rw [slope_def_module, hh1, sub_zero, hhs, Complex.real_smul, Complex.ofReal_inv,
          show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, mul_assoc, inv_mul_cancel_left₀ hs_ne]
      exact tendsto_nhds_unique hh_diff.hasDerivAt.tendsto_slope hslope0
    rw [hg_neg_e, hrad_neg_e, neg_zero, mul_zero, sub_zero]

/-- For every `e ∈ Metric.sphere (0 : E) 1`, the physics Fourier transform of
`dipoleCounterexampleSol e` does not belong to `IsMultiLayer 0` (`𝓜𝓛_0(S^{d-1})`). -/
theorem not_isMultiLayer_zero_fourierPhysCLM_dipoleCounterexampleSol {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    ¬ (TemperedDistribution.fourierPhysCLM E ℂ (dipoleCounterexampleSol e)).IsMultiLayer 0 := by
  have hne : -e ∈ Metric.sphere (0 : E) 1 := by simpa using he
  rw [fourierPhysCLM_dipoleCounterexampleSol]
  simpa only [zero_add, Function.iterate_one] using
    TemperedDistribution.not_isMultiLayer_succ_iterate_sphereRadialDerivCLM_delta hne 0

/-- For every `e ∈ Metric.sphere (0 : E) 1`, `(1 + Δ) (dipoleCounterexampleSol e) ≠ 0` in
`𝓢'(E, ℂ)`. -/
theorem one_add_laplacian_dipoleCounterexampleSol_ne_zero {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) :
    (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))
      (dipoleCounterexampleSol e) ≠ 0 := by
  intro h0
  refine not_isMultiLayer_zero_fourierPhysCLM_dipoleCounterexampleSol he ?_
  exact (TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero
    0 (dipoleCounterexampleSol e)).mp (by simpa only [zero_add, Function.iterate_one] using h0)

end DipoleSolution

/-! ### Counterexample packaging on general spaces and on `EuclideanSpace ℝ (Fin d)` -/

section CounterexamplePackaging

/-- On every nontrivial finite-dimensional real inner product space `E`, there exist a smooth
polynomial admissible symbol `P : E → ℂ` (`hP : IsAdmissibleSymbol P`) and a tempered distribution
`v : 𝓢'(E, ℂ)` such that `HasSphereZeroSet P`, `HasLiteralMaxFlatnessOrder P 0`, and
`IsCanonicalSolution hP v` hold, yet `(fourierPhysCLM E ℂ v).IsMultiLayer 0` fails and
`(1 + Δ) v ≠ 0` in `𝓢'(E, ℂ)`. -/
theorem exists_counterexample_literal_flatness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    ∃ (P : E → ℂ) (hP : SchwartzMap.IsAdmissibleSymbol P) (v : 𝓢'(E, ℂ)),
      HasSphereZeroSet P ∧
      HasLiteralMaxFlatnessOrder P 0 ∧
      IsCanonicalSolution hP v ∧
      ¬ (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer 0 ∧
      (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)) v ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let e : E := ‖w‖⁻¹ • w
  have he : e ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  exact ⟨anisotropicSphereSymbol e, isAdmissibleSymbol_anisotropicSphereSymbol e,
    dipoleCounterexampleSol e, hasSphereZeroSet_anisotropicSphereSymbol e,
    hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol he,
    isCanonicalSolution_dipoleCounterexampleSol he,
    not_isMultiLayer_zero_fourierPhysCLM_dipoleCounterexampleSol he,
    one_add_laplacian_dipoleCounterexampleSol_ne_zero he⟩

/-- On every nontrivial finite-dimensional real inner product space `E`, the equivalence
`IsCanonicalSolution hP v ↔ (fourierPhysCLM E ℂ v).IsMultiLayer N` does not hold universally under
`HasSphereZeroSet P` and the global-quantifier flatness condition
`HasLiteralMaxFlatnessOrder P N`. -/
theorem not_forall_isMultiLayer_of_hasLiteralMaxFlatnessOrder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    ¬ ∀ (P : E → ℂ) (hP : SchwartzMap.IsAdmissibleSymbol P) (N : ℕ) (v : 𝓢'(E, ℂ)),
        HasSphereZeroSet P →
        HasLiteralMaxFlatnessOrder P N →
        (IsCanonicalSolution hP v ↔
          (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N) := by
  intro hall
  obtain ⟨P, hP, v, hzero, hlit, hsol, hnml, -⟩ := exists_counterexample_literal_flatness (E := E)
  exact hnml ((hall P hP 0 v hzero hlit).mp hsol)

/-- On every nontrivial finite-dimensional real inner product space `E`, the poly-Helmholtz
equivalence `IsCanonicalSolution hP v ↔ ((1 + Δ)^[N + 1]) v = 0` does not hold universally under
`HasSphereZeroSet P` and the global-quantifier flatness condition
`HasLiteralMaxFlatnessOrder P N`. -/
theorem not_forall_one_add_laplacian_eq_zero_of_hasLiteralMaxFlatnessOrder {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] :
    ¬ ∀ (P : E → ℂ) (hP : SchwartzMap.IsAdmissibleSymbol P) (N : ℕ) (v : 𝓢'(E, ℂ)),
        HasSphereZeroSet P →
        HasLiteralMaxFlatnessOrder P N →
        (IsCanonicalSolution hP v ↔
          ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
            LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0) := by
  intro hall
  obtain ⟨P, hP, v, hzero, hlit, hsol, -, hlap⟩ := exists_counterexample_literal_flatness (E := E)
  exact hlap (by simpa only [zero_add, Function.iterate_one] using
    (hall P hP 0 v hzero hlit).mp hsol)

/-- On `Euc d = EuclideanSpace ℝ (Fin d)` for every `d ≥ 1` (`[NeZero d]`), there exist a smooth
polynomial admissible symbol `P : Euc d → ℂ` (`hP : IsAdmissibleSymbol P`) and a tempered
distribution `v : 𝓢'(Euc d, ℂ)` satisfying `HasSphereZeroSet P`,
`HasLiteralMaxFlatnessOrder P 0`, and `IsCanonicalSolution hP v`, while
`¬ (fourierPhysCLM (Euc d) ℂ v).IsMultiLayer 0` and `(1 + Δ) v ≠ 0` in `𝓢'(Euc d, ℂ)`. -/
theorem exists_counterexample_literal_flatness_euclidean (d : ℕ) [NeZero d] :
    ∃ (P : Euc d → ℂ) (hP : SchwartzMap.IsAdmissibleSymbol P) (v : 𝓢'(Euc d, ℂ)),
      HasSphereZeroSet P ∧
      HasLiteralMaxFlatnessOrder P 0 ∧
      IsCanonicalSolution hP v ∧
      ¬ (TemperedDistribution.fourierPhysCLM (Euc d) ℂ v).IsMultiLayer 0 ∧
      (ContinuousLinearMap.id ℂ 𝓢'(Euc d, ℂ) +
        LineDeriv.laplacianCLM ℂ (Euc d) 𝓢'(Euc d, ℂ)) v ≠ 0 := by
  let e : Euc d := EuclideanSpace.basisFun (Fin d) ℝ 0
  have he : e ∈ Metric.sphere (0 : Euc d) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one 0
  exact ⟨anisotropicSphereSymbol e, isAdmissibleSymbol_anisotropicSphereSymbol e,
    dipoleCounterexampleSol e, hasSphereZeroSet_anisotropicSphereSymbol e,
    hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol he,
    isCanonicalSolution_dipoleCounterexampleSol he,
    not_isMultiLayer_zero_fourierPhysCLM_dipoleCounterexampleSol he,
    one_add_laplacian_dipoleCounterexampleSol_ne_zero he⟩

end CounterexamplePackaging

end Papers.arxiv_2607_00863
