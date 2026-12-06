module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03112.CurvesAndSurfaces
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dimension Reduction for Fréchet, Generalized `L^q` Surface, and Hausdorff Distances

This module formalizes the main dimension-reduction results of Ebbens, Lu, and Munteanu
(*Dimension Reduction for Curves: Simplified and Generalized*, arXiv:2607.03112):

- **Proposition 4** (`dimRed_continuousFrechet`, Section 3.1 `main.tex:295-301`): random
  projection preserving the continuous Fréchet distance between `n` polygonal curves of
  complexity `m` up to `(1 ± ε)` with probability at least `1 - δ` in target dimension
  `O(ε⁻² log(mn / δ))`, proved via the `4`-sparse subspace embedding (`Theorem 3`).
- **Theorem 1** (`dimRed_surfaces_eLpNorm` and `dimRed_surfaces_integral`, Sections 1.1 & 4.1
  `main.tex:157-167, 357-405`): random projection
  preserving the generalized dissimilarity measure
  `d(σ_i, σ_j) = inf_{(α, β) ∈ T} (∫_{[0,1]^γ} ‖σ_i(α(r)) - σ_j(β(r))‖₂^q dμ(r))^{1/q}`
  between `n` `γ`-dimensional piecewise linear surfaces with `m` pieces up to `(1 ± ε)` with
  probability at least `1 - δ` in target dimension `O(ε⁻² (γ + log(mn / δ)))`, covering both
  finite `q ∈ (0, ∞)` and `q = ∞` (via `eLpNorm'`/`eLpNormEssSup`), continuous and counting
  measures `μ`, and arbitrary traversal families `T`.
- **Hausdorff distance extension** (`dimRed_surfaces_hausdorff`, `main.tex:169, 210, 215`):
  immediate `(1 ± ε)` preservation of `Metric.hausdorffDist` between surface images under the
  same target dimension `O(ε⁻² (γ + log(mn / δ)))`.

## Main definitions

* `Papers.arxiv_2607_03112.IsReparam`: continuous non-decreasing reparameterizations
  `[0, 1] → [0, 1]`.
* `Papers.arxiv_2607_03112.continuousFrechetDist`: continuous Fréchet distance `d_cF(σ, τ)`.
* `Papers.arxiv_2607_03112.surfaceLpDist`: `ℝ≥0∞`-valued generalized `L^q(μ)` dissimilarity
  measure for `q ∈ (0, ∞]` via `MeasureTheory.eLpNorm'` and `MeasureTheory.eLpNormEssSup`.
* `Papers.arxiv_2607_03112.surfaceIntegralDist`: `ℝ`-valued Bochner-integral dissimilarity measure
  for `q ∈ (0, ∞)`.

## Main results

* `Papers.arxiv_2607_03112.dimRed_continuousFrechet`: Proposition 4 (`main.tex:295-301`).
* `Papers.arxiv_2607_03112.dimRed_surfaces_pointwise`: core `(1 ± ε)` pointwise distance
  preservation for `n` `γ`-dimensional piecewise linear surfaces with `m` pieces.
* `Papers.arxiv_2607_03112.dimRed_surfaces_eLpNorm`: Theorem 1
  for `q ∈ (0, ∞]` and arbitrary measures `μ`.
* `Papers.arxiv_2607_03112.dimRed_surfaces_integral`: Theorem 1
  in literal `ℝ`-valued Bochner integral form.
* `Papers.arxiv_2607_03112.dimRed_surfaces_hausdorff`: Hausdorff distance extension.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2607_03112

/-! ### Curve reparameterizations and continuous Fréchet distance -/

/-- A continuous, non-decreasing surjection `α : [0, 1] → [0, 1]` (characterized by
`Continuous α ∧ Monotone α ∧ α 0 = 0 ∧ α 1 = 1`). -/
@[nolint defsWithUnderscore]
def IsReparam (α : unitInterval → unitInterval) : Prop :=
  Continuous α ∧ Monotone α ∧ α 0 = 0 ∧ α 1 = 1

theorem isReparam_id : IsReparam id :=
  ⟨continuous_id, monotone_id, rfl, rfl⟩

/-- `IsReparam α` is equivalent to being a continuous non-decreasing surjection `[0, 1] → [0, 1]`
(Section 2, `main.tex:256`). -/
theorem isReparam_iff_surjective {α : unitInterval → unitInterval} :
    IsReparam α ↔ Continuous α ∧ Monotone α ∧ Function.Surjective α := by
  constructor
  · rintro ⟨hc, hm, h0, h1⟩
    refine ⟨hc, hm, fun y => ?_⟩
    have hivt := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1) hc.continuousOn
    have hy : y ∈ Set.Icc (α 0) (α 1) := by
      rw [h0, h1]
      exact ⟨y.2.1, y.2.2⟩
    obtain ⟨x, _, hxy⟩ := hivt hy
    exact ⟨x, hxy⟩
  · rintro ⟨hc, hm, hs⟩
    refine ⟨hc, hm, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hs 0
      have h0 : (0 : unitInterval) ≤ x := x.2.1
      have hle : α 0 ≤ α x := hm h0
      rw [hx] at hle
      exact le_antisymm hle (α 0).2.1
    · obtain ⟨x, hx⟩ := hs 1
      have h1 : x ≤ (1 : unitInterval) := x.2.2
      have hle : α x ≤ α 1 := hm h1
      rw [hx] at hle
      exact le_antisymm (α 1).2.2 hle

/-- The **continuous Fréchet distance** between two curves `σ, τ : [0, 1] → ℝ^d`:
`d_cF(σ, τ) = inf_{(α, β)} max_{r ∈ [0, 1]} ‖σ(α(r)) - τ(β(r))‖₂` (`main.tex:256, 300`). -/
@[nolint defsWithUnderscore]
noncomputable def continuousFrechetDist {d : ℕ}
    (σ τ : unitInterval → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ p : {p : (unitInterval → unitInterval) × (unitInterval → unitInterval) //
      IsReparam p.1 ∧ IsReparam p.2},
    sSup (Set.range fun r : unitInterval => ‖σ (p.1.1 r) - τ (p.1.2 r)‖)

private lemma bddAbove_range_dist_reparam {d : ℕ}
    {σ τ : unitInterval → EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hτ : Continuous τ)
    {α β : unitInterval → unitInterval} (hα : Continuous α) (hβ : Continuous β) :
    BddAbove (Set.range fun r : unitInterval => ‖σ (α r) - τ (β r)‖) := by
  have hc : Continuous (fun r : unitInterval => ‖σ (α r) - τ (β r)‖) :=
    ((hσ.comp hα).sub (hτ.comp hβ)).norm
  simpa only [Set.image_univ] using (isCompact_univ.image hc).bddAbove

private lemma sSup_range_dist_nonneg {d : ℕ}
    {σ τ : unitInterval → EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hτ : Continuous τ)
    {α β : unitInterval → unitInterval} (hα : Continuous α) (hβ : Continuous β) :
    0 ≤ sSup (Set.range fun r : unitInterval => ‖σ (α r) - τ (β r)‖) :=
  (norm_nonneg _).trans
    (le_csSup (bddAbove_range_dist_reparam hσ hτ hα hβ) ⟨0, rfl⟩)

theorem continuousFrechetDist_nonneg {d : ℕ}
    {σ τ : unitInterval → EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hτ : Continuous τ) :
    0 ≤ continuousFrechetDist σ τ := by
  have : Nonempty {p : (unitInterval → unitInterval) × (unitInterval → unitInterval) //
      IsReparam p.1 ∧ IsReparam p.2} :=
    ⟨⟨(id, id), isReparam_id, isReparam_id⟩⟩
  unfold continuousFrechetDist
  refine le_ciInf fun p => sSup_range_dist_nonneg hσ hτ p.2.1.1 p.2.2.1

/-- Endpoint lower bound on continuous Fréchet distance: `‖σ 0 - τ 0‖ ≤ d_cF(σ, τ)`. -/
theorem norm_sub_zero_le_continuousFrechetDist {d : ℕ}
    {σ τ : unitInterval → EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hτ : Continuous τ) :
    ‖σ 0 - τ 0‖ ≤ continuousFrechetDist σ τ := by
  have : Nonempty {p : (unitInterval → unitInterval) × (unitInterval → unitInterval) //
      IsReparam p.1 ∧ IsReparam p.2} :=
    ⟨⟨(id, id), isReparam_id, isReparam_id⟩⟩
  unfold continuousFrechetDist
  refine le_ciInf fun p => ?_
  have h0 : ‖σ 0 - τ 0‖ = ‖σ (p.1.1 0) - τ (p.1.2 0)‖ := by
    rw [p.2.1.2.2.1, p.2.2.2.2.1]
  rw [h0]
  exact le_csSup (bddAbove_range_dist_reparam hσ hτ p.2.1.1 p.2.2.1) ⟨0, rfl⟩

/-- **Exchange argument for continuous Fréchet distance** (Section 3.1, `main.tex:326-347`):
if a linear map `f : ℝ^d → ℝ^t` preserves all pairwise distances `‖σ(r) - τ(s)‖₂` up to
`(1 ± ε)`, then `f` preserves `d_cF(σ, τ)` up to `(1 ± ε)`. -/
theorem continuousFrechetDist_approx_of_pointwise {d t : ℕ}
    {σ τ : unitInterval → EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hτ : Continuous τ)
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hpt : ∀ r s : unitInterval,
      (1 - ε) * ‖σ r - τ s‖ ≤ ‖f (σ r) - f (τ s)‖ ∧
      ‖f (σ r) - f (τ s)‖ ≤ (1 + ε) * ‖σ r - τ s‖) :
    (1 - ε) * continuousFrechetDist σ τ ≤ continuousFrechetDist (f ∘ σ) (f ∘ τ) ∧
    continuousFrechetDist (f ∘ σ) (f ∘ τ) ≤ (1 + ε) * continuousFrechetDist σ τ := by
  have hfσ : Continuous (f ∘ σ) := f.continuous_of_finiteDimensional.comp hσ
  have hfτ : Continuous (f ∘ τ) := f.continuous_of_finiteDimensional.comp hτ
  let P := {p : (unitInterval → unitInterval) × (unitInterval → unitInterval) //
    IsReparam p.1 ∧ IsReparam p.2}
  have : Nonempty P := ⟨⟨(id, id), isReparam_id, isReparam_id⟩⟩
  let M : P → ℝ := fun p => sSup (Set.range fun r : unitInterval => ‖σ (p.1.1 r) - τ (p.1.2 r)‖)
  let Mf : P → ℝ := fun p =>
    sSup (Set.range fun r : unitInterval => ‖f (σ (p.1.1 r)) - f (τ (p.1.2 r))‖)
  have hBddM : BddBelow (Set.range M) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact sSup_range_dist_nonneg hσ hτ p.2.1.1 p.2.2.1⟩
  have hBddMf : BddBelow (Set.range Mf) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact sSup_range_dist_nonneg hfσ hfτ p.2.1.1 p.2.2.1⟩
  have hpoint : ∀ p : P, (1 - ε) * M p ≤ Mf p ∧ Mf p ≤ (1 + ε) * M p := by
    intro p
    have hbdd := bddAbove_range_dist_reparam hσ hτ p.2.1.1 p.2.2.1
    have hbddf := bddAbove_range_dist_reparam hfσ hfτ p.2.1.1 p.2.2.1
    constructor
    · by_cases h1 : 1 - ε = 0
      · rw [h1, zero_mul]
        exact sSup_range_dist_nonneg hfσ hfτ p.2.1.1 p.2.2.1
      · have hpos : 0 < 1 - ε := lt_of_le_of_ne (sub_nonneg.2 hε1) (Ne.symm h1)
        rw [← le_div_iff₀' hpos]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨r, rfl⟩
        rw [le_div_iff₀' hpos]
        exact (hpt (p.1.1 r) (p.1.2 r)).1.trans (le_csSup hbddf ⟨r, rfl⟩)
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨r, rfl⟩
      exact (hpt (p.1.1 r) (p.1.2 r)).2.trans
        (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨r, rfl⟩) (by linarith))
  constructor
  · change (1 - ε) * (⨅ p : P, M p) ≤ ⨅ p : P, Mf p
    refine le_ciInf fun p => ?_
    exact (mul_le_mul_of_nonneg_left (ciInf_le hBddM p) (sub_nonneg.2 hε1)).trans (hpoint p).1
  · change ⨅ p : P, Mf p ≤ (1 + ε) * (⨅ p : P, M p)
    have hpos : 0 < 1 + ε := by linarith
    rw [← div_le_iff₀' hpos]
    refine le_ciInf fun p => ?_
    rw [div_le_iff₀' hpos]
    exact (ciInf_le hBddMf p).trans (hpoint p).2

/-! ### Proposition 4 (`main.tex:295-301`): Dimension reduction for continuous Fréchet distance -/

/-- **Proposition 4 (Dimension reduction for continuous Fréchet distance, `main.tex:295-301`)**:
There exists a universal constant `C > 0` such that for all `d, n, m : ℕ` (`1 ≤ m`), `ε ∈ (0, 1]`,
`δ ∈ (0, 1]`, there exist a target dimension `t ≤ C ε⁻² log(mn / δ)` and an oblivious distribution
`D` over linear maps `f : ℝ^d →ₗ[ℝ] ℝ^t` such that for any `n` polygonal curves
`σ₁, …, σ_n : [0, 1] → ℝ^d` of complexity `m`, with probability at least `1 - δ`,
`(1 - ε) d_cF(σ_i, σ_j) ≤ d_cF(f(σ_i), f(σ_j)) ≤ (1 + ε) d_cF(σ_i, σ_j)` for all `i < j`. -/
theorem dimRed_continuousFrechet :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n m : ℕ) {ε δ : ℝ},
      1 ≤ m → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * Real.log ((m * n : ℝ) / δ) ∧
        ∀ (σ : Fin n → PolygonalCurve d m),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {f | ∀ i j : Fin n, i < j →
              (1 - ε) * continuousFrechetDist (σ i).toFun (σ j).toFun ≤
                continuousFrechetDist ((σ i).map f).toFun ((σ j).map f).toFun ∧
              continuousFrechetDist ((σ i).map f).toFun ((σ j).map f).toFun ≤
                (1 + ε) * continuousFrechetDist (σ i).toFun (σ j).toFun} := by
  obtain ⟨C₀, hC₀pos, hkSE⟩ := kSparseSubspaceEmbedding_general
  refine ⟨8 * C₀, by linarith, fun d n m {ε δ} hm1 hε0 hε1 hδ0 hδ1 => ?_⟩
  by_cases hn : n ≤ 1
  · -- Degenerate case `n ≤ 1`: no pairs `i < j` exist.
    refine ⟨0, rademacherLinPMF 0 d, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log ((m * n : ℝ) / δ) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn1 : n = 1 := by omega
          subst hn1
          apply Real.log_nonneg
          rw [one_le_div hδ0]
          have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          push_cast
          linarith
      have h1 : (0 : ℝ) ≤ 8 * C₀ * ε⁻¹ ^ 2 := by positivity
      simpa using mul_nonneg h1 hlog
    · intro σ
      have huniv :
          {f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) |
            ∀ i j : Fin n, i < j →
              (1 - ε) * continuousFrechetDist (σ i).toFun (σ j).toFun ≤
                continuousFrechetDist ((σ i).map f).toFun ((σ j).map f).toFun ∧
              continuousFrechetDist ((σ i).map f).toFun ((σ j).map f).toFun ≤
                (1 + ε) * continuousFrechetDist (σ i).toFun (σ j).toFun} = Set.univ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro i j hij
        omega
      rw [huniv]
      have h1 : (rademacherLinPMF 0 d).toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
        exact (rademacherLinPMF 0 d).tsum_coe
      rw [h1]
      exact ENNReal.ofReal_le_one.2 (by linarith)
  · -- Non-degenerate case `n ≥ 2`: apply `4`-sparse subspace embedding to `vertexMatrix σ`.
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmn_ge2 : (2 : ℝ) ≤ (m * n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    obtain ⟨t, Dmat, ht, hDmat⟩ := hkSE d (n * m) 4 (by norm_num) hε0 hε1 hδ0 hδ1
    refine ⟨t, Dmat.map Matrix.toEuclideanLin, ?_, ?_⟩
    · have hmax_le : max ((n * m : ℕ) : ℝ) (4 : ℕ) ≤ 4 * (m * n : ℝ) := by
        push_cast
        have h1 : (n : ℝ) * m ≤ 4 * (m * n : ℝ) := by nlinarith
        have h2 : (4 : ℝ) ≤ 4 * (m * n : ℝ) := by nlinarith
        exact max_le h1 h2
      have hratio_le :
          2 * max ((n * m : ℕ) : ℝ) (4 : ℕ) / (δ * (4 : ℕ)) ≤ 2 * ((m * n : ℝ) / δ) := by
        have h4 : (0 : ℝ) < (4 : ℕ) := by norm_num
        rw [show 2 * ((m * n : ℝ) / δ) = 2 * (4 * (m * n : ℝ)) / (δ * (4 : ℕ)) by
          field_simp [hδ0.ne']; ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le zero_le_two)
          (mul_nonneg hδ0.le h4.le)
      have hlog_le :
          Real.log (2 * max ((n * m : ℕ) : ℝ) (4 : ℕ) / (δ * (4 : ℕ))) ≤
            2 * Real.log ((m * n : ℝ) / δ) := by
        have hpos1 : (0 : ℝ) < 2 * max ((n * m : ℕ) : ℝ) (4 : ℕ) / (δ * (4 : ℕ)) := by
          have : (0 : ℝ) < max ((n * m : ℕ) : ℝ) (4 : ℕ) :=
            lt_of_lt_of_le (by norm_num) (le_max_right _ _)
          positivity
        have hpos2 : (0 : ℝ) < (m * n : ℝ) / δ := by linarith
        calc Real.log (2 * max ((n * m : ℕ) : ℝ) (4 : ℕ) / (δ * (4 : ℕ)))
            ≤ Real.log (2 * ((m * n : ℝ) / δ)) := Real.log_le_log hpos1 hratio_le
          _ = Real.log 2 + Real.log ((m * n : ℝ) / δ) := Real.log_mul two_ne_zero hpos2.ne'
          _ ≤ 2 * Real.log ((m * n : ℝ) / δ) := by
              linarith [Real.log_le_log zero_lt_two hmn_ge2]
      calc (t : ℝ)
          ≤ C₀ * ε⁻¹ ^ 2 * (4 : ℕ) *
              Real.log (2 * max ((n * m : ℕ) : ℝ) (4 : ℕ) / (δ * (4 : ℕ))) := ht
        _ ≤ C₀ * ε⁻¹ ^ 2 * (4 : ℕ) * (2 * Real.log ((m * n : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 8 * C₀ * ε⁻¹ ^ 2 * Real.log ((m * n : ℝ) / δ) := by push_cast; ring
    · intro σ
      rw [PMF.toOuterMeasure_map_apply]
      refine (hDmat (vertexMatrix σ)).trans (MeasureTheory.OuterMeasure.mono _ fun S hS i j _ => ?_)
      have hpt : ∀ r s : unitInterval,
          (1 - ε) * ‖(σ i).toFun r - (σ j).toFun s‖ ≤
            ‖S.toEuclideanLin ((σ i).toFun r) - S.toEuclideanLin ((σ j).toFun s)‖ ∧
          ‖S.toEuclideanLin ((σ i).toFun r) - S.toEuclideanLin ((σ j).toFun s)‖ ≤
            (1 + ε) * ‖(σ i).toFun r - (σ j).toFun s‖ := by
        intro r s
        obtain ⟨x, hx4, hxeq⟩ := polygonalCurve_sub_mem_kSparse σ i j r s
        have hSA : (S * vertexMatrix σ).toEuclideanLin x =
            S.toEuclideanLin ((vertexMatrix σ).toEuclideanLin x) := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        have hpres := hS x hx4
        rw [hSA, ← hxeq, map_sub] at hpres
        exact hpres
      simpa only [PolygonalCurve.map_toFun_eq_comp] using
        continuousFrechetDist_approx_of_pointwise
          (σ i).continuous_toFun (σ j).continuous_toFun S.toEuclideanLin hε0.le hε1 hpt

/-! ### Generalized surface dissimilarity measures (`L^q(μ)` and Bochner integral) -/

/-- A pair of reparameterizations / traversals `(α, β)` on the `γ`-cube `[0, 1]^γ`. -/
@[nolint defsWithUnderscore]
abbrev SurfaceTraversal (γ : ℕ) :=
  ((Fin γ → unitInterval) → (Fin γ → unitInterval)) ×
  ((Fin γ → unitInterval) → (Fin γ → unitInterval))

/-- The **generalized `L^q(μ)` dissimilarity measure** between `γ`-dimensional surfaces
`σ, τ : [0, 1]^γ → ℝ^d` over an admissible traversal family `T` (`main.tex:165, 254`), expressed
in `ℝ≥0∞` via `MeasureTheory.eLpNorm'` (`0 < q < ∞`) and `MeasureTheory.eLpNormEssSup` (`q = ∞`)
to cover uniformly all `q ∈ (0, ∞]` and all measures `μ` (continuous or counting). -/
@[nolint defsWithUnderscore]
noncomputable def surfaceLpDist {d γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) (q : ℝ≥0∞)
    (T : Set (SurfaceTraversal γ))
    (σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ p ∈ T,
    if q = 0 then 0
    else if q = ⊤ then eLpNormEssSup (fun r => σ (p.1 r) - τ (p.2 r)) μ
    else eLpNorm' (fun r => σ (p.1 r) - τ (p.2 r)) q.toReal μ

/-- The literal `ℝ`-valued Bochner-integral dissimilarity measure for finite `q ∈ (0, ∞)`:
`d(σ, τ) = inf_{(α, β) ∈ T} (∫_{[0,1]^γ} ‖σ(α(r)) - τ(β(r))‖₂^q dμ(r))^{1/q}` (`main.tex:165`). -/
@[nolint defsWithUnderscore]
noncomputable def surfaceIntegralDist {d γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) (q : ℝ)
    (T : Set (SurfaceTraversal γ))
    (σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ p : T, (∫ r, ‖σ (p.1.1 r) - τ (p.1.2 r)‖ ^ q ∂μ) ^ (1 / q)

@[simp]
theorem surfaceIntegralDist_singleton {d γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) (q : ℝ) (p : SurfaceTraversal γ)
    (σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)) :
    surfaceIntegralDist μ q {p} σ τ = (∫ r, ‖σ (p.1 r) - τ (p.2 r)‖ ^ q ∂μ) ^ (1 / q) := by
  unfold surfaceIntegralDist
  let : Unique ({p} : Set (SurfaceTraversal γ)) :=
    { default := ⟨p, rfl⟩
      uniq := fun ⟨x, hx⟩ => Subtype.ext (Set.mem_singleton_iff.1 hx) }
  exact ciInf_unique

/-- **Exchange argument for `surfaceLpDist`** (Section 4.1, `main.tex:387-404`): if a linear map
`f : ℝ^d → ℝ^t` preserves `‖σ(r) - τ(s)‖₂` up to `(1 ± ε)` for all `r, s ∈ [0, 1]^γ`, then it
preserves `surfaceLpDist μ q T σ τ` up to `(1 ± ε)` for every `q : ℝ≥0∞`, every measure `μ`,
and every set `T` of traversals. -/
theorem surfaceLpDist_approx_of_pointwise {d t γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) (q : ℝ≥0∞) (T : Set (SurfaceTraversal γ))
    {σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hpt : ∀ r s : Fin γ → unitInterval,
      (1 - ε) * ‖σ r - τ s‖ ≤ ‖f (σ r) - f (τ s)‖ ∧
      ‖f (σ r) - f (τ s)‖ ≤ (1 + ε) * ‖σ r - τ s‖) :
    ENNReal.ofReal (1 - ε) * surfaceLpDist μ q T σ τ ≤
      surfaceLpDist μ q T (f ∘ σ) (f ∘ τ) ∧
    surfaceLpDist μ q T (f ∘ σ) (f ∘ τ) ≤
      ENNReal.ofReal (1 + ε) * surfaceLpDist μ q T σ τ := by
  let term (g : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d))
      (g' : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)) (p : SurfaceTraversal γ) : ℝ≥0∞ :=
    if q = 0 then 0
    else if q = ⊤ then eLpNormEssSup (fun r => g (p.1 r) - g' (p.2 r)) μ
    else eLpNorm' (fun r => g (p.1 r) - g' (p.2 r)) q.toReal μ
  let termf (p : SurfaceTraversal γ) : ℝ≥0∞ :=
    if q = 0 then 0
    else if q = ⊤ then eLpNormEssSup (fun r => (f ∘ σ) (p.1 r) - (f ∘ τ) (p.2 r)) μ
    else eLpNorm' (fun r => (f ∘ σ) (p.1 r) - (f ∘ τ) (p.2 r)) q.toReal μ
  have hpoint : ∀ p : SurfaceTraversal γ,
      ENNReal.ofReal (1 - ε) * term σ τ p ≤ termf p ∧
      termf p ≤ ENNReal.ofReal (1 + ε) * term σ τ p := by
    intro p
    dsimp only [term, termf, Function.comp_apply]
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases hqtop : q = ⊤
      · simp only [hqtop, ENNReal.top_ne_zero, ↓reduceIte]
        constructor
        · have hsmul : eLpNormEssSup ((1 - ε) • fun r => σ (p.1 r) - τ (p.2 r)) μ =
              ENNReal.ofReal (1 - ε) * eLpNormEssSup (fun r => σ (p.1 r) - τ (p.2 r)) μ := by
            rw [eLpNormEssSup_const_smul, Real.eNorm_eq_ofReal (sub_nonneg.2 hε1)]
          rw [← hsmul]
          refine eLpNormEssSup_mono_eNorm_ae (Filter.Eventually.of_forall fun r => ?_)
          simp only [Pi.smul_apply, eNorm_eq_nnNorm]
          rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hε1)]
          exact (hpt (p.1 r) (p.2 r)).1
        · have hsmul : eLpNormEssSup ((1 + ε) • fun r => σ (p.1 r) - τ (p.2 r)) μ =
              ENNReal.ofReal (1 + ε) * eLpNormEssSup (fun r => σ (p.1 r) - τ (p.2 r)) μ := by
            rw [eLpNormEssSup_const_smul, Real.eNorm_eq_ofReal (by linarith : 0 ≤ 1 + ε)]
          rw [← hsmul]
          refine eLpNormEssSup_mono_eNorm_ae (Filter.Eventually.of_forall fun r => ?_)
          simp only [Pi.smul_apply, eNorm_eq_nnNorm]
          rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
            norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ε)]
          exact (hpt (p.1 r) (p.2 r)).2
      · simp only [hq0, hqtop, ↓reduceIte]
        have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
        constructor
        · have hsmul : eLpNorm' ((1 - ε) • fun r => σ (p.1 r) - τ (p.2 r)) q.toReal μ =
              ENNReal.ofReal (1 - ε) * eLpNorm' (fun r => σ (p.1 r) - τ (p.2 r)) q.toReal μ := by
            rw [eLpNorm'_const_smul (1 - ε) hqpos, Real.eNorm_eq_ofReal (sub_nonneg.2 hε1)]
          rw [← hsmul]
          refine eLpNorm'_mono_ae hqpos.le (Filter.Eventually.of_forall fun r => ?_)
          simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hε1)]
          exact (hpt (p.1 r) (p.2 r)).1
        · have hsmul : eLpNorm' ((1 + ε) • fun r => σ (p.1 r) - τ (p.2 r)) q.toReal μ =
              ENNReal.ofReal (1 + ε) * eLpNorm' (fun r => σ (p.1 r) - τ (p.2 r)) q.toReal μ := by
            rw [eLpNorm'_const_smul (1 + ε) hqpos, Real.eNorm_eq_ofReal (by linarith : 0 ≤ 1 + ε)]
          rw [← hsmul]
          refine eLpNorm'_mono_ae hqpos.le (Filter.Eventually.of_forall fun r => ?_)
          simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ε)]
          exact (hpt (p.1 r) (p.2 r)).2
  constructor
  · change ENNReal.ofReal (1 - ε) * (⨅ p ∈ T, term σ τ p) ≤ ⨅ p ∈ T, termf p
    refine le_iInf₂ fun p hp => ?_
    exact (mul_le_mul_of_nonneg_left (biInf_le _ hp) zero_le).trans (hpoint p).1
  · change (⨅ p ∈ T, termf p) ≤ ENNReal.ofReal (1 + ε) * (⨅ p ∈ T, term σ τ p)
    have hpos : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hne : ENNReal.ofReal (1 + ε) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hne)]
    refine le_iInf₂ fun p hp => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hne), mul_comm]
    exact (biInf_le _ hp).trans (hpoint p).2

private lemma lintegral_eNorm_rpow_eq_ofReal_integral {d γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) {q : ℝ} (hq : 0 < q)
    {g : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)}
    (hg : Integrable (fun r => ‖g r‖ ^ q) μ) :
    ∫⁻ r, ‖g r‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ r, ‖g r‖ ^ q ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg
    (Filter.Eventually.of_forall fun r => Real.rpow_nonneg (norm_nonneg _) q)]
  refine lintegral_congr fun r => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, eNorm_eq_nnNorm]
  congr 1
  exact ENNReal.ofReal_coe_nnreal.symm

/-- Bridge between the `ℝ`-valued Bochner integral dissimilarity measure and `surfaceLpDist` for
finite `q > 0` when all admissible traversal integrands are integrable. -/
theorem surfaceIntegralDist_eq_toReal_surfaceLpDist {d γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) {q : ℝ} (hq : 0 < q)
    {T : Set (SurfaceTraversal γ)} (hT : T.Nonempty)
    {σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ p ∈ T, Integrable (fun r => ‖σ (p.1 r) - τ (p.2 r)‖ ^ q) μ) :
    surfaceIntegralDist μ q T σ τ = (surfaceLpDist μ (ENNReal.ofReal q) T σ τ).toReal := by
  have : Nonempty T := hT.to_subtype
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hterm : ∀ p : T,
      (∫ r, ‖σ (p.1.1 r) - τ (p.1.2 r)‖ ^ q ∂μ) ^ (1 / q) =
        (eLpNorm' (fun r => σ (p.1.1 r) - τ (p.1.2 r)) q μ).toReal := by
    intro p
    have hint_nn : 0 ≤ ∫ r, ‖σ (p.1.1 r) - τ (p.1.2 r)‖ ^ q ∂μ :=
      integral_nonneg fun r => Real.rpow_nonneg (norm_nonneg _) q
    rw [eLpNorm'_eq_lintegral_eNorm, lintegral_eNorm_rpow_eq_ofReal_integral μ hq (hint p.1 p.2),
      ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
  have hne_top : ∀ p : T,
      eLpNorm' (fun r => σ (p.1.1 r) - τ (p.1.2 r)) q μ ≠ ⊤ := by
    intro p
    rw [eLpNorm'_eq_lintegral_eNorm, lintegral_eNorm_rpow_eq_ofReal_integral μ hq (hint p.1 p.2)]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  unfold surfaceIntegralDist surfaceLpDist
  simp only [hq0, hqtop, ↓reduceIte, ENNReal.toReal_ofReal hq.le]
  rw [iInf_subtype']
  let g : T → ℝ≥0∞ := fun p => eLpNorm' (fun r => σ (p.1.1 r) - τ (p.1.2 r)) q μ
  have hbd : BddBelow (Set.range fun p : T => (g p).toReal) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hinf_ne_top : (⨅ p : T, g p) ≠ ⊤ := by
    obtain ⟨p₀, hp₀⟩ := hT
    exact ne_top_of_le_ne_top (hne_top ⟨p₀, hp₀⟩) (iInf_le g ⟨p₀, hp₀⟩)
  change (⨅ p : T, (∫ r, ‖σ (p.1.1 r) - τ (p.1.2 r)‖ ^ q ∂μ) ^ (1 / q)) = (⨅ p : T, g p).toReal
  simp_rw [hterm]
  apply le_antisymm
  · rw [← ENNReal.ofReal_le_iff_le_toReal hinf_ne_top]
    refine le_iInf fun p => ?_
    rw [ENNReal.ofReal_le_iff_le_toReal (hne_top p)]
    exact ciInf_le hbd p
  · refine le_ciInf fun p => ENNReal.toReal_mono (hne_top p) (iInf_le g p)

/-- **Exchange argument for `surfaceIntegralDist`** (`main.tex:165, 387-404`). -/
theorem surfaceIntegralDist_approx_of_pointwise {d t γ : ℕ}
    (μ : Measure (Fin γ → unitInterval)) {q : ℝ} (hq : 0 < q)
    {T : Set (SurfaceTraversal γ)} (hT : T.Nonempty)
    {σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hint : ∀ p ∈ T, Integrable (fun r => ‖σ (p.1 r) - τ (p.2 r)‖ ^ q) μ)
    (hmeas : ∀ p ∈ T, AEStronglyMeasurable (fun r => σ (p.1 r) - τ (p.2 r)) μ)
    (hpt : ∀ r s : Fin γ → unitInterval,
      (1 - ε) * ‖σ r - τ s‖ ≤ ‖f (σ r) - f (τ s)‖ ∧
      ‖f (σ r) - f (τ s)‖ ≤ (1 + ε) * ‖σ r - τ s‖) :
    (1 - ε) * surfaceIntegralDist μ q T σ τ ≤
      surfaceIntegralDist μ q T (f ∘ σ) (f ∘ τ) ∧
    surfaceIntegralDist μ q T (f ∘ σ) (f ∘ τ) ≤
      (1 + ε) * surfaceIntegralDist μ q T σ τ := by
  have hint_f : ∀ p ∈ T, Integrable (fun r => ‖(f ∘ σ) (p.1 r) - (f ∘ τ) (p.2 r)‖ ^ q) μ := by
    intro p hp
    have hdom : Integrable (fun r => (1 + ε) ^ q * ‖σ (p.1 r) - τ (p.2 r)‖ ^ q) μ :=
      (hint p hp).const_mul ((1 + ε) ^ q)
    have hf_meas : AEStronglyMeasurable (fun r => (f ∘ σ) (p.1 r) - (f ∘ τ) (p.2 r)) μ := by
      simpa only [Function.comp_apply, map_sub] using
        f.continuous_of_finiteDimensional.comp_aestronglyMeasurable (hmeas p hp)
    have hpow_meas : AEStronglyMeasurable (fun r => ‖(f ∘ σ) (p.1 r) - (f ∘ τ) (p.2 r)‖ ^ q) μ :=
      (continuous_id.rpow_const fun _ => Or.inr hq.le).comp_aestronglyMeasurable hf_meas.norm
    refine hdom.mono' hpow_meas (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    calc ‖(f ∘ σ) (p.1 r) - (f ∘ τ) (p.2 r)‖ ^ q
        ≤ ((1 + ε) * ‖σ (p.1 r) - τ (p.2 r)‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (hpt (p.1 r) (p.2 r)).2 hq.le
      _ = (1 + ε) ^ q * ‖σ (p.1 r) - τ (p.2 r)‖ ^ q :=
          Real.mul_rpow (by linarith) (norm_nonneg _)
  rw [surfaceIntegralDist_eq_toReal_surfaceLpDist μ hq hT hint,
    surfaceIntegralDist_eq_toReal_surfaceLpDist μ hq hT hint_f]
  obtain ⟨hlo, hhi⟩ := surfaceLpDist_approx_of_pointwise μ (ENNReal.ofReal q) T f hε0 hε1 hpt
  have hne_top_orig : surfaceLpDist μ (ENNReal.ofReal q) T σ τ ≠ ⊤ := by
    obtain ⟨p₀, hp₀⟩ := hT
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
    have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold surfaceLpDist
    simp only [hq0, hqtop, ↓reduceIte, ENNReal.toReal_ofReal hq.le]
    let g : SurfaceTraversal γ → ℝ≥0∞ := fun p => eLpNorm' (fun r => σ (p.1 r) - τ (p.2 r)) q μ
    refine ne_top_of_le_ne_top ?_ (biInf_le g hp₀)
    dsimp only [g]
    rw [eLpNorm'_eq_lintegral_eNorm, lintegral_eNorm_rpow_eq_ofReal_integral μ hq (hint p₀ hp₀)]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hne_top_f : surfaceLpDist μ (ENNReal.ofReal q) T (f ∘ σ) (f ∘ τ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top_orig) hhi
  constructor
  · have := ENNReal.toReal_mono hne_top_f hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hε1)] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top_orig) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this

/-- **Exchange argument for Hausdorff distance** (`main.tex:169, 210, 215`): if a linear map `f`
preserves all pairwise distances `‖σ(r) - τ(s)‖₂` up to `(1 ± ε)` for two continuous surfaces
`σ, τ : [0, 1]^γ → ℝ^d`, then `f` preserves `Metric.hausdorffDist (Set.range σ) (Set.range τ)`
up to `(1 ± ε)`. -/
theorem hausdorffDist_approx_of_pointwise {d t γ : ℕ}
    {σ τ : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)}
    (hσ : Continuous σ) (hτ : Continuous τ)
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hpt : ∀ r s : Fin γ → unitInterval,
      (1 - ε) * ‖σ r - τ s‖ ≤ ‖f (σ r) - f (τ s)‖ ∧
      ‖f (σ r) - f (τ s)‖ ≤ (1 + ε) * ‖σ r - τ s‖) :
    (1 - ε) * Metric.hausdorffDist (Set.range σ) (Set.range τ) ≤
      Metric.hausdorffDist (Set.range (f ∘ σ)) (Set.range (f ∘ τ)) ∧
    Metric.hausdorffDist (Set.range (f ∘ σ)) (Set.range (f ∘ τ)) ≤
      (1 + ε) * Metric.hausdorffDist (Set.range σ) (Set.range τ) := by
  have hcomp_σ : IsCompact (Set.range σ) := isCompact_range hσ
  have hcomp_τ : IsCompact (Set.range τ) := isCompact_range hτ
  have hcomp_fσ : IsCompact (Set.range (f ∘ σ)) :=
    isCompact_range (f.continuous_of_finiteDimensional.comp hσ)
  have hcomp_fτ : IsCompact (Set.range (f ∘ τ)) :=
    isCompact_range (f.continuous_of_finiteDimensional.comp hτ)
  have hne_σ : (Set.range σ).Nonempty := Set.range_nonempty σ
  have hne_τ : (Set.range τ).Nonempty := Set.range_nonempty τ
  have hne_fσ : (Set.range (f ∘ σ)).Nonempty := Set.range_nonempty (f ∘ σ)
  have hne_fτ : (Set.range (f ∘ τ)).Nonempty := Set.range_nonempty (f ∘ τ)
  have hfin : Metric.hausdorffEDist (Set.range σ) (Set.range τ) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_σ hne_τ
      hcomp_σ.isBounded hcomp_τ.isBounded
  have hfin_f : Metric.hausdorffEDist (Set.range (f ∘ σ)) (Set.range (f ∘ τ)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_fσ hne_fτ
      hcomp_fσ.isBounded hcomp_fτ.isBounded
  have hed : ∀ r s : Fin γ → unitInterval,
      ENNReal.ofReal (1 - ε) * edist (σ r) (τ s) ≤ edist (f (σ r)) (f (τ s)) ∧
      edist (f (σ r)) (f (τ s)) ≤ ENNReal.ofReal (1 + ε) * edist (σ r) (τ s) := by
    intro r s
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hε1), ← ENNReal.ofReal_mul (by linarith)]
    exact ⟨ENNReal.ofReal_le_ofReal (hpt r s).1, ENNReal.ofReal_le_ofReal (hpt r s).2⟩
  -- Prove the `hausdorffEDist` inequalities directly from `iSup` and `infEDist`.
  have hinf_lr : ∀ r : Fin γ → unitInterval,
      ENNReal.ofReal (1 - ε) * Metric.infEDist (σ r) (Set.range τ) ≤
        Metric.infEDist (f (σ r)) (Set.range (f ∘ τ)) ∧
      Metric.infEDist (f (σ r)) (Set.range (f ∘ τ)) ≤
        ENNReal.ofReal (1 + ε) * Metric.infEDist (σ r) (Set.range τ) := by
    intro r
    constructor
    · rw [Metric.le_infEDist]
      rintro _ ⟨s, rfl⟩
      exact (mul_le_mul_of_nonneg_left (Metric.infEDist_le_edist_of_mem (Set.mem_range_self s))
        zero_le).trans (hed r s).1
    · have hpos : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top),
        Metric.le_infEDist]
      rintro _ ⟨s, rfl⟩
      rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact (Metric.infEDist_le_edist_of_mem (Set.mem_range_self s)).trans (hed r s).2
  have hinf_rl : ∀ s : Fin γ → unitInterval,
      ENNReal.ofReal (1 - ε) * Metric.infEDist (τ s) (Set.range σ) ≤
        Metric.infEDist (f (τ s)) (Set.range (f ∘ σ)) ∧
      Metric.infEDist (f (τ s)) (Set.range (f ∘ σ)) ≤
        ENNReal.ofReal (1 + ε) * Metric.infEDist (τ s) (Set.range σ) := by
    intro s
    constructor
    · rw [Metric.le_infEDist]
      rintro _ ⟨r, rfl⟩
      rw [edist_comm (f (τ s))]
      exact (mul_le_mul_of_nonneg_left
        (by rw [edist_comm]; exact Metric.infEDist_le_edist_of_mem (Set.mem_range_self r))
        zero_le).trans (hed r s).1
    · have hpos : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top),
        Metric.le_infEDist]
      rintro _ ⟨r, rfl⟩
      rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
        edist_comm (τ s)]
      have hle : Metric.infEDist (f (τ s)) (Set.range (f ∘ σ)) ≤ edist (f (σ r)) (f (τ s)) := by
        rw [edist_comm]
        exact Metric.infEDist_le_edist_of_mem (Set.mem_range_self r)
      exact hle.trans (hed r s).2
  have hed_lo : ENNReal.ofReal (1 - ε) * Metric.hausdorffEDist (Set.range σ) (Set.range τ) ≤
      Metric.hausdorffEDist (Set.range (f ∘ σ)) (Set.range (f ∘ τ)) := by
    by_cases h1 : 1 - ε = 0
    · simp [h1]
    · have hpos : ENNReal.ofReal (1 - ε) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (sub_nonneg.2 hε1) (Ne.symm h1))).ne'
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)]
      refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
      · rintro _ ⟨r, rfl⟩
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact (hinf_lr r).1.trans (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self r))
      · rintro _ ⟨s, rfl⟩
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact (hinf_rl s).1.trans (by
          rw [Metric.hausdorffEDist_comm]
          exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self s))
  have hed_hi : Metric.hausdorffEDist (Set.range (f ∘ σ)) (Set.range (f ∘ τ)) ≤
      ENNReal.ofReal (1 + ε) * Metric.hausdorffEDist (Set.range σ) (Set.range τ) := by
    refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
    · rintro _ ⟨r, rfl⟩
      exact (hinf_lr r).2.trans
        (mul_le_mul_of_nonneg_left
          (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self r)) zero_le)
    · rintro _ ⟨s, rfl⟩
      exact (hinf_rl s).2.trans
        (mul_le_mul_of_nonneg_left (by
          rw [Metric.hausdorffEDist_comm]
          exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self s)) zero_le)
  rw [Metric.hausdorffDist, Metric.hausdorffDist]
  constructor
  · have := ENNReal.toReal_mono hfin_f hed_lo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hε1)] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hed_hi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this

/-! ### Theorem 1: Dimension reduction for surfaces -/

private theorem log_two_le_one' : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h
    _ = 1 := Real.log_exp 1

private theorem half_le_log_two' : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

private theorem log_nine_le_four' : Real.log 9 ≤ 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h9 : (9 : ℝ) ≤ Real.exp 4 := by
    have : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h2 4
    linarith [show (9 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
  calc Real.log 9 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h9
    _ = 4 := Real.log_exp 4

/-- **Core geometric dimension reduction for piecewise linear surfaces** (Section 4.1,
`main.tex:359-385`): there exists a universal constant `C > 0` such that for all `d, γ, n, m : ℕ`
(`1 ≤ m`), `ε ∈ (0, 1]`, `δ ∈ (0, 1]`, there exist `t ≤ C ε⁻² (γ + log(mn / δ))` and an oblivious
distribution `D` over linear maps `f : ℝ^d →ₗ[ℝ] ℝ^t` such that for any `n` `γ`-dimensional
piecewise linear surfaces `σ₁, …, σ_n` with `m` pieces, with probability at least `1 - δ`,
`(1 - ε) ‖σ_i(r) - σ_j(s)‖₂ ≤ ‖f(σ_i(r)) - f(σ_j(s))‖₂ ≤ (1 + ε) ‖σ_i(r) - σ_j(s)‖₂`
holds simultaneously for all `i < j` and all `r, s ∈ [0, 1]^γ`. -/
theorem dimRed_surfaces_pointwise :
    ∃ C : ℝ, 0 < C ∧ ∀ (d γ n m : ℕ) {ε δ : ℝ},
      1 ≤ m → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) ∧
        ∀ (σ : Fin n → PiecewiseLinearSurface d γ m),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {f | ∀ i j : Fin n, i < j →
              ∀ r s : Fin γ → unitInterval,
                (1 - ε) * ‖(σ i).toFun r - (σ j).toFun s‖ ≤
                  ‖f ((σ i).toFun r) - f ((σ j).toFun s)‖ ∧
                ‖f ((σ i).toFun r) - f ((σ j).toFun s)‖ ≤
                  (1 + ε) * ‖(σ i).toFun r - (σ j).toFun s‖} := by
  refine ⟨482, by norm_num, fun d γ n m {ε δ} hm1 hε0 hε1 hδ0 hδ1 => ?_⟩
  by_cases hn : n ≤ 1
  · refine ⟨0, rademacherLinPMF 0 d, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log ((m * n : ℝ) / δ) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn1 : n = 1 := by omega
          subst hn1
          apply Real.log_nonneg
          rw [one_le_div hδ0]
          have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          push_cast
          linarith
      have h1 : (0 : ℝ) ≤ 482 * ε⁻¹ ^ 2 := by positivity
      have h2 : (0 : ℝ) ≤ (γ : ℝ) + Real.log ((m * n : ℝ) / δ) := by
        linarith [Nat.cast_nonneg (α := ℝ) γ]
      simpa using mul_nonneg h1 h2
    · intro σ
      have huniv :
          {f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) |
            ∀ i j : Fin n, i < j →
              ∀ r s : Fin γ → unitInterval,
                (1 - ε) * ‖(σ i).toFun r - (σ j).toFun s‖ ≤
                  ‖f ((σ i).toFun r) - f ((σ j).toFun s)‖ ∧
                ‖f ((σ i).toFun r) - f ((σ j).toFun s)‖ ≤
                  (1 + ε) * ‖(σ i).toFun r - (σ j).toFun s‖} = Set.univ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro i j hij
        omega
      rw [huniv]
      have h1 : (rademacherLinPMF 0 d).toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
        exact (rademacherLinPMF 0 d).tsum_coe
      rw [h1]
      exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmn_ge2 : (2 : ℝ) ≤ (m * n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log ((m * n : ℝ) / δ) :=
      half_le_log_two'.trans (Real.log_le_log zero_lt_two hmn_ge2)
    have hlog_pos : 0 < Real.log ((m * n : ℝ) / δ) := by linarith
    set t : ℕ := ⌈480 * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ))⌉₊
    refine ⟨t, rademacherLinPMF t d, ?_, ?_⟩
    · have ht_lt : (t : ℝ) < 480 * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hinv : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
        have : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
        nlinarith
      have hsum_ge : (1 / 2 : ℝ) ≤ (γ : ℝ) + Real.log ((m * n : ℝ) / δ) := by
        linarith [Nat.cast_nonneg (α := ℝ) γ]
      have hunit : (1 : ℝ) ≤ 2 * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) := by nlinarith
      linarith
    · intro σ
      let ι := {p : Fin n × Fin n // p.1 < p.2} × Fin m × Fin m
      let W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        fun q => piecePairSubspace (σ q.1.1.1) (σ q.1.1.2) q.2.1 q.2.2
      have hdim : ∀ q : ι, Module.finrank ℝ (W q) ≤ 2 * (γ + 1) :=
        fun q => finrank_piecePairSubspace_le (σ q.1.1.1) (σ q.1.1.2) q.2.1 q.2.2
      have hcard_le : (Fintype.card ι : ℝ) ≤ (m * n : ℝ) ^ 2 := by
        have hnat : Fintype.card ι ≤ n * n * m * m := by
          have hsub : Fintype.card {p : Fin n × Fin n // p.1 < p.2} ≤
              Fintype.card (Fin n × Fin n) :=
            Fintype.card_subtype_le _
          simp only [ι, Fintype.card_prod, Fintype.card_fin] at hsub ⊢
          calc Fintype.card {p : Fin n × Fin n // p.1 < p.2} * (m * m)
              ≤ (n * n) * (m * m) := Nat.mul_le_mul_right _ hsub
            _ = n * n * m * m := by ring
        have hcast : (Fintype.card ι : ℝ) ≤ ((n * n * m * m : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have ht_ge : 480 * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) ≤ (t : ℝ) := Nat.le_ceil _
      have hexp_cond : 2 * (Fintype.card ι : ℝ) * (9 : ℝ) ^ (2 * (γ + 1)) *
          Real.exp (-(t : ℝ) * ε ^ 2 / 24) ≤ δ := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le zero_le_two)
            (by positivity)) (Real.exp_pos _).le) ?_
        have hmn_pos : (0 : ℝ) < (m * n : ℝ) := by nlinarith
        rw [← Real.log_le_log_iff (by positivity) hδ0]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul two_ne_zero (by positivity),
          Real.log_pow, Real.log_pow, Real.log_exp]
        have h9 : ((2 * (γ + 1) : ℕ) : ℝ) * Real.log 9 ≤ 8 * γ + 8 := by
          push_cast
          linarith [mul_le_mul_of_nonneg_left log_nine_le_four'
            (by positivity : (0 : ℝ) ≤ 2 * (γ + 1))]
        have hlog_mn : Real.log ((m * n : ℝ) / δ) = Real.log (m * n : ℝ) - Real.log δ :=
          Real.log_div hmn_pos.ne' hδ0.ne'
        have hneg_log_δ : 0 ≤ -Real.log δ := by
          linarith [Real.log_nonpos hδ0.le hδ1]
        have hteps : 20 * (γ + Real.log ((m * n : ℝ) / δ)) ≤ (t : ℝ) * ε ^ 2 / 24 := by
          have hmul := mul_le_mul_of_nonneg_right ht_ge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 24)
          have hsimp : 480 * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) * (ε ^ 2 / 24) =
              20 * (γ + Real.log ((m * n : ℝ) / δ)) := by
            field_simp [hε0.ne']
            ring
          linarith
        linarith [log_two_le_one', hlog_ge_half]
      have hprob := prob_rademacherLinPMF_subspaceFamily W hdim hε0 hε1 hexp_cond
      refine hprob.trans (MeasureTheory.OuterMeasure.mono _ fun f hf i j hij r s => ?_)
      obtain ⟨a, b, hmem⟩ := surface_sub_mem_piecePairSubspace (σ i) (σ j) r s
      have hpres := hf ⟨⟨(i, j), hij⟩, a, b⟩ ((σ i).toFun r - (σ j).toFun s) hmem
      rwa [map_sub] at hpres

/-- **Theorem 1 (`eLpNorm` form, Sections 1.1 & 4.1, `main.tex:157-167, 357-405`)**:
There exists a universal constant `C > 0` such that for all `d, γ, n, m : ℕ` (`1 ≤ m`),
`ε ∈ (0, 1]`, `δ ∈ (0, 1]`, there exist a target dimension `t ≤ C ε⁻² (γ + log(mn / δ))` and
an oblivious distribution `D` over linear maps `f : ℝ^d →ₗ[ℝ] ℝ^t` such that for any `n`
`γ`-dimensional piecewise linear surfaces `σ₁, …, σ_n` with `m` pieces, ANY measure `μ` on
`[0, 1]^γ` (continuous or counting), ANY exponent `q : ℝ≥0∞` (including `q = ∞` for Fréchet
distance and `q = 1` for DTW), and ANY set `T` of admissible traversals, with probability at
least `1 - δ`,
`ENNReal.ofReal (1 - ε) * d(σ_i, σ_j) ≤ d(f(σ_i), f(σ_j)) ≤ ENNReal.ofReal (1 + ε) * d(σ_i, σ_j)`
holds for all `i < j`. -/
theorem dimRed_surfaces_eLpNorm :
    ∃ C : ℝ, 0 < C ∧ ∀ (d γ n m : ℕ) {ε δ : ℝ},
      1 ≤ m → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) ∧
        ∀ (σ : Fin n → PiecewiseLinearSurface d γ m)
          (μ : Measure (Fin γ → unitInterval)) (q : ℝ≥0∞) (T : Set (SurfaceTraversal γ)),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {f | ∀ i j : Fin n, i < j →
              ENNReal.ofReal (1 - ε) * surfaceLpDist μ q T (σ i).toFun (σ j).toFun ≤
                surfaceLpDist μ q T ((σ i).map f).toFun ((σ j).map f).toFun ∧
              surfaceLpDist μ q T ((σ i).map f).toFun ((σ j).map f).toFun ≤
                ENNReal.ofReal (1 + ε) * surfaceLpDist μ q T (σ i).toFun (σ j).toFun} := by
  obtain ⟨C, hCpos, hpt⟩ := dimRed_surfaces_pointwise
  refine ⟨C, hCpos, fun d γ n m {ε δ} hm1 hε0 hε1 hδ0 hδ1 => ?_⟩
  obtain ⟨t, D, ht, hD⟩ := hpt d γ n m hm1 hε0 hε1 hδ0 hδ1
  refine ⟨t, D, ht, fun σ μ q T => ?_⟩
  refine (hD σ).trans (MeasureTheory.OuterMeasure.mono _ fun f hf i j hij => ?_)
  simpa only [PiecewiseLinearSurface.map_toFun_eq_comp] using
    surfaceLpDist_approx_of_pointwise μ q T f hε0.le hε1 (hf i j hij)

/-- **Theorem 1 (Bochner-integral form, Sections 1.1 & 4.1, `main.tex:157-167`)**:
Literal `ℝ`-valued form of Theorem 1 for finite `q > 0`, nonempty admissible traversal set `T`,
and integrable traversal pairs. -/
theorem dimRed_surfaces_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ (d γ n m : ℕ) {ε δ : ℝ},
      1 ≤ m → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) ∧
        ∀ (σ : Fin n → PiecewiseLinearSurface d γ m)
          (μ : Measure (Fin γ → unitInterval)) {q : ℝ}, 0 < q →
          ∀ {T : Set (SurfaceTraversal γ)}, T.Nonempty →
          (∀ i j : Fin n, i < j → ∀ p ∈ T,
            Integrable (fun r => ‖(σ i).toFun (p.1 r) - (σ j).toFun (p.2 r)‖ ^ q) μ) →
          (∀ i j : Fin n, i < j → ∀ p ∈ T,
            AEStronglyMeasurable (fun r => (σ i).toFun (p.1 r) - (σ j).toFun (p.2 r)) μ) →
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {f | ∀ i j : Fin n, i < j →
              (1 - ε) * surfaceIntegralDist μ q T (σ i).toFun (σ j).toFun ≤
                surfaceIntegralDist μ q T ((σ i).map f).toFun ((σ j).map f).toFun ∧
              surfaceIntegralDist μ q T ((σ i).map f).toFun ((σ j).map f).toFun ≤
                (1 + ε) * surfaceIntegralDist μ q T (σ i).toFun (σ j).toFun} := by
  obtain ⟨C, hCpos, hpt⟩ := dimRed_surfaces_pointwise
  refine ⟨C, hCpos, fun d γ n m {ε δ} hm1 hε0 hε1 hδ0 hδ1 => ?_⟩
  obtain ⟨t, D, ht, hD⟩ := hpt d γ n m hm1 hε0 hε1 hδ0 hδ1
  refine ⟨t, D, ht, fun σ μ {q} hq {T} hT hint hmeas => ?_⟩
  refine (hD σ).trans (MeasureTheory.OuterMeasure.mono _ fun f hf i j hij => ?_)
  simpa only [PiecewiseLinearSurface.map_toFun_eq_comp] using
    surfaceIntegralDist_approx_of_pointwise μ hq hT f hε0.le hε1
      (hint i j hij) (hmeas i j hij) (hf i j hij)

/-- **Hausdorff distance extension** (`main.tex:169, 210, 215`): the same oblivious random
projection with `t ≤ C ε⁻² (γ + log(mn / δ))` preserves `Metric.hausdorffDist` between images of
`n` `γ`-dimensional piecewise linear surfaces with `m` pieces up to `(1 ± ε)`. -/
theorem dimRed_surfaces_hausdorff :
    ∃ C : ℝ, 0 < C ∧ ∀ (d γ n m : ℕ) {ε δ : ℝ},
      1 ≤ m → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ (t : ℕ) (D : PMF (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))),
        (t : ℝ) ≤ C * ε⁻¹ ^ 2 * (γ + Real.log ((m * n : ℝ) / δ)) ∧
        ∀ (σ : Fin n → PiecewiseLinearSurface d γ m),
          ENNReal.ofReal (1 - δ) ≤
            D.toOuterMeasure {f | ∀ i j : Fin n, i < j →
              (1 - ε) * Metric.hausdorffDist (Set.range (σ i).toFun) (Set.range (σ j).toFun) ≤
                Metric.hausdorffDist (Set.range ((σ i).map f).toFun)
                  (Set.range ((σ j).map f).toFun) ∧
              Metric.hausdorffDist (Set.range ((σ i).map f).toFun)
                  (Set.range ((σ j).map f).toFun) ≤
                (1 + ε) * Metric.hausdorffDist (Set.range (σ i).toFun)
                  (Set.range (σ j).toFun)} := by
  obtain ⟨C, hCpos, hpt⟩ := dimRed_surfaces_pointwise
  refine ⟨C, hCpos, fun d γ n m {ε δ} hm1 hε0 hε1 hδ0 hδ1 => ?_⟩
  obtain ⟨t, D, ht, hD⟩ := hpt d γ n m hm1 hε0 hε1 hδ0 hδ1
  refine ⟨t, D, ht, fun σ => ?_⟩
  refine (hD σ).trans (MeasureTheory.OuterMeasure.mono _ fun f hf i j hij => ?_)
  simpa only [PiecewiseLinearSurface.map_toFun_eq_comp] using
    hausdorffDist_approx_of_pointwise (σ i).continuous_toFun (σ j).continuous_toFun
      f hε0.le hε1 (hf i j hij)

end Papers.arxiv_2607_03112
