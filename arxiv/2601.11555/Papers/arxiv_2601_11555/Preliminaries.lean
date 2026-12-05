module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Triloki Nath, Manohar Choudhary, Ram K.
   Pandey, "A Generalized $(k,m)$ Heron Problem:Optimality Conditions and Algorithm",
   arXiv:2601.11555, https://arxiv.org/abs/2601.11555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.Conic.DistanceProjection
import PaperLib.Optimization.VariationalAnalysis.MinimalTime
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convex Analysis Preliminaries for the Generalized $(k,m)$ Heron Problem

Formalization of the Section 2 convex analysis and subdifferential calculus preliminaries from
Triloki Nath, Manohar Choudhary, and Ram K. Pandey, "A Generalized $(k,m)$ Heron Problem:
Optimality Conditions and Algorithm" (`arXiv:2601.11555v1`), under standard Lean axioms, built
upon `Mathlib`, `TauCeti`, and `PaperLib` Hilbert-space optimization primitives:

1. **Effective domain, convexity, distance, metric projection, normal cone products, and indicator
   subdifferential**: `setOf_lt_top_eq_ne_top`, `convex_setOf_lt_top_of_epigraph`,
   `convexOn_toReal_of_convex_epigraph`, `convexOn_toReal_iff_ereal_ineq`,
   `strictConvexOn_toReal_iff_ereal_ineq`, `lipschitzWith_one_infDist`,
   `isMinOn_of_isLocalMinOn_convexOn`, `convexOn_iff_convex_epigraph`,
   `norm_sub_metricProj_eq_infDist`, `existsUnique_norm_sub_eq_infDist`, `metricProj_singleton`,
   `convexOn_infDist`, `normalCone_prodLp_iff`, `normalCone_prodLp_eq`,
   `erealSubdifferential_erealIndicator_eq_normalCone`, and
   `mem_erealSubdifferential_erealIndicator_of_mem`.
2. **Subdifferential of the distance function**: `hilbertSubdiff_infDist_of_notMem`,
   `hilbertSubdiff_infDist_of_mem`, `hilbertSubdiff_infDist`, `hilbertSubdiff_infDist_singleton`,
   `hilbertSubdiff_norm_sub`, and `hilbertSubdiff_norm_sub_self`.
3. **Affine composition rule**: `hilbertSubdiff_comp_affine_of_continuousAt`,
   `hilbertSubdiff_comp_affine`, `hilbertSubdiff_comp_affine_of_finiteDimensional`, and
   `hilbertSubdiff_comp_affine_finiteDimensional`.
4. **Partial subdifferentials, Cartesian product rule, and pairwise distance**: `partialFun`,
   `hilbertSubdiff_partialFun_eq`, `mem_hilbertSubdiff_partialFun_of_mem`,
   `hilbertSubdiff_subset_productSet_partialFun`,
   `hilbertSubdiff_ssubset_productSet_partialFun_witness`,
   `hilbertSubdiff_eq_singleton_of_hasGradientAt`,
   `hilbertSubdiff_eq_singleton_pi_of_hasGradientAt`, `hasGradientAt_norm_sub`, and
   `hilbertSubdiff_pairDist`.
5. **Moreau–Rockafellar finite sum rule**: `erealSubdifferential_sum_eq`,
   `erealSubdifferential_sum_eq_of_continuousAt`, `mem_erealSubdifferential_sum_iff`,
   `hilbertSubdiff_sum_eq`, `hilbertSubdiff_sum_eq_of_continuous`,
   `hilbertSubdiff_sum_eq_finiteDimensional`, and `mem_hilbertSubdiff_sum_iff`.

## Main declarations

- Effective domain and convexity: `setOf_lt_top_eq_ne_top`, `convex_setOf_lt_top_of_epigraph`,
  `convexOn_toReal_of_convex_epigraph`, `convexOn_toReal_iff_ereal_ineq`,
  `strictConvexOn_toReal_iff_ereal_ineq`, `convexOn_iff_convex_epigraph`,
  `isMinOn_of_isLocalMinOn_convexOn`.
- Distance, projection, normal cone product, and indicator subdifferential:
  `lipschitzWith_one_infDist`, `convexOn_infDist`, `norm_sub_metricProj_eq_infDist`,
  `existsUnique_norm_sub_eq_infDist`, `metricProj_singleton`, `normalCone_prodLp_iff`,
  `normalCone_prodLp_eq`, `erealSubdifferential_erealIndicator_eq_normalCone`,
  `mem_erealSubdifferential_erealIndicator_of_mem`.
- Distance subdifferential: `hilbertSubdiff_infDist_of_notMem`, `hilbertSubdiff_infDist_of_mem`,
  `hilbertSubdiff_infDist`, `hilbertSubdiff_infDist_singleton`, `hilbertSubdiff_norm_sub`,
  `hilbertSubdiff_norm_sub_self`.
- Affine composition and partial subdifferentials: `hilbertSubdiff_comp_affine_of_continuousAt`,
  `hilbertSubdiff_comp_affine`, `hilbertSubdiff_comp_affine_of_finiteDimensional`,
  `hilbertSubdiff_comp_affine_finiteDimensional`, `partialFun`, `hilbertSubdiff_partialFun_eq`,
  `hilbertSubdiff_subset_productSet_partialFun`,
  `hilbertSubdiff_ssubset_productSet_partialFun_witness`,
  `hilbertSubdiff_eq_singleton_pi_of_hasGradientAt`, `hilbertSubdiff_pairDist`.
- Moreau–Rockafellar sum rule: `erealSubdifferential_sum_eq`,
  `erealSubdifferential_sum_eq_of_continuousAt`, `mem_erealSubdifferential_sum_iff`,
  `hilbertSubdiff_sum_eq`, `hilbertSubdiff_sum_eq_of_continuous`,
  `hilbertSubdiff_sum_eq_finiteDimensional`, `mem_hilbertSubdiff_sum_iff`.

## Source correspondence

Corresponds to Section 2 (`sec:preliminaries`) of `km-Heron-Manuscript-upload.tex`:
- Effective domain, convexity, strict convexity, and epigraph characterization (Section 2
  definitions): `setOf_lt_top_eq_ne_top`, `convex_setOf_lt_top_of_epigraph`,
  `convexOn_toReal_of_convex_epigraph`, `convexOn_toReal_iff_ereal_ineq`,
  `strictConvexOn_toReal_iff_ereal_ineq`, `convexOn_iff_convex_epigraph`,
  `isMinOn_of_isLocalMinOn_convexOn`.
- Distance function and metric projection uniqueness (Section 2 definitions):
  `lipschitzWith_one_infDist`, `convexOn_infDist`, `norm_sub_metricProj_eq_infDist`,
  `existsUnique_norm_sub_eq_infDist`, `metricProj_singleton`.
- `Normalcone_Product`: `normalCone_prodLp_iff`, `normalCone_prodLp_eq`.
- `eq:indicator-subgrad`: `erealSubdifferential_erealIndicator_eq_normalCone`,
  `mem_erealSubdifferential_erealIndicator_of_mem`.
- `subgradientformula` and `subgradientformula_forsingleton`: `hilbertSubdiff_infDist_of_notMem`,
  `hilbertSubdiff_infDist_of_mem`, `hilbertSubdiff_infDist`, `hilbertSubdiff_infDist_singleton`,
  `hilbertSubdiff_norm_sub`.
- `affinetheorem`: `hilbertSubdiff_comp_affine_of_continuousAt`, `hilbertSubdiff_comp_affine`,
  `hilbertSubdiff_comp_affine_of_finiteDimensional`,
  `hilbertSubdiff_comp_affine_finiteDimensional`.
- `subset_inclusion`, `remark:subgradient_equality`, `sub_cartessian`, and `ex:subdiff_distance`:
  `partialFun`, `hilbertSubdiff_partialFun_eq`, `hilbertSubdiff_subset_productSet_partialFun`,
  `hilbertSubdiff_ssubset_productSet_partialFun_witness`,
  `hilbertSubdiff_eq_singleton_pi_of_hasGradientAt`, `hilbertSubdiff_pairDist`.
- `sumofsubgradient`: `erealSubdifferential_sum_eq`,
  `erealSubdifferential_sum_eq_of_continuousAt`, `hilbertSubdiff_sum_eq`,
  `hilbertSubdiff_sum_eq_of_continuous`, `hilbertSubdiff_sum_eq_finiteDimensional`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11555

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

/-! ### 1. Effective domain, convexity, distance, projection, and indicator subdifferential -/

section EffectiveDomainAndConvexity

/-- For an extended-real function `f : H → EReal`, the effective domain `{x : H | f x < ⊤}`
coincides with `{x : H | f x ≠ ⊤}`. -/
theorem setOf_lt_top_eq_ne_top {H : Type*} (f : H → EReal) :
    {x : H | f x < ⊤} = {x : H | f x ≠ ⊤} :=
  Set.ext fun x ↦ lt_top_iff_ne_top (a := f x)

/-- If the epigraph `{p : H × ℝ | f p.1 ≤ (p.2 : EReal)}` of `f : H → EReal` is convex, then its
effective domain `{x : H | f x < ⊤}` is convex. -/
theorem convex_setOf_lt_top_of_epigraph {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) : Convex ℝ {x : H | f x < ⊤} := by
  rw [setOf_lt_top_eq_ne_top]
  exact TauCeti.convex_setOf_ne_top hf

/-- If `f : H → EReal` never takes the value `⊥` and has convex epigraph, then
`fun x ↦ (f x).toReal` is convex on the effective domain `{x : H | f x < ⊤}`. -/
theorem convexOn_toReal_of_convex_epigraph {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, f x ≠ ⊥) :
    ConvexOn ℝ {x : H | f x < ⊤} (fun x ↦ (f x).toReal) := by
  rw [setOf_lt_top_eq_ne_top]
  exact TauCeti.convexOn_toReal hf hbot

/-- For `f : H → EReal` never taking the value `⊥`, convexity of `fun x ↦ (f x).toReal` on the
effective domain `{x : H | f x < ⊤}` is equivalent to convexity of `{x : H | f x < ⊤}` together
with the extended-real convexity inequality on `{x : H | f x < ⊤}`. -/
theorem convexOn_toReal_iff_ereal_ineq {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    ConvexOn ℝ {x : H | f x < ⊤} (fun x ↦ (f x).toReal) ↔
      Convex ℝ {x : H | f x < ⊤} ∧
        ∀ ⦃x y : H⦄, f x < ⊤ → f y < ⊤ → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
  constructor
  · rintro ⟨hdom, hineq⟩
    refine ⟨hdom, fun x y hx hy a b ha hb hab ↦ ?_⟩
    have hcomb : f (a • x + b • y) < ⊤ := hdom hx hy ha hb hab
    have hreal := hineq hx hy ha hb hab
    simp only [smul_eq_mul] at hreal
    rw [← EReal.coe_toReal hcomb.ne (hbot _), ← EReal.coe_toReal hx.ne (hbot x),
      ← EReal.coe_toReal hy.ne (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hreal
  · rintro ⟨hdom, hineq⟩
    refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb : f (a • x + b • y) < ⊤ := hdom hx hy ha hb hab
    have hle := hineq hx hy ha hb hab
    rw [← EReal.coe_toReal hcomb.ne (hbot _), ← EReal.coe_toReal hx.ne (hbot x),
      ← EReal.coe_toReal hy.ne (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    simpa [smul_eq_mul] using hle

/-- For `f : H → EReal` never taking the value `⊥`, strict convexity of `fun x ↦ (f x).toReal` on
the effective domain `{x : H | f x < ⊤}` is equivalent to convexity of `{x : H | f x < ⊤}` together
with the strict extended-real convexity inequality on `{x : H | f x < ⊤}`. -/
theorem strictConvexOn_toReal_iff_ereal_ineq {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    StrictConvexOn ℝ {x : H | f x < ⊤} (fun x ↦ (f x).toReal) ↔
      Convex ℝ {x : H | f x < ⊤} ∧
        ∀ ⦃x y : H⦄, f x < ⊤ → f y < ⊤ → x ≠ y → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < (a : EReal) * f x + (b : EReal) * f y := by
  constructor
  · rintro ⟨hdom, hineq⟩
    refine ⟨hdom, fun x y hx hy hne a b ha hb hab ↦ ?_⟩
    have hcomb : f (a • x + b • y) < ⊤ := hdom hx hy ha.le hb.le hab
    have hreal := hineq hx hy hne ha hb hab
    simp only [smul_eq_mul] at hreal
    rw [← EReal.coe_toReal hcomb.ne (hbot _), ← EReal.coe_toReal hx.ne (hbot x),
      ← EReal.coe_toReal hy.ne (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    exact hreal
  · rintro ⟨hdom, hineq⟩
    refine ⟨hdom, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
    have hcomb : f (a • x + b • y) < ⊤ := hdom hx hy ha.le hb.le hab
    have hlt := hineq hx hy hne ha hb hab
    rw [← EReal.coe_toReal hcomb.ne (hbot _), ← EReal.coe_toReal hx.ne (hbot x),
      ← EReal.coe_toReal hy.ne (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_lt_coe_iff] at hlt
    simpa [smul_eq_mul] using hlt

end EffectiveDomainAndConvexity

section DistanceAndProjection

/-- For any set `C`, the distance function `x ↦ Metric.infDist x C` is `1`-Lipschitz
continuous. -/
theorem lipschitzWith_one_infDist {H : Type*} [NormedAddCommGroup H] (C : Set H) :
    LipschitzWith 1 (fun x : H ↦ Metric.infDist x C) :=
  Metric.lipschitz_infDist_pt C

/-- Every local minimum of a convex function on a convex set is a global minimum. -/
theorem isMinOn_of_isLocalMinOn_convexOn {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [Module ℝ H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] {C : Set H} {f : H → ℝ}
    (hf : ConvexOn ℝ C f) {x : H} (hx : x ∈ C) (hloc : IsLocalMinOn f C x) : IsMinOn f C x :=
  IsMinOn.of_isLocalMinOn_of_convexOn hx hloc hf

/-- A real-valued function on `H` is convex on `Set.univ` if and only if its epigraph
`{p : H × ℝ | f p.1 ≤ p.2}` is convex. -/
theorem convexOn_iff_convex_epigraph {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ} :
    ConvexOn ℝ Set.univ f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
  have heq : {p : H × ℝ | p.1 ∈ (Set.univ : Set H) ∧ f p.1 ≤ p.2} =
      {p : H × ℝ | f p.1 ≤ p.2} := by
    ext p
    simp
  rw [← heq]
  exact _root_.convexOn_iff_convex_epigraph

/-- For a nonempty convex set `C`, the distance function `x ↦ Metric.infDist x C` is convex on
`Set.univ`. -/
theorem convexOn_infDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hne : C.Nonempty) (hconv : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun x : H ↦ Metric.infDist x C) := by
  have hF : VariationalAnalysis.IsAdmissibleDynamics (Metric.closedBall (0 : H) 1) :=
    ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall, convex_closedBall 0 1,
      by rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩
  have heq : (fun x : H ↦ Metric.infDist x C) =
      VariationalAnalysis.minimalTime (Metric.closedBall (0 : H) 1) C :=
    funext fun x ↦ (VariationalAnalysis.minimalTime_closedBall_one_eq_infDist C x).symm
  rw [heq]
  exact VariationalAnalysis.convexOn_minimalTime hF hne hconv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a nonempty closed convex set `C`,
`‖x - Optimization.metricProj C x‖ = Metric.infDist x C`. -/
theorem norm_sub_metricProj_eq_infDist {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ‖x - Optimization.metricProj C x‖ = Metric.infDist x C :=
  Optimization.norm_sub_metricProj_eq_infDist hne hclosed hconv x

/-- On a nonempty closed convex set `C` in a real Hilbert space, there is a unique point `y ∈ C`
attaining `‖x - y‖ = Metric.infDist x C`, witnessed by `Optimization.metricProj C x`. -/
theorem existsUnique_norm_sub_eq_infDist {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ∃! y : H, y ∈ C ∧ ‖x - y‖ = Metric.infDist x C := by
  set p : H := Optimization.metricProj C x
  refine ⟨p, ⟨Optimization.metricProj_mem hne hclosed hconv x,
    norm_sub_metricProj_eq_infDist hne hclosed hconv x⟩, ?_⟩
  rintro y ⟨hy, hdist⟩
  have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy
  have hnorm : ‖x - y‖ = ‖x - p‖ :=
    hdist.trans (norm_sub_metricProj_eq_infDist hne hclosed hconv x).symm
  have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
  have hsq_zero : ‖y - p‖ ^ 2 = 0 := by
    rw [hnorm] at hsq
    nlinarith [sq_nonneg ‖y - p‖]
  exact sub_eq_zero.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 hsq_zero

/-- The metric projection onto a singleton `{y}` is constantly `y`. -/
@[simp, grind =]
theorem metricProj_singleton (y x : H) : Optimization.metricProj ({y} : Set H) x = y :=
  Set.mem_singleton_iff.1 <|
    Optimization.metricProj_mem (Set.singleton_nonempty y) isClosed_singleton (convex_singleton y) x

end DistanceAndProjection

section ProductNormalConeAndIndicator

/-- Normal cone of a `WithLp 2` Cartesian product splits coordinatewise
(`Normalcone_Product`). -/
theorem normalCone_prodLp_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (C₁ : Set H₁) (C₂ : Set H₂) (a v : WithLp 2 (H₁ × H₂)) :
    v ∈ Optimization.normalCone {p : WithLp 2 (H₁ × H₂) | p.fst ∈ C₁ ∧ p.snd ∈ C₂} a ↔
      v.fst ∈ Optimization.normalCone C₁ a.fst ∧ v.snd ∈ Optimization.normalCone C₂ a.snd := by
  simp only [Optimization.mem_normalCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨ha₁, ha₂⟩, h⟩
    refine ⟨⟨ha₁, fun y₁ hy₁ ↦ ?_⟩, ⟨ha₂, fun y₂ hy₂ ↦ ?_⟩⟩
    · have hle := h (WithLp.toLp 2 (y₁, a.snd)) ⟨hy₁, ha₂⟩
      simpa [WithLp.prod_inner_apply] using hle
    · have hle := h (WithLp.toLp 2 (a.fst, y₂)) ⟨ha₁, hy₂⟩
      simpa [WithLp.prod_inner_apply] using hle
  · rintro ⟨⟨ha₁, h₁⟩, ⟨ha₂, h₂⟩⟩
    refine ⟨⟨ha₁, ha₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    rw [WithLp.prod_inner_apply]
    exact add_nonpos (h₁ y.fst hy₁) (h₂ y.snd hy₂)

/-- Set-product form of the normal cone product identity on `WithLp 2 (H₁ × H₂)`
(`Normalcone_Product`). -/
theorem normalCone_prodLp_eq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (C₁ : Set H₁) (C₂ : Set H₂) (a₁ : H₁) (a₂ : H₂) :
    WithLp.equiv 2 (H₁ × H₂) ''
        Optimization.normalCone {p : WithLp 2 (H₁ × H₂) | p.fst ∈ C₁ ∧ p.snd ∈ C₂}
          (WithLp.toLp 2 (a₁, a₂)) =
      Optimization.normalCone C₁ a₁ ×ˢ Optimization.normalCone C₂ a₂ := by
  ext ⟨v₁, v₂⟩
  simp only [Set.mem_image, Set.mem_prod, normalCone_prodLp_iff]
  constructor
  · rintro ⟨v, ⟨hv₁, hv₂⟩, hveq⟩
    have hv₁_eq : v.fst = v₁ := congrArg Prod.fst hveq
    have hv₂_eq : v.snd = v₂ := congrArg Prod.snd hveq
    exact ⟨hv₁_eq ▸ hv₁, hv₂_eq ▸ hv₂⟩
  · rintro ⟨hv₁, hv₂⟩
    exact ⟨WithLp.toLp 2 (v₁, v₂), ⟨hv₁, hv₂⟩, rfl⟩

/-- The extended-real subdifferential of the indicator function `Optimization.erealIndicator C` at
`x` (in particular, at any `x ∈ C`) equals `Optimization.normalCone C x`. -/
theorem erealSubdifferential_erealIndicator_eq_normalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (C : Set H) (x : H) :
    Optimization.erealSubdifferential (Optimization.erealIndicator C) x =
      Optimization.normalCone C x :=
  Optimization.erealSubdifferential_erealIndicator_eq_normalCone C x

/-- Explicit inner-product characterization of `Optimization.erealSubdifferential` of
`Optimization.erealIndicator C` at `x ∈ C`. -/
theorem mem_erealSubdifferential_erealIndicator_of_mem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} {x v : H} (hx : x ∈ C) :
    v ∈ Optimization.erealSubdifferential (Optimization.erealIndicator C) x ↔
      ∀ y ∈ C, ⟪v, y - x⟫_ℝ ≤ 0 := by
  rw [erealSubdifferential_erealIndicator_eq_normalCone C x, Optimization.mem_normalCone_iff,
    and_iff_right hx]

end ProductNormalConeAndIndicator

/-! ### 2. Subdifferential of the distance function -/

section DistanceSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Outside a nonempty closed convex set `C`, the subdifferential of `Metric.infDist · C` at `x` is
the singleton `{‖x - proj_C x‖⁻¹ • (x - proj_C x)}`. -/
theorem hilbertSubdiff_infDist_of_notMem {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x : H} (hx : x ∉ C) :
    Optimization.hilbertSubdiff (fun z ↦ Metric.infDist z C) x =
      {((‖x - Optimization.metricProj C x‖)⁻¹) • (x - Optimization.metricProj C x)} := by
  set p : H := Optimization.metricProj C x
  set d : ℝ := ‖x - p‖
  set g : H := d⁻¹ • (x - p)
  have hp : p ∈ C := Optimization.metricProj_mem hne hclosed hconv x
  have hxp : x - p ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ hp)
  have hd_pos : 0 < d := norm_pos_iff.2 hxp
  have hd_eq : Metric.infDist x C = d := (norm_sub_metricProj_eq_infDist hne hclosed hconv x).symm
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hg_inner : ⟪g, x - p⟫_ℝ = d := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hd_pos.ne', one_mul]
  ext v
  rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have hp_ineq : d ≤ ⟪v, x - p⟫_ℝ := by
      have hv_p := hv p
      rw [hd_eq, Metric.infDist_zero_of_mem hp, ← neg_sub x p, inner_neg_right] at hv_p
      linarith
    have hv_norm : ‖v‖ ≤ 1 := by
      have hv_step := hv (x + v)
      have hlip := (lipschitzWith_one_infDist C).dist_le_mul (x + v) x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, hd_eq] at hlip
      rw [hd_eq, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hv_step
      have hle_sq : ‖v‖ ^ 2 ≤ ‖v‖ := by linarith [(le_abs_self _).trans hlip]
      rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
      · linarith
      · exact le_of_mul_le_mul_right (by simpa [sq] using hle_sq) hpos
    have hv_g : 1 ≤ ⟪v, g⟫_ℝ := by
      rw [real_inner_smul_right]
      calc (1 : ℝ) = d⁻¹ * d := (inv_mul_cancel₀ hd_pos.ne').symm
        _ ≤ d⁻¹ * ⟪v, x - p⟫_ℝ := mul_le_mul_of_nonneg_left hp_ineq (inv_nonneg.2 hd_pos.le)
    have hdiff_sq : ‖v - g‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hg_norm, one_pow]
      nlinarith [mul_le_mul hv_norm hv_norm (norm_nonneg v) zero_le_one]
    exact sub_eq_zero.1 <| norm_eq_zero.1 <|
      le_antisymm (by nlinarith [sq_nonneg ‖v - g‖]) (norm_nonneg (v - g))
  · rintro rfl y
    set q : H := Optimization.metricProj C y
    have hq : q ∈ C := Optimization.metricProj_mem hne hclosed hconv y
    have hy_eq : Metric.infDist y C = ‖y - q‖ :=
      (norm_sub_metricProj_eq_infDist hne hclosed hconv y).symm
    have hvi : ⟪x - p, q - p⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hq
    have hcs : ⟪x - p, y - q⟫_ℝ ≤ d * ‖y - q‖ := real_inner_le_norm (x - p) (y - q)
    have hsplit : y - x = (y - q) + (q - p) - (x - p) := by abel
    have hinner : ⟪x - p, y - x⟫_ℝ ≤ d * Metric.infDist y C - d ^ 2 := by
      rw [hsplit, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, hy_eq]
      linarith
    have hmul : d⁻¹ * ⟪x - p, y - x⟫_ℝ ≤ Metric.infDist y C - d := by
      calc d⁻¹ * ⟪x - p, y - x⟫_ℝ ≤ d⁻¹ * (d * Metric.infDist y C - d ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 hd_pos.le)
        _ = Metric.infDist y C - d := by field_simp [hd_pos.ne']
    rw [hd_eq, real_inner_smul_left]
    linarith

/-- At any `x ∈ C` for a nonempty closed convex set `C`, the subdifferential of
`Metric.infDist · C` at `x` equals `Optimization.normalCone C x ∩ Metric.closedBall 0 1`. -/
theorem hilbertSubdiff_infDist_of_mem {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x : H} (hx : x ∈ C) :
    Optimization.hilbertSubdiff (fun z ↦ Metric.infDist z C) x =
      Optimization.normalCone C x ∩ Metric.closedBall 0 1 := by
  ext v
  rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_inter_iff, Optimization.mem_normalCone_iff,
    Metric.mem_closedBall, dist_zero_right, Metric.infDist_zero_of_mem hx]
  simp only [zero_add]
  constructor
  · intro hv
    refine ⟨⟨hx, fun y hy ↦ ?_⟩, ?_⟩
    · have hy' := hv y
      rwa [Metric.infDist_zero_of_mem hy] at hy'
    · have hv_step := hv (x + v)
      have hdist : Metric.infDist (x + v) C ≤ ‖v‖ := by
        simpa [dist_eq_norm, add_sub_cancel_left] using
          Metric.infDist_le_dist_of_mem (x := x + v) hx
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hv_step
      have hle_sq : ‖v‖ ^ 2 ≤ ‖v‖ := hv_step.trans hdist
      rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
      · linarith
      · exact le_of_mul_le_mul_right (by simpa [sq] using hle_sq) hpos
  · rintro ⟨⟨_, hN⟩, hv_norm⟩ y
    set q : H := Optimization.metricProj C y
    have hq : q ∈ C := Optimization.metricProj_mem hne hclosed hconv y
    have hy_eq : Metric.infDist y C = ‖y - q‖ :=
      (norm_sub_metricProj_eq_infDist hne hclosed hconv y).symm
    have hsplit : ⟪v, y - x⟫_ℝ = ⟪v, y - q⟫_ℝ + ⟪v, q - x⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hcs : ⟪v, y - q⟫_ℝ ≤ Metric.infDist y C := by
      rw [hy_eq]
      exact (real_inner_le_norm v (y - q)).trans
        (mul_le_of_le_one_left (norm_nonneg (y - q)) hv_norm)
    linarith [hN q hq]

/-- Piecewise formula for the subdifferential of the distance function `Metric.infDist · C` to a
nonempty closed convex set `C`. -/
theorem hilbertSubdiff_infDist {C : Set H} [DecidablePred (· ∈ C)] (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) :
    Optimization.hilbertSubdiff (fun z ↦ Metric.infDist z C) x =
      if x ∈ C then Optimization.normalCone C x ∩ Metric.closedBall 0 1
      else {((‖x - Optimization.metricProj C x‖)⁻¹) • (x - Optimization.metricProj C x)} := by
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx]
    exact hilbertSubdiff_infDist_of_mem hne hclosed hconv hx
  · rw [ite_eq_right hx]
    exact hilbertSubdiff_infDist_of_notMem hne hclosed hconv hx

/-- Subdifferential of the distance to a singleton `{y}` at `x ≠ y`. -/
theorem hilbertSubdiff_infDist_singleton {x y : H} (hxy : x ≠ y) :
    Optimization.hilbertSubdiff (fun z ↦ Metric.infDist z ({y} : Set H)) x =
      {((‖x - y‖)⁻¹) • (x - y)} := by
  have hx : x ∉ ({y} : Set H) := by simpa [Set.mem_singleton_iff] using hxy
  simpa [metricProj_singleton] using
    hilbertSubdiff_infDist_of_notMem (Set.singleton_nonempty y) isClosed_singleton
      (convex_singleton y) hx

/-- Subdifferential of `z ↦ ‖z - y‖` at `x ≠ y`. -/
theorem hilbertSubdiff_norm_sub {x y : H} (hxy : x ≠ y) :
    Optimization.hilbertSubdiff (fun z ↦ ‖z - y‖) x = {((‖x - y‖)⁻¹) • (x - y)} := by
  have heq : (fun z : H ↦ ‖z - y‖) = fun z : H ↦ Metric.infDist z ({y} : Set H) := by
    ext z
    rw [Metric.infDist_singleton, dist_eq_norm]
  rw [heq]
  exact hilbertSubdiff_infDist_singleton hxy

/-- At `x = y`, the subdifferential of `z ↦ ‖z - y‖` equals `Metric.closedBall 0 1`. -/
theorem hilbertSubdiff_norm_sub_self (y : H) :
    Optimization.hilbertSubdiff (fun z ↦ ‖z - y‖) y = Metric.closedBall 0 1 := by
  have heq : (fun z : H ↦ ‖z - y‖) = fun z : H ↦ Metric.infDist z ({y} : Set H) := by
    ext z
    rw [Metric.infDist_singleton, dist_eq_norm]
  rw [heq, hilbertSubdiff_infDist_of_mem (Set.singleton_nonempty y) isClosed_singleton
    (convex_singleton y) (Set.mem_singleton y)]
  ext v
  simp [Optimization.mem_normalCone_iff]

end DistanceSubdifferential

/-! ### 3. Affine composition rule -/

section AffineComposition

private lemma subdifferential_innerₗ_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x = {0} := by
  ext v
  rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
  simp only [ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    innerₗ_apply_apply, real_inner_comm, true_and]
  refine ⟨fun h ↦ ?_, fun hv y ↦ by rw [hv, inner_zero_left]; exact le_rfl⟩
  have h1 := h (x + v)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  have hsq : ‖v‖ ^ 2 ≤ 0 := by exact_mod_cast h1
  exact norm_eq_zero.1 <| le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (norm_nonneg v)

private lemma convexOn_translate {H : Type*} [AddCommGroup H] [Module ℝ H] {ψ : H → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (c : H) : ConvexOn ℝ Set.univ (fun z ↦ ψ (z + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • x + b • y) + c = a • (x + c) + b • (y + c) := by
    calc (a • x + b • y) + c = (a • x + b • y) + (a + b) • c := by rw [hab, one_smul]
      _ = a • (x + c) + b • (y + c) := by rw [add_smul, smul_add, smul_add]; abel
  dsimp only
  rw [hcomb]
  exact hψ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma subdifferential_translate_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ψ : H → ℝ) (c x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (ψ (z + c) : EReal)) x =
      Optimization.hilbertSubdiff ψ (x + c) := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, Optimization.mem_hilbertSubdiff_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]
  refine ⟨fun h y ↦ ?_, fun h w ↦ ?_⟩
  · have hy := h (y - c)
    rwa [sub_add_cancel, show y - c - x = y - (x + c) by abel] at hy
  · have hw := h (w + c)
    rwa [show w + c - (x + c) = w - x by abel] at hw

/-- **Affine composition rule** (`affinetheorem`) at a continuity point `T₀ x + c` of a convex
function `ψ : H₂ → ℝ` between real Hilbert spaces. -/
theorem hilbertSubdiff_comp_affine_of_continuousAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T₀ : H₁ →L[ℝ] H₂) (c : H₂) {ψ : H₂ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    {x : H₁} (hcont : ContinuousAt ψ (T₀ x + c)) :
    Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x =
      ContinuousLinearMap.adjoint T₀ '' Optimization.hilbertSubdiff ψ (T₀ x + c) := by
  have hf_conv : Convex ℝ {p : H₁ × ℝ | ((0 : ℝ) : EReal) ≤ p.2} := by
    simpa [EReal.coe_zero] using
      (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set H₁))
        (u := fun _ ↦ (0 : ℝ))).1 (convexOn_const 0 convex_univ)
  have hg_conv : Convex ℝ {q : H₂ × ℝ | (ψ (q.1 + c) : EReal) ≤ q.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set H₂))
      (u := fun z ↦ ψ (z + c))).1 (convexOn_translate hψ c)
  have hcont_shift : ContinuousAt (fun w : H₂ ↦ ψ (w + c)) (T₀ x) :=
    ContinuousAt.comp (f := fun w : H₂ ↦ w + c) (by simpa using hcont)
      (continuous_id.add continuous_const).continuousAt
  have hqual : ∃ x₀ : H₁, (0 : EReal) ≠ ⊤ ∧ (ψ (T₀ x₀ + c) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (T₀ x₀), (ψ (w + c) : EReal) ≤ M := by
    refine ⟨x, EReal.zero_ne_top, EReal.coe_ne_top _, ψ (T₀ x + c) + 1, ?_⟩
    exact (hcont_shift.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun w hw ↦
      EReal.coe_le_coe_iff.2 hw.le
  have hchain := TauCeti.subdifferential_innerₗ_add_comp_eq (g := fun w : H₂ ↦ (ψ (w + c) : EReal))
    T₀ hf_conv hg_conv (fun _ ↦ EReal.zero_ne_bot) (fun _ ↦ EReal.coe_ne_bot _) hqual x
  rw [Optimization.hilbertSubdiff_def]
  simp only [zero_add] at hchain
  rw [hchain, subdifferential_innerₗ_zero x, Set.singleton_add]
  simp only [zero_add, Set.image_id']
  rw [subdifferential_translate_eq ψ c (T₀ x)]

/-- **Affine composition rule** for a continuous convex function `ψ : H₂ → ℝ` between real Hilbert
spaces. -/
theorem hilbertSubdiff_comp_affine {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T₀ : H₁ →L[ℝ] H₂) (c : H₂) {ψ : H₂ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hcont : Continuous ψ) (x : H₁) :
    Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x =
      ContinuousLinearMap.adjoint T₀ '' Optimization.hilbertSubdiff ψ (T₀ x + c) :=
  hilbertSubdiff_comp_affine_of_continuousAt T₀ c hψ hcont.continuousAt

/-- **Affine composition rule** when `H₂` is finite-dimensional (`Continuous ψ` is automatic). -/
theorem hilbertSubdiff_comp_affine_of_finiteDimensional {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (T₀ : H₁ →L[ℝ] H₂) (c : H₂) {ψ : H₂ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (x : H₁) :
    Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x =
      ContinuousLinearMap.adjoint T₀ '' Optimization.hilbertSubdiff ψ (T₀ x + c) := by
  have : CompleteSpace H₂ := FiniteDimensional.completeSpace ℝ H₂
  have hcont : Continuous ψ := continuousOn_univ.1 (hψ.continuousOn isOpen_univ)
  exact hilbertSubdiff_comp_affine T₀ c hψ hcont x

/-- **Affine composition rule** for an unbundled linear map `T₀ : H₁ →ₗ[ℝ] H₂` between
finite-dimensional real inner product spaces. -/
theorem hilbertSubdiff_comp_affine_finiteDimensional {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (T₀ : H₁ →ₗ[ℝ] H₂) (c : H₂) {ψ : H₂ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (x : H₁) :
    Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x =
      LinearMap.adjoint T₀ '' Optimization.hilbertSubdiff ψ (T₀ x + c) := by
  have : CompleteSpace H₁ := FiniteDimensional.completeSpace ℝ H₁
  have : CompleteSpace H₂ := FiniteDimensional.completeSpace ℝ H₂
  have hclm := hilbertSubdiff_comp_affine_of_finiteDimensional T₀.toContinuousLinearMap c hψ x
  have hadj :
      (ContinuousLinearMap.adjoint T₀.toContinuousLinearMap : H₂ → H₁) = LinearMap.adjoint T₀ := by
    ext z
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    rfl
  simpa [hadj] using hclm

end AffineComposition

/-! ### 4. Partial subdifferentials, Cartesian product rule, and pairwise distance -/

section PartialSubdifferentials

section Defs

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}

/-- Partial function of `f : PiLp 2 E → ℝ` in the `i`-th coordinate with all other coordinates
fixed at `x`. -/
def partialFun (f : PiLp 2 E → ℝ) (x : PiLp 2 E) (i : ι) (z : E i) : ℝ :=
  f (WithLp.toLp 2 (Function.update x.ofLp i z))

/-- Definitional unfolding of `partialFun`. -/
theorem partialFun_def (f : PiLp 2 E → ℝ) (x : PiLp 2 E) (i : ι) (z : E i) :
    partialFun f x i z = f (WithLp.toLp 2 (Function.update x.ofLp i z)) := rfl

/-- Evaluation of `partialFun`. -/
@[simp, grind =]
theorem partialFun_apply (f : PiLp 2 E → ℝ) (x : PiLp 2 E) (i : ι) (z : E i) :
    partialFun f x i z = f (WithLp.toLp 2 (Function.update x.ofLp i z)) := rfl

/-- Evaluating `partialFun f x i` at `x i` recovers `f x`. -/
theorem partialFun_self (f : PiLp 2 E → ℝ) (x : PiLp 2 E) (i : ι) :
    partialFun f x i (x i) = f x := by
  rw [partialFun_def]
  congr 1
  ext j
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

/-- Convexity of `f` on `Set.univ` implies convexity of each partial function `partialFun f x i`. -/
theorem convexOn_partialFun [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]
    {f : PiLp 2 E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : PiLp 2 E) (i : ι) :
    ConvexOn ℝ Set.univ (partialFun f x i) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : WithLp.toLp 2 (Function.update x.ofLp i (a • z₁ + b • z₂)) =
      a • WithLp.toLp 2 (Function.update x.ofLp i z₁) +
        b • WithLp.toLp 2 (Function.update x.ofLp i z₂) := by
    refine PiLp.ext fun j ↦ ?_
    change Function.update x.ofLp i (a • z₁ + b • z₂) j =
      a • Function.update x.ofLp i z₁ j + b • Function.update x.ofLp i z₂ j
    by_cases hij : j = i
    · subst hij
      rw [Function.update_self, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij, Function.update_of_ne hij]
      calc x.ofLp j = (a + b) • x.ofLp j := by rw [hab, one_smul]
        _ = a • x.ofLp j + b • x.ofLp j := add_smul a b (x.ofLp j)
  rw [partialFun_def, hcomb]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end Defs

section InclusionAndAffineProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private noncomputable def singleCLM (i : ι) : E i →L[ℝ] PiLp 2 E :=
  LinearMap.mkContinuous
    { toFun := PiLp.single 2 i
      map_add' := fun _ _ ↦ PiLp.single_add 2 i
      map_smul' := fun c a ↦ by
        refine PiLp.ext fun j ↦ ?_
        change (PiLp.single 2 i (c • a)).ofLp j = c • (PiLp.single 2 i a).ofLp j
        rw [PiLp.ofLp_single, PiLp.ofLp_single]
        by_cases hij : j = i
        · subst hij; rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, smul_zero] }
    1
    (fun a ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg a)
      rw [PiLp.norm_sq_eq_of_L2]
      have hsq : ∑ j : ι, ‖(PiLp.single 2 i a) j‖ ^ 2 = ‖a‖ ^ 2 := by
        refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
        · change ‖(PiLp.single 2 i a).ofLp j‖ ^ 2 = 0
          rw [PiLp.ofLp_single, Pi.single_eq_of_ne hj, norm_zero, zero_pow two_ne_zero]
        · rw [PiLp.ofLp_single, Pi.single_eq_same]
      exact hsq.le)

private lemma singleCLM_apply (i : ι) (z : E i) :
    singleCLM (E := E) i z = PiLp.single 2 i z := rfl

private lemma update_eq_single_add (x : PiLp 2 E) (i : ι) (z : E i) :
    WithLp.toLp 2 (Function.update x.ofLp i z) =
      singleCLM (E := E) i z + (x - singleCLM (E := E) i (x i)) := by
  refine PiLp.ext fun j ↦ ?_
  change Function.update x.ofLp i z j =
    (PiLp.single 2 i z).ofLp j + (x.ofLp j - (PiLp.single 2 i (x i)).ofLp j)
  rw [PiLp.ofLp_single, PiLp.ofLp_single]
  by_cases hij : j = i
  · subst hij
    rw [Function.update_self, Pi.single_eq_same, Pi.single_eq_same]
    abel
  · rw [Function.update_of_ne hij, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij]
    abel

private lemma adjoint_singleCLM [∀ i, CompleteSpace (E i)] (i : ι) :
    ContinuousLinearMap.adjoint (singleCLM (E := E) i) = PiLp.proj (𝕜 := ℝ) 2 E i := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v z
  rw [PiLp.proj_apply, PiLp.inner_apply]
  symm
  refine (Finset.sum_eq_single (f := fun j ↦ ⟪v j, (PiLp.single 2 i z) j⟫_ℝ) i
    (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · change ⟪v j, (PiLp.single 2 i z).ofLp j⟫_ℝ = 0
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne hj, inner_zero_right]
  · rw [PiLp.ofLp_single, Pi.single_eq_same]

/-- Every subgradient `v ∈ Optimization.hilbertSubdiff f x` projects onto a subgradient of each
partial function `partialFun f x i` at `x i`. -/
theorem mem_hilbertSubdiff_partialFun_of_mem {f : PiLp 2 E → ℝ} {x v : PiLp 2 E}
    (hv : v ∈ Optimization.hilbertSubdiff f x) (i : ι) :
    v i ∈ Optimization.hilbertSubdiff (partialFun f x i) (x i) := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv ⊢
  intro z
  have h := hv (WithLp.toLp 2 (Function.update x.ofLp i z))
  have hinner : ⟪v, WithLp.toLp 2 (Function.update x.ofLp i z) - x⟫_ℝ = ⟪v i, z - x i⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_eq_single
      (f := fun j ↦ ⟪v j, (WithLp.toLp 2 (Function.update x.ofLp i z) - x) j⟫_ℝ) i
      (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · change ⟪v j, Function.update x.ofLp i z j - x.ofLp j⟫_ℝ = 0
      rw [Function.update_of_ne hj, sub_self, inner_zero_right]
    · change ⟪v i, Function.update x.ofLp i z i - x.ofLp i⟫_ℝ = ⟪v i, z - x i⟫_ℝ
      rw [Function.update_self]
  rw [partialFun_self, partialFun_def, ← hinner]
  exact h

/-- Cartesian product inclusion for subdifferentials on `PiLp 2 E` (`subset_inclusion`). -/
theorem hilbertSubdiff_subset_productSet_partialFun (f : PiLp 2 E → ℝ) (x : PiLp 2 E) :
    Optimization.hilbertSubdiff f x ⊆
      Optimization.productSet (fun i ↦ Optimization.hilbertSubdiff (partialFun f x i) (x i)) :=
  fun _ hv ↦ mem_hilbertSubdiff_partialFun_of_mem hv

/-- At a continuity point `x` of a convex function `f : PiLp 2 E → ℝ`, the `i`-th partial
subdifferential equals the `i`-th coordinate projection of `Optimization.hilbertSubdiff f x`. -/
theorem hilbertSubdiff_partialFun_eq [∀ i, CompleteSpace (E i)] {f : PiLp 2 E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : PiLp 2 E} (hcont : ContinuousAt f x) (i : ι) (vi : E i) :
    vi ∈ Optimization.hilbertSubdiff (partialFun f x i) (x i) ↔
      ∃ v ∈ Optimization.hilbertSubdiff f x, v i = vi := by
  have heq : partialFun f x i =
      fun z ↦ f (singleCLM (E := E) i z + (x - singleCLM (E := E) i (x i))) := by
    ext z
    rw [partialFun_def, update_eq_single_add]
  have hpt : singleCLM (E := E) i (x i) + (x - singleCLM (E := E) i (x i)) = x := by abel
  rw [heq, hilbertSubdiff_comp_affine_of_continuousAt (singleCLM i)
    (x - singleCLM i (x i)) hf (by simpa [hpt] using hcont), hpt, adjoint_singleCLM]
  rfl

/-- Set-equality form of `hilbertSubdiff_partialFun_eq` at a continuity point `x`. -/
theorem hilbertSubdiff_partialFun_eq_image [∀ i, CompleteSpace (E i)] {f : PiLp 2 E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : PiLp 2 E} (hcont : ContinuousAt f x) (i : ι) :
    Optimization.hilbertSubdiff (partialFun f x i) (x i) =
      PiLp.proj (𝕜 := ℝ) 2 E i '' Optimization.hilbertSubdiff f x := by
  ext vi
  exact hilbertSubdiff_partialFun_eq hf hcont i vi

/-- Partial subdifferential projection characterization on finite-dimensional factor spaces
(automatic continuity). -/
theorem hilbertSubdiff_partialFun_eq_finiteDimensional [∀ i, FiniteDimensional ℝ (E i)]
    {f : PiLp 2 E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : PiLp 2 E) (i : ι) (vi : E i) :
    vi ∈ Optimization.hilbertSubdiff (partialFun f x i) (x i) ↔
      ∃ v ∈ Optimization.hilbertSubdiff f x, v i = vi := by
  have : ∀ j, CompleteSpace (E j) := fun j ↦ FiniteDimensional.completeSpace ℝ (E j)
  have : FiniteDimensional ℝ (PiLp 2 E) :=
    (WithLp.linearEquiv 2 ℝ (∀ j, E j)).symm.finiteDimensional
  have hcont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  exact hilbertSubdiff_partialFun_eq hf hcont.continuousAt i vi

/-- Concrete witness showing that the Cartesian product inclusion
`hilbertSubdiff_subset_productSet_partialFun` is in general strict: for
`f (x₀, x₁) = ‖x₀ - x₁‖` on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))` at `0`,
the vector `(1, 1)` belongs to the product of partial subdifferentials but not to
`Optimization.hilbertSubdiff f 0`. -/
theorem hilbertSubdiff_ssubset_productSet_partialFun_witness :
    let f : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ := fun x ↦ ‖x 0 - x 1‖
    ConvexOn ℝ Set.univ f ∧
      Optimization.hilbertSubdiff f 0 ⊂
        Optimization.productSet
          (fun i : Fin 2 ↦ Optimization.hilbertSubdiff (partialFun f 0 i) 0) := by
  extract_lets f
  refine ⟨?_, hilbertSubdiff_subset_productSet_partialFun f 0, fun hsub ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ α β hα hβ _ ↦ ?_⟩
    have hsub : (α • x + β • y) 0 - (α • x + β • y) 1 =
        α • (x 0 - x 1) + β • (y 0 - y 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply]
      module
    change ‖(α • x + β • y) 0 - (α • x + β • y) 1‖ ≤ α • ‖x 0 - x 1‖ + β • ‖y 0 - y 1‖
    rw [hsub]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      rfl)
  · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have he_norm : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e]
    have he_inner : ⟪e, e⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
    let v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 (fun _ : Fin 2 ↦ e)
    have hv_prod : v ∈ Optimization.productSet
        (fun i : Fin 2 ↦ Optimization.hilbertSubdiff (partialFun f 0 i) 0) := by
      rw [Optimization.mem_productSet_iff]
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have hp0 : partialFun f 0 0 = fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - 0‖ := by
          ext z
          simp [f]
        change e ∈ Optimization.hilbertSubdiff (partialFun f 0 0) 0
        rw [hp0, hilbertSubdiff_norm_sub_self 0, Metric.mem_closedBall, dist_zero_right, he_norm]
      · have hp1 : partialFun f 0 1 = fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - 0‖ := by
          ext z
          simp [f]
        change e ∈ Optimization.hilbertSubdiff (partialFun f 0 1) 0
        rw [hp1, hilbertSubdiff_norm_sub_self 0, Metric.mem_closedBall, dist_zero_right, he_norm]
    have hv_mem : v ∈ Optimization.hilbertSubdiff f 0 := hsub hv_prod
    rw [Optimization.mem_hilbertSubdiff_iff] at hv_mem
    have htest := hv_mem v
    have hf0 : f 0 = 0 := by simp [f]
    have hfv : f v = 0 := by simp [f, v]
    have hinner : ⟪v, v - 0⟫_ℝ = 2 := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      change ⟪e, e⟫_ℝ + ⟪e, e⟫_ℝ = 2
      rw [he_inner]
      norm_num
    linarith

end InclusionAndAffineProjection

section GradientAndCartesianSingleton

private lemma mem_hilbertSubdiff_eq_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x v : H}
    (hg : HasGradientAt f g x) (hv : v ∈ Optimization.hilbertSubdiff f x) : v = g := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv
  have hle : ∀ u : H, ⟪v, u⟫_ℝ ≤ ⟪g, u⟫_ℝ := fun u ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hg0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • u) := by
      simpa using hg.hasFDerivAt
    have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • u) ⟪g, u⟫_ℝ 0 := by
      simpa using hg0.comp_hasDerivAt (0 : ℝ) hline
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • u) - f x)) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪g, u⟫_ℝ) := by
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := ({(0 : ℝ)}ᶜ))
          fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht)
      simpa [Function.comp_def, smul_eq_mul] using hlim
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hsub := hv (x + t • u)
    rw [add_sub_cancel_left, real_inner_smul_right] at hsub
    calc ⟪v, u⟫_ℝ = t⁻¹ * (t * ⟪v, u⟫_ℝ) := by field_simp [ht.ne']
      _ ≤ t⁻¹ * (f (x + t • u) - f x) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht.le)
  have hdiff : ⟪v - g, v - g⟫_ℝ ≤ 0 := by
    rw [inner_sub_left]; linarith [hle (v - g)]
  exact sub_eq_zero.1 (real_inner_self_nonpos.1 hdiff)

/-- At a differentiability point `x` of a convex function `f : H → ℝ` on a real Hilbert space,
its subdifferential equals `{g}` where `HasGradientAt f g x`. -/
theorem hilbertSubdiff_eq_singleton_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x : H}
    (hf : ConvexOn ℝ Set.univ f) (hg : HasGradientAt f g x) :
    Optimization.hilbertSubdiff f x = {g} := by
  ext v
  rw [Set.mem_singleton_iff]
  refine ⟨mem_hilbertSubdiff_eq_of_hasGradientAt hg, ?_⟩
  intro hv_eq
  subst hv_eq
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  set u : H := y - x
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hg0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H v) (x + (0 : ℝ) • u) := by
    simpa using hg.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • u) ⟪v, u⟫_ℝ 0 := by
    simpa using hg0.comp_hasDerivAt (0 : ℝ) hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • u) - f x)) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪v, u⟫_ℝ) := by
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := ({(0 : ℝ)}ᶜ))
        fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht)
    simpa [Function.comp_def, smul_eq_mul] using hlim
  have hbound : ⟪v, u⟫_ℝ ≤ f y - f x := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : x + t • u = (1 - t) • x + t • y := by simp only [u]; module
    have hcv := hf.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, ← hcomb] at hcv
    have hmul : f (x + t • u) - f x ≤ t * (f y - f x) := by linarith
    change t⁻¹ * (f (x + t • u) - f x) ≤ f y - f x
    calc t⁻¹ * (f (x + t • u) - f x) ≤ t⁻¹ * (t * (f y - f x)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 ht.1.le)
      _ = f y - f x := by field_simp [ht.1.ne']
  linarith

/-- At a differentiable point `x` of a convex function `f : H → ℝ` on a real Hilbert space,
`Optimization.hilbertSubdiff f x = {gradient f x}`. -/
theorem hilbertSubdiff_eq_singleton_gradient_of_differentiableAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H}
    (hf : ConvexOn ℝ Set.univ f) (hd : DifferentiableAt ℝ f x) :
    Optimization.hilbertSubdiff f x = {gradient f x} :=
  hilbertSubdiff_eq_singleton_of_hasGradientAt hf hd.hasGradientAt

private lemma continuousAt_of_convexOn_of_continuousAt_partialFun {ι : Type*} [Finite ι]
    [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] {f : PiLp 2 E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : PiLp 2 E} (hcont : ∀ i, ContinuousAt (partialFun f x i) (x i)) :
    ContinuousAt f x := by
  classical
  cases nonempty_fintype ι
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have heq : f = fun _ ↦ f x := funext fun y ↦ congrArg f (PiLp.ext fun i ↦ isEmptyElim i)
    rw [heq]
    exact continuousAt_const
  | inr _ =>
    have hrad : ∀ i : ι, ∃ r : ℝ, 0 < r ∧
        ∀ z : E i, ‖z - x i‖ < r → partialFun f x i z ≤ f x + 1 := fun i ↦ by
      have hev := (hcont i).eventually (isOpen_Iio.mem_nhds (by
        rw [partialFun_self]; exact lt_add_one (f x)))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨r, hr, fun z hz ↦ (hball (by rwa [dist_eq_norm])).le⟩
    choose r hr_pos hr_bound using hrad
    set R : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hR_pos : 0 < R := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hr_pos i
    set n : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
    have hbdd : (𝓝 x).IsBoundedUnder (· ≤ ·) f := by
      refine ⟨f x + 1, Metric.eventually_nhds_iff.2 ⟨R / n, div_pos hR_pos hn_pos, fun y hy ↦ ?_⟩⟩
      rw [dist_eq_norm] at hy
      let z : ∀ i : ι, E i := fun i ↦ x i + n • (y i - x i)
      have hz_bd : ∀ i : ι, partialFun f x i (z i) ≤ f x + 1 := fun i ↦ by
        refine hr_bound i (z i) ?_
        have hcoord : ‖y i - x i‖ ≤ ‖y - x‖ := by
          have hsq : ‖(y - x) i‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(y - x) j‖) (Finset.mem_univ i)
          exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg (y - x))
        have hnorm_z : ‖z i - x i‖ = n * ‖y i - x i‖ := by
          simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hn_pos.le]
        calc ‖z i - x i‖ = n * ‖y i - x i‖ := hnorm_z
          _ ≤ n * ‖y - x‖ := mul_le_mul_of_nonneg_left hcoord hn_pos.le
          _ < n * (R / n) := mul_lt_mul_of_pos_left hy hn_pos
          _ = R := mul_div_cancel₀ R hn_pos.ne'
          _ ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
      have hy_eq :
          y = ∑ i : ι, (n⁻¹ : ℝ) • WithLp.toLp 2 (Function.update x.ofLp i (z i)) := by
        refine PiLp.ext fun j ↦ ?_
        change y j = PiLp.proj (𝕜 := ℝ) 2 E j
          (∑ i : ι, (n⁻¹ : ℝ) • WithLp.toLp 2 (Function.update x.ofLp i (z i)))
        rw [map_sum]
        have hsum_apply :
            (∑ i : ι, PiLp.proj (𝕜 := ℝ) 2 E j
              ((n⁻¹ : ℝ) • WithLp.toLp 2 (Function.update x.ofLp i (z i)))) =
              n⁻¹ • ∑ i : ι, Function.update x.ofLp i (z i) j := by
          rw [Finset.smul_sum]
          rfl
        rw [hsum_apply]
        have hsum_upd : ∑ i : ι, Function.update x.ofLp i (z i) j =
            (z j - x j) + ∑ _i : ι, x j := by
          calc
            (∑ i : ι, Function.update x.ofLp i (z i) j)
              = (Function.update x.ofLp j (z j) j) +
                  ∑ i ∈ Finset.univ.erase j, Function.update x.ofLp i (z i) j :=
                (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
            _ = z j + ∑ i ∈ Finset.univ.erase j, x j := by
                rw [Function.update_self]
                congr 1
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                exact Function.update_of_ne (Ne.symm (Finset.ne_of_mem_erase hi)) (z i) x.ofLp
            _ = (z j - x j) + (x j + ∑ i ∈ Finset.univ.erase j, x j) := by abel
            _ = (z j - x j) + ∑ _i : ι, x j := by
                rw [← Finset.add_sum_erase Finset.univ (fun _ : ι ↦ x j) (Finset.mem_univ j)]
        rw [hsum_upd, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
        change y j = n⁻¹ • (z j - x j + n • x j)
        dsimp only [z]
        rw [add_sub_cancel_left, ← smul_add, sub_add_cancel, smul_smul,
          inv_mul_cancel₀ hn_pos.ne', one_smul]
      have hsum_w : ∑ _i : ι, (n⁻¹ : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hn_pos.ne'
      have hcv := hf.map_sum_le
        (p := fun i : ι ↦ WithLp.toLp 2 (Function.update x.ofLp i (z i)))
        (fun _ _ ↦ inv_nonneg.2 hn_pos.le) hsum_w (fun _ _ ↦ Set.mem_univ _)
      simp only [← hy_eq, smul_eq_mul] at hcv
      calc f y ≤ ∑ i : ι, n⁻¹ * f (WithLp.toLp 2 (Function.update x.ofLp i (z i))) := hcv
        _ ≤ ∑ _i : ι, n⁻¹ * (f x + 1) := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hz_bd i) (inv_nonneg.2 hn_pos.le)
        _ = f x + 1 := by
          rw [← Finset.sum_mul, hsum_w, one_mul]
    have htfae := hf.continuousOn_tfae isOpen_univ Set.univ_nonempty
    have hcontOn : ContinuousOn f Set.univ := by
      refine (htfae.out 4 2).mp ?_
      exact ⟨x, Set.mem_univ x, hbdd⟩
    exact (continuousOn_univ.1 hcontOn).continuousAt

/-- **Cartesian singleton subdifferential rule** (`remark:subgradient_equality`, `sub_cartessian`):
if `f : PiLp 2 E → ℝ` is convex on `Set.univ` and each partial function `partialFun f x i` has
gradient `g i` at `x i`, then `Optimization.hilbertSubdiff f x = {WithLp.toLp 2 g}`. -/
theorem hilbertSubdiff_eq_singleton_pi_of_hasGradientAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {f : PiLp 2 E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : PiLp 2 E} {g : ∀ i, E i} (hg : ∀ i, HasGradientAt (partialFun f x i) (g i) (x i)) :
    Optimization.hilbertSubdiff f x = {WithLp.toLp 2 g} := by
  have hcont : ContinuousAt f x :=
    continuousAt_of_convexOn_of_continuousAt_partialFun hf fun i ↦ (hg i).continuousAt
  obtain ⟨v₀, hv₀⟩ := TauCeti.nonempty_subdifferential_innerₗ_coe hf hcont
  have h_eq : ∀ v ∈ Optimization.hilbertSubdiff f x, v = WithLp.toLp 2 g := fun v hv ↦ by
    refine PiLp.ext fun i ↦ ?_
    exact mem_hilbertSubdiff_eq_of_hasGradientAt (hg i) (mem_hilbertSubdiff_partialFun_of_mem hv i)
  ext w
  rw [Set.mem_singleton_iff]
  refine ⟨h_eq w, ?_⟩
  rintro rfl
  rwa [← h_eq v₀ hv₀]

/-- **Cartesian singleton subdifferential rule** via `DifferentiableAt` and `gradient`. -/
theorem hilbertSubdiff_eq_singleton_pi_gradient_of_differentiableAt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {f : PiLp 2 E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : PiLp 2 E}
    (hd : ∀ i, DifferentiableAt ℝ (partialFun f x i) (x i)) :
    Optimization.hilbertSubdiff f x =
      {WithLp.toLp 2 (fun i ↦ gradient (partialFun f x i) (x i))} :=
  hilbertSubdiff_eq_singleton_pi_of_hasGradientAt hf fun i ↦ (hd i).hasGradientAt

/-- Gradient of `z ↦ ‖z - b‖` at `x₀ ≠ b`. -/
theorem hasGradientAt_norm_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {x₀ b : H} (hne : x₀ ≠ b) :
    HasGradientAt (fun z : H ↦ ‖z - b‖) ((‖x₀ - b‖⁻¹) • (x₀ - b)) x₀ := by
  set w₀ : H := x₀ - b
  have hw₀ : w₀ ≠ 0 := sub_ne_zero.2 hne
  have hsq_pos : ‖w₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw₀)
  have hsub : HasFDerivAt (fun z : H ↦ z - b) (ContinuousLinearMap.id ℝ H) x₀ :=
    (hasFDerivAt_id x₀).sub_const b
  have hcomp := hsub.norm_sq.sqrt hsq_pos
  have hfun : (fun z : H ↦ √(‖z - b‖ ^ 2)) = fun z : H ↦ ‖z - b‖ :=
    funext fun z ↦ Real.sqrt_sq (norm_nonneg (z - b))
  have hdual :
      (1 / (2 * √(‖w₀‖ ^ 2))) • (2 • (innerSL ℝ w₀).comp (ContinuousLinearMap.id ℝ H)) =
        InnerProductSpace.toDual ℝ H ((‖w₀‖⁻¹) • w₀) := by
    ext v
    simp [Real.sqrt_sq (norm_nonneg w₀), nsmul_eq_mul]
    have hn : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.2 hw₀
    field_simp [hn]
  rw [hfun, hdual] at hcomp
  exact hasGradientAt_iff_hasFDerivAt.2 hcomp

/-- Subdifferential of the pairwise distance function `z ↦ ‖z i₁ - z i₂‖` on `PiLp 2` when
`i₁ ≠ i₂` and `a i₁ ≠ a i₂` (`ex:subdiff_distance`). -/
theorem hilbertSubdiff_pairDist {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {i₁ i₂ : ι} (hi : i₁ ≠ i₂)
    {a : PiLp 2 (fun _ : ι ↦ H)} (hne : a i₁ ≠ a i₂) :
    Optimization.hilbertSubdiff (fun z : PiLp 2 (fun _ : ι ↦ H) ↦ ‖z i₁ - z i₂‖) a =
      {WithLp.toLp 2 (fun k ↦
        if k = i₁ then (‖a i₁ - a i₂‖⁻¹) • (a i₁ - a i₂)
        else if k = i₂ then (‖a i₁ - a i₂‖⁻¹) • (a i₂ - a i₁)
        else 0)} := by
  let D : PiLp 2 (fun _ : ι ↦ H) → ℝ := fun z ↦ ‖z i₁ - z i₂‖
  have hconv : ConvexOn ℝ Set.univ D := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hsum ↦ ?_⟩
    have hsub : (α • x + β • y) i₁ - (α • x + β • y) i₂ =
        α • (x i₁ - x i₂) + β • (y i₁ - y i₂) := by
      simp only [PiLp.add_apply, PiLp.smul_apply]; module
    change ‖(α • x + β • y) i₁ - (α • x + β • y) i₂‖ ≤ α • ‖x i₁ - x i₂‖ + β • ‖y i₁ - y i₂‖
    rw [hsub]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]; rfl)
  let g : ι → H := fun k ↦
    if k = i₁ then (‖a i₁ - a i₂‖⁻¹) • (a i₁ - a i₂)
    else if k = i₂ then (‖a i₁ - a i₂‖⁻¹) • (a i₂ - a i₁)
    else 0
  have hg : ∀ k : ι, HasGradientAt (partialFun D a k) (g k) (a k) := fun k ↦ by
    by_cases hk₁ : k = i₁
    · subst hk₁
      have heq : partialFun D a k = fun z : H ↦ ‖z - a i₂‖ := by
        ext z
        simp only [partialFun_def, D, Function.update_self, Function.update_of_ne hi.symm]
      have hg_eq : g k = (‖a k - a i₂‖⁻¹) • (a k - a i₂) := by simp [g]
      rw [heq, hg_eq]
      exact hasGradientAt_norm_sub hne
    · by_cases hk₂ : k = i₂
      · subst hk₂
        have heq : partialFun D a k = fun z : H ↦ ‖z - a i₁‖ := by
          ext z
          simp only [partialFun_def, D, Function.update_of_ne hi, Function.update_self]
          exact norm_sub_rev (a i₁) z
        have hg_eq : g k = (‖a k - a i₁‖⁻¹) • (a k - a i₁) := by
          simp [g, hk₁, norm_sub_rev (a i₁) (a k)]
        rw [heq, hg_eq]
        exact hasGradientAt_norm_sub hne.symm
      · have heq : partialFun D a k = fun _ : H ↦ ‖a i₁ - a i₂‖ := by
          ext z
          simp only [partialFun_def, D, Function.update_of_ne (Ne.symm hk₁),
            Function.update_of_ne (Ne.symm hk₂)]
        have hg_eq : g k = 0 := by simp [g, hk₁, hk₂]
        rw [heq, hg_eq]
        exact hasGradientAt_const (F := H) (c := (‖a i₁ - a i₂‖ : ℝ)) (x := a k)
  exact hilbertSubdiff_eq_singleton_pi_of_hasGradientAt hconv hg

end GradientAndCartesianSingleton

end PartialSubdifferentials

/-! ### 5. Moreau–Rockafellar finite sum rule -/

section MoreauRockafellarSum

private lemma convex_epigraph_add {H : Type*} [AddCommGroup H] [Module ℝ H] {f g : H → EReal}
    (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) :
    Convex ℝ {p : H × ℝ | (f p.1 + g p.1) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  change f x₁ + g x₁ ≤ (r₁ : EReal) at h₁
  change f x₂ + g x₂ ≤ (r₂ : EReal) at h₂
  have hx₁_f : f x₁ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot (hg_bot x₁)] at h₁
    exact EReal.coe_ne_top r₁ (top_le_iff.1 h₁)
  have hx₁_g : g x₁ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (hf_bot x₁)] at h₁
    exact EReal.coe_ne_top r₁ (top_le_iff.1 h₁)
  have hx₂_f : f x₂ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot (hg_bot x₂)] at h₂
    exact EReal.coe_ne_top r₂ (top_le_iff.1 h₂)
  have hx₂_g : g x₂ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (hf_bot x₂)] at h₂
    exact EReal.coe_ne_top r₂ (top_le_iff.1 h₂)
  have hf_comb := TauCeti.le_coe_of_convex_epigraph hf hx₁_f hx₂_f ha hb hab
  have hg_comb := TauCeti.le_coe_of_convex_epigraph hg hx₁_g hx₂_g ha hb hab
  have hr₁ : (f x₁).toReal + (g x₁).toReal ≤ r₁ := by
    rw [← EReal.coe_toReal hx₁_f (hf_bot x₁), ← EReal.coe_toReal hx₁_g (hg_bot x₁),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁
    exact h₁
  have hr₂ : (f x₂).toReal + (g x₂).toReal ≤ r₂ := by
    rw [← EReal.coe_toReal hx₂_f (hf_bot x₂), ← EReal.coe_toReal hx₂_g (hg_bot x₂),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h₂
    exact h₂
  change f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  calc f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂)
      ≤ ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal) +
          ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) := add_le_add hf_comb hg_comb
    _ = ((a * ((f x₁).toReal + (g x₁).toReal) +
          b * ((f x₂).toReal + (g x₂).toReal) : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]; nlinarith

private lemma sum_ne_bot {ι H : Type*} (s : Finset ι) (ψ : ι → H → EReal)
    (hbot : ∀ i ∈ s, ∀ z, ψ i z ≠ ⊥) (z : H) : (∑ i ∈ s, ψ i z) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact EReal.add_ne_bot_iff.2 ⟨hbot j (Finset.mem_insert_self j t) z,
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))⟩

private lemma sum_ne_top {ι H : Type*} (s : Finset ι) (ψ : ι → H → EReal) {x₀ : H}
    (htop : ∀ i ∈ s, ψ i x₀ ≠ ⊤) : (∑ i ∈ s, ψ i x₀) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact EReal.add_ne_top (htop j (Finset.mem_insert_self j t))
      (ih (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)))

private lemma convex_epigraph_sum {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (s : Finset ι) (ψ : ι → H → EReal) (hbot : ∀ i ∈ s, ∀ z, ψ i z ≠ ⊥)
    (hconv : ∀ i ∈ s, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2}) :
    Convex ℝ {p : H × ℝ | (∑ i ∈ s, ψ i p.1) ≤ p.2} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [EReal.coe_zero] using
      (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set H))
        (u := fun _ ↦ (0 : ℝ))).1 (convexOn_const 0 convex_univ)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact convex_epigraph_add (hconv j (Finset.mem_insert_self j t))
      (ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi)))
      (hbot j (Finset.mem_insert_self j t))
      (sum_ne_bot t ψ fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))

private lemma eventually_sum_le_of_forall {ι H : Type*} [TopologicalSpace H]
    (s : Finset ι) (ψ : ι → H → EReal) {x₀ : H}
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (∑ i ∈ s, ψ i w) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
  | insert j t hj ih =>
    obtain ⟨Mj, hMj⟩ := hbdd j (Finset.mem_insert_self j t)
    obtain ⟨Mt, hMt⟩ := ih fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
    refine ⟨Mj + Mt, ?_⟩
    filter_upwards [hMj, hMt] with w hwj hwt
    rw [Finset.sum_insert hj, EReal.coe_add]
    exact add_le_add hwj hwt

private lemma erealSubdifferential_sum_eq_of_all_bdd {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (ψ : ι → H → EReal)
    (hbot : ∀ i ∈ s, ∀ z, ψ i z ≠ ⊥)
    (hconv : ∀ i ∈ s, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2})
    {x₀ : H} (htop : ∀ i ∈ s, ψ i x₀ ≠ ⊤)
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M) (x : H) :
    Optimization.erealSubdifferential (fun z ↦ ∑ i ∈ s, ψ i z) x =
      ∑ i ∈ s, Optimization.erealSubdifferential (ψ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Optimization.erealSubdifferential_def]
    exact subdifferential_innerₗ_zero x
  | insert j t hj ih =>
    have hbot_t : ∀ i ∈ t, ∀ z, ψ i z ≠ ⊥ := fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hconv_t : ∀ i ∈ t, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2} :=
      fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi)
    have htop_t : ∀ i ∈ t, ψ i x₀ ≠ ⊤ := fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    have hbdd_t : ∀ i ∈ t, ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M :=
      fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
    have hqual : ∃ x₀' : H, (∑ i ∈ t, ψ i x₀') ≠ ⊤ ∧ ψ j x₀' ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀', ψ j w ≤ M :=
      ⟨x₀, sum_ne_top t ψ htop_t, htop j (Finset.mem_insert_self j t),
        hbdd j (Finset.mem_insert_self j t)⟩
    have hadd := TauCeti.subdifferential_innerₗ_add_eq (H₁ := H)
      (convex_epigraph_sum t ψ hbot_t hconv_t) (hconv j (Finset.mem_insert_self j t))
      (sum_ne_bot t ψ hbot_t) (hbot j (Finset.mem_insert_self j t)) hqual x
    have hsum_fn : (fun z ↦ ∑ i ∈ insert j t, ψ i z) =
        (fun z ↦ ∑ i ∈ t, ψ i z) + ψ j := by
      ext z
      rw [Finset.sum_insert hj, add_comm]
      rfl
    rw [hsum_fn, Optimization.erealSubdifferential_def, hadd,
      ← Optimization.erealSubdifferential_def, ← Optimization.erealSubdifferential_def,
      ih hbot_t hconv_t htop_t hbdd_t, Finset.sum_insert hj, add_comm]

/-- **Moreau–Rockafellar finite sum rule** (`sumofsubgradient`) for extended-real convex
functions on a real Hilbert space under Rockafellar's qualification at `x₀` (all but at most one
summand locally bounded above near `x₀`). -/
theorem erealSubdifferential_sum_eq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (ψ : ι → H → EReal)
    (hbot : ∀ i ∈ s, ∀ z, ψ i z ≠ ⊥)
    (hconv : ∀ i ∈ s, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2})
    (hqual : ∃ x₀ : H, (∀ i ∈ s, ψ i x₀ ≠ ⊤) ∧
      ∀ i ∈ s, (∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M) ∨
        ∀ j ∈ s, j ≠ i → ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ j w ≤ M)
    (x : H) :
    Optimization.erealSubdifferential (fun z ↦ ∑ i ∈ s, ψ i z) x =
      ∑ i ∈ s, Optimization.erealSubdifferential (ψ i) x := by
  classical
  obtain ⟨x₀, htop, hloc⟩ := hqual
  by_cases hall : ∀ i ∈ s, ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M
  · exact erealSubdifferential_sum_eq_of_all_bdd s ψ hbot hconv htop hall x
  · have hex : ∃ i₀ ∈ s, ¬ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i₀ w ≤ M := by
      by_contra hnone
      exact hall fun i hi ↦ by
        by_contra hni
        exact hnone ⟨i, hi, hni⟩
    obtain ⟨i₀, hi₀, hnot⟩ := hex
    have hothers : ∀ j ∈ s.erase i₀, ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ j w ≤ M := fun j hj ↦
      (hloc i₀ hi₀).resolve_left hnot j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    set t : Finset ι := s.erase i₀
    have ht_sub : t ⊆ s := Finset.erase_subset i₀ s
    have hbot_t : ∀ i ∈ t, ∀ z, ψ i z ≠ ⊥ := fun i hi ↦ hbot i (ht_sub hi)
    have hconv_t : ∀ i ∈ t, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2} :=
      fun i hi ↦ hconv i (ht_sub hi)
    have htop_t : ∀ i ∈ t, ψ i x₀ ≠ ⊤ := fun i hi ↦ htop i (ht_sub hi)
    have hqual_t : ∃ x₀' : H, ψ i₀ x₀' ≠ ⊤ ∧ (∑ i ∈ t, ψ i x₀') ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀', (∑ i ∈ t, ψ i w) ≤ M :=
      ⟨x₀, htop i₀ hi₀, sum_ne_top t ψ htop_t, eventually_sum_le_of_forall t ψ hothers⟩
    have hadd := TauCeti.subdifferential_innerₗ_add_eq (H₁ := H)
      (hconv i₀ hi₀) (convex_epigraph_sum t ψ hbot_t hconv_t)
      (hbot i₀ hi₀) (sum_ne_bot t ψ hbot_t) hqual_t x
    have hsum_fn : (fun z ↦ ∑ i ∈ s, ψ i z) = ψ i₀ + (fun z ↦ ∑ i ∈ t, ψ i z) := by
      ext z
      rw [← Finset.sum_erase_add s (fun i ↦ ψ i z) hi₀, add_comm]
      rfl
    have hih := erealSubdifferential_sum_eq_of_all_bdd t ψ hbot_t hconv_t htop_t hothers x
    rw [hsum_fn, Optimization.erealSubdifferential_def, hadd,
      ← Optimization.erealSubdifferential_def, ← Optimization.erealSubdifferential_def, hih,
      ← Finset.sum_erase_add s (fun i ↦ Optimization.erealSubdifferential (ψ i) x) hi₀, add_comm]

/-- **Moreau–Rockafellar finite sum rule** under continuity at `x₀` of all but at most one
extended-real convex summand. -/
theorem erealSubdifferential_sum_eq_of_continuousAt {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (ψ : ι → H → EReal)
    (hbot : ∀ i ∈ s, ∀ z, ψ i z ≠ ⊥)
    (hconv : ∀ i ∈ s, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2})
    (hqual : ∃ x₀ : H, (∀ i ∈ s, ψ i x₀ ≠ ⊤) ∧
      ∀ i ∈ s, ContinuousAt (ψ i) x₀ ∨ ∀ j ∈ s, j ≠ i → ContinuousAt (ψ j) x₀)
    (x : H) :
    Optimization.erealSubdifferential (fun z ↦ ∑ i ∈ s, ψ i z) x =
      ∑ i ∈ s, Optimization.erealSubdifferential (ψ i) x := by
  obtain ⟨x₀, htop, hcont⟩ := hqual
  have hbdd_of : ∀ i ∈ s, ContinuousAt (ψ i) x₀ → ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M :=
    fun i hi hc ↦ by
      set M : ℝ := (ψ i x₀).toReal + 1
      have hlt : ψ i x₀ < (M : EReal) := by
        rw [← EReal.coe_toReal (htop i hi) (hbot i hi x₀), EReal.coe_lt_coe_iff]
        exact lt_add_one _
      exact ⟨M, (hc.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦ hw.le⟩
  refine erealSubdifferential_sum_eq s ψ hbot hconv ⟨x₀, htop, fun i hi ↦ ?_⟩ x
  rcases hcont i hi with hci | hcj
  · exact Or.inl (hbdd_of i hi hci)
  · exact Or.inr fun j hj hne ↦ hbdd_of j hj (hcj j hj hne)

/-- Explicit sum-of-subgradients membership characterization for `erealSubdifferential_sum_eq`. -/
theorem mem_erealSubdifferential_sum_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Finset ι} {ψ : ι → H → EReal}
    (hbot : ∀ i ∈ s, ∀ z, ψ i z ≠ ⊥)
    (hconv : ∀ i ∈ s, Convex ℝ {p : H × ℝ | ψ i p.1 ≤ p.2})
    (hqual : ∃ x₀ : H, (∀ i ∈ s, ψ i x₀ ≠ ⊤) ∧
      ∀ i ∈ s, (∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ i w ≤ M) ∨
        ∀ j ∈ s, j ≠ i → ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ψ j w ≤ M)
    {x v : H} :
    v ∈ Optimization.erealSubdifferential (fun z ↦ ∑ i ∈ s, ψ i z) x ↔
      ∃ w : ι → H, (∀ i ∈ s, w i ∈ Optimization.erealSubdifferential (ψ i) x) ∧
        ∑ i ∈ s, w i = v := by
  rw [erealSubdifferential_sum_eq s ψ hbot hconv hqual x, Set.mem_finsetSum]
  exact ⟨fun ⟨w, hw, hsum⟩ ↦ ⟨w, fun i hi ↦ hw hi, hsum⟩,
    fun ⟨w, hw, hsum⟩ ↦ ⟨w, fun hi ↦ hw _ hi, hsum⟩⟩

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => simp [Finset.sum_insert hj, ih, EReal.coe_add]

/-- **Moreau–Rockafellar finite sum rule** (`sumofsubgradient`) for real-valued convex functions
on a real Hilbert space, assuming all but at most one summand are continuous at some `x₀`. -/
theorem hilbertSubdiff_sum_eq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (ψ : ι → H → ℝ)
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (ψ i))
    (hqual : ∃ x₀ : H,
      ∀ i ∈ s, ContinuousAt (ψ i) x₀ ∨ ∀ j ∈ s, j ≠ i → ContinuousAt (ψ j) x₀)
    (x : H) :
    Optimization.hilbertSubdiff (fun z ↦ ∑ i ∈ s, ψ i z) x =
      ∑ i ∈ s, Optimization.hilbertSubdiff (ψ i) x := by
  let ψE : ι → H → EReal := fun i z ↦ (ψ i z : EReal)
  have hbot : ∀ i ∈ s, ∀ z, ψE i z ≠ ⊥ := fun _ _ _ ↦ EReal.coe_ne_bot _
  have hconvE : ∀ i ∈ s, Convex ℝ {p : H × ℝ | ψE i p.1 ≤ p.2} := fun i hi ↦ by
    simpa [ψE] using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set H))
      (u := ψ i)).1 (hconv i hi)
  obtain ⟨x₀, hcont⟩ := hqual
  have hqualE : ∃ x₀' : H, (∀ i ∈ s, ψE i x₀' ≠ ⊤) ∧
      ∀ i ∈ s, ContinuousAt (ψE i) x₀' ∨ ∀ j ∈ s, j ≠ i → ContinuousAt (ψE j) x₀' := by
    refine ⟨x₀, fun _ _ ↦ EReal.coe_ne_top _, fun i hi ↦ ?_⟩
    rcases hcont i hi with hci | hcj
    · exact Or.inl (continuous_coe_real_ereal.continuousAt.comp hci)
    · exact Or.inr fun j hj hne ↦ continuous_coe_real_ereal.continuousAt.comp (hcj j hj hne)
  have hmain := erealSubdifferential_sum_eq_of_continuousAt s ψE hbot hconvE hqualE x
  have hfun : (fun z ↦ ∑ i ∈ s, ψE i z) = fun z ↦ ((∑ i ∈ s, ψ i z : ℝ) : EReal) :=
    funext fun z ↦ (coe_finset_sum_ereal s fun i ↦ ψ i z).symm
  rw [hfun] at hmain
  exact hmain

/-- **Moreau–Rockafellar finite sum rule** for continuous convex real-valued functions on a real
Hilbert space. -/
theorem hilbertSubdiff_sum_eq_of_continuous {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (ψ : ι → H → ℝ)
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (ψ i))
    (hcont : ∀ i ∈ s, Continuous (ψ i)) (x : H) :
    Optimization.hilbertSubdiff (fun z ↦ ∑ i ∈ s, ψ i z) x =
      ∑ i ∈ s, Optimization.hilbertSubdiff (ψ i) x :=
  hilbertSubdiff_sum_eq s ψ hconv ⟨0, fun i hi ↦ Or.inl (hcont i hi).continuousAt⟩ x

/-- **Moreau–Rockafellar finite sum rule** for real-valued convex functions on a
finite-dimensional real inner product space. -/
theorem hilbertSubdiff_sum_eq_finiteDimensional {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (s : Finset ι) (ψ : ι → H → ℝ)
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (ψ i)) (x : H) :
    Optimization.hilbertSubdiff (fun z ↦ ∑ i ∈ s, ψ i z) x =
      ∑ i ∈ s, Optimization.hilbertSubdiff (ψ i) x := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  exact hilbertSubdiff_sum_eq_of_continuous s ψ hconv
    (fun i hi ↦ continuousOn_univ.1 ((hconv i hi).continuousOn isOpen_univ)) x

/-- Explicit sum-of-subgradients membership equivalence for real-valued convex functions under
Rockafellar's continuity qualification. -/
theorem mem_hilbertSubdiff_sum_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Finset ι} {ψ : ι → H → ℝ}
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (ψ i))
    (hqual : ∃ x₀ : H,
      ∀ i ∈ s, ContinuousAt (ψ i) x₀ ∨ ∀ j ∈ s, j ≠ i → ContinuousAt (ψ j) x₀)
    {x v : H} :
    v ∈ Optimization.hilbertSubdiff (fun z ↦ ∑ i ∈ s, ψ i z) x ↔
      ∃ w : ι → H, (∀ i ∈ s, w i ∈ Optimization.hilbertSubdiff (ψ i) x) ∧
        ∑ i ∈ s, w i = v := by
  rw [hilbertSubdiff_sum_eq s ψ hconv hqual x, Set.mem_finsetSum]
  exact ⟨fun ⟨w, hw, hsum⟩ ↦ ⟨w, fun i hi ↦ hw hi, hsum⟩,
    fun ⟨w, hw, hsum⟩ ↦ ⟨w, fun hi ↦ hw _ hi, hsum⟩⟩

end MoreauRockafellarSum

end Papers.arxiv_2601_11555
