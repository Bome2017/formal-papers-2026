module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00125.FuzzyOptimization
public import Papers.arxiv_2603_00125.KKTExamples
public import Papers.arxiv_2603_00125.ScalarInvexExamples
public import Papers.arxiv_2603_00125.VectorOptimality

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Verified Counterexamples to Source Discrepancies (`arXiv:2603.00125v1`)

Self-contained compiling counterexamples on canonical Euclidean and fuzzy-interval carriers
witnessing each of the mathematical discrepancies and worked-example notes documented in
`README.md#formalization-notes`
for `arXiv:2603.00125v1`:

1. **Existential vs. universal Clarke subgradient quantifier** in scalar pseudoinvexity and
   `V`-pseudoinvexity (`negAbs1D`, `negAbsEta`, `negAbsFOP`).
2. **Zero scalarization weight vector `λ = 0`** in convex vector and fixed-level fuzzy weighted-sum
   sufficiency (`zeroWeightLinearVec`, `zeroWeightCrispFuzzy`).
3. **Nonsmooth componentwise pseudoinvexity vs. `V`-invexity** under a common kernel `η`
   (`pseudoNotVInvexVec`, `pseudoNotVInvexEta`).
4. **Fuzzy nondominance vs. uniform `∀ α ∈ [0, 1]` levelwise Pareto optimality** without endpoint
   comonotonicity (`clamp01`, `prop56CounterFOP`).
5. **Negative equality multiplier `ϑ_k < 0` with unweighted invex/quasiinvex equality constraints**
   in fuzzy KKT sufficiency (`eqSignCounterFOP`).
6. **Minor prose and worked-example sign/point notes** (`not_isInvexAtWRT_sq_revSub`,
   `not_isInvexAtWRT_fop1Constraint_four`, `not_isQuasiinvexAtWRT_fop3Constraint_zero_fop2Eta`).

## Main declarations

- **Discrepancy 1 (subgradient quantifier)**: `negAbs1D`, `negAbsEta`, `negAbsFOP`, `isLC_negAbs1D`,
  `zero_mem_clarkeGradSubdiff_negAbs1D_zero`, `exists_subgrad_negAbs1D_literal_pseudoinvex`,
  `exists_subgrad_negAbsVec_literal_vpseudoinvex`, `satisfiesKKTAt_negAbsFOP_zero`,
  `negAbs1D_erratum_counterexample`.
- **Discrepancy 2 (`λ = 0` scalarization)**: `zeroWeightLinearVec`, `zeroWeightCrispFuzzy`,
  `zero_weight_scalarization_counterexample`.
- **Discrepancy 3 (`IsVectorPseudoinvexOn` vs. `IsVInvexOn`)**: `pseudoNotVInvexVec`,
  `pseudoNotVInvexEta`, `isVectorLLCOn_pseudoNotVInvexVec`,
  `isVectorPseudoinvexOn_pseudoNotVInvexVec`, `not_isVInvexOn_pseudoNotVInvexVec`,
  `vectorPseudoinvex_not_vInvex_counterexample`.
- **Discrepancy 4 (`IsFNondominated` vs. `∀ α, VMP_α` efficiency)**: `clamp01`, `prop56CounterFOP`,
  `feasibleSet_prop56CounterFOP`, `isFuzzyLLCOn_prop56CounterFOP`,
  `fNondominated_not_forall_alpha_efficient_counterexample`.
- **Discrepancy 5 (`ϑ_k < 0` equality sign)**: `eqSignCounterFOP`, `feasibleSet_eqSignCounterFOP`,
  `convexOn_eqSignCounterFOP_eqCon`, `isLC_eqSignCounterFOP_eqCon`,
  `satisfiesKKTAt_eqSignCounterFOP_zero`, `eqSign_kkt_counterexample`.
- **Prose & worked-example notes**: `not_isInvexAtWRT_sq_revSub`,
  `not_isInvexAtWRT_fop1Constraint_four`, `not_isQuasiinvexAtWRT_fop3Constraint_zero_fop2Eta`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- `\label{def:PInvex}` (L325–333) & `\label{q}` (L587–591): `negAbs1D_erratum_counterexample`.
- `\label{sufnecpar_convex}` (L384–403) & `\label{prop:scalarToParetoFixed}`(1) (L989–991):
  `zero_weight_scalarization_counterexample`.
- `\label{pseudoisV}` (L602–608): `vectorPseudoinvex_not_vInvex_counterexample`.
- `\label{prop:weakFtoWeakPareto}` (L960–963):
  `fNondominated_not_forall_alpha_efficient_counterexample`.
- `\label{thm:Ant37}` (L1035–1058), `\label{thm:Ant38}` (L1059–1083), `\label{pseudoquasi}`
  (L1238–1261), `\label{Vinvquas}` (L1266–1290): `eqSign_kkt_counterexample`.
- L168, `\label{ex:FOP1}` (L1160), & Section 6.4 Example (L1305): `not_isInvexAtWRT_sq_revSub`,
  `not_isInvexAtWRT_fop1Constraint_four`, `not_isQuasiinvexAtWRT_fop3Constraint_zero_fop2Eta`.

## Formalization Notes

All sections below formally refute the literal unguarded source statements on non-degenerate
Euclidean problems satisfying every standing regularity, convexity, or compactness assumption (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

private lemma max_zero_sub_le_abs (a b : ℝ) : max 0 a - max 0 b ≤ |a - b| :=
  (max_sub_max_le_max 0 a 0 b).trans (by simp [le_abs_self])

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| :=
  abs_sub_le_iff.2 ⟨max_zero_sub_le_abs a b, (max_zero_sub_le_abs b a).trans_eq (abs_sub_comm b a)⟩

private lemma crisp_triangular_endpoints (v α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangularFuzzyNumber v v v le_rfl le_rfl).left α = v ∧
      (triangularFuzzyNumber v v v le_rfl le_rfl).right α = v := by
  rw [triangularFuzzyNumber_left _ _ _ _ _ hα, triangularFuzzyNumber_right _ _ _ _ _ hα]
  exact ⟨by ring, by ring⟩

private lemma hasStrictFDerivAt_coord0_one (u : EuclideanSpace ℝ (Fin 1)) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) u := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) p₀ u :=
    p₀.hasStrictFDerivAt
  have heq : p₀ = innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ)) := by
    ext v; rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp [p₀]
  rwa [heq] at hp

/-! ### 1. Subgradient Quantifier -/

section SubgradientQuantifierCounterexample

/-- Concave cusp `negAbs1D x = -|x₀|` on `EuclideanSpace ℝ (Fin 1)`. -/
def negAbs1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -|x 0|

/-- Definitional evaluation of `negAbs1D`. -/
@[simp]
theorem negAbs1D_def (x : EuclideanSpace ℝ (Fin 1)) : negAbs1D x = -|x 0| := by rfl

/-- Sign-flipping kernel `negAbsEta x u = (-1) e₀` if `u₀ < 0` and `(+1) e₀` otherwise. -/
noncomputable def negAbsEta (_ u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := by
  classical
  exact EuclideanSpace.single 0 (if u 0 < 0 then -1 else 1)

/-- Definitional evaluation of `negAbsEta`. -/
theorem negAbsEta_def (x u : EuclideanSpace ℝ (Fin 1)) :
    negAbsEta x u = by
      classical
      exact EuclideanSpace.single 0 (if u 0 < 0 then -1 else 1) := by rfl

/-- Unconstrained crisp fuzzy optimization problem minimizing `negAbs1D` on `ℝ¹`. -/
noncomputable def negAbsFOP : FuzzyOptProblem 1 0 0 where
  obj x := triangularFuzzyNumber (negAbs1D x) (negAbs1D x) (negAbs1D x) le_rfl le_rfl
  ineqCon := Fin.elim0
  eqCon := Fin.elim0

/-- `negAbs1D` is globally `1`-Lipschitz (`IsLC`), hence LLC on `Set.univ`. -/
theorem isLC_negAbs1D : IsLC negAbs1D := by
  refine isLC_iff.2 ⟨1, zero_lt_one, fun y z ↦ ?_⟩
  rw [one_mul, negAbs1D_def, negAbs1D_def, show -|y 0| - -|z 0| = |z 0| - |y 0| by ring,
    abs_sub_comm]
  exact (abs_abs_sub_abs_le_abs_sub (y 0) (z 0)).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0)

private lemma negAbs1D_eq_neg_norm :
    negAbs1D = -(fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖) := by
  ext x
  change -|x 0| = -‖x‖
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

/-- At `0`, `0 ∈ clarkeGradSubdiff negAbs1D 0` because `0` is a global maximizer of `negAbs1D`. -/
theorem zero_mem_clarkeGradSubdiff_negAbs1D_zero :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ clarkeGradSubdiff negAbs1D 0 := by
  refine zero_mem_clarkeGradSubdiff_of_isLocalMax (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [negAbs1D]

private lemma single_neg_one_mem_clarkeGradSubdiff_negAbs1D_zero :
    EuclideanSpace.single 0 (-1 : ℝ) ∈ clarkeGradSubdiff negAbs1D 0 := by
  rw [negAbs1D_eq_neg_norm, clarkeGradSubdiff_neg, Set.mem_neg, mem_clarkeGradSubdiff_iff,
    clarkeSubdiff_norm_zero, Set.mem_ofPred_eq, innerSL_apply_norm, norm_neg]
  rw [PiLp.norm_eq_of_L2]
  simp

private lemma exists_subgrad_inner_negAbsEta_eq_neg_one
    (x u : EuclideanSpace ℝ (Fin 1)) :
    ∃ ξ ∈ clarkeGradSubdiff negAbs1D u, ⟪ξ, negAbsEta x u⟫_ℝ = -1 := by
  classical
  rcases lt_trichotomy (u 0) 0 with hu_neg | hu_zero | hu_pos
  · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 0} :=
      isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
    have heq_on : EqOn negAbs1D (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        {z | z 0 < 0} := fun z hz ↦ by
      dsimp [negAbs1D]; rw [abs_of_neg hz, neg_neg]
    have hsub : clarkeGradSubdiff negAbs1D u = {EuclideanSpace.single 0 (1 : ℝ)} := by
      rw [clarkeGradSubdiff_eq_of_eqOn_open hopen hu_neg heq_on]
      exact (hasStrictFDerivAt_coord0_one u).clarkeGradSubdiff_eq_singleton
    refine ⟨EuclideanSpace.single 0 1, by rw [hsub]; rfl, ?_⟩
    rw [negAbsEta_def, EuclideanSpace.inner_single_left]
    simp [hu_neg]
  · have hu0 : u = 0 := by ext i; fin_cases i; exact hu_zero
    subst hu0
    refine ⟨EuclideanSpace.single 0 (-1 : ℝ), single_neg_one_mem_clarkeGradSubdiff_negAbs1D_zero,
      ?_⟩
    rw [negAbsEta_def, EuclideanSpace.inner_single_left]
    simp
  · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous
    have heq_on : EqOn negAbs1D (-(fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0))
        {z | 0 < z 0} := fun z hz ↦ by
      change -|z 0| = -z 0; rw [abs_of_pos hz]
    have hstrict : HasStrictFDerivAt (-(fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0))
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ))) u := by
      have hn := (hasStrictFDerivAt_coord0_one u).neg
      have hmap : -innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
          innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) := by
        ext v; simp [EuclideanSpace.inner_single_left]
      rwa [hmap] at hn
    have hsub : clarkeGradSubdiff negAbs1D u = {EuclideanSpace.single 0 (-1 : ℝ)} := by
      rw [clarkeGradSubdiff_eq_of_eqOn_open hopen hu_pos heq_on]
      exact hstrict.clarkeGradSubdiff_eq_singleton
    refine ⟨EuclideanSpace.single 0 (-1 : ℝ), by rw [hsub]; rfl, ?_⟩
    have hnot_neg : ¬ u 0 < 0 := not_lt.2 hu_pos.le
    rw [negAbsEta_def, EuclideanSpace.inner_single_left]
    simp [hnot_neg]

/-- `negAbs1D` satisfies the literal existential-subgradient wording `∃ ξ ∈ ∂_C f(u)` at every
pair `(x, u) ∈ ℝ¹ × ℝ¹`. -/
theorem exists_subgrad_negAbs1D_literal_pseudoinvex (x u : EuclideanSpace ℝ (Fin 1)) :
    ∃ ξ ∈ clarkeGradSubdiff negAbs1D u,
      0 ≤ ⟪ξ, negAbsEta x u⟫_ℝ → negAbs1D u ≤ negAbs1D x := by
  obtain ⟨ξ, hξ, hval⟩ := exists_subgrad_inner_negAbsEta_eq_neg_one x u
  exact ⟨ξ, hξ, fun h ↦ by linarith⟩

/-- The two-component map `(negAbs1D, negAbs1D)` satisfies the literal existential-subgradient
wording of `V`-pseudoinvexity with unit weights `β ≡ 1`. -/
theorem exists_subgrad_negAbsVec_literal_vpseudoinvex (x u : EuclideanSpace ℝ (Fin 1)) :
    ∃ ξ : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ i : Fin 2, ξ i ∈ clarkeGradSubdiff negAbs1D u) ∧
        (0 ≤ ∑ i : Fin 2, ⟪ξ i, negAbsEta x u⟫_ℝ →
          0 ≤ ∑ _i : Fin 2, (1 : ℝ) * (negAbs1D x - negAbs1D u)) := by
  obtain ⟨ξ₀, hξ₀, hval⟩ := exists_subgrad_inner_negAbsEta_eq_neg_one x u
  refine ⟨fun _ ↦ ξ₀, fun _ ↦ hξ₀, fun hsum ↦ ?_⟩
  rw [Fin.sum_univ_two, hval] at hsum
  linarith

/-- `negAbsFOP` satisfies the Clarke KKT conditions at `u = 0` with `λ₁ = λ₂ = 1` for every
`α ∈ [0, 1]`. -/
theorem satisfiesKKTAt_negAbsFOP_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    negAbsFOP.SatisfiesKKTAt 0 α 1 1 Fin.elim0 Fin.elim0 := by
  have hL : (fun x ↦ fuzzyLeft negAbsFOP.obj x α) = negAbs1D := by
    ext x; rw [fuzzyLeft_apply]; exact (crisp_triangular_endpoints (negAbs1D x) α hα).1
  have hR : (fun x ↦ fuzzyRight negAbsFOP.obj x α) = negAbs1D := by
    ext x; rw [fuzzyRight_apply]; exact (crisp_triangular_endpoints (negAbs1D x) α hα).2
  rw [FuzzyOptProblem.satisfiesKKTAt_iff, hL, hR]
  refine ⟨zero_lt_one, zero_lt_one, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0⟩
  have hact : negAbsFOP.activeFinset 0 = ∅ := Finset.eq_empty_of_isEmpty _
  rw [hact, Finset.sum_empty, Fintype.sum_empty, add_zero, add_zero]
  exact ⟨0, ⟨0, zero_mem_clarkeGradSubdiff_negAbs1D_zero, by simp⟩,
    0, ⟨0, zero_mem_clarkeGradSubdiff_negAbs1D_zero, by simp⟩, by simp⟩

/-- Combined counterexample refuting the literal existential subgradient quantifier: `negAbs1D` is
globally Lipschitz, satisfies the existential-`ξ` clauses and KKT at `0` for all `α ∈ [0, 1]`, yet
is neither invex nor minimized at `0`, and `0` is not weakly `f̃`-nondominated for `negAbsFOP`. -/
theorem negAbs1D_erratum_counterexample :
    IsLC negAbs1D ∧ IsLLCOn Set.univ negAbs1D ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ clarkeGradSubdiff negAbs1D 0 ∧
      (∀ x u, ∃ ξ ∈ clarkeGradSubdiff negAbs1D u,
        0 ≤ ⟪ξ, negAbsEta x u⟫_ℝ → negAbs1D u ≤ negAbs1D x) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, negAbsFOP.SatisfiesKKTAt 0 α 1 1 Fin.elim0 Fin.elim0) ∧
      ¬ IsInvexOn Set.univ negAbs1D ∧ ¬ IsMinOn negAbs1D Set.univ 0 ∧
      ¬ negAbsFOP.IsWeaklyFNondominated 0 := by
  have hnot_min : ¬ IsMinOn negAbs1D Set.univ 0 := by
    intro hmin
    have hle : negAbs1D 0 ≤ negAbs1D (EuclideanSpace.single 0 (1 : ℝ)) := hmin trivial
    simp [negAbs1D] at hle
    linarith
  have hnot_inv : ¬ IsInvexOn Set.univ negAbs1D := by
    intro hinv
    rcases isInvexOn_iff.1 hinv with ⟨_, η, hη⟩
    have hineq := (isInvexAtWRT_iff.1 (hη 0 trivial)).2
      (EuclideanSpace.single 0 (1 : ℝ)) trivial 0 zero_mem_clarkeGradSubdiff_negAbs1D_zero
    simp [negAbs1D] at hineq
    linarith
  have hnot_wnd : ¬ negAbsFOP.IsWeaklyFNondominated 0 := by
    rw [FuzzyOptProblem.isWeaklyFNondominated_iff]
    rintro ⟨_, hno⟩
    have hfeas : EuclideanSpace.single 0 (1 : ℝ) ∈ negAbsFOP.feasibleSet :=
      FuzzyOptProblem.mem_feasibleSet_iff.2
        (FuzzyOptProblem.isFeasible_iff.2 ⟨fun j ↦ j.elim0, fun k ↦ k.elim0⟩)
    refine hno ⟨EuclideanSpace.single 0 (1 : ℝ), hfeas, Or.inl fun α hα ↦ ?_⟩
    have hL0 : ∀ x, fuzzyLeft negAbsFOP.obj x α = negAbs1D x := fun x ↦ by
      rw [fuzzyLeft_apply]; exact (crisp_triangular_endpoints (negAbs1D x) α hα).1
    have hR0 : ∀ x, fuzzyRight negAbsFOP.obj x α = negAbs1D x := fun x ↦ by
      rw [fuzzyRight_apply]; exact (crisp_triangular_endpoints (negAbs1D x) α hα).2
    rw [hL0, hL0, hR0, hR0]
    simp [negAbs1D]
  exact ⟨isLC_negAbs1D, isLC_negAbs1D.isLLCOn, zero_mem_clarkeGradSubdiff_negAbs1D_zero,
    exists_subgrad_negAbs1D_literal_pseudoinvex, fun _ hα ↦ satisfiesKKTAt_negAbsFOP_zero hα,
    hnot_inv, hnot_min, hnot_wnd⟩

end SubgradientQuantifierCounterexample

/-! ### 2. Zero Weight `λ = 0` -/

section ZeroWeightCounterexample

/-- Convex linear biobjective map `F(x) = (x₀, x₀)` on `EuclideanSpace ℝ (Fin 1)`. -/
def zeroWeightLinearVec (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ := ![x 0, x 0]

/-- Definitional evaluation of `zeroWeightLinearVec`. -/
theorem zeroWeightLinearVec_def (x : EuclideanSpace ℝ (Fin 1)) :
    zeroWeightLinearVec x = ![x 0, x 0] := by rfl

/-- Crisp fuzzy-valued linear objective `f̃(x) = (x₀, x₀, x₀)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def zeroWeightCrispFuzzy (x : EuclideanSpace ℝ (Fin 1)) : FuzzyInterval :=
  triangularFuzzyNumber (x 0) (x 0) (x 0) le_rfl le_rfl

/-- Definitional evaluation of `zeroWeightCrispFuzzy`. -/
theorem zeroWeightCrispFuzzy_def (x : EuclideanSpace ℝ (Fin 1)) :
    zeroWeightCrispFuzzy x = triangularFuzzyNumber (x 0) (x 0) (x 0) le_rfl le_rfl := by rfl

/-- Counterexample for `λ = (0, 0) ∈ [0, 1]²`: on the convex set `Set.univ`, `u = e₀` minimizes
both `weightedObj ![0, 0] zeroWeightLinearVec` and
`scalarizedFuzzyObj zeroWeightCrispFuzzy α ![0, 0]` for all `α ∈ [0, 1]`, yet fails weak Pareto
optimality for both problems. -/
theorem zero_weight_scalarization_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let lam : Fin 2 → ℝ := ![0, 0]
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    Convex ℝ X ∧ (∀ i : Fin 2, ConvexOn ℝ X (fun x ↦ zeroWeightLinearVec x i)) ∧
      (∀ i : Fin 2, lam i ∈ Set.Icc (0 : ℝ) 1) ∧ u ∈ X ∧
      IsMinOn (weightedObj lam zeroWeightLinearVec) X u ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, IsMinOn (scalarizedFuzzyObj zeroWeightCrispFuzzy α lam) X u) ∧
      ¬ IsWeaklyEfficient X zeroWeightLinearVec u ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        ¬ IsWeaklyEfficient X (vmpAlphaObj zeroWeightCrispFuzzy α) u) := by
  dsimp only
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (fun x ↦ zeroWeightLinearVec x i) := fun i ↦ by
    fin_cases i <;>
      exact (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.convexOn convex_univ
  have hlam : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Fin.forall_fin_two]; norm_num
  have hmin_vec : IsMinOn (weightedObj ![0, 0] zeroWeightLinearVec) Set.univ
      (EuclideanSpace.single 0 1) := fun x _ ↦ by
    simp [weightedObj_apply, Fin.sum_univ_two]
  have hmin_fuz : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (scalarizedFuzzyObj zeroWeightCrispFuzzy α ![0, 0]) Set.univ
        (EuclideanSpace.single 0 1) := fun α _ x _ ↦ by
    simp [scalarizedFuzzyObj_apply]
  have hnot_wp : ¬ IsWeaklyEfficient Set.univ zeroWeightLinearVec
      (EuclideanSpace.single 0 1) := by
    rw [isWeaklyEfficient_vmp_iff]
    rintro ⟨_, hno⟩
    refine hno ⟨0, trivial, ?_⟩
    rw [Fin.forall_fin_two]; simp [zeroWeightLinearVec]
  have hnot_wp_fuz : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ¬ IsWeaklyEfficient Set.univ (vmpAlphaObj zeroWeightCrispFuzzy α)
        (EuclideanSpace.single 0 1) := fun α hα ↦ by
    rw [isWeaklyEfficient_vmp_iff]
    rintro ⟨_, hno⟩
    refine hno ⟨0, trivial, ?_⟩
    have hL0 : ∀ x, fuzzyLeft zeroWeightCrispFuzzy x α = x 0 := fun x ↦ by
      rw [fuzzyLeft_apply, zeroWeightCrispFuzzy_def]
      exact (crisp_triangular_endpoints (x 0) α hα).1
    have hR0 : ∀ x, fuzzyRight zeroWeightCrispFuzzy x α = x 0 := fun x ↦ by
      rw [fuzzyRight_apply, zeroWeightCrispFuzzy_def]
      exact (crisp_triangular_endpoints (x 0) α hα).2
    simp only [Fin.forall_fin_two, vmpAlphaObj_zero, vmpAlphaObj_one, hL0, hR0]
    simp
  exact ⟨convex_univ, hconv, hlam, trivial, hmin_vec, hmin_fuz, hnot_wp, hnot_wp_fuz⟩

end ZeroWeightCounterexample

/-! ### 3. Nonsmooth Componentwise Pseudoinvexity vs. `V`-Invexity -/

section VectorPseudoinvexNotVInvex

/-- Nonsmooth vector map `F(x) = (-x₀, max(0, x₀(1 - x₁)))` on `EuclideanSpace ℝ (Fin 2)`. -/
def pseudoNotVInvexVec (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![-(x 0), max 0 (x 0 * (1 - x 1))]

/-- Definitional evaluation of `pseudoNotVInvexVec`. -/
theorem pseudoNotVInvexVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    pseudoNotVInvexVec x = ![-(x 0), max 0 (x 0 * (1 - x 1))] := by rfl

/-- Common pseudoinvexity kernel `η(x; u) = (1, (2 + |1 - u₁|) / u₀)` (with `0` when `u₀ = 0`). -/
noncomputable def pseudoNotVInvexEta
    (_ u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![1, if u 0 = 0 then 0 else (2 + |1 - u 1|) / u 0]

/-- Definitional evaluation of `pseudoNotVInvexEta`. -/
theorem pseudoNotVInvexEta_def (x u : EuclideanSpace ℝ (Fin 2)) :
    pseudoNotVInvexEta x u = by
      classical
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![1, if u 0 = 0 then 0 else (2 + |1 - u 1|) / u 0] := by rfl

private lemma pseudoNotVInvexEta_apply_zero (x u : EuclideanSpace ℝ (Fin 2)) :
    pseudoNotVInvexEta x u 0 = 1 := by
  simp [pseudoNotVInvexEta]

private lemma pseudoNotVInvexEta_apply_one (x u : EuclideanSpace ℝ (Fin 2)) :
    pseudoNotVInvexEta x u 1 = by
      classical
      exact if u 0 = 0 then 0 else (2 + |1 - u 1|) / u 0 := by
  simp [pseudoNotVInvexEta]

private lemma hasStrictFDerivAt_prod_sub_one (u : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (1 - z 1))
      (innerSL ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - u 1, -(u 0)])) u := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let c₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  have hp₀ : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p₀ u :=
    p₀.hasStrictFDerivAt
  have hp₁ : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p₁ u :=
    p₁.hasStrictFDerivAt
  have hc₁ : HasStrictFDerivAt c₁ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u :=
    hasStrictFDerivAt_const (1 : ℝ) u
  have hmul := hp₀.mul (hc₁.sub hp₁)
  change HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (1 - z 1)) _ u at hmul
  have heq : u 0 • ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - p₁) +
        (c₁ - fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) u • p₀ =
      innerSL ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - u 1, -(u 0)]) := by
    ext v
    simp [p₀, p₁, c₁, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rwa [heq] at hmul

private lemma hasStrictFDerivAt_neg_coord0_two (u : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z 0))
      (innerSL ℝ (EuclideanSpace.single 0 (-1 : ℝ))) u := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hn := (p₀.hasStrictFDerivAt (x := u)).neg
  change HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z 0)) (-p₀) u at hn
  have heq : -p₀ = innerSL ℝ (EuclideanSpace.single 0 (-1 : ℝ)) := by
    ext v; rw [neg_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp [p₀]
  rwa [heq] at hn

/-- `pseudoNotVInvexVec` is componentwise locally Lipschitz on `Set.univ`. -/
theorem isVectorLLCOn_pseudoNotVInvexVec : IsVectorLLCOn Set.univ pseudoNotVInvexVec := by
  rw [isVectorLLCOn_iff, Fin.forall_fin_two]
  refine ⟨isLLCOn_iff.2 fun u _ ↦
      isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_neg_coord0_two u),
    isLLCOn_iff.2 fun u _ ↦ ?_⟩
  obtain ⟨K, hK, U, hU, hlip⟩ :=
    isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_prod_sub_one u)
  exact ⟨K, hK, U, hU, fun y hy z hz ↦
    (abs_max_zero_sub_le (y 0 * (1 - y 1)) (z 0 * (1 - z 1))).trans (hlip y hy z hz)⟩

/-- `pseudoNotVInvexVec` is componentwise pseudoinvex on `Set.univ` with respect to the common
kernel `pseudoNotVInvexEta`. -/
theorem isVectorPseudoinvexOn_pseudoNotVInvexVec :
    IsVectorPseudoinvexOn Set.univ pseudoNotVInvexVec := by
  classical
  have hllc := isVectorLLCOn_pseudoNotVInvexVec
  have hllc0 := isLLCOn_iff.1 ((isVectorLLCOn_iff.1 hllc) 0)
  have hllc1 := isLLCOn_iff.1 ((isVectorLLCOn_iff.1 hllc) 1)
  refine isVectorPseudoinvexOn_iff.2 ⟨hllc, pseudoNotVInvexEta, ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨isPseudoinvexOnWRT_iff.2 fun u _ ↦ isPseudoinvexAtWRT_iff.2 ⟨hllc0 u trivial,
      fun x _ ξ hξ hge ↦ ?_⟩,
    isPseudoinvexOnWRT_iff.2 fun u _ ↦ isPseudoinvexAtWRT_iff.2 ⟨hllc1 u trivial,
      fun x _ ξ hξ hge ↦ ?_⟩⟩
  · change ξ ∈ clarkeGradSubdiff (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0)) u at hξ
    rw [(hasStrictFDerivAt_neg_coord0_two u).clarkeGradSubdiff_eq_singleton,
      Set.mem_singleton_iff] at hξ
    subst hξ
    rw [EuclideanSpace.inner_single_left, pseudoNotVInvexEta_apply_zero] at hge
    norm_num at hge
  · by_cases hpos : 0 < u 0 * (1 - u 1)
    · have hu0_ne : u 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 * (1 - z 1)} :=
        isOpen_lt continuous_const <|
          (EuclideanSpace.proj (0 : Fin 2)).continuous.mul
            (continuous_const.sub (EuclideanSpace.proj (1 : Fin 2)).continuous)
      have heq_on : EqOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ pseudoNotVInvexVec y 1)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (1 - z 1))
          {z | 0 < z 0 * (1 - z 1)} := fun z hz ↦ max_eq_right (le_of_lt hz)
      rw [clarkeGradSubdiff_eq_of_eqOn_open hopen hpos heq_on,
        (hasStrictFDerivAt_prod_sub_one u).clarkeGradSubdiff_eq_singleton,
        Set.mem_singleton_iff] at hξ
      subst hξ
      rw [PiLp.inner_apply, Fin.sum_univ_two, pseudoNotVInvexEta_apply_zero,
        pseudoNotVInvexEta_apply_one] at hge
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.continuousLinearEquiv_symm_apply, RCLike.inner_apply, RCLike.conj_to_real] at hge
      split_ifs at hge with hz
      · exact absurd hz hu0_ne
      · have hcancel : -(u 0) * ((2 + |1 - u 1|) / u 0) = -(2 + |1 - u 1|) := by
          calc -(u 0) * ((2 + |1 - u 1|) / u 0) = -((2 + |1 - u 1|) / u 0 * u 0) := by ring
            _ = -(2 + |1 - u 1|) := by rw [div_mul_cancel₀ _ hu0_ne]
        linarith [le_abs_self (1 - u 1), hcancel]
    · have hle0 : u 0 * (1 - u 1) ≤ 0 := not_lt.1 hpos
      dsimp [pseudoNotVInvexVec]
      rw [max_eq_left hle0]
      exact le_max_left 0 _

private lemma single_zero_one_mem_clarkeGradSubdiff_pseudoNotVInvexVec_one :
    EuclideanSpace.single 0 (1 : ℝ) ∈
      clarkeGradSubdiff (fun y : EuclideanSpace ℝ (Fin 2) ↦ pseudoNotVInvexVec y 1) 0 := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let uSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ e.symm ![(k + 1 : ℝ)⁻¹, 0]
  let gSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ e.symm ![1, -(k + 1 : ℝ)⁻¹]
  have hinv_lim : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hu_lim : Tendsto uSeq atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
    have hp : Tendsto (fun k : ℕ ↦ (![(k + 1 : ℝ)⁻¹, 0] : Fin 2 → ℝ)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds, Fin.forall_fin_two]
      exact ⟨hinv_lim, tendsto_const_nhds⟩
    have hcomp := (e.symm.continuous.tendsto 0).comp hp
    rw [map_zero] at hcomp
    exact hcomp
  have hg_lim : Tendsto gSeq atTop (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) := by
    have hp : Tendsto (fun k : ℕ ↦ (![1, -(k + 1 : ℝ)⁻¹] : Fin 2 → ℝ)) atTop
        (𝓝 ![1, 0]) := by
      rw [tendsto_pi_nhds, Fin.forall_fin_two]
      exact ⟨tendsto_const_nhds, by simpa using hinv_lim.neg⟩
    have hsingle : e.symm ![1, 0] = EuclideanSpace.single 0 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [e]
    have hcomp := (e.symm.continuous.tendsto ![1, 0]).comp hp
    rwa [hsingle] at hcomp
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 * (1 - z 1)} :=
    isOpen_lt continuous_const <|
      (EuclideanSpace.proj (0 : Fin 2)).continuous.mul
        (continuous_const.sub (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have heq_on : EqOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ pseudoNotVInvexVec y 1)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (1 - z 1))
      {z | 0 < z 0 * (1 - z 1)} := fun z hz ↦ max_eq_right (le_of_lt hz)
  have hmem : ∀ᶠ k : ℕ in atTop,
      gSeq k ∈ clarkeGradSubdiff (fun y ↦ pseudoNotVInvexVec y 1) (uSeq k) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk_pos : 0 < uSeq k 0 * (1 - uSeq k 1) := by
      have hk0 : 0 < (k + 1 : ℝ)⁻¹ := inv_pos.2 (by positivity)
      simpa [uSeq, e] using hk0
    rw [clarkeGradSubdiff_eq_of_eqOn_open hopen hk_pos heq_on,
      (hasStrictFDerivAt_prod_sub_one (uSeq k)).clarkeGradSubdiff_eq_singleton,
      Set.mem_singleton_iff]
    ext i; fin_cases i <;> simp [uSeq, gSeq, e]
  have hlip1 := isLLCOn_iff.1 ((isVectorLLCOn_iff.1 isVectorLLCOn_pseudoNotVInvexVec) 1) 0 trivial
  exact mem_clarkeGradSubdiff_of_tendsto hlip1 hu_lim hg_lim hmem

/-- `pseudoNotVInvexVec` is not `V`-invex on `Set.univ`: no common kernel `η'` can satisfy both
component inequalities at `u = 0` and `x = (1, 2)`. -/
theorem not_isVInvexOn_pseudoNotVInvexVec : ¬ IsVInvexOn Set.univ pseudoNotVInvexVec := by
  intro hV
  rcases isVInvexOn_iff.1 hV with ⟨_, η', β, hβ_pos, hineq⟩
  let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  have h0_mem : EuclideanSpace.single 0 (-1 : ℝ) ∈
      clarkeGradSubdiff (fun y ↦ pseudoNotVInvexVec y 0) 0 := by
    change EuclideanSpace.single 0 (-1 : ℝ) ∈
      clarkeGradSubdiff (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0)) 0
    rw [(hasStrictFDerivAt_neg_coord0_two 0).clarkeGradSubdiff_eq_singleton]; rfl
  have hi0 := hineq x trivial 0 trivial 0 (EuclideanSpace.single 0 (-1 : ℝ)) h0_mem
  have hi1 := hineq x trivial 0 trivial 1 (EuclideanSpace.single 0 (1 : ℝ))
    single_zero_one_mem_clarkeGradSubdiff_pseudoNotVInvexVec_one
  rw [EuclideanSpace.inner_single_left] at hi0 hi1
  simp only [RCLike.conj_to_real, one_mul, neg_one_mul] at hi0 hi1
  have hdiff0 : pseudoNotVInvexVec x 0 - pseudoNotVInvexVec 0 0 = -1 := by
    simp [pseudoNotVInvexVec, x]
  have hdiff1 : pseudoNotVInvexVec x 1 - pseudoNotVInvexVec 0 1 = 0 := by
    dsimp [pseudoNotVInvexVec, x]
    norm_num
  rw [hdiff0] at hi0
  rw [hdiff1] at hi1
  have hβ0 : 0 < β x 0 0 := hβ_pos x trivial 0 trivial 0
  have hβ1 : 0 < β x 0 1 := hβ_pos x trivial 0 trivial 1
  have hpos_eta : 0 < η' x 0 0 := by nlinarith
  have hnonpos_eta : η' x 0 0 ≤ 0 := by nlinarith
  linarith

/-- Combined counterexample on the open set `Set.univ ⊆ ℝ²`: `pseudoNotVInvexVec` is LLC and
componentwise pseudoinvex with respect to a single kernel `η`, yet is not `V`-invex. -/
theorem vectorPseudoinvex_not_vInvex_counterexample :
    IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsVectorLLCOn Set.univ pseudoNotVInvexVec ∧
      IsVectorPseudoinvexOn Set.univ pseudoNotVInvexVec ∧
      ¬ IsVInvexOn Set.univ pseudoNotVInvexVec :=
  ⟨isOpen_univ, isVectorLLCOn_pseudoNotVInvexVec,
    isVectorPseudoinvexOn_pseudoNotVInvexVec, not_isVInvexOn_pseudoNotVInvexVec⟩

end VectorPseudoinvexNotVInvex

/-! ### 4. Fuzzy Nondominance vs. Levelwise Pareto Optimality -/

section FuzzyNondominanceCounterexample

/-- Unit-interval clamping function `clamp01 t = max 0 (min 1 t)`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Definitional evaluation of `clamp01`. -/
@[simp]
theorem clamp01_def (t : ℝ) : clamp01 t = max 0 (min 1 t) := by rfl

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma clamp01_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  rw [clamp01_def, min_eq_right ht.2, max_eq_right ht.1]

private lemma min_one_sub_le_abs (a b : ℝ) : min 1 a - min 1 b ≤ |a - b| := by
  rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self]; exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb]; linarith [le_abs_self (a - b)]
  · rw [min_eq_right ha, min_eq_left hb]; linarith [neg_le_abs (a - b)]
  · rw [min_eq_right ha, min_eq_right hb]; exact le_abs_self (a - b)

private lemma abs_clamp01_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| :=
  (abs_max_zero_sub_le (min 1 a) (min 1 b)).trans
    (abs_sub_le_iff.2 ⟨min_one_sub_le_abs a b,
      (min_one_sub_le_abs b a).trans_eq (abs_sub_comm b a)⟩)

/-- Counterexample FOP on `[0, 1] ⊆ ℝ¹` with triangular objective
`(-clamp01 x₀, clamp01 x₀, 2 - clamp01 x₀)`. -/
noncomputable def prop56CounterFOP : FuzzyOptProblem 1 2 0 where
  obj x := triangularFuzzyNumber (-clamp01 (x 0)) (clamp01 (x 0)) (2 - clamp01 (x 0))
    (by linarith [(clamp01_mem_Icc (x 0)).1]) (by linarith [(clamp01_mem_Icc (x 0)).2])
  ineqCon := ![fun x ↦ -(x 0), fun x ↦ x 0 - 1]
  eqCon := Fin.elim0

/-- The feasible set of `prop56CounterFOP` is `{x ∈ ℝ¹ | x₀ ∈ [0, 1]}`, which is nonempty,
compact, and convex. -/
theorem feasibleSet_prop56CounterFOP :
    prop56CounterFOP.feasibleSet = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} ∧
      prop56CounterFOP.feasibleSet.Nonempty ∧
      IsCompact prop56CounterFOP.feasibleSet ∧
      Convex ℝ prop56CounterFOP.feasibleSet := by
  have heq : prop56CounterFOP.feasibleSet =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp only [FuzzyOptProblem.mem_feasibleSet_iff, FuzzyOptProblem.isFeasible_iff,
      Fin.forall_fin_two, IsEmpty.forall_iff, and_true, Set.mem_ofPred_eq, Set.mem_Icc,
      prop56CounterFOP, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcomp : IsCompact prop56CounterFOP.feasibleSet := by
    rw [heq]
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset hclosed
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hconv : Convex ℝ prop56CounterFOP.feasibleSet := by
    rw [heq]
    exact (convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  exact ⟨heq, ⟨0, by rw [heq]; simp⟩, hcomp, hconv⟩

private lemma endpoints_prop56CounterFOP (x : EuclideanSpace ℝ (Fin 1)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyLeft prop56CounterFOP.obj x α = (2 * α - 1) * clamp01 (x 0) ∧
      fuzzyRight prop56CounterFOP.obj x α = 2 * (1 - α) + (2 * α - 1) * clamp01 (x 0) := by
  rw [fuzzyLeft_apply, fuzzyRight_apply]
  dsimp [prop56CounterFOP]
  rw [triangularFuzzyNumber_left _ _ _ _ _ hα, triangularFuzzyNumber_right _ _ _ _ _ hα]
  exact ⟨by ring, by ring⟩

/-- `prop56CounterFOP.obj` is fuzzy locally Lipschitz (`IsFuzzyLLCOn`) on `Set.univ`. -/
theorem isFuzzyLLCOn_prop56CounterFOP : IsFuzzyLLCOn Set.univ prop56CounterFOP.obj := by
  rw [isFuzzyLLCOn_iff]
  intro α hα
  have hL_eq : (fun x ↦ fuzzyLeft prop56CounterFOP.obj x α) =
      fun x ↦ (2 * α - 1) * clamp01 (x 0) := by
    ext x; exact (endpoints_prop56CounterFOP x hα).1
  have hR_eq : (fun x ↦ fuzzyRight prop56CounterFOP.obj x α) =
      fun x ↦ 2 * (1 - α) + (2 * α - 1) * clamp01 (x 0) := by
    ext x; exact (endpoints_prop56CounterFOP x hα).2
  rw [hL_eq, hR_eq]
  have hlip_base : ∀ y z : EuclideanSpace ℝ (Fin 1),
      |(2 * α - 1) * clamp01 (y 0) - (2 * α - 1) * clamp01 (z 0)| ≤
        (|2 * α - 1| + 1) * ‖y - z‖ := fun y z ↦ by
    rw [← mul_sub, abs_mul]
    calc |2 * α - 1| * |clamp01 (y 0) - clamp01 (z 0)|
        ≤ |2 * α - 1| * |y 0 - z 0| :=
          mul_le_mul_of_nonneg_left (abs_clamp01_sub_le (y 0) (z 0)) (abs_nonneg _)
      _ ≤ (|2 * α - 1| + 1) * |y 0 - z 0| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (|2 * α - 1| + 1) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0) (by positivity)
  have hLC_L : IsLC (fun x : EuclideanSpace ℝ (Fin 1) ↦ (2 * α - 1) * clamp01 (x 0)) :=
    isLC_iff.2 ⟨|2 * α - 1| + 1, by positivity, hlip_base⟩
  have hLC_R : IsLC (fun x : EuclideanSpace ℝ (Fin 1) ↦
      2 * (1 - α) + (2 * α - 1) * clamp01 (x 0)) :=
    isLC_iff.2 ⟨|2 * α - 1| + 1, by positivity, fun y z ↦ by
      simpa only [add_sub_add_left_eq_sub] using hlip_base y z⟩
  exact ⟨hLC_L.isLLCOn, hLC_R.isLLCOn⟩

/-- Counterexample at `u = (1 / 2) e₀`: `u` is both `f̃`-nondominated and weakly `f̃`-nondominated
for `prop56CounterFOP`, yet is neither Pareto optimal nor weakly Pareto optimal for `VMP_0`. -/
theorem fNondominated_not_forall_alpha_efficient_counterexample :
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    prop56CounterFOP.IsFNondominated u ∧
      prop56CounterFOP.IsWeaklyFNondominated u ∧
      ¬ IsEfficient prop56CounterFOP.feasibleSet (vmpAlphaObj prop56CounterFOP.obj 0) u ∧
      ¬ IsWeaklyEfficient prop56CounterFOP.feasibleSet (vmpAlphaObj prop56CounterFOP.obj 0) u := by
  dsimp only
  set u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  have hfeas_eq := feasibleSet_prop56CounterFOP.1
  have hu_mem : u ∈ prop56CounterFOP.feasibleSet := by
    rw [hfeas_eq]; simp [u]; norm_num
  have hu_clamp : clamp01 (u 0) = 1 / 2 :=
    clamp01_eq_of_mem_Icc (by simp [u]; norm_num)
  have hnd : prop56CounterFOP.IsFNondominated u := by
    rw [FuzzyOptProblem.isFNondominated_iff]
    refine ⟨hu_mem, ?_⟩
    rintro ⟨x, hx, hdom⟩
    have hx_Icc : x 0 ∈ Set.Icc (0 : ℝ) 1 := by rwa [hfeas_eq] at hx
    have hx_clamp : clamp01 (x 0) = x 0 := clamp01_eq_of_mem_Icc hx_Icc
    have h0 := hdom 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hdom 1 ⟨zero_le_one, le_rfl⟩
    have he_x0 := endpoints_prop56CounterFOP x (α := 0) ⟨le_rfl, zero_le_one⟩
    have he_u0 := endpoints_prop56CounterFOP u (α := 0) ⟨le_rfl, zero_le_one⟩
    have he_x1 := endpoints_prop56CounterFOP x (α := 1) ⟨zero_le_one, le_rfl⟩
    have he_u1 := endpoints_prop56CounterFOP u (α := 1) ⟨zero_le_one, le_rfl⟩
    rw [he_x0.1, he_x0.2, he_u0.1, he_u0.2, hx_clamp, hu_clamp] at h0
    rw [he_x1.1, he_x1.2, he_u1.1, he_u1.2, hx_clamp, hu_clamp] at h1
    rcases h0 with ⟨h0a, _⟩ | ⟨_, h0b⟩ <;> rcases h1 with ⟨h1a, _⟩ | ⟨_, h1b⟩ <;> linarith
  have hnot_wp0 : ¬ IsWeaklyEfficient prop56CounterFOP.feasibleSet
      (vmpAlphaObj prop56CounterFOP.obj 0) u := by
    rw [isWeaklyEfficient_vmp_iff]
    rintro ⟨_, hno⟩
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hx₁_mem : x₁ ∈ prop56CounterFOP.feasibleSet := by rw [hfeas_eq]; simp [x₁]
    have hx₁_clamp : clamp01 (x₁ 0) = 1 := clamp01_eq_of_mem_Icc (by simp [x₁])
    refine hno ⟨x₁, hx₁_mem, ?_⟩
    have he_x := endpoints_prop56CounterFOP x₁ (α := 0) ⟨le_rfl, zero_le_one⟩
    have he_u := endpoints_prop56CounterFOP u (α := 0) ⟨le_rfl, zero_le_one⟩
    simp only [Fin.forall_fin_two, vmpAlphaObj_zero, vmpAlphaObj_one, he_x.1, he_x.2,
      he_u.1, he_u.2, hx₁_clamp, hu_clamp]
    norm_num
  exact ⟨hnd, hnd.isWeaklyFNondominated,
    fun heff ↦ hnot_wp0 (isEfficient_implies_isWeaklyEfficient heff), hnot_wp0⟩

end FuzzyNondominanceCounterexample

/-! ### 5. Equality Multiplier `ϑ_k < 0` (`\label{thm:Ant37}`–`\label{Vinvquas}`) -/

section EqualityMultiplierSignCounterexample

/-- Equality-constrained crisp FOP on `ℝ¹` with convex equality constraint
`h₀(x) = max(0, x₀) + max(0, -x₀ - 1) = 0` (`X = [-1, 0]`). -/
noncomputable def eqSignCounterFOP : FuzzyOptProblem 1 0 1 where
  obj x := triangularFuzzyNumber (x 0) (x 0) (x 0) le_rfl le_rfl
  ineqCon := Fin.elim0
  eqCon := ![fun x ↦ max 0 (x 0) + max 0 (-(x 0) - 1)]

/-- The feasible set of `eqSignCounterFOP` is `{x ∈ ℝ¹ | x₀ ∈ [-1, 0]}`, which is nonempty,
compact, and convex. -/
theorem feasibleSet_eqSignCounterFOP :
    eqSignCounterFOP.feasibleSet = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 0} ∧
      eqSignCounterFOP.feasibleSet.Nonempty ∧
      IsCompact eqSignCounterFOP.feasibleSet ∧
      Convex ℝ eqSignCounterFOP.feasibleSet := by
  have heq : eqSignCounterFOP.feasibleSet =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 0} := by
    ext x
    simp only [FuzzyOptProblem.mem_feasibleSet_iff, FuzzyOptProblem.isFeasible_iff,
      IsEmpty.forall_iff, true_and, Fin.forall_fin_one, Set.mem_ofPred_eq, Set.mem_Icc,
      eqSignCounterFOP, Matrix.cons_val_zero]
    constructor
    · intro hsum
      have hm1 : max 0 (x 0) ≤ 0 := by linarith [le_max_left 0 (-(x 0) - 1)]
      have hm2 : max 0 (-(x 0) - 1) ≤ 0 := by linarith [le_max_left 0 (x 0)]
      exact ⟨by linarith [le_max_right 0 (-(x 0) - 1)], le_trans (le_max_right 0 (x 0)) hm1⟩
    · rintro ⟨hlo, hhi⟩
      rw [max_eq_left hhi, max_eq_left (by linarith), add_zero]
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 0} :=
    isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcomp : IsCompact eqSignCounterFOP.feasibleSet := by
    rw [heq]
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset hclosed
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hconv : Convex ℝ eqSignCounterFOP.feasibleSet := by
    rw [heq]
    exact (convex_Icc (-1 : ℝ) 0).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  exact ⟨heq, ⟨0, by rw [heq]; simp⟩, hcomp, hconv⟩

/-- The equality constraint `eqSignCounterFOP.eqCon 0` is convex on `ℝ¹`. -/
theorem convexOn_eqSignCounterFOP_eqCon :
    ConvexOn ℝ Set.univ (eqSignCounterFOP.eqCon 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp [eqSignCounterFOP]
  have hmax1 : max 0 (a * x 0 + b * y 0) ≤ a * max 0 (x 0) + b * max 0 (y 0) :=
    max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hlin : -(a * x 0 + b * y 0) - 1 = a * (-(x 0) - 1) + b * (-(y 0) - 1) := by
    calc -(a * x 0 + b * y 0) - 1 = -(a * x 0 + b * y 0) - (a + b) := by rw [hab]
      _ = a * (-(x 0) - 1) + b * (-(y 0) - 1) := by ring
  have hmax2 : max 0 (-(a * x 0 + b * y 0) - 1) ≤
      a * max 0 (-(x 0) - 1) + b * max 0 (-(y 0) - 1) := by
    rw [hlin]
    exact max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  linarith

/-- The equality constraint `eqSignCounterFOP.eqCon 0` is globally `2`-Lipschitz (`IsLC`). -/
theorem isLC_eqSignCounterFOP_eqCon : IsLC (eqSignCounterFOP.eqCon 0) := by
  refine isLC_iff.2 ⟨2, zero_lt_two, fun y z ↦ ?_⟩
  dsimp [eqSignCounterFOP]
  have hsplit : max 0 (y 0) + max 0 (-(y 0) - 1) - (max 0 (z 0) + max 0 (-(z 0) - 1)) =
      (max 0 (y 0) - max 0 (z 0)) + (max 0 (-(y 0) - 1) - max 0 (-(z 0) - 1)) := by ring
  rw [hsplit]
  have h1 := abs_max_zero_sub_le (y 0) (z 0)
  have h2 : |max 0 (-(y 0) - 1) - max 0 (-(z 0) - 1)| ≤ |y 0 - z 0| :=
    (abs_max_zero_sub_le (-(y 0) - 1) (-(z 0) - 1)).trans_eq
      (by rw [show -(y 0) - 1 - (-(z 0) - 1) = -(y 0 - z 0) by ring, abs_neg])
  have hnorm : |y 0 - z 0| ≤ ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
  linarith [abs_add_le (max 0 (y 0) - max 0 (z 0)) (max 0 (-(y 0) - 1) - max 0 (-(z 0) - 1))]

/-- At `u = 0`, `eqSignCounterFOP` satisfies the Clarke KKT conditions with `λ₁ = λ₂ = 1 / 2` and
negative equality multiplier `ϑ₀ = -1` for every `α ∈ [0, 1]`. -/
theorem satisfiesKKTAt_eqSignCounterFOP_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    eqSignCounterFOP.SatisfiesKKTAt 0 α (1 / 2) (1 / 2) Fin.elim0 ![-1] := by
  have hL : (fun x ↦ fuzzyLeft eqSignCounterFOP.obj x α) = fun x ↦ x 0 := by
    ext x; rw [fuzzyLeft_apply]; exact (crisp_triangular_endpoints (x 0) α hα).1
  have hR : (fun x ↦ fuzzyRight eqSignCounterFOP.obj x α) = fun x ↦ x 0 := by
    ext x; rw [fuzzyRight_apply]; exact (crisp_triangular_endpoints (x 0) α hα).2
  have hsub_obj : clarkeGradSubdiff (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 0 =
      {EuclideanSpace.single 0 (1 : ℝ)} :=
    (hasStrictFDerivAt_coord0_one 0).clarkeGradSubdiff_eq_singleton
  have hmem_eq : EuclideanSpace.single 0 (1 : ℝ) ∈
      clarkeGradSubdiff (eqSignCounterFOP.eqCon 0) 0 := by
    rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn convexOn_eqSignCounterFOP_eqCon,
      mem_convexGradSubdiff_iff]
    intro y
    rw [sub_zero, EuclideanSpace.inner_single_left]
    simp only [RCLike.conj_to_real, one_mul, eqSignCounterFOP, Matrix.cons_val_zero,
      PiLp.zero_apply, max_self, neg_zero, zero_sub]
    have h0 : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
    linarith [h0, le_max_left (0 : ℝ) (-(y 0) - 1), le_max_right (0 : ℝ) (y 0)]
  rw [FuzzyOptProblem.satisfiesKKTAt_iff, hL, hR]
  refine ⟨by norm_num, by norm_num, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0⟩
  have hact : eqSignCounterFOP.activeFinset 0 = ∅ := Finset.eq_empty_of_isEmpty _
  rw [hact, Finset.sum_empty, add_zero, Fin.sum_univ_one, Matrix.cons_val_zero]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨e₀, ?_, (-1 : ℝ) • e₀, ⟨e₀, hmem_eq, rfl⟩, ?_⟩
  · refine ⟨(1 / 2 : ℝ) • e₀, ⟨e₀, by rw [hsub_obj]; rfl, rfl⟩,
      (1 / 2 : ℝ) • e₀, ⟨e₀, by rw [hsub_obj]; rfl, rfl⟩, ?_⟩
    dsimp only
    rw [← add_smul]; norm_num
  · simp

/-- Combined counterexample at `u = 0` with `η(x; u) = x - u` and `ϑ₀ = -1 < 0`: all invex,
pseudoinvex, quasiinvex, `V`-invex, and KKT hypotheses hold across all `α ∈ [0, 1]` with unweighted
`h₀`, yet `0` fails weak `VMP_α` efficiency, weak `f̃`-nondominance, and `f̃`-nondominance. -/
theorem eqSign_kkt_counterexample :
    let X := eqSignCounterFOP.feasibleSet
    let η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u ↦ x - u
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧
      IsInvexAtWRT X (eqSignCounterFOP.eqCon 0) 0 η ∧
      IsPseudoinvexAtWRT X (eqSignCounterFOP.eqCon 0) 0 η ∧
      IsQuasiinvexAtWRT X (eqSignCounterFOP.eqCon 0) 0 η ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsInvexAtWRT X (fun x ↦ fuzzyLeft eqSignCounterFOP.obj x α) 0 η ∧
        IsInvexAtWRT X (fun x ↦ fuzzyRight eqSignCounterFOP.obj x α) 0 η ∧
        IsVectorPseudoinvexAtWRT X (vmpAlphaObj eqSignCounterFOP.obj α) 0 η ∧
        IsVInvexAtWRT X (vmpAlphaObj eqSignCounterFOP.obj α) 0 η ∧
        eqSignCounterFOP.SatisfiesKKTAt 0 α (1 / 2) (1 / 2) Fin.elim0 ![-1] ∧
        ¬ IsWeaklyEfficient X (vmpAlphaObj eqSignCounterFOP.obj α) 0) ∧
      ¬ eqSignCounterFOP.IsWeaklyFNondominated 0 ∧
      ¬ eqSignCounterFOP.IsFNondominated 0 := by
  dsimp only
  set X := eqSignCounterFOP.feasibleSet
  let η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ x - u
  have hfeas_eq := feasibleSet_eqSignCounterFOP.1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by
    change 0 ∈ eqSignCounterFOP.feasibleSet; rw [hfeas_eq]; simp
  have hinv_h : IsInvexAtWRT X (eqSignCounterFOP.eqCon 0) 0 η := by
    have hllc := isLC_eqSignCounterFOP_eqCon.isLLCOn (X₀ := X)
    refine isInvexAtWRT_iff.2 ⟨isLLCOn_iff.1 hllc 0 h0_mem, fun x _ ξ hξ ↦ ?_⟩
    rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn convexOn_eqSignCounterFOP_eqCon,
      mem_convexGradSubdiff_iff] at hξ
    linarith [hξ x]
  have hinv_coord : IsInvexAtWRT X (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 0 η := by
    refine isInvexAtWRT_iff.2
      ⟨isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_coord0_one 0),
        fun x _ ξ hξ ↦ ?_⟩
    rw [(hasStrictFDerivAt_coord0_one 0).clarkeGradSubdiff_eq_singleton,
      Set.mem_singleton_iff] at hξ
    subst hξ
    rw [EuclideanSpace.inner_single_left]; simp [η]
  have hxm1_mem : EuclideanSpace.single 0 (-1 : ℝ) ∈ X := by
    change EuclideanSpace.single 0 (-1 : ℝ) ∈ eqSignCounterFOP.feasibleSet
    rw [hfeas_eq]; simp
  have hα_all : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsInvexAtWRT X (fun x ↦ fuzzyLeft eqSignCounterFOP.obj x α) 0 η ∧
      IsInvexAtWRT X (fun x ↦ fuzzyRight eqSignCounterFOP.obj x α) 0 η ∧
      IsVectorPseudoinvexAtWRT X (vmpAlphaObj eqSignCounterFOP.obj α) 0 η ∧
      IsVInvexAtWRT X (vmpAlphaObj eqSignCounterFOP.obj α) 0 η ∧
      eqSignCounterFOP.SatisfiesKKTAt 0 α (1 / 2) (1 / 2) Fin.elim0 ![-1] ∧
      ¬ IsWeaklyEfficient X (vmpAlphaObj eqSignCounterFOP.obj α) 0 := by
    intro α hα
    have hL : (fun x ↦ fuzzyLeft eqSignCounterFOP.obj x α) = fun x ↦ x 0 := by
      ext x; rw [fuzzyLeft_apply]; exact (crisp_triangular_endpoints (x 0) α hα).1
    have hR : (fun x ↦ fuzzyRight eqSignCounterFOP.obj x α) = fun x ↦ x 0 := by
      ext x; rw [fuzzyRight_apply]; exact (crisp_triangular_endpoints (x 0) α hα).2
    have hinvL : IsInvexAtWRT X (fun x ↦ fuzzyLeft eqSignCounterFOP.obj x α) 0 η := hL ▸ hinv_coord
    have hinvR : IsInvexAtWRT X (fun x ↦ fuzzyRight eqSignCounterFOP.obj x α) 0 η :=
      hR ▸ hinv_coord
    have hvmp0 : (fun x ↦ vmpAlphaObj eqSignCounterFOP.obj α x 0) =
        fun x ↦ fuzzyLeft eqSignCounterFOP.obj x α := by
      ext x; exact vmpAlphaObj_zero _ _ _
    have hvmp1 : (fun x ↦ vmpAlphaObj eqSignCounterFOP.obj α x 1) =
        fun x ↦ fuzzyRight eqSignCounterFOP.obj x α := by
      ext x; exact vmpAlphaObj_one _ _ _
    have hinv_vec : ∀ i : Fin 2, IsInvexAtWRT X (fun x ↦ vmpAlphaObj eqSignCounterFOP.obj α x i)
        0 η := by
      rw [Fin.forall_fin_two]
      exact ⟨hvmp0 ▸ hinvL, hvmp1 ▸ hinvR⟩
    have hpseudo_vec : IsVectorPseudoinvexAtWRT X (vmpAlphaObj eqSignCounterFOP.obj α) 0 η :=
      isVectorPseudoinvexAtWRT_iff.2 fun i ↦ (hinv_vec i).isPseudoinvexAtWRT
    have hv_vec : IsVInvexAtWRT X (vmpAlphaObj eqSignCounterFOP.obj α) 0 η :=
      isVInvexAtWRT_of_forall_isInvexAtWRT hinv_vec
    have hnot_wp : ¬ IsWeaklyEfficient X (vmpAlphaObj eqSignCounterFOP.obj α) 0 := by
      rw [isWeaklyEfficient_vmp_iff]
      rintro ⟨_, hno⟩
      refine hno ⟨EuclideanSpace.single 0 (-1 : ℝ), hxm1_mem, ?_⟩
      simp only [Fin.forall_fin_two, vmpAlphaObj_zero, vmpAlphaObj_one, congrFun hL, congrFun hR]
      simp
    exact ⟨hinvL, hinvR, hpseudo_vec, hv_vec, satisfiesKKTAt_eqSignCounterFOP_zero hα, hnot_wp⟩
  have hnot_wnd : ¬ eqSignCounterFOP.IsWeaklyFNondominated 0 := by
    rw [FuzzyOptProblem.isWeaklyFNondominated_iff]
    rintro ⟨_, hno⟩
    refine hno ⟨EuclideanSpace.single 0 (-1 : ℝ), hxm1_mem, Or.inl fun α hα ↦ ?_⟩
    have hL0 : ∀ x, fuzzyLeft eqSignCounterFOP.obj x α = x 0 := fun x ↦ by
      rw [fuzzyLeft_apply]; exact (crisp_triangular_endpoints (x 0) α hα).1
    have hR0 : ∀ x, fuzzyRight eqSignCounterFOP.obj x α = x 0 := fun x ↦ by
      rw [fuzzyRight_apply]; exact (crisp_triangular_endpoints (x 0) α hα).2
    rw [hL0, hL0, hR0, hR0]
    simp
  exact ⟨h0_mem, hinv_h, hinv_h.isPseudoinvexAtWRT, hinv_h.isQuasiinvexAtWRT, hα_all, hnot_wnd,
    fun hnd ↦ hnot_wnd hnd.isWeaklyFNondominated⟩

end EqualityMultiplierSignCounterexample

/-! ### 6. Witnesses for Minor Prose and Worked-Example Notes (`README.md#formalization-notes`
§6) -/

section MinorNotesWitnesses

/-- Companion witness to `isInvexOn_of_convexOn_univ` (`README.md#formalization-notes` §6,
`paper1__1___1_.tex` L168):
`f(x) = x₀²` is convex on `ℝ¹`, yet fails `IsInvexAtWRT` at `u = e₀` under the reversed kernel
`η(x; u) = u - x`. -/
theorem not_isInvexAtWRT_sq_revSub :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) ∧
      ¬ IsInvexAtWRT Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
        (EuclideanSpace.single 0 (1 : ℝ)) (fun x u ↦ u - x) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun hinv ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      calc a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2
          = (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - (a * x 0 + b * y 0) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (x 0 - y 0) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
  · have hsub : EuclideanSpace.single 0 (2 : ℝ) ∈
        clarkeGradSubdiff (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
          (EuclideanSpace.single 0 (1 : ℝ)) := by
      refine convexGradSubdiff_subset_clarkeGradSubdiff _ _ (mem_convexGradSubdiff_iff.2 fun y ↦ ?_)
      rw [EuclideanSpace.inner_single_left]
      simp only [RCLike.conj_to_real, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
      nlinarith [sq_nonneg (y 0 - 1)]
    have hle := (isInvexAtWRT_iff.1 hinv).2 0 trivial _ hsub
    rw [EuclideanSpace.inner_single_left] at hle
    simp only [RCLike.conj_to_real, PiLp.sub_apply, PiLp.zero_apply,
      PiLp.single_apply, ↓reduceIte] at hle
    norm_num at hle

/-- Pointwise-vs.-all-`u` note for Example `\label{ex:FOP1}` (`README.md#formalization-notes` §6,
`paper1__1___1_.tex` L1160): while `fop1Constraint` (`x₀² - 5 x₀`) is invex at the KKT point
`u = 0` on `fop1.feasibleSet = [0, 5]`, at `u = 4 e₀ ∈ fop1.feasibleSet` it fails `IsInvexAtWRT`
with respect to `fop1Eta` (witnessed at `x = 3 e₀ ∈ fop1.feasibleSet`). -/
theorem not_isInvexAtWRT_fop1Constraint_four :
    EuclideanSpace.single 0 (4 : ℝ) ∈ fop1.feasibleSet ∧
      ¬ IsInvexAtWRT fop1.feasibleSet fop1Constraint (EuclideanSpace.single 0 (4 : ℝ)) fop1Eta := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (4 : ℝ)
  have hu : u ∈ fop1.feasibleSet := by rw [fop1_feasibleSet_eq]; simp [u]; norm_num
  refine ⟨hu, fun hinv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 : ℝ)
  have hx : x ∈ fop1.feasibleSet := by rw [fop1_feasibleSet_eq]; simp [x]; norm_num
  have hsub : EuclideanSpace.single 0 (3 : ℝ) ∈ clarkeGradSubdiff fop1Constraint u := by
    refine convexGradSubdiff_subset_clarkeGradSubdiff _ _ (mem_convexGradSubdiff_iff.2 fun y ↦ ?_)
    rw [EuclideanSpace.inner_single_left, fop1Constraint_def, fop1Constraint_def]
    simp only [RCLike.conj_to_real, PiLp.sub_apply, u, PiLp.single_apply, ↓reduceIte]
    nlinarith [sq_nonneg (y 0 - 4)]
  have hle := (isInvexAtWRT_iff.1 hinv).2 x hx _ hsub
  rw [EuclideanSpace.inner_single_left, fop1Eta_def, fop1Constraint_def, fop1Constraint_def] at hle
  simp only [RCLike.conj_to_real, x, PiLp.single_apply, ↓reduceIte] at hle
  have habs3 : |(3 : ℝ)| = 3 := by norm_num
  have habs4 : |(4 : ℝ)| = 4 := by norm_num
  rw [habs3, habs4, show (3 : ℝ) ^ 2 + 3 + 1 = 13 by norm_num,
    show (4 : ℝ) ^ 2 + 4 + 1 = 21 by norm_num] at hle
  have hlog_div : Real.log 21 - Real.log 13 = Real.log (21 / 13 : ℝ) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  have hlog_ub : Real.log (21 / 13 : ℝ) ≤ 8 / 13 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 13)]
  linarith

/-- Kernel-reference note for the Section 6.4 worked example (`README.md#formalization-notes` §6,
`paper1__1___1_.tex` L1305): at `u = 0 ∈ fop3.feasibleSet`, `fop3Constraint` fails
`IsQuasiinvexAtWRT` with respect to the negative kernel `fop2Eta` (`-x₀² - 1 + u₀`) from Example
`\label{5.2.6}` because `-e₀ ∈ clarkeGradSubdiff fop3Constraint 0` satisfies
`⟪-e₀, fop2Eta 0 0⟫_ℝ = 1 > 0`. -/
theorem not_isQuasiinvexAtWRT_fop3Constraint_zero_fop2Eta :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ fop3.feasibleSet ∧
      ¬ IsQuasiinvexAtWRT fop3.feasibleSet fop3Constraint 0 fop2Eta := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ fop3.feasibleSet := by
    rw [fop3_feasibleSet_eq]; simp
  refine ⟨h0, fun hq ↦ ?_⟩
  have hsub : EuclideanSpace.single 0 (-1 : ℝ) ∈ clarkeGradSubdiff fop3Constraint 0 := by
    rw [clarkeGradSubdiff_fop3Constraint_zero]; simp
  have hle := (isQuasiinvexAtWRT_iff.1 hq).2 0 h0 _ hsub le_rfl
  rw [EuclideanSpace.inner_single_left, fop2Eta_def] at hle
  simp only [RCLike.conj_to_real, PiLp.zero_apply, PiLp.single_apply, ↓reduceIte] at hle
  norm_num at hle

end MinorNotesWitnesses

end Papers.arxiv_2603_00125
