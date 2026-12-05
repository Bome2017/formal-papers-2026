module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.Models
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Quadratic Behavior Curve, Synchrony Witness, and Local Correlator Model

Explicit quadratic family $p_\alpha \in \mathbb{R}^{64}$, discrete parameter sequence $\alpha_m
= 2 - 2 / m$, affine synchrony
witness functional $F(p, \alpha)$, classical local realization of the
accumulation point $p_2$ (, first claim), Bell nonlocality of
$p_\alpha$ for $1 < \alpha < 2$ coupled with an explicit classical local model matching all binary
correlators, and the canonical
semialgebraicity predicate `IsSemialgebraicBehaviorSet` on `BipartiteCorrelation`.

## Main declarations

* `Papers.arxiv_2609_18865.curveU`, `Papers.arxiv_2609_18865.curveV`,
  `Papers.arxiv_2609_18865.curveBehavior`, `Papers.arxiv_2609_18865.curvePoly`,
  `Papers.arxiv_2609_18865.discreteAlpha`:
  quadratic behavior family $p_\alpha$, multivariate polynomial coordinates, and $\alpha_m = 2 -
  2/m$.
* `Papers.arxiv_2609_18865.witnessF`, `Papers.arxiv_2609_18865.witnessF_curveBehavior`,
  `Papers.arxiv_2609_18865.isSynchronous_curveBehavior`,
  `Papers.arxiv_2609_18865.isNonsignaling_curveBehavior`:
  affine witness functional $F(p, \alpha)$ and structural properties of $p_\alpha$.
* `Papers.arxiv_2609_18865.curveBehavior_two_mem_localCorrelations`:
  classical Bell-local realization of $p_2$ via uniform two-element subsets of `{0, 1, 2, 3}`.
* `Papers.arxiv_2609_18865.curveBehavior_not_mem_localCorrelations`,
  `Papers.arxiv_2609_18865.curveOffDiagCorrelator`,
  `Papers.arxiv_2609_18865.localCorrelatorModel`,
  `Papers.arxiv_2609_18865.localCorrelatorModel_mem_localCorrelations`,
  `Papers.arxiv_2609_18865.binaryCorrelator_localCorrelatorModel_eq`:
  Proposition  (Bell nonlocality of $p_\alpha$ on `(1, 2)` vs.
  classical local realizability of its binary correlator matrix with zero single-party means).
* `Papers.arxiv_2609_18865.IsSemialgebraicBehaviorSet`:
  canonical semialgebraicity of subsets of `BipartiteCorrelation X Y A B`.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`, , , ,
  , ,  (first claim),
  .

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra Topology
open CStarAlgebra Filter Set

namespace Papers.arxiv_2609_18865

/-! ### Semialgebraicity on Bipartite Behavior Spaces -/

/-- A set `C` of bipartite behaviors is *semialgebraic* over `ℝ` if its flattened coordinate image
in `(X × Y × A × B) → ℝ` satisfies `TauCeti.IsSemialgebraic`. -/
def IsSemialgebraicBehaviorSet {X Y A B : Type*}
    (C : Set (BipartiteCorrelation X Y A B)) : Prop :=
  TauCeti.IsSemialgebraic (behaviorFlattenEquiv X Y A B '' C)

/-- Definitional unfolding of `IsSemialgebraicBehaviorSet`. -/
theorem isSemialgebraicBehaviorSet_def {X Y A B : Type*}
    (C : Set (BipartiteCorrelation X Y A B)) :
    IsSemialgebraicBehaviorSet C =
      TauCeti.IsSemialgebraic (behaviorFlattenEquiv X Y A B '' C) := by rfl

/-- Characterization of `IsSemialgebraicBehaviorSet` via `(behaviorFlattenEquiv ...).symm ⁻¹' C`. -/
@[simp, grind =]
theorem isSemialgebraicBehaviorSet_iff {X Y A B : Type*}
    {C : Set (BipartiteCorrelation X Y A B)} :
    IsSemialgebraicBehaviorSet C ↔
      TauCeti.IsSemialgebraic ((behaviorFlattenEquiv X Y A B).symm ⁻¹' C) := by
  have heq : behaviorFlattenEquiv X Y A B '' C =
      (behaviorFlattenEquiv X Y A B).symm ⁻¹' C := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro hv; exact ⟨(behaviorFlattenEquiv X Y A B).symm v, hv, by simp⟩
  exact heq ▸ Iff.rfl

/-- `IsSemialgebraicBehaviorSet` is invariant under reindexing `(X × Y × A × B)` by any equivalence
`e : σ ≃ X × Y × A × B` (such as `Fin 64 ≃ Input4 × Input4 × Output2 × Output2`). -/
theorem isSemialgebraicBehaviorSet_iff_equiv {X Y A B σ : Type*}
    (e : σ ≃ X × Y × A × B) (C : Set (BipartiteCorrelation X Y A B)) :
    IsSemialgebraicBehaviorSet C ↔
      TauCeti.IsSemialgebraic
        {w : σ → ℝ | (behaviorFlattenEquiv X Y A B).symm (w ∘ e.symm) ∈ C} := by
  rw [isSemialgebraicBehaviorSet_iff]
  exact (TauCeti.isSemialgebraic_preimage_comp_equiv e.symm).symm

/-! ### The Quadratic Curve $p_\alpha$ and Discrete Parameters $\alpha_m = 2 - 2/m$ -/

/-- Outcome-`1` marginal parameter $u(\alpha) = \alpha / 4$ (`eq:uv`). -/
def curveU (α : ℝ) : ℝ := α / 4

/-- Definitional formula for `curveU`. -/
theorem curveU_def (α : ℝ) : curveU α = α / 4 := by rfl

/-- Distinct-input `(1, 1)` parameter $v(\alpha) = \alpha(\alpha - 1) / 12$ (`eq:uv`). -/
def curveV (α : ℝ) : ℝ := α * (α - 1) / 12

/-- Definitional formula for `curveV`. -/
theorem curveV_def (α : ℝ) : curveV α = α * (α - 1) / 12 := by rfl

/-- The quadratic curve of behaviors $p_\alpha \in \mathbb{R}^{4 \times 4 \times 2 \times 2}$
(`eq:curve`, `supp:eq:curve`). -/
def curveBehavior (α : ℝ) : BipartiteCorrelation Input4 Input4 Output2 Output2 :=
  fun i j a b ↦
    if i = j then
      match a, b with
      | 1, 1 => curveU α
      | 1, 0 => 0
      | 0, 1 => 0
      | 0, 0 => 1 - curveU α
    else
      match a, b with
      | 1, 1 => curveV α
      | 1, 0 => curveU α - curveV α
      | 0, 1 => curveU α - curveV α
      | 0, 0 => 1 - 2 * curveU α + curveV α

@[simp, grind =]
theorem curveBehavior_diag_one_one (α : ℝ) (i : Input4) :
    curveBehavior α i i 1 1 = α / 4 := by
  simp [curveBehavior, curveU]

@[simp, grind =]
theorem curveBehavior_diag_one_zero (α : ℝ) (i : Input4) :
    curveBehavior α i i 1 0 = 0 := by
  simp [curveBehavior]

@[simp, grind =]
theorem curveBehavior_diag_zero_one (α : ℝ) (i : Input4) :
    curveBehavior α i i 0 1 = 0 := by
  simp [curveBehavior]

@[simp, grind =]
theorem curveBehavior_diag_zero_zero (α : ℝ) (i : Input4) :
    curveBehavior α i i 0 0 = 1 - α / 4 := by
  simp [curveBehavior, curveU]

@[simp, grind =]
theorem curveBehavior_offDiag_one_one (α : ℝ) {i j : Input4} (hij : i ≠ j) :
    curveBehavior α i j 1 1 = α * (α - 1) / 12 := by
  simp [curveBehavior, curveV, hij]

@[simp, grind =]
theorem curveBehavior_offDiag_one_zero (α : ℝ) {i j : Input4} (hij : i ≠ j) :
    curveBehavior α i j 1 0 = α * (4 - α) / 12 := by
  simp only [curveBehavior, hij, ↓reduceIte, curveU, curveV]
  ring

@[simp, grind =]
theorem curveBehavior_offDiag_zero_one (α : ℝ) {i j : Input4} (hij : i ≠ j) :
    curveBehavior α i j 0 1 = α * (4 - α) / 12 := by
  simp only [curveBehavior, hij, ↓reduceIte, curveU, curveV]
  ring

@[simp, grind =]
theorem curveBehavior_offDiag_zero_zero (α : ℝ) {i j : Input4} (hij : i ≠ j) :
    curveBehavior α i j 0 0 = (3 - α) * (4 - α) / 12 := by
  simp only [curveBehavior, hij, ↓reduceIte, curveU, curveV]
  ring

/-- Multivariate (1-variable) polynomial representation of each coordinate of `curveBehavior`. -/
def curvePoly (q : Input4 × Input4 × Output2 × Output2) : MvPolynomial (Fin 1) ℝ :=
  let X₀ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let uP : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (1 / 4 : ℝ) * X₀
  let vP : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (1 / 12 : ℝ) * X₀ * (X₀ - 1)
  if q.1 = q.2.1 then
    match q.2.2.1, q.2.2.2 with
    | 1, 1 => uP
    | 1, 0 => 0
    | 0, 1 => 0
    | 0, 0 => 1 - uP
  else
    match q.2.2.1, q.2.2.2 with
    | 1, 1 => vP
    | 1, 0 => uP - vP
    | 0, 1 => uP - vP
    | 0, 0 => 1 - MvPolynomial.C 2 * uP + vP

/-- Evaluating `curvePoly q` at `(fun _ : Fin 1 ↦ α)` recovers the `q`-coordinate of
`curveBehavior α`. -/
@[simp]
theorem eval_curvePoly (α : ℝ) (q : Input4 × Input4 × Output2 × Output2) :
    MvPolynomial.eval (fun _ : Fin 1 ↦ α) (curvePoly q) =
      behaviorFlattenEquiv Input4 Input4 Output2 Output2 (curveBehavior α) q := by
  rcases q with ⟨i, j, a, b⟩
  rw [behaviorFlattenEquiv_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp [curvePoly] <;> ring
  · fin_cases a <;> fin_cases b <;> simp [curvePoly, hij] <;> ring

/-- Continuity of `α ↦ curveBehavior α`. -/
theorem continuous_curveBehavior : Continuous curveBehavior := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      curveBehavior_diag_zero_zero, curveBehavior_diag_zero_one, curveBehavior_diag_one_zero,
      curveBehavior_diag_one_one]
    · exact continuous_const.sub (continuous_id.div_const 4)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id.div_const 4
  · fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      curveBehavior_offDiag_zero_zero _ hij, curveBehavior_offDiag_zero_one _ hij,
      curveBehavior_offDiag_one_zero _ hij, curveBehavior_offDiag_one_one _ hij]
    · exact ((continuous_const.sub continuous_id).mul
        (continuous_const.sub continuous_id)).div_const 12
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).div_const 12
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).div_const 12
    · exact (continuous_id.mul (continuous_id.sub continuous_const)).div_const 12

/-- Discrete parameter sequence $\alpha_m = 2 - 2 / m$ (`thm:main`, `supp:cor:dimension`). -/
def discreteAlpha (m : ℕ) : ℝ := 2 - 2 / (m : ℝ)

/-- Definitional formula for `discreteAlpha`. -/
theorem discreteAlpha_def (m : ℕ) : discreteAlpha m = 2 - 2 / (m : ℝ) := by rfl

/-- For every `m ≥ 3`, `discreteAlpha m ∈ (1, 2)`. -/
theorem discreteAlpha_mem_Ioo {m : ℕ} (hm : 3 ≤ m) :
    discreteAlpha m ∈ Set.Ioo (1 : ℝ) 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Set.mem_Ioo, discreteAlpha_def]
  constructor
  · have hlt : (2 : ℝ) / m < 1 := (div_lt_one hm_pos).mpr (by linarith)
    linarith
  · have hpos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
    linarith

/-- `discreteAlpha` is strictly increasing on `{m : ℕ | 1 ≤ m}`. -/
theorem strictMonoOn_discreteAlpha : StrictMonoOn discreteAlpha {m : ℕ | 1 ≤ m} := by
  intro m₁ hm₁ m₂ hm₂ hlt
  have h1 : (0 : ℝ) < m₁ := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm₁)
  have hltR : (m₁ : ℝ) < m₂ := by exact_mod_cast hlt
  rw [discreteAlpha_def, discreteAlpha_def]
  have hdiv : (2 : ℝ) / m₂ < 2 / m₁ := div_lt_div_of_pos_left two_pos h1 hltR
  linarith

/-- `discreteAlpha m = 2 - 2 / m → 2` as `m → ∞`. -/
theorem tendsto_discreteAlpha_atTop : Tendsto discreteAlpha atTop (𝓝 2) := by
  have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub h0
  rw [sub_zero] at h
  exact h

/-- $p_{\alpha_m} \to p_2$ as $m \to \infty$ (`supp:cor:dimension`). -/
theorem tendsto_curveBehavior_discreteAlpha :
    Tendsto (fun m : ℕ ↦ curveBehavior (discreteAlpha m)) atTop (𝓝 (curveBehavior 2)) :=
  (continuous_curveBehavior.tendsto 2).comp tendsto_discreteAlpha_atTop

/-! ### Synchrony, Nonsignaling, and the Affine Witness $F(p, \alpha)$ -/

/-- `curveBehavior α` is synchronous for every `α : ℝ`. -/
theorem isSynchronous_curveBehavior (α : ℝ) : IsSynchronous (curveBehavior α) := by
  rw [isSynchronous_binary_iff]
  intro i
  exact ⟨curveBehavior_diag_one_zero α i, curveBehavior_diag_zero_one α i⟩

/-- Alice's outcome-`1` marginal on `curveBehavior α` equals `α / 4` for all inputs `i, j`. -/
theorem aliceMarginal_curveBehavior_one (α : ℝ) (i j : Input4) :
    (∑ b : Output2, curveBehavior α i j 1 b) = α / 4 := by
  rw [Fin.sum_univ_two]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]; ring

/-- Bob's outcome-`1` marginal on `curveBehavior α` equals `α / 4` for all inputs `i, j`. -/
theorem bobMarginal_curveBehavior_one (α : ℝ) (i j : Input4) :
    (∑ a : Output2, curveBehavior α i j a 1) = α / 4 := by
  rw [Fin.sum_univ_two]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]; ring

/-- Alice's outcome-`0` marginal on `curveBehavior α` equals `1 - α / 4` for all inputs `i, j`. -/
theorem aliceMarginal_curveBehavior_zero (α : ℝ) (i j : Input4) :
    (∑ b : Output2, curveBehavior α i j 0 b) = 1 - α / 4 := by
  rw [Fin.sum_univ_two]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]; ring

/-- Bob's outcome-`0` marginal on `curveBehavior α` equals `1 - α / 4` for all inputs `i, j`. -/
theorem bobMarginal_curveBehavior_zero (α : ℝ) (i j : Input4) :
    (∑ a : Output2, curveBehavior α i j a 0) = 1 - α / 4 := by
  rw [Fin.sum_univ_two]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]; ring

/-- For `α ∈ [1, 2]`, `curveBehavior α` is nonnegative, normalized, and nonsignaling. -/
theorem isNonsignaling_curveBehavior {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) :
    IsNonsignaling (curveBehavior α) := by
  rcases hα with ⟨h1, h2⟩
  rw [isNonsignaling_iff]
  refine ⟨fun i j a b ↦ ?_, fun i j ↦ ?_, fun i j₁ j₂ a ↦ ?_, fun i₁ i₂ j b ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; fin_cases a <;> fin_cases b <;> simp <;> linarith
    · fin_cases a <;> fin_cases b <;> simp [hij] <;> nlinarith
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, aliceMarginal_curveBehavior_zero, aliceMarginal_curveBehavior_one]
    ring
  · fin_cases a
    · exact (aliceMarginal_curveBehavior_zero α i j₁).trans
        (aliceMarginal_curveBehavior_zero α i j₂).symm
    · exact (aliceMarginal_curveBehavior_one α i j₁).trans
        (aliceMarginal_curveBehavior_one α i j₂).symm
  · fin_cases b
    · exact (bobMarginal_curveBehavior_zero α i₁ j).trans
        (bobMarginal_curveBehavior_zero α i₂ j).symm
    · exact (bobMarginal_curveBehavior_one α i₁ j).trans
        (bobMarginal_curveBehavior_one α i₂ j).symm

/-- Single-party `±1` expectation $\sum_{a,b} (-1)^a p_\alpha(a,b \mid i,j) = 1 - \alpha / 2$. -/
theorem aliceExpectation_curveBehavior (α : ℝ) (i j : Input4) :
    (∑ a : Output2, ∑ b : Output2, outcomeSign a * curveBehavior α i j a b) = 1 - α / 2 := by
  simp_rw [← Finset.mul_sum]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, outcomeSign_zero, one_mul, outcomeSign_one, neg_one_mul,
    aliceMarginal_curveBehavior_zero, aliceMarginal_curveBehavior_one]
  ring

/-- Bob's single-party `±1` expectation $\sum_{a,b} (-1)^b p_\alpha(a,b \mid i,j) = 1 - \alpha / 2$.
-/
theorem bobExpectation_curveBehavior (α : ℝ) (i j : Input4) :
    (∑ a : Output2, ∑ b : Output2, outcomeSign b * curveBehavior α i j a b) = 1 - α / 2 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, outcomeSign_zero, one_mul, outcomeSign_one, neg_one_mul,
    bobMarginal_curveBehavior_zero, bobMarginal_curveBehavior_one]
  ring

/-- Synchrony-variance witness functional (`supp:eq:witness`):
$F(p, \alpha) = \sum_{i,j=1}^4 p(1,1 \mid i,j) - 2\alpha \sum_{i=1}^4 p(1,1 \mid i,i) + \alpha^2$.
-/
def witnessF (p : BipartiteCorrelation Input4 Input4 Output2 Output2) (α : ℝ) : ℝ :=
  (∑ i : Input4, ∑ j : Input4, p i j 1 1) - 2 * α * (∑ i : Input4, p i i 1 1) + α ^ 2

/-- Definitional formula for `witnessF`. -/
theorem witnessF_def (p : BipartiteCorrelation Input4 Input4 Output2 Output2) (α : ℝ) :
    witnessF p α =
      (∑ i : Input4, ∑ j : Input4, p i j 1 1) - 2 * α * (∑ i : Input4, p i i 1 1) + α ^ 2 :=
  by rfl

/-- Affinity of `p ↦ witnessF p α` on finite affine combinations with weights summing to `1`. -/
theorem witnessF_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → BipartiteCorrelation Input4 Input4 Output2 Output2) (α : ℝ)
    (hw : ∑ k ∈ s, w k = 1) :
    witnessF (∑ k ∈ s, w k • p k) α = ∑ k ∈ s, w k * witnessF (p k) α := by
  have happ (i j : Input4) (a b : Output2) :
      (∑ k ∈ s, w k • p k) i j a b = ∑ k ∈ s, w k * p k i j a b := by
    simp [Finset.sum_apply, Pi.smul_apply]
  simp_rw [witnessF_def, happ, mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  congr 1
  congr 1
  · calc (∑ i : Input4, ∑ j : Input4, ∑ k ∈ s, w k * p k i j 1 1)
        = ∑ i : Input4, ∑ k ∈ s, ∑ j : Input4, w k * p k i j 1 1 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k ∈ s, ∑ i : Input4, ∑ j : Input4, w k * p k i j 1 1 := Finset.sum_comm
      _ = ∑ k ∈ s, w k * ∑ i : Input4, ∑ j : Input4, p k i j 1 1 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  · calc 2 * α * (∑ i : Input4, ∑ k ∈ s, w k * p k i i 1 1)
        = 2 * α * (∑ k ∈ s, ∑ i : Input4, w k * p k i i 1 1) := by rw [Finset.sum_comm]
      _ = ∑ k ∈ s, 2 * α * (w k * ∑ i : Input4, p k i i 1 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
      _ = ∑ k ∈ s, w k * (2 * α * ∑ i : Input4, p k i i 1 1) :=
            Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every point $p_\alpha$ on the quadratic curve satisfies $F(p_\alpha, \alpha) = 0$. -/
@[simp]
theorem witnessF_curveBehavior (α : ℝ) : witnessF (curveBehavior α) α = 0 := by
  rw [witnessF_def]
  have hdiag : (∑ i : Input4, curveBehavior α i i 1 1) = α := by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, curveBehavior_diag_one_one]
    ring
  have hall : (∑ i : Input4, ∑ j : Input4, curveBehavior α i j 1 1) = α ^ 2 := by
    simp only [Fin.sum_univ_four, Fin.isValue]
    have h01 : (0 : Input4) ≠ 1 := by decide
    have h02 : (0 : Input4) ≠ 2 := by decide
    have h03 : (0 : Input4) ≠ 3 := by decide
    have h12 : (1 : Input4) ≠ 2 := by decide
    have h13 : (1 : Input4) ≠ 3 := by decide
    have h23 : (2 : Input4) ≠ 3 := by decide
    simp only [curveBehavior_diag_one_one,
      curveBehavior_offDiag_one_one α h01, curveBehavior_offDiag_one_one α h01.symm,
      curveBehavior_offDiag_one_one α h02, curveBehavior_offDiag_one_one α h02.symm,
      curveBehavior_offDiag_one_one α h03, curveBehavior_offDiag_one_one α h03.symm,
      curveBehavior_offDiag_one_one α h12, curveBehavior_offDiag_one_one α h12.symm,
      curveBehavior_offDiag_one_one α h13, curveBehavior_offDiag_one_one α h13.symm,
      curveBehavior_offDiag_one_one α h23, curveBehavior_offDiag_one_one α h23.symm]
    ring
  rw [hdiag, hall]
  ring

/-! ### Classical Realization of the Accumulation Point $p_2$ (`supp:prop:analytic`, claim 1) -/

private def subsetResponse (S : Finset Input4) (i : Input4) : Output2 :=
  if i ∈ S then 1 else 0

/-- The classical endpoint $p_2$ belongs to the Bell-local polytope `LocalCorrelations` (realized
by uniformly sharing a two-element subset $S \subset \{0, 1, 2, 3\}$, `supp:prop:analytic`). -/
theorem curveBehavior_two_mem_localCorrelations :
    curveBehavior 2 ∈ LocalCorrelations Input4 Input4 Output2 Output2 := by
  let P2 : Finset (Finset Input4) := (Finset.univ : Finset Input4).powersetCard 2
  have hcard : P2.card = 6 := by decide
  have hw_nn : ∀ S ∈ P2, (0 : ℝ) ≤ (1 / 6 : ℝ) := fun _ _ ↦ by norm_num
  have hw_sum : ∑ _S ∈ P2, (1 / 6 : ℝ) = 1 := by
    rw [Finset.sum_const, hcard]; norm_num
  have hmem : ∀ S ∈ P2,
      deterministicBehavior (subsetResponse S) (subsetResponse S) ∈
        LocalCorrelations Input4 Input4 Output2 Output2 :=
    fun S _ ↦ deterministicBehavior_mem_localCorrelations _ _
  have hconv : (∑ S ∈ P2, (1 / 6 : ℝ) •
      deterministicBehavior (subsetResponse S) (subsetResponse S)) ∈
      LocalCorrelations Input4 Input4 Output2 Output2 :=
    (convex_localCorrelations Input4 Input4 Output2 Output2).sum_mem hw_nn hw_sum hmem
  suffices heq : (∑ S ∈ P2, (1 / 6 : ℝ) •
      deterministicBehavior (subsetResponse S) (subsetResponse S)) = curveBehavior 2 by
    rwa [← heq]
  ext i j a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deterministicBehavior_apply,
     ← Finset.mul_sum]
  have hval :
      (∑ S ∈ P2, (if subsetResponse S i = a ∧ subsetResponse S j = b then (1 : ℕ) else 0)) =
        if i = j then
          match a, b with | 1, 1 => 3 | 1, 0 => 0 | 0, 1 => 0 | 0, 0 => 3
        else
          match a, b with | 1, 1 => 1 | 1, 0 => 2 | 0, 1 => 2 | 0, 0 => 1 := by
    revert i j a b
    intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide
  have hcast :
      (∑ S ∈ P2, (if subsetResponse S i = a ∧ subsetResponse S j = b then (1 : ℝ) else 0)) =
        ((∑ S ∈ P2,
          (if subsetResponse S i = a ∧ subsetResponse S j = b then (1 : ℕ) else 0) : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> rfl
  rw [hcast, hval]
  by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> norm_num
  · fin_cases a <;> fin_cases b <;> simp [hij] <;> norm_num

/-- The classical endpoint $p_2$ lies in `FiniteTensorCorrelations` ($C_q$). -/
theorem curveBehavior_two_mem_finiteTensorCorrelations :
    curveBehavior 2 ∈ FiniteTensorCorrelations Input4 Input4 Output2 Output2 :=
  localCorrelations_subset_finiteTensorCorrelations _ _ _ _ curveBehavior_two_mem_localCorrelations

/-! ### Nonlocality of $p_\alpha$ vs. Local Realizability of Its Correlators -/

private lemma witnessF_synchronous_deterministic (f : Input4 → Output2) (α : ℝ) :
    witnessF (deterministicBehavior f f) α =
      ((∑ i : Input4, (f i).1 : ℕ) - α) ^ 2 := by
  have hind (i : Input4) : (if f i = 1 then (1 : ℝ) else 0) = ((f i).1 : ℝ) := by
    rcases f i with ⟨_ | _ | ⟨_, _⟩, hlt⟩ <;> simp at hlt ⊢
  have h11 (i j : Input4) :
      deterministicBehavior f f i j 1 1 = ((f i).1 : ℝ) * ((f j).1 : ℝ) := by
    rw [deterministicBehavior_apply]
    have hij : (if f i = 1 ∧ f j = 1 then (1 : ℝ) else 0) =
        (if f i = 1 then 1 else 0) * (if f j = 1 then 1 else 0) := by
      by_cases h1 : f i = 1 <;> by_cases h2 : f j = 1 <;> simp [h1, h2]
    rw [hij, hind i, hind j]
  rw [witnessF_def]
  simp_rw [h11]
  have hsum2 : (∑ i : Input4, ∑ j : Input4, ((f i).1 : ℝ) * ((f j).1 : ℝ)) =
      (∑ i : Input4, ((f i).1 : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum1 : (∑ i : Input4, ((f i).1 : ℝ) * ((f i).1 : ℝ)) =
      ∑ i : Input4, ((f i).1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases f i with ⟨_ | _ | ⟨_, _⟩, hlt⟩ <;> simp at hlt ⊢
  rw [hsum2, hsum1]
  push_cast
  ring

/-- **Bell nonlocality along the open curve (`supp:prop:local-correlators`, part 1).** For every
`α ∈ (1, 2)`, the behavior `curveBehavior α` is *not* Bell local. -/
theorem curveBehavior_not_mem_localCorrelations {α : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2)
    (hloc : curveBehavior α ∈ LocalCorrelations Input4 Input4 Output2 Output2) : False := by
  rw [localCorrelations_eq_convexHull, mem_convexHull_iff_exists_fintype] at hloc
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩ := hloc
  choose f g hfg using hz_mem
  have hfg_eq : ∀ k, 0 < w k → f k = g k := by
    intro k hwk
    funext i
    by_contra hne
    have hfi : f k i ≠ g k i := hne
    have hdet_pos : 0 < w k * deterministicBehavior (f k) (g k) i i (f k i) (g k i) := by
      rw [deterministicBehavior_apply]
      simp [hwk]
    have hsum_ge : w k * deterministicBehavior (f k) (g k) i i (f k i) (g k i) ≤
        curveBehavior α i i (f k i) (g k i) := by
      have happ : curveBehavior α i i (f k i) (g k i) =
          ∑ k' : ι, w k' * z k' i i (f k i) (g k i) := by
        rw [← hcomb]
        simp [Finset.sum_apply, Pi.smul_apply]
      rw [happ, ← hfg k]
      exact Finset.single_le_sum (f := fun k' ↦ w k' * z k' i i (f k i) (g k i))
        (fun k' _ ↦ mul_nonneg (hw_nn k')
          (by rw [hfg k', deterministicBehavior_apply]; split_ifs <;> norm_num))
        (Finset.mem_univ k)
    have hzero : curveBehavior α i i (f k i) (g k i) = 0 :=
      (isSynchronous_iff.mp (isSynchronous_curveBehavior α)) i (f k i) (g k i) hfi
    linarith
  have hF0 : witnessF (curveBehavior α) α = 0 := witnessF_curveBehavior α
  rw [← hcomb, witnessF_sum_smul Finset.univ w z α hw_sum] at hF0
  have hnonneg : ∀ k : ι, 0 ≤ w k * witnessF (z k) α := by
    intro k
    by_cases hwk : 0 < w k
    · rw [hfg k, ← hfg_eq k hwk, witnessF_synchronous_deterministic]
      exact mul_nonneg hwk.le (sq_nonneg _)
    · have hw0 : w k = 0 := le_antisymm (not_lt.mp hwk) (hw_nn k)
      simp [hw0]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ι, 0 < w k₀ := by
    by_contra! hall
    have : (∑ k : ι, w k) = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hw_nn k)
    linarith
  have hk₀_pos : 0 < w k₀ * witnessF (z k₀) α := by
    rw [hfg k₀, ← hfg_eq k₀ hk₀, witnessF_synchronous_deterministic]
    refine mul_pos hk₀ (sq_pos_of_ne_zero ?_)
    intro hsub
    have heq : α = ((∑ i : Input4, (f k₀ i).1 : ℕ) : ℝ) := by linarith
    rcases hα with ⟨h1, h2⟩
    rw [heq] at h1 h2
    have hn1 : 1 < ∑ i : Input4, (f k₀ i).1 := by exact_mod_cast h1
    have hn2 : ∑ i : Input4, (f k₀ i).1 < 2 := by exact_mod_cast h2
    omega
  have hle : w k₀ * witnessF (z k₀) α ≤ ∑ k : ι, w k * witnessF (z k) α :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ k₀)
  linarith

/-- Off-diagonal binary correlator $c_\alpha = ((\alpha - 2)^2 - 1) / 3$ (`eq:correlators`). -/
def curveOffDiagCorrelator (α : ℝ) : ℝ := ((α - 2) ^ 2 - 1) / 3

/-- Definitional formula for `curveOffDiagCorrelator`. -/
theorem curveOffDiagCorrelator_def (α : ℝ) :
    curveOffDiagCorrelator α = ((α - 2) ^ 2 - 1) / 3 := by rfl

/-- Diagonal binary correlators of $p_\alpha$ equal $1$ (`eq:correlators`). -/
@[simp]
theorem binaryCorrelator_curveBehavior_diag (α : ℝ) (i : Input4) :
    binaryCorrelator (curveBehavior α) i i = 1 := by
  rw [binaryCorrelator_eq]
  simp

/-- Off-diagonal binary correlators of $p_\alpha$ equal $c_\alpha = ((\alpha - 2)^2 - 1) / 3$
(`eq:correlators`). -/
@[simp]
theorem binaryCorrelator_curveBehavior_offDiag (α : ℝ) {i j : Input4} (hij : i ≠ j) :
    binaryCorrelator (curveBehavior α) i j = curveOffDiagCorrelator α := by
  rw [binaryCorrelator_eq, curveOffDiagCorrelator_def]
  simp [hij]
  ring

private def balancedSignSet : Finset (Input4 → Output2) :=
  Finset.univ.filter fun s : Input4 → Output2 ↦ (∑ i : Input4, (s i).1) = 2

private lemma count_balancedSignSet (i j : Input4) (a b : Output2) :
    (∑ s ∈ balancedSignSet, (if s i = a ∧ s j = b then (1 : ℕ) else 0)) =
      if i = j then
        match a, b with | 1, 1 => 3 | 1, 0 => 0 | 0, 1 => 0 | 0, 0 => 3
      else
        match a, b with | 1, 1 => 1 | 1, 0 => 2 | 0, 1 => 2 | 0, 0 => 1 := by
  revert i j a b
  intro i j a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide

private lemma count_indepSignSet (i j : Input4) (a b : Output2) :
    (∑ s : Input4 → Output2, (if s i = a ∧ s j = b then (1 : ℕ) else 0)) =
      if i = j then
        match a, b with | 1, 1 => 8 | 1, 0 => 0 | 0, 1 => 0 | 0, 0 => 8
      else 4 := by
  revert i j a b
  intro i j a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide

/-- Uniform mixture $\mu_{\mathrm{bal}}$ over the six balanced binary response functions on
`Input4` (exactly two `1`s and two `0`s). -/
def balancedSignBehavior : BipartiteCorrelation Input4 Input4 Output2 Output2 :=
  ∑ s ∈ balancedSignSet, (1 / 6 : ℝ) • deterministicBehavior s s

/-- Uniform mixture $\mu_{\mathrm{ind}}$ over all sixteen binary response functions on `Input4`. -/
def indepSignBehavior : BipartiteCorrelation Input4 Input4 Output2 Output2 :=
  ∑ s : Input4 → Output2, (1 / 16 : ℝ) • deterministicBehavior s s

/-- Explicit classical local behavior $(-3 c_\alpha)\mu_{\mathrm{bal}} + (1 + 3 c_\alpha)
\mu_{\mathrm{ind}}$ reproducing all binary correlators of $p_\alpha$ with zero single-party means
(`supp:prop:local-correlators`). -/
def localCorrelatorModel (α : ℝ) : BipartiteCorrelation Input4 Input4 Output2 Output2 :=
  (-3 * curveOffDiagCorrelator α) • balancedSignBehavior +
    (1 + 3 * curveOffDiagCorrelator α) • indepSignBehavior

private lemma balancedSignBehavior_mem_localCorrelations :
    balancedSignBehavior ∈ LocalCorrelations Input4 Input4 Output2 Output2 := by
  have hB : balancedSignSet.card = 6 := by decide
  exact (convex_localCorrelations _ _ _ _).sum_mem (fun _ _ ↦ by norm_num)
    (by rw [Finset.sum_const, hB]; norm_num)
    (fun s _ ↦ deterministicBehavior_mem_localCorrelations s s)

private lemma indepSignBehavior_mem_localCorrelations :
    indepSignBehavior ∈ LocalCorrelations Input4 Input4 Output2 Output2 := by
  have hcard : Fintype.card (Input4 → Output2) = 16 := by decide
  exact (convex_localCorrelations _ _ _ _).sum_mem (fun _ _ ↦ by norm_num)
    (by rw [Finset.sum_const, Finset.card_univ, hcard]; norm_num)
    (fun s _ ↦ deterministicBehavior_mem_localCorrelations s s)

/-- For every `α ∈ [1, 2]`, `localCorrelatorModel α` belongs to `LocalCorrelations`
(`supp:prop:local-correlators`). -/
theorem localCorrelatorModel_mem_localCorrelations {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) :
    localCorrelatorModel α ∈ LocalCorrelations Input4 Input4 Output2 Output2 := by
  rcases hα with ⟨h1, h2⟩
  have hw1 : 0 ≤ -3 * curveOffDiagCorrelator α := by
    rw [curveOffDiagCorrelator_def]; nlinarith
  have hw2 : 0 ≤ 1 + 3 * curveOffDiagCorrelator α := by
    rw [curveOffDiagCorrelator_def]; nlinarith
  exact (convex_localCorrelations _ _ _ _)
    balancedSignBehavior_mem_localCorrelations indepSignBehavior_mem_localCorrelations
    hw1 hw2 (by ring)

private lemma balancedSignBehavior_entry (i j : Input4) (a b : Output2) :
    balancedSignBehavior i j a b =
      (1 / 6 : ℝ) * ((∑ s ∈ balancedSignSet,
        (if s i = a ∧ s j = b then (1 : ℕ) else 0) : ℕ) : ℝ) := by
  simp only [balancedSignBehavior, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    deterministicBehavior_apply, ← Finset.mul_sum]
  congr 1
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

private lemma indepSignBehavior_entry (i j : Input4) (a b : Output2) :
    indepSignBehavior i j a b =
      (1 / 16 : ℝ) * ((∑ s : Input4 → Output2,
        (if s i = a ∧ s j = b then (1 : ℕ) else 0) : ℕ) : ℝ) := by
  simp only [indepSignBehavior, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    deterministicBehavior_apply, ← Finset.mul_sum]
  congr 1
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- `localCorrelatorModel α` reproduces the entire $4 \times 4$ matrix of binary correlators of
`curveBehavior α` (`supp:prop:local-correlators`). -/
theorem binaryCorrelator_localCorrelatorModel_eq (α : ℝ) (i j : Input4) :
    binaryCorrelator (localCorrelatorModel α) i j =
      binaryCorrelator (curveBehavior α) i j := by
  have hbal_corr :
      binaryCorrelator balancedSignBehavior i j = if i = j then 1 else -1 / 3 := by
    rw [binaryCorrelator_eq]
    simp_rw [balancedSignBehavior_entry, count_balancedSignSet]
    by_cases hij : i = j
    · subst hij; norm_num
    · simp only [hij, ↓reduceIte]; norm_num
  have hind_corr :
      binaryCorrelator indepSignBehavior i j = if i = j then 1 else 0 := by
    rw [binaryCorrelator_eq]
    simp_rw [indepSignBehavior_entry, count_indepSignSet]
    by_cases hij : i = j
    · subst hij; norm_num
    · simp only [hij, ↓reduceIte]; norm_num
  have hlin : binaryCorrelator (localCorrelatorModel α) i j =
      (-3 * curveOffDiagCorrelator α) * binaryCorrelator balancedSignBehavior i j +
        (1 + 3 * curveOffDiagCorrelator α) * binaryCorrelator indepSignBehavior i j := by
    simp only [binaryCorrelator_eq, localCorrelatorModel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, hbal_corr, hind_corr]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]; ring

/-- Every single-party expectation of `localCorrelatorModel α` vanishes
(`supp:prop:local-correlators`). -/
theorem aliceExpectation_localCorrelatorModel (α : ℝ) (i j : Input4) :
    (∑ a : Output2, ∑ b : Output2, outcomeSign a * localCorrelatorModel α i j a b) = 0 := by
  have hbal0 (a : Output2) :
      (∑ b : Output2, balancedSignBehavior i j a b) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    simp_rw [balancedSignBehavior_entry, count_balancedSignSet]
    by_cases hij : i = j
    · subst hij; fin_cases a <;> norm_num
    · simp only [hij, ↓reduceIte]; fin_cases a <;> norm_num
  have hind0 (a : Output2) :
      (∑ b : Output2, indepSignBehavior i j a b) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    simp_rw [indepSignBehavior_entry, count_indepSignSet]
    by_cases hij : i = j
    · subst hij; fin_cases a <;> norm_num
    · simp only [hij, ↓reduceIte]; fin_cases a <;> norm_num
  have hm (a : Output2) :
      (∑ b : Output2, localCorrelatorModel α i j a b) = 1 / 2 := by
    simp only [localCorrelatorModel, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hbal0 a, hind0 a]
    ring
  simp_rw [← Finset.mul_sum, hm]
  rw [Fin.sum_univ_two]
  simp

/-- Bob's single-party expectation of `localCorrelatorModel α` also vanishes
(`supp:prop:local-correlators`). -/
theorem bobExpectation_localCorrelatorModel (α : ℝ) (i j : Input4) :
    (∑ a : Output2, ∑ b : Output2, outcomeSign b * localCorrelatorModel α i j a b) = 0 := by
  have hbal_symm (a b : Output2) :
      balancedSignBehavior i j a b = balancedSignBehavior j i b a := by
    rw [balancedSignBehavior_entry, balancedSignBehavior_entry]
    have hsum :
        (∑ s ∈ balancedSignSet, (if s i = a ∧ s j = b then (1 : ℕ) else 0)) =
          ∑ s ∈ balancedSignSet, (if s j = b ∧ s i = a then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun s _ ↦ by
        by_cases h1 : s i = a <;> by_cases h2 : s j = b <;> simp [h1, h2]
    rw [hsum]
  have hind_symm (a b : Output2) :
      indepSignBehavior i j a b = indepSignBehavior j i b a := by
    rw [indepSignBehavior_entry, indepSignBehavior_entry]
    have hsum :
        (∑ s : Input4 → Output2, (if s i = a ∧ s j = b then (1 : ℕ) else 0)) =
          ∑ s : Input4 → Output2, (if s j = b ∧ s i = a then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun s _ ↦ by
        by_cases h1 : s i = a <;> by_cases h2 : s j = b <;> simp [h1, h2]
    rw [hsum]
  have hsymm (a b : Output2) : localCorrelatorModel α i j a b = localCorrelatorModel α j i b a := by
    simp only [localCorrelatorModel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbal_symm a b,
      hind_symm a b]
  rw [Finset.sum_comm]
  trans ∑ b : Output2, ∑ a : Output2, outcomeSign b * localCorrelatorModel α j i b a
  · exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hsymm a b]
  · exact aliceExpectation_localCorrelatorModel α j i

end Papers.arxiv_2609_18865
