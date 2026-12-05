module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, "Exact and Heuristic Methods
   for $\Gamma$-Robust Min-Max Problems", arXiv:2608.17876, https://arxiv.org/abs/2608.17876.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17876.Problem
public import Papers.arxiv_2608_17876.LowerLevelCounterpart
public import PaperLib.Optimization.IntegerProgramming.BranchCut

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Branch-and-Cut Formulation, Cuts, and Search Tree (Section 2)

Formalization of the Section 2 branch-and-cut ingredients of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`),
covering the master relaxation `\eqref{eq:master-prob}`, node subproblem
`\eqref{eq:general-node-prob}`, rational polyhedral compactness, linear boundary cuts, and the
branch-and-cut search tree `BncTree`:

1. **Master and node relaxations (`\eqref{eq:master-prob}`, `\eqref{eq:general-node-prob}`)**:
   `masterObj`, `rootOmega` (`\Omega_0`), `nodeOptVal`, explicit lower bound
   `defaultEtaLowerBound`, and relaxation soundness `epiFeasibleSet_subset_rootOmega` /
   `nodeOptVal_rootOmega_le_robOptVal`.
2. **Rational polyhedral compactness and node attainment**:
   `isRationalPolyhedron_contFeasUpper_of_rat`, `isCompact_contFeasUpper_of_rat` via rational
   Minkowski–Weyl decomposition, `nodeBox`, `exists_intBox_contFeasUpper`, and
   `exists_isMinOn_masterObj_of_closed_subset`.
3. **Linear boundary cut on linking integer coordinates**: `bilevelBoundaryCut`, closedness
   (`isClosed_bilevelBoundaryCut`), global validity on the epigraph set
   (`mem_bilevelBoundaryCut_of_epiFeasible`), and fiber exclusion
   (`notMem_bilevelBoundaryCut_of_eq_on_I`), paired with Lemma 1
   (`bilevelFeasible_iff_forall_subprobValFun_le`).
4. **Branch-and-cut search tree (`BncTree`)**: explicit finite search tree `BncTree` tracking
   `nodeCount` and `cutCount`, together with the canonical projection `BncTree.toBranchCutTree`
   to `BranchCutTree (Fin nD)`.

## Main declarations

- `defaultEtaLowerBound`, `GammaRobustMinMaxProblem.masterObj`,
  `GammaRobustMinMaxProblem.rootOmega`, `GammaRobustMinMaxProblem.nodeOptVal`,
  `GammaRobustMinMaxProblem.epiFeasibleSet_subset_rootOmega`,
  `GammaRobustMinMaxProblem.nodeOptVal_rootOmega_le_robOptVal`.
- `GammaRobustMinMaxProblem.isRationalPolyhedron_contFeasUpper_of_rat`,
  `GammaRobustMinMaxProblem.isCompact_contFeasUpper_of_rat`, `nodeBox`,
  `GammaRobustMinMaxProblem.exists_intBox_contFeasUpper`,
  `GammaRobustMinMaxProblem.exists_isMinOn_masterObj_of_closed_subset`.
- `linkingIntCoords`, `boundarySlack`, `bilevelBoundaryCut`,
  `GammaRobustMinMaxProblem.mem_bilevelBoundaryCut_of_epiFeasible`,
  `notMem_bilevelBoundaryCut_of_eq_on_I`,
  `GammaRobustMinMaxProblem.bilevelFeasible_iff_forall_subprobValFun_le`.
- `BncTree`, `BncTree.nodeCount`, `BncTree.cutCount`, `BncTree.one_le_nodeCount`,
  `BncTree.toBranchCutTree`, `BncTree.toBranchCutTree_nodeCount`.

## Source correspondence

Corresponds to Section 2 of
`exact-heuristic-gamma-robust-min-max.tex`:
`\eqref{eq:master-prob}`, `\eqref{eq:general-node-prob}`, linear boundary cuts, and search tree
structure (Algorithm 1 and Theorem 1 finite convergence live in `BranchAndCutConvergence`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17876

@[expose] public section

open Optimization PaperLib.Optimization
open scoped Matrix

/-! ### 1. Master relaxation `\eqref{eq:master-prob}`, node objective, and `\eta^-` -/

section MasterAndNode

/-- Closed-form lower bound `\sum_{i=1}^{n_y} \min(f_i - \Delta f_i, 0)` on `\Phi_{\mathrm{rob}}(x)`
valid whenever `Δf ≥ 0` and `Y x` is nonempty and binary. -/
def defaultEtaLowerBound {nY : ℕ} (f Δf : Fin nY → ℝ) : ℝ :=
  ∑ i : Fin nY, min (f i - Δf i) 0

lemma defaultEtaLowerBound_def {nY : ℕ} (f Δf : Fin nY → ℝ) :
    defaultEtaLowerBound f Δf = ∑ i : Fin nY, min (f i - Δf i) 0 := rfl

/-- Pointwise lower bound `defaultEtaLowerBound f Δf ≤ robustLowerObj f Δf Γ y` for every
binary vector `y` and nonnegative deviations `Δf ≥ 0`. -/
theorem defaultEtaLowerBound_le_robustLowerObj {nY : ℕ} {f Δf : Fin nY → ℝ}
    (hΔ : ∀ i, 0 ≤ Δf i) (Γ : ℕ) {y : Fin nY → ℝ} (hy : IsBinaryVec y) :
    defaultEtaLowerBound f Δf ≤ robustLowerObj f Δf Γ y := by
  have hmax : discreteBudgetMax Γ (fun i ↦ Δf i * y i) ≤ ∑ i : Fin nY, Δf i * y i :=
    discreteBudgetMax_le_iff.mpr fun S _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
        mul_nonneg (hΔ i) (hy i).nonneg
  have hterm : ∀ i : Fin nY, min (f i - Δf i) 0 ≤ (f i - Δf i) * y i := fun i ↦ by
    rcases hy i with h0 | h1
    · rw [h0, mul_zero]; exact min_le_right _ _
    · rw [h1, mul_one]; exact min_le_left _ _
  have hsum : ∑ i : Fin nY, min (f i - Δf i) 0 ≤ ∑ i : Fin nY, (f i - Δf i) * y i :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hdot : f ⬝ᵥ y - ∑ i : Fin nY, Δf i * y i = ∑ i : Fin nY, (f i - Δf i) * y i := by
    change (∑ i : Fin nY, f i * y i) - ∑ i : Fin nY, Δf i * y i =
      ∑ i : Fin nY, (f i - Δf i) * y i
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [defaultEtaLowerBound_def, robustLowerObj_apply]
  linarith [hmax, hsum, hdot]

namespace GammaRobustMinMaxProblem

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- Under `HasBinaryLowerDomain`, `HasNonnegDev`, and `HasNonemptyLowerLevel`,
`defaultEtaLowerBound P.f P.Δf` bounds `P.robustLowerVal Γ x` below for every `x ∈ P.feasUpper`. -/
theorem defaultEtaLowerBound_le_robustLowerVal (hbin : P.HasBinaryLowerDomain)
    (hΔ : P.HasNonnegDev) (hne : P.HasNonemptyLowerLevel) (Γ : ℕ) :
    ∀ x ∈ P.feasUpper, defaultEtaLowerBound P.f P.Δf ≤ P.robustLowerVal Γ x := by
  intro x hx
  obtain ⟨y, hy⟩ := (hasNonemptyLowerLevel_iff P).mp hne x hx
  exact (defaultEtaLowerBound_le_robustLowerObj ((hasNonnegDev_iff P).mp hΔ) Γ
    ((hasBinaryLowerDomain_iff P).mp hbin x y hy)).trans
    (P.robustLowerObj_le_robustLowerVal hbin hy)

/-- Objective functional `c^\top x + \eta` of the master and node relaxations. -/
def masterObj (p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ) : ℝ :=
  P.c ⬝ᵥ p.1 + p.2

lemma masterObj_def (p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ) :
    P.masterObj p = P.c ⬝ᵥ p.1 + p.2 := rfl

@[simp, grind =]
lemma masterObj_apply (p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ) :
    P.masterObj p = P.c ⬝ᵥ p.1 + p.2 := rfl

lemma continuous_masterObj : Continuous P.masterObj := by
  change Continuous fun p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ ↦ (∑ i, P.c i * p.1 i) + p.2
  exact (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst)).add continuous_snd

/-- Root relaxation feasible set `\Omega_0 = \{(x, \eta) \in \bar{X} \times \mathbb{R} :
\eta \ge \eta^-\}`. -/
def rootOmega (ηMinus : ℝ) : Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) :=
  {p | p.1 ∈ P.contFeasUpper ∧ ηMinus ≤ p.2}

lemma rootOmega_def (ηMinus : ℝ) :
    P.rootOmega ηMinus = {p | p.1 ∈ P.contFeasUpper ∧ ηMinus ≤ p.2} := rfl

@[simp, grind =]
lemma mem_rootOmega_iff {ηMinus : ℝ} {p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ} :
    p ∈ P.rootOmega ηMinus ↔ p.1 ∈ P.contFeasUpper ∧ ηMinus ≤ p.2 := Iff.rfl

private lemma rootOmega_eq_prod (ηMinus : ℝ) :
    P.rootOmega ηMinus = P.contFeasUpper ×ˢ Set.Ici ηMinus := by
  ext p; simp [mem_rootOmega_iff]

/-- The root relaxation set `P.rootOmega ηMinus` is closed. -/
theorem isClosed_rootOmega (ηMinus : ℝ) : IsClosed (P.rootOmega ηMinus) := by
  rw [P.rootOmega_eq_prod]
  exact P.isClosed_contFeasUpper.prod isClosed_Ici

/-- The root relaxation set `P.rootOmega ηMinus` is convex. -/
theorem convex_rootOmega (ηMinus : ℝ) : Convex ℝ (P.rootOmega ηMinus) := by
  rw [P.rootOmega_eq_prod]
  exact P.convex_contFeasUpper.prod (convex_Ici ηMinus)

/-- Optimal value `sInf (P.masterObj '' Ω)` of the node relaxation on `Ω`. -/
noncomputable def nodeOptVal (Ω : Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ)) : ℝ :=
  sInf (P.masterObj '' Ω)

lemma nodeOptVal_def (Ω : Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ)) :
    P.nodeOptVal Ω = sInf (P.masterObj '' Ω) := rfl

/-- When `ηMinus` is a valid lower bound on `P.robustLowerVal Γ` over `P.feasUpper`, `\Omega_0`
contains the entire epigraph feasible set `P.epiFeasibleSet Γ`. -/
theorem epiFeasibleSet_subset_rootOmega {Γ : ℕ} {ηMinus : ℝ}
    (hη : ∀ x ∈ P.feasUpper, ηMinus ≤ P.robustLowerVal Γ x) :
    P.epiFeasibleSet Γ ⊆ P.rootOmega ηMinus := by
  rintro ⟨x, η⟩ hmem
  obtain ⟨hx, hle⟩ := (P.mem_epiFeasibleSet_iff).mp hmem
  exact ⟨P.feasUpper_subset_contFeasUpper hx, (hη x hx).trans hle⟩

/-- Root relaxation lower bound: if `ηMinus` bounds `P.robustLowerVal Γ` below on `P.feasUpper`
and `P.masterObj` is bounded below on `P.rootOmega ηMinus`, then `\Omega_0` gives a valid lower
bound on `P.robOptVal Γ`. -/
theorem nodeOptVal_rootOmega_le_robOptVal {Γ : ℕ} {ηMinus : ℝ}
    (hη : ∀ x ∈ P.feasUpper, ηMinus ≤ P.robustLowerVal Γ x)
    (hne : (P.epiFeasibleSet Γ).Nonempty)
    (hbdd : BddBelow (P.masterObj '' P.rootOmega ηMinus)) :
    P.nodeOptVal (P.rootOmega ηMinus) ≤ P.robOptVal Γ := by
  rw [nodeOptVal_def, robOptVal_def]
  exact csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (P.epiFeasibleSet_subset_rootOmega hη))

end GammaRobustMinMaxProblem

end MasterAndNode

/-! ### 2. Rational polyhedral compactness of `\bar{X}`, integer box, and LP attainment -/

section RationalCompactnessAndAttainment

/-- Coordinate box constraining integer leader variables `Sum.inr j` inside `[ℓ j, u j]`. -/
def nodeBox (nC nD : ℕ) (ℓ u : Fin nD → ℤ) : Set ((Fin nC ⊕ Fin nD) → ℝ) :=
  {x | ∀ j : Fin nD, (ℓ j : ℝ) ≤ x (Sum.inr j) ∧ x (Sum.inr j) ≤ (u j : ℝ)}

lemma nodeBox_def (nC nD : ℕ) (ℓ u : Fin nD → ℤ) :
    nodeBox nC nD ℓ u =
      {x | ∀ j : Fin nD, (ℓ j : ℝ) ≤ x (Sum.inr j) ∧ x (Sum.inr j) ≤ (u j : ℝ)} := rfl

@[simp, grind =]
lemma mem_nodeBox_iff {nC nD : ℕ} {ℓ u : Fin nD → ℤ} {x : (Fin nC ⊕ Fin nD) → ℝ} :
    x ∈ nodeBox nC nD ℓ u ↔
      ∀ j : Fin nD, (ℓ j : ℝ) ≤ x (Sum.inr j) ∧ x (Sum.inr j) ≤ (u j : ℝ) := Iff.rfl

lemma nodeBox_Icc_mem {nC nD : ℕ} {ℓ u : Fin nD → ℤ} {x : (Fin nC ⊕ Fin nD) → ℝ}
    (hx : x ∈ nodeBox nC nD ℓ u) :
    (fun k ↦ x (Sum.inr k)) ∈ Set.Icc (fun k ↦ (ℓ k : ℝ)) (fun k ↦ (u k : ℝ)) :=
  ⟨fun k ↦ (hx k).1, fun k ↦ (hx k).2⟩

/-- Every coordinate box `nodeBox nC nD ℓ u` is closed. -/
theorem isClosed_nodeBox (nC nD : ℕ) (ℓ u : Fin nD → ℤ) : IsClosed (nodeBox nC nD ℓ u) := by
  have hEq : nodeBox nC nD ℓ u =
      ⋂ j : Fin nD, {x : (Fin nC ⊕ Fin nD) → ℝ |
        (ℓ j : ℝ) ≤ x (Sum.inr j) ∧ x (Sum.inr j) ≤ (u j : ℝ)} := by
    ext x; simp [mem_nodeBox_iff]
  rw [hEq]
  refine isClosed_iInter fun j ↦ ?_
  exact (isClosed_le continuous_const (continuous_apply (Sum.inr j))).inter
    (isClosed_le (continuous_apply (Sum.inr j)) continuous_const)

/-- Every coordinate box `nodeBox nC nD ℓ u` is convex. -/
theorem convex_nodeBox (nC nD : ℕ) (ℓ u : Fin nD → ℤ) : Convex ℝ (nodeBox nC nD ℓ u) := by
  intro x hx y hy a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc (ℓ j : ℝ) = (a + b) * (ℓ j : ℝ) := by rw [hab, one_mul]
      _ = a * (ℓ j : ℝ) + b * (ℓ j : ℝ) := add_mul a b _
      _ ≤ a * x (Sum.inr j) + b * y (Sum.inr j) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j).1 ha) (mul_le_mul_of_nonneg_left (hy j).1 hb)
  · calc a * x (Sum.inr j) + b * y (Sum.inr j)
        ≤ a * (u j : ℝ) + b * (u j : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha) (mul_le_mul_of_nonneg_left (hy j).2 hb)
      _ = (a + b) * (u j : ℝ) := (add_mul a b _).symm
      _ = (u j : ℝ) := by rw [hab, one_mul]

lemma nodeBox_update_cover {nC nD : ℕ} {ℓ u : Fin nD → ℤ} {x : (Fin nC ⊕ Fin nD) → ℝ}
    (hxInt : ∀ j : Fin nD, ∃ z : ℤ, (z : ℝ) = x (Sum.inr j)) (hxBox : x ∈ nodeBox nC nD ℓ u)
    (j : Fin nD) (b : ℤ) :
    x ∈ nodeBox nC nD ℓ (Function.update u j b) ∨
      x ∈ nodeBox nC nD (Function.update ℓ j (b + 1)) u := by
  obtain ⟨zx, hzx⟩ := hxInt j
  rcases le_or_gt zx b with hle | hgt
  · left; intro k; by_cases hkj : k = j
    · subst hkj; rw [Function.update_self, ← hzx]
      exact ⟨(hxBox k).1.trans_eq hzx.symm, Int.cast_le.mpr hle⟩
    · simp only [Function.update_of_ne hkj]; exact hxBox k
  · right; intro k; by_cases hkj : k = j
    · subst hkj; rw [Function.update_self, ← hzx]
      exact ⟨Int.cast_le.mpr (by omega), by rw [hzx]; exact (hxBox k).2⟩
    · simp only [Function.update_of_ne hkj]; exact hxBox k

lemma nodeBox_floor_ceil_cover {nC nD : ℕ} {ℓ u : Fin nD → ℤ}
    {x xStar : (Fin nC ⊕ Fin nD) → ℝ}
    (hxInt : ∀ j : Fin nD, ∃ z : ℤ, (z : ℝ) = x (Sum.inr j))
    (hxBox : x ∈ nodeBox nC nD ℓ u) (j : Fin nD)
    (hfrac : ¬ ∃ z : ℤ, (z : ℝ) = xStar (Sum.inr j)) :
    x ∈ nodeBox nC nD ℓ (Function.update u j ⌊xStar (Sum.inr j)⌋) ∨
      x ∈ nodeBox nC nD (Function.update ℓ j ⌈xStar (Sum.inr j)⌉) u := by
  have hceil : ⌈xStar (Sum.inr j)⌉ = ⌊xStar (Sum.inr j)⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem _).mpr fun ⟨z, hz⟩ ↦ hfrac ⟨z, hz⟩
  rw [hceil]; exact nodeBox_update_cover hxInt hxBox j ⌊xStar (Sum.inr j)⌋

lemma card_Icc_update_upper_lt_of_lt {nD : ℕ} {ℓ u : Fin nD → ℤ} {r : ℝ} {j : Fin nD}
    (hle : ℓ ≤ u) (hℓ_lt : (ℓ j : ℝ) < r) (hlt_u : r < (u j : ℝ)) :
    (Finset.Icc ℓ (Function.update u j ⌊r⌋)).card < (Finset.Icc ℓ u).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, Finset.mem_Icc.mpr ⟨hle, le_rfl⟩, fun hmem ↦ ?_⟩
    have hu_le : u j ≤ ⌊r⌋ := by simpa using (Finset.mem_Icc.mp hmem).2 j
    have hu_r : (u j : ℝ) ≤ r := (Int.cast_le.mpr hu_le).trans (Int.floor_le r)
    linarith
  · intro z hz; rw [Finset.mem_Icc] at hz ⊢; refine ⟨hz.1, fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj
      have hfl : (⌊r⌋ : ℝ) ≤ (u k : ℝ) := (Int.floor_le r).trans hlt_u.le
      exact (by simpa using hz.2 k : z k ≤ ⌊r⌋).trans (Int.cast_le.mp hfl)
    · simpa [hkj] using hz.2 k

lemma card_Icc_update_lower_succ_lt_of_lt {nD : ℕ} {ℓ u : Fin nD → ℤ} {r : ℝ} {j : Fin nD}
    (hle : ℓ ≤ u) (hℓ_lt : (ℓ j : ℝ) < r) :
    (Finset.Icc (Function.update ℓ j (⌊r⌋ + 1)) u).card < (Finset.Icc ℓ u).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨ℓ, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩, fun hmem ↦ ?_⟩
    have h_le : ⌊r⌋ + 1 ≤ ℓ j := by simpa using (Finset.mem_Icc.mp hmem).1 j
    have h_r : r < (⌊r⌋ + 1 : ℝ) := Int.lt_floor_add_one r
    have : r < (ℓ j : ℝ) := h_r.trans_le (by exact_mod_cast h_le)
    linarith
  · intro z hz; rw [Finset.mem_Icc] at hz ⊢; refine ⟨fun k ↦ ?_, hz.2⟩
    by_cases hkj : k = j
    · subst hkj
      have hfl : (ℓ k : ℝ) < (⌊r⌋ + 1 : ℝ) := hℓ_lt.trans (Int.lt_floor_add_one r)
      have hfl_int : ℓ k ≤ ⌊r⌋ + 1 := by exact_mod_cast hfl.le
      exact hfl_int.trans (by simpa using hz.1 k)
    · simpa [hkj] using hz.1 k

namespace GammaRobustMinMaxProblem

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- If `P.A` and `P.a` are rational, then the continuous relaxation `P.contFeasUpper` is a rational
polyhedron for `Pi.isIntegralLatticeInt (Fin nC ⊕ Fin nD)`. -/
theorem isRationalPolyhedron_contFeasUpper_of_rat
    {A_rat : Matrix (Fin m) (Fin nC ⊕ Fin nD) ℚ} {a_rat : Fin m → ℚ}
    (hA : P.A = A_rat.map (Rat.cast : ℚ → ℝ)) (ha : P.a = fun i ↦ (a_rat i : ℝ)) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin nC ⊕ Fin nD)) P.contFeasUpper := by
  have hmat : -P.A = (-A_rat).map (Rat.cast : ℚ → ℝ) := by ext i j; simp [hA]
  have hrhs : -P.a = fun i ↦ ((-a_rat) i : ℝ) := by ext i; simp [ha]
  rw [P.contFeasUpper_def, hmat, hrhs]
  exact isRationalPolyhedron_rat_halfspacePolyhedron (-A_rat) (-a_rat)

/-- Under rational constraints `(A_rat, a_rat)`, `HasNonemptyLowerLevel`, and
`HasCompactJointFeasible`, the continuous relaxation `P.contFeasUpper` (`\bar{X}`) is compact. -/
theorem isCompact_contFeasUpper_of_rat
    {A_rat : Matrix (Fin m) (Fin nC ⊕ Fin nD) ℚ} {a_rat : Fin m → ℚ}
    (hA : P.A = A_rat.map (Rat.cast : ℚ → ℝ)) (ha : P.a = fun i ↦ (a_rat i : ℝ))
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible) :
    IsCompact P.contFeasUpper := by
  have hX_ne : P.feasUpper.Nonempty := P.nonempty_feasUpper_of_compactJoint hne hcomp
  have hX_comp : IsCompact P.feasUpper := P.isCompact_feasUpper_of_compactJoint hne hcomp
  have hrat := P.isRationalPolyhedron_contFeasUpper_of_rat hA ha
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨V, R, _, _, hR_int, hP_eq, hrec⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hrat
      ⟨x₀, P.feasUpper_subset_contFeasUpper hx₀⟩
  have hR_zero : ∀ r ∈ R, r = 0 := by
    intro r hr
    by_contra hr0
    have hr_rec : r ∈ (Set.recessionCone ℝ P.contFeasUpper : Set ((Fin nC ⊕ Fin nD) → ℝ)) := by
      rw [hrec]; exact PointedCone.subset_hull hr
    have hr_int : r ∈ intPoints (Fin nC ⊕ Fin nD) := hR_int hr
    have hfeas_ray : ∀ k : ℕ, x₀ + (k : ℝ) • r ∈ P.feasUpper := fun k ↦ by
      rw [P.mem_feasUpper_iff]
      refine ⟨?_, ?_⟩
      · exact (P.mem_contFeasUpper_iff).mp ((Set.mem_recessionCone.mp hr_rec) x₀
          (P.feasUpper_subset_contFeasUpper hx₀) (k : ℝ) (Nat.cast_nonneg k))
      · intro j
        obtain ⟨zx, hzx⟩ := ((P.mem_feasUpper_iff).mp hx₀).2 j
        obtain ⟨zr, hzr⟩ := mem_intPoints_iff.mp hr_int (Sum.inr j)
        refine ⟨zx + (k : ℤ) * zr, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, hzx, hzr]
    obtain ⟨B, hB⟩ := hX_comp.isBounded.subset_closedBall x₀
    have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    obtain ⟨k, hk⟩ := exists_nat_gt (B / ‖r‖)
    have hmem := hB (hfeas_ray k)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg k)] at hmem
    have hlt : B < (k : ℝ) * ‖r‖ := (div_lt_iff₀ hnorm_pos).mp hk
    linarith
  have hcone_bot : (PointedCone.hull ℝ (R : Set ((Fin nC ⊕ Fin nD) → ℝ)) :
      Set ((Fin nC ⊕ Fin nD) → ℝ)) = {0} := by
    ext v; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hv
      refine Submodule.span_induction ?_ rfl ?_ ?_ hv
      · intro r hr; exact hR_zero r hr
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro t a _ ha; simp [ha]
    · rintro rfl; exact Submodule.zero_mem _
  have hEqV : P.contFeasUpper = convexHull ℝ (V : Set ((Fin nC ⊕ Fin nD) → ℝ)) := by
    rw [hP_eq, hcone_bot]; simp
  rw [hEqV]
  exact V.finite_toSet.isCompact_convexHull ℝ

/-- Any compact continuous relaxation `P.contFeasUpper` is enclosed in an integer box
`nodeBox nC nD ℓ u`. -/
theorem exists_intBox_contFeasUpper (hcomp : IsCompact P.contFeasUpper) :
    ∃ ℓ u : Fin nD → ℤ, P.contFeasUpper ⊆ nodeBox nC nD ℓ u := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  let M : ℤ := max 0 ⌈R⌉
  refine ⟨fun _ ↦ -M, fun _ ↦ M, fun x hx j ↦ ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hcoord : |x (Sum.inr j)| ≤ R := by
    have h1 : ‖x (Sum.inr j)‖ ≤ ‖x‖ := norm_le_pi_norm x (Sum.inr j)
    simpa [Real.norm_eq_abs] using h1.trans hnorm
  have hM : R ≤ (M : ℝ) := (Int.le_ceil R).trans (Int.cast_le.mpr (le_max_right 0 ⌈R⌉))
  have habs := abs_le.mp hcoord
  refine ⟨?_, habs.2.trans hM⟩
  rw [Int.cast_neg]; linarith [habs.1, hM]

/-- **LP attainment on closed node relaxations `\Omega`**: when `P.contFeasUpper` is compact, any
nonempty closed subset `Ω ⊆ P.rootOmega ηMinus` attains its minimum of `P.masterObj`. -/
theorem exists_isMinOn_masterObj_of_closed_subset (hcomp : IsCompact P.contFeasUpper)
    {ηMinus : ℝ} {Ω : Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ)}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hsub : Ω ⊆ P.rootOmega ηMinus) :
    ∃ pStar ∈ Ω, IsMinOn P.masterObj Ω pStar := by
  obtain ⟨p₀, hp₀⟩ := hne
  let K : Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) := Ω ∩ {p | P.masterObj p ≤ P.masterObj p₀}
  have hK_ne : K.Nonempty := ⟨p₀, hp₀, show P.masterObj p₀ ≤ P.masterObj p₀ from le_rfl⟩
  have hK_closed : IsClosed K :=
    hclosed.inter (isClosed_le P.continuous_masterObj continuous_const)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  let C : ℝ := ‖P.c‖ * max R 0
  let B : ℝ := (Fintype.card (Fin nC ⊕ Fin nD) : ℝ) * C
  have hdot_le : ∀ x ∈ P.contFeasUpper, |P.c ⬝ᵥ x| ≤ B := fun x hx ↦ by
    have hnorm : ‖x‖ ≤ max R 0 := by
      have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      exact h1.trans (le_max_left R 0)
    calc |P.c ⬝ᵥ x| = |∑ i, P.c i * x i| := rfl
      _ ≤ ∑ i, |P.c i| * |x i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_; simp [abs_mul]
      _ ≤ ∑ _i : Fin nC ⊕ Fin nD, C := Finset.sum_le_sum fun i _ ↦ by
          have hc : |P.c i| ≤ ‖P.c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm P.c i
          have hx' : |x i| ≤ max R 0 := by
            have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
            simpa [Real.norm_eq_abs] using h1.trans hnorm
          exact mul_le_mul hc hx' (abs_nonneg _) (norm_nonneg _)
      _ = B := by simp [B, C, Finset.sum_const, nsmul_eq_mul]
  have hK_sub : K ⊆ P.contFeasUpper ×ˢ Set.Icc ηMinus (P.masterObj p₀ + B) := by
    rintro ⟨x, η⟩ ⟨hmemΩ, hobj⟩
    obtain ⟨hx_cont, hη_ge⟩ := (P.mem_rootOmega_iff).mp (hsub hmemΩ)
    have hx_bound : |P.c ⬝ᵥ x| ≤ B := hdot_le x hx_cont
    have hη_le : η ≤ P.masterObj p₀ + B := by
      have h1 : P.c ⬝ᵥ x + η ≤ P.masterObj p₀ := hobj
      have h2 : -B ≤ P.c ⬝ᵥ x := (abs_le.mp hx_bound).1
      linarith
    exact ⟨hx_cont, hη_ge, hη_le⟩
  have hK_comp : IsCompact K :=
    (hcomp.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  obtain ⟨pStar, hpStar_K, hpStar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne P.continuous_masterObj.continuousOn
  refine ⟨pStar, hpStar_K.1, fun p hp ↦ ?_⟩
  by_cases hpK : p ∈ K
  · exact hpStar_min hpK
  · have hgt : P.masterObj p₀ < P.masterObj p := by by_contra hle; exact hpK ⟨hp, not_lt.mp hle⟩
    exact (hpStar_min ⟨hp₀, show P.masterObj p₀ ≤ P.masterObj p₀ from le_rfl⟩).trans hgt.le

end GammaRobustMinMaxProblem

end RationalCompactnessAndAttainment

/-! ### 3. Linear boundary cut on integer linking coordinates & Lemma 1 check -/

section BilevelBoundaryCut

/-- Finite set of integer coordinates `j : Fin nD` whose index `Sum.inr j` lies in `I`. -/
noncomputable def linkingIntCoords (nC nD : ℕ) (I : Set (Fin nC ⊕ Fin nD)) : Finset (Fin nD) :=
  @Finset.filter (Fin nD) (fun j ↦ Sum.inr j ∈ I) (Classical.decPred _) Finset.univ

lemma linkingIntCoords_def (nC nD : ℕ) (I : Set (Fin nC ⊕ Fin nD)) :
    linkingIntCoords nC nD I =
      @Finset.filter (Fin nD) (fun j ↦ Sum.inr j ∈ I) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_linkingIntCoords_iff {nC nD : ℕ} {I : Set (Fin nC ⊕ Fin nD)} {j : Fin nD} :
    j ∈ linkingIntCoords nC nD I ↔ Sum.inr j ∈ I := by
  simp [linkingIntCoords_def]

/-- Linear boundary slack relative to box `[ℓ, u]` at reference point `xHat` over
`linkingIntCoords`. -/
noncomputable def boundarySlack {nC nD : ℕ} (I : Set (Fin nC ⊕ Fin nD)) (ℓ u : Fin nD → ℤ)
    (xHat x : (Fin nC ⊕ Fin nD) → ℝ) : ℝ :=
  ∑ j ∈ linkingIntCoords nC nD I,
    if ℓ j = u j then 0
    else if xHat (Sum.inr j) = (ℓ j : ℝ) then x (Sum.inr j) - (ℓ j : ℝ)
    else (u j : ℝ) - x (Sum.inr j)

lemma boundarySlack_def {nC nD : ℕ} (I : Set (Fin nC ⊕ Fin nD)) (ℓ u : Fin nD → ℤ)
    (xHat x : (Fin nC ⊕ Fin nD) → ℝ) :
    boundarySlack I ℓ u xHat x =
      ∑ j ∈ linkingIntCoords nC nD I,
        if ℓ j = u j then 0
        else if xHat (Sum.inr j) = (ℓ j : ℝ) then x (Sum.inr j) - (ℓ j : ℝ)
        else (u j : ℝ) - x (Sum.inr j) := rfl

lemma continuous_boundarySlack {nC nD : ℕ} (I : Set (Fin nC ⊕ Fin nD)) (ℓ u : Fin nD → ℤ)
    (xHat : (Fin nC ⊕ Fin nD) → ℝ) :
    Continuous (boundarySlack I ℓ u xHat) := by
  classical
  refine continuous_finsetSum _ fun j _ ↦ ?_
  by_cases h1 : ℓ j = u j
  · simp [h1, continuous_const]
  · by_cases h2 : xHat (Sum.inr j) = (ℓ j : ℝ)
    · simp only [h1, ↓reduceIte, h2]; exact (continuous_apply (Sum.inr j)).sub continuous_const
    · simp only [h1, ↓reduceIte, h2]; exact continuous_const.sub (continuous_apply (Sum.inr j))

lemma boundarySlack_eq_zero_of_eq_on {nC nD : ℕ} {I : Set (Fin nC ⊕ Fin nD)} {ℓ u : Fin nD → ℤ}
    {xHat x : (Fin nC ⊕ Fin nD) → ℝ}
    (hbd : ∀ j ∈ linkingIntCoords nC nD I,
      xHat (Sum.inr j) = (ℓ j : ℝ) ∨ xHat (Sum.inr j) = (u j : ℝ))
    (heq : ∀ i ∈ I, x i = xHat i) :
    boundarySlack I ℓ u xHat x = 0 := by
  rw [boundarySlack_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : x (Sum.inr j) = xHat (Sum.inr j) := heq (Sum.inr j) (mem_linkingIntCoords_iff.mp hj)
  split_ifs with h1 h2
  · rfl
  · linarith
  · rcases hbd j hj with hL | hU
    · exact False.elim (h2 hL)
    · linarith

lemma one_le_boundarySlack_of_ne {nC nD : ℕ} {I : Set (Fin nC ⊕ Fin nD)} {ℓ u : Fin nD → ℤ}
    {xHat x : (Fin nC ⊕ Fin nD) → ℝ}
    (hxBox : x ∈ nodeBox nC nD ℓ u)
    (hxInt : ∀ j : Fin nD, ∃ z : ℤ, (z : ℝ) = x (Sum.inr j))
    (hxHatInt : ∀ j : Fin nD, ∃ z : ℤ, (z : ℝ) = xHat (Sum.inr j))
    (hbd : ∀ j ∈ linkingIntCoords nC nD I,
      xHat (Sum.inr j) = (ℓ j : ℝ) ∨ xHat (Sum.inr j) = (u j : ℝ))
    {j₀ : Fin nD} (hj₀ : j₀ ∈ linkingIntCoords nC nD I)
    (hne : x (Sum.inr j₀) ≠ xHat (Sum.inr j₀)) :
    1 ≤ boundarySlack I ℓ u xHat x := by
  have hterm_nonneg : ∀ j ∈ linkingIntCoords nC nD I,
      0 ≤ (if ℓ j = u j then 0
        else if xHat (Sum.inr j) = (ℓ j : ℝ) then x (Sum.inr j) - (ℓ j : ℝ)
        else (u j : ℝ) - x (Sum.inr j)) := fun j _ ↦ by
    split_ifs <;> first | exact le_rfl | linarith [(hxBox j).1] | linarith [(hxBox j).2]
  have hj₀_ge : 1 ≤ (if ℓ j₀ = u j₀ then 0
      else if xHat (Sum.inr j₀) = (ℓ j₀ : ℝ) then x (Sum.inr j₀) - (ℓ j₀ : ℝ)
      else (u j₀ : ℝ) - x (Sum.inr j₀)) := by
    obtain ⟨zx, hzx⟩ := hxInt j₀
    obtain ⟨zh, hzh⟩ := hxHatInt j₀
    have hℓ_le : ℓ j₀ ≤ zx := Int.cast_le.mp (by rw [hzx]; exact (hxBox j₀).1)
    have hzx_le : zx ≤ u j₀ := Int.cast_le.mp (by rw [hzx]; exact (hxBox j₀).2)
    have hne_z : zx ≠ zh := fun h ↦ hne (by rw [← hzx, ← hzh, h])
    rcases hbd j₀ hj₀ with hL | hU
    · have hzh_eq : zh = ℓ j₀ := Int.cast_injective (hzh.trans hL)
      have hne_lu : ℓ j₀ ≠ u j₀ := fun h ↦ hne_z (by omega)
      simp only [hne_lu, ↓reduceIte, hL]; rw [← hzx]; exact_mod_cast (by omega : 1 ≤ zx - ℓ j₀)
    · have hzh_eq : zh = u j₀ := Int.cast_injective (hzh.trans hU)
      have hne_lu : ℓ j₀ ≠ u j₀ := fun h ↦ hne_z (by omega)
      by_cases hL : xHat (Sum.inr j₀) = (ℓ j₀ : ℝ)
      · exact False.elim (hne_lu (Int.cast_injective (hL.symm.trans hU)))
      · simp only [hne_lu, ↓reduceIte, hL]; rw [← hzx]; exact_mod_cast (by omega : 1 ≤ u j₀ - zx)
  rw [boundarySlack_def]
  exact hj₀_ge.trans (Finset.single_le_sum hterm_nonneg hj₀)

/-- Linear valid inequality cutting off `(xHat, η)` for `η < valHat` whenever `xHat` sits at
a boundary of `nodeBox nC nD ℓ u` on every integer linking coordinate. -/
noncomputable def bilevelBoundaryCut {nC nD : ℕ} (I : Set (Fin nC ⊕ Fin nD))
    (ℓ u : Fin nD → ℤ) (xHat : (Fin nC ⊕ Fin nD) → ℝ) (valHat ηMinus : ℝ) :
    Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) :=
  {p | valHat - max (valHat - ηMinus) 0 * boundarySlack I ℓ u xHat p.1 ≤ p.2}

lemma bilevelBoundaryCut_def {nC nD : ℕ} (I : Set (Fin nC ⊕ Fin nD))
    (ℓ u : Fin nD → ℤ) (xHat : (Fin nC ⊕ Fin nD) → ℝ) (valHat ηMinus : ℝ) :
    bilevelBoundaryCut I ℓ u xHat valHat ηMinus =
      {p | valHat - max (valHat - ηMinus) 0 * boundarySlack I ℓ u xHat p.1 ≤ p.2} := rfl

@[simp, grind =]
lemma mem_bilevelBoundaryCut_iff {nC nD : ℕ} {I : Set (Fin nC ⊕ Fin nD)}
    {ℓ u : Fin nD → ℤ} {xHat : (Fin nC ⊕ Fin nD) → ℝ} {valHat ηMinus : ℝ}
    {p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ} :
    p ∈ bilevelBoundaryCut I ℓ u xHat valHat ηMinus ↔
      valHat - max (valHat - ηMinus) 0 * boundarySlack I ℓ u xHat p.1 ≤ p.2 := Iff.rfl

/-- Every `bilevelBoundaryCut` half-space is closed. -/
theorem isClosed_bilevelBoundaryCut {nC nD : ℕ} (I : Set (Fin nC ⊕ Fin nD))
    (ℓ u : Fin nD → ℤ) (xHat : (Fin nC ⊕ Fin nD) → ℝ) (valHat ηMinus : ℝ) :
    IsClosed (bilevelBoundaryCut I ℓ u xHat valHat ηMinus) :=
  isClosed_le
    (continuous_const.sub (continuous_const.mul
      ((continuous_boundarySlack I ℓ u xHat).comp continuous_fst)))
    continuous_snd

/-- Whenever `x` agrees with `xHat` on `I` and `η < valHat`, `(x, η)` is excluded by
`bilevelBoundaryCut I ℓ u xHat valHat ηMinus`. -/
theorem notMem_bilevelBoundaryCut_of_eq_on_I {nC nD : ℕ} {I : Set (Fin nC ⊕ Fin nD)}
    {ℓ u : Fin nD → ℤ} {xHat x : (Fin nC ⊕ Fin nD) → ℝ} {valHat ηMinus η : ℝ}
    (hbd : ∀ j ∈ linkingIntCoords nC nD I,
      xHat (Sum.inr j) = (ℓ j : ℝ) ∨ xHat (Sum.inr j) = (u j : ℝ))
    (heq : ∀ i ∈ I, x i = xHat i) (hlt : η < valHat) :
    (x, η) ∉ bilevelBoundaryCut I ℓ u xHat valHat ηMinus := by
  rw [mem_bilevelBoundaryCut_iff, boundarySlack_eq_zero_of_eq_on hbd heq, mul_zero, sub_zero]
  exact not_le_of_gt hlt

namespace GammaRobustMinMaxProblem

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- Under `HasBinaryLowerDomain`, `HasNonemptyLowerLevel`, and `IsNonincreasingDev P.Δf`,
bilevel feasibility `P.robustLowerVal Γ x ≤ η` at `x ∈ P.feasUpper` is equivalent to
`P.subprobValFun Γ ℓ x ≤ η` for all `ℓ ∈ leeKwonIndexSet nY Γ`. -/
theorem bilevelFeasible_iff_forall_subprobValFun_le (hbin : P.HasBinaryLowerDomain)
    (hne : P.HasNonemptyLowerLevel) (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ P.feasUpper) (η : ℝ) :
    P.robustLowerVal Γ x ≤ η ↔ ∀ ℓ ∈ leeKwonIndexSet nY Γ, P.subprobValFun Γ ℓ x ≤ η := by
  rw [P.lemma_1 hbin hne hord hx]
  exact ⟨fun h ℓ hℓ ↦ (Finset.le_sup' (fun ℓ' ↦ P.subprobValFun Γ ℓ' x) hℓ).trans h,
    Finset.sup'_le _ _⟩

/-- Global validity of `bilevelBoundaryCut`: every epigraph-feasible point `(x, η)` in
`nodeBox nC nD ℓ u` satisfies the cut generated at `xHat ∈ P.feasUpper ∩ nodeBox nC nD ℓ u`. -/
theorem mem_bilevelBoundaryCut_of_epiFeasible {I : Set (Fin nC ⊕ Fin nD)}
    (hI : I ⊆ intCoordSet nC nD) (hdep : DependsOnlyOn P.Y I) {Γ : ℕ} {ηMinus : ℝ}
    (hη : ∀ x ∈ P.feasUpper, ηMinus ≤ P.robustLowerVal Γ x)
    {ℓ u : Fin nD → ℤ} {xHat : (Fin nC ⊕ Fin nD) → ℝ}
    (hxHat_feas : xHat ∈ P.feasUpper)
    (hbd : ∀ j ∈ linkingIntCoords nC nD I,
      xHat (Sum.inr j) = (ℓ j : ℝ) ∨ xHat (Sum.inr j) = (u j : ℝ))
    {valHat : ℝ} (hval : valHat ≤ P.robustLowerVal Γ xHat)
    {p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ} (hp : p ∈ P.epiFeasibleSet Γ)
    (hpBox : p.1 ∈ nodeBox nC nD ℓ u) :
    p ∈ bilevelBoundaryCut I ℓ u xHat valHat ηMinus := by
  rcases p with ⟨x, η⟩
  obtain ⟨hx_feas, hη_rob⟩ := (P.mem_epiFeasibleSet_iff).mp hp
  rw [mem_bilevelBoundaryCut_iff]
  by_cases hagree : ∀ i ∈ I, x i = xHat i
  · rw [boundarySlack_eq_zero_of_eq_on hbd hagree, mul_zero, sub_zero]
    have hEqVal := (P.robustLowerVal_dependsOnlyOn Γ hdep).eq_of_agree_on hagree
    linarith [hval, hEqVal, hη_rob]
  · push Not at hagree
    obtain ⟨i, hiI, hine⟩ := hagree
    obtain ⟨j₀, hj₀_eq⟩ := (mem_intCoordSet_iff nC nD i).mp (hI hiI)
    have hj₀ : j₀ ∈ linkingIntCoords nC nD I :=
      mem_linkingIntCoords_iff.mpr (hj₀_eq ▸ hiI)
    have hslack : 1 ≤ boundarySlack I ℓ u xHat x :=
      one_le_boundarySlack_of_ne hpBox ((P.mem_feasUpper_iff).mp hx_feas).2
        ((P.mem_feasUpper_iff).mp hxHat_feas).2 hbd hj₀ (hj₀_eq ▸ hine)
    have hnn : (0 : ℝ) ≤ max (valHat - ηMinus) (0 : ℝ) := le_max_right (valHat - ηMinus) (0 : ℝ)
    have hmul : max (valHat - ηMinus) (0 : ℝ) ≤
        max (valHat - ηMinus) (0 : ℝ) * boundarySlack I ℓ u xHat x :=
      le_mul_of_one_le_right hnn hslack
    have hM_ge : valHat - ηMinus ≤ max (valHat - ηMinus) (0 : ℝ) := le_max_left _ _
    have hη_ge : ηMinus ≤ P.robustLowerVal Γ x := hη x hx_feas
    linarith [hmul, hM_ge, hη_ge, hη_rob]

end GammaRobustMinMaxProblem

end BilevelBoundaryCut

/-! ### 4. Branch-and-cut search tree and finite convergence -/

section BranchAndCutTreeDef

/-- Explicit finite branch-and-cut search tree. -/
inductive BncTree (nC nD : ℕ) where
  /-- Leaf pruned because the node subproblem is infeasible. -/
  | infeasible : BncTree nC nD
  /-- Leaf pruned by upper bound `c^\top x^k + \eta^k \ge U`. -/
  | prunedByBound : BncTree nC nD
  /-- Leaf reaching a bilevel-feasible node optimum `(x^k, \eta^k)`. -/
  | bilevelOptimal (x : (Fin nC ⊕ Fin nD) → ℝ) (η : ℝ) : BncTree nC nD
  /-- MIP cutting-plane iteration at the current node before branching. -/
  | mipCutStep (child : BncTree nC nD) : BncTree nC nD
  /-- Bilevel cutting-plane iteration separating `(x^k, \eta^k)` via `bilevelBoundaryCut`. -/
  | bilevelCutStep (child : BncTree nC nD) : BncTree nC nD
  /-- Branching node splitting integer coordinate `j` into left and right child subtrees. -/
  | branch (j : Fin nD) (left right : BncTree nC nD) : BncTree nC nD

namespace BncTree

/-- Total number of search-tree nodes explored. -/
def nodeCount {nC nD : ℕ} : BncTree nC nD → ℕ
  | .infeasible => 1
  | .prunedByBound => 1
  | .bilevelOptimal _ _ => 1
  | .mipCutStep child => child.nodeCount
  | .bilevelCutStep child => child.nodeCount
  | .branch _ left right => 1 + left.nodeCount + right.nodeCount

/-- Total number of cutting planes (MIP cuts and bilevel cuts) added across the tree. -/
def cutCount {nC nD : ℕ} : BncTree nC nD → ℕ
  | .infeasible => 0
  | .prunedByBound => 0
  | .bilevelOptimal _ _ => 0
  | .mipCutStep child => 1 + child.cutCount
  | .bilevelCutStep child => 1 + child.cutCount
  | .branch _ left right => left.cutCount + right.cutCount

@[simp] lemma nodeCount_infeasible {nC nD : ℕ} : (infeasible : BncTree nC nD).nodeCount = 1 := rfl
@[simp] lemma nodeCount_prunedByBound {nC nD : ℕ} : (prunedByBound : BncTree nC nD).nodeCount = 1 :=
  rfl
@[simp] lemma nodeCount_bilevelOptimal {nC nD : ℕ} (x : (Fin nC ⊕ Fin nD) → ℝ) (η : ℝ) :
    (bilevelOptimal x η).nodeCount = 1 := rfl
@[simp] lemma nodeCount_mipCutStep {nC nD : ℕ} (child : BncTree nC nD) :
    (mipCutStep child).nodeCount = child.nodeCount := rfl
@[simp] lemma nodeCount_bilevelCutStep {nC nD : ℕ} (child : BncTree nC nD) :
    (bilevelCutStep child).nodeCount = child.nodeCount := rfl
@[simp] lemma nodeCount_branch {nC nD : ℕ} (j : Fin nD) (left right : BncTree nC nD) :
    (branch j left right).nodeCount = 1 + left.nodeCount + right.nodeCount := rfl

@[simp] lemma cutCount_infeasible {nC nD : ℕ} : (infeasible : BncTree nC nD).cutCount = 0 := rfl
@[simp] lemma cutCount_prunedByBound {nC nD : ℕ} : (prunedByBound : BncTree nC nD).cutCount = 0 :=
  rfl
@[simp] lemma cutCount_bilevelOptimal {nC nD : ℕ} (x : (Fin nC ⊕ Fin nD) → ℝ) (η : ℝ) :
    (bilevelOptimal x η).cutCount = 0 := rfl
@[simp] lemma cutCount_mipCutStep {nC nD : ℕ} (child : BncTree nC nD) :
    (mipCutStep child).cutCount = 1 + child.cutCount := rfl
@[simp] lemma cutCount_bilevelCutStep {nC nD : ℕ} (child : BncTree nC nD) :
    (bilevelCutStep child).cutCount = 1 + child.cutCount := rfl
@[simp] lemma cutCount_branch {nC nD : ℕ} (j : Fin nD) (left right : BncTree nC nD) :
    (branch j left right).cutCount = left.cutCount + right.cutCount := rfl

/-- Every branch-and-cut search tree `t` visits at least one node (`1 ≤ t.nodeCount`). -/
theorem one_le_nodeCount {nC nD : ℕ} (t : BncTree nC nD) : 1 ≤ t.nodeCount := by
  induction t with
  | infeasible | prunedByBound | bilevelOptimal _ _ => simp
  | mipCutStep _ ih | bilevelCutStep _ ih => simpa using ih
  | branch _ _ _ ihL _ => simp; omega

/-- Canonical projection from `BncTree nC nD` to `BranchCutTree (Fin nD)`, forgetting cut
annotations and flooring optimal linking/integer coordinates at `bilevelOptimal` leaves. -/
noncomputable def toBranchCutTree {nC nD : ℕ} : BncTree nC nD → BranchCutTree (Fin nD)
  | .infeasible => .infeasible
  | .prunedByBound => .prunedByBound
  | .bilevelOptimal x _ => .integralOpt (fun j ↦ ⌊x (Sum.inr j)⌋)
  | .mipCutStep c => c.toBranchCutTree
  | .bilevelCutStep c => c.toBranchCutTree
  | .branch j l r => .branch j l.toBranchCutTree r.toBranchCutTree

lemma toBranchCutTree_def {nC nD : ℕ} (t : BncTree nC nD) :
    t.toBranchCutTree = match t with
      | .infeasible => .infeasible
      | .prunedByBound => .prunedByBound
      | .bilevelOptimal x _ => .integralOpt (fun j ↦ ⌊x (Sum.inr j)⌋)
      | .mipCutStep c => c.toBranchCutTree
      | .bilevelCutStep c => c.toBranchCutTree
      | .branch j l r => .branch j l.toBranchCutTree r.toBranchCutTree := by
  cases t <;> rfl

/-- Projecting a `BncTree` to `BranchCutTree (Fin nD)` preserves `nodeCount`. -/
@[simp]
theorem toBranchCutTree_nodeCount {nC nD : ℕ} (t : BncTree nC nD) :
    t.toBranchCutTree.nodeCount = t.nodeCount := by
  induction t with
  | infeasible => rfl
  | prunedByBound => rfl
  | bilevelOptimal _ _ => rfl
  | mipCutStep _ ih => simp [toBranchCutTree, ih]
  | bilevelCutStep _ ih => simp [toBranchCutTree, ih]
  | branch _ _ _ ihL ihR => simp [toBranchCutTree, ihL, ihR]

end BncTree

end BranchAndCutTreeDef

end

end Papers.arxiv_2608_17876
