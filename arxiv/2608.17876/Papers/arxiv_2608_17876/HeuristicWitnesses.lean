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

public import Papers.arxiv_2608_17876.Heuristic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Strict-Gap, Separating, and Exactness Witnesses

Witnesses and counterexamples complementing `Heuristic` for Section 3 of Yasmine Beck, *Exact
and Heuristic Methods for $\Gamma$-Robust
Min-Max Problems* (`arXiv:2608.17876`):

1. **Strict heuristic gap (`exists_heuristic_strict_gap`)**: a 2-variable lower-level instance
   `strictGapProblem` satisfying every standing assumption (`HasBinaryLowerDomain`,
   `IsNonincreasingDev` with positive entries, `1 ≤ Γ ≤ nY`, `HasNonemptyLowerLevel`,
   `HasCompactJointFeasible`, and `HasBoundedIntLowerLinking`) on which `heuristicRun` terminates
   with strict lower and upper gaps `L = -4 < -1 = robOptVal 1 < 0 = u`.
2. **Epigraph vs. literal separation (`exists_heuristic_upper_lt_literalRobOptVal`)**: on
   `epigraphLiteralGapProblem` (with positive nonincreasing deviations `2 > 1 / 2 > 0`),
   `heuristicRun` returns finite upper bound `u = 1 = robOptVal 1 < 2 = literalRobOptVal 1`.
3. **Zero-budget and active-support exactness witness
   (`heuristicRun_exact_zero_and_active_support_witness`)**: non-vacuity witness exercising
   `heuristicRun_exact_of_Gamma_eq_zero` at `Γ = 0` and `heuristicRun_exact_of_support_card_le` /
   `heuristicRun_exact_of_active_support` at `1 ≤ Γ < nY` (`Γ = 1`, `nY = 2`, `ℓ = 3`).

## Main declarations

- `exists_heuristic_strict_gap`
- `exists_heuristic_upper_lt_literalRobOptVal`
- `heuristicRun_exact_zero_and_active_support_witness`

## Source correspondence

Corresponds to Section 3 (`\label{sec:heuristic}`, `Theorem 2` and Bertsimas–Sim exactness
conditions) of `exact-heuristic-gamma-robust-min-max.tex`.

## Formalization Notes

`exists_heuristic_upper_lt_literalRobOptVal` complements `exists_literal_robMinMax_ne_epigraph`
(in `Papers.arxiv_2608_17876.Problem`) by showing that `heuristicRun`'s upper bound
`u = c^\top x^* + \Phi_{\mathrm{rob}}(x^*)` certifies `robOptVal 1 = 1` strictly below the literal
`\eqref{eq:rob-min-max}` optimum `literalRobOptVal 1 = 2`.
-/

namespace Papers.arxiv_2608_17876

public section

open Optimization
open scoped Matrix

section HeuristicWitnesses

private def sgX (k : ℝ) : (Fin 0 ⊕ Fin 1) → ℝ := Sum.elim Fin.elim0 ![k]
private def sgY₀ : Fin 2 → ℝ := ![0, 0]
private def sgY₁ : Fin 2 → ℝ := ![0, 1]
private def sgY₂ : Fin 2 → ℝ := ![1, 1]

private noncomputable def strictGapProblem : GammaRobustMinMaxProblem 0 1 2 2 where
  c := Sum.elim Fin.elim0 ![2]
  f := ![5, 1]
  Δf := ![10, 4]
  A := Matrix.of fun r _ ↦ if r = 0 then 1 else -1
  a := ![0, -2]
  Y := fun x ↦
    if x (Sum.inr 0) = 0 then {sgY₀} else if x (Sum.inr 0) = 1 then {sgY₁} else {sgY₂}

private lemma strictGapProblem_hasBinary : strictGapProblem.HasBinaryLowerDomain :=
  (GammaRobustMinMaxProblem.hasBinaryLowerDomain_iff _).mpr fun _ y hy ↦ by
    dsimp only [strictGapProblem] at hy
    split_ifs at hy <;> rcases Set.mem_singleton_iff.mp hy with rfl <;>
      exact fun i ↦ by fin_cases i <;> simp [sgY₀, sgY₁, sgY₂, isBinary_iff]

private lemma strictGapProblem_dev_pos : ∀ i : Fin 2, 0 < strictGapProblem.Δf i :=
  fun i ↦ by fin_cases i <;> norm_num [strictGapProblem]

private lemma strictGapProblem_isNonincreasing : IsNonincreasingDev strictGapProblem.Δf :=
  isNonincreasingDev_iff.mpr
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | norm_num [strictGapProblem],
     fun i ↦ (strictGapProblem_dev_pos i).le⟩

private lemma strictGapProblem_feasUpper :
    strictGapProblem.feasUpper = {sgX 0, sgX 1, sgX 2} := by
  ext x; rw [strictGapProblem.mem_feasUpper_iff]; constructor
  · rintro ⟨hA, hz⟩; obtain ⟨z, hz0⟩ := hz 0
    have hr0 : (0 : ℝ) ≤ x (Sum.inr 0) := by
      simpa [strictGapProblem, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 0
    have hr1 : (-2 : ℝ) ≤ -x (Sum.inr 0) := by
      simpa [strictGapProblem, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 1
    have hz_ge : (0 : ℤ) ≤ z := (Int.cast_le (R := ℝ)).mp (by simpa [hz0] using hr0)
    have hz_le : z ≤ 2 := (Int.cast_le (R := ℝ)).mp (by rw [hz0]; norm_num; linarith)
    rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2) with rfl | rfl | rfl <;>
      [left; (right; left); (right; right)] <;>
      exact funext fun k ↦ match k with
        | Sum.inl i => i.elim0
        | Sum.inr j => by fin_cases j; simp [sgX, ← hz0]
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun r ↦ by fin_cases r <;> norm_num [strictGapProblem, sgX, Matrix.mulVec, dotProduct],
        fun _ ↦ ⟨0, by simp [sgX]⟩⟩
    · exact ⟨fun r ↦ by fin_cases r <;> norm_num [strictGapProblem, sgX, Matrix.mulVec, dotProduct],
        fun _ ↦ ⟨1, by simp [sgX]⟩⟩
    · exact ⟨fun r ↦ by fin_cases r <;> norm_num [strictGapProblem, sgX, Matrix.mulVec, dotProduct],
        fun _ ↦ ⟨2, by simp [sgX]⟩⟩

private lemma strictGapProblem_hasNonempty : strictGapProblem.HasNonemptyLowerLevel :=
  (GammaRobustMinMaxProblem.hasNonemptyLowerLevel_iff _).mpr fun _ _ ↦ by
    dsimp only [strictGapProblem]; split_ifs <;> exact Set.singleton_nonempty _

private lemma strictGapProblem_hasCompact : strictGapProblem.HasCompactJointFeasible := by
  have hjoint : strictGapProblem.jointFeasibleSet =
      {(sgX 0, sgY₀), (sgX 1, sgY₁), (sgX 2, sgY₂)} := by
    ext ⟨x, y⟩
    simp only [strictGapProblem.mem_jointFeasibleSet_iff, strictGapProblem_feasUpper,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨(rfl | rfl | rfl), hy⟩
      · left; exact ⟨rfl, Set.mem_singleton_iff.mp (by simpa [strictGapProblem, sgX] using hy)⟩
      · right; left
        exact ⟨rfl, Set.mem_singleton_iff.mp (by simpa [strictGapProblem, sgX] using hy)⟩
      · right; right
        exact ⟨rfl, Set.mem_singleton_iff.mp (by simpa [strictGapProblem, sgX] using hy)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, by simp [strictGapProblem, sgX]⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [strictGapProblem, sgX]⟩
      · exact ⟨Or.inr (Or.inr rfl), by simp [strictGapProblem, sgX]⟩
  exact (GammaRobustMinMaxProblem.hasCompactJointFeasible_iff _).mpr
    ⟨⟨(sgX 0, sgY₀), hjoint ▸ Set.mem_insert _ _⟩,
      hjoint ▸ ((isCompact_singleton.insert (sgX 1, sgY₁)).insert (sgX 0, sgY₀))⟩

private lemma strictGapProblem_hasLink :
    strictGapProblem.HasBoundedIntLowerLinking (intCoordSet 0 1) :=
  strictGapProblem.hasBoundedIntLowerLinking_of_compact_intCoords Set.Subset.rfl
    ((dependsOnlyOn_iff _ _).mpr fun x x' ha ↦ by
      have h0 := ha (Sum.inr 0) (inr_mem_intCoordSet 0 1 0)
      dsimp only [strictGapProblem]; rw [h0])
    (strictGapProblem.isCompact_feasUpper_of_compactJoint
      strictGapProblem_hasNonempty strictGapProblem_hasCompact)

private lemma subprobValFun_eq_of_Y_singleton {nC nD nY m : ℕ}
    (P : GammaRobustMinMaxProblem nC nD nY m) {Γ ℓ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} (hY : P.Y x = {y}) :
    P.subprobValFun Γ ℓ x = subprobObj P.f P.Δf Γ ℓ y := by
  rw [P.subprobValFun_def, hY, Set.image_singleton, csSup_singleton]

private lemma leeKwonIndexSet_two_one : leeKwonIndexSet 2 1 = {2, 3} := by
  ext ℓ; rw [mem_leeKwonIndexSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨hlo, hhi, _⟩)
    · right; rfl
    · left; omega
  · rintro (rfl | rfl)
    · exact Or.inr ⟨le_rfl, by decide, by decide⟩
    · exact Or.inl rfl

private lemma robustLowerVal_two_one_of_eq {nC nD m : ℕ}
    {P : GammaRobustMinMaxProblem nC nD 2 m}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hord : IsNonincreasingDev P.Δf) {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ P.feasUpper) :
    P.robustLowerVal 1 x = max (P.subprobValFun 1 2 x) (P.subprobValFun 1 3 x) := by
  rw [P.lemma_1 hbin hne hord hx]
  refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_) (max_le ?_ ?_)
  · rw [leeKwonIndexSet_two_one, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact Finset.le_sup' (fun ℓ ↦ P.subprobValFun 1 ℓ x)
      (by rw [leeKwonIndexSet_two_one]; exact Finset.mem_insert_self _ _)
  · exact Finset.le_sup' (fun ℓ ↦ P.subprobValFun 1 ℓ x) (nY_add_one_mem_leeKwonIndexSet 2 1)

private lemma isMin_three_eq {α : Type*} {S : Set α} {a₀ a₁ a₂ : α} (hS : S = {a₀, a₁, a₂})
    {φ : α → ℝ} {xS : α} (hxS : xS ∈ S) (hmin : IsMinOn φ S xS) {val : ℝ}
    (h0 : val ≤ φ a₀) (h1 : val ≤ φ a₁) (h2 : val ≤ φ a₂)
    (hatt : φ a₀ = val ∨ φ a₁ = val ∨ φ a₂ = val) :
    φ xS = val := by
  refine le_antisymm ?_ ?_
  · rcases hatt with h | h | h
    · exact (hmin (hS ▸ Set.mem_insert _ _)).trans_eq h
    · exact (hmin (hS ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))).trans_eq h
    · exact (hmin (hS ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))).trans_eq h
  · rw [hS] at hxS; rcases hxS with rfl | rfl | rfl <;> assumption

private lemma strictGapProblem_c_dot (k : ℝ) : strictGapProblem.c ⬝ᵥ sgX k = 2 * k := by
  simp [strictGapProblem, sgX, dotProduct, Fintype.sum_sum_type]

private lemma strictGapProblem_subprob2 (y : Fin 2 → ℝ) :
    subprobObj strictGapProblem.f strictGapProblem.Δf 1 2 y = -4 - y 0 + y 1 := by
  have hfilt2 : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 2) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  rw [subprobObj_eq_dotProduct_sub, hfilt2, Fin.sum_univ_two,
    show devAt strictGapProblem.Δf 2 = strictGapProblem.Δf 1 from
      devAt_add_one_fin strictGapProblem.Δf 1]
  simp [strictGapProblem, dotProduct]; ring

private lemma strictGapProblem_subprob3 (y : Fin 2 → ℝ) :
    subprobObj strictGapProblem.f strictGapProblem.Δf 1 3 y = -5 * y 0 - 3 * y 1 := by
  rw [subprobObj_nY_add_one, Fin.sum_univ_two]; simp [strictGapProblem, dotProduct]; ring

private lemma strictGapProblem_vals :
    (strictGapProblem.subprobValFun 1 2 (sgX 0) = -4 ∧
      strictGapProblem.subprobValFun 1 2 (sgX 1) = -3 ∧
      strictGapProblem.subprobValFun 1 2 (sgX 2) = -4) ∧
    (strictGapProblem.subprobValFun 1 3 (sgX 0) = 0 ∧
      strictGapProblem.subprobValFun 1 3 (sgX 1) = -3 ∧
      strictGapProblem.subprobValFun 1 3 (sgX 2) = -8) ∧
    (strictGapProblem.robustLowerVal 1 (sgX 0) = 0 ∧
      strictGapProblem.robustLowerVal 1 (sgX 1) = -3 ∧
      strictGapProblem.robustLowerVal 1 (sgX 2) = -4) := by
  have hY0 : strictGapProblem.Y (sgX 0) = {sgY₀} := by simp [strictGapProblem, sgX]
  have hY1 : strictGapProblem.Y (sgX 1) = {sgY₁} := by simp [strictGapProblem, sgX]
  have hY2 : strictGapProblem.Y (sgX 2) = {sgY₂} := by simp [strictGapProblem, sgX]
  have h20 : strictGapProblem.subprobValFun 1 2 (sgX 0) = -4 :=
    by rw [subprobValFun_eq_of_Y_singleton _ hY0, strictGapProblem_subprob2]; norm_num [sgY₀]
  have h21 : strictGapProblem.subprobValFun 1 2 (sgX 1) = -3 :=
    by rw [subprobValFun_eq_of_Y_singleton _ hY1, strictGapProblem_subprob2]; norm_num [sgY₁]
  have h22 : strictGapProblem.subprobValFun 1 2 (sgX 2) = -4 :=
    by rw [subprobValFun_eq_of_Y_singleton _ hY2, strictGapProblem_subprob2]; norm_num [sgY₂]
  have h30 : strictGapProblem.subprobValFun 1 3 (sgX 0) = 0 :=
    by rw [subprobValFun_eq_of_Y_singleton _ hY0, strictGapProblem_subprob3]; norm_num [sgY₀]
  have h31 : strictGapProblem.subprobValFun 1 3 (sgX 1) = -3 :=
    by rw [subprobValFun_eq_of_Y_singleton _ hY1, strictGapProblem_subprob3]; norm_num [sgY₁]
  have h32 : strictGapProblem.subprobValFun 1 3 (sgX 2) = -8 :=
    by rw [subprobValFun_eq_of_Y_singleton _ hY2, strictGapProblem_subprob3]; norm_num [sgY₂]
  have hx0 : sgX 0 ∈ strictGapProblem.feasUpper := strictGapProblem_feasUpper ▸ Set.mem_insert _ _
  have hx1 : sgX 1 ∈ strictGapProblem.feasUpper :=
    strictGapProblem_feasUpper ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hx2 : sgX 2 ∈ strictGapProblem.feasUpper := strictGapProblem_feasUpper ▸
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [robustLowerVal_two_one_of_eq strictGapProblem_hasBinary strictGapProblem_hasNonempty
      strictGapProblem_isNonincreasing hx0, h20, h30]; norm_num
  · rw [robustLowerVal_two_one_of_eq strictGapProblem_hasBinary strictGapProblem_hasNonempty
      strictGapProblem_isNonincreasing hx1, h21, h31]; norm_num
  · rw [robustLowerVal_two_one_of_eq strictGapProblem_hasBinary strictGapProblem_hasNonempty
      strictGapProblem_isNonincreasing hx2, h22, h32]; norm_num

private lemma strictGapProblem_robOptVal : strictGapProblem.robOptVal 1 = -1 := by
  obtain ⟨xE, hxE, _, _, hminE, hEqE⟩ := strictGapProblem.exists_isMinOn_epiFeasibleSet 1
    strictGapProblem_hasBinary strictGapProblem_hasNonempty strictGapProblem_hasCompact
    strictGapProblem_hasLink
  obtain ⟨_, _, hphi0, hphi1, hphi2⟩ := strictGapProblem_vals
  have hminF : IsMinOn (fun x ↦ strictGapProblem.c ⬝ᵥ x + strictGapProblem.robustLowerVal 1 x)
      strictGapProblem.feasUpper xE := fun x hx ↦
    hminE (show (x, strictGapProblem.robustLowerVal 1 x) ∈ strictGapProblem.epiFeasibleSet 1 from
      (strictGapProblem.mem_epiFeasibleSet_iff).mpr ⟨hx, le_rfl⟩)
  rw [hEqE]
  exact isMin_three_eq strictGapProblem_feasUpper hxE hminF
    (by linarith [strictGapProblem_c_dot 0, hphi0])
    (by linarith [strictGapProblem_c_dot 1, hphi1])
    (by linarith [strictGapProblem_c_dot 2, hphi2])
    (Or.inr (Or.inl (by linarith [strictGapProblem_c_dot 1, hphi1])))

private lemma strictGapProblem_subprobMinVals :
    strictGapProblem.subprobMinVal 1 2 = -4 ∧
    strictGapProblem.subprobMinVal 1 3 = -4 ∧
    strictGapProblem.heuristicLowerBound 1 = -4 := by
  obtain ⟨⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩, _⟩ := strictGapProblem_vals
  obtain ⟨x2, hx2, hmin2, hEq2⟩ := strictGapProblem.exists_isMinOn_subprobValFun
    strictGapProblem_hasNonempty strictGapProblem_hasCompact strictGapProblem_hasLink 1 2
  obtain ⟨x3, hx3, hmin3, hEq3⟩ := strictGapProblem.exists_isMinOn_subprobValFun
    strictGapProblem_hasNonempty strictGapProblem_hasCompact strictGapProblem_hasLink 1 3
  have hv2 : strictGapProblem.subprobMinVal 1 2 = -4 := hEq2.trans <|
    isMin_three_eq strictGapProblem_feasUpper hx2 hmin2
      (by linarith [strictGapProblem_c_dot 0, h20])
      (by linarith [strictGapProblem_c_dot 1, h21])
      (by linarith [strictGapProblem_c_dot 2, h22])
      (Or.inl (by linarith [strictGapProblem_c_dot 0, h20]))
  have hv3 : strictGapProblem.subprobMinVal 1 3 = -4 := hEq3.trans <|
    isMin_three_eq strictGapProblem_feasUpper hx3 hmin3
      (by linarith [strictGapProblem_c_dot 0, h30])
      (by linarith [strictGapProblem_c_dot 1, h31])
      (by linarith [strictGapProblem_c_dot 2, h32])
      (Or.inr (Or.inr (by linarith [strictGapProblem_c_dot 2, h32])))
  have hL : strictGapProblem.heuristicLowerBound 1 = -4 := by
    refine le_antisymm ?_ ?_
    · rw [strictGapProblem.heuristicLowerBound_def]
      refine Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_
      rw [leeKwonIndexSet_two_one, Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;> linarith [hv2, hv3]
    · rw [← hv3]
      exact strictGapProblem.subprobMinVal_le_heuristicLowerBound
        (nY_add_one_mem_leeKwonIndexSet 2 1)
  exact ⟨hv2, hv3, hL⟩

/-- Strict-gap witness (`L < robOptVal < u`): there exists an instance satisfying every
standing assumption (`HasBinaryLowerDomain`, `IsNonincreasingDev` with positive entries,
`1 ≤ Γ ≤ nY`, `HasNonemptyLowerLevel`, `HasCompactJointFeasible`, and `HasBoundedIntLowerLinking`)
on which `heuristicRun` has both a strict lower-bound gap and a strict upper-bound gap
(`L = -4 < -1 = robOptVal 1 < 0 = u`). -/
theorem exists_heuristic_strict_gap :
    ∃ (P : GammaRobustMinMaxProblem 0 1 2 2) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 1))
      (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
      (hlink : P.HasBoundedIntLowerLinking I),
      P.HasBinaryLowerDomain ∧ IsNonincreasingDev P.Δf ∧ (∀ i, 0 < P.Δf i) ∧
      (1 ≤ Γ ∧ Γ ≤ 2) ∧ ∃ xStar ∈ P.feasUpper, ∃ L u : ℝ,
        P.heuristicRun hne hcomp hlink Γ = (some xStar, L, (u : WithTop ℝ)) ∧
        L = -4 ∧ P.robOptVal Γ = -1 ∧ u = 0 ∧ L < P.robOptVal Γ ∧ P.robOptVal Γ < u := by
  obtain ⟨⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩, ⟨hphi0, _, hphi2⟩⟩ := strictGapProblem_vals
  obtain ⟨hv2, hv3, hL_val⟩ := strictGapProblem_subprobMinVals
  have hdet2 : strictGapProblem.detSubprobSol strictGapProblem_hasNonempty
      strictGapProblem_hasCompact strictGapProblem_hasLink 1 2 = sgX 0 := by
    obtain ⟨hxS, _, hEq⟩ := strictGapProblem.detSubprobSol_spec strictGapProblem_hasNonempty
      strictGapProblem_hasCompact strictGapProblem_hasLink 1 2
    rw [hv2] at hEq; rw [strictGapProblem_feasUpper] at hxS
    rcases hxS with h0 | h1 | h2
    · exact h0
    · linarith [hEq, h1 ▸ strictGapProblem_c_dot 1, h1 ▸ h21]
    · linarith [hEq, h2 ▸ strictGapProblem_c_dot 2, h2 ▸ h22]
  have hdet3 : strictGapProblem.detSubprobSol strictGapProblem_hasNonempty
      strictGapProblem_hasCompact strictGapProblem_hasLink 1 3 = sgX 2 := by
    obtain ⟨hxS, _, hEq⟩ := strictGapProblem.detSubprobSol_spec strictGapProblem_hasNonempty
      strictGapProblem_hasCompact strictGapProblem_hasLink 1 3
    rw [hv3] at hEq; rw [strictGapProblem_feasUpper] at hxS
    rcases hxS with h0 | h1 | h2
    · linarith [hEq, h0 ▸ strictGapProblem_c_dot 0, h0 ▸ h30]
    · linarith [hEq, h1 ▸ strictGapProblem_c_dot 1, h1 ▸ h31]
    · exact h2
  obtain ⟨xStar, hxStar, ℓStar, hℓStar, u, hxStar_eq, hres_eq, _, hu_val, _, _, _⟩ :=
    strictGapProblem.theorem_2_heuristic strictGapProblem_hasBinary strictGapProblem_hasNonempty
      strictGapProblem_hasCompact strictGapProblem_hasLink strictGapProblem_isNonincreasing 1
  have hu_val0 : u = 0 := by
    rw [leeKwonIndexSet_two_one, Finset.mem_insert, Finset.mem_singleton] at hℓStar
    rcases hℓStar with rfl | rfl
    · rw [hxStar_eq, hdet2] at hu_val; linarith [hu_val, strictGapProblem_c_dot 0, hphi0]
    · rw [hxStar_eq, hdet3] at hu_val; linarith [hu_val, strictGapProblem_c_dot 2, hphi2]
  refine ⟨strictGapProblem, 1, intCoordSet 0 1, strictGapProblem_hasNonempty,
    strictGapProblem_hasCompact, strictGapProblem_hasLink, strictGapProblem_hasBinary,
    strictGapProblem_isNonincreasing, strictGapProblem_dev_pos, ⟨le_rfl, by norm_num⟩,
    xStar, hxStar, -4, u, ?_, rfl, strictGapProblem_robOptVal, hu_val0, ?_, ?_⟩
  · simpa [hL_val] using hres_eq
  · linarith [strictGapProblem_robOptVal]
  · linarith [strictGapProblem_robOptVal, hu_val0]

private lemma epigraphLiteralGapProblem_isNonincreasing :
    IsNonincreasingDev epigraphLiteralGapProblem.Δf :=
  isNonincreasingDev_iff.mpr
    ⟨fun i j hij ↦ by
      have hΔf : epigraphLiteralGapProblem.Δf = ![2, 1 / 2] := rfl
      rw [hΔf]; fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | norm_num,
     fun i ↦ (dev_pos_epigraphLiteralGapProblem i).le⟩

private lemma epigraphLiteralGapProblem_Y0 :
    epigraphLiteralGapProblem.Y (Sum.elim Fin.elim0 ![0]) = {![1, 0]} :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private lemma epigraphLiteralGapProblem_Y1 :
    epigraphLiteralGapProblem.Y (Sum.elim Fin.elim0 ![1]) = {![0, 1]} :=
  ite_eq_right_iff.mpr fun h ↦ by
    have h' : (1 : ℝ) = 0 := h
    norm_num at h'

/-- Strict-separation witness (`u < literalRobOptVal`): on `epigraphLiteralGapProblem` (with
strictly positive nonincreasing deviations `2 > 1 / 2 > 0`), `heuristicRun` returns finite upper
bound `u = 1 = P.robOptVal 1 < 2 = P.literalRobOptVal 1`. -/
theorem exists_heuristic_upper_lt_literalRobOptVal :
    ∃ (P : GammaRobustMinMaxProblem 0 1 2 2) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 1))
      (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
      (hlink : P.HasBoundedIntLowerLinking I),
      P.HasBinaryLowerDomain ∧
      IsNonincreasingDev P.Δf ∧
      (∀ i, 0 < P.Δf i) ∧
      (1 ≤ Γ ∧ Γ ≤ 2) ∧
      ∃ xStar ∈ P.feasUpper, ∃ L u : ℝ,
        P.heuristicRun hne hcomp hlink Γ = (some xStar, L, (u : WithTop ℝ)) ∧
        u = P.robOptVal Γ ∧
        u < P.literalRobOptVal Γ := by
  let P := epigraphLiteralGapProblem
  have hΔpos := dev_pos_epigraphLiteralGapProblem
  have hf : epigraphLiteralGapProblem.f = ![3, 2] := rfl
  have hΔf : epigraphLiteralGapProblem.Δf = ![2, 1 / 2] := rfl
  have hord := epigraphLiteralGapProblem_isNonincreasing
  have hval3_x0 : P.subprobValFun 1 3 (Sum.elim Fin.elim0 ![0]) = 1 := by
    rw [subprobValFun_eq_of_Y_singleton P epigraphLiteralGapProblem_Y0, subprobObj_nY_add_one, hf,
      hΔf, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]; norm_num
  have hval3_x1 : P.subprobValFun 1 3 (Sum.elim Fin.elim0 ![1]) = 3 / 2 := by
    rw [subprobValFun_eq_of_Y_singleton P epigraphLiteralGapProblem_Y1, subprobObj_nY_add_one, hf,
      hΔf, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]; norm_num
  have htight3 :
      P.robustLowerVal 1 (P.detSubprobSol hasNonemptyLowerLevel_epigraphLiteralGapProblem
        hasCompactJointFeasible_epigraphLiteralGapProblem
        hasBoundedIntLowerLinking_epigraphLiteralGapProblem 1 3) ≤
      P.subprobValFun 1 3 (P.detSubprobSol hasNonemptyLowerLevel_epigraphLiteralGapProblem
        hasCompactJointFeasible_epigraphLiteralGapProblem
        hasBoundedIntLowerLinking_epigraphLiteralGapProblem 1 3) := by
    have hxS := (P.detSubprobSol_spec hasNonemptyLowerLevel_epigraphLiteralGapProblem
      hasCompactJointFeasible_epigraphLiteralGapProblem
      hasBoundedIntLowerLinking_epigraphLiteralGapProblem 1 3).1
    rw [feasUpper_epigraphLiteralGapProblem] at hxS
    rcases hxS with h0 | h1
    · rw [h0, robustLowerVal_epigraphLiteralGapProblem_x0, hval3_x0]
    · rw [h1, robustLowerVal_epigraphLiteralGapProblem_x1, hval3_x1]
  obtain ⟨xStar, hxStar, u, hres_eq, _, hrob_eq, _⟩ :=
    P.heuristicRun_exact_of_exists_subprobValFun_eq
      hasBinaryLowerDomain_epigraphLiteralGapProblem
      hasNonemptyLowerLevel_epigraphLiteralGapProblem
      hasCompactJointFeasible_epigraphLiteralGapProblem
      hasBoundedIntLowerLinking_epigraphLiteralGapProblem
      hord (nY_add_one_mem_leeKwonIndexSet 2 1) htight3
  refine ⟨P, 1, intCoordSet 0 1, hasNonemptyLowerLevel_epigraphLiteralGapProblem,
    hasCompactJointFeasible_epigraphLiteralGapProblem,
    hasBoundedIntLowerLinking_epigraphLiteralGapProblem,
    hasBinaryLowerDomain_epigraphLiteralGapProblem, hord, hΔpos, ⟨le_rfl, by norm_num⟩,
    xStar, hxStar, P.heuristicLowerBound 1, u, hres_eq, hrob_eq.symm, ?_⟩
  linarith [hrob_eq, robOptVal_epigraphLiteralGapProblem,
    literalRobOptVal_epigraphLiteralGapProblem]

/-- Non-vacuity witness for the zero-budget (`Γ = 0`) and active-support (`1 ≤ Γ < nY`,
`ℓ = nY + 1`) Bertsimas–Sim exactness criteria on `epigraphLiteralGapProblem`:
- at `Γ = 0`, `heuristicRun_exact_of_Gamma_eq_zero` certifies zero gap and global optimality;
- at `Γ = 1 < 2 = nY`, `detSubprobSol ... 1 3` admits `y ∈ robustLowerOptSet 1 ...` with
  active support cardinality `≤ 1`, so `heuristicRun_exact_of_support_card_le` and
  `heuristicRun_exact_of_active_support` certify zero gap and global optimality. -/
theorem heuristicRun_exact_zero_and_active_support_witness :
    ∃ (P : GammaRobustMinMaxProblem 0 1 2 2) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 1))
      (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
      (hlink : P.HasBoundedIntLowerLinking I),
      P.HasBinaryLowerDomain ∧
      IsNonincreasingDev P.Δf ∧
      (∀ i, 0 < P.Δf i) ∧
      (1 ≤ Γ ∧ Γ < 2) ∧
      (∃ x₀ ∈ P.feasUpper, ∃ u₀ : ℝ,
        P.heuristicRun hne hcomp hlink 0 = (some x₀, P.heuristicLowerBound 0, (u₀ : WithTop ℝ)) ∧
        u₀ = P.heuristicLowerBound 0 ∧
        P.robOptVal 0 = u₀ ∧
        IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet 0)
          (x₀, P.robustLowerVal 0 x₀)) ∧
      (∃ y ∈ P.robustLowerOptSet Γ (P.detSubprobSol hne hcomp hlink Γ 3),
        (Finset.univ.filter fun i : Fin 2 ↦ y i = 1).card ≤ Γ) ∧
      (∃ x₁ ∈ P.feasUpper, ∃ u₁ : ℝ,
        P.heuristicRun hne hcomp hlink Γ = (some x₁, P.heuristicLowerBound Γ, (u₁ : WithTop ℝ)) ∧
        u₁ = P.heuristicLowerBound Γ ∧
        P.robOptVal Γ = u₁ ∧
        IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
          (x₁, P.robustLowerVal Γ x₁)) := by
  let P := epigraphLiteralGapProblem
  have hord := epigraphLiteralGapProblem_isNonincreasing
  have hex0 := P.heuristicRun_exact_of_Gamma_eq_zero
    hasBinaryLowerDomain_epigraphLiteralGapProblem
    hasNonemptyLowerLevel_epigraphLiteralGapProblem
    hasCompactJointFeasible_epigraphLiteralGapProblem
    hasBoundedIntLowerLinking_epigraphLiteralGapProblem hord
  have hY_opt : ∃ y ∈ P.robustLowerOptSet 1 (P.detSubprobSol
      hasNonemptyLowerLevel_epigraphLiteralGapProblem
      hasCompactJointFeasible_epigraphLiteralGapProblem
      hasBoundedIntLowerLinking_epigraphLiteralGapProblem 1 3),
      (Finset.univ.filter fun i : Fin 2 ↦ y i = 1).card ≤ 1 := by
    have hxS := (P.detSubprobSol_spec hasNonemptyLowerLevel_epigraphLiteralGapProblem
      hasCompactJointFeasible_epigraphLiteralGapProblem
      hasBoundedIntLowerLinking_epigraphLiteralGapProblem 1 3).1
    rw [feasUpper_epigraphLiteralGapProblem] at hxS
    rcases hxS with h0 | h1
    · refine ⟨![1, 0], (P.mem_robustLowerOptSet_iff).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [h0, epigraphLiteralGapProblem_Y0]; exact Set.mem_singleton _
      · rw [h0, P.robustLowerVal_def, epigraphLiteralGapProblem_Y0,
          Set.image_singleton, csSup_singleton]
      · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i = 1) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hfilt]; simp
    · refine ⟨![0, 1], (P.mem_robustLowerOptSet_iff).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [h1, epigraphLiteralGapProblem_Y1]; exact Set.mem_singleton _
      · rw [h1, P.robustLowerVal_def, epigraphLiteralGapProblem_Y1,
          Set.image_singleton, csSup_singleton]
      · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i = 1) = {1} := by
          ext i; fin_cases i <;> simp
        rw [hfilt]; simp
  have hex1 := P.heuristicRun_exact_of_support_card_le
    hasBinaryLowerDomain_epigraphLiteralGapProblem
    hasNonemptyLowerLevel_epigraphLiteralGapProblem
    hasCompactJointFeasible_epigraphLiteralGapProblem
    hasBoundedIntLowerLinking_epigraphLiteralGapProblem hord hY_opt
  exact ⟨P, 1, intCoordSet 0 1, hasNonemptyLowerLevel_epigraphLiteralGapProblem,
    hasCompactJointFeasible_epigraphLiteralGapProblem,
    hasBoundedIntLowerLinking_epigraphLiteralGapProblem,
    hasBinaryLowerDomain_epigraphLiteralGapProblem, hord, dev_pos_epigraphLiteralGapProblem,
    ⟨le_rfl, by norm_num⟩, hex0, hY_opt, hex1⟩

end HeuristicWitnesses

end

end Papers.arxiv_2608_17876
