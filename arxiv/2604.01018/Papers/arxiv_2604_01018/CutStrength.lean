module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.AttractorCut
public import Papers.arxiv_2604_01018.TrapSpaceCut

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strength Comparison Between Trap Space Cuts and Attractor Cuts (`arXiv:2604.01018`)

Formalizes the term-wise and summed strength comparison between the trap space Benders cut and the
attractor Benders cut, together with the two-controllable-gene counterexample demonstrating
sharpness of the uncontrollable-transition exclusion hypothesis, from Section 3.2, Appendix B.4,
and Appendix C of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel Integer Programming
Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Single-gene cut terms and decompositions**: `trapSpaceCutTerm`,
  `trapSpaceCutLHS_eq_sum_trapSpaceCutTerm`, `attractorCutTerm`,
  `attractorCutLHS_eq_sum_attractorCutTerm`, `attractorCutTerm_nonneg`.
- **Strength of a trap space cut**: `isSubproblemOptimal_and_p_eq_zero_of_inSubspace`,
  `trapSpaceCutTerm_le_attractorCutTerm`, `trapSpaceCutLHS_le_attractorCutLHS`,
  `stronger_benders_cut`.
- **Counterexample without the beta condition**: `counterexampleCNF`,
  `zero_mem_counterexampleCNF_ctrl`, `one_mem_counterexampleCNF_ctrl`, `counterexampleCtrlU`,
  `counterexampleSubspaceVars`, `counterexampleAttractorSol`,
  `counterexample_trapSpaceCutLHS_eq`, `counterexample_attractorCutLHS_eq`,
  `counterexample_witness`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3.2 (`\label{thm:stronger-benders-cut}`, lines 1374–1391) and Appendix B.4
  (`\label{subsec:proof-stronger-benders-cut}`,
  lines 1919–1964): `trapSpaceCutTerm`, `trapSpaceCutLHS_eq_sum_trapSpaceCutTerm`,
  `attractorCutTerm`, `attractorCutLHS_eq_sum_attractorCutTerm`, `attractorCutTerm_nonneg`,
  `isSubproblemOptimal_and_p_eq_zero_of_inSubspace`, `trapSpaceCutTerm_le_attractorCutTerm`,
  `trapSpaceCutLHS_le_attractorCutLHS`, `stronger_benders_cut`.
- Appendix C (`\label{subsec:counterexample}`,
  lines 1972–2076): `counterexampleCNF`, `zero_mem_counterexampleCNF_ctrl`,
  `one_mem_counterexampleCNF_ctrl`, `counterexampleCtrlU`, `counterexampleSubspaceVars`,
  `counterexampleAttractorSol`, `counterexample_trapSpaceCutLHS_eq`,
  `counterexample_attractorCutLHS_eq`, `counterexample_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Single-Gene Cut Terms and Sum Decompositions -/

section CutTerms

/-- Single-gene summand of the trap space cut left-hand side for controllable gene `j` under
`(u, h)` evaluated at
control `d`. -/
def trapSpaceCutTerm {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene)
    (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (h : Gene → Bool → ℝ)
    (j : {j : Gene // j ∈ N.ctrl}) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : ℝ :=
  ∑ k : Bool, (u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k))

lemma trapSpaceCutTerm_def {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene)
    (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (h : Gene → Bool → ℝ) :
    trapSpaceCutTerm N u h = fun j d ↦
      ∑ k : Bool, (u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k)) :=
  rfl

@[simp, grind =]
lemma trapSpaceCutTerm_apply {Gene : Type*} [DecidableEq Gene] (N : CNFBooleanNetwork Gene)
    (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (h : Gene → Bool → ℝ)
    (j : {j : Gene // j ∈ N.ctrl}) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    trapSpaceCutTerm N u h j d =
      ∑ k : Bool, (u j k * (1 - d j k) + (1 - u j k) * h j.1 k * d j (!k)) :=
  rfl

/-- Decomposition of `trapSpaceCutLHS` into single-gene terms `trapSpaceCutTerm` over controllable
genes. -/
lemma trapSpaceCutLHS_eq_sum_trapSpaceCutTerm {Gene : Type*} [DecidableEq Gene]
    (N : CNFBooleanNetwork Gene) (u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ)
    (h : Gene → Bool → ℝ) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    trapSpaceCutLHS N u h d =
      ∑ j : {j : Gene // j ∈ N.ctrl}, trapSpaceCutTerm N u h j d := by
  rw [trapSpaceCutLHS_apply]
  rfl

private lemma trapSpaceCutTerm_of_h_eq_one {Gene : Type*} [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {u d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    {h : Gene → Bool → ℝ} {j : {j : Gene // j ∈ N.ctrl}} {k : Bool}
    (hhk : h j.1 k = 1) (hh_opp : h j.1 (!k) = 0) (hu_opp : u j (!k) = 0) :
    trapSpaceCutTerm N u h j d = u j k * (1 - d j k) + (1 - u j k) * d j (!k) := by
  rw [trapSpaceCutTerm_apply, Fintype.sum_bool]
  cases k <;> simp only [Bool.not_false, Bool.not_true] at hhk hh_opp hu_opp ⊢ <;>
    rw [hhk, hh_opp, hu_opp] <;> ring

/-- Single-gene summand of the attractor cut left-hand side for controllable gene `j` associated
with LLP solution `sol`
evaluated at control `d`. -/
noncomputable def attractorCutTerm {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax) (sol : LLPVars N Tmax)
    (j : {j : Gene // j ∈ N.ctrl}) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : ℝ :=
  (if alphaIndicator hTmax sol j then (0 : ℝ) else 1) * d j (kIndicator hTmax sol j) +
    (if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
    (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j))

lemma attractorCutTerm_def {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax) (sol : LLPVars N Tmax) :
    attractorCutTerm hTmax sol = fun j d ↦
      (if alphaIndicator hTmax sol j then (0 : ℝ) else 1) * d j (kIndicator hTmax sol j) +
        (if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
        (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j)) :=
  rfl

@[simp, grind =]
lemma attractorCutTerm_apply {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax) (sol : LLPVars N Tmax)
    (j : {j : Gene // j ∈ N.ctrl}) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    attractorCutTerm hTmax sol j d =
      (if alphaIndicator hTmax sol j then (0 : ℝ) else 1) * d j (kIndicator hTmax sol j) +
        (if betaIndicator sol j then (1 : ℝ) else 0) * d j (!(kIndicator hTmax sol j)) +
        (if betaIndicator sol j then (0 : ℝ) else 1) * (1 - d j (kIndicator hTmax sol j)) :=
  rfl

/-- Decomposition of `attractorCutLHS` into single-gene terms `attractorCutTerm` over controllable
genes. -/
lemma attractorCutLHS_eq_sum_attractorCutTerm {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax) (sol : LLPVars N Tmax)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    attractorCutLHS hTmax sol d =
      ∑ j : {j : Gene // j ∈ N.ctrl}, attractorCutTerm hTmax sol j d := by
  rw [attractorCutLHS_apply]
  rfl

/-- Every single-gene attractor cut term is nonnegative at any binary control `d`. -/
lemma attractorCutTerm_nonneg {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax) (sol : LLPVars N Tmax)
    (j : {j : Gene // j ∈ N.ctrl}) {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    (hd : IsBinaryControl d) :
    0 ≤ attractorCutTerm hTmax sol j d := by
  rw [attractorCutTerm_apply]
  have hd_k : 0 ≤ d j (kIndicator hTmax sol j) := (hd j _).nonneg
  have hd_not : 0 ≤ d j (!(kIndicator hTmax sol j)) := (hd j _).nonneg
  have hd_sub : 0 ≤ 1 - d j (kIndicator hTmax sol j) := (hd j _).one_sub.nonneg
  cases alphaIndicator hTmax sol j <;> cases betaIndicator sol j <;>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero] <;>
    linarith

end CutTerms

/-! ### Strength of a Trap Space Cut -/

section CutStrength

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

private lemma alphaIndicator_and_kIndicator_of_inSubspace {N : CNFBooleanNetwork Gene}
    {Tmax : ℕ} (hTmax : 0 < Tmax) {sol : LLPVars N Tmax} (hbin : sol.IsBinary)
    {h : Gene → Bool → ℝ} (hin : ∀ t : Fin Tmax, InSubspace h (sol.stateAt t))
    (j : {j : Gene // j ∈ N.ctrl}) (k : Bool) (hhk : h j.1 k = 1) :
    alphaIndicator hTmax sol j = true ∧ kIndicator hTmax sol j = k := by
  cases k
  · have hx0 : ∀ t : Fin Tmax, sol.x j.1 t = 0 := fun t ↦
      (LLPVars.stateAt_eq_false_iff_eq_zero (hbin.x j.1 t)).mp (hin t j.1 false hhk)
    exact ⟨alphaIndicator_eq_true_iff.mpr fun t ↦ by rw [hx0 t, hx0 ⟨0, hTmax⟩],
      (kIndicator_eq_false_iff_eq_zero (hbin.x j.1 ⟨0, hTmax⟩)).mpr (hx0 ⟨0, hTmax⟩)⟩
  · have hx1 : ∀ t : Fin Tmax, sol.x j.1 t = 1 := fun t ↦
      LLPVars.stateAt_eq_true_iff.mp (hin t j.1 true hhk)
    exact ⟨alphaIndicator_eq_true_iff.mpr fun t ↦ by rw [hx1 t, hx1 ⟨0, hTmax⟩],
      kIndicator_eq_true_iff.mpr (hx1 ⟨0, hTmax⟩)⟩

private lemma betaIndicator_eq_true_of_ctrl_eq_zero {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {u : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hfeas : IsLLPFeasible N Tmax u sol) (j : {j : Gene // j ∈ N.ctrl})
    (hu0 : u j false = 0) (hu1 : u j true = 0) :
    betaIndicator sol j = true := by
  have hbin := hfeas.isBinary
  obtain ⟨_, hcon1, hcon2⟩ := isLLPCtrlConstraints_iff.mp hfeas.ctrl
  rw [betaIndicator_eq_true_iff]
  intro t
  constructor
  · intro hx1 c hc
    have h := hcon1 j c hc t
    rw [hu0, hu1, add_zero, add_zero, hx1] at h
    exact le_antisymm
      (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc).le_one h
  · intro hyall
    have hsum : ∑ c ∈ (N.posClauses j.1).attach,
        (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by rw [hyall c.1 c.2, sub_self]
    have h := hcon2 j t
    rw [hu0, hu1, add_zero, sub_zero, hsum, sub_zero] at h
    exact le_antisymm (hbin.x j.1 t).le_one h

/-- Every feasible solution `sol` of the `T`-th subproblem under `sv.u` whose states belong to the
forbidden trap space `sv.h` of a feasible subspace-separation solution `sv` satisfies `sol.p = 0`
and is optimal for `S^T(sv.u)`. -/
theorem isSubproblemOptimal_and_p_eq_zero_of_inSubspace
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {T : Fin Tmax}
    {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    {sol : LLPVars N Tmax} (hsub : IsSubspaceFeasible N dHat sv)
    (hfeas : IsSubproblemFeasible N Tmax sv.u T sol)
    (hin : ∀ t : Fin Tmax, InSubspace sv.h (sol.stateAt t)) :
    IsSubproblemOptimal N Tmax sv.u T sol ∧ sol.p = 0 := by
  let t0 : Fin Tmax := ⟨0, Nat.zero_lt_of_lt T.isLt⟩
  have hbin := hfeas.1.isBinary
  have hbase := isLLPBaseConstraints_iff.mp hfeas.1.base
  have hpiff := (llp_ph_iff hbin).mp ⟨hbase.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.1⟩
  have hph0 : sol.stateAt t0 N.phenGene = false := hin t0 N.phenGene false hsub.phenGene_eq_one
  have hp0 : sol.p = 0 := hbin.p.eq_zero_of_ne_one fun hp1 ↦
    Bool.noConfusion (hph0.symm.trans (hpiff.mp hp1 t0))
  exact ⟨⟨hfeas, fun sol' hsol' ↦ hp0 ▸ hsol'.1.isBinary.p.nonneg⟩, hp0⟩

/-- Term-wise cut-strength inequality: given a feasible
solution `sv` to the subspace separation IP `S*(dHat)` and an optimal solution `sol` to
`S^T(sv.u)` whose state trajectory belongs to `sv.h`, if controllable gene `j` satisfies
`(sv.u j false = 1 ∨ sv.u j true = 1) → betaIndicator sol j = false`, then the `j`-th trap space
cut term is at most the `j`-th attractor cut term at every binary control `d`. -/
theorem trapSpaceCutTerm_le_attractorCutTerm
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {T : Fin Tmax}
    {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    {sol : LLPVars N Tmax} {j : {j : Gene // j ∈ N.ctrl}}
    (hsub : IsSubspaceFeasible N dHat sv)
    (hsol : IsSubproblemOptimal N Tmax sv.u T sol)
    (hin : ∀ t : Fin Tmax, InSubspace sv.h (sol.stateAt t))
    (hj : (sv.u j false = 1 ∨ sv.u j true = 1) → betaIndicator sol j = false)
    (hd : IsBinaryControl d) :
    trapSpaceCutTerm N sv.u sv.h j d ≤
      attractorCutTerm (Nat.zero_lt_of_lt T.isLt) sol j d := by
  let hTmax : 0 < Tmax := Nat.zero_lt_of_lt T.isLt
  have hfeas : IsLLPFeasible N Tmax sv.u sol := hsol.1.1
  by_cases hex : ∃ k : Bool, sv.h j.1 k = 1
  · obtain ⟨k, hhk⟩ := hex
    have hh_ctrl : IsControl sv.h := (isSubspaceVec_iff_isControl sv.h).mp hsub.isSubspaceVec_h
    have hh_opp : sv.h j.1 (!k) = 0 := hh_ctrl.eq_zero_of_eq_one hhk
    have hu_opp : sv.u j (!k) = 0 :=
      le_antisymm (hh_opp ▸ hsub.u_le_h j (!k)) (hsub.isBinary.u j (!k)).nonneg
    obtain ⟨hα, hk⟩ :=
      alphaIndicator_and_kIndicator_of_inSubspace hTmax hfeas.isBinary hin j k hhk
    rw [trapSpaceCutTerm_of_h_eq_one hhk hh_opp hu_opp]
    rcases (Optimization.isBinary_iff _).mp (hsub.isBinary.u j k) with huk0 | huk1
    · have huf : sv.u j false = 0 := by cases k <;> simpa using ‹_›
      have hut : sv.u j true = 0 := by cases k <;> simpa using ‹_›
      have hβ : betaIndicator sol j = true :=
        betaIndicator_eq_true_of_ctrl_eq_zero hfeas j huf hut
      simp [attractorCutTerm_apply, hα, hβ, hk, huk0]
    · have hor : sv.u j false = 1 ∨ sv.u j true = 1 := by
        cases k
        · exact Or.inl huk1
        · exact Or.inr huk1
      have hβ : betaIndicator sol j = false := hj hor
      simp [attractorCutTerm_apply, hα, hβ, hk, huk1]
  · push Not at hex
    have hh0 : ∀ k : Bool, sv.h j.1 k = 0 := fun k ↦
      (hsub.isBinary.h j.1 k).eq_zero_of_ne_one (hex k)
    have hu0 : ∀ k : Bool, sv.u j k = 0 := fun k ↦
      le_antisymm (hh0 k ▸ hsub.u_le_h j k) (hsub.isBinary.u j k).nonneg
    have hlhs : trapSpaceCutTerm N sv.u sv.h j d = 0 := by
      rw [trapSpaceCutTerm_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hu0 k, hh0 k]; ring
    rw [hlhs]
    exact attractorCutTerm_nonneg hTmax sol j hd

/-- Summed cut-strength inequality: given a feasible solution `sv` to `S*(dHat)` and an optimal
solution `sol` to `S^T(sv.u)` whose states belong to `sv.h`, if
`(sv.u j false = 1 ∨ sv.u j true = 1) → betaIndicator sol j = false` holds for every controllable
gene `j`, then `trapSpaceCutLHS N sv.u sv.h d ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d`
at every binary control `d`. -/
theorem trapSpaceCutLHS_le_attractorCutLHS
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {T : Fin Tmax}
    {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    {sol : LLPVars N Tmax} (hsub : IsSubspaceFeasible N dHat sv)
    (hsol : IsSubproblemOptimal N Tmax sv.u T sol)
    (hin : ∀ t : Fin Tmax, InSubspace sv.h (sol.stateAt t))
    (hbeta : ∀ j, (sv.u j false = 1 ∨ sv.u j true = 1) → betaIndicator sol j = false)
    (hd : IsBinaryControl d) :
    trapSpaceCutLHS N sv.u sv.h d ≤
      attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d := by
  rw [trapSpaceCutLHS_eq_sum_trapSpaceCutTerm, attractorCutLHS_eq_sum_attractorCutTerm]
  exact Finset.sum_le_sum fun j _ ↦
    trapSpaceCutTerm_le_attractorCutTerm hsub hsol hin (hbeta j) hd

/-- Strength of a trap space cut: suppose `sv` is a feasible
solution to the subspace separation IP `S*(dHat)` and `sol` is an optimal solution to `S^T(sv.u)`
whose states belong to the fully forbidden trap space `sv.h` (so `sol.p = 0`). If
`(sv.u j false = 1 ∨ sv.u j true = 1) → betaIndicator sol j = false` holds for every controllable
gene `j`, then at every binary control `d`, the trap space cut `1 ≤ trapSpaceCutLHS N sv.u sv.h d`
implies the attractor cut `1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d`. -/
theorem stronger_benders_cut
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {T : Fin Tmax}
    {dHat d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    {sol : LLPVars N Tmax} (hsub : IsSubspaceFeasible N dHat sv)
    (hsol : IsSubproblemOptimal N Tmax sv.u T sol)
    (hin : ∀ t : Fin Tmax, InSubspace sv.h (sol.stateAt t))
    (hbeta : ∀ j, (sv.u j false = 1 ∨ sv.u j true = 1) → betaIndicator sol j = false)
    (hd : IsBinaryControl d) :
    1 ≤ trapSpaceCutLHS N sv.u sv.h d →
      1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d :=
  fun hcut ↦ hcut.trans (trapSpaceCutLHS_le_attractorCutLHS hsub hsol hin hbeta hd)

end CutStrength

/-! ### Counterexample Without the Beta Condition -/

section Counterexample

/-- Augmented 3-gene CNF Boolean network from `\label{subsec:counterexample}` and
`\label{fig:cut-strength-counterexample}`, with controllable genes `0` (`f_1(x) = x_1`) and `1`
(`f_2(x) = (¬ x_1 ∨ x_2) ∧ (x_1 ∨ ¬ x_2)`), and auxiliary uncontrollable phenotype gene `2`
(`φ(x) = ¬ x_2`). -/
def counterexampleCNF : CNFBooleanNetwork (Fin 3) where
  ctrl := {0, 1}
  phenGene := 2
  phenGene_not_mem_ctrl := by decide
  posClauses
    | 0 => {⟨{0}, ∅⟩}
    | 1 => {⟨{1}, {0}⟩, ⟨{0}, {1}⟩}
    | 2 => {⟨∅, {1}⟩}
  negClauses
    | 0 => {⟨∅, {0}⟩}
    | 1 => {⟨{0, 1}, ∅⟩, ⟨∅, {0, 1}⟩}
    | 2 => {⟨{1}, ∅⟩}
  negClauses_spec i x := by
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_eq_true_iff, Bool.not_eq_true', evalCNF_eq_false_iff]
    fin_cases i
    · cases hx0 : x 0 <;>
        simp [CNFClause.eval_eq_true_iff, CNFClause.eval_eq_false_iff, hx0]
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp [CNFClause.eval_eq_true_iff, CNFClause.eval_eq_false_iff, hx0, hx1]
    · cases hx1 : x 1 <;>
        simp [CNFClause.eval_eq_true_iff, CNFClause.eval_eq_false_iff, hx1]

/-- Gene `0` (`x_1`) belongs to `counterexampleCNF.ctrl`. -/
lemma zero_mem_counterexampleCNF_ctrl : (0 : Fin 3) ∈ counterexampleCNF.ctrl := by decide

/-- Gene `1` (`x_2`) belongs to `counterexampleCNF.ctrl`. -/
lemma one_mem_counterexampleCNF_ctrl : (1 : Fin 3) ∈ counterexampleCNF.ctrl := by decide

/-- Control `u` from `\label{subsec:counterexample}` fixing controllable gene `1` (`x_2`) to `true`
and leaving controllable gene `0` (`x_1`) uncontrolled:
`(u^0_1, u^1_1, u^0_2, u^1_2) = (0, 0, 0, 1)`. -/
def counterexampleCtrlU (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) (k : Bool) : ℝ :=
  if j.1 = 1 ∧ k = true then 1 else 0

lemma counterexampleCtrlU_def :
    counterexampleCtrlU = fun j k ↦ if j.1 = 1 ∧ k = true then (1 : ℝ) else 0 :=
  rfl

@[simp, grind =]
lemma counterexampleCtrlU_apply (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) (k : Bool) :
    counterexampleCtrlU j k = if j.1 = 1 ∧ k = true then 1 else 0 :=
  rfl

/-- Subspace separation solution `(u, h)` from `\label{subsec:counterexample}` with
`u = counterexampleCtrlU`, `(h^0_1, h^1_1, h^0_2, h^1_2) = (0, 0, 0, 1)`, and `h^0_φ = 1`. -/
def counterexampleSubspaceVars : SubspaceVars counterexampleCNF where
  u := counterexampleCtrlU
  h
    | 0, _ => 0
    | 1, true => 1
    | 1, false => 0
    | 2, false => 1
    | 2, true => 0

/-- Unit-horizon subproblem solution encoding the fixed-point attractor `(true, true, false)`
(`{(11)}` in `\label{subsec:counterexample}`) of `counterexampleCNF` under `counterexampleCtrlU`. -/
def counterexampleAttractorSol : LLPVars counterexampleCNF 1 where
  x i _ := if i ≠ 2 then 1 else 0
  y c _ := if c.1.eval (fun i ↦ decide (i ≠ 2)) then 1 else 0
  w _ := 1
  p := 0

private lemma counterexampleAttractorSol_stateAt (t : Fin 1) :
    counterexampleAttractorSol.stateAt t = fun i ↦ decide (i ≠ 2) := by
  ext i
  fin_cases i <;> simp [LLPVars.stateAt_apply, counterexampleAttractorSol]

private lemma isControl_counterexampleCtrlU : IsControl counterexampleCtrlU := by
  refine ⟨fun ⟨j, _⟩ k ↦ ?_, fun ⟨j, _⟩ ↦ ?_⟩
  · fin_cases j <;> cases k <;> simp [counterexampleCtrlU_apply]
  · fin_cases j <;> norm_num [counterexampleCtrlU_apply]

private lemma isSubspaceFeasible_counterexampleSubspaceVars :
    IsSubspaceFeasible counterexampleCNF counterexampleCtrlU counterexampleSubspaceVars := by
  have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
  have hphen : counterexampleCNF.phenGene = 2 := rfl
  have hpos2 : counterexampleCNF.posClauses 2 = {⟨∅, {1}⟩} := rfl
  have hneg2 : counterexampleCNF.negClauses 2 = {⟨{1}, ∅⟩} := rfl
  have hu : counterexampleSubspaceVars.u = counterexampleCtrlU := rfl
  have hh_nonneg : ∀ i k, 0 ≤ counterexampleSubspaceVars.h i k := fun i k ↦ by
    fin_cases i <;> cases k <;> norm_num [counterexampleSubspaceVars]
  have hhu_eq : ∀ j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}, ∀ k : Bool,
      counterexampleSubspaceVars.h j.1 k = counterexampleSubspaceVars.u j k := by
    rintro ⟨j, hj⟩ k
    rw [hctrl] at hj
    fin_cases j
    · cases k <;> simp [counterexampleSubspaceVars, counterexampleCtrlU_apply]
    · cases k <;> simp [counterexampleSubspaceVars, counterexampleCtrlU_apply]
    · exfalso; exact absurd hj (by decide)
  rw [isSubspaceFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]; exact isControl_counterexampleCtrlU.2
  · intro i; fin_cases i <;> norm_num [counterexampleSubspaceVars]
  · intro j k; rw [hhu_eq j k]
  · intro i hi k c hc
    have hi2 : i = 2 := by
      rw [hctrl] at hi
      fin_cases i
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · rfl
    subst hi2
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte, hneg2, Finset.mem_singleton] at hc
      subst hc
      norm_num [counterexampleSubspaceVars]
    · have h0 : counterexampleSubspaceVars.h 2 true = 0 := rfl
      rw [h0]
      exact add_nonneg (Finset.sum_nonneg fun i' _ ↦ hh_nonneg i' true)
        (Finset.sum_nonneg fun i' _ ↦ hh_nonneg i' false)
  · intro j k c _
    rw [hhu_eq j k, sub_self]
    exact add_nonneg (Finset.sum_nonneg fun i' _ ↦ hh_nonneg i' true)
      (Finset.sum_nonneg fun i' _ ↦ hh_nonneg i' false)
  · rw [hphen]; rfl
  · rintro ⟨j, hj⟩ k
    rw [hctrl] at hj
    fin_cases j
    · cases k <;> norm_num [counterexampleSubspaceVars, hu, counterexampleCtrlU_apply]
    · cases k <;> norm_num [counterexampleSubspaceVars, hu, counterexampleCtrlU_apply]
    · exfalso; exact absurd hj (by decide)
  · intro j k; rw [hu]
  · refine ⟨isControl_counterexampleCtrlU.1, fun i k ↦ ?_⟩
    fin_cases i <;> cases k <;> simp [counterexampleSubspaceVars]

private lemma counterexample_ctrl_ne_two (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) :
    j.1 ≠ 2 := by
  rcases j with ⟨i, hi⟩
  have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
  rw [hctrl] at hi
  rintro rfl
  exact absurd hi (by decide)

private lemma counterexample_posClauses_ctrl_eval_true
    (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl})
    {c : CNFClause (Fin 3)} (hc : c ∈ counterexampleCNF.posClauses j.1) :
    c.eval (fun i ↦ decide (i ≠ 2)) = true := by
  rcases j with ⟨i, hi⟩
  dsimp only at hc
  have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
  rw [hctrl] at hi
  fin_cases i
  · change c ∈ counterexampleCNF.posClauses 0 at hc
    have hpos0 : counterexampleCNF.posClauses 0 = {⟨{0}, ∅⟩} := rfl
    rw [hpos0, Finset.mem_singleton] at hc
    subst hc
    rw [CNFClause.eval_eq_true_iff]
    exact Or.inl ⟨0, Finset.mem_singleton_self 0, by decide⟩
  · change c ∈ counterexampleCNF.posClauses 1 at hc
    have hpos1 : counterexampleCNF.posClauses 1 = {⟨{1}, {0}⟩, ⟨{0}, {1}⟩} := rfl
    rw [hpos1, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · rw [CNFClause.eval_eq_true_iff]
      exact Or.inl ⟨1, Finset.mem_singleton_self 1, by decide⟩
    · rw [CNFClause.eval_eq_true_iff]
      exact Or.inl ⟨0, Finset.mem_singleton_self 0, by decide⟩
  · exact absurd hi (by decide)

private lemma isSubproblemOptimal_counterexampleAttractorSol :
    IsSubproblemOptimal counterexampleCNF 1 counterexampleCtrlU (Fin.last 0)
      counterexampleAttractorSol := by
  have hbin : counterexampleAttractorSol.IsBinary :=
    ⟨fun i _ ↦ Optimization.isBinary_ite (i ≠ 2),
      fun c _ ↦ Optimization.isBinary_ite (c.1.eval fun i ↦ decide (i ≠ 2)),
      fun _ ↦ Optimization.isBinary_one, Optimization.isBinary_zero⟩
  have hy_ctrl : ∀ (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) (c : CNFClause (Fin 3))
      (hc : c ∈ counterexampleCNF.posClauses j.1) (k : Fin 2),
      counterexampleAttractorSol.y
        ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ k = 1 := by
    intro j c hc k
    change (if c.eval (fun i ↦ decide (i ≠ 2)) then (1 : ℝ) else 0) = 1
    rw [counterexample_posClauses_ctrl_eval_true j hc]
    simp
  have hx_ctrl : ∀ (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) (t : Fin 1),
      counterexampleAttractorSol.x j.1 t = 1 := fun j t ↦ by
    simp [counterexampleAttractorSol, counterexample_ctrl_ne_two j]
  have hctrl_con : IsLLPCtrlConstraints counterexampleCNF counterexampleCtrlU
      counterexampleAttractorSol := by
    rw [isLLPCtrlConstraints_iff]
    refine ⟨fun j t ↦ ?_, fun j c hc t ↦ ?_, fun j t ↦ ?_⟩
    · rw [hx_ctrl j t]
      rcases j with ⟨i, hi⟩
      have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
      rw [hctrl] at hi
      fin_cases i
      · norm_num [counterexampleCtrlU_apply]
      · norm_num [counterexampleCtrlU_apply]
      · exact absurd hi (by decide)
    · rw [hx_ctrl j t, hy_ctrl j c hc t.castSucc]
      linarith [(isControl_counterexampleCtrlU.binary j false).nonneg,
        (isControl_counterexampleCtrlU.binary j true).nonneg]
    · have hsum : ∑ c ∈ (counterexampleCNF.posClauses j.1).attach,
          (1 - counterexampleAttractorSol.y
            ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by rw [hy_ctrl j c.1 c.2 t.castSucc, sub_self]
      rw [hsum, sub_zero, hx_ctrl j t]
      linarith [(isControl_counterexampleCtrlU.binary j false).nonneg,
        (isControl_counterexampleCtrlU.binary j true).nonneg]
  have hlit := (llp_literal_iff hbin).mpr fun c t ↦ by
    rw [counterexampleAttractorSol_stateAt t]
    rfl
  have hw := (llp_w_sum_and_wrap_iff hbin.w (fun c k ↦ (hbin.y c k).mem_Icc)).mpr
    ⟨Fin.last 0, ⟨rfl, fun t ht ↦ absurd (Fin.eq_zero t) (by simpa using ht), fun _ ↦ rfl⟩,
      fun t _ ↦ Fin.eq_zero t⟩
  have hph := (llp_ph_iff hbin).mpr
    ⟨fun h01 ↦ by norm_num [counterexampleAttractorSol] at h01,
      fun hall ↦ absurd (by
        have h0 := hall 0
        rw [counterexampleAttractorSol_stateAt 0] at h0
        exact h0) (by decide)⟩
  have hbase : IsLLPBaseConstraints counterexampleCNF counterexampleAttractorSol := by
    rw [isLLPBaseConstraints_iff]
    refine ⟨fun i hi c hc t ↦ ?_, fun i hi t ↦ ?_, hlit.1, hlit.2.1, hlit.2.2,
      hw.1, hw.2, hph.1, hph.2, hbin⟩
    · have hi2 : i = 2 := by
        have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
        rw [hctrl] at hi
        fin_cases i
        · exact absurd (by decide) hi
        · exact absurd (by decide) hi
        · rfl
      subst hi2
      have hx2 : counterexampleAttractorSol.x 2 t = 0 := rfl
      rw [hx2]
      exact (hbin.y _ t.castSucc).nonneg
    · have hi2 : i = 2 := by
        have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
        rw [hctrl] at hi
        fin_cases i
        · exact absurd (by decide) hi
        · exact absurd (by decide) hi
        · rfl
      subst hi2
      have hpos2 : counterexampleCNF.posClauses 2 = {⟨∅, {1}⟩} := rfl
      have hy0 : ∀ c ∈ (counterexampleCNF.posClauses 2).attach,
          (1 - counterexampleAttractorSol.y
            ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨2, c.2⟩⟩ t.castSucc) = (1 : ℝ) := by
        rintro ⟨c, hc⟩ _
        have hc_eq : c = ⟨∅, {1}⟩ := Finset.mem_singleton.mp (hpos2 ▸ hc)
        subst hc_eq
        have hev : (⟨∅, {1}⟩ : CNFClause (Fin 3)).eval (fun i ↦ decide (i ≠ 2)) = false := by
          rw [CNFClause.eval_eq_false_iff]
          exact ⟨fun _ hl ↦ absurd hl (Finset.notMem_empty _),
            fun l hl ↦ by rw [Finset.mem_singleton.mp hl]; decide⟩
        change 1 - (if (⟨∅, {1}⟩ : CNFClause (Fin 3)).eval (fun i ↦ decide (i ≠ 2))
          then (1 : ℝ) else 0) = 1
        rw [hev]
        norm_num
      rw [Finset.sum_congr rfl hy0, Finset.sum_const, Finset.card_attach, hpos2,
        Finset.card_singleton]
      change 1 - 1 • (1 : ℝ) ≤ 0
      norm_num
  exact ⟨⟨⟨hctrl_con, hbase⟩, rfl⟩, fun sol' hsol' ↦ hsol'.1.isBinary.p.nonneg⟩

private lemma counterexample_sum_ctrl (f : {j : Fin 3 // j ∈ counterexampleCNF.ctrl} → ℝ) :
    (∑ j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}, f j) =
      f ⟨0, zero_mem_counterexampleCNF_ctrl⟩ + f ⟨1, one_mem_counterexampleCNF_ctrl⟩ := by
  let j0 : {j : Fin 3 // j ∈ counterexampleCNF.ctrl} := ⟨0, zero_mem_counterexampleCNF_ctrl⟩
  let j1 : {j : Fin 3 // j ∈ counterexampleCNF.ctrl} := ⟨1, one_mem_counterexampleCNF_ctrl⟩
  have huniv : (Finset.univ : Finset {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) = {j0, j1} := by
    ext ⟨i, hi⟩
    have hctrl : counterexampleCNF.ctrl = {0, 1} := rfl
    rw [hctrl] at hi
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, j0, j1]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hi (by decide)
  have hne : j0 ≠ j1 := by decide
  rw [huniv, Finset.sum_pair hne]

private lemma betaIndicator_counterexampleAttractorSol
    (j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl}) :
    betaIndicator counterexampleAttractorSol j = true := by
  rw [betaIndicator_eq_true_iff]
  intro t
  have hx1 : counterexampleAttractorSol.x j.1 t = 1 := by
    simp [counterexampleAttractorSol, counterexample_ctrl_ne_two j]
  rw [hx1]
  refine ⟨fun _ c hc ↦ ?_, fun _ ↦ rfl⟩
  change (if c.eval (fun i ↦ decide (i ≠ 2)) then (1 : ℝ) else 0) = 1
  rw [counterexample_posClauses_ctrl_eval_true j hc]
  simp

/-- Exact closed form `(1 - d^1_2)` for the trap space cut left-hand side in the counterexample of
`\label{subsec:counterexample}`. -/
theorem counterexample_trapSpaceCutLHS_eq
    (d : {j : Fin 3 // j ∈ counterexampleCNF.ctrl} → Bool → ℝ) :
    trapSpaceCutLHS counterexampleCNF counterexampleSubspaceVars.u counterexampleSubspaceVars.h d =
      1 - d ⟨1, one_mem_counterexampleCNF_ctrl⟩ true := by
  rw [trapSpaceCutLHS_eq_sum_trapSpaceCutTerm, counterexample_sum_ctrl]
  simp only [trapSpaceCutTerm_apply, Fintype.sum_bool, Bool.not_true, Bool.not_false,
    counterexampleSubspaceVars, counterexampleCtrlU_apply]
  norm_num

/-- Exact closed form `d^0_1 + d^0_2` for the attractor cut left-hand side in the counterexample of
`\label{subsec:counterexample}`. -/
theorem counterexample_attractorCutLHS_eq
    (d : {j : Fin 3 // j ∈ counterexampleCNF.ctrl} → Bool → ℝ) :
    attractorCutLHS Nat.one_pos counterexampleAttractorSol d =
      d ⟨0, zero_mem_counterexampleCNF_ctrl⟩ false +
        d ⟨1, one_mem_counterexampleCNF_ctrl⟩ false := by
  have hα : ∀ j, alphaIndicator Nat.one_pos counterexampleAttractorSol j = true := fun j ↦
    alphaIndicator_eq_true_iff.mpr fun t ↦ by rw [Fin.eq_zero t]; rfl
  have hk : ∀ j : {j : Fin 3 // j ∈ counterexampleCNF.ctrl},
      kIndicator Nat.one_pos counterexampleAttractorSol j = true := fun j ↦ by
    rw [kIndicator_eq_true_iff]
    simp [counterexampleAttractorSol, counterexample_ctrl_ne_two j]
  rw [attractorCutLHS_eq_sum_attractorCutTerm, counterexample_sum_ctrl]
  simp only [attractorCutTerm_apply, hα, betaIndicator_counterexampleAttractorSol, hk,
    Bool.not_true, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero]

/-- Complete formalization of the counterexample in `\label{subsec:counterexample}` and
`\label{fig:cut-strength-counterexample}`:
1. `counterexampleCtrlU` is a valid control;
2. `counterexampleSubspaceVars` is feasible for `S*(counterexampleCtrlU)`;
3. `counterexampleAttractorSol` is an optimal solution to the length-1 subproblem under
   `counterexampleCtrlU` with `p = 0`;
4. every state of `counterexampleAttractorSol` lies in `counterexampleSubspaceVars.h`;
5. the hypothesis `(u^0_2 ∨ u^1_2) → ¬ β_2` fails (`u^1_2 = 1` and `β_2 = true`);
6. the trap space cut is `1 - d^1_2 ≥ 1` while the attractor cut is `d^0_1 + d^0_2 ≥ 1`;
7. the zero control `zeroControl` satisfies the trap space cut (`1 ≤ 1`) yet violates the
   attractor cut (`¬ (1 ≤ 0)`). -/
theorem counterexample_witness :
    IsControl counterexampleCtrlU ∧
      IsSubspaceFeasible counterexampleCNF counterexampleCtrlU counterexampleSubspaceVars ∧
      (IsSubproblemOptimal counterexampleCNF 1 counterexampleCtrlU (Fin.last 0)
        counterexampleAttractorSol ∧ counterexampleAttractorSol.p = 0) ∧
      (∀ t : Fin 1, InSubspace counterexampleSubspaceVars.h
        (counterexampleAttractorSol.stateAt t)) ∧
      (counterexampleSubspaceVars.u ⟨1, one_mem_counterexampleCNF_ctrl⟩ true = 1 ∧
        betaIndicator counterexampleAttractorSol ⟨1, one_mem_counterexampleCNF_ctrl⟩ = true) ∧
      (∀ d : {j : Fin 3 // j ∈ counterexampleCNF.ctrl} → Bool → ℝ,
        trapSpaceCutLHS counterexampleCNF counterexampleSubspaceVars.u
            counterexampleSubspaceVars.h d =
            1 - d ⟨1, one_mem_counterexampleCNF_ctrl⟩ true ∧
          attractorCutLHS Nat.one_pos counterexampleAttractorSol d =
            d ⟨0, zero_mem_counterexampleCNF_ctrl⟩ false +
              d ⟨1, one_mem_counterexampleCNF_ctrl⟩ false) ∧
      (1 ≤ trapSpaceCutLHS counterexampleCNF counterexampleSubspaceVars.u
          counterexampleSubspaceVars.h zeroControl ∧
        ¬ (1 ≤ attractorCutLHS Nat.one_pos counterexampleAttractorSol zeroControl)) := by
  refine ⟨isControl_counterexampleCtrlU, isSubspaceFeasible_counterexampleSubspaceVars,
    ⟨isSubproblemOptimal_counterexampleAttractorSol, rfl⟩, ?_, ?_,
    fun d ↦ ⟨counterexample_trapSpaceCutLHS_eq d, counterexample_attractorCutLHS_eq d⟩, ?_⟩
  · intro t i k hik
    rw [counterexampleAttractorSol_stateAt t]
    fin_cases i <;> cases k <;> simp only [counterexampleSubspaceVars] at hik
    · norm_num at hik
    · norm_num at hik
    · norm_num at hik
    · decide
    · decide
    · norm_num at hik
  · exact ⟨by simp [counterexampleSubspaceVars, counterexampleCtrlU_apply],
      betaIndicator_counterexampleAttractorSol ⟨1, one_mem_counterexampleCNF_ctrl⟩⟩
  · rw [counterexample_trapSpaceCutLHS_eq, counterexample_attractorCutLHS_eq]
    norm_num [zeroControl_apply]

end Counterexample

end Papers.arxiv_2604_01018
