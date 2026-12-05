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

public import Papers.arxiv_2604_01018.LLPCycleEquivalence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Decomposed Subproblem Periodic Extension and Restriction (`arXiv:2604.01018`)

Formalizes the length-indexed decomposed subproblem restriction (`restrictLLPVars`) and periodic
extension (`extendLLPVars`), feasibility/optimality preservation, optimal value equivalence across
horizons, and decomposition of `LLP^{Tmax}(d)` feasibility across subproblems from Section 3 of
Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel
Integer Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Restriction and periodic extension**: `restrictLLPVars`, `extendLLPVars`.
- **Subproblem feasibility, optimality, and LLP decomposition**:
  `isSubproblemFeasible_extendLLPVars`, `isSubproblemFeasible_restrictLLPVars`,
  `isSubproblemOptimal_extendLLPVars`, `isSubproblemOptimal_restrictLLPVars`,
  `isSubproblemOptimal_iff_horizon_optimal`, `isLLPFeasible_iff_exists_isSubproblemFeasible`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3 (`\label{sec:benders-algorithm}`, lines 1038–1057): `restrictLLPVars`, `extendLLPVars`,
  `isSubproblemFeasible_extendLLPVars`, `isSubproblemFeasible_restrictLLPVars`,
  `isSubproblemOptimal_extendLLPVars`, `isSubproblemOptimal_restrictLLPVars`,
  `isSubproblemOptimal_iff_horizon_optimal`, `isLLPFeasible_iff_exists_isSubproblemFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Decomposed Subproblems: Restriction and Periodic Extension -/

section SubproblemExtension

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Restricts an LLP solution on horizon `Tmax` to horizon `T.val + 1`. -/
def restrictLLPVars {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol : LLPVars N Tmax) : LLPVars N (T.val + 1) where
  x i s := sol.x i ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩
  y c k := sol.y c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ T.isLt)⟩
  w s := sol.w ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩
  p := sol.p

lemma restrictLLPVars_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol : LLPVars N Tmax) :
    restrictLLPVars T sol =
      ⟨fun i s ↦ sol.x i ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
        fun c k ↦ sol.y c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ T.isLt)⟩,
        fun s ↦ sol.w ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩, sol.p⟩ := rfl

@[simp, grind =]
lemma restrictLLPVars_x {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol : LLPVars N Tmax) (i : Gene) (s : Fin (T.val + 1)) :
    (restrictLLPVars T sol).x i s = sol.x i ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩ := rfl
@[simp, grind =]
lemma restrictLLPVars_y {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol : LLPVars N Tmax) (c : {c : CNFClause Gene // c ∈ N.posClauseSet})
    (k : Fin (T.val + 2)) :
    (restrictLLPVars T sol).y c k =
      sol.y c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ T.isLt)⟩ := rfl
@[simp, grind =]
lemma restrictLLPVars_w {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol : LLPVars N Tmax) (s : Fin (T.val + 1)) :
    (restrictLLPVars T sol).w s = sol.w ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩ := rfl
@[simp, grind =]
lemma restrictLLPVars_p {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol : LLPVars N Tmax) : (restrictLLPVars T sol).p = sol.p := rfl

/-- Periodically extends an LLP solution on horizon `T.val + 1` to horizon `Tmax` with
`w t = 1` iff `t = T`. -/
def extendLLPVars {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) : LLPVars N Tmax where
  x i t := sol₀.x i ⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩
  y c k :=
    if k.val = 0 then sol₀.y c 0
    else sol₀.y c
      ⟨(k.val - 1) % (T.val + 1) + 1, Nat.succ_lt_succ (Nat.mod_lt _ (Nat.succ_pos T.val))⟩
  w t := if t = T then 1 else 0
  p := sol₀.p

lemma extendLLPVars_def {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) :
    extendLLPVars T sol₀ =
      ⟨fun i t ↦ sol₀.x i ⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩,
        fun c k ↦ if k.val = 0 then sol₀.y c 0 else sol₀.y c
          ⟨(k.val - 1) % (T.val + 1) + 1, Nat.succ_lt_succ (Nat.mod_lt _ (Nat.succ_pos T.val))⟩,
        fun t ↦ if t = T then 1 else 0, sol₀.p⟩ := rfl

@[simp, grind =]
lemma extendLLPVars_x {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) (i : Gene) (t : Fin Tmax) :
    (extendLLPVars T sol₀).x i t =
      sol₀.x i ⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩ := rfl
@[simp, grind =]
lemma extendLLPVars_y_zero {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) (c : {c : CNFClause Gene // c ∈ N.posClauseSet}) :
    (extendLLPVars T sol₀).y c 0 = sol₀.y c 0 := by simp [extendLLPVars]
@[simp, grind =]
lemma extendLLPVars_y_succ {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) (c : {c : CNFClause Gene // c ∈ N.posClauseSet})
    (t : Fin Tmax) :
    (extendLLPVars T sol₀).y c t.succ =
      sol₀.y c ⟨t.val % (T.val + 1) + 1, Nat.succ_lt_succ (Nat.mod_lt _ (Nat.succ_pos T.val))⟩ := by
  simp [extendLLPVars]
@[simp, grind =]
lemma extendLLPVars_w {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) (t : Fin Tmax) :
    (extendLLPVars T sol₀).w t = if t = T then 1 else 0 := rfl
@[simp, grind =]
lemma extendLLPVars_p {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    (sol₀ : LLPVars N (T.val + 1)) : (extendLLPVars T sol₀).p = sol₀.p := rfl

private lemma extendLLPVars_y_castSucc {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (T : Fin Tmax)
    {sol₀ : LLPVars N (T.val + 1)}
    (hwrap : ∀ c, sol₀.y c 0 = sol₀.y c (Fin.last T.val).succ)
    (c : {c : CNFClause Gene // c ∈ N.posClauseSet}) (t : Fin Tmax) :
    (extendLLPVars T sol₀).y c t.castSucc =
      sol₀.y c
        (⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩ : Fin (T.val + 1)).castSucc := by
  rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
  · have hcast : t.castSucc = 0 := Fin.ext (by simp [ht0])
    have hs0 : (⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩ :
        Fin (T.val + 1)).castSucc = 0 := Fin.ext (by simp [ht0])
    rw [hcast, hs0, extendLLPVars_y_zero]
  · let k := t.val - 1
    have hk : t.val = k + 1 := (Nat.sub_add_cancel htpos).symm
    have hcast : t.castSucc = (⟨k, Nat.lt_trans (by omega) t.isLt⟩ : Fin Tmax).succ :=
      Fin.ext (by simp [hk])
    rw [hcast, extendLLPVars_y_succ]
    have h1 : k + 1 = (T.val + 1) * (k / (T.val + 1)) + (k % (T.val + 1) + 1) := by
      linarith [Nat.div_add_mod k (T.val + 1)]
    have hmod : t.val % (T.val + 1) = (k % (T.val + 1) + 1) % (T.val + 1) := by
      rw [hk, h1, Nat.mul_add_mod]
    have hrem_le : k % (T.val + 1) ≤ T.val :=
      Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos T.val))
    rcases eq_or_lt_of_le hrem_le with hlast | hlt
    · have hs0 : (⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩ :
          Fin (T.val + 1)).castSucc = 0 := by
        apply Fin.ext; change t.val % (T.val + 1) = 0; rw [hmod, hlast, Nat.mod_self]
      have hsucc : (⟨k % (T.val + 1) + 1,
          Nat.succ_lt_succ (Nat.mod_lt k (Nat.succ_pos T.val))⟩ : Fin (T.val + 2)) =
          (Fin.last T.val).succ := Fin.ext (by simp [hlast])
      rw [hs0, hsucc, hwrap c]
    · have hmod_eq : t.val % (T.val + 1) = k % (T.val + 1) + 1 := by
        rw [hmod, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]
      congr 1; exact Fin.ext (by simp [hmod_eq])

/-- Periodic extension of a feasible solution of the horizon-`(T + 1)` subproblem `S^T(d)`
produces a feasible solution of `LLP^{Tmax}(d)` with `w_T = 1` and the same `p`. -/
theorem isSubproblemFeasible_extendLLPVars {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (T : Fin Tmax)
    {sol₀ : LLPVars N (T.val + 1)}
    (h : IsSubproblemFeasible N (T.val + 1) d (Fin.last T.val) sol₀) :
    IsSubproblemFeasible N Tmax d T (extendLLPVars T sol₀) := by
  have hfeas₀ := h.1
  have hbin₀ := hfeas₀.isBinary
  obtain ⟨T₀, ⟨_, hT₀0, hwrap₀⟩, _⟩ :=
    llp_w_sum_and_wrap_mp hbin₀.w hfeas₀.base.2.2.2.2.2.1 hfeas₀.base.2.2.2.2.2.2.1
  have hT₀_eq : Fin.last T.val = T₀ := by by_contra hne; linarith [hT₀0 (Fin.last T.val) hne, h.2]
  have hwrap : ∀ c, sol₀.y c 0 = sol₀.y c (Fin.last T.val).succ := fun c ↦ hT₀_eq ▸ hwrap₀ c
  have hbin : (extendLLPVars T sol₀).IsBinary := by
    refine ⟨fun i t ↦ hbin₀.x i _, fun c k ↦ ?_, fun t ↦ Optimization.isBinary_ite _, hbin₀.p⟩
    dsimp only [extendLLPVars]
    split_ifs <;> exact hbin₀.y _ _
  have hsum_clause : ∀ i (t : Fin Tmax),
      ∑ c ∈ (N.posClauses i).attach, (1 - (extendLLPVars T sol₀).y
        ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) =
      ∑ c ∈ (N.posClauses i).attach, (1 - sol₀.y
        ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩
        (⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩ :
          Fin (T.val + 1)).castSucc) := fun i t ↦
    Finset.sum_congr rfl fun c _ ↦ by rw [extendLLPVars_y_castSucc T hwrap]
  have hctrl : IsLLPCtrlConstraints N d (extendLLPVars T sol₀) :=
    ⟨fun j t ↦ hfeas₀.ctrl.1 j _,
      fun j c hc t ↦ by
        simp only [extendLLPVars_x]; rw [extendLLPVars_y_castSucc T hwrap]
        exact hfeas₀.ctrl.2.1 j c hc _,
      fun j t ↦ by simp only [extendLLPVars_x]; rw [hsum_clause j.1 t]; exact hfeas₀.ctrl.2.2 j _⟩
  have hunc1 : ∀ i ∉ N.ctrl, ∀ c (hc : c ∈ N.posClauses i), ∀ t : Fin Tmax,
      (extendLLPVars T sol₀).x i t ≤ (extendLLPVars T sol₀).y
        ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc := fun i hi c hc t ↦ by
    simp only [extendLLPVars_x]; rw [extendLLPVars_y_castSucc T hwrap]
    exact hfeas₀.base.1 i hi c hc _
  have hunc2 : ∀ i ∉ N.ctrl, ∀ t : Fin Tmax,
      1 - ∑ c ∈ (N.posClauses i).attach, (1 - (extendLLPVars T sol₀).y
          ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
        (extendLLPVars T sol₀).x i t := fun i hi t ↦ by
    simp only [extendLLPVars_x]; rw [hsum_clause i t]; exact hfeas₀.base.2.1 i hi _
  have hw_all : (∑ t : Fin Tmax, (extendLLPVars T sol₀).w t = 1) ∧
      ∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - (extendLLPVars T sol₀).w t) ≤
        (extendLLPVars T sol₀).y c 0 - (extendLLPVars T sol₀).y c t.succ ∧
        (extendLLPVars T sol₀).y c 0 - (extendLLPVars T sol₀).y c t.succ ≤
          1 - (extendLLPVars T sol₀).w t := by
    refine (llp_w_sum_and_wrap_iff hbin.w (fun c t ↦ (hbin.y c t).mem_Icc)).mpr ?_
    refine ⟨T, ⟨by simp, fun t ht ↦ by simp [ht], fun c ↦ ?_⟩, fun T' hT' ↦ ?_⟩
    · have hT_eq : (⟨T.val % (T.val + 1) + 1,
          Nat.succ_lt_succ (Nat.mod_lt T.val (Nat.succ_pos T.val))⟩ : Fin (T.val + 2)) =
          (Fin.last T.val).succ := Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_self T.val)])
      rw [extendLLPVars_y_zero, extendLLPVars_y_succ, hT_eq, hwrap c]
    · by_contra hne
      have h0 : (extendLLPVars T sol₀).w T' = 0 := by simp [hne]
      linarith [hT'.1]
  have hph_lb : 1 - ∑ t : Fin Tmax, (1 - (extendLLPVars T sol₀).x N.phenGene t) ≤
      (extendLLPVars T sol₀).p := by
    let f : Fin (T.val + 1) ↪ Fin Tmax := Fin.castLEEmb (Nat.succ_le_of_lt T.isLt)
    have hsum_le : ∑ s : Fin (T.val + 1), (1 - sol₀.x N.phenGene s) ≤
        ∑ t : Fin Tmax, (1 - (extendLLPVars T sol₀).x N.phenGene t) := by
      have heq_f : ∀ s : Fin (T.val + 1),
          1 - sol₀.x N.phenGene s = 1 - (extendLLPVars T sol₀).x N.phenGene (f s) := fun s ↦ by
        simp only [extendLLPVars_x]
        have hmod_s : (f s).val % (T.val + 1) = s.val := by
          dsimp only [f]; rw [Fin.castLEEmb_apply, Fin.val_castLE, Nat.mod_eq_of_lt s.isLt]
        congr 3; exact (Fin.ext hmod_s).symm
      calc ∑ s : Fin (T.val + 1), (1 - sol₀.x N.phenGene s)
          = ∑ s : Fin (T.val + 1), (1 - (extendLLPVars T sol₀).x N.phenGene (f s)) :=
            Finset.sum_congr rfl fun s _ ↦ heq_f s
        _ = ∑ t ∈ Finset.univ.map f, (1 - (extendLLPVars T sol₀).x N.phenGene t) :=
            (Finset.sum_map Finset.univ f (fun t ↦ 1 - (extendLLPVars T sol₀).x N.phenGene t)).symm
        _ ≤ ∑ t : Fin Tmax, (1 - (extendLLPVars T sol₀).x N.phenGene t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun t _ _ ↦ (hbin.x N.phenGene t).one_sub.nonneg)
    have hlb₀ := hfeas₀.base.2.2.2.2.2.2.2.2.1; rw [extendLLPVars_p]; linarith
  refine ⟨⟨hctrl, hunc1, hunc2, fun c l hl t ↦ hfeas₀.base.2.2.1 c l hl _,
      fun c l hl t ↦ hfeas₀.base.2.2.2.1 c l hl _,
      fun c t ↦ hfeas₀.base.2.2.2.2.1 c ⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩,
      hw_all.1, hw_all.2, fun t ↦ hfeas₀.base.2.2.2.2.2.2.2.1 _, hph_lb, hbin⟩, by simp⟩

private lemma isSubproblemFeasible_restrictLLPVars_ph_lb {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {T : Fin Tmax} {sol : LLPVars N Tmax}
    (hfeas : IsLLPFeasible N Tmax d sol) (hwrap : ∀ c, sol.y c 0 = sol.y c T.succ) :
    1 - ∑ s : Fin (T.val + 1), (1 - (restrictLLPVars T sol).x N.phenGene s) ≤
      (restrictLLPVars T sol).p := by
  have hbin := hfeas.isBinary
  have hTpos : 0 < Tmax := Nat.zero_lt_of_lt T.isLt
  let gSol : (Gene → Bool) → (Gene → Bool) := fun z i ↦
    if i ∈ N.ctrl ∧ ∀ t : Fin Tmax, sol.stateAt t i = sol.stateAt ⟨0, hTpos⟩ i then
      sol.stateAt ⟨0, hTpos⟩ i
    else evalCNF (N.posClauses i) z
  have hgSol : ∀ (t : Fin Tmax) (state : Gene → Bool),
      (∀ c, sol.y c t.castSucc = if c.1.eval state then 1 else 0) →
      sol.stateAt t = gSol state := by
    intro t state hy
    ext i
    by_cases hc : i ∈ N.ctrl ∧ ∀ t' : Fin Tmax, sol.stateAt t' i = sol.stateAt ⟨0, hTpos⟩ i
    · dsimp only [gSol]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]; exact hc.2 t
    · dsimp only [gSol]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      by_cases hi : i ∈ N.ctrl
      · have hnot : ¬ ∀ t' : Fin Tmax, sol.stateAt t' i = sol.stateAt ⟨0, hTpos⟩ i :=
          fun hall ↦ hc ⟨hi, hall⟩
        push Not at hnot
        obtain ⟨t', ht'⟩ := hnot
        have h01 : ∃ t₀ t₁ : Fin Tmax, sol.x i t₀ = 0 ∧ sol.x i t₁ = 1 := by
          rcases (Optimization.isBinary_iff _).mp (hbin.x i t') with hx' | hx' <;>
            rcases (Optimization.isBinary_iff _).mp (hbin.x i ⟨0, hTpos⟩) with hx0 | hx0
          · exfalso; apply ht'; simp [LLPVars.stateAt_apply, hx', hx0]
          · exact ⟨t', ⟨0, hTpos⟩, hx', hx0⟩
          · exact ⟨⟨0, hTpos⟩, t', hx0, hx'⟩
          · exfalso; apply ht'; simp [LLPVars.stateAt_apply, hx', hx0]
        obtain ⟨t₀, t₁, hxt₀, hxt₁⟩ := h01
        let j : {j : Gene // j ∈ N.ctrl} := ⟨i, hi⟩
        have hdtrue : d j true ≤ 0 := by linarith [(hfeas.ctrl.1 j t₀).2]
        have hdfalse : d j false ≤ 0 := by linarith [(hfeas.ctrl.1 j t₁).1]
        have hsum_nonneg : 0 ≤ d j false + d j true := by
          by_cases hne : (N.posClauses i).Nonempty
          · obtain ⟨c, hc_mem⟩ := hne
            have hcon1 := hfeas.ctrl.2.1 j c hc_mem t₁
            have hy1 := (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc_mem⟩⟩
              t₁.castSucc).le_one
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hcon2 := hfeas.ctrl.2.2 j t₀
            dsimp only [j] at hcon2
            have hsum0 : ∑ c ∈ (N.posClauses i).attach, (1 - sol.y
                ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t₀.castSucc) = 0 :=
              Finset.sum_eq_zero fun c _ ↦
                absurd c.2 (Finset.eq_empty_iff_forall_notMem.mp hne c.1)
            linarith
        have hdsum : d j false + d j true = 0 := by linarith
        rw [LLPVars.stateAt_apply]
        exact (evalCNF_eq_true_iff_llp_transition (hbin.x i t) state
          (fun c hc_mem ↦ hy ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc_mem⟩⟩)).mp
          ⟨fun c hc_mem ↦ by linarith [hfeas.ctrl.2.1 j c hc_mem t],
            by linarith [hfeas.ctrl.2.2 j t]⟩
      · rw [LLPVars.stateAt_apply]
        exact (evalCNF_eq_true_iff_llp_transition (hbin.x i t) state
          (fun c hc_mem ↦ hy ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc_mem⟩⟩)).mp
          ⟨fun c hc_mem ↦ hfeas.base.1 i hi c hc_mem t, hfeas.base.2.1 i hi t⟩
  obtain ⟨_, _, _, _, hrep⟩ := isLLPFeasible_stateAt_cycle hfeas hwrap gSol hgSol
  rcases (Optimization.isBinary_iff _).mp hbin.p with hp0 | hp1
  · have hp_iff := (llp_ph_iff hbin).mp ⟨hfeas.base.2.2.2.2.2.2.2.1,
      hfeas.base.2.2.2.2.2.2.2.2.1⟩
    have hnot : ¬ ∀ t : Fin Tmax, sol.stateAt t N.phenGene = true :=
      fun hall ↦ by linarith [hp_iff.mpr hall]
    push Not at hnot; obtain ⟨t, ht⟩ := hnot
    let s₀ : Fin (T.val + 1) := ⟨t.val % (T.val + 1), Nat.mod_lt _ (Nat.succ_pos T.val)⟩
    have hx0 : (restrictLLPVars T sol).x N.phenGene s₀ = 0 := by
      rw [restrictLLPVars_x]
      exact (LLPVars.stateAt_eq_false_iff_eq_zero (hbin.x _ _)).mp
        (by rw [← hrep t]; exact Bool.eq_false_iff.mpr ht)
    have hle_sum := Finset.single_le_sum
      (f := fun s : Fin (T.val + 1) ↦ 1 - (restrictLLPVars T sol).x N.phenGene s)
      (fun s _ ↦ (hbin.x N.phenGene _).one_sub.nonneg) (Finset.mem_univ s₀)
    rw [restrictLLPVars_p, hp0]; linarith
  · have hsum0 : ∑ s : Fin (T.val + 1), (1 - (restrictLLPVars T sol).x N.phenGene s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        have hle := hfeas.base.2.2.2.2.2.2.2.1 ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩
        rw [restrictLLPVars_x]
        linarith [le_antisymm (hbin.x N.phenGene _).le_one (by linarith)]
    rw [restrictLLPVars_p, hp1, hsum0, sub_zero]

/-- Restricting a feasible solution of `LLP^{Tmax}(d)` with `w_T = 1` produces a feasible solution
of the horizon-`(T + 1)` subproblem `S^T(d)` with the same `p`. -/
theorem isSubproblemFeasible_restrictLLPVars {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {T : Fin Tmax} {sol : LLPVars N Tmax}
    (h : IsSubproblemFeasible N Tmax d T sol) :
    IsSubproblemFeasible N (T.val + 1) d (Fin.last T.val) (restrictLLPVars T sol) := by
  have hfeas := h.1
  have hbin := hfeas.isBinary
  obtain ⟨T', ⟨_, hT'0, hwrap'⟩, _⟩ :=
    llp_w_sum_and_wrap_mp hbin.w hfeas.base.2.2.2.2.2.1 hfeas.base.2.2.2.2.2.2.1
  have hTT' : T = T' := by by_contra hne; linarith [hT'0 T hne, h.2]
  have hw0 : ∀ t ≠ T, sol.w t = 0 := fun t ht ↦ hT'0 t (hTT' ▸ ht)
  have hwrap : ∀ c, sol.y c 0 = sol.y c T.succ := fun c ↦ hTT' ▸ hwrap' c
  have hbin₀ : (restrictLLPVars T sol).IsBinary :=
    ⟨fun i s ↦ hbin.x i _, fun c k ↦ hbin.y c _, fun s ↦ hbin.w _, hbin.p⟩
  have hw_last : (restrictLLPVars T sol).w (Fin.last T.val) = 1 := by
    rw [restrictLLPVars_w]
    have heq : (⟨(Fin.last T.val).val,
        Nat.lt_of_lt_of_le (Fin.last T.val).isLt T.isLt⟩ : Fin Tmax) = T := Fin.ext (by simp)
    rw [heq, h.2]
  have hw_all₀ : (∑ s : Fin (T.val + 1), (restrictLLPVars T sol).w s = 1) ∧
      ∀ c : {c // c ∈ N.posClauseSet}, ∀ s : Fin (T.val + 1), -(1 - (restrictLLPVars T sol).w s) ≤
        (restrictLLPVars T sol).y c 0 - (restrictLLPVars T sol).y c s.succ ∧
        (restrictLLPVars T sol).y c 0 - (restrictLLPVars T sol).y c s.succ ≤
          1 - (restrictLLPVars T sol).w s := by
    refine (llp_w_sum_and_wrap_iff hbin₀.w (fun c k ↦ (hbin₀.y c k).mem_Icc)).mpr ?_
    have hzero₀ : ∀ s ≠ Fin.last T.val, (restrictLLPVars T sol).w s = 0 := fun s hs ↦ by
      rw [restrictLLPVars_w]
      exact hw0 _ fun heq ↦ hs (Fin.ext (by simpa using congrArg Fin.val heq))
    refine ⟨Fin.last T.val, ⟨hw_last, hzero₀, fun c ↦ ?_⟩, fun s hs ↦ ?_⟩
    · simp only [restrictLLPVars_y]
      have hz : (⟨(0 : Fin (T.val + 2)).val,
          Nat.lt_of_lt_of_le (0 : Fin (T.val + 2)).isLt (Nat.succ_le_succ T.isLt)⟩ :
            Fin (Tmax + 1)) = 0 := Fin.ext rfl
      have hsc : (⟨(Fin.last T.val).succ.val,
          Nat.lt_of_lt_of_le (Fin.last T.val).succ.isLt (Nat.succ_le_succ T.isLt)⟩ :
            Fin (Tmax + 1)) = T.succ := Fin.ext (by simp)
      rw [hz, hsc, hwrap c]
    · by_contra hne; linarith [hzero₀ s hne, hs.1]
  exact ⟨⟨⟨fun j s ↦ hfeas.ctrl.1 j _,
        fun j c hc s ↦ hfeas.ctrl.2.1 j c hc ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
        fun j s ↦ hfeas.ctrl.2.2 j ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩⟩,
      fun i hi c hc s ↦ hfeas.base.1 i hi c hc ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
      fun i hi s ↦ hfeas.base.2.1 i hi ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
      fun c l hl s ↦ hfeas.base.2.2.1 c l hl ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
      fun c l hl s ↦ hfeas.base.2.2.2.1 c l hl ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
      fun c s ↦ hfeas.base.2.2.2.2.1 c ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
      hw_all₀.1, hw_all₀.2,
      fun s ↦ hfeas.base.2.2.2.2.2.2.2.1 ⟨s.val, Nat.lt_of_lt_of_le s.isLt T.isLt⟩,
      isSubproblemFeasible_restrictLLPVars_ph_lb hfeas hwrap, hbin₀⟩, hw_last⟩

/-- Extending an optimal solution of the horizon-`(T + 1)` subproblem `S^T(d)` gives an optimal
solution of the `T`-th decomposed subproblem inside `LLP^{Tmax}(d)`. -/
theorem isSubproblemOptimal_extendLLPVars {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (T : Fin Tmax)
    {sol₀ : LLPVars N (T.val + 1)}
    (h : IsSubproblemOptimal N (T.val + 1) d (Fin.last T.val) sol₀) :
    IsSubproblemOptimal N Tmax d T (extendLLPVars T sol₀) :=
  ⟨isSubproblemFeasible_extendLLPVars T h.1, fun sol' hfeas' ↦
    (extendLLPVars_p T sol₀).symm ▸ h.2 (restrictLLPVars T sol')
      (isSubproblemFeasible_restrictLLPVars hfeas')⟩

/-- Restricting an optimal solution of the `T`-th decomposed subproblem inside `LLP^{Tmax}(d)`
gives an optimal solution of the horizon-`(T + 1)` subproblem `S^T(d)`. -/
theorem isSubproblemOptimal_restrictLLPVars {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {T : Fin Tmax} {sol : LLPVars N Tmax}
    (h : IsSubproblemOptimal N Tmax d T sol) :
    IsSubproblemOptimal N (T.val + 1) d (Fin.last T.val) (restrictLLPVars T sol) :=
  ⟨isSubproblemFeasible_restrictLLPVars h.1, fun sol₀' hfeas₀' ↦
    (restrictLLPVars_p T sol).symm ▸ h.2 (extendLLPVars T sol₀')
      (isSubproblemFeasible_extendLLPVars T hfeas₀')⟩

/-- Equivalence of optimal objective values `p` between the horizon-`(T + 1)` subproblem `S^T(d)`
and the `T`-th decomposed subproblem inside `LLP^{Tmax}(d)`. -/
theorem isSubproblemOptimal_iff_horizon_optimal (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (T : Fin Tmax) (val : ℝ) :
    (∃ sol₀ : LLPVars N (T.val + 1),
        IsSubproblemOptimal N (T.val + 1) d (Fin.last T.val) sol₀ ∧ sol₀.p = val) ↔
      (∃ sol : LLPVars N Tmax, IsSubproblemOptimal N Tmax d T sol ∧ sol.p = val) :=
  ⟨fun ⟨sol₀, hopt, hp⟩ ↦ ⟨extendLLPVars T sol₀, isSubproblemOptimal_extendLLPVars T hopt, hp⟩,
    fun ⟨sol, hopt, hp⟩ ↦ ⟨restrictLLPVars T sol, isSubproblemOptimal_restrictLLPVars hopt, hp⟩⟩

/-- Decomposition of LLP feasibility across the `Tmax` length-indexed subproblems. -/
theorem isLLPFeasible_iff_exists_isSubproblemFeasible (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (sol : LLPVars N Tmax) :
    IsLLPFeasible N Tmax d sol ↔ ∃ T : Fin Tmax, IsSubproblemFeasible N Tmax d T sol :=
  ⟨fun hfeas ↦ let ⟨T, ⟨hT1, _⟩, _⟩ :=
      (sum_eq_one_iff_existsUnique_one_hot hfeas.isBinary.w).mp hfeas.base.2.2.2.2.2.1
    ⟨T, hfeas, hT1⟩, fun ⟨_, hfeas, _⟩ ↦ hfeas⟩

end SubproblemExtension

end Papers.arxiv_2604_01018
