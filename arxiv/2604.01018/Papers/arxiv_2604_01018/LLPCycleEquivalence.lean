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

public import Papers.arxiv_2604_01018.LLPModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exactness of LLP MILP Encodings and Cycle Equivalence (`arXiv:2604.01018`)

Formalizes the MILP encoding characterizations (literal synchronization, length selector and
wrap-around constraints, phenotype satisfaction indicator) and the exact cycle reconstruction and
LLP-attractor equivalences from Section 2.2 of Kyungduk Moon, Kangbok Lee,
and Loïc Paulevé, *A Bilevel Integer Programming Approach for the Synchronous Attractor Control
Problem* (`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **MILP encoding characterizations**: `llp_literal_iff`, `llp_w_sum_and_wrap_iff`, `llp_ph_iff`.
- **Cycle reconstruction and LLP-attractor equivalence**: `isLLPFeasible_periodic_cycle`,
  `exists_isLLPFeasible_iff`, `exists_isLLPOptimal_zero_iff`, `exists_isLLPOptimal_one_iff`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 2.2 (`\label{sec:model}`, lines 900–1031), lower-level problem (`\label{eq:llp-obj}`
  through `\label{eq:llp-domain}`): `llp_literal_iff`, `llp_w_sum_and_wrap_iff`, `llp_ph_iff`,
  `isLLPFeasible_periodic_cycle`, `exists_isLLPFeasible_iff`, `exists_isLLPOptimal_zero_iff`,
  `exists_isLLPOptimal_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Exactness of LLP MILP Encodings -/

section MILPEncodings

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

omit [Fintype Gene] [DecidableEq Gene] in
private lemma cnfClause_eval_iff_llp_literal {c : CNFClause Gene} {x : Gene → ℝ} {y : ℝ}
    (hx : ∀ l, Optimization.IsBinary (x l)) (hy : Optimization.IsBinary y) :
    ((∀ l ∈ c.pos, x l ≤ y) ∧ (∀ l ∈ c.neg, 1 - x l ≤ y) ∧
        y ≤ (∑ l ∈ c.pos, x l) + ∑ l ∈ c.neg, (1 - x l)) ↔
      y = if c.eval (fun l ↦ decide (x l = 1)) then 1 else 0 := by
  let state : Gene → Bool := fun l ↦ decide (x l = 1)
  have hsum_pos : 0 ≤ ∑ l ∈ c.pos, x l := Finset.sum_nonneg fun l _ ↦ (hx l).nonneg
  have hsum_neg : 0 ≤ ∑ l ∈ c.neg, (1 - x l) := Finset.sum_nonneg fun l _ ↦ (hx l).one_sub.nonneg
  cases hc : c.eval state
  · rw [CNFClause.eval_eq_false_iff] at hc
    have hzero : (∑ l ∈ c.pos, x l) + ∑ l ∈ c.neg, (1 - x l) = 0 := by
      have hp : ∑ l ∈ c.pos, x l = 0 := Finset.sum_eq_zero fun l hl ↦
        (hx l).eq_zero_of_ne_one (of_decide_eq_false (hc.1 l hl))
      have hn : ∑ l ∈ c.neg, (1 - x l) = 0 := Finset.sum_eq_zero fun l hl ↦ by
        have heq : x l = 1 := of_decide_eq_true (hc.2 l hl); linarith
      linarith
    simp only [Bool.false_eq_true, ↓reduceIte, hzero]
    refine ⟨fun ⟨_, _, hle⟩ ↦ le_antisymm hle hy.nonneg, fun hy0 ↦ ⟨fun l hl ↦ ?_,
      fun l hl ↦ ?_, hy0.le⟩⟩
    · rw [(hx l).eq_zero_of_ne_one (of_decide_eq_false (hc.1 l hl)), hy0]
    · have heq : x l = 1 := of_decide_eq_true (hc.2 l hl); linarith
  · rw [CNFClause.eval_eq_true_iff] at hc
    simp only [↓reduceIte]
    constructor
    · rintro ⟨hpos, hneg, _⟩
      rcases hc with ⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩
      · exact le_antisymm hy.le_one ((of_decide_eq_true hxl) ▸ hpos l hl)
      · have hx0 : x l = 0 := (hx l).eq_zero_of_ne_one (of_decide_eq_false hxl)
        exact le_antisymm hy.le_one (by linarith [hneg l hl])
    · intro hy1
      refine ⟨fun l _ ↦ hy1 ▸ (hx l).le_one, fun l _ ↦ hy1 ▸ (hx l).one_sub.le_one, ?_⟩
      rw [hy1]
      rcases hc with ⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩
      · have hx1 : x l = 1 := of_decide_eq_true hxl
        linarith [Finset.single_le_sum (fun l' _ ↦ (hx l').nonneg) hl]
      · have hx0 : x l = 0 := (hx l).eq_zero_of_ne_one (of_decide_eq_false hxl)
        linarith [Finset.single_le_sum (fun l' _ ↦ (hx l').one_sub.nonneg) hl]

/-- Under `sol.IsBinary`, the literal constraints (`eq:llp-literal-1`–`3`) hold if and only if
each `sol.y c t.succ` equals the indicator of `c.1.eval (sol.stateAt t)`. -/
theorem llp_literal_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {sol : LLPVars N Tmax}
    (hbin : sol.IsBinary) :
    ((∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.pos, ∀ t : Fin Tmax, sol.x l t ≤ sol.y c t.succ) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ l ∈ c.1.neg, ∀ t : Fin Tmax,
          1 - sol.x l t ≤ sol.y c t.succ) ∧
        (∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax,
          sol.y c t.succ ≤ (∑ l ∈ c.1.pos, sol.x l t) + ∑ l ∈ c.1.neg, (1 - sol.x l t))) ↔
      ∀ c (t : Fin Tmax), sol.y c t.succ = if c.1.eval (sol.stateAt t) then 1 else 0 := by
  have hsingle : ∀ c (t : Fin Tmax),
      ((∀ l ∈ c.1.pos, sol.x l t ≤ sol.y c t.succ) ∧
          (∀ l ∈ c.1.neg, 1 - sol.x l t ≤ sol.y c t.succ) ∧
          sol.y c t.succ ≤ (∑ l ∈ c.1.pos, sol.x l t) + ∑ l ∈ c.1.neg, (1 - sol.x l t)) ↔
        sol.y c t.succ = if c.1.eval (sol.stateAt t) then 1 else 0 := fun c t ↦
    cnfClause_eval_iff_llp_literal (fun l ↦ hbin.x l t) (hbin.y c t.succ)
  exact ⟨fun ⟨h1, h2, h3⟩ c t ↦ (hsingle c t).mp ⟨fun l hl ↦ h1 c l hl t,
      fun l hl ↦ h2 c l hl t, h3 c t⟩,
    fun h ↦ ⟨fun c l hl t ↦ ((hsingle c t).mpr (h c t)).1 l hl,
      fun c l hl t ↦ ((hsingle c t).mpr (h c t)).2.1 l hl,
      fun c t ↦ ((hsingle c t).mpr (h c t)).2.2⟩⟩

lemma sum_eq_one_iff_existsUnique_one_hot {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, Optimization.IsBinary (w i)) :
    (∑ i : ι, w i = 1) ↔ ∃! i₀ : ι, w i₀ = 1 ∧ ∀ i ≠ i₀, w i = 0 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ i₀ : ι, w i₀ ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hz : ∑ i : ι, w i = 0 := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hnone i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀1 : w i₀ = 1 := (hw i₀).eq_one_of_ne_zero hi₀
    have herase : ∑ j ∈ Finset.univ.erase i₀, w j = 0 := by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)]
    have hzero : ∀ i ≠ i₀, w i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hw j).nonneg).mp herase i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    refine ⟨i₀, ⟨hi₀1, hzero⟩, fun i₁ ⟨hi₁, _⟩ ↦ ?_⟩
    by_contra hne; linarith [hzero i₁ hne]
  · rintro ⟨i₀, ⟨hi₀1, hzero⟩, _⟩
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
    have herase : ∑ j ∈ Finset.univ.erase i₀, w j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hzero j (Finset.mem_erase.mp hj).1
    linarith

lemma llp_w_sum_and_wrap_mp {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {sol : LLPVars N Tmax} (hw : ∀ t, Optimization.IsBinary (sol.w t))
    (hsum : ∑ t : Fin Tmax, sol.w t = 1)
    (hwrap : ∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
      sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t) :
    ∃! T : Fin Tmax, sol.w T = 1 ∧ (∀ t ≠ T, sol.w t = 0) ∧ ∀ c, sol.y c 0 = sol.y c T.succ := by
  obtain ⟨T, ⟨hT1, hT0⟩, huniq⟩ := (sum_eq_one_iff_existsUnique_one_hot hw).mp hsum
  refine ⟨T, ⟨hT1, hT0, fun c ↦ ?_⟩, fun T' hT' ↦ huniq T' ⟨hT'.1, hT'.2.1⟩⟩
  have hwt := hwrap c T; rw [hT1] at hwt; linarith

/-- Under binarity of `sol.w` and `[0, 1]`-bounds on `sol.y`, the length-selector and
wrap-around constraints (`eq:llp-w-sum` and `eq:llp-wrap`) hold if and only if a unique
length index `T : Fin Tmax` is selected with `sol.y c 0 = sol.y c T.succ` for all clauses `c`.
-/
theorem llp_w_sum_and_wrap_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {sol : LLPVars N Tmax}
    (hw : ∀ t, Optimization.IsBinary (sol.w t)) (hy : ∀ c t, 0 ≤ sol.y c t ∧ sol.y c t ≤ 1) :
    ((∑ t : Fin Tmax, sol.w t = 1) ∧
        ∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
          sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t) ↔
      ∃! T : Fin Tmax,
        sol.w T = 1 ∧ (∀ t ≠ T, sol.w t = 0) ∧ ∀ c, sol.y c 0 = sol.y c T.succ := by
  refine ⟨fun ⟨hsum, hwrap⟩ ↦ llp_w_sum_and_wrap_mp hw hsum hwrap, fun ⟨T, ⟨hT1, hT0, hyeq⟩, _⟩ ↦
    ⟨(sum_eq_one_iff_existsUnique_one_hot hw).mpr ⟨T, ⟨hT1, hT0⟩, fun T' hT' ↦ by
        by_contra hne; linarith [hT0 T' hne, hT'.1]⟩, fun c t ↦ ?_⟩⟩
  by_cases ht : t = T
  · subst ht; rw [hT1, hyeq c]; constructor <;> linarith
  · rw [hT0 t ht]; have hy0 := hy c 0; have hyt := hy c t.succ; constructor <;> linarith

/-- Under `sol.IsBinary`, the phenotype constraints (`eq:llp-ph-ub` and `eq:llp-ph`) hold if and
only if `sol.p = 1 ↔ ∀ t : Fin Tmax, sol.stateAt t N.phenGene = true`. -/
theorem llp_ph_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {sol : LLPVars N Tmax}
    (hbin : sol.IsBinary) :
    ((∀ t : Fin Tmax, sol.p ≤ sol.x N.phenGene t) ∧
        1 - ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) ≤ sol.p) ↔
      (sol.p = 1 ↔ ∀ t : Fin Tmax, sol.stateAt t N.phenGene = true) := by
  constructor
  · rintro ⟨hub, hlb⟩
    refine ⟨fun hp1 t ↦ LLPVars.stateAt_eq_true_iff.mpr
        (le_antisymm (hbin.x N.phenGene t).le_one (hp1 ▸ hub t)), fun hall ↦ ?_⟩
    have hsum : ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) = 0 := Finset.sum_eq_zero fun t _ ↦ by
      linarith [LLPVars.stateAt_eq_true_iff.mp (hall t)]
    linarith [hbin.p.le_one]
  · intro hpiff
    by_cases hall : ∀ t : Fin Tmax, sol.stateAt t N.phenGene = true
    · have hp1 : sol.p = 1 := hpiff.mpr hall
      have hsum : ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) = 0 := Finset.sum_eq_zero fun t _ ↦ by
        linarith [LLPVars.stateAt_eq_true_iff.mp (hall t)]
      exact ⟨fun t ↦ by rw [hp1, LLPVars.stateAt_eq_true_iff.mp (hall t)], by linarith⟩
    · have hp0 : sol.p = 0 := hbin.p.eq_zero_of_ne_one fun hp1 ↦ hall (hpiff.mp hp1)
      push Not at hall; obtain ⟨t₀, ht₀⟩ := hall
      have hx0 : sol.x N.phenGene t₀ = 0 :=
        (LLPVars.stateAt_eq_false_iff_eq_zero (hbin.x N.phenGene t₀)).mp (Bool.eq_false_iff.mpr ht₀)
      have hle_sum : 1 - sol.x N.phenGene t₀ ≤ ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) :=
        Finset.single_le_sum (fun t _ ↦ (hbin.x N.phenGene t).one_sub.nonneg) (Finset.mem_univ t₀)
      refine ⟨fun t ↦ hp0 ▸ (hbin.x N.phenGene t).nonneg, ?_⟩; linarith

end MILPEncodings

/-! ### Cycle Reconstruction and Equivalence with `SACP(Tmax)` -/

section CycleEquivalence

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

omit [Fintype Gene] [DecidableEq Gene] in
lemma evalCNF_eq_true_iff_llp_transition {C : Finset (CNFClause Gene)}
    {x : ℝ} {y : ∀ c ∈ C, ℝ} (hx : Optimization.IsBinary x) (state : Gene → Bool)
    (hy : ∀ c (hc : c ∈ C), y c hc = if c.eval state then 1 else 0) :
    ((∀ c (hc : c ∈ C), x ≤ y c hc) ∧ 1 - ∑ c ∈ C.attach, (1 - y c.1 c.2) ≤ x) ↔
      decide (x = 1) = evalCNF C state := by
  have hy_bin : ∀ c (hc : c ∈ C), Optimization.IsBinary (y c hc) := fun c hc ↦ by
    rw [hy c hc]; exact Optimization.isBinary_ite _
  cases heval : evalCNF C state
  · rw [evalCNF_eq_false_iff] at heval
    obtain ⟨c₀, hc₀, hc₀f⟩ := heval
    have hy0 : y c₀ hc₀ = 0 := by rw [hy c₀ hc₀, hc₀f]; simp
    have hle_sum : 1 - y c₀ hc₀ ≤ ∑ c ∈ C.attach, (1 - y c.1 c.2) := Finset.single_le_sum
      (fun c _ ↦ (hy_bin c.1 c.2).one_sub.nonneg) (Finset.mem_attach C ⟨c₀, hc₀⟩)
    constructor
    · rintro ⟨hub, _⟩; simp [le_antisymm (hy0 ▸ hub c₀ hc₀) hx.nonneg]
    · intro hdec
      have hx0 : x = 0 := hx.eq_zero_of_ne_one (of_decide_eq_false hdec)
      exact ⟨fun c hc ↦ hx0 ▸ (hy_bin c hc).nonneg, by linarith⟩
  · rw [evalCNF_eq_true_iff] at heval
    have hsum0 : ∑ c ∈ C.attach, (1 - y c.1 c.2) = 0 := Finset.sum_eq_zero fun c _ ↦ by
      rw [hy c.1 c.2, heval c.1 c.2]; simp
    constructor
    · rintro ⟨_, hlb⟩; simp [le_antisymm hx.le_one (by linarith)]
    · intro hdec
      have hx1 : x = 1 := of_decide_eq_true hdec
      exact ⟨fun c hc ↦ by rw [hx1, hy c hc, heval c hc]; simp, by linarith⟩

omit [Fintype Gene] in
lemma controlledUpdate_of_not_mem_ctrl {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {x : Gene → Bool} {i : Gene} (hi : i ∉ N.ctrl) :
    N.toBooleanNetwork.controlledUpdate d x i = evalCNF (N.posClauses i) x := by
  have hi' : i ∉ N.toBooleanNetwork.ctrl := by rwa [CNFBooleanNetwork.toBooleanNetwork_ctrl]
  exact (BooleanNetwork.controlledUpdate_of_not_mem (bn := N.toBooleanNetwork) (d := d) hi').trans
    (CNFBooleanNetwork.toBooleanNetwork_update N x i)

omit [Fintype Gene] in
lemma controlledUpdate_of_eq_one_ctrl {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) {x : Gene → Bool} {i : Gene}
    (hi : i ∈ N.ctrl) {k : Bool} (hdk : d ⟨i, hi⟩ k = 1) :
    N.toBooleanNetwork.controlledUpdate d x i = k := by
  have hi' : i ∈ N.toBooleanNetwork.ctrl := by rwa [CNFBooleanNetwork.toBooleanNetwork_ctrl]
  exact BooleanNetwork.controlledUpdate_of_eq_one (bn := N.toBooleanNetwork) (d := d) hd hi' hdk

omit [Fintype Gene] in
lemma controlledUpdate_of_eq_zero_ctrl {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {x : Gene → Bool} {i : Gene}
    (hi : i ∈ N.ctrl) (hd0 : d ⟨i, hi⟩ false = 0) (hd1 : d ⟨i, hi⟩ true = 0) :
    N.toBooleanNetwork.controlledUpdate d x i = evalCNF (N.posClauses i) x := by
  have hi' : i ∈ N.toBooleanNetwork.ctrl := by rwa [CNFBooleanNetwork.toBooleanNetwork_ctrl]
  exact (BooleanNetwork.controlledUpdate_of_eq_zero (bn := N.toBooleanNetwork) (d := d)
    hi' hd0 hd1).trans (CNFBooleanNetwork.toBooleanNetwork_update N x i)

private lemma controlledUpdate_llp_transition {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hd : IsControl d) (hfeas : IsLLPFeasible N Tmax d sol)
    (t : Fin Tmax) (state : Gene → Bool)
    (hy : ∀ c, sol.y c t.castSucc = if c.1.eval state then 1 else 0) :
    sol.stateAt t = N.toBooleanNetwork.controlledUpdate d state := by
  have hbin := hfeas.isBinary
  ext i
  by_cases hi : i ∈ N.ctrl
  · let j : {j : Gene // j ∈ N.ctrl} := ⟨i, hi⟩
    have hfix := hfeas.ctrl.1 j t
    rcases (Optimization.isBinary_iff _).mp (hd.binary j false) with hd0 | hd0
    · rcases (Optimization.isBinary_iff _).mp (hd.binary j true) with hd1 | hd1
      · rw [controlledUpdate_of_eq_zero_ctrl hi hd0 hd1]
        exact (evalCNF_eq_true_iff_llp_transition (hbin.x i t) state
          (fun c hc ↦ hy ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩)).mp
          ⟨fun c hc ↦ by linarith [hfeas.ctrl.2.1 j c hc t], by linarith [hfeas.ctrl.2.2 j t]⟩
      · rw [controlledUpdate_of_eq_one_ctrl hd hi hd1]
        exact LLPVars.stateAt_eq_true_iff.mpr (le_antisymm (hbin.x i t).le_one (hd1 ▸ hfix.2))
    · rw [controlledUpdate_of_eq_one_ctrl hd hi hd0]
      have hfix1 : sol.x j.1 t ≤ 0 := by linarith [hfix.1]
      exact (LLPVars.stateAt_eq_false_iff_eq_zero (hbin.x i t)).mpr
        (le_antisymm hfix1 (hbin.x i t).nonneg)
  · rw [controlledUpdate_of_not_mem_ctrl hi]
    exact (evalCNF_eq_true_iff_llp_transition (hbin.x i t) state
      (fun c hc ↦ hy ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩)).mp
      ⟨fun c hc ↦ hfeas.base.1 i hi c hc t, hfeas.base.2.1 i hi t⟩

lemma isLLPFeasible_stateAt_cycle {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hfeas : IsLLPFeasible N Tmax d sol) {T : Fin Tmax}
    (hwrap : ∀ c, sol.y c 0 = sol.y c T.succ) (g : (Gene → Bool) → (Gene → Bool))
    (hg : ∀ (t : Fin Tmax) (state : Gene → Bool),
      (∀ c, sol.y c t.castSucc = if c.1.eval state then 1 else 0) → sol.stateAt t = g state) :
    sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩ = g (sol.stateAt T) ∧
      (∀ t : Fin Tmax, ∀ (h : t.val + 1 < Tmax),
        sol.stateAt ⟨t.val + 1, h⟩ = g (sol.stateAt t)) ∧
      (∀ t : Fin Tmax, sol.stateAt t = (g^[t.val + 1]) (sol.stateAt T)) ∧
      (g^[T.val + 1]) (sol.stateAt T) = sol.stateAt T ∧
      (∀ t : Fin Tmax,
        sol.stateAt t =
          sol.stateAt ⟨t.val % (T.val + 1),
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos T.val)) T.isLt⟩) := by
  have hbin := hfeas.isBinary
  have hlit : ∀ c (t : Fin Tmax), sol.y c t.succ = if c.1.eval (sol.stateAt t) then 1 else 0 :=
    (llp_literal_iff hbin).mp ⟨hfeas.base.2.2.1, hfeas.base.2.2.2.1, hfeas.base.2.2.2.2.1⟩
  have h0 : sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩ = g (sol.stateAt T) := by
    refine hg ⟨0, Nat.zero_lt_of_lt T.isLt⟩ (sol.stateAt T) fun c ↦ ?_
    have hcast : (⟨0, Nat.zero_lt_of_lt T.isLt⟩ : Fin Tmax).castSucc = 0 := Fin.ext rfl
    rw [hcast, hwrap c, hlit c T]
  have hsucc : ∀ t : Fin Tmax, ∀ (h : t.val + 1 < Tmax),
      sol.stateAt ⟨t.val + 1, h⟩ = g (sol.stateAt t) := fun t ht ↦ by
    refine hg ⟨t.val + 1, ht⟩ (sol.stateAt t) fun c ↦ ?_
    have hcast : (⟨t.val + 1, ht⟩ : Fin Tmax).castSucc = t.succ := Fin.ext rfl
    rw [hcast, hlit c t]
  have hiter_nat : ∀ k (hk : k < Tmax), sol.stateAt ⟨k, hk⟩ = (g^[k + 1]) (sol.stateAt T) := by
    intro k
    induction k with
    | zero => intro _; rw [Function.iterate_one]; exact h0
    | succ k ih =>
      intro hk; have hk' : k < Tmax := Nat.lt_of_succ_lt hk
      rw [hsucc ⟨k, hk'⟩ hk, ih hk', ← Function.iterate_succ_apply' g (k + 1)]
  have hiter : ∀ t : Fin Tmax, sol.stateAt t = (g^[t.val + 1]) (sol.stateAt T) :=
    fun t ↦ hiter_nat t.val t.isLt
  have hT : (g^[T.val + 1]) (sol.stateAt T) = sol.stateAt T := (hiter T).symm
  have hrep : ∀ t : Fin Tmax, sol.stateAt t = sol.stateAt ⟨t.val % (T.val + 1),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos T.val)) T.isLt⟩ := fun t ↦ by
    let m := T.val + 1; let r := t.val % m; let q := t.val / m
    have hr : r < Tmax := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos T.val)) T.isLt
    have hper : Function.IsPeriodicPt g m (sol.stateAt T) := hT
    have hdm : m * q + r = t.val := Nat.div_add_mod t.val m
    have hdiv : t.val + 1 = (r + 1) + m * q := by omega
    rw [hiter t, hiter ⟨r, hr⟩, hdiv, Function.iterate_add_apply, (hper.mul_const q).eq]
  exact ⟨h0, hsucc, hiter, hT, hrep⟩

/-- Every feasible LLP solution under a valid control `d` encodes a unique selected length
`T + 1 ≤ Tmax` and a periodic orbit of `N.toBooleanNetwork.controlledUpdate d` with periodic
repetition beyond `T`. -/
theorem isLLPFeasible_periodic_cycle {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hd : IsControl d) (hfeas : IsLLPFeasible N Tmax d sol) :
    ∃ T : Fin Tmax,
      sol.w T = 1 ∧ (∀ t ≠ T, sol.w t = 0) ∧
      sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩ =
        N.toBooleanNetwork.controlledUpdate d (sol.stateAt T) ∧
      (∀ t : Fin Tmax, ∀ (h : t.val + 1 < Tmax),
        sol.stateAt ⟨t.val + 1, h⟩ = N.toBooleanNetwork.controlledUpdate d (sol.stateAt t)) ∧
      (∀ t : Fin Tmax,
        sol.stateAt t = ((N.toBooleanNetwork.controlledUpdate d)^[t.val + 1]) (sol.stateAt T)) ∧
      ((N.toBooleanNetwork.controlledUpdate d)^[T.val + 1]) (sol.stateAt T) = sol.stateAt T ∧
      (∀ t : Fin Tmax, sol.stateAt t = sol.stateAt ⟨t.val % (T.val + 1),
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos T.val)) T.isLt⟩) := by
  obtain ⟨T, ⟨hT1, hT0, hwrap⟩, _⟩ :=
    llp_w_sum_and_wrap_mp hfeas.isBinary.w hfeas.base.2.2.2.2.2.1 hfeas.base.2.2.2.2.2.2.1
  obtain ⟨h0, hsucc, hiter, hT, hrep⟩ := isLLPFeasible_stateAt_cycle hfeas hwrap
    (N.toBooleanNetwork.controlledUpdate d) (controlledUpdate_llp_transition hd hfeas)
  exact ⟨T, hT1, hT0, h0, hsucc, hiter, hT, hrep⟩

private noncomputable def llpVarsOfPeriodicPt {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (x : Gene → Bool) (T : Fin Tmax) :
    LLPVars N Tmax where
  x i t := if ((N.toBooleanNetwork.controlledUpdate d)^[t.val + 1]) x i then 1 else 0
  y c k :=
    if k.val = 0 then if c.1.eval x then 1 else 0
    else if c.1.eval (((N.toBooleanNetwork.controlledUpdate d)^[k.val]) x) then 1 else 0
  w t := if t = T then 1 else 0
  p := if ∀ t : Fin Tmax,
    ((N.toBooleanNetwork.controlledUpdate d)^[t.val + 1]) x N.phenGene = true then 1 else 0

private lemma llpVarsOfPeriodicPt_stateAt {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (x : Gene → Bool) (T : Fin Tmax) (t : Fin Tmax) :
    (llpVarsOfPeriodicPt d x T).stateAt t =
      ((N.toBooleanNetwork.controlledUpdate d)^[t.val + 1]) x := by
  ext i
  rw [LLPVars.stateAt_apply]
  dsimp only [llpVarsOfPeriodicPt]
  by_cases h : ((N.toBooleanNetwork.controlledUpdate d)^[t.val + 1]) x i = true
  · simp [h]
  · simp [h]

private lemma isLLPFeasible_llpVarsOfPeriodicPt {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) {x : Gene → Bool}
    (hx : x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d))
    (hm : Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax) :
    IsLLPFeasible N Tmax d
      (llpVarsOfPeriodicPt d x
        ⟨Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x - 1,
          Nat.sub_one_lt_of_le (Function.minimalPeriod_pos_of_mem_periodicPts hx) hm⟩) := by
  set g := N.toBooleanNetwork.controlledUpdate d
  set m := Function.minimalPeriod g x
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
  let T : Fin Tmax := ⟨m - 1, Nat.sub_one_lt_of_le hm_pos hm⟩
  let sol := llpVarsOfPeriodicPt d x T
  have hbin : sol.IsBinary := by
    refine ⟨fun i t ↦ Optimization.isBinary_ite _, fun c k ↦ ?_,
      fun t ↦ Optimization.isBinary_ite _, Optimization.isBinary_ite _⟩
    dsimp only [sol, llpVarsOfPeriodicPt]
    split_ifs <;> simp
  have hlit_succ : ∀ c (t : Fin Tmax),
      sol.y c t.succ = if c.1.eval (sol.stateAt t) then 1 else 0 := fun c t ↦ by
    dsimp only [sol, llpVarsOfPeriodicPt]
    have htne : t.succ.val ≠ 0 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htne), Fin.val_succ,
      ← llpVarsOfPeriodicPt_stateAt d x T t]; rfl
  have hy_castSucc : ∀ c (t : Fin Tmax),
      sol.y c t.castSucc = if c.1.eval ((g^[t.val]) x) then 1 else 0 := fun c t ↦ by
    dsimp only [sol, llpVarsOfPeriodicPt]
    by_cases ht0 : t.val = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa using ht0) h), ht0,
        Function.iterate_zero_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa using h) ht0), Fin.val_castSucc]
  have hT_wrap : ∀ c, sol.y c 0 = sol.y c T.succ := fun c ↦ by
    dsimp only [sol, llpVarsOfPeriodicPt]
    have h0 : (0 : Fin (Tmax + 1)).val = 0 := rfl
    have hTne : T.succ.val ≠ 0 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hTne), Fin.val_succ,
      Nat.sub_add_cancel hm_pos, Function.iterate_minimalPeriod]
  have htrans_uncontrolled : ∀ (i : Gene) (t : Fin Tmax),
      sol.stateAt t i = evalCNF (N.posClauses i) ((g^[t.val]) x) →
      (∀ c (hc : c ∈ N.posClauses i),
        sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
      1 - ∑ c ∈ (N.posClauses i).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
        sol.x i t := fun i t hst ↦
    (evalCNF_eq_true_iff_llp_transition (hbin.x i t) ((g^[t.val]) x)
      (fun c hc ↦ hy_castSucc ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t)).mpr
      (by rwa [← LLPVars.stateAt_apply])
  have hctrl_zero_step : ∀ (j : {j : Gene // j ∈ N.ctrl}) (t : Fin Tmax),
      d j false + d j true = 0 →
      sol.stateAt t j.1 = evalCNF (N.posClauses j.1) ((g^[t.val]) x) := fun j t hsum0 ↦ by
    have hd0 : d j false = 0 := by linarith [(hd.binary j false).nonneg, (hd.binary j true).nonneg]
    have hd1 : d j true = 0 := by linarith
    rw [llpVarsOfPeriodicPt_stateAt, Function.iterate_succ_apply']
    exact controlledUpdate_of_eq_zero_ctrl j.2 hd0 hd1
  have hctrl : IsLLPCtrlConstraints N d sol := by
    refine ⟨fun j t ↦ ?_, fun j c hc t ↦ ?_, fun j t ↦ ?_⟩
    · rcases (Optimization.isBinary_iff _).mp (hd.binary j false) with hd0 | hd0
      · rcases (Optimization.isBinary_iff _).mp (hd.binary j true) with hd1 | hd1
        · rw [hd0, hd1, sub_zero]; exact ⟨(hbin.x j.1 t).le_one, (hbin.x j.1 t).nonneg⟩
        · have hx1 : sol.x j.1 t = 1 := LLPVars.stateAt_eq_true_iff.mp (by
            rw [llpVarsOfPeriodicPt_stateAt, Function.iterate_succ_apply']
            exact controlledUpdate_of_eq_one_ctrl hd j.2 hd1)
          have hd0' : d j false = 0 := hd.eq_zero_of_eq_one hd1
          rw [hx1, hd0', hd1]; constructor <;> norm_num
      · have hx0 : sol.x j.1 t = 0 := (LLPVars.stateAt_eq_false_iff_eq_zero (hbin.x j.1 t)).mp (by
          rw [llpVarsOfPeriodicPt_stateAt, Function.iterate_succ_apply']
          exact controlledUpdate_of_eq_one_ctrl hd j.2 hd0)
        have hd1' : d j true = 0 := hd.eq_zero_of_eq_one hd0
        rw [hx0, hd0, hd1']; constructor <;> norm_num
    · by_cases hsum0 : d j false + d j true = 0
      · rw [hsum0, add_zero]; exact (htrans_uncontrolled j.1 t (hctrl_zero_step j t hsum0)).1 c hc
      · have hsum1 : d j false + d j true = 1 := (hd.sum_isBinary j).eq_one_of_ne_zero hsum0
        linarith [(hbin.x j.1 t).le_one,
          (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc).nonneg]
    · by_cases hsum0 : d j false + d j true = 0
      · rw [hsum0, sub_zero]; exact (htrans_uncontrolled j.1 t (hctrl_zero_step j t hsum0)).2
      · have hsum1 : d j false + d j true = 1 := (hd.sum_isBinary j).eq_one_of_ne_zero hsum0
        have hsum_nonneg : 0 ≤ ∑ c ∈ (N.posClauses j.1).attach,
            (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) :=
          Finset.sum_nonneg fun c _ ↦ (hbin.y _ _).one_sub.nonneg
        linarith [(hbin.x j.1 t).nonneg]
  have hunc : ∀ i ∉ N.ctrl, ∀ t : Fin Tmax,
      (∀ c (hc : c ∈ N.posClauses i),
        sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
      1 - ∑ c ∈ (N.posClauses i).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
        sol.x i t := fun i hi t ↦ htrans_uncontrolled i t (by
    rw [llpVarsOfPeriodicPt_stateAt, Function.iterate_succ_apply']
    exact controlledUpdate_of_not_mem_ctrl hi)
  have hlit_all := (llp_literal_iff hbin).mpr hlit_succ
  have hw_all : (∑ t : Fin Tmax, sol.w t = 1) ∧
      ∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
        sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t := by
    refine (llp_w_sum_and_wrap_iff hbin.w (fun c t ↦ (hbin.y c t).mem_Icc)).mpr ?_
    refine ⟨T, ⟨by simp [sol, llpVarsOfPeriodicPt], fun t ht ↦ by
      simp [sol, llpVarsOfPeriodicPt, ht], hT_wrap⟩, fun T' hT' ↦ ?_⟩
    by_contra hne
    have h0 : sol.w T' = 0 := by simp [sol, llpVarsOfPeriodicPt, hne]
    linarith [hT'.1]
  have hph_all : (∀ t : Fin Tmax, sol.p ≤ sol.x N.phenGene t) ∧
      1 - ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) ≤ sol.p := by
    refine (llp_ph_iff hbin).mpr ?_
    have hst_p : ∀ t : Fin Tmax,
        sol.stateAt t N.phenGene = true ↔ (g^[t.val + 1]) x N.phenGene = true := fun t ↦ by
      rw [llpVarsOfPeriodicPt_stateAt]
    dsimp only [sol, llpVarsOfPeriodicPt]
    split_ifs with h
    · exact ⟨fun _ t ↦ (hst_p t).mpr (h t), fun _ ↦ rfl⟩
    · exact ⟨fun h10 ↦ by norm_num at h10, fun hall ↦ absurd (fun t ↦ (hst_p t).mp (hall t)) h⟩
  exact ⟨hctrl, fun i hi c hc t ↦ (hunc i hi t).1 c hc, fun i hi t ↦ (hunc i hi t).2,
    hlit_all.1, hlit_all.2.1, hlit_all.2.2, hw_all.1, hw_all.2, hph_all.1, hph_all.2, hbin⟩

/-- When `IsControl d`, `LLP^{Tmax}(d)` is feasible if and only if
`N.toBooleanNetwork.controlledUpdate d` admits a periodic point of minimal period at most `Tmax`.
-/
theorem exists_isLLPFeasible_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) :
    (∃ sol, IsLLPFeasible N Tmax d sol) ↔
      ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
        Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax := by
  constructor
  · rintro ⟨sol, hfeas⟩
    obtain ⟨T, _, _, _, _, _, hT, _⟩ := isLLPFeasible_periodic_cycle hd hfeas
    exact ⟨sol.stateAt T, ⟨T.val + 1, Nat.succ_pos T.val, hT⟩,
      le_trans (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos T.val) hT) T.isLt⟩
  · rintro ⟨x, hx, hm⟩
    exact ⟨_, isLLPFeasible_llpVarsOfPeriodicPt hd hx hm⟩

private lemma exists_forbidden_periodicPt_of_p_eq_zero {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hd : IsControl d) (hfeas : IsLLPFeasible N Tmax d sol) (hp0 : sol.p = 0) :
    ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
      Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax ∧
        N.toBooleanNetwork.phenotype x = false := by
  set g := N.toBooleanNetwork.controlledUpdate d
  obtain ⟨T, _, _, _, _, hiter, hT, _⟩ := isLLPFeasible_periodic_cycle hd hfeas
  have hp_iff := (llp_ph_iff hfeas.isBinary).mp ⟨hfeas.base.2.2.2.2.2.2.2.1,
    hfeas.base.2.2.2.2.2.2.2.2.1⟩
  have hnot : ¬ ∀ t : Fin Tmax, sol.stateAt t N.phenGene = true := fun hall ↦ by
    linarith [hp_iff.mpr hall]
  push Not at hnot
  obtain ⟨t, ht⟩ := hnot
  let y := (g^[t.val]) (sol.stateAt T)
  have hper_T : sol.stateAt T ∈ Function.periodicPts g := ⟨T.val + 1, Nat.succ_pos T.val, hT⟩
  have hper_pt : Function.IsPeriodicPt g (T.val + 1) (sol.stateAt T) := hT
  have hy_ph : N.toBooleanNetwork.phenotype y = false := by
    rw [CNFBooleanNetwork.toBooleanNetwork_phenotype, ← controlledUpdate_of_not_mem_ctrl
      (d := d) N.phenGene_not_mem_ctrl]
    change g y N.phenGene = false
    rw [← Function.iterate_succ_apply' g t.val (sol.stateAt T), ← hiter t]
    exact Bool.eq_false_iff.mpr ht
  refine ⟨y, ⟨T.val + 1, Nat.succ_pos T.val, hper_pt.apply_iterate t.val⟩, ?_, hy_ph⟩
  rw [Function.minimalPeriod_apply_iterate hper_T]
  exact le_trans (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos T.val) hT) T.isLt

/-- When `0 < Tmax` and `IsControl d`, the LLP has optimal objective `0` if and only if
`N.toBooleanNetwork.controlledUpdate d` admits a forbidden periodic point of minimal period at
most `Tmax`. -/
theorem exists_isLLPOptimal_zero_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) :
    (∃ sol, IsLLPOptimal N Tmax d sol ∧ sol.p = 0) ↔
      ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
        Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax ∧
          N.toBooleanNetwork.phenotype x = false := by
  constructor
  · rintro ⟨sol, hopt, hp0⟩
    exact exists_forbidden_periodicPt_of_p_eq_zero hd hopt.1 hp0
  · rintro ⟨x, hx, hm, hph⟩
    let T : Fin Tmax :=
      ⟨Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x - 1,
        Nat.sub_one_lt_of_le (Function.minimalPeriod_pos_of_mem_periodicPts hx) hm⟩
    let sol := llpVarsOfPeriodicPt d x T
    have hfeas : IsLLPFeasible N Tmax d sol := isLLPFeasible_llpVarsOfPeriodicPt hd hx hm
    have h0 : ((N.toBooleanNetwork.controlledUpdate d)^[(⟨0, hTmax⟩ : Fin Tmax).val + 1]) x
        N.phenGene = false := by
      simp only [zero_add, Function.iterate_one]
      rw [controlledUpdate_of_not_mem_ctrl N.phenGene_not_mem_ctrl,
        ← CNFBooleanNetwork.toBooleanNetwork_phenotype]
      exact hph
    have hnot : ¬ ∀ t : Fin Tmax,
        ((N.toBooleanNetwork.controlledUpdate d)^[t.val + 1]) x N.phenGene = true :=
      fun hall ↦ by
        have htrue := hall ⟨0, hTmax⟩
        rw [h0] at htrue
        exact Bool.noConfusion htrue
    have hp0 : sol.p = 0 := by
      dsimp only [sol, llpVarsOfPeriodicPt]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    exact ⟨sol, ⟨hfeas, fun sol' hfeas' ↦ hp0 ▸ hfeas'.isBinary.p.nonneg⟩, hp0⟩

/-- When `0 < Tmax` and `IsControl d`, the LLP has optimal objective `1` if and only if `d` is a
feasible control for `SACP(Tmax)` and `N.toBooleanNetwork.controlledUpdate d` admits at least one
periodic point of minimal period at most `Tmax`. -/
theorem exists_isLLPOptimal_one_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) :
    (∃ sol, IsLLPOptimal N Tmax d sol ∧ sol.p = 1) ↔
      IsFeasibleControl N.toBooleanNetwork Tmax d ∧
        ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
          Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax := by
  constructor
  · rintro ⟨sol, hopt, hp1⟩
    obtain ⟨x, hx, hm⟩ := (exists_isLLPFeasible_iff hd).mp ⟨sol, hopt.1⟩
    refine ⟨⟨hd, fun y hy hmy ↦ ?_⟩, ⟨x, hx, hm⟩⟩
    by_contra hph
    obtain ⟨sol', hopt', hp0'⟩ :=
      (exists_isLLPOptimal_zero_iff hTmax hd).mpr ⟨y, hy, hmy, Bool.eq_false_iff.mpr hph⟩
    linarith [hopt.2 sol' hopt'.1]
  · rintro ⟨hfc, x, hx, hm⟩
    obtain ⟨sol, hfeas⟩ := (exists_isLLPFeasible_iff hd).mpr ⟨x, hx, hm⟩
    have hall1 : ∀ sol', IsLLPFeasible N Tmax d sol' → sol'.p = 1 := by
      intro sol' hfeas'
      by_contra hne
      obtain ⟨y, hy, hmy, hph⟩ := exists_forbidden_periodicPt_of_p_eq_zero hd hfeas'
        (hfeas'.isBinary.p.eq_zero_of_ne_one hne)
      rw [hfc.2 y hy hmy] at hph
      exact Bool.noConfusion hph
    have hp1 := hall1 sol hfeas
    exact ⟨sol, ⟨hfeas, fun sol' hfeas' ↦ by rw [hp1, hall1 sol' hfeas']⟩, hp1⟩

end CycleEquivalence

end Papers.arxiv_2604_01018
