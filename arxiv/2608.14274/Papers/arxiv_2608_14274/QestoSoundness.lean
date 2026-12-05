module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Joao Marques-Silva,
   "Solving QBF by Clause Selection", arXiv:2608.14274, https://arxiv.org/abs/2608.14274.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14274.QestoDefs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Soundness, Completeness, Termination, and Counterexamples for Qesto (`arXiv:2608.14274`)

This module proves termination, soundness, and completeness of **Qesto** (Algorithms 2–5,
`main.tex:471-637`) for arbitrary-prefix closed PQCNF formulas, parametrized by an arbitrary
assumption-based SAT solver with final conflict clauses. It also provides:
1. A compiling Case-1 disproof (`initConditionLiteral_unsound_counterexample`) showing that
   the literal sign omission in Algorithm 3 line 510 (`s_C^k` instead of `¬ s_C^k`) causes
   Algorithm 2 to return `false` on the true non-tautological closed PQCNF
   $\forall u \exists e.\, \{(u \lor e), (\neg u \lor \neg e)\}$ (`main.tex:280`) for every
   valid SAT oracle.
2. A sharpness counterexample (`noLaterExistLit_unsound_on_tautology`) showing that
   Algorithm 3's existential-only lookahead (`main.tex:509`) requires non-tautological
   clauses (`NoTautology`), whereas prose rule 2 (`main.tex:448-450`) requires no such
   assumption.
3. Non-degenerate multi-level joint-hypothesis inhabitation witnesses on Examples 2 and 3.

## Main definitions

* `RuleValid`: side condition validating each `LossRule` (`True` for `.exactNoLaterLit`;
  `NoTautology F.matrix` for `.noLaterExistLit`).
* `QestoInv`: global loop invariant preserved by every step of Algorithm 2.
* `qestoRun`, `qesto`, `qestoSteps`: terminating Qesto solver (by well-founded recursion on
  `qestoMeasure`) and iteration counter.

## Main results

* `qesto_exact_eq_true_iff`: soundness, completeness, and termination of Qesto under prose
  rule 2 (`main.tex:448-450`) for every well-formed closed PQCNF (even with tautological
  clauses) and both universal backtrack modes.
* `qesto_eq_true_iff`: soundness, completeness, and termination of Qesto under repaired
  Algorithm 3 (`main.tex:509-510` with $\neg s_C^k$) for every well-formed non-tautological
  closed PQCNF and both universal backtrack modes (`main.tex:610`, `main.tex:629-630`).
* `qestoSteps_le`: explicit upper bound on Qesto loop iterations.
* `initConditionLiteral_unsound_counterexample`: Case-1 disproof of literal Algorithm 3
  line 510.
* `noLaterExistLit_unsound_on_tautology`: sharpness of `NoTautology` for Algorithm 3
  line 509.
-/

public section

namespace Papers.arxiv_2608_14274

open Cslib.Logic.PL

section QestoInvariants

variable {V : Type*} [DecidableEq V]

/-- Side condition validating an existential early-loss rule on `F`:
- `.exactNoLaterLit` (`main.tex:448-450`) requires no extra assumption;
- `.noLaterExistLit` (Algorithm 3 line 509) requires `NoTautology F.matrix`. -/
@[expose] def RuleValid (rule : LossRule) (F : PQCNF V) : Prop :=
  match rule with
  | .exactNoLaterLit => True
  | .noLaterExistLit => NoTautology F.matrix

/-- Under `RuleValid rule F`, any selected terminal clause at level `k` causes $\exists$ to
lose from level `k + 1` onward. -/
theorem not_winExists_of_isTerminalClause {rule : LossRule} {F : PQCNF V}
    (hvalid : RuleValid rule F) {k : Fin F.prefixBlocks.length} {S : ClauseSet V}
    {C : Finset (Literal V)} (hCS : C ∈ S) (hCφ : C ∈ F.matrix)
    (hterm : isTerminalClause rule F k C) : ¬ WinExists F (k.val + 1) S := by
  cases rule with
  | exactNoLaterLit =>
    refine not_winExists_of_no_later_lit hCS fun j hj l hl => ?_
    exact (isTerminalClause_exactNoLaterLit_iff F k C).mp hterm j (Nat.lt_of_succ_le hj) l hl
  | noLaterExistLit =>
    have hnt : ClauseNonTaut C := (noTautology_iff F.matrix).mp hvalid C hCφ
    refine not_winExists_of_no_later_exists_lit hCS hnt fun j hj hqj l hl => ?_
    exact (isTerminalClause_noLaterExistLit_iff F k C).mp hterm j (Nat.lt_of_succ_le hj) hqj l hl

/-- Global loop invariant for Algorithm 2 (`algorithm:qbf`, `main.tex:471-496`). -/
structure QestoInv (F : PQCNF V) (st : QestoState F) : Prop where
  /-- Current quantification level is within `0 ≤ qlev ≤ n`. -/
  qlev_le : st.qlev ≤ F.prefixBlocks.length
  /-- Every learned clause set is a subset of `F.matrix`. -/
  learned_sub : ∀ k : Fin F.prefixBlocks.length, ∀ T ∈ st.learned k, T ⊆ F.matrix
  /-- Soundness of existential learned clauses: every $T \in L_k$ is losing for $\exists$
  from level $k + 1$. -/
  learned_exists : ∀ k : Fin F.prefixBlocks.length, F.blockQuant k = .exists_ →
    ∀ T ∈ st.learned k, ¬ WinExists F (k.val + 1) T
  /-- Soundness of universal learned clauses: for every $T \in L_k$, $\phi \setminus T$ is
  winning for $\exists$ from level $k + 1$. -/
  learned_forall : ∀ k : Fin F.prefixBlocks.length, F.blockQuant k = .forall_ →
    ∀ T ∈ st.learned k, WinExists F (k.val + 1) (F.matrix \ T)
  /-- Base selection at level `0` is the full matrix $S_0 = \phi$. -/
  sel_zero : st.sel 0 = F.matrix
  /-- Each active prefix selection follows `nextSelected` under the recorded assignment. -/
  sel_step : ∀ j : Fin F.prefixBlocks.length, j.val < st.qlev →
    st.sel (j.val + 1) = nextSelected F j (st.sel j.val) (st.assigns j)
  /-- Every active prefix selection satisfies all currently learned clauses at its level. -/
  sel_sat_learned : ∀ j : Fin F.prefixBlocks.length, j.val < st.qlev →
    (F.blockQuant j = .exists_ → ∀ T ∈ st.learned j, ∃ C ∈ T, C ∉ st.sel (j.val + 1)) ∧
    (F.blockQuant j = .forall_ → ∀ T ∈ st.learned j, ∃ C ∈ T, C ∈ st.sel (j.val + 1))
  /-- Reaching level $n$ (paper's $n + 1$) guarantees every clause has been deselected. -/
  sel_end_empty : st.qlev = F.prefixBlocks.length → st.sel st.qlev = ∅

/-- `qestoInit F` satisfies `QestoInv` whenever `F.EndsWithExists`. -/
theorem qestoInv_init {F : PQCNF V} (hend : F.EndsWithExists) :
    QestoInv F (qestoInit F) where
  qlev_le := by rw [qestoInit_qlev]; exact Nat.zero_le _
  learned_sub k T hT := by rw [qestoInit_learned] at hT; exact absurd hT (Finset.notMem_empty T)
  learned_exists k _ T hT := by
    rw [qestoInit_learned] at hT; exact absurd hT (Finset.notMem_empty T)
  learned_forall k _ T hT := by
    rw [qestoInit_learned] at hT; exact absurd hT (Finset.notMem_empty T)
  sel_zero := qestoInit_sel F 0
  sel_step j hj := by rw [qestoInit_qlev] at hj; exact absurd hj (Nat.not_lt_zero _)
  sel_sat_learned j hj := by rw [qestoInit_qlev] at hj; exact absurd hj (Nat.not_lt_zero _)
  sel_end_empty h0 := by
    rw [qestoInit_qlev] at h0
    obtain ⟨hne, _⟩ := (PQCNF.endsWithExists_iff F).mp hend
    exact absurd (List.length_eq_zero_iff.mp h0.symm) hne

private theorem sel_subset_matrix {F : PQCNF V} {st : QestoState F} (hinv : QestoInv F st)
    {i : ℕ} (hi : i ≤ st.qlev) : st.sel i ⊆ F.matrix := by
  induction i with
  | zero => rw [hinv.sel_zero]
  | succ m ih =>
    have hm_lt : m < F.prefixBlocks.length := Nat.lt_of_lt_of_le hi hinv.qlev_le
    rw [hinv.sel_step ⟨m, hm_lt⟩ hi]
    exact (nextSelected_subset F ⟨m, hm_lt⟩ _ _).trans (ih (Nat.le_of_succ_le hi))

private theorem sel_subset_of_le {F : PQCNF V} {st : QestoState F} (hinv : QestoInv F st)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ st.qlev) : st.sel j ⊆ st.sel i := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    rw [hi0]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hm_lt : m < F.prefixBlocks.length := Nat.lt_of_lt_of_le hj hinv.qlev_le
      rw [hinv.sel_step ⟨m, hm_lt⟩ hj]
      exact (nextSelected_subset F ⟨m, hm_lt⟩ _ _).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hj))

/-- Canonical level-$k$ model built from previous selection `Sprev` and block assignment `σ`. -/
private def buildLevelModel (F : PQCNF V) (k : Fin F.prefixBlocks.length)
    (Sprev : ClauseSet V) (σ : V → Bool) :
    LevelVar V (Finset (Literal V)) → Bool
  | .block v => σ v
  | .prevSel C => decide (C ∈ Sprev)
  | .currSel C => decide (C ∈ nextSelected F k Sprev σ)

private theorem buildLevelModel_sat_selDef {F : PQCNF V} {k : Fin F.prefixBlocks.length}
    {Sprev : ClauseSet V} (hzero : k.val = 0 → Sprev = F.matrix) (σ : V → Bool)
    {C : Finset (Literal V)} (hCφ : C ∈ F.matrix) :
    (selDefClauses F k C).Sat (buildLevelModel F k Sprev σ) := by
  by_cases hk0 : k.val = 0
  · rw [sat_selDefClauses_zero_iff F hk0]
    simp only [buildLevelModel, decide_eq_true_eq, mem_nextSelected, hzero hk0]
    exact ⟨And.right, fun h => ⟨hCφ, h⟩⟩
  · rw [sat_selDefClauses_pos_iff F hk0]
    simp only [buildLevelModel, decide_eq_true_eq, mem_nextSelected]

private theorem buildLevelModel_sat_exists {rule : LossRule} {F : PQCNF V}
    (hvalid : RuleValid rule F) {st : QestoState F} (hinv : QestoInv F st)
    {k : Fin F.prefixBlocks.length} (hq : F.blockQuant k = .exists_)
    {Sprev : ClauseSet V} (hzero : k.val = 0 → Sprev = F.matrix)
    {σ : V → Bool} (hwin : WinExists F (k.val + 1) (nextSelected F k Sprev σ)) :
    (levelFormula rule F k (st.learned k)).Sat (buildLevelModel F k Sprev σ) := by
  rw [sat_levelFormula_exists_iff rule F hq]
  refine ⟨fun C hC => buildLevelModel_sat_selDef hzero σ hC, fun C hC hterm => ?_, fun T hT => ?_⟩
  · simp only [buildLevelModel, decide_eq_false_iff_not]
    intro hmem
    exact not_winExists_of_isTerminalClause hvalid hmem hC hterm hwin
  · by_contra hnot
    push Not at hnot
    have hTsub : T ⊆ nextSelected F k Sprev σ := fun C hCT => by
      have hne := hnot C hCT
      simp only [buildLevelModel] at hne
      cases hdec : decide (C ∈ nextSelected F k Sprev σ)
      · exact absurd hdec hne
      · exact of_decide_eq_true hdec
    exact hinv.learned_exists k hq T hT (winExists_mono hTsub hwin)

private theorem buildLevelModel_sat_forall {rule : LossRule} {F : PQCNF V}
    {st : QestoState F} (hinv : QestoInv F st)
    {k : Fin F.prefixBlocks.length} (hq : F.blockQuant k = .forall_)
    {Sprev : ClauseSet V} (hSprev : Sprev ⊆ F.matrix) (hzero : k.val = 0 → Sprev = F.matrix)
    {σ : V → Bool} (hlose : ¬ WinExists F (k.val + 1) (nextSelected F k Sprev σ)) :
    (levelFormula rule F k (st.learned k)).Sat (buildLevelModel F k Sprev σ) := by
  rw [sat_levelFormula_forall_iff rule F hq]
  refine ⟨fun C hC => buildLevelModel_sat_selDef hzero σ hC, ?_, fun T hT => ?_⟩
  · have hne : (nextSelected F k Sprev σ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hlose (hemp ▸ winExists_empty F (k.val + 1))
    obtain ⟨C, hC⟩ := hne
    exact ⟨C, hSprev (nextSelected_subset F k Sprev σ hC), by simp [buildLevelModel, hC]⟩
  · by_contra hnot
    push Not at hnot
    have hsub : nextSelected F k Sprev σ ⊆ F.matrix \ T := fun C hC => by
      refine Finset.mem_sdiff.mpr ⟨hSprev (nextSelected_subset F k Sprev σ hC), fun hCT => ?_⟩
      have hne := hnot C hCT
      simp [buildLevelModel, hC] at hne
    exact hlose (winExists_mono hsub (hinv.learned_forall k hq T hT))

/-- Existential UNSAT soundness: if $\mathscr{C}_k \land \alpha$ is UNSAT at an existential
level `k = st.qlev`, then $S_c \subseteq S_k$ and $\neg \mathrm{Win}_\exists(k, S_c)$
(and when `k = 0`, $\neg \mathrm{Win}_\exists(0, \phi)$). -/
private theorem exists_unsat_sound {rule : LossRule} {F : PQCNF V}
    (hvalid : RuleValid rule F) {st : QestoState F} (hinv : QestoInv F st)
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))}
    {hlt : st.qlev < F.prefixBlocks.length}
    (hq : F.blockQuant ⟨st.qlev, hlt⟩ = .exists_)
    {conflict : Finset (Literal (LevelVar V (Finset (Literal V))))}
    (hsolve : oracle.solve (levelFormula rule F ⟨st.qlev, hlt⟩ (st.learned ⟨st.qlev, hlt⟩))
      (assumpLits F.matrix (st.sel st.qlev)) = .unsat conflict) :
    let Sc := F.matrix.filter fun C => (.prevSel C, false) ∈ conflict
    Sc ⊆ st.sel st.qlev ∧
    (st.qlev = 0 → ¬ WinExists F 0 F.matrix) ∧
    (st.qlev ≠ 0 → ¬ WinExists F st.qlev Sc) := by
  intro Sc
  let k : Fin F.prefixBlocks.length := ⟨st.qlev, hlt⟩
  have hScsub : Sc ⊆ st.sel st.qlev := by
    intro C hC
    obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hC
    have hα := mem_assumpLits.mp (oracle.conflict_neg_subset hsolve (.prevSel C, false) hmem)
    rcases hα with ⟨D, hDS, hEq⟩ | ⟨D, _, _, hEq⟩
    · cases hEq; exact hDS
    · cases hEq
  refine ⟨hScsub, ?_, ?_⟩
  · intro h0 hwin
    have hwin' : WinExists F k.val F.matrix := by simpa [k, h0] using hwin
    obtain ⟨σ, hσ⟩ := (winExists_exists_iff hq F.matrix).mp hwin'
    have hsat := buildLevelModel_sat_exists hvalid hinv hq (fun _ => rfl) hσ
    have hα : ∀ l ∈ assumpLits F.matrix (st.sel st.qlev),
        buildLevelModel F k F.matrix σ l.1 = l.2 := by
      rw [h0, hinv.sel_zero, sat_assumpLits_iff le_rfl]
      intro C hC
      simp [buildLevelModel, hC]
    exact oracle.unsat_of_solve_eq_unsat hsolve ⟨buildLevelModel F k F.matrix σ, hsat, hα⟩
  · intro hne hwin
    obtain ⟨σ, hσ⟩ := (winExists_exists_iff hq Sc).mp hwin
    have hsat := buildLevelModel_sat_exists hvalid hinv hq (fun h0 => absurd h0 hne) hσ
    obtain ⟨l, hlconf, hlval⟩ :=
      (entailsClause_iff _ _).mp (oracle.conflict_entailed hsolve) _ hsat
    have hα := mem_assumpLits.mp (oracle.conflict_neg_subset hsolve l hlconf)
    rcases hα with ⟨C, hCS, hEq⟩ | ⟨C, hCφ, hnotS, hEq⟩
    · rcases l with ⟨v, b⟩
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, hb⟩ := hEq
      have hb' : b = false := by cases b <;> simp_all
      subst hb'
      have hCφ : C ∈ F.matrix := sel_subset_matrix hinv le_rfl hCS
      have hCSc : C ∈ Sc := Finset.mem_filter.mpr ⟨hCφ, hlconf⟩
      simp [buildLevelModel, hCSc] at hlval
    · rcases l with ⟨v, b⟩
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, hb⟩ := hEq
      have hb' : b = true := by cases b <;> simp_all
      subst hb'
      have hCnotSc : C ∉ Sc := fun h => hnotS (hScsub h)
      simp [buildLevelModel, hCnotSc] at hlval

/-- Universal UNSAT soundness: if $\mathscr{C}_k \land \alpha$ is UNSAT at a universal level
`k = st.qlev`, then $S_c$ is disjoint from $S_k$ and
$\mathrm{Win}_\exists(k, \phi \setminus S_c)$. -/
private theorem forall_unsat_sound {rule : LossRule} {F : PQCNF V}
    {st : QestoState F} (hinv : QestoInv F st)
    {oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))}
    {hlt : st.qlev < F.prefixBlocks.length}
    (hq : F.blockQuant ⟨st.qlev, hlt⟩ = .forall_)
    {conflict : Finset (Literal (LevelVar V (Finset (Literal V))))}
    (hsolve : oracle.solve (levelFormula rule F ⟨st.qlev, hlt⟩ (st.learned ⟨st.qlev, hlt⟩))
      (assumpLits F.matrix (st.sel st.qlev)) = .unsat conflict) :
    let Sc := F.matrix.filter fun C => (.prevSel C, true) ∈ conflict
    (∀ C ∈ Sc, C ∉ st.sel st.qlev) ∧ WinExists F st.qlev (F.matrix \ Sc) := by
  intro Sc
  let k : Fin F.prefixBlocks.length := ⟨st.qlev, hlt⟩
  have hdisj : ∀ C ∈ Sc, C ∉ st.sel st.qlev := by
    intro C hC
    obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hC
    have hα := mem_assumpLits.mp (oracle.conflict_neg_subset hsolve (.prevSel C, true) hmem)
    rcases hα with ⟨D, _, hEq⟩ | ⟨D, _, hnotS, hEq⟩
    · cases hEq
    · cases hEq; exact hnotS
  refine ⟨hdisj, ?_⟩
  by_contra hnotWin
  rw [winExists_forall_iff hq] at hnotWin
  push Not at hnotWin
  obtain ⟨σ, hlose⟩ := hnotWin
  by_cases h0 : st.qlev = 0
  · have hScEmpty : Sc = ∅ := by
      ext C
      simp only [Finset.notMem_empty, iff_false]
      intro hC
      exact hdisj C hC (by rw [h0, hinv.sel_zero]; exact (Finset.mem_filter.mp hC).1)
    have hdiff : F.matrix \ Sc = F.matrix := by simp [hScEmpty]
    rw [hdiff] at hlose
    have hsat := buildLevelModel_sat_forall (rule := rule) hinv hq le_rfl (fun _ => rfl) hlose
    have hα : ∀ l ∈ assumpLits F.matrix (st.sel st.qlev),
        buildLevelModel F k F.matrix σ l.1 = l.2 := by
      rw [h0, hinv.sel_zero, sat_assumpLits_iff le_rfl]
      intro C hC
      simp [buildLevelModel, hC]
    exact oracle.unsat_of_solve_eq_unsat hsolve ⟨buildLevelModel F k F.matrix σ, hsat, hα⟩
  · have hsat := buildLevelModel_sat_forall (rule := rule) hinv hq Finset.sdiff_subset
      (fun h => absurd h h0) hlose
    obtain ⟨l, hlconf, hlval⟩ :=
      (entailsClause_iff _ _).mp (oracle.conflict_entailed hsolve) _ hsat
    have hα := mem_assumpLits.mp (oracle.conflict_neg_subset hsolve l hlconf)
    rcases hα with ⟨C, hCS, hEq⟩ | ⟨C, hCφ, hnotS, hEq⟩
    · rcases l with ⟨v, b⟩
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, hb⟩ := hEq
      have hb' : b = false := by cases b <;> simp_all
      subst hb'
      have hCφ : C ∈ F.matrix := sel_subset_matrix hinv le_rfl hCS
      have hCnotSc : C ∉ Sc := fun h => hdisj C h hCS
      have hCdiff : C ∈ F.matrix \ Sc := Finset.mem_sdiff.mpr ⟨hCφ, hCnotSc⟩
      simp [buildLevelModel, hCdiff] at hlval
    · rcases l with ⟨v, b⟩
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, hb⟩ := hEq
      have hb' : b = true := by cases b <;> simp_all
      subst hb'
      have hCSc : C ∈ Sc := Finset.mem_filter.mpr ⟨hCφ, hlconf⟩
      have hCnotDiff : C ∉ F.matrix \ Sc := fun h => (Finset.mem_sdiff.mp h).2 hCSc
      simp [buildLevelModel, hCnotDiff] at hlval

/-- Existential backjumping soundness (Algorithm 4): if $S_c \subseteq S_r$ loses for
$\exists$ at level $r$ and has no existential literal at any level in $[a, r)$, then $S_c$
already loses for $\exists$ at level $a$. -/
private theorem not_winExists_backjump_exists {F : PQCNF V} {st : QestoState F}
    (hinv : QestoInv F st) {a r : ℕ} (har : a ≤ r) (hr : r ≤ st.qlev)
    {Sc : ClauseSet V} (hScsub : Sc ⊆ st.sel r)
    (hnoEx : ∀ j : Fin F.prefixBlocks.length, a ≤ j.val → j.val < r →
      F.blockQuant j = .exists_ → ∀ C ∈ Sc, ∀ l ∈ C, l.1 ∉ F.blockVars j)
    (hlose : ¬ WinExists F r Sc) : ¬ WinExists F a Sc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le har
  clear har
  induction d generalizing a with
  | zero => simpa using hlose
  | succ m ih =>
    have hstep : a + (m + 1) = (a + 1) + m := by omega
    rw [hstep] at hr hScsub hnoEx hlose
    have hnext : ¬ WinExists F (a + 1) Sc :=
      ih (a := a + 1) hr hScsub (fun j hj1 hj2 => hnoEx j (Nat.le_of_succ_le hj1) hj2) hlose
    have ha_lt_r : a < (a + 1) + m := by omega
    have ha_lt_n : a < F.prefixBlocks.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha_lt_r hr) hinv.qlev_le
    let ja : Fin F.prefixBlocks.length := ⟨a, ha_lt_n⟩
    cases hq : F.blockQuant ja with
    | exists_ =>
      rw [winExists_exists_iff hq]
      rintro ⟨σ, hσ⟩
      have heq : nextSelected F ja Sc σ = Sc := by
        ext C
        simp only [mem_nextSelected]
        exact ⟨And.left, fun hC => ⟨hC, fun l hl hlj =>
          absurd hlj (hnoEx ja le_rfl ha_lt_r hq C hC l hl)⟩⟩
      exact hnext (heq ▸ hσ)
    | forall_ =>
      rw [winExists_forall_iff hq]
      intro hall
      have hSc_ja1 : Sc ⊆ st.sel (a + 1) :=
        hScsub.trans (sel_subset_of_le hinv (Nat.le_add_right (a + 1) m) hr)
      have ha_lt_qlev : a < st.qlev := Nat.lt_of_lt_of_le ha_lt_r hr
      have hstep_ja := hinv.sel_step ja ha_lt_qlev
      have heq : nextSelected F ja Sc (st.assigns ja) = Sc := by
        ext C
        simp only [mem_nextSelected]
        refine ⟨And.left, fun hC => ⟨hC, ?_⟩⟩
        have hC1 : C ∈ st.sel (a + 1) := hSc_ja1 hC
        rw [hstep_ja, mem_nextSelected] at hC1
        exact hC1.2
      exact hnext (heq ▸ hall (st.assigns ja))

/-- Universal backjumping soundness (Algorithm 5): if $\phi \setminus S_c$ is winning for
$\exists$ at level $r$, and every clause in $S \cap S_c$ is satisfied by an existential
literal at some level in $[a, r)$ under `st.assigns`, then $S$ is winning for $\exists$ at
level $a$. -/
private theorem winExists_backjump_forall {F : PQCNF V} {st : QestoState F}
    (hinv : QestoInv F st) {a r : ℕ} (har : a ≤ r) (hr : r ≤ st.qlev)
    {Sc S : ClauseSet V} (hSsub : S ⊆ F.matrix)
    (hwin : WinExists F r (F.matrix \ Sc))
    (hsatEx : ∀ C ∈ S, C ∈ Sc → ∃ j : Fin F.prefixBlocks.length,
      a ≤ j.val ∧ j.val < r ∧ F.blockQuant j = .exists_ ∧
      ∃ l ∈ C, l.1 ∈ F.blockVars j ∧ st.assigns j l.1 = l.2) :
    WinExists F a S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le har
  clear har
  induction d generalizing a S with
  | zero =>
    have hsub : S ⊆ F.matrix \ Sc := fun C hCS => by
      refine Finset.mem_sdiff.mpr ⟨hSsub hCS, fun hCSc => ?_⟩
      obtain ⟨j, hj1, hj2, _⟩ := hsatEx C hCS hCSc
      omega
    exact winExists_mono hsub (by simpa using hwin)
  | succ m ih =>
    have hstep : a + (m + 1) = (a + 1) + m := by omega
    rw [hstep] at hr hwin hsatEx
    have ha_lt_r : a < (a + 1) + m := by omega
    have ha_lt_n : a < F.prefixBlocks.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha_lt_r hr) hinv.qlev_le
    let ja : Fin F.prefixBlocks.length := ⟨a, ha_lt_n⟩
    cases hq : F.blockQuant ja with
    | exists_ =>
      rw [winExists_exists_iff hq]
      refine ⟨st.assigns ja,
        ih (a := a + 1) (S := nextSelected F ja S (st.assigns ja))
          ((nextSelected_subset F ja S _).trans hSsub) hr hwin ?_⟩
      intro C hCnext hCSc
      obtain ⟨hCS, hnoja⟩ := mem_nextSelected.mp hCnext
      obtain ⟨j, hja, hjr, hqj, l, hlC, hlj, hval⟩ := hsatEx C hCS hCSc
      have hne : j.val ≠ a := by
        intro heq
        have hjEq : j = ja := Fin.ext heq
        subst hjEq
        exact hnoja l hlC hlj hval
      exact ⟨j, by omega, hjr, hqj, l, hlC, hlj, hval⟩
    | forall_ =>
      rw [winExists_forall_iff hq]
      intro σ
      refine ih (a := a + 1) (S := nextSelected F ja S σ)
        ((nextSelected_subset F ja S σ).trans hSsub) hr hwin ?_
      intro C hCnext hCSc
      have hCS : C ∈ S := nextSelected_subset F ja S σ hCnext
      obtain ⟨j, hja, hjr, hqj, l, hlC, hlj, hval⟩ := hsatEx C hCS hCSc
      have hne : j.val ≠ a := by
        intro heq
        have hjEq : j = ja := Fin.ext heq
        rw [hjEq, hq] at hqj
        exact Quantifier.noConfusion hqj
      exact ⟨j, by omega, hjr, hqj, l, hlC, hlj, hval⟩

/-- One-step soundness, invariant preservation, and strict termination measure decrease for
Algorithm 2 (`algorithm:qbf`, `main.tex:471-496`). -/
theorem qestoStep_sound_and_decreases {rule : LossRule} {mode : UnivBacktrackMode}
    {F : PQCNF V} (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V))))
    {st : QestoState F} (hinv : QestoInv F st) :
    match qestoStep rule mode F oracle st with
    | .done res => res = true ↔ WinExists F 0 F.matrix
    | .next st' => QestoInv F st' ∧ qestoMeasure F st' < qestoMeasure F st := by
  by_cases hlt : st.qlev < F.prefixBlocks.length
  · let k : Fin F.prefixBlocks.length := ⟨st.qlev, hlt⟩
    cases hsolve : oracle.solve (levelFormula rule F k (st.learned k))
        (assumpLits F.matrix (st.sel st.qlev)) with
    | sat μ =>
      rw [qestoStep_lt_sat hlt hsolve]
      obtain ⟨hμψ, hμα⟩ := oracle.sound_sat hsolve
      have hαeq := (sat_assumpLits_iff (sel_subset_matrix hinv le_rfl) μ).mp hμα
      let Snext := F.matrix.filter fun C => μ (.currSel C) = true
      have hSnext_eq : Snext = nextSelected F k (st.sel st.qlev) (fun v => μ (.block v)) := by
        have hselDef : ∀ C ∈ F.matrix, (selDefClauses F k C).Sat μ := by
          cases hqk : F.blockQuant k with
          | exists_ => exact ((sat_levelFormula_exists_iff rule F hqk _ _).mp hμψ).1
          | forall_ => exact ((sat_levelFormula_forall_iff rule F hqk _ _).mp hμψ).1
        ext C
        simp only [Snext, mem_nextSelected, Finset.mem_filter]
        by_cases h0 : st.qlev = 0
        · have hsel0 : st.sel st.qlev = F.matrix := by rw [h0, hinv.sel_zero]
          rw [hsel0]
          refine and_congr_right fun hC => ?_
          exact (sat_selDefClauses_zero_iff F h0 C μ).mp (hselDef C hC)
        · constructor
          · rintro ⟨hC, hcurr⟩
            have hdef := ((sat_selDefClauses_pos_iff F h0 C μ).mp (hselDef C hC)).mp hcurr
            have hprev : C ∈ st.sel st.qlev := by
              have := hαeq C hC
              rw [hdef.1] at this
              exact of_decide_eq_true this.symm
            exact ⟨hprev, hdef.2⟩
          · rintro ⟨hprev, hall⟩
            have hC : C ∈ F.matrix := sel_subset_matrix hinv le_rfl hprev
            refine ⟨hC, ((sat_selDefClauses_pos_iff F h0 C μ).mp (hselDef C hC)).mpr ⟨?_, hall⟩⟩
            simpa [hprev] using hαeq C hC
      refine ⟨?_, qestoMeasure_advance_lt hlt _ _⟩
      refine {
        qlev_le := hlt
        learned_sub := hinv.learned_sub
        learned_exists := hinv.learned_exists
        learned_forall := hinv.learned_forall
        sel_zero := by simp [Function.update, hinv.sel_zero]
        sel_step := fun j hj => by
          dsimp only at hj ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
          · have hne1 : j.val + 1 ≠ st.qlev + 1 := by omega
            have hne2 : j.val ≠ st.qlev + 1 := by omega
            have hne3 : j ≠ ⟨st.qlev, hlt⟩ := fun h => by
              have : j.val = st.qlev := congrArg Fin.val h
              omega
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne hne3]
            exact hinv.sel_step j hlt'
          · have hjk : j = ⟨st.qlev, hlt⟩ := Fin.ext heq
            subst hjk
            have hne : st.qlev ≠ st.qlev + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
            rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
            exact hSnext_eq
        sel_sat_learned := fun j hj => by
          dsimp only at hj ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
          · have hne1 : j.val + 1 ≠ st.qlev + 1 := by omega
            rw [Function.update_of_ne hne1]
            exact hinv.sel_sat_learned j hlt'
          · have hjk : j = ⟨st.qlev, hlt⟩ := Fin.ext heq
            subst hjk
            rw [Function.update_self]
            constructor
            · intro hqe T hT
              obtain ⟨C, hCT, hfalse⟩ := ((sat_levelFormula_exists_iff rule F hqe _ _).mp hμψ).2.2
                T hT
              exact ⟨C, hCT, fun hmem => by
                have htrue := (Finset.mem_filter.mp hmem).2
                rw [hfalse] at htrue
                exact Bool.noConfusion htrue⟩
            · intro hqf T hT
              obtain ⟨C, hCT, htrue⟩ := ((sat_levelFormula_forall_iff rule F hqf _ _).mp hμψ).2.2
                T hT
              exact ⟨C, hCT, Finset.mem_filter.mpr ⟨hinv.learned_sub k T hT hCT, htrue⟩⟩
        sel_end_empty := fun heq => by
          dsimp only at heq ⊢
          rw [Function.update_self]
          have hlast_q : F.blockQuant k = .exists_ := by
            obtain ⟨hne, hqLast⟩ := (PQCNF.endsWithExists_iff F).mp hend
            rw [PQCNF.blockQuant_eq]
            have hidx : k.val = F.prefixBlocks.length - 1 := by simp only [k]; omega
            have hget : F.prefixBlocks[k.val] = F.prefixBlocks.getLast hne := by
              rw [List.getLast_eq_getElem]
              congr 1
            simpa [hget] using hqLast
          have hterm_all : ∀ C ∈ F.matrix, isTerminalClause rule F k C := by
            intro C _
            cases rule with
            | exactNoLaterLit =>
              rw [isTerminalClause_exactNoLaterLit_iff]
              intro j hj; simp only [k] at hj; omega
            | noLaterExistLit =>
              rw [isTerminalClause_noLaterExistLit_iff]
              intro j hj; simp only [k] at hj; omega
          have hfalse_all := ((sat_levelFormula_exists_iff rule F hlast_q _ _).mp hμψ).2.1
          ext C
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hC htrue
          exact Bool.noConfusion ((hfalse_all C hC (hterm_all C hC)).symm.trans htrue)
      }
    | unsat conflict =>
      cases hq : F.blockQuant k with
      | exists_ =>
        rw [qestoStep_lt_unsat_exists hlt hq hsolve]
        obtain ⟨hScsub, hzero, hpos⟩ := exists_unsat_sound hvalid hinv hq hsolve
        set Sc := F.matrix.filter fun C => (.prevSel C, false) ∈ conflict
        cases han : analyzeExists F st.qlev conflict with
        | none =>
          simp only [Bool.false_eq_true, false_iff]
          by_cases h0 : st.qlev = 0
          · exact hzero h0
          · have hnoEx := analyzeExists_eq_none han
            have hlose0 : ¬ WinExists F 0 Sc :=
              not_winExists_backjump_exists hinv (Nat.zero_le _) le_rfl hScsub
                (fun j _ hjr hqj => hnoEx j hjr hqj) (hpos h0)
            exact fun hwin => hlose0 (winExists_mono (Finset.filter_subset _ F.matrix) hwin)
        | some p =>
          rcases p with ⟨b, Sc'⟩
          obtain ⟨rfl, hbr, hqb, hnoEx⟩ := analyzeExists_eq_some han
          have hne0 : st.qlev ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le b.val) hbr)
          have hlose_b1 : ¬ WinExists F (b.val + 1) Sc :=
            not_winExists_backjump_exists hinv hbr le_rfl hScsub
              (fun j hbj hjr hqj => hnoEx j hbj hjr hqj) (hpos hne0)
          have hSc_b1 : Sc ⊆ st.sel (b.val + 1) :=
            hScsub.trans (sel_subset_of_le hinv hbr le_rfl)
          have hnotMem : Sc ∉ st.learned b := by
            intro hmem
            obtain ⟨C, hCSc, hnotSel⟩ := (hinv.sel_sat_learned b hbr).1 hqb Sc hmem
            exact hnotSel (hSc_b1 hCSc)
          have hnewCard : (insert Sc (st.learned b)).card ≤ 2 ^ F.matrix.card := by
            have hsub : insert Sc (st.learned b) ⊆ F.matrix.powerset := by
              intro T hT
              rcases Finset.mem_insert.mp hT with rfl | hTold
              · exact Finset.mem_powerset.mpr (Finset.filter_subset _ F.matrix)
              · exact Finset.mem_powerset.mpr (hinv.learned_sub b T hTold)
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])
          refine ⟨?_, qestoMeasure_backtrack_lt hnotMem hnewCard⟩
          refine {
            qlev_le := Nat.le_of_lt b.isLt
            learned_sub := fun j T hT => by
              dsimp only at hT
              by_cases hjb : j = b
              · subst hjb
                rw [Function.update_self] at hT
                rcases Finset.mem_insert.mp hT with rfl | hTold
                · exact Finset.filter_subset _ F.matrix
                · exact hinv.learned_sub j T hTold
              · rw [Function.update_of_ne hjb] at hT
                exact hinv.learned_sub j T hT
            learned_exists := fun j hqj T hT => by
              dsimp only at hT
              by_cases hjb : j = b
              · subst hjb
                rw [Function.update_self] at hT
                rcases Finset.mem_insert.mp hT with rfl | hTold
                · exact hlose_b1
                · exact hinv.learned_exists j hqj T hTold
              · rw [Function.update_of_ne hjb] at hT
                exact hinv.learned_exists j hqj T hT
            learned_forall := fun j hqj T hT => by
              dsimp only at hT
              have hjb : j ≠ b := fun h => by
                rw [h, hqb] at hqj
                exact Quantifier.noConfusion hqj
              rw [Function.update_of_ne hjb] at hT
              exact hinv.learned_forall j hqj T hT
            sel_zero := hinv.sel_zero
            sel_step := fun j hj => hinv.sel_step j (Nat.lt_trans hj hbr)
            sel_sat_learned := fun j hj => by
              dsimp only at hj ⊢
              have hjb : j ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hj
              rw [Function.update_of_ne hjb]
              exact hinv.sel_sat_learned j (Nat.lt_trans hj hbr)
            sel_end_empty := fun heq => absurd heq (Nat.ne_of_lt b.isLt)
          }
      | forall_ =>
        rw [qestoStep_lt_unsat_forall hlt hq hsolve]
        obtain ⟨hScdisj, hwinSc⟩ := forall_unsat_sound hinv hq hsolve
        set Sc := F.matrix.filter fun C => (.prevSel C, true) ∈ conflict
        have hScφ : Sc ⊆ F.matrix := Finset.filter_subset _ F.matrix
        cases han : analyzeUniversal mode F st.qlev st.sel st.assigns Sc with
        | none =>
          simp only [true_iff]
          have hallEx := analyzeUniversal_eq_none hinv.qlev_le hinv.sel_zero hinv.sel_step
            hScφ hScdisj han
          exact winExists_backjump_forall hinv (Nat.zero_le _) le_rfl le_rfl hwinSc
            fun C _ hCSc => by
              obtain ⟨j, hjr, hqj, l, hlC, hlj, hval⟩ :=
                (satByExistsBefore_iff F st.qlev st.assigns C).mp (hallEx C hCSc)
              exact ⟨j, Nat.zero_le _, hjr, hqj, l, hlC, hlj, hval⟩
        | some p =>
          rcases p with ⟨b, CL⟩
          obtain ⟨hbr, hqb, hCLSc, hRsat, hCLnotSel⟩ :=
            analyzeUniversal_eq_some hinv.qlev_le hinv.sel_zero hinv.sel_step hScφ hScdisj han
          have hCLφ : CL ⊆ F.matrix := hCLSc.trans hScφ
          have hwin_b1 : WinExists F (b.val + 1) (F.matrix \ CL) :=
            winExists_backjump_forall hinv hbr le_rfl Finset.sdiff_subset hwinSc fun C hC hCSc => by
              exact hRsat C hCSc (Finset.mem_sdiff.mp hC).2
          have hnotMem : CL ∉ st.learned b := by
            intro hmem
            obtain ⟨C, hCCL, hCSel⟩ := (hinv.sel_sat_learned b hbr).2 hqb CL hmem
            exact hCLnotSel C hCCL hCSel
          have hnewCard : (insert CL (st.learned b)).card ≤ 2 ^ F.matrix.card := by
            have hsub : insert CL (st.learned b) ⊆ F.matrix.powerset := by
              intro T hT
              rcases Finset.mem_insert.mp hT with rfl | hTold
              · exact Finset.mem_powerset.mpr hCLφ
              · exact Finset.mem_powerset.mpr (hinv.learned_sub b T hTold)
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])
          refine ⟨?_, qestoMeasure_backtrack_lt hnotMem hnewCard⟩
          refine {
            qlev_le := Nat.le_of_lt b.isLt
            learned_sub := fun j T hT => by
              dsimp only at hT
              by_cases hjb : j = b
              · subst hjb
                rw [Function.update_self] at hT
                rcases Finset.mem_insert.mp hT with rfl | hTold
                · exact hCLφ
                · exact hinv.learned_sub j T hTold
              · rw [Function.update_of_ne hjb] at hT
                exact hinv.learned_sub j T hT
            learned_exists := fun j hqj T hT => by
              dsimp only at hT
              have hjb : j ≠ b := fun h => by
                rw [h, hqb] at hqj
                exact Quantifier.noConfusion hqj
              rw [Function.update_of_ne hjb] at hT
              exact hinv.learned_exists j hqj T hT
            learned_forall := fun j hqj T hT => by
              dsimp only at hT
              by_cases hjb : j = b
              · subst hjb
                rw [Function.update_self] at hT
                rcases Finset.mem_insert.mp hT with rfl | hTold
                · exact hwin_b1
                · exact hinv.learned_forall j hqj T hTold
              · rw [Function.update_of_ne hjb] at hT
                exact hinv.learned_forall j hqj T hT
            sel_zero := hinv.sel_zero
            sel_step := fun j hj => hinv.sel_step j (Nat.lt_trans hj hbr)
            sel_sat_learned := fun j hj => by
              dsimp only at hj ⊢
              have hjb : j ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hj
              rw [Function.update_of_ne hjb]
              exact hinv.sel_sat_learned j (Nat.lt_trans hj hbr)
            sel_end_empty := fun heq => absurd heq (Nat.ne_of_lt b.isLt)
          }
  · -- `st.qlev = F.prefixBlocks.length` (paper's `qlev = n + 1`, lines 476-478)
    rw [qestoStep_ge hlt]
    have hqn : st.qlev = F.prefixBlocks.length := Nat.le_antisymm hinv.qlev_le (Nat.not_lt.mp hlt)
    have hdisj : ∀ C ∈ F.matrix, C ∉ st.sel st.qlev := by
      intro C _
      rw [hinv.sel_end_empty hqn]
      exact Finset.notMem_empty C
    have hwinN : WinExists F st.qlev (F.matrix \ F.matrix) := by
      rw [Finset.sdiff_self]
      exact winExists_empty F st.qlev
    cases han : analyzeUniversal mode F st.qlev st.sel st.assigns F.matrix with
    | none =>
      simp only [true_iff]
      have hallEx := analyzeUniversal_eq_none hinv.qlev_le hinv.sel_zero hinv.sel_step
        le_rfl hdisj han
      exact winExists_backjump_forall hinv (Nat.zero_le _) le_rfl le_rfl hwinN
        fun C hC _ => by
          obtain ⟨j, hjr, hqj, l, hlC, hlj, hval⟩ :=
            (satByExistsBefore_iff F st.qlev st.assigns C).mp (hallEx C hC)
          exact ⟨j, Nat.zero_le _, hjr, hqj, l, hlC, hlj, hval⟩
    | some p =>
      rcases p with ⟨b, CL⟩
      obtain ⟨hbr, hqb, hCLφ, hRsat, hCLnotSel⟩ :=
        analyzeUniversal_eq_some hinv.qlev_le hinv.sel_zero hinv.sel_step le_rfl hdisj han
      have hwin_b1 : WinExists F (b.val + 1) (F.matrix \ CL) :=
        winExists_backjump_forall hinv hbr le_rfl Finset.sdiff_subset hwinN fun C hC hCφ =>
          hRsat C hCφ (Finset.mem_sdiff.mp hC).2
      have hnotMem : CL ∉ st.learned b := by
        intro hmem
        obtain ⟨C, hCCL, hCSel⟩ := (hinv.sel_sat_learned b hbr).2 hqb CL hmem
        exact hCLnotSel C hCCL hCSel
      have hnewCard : (insert CL (st.learned b)).card ≤ 2 ^ F.matrix.card := by
        have hsub : insert CL (st.learned b) ⊆ F.matrix.powerset := by
          intro T hT
          rcases Finset.mem_insert.mp hT with rfl | hTold
          · exact Finset.mem_powerset.mpr hCLφ
          · exact Finset.mem_powerset.mpr (hinv.learned_sub b T hTold)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])
      refine ⟨?_, qestoMeasure_backtrack_lt hnotMem hnewCard⟩
      refine {
        qlev_le := Nat.le_of_lt b.isLt
        learned_sub := fun j T hT => by
          dsimp only at hT
          by_cases hjb : j = b
          · subst hjb
            rw [Function.update_self] at hT
            rcases Finset.mem_insert.mp hT with rfl | hTold
            · exact hCLφ
            · exact hinv.learned_sub j T hTold
          · rw [Function.update_of_ne hjb] at hT
            exact hinv.learned_sub j T hT
        learned_exists := fun j hqj T hT => by
          dsimp only at hT
          have hjb : j ≠ b := fun h => by
            rw [h, hqb] at hqj
            exact Quantifier.noConfusion hqj
          rw [Function.update_of_ne hjb] at hT
          exact hinv.learned_exists j hqj T hT
        learned_forall := fun j hqj T hT => by
          dsimp only at hT
          by_cases hjb : j = b
          · subst hjb
            rw [Function.update_self] at hT
            rcases Finset.mem_insert.mp hT with rfl | hTold
            · exact hwin_b1
            · exact hinv.learned_forall j hqj T hTold
          · rw [Function.update_of_ne hjb] at hT
            exact hinv.learned_forall j hqj T hT
        sel_zero := hinv.sel_zero
        sel_step := fun j hj => hinv.sel_step j (Nat.lt_trans hj hbr)
        sel_sat_learned := fun j hj => by
          dsimp only at hj ⊢
          have hjb : j ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hj
          rw [Function.update_of_ne hjb]
          exact hinv.sel_sat_learned j (Nat.lt_trans hj hbr)
        sel_end_empty := fun heq => absurd heq (Nat.ne_of_lt b.isLt)
      }

/-- Terminating recursive execution of Algorithm 2 (`algorithm:qbf`, `main.tex:471-496`),
defined by well-founded recursion on `qestoMeasure F st`. -/
def qestoRun (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V))))
    (st : QestoState F) (hinv : QestoInv F st) : Bool :=
  match h : qestoStep rule mode F oracle st with
  | .done res => res
  | .next st' =>
    have hstep := qestoStep_sound_and_decreases (rule := rule) (mode := mode)
      hvalid hend oracle hinv
    have hpair : QestoInv F st' ∧ qestoMeasure F st' < qestoMeasure F st := by
      simpa [h] using hstep
    qestoRun rule mode F hvalid hend oracle st' hpair.1
termination_by qestoMeasure F st

/-- Iteration counter for `qestoRun`. -/
def qestoStepsAux (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V))))
    (st : QestoState F) (hinv : QestoInv F st) : ℕ :=
  match h : qestoStep rule mode F oracle st with
  | .done _ => 1
  | .next st' =>
    have hstep := qestoStep_sound_and_decreases (rule := rule) (mode := mode)
      hvalid hend oracle hinv
    have hpair : QestoInv F st' ∧ qestoMeasure F st' < qestoMeasure F st := by
      simpa [h] using hstep
    1 + qestoStepsAux rule mode F hvalid hend oracle st' hpair.1
termination_by qestoMeasure F st

/-- Algorithm 2 (**Qesto**, `algorithm:qbf`, `main.tex:471-496`): solves any well-formed
closed PQCNF (validated for `rule`) using an arbitrary assumption-based SAT oracle. -/
def qesto (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) : Bool :=
  qestoRun rule mode F hvalid hend oracle (qestoInit F) (qestoInv_init hend)

/-- Total number of `while`-loop iterations performed by `qesto`. -/
def qestoSteps (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) : ℕ :=
  qestoStepsAux rule mode F hvalid hend oracle (qestoInit F) (qestoInv_init hend)

private theorem qestoRun_eq_true_iff (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V))))
    (st : QestoState F) (hinv : QestoInv F st) :
    qestoRun rule mode F hvalid hend oracle st hinv = true ↔ WinExists F 0 F.matrix := by
  fun_induction qestoRun rule mode F hvalid hend oracle st hinv with
  | case1 st hinv res h =>
    have hstep := qestoStep_sound_and_decreases (rule := rule) (mode := mode)
      hvalid hend oracle hinv
    simpa [h] using hstep
  | case2 st hinv st' h hstep hpair ih =>
    exact ih

private theorem qestoStepsAux_le (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V))))
    (st : QestoState F) (hinv : QestoInv F st) :
    qestoStepsAux rule mode F hvalid hend oracle st hinv ≤ qestoMeasure F st + 1 := by
  fun_induction qestoStepsAux rule mode F hvalid hend oracle st hinv with
  | case1 st hinv res h => omega
  | case2 st hinv st' h hstep hpair ih =>
    have hlt : qestoMeasure F st' < qestoMeasure F st := hpair.2
    omega

/-- Explicit finite termination bound for Qesto (`algorithm:qbf`, `main.tex:471-496`):
at most $(n + 2) \cdot n \cdot 2^{|\phi|} + n + 1$ iterations of the main loop. -/
theorem qestoSteps_le (rule : LossRule) (mode : UnivBacktrackMode) (F : PQCNF V)
    (hvalid : RuleValid rule F) (hend : F.EndsWithExists)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) :
    qestoSteps rule mode F hvalid hend oracle ≤
      (F.prefixBlocks.length + 2) * (F.prefixBlocks.length * 2 ^ F.matrix.card) +
        F.prefixBlocks.length + 1 :=
  (qestoStepsAux_le rule mode F hvalid hend oracle (qestoInit F) (qestoInv_init hend)).trans
    (Nat.add_le_add_right (qestoMeasure_init_le F) 1)

/-- Main Theorem 1 (prose rule 2, `main.tex:448-450` + Algorithms 2–5): for every well-formed
closed PQCNF (allowing arbitrary clauses, even tautological ones), both universal backtrack
modes (`main.tex:610`, `main.tex:629-630`), and every assumption-based SAT oracle, Qesto
terminates and returns `true` iff `F.IsTrue`. -/
theorem qesto_exact_eq_true_iff (mode : UnivBacktrackMode) {F : PQCNF V} (hwf : F.WellFormed)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) :
    qesto .exactNoLaterLit mode F trivial hwf.endsWithExists oracle = true ↔ F.IsTrue := by
  unfold qesto
  exact (qestoRun_eq_true_iff .exactNoLaterLit mode F trivial hwf.endsWithExists oracle
    (qestoInit F) (qestoInv_init hwf.endsWithExists)).trans
    (isTrue_iff_winExists_zero hwf.closed hwf.disjointBlocks).symm

/-- Main Theorem 2 (repaired Algorithm 3 universal-reduction rule, `main.tex:509-510` with
$\neg s_C^k$, + Algorithms 2, 4, 5): for every well-formed non-tautological closed PQCNF,
both universal backtrack modes, and every assumption-based SAT oracle, Qesto terminates and
returns `true` iff `F.IsTrue`. -/
theorem qesto_eq_true_iff (mode : UnivBacktrackMode) {F : PQCNF V} (hwf : F.WellFormed)
    (hnt : NoTautology F.matrix)
    (oracle : AssumpSatOracle (LevelVar V (Finset (Literal V)))) :
    qesto .noLaterExistLit mode F hnt hwf.endsWithExists oracle = true ↔ F.IsTrue := by
  unfold qesto
  exact (qestoRun_eq_true_iff .noLaterExistLit mode F hnt hwf.endsWithExists oracle
    (qestoInit F) (qestoInv_init hwf.endsWithExists)).trans
    (isTrue_iff_winExists_zero hwf.closed hwf.disjointBlocks).symm

end QestoInvariants

section CounterexamplesAndWitnesses

/-- The paper's own closed non-tautological 2-level formula (`main.tex:280`):
$\forall u \exists e.\, \{(u \lor e), (\neg u \lor \neg e)\}$. -/
def literalBugFormula : PQCNF (Fin 2) where
  prefixBlocks := [⟨.forall_, {0}⟩, ⟨.exists_, {1}⟩]
  matrix := { {(0, true), (1, true)}, {(0, false), (1, false)} }

/-- `literalBugFormula` satisfies all standing well-formedness hypotheses, has no tautological
clauses, and is semantically `true` (joint non-vacuity witness). -/
theorem literalBugFormula_wellFormed_and_true :
    literalBugFormula.WellFormed ∧ NoTautology literalBugFormula.matrix ∧
      literalBugFormula.IsTrue := by
  have hclosed : literalBugFormula.Closed := by
    rw [PQCNF.closed_iff]
    intro v _
    rw [PQCNF.mem_prefixVars]
    fin_cases v
    · exact ⟨⟨.forall_, {0}⟩, List.mem_cons_self, by decide⟩
    · exact ⟨⟨.exists_, {1}⟩, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
  have hdisj : literalBugFormula.DisjointBlocks := by
    rw [PQCNF.disjointBlocks_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [literalBugFormula]
  have hend : literalBugFormula.EndsWithExists :=
    (PQCNF.endsWithExists_iff _).mpr ⟨by decide, by decide⟩
  have hnt : NoTautology literalBugFormula.matrix := by decide
  have htrue : literalBugFormula.IsTrue := by
    rw [PQCNF.isTrue_iff_evalBlocks]
    simp only [literalBugFormula, PQCNF.evalBlocks_cons_forall, PQCNF.evalBlocks_cons_exists,
      PQCNF.evalBlocks_nil]
    intro τ _
    refine ⟨fun v => if v = 0 then τ 0 else !τ 0, fun v hv => ?_, fun C hC => ?_⟩
    · have hv0 : v = 0 := by fin_cases v <;> simp_all
      simp [hv0]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · cases hτ : τ 0
        · exact ⟨(1, true), by decide, by simp⟩
        · exact ⟨(0, true), by decide, by simp⟩
      · cases hτ : τ 0
        · exact ⟨(0, false), by decide, by simp⟩
        · exact ⟨(1, false), by decide, by simp⟩
  exact ⟨⟨hclosed, hdisj, hend⟩, hnt, htrue⟩

/-- **Case-1 Disproof of literal Algorithm 3 line 510 (`main.tex:510`)**:
Algorithm 3 (`algorithm:initialization`, `main.tex:510`) prints $\mathscr{C}_k \gets
\mathscr{C}_k \land s_C^k$ (omitting $\neg$) instead of $\neg s_C^k$ (compare prose rule 2
at `main.tex:448-450`). On the paper's own closed, disjoint-block, non-tautological, true
PQCNF $\forall u \exists e.\, \{(u \lor e), (\neg u \lor \neg e)\}$, for **every** valid
`AssumpSatOracle` and **every** `UnivBacktrackMode`, running 2 steps of `qestoStepLiteral`
from `qestoInit` terminates immediately with `.done false`. -/
theorem initConditionLiteral_unsound_counterexample (mode : UnivBacktrackMode)
    (oracle : AssumpSatOracle (LevelVar (Fin 2) (Finset (Literal (Fin 2))))) :
    ∃ st₁ : QestoState literalBugFormula,
      qestoStepLiteral mode literalBugFormula oracle (qestoInit literalBugFormula) = .next st₁ ∧
      qestoStepLiteral mode literalBugFormula oracle st₁ = .done false := by
  let F := literalBugFormula
  let C₁ : Finset (Literal (Fin 2)) := {(0, true), (1, true)}
  let C₂ : Finset (Literal (Fin 2)) := {(0, false), (1, false)}
  have hlt0 : (qestoInit F).qlev < F.prefixBlocks.length := by rw [qestoInit_qlev]; decide
  let k0 : Fin F.prefixBlocks.length := ⟨0, by decide⟩
  let k1 : Fin F.prefixBlocks.length := ⟨1, by decide⟩
  have hq0 : F.blockQuant k0 = .forall_ := by rw [PQCNF.blockQuant_eq]; decide
  have hq1 : F.blockQuant k1 = .exists_ := by rw [PQCNF.blockQuant_eq]; decide
  have hstep0 := qestoStepLiteral_lt (mode := mode) (F := F) (oracle := oracle)
    (st := qestoInit F) hlt0
  -- Level 0 is satisfiable (e.g. u = false selects C₁, deselects C₂).
  have hsat0 : ∃ τ, (initConditionLiteral F k0 ∪
      ((qestoInit F).learned k0).image (learnedClause (F.blockQuant k0))).Sat τ ∧
      ∀ l ∈ assumpLits F.matrix ((qestoInit F).sel 0), τ l.1 = l.2 := by
    let τ : LevelVar (Fin 2) (Finset (Literal (Fin 2))) → Bool := fun w =>
      match w with
      | .block _ => false
      | .prevSel _ => true
      | .currSel C => decide (C = C₁)
    refine ⟨τ, ?_, ?_⟩
    · rw [qestoInit_learned, Finset.image_empty, Finset.union_empty,
        sat_initConditionLiteral_forall_iff F hq0]
      refine ⟨fun C hC => ?_, ⟨C₁, by decide, by simp [τ]⟩⟩
      rw [sat_selDefClauses_zero_iff F rfl]
      simp only [F, literalBugFormula, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · simp only [τ, C₁, decide_true, true_iff]
        intro l hl hblk
        have hl0 : l.1 = 0 := by
          rw [PQCNF.blockVars_eq] at hblk
          exact Finset.mem_singleton.mp hblk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · simp
        · simp at hl0
      · have hne : ({(0, false), (1, false)} : Finset (Literal (Fin 2))) ≠ C₁ := by decide
        simp only [τ, hne, decide_false, Bool.false_eq_true, false_iff, not_forall,
          Classical.not_not]
        exact ⟨(0, false), by decide, by rw [PQCNF.blockVars_eq]; decide, rfl⟩
    · rw [qestoInit_sel, sat_assumpLits_iff le_rfl]
      intro C hC
      simp [τ, hC]
  cases h0 : oracle.solve (initConditionLiteral F k0 ∪
      ((qestoInit F).learned k0).image (learnedClause (F.blockQuant k0)))
      (assumpLits F.matrix ((qestoInit F).sel 0)) with
  | unsat c =>
    exact absurd hsat0 (oracle.unsat_of_solve_eq_unsat h0)
  | sat μ =>
    have hst1_eq : qestoStepLiteral mode F oracle (qestoInit F) = .next {
        qlev := 1
        learned := (qestoInit F).learned
        sel := Function.update (qestoInit F).sel 1
          (F.matrix.filter fun C => μ (.currSel C) = true)
        assigns := Function.update (qestoInit F).assigns k0 (fun v => μ (.block v))
      } := by
      simpa [k0, qestoInit_qlev, h0] using hstep0
    let st₁ : QestoState F := {
      qlev := 1
      learned := (qestoInit F).learned
      sel := Function.update (qestoInit F).sel 1 (F.matrix.filter fun C => μ (.currSel C) = true)
      assigns := Function.update (qestoInit F).assigns k0 (fun v => μ (.block v))
    }
    refine ⟨st₁, hst1_eq, ?_⟩
    -- At level 0, `μ` cannot select BOTH `C₁` and `C₂` (one contains `u`, the other `¬ u`).
    have hμsat := (oracle.sound_sat h0).1
    rw [qestoInit_learned, Finset.image_empty, Finset.union_empty] at hμsat
    have hμ0 : ∀ C ∈ F.matrix, (selDefClauses F k0 C).Sat μ :=
      ((sat_initConditionLiteral_forall_iff F hq0 μ).mp hμsat).1
    have hnotBoth : ¬ (C₁ ∈ st₁.sel 1 ∧ C₂ ∈ st₁.sel 1) := by
      rintro ⟨h1, h2⟩
      simp only [st₁, Function.update_self, Finset.mem_filter] at h1 h2
      have hd1 := ((sat_selDefClauses_zero_iff F rfl C₁ μ).mp (hμ0 C₁ (by decide))).mp h1.2
      have hd2 := ((sat_selDefClauses_zero_iff F rfl C₂ μ).mp (hμ0 C₂ (by decide))).mp h2.2
      have hu1 := hd1 (0, true) (by decide) (by rw [PQCNF.blockVars_eq]; decide)
      have hu2 := hd2 (0, false) (by decide) (by rw [PQCNF.blockVars_eq]; decide)
      cases hu : μ (.block 0) <;> simp_all
    -- Therefore level 1 with literal `initConditionLiteral` (`s_C^1 = true` for all `C`) is UNSAT!
    have hlt1 : st₁.qlev < F.prefixBlocks.length := by
      change 1 < 2; omega
    have hstep1 := qestoStepLiteral_lt (mode := mode) (F := F) (oracle := oracle)
      (st := st₁) hlt1
    have hunsat1 : ¬ ∃ τ, (initConditionLiteral F k1 ∪
        (st₁.learned k1).image (learnedClause (F.blockQuant k1))).Sat τ ∧
        ∀ l ∈ assumpLits F.matrix (st₁.sel 1), τ l.1 = l.2 := by
      rintro ⟨τ, hτψ, hτα⟩
      have hselSub : st₁.sel 1 ⊆ F.matrix := by
        simp only [st₁, Function.update_self]
        exact Finset.filter_subset _ _
      have hαeq := (sat_assumpLits_iff hselSub τ).mp hτα
      have hτinit : (initConditionLiteral F k1).Sat τ :=
        (ClauseSet.sat_union_iff.mp hτψ).1
      obtain ⟨hdefs, hpos⟩ := (sat_initConditionLiteral_exists_iff F hq1 τ).mp hτinit
      have ht1 : isTerminalClause .noLaterExistLit F k1 C₁ := by
        rw [isTerminalClause_noLaterExistLit_iff]
        intro j hj; have : j.val < 2 := j.isLt; simp only [k1] at hj; omega
      have ht2 : isTerminalClause .noLaterExistLit F k1 C₂ := by
        rw [isTerminalClause_noLaterExistLit_iff]
        intro j hj; have : j.val < 2 := j.isLt; simp only [k1] at hj; omega
      have hc1 := hpos C₁ (by decide) ht1
      have hc2 := hpos C₂ (by decide) ht2
      have hk1ne : k1.val ≠ 0 := by simp [k1]
      have hp1 := (((sat_selDefClauses_pos_iff F hk1ne C₁ τ).mp
        (hdefs C₁ (by decide))).mp hc1).1
      have hp2 := (((sat_selDefClauses_pos_iff F hk1ne C₂ τ).mp
        (hdefs C₂ (by decide))).mp hc2).1
      have hmem1 : C₁ ∈ st₁.sel 1 := of_decide_eq_true ((hαeq C₁ (by decide)).symm.trans hp1)
      have hmem2 : C₂ ∈ st₁.sel 1 := of_decide_eq_true ((hαeq C₂ (by decide)).symm.trans hp2)
      exact hnotBoth ⟨hmem1, hmem2⟩
    cases h1 : oracle.solve (initConditionLiteral F k1 ∪
        (st₁.learned k1).image (learnedClause (F.blockQuant k1)))
        (assumpLits F.matrix (st₁.sel 1)) with
    | sat μ1 => exact absurd ⟨μ1, oracle.sound_sat h1⟩ hunsat1
    | unsat conflict =>
      -- No existential level `< 1` exists (level 0 is universal), so `analyzeExists` fails.
      have han : analyzeExists F 1 conflict = none := by
        cases hres : analyzeExists F 1 conflict with
        | none => rfl
        | some p =>
          rcases p with ⟨b, _⟩
          obtain ⟨_, hb1, hqb, _⟩ := analyzeExists_eq_some hres
          have hb0 : b = k0 := Fin.ext (by simp only [k0]; omega)
          rw [hb0, hq0] at hqb
          exact Quantifier.noConfusion hqb
      have hq1' : F.blockQuant ⟨st₁.qlev, hlt1⟩ = .exists_ := hq1
      have h1' : oracle.solve (initConditionLiteral F ⟨st₁.qlev, hlt1⟩ ∪
          (st₁.learned ⟨st₁.qlev, hlt1⟩).image (learnedClause (F.blockQuant ⟨st₁.qlev, hlt1⟩)))
          (assumpLits F.matrix (st₁.sel st₁.qlev)) = .unsat conflict := h1
      dsimp only at hstep1
      rw [h1', hq1'] at hstep1
      dsimp only at hstep1
      have han' : analyzeExists F st₁.qlev conflict = none := han
      rw [han'] at hstep1
      exact hstep1

/-- Sharpness witness showing that Algorithm 3 line 509 (`noLaterExistLit`) requires
non-tautological clauses (`NoTautology`):
$\exists e_1 \forall u \exists e_2.\, \{(e_1 \lor u \lor \neg u), (\neg e_1 \lor e_2),
(\neg e_1 \lor \neg e_2)\}$. -/
def tautologySharpnessFormula : PQCNF (Fin 3) where
  prefixBlocks := [⟨.exists_, {0}⟩, ⟨.forall_, {1}⟩, ⟨.exists_, {2}⟩]
  matrix := {
    {(0, true), (1, true), (1, false)},
    {(0, false), (2, true)},
    {(0, false), (2, false)}
  }

/-- `tautologySharpnessFormula` is well-formed and `true` (setting $e_1 = 0$), yet under
`LossRule.noLaterExistLit` (Algorithm 3 line 509 without `NoTautology`), `initCondition`
forces $e_1 = 1$ at level 0 so no model of level 0 can extend to a winning move for $\exists$. -/
theorem noLaterExistLit_sharpness_on_tautology :
    let F := tautologySharpnessFormula
    let k0 : Fin F.prefixBlocks.length := ⟨0, by decide⟩
    F.WellFormed ∧ F.IsTrue ∧
    (∀ τ : LevelVar (Fin 3) (Finset (Literal (Fin 3))) → Bool,
      (levelFormula .noLaterExistLit F k0 ∅).Sat τ → τ (.block 0) = true) ∧
    (∀ σ : Fin 3 → Bool, σ 0 = true →
      ¬ WinExists F 1 (nextSelected F k0 F.matrix σ)) := by
  intro F k0
  have hclosed : F.Closed := by
    rw [PQCNF.closed_iff]
    intro v _
    rw [PQCNF.mem_prefixVars]
    fin_cases v
    · exact ⟨⟨.exists_, {0}⟩, List.mem_cons_self, by decide⟩
    · exact ⟨⟨.forall_, {1}⟩, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
    · exact ⟨⟨.exists_, {2}⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        by decide⟩
  have hdisj : F.DisjointBlocks := by
    rw [PQCNF.disjointBlocks_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [F, tautologySharpnessFormula]
  have hend : F.EndsWithExists := (PQCNF.endsWithExists_iff _).mpr ⟨by decide, by decide⟩
  have htrue : F.IsTrue := by
    rw [PQCNF.isTrue_iff_evalBlocks]
    simp only [F, tautologySharpnessFormula, PQCNF.evalBlocks_cons_exists,
      PQCNF.evalBlocks_cons_forall, PQCNF.evalBlocks_nil]
    refine ⟨fun _ => false, fun _ _ => rfl, fun τ hτ => ⟨τ, fun _ _ => rfl, fun C hC => ?_⟩⟩
    have hτ0 : τ 0 = false := hτ 0 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · cases hu : τ 1
      · exact ⟨(1, false), by decide, hu⟩
      · exact ⟨(1, true), by decide, hu⟩
    · exact ⟨(0, false), by decide, hτ0⟩
    · exact ⟨(0, false), by decide, hτ0⟩
  have hforce : ∀ τ : LevelVar (Fin 3) (Finset (Literal (Fin 3))) → Bool,
      (levelFormula .noLaterExistLit F k0 ∅).Sat τ → τ (.block 0) = true := by
    intro τ hτ
    have hq0 : F.blockQuant k0 = .exists_ := by rw [PQCNF.blockQuant_eq]; decide
    obtain ⟨hdefs, hterms, _⟩ := (sat_levelFormula_exists_iff .noLaterExistLit F hq0 ∅ τ).mp hτ
    let C₁ : Finset (Literal (Fin 3)) := {(0, true), (1, true), (1, false)}
    have ht1 : isTerminalClause .noLaterExistLit F k0 C₁ := by
      rw [isTerminalClause_noLaterExistLit_iff]
      intro j hj hqj l hl
      fin_cases j
      · simp only [k0] at hj; omega
      · simp [F, tautologySharpnessFormula, PQCNF.blockQuant_eq] at hqj
      · rw [PQCNF.blockVars_eq]
        simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> decide
    have hfalse := hterms C₁ (by decide) ht1
    have hdef := (sat_selDefClauses_zero_iff F rfl C₁ τ).mp (hdefs C₁ (by decide))
    by_contra hne
    have h0false : τ (.block 0) = false := by cases h : τ (.block 0) <;> simp_all
    have htrue1 : τ (.currSel C₁) = true := hdef.mpr fun l hl hblk => by
      rw [PQCNF.blockVars_eq] at hblk
      have hl0 : l.1 = 0 := Finset.mem_singleton.mp hblk
      simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · simp [h0false]
      · simp at hl0
      · simp at hl0
    exact Bool.noConfusion (hfalse.symm.trans htrue1)
  have hlose : ∀ σ : Fin 3 → Bool, σ 0 = true →
      ¬ WinExists F 1 (nextSelected F k0 F.matrix σ) := by
    intro σ hσ0 hwin
    let k1 : Fin F.prefixBlocks.length := ⟨1, by decide⟩
    let k2 : Fin F.prefixBlocks.length := ⟨2, by decide⟩
    have hq1 : F.blockQuant k1 = .forall_ := by rw [PQCNF.blockQuant_eq]; decide
    have hq2 : F.blockQuant k2 = .exists_ := by rw [PQCNF.blockQuant_eq]; decide
    have hwin2 := (winExists_forall_iff hq1 _).mp hwin (fun _ => false)
    obtain ⟨σ₂, hwin3⟩ := (winExists_exists_iff hq2 _).mp hwin2
    have hemp : nextSelected F k2 (nextSelected F k1 (nextSelected F k0 F.matrix σ)
        (fun _ => false)) σ₂ = ∅ := (winExists_length_iff F _).mp hwin3
    have hC2_0 : ({(0, false), (2, true)} : Finset (Literal (Fin 3))) ∈
        nextSelected F k0 F.matrix σ := by
      rw [mem_nextSelected]
      refine ⟨by decide, fun l hl hl0 => ?_⟩
      rw [PQCNF.blockVars_eq] at hl0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [hσ0]
      · exact absurd hl0 (by decide)
    have hC2 : ({(0, false), (2, true)} : Finset (Literal (Fin 3))) ∈
        nextSelected F k1 (nextSelected F k0 F.matrix σ) (fun _ => false) := by
      rw [mem_nextSelected]
      refine ⟨hC2_0, fun l hl hl1 => ?_⟩
      rw [PQCNF.blockVars_eq] at hl1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> exact absurd hl1 (by decide)
    have hC3_0 : ({(0, false), (2, false)} : Finset (Literal (Fin 3))) ∈
        nextSelected F k0 F.matrix σ := by
      rw [mem_nextSelected]
      refine ⟨by decide, fun l hl hl0 => ?_⟩
      rw [PQCNF.blockVars_eq] at hl0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [hσ0]
      · exact absurd hl0 (by decide)
    have hC3 : ({(0, false), (2, false)} : Finset (Literal (Fin 3))) ∈
        nextSelected F k1 (nextSelected F k0 F.matrix σ) (fun _ => false) := by
      rw [mem_nextSelected]
      refine ⟨hC3_0, fun l hl hl1 => ?_⟩
      rw [PQCNF.blockVars_eq] at hl1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> exact absurd hl1 (by decide)
    cases h2 : σ₂ 2
    · have hmem : ({(0, false), (2, true)} : Finset (Literal (Fin 3))) ∈
          nextSelected F k2 (nextSelected F k1 (nextSelected F k0 F.matrix σ)
            (fun _ => false)) σ₂ := by
        rw [mem_nextSelected]
        refine ⟨hC2, fun l hl hl2 => ?_⟩
        rw [PQCNF.blockVars_eq] at hl2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact absurd hl2 (by decide)
        · simp [h2]
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · have hmem : ({(0, false), (2, false)} : Finset (Literal (Fin 3))) ∈
          nextSelected F k2 (nextSelected F k1 (nextSelected F k0 F.matrix σ)
            (fun _ => false)) σ₂ := by
        rw [mem_nextSelected]
        refine ⟨hC3, fun l hl hl2 => ?_⟩
        rw [PQCNF.blockVars_eq] at hl2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact absurd hl2 (by decide)
        · simp [h2]
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
  exact ⟨⟨hclosed, hdisj, hend⟩, htrue, hforce, hlose⟩

/-- Joint non-vacuity witness for `qesto_eq_true_iff` on the 3-level $\exists \forall \exists$
formula `example3PQCNF` (`main.tex:409-420`, 4 clauses, false): all hypotheses hold and
`qesto` returns `false`. -/
theorem qesto_nonvacuity_example3 (mode : UnivBacktrackMode) :
    example3PQCNF.WellFormed ∧ NoTautology example3PQCNF.matrix ∧
    qesto .noLaterExistLit mode example3PQCNF
      example3PQCNF_wellFormed_and_noTautology.2
      example3PQCNF_wellFormed_and_noTautology.1.endsWithExists
      (classicalAssumpSatOracle _) = false := by
  have hwf := example3PQCNF_wellFormed_and_noTautology.1
  have hnt := example3PQCNF_wellFormed_and_noTautology.2
  have hfalse : qesto .noLaterExistLit mode example3PQCNF hnt hwf.endsWithExists
      (classicalAssumpSatOracle _) = false := by
    cases hres : qesto .noLaterExistLit mode example3PQCNF hnt hwf.endsWithExists
        (classicalAssumpSatOracle _)
    · rfl
    · exact absurd ((qesto_eq_true_iff mode hwf hnt (classicalAssumpSatOracle _)).mp hres)
        example3_forall_winningStrategy.2
  exact ⟨hwf, hnt, hfalse⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2608_14274

end
