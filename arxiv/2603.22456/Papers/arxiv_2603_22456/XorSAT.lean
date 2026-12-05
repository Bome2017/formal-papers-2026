module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import CslibFrontier.Logics.Propositional.ParitySystem
public import Papers.arxiv_2603_22456.TwoSAT
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# XOR-SAT Formulation, Sinz Ladder AMO Encoding, and Reachability Pruning

Formalizes Section 3.1 of `arXiv:2603.22456` (`main.tex:127-174`):
* Single-step and multi-step telescoped XOR edge-transition equations (`main.tex:135, 152-155`)
  on `Cslib.parityOn` and `Cslib.Logic.PL.ParitySystem`, plus convex-hull edge invariance
  (`main.tex:155, 168`).
* Sinz sequential-counter / ladder At-Most-One (AMO) encoding (`main.tex:161-164`): exact
  variable count `2r - 1`, exact clause count `3r - 4 ≤ 3r - 2`, and equisatisfiability with
  pairwise AMO (`Cslib.Logic.PL.CNF.atMostOne`).
* Concrete Case-1 counterexample on `hexPts` showing the literal quadruplet-AMO constraint
  (`main.tex:159-161`) forbids a valid parallel flip, together with the sharp triangle-AMO repair.
* Full multi-triangulation XOR-SAT system `xorSATSystem` proved sound and complete against
  `∃ C, ∀ i, ParallelFlipReach hP (d i) (T i) C`.
* Iterative breadth-first edge reachability (`edgeReachSet`, `mightDist`, `main.tex:171-172`)
  and soundness of variable/clause pruning.

## Main definitions

* `Papers.arxiv_2603_22456.LadderVar`, `Papers.arxiv_2603_22456.ladderAtMostOne`.
* `Papers.arxiv_2603_22456.quadsWithDiag`, `Papers.arxiv_2603_22456.QuadrupletAMO`,
  `Papers.arxiv_2603_22456.TriangleAMO`.
* `Papers.arxiv_2603_22456.XorSATVar`, `Papers.arxiv_2603_22456.XorSATSystem`,
  `Papers.arxiv_2603_22456.xorSATSystem`.
* `Papers.arxiv_2603_22456.edgeReachStep`, `Papers.arxiv_2603_22456.edgeReachSet`,
  `Papers.arxiv_2603_22456.mightDist`.

## Main results

* `Papers.arxiv_2603_22456.card_ladderVar`, `Papers.arxiv_2603_22456.ladderAtMostOne_length`,
  `Papers.arxiv_2603_22456.ladderAtMostOne_equisat`.
* `Papers.arxiv_2603_22456.applyParallelFlip_edge_xor`,
  `Papers.arxiv_2603_22456.parallelFlipSeq_edge_xor_telescope`.
* `Papers.arxiv_2603_22456.quadrupletAMO_hex_counterexample`,
  `Papers.arxiv_2603_22456.triangleAMO_iff_isValidParallelFlip`.
* `Papers.arxiv_2603_22456.xorSATSystem_satisfiable_iff`.
* `Papers.arxiv_2603_22456.mightDist_le_of_parallelFlipReach`,
  `Papers.arxiv_2603_22456.xorSATSystem_pruning_sound`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Cslib Cslib.Logic.PL

/-! ### Sinz (2005) / Ladder At-Most-One (AMO) Encoding (`main.tex:161-164`) -/

/-- Variables for the Sinz sequential-counter (ladder) At-Most-One encoding on `r` variables:
`r` original variables (`Sum.inl`) and `r - 1` auxiliary ladder variables (`Sum.inr`). -/
abbrev LadderVar (r : ℕ) : Type :=
  Sum (Fin r) (Fin (r - 1))

theorem card_ladderVar {r : ℕ} (hr : 1 ≤ r) : Fintype.card (LadderVar r) = 2 * r - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The Sinz sequential-counter (ladder) AMO CNF encoding on `r` variables (`main.tex:164`).
For `r < 2` no clauses are needed; for `r ≥ 2` it emits `3r - 4` binary clauses on `2r - 1`
variables. -/
def ladderAtMostOne (r : ℕ) : CNF (LadderVar r) :=
  if hr : 2 ≤ r then
    let cFirst : Clause (LadderVar r) :=
      [(Sum.inl ⟨0, by omega⟩, false), (Sum.inr ⟨0, by omega⟩, true)]
    let cMid : CNF (LadderVar r) :=
      (List.finRange (r - 2)).flatMap fun j ↦
        let k : Fin r := ⟨j.1 + 1, by omega⟩
        let aPrev : Fin (r - 1) := ⟨j.1, by omega⟩
        let aCurr : Fin (r - 1) := ⟨j.1 + 1, by omega⟩
        [[(Sum.inl k, false), (Sum.inr aCurr, true)],
         [(Sum.inr aPrev, false), (Sum.inr aCurr, true)],
         [(Sum.inr aPrev, false), (Sum.inl k, false)]]
    let cLast : Clause (LadderVar r) :=
      [(Sum.inr ⟨r - 2, by omega⟩, false), (Sum.inl ⟨r - 1, by omega⟩, false)]
    cFirst :: (cMid ++ [cLast])
  else
    []

/-- Exact clause count of the ladder AMO encoding: `3r - 4` for `r ≥ 2` (and hence `≤ 3r - 2`,
`main.tex:164`). -/
theorem ladderAtMostOne_length {r : ℕ} (hr : 2 ≤ r) :
    (ladderAtMostOne r).length = 3 * r - 4 := by
  have hsum_const : ∀ (l : List (Fin (r - 2))) (c : ℕ),
      (l.map fun _ ↦ c).sum = c * l.length := by
    intro l c; induction l with
    | nil => simp
    | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  simp only [ladderAtMostOne, hr, ↓reduceDIte, List.length_cons, List.length_append,
    List.length_flatMap, List.length_nil]
  have hmid := hsum_const (List.finRange (r - 2)) (0 + 1 + 1 + 1)
  rw [List.length_finRange] at hmid
  rw [hmid]
  omega

theorem ladderAtMostOne_length_le {r : ℕ} (hr : 2 ≤ r) :
    (ladderAtMostOne r).length ≤ 3 * r - 2 := by
  rw [ladderAtMostOne_length hr]; omega

/-- **Equisatisfiability of the Sinz ladder AMO encoding (`main.tex:164`)**: an assignment `α`
on `Fin r` extends to a satisfying assignment of `ladderAtMostOne r` iff at most one variable
in `Fin r` is assigned `true` (matching `CNF.atMostOne`). -/
theorem ladderAtMostOne_equisat (r : ℕ) (α : Fin r → Bool) :
    (∃ β : Fin (r - 1) → Bool, (ladderAtMostOne r).eval (Sum.elim α β) = true) ↔
      (CNF.atMostOne (List.finRange r)).eval α = true := by
  rw [CNF.eval_atMostOne]
  simp only [List.mem_finRange, true_implies]
  by_cases hr : 2 ≤ r
  · constructor
    · rintro ⟨β, heval⟩
      simp only [ladderAtMostOne, hr, ↓reduceDIte, CNF.eval_cons, CNF.eval_append, CNF.eval_nil,
        Bool.and_true, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff, List.mem_finRange,
        true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, Sum.elim_inl, Sum.elim_inr] at heval
      obtain ⟨hfirst, hmid, hlast⟩ := heval
      -- Show `α i = true → ∀ m : Fin (r - 1), i.1 ≤ m.1 → β m = true`.
      have hprop : ∀ i : Fin r, α i = true →
          ∀ m : Fin (r - 1), i.1 ≤ m.1 → β m = true := by
        intro i hi m him
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le him
        induction d generalizing m with
        | zero =>
          have hmi : m.1 = i.1 := by omega
          by_cases hi0 : i.1 = 0
          · have hm0 : m = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hm0]; rw [hi_eq] at hi
            rcases hfirst with h | h
            · exact absurd (hi.symm.trans h) Bool.noConfusion
            · exact h
          · let j : Fin (r - 2) := ⟨i.1 - 1, by omega⟩
            have hmj := (hmid j).1
            have hi_eq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            have hm_eq : m = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hi_eq] at hi; rw [hm_eq]
            rcases hmj with h | h
            · exact absurd (hi.symm.trans h) Bool.noConfusion
            · exact h
        | succ d ih =>
          let mPrev : Fin (r - 1) := ⟨m.1 - 1, by omega⟩
          have hprev : β mPrev = true :=
            ih mPrev (by dsimp [mPrev]; omega) (by dsimp [mPrev]; omega)
          let j : Fin (r - 2) := ⟨m.1 - 1, by omega⟩
          have hj_val : j.1 = m.1 - 1 := rfl
          have hstep := (hmid j).2.1
          have hmp_eq : mPrev = ⟨j.1, by omega⟩ := Fin.ext rfl
          have hm_eq : m = ⟨j.1 + 1, by omega⟩ := Fin.ext (by change m.1 = j.1 + 1; omega)
          rw [hmp_eq] at hprev; rw [hm_eq]
          rcases hstep with h | h
          · exact absurd (hprev.symm.trans h) Bool.noConfusion
          · exact h
      have hnot_lt : ∀ i j : Fin r, α i = true → α j = true → i < j → False := by
        intro i j hi hj hij
        have hprev : β ⟨j.1 - 1, by omega⟩ = true :=
          hprop i hi ⟨j.1 - 1, by omega⟩ (by change i.1 ≤ j.1 - 1; omega)
        by_cases hj_last : j.1 = r - 1
        · have hj_eq : j = ⟨r - 1, by omega⟩ := Fin.ext hj_last
          have hp_eq : (⟨j.1 - 1, by omega⟩ : Fin (r - 1)) = ⟨r - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hp_eq] at hprev; rw [hj_eq] at hj
          rcases hlast with h | h
          · exact Bool.noConfusion (hprev.symm.trans h)
          · exact Bool.noConfusion (hj.symm.trans h)
        · let k : Fin (r - 2) := ⟨j.1 - 1, by omega⟩
          have hforb := (hmid k).2.2
          have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          have hp_eq : (⟨j.1 - 1, by omega⟩ : Fin (r - 1)) = ⟨k.1, by omega⟩ :=
            Fin.ext (by dsimp [k])
          rw [hp_eq] at hprev; rw [hj_eq] at hj
          rcases hforb with h | h
          · exact Bool.noConfusion (hprev.symm.trans h)
          · exact Bool.noConfusion (hj.symm.trans h)
      intro i j hi hj
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd hij (hnot_lt i j hi hj)
      · rfl
      · exact absurd hji (hnot_lt j i hj hi)
    · intro hamo
      let β : Fin (r - 1) → Bool := fun m ↦ decide (∃ i : Fin r, i.1 ≤ m.1 ∧ α i = true)
      refine ⟨β, ?_⟩
      simp only [ladderAtMostOne, hr, ↓reduceDIte, CNF.eval_cons, CNF.eval_append, CNF.eval_nil,
        Bool.and_true, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff, List.mem_finRange,
        true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, Sum.elim_inl, Sum.elim_inr]
      refine ⟨?_, fun j ↦ ⟨?_, ?_, ?_⟩, ?_⟩
      · by_cases h0 : α ⟨0, by omega⟩ = true
        · right; simp only [β, decide_eq_true_eq]; exact ⟨⟨0, by omega⟩, le_rfl, h0⟩
        · left; cases h : α ⟨0, by omega⟩ <;> simp_all
      · by_cases hk : α ⟨j.1 + 1, by omega⟩ = true
        · right; simp only [β, decide_eq_true_eq]; exact ⟨⟨j.1 + 1, by omega⟩, le_rfl, hk⟩
        · left; cases h : α ⟨j.1 + 1, by omega⟩ <;> simp_all
      · by_cases hp : β ⟨j.1, by omega⟩ = true
        · right
          simp only [β, decide_eq_true_eq] at hp ⊢
          rcases hp with ⟨i, hi, hαi⟩
          exact ⟨i, by omega, hαi⟩
        · left; cases h : β ⟨j.1, by omega⟩ <;> simp_all
      · by_cases hp : β ⟨j.1, by omega⟩ = true
        · right
          simp only [β, decide_eq_true_eq] at hp
          rcases hp with ⟨i, hi, hαi⟩
          cases hk : α ⟨j.1 + 1, by omega⟩ with
          | false => rfl
          | true =>
            have heq := hamo i ⟨j.1 + 1, by omega⟩ hαi hk
            have : i.1 = j.1 + 1 := congrArg Fin.val heq
            omega
        · left; cases h : β ⟨j.1, by omega⟩ <;> simp_all
      · by_cases hp : β ⟨r - 2, by omega⟩ = true
        · right
          simp only [β, decide_eq_true_eq] at hp
          rcases hp with ⟨i, hi, hαi⟩
          cases hk : α ⟨r - 1, by omega⟩ with
          | false => rfl
          | true =>
            have heq := hamo i ⟨r - 1, by omega⟩ hαi hk
            have : i.1 = r - 1 := congrArg Fin.val heq
            omega
        · left; cases h : β ⟨r - 2, by omega⟩ <;> simp_all
  · constructor
    · intro _ i j _ _; exact Fin.ext (by omega)
    · intro _
      exact ⟨fun _ ↦ false, by simp [ladderAtMostOne, hr]⟩

/-! ### XOR Edge-Transition Equations and Multi-Step Telescoping (`main.tex:135, 152-155`) -/

/-- The set `Q_e` of all convex empty quadrilaterals on `P` having `e` as a diagonal
(`main.tex:152`). -/
noncomputable def quadsWithDiag (P : Finset Point2D) (e : Sym2 P) : Finset (ConvexEmptyQuad P) :=
  let _ := Classical.decPred (fun q : ConvexEmptyQuad P ↦ q.IsDiag e)
  Finset.univ.filter fun q ↦ q.IsDiag e

theorem mem_quadsWithDiag {P : Finset Point2D} {e : Sym2 P} {q : ConvexEmptyQuad P} :
    q ∈ quadsWithDiag P e ↔ q.IsDiag e := by
  classical
  simp [quadsWithDiag]

/-- For every convex hull boundary edge `e`, `quadsWithDiag P e = ∅` (`main.tex:155`). -/
theorem quadsWithDiag_eq_empty_of_convexHullEdge {P : Finset Point2D} {e : Sym2 P}
    (he : IsConvexHullEdge P e) : quadsWithDiag P e = ∅ := by
  ext q
  simp [mem_quadsWithDiag, he.not_isDiag q]

/-- **Single-step XOR edge-transition identity (`main.tex:153`)**:
`e^{t-1} ⊕ e^t ⊕ ⨁_{q ∈ Q_e} f_q^t = 0`. -/
theorem applyParallelFlip_edge_xor {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F)
    (e : Sym2 P) :
    let _ := Classical.decEq (Sym2 P)
    let _ := Classical.decEq (ConvexEmptyQuad P)
    (decide (e ∈ T.edgeFinset) ^^
      decide (e ∈ (applyParallelFlip hP T F hF).edgeFinset) ^^
      parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F))) = false := by
  classical
  dsimp only
  have hpar_eq :
      parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F)) =
      parityOn ((quadsWithDiag P e).filter (· ∈ F)) (fun _ ↦ true) := by
    have hsplit : quadsWithDiag P e =
        (quadsWithDiag P e).filter (· ∈ F) ∪ (quadsWithDiag P e).filter (· ∉ F) :=
      (Finset.filter_union_filter_not_eq (· ∈ F) (quadsWithDiag P e)).symm
    have hdisj : Disjoint ((quadsWithDiag P e).filter (· ∈ F))
        ((quadsWithDiag P e).filter (· ∉ F)) :=
      Finset.disjoint_filter_filter_not _ _ _
    conv_lhs => rw [hsplit]
    rw [parityOn_union hdisj]
    have h1 : parityOn ((quadsWithDiag P e).filter (· ∈ F)) (fun q ↦ decide (q ∈ F)) =
        parityOn ((quadsWithDiag P e).filter (· ∈ F)) (fun _ ↦ true) :=
      parityOn_congr fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
    have h2 : parityOn ((quadsWithDiag P e).filter (· ∉ F)) (fun q ↦ decide (q ∈ F)) = false := by
      have : parityOn ((quadsWithDiag P e).filter (· ∉ F)) (fun q ↦ decide (q ∈ F)) =
          parityOn ((quadsWithDiag P e).filter (· ∉ F)) (fun _ ↦ false) :=
        parityOn_congr fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
      rw [this]
      induction ((quadsWithDiag P e).filter (· ∉ F)) using Finset.induction_on with
      | empty => exact parityOn_empty _
      | insert a s ha ih => rw [parityOn_insert ha, Bool.false_xor, ih]
    rw [h1, h2, Bool.xor_false]
  rw [hpar_eq, applyParallelFlip_edgeFinset]
  set S := (quadsWithDiag P e).filter (· ∈ F)
  by_cases heT : e ∈ T.edgeFinset
  · -- At most one `q ∈ S` exists (unique `q ∈ F` with `q.presentDiag T = e`).
    have hS_sub : ∀ q ∈ S, q.presentDiag T = e := by
      intro q hq
      simp only [S, Finset.mem_filter, mem_quadsWithDiag] at hq
      exact (hF.flippable hq.2).presentDiag_eq hP hq.1 heT
    by_cases hSne : S.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hSne
      have hS_eq : S = {q₀} := by
        ext q; simp only [Finset.mem_singleton]
        constructor
        · intro hq
          have hqF := (Finset.mem_filter.mp hq).2
          have hq₀F := (Finset.mem_filter.mp hq₀).2
          exact (hF.flippable hqF).eq_of_presentDiag_eq hP (hF.flippable hq₀F)
            ((hS_sub q hq).trans (hS_sub q₀ hq₀).symm)
        · rintro rfl; exact hq₀
      have hq₀F : q₀ ∈ F := (Finset.mem_filter.mp hq₀).2
      have hq₀p : q₀.presentDiag T = e := hS_sub q₀ hq₀
      have hnot_in : e ∉ (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
          F.image (ConvexEmptyQuad.absentDiag T) := by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, not_or]
        refine ⟨fun ⟨_, hnot⟩ ↦ hnot ⟨q₀, hq₀F, hq₀p⟩, ?_⟩
        rintro ⟨q, hqF, rfl⟩
        exact ((hF.flippable hqF).absentDiag_spec hP).2.1 heT
      rw [hS_eq, parityOn_singleton]
      simp [heT, hnot_in]
    · have hS_eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hin : e ∈ (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
          F.image (ConvexEmptyQuad.absentDiag T) := by
        apply Finset.mem_union_left
        rw [Finset.mem_sdiff]
        refine ⟨heT, ?_⟩
        rw [Finset.mem_image]
        rintro ⟨q, hqF, hqp⟩
        have hqS : q ∈ S := by
          simp only [S, Finset.mem_filter, mem_quadsWithDiag]
          exact ⟨hqp ▸ ((hF.flippable hqF).presentDiag_spec hP).1, hqF⟩
        rw [hS_eq] at hqS; simp at hqS
      rw [hS_eq, parityOn_empty]
      simp [heT, hin]
  · -- `e ∉ T`: at most one `q ∈ S` exists (unique `q ∈ F` with `q.absentDiag T = e`).
    have hS_sub : ∀ q ∈ S, q.absentDiag T = e := by
      intro q hq
      simp only [S, Finset.mem_filter, mem_quadsWithDiag] at hq
      have hp := (hF.flippable hq.2).presentDiag_spec hP
      have ha := (hF.flippable hq.2).absentDiag_spec hP
      have hne : e ≠ q.presentDiag T := fun h ↦ heT (h ▸ hp.2)
      exact (q.otherDiag_eq_of_mem_ne hP hp.1 ha.1 ha.2.2.1).symm.trans
        (q.otherDiag_eq_of_mem_ne hP hp.1 hq.1 hne)
    by_cases hSne : S.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hSne
      have hS_eq : S = {q₀} := by
        ext q; simp only [Finset.mem_singleton]
        constructor
        · intro hq
          have hqF := (Finset.mem_filter.mp hq).2
          have hq₀F := (Finset.mem_filter.mp hq₀).2
          exact (hF.flippable hqF).eq_of_absentDiag_eq hP (hF.flippable hq₀F)
            ((hS_sub q hq).trans (hS_sub q₀ hq₀).symm)
        · rintro rfl; exact hq₀
      have hq₀F : q₀ ∈ F := (Finset.mem_filter.mp hq₀).2
      have hq₀a : q₀.absentDiag T = e := hS_sub q₀ hq₀
      have hin : e ∈ (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
          F.image (ConvexEmptyQuad.absentDiag T) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q₀, hq₀F, hq₀a⟩)
      rw [hS_eq, parityOn_singleton]
      simp [heT, hin]
    · have hS_eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hnot_in : e ∉ (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
          F.image (ConvexEmptyQuad.absentDiag T) := by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, not_or]
        refine ⟨fun ⟨heT', _⟩ ↦ heT heT', ?_⟩
        rintro ⟨q, hqF, hqa⟩
        have hqS : q ∈ S := by
          simp only [S, Finset.mem_filter, mem_quadsWithDiag]
          exact ⟨hqa ▸ ((hF.flippable hqF).absentDiag_spec hP).1, hqF⟩
        rw [hS_eq] at hqS; simp at hqS
      rw [hS_eq, parityOn_empty]
      simp [heT, hnot_in]

/-- **Multi-step XOR telescoping equation (`main.tex:135`)**:
`e^0 ⊕ e^k ⊕ ⨁_{t=0}^{k-1} ⨁_{q ∈ Q_e} f_q^t = 0`. -/
theorem parallelFlipSeq_edge_xor_telescope {P : Finset Point2D} (hP : InGeneralPosition P)
    {k : ℕ} (τ : Fin (k + 1) → Triangulation P) (F : Fin k → Finset (ConvexEmptyQuad P))
    (hF : ∀ t : Fin k, IsValidParallelFlip (τ t.castSucc) (F t))
    (hstep : ∀ t : Fin k, applyParallelFlip hP (τ t.castSucc) (F t) (hF t) = τ t.succ)
    (e : Sym2 P) :
    let _ := Classical.decEq (Sym2 P)
    let _ := Classical.decEq (ConvexEmptyQuad P)
    (decide (e ∈ (τ 0).edgeFinset) ^^
      decide (e ∈ (τ (Fin.last k)).edgeFinset) ^^
      parityOn (Finset.univ : Finset (Fin k))
        (fun t ↦ parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F t)))) = false := by
  classical
  dsimp only
  induction k with
  | zero =>
    simp [parityOn_empty]
  | succ k ih =>
    let τ' : Fin (k + 1) → Triangulation P := fun t ↦ τ t.castSucc
    let F' : Fin k → Finset (ConvexEmptyQuad P) := fun t ↦ F t.castSucc
    have hih := ih τ' F' (fun t ↦ hF t.castSucc) (fun t ↦ hstep t.castSucc)
    have hlast := applyParallelFlip_edge_xor hP (τ (Fin.last k).castSucc) (F (Fin.last k))
      (hF (Fin.last k)) e
    dsimp only at hlast
    rw [hstep (Fin.last k)] at hlast
    have hsplit : parityOn (Finset.univ : Finset (Fin (k + 1)))
        (fun t ↦ parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F t))) =
      (parityOn (Finset.univ : Finset (Fin k))
        (fun t ↦ parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F' t))) ^^
      parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F (Fin.last k)))) := by
      have huniv : (Finset.univ : Finset (Fin (k + 1))) =
          insert (Fin.last k) (Finset.univ.image Fin.castSucc) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, trivial, rfl⟩) t
      have hnot : Fin.last k ∉ (Finset.univ : Finset (Fin k)).image Fin.castSucc := by
        simp
      rw [huniv, parityOn_insert hnot, Bool.xor_comm]
      congr 1
      rw [parityOn_eq_sum, parityOn_eq_sum,
        Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective k h)]
    rw [hsplit]
    have h0 : τ' 0 = τ 0 := rfl
    have hk : τ' (Fin.last k) = τ (Fin.last k).castSucc := rfl
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [h0, hk] at hih
    rw [hsucc] at hlast
    have hbool : ∀ x y z p q : Bool,
        (x ^^ y ^^ p) = false → (y ^^ z ^^ q) = false → (x ^^ z ^^ (p ^^ q)) = false := by
      decide
    convert hbool _ _ _ _ _ hih hlast

/-! ### Quadruplet-AMO Counterexample & Sharp Triangle-AMO Repair (`main.tex:159-161`) -/

/-- Literal Section 3.1 quadruplet-AMO constraint (`main.tex:159-161`): for every 4-vertex subset
`S ⊆ P`, at most one active flip `q ∈ F` shares at least 3 vertices with `S`. -/
def QuadrupletAMO {P : Finset Point2D} (F : Finset (ConvexEmptyQuad P)) : Prop :=
  ∀ S : Finset P, S.card = 4 →
    ∀ q₁ ∈ F, ∀ q₂ ∈ F, 3 ≤ (q₁.verts ∩ S).card → 3 ≤ (q₂.verts ∩ S).card → q₁ = q₂

/-- Sharp repaired triangle-AMO constraint: for every 3-vertex subset `t ⊆ P`, at most one active
flip `q ∈ F` contains `t`. -/
def TriangleAMO {P : Finset Point2D} (F : Finset (ConvexEmptyQuad P)) : Prop :=
  ∀ t : Finset P, t.card = 3 → ∀ q₁ ∈ F, ∀ q₂ ∈ F, t ⊆ q₁.verts → t ⊆ q₂.verts → q₁ = q₂

/-- **Sharp Triangle-AMO equivalence**: on flippable quadrilaterals, `TriangleAMO F` is
equivalent to `IsValidParallelFlip T F`. -/
theorem triangleAMO_iff_isValidParallelFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {F : Finset (ConvexEmptyQuad P)}
    (hfl : ∀ q ∈ F, IsFlippableIn T q) :
    TriangleAMO F ↔ IsValidParallelFlip T F := by
  constructor
  · intro hamo
    rw [isValidParallelFlip_iff]
    refine ⟨hfl, fun q₁ hq₁ q₂ hq₂ hconf ↦ ?_⟩
    have hne := (quadsConflictIn_iff.mp hconf).1
    have hge := (quadsConflictIn_iff_card_inter_ge_three hP (hfl q₁ hq₁) (hfl q₂ hq₂) hne).mp
      hconf
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge
    have h1 : t ⊆ q₁.verts := ht_sub.trans Finset.inter_subset_left
    have h2 : t ⊆ q₂.verts := ht_sub.trans Finset.inter_subset_right
    exact hne (hamo t ht_card q₁ hq₁ q₂ hq₂ h1 h2)
  · intro hvalid t ht_card q₁ hq₁ q₂ hq₂ h1 h2
    by_contra hne
    have hsub : t ⊆ q₁.verts ∩ q₂.verts := Finset.subset_inter h1 h2
    have hge : 3 ≤ (q₁.verts ∩ q₂.verts).card := ht_card ▸ Finset.card_le_card hsub
    exact hvalid.noConflict hq₁ hq₂
      ((quadsConflictIn_iff_card_inter_ge_three hP (hfl q₁ hq₁) (hfl q₂ hq₂) hne).mpr hge)

/-- **Concrete Case-1 counterexample to literal quadruplet-AMO (`main.tex:159-161`)**: on the
6-point convex hexagon `hexPts` with `hexTriFan0`, the parallel flip `F = {q02, q04}`
(`{0,1,2,3}` and `{0,3,4,5}`) is a valid parallel flip (`IsValidParallelFlip`), yet violates
`QuadrupletAMO` on the 4-vertex subset `S = {0, 1, 3, 4}`. -/
theorem quadrupletAMO_hex_counterexample :
    ∃ F : Finset (ConvexEmptyQuad hexPts),
      IsValidParallelFlip hexTriFan0 F ∧ ¬ QuadrupletAMO F := by
  classical
  let mkQ : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ConvexEmptyQuad hexPts := fun a b c d hab hac had hbc hbd hcd ↦
    ⟨{hexEquiv a, hexEquiv b, hexEquiv c, hexEquiv d}, by
      let s : Finset hexPts := {hexEquiv a, hexEquiv b, hexEquiv c, hexEquiv d}
      have hs_card : s.card = 4 := by
        have hinj := hexEquiv.injective
        simp only [s, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
          Finset.mem_singleton, hinj.eq_iff, hab, hac, had, hbc, hbd, hcd, or_self,
          not_false_eq_true]
      let pts : Finset Point2D := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hpts_sub : pts ⊆ hexPts := fun p hp ↦ by
        rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩; exact x.2
      have hpts_isl : EuclideanGeometry.IsIslandIn hexPts pts := by
        rw [EuclideanGeometry.isIslandIn_iff]
        refine ⟨hpts_sub, Set.Subset.antisymm ?_
          (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
        rintro p ⟨hpmem, hpP⟩
        rw [Finset.mem_coe] at hpP ⊢
        by_contra hpnot
        have hsub : (pts : Set Point2D) ⊆ (hexPts : Set Point2D) \ {p} := fun x hx ↦
          ⟨hpts_sub (Finset.mem_coe.mp hx), fun hxp ↦ hpnot (hxp ▸ Finset.mem_coe.mp hx)⟩
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hexPts_isInConvexPosition p hpP)
          (convexHull_mono hsub hpmem)
      exact EuclideanGeometry.isKHoleIn_iff.mpr
        ⟨hpts_sub, by rw [Finset.card_map]; exact hs_card,
          hexPts_isInConvexPosition.subset hpts_sub, hpts_isl⟩⟩
  let q02 := mkQ 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let q04 := mkQ 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq02_v : q02.verts = {hexEquiv 0, hexEquiv 1, hexEquiv 2, hexEquiv 3} := rfl
  have hq04_v : q04.verts = {hexEquiv 0, hexEquiv 3, hexEquiv 4, hexEquiv 5} := rfl
  have hq02_bd := q02.diagFinset_and_boundaryEdges_of_ccw hq02_v
    (hexEquiv_ccw 0 1 2 (by decide) (by decide))
    (hexEquiv_ccw 1 2 3 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 2 3 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 1 3 (by decide) (by decide))
  have hq04_bd := q04.diagFinset_and_boundaryEdges_of_ccw hq04_v
    (hexEquiv_ccw 0 3 4 (by decide) (by decide))
    (hexEquiv_ccw 3 4 5 (by decide) (by decide))
    (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 4 5 (by decide) (by decide))
    (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 3 5 (by decide) (by decide))
  have hfan0_mem : ∀ a b : Fin 6, a ≠ b →
      (a.1 = 0 ∨ b.1 = 0 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) →
      s(hexEquiv a, hexEquiv b) ∈ hexTriFan0.edgeFinset := fun _ _ hab hcond ↦
    mem_hexTriFan0_edgeFinset.mpr ⟨hab, hcond⟩
  have hq02_fl : IsFlippableIn hexTriFan0 q02 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq02_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> apply hfan0_mem <;> decide
  have hq04_fl : IsFlippableIn hexTriFan0 q04 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq04_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> apply hfan0_mem <;> decide
  have hne : q02 ≠ q04 := by
    intro h
    have h1 : hexEquiv 1 ∈ q02.verts := by simp [hq02_v]
    rw [h, hq04_v] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, hexEquiv.injective.eq_iff] at h1
    omega
  have hinter : q02.verts ∩ q04.verts = {hexEquiv 0, hexEquiv 3} := by
    ext x
    simp only [hq02_v, hq04_v, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;>
        simp only [hexEquiv.injective.eq_iff] at h2 <;>
        first | exact Or.inl rfl | exact Or.inr rfl | omega
    · rintro (rfl | rfl) <;> simp
  have hcard_inter : (q02.verts ∩ q04.verts).card = 2 := by
    rw [hinter, Finset.card_pair (fun h ↦ absurd (hexEquiv.injective h) (by decide))]
  refine ⟨{q02, q04}, ?_, ?_⟩
  · rw [isValidParallelFlip_iff]
    refine ⟨fun q hq ↦ ?_, fun a ha b hb hconf ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (quadsConflictIn_iff.mp hconf).1 rfl
      · have hge := (quadsConflictIn_iff_card_inter_ge_three hexPts_inGeneralPosition
          hq02_fl hq04_fl hne).mp hconf
        omega
      · have hge := (quadsConflictIn_iff_card_inter_ge_three hexPts_inGeneralPosition
          hq04_fl hq02_fl hne.symm).mp hconf
        rw [Finset.inter_comm] at hge; omega
      · exact (quadsConflictIn_iff.mp hconf).1 rfl
  · intro hamo
    let S : Finset hexPts := ({0, 1, 3, 4} : Finset (Fin 6)).image hexEquiv
    have hS_card : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hexEquiv.injective]; decide
    have h1 : 3 ≤ (q02.verts ∩ S).card := by
      have hsub : (({0, 1, 3} : Finset (Fin 6)).image hexEquiv) ⊆ q02.verts ∩ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> simp [hq02_v, S]
      have hcard3 : (({0, 1, 3} : Finset (Fin 6)).image hexEquiv).card = 3 := by
        rw [Finset.card_image_of_injective _ hexEquiv.injective]; decide
      exact hcard3 ▸ Finset.card_le_card hsub
    have h2 : 3 ≤ (q04.verts ∩ S).card := by
      have hsub : (({0, 3, 4} : Finset (Fin 6)).image hexEquiv) ⊆ q04.verts ∩ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> simp [hq04_v, S]
      have hcard3 : (({0, 3, 4} : Finset (Fin 6)).image hexEquiv).card = 3 := by
        rw [Finset.card_image_of_injective _ hexEquiv.injective]; decide
      exact hcard3 ▸ Finset.card_le_card hsub
    exact hne (hamo S hS_card q02 (by simp) q04 (by simp) h1 h2)

/-! ### Full Multi-Triangulation XOR-SAT System (`main.tex:138-169`) -/

/-- Variables for the Section 3.1 XOR-SAT formulation on `m` triangulations with target flip
budgets `d : Fin m → ℕ`. -/
inductive XorSATVar (P : Finset Point2D) {m : ℕ} (d : Fin m → ℕ) where
  | edge (i : Fin m) (t : Fin (d i + 1)) (e : Sym2 P)
  | flip (i : Fin m) (t : Fin (d i)) (q : ConvexEmptyQuad P)
  | center (e : Sym2 P)

/-- A combined CNF + XOR-clause (`ParitySystem`) formula as consumed by CryptoMiniSat5
(`main.tex:136`). -/
@[ext]
structure XorSATSystem (V : Type*) where
  /-- Propositional CNF clause component of the system. -/
  cnf : CNF V
  /-- Linear XOR parity equation component of the system. -/
  parity : ParitySystem V

/-- An assignment `σ` satisfies a `XorSATSystem` when it satisfies both all CNF clauses and all
XOR parity equations. -/
def XorSATSystem.Holds {V : Type*} (sys : XorSATSystem V) (σ : V → Bool) : Prop :=
  sys.cnf.eval σ = true ∧ sys.parity.Holds σ

/-- Satisfiability of a combined CNF + XOR-clause system. -/
def XorSATSystem.Satisfiable {V : Type*} (sys : XorSATSystem V) : Prop :=
  ∃ σ : V → Bool, sys.Holds σ

/-- The complete multi-triangulation XOR-SAT formulation of Section 3.1 (`main.tex:138-169`) with
the sharp triangle-AMO simultaneous-flip constraints. -/
noncomputable def xorSATSystem {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) :
    XorSATSystem (XorSATVar P d) :=
  let _ := Classical.decEq (Sym2 P)
  let _ := Classical.decEq (ConvexEmptyQuad P)
  let _ := Classical.decEq (XorSATVar P d)
  let _ := Classical.decPred (IsConvexHullEdge P)
  let allEdges : List (Sym2 P) := (Finset.univ : Finset (Sym2 P)).toList
  let allQuads : List (ConvexEmptyQuad P) := (Finset.univ : Finset (ConvexEmptyQuad P)).toList
  let allTris : List (Finset P) := ((Finset.univ : Finset P).powersetCard 3).toList
  let initClauses : CNF (XorSATVar P d) :=
    (List.finRange m).flatMap fun i ↦
      allEdges.map fun e ↦ [(XorSATVar.edge i 0 e, decide (e ∈ (T i).edgeFinset))]
  let precondClauses : CNF (XorSATVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun t ↦
        allQuads.flatMap fun q ↦
          q.boundaryEdges.toList.map fun b ↦
            Clause.imp [XorSATVar.flip i t q] (XorSATVar.edge i t.castSucc b)
  let targetClauses : CNF (XorSATVar P d) :=
    (List.finRange m).flatMap fun i ↦
      allEdges.flatMap fun e ↦
        [[(XorSATVar.edge i (Fin.last (d i)) e, false), (XorSATVar.center e, true)],
         [(XorSATVar.edge i (Fin.last (d i)) e, true), (XorSATVar.center e, false)]]
  let amoClauses : CNF (XorSATVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun t ↦
        allTris.flatMap fun tri ↦
          CNF.atMostOne ((allQuads.filter fun q ↦ decide (tri ⊆ q.verts)).map
            (XorSATVar.flip i t))
  let hullClauses : CNF (XorSATVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i + 1)).flatMap fun t ↦
        (allEdges.filter fun e ↦ decide (IsConvexHullEdge P e)).map fun e ↦
          [(XorSATVar.edge i t e, true)]
  let xorEqs : ParitySystem (XorSATVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun t ↦
        allEdges.map fun e ↦
          { vars := insert (XorSATVar.edge i t.castSucc e)
              (insert (XorSATVar.edge i t.succ e)
                ((quadsWithDiag P e).image (XorSATVar.flip i t)))
            rhs := false }
  { cnf := initClauses ++ precondClauses ++ targetClauses ++ amoClauses ++ hullClauses
    parity := xorEqs }

/-- **Soundness and completeness of the Section 3.1 XOR-SAT formulation (`main.tex:138-169`)**:
for any `m > 0` triangulations `T` and flip budgets `d`, `xorSATSystem T d` is satisfiable iff
there exists a central triangulation `C` with `ParallelFlipReach hP (d i) (T i) C` for all `i`. -/
theorem xorSATSystem_satisfiable_iff {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (d : Fin m → ℕ) (hm : 0 < m) :
    (xorSATSystem T d).Satisfiable ↔
      ∃ C : Triangulation P, ∀ i : Fin m, ParallelFlipReach hP (d i) (T i) C := by
  classical
  constructor
  · rintro ⟨σ, hcnf, hpar⟩
    simp only [xorSATSystem, CNF.eval_append, Bool.and_eq_true] at hcnf
    obtain ⟨⟨⟨⟨hinit, hpre⟩, htgt⟩, hamo⟩, _⟩ := hcnf
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_left] at hinit
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_imp, List.mem_singleton,
      forall_eq] at hpre
    simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList, Finset.mem_univ,
      true_implies, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
      Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at htgt
    simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, true_implies, CNF.eval_atMostOne,
      List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hamo
    -- Extract the XOR equation for each `(i, t, e)`.
    have hxor : ∀ (i : Fin m) (t : Fin (d i)) (e : Sym2 P),
        (σ (XorSATVar.edge i t.castSucc e) ^^
          σ (XorSATVar.edge i t.succ e) ^^
          parityOn (quadsWithDiag P e) (fun q ↦ σ (XorSATVar.flip i t q))) = false := by
      intro i t e
      let eq : ParityEquation (XorSATVar P d) :=
        { vars := insert (XorSATVar.edge i t.castSucc e)
            (insert (XorSATVar.edge i t.succ e)
              ((quadsWithDiag P e).image (XorSATVar.flip i t)))
          rhs := false }
      have heq_mem : eq ∈ (xorSATSystem T d).parity := by
        simp only [xorSATSystem, List.mem_flatMap, List.mem_map, List.mem_finRange,
          Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨i, t, e, rfl⟩
      have hholds := hpar eq heq_mem
      have hne1 : XorSATVar.edge i t.castSucc e ∉
          insert (XorSATVar.edge i t.succ e)
            ((quadsWithDiag P e).image (XorSATVar.flip i t)) := by
        simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨fun h ↦ ?_, fun _ _ h ↦ by cases h⟩
        injection h with _ ht _
        have hlt : t.castSucc.1 < t.succ.1 := by simp
        rw [ht] at hlt; exact lt_irrefl _ hlt
      have hne2 : XorSATVar.edge i t.succ e ∉
          (quadsWithDiag P e).image (XorSATVar.flip i t) := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact fun _ _ h ↦ by cases h
      have hpar_img :
          parityOn ((quadsWithDiag P e).image (XorSATVar.flip i t)) σ =
          parityOn (quadsWithDiag P e) (fun q ↦ σ (XorSATVar.flip i t q)) := by
        rw [parityOn_eq_sum, parityOn_eq_sum]
        exact Finset.sum_image fun a _ b _ h ↦ by injection h
      have hfull : parityOn eq.vars σ = false := hholds
      simp only [eq] at hfull
      rw [parityOn_insert hne1, parityOn_insert hne2, hpar_img] at hfull
      simpa [Bool.xor_assoc] using hfull
    -- By induction on `s ≤ d i`, build a triangulation `τ` reachable in `s` steps matching `σ`.
    have hreach : ∀ (i : Fin m) (s : ℕ) (hs : s ≤ d i),
        ∃ Ts : Triangulation P,
          ParallelFlipReach hP s (T i) Ts ∧
          ∀ e : Sym2 P, σ (XorSATVar.edge i ⟨s, by omega⟩ e) = true ↔ e ∈ Ts.edgeFinset := by
      intro i s
      induction s with
      | zero =>
        intro _
        refine ⟨T i, ParallelFlipReach.refl (T i), fun e ↦ ?_⟩
        have h0 := hinit i e
        change σ (XorSATVar.edge i ⟨0, by omega⟩ e) = _ at h0
        rw [h0]
        let : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
        exact decide_eq_true_iff
      | succ s ih =>
        intro hs
        obtain ⟨Ts, hTs_reach, hTs_edges⟩ := ih (by omega)
        let t : Fin (d i) := ⟨s, by omega⟩
        let Ft : Finset (ConvexEmptyQuad P) :=
          Finset.univ.filter fun q ↦ σ (XorSATVar.flip i t q) = true
        have hFt_fl : ∀ q ∈ Ft, IsFlippableIn Ts q := fun q hq ↦ isFlippableIn_iff.mpr fun b hb ↦ by
          have hσq : σ (XorSATVar.flip i t q) = true := (Finset.mem_filter.mp hq).2
          have hσb : σ (XorSATVar.edge i t.castSucc b) = true := hpre i t q b hb hσq
          exact (hTs_edges b).mp hσb
        have hFt_amo : TriangleAMO Ft := by
          intro tri htri q₁ hq₁ q₂ hq₂ h1 h2
          have hσ1 : σ (XorSATVar.flip i t q₁) = true := (Finset.mem_filter.mp hq₁).2
          have hσ2 : σ (XorSATVar.flip i t q₂) = true := (Finset.mem_filter.mp hq₂).2
          have heq := hamo i t tri htri (XorSATVar.flip i t q₁) ⟨q₁, h1, rfl⟩
            (XorSATVar.flip i t q₂) ⟨q₂, h2, rfl⟩ hσ1 hσ2
          injection heq
        have hFt_valid : IsValidParallelFlip Ts Ft :=
          (triangleAMO_iff_isValidParallelFlip hP hFt_fl).mp hFt_amo
        let Ts' := applyParallelFlip hP Ts Ft hFt_valid
        refine ⟨Ts', hTs_reach.trans (parallelFlipReach_one_iff.mpr
          (parallelFlipStep_iff.mpr ⟨Ft, hFt_valid, rfl⟩)), ?_⟩
        intro e
        have hx1 := hxor i t e
        have hx2 := applyParallelFlip_edge_xor hP Ts Ft hFt_valid e
        let : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
        let : DecidableEq (ConvexEmptyQuad P) := Classical.decEq (ConvexEmptyQuad P)
        have hpar_eq : parityOn (quadsWithDiag P e) (fun q ↦ σ (XorSATVar.flip i t q)) =
            parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ Ft)) :=
          parityOn_congr fun q _ ↦ by simp [Ft]
        have hprev : σ (XorSATVar.edge i t.castSucc e) = decide (e ∈ Ts.edgeFinset) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          exact hTs_edges e
        rw [hprev, hpar_eq] at hx1
        have hbool : ∀ a b₁ b₂ p : Bool,
            (a ^^ b₁ ^^ p) = false → (a ^^ b₂ ^^ p) = false → b₁ = b₂ := by decide
        have heq_b : σ (XorSATVar.edge i t.succ e) = decide (e ∈ Ts'.edgeFinset) :=
          hbool _ _ _ _ hx1 hx2
        change σ (XorSATVar.edge i t.succ e) = true ↔ e ∈ Ts'.edgeFinset
        rw [heq_b, decide_eq_true_eq]
    -- Extract final triangulations and show they all equal `C = C₀`.
    have hfinal : ∀ i : Fin m, ∃ Ci : Triangulation P,
        ParallelFlipReach hP (d i) (T i) Ci ∧
        ∀ e : Sym2 P, σ (XorSATVar.center e) = true ↔ e ∈ Ci.edgeFinset := by
      intro i
      obtain ⟨Ci, hCi_r, hCi_e⟩ := hreach i (d i) le_rfl
      refine ⟨Ci, hCi_r, fun e ↦ ?_⟩
      have hce := htgt i e
      have hlast : σ (XorSATVar.edge i (Fin.last (d i)) e) = true ↔ e ∈ Ci.edgeFinset := hCi_e e
      rw [← hlast]
      cases h1 : σ (XorSATVar.center e) <;>
      cases h2 : σ (XorSATVar.edge i (Fin.last (d i)) e) <;>
      simp_all
    let i₀ : Fin m := ⟨0, hm⟩
    obtain ⟨C, -, hC_edges⟩ := hfinal i₀
    refine ⟨C, fun i ↦ ?_⟩
    obtain ⟨Ci, hCi_r, hCi_edges⟩ := hfinal i
    have hEq : Ci = C := by
      apply Triangulation.edgeFinset_ext
      ext e
      rw [← hCi_edges e, ← hC_edges e]
    exact hEq ▸ hCi_r
  · -- Completeness: extract flip sequences from `ParallelFlipReach` and construct `σ`.
    rintro ⟨C, hC⟩
    have hseq : ∀ (k : ℕ) (T₁ T₂ : Triangulation P), ParallelFlipReach hP k T₁ T₂ →
        ∃ (τ : Fin (k + 1) → Triangulation P) (F : Fin k → Finset (ConvexEmptyQuad P))
          (hF : ∀ t : Fin k, IsValidParallelFlip (τ t.castSucc) (F t)),
          τ 0 = T₁ ∧ τ (Fin.last k) = T₂ ∧
          ∀ t : Fin k, applyParallelFlip hP (τ t.castSucc) (F t) (hF t) = τ t.succ := by
      intro k
      induction k with
      | zero =>
        intro T₁ T₂ hr
        cases hr with
        | refl =>
          exact ⟨fun _ ↦ T₁, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, rfl, rfl,
            fun t ↦ Fin.elim0 t⟩
      | succ k ih =>
        intro T₁ T₂ hr
        cases hr with
        | step hstep hrest =>
          obtain ⟨F₀, hF₀, hTmid⟩ := parallelFlipStep_iff.mp hstep
          obtain ⟨τ', F', hF', h0', hlast', hstep'⟩ := ih _ T₂ hrest
          refine ⟨Fin.cons T₁ τ', Fin.cons F₀ F', ?_, rfl, hlast', ?_⟩
          · intro t
            refine Fin.cases ?_ (fun j ↦ hF' j) t
            simpa using hF₀
          · intro t
            refine Fin.cases ?_ (fun j ↦ hstep' j) t
            simpa [h0'] using hTmid
    let seq := fun i : Fin m ↦ hseq (d i) (T i) C (hC i)
    let τ : ∀ i : Fin m, Fin (d i + 1) → Triangulation P := fun i ↦ (seq i).choose
    let F : ∀ i : Fin m, Fin (d i) → Finset (ConvexEmptyQuad P) :=
      fun i ↦ (seq i).choose_spec.choose
    have hF : ∀ (i : Fin m) (t : Fin (d i)), IsValidParallelFlip (τ i t.castSucc) (F i t) :=
      fun i ↦ (seq i).choose_spec.choose_spec.choose
    have hτ0 : ∀ i, τ i 0 = T i :=
      fun i ↦ (seq i).choose_spec.choose_spec.choose_spec.1
    have hτlast : ∀ i, τ i (Fin.last (d i)) = C :=
      fun i ↦ (seq i).choose_spec.choose_spec.choose_spec.2.1
    have hτstep : ∀ (i : Fin m) (t : Fin (d i)),
        applyParallelFlip hP (τ i t.castSucc) (F i t) (hF i t) = τ i t.succ :=
      fun i ↦ (seq i).choose_spec.choose_spec.choose_spec.2.2
    let σ : XorSATVar P d → Bool
      | XorSATVar.edge i t e => decide (e ∈ (τ i t).edgeFinset)
      | XorSATVar.flip i t q => decide (q ∈ F i t)
      | XorSATVar.center e => decide (e ∈ C.edgeFinset)
    refine ⟨σ, ?_, ?_⟩
    · simp only [xorSATSystem, CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
          Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_left]
        intro i e
        simp [σ, hτ0 i]
      · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
          Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_imp, List.mem_singleton,
          forall_eq]
        intro i t q b hb hqF
        simp only [σ, decide_eq_true_eq] at hqF ⊢
        exact isFlippableIn_iff.mp ((hF i t).flippable hqF) hb
      · simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList,
          Finset.mem_univ, true_implies, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Bool.and_eq_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        intro i e
        simp only [σ, hτlast i]
        cases decide (e ∈ C.edgeFinset) <;> simp
      · simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList,
          Finset.mem_powersetCard, Finset.subset_univ, true_and, true_implies, CNF.eval_atMostOne,
          List.mem_map, List.mem_filter, Finset.mem_univ, decide_eq_true_eq]
        intro i t tri htri
        rintro _ ⟨q₁, h1, rfl⟩ _ ⟨q₂, h2, rfl⟩ hσ1 hσ2
        simp only [σ, decide_eq_true_eq] at hσ1 hσ2
        have hamo := (triangleAMO_iff_isValidParallelFlip hP
          (fun _ hq ↦ (hF i t).flippable hq)).mpr (hF i t)
        rw [hamo tri htri q₁ hσ1 q₂ hσ2 h1 h2]
      · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
          List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, true_implies,
          decide_eq_true_eq, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_left]
        intro i t e hch
        simp [σ, hch.mem_triangulation hP (τ i t)]
    · intro eq heq
      simp only [xorSATSystem, List.mem_flatMap, List.mem_map, List.mem_finRange,
        Finset.mem_toList, Finset.mem_univ, true_and] at heq
      rcases heq with ⟨i, t, e, rfl⟩
      have hne1 : XorSATVar.edge i t.castSucc e ∉
          insert (XorSATVar.edge i t.succ e)
            ((quadsWithDiag P e).image (XorSATVar.flip i t)) := by
        simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨fun h ↦ ?_, fun _ _ h ↦ by cases h⟩
        injection h with _ ht _
        have hlt : t.castSucc.1 < t.succ.1 := by simp
        rw [ht] at hlt; exact lt_irrefl _ hlt
      have hne2 : XorSATVar.edge i t.succ e ∉
          (quadsWithDiag P e).image (XorSATVar.flip i t) := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact fun _ _ h ↦ by cases h
      have hpar_img :
          parityOn ((quadsWithDiag P e).image (XorSATVar.flip i t)) σ =
          parityOn (quadsWithDiag P e) (fun q ↦ decide (q ∈ F i t)) := by
        rw [parityOn_eq_sum, parityOn_eq_sum]
        exact Finset.sum_image fun a _ b _ h ↦ by injection h
      change parityOn _ σ = false
      rw [parityOn_insert hne1, parityOn_insert hne2, hpar_img, ← Bool.xor_assoc]
      have hx := applyParallelFlip_edge_xor hP (τ i t.castSucc) (F i t) (hF i t) e
      rw [hτstep i t] at hx
      convert hx

/-! ### Iterative BFS Reachability Pruning (`might` array, `main.tex:171-172, 234-238`) -/

/-- One breadth-first reachability expansion step: adds every diagonal `d'` of a convex empty
quadrilateral `q` whose 4 boundary edges and opposite diagonal `d` are already in `S`. -/
noncomputable def edgeReachStep (P : Finset Point2D) (S : Finset (Sym2 P)) : Finset (Sym2 P) :=
  let _ := Classical.decPred (fun e : Sym2 P ↦
    e ∈ S ∨ ∃ q : ConvexEmptyQuad P, q.boundaryEdges ⊆ S ∧
      ∃ d ∈ q.diagFinset, d ∈ S ∧ e = q.otherDiag d)
  Finset.univ.filter fun e ↦
    e ∈ S ∨ ∃ q : ConvexEmptyQuad P, q.boundaryEdges ⊆ S ∧
      ∃ d ∈ q.diagFinset, d ∈ S ∧ e = q.otherDiag d

theorem mem_edgeReachStep_iff {P : Finset Point2D} {S : Finset (Sym2 P)} {e : Sym2 P} :
    e ∈ edgeReachStep P S ↔
      e ∈ S ∨ ∃ q : ConvexEmptyQuad P, q.boundaryEdges ⊆ S ∧
        ∃ d ∈ q.diagFinset, d ∈ S ∧ e = q.otherDiag d := by
  classical
  simp [edgeReachStep]

theorem subset_edgeReachStep (P : Finset Point2D) (S : Finset (Sym2 P)) :
    S ⊆ edgeReachStep P S := by
  classical
  intro e he
  simp [edgeReachStep, he]

/-- The set of edges reachable within `s` steps of the iterative BFS starting from `T.edgeFinset`
(`main.tex:172, 341-342`). -/
noncomputable def edgeReachSet (P : Finset Point2D) (T : Triangulation P) : ℕ → Finset (Sym2 P)
  | 0 => T.edgeFinset
  | s + 1 => edgeReachStep P (edgeReachSet P T s)

theorem edgeReachSet_mono (P : Finset Point2D) (T : Triangulation P) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    edgeReachSet P T s₁ ⊆ edgeReachSet P T s₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (ih (Nat.le_add_right s₁ k)).trans (subset_edgeReachStep P _)

/-- The theoretical minimum flip distance `might[e][i]` (`main.tex:172, 234`) at which edge `e`
can first appear starting from `T` (`⊤` if never reachable by the BFS). -/
noncomputable def mightDist (P : Finset Point2D) (T : Triangulation P) (e : Sym2 P) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ s : ℕ, n = (s : ℕ∞) ∧ e ∈ edgeReachSet P T s}

theorem mightDist_le_iff {P : Finset Point2D} {T : Triangulation P} {e : Sym2 P} {s : ℕ} :
    mightDist P T e ≤ s ↔ e ∈ edgeReachSet P T s := by
  constructor
  · intro hle
    unfold mightDist at hle
    by_cases hne : {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ e ∈ edgeReachSet P T m}.Nonempty
    · obtain ⟨m, hm, hmem⟩ := csInf_mem hne
      rw [hm] at hle
      exact edgeReachSet_mono P T (Nat.cast_le.mp hle) hmem
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at hle
      exact absurd hle (by simp)
  · intro hmem
    exact sInf_le ⟨s, rfl, hmem⟩

/-- **Reachability pruning soundness (`main.tex:172`)**: if `T'` is reachable from `T` in `s`
parallel flip rounds, then every edge `e ∈ T'.edgeFinset` satisfies `mightDist P T e ≤ s`. -/
theorem mightDist_le_of_parallelFlipReach {P : Finset Point2D} (hP : InGeneralPosition P)
    {s : ℕ} {T T' : Triangulation P} (hr : ParallelFlipReach hP s T T') :
    T'.edgeFinset ⊆ edgeReachSet P T s := by
  classical
  have hrev : ∀ (k : ℕ) (T₁ T₂ : Triangulation P), ParallelFlipReach hP k T₁ T₂ →
      ∀ S : Finset (Sym2 P), T₁.edgeFinset ⊆ S →
        T₂.edgeFinset ⊆ Nat.iterate (edgeReachStep P) k S := by
    intro k
    induction k with
    | zero =>
      intro T₁ T₂ h S hS
      cases h with
      | refl => simpa using hS
    | succ k ih =>
      intro T₁ T₂ h S hS
      cases h with
      | step hstep hrest =>
        obtain ⟨F, hF, rfl⟩ := parallelFlipStep_iff.mp hstep
        have hstep_sub : (applyParallelFlip hP T₁ F hF).edgeFinset ⊆ edgeReachStep P S := by
          rw [applyParallelFlip_edgeFinset]
          intro e he
          simp only [edgeReachStep, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at he
          rcases he with ⟨he1, _⟩ | ⟨q, hqF, rfl⟩
          · exact Or.inl (hS he1)
          · right
            have hp := (hF.flippable hqF).presentDiag_spec hP
            have ha := (hF.flippable hqF).absentDiag_spec hP
            refine ⟨q, (isFlippableIn_iff.mp (hF.flippable hqF)).trans hS, q.presentDiag T₁,
              q.mem_diagFinset.mpr hp.1, hS hp.2,
              (q.otherDiag_eq_of_mem_ne hP hp.1 ha.1 ha.2.2.1).symm⟩
        rw [Function.iterate_succ_apply]
        exact ih _ _ hrest (edgeReachStep P S) hstep_sub
  have hiter : ∀ k, edgeReachSet P T k = Nat.iterate (edgeReachStep P) k T.edgeFinset := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [edgeReachSet, ih, Function.iterate_succ_apply']
  rw [hiter s]
  exact hrev s T T' hr T.edgeFinset Subset.rfl

/-- **Soundness of `might`-pruning in `xorSATSystem` (`main.tex:172`)**: in any satisfying
assignment `σ` of `xorSATSystem T d`, each `edge i t e` with `(t : ℕ∞) < mightDist P (T i) e`
must be `false` (so omitting / fixing those variables to `false` preserves satisfiability). -/
theorem xorSATSystem_pruning_sound {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (d : Fin m → ℕ)
    {σ : XorSATVar P d → Bool} (hσ : (xorSATSystem T d).Holds σ)
    (i : Fin m) (t : Fin (d i + 1)) (e : Sym2 P)
    (hlt : (t.1 : ℕ∞) < mightDist P (T i) e) :
    σ (XorSATVar.edge i t e) = false := by
  classical
  obtain ⟨hcnf, hpar⟩ := hσ
  simp only [xorSATSystem, CNF.eval_append, Bool.and_eq_true] at hcnf
  obtain ⟨⟨⟨⟨hinit, hpre⟩, _⟩, hamo⟩, _⟩ := hcnf
  simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_left] at hinit
  simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_imp, List.mem_singleton,
    forall_eq] at hpre
  simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, true_implies, CNF.eval_atMostOne,
    List.mem_map, List.mem_filter, Finset.mem_univ, decide_eq_true_eq] at hamo
  have hxor : ∀ (s : Fin (d i)) (e' : Sym2 P),
      (σ (XorSATVar.edge i s.castSucc e') ^^
        σ (XorSATVar.edge i s.succ e') ^^
        parityOn (quadsWithDiag P e') (fun q ↦ σ (XorSATVar.flip i s q))) = false := by
    intro s e'
    let eq : ParityEquation (XorSATVar P d) :=
      { vars := insert (XorSATVar.edge i s.castSucc e')
          (insert (XorSATVar.edge i s.succ e')
            ((quadsWithDiag P e').image (XorSATVar.flip i s)))
        rhs := false }
    have heq_mem : eq ∈ (xorSATSystem T d).parity := by
      simp only [xorSATSystem, List.mem_flatMap, List.mem_map, List.mem_finRange,
        Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨i, s, e', rfl⟩
    have hholds := hpar eq heq_mem
    have hne1 : XorSATVar.edge i s.castSucc e' ∉
        insert (XorSATVar.edge i s.succ e')
          ((quadsWithDiag P e').image (XorSATVar.flip i s)) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨fun h ↦ ?_, fun _ _ h ↦ by cases h⟩
      injection h with _ ht _
      have hlt' : s.castSucc.1 < s.succ.1 := by simp
      rw [ht] at hlt'; exact lt_irrefl _ hlt'
    have hne2 : XorSATVar.edge i s.succ e' ∉
        (quadsWithDiag P e').image (XorSATVar.flip i s) := by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun _ _ h ↦ by cases h
    have hpar_img :
        parityOn ((quadsWithDiag P e').image (XorSATVar.flip i s)) σ =
        parityOn (quadsWithDiag P e') (fun q ↦ σ (XorSATVar.flip i s q)) := by
      rw [parityOn_eq_sum, parityOn_eq_sum]
      exact Finset.sum_image fun a _ b _ h ↦ by injection h
    have hfull : parityOn eq.vars σ = false := hholds
    simp only [eq] at hfull
    rw [parityOn_insert hne1, parityOn_insert hne2, hpar_img] at hfull
    simpa [Bool.xor_assoc] using hfull
  have hreach : ∀ (s : ℕ) (hs : s ≤ d i),
      ∃ Ts : Triangulation P,
        ParallelFlipReach hP s (T i) Ts ∧
        ∀ e' : Sym2 P, σ (XorSATVar.edge i ⟨s, by omega⟩ e') = true ↔ e' ∈ Ts.edgeFinset := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨T i, ParallelFlipReach.refl (T i), fun e' ↦ ?_⟩
      have h0 := hinit i e'
      change σ (XorSATVar.edge i ⟨0, by omega⟩ e') = _ at h0
      rw [h0]
      let : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
      exact decide_eq_true_iff
    | succ s ih =>
      intro hs
      obtain ⟨Ts, hTs_r, hTs_e⟩ := ih (by omega)
      let st : Fin (d i) := ⟨s, by omega⟩
      let Ft : Finset (ConvexEmptyQuad P) :=
        Finset.univ.filter fun q ↦ σ (XorSATVar.flip i st q) = true
      have hFt_fl : ∀ q ∈ Ft, IsFlippableIn Ts q := fun q hq ↦ isFlippableIn_iff.mpr fun b hb ↦ by
        have hσb : σ (XorSATVar.edge i st.castSucc b) = true :=
          hpre i st q b hb (Finset.mem_filter.mp hq).2
        exact (hTs_e b).mp hσb
      have hFt_amo : TriangleAMO Ft := by
        intro tri htri q₁ hq₁ q₂ hq₂ h1 h2
        have heq := hamo i st tri htri (XorSATVar.flip i st q₁) ⟨q₁, h1, rfl⟩
          (XorSATVar.flip i st q₂) ⟨q₂, h2, rfl⟩
          (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
        injection heq
      have hFt_v := (triangleAMO_iff_isValidParallelFlip hP hFt_fl).mp hFt_amo
      let Ts' := applyParallelFlip hP Ts Ft hFt_v
      refine ⟨Ts', hTs_r.trans (parallelFlipReach_one_iff.mpr
        (parallelFlipStep_iff.mpr ⟨Ft, hFt_v, rfl⟩)), fun e' ↦ ?_⟩
      have hx1 := hxor st e'
      have hx2 := applyParallelFlip_edge_xor hP Ts Ft hFt_v e'
      let : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
      let : DecidableEq (ConvexEmptyQuad P) := Classical.decEq (ConvexEmptyQuad P)
      have hpar_eq : parityOn (quadsWithDiag P e') (fun q ↦ σ (XorSATVar.flip i st q)) =
          parityOn (quadsWithDiag P e') (fun q ↦ decide (q ∈ Ft)) :=
        parityOn_congr fun q _ ↦ by simp [Ft]
      have hprev : σ (XorSATVar.edge i st.castSucc e') = decide (e' ∈ Ts.edgeFinset) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact hTs_e e'
      rw [hprev, hpar_eq] at hx1
      have hbool : ∀ a b₁ b₂ p : Bool,
          (a ^^ b₁ ^^ p) = false → (a ^^ b₂ ^^ p) = false → b₁ = b₂ := by decide
      have heq_b : σ (XorSATVar.edge i st.succ e') = decide (e' ∈ Ts'.edgeFinset) :=
        hbool _ _ _ _ hx1 hx2
      change σ (XorSATVar.edge i st.succ e') = true ↔ e' ∈ Ts'.edgeFinset
      rw [heq_b, decide_eq_true_eq]
  obtain ⟨Tt, hTt_r, hTt_e⟩ := hreach t.1 (by omega)
  have hsub := mightDist_le_of_parallelFlipReach hP hTt_r
  have hnot : e ∉ Tt.edgeFinset := fun he ↦
    not_le_of_gt hlt (mightDist_le_iff.mpr (hsub he))
  have heq := hTt_e e
  have ht_eq : (⟨t.1, by omega⟩ : Fin (d i + 1)) = t := Fin.ext rfl
  rw [ht_eq] at heq
  cases h : σ (XorSATVar.edge i t e)
  · rfl
  · exact absurd (heq.mp h) hnot

end Papers.arxiv_2603_22456
