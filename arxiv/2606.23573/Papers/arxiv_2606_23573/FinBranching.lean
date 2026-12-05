module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berardi, Ugo de' Liguoro, Daisuke
   Kimura, Daniel Osorio-Valencia, "An Infinitary Lambda Calculus with Global Trace Condition
   (Extended Abstract)", arXiv:2606.23573, https://arxiv.org/abs/2606.23573. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23573.DeepRed
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite `cond`-Branching and Right-Substitution under `DeepRed`

This module defines finite `cond`-branching `FinCondBranching t` (finitely many positions of
`cond`-depth `≤ k` for every `k : ℕ`), proves its invariance under `DeepRed` reductions and
substitution, and establishes right-substitution closure `DeepRed.subst_right` for terms with
finite `cond`-branching.

## Main definitions

- `Term.depthLeSet`: positions of `t` with `cond`-depth `≤ k`.
- `FinCondBranching`: finiteness of `t.depthLeSet k` for all `k`.

## Main results

- `FinCondBranching.simulSubst`, `FinCondBranching.subst`: substitution preserves finite
  `cond`-branching.
- `ReducesAt.depthLeSet_eq`, `DeepRed.depthLeSet_eq`: reductions strictly below `cond`-depth `k`
  leave `depthLeSet k` unchanged.
- `ReducesAt.finCondBranching`, `DeepRed.finCondBranching`: reduction preserves finite
  `cond`-branching.
- `DeepRed.subst_right`: if `FinCondBranching body` and `DeepRed c u u'`, then
  `DeepRed c (body.subst x u) (body.subst x u')`.
-/

namespace Papers.arxiv_2606_23573

public section

/-! ### Finite `cond`-Branching (`FinCondBranching`) -/

namespace Term

/-- The set of valid positions of `t` with `cond`-depth `≤ k`. -/
def depthLeSet (k : ℕ) (t : Term) : Set Pos :=
  { p : Pos | t.IsPos p ∧ t.condDepth p ≤ k }

theorem depthLeSet_var (k : ℕ) (x : Var) : (var x).depthLeSet k = {[]} := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_var_iff, Set.mem_singleton_iff]
  constructor
  · exact And.left
  · rintro rfl; exact ⟨rfl, by simp⟩

theorem depthLeSet_zero (k : ℕ) : zero.depthLeSet k = {[]} := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_zero_iff, Set.mem_singleton_iff]
  constructor
  · exact And.left
  · rintro rfl; exact ⟨rfl, by simp⟩

theorem depthLeSet_succ (k : ℕ) (t : Term) :
    (succ t).depthLeSet k = {[]} ∪ (List.cons false) '' t.depthLeSet k := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_succ_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨rfl | ⟨q, rfl, hq⟩, hcd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, ⟨hq, by simpa using hcd⟩, rfl⟩
  · rintro (rfl | ⟨q, ⟨hq, hcd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr ⟨q, rfl, hq⟩, by simpa using hcd⟩

theorem depthLeSet_abs (k : ℕ) (x : Var) (A : SimpleType) (t : Term) :
    (abs x A t).depthLeSet k = {[]} ∪ (List.cons false) '' t.depthLeSet k := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_abs_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨rfl | ⟨q, rfl, hq⟩, hcd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, ⟨hq, by simpa using hcd⟩, rfl⟩
  · rintro (rfl | ⟨q, ⟨hq, hcd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr ⟨q, rfl, hq⟩, by simpa using hcd⟩

theorem depthLeSet_app (k : ℕ) (t s : Term) :
    (app t s).depthLeSet k =
      {[]} ∪ (List.cons false) '' t.depthLeSet k ∪ (List.cons true) '' s.depthLeSet k := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_app_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨rfl | ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩, hcd⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨q, ⟨hq, by simpa using hcd⟩, rfl⟩)
    · exact Or.inr ⟨q, ⟨hq, by simpa using hcd⟩, rfl⟩
  · rintro ((rfl | ⟨q, ⟨hq, hcd⟩, rfl⟩) | ⟨q, ⟨hq, hcd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr (Or.inl ⟨q, rfl, hq⟩), by simpa using hcd⟩
    · exact ⟨Or.inr (Or.inr ⟨q, rfl, hq⟩), by simpa using hcd⟩

theorem depthLeSet_cond_zero (t s : Term) :
    (cond t s).depthLeSet 0 = {[]} ∪ (List.cons false) '' t.depthLeSet 0 := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_cond_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨rfl | ⟨q, rfl, hq⟩ | ⟨q, rfl, _⟩, hcd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, ⟨hq, by simpa using hcd⟩, rfl⟩
    · simp only [condDepth_cond_true] at hcd; omega
  · rintro (rfl | ⟨q, ⟨hq, hcd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr (Or.inl ⟨q, rfl, hq⟩), by simpa using hcd⟩

theorem depthLeSet_cond_succ (k : ℕ) (t s : Term) :
    (cond t s).depthLeSet (k + 1) =
      {[]} ∪ (List.cons false) '' t.depthLeSet (k + 1) ∪ (List.cons true) '' s.depthLeSet k := by
  ext p
  simp only [depthLeSet, Set.mem_ofPred_eq, isPos_cond_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨rfl | ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩, hcd⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨q, ⟨hq, by simpa using hcd⟩, rfl⟩)
    · simp only [condDepth_cond_true] at hcd
      exact Or.inr ⟨q, ⟨hq, by omega⟩, rfl⟩
  · rintro ((rfl | ⟨q, ⟨hq, hcd⟩, rfl⟩) | ⟨q, ⟨hq, hcd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr (Or.inl ⟨q, rfl, hq⟩), by simpa using hcd⟩
    · exact ⟨Or.inr (Or.inr ⟨q, rfl, hq⟩), by simp only [condDepth_cond_true]; omega⟩

end Term

/-- A term has finite `cond`-branching if for every `k : ℕ` it has only finitely many positions
of `cond`-depth `≤ k`. -/
@[expose] def FinCondBranching (t : Term) : Prop :=
  ∀ k : ℕ, (t.depthLeSet k).Finite

theorem finCondBranching_var (x : Var) : FinCondBranching (Term.var x) := fun k => by
  rw [Term.depthLeSet_var]; exact Set.finite_singleton _

theorem finCondBranching_zero : FinCondBranching Term.zero := fun k => by
  rw [Term.depthLeSet_zero]; exact Set.finite_singleton _

theorem finCondBranching_succ_iff {t : Term} :
    FinCondBranching (Term.succ t) ↔ FinCondBranching t := by
  constructor
  · intro h k
    have hsub : (List.cons false) '' t.depthLeSet k ⊆ (Term.succ t).depthLeSet k := by
      rw [Term.depthLeSet_succ]; exact Set.subset_union_right
    exact Set.Finite.of_finite_image ((h k).subset hsub)
      (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
  · intro h k
    rw [Term.depthLeSet_succ]
    exact (Set.finite_singleton _).union ((h k).image _)

theorem finCondBranching_abs_iff {x : Var} {A : SimpleType} {t : Term} :
    FinCondBranching (Term.abs x A t) ↔ FinCondBranching t := by
  constructor
  · intro h k
    have hsub : (List.cons false) '' t.depthLeSet k ⊆ (Term.abs x A t).depthLeSet k := by
      rw [Term.depthLeSet_abs]; exact Set.subset_union_right
    exact Set.Finite.of_finite_image ((h k).subset hsub)
      (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
  · intro h k
    rw [Term.depthLeSet_abs]
    exact (Set.finite_singleton _).union ((h k).image _)

theorem finCondBranching_app_iff {t s : Term} :
    FinCondBranching (Term.app t s) ↔ FinCondBranching t ∧ FinCondBranching s := by
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have hsub : (List.cons false) '' t.depthLeSet k ⊆ (Term.app t s).depthLeSet k := by
        rw [Term.depthLeSet_app]
        exact Set.subset_union_of_subset_left Set.subset_union_right _
      exact Set.Finite.of_finite_image ((h k).subset hsub)
        (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
    · have hsub : (List.cons true) '' s.depthLeSet k ⊆ (Term.app t s).depthLeSet k := by
        rw [Term.depthLeSet_app]; exact Set.subset_union_right
      exact Set.Finite.of_finite_image ((h k).subset hsub)
        (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
  · rintro ⟨ht, hs⟩ k
    rw [Term.depthLeSet_app]
    exact ((Set.finite_singleton _).union ((ht k).image _)).union ((hs k).image _)

theorem finCondBranching_cond_iff {t s : Term} :
    FinCondBranching (Term.cond t s) ↔ FinCondBranching t ∧ FinCondBranching s := by
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · cases k with
      | zero =>
        have hsub : (List.cons false) '' t.depthLeSet 0 ⊆ (Term.cond t s).depthLeSet 0 := by
          rw [Term.depthLeSet_cond_zero]; exact Set.subset_union_right
        exact Set.Finite.of_finite_image ((h 0).subset hsub)
          (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
      | succ k =>
        have hsub : (List.cons false) '' t.depthLeSet (k + 1) ⊆
            (Term.cond t s).depthLeSet (k + 1) := by
          rw [Term.depthLeSet_cond_succ]
          exact Set.subset_union_of_subset_left Set.subset_union_right _
        exact Set.Finite.of_finite_image ((h (k + 1)).subset hsub)
          (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
    · have hsub : (List.cons true) '' s.depthLeSet k ⊆ (Term.cond t s).depthLeSet (k + 1) := by
        rw [Term.depthLeSet_cond_succ]; exact Set.subset_union_right
      exact Set.Finite.of_finite_image ((h (k + 1)).subset hsub)
        (fun _ _ _ _ hEq => (List.cons.inj hEq).2)
  · rintro ⟨ht, hs⟩ k
    cases k with
    | zero =>
      rw [Term.depthLeSet_cond_zero]
      exact (Set.finite_singleton _).union ((ht 0).image _)
    | succ k =>
      rw [Term.depthLeSet_cond_succ]
      exact ((Set.finite_singleton _).union ((ht (k + 1)).image _)).union ((hs k).image _)

theorem finCondBranching_applyList_iff {t : Term} {args : List Term} :
    FinCondBranching (Term.applyList t args) ↔
      FinCondBranching t ∧ ∀ a ∈ args, FinCondBranching a := by
  induction args generalizing t with
  | nil => simp
  | cons a rest ih =>
    simp only [Term.applyList_cons, ih, finCondBranching_app_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨ht, ha⟩, hrest⟩
      refine ⟨ht, fun b hb => ?_⟩
      rcases hb with rfl | hb'
      · exact ha
      · exact hrest b hb'
    · rintro ⟨ht, hall⟩
      exact ⟨⟨ht, hall a (Or.inl rfl)⟩, fun b hb => hall b (Or.inr hb)⟩

private lemma ncard_image_cons_lt {b : Bool} {S T : Set Pos} (hT : T.Finite)
    (hsub : (List.cons b) '' S ⊆ T) (hnil : [] ∈ T) :
    S.ncard < T.ncard := by
  have himg_eq : ((List.cons b) '' S).ncard = S.ncard :=
    Set.ncard_image_of_injective S (fun _ _ h => (List.cons.inj h).2)
  rw [← himg_eq]
  refine Set.ncard_lt_ncard ?_ hT
  refine ⟨hsub, fun hle => ?_⟩
  obtain ⟨_, _, hEq⟩ := hle hnil
  exact nomatch hEq

private lemma ncard_depth0_succ {t : Term} (hfin : FinCondBranching (Term.succ t)) :
    (t.depthLeSet 0).ncard < ((Term.succ t).depthLeSet 0).ncard := by
  refine ncard_image_cons_lt (b := false) (hfin 0) ?_ ?_
  · rw [Term.depthLeSet_succ]; exact Set.subset_union_right
  · rw [Term.depthLeSet_succ]; exact Or.inl rfl

private lemma ncard_depth0_abs {x : Var} {A : SimpleType} {t : Term}
    (hfin : FinCondBranching (Term.abs x A t)) :
    (t.depthLeSet 0).ncard < ((Term.abs x A t).depthLeSet 0).ncard := by
  refine ncard_image_cons_lt (b := false) (hfin 0) ?_ ?_
  · rw [Term.depthLeSet_abs]; exact Set.subset_union_right
  · rw [Term.depthLeSet_abs]; exact Or.inl rfl

private lemma ncard_depth0_app_left {t s : Term} (hfin : FinCondBranching (Term.app t s)) :
    (t.depthLeSet 0).ncard < ((Term.app t s).depthLeSet 0).ncard := by
  refine ncard_image_cons_lt (b := false) (hfin 0) ?_ ?_
  · rw [Term.depthLeSet_app]; exact Set.subset_union_of_subset_left Set.subset_union_right _
  · rw [Term.depthLeSet_app]; exact Or.inl (Or.inl rfl)

private lemma ncard_depth0_app_right {t s : Term} (hfin : FinCondBranching (Term.app t s)) :
    (s.depthLeSet 0).ncard < ((Term.app t s).depthLeSet 0).ncard := by
  refine ncard_image_cons_lt (b := true) (hfin 0) ?_ ?_
  · rw [Term.depthLeSet_app]; exact Set.subset_union_right
  · rw [Term.depthLeSet_app]; exact Or.inl (Or.inl rfl)

private lemma ncard_depth0_cond_left {t s : Term} (hfin : FinCondBranching (Term.cond t s)) :
    (t.depthLeSet 0).ncard < ((Term.cond t s).depthLeSet 0).ncard := by
  refine ncard_image_cons_lt (b := false) (hfin 0) ?_ ?_
  · rw [Term.depthLeSet_cond_zero]; exact Set.subset_union_right
  · rw [Term.depthLeSet_cond_zero]; exact Or.inl rfl

/-- Simultaneous substitution preserves `FinCondBranching`. -/
theorem FinCondBranching.simulSubst {t : Term} {σ : Var → Term}
    (ht : FinCondBranching t) (hσ : ∀ x ∈ t.fv, FinCondBranching (σ x)) :
    FinCondBranching (t.simulSubst σ) := by
  intro k
  induction k generalizing t σ with
  | zero =>
    suffices ∀ m (u : Term) (τ : Var → Term),
        FinCondBranching u → (∀ x ∈ u.fv, FinCondBranching (τ x)) →
        (u.depthLeSet 0).ncard ≤ m → ((u.simulSubst τ).depthLeSet 0).Finite from
      this (t.depthLeSet 0).ncard t σ ht hσ le_rfl
    intro m
    induction m with
    | zero =>
      intro u _ hu _ hle
      exfalso
      have hpos : 0 < (u.depthLeSet 0).ncard :=
        (Set.ncard_pos (hu 0)).2 ⟨[], ⟨Term.isPos_nil u, by simp⟩⟩
      omega
    | succ m ihm =>
      intro u τ hu hτ hle
      let avoid : Finset Var :=
        u.fvFinset ∪ u.fvFinset.biUnion (fun w => (τ w).fvFinset)
      rcases Term.cases_term_avoid avoid u with ⟨y, rfl⟩ | ⟨y, A, b, hy, rfl⟩ |
          ⟨a, b, rfl⟩ | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [Term.simulSubst_var]; exact hτ y (by simp) 0
      · have hy_b : y ∉ b.fv \ {y} := by simp
        have hy_τ : ∀ w ∈ b.fv, w ≠ y → y ∉ (τ w).fv := by
          intro w hwb hwy hmem
          apply hy
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, ?_, Term.mem_fvFinset.2 hmem⟩)
          rw [Term.mem_fvFinset, Term.fv_abs]
          exact ⟨hwb, hwy⟩
        rw [Term.simulSubst_abs τ y y A b hy_b hy_τ, Term.depthLeSet_abs]
        refine (Set.finite_singleton _).union (Set.Finite.image _ ?_)
        have hlt := ncard_depth0_abs hu
        refine ihm b (Function.update τ y (Term.var y)) (finCondBranching_abs_iff.1 hu)
          (fun w hw => ?_) (by omega)
        by_cases hwy : w = y
        · subst hwy; simp [finCondBranching_var]
        · simp only [Function.update_of_ne hwy]
          exact hτ w (by rw [Term.fv_abs]; exact ⟨hw, hwy⟩)
      · rw [Term.simulSubst_app, Term.depthLeSet_app]
        have ⟨ha, hb⟩ := finCondBranching_app_iff.1 hu
        have hltL := ncard_depth0_app_left hu
        have hltR := ncard_depth0_app_right hu
        refine ((Set.finite_singleton _).union (Set.Finite.image _ ?_)).union
          (Set.Finite.image _ ?_)
        · exact ihm a τ ha (fun w hw => hτ w (by rw [Term.fv_app]; exact Or.inl hw)) (by omega)
        · exact ihm b τ hb (fun w hw => hτ w (by rw [Term.fv_app]; exact Or.inr hw)) (by omega)
      · rw [Term.simulSubst_zero, Term.depthLeSet_zero]; exact Set.finite_singleton _
      · rw [Term.simulSubst_succ, Term.depthLeSet_succ]
        have ha := finCondBranching_succ_iff.1 hu
        have hlt := ncard_depth0_succ hu
        exact (Set.finite_singleton _).union (Set.Finite.image _
          (ihm a τ ha (fun w hw => hτ w (by rw [Term.fv_succ]; exact hw)) (by omega)))
      · rw [Term.simulSubst_cond, Term.depthLeSet_cond_zero]
        have ⟨ha, _⟩ := finCondBranching_cond_iff.1 hu
        have hlt := ncard_depth0_cond_left hu
        exact (Set.finite_singleton _).union (Set.Finite.image _
          (ihm a τ ha (fun w hw => hτ w (by rw [Term.fv_cond]; exact Or.inl hw)) (by omega)))
  | succ k ihk =>
    suffices ∀ m (u : Term) (τ : Var → Term),
        FinCondBranching u → (∀ x ∈ u.fv, FinCondBranching (τ x)) →
        (u.depthLeSet 0).ncard ≤ m → ((u.simulSubst τ).depthLeSet (k + 1)).Finite from
      this (t.depthLeSet 0).ncard t σ ht hσ le_rfl
    intro m
    induction m with
    | zero =>
      intro u _ hu _ hle
      exfalso
      have hpos : 0 < (u.depthLeSet 0).ncard :=
        (Set.ncard_pos (hu 0)).2 ⟨[], ⟨Term.isPos_nil u, by simp⟩⟩
      omega
    | succ m ihm =>
      intro u τ hu hτ hle
      let avoid : Finset Var :=
        u.fvFinset ∪ u.fvFinset.biUnion (fun w => (τ w).fvFinset)
      rcases Term.cases_term_avoid avoid u with ⟨y, rfl⟩ | ⟨y, A, b, hy, rfl⟩ |
          ⟨a, b, rfl⟩ | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [Term.simulSubst_var]; exact hτ y (by simp) (k + 1)
      · have hy_b : y ∉ b.fv \ {y} := by simp
        have hy_τ : ∀ w ∈ b.fv, w ≠ y → y ∉ (τ w).fv := by
          intro w hwb hwy hmem
          apply hy
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, ?_, Term.mem_fvFinset.2 hmem⟩)
          rw [Term.mem_fvFinset, Term.fv_abs]
          exact ⟨hwb, hwy⟩
        rw [Term.simulSubst_abs τ y y A b hy_b hy_τ, Term.depthLeSet_abs]
        refine (Set.finite_singleton _).union (Set.Finite.image _ ?_)
        have hlt := ncard_depth0_abs hu
        refine ihm b (Function.update τ y (Term.var y)) (finCondBranching_abs_iff.1 hu)
          (fun w hw => ?_) (by omega)
        by_cases hwy : w = y
        · subst hwy; simp [finCondBranching_var]
        · simp only [Function.update_of_ne hwy]
          exact hτ w (by rw [Term.fv_abs]; exact ⟨hw, hwy⟩)
      · rw [Term.simulSubst_app, Term.depthLeSet_app]
        have ⟨ha, hb⟩ := finCondBranching_app_iff.1 hu
        have hltL := ncard_depth0_app_left hu
        have hltR := ncard_depth0_app_right hu
        refine ((Set.finite_singleton _).union (Set.Finite.image _ ?_)).union
          (Set.Finite.image _ ?_)
        · exact ihm a τ ha (fun w hw => hτ w (by rw [Term.fv_app]; exact Or.inl hw)) (by omega)
        · exact ihm b τ hb (fun w hw => hτ w (by rw [Term.fv_app]; exact Or.inr hw)) (by omega)
      · rw [Term.simulSubst_zero, Term.depthLeSet_zero]; exact Set.finite_singleton _
      · rw [Term.simulSubst_succ, Term.depthLeSet_succ]
        have ha := finCondBranching_succ_iff.1 hu
        have hlt := ncard_depth0_succ hu
        exact (Set.finite_singleton _).union (Set.Finite.image _
          (ihm a τ ha (fun w hw => hτ w (by rw [Term.fv_succ]; exact hw)) (by omega)))
      · rw [Term.simulSubst_cond, Term.depthLeSet_cond_succ]
        have ⟨ha, hb⟩ := finCondBranching_cond_iff.1 hu
        have hltL := ncard_depth0_cond_left hu
        refine ((Set.finite_singleton _).union (Set.Finite.image _ ?_)).union
          (Set.Finite.image _ ?_)
        · exact ihm a τ ha (fun w hw => hτ w (by rw [Term.fv_cond]; exact Or.inl hw)) (by omega)
        · exact ihk hb (fun w hw => hτ w (by rw [Term.fv_cond]; exact Or.inr hw))

/-- Single substitution preserves `FinCondBranching`. -/
theorem FinCondBranching.subst {t s : Term} (ht : FinCondBranching t) (x : Var)
    (hs : FinCondBranching s) : FinCondBranching (t.subst x s) := by
  rw [Term.subst_eq_simulSubst]
  refine ht.simulSubst (fun w _ => ?_)
  by_cases hwx : w = x
  · subst hwx; simp [hs]
  · simp [hwx, finCondBranching_var]

/-- Contracting a redex at `cond`-depth `> k` leaves `depthLeSet k` completely invariant. -/
theorem ReducesAt.depthLeSet_eq {t t' : Term} {p : Pos} (h : ReducesAt t p t')
    {k : ℕ} (hk : k < t.condDepth p) :
    t.depthLeSet k = t'.depthLeSet k := by
  induction h generalizing k with
  | root _ => simp only [Term.condDepth_nil] at hk; omega
  | abs x A _ ih =>
    rw [Term.depthLeSet_abs, Term.depthLeSet_abs, ih (by simpa using hk)]
  | appL _ ih =>
    rw [Term.depthLeSet_app, Term.depthLeSet_app, ih (by simpa using hk)]
  | appR _ ih =>
    rw [Term.depthLeSet_app, Term.depthLeSet_app, ih (by simpa using hk)]
  | succ _ ih =>
    rw [Term.depthLeSet_succ, Term.depthLeSet_succ, ih (by simpa using hk)]
  | condL _ ih =>
    cases k with
    | zero =>
      rw [Term.depthLeSet_cond_zero, Term.depthLeSet_cond_zero, ih (by simpa using hk)]
    | succ k =>
      rw [Term.depthLeSet_cond_succ, Term.depthLeSet_cond_succ, ih (by simpa using hk)]
  | condR _ ih =>
    cases k with
    | zero =>
      rw [Term.depthLeSet_cond_zero, Term.depthLeSet_cond_zero]
    | succ k =>
      rw [Term.depthLeSet_cond_succ, Term.depthLeSet_cond_succ,
        ih (by simp only [Term.condDepth_cond_true] at hk; omega)]

/-- Any `DeepRed d` reduction with `k < d` leaves `depthLeSet k` completely invariant. -/
theorem DeepRed.depthLeSet_eq {d k : ℕ} {t u : Term} (h : DeepRed d t u) (hk : k < d) :
    t.depthLeSet k = u.depthLeSet k := by
  induction h with
  | refl _ _ => rfl
  | step _ hred hcd ih => exact (ih hk).trans (hred.depthLeSet_eq (lt_of_lt_of_le hk hcd))
  | @limit d' t₁ lim f _ _ htend ih0 _ =>
    ext p
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Term.tendsto_iff_eventually_trunc_eq.1 htend) (p.length + 1))
    have htr := hN N le_rfl
    have hpos := Term.isPos_eq_of_trunc_eq htr
    have hcd := Term.condDepth_eq_of_trunc_eq (Term.trunc_eq_of_trunc_succ_eq htr)
    have hmem : p ∈ (f N).depthLeSet k ↔ p ∈ lim.depthLeSet k := by
      simp only [Term.depthLeSet, Set.mem_ofPred_eq, hpos, hcd]
    rw [ih0 N hk]
    exact hmem

/-- One-step reduction preserves `FinCondBranching`. -/
theorem ReducesAt.finCondBranching {t t' : Term} {p : Pos}
    (h : ReducesAt t p t') (hfin : FinCondBranching t) : FinCondBranching t' := by
  induction h with
  | root hr =>
    rcases hr with ⟨x, A, body, u⟩ | hcond
    · have ⟨habs, hu⟩ := finCondBranching_app_iff.1 hfin
      exact (finCondBranching_abs_iff.1 habs).subst x hu
    · cases hcond with
      | zero u f => exact (finCondBranching_cond_iff.1 (finCondBranching_app_iff.1 hfin).1).1
      | succ u f a =>
        exact finCondBranching_app_iff.2
          ⟨(finCondBranching_cond_iff.1 (finCondBranching_app_iff.1 hfin).1).2,
           finCondBranching_succ_iff.1 (finCondBranching_app_iff.1 hfin).2⟩
  | abs _ _ _ ih => exact finCondBranching_abs_iff.2 (ih (finCondBranching_abs_iff.1 hfin))
  | appL _ ih =>
    have ⟨hl, hr⟩ := finCondBranching_app_iff.1 hfin
    exact finCondBranching_app_iff.2 ⟨ih hl, hr⟩
  | appR _ ih =>
    have ⟨hl, hr⟩ := finCondBranching_app_iff.1 hfin
    exact finCondBranching_app_iff.2 ⟨hl, ih hr⟩
  | succ _ ih => exact finCondBranching_succ_iff.2 (ih (finCondBranching_succ_iff.1 hfin))
  | condL _ ih =>
    have ⟨hl, hr⟩ := finCondBranching_cond_iff.1 hfin
    exact finCondBranching_cond_iff.2 ⟨ih hl, hr⟩
  | condR _ ih =>
    have ⟨hl, hr⟩ := finCondBranching_cond_iff.1 hfin
    exact finCondBranching_cond_iff.2 ⟨hl, ih hr⟩

/-- `DeepRed d` preserves `FinCondBranching`. -/
theorem DeepRed.finCondBranching {d : ℕ} {t u : Term}
    (h : DeepRed d t u) (hfin : FinCondBranching t) : FinCondBranching u := by
  induction h with
  | refl _ _ => exact hfin
  | step _ hred _ ih => exact hred.finCondBranching (ih hfin)
  | @limit d t lim f _ hstep htend ih0 _ =>
    intro k
    let N := k + 1
    have htail : ∀ m, N ≤ m → DeepRed (d + N) (f N) (f m) := by
      intro m hm
      have hEq : m = N + (m - N) := (Nat.add_sub_cancel' hm).symm
      rw [hEq]
      clear hm hEq
      induction (m - N) with
      | zero => exact DeepRed.refl _ _
      | succ j ihj =>
        rw [← Nat.add_assoc]
        exact ihj.trans ((hstep (N + j)).mono (by omega))
    have hlim_eq : lim.depthLeSet k = (f N).depthLeSet k := by
      ext p
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
        ((Term.tendsto_iff_eventually_trunc_eq.1 htend) (p.length + 1))
      let m := max N M
      have htr := hM m (le_max_right _ _)
      have hpos := Term.isPos_eq_of_trunc_eq htr
      have hcd := Term.condDepth_eq_of_trunc_eq (Term.trunc_eq_of_trunc_succ_eq htr)
      have heq_m := (htail m (le_max_left _ _)).depthLeSet_eq (by omega : k < d + N)
      have hmem : p ∈ (f m).depthLeSet k ↔ p ∈ lim.depthLeSet k := by
        simp only [Term.depthLeSet, Set.mem_ofPred_eq, hpos, hcd]
      rw [← hmem, ← heq_m]
    rw [hlim_eq]
    exact ih0 N hfin k

/-! ### Right-Substitution Closure (`DeepRed.subst_right`) -/

private def copyLNView {α : Type} (v : LNRowTerm) : LNView (LNRowTerm ⊕ α) :=
  match v.destView with
  | .bvar j => .bvar j
  | .fvar x => .fvar x
  | .abs A b => .abs A (.inl b)
  | .app a b => .app (.inl a) (.inl b)
  | .zero => .zero
  | .succ a => .succ (.inl a)
  | .cond a b => .cond (.inl a) (.inl b)

private lemma corec_copyLN_inl {α : Type} (g : LNRowTerm ⊕ α → LNView (LNRowTerm ⊕ α))
    (hcopy : ∀ v, g (.inl v) = copyLNView v) (v : LNRowTerm) :
    LNRowTerm.corec g (.inl v) = v := by
  apply LNRowTerm.bisim (fun a b => a = LNRowTerm.corec g (.inl b)) _ _ _ rfl
  intro a b hab
  subst hab
  rw [LNRowTerm.destView_corec, hcopy b]
  unfold copyLNView
  cases hb : b.destView with
  | bvar _ | fvar _ => rfl
  | zero => trivial
  | abs _ _ => exact ⟨rfl, rfl⟩
  | succ _ => rfl
  | app _ _ | cond _ _ => exact ⟨rfl, rfl⟩

/-- Replace free occurrences of `x` at `cond`-depth `< m` by `u'` and at `cond`-depth `≥ m` by
`u`. -/
private def lnSubstCondDepth (x : Var) (u u' : LNRowTerm) (m : ℕ) (t : LNRowTerm) : LNRowTerm :=
  LNRowTerm.corec (fun s : LNRowTerm ⊕ (ℕ × LNRowTerm) =>
    match s with
    | .inl v => copyLNView v
    | .inr (k, v) =>
      match v.destView with
      | .bvar j => .bvar j
      | .fvar y => if y = x then (if k = 0 then copyLNView u else copyLNView u') else .fvar y
      | .abs A b => .abs A (.inr (k, b))
      | .app a b => .app (.inr (k, a)) (.inr (k, b))
      | .zero => .zero
      | .succ a => .succ (.inr (k, a))
      | .cond a b =>
        .cond (.inr (k, a))
          (match k with
           | 0 => .inr (0, b)
           | k' + 1 => .inr (k', b))) (.inr (m, t))

private lemma lnSubstCondDepth_bvar (x : Var) (u u' : LNRowTerm) (m j : ℕ) :
    lnSubstCondDepth x u u' m (LNRowTerm.bvar j) = LNRowTerm.bvar j :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma lnSubstCondDepth_fvar (x : Var) (u u' : LNRowTerm) (m : ℕ) (y : Var) :
    lnSubstCondDepth x u u' m (LNRowTerm.fvar y) =
      if y = x then (if m = 0 then u else u') else LNRowTerm.fvar y := by
  let g : LNRowTerm ⊕ (ℕ × LNRowTerm) → LNView (LNRowTerm ⊕ (ℕ × LNRowTerm)) := fun s =>
    match s with
    | .inl v => copyLNView v
    | .inr (k, v) =>
      match v.destView with
      | .bvar j => .bvar j
      | .fvar z => if z = x then (if k = 0 then copyLNView u else copyLNView u') else .fvar z
      | .abs A b => .abs A (.inr (k, b))
      | .app a b => .app (.inr (k, a)) (.inr (k, b))
      | .zero => .zero
      | .succ a => .succ (.inr (k, a))
      | .cond a b =>
        .cond (.inr (k, a)) (match k with | 0 => .inr (0, b) | k' + 1 => .inr (k', b))
  change LNRowTerm.corec g (.inr (m, LNRowTerm.fvar y)) = _
  by_cases hyx : y = x
  · subst hyx
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      rw [← corec_copyLN_inl g (fun _ => rfl) u]
      apply LNRowTerm.eq_of_destView_eq
      rw [LNRowTerm.destView_corec, LNRowTerm.destView_corec]; simp [g]
    · simp only [↓reduceIte, hm]
      rw [← corec_copyLN_inl g (fun _ => rfl) u']
      apply LNRowTerm.eq_of_destView_eq
      rw [LNRowTerm.destView_corec, LNRowTerm.destView_corec]; simp [g, hm]
  · simp only [hyx, ↓reduceIte]
    apply LNRowTerm.eq_of_destView_eq
    rw [LNRowTerm.destView_corec]; simp [g, hyx]

private lemma lnSubstCondDepth_abs (x : Var) (u u' : LNRowTerm) (m : ℕ) (A : SimpleType)
    (b : LNRowTerm) :
    lnSubstCondDepth x u u' m (LNRowTerm.abs A b) =
      LNRowTerm.abs A (lnSubstCondDepth x u u' m b) :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma lnSubstCondDepth_app (x : Var) (u u' : LNRowTerm) (m : ℕ) (a b : LNRowTerm) :
    lnSubstCondDepth x u u' m (LNRowTerm.app a b) =
      LNRowTerm.app (lnSubstCondDepth x u u' m a) (lnSubstCondDepth x u u' m b) :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma lnSubstCondDepth_zero (x : Var) (u u' : LNRowTerm) (m : ℕ) :
    lnSubstCondDepth x u u' m LNRowTerm.zero = LNRowTerm.zero :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma lnSubstCondDepth_succ (x : Var) (u u' : LNRowTerm) (m : ℕ) (a : LNRowTerm) :
    lnSubstCondDepth x u u' m (LNRowTerm.succ a) =
      LNRowTerm.succ (lnSubstCondDepth x u u' m a) :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma lnSubstCondDepth_cond_zero (x : Var) (u u' : LNRowTerm) (a b : LNRowTerm) :
    lnSubstCondDepth x u u' 0 (LNRowTerm.cond a b) =
      LNRowTerm.cond (lnSubstCondDepth x u u' 0 a) (lnSubstCondDepth x u u' 0 b) :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma lnSubstCondDepth_cond_succ (x : Var) (u u' : LNRowTerm) (m : ℕ) (a b : LNRowTerm) :
    lnSubstCondDepth x u u' (m + 1) (LNRowTerm.cond a b) =
      LNRowTerm.cond (lnSubstCondDepth x u u' (m + 1) a) (lnSubstCondDepth x u u' m b) :=
  LNRowTerm.eq_of_destView_eq (by unfold lnSubstCondDepth; rw [LNRowTerm.destView_corec]; simp)

private lemma ln_eq_of_destView {t : LNRowTerm} :
    (∀ k, t.destView = .bvar k → t = .bvar k) ∧
    (∀ x, t.destView = .fvar x → t = .fvar x) ∧
    (∀ A b, t.destView = .abs A b → t = .abs A b) ∧
    (∀ a b, t.destView = .app a b → t = .app a b) ∧
    (t.destView = .zero → t = .zero) ∧
    (∀ a, t.destView = .succ a → t = .succ a) ∧
    (∀ a b, t.destView = .cond a b → t = .cond a b) :=
  ⟨fun _ h => by rw [← LNRowTerm.mkView_destView t, h]; simp,
   fun _ h => by rw [← LNRowTerm.mkView_destView t, h]; simp,
   fun _ _ h => by rw [← LNRowTerm.mkView_destView t, h]; simp,
   fun _ _ h => by rw [← LNRowTerm.mkView_destView t, h]; simp,
   fun h => by rw [← LNRowTerm.mkView_destView t, h]; simp,
   fun _ h => by rw [← LNRowTerm.mkView_destView t, h]; simp,
   fun _ _ h => by rw [← LNRowTerm.mkView_destView t, h]; simp⟩

private lemma closeRec_of_not_mem_fv {k : ℕ} {y : Var} {t : LNRowTerm} (hy : y ∉ t.fv) :
    t.closeRec k y = t := by
  apply LNRowTerm.ext_trunc
  intro n
  induction n generalizing k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i => rw [ln_eq_of_destView.1 i hdt, LNRowTerm.closeRec_bvar]
    | fvar z =>
      have ht := ln_eq_of_destView.2.1 z hdt; subst ht
      have hzy : z ≠ y := fun h => hy (by rw [LNRowTerm.fv_fvar, h]; exact rfl)
      rw [LNRowTerm.closeRec_fvar, ite_eq_right hzy]
    | abs A b =>
      have ht := ln_eq_of_destView.2.2.1 A b hdt; subst ht
      rw [LNRowTerm.fv_abs] at hy
      rw [LNRowTerm.closeRec_abs, LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs, ih hy]
    | app a b =>
      have ht := ln_eq_of_destView.2.2.2.1 a b hdt; subst ht
      rw [LNRowTerm.fv_app, Set.mem_union, not_or] at hy
      rw [LNRowTerm.closeRec_app, LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app,
        ih hy.1, ih hy.2]
    | zero => rw [ln_eq_of_destView.2.2.2.2.1 hdt, LNRowTerm.closeRec_zero]
    | succ a =>
      have ht := ln_eq_of_destView.2.2.2.2.2.1 a hdt; subst ht
      rw [LNRowTerm.fv_succ] at hy
      rw [LNRowTerm.closeRec_succ, LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ, ih hy]
    | cond a b =>
      have ht := ln_eq_of_destView.2.2.2.2.2.2 a b hdt; subst ht
      rw [LNRowTerm.fv_cond, Set.mem_union, not_or] at hy
      rw [LNRowTerm.closeRec_cond, LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond,
        ih hy.1, ih hy.2]

private lemma lnSubstCondDepth_closeRec {x y : Var} {u u' : LNRowTerm}
    (hyx : y ≠ x) (hyu : y ∉ u.fv) (hyu' : y ∉ u'.fv) (m k : ℕ) (t : LNRowTerm) :
    lnSubstCondDepth x u u' m (t.closeRec k y) = (lnSubstCondDepth x u u' m t).closeRec k y := by
  apply LNRowTerm.ext_trunc
  intro n
  induction n generalizing m k t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar i =>
      rw [ln_eq_of_destView.1 i hdt, LNRowTerm.closeRec_bvar, lnSubstCondDepth_bvar,
        LNRowTerm.closeRec_bvar]
    | fvar z =>
      have ht := ln_eq_of_destView.2.1 z hdt; subst ht
      by_cases hzy : z = y
      · subst hzy
        rw [LNRowTerm.closeRec_fvar, ite_eq_left rfl, lnSubstCondDepth_bvar,
          lnSubstCondDepth_fvar, ite_eq_right hyx, LNRowTerm.closeRec_fvar, ite_eq_left rfl]
      · rw [LNRowTerm.closeRec_fvar, ite_eq_right hzy, lnSubstCondDepth_fvar]
        by_cases hzx : z = x
        · subst hzx
          by_cases hm : m = 0
          · subst hm; simp [closeRec_of_not_mem_fv hyu]
          · simp [hm, closeRec_of_not_mem_fv hyu']
        · simp [hzx, hzy]
    | abs A b =>
      have ht := ln_eq_of_destView.2.2.1 A b hdt; subst ht
      rw [LNRowTerm.closeRec_abs, lnSubstCondDepth_abs, lnSubstCondDepth_abs,
        LNRowTerm.closeRec_abs, LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs, ih]
    | app a b =>
      have ht := ln_eq_of_destView.2.2.2.1 a b hdt; subst ht
      rw [LNRowTerm.closeRec_app, lnSubstCondDepth_app, lnSubstCondDepth_app,
        LNRowTerm.closeRec_app, LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app, ih, ih]
    | zero =>
      rw [ln_eq_of_destView.2.2.2.2.1 hdt, LNRowTerm.closeRec_zero, lnSubstCondDepth_zero,
        LNRowTerm.closeRec_zero]
    | succ a =>
      have ht := ln_eq_of_destView.2.2.2.2.2.1 a hdt; subst ht
      rw [LNRowTerm.closeRec_succ, lnSubstCondDepth_succ, lnSubstCondDepth_succ,
        LNRowTerm.closeRec_succ, LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ, ih]
    | cond a b =>
      have ht := ln_eq_of_destView.2.2.2.2.2.2 a b hdt; subst ht
      cases m with
      | zero =>
        rw [LNRowTerm.closeRec_cond, lnSubstCondDepth_cond_zero, lnSubstCondDepth_cond_zero,
          LNRowTerm.closeRec_cond, LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond, ih, ih]
      | succ m =>
        rw [LNRowTerm.closeRec_cond, lnSubstCondDepth_cond_succ, lnSubstCondDepth_cond_succ,
          LNRowTerm.closeRec_cond, LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond, ih, ih]

private lemma lnSubstCondDepth_lcAt {x : Var} {u u' : LNRowTerm}
    (hu : u.LCAt 0) (hu' : u'.LCAt 0) {k m : ℕ} {t : LNRowTerm} (ht : t.LCAt k) :
    (lnSubstCondDepth x u u' m t).LCAt k := by
  rw [LNRowTerm.lcAt_iff]
  intro n
  induction n generalizing k m t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar j =>
      have ht' := ln_eq_of_destView.1 j hdt; subst ht'
      rw [lnSubstCondDepth_bvar, LNRowTerm.trunc_succ_bvar, LNBotTerm.lcAt_bvar]
      rwa [LNRowTerm.lcAt_bvar] at ht
    | fvar y =>
      have ht' := ln_eq_of_destView.2.1 y hdt; subst ht'
      rw [lnSubstCondDepth_fvar]
      by_cases hyx : y = x
      · subst hyx; by_cases hm : m = 0
        · subst hm; simp only [↓reduceIte]
          exact (LNRowTerm.lcAt_iff.1 (LNRowTerm.lcAt_mono (Nat.zero_le k) hu)) (n + 1)
        · simp only [↓reduceIte, hm]
          exact (LNRowTerm.lcAt_iff.1 (LNRowTerm.lcAt_mono (Nat.zero_le k) hu')) (n + 1)
      · simp [hyx]
    | abs A b =>
      have ht' := ln_eq_of_destView.2.2.1 A b hdt; subst ht'
      rw [lnSubstCondDepth_abs, LNRowTerm.trunc_succ_abs, LNBotTerm.lcAt_abs]
      exact ih ((LNRowTerm.lcAt_abs k A b).1 ht)
    | app a b =>
      have ht' := ln_eq_of_destView.2.2.2.1 a b hdt; subst ht'
      rw [lnSubstCondDepth_app, LNRowTerm.trunc_succ_app, LNBotTerm.lcAt_app_iff]
      have ⟨ha, hb⟩ := (LNRowTerm.lcAt_app_iff k a b).1 ht
      exact ⟨ih ha, ih hb⟩
    | zero =>
      rw [ln_eq_of_destView.2.2.2.2.1 hdt, lnSubstCondDepth_zero]; simp
    | succ a =>
      have ht' := ln_eq_of_destView.2.2.2.2.2.1 a hdt; subst ht'
      rw [lnSubstCondDepth_succ, LNRowTerm.trunc_succ_succ, LNBotTerm.lcAt_succ]
      exact ih ((LNRowTerm.lcAt_succ k a).1 ht)
    | cond a b =>
      have ht' := ln_eq_of_destView.2.2.2.2.2.2 a b hdt; subst ht'
      have ⟨ha, hb⟩ := (LNRowTerm.lcAt_cond_iff k a b).1 ht
      cases m with
      | zero =>
        rw [lnSubstCondDepth_cond_zero, LNRowTerm.trunc_succ_cond, LNBotTerm.lcAt_cond_iff]
        exact ⟨ih ha, ih hb⟩
      | succ m =>
        rw [lnSubstCondDepth_cond_succ, LNRowTerm.trunc_succ_cond, LNBotTerm.lcAt_cond_iff]
        exact ⟨ih ha, ih hb⟩

private lemma lnSubstCondDepth_fv_subset (x : Var) (u u' : LNRowTerm) (m : ℕ) (t : LNRowTerm) :
    (lnSubstCondDepth x u u' m t).fv ⊆ t.fv ∪ u.fv ∪ u'.fv := by
  intro y hy
  obtain ⟨n, hn⟩ := LNRowTerm.mem_fv_iff.1 hy
  clear hy
  induction n generalizing m t with
  | zero => simp at hn
  | succ n ih =>
    cases hdt : t.destView with
    | bvar j =>
      rw [ln_eq_of_destView.1 j hdt, lnSubstCondDepth_bvar, LNRowTerm.trunc_succ_bvar] at hn
      simp at hn
    | fvar z =>
      have ht' := ln_eq_of_destView.2.1 z hdt; subst ht'
      rw [lnSubstCondDepth_fvar] at hn
      by_cases hzx : z = x
      · subst hzx
        by_cases hm : m = 0
        · subst hm; simp only [↓reduceIte] at hn
          exact Or.inl (Or.inr (LNRowTerm.mem_fv_iff.2 ⟨n + 1, hn⟩))
        · simp only [↓reduceIte, hm] at hn
          exact Or.inr (LNRowTerm.mem_fv_iff.2 ⟨n + 1, hn⟩)
      · simp only [hzx, ↓reduceIte, LNRowTerm.trunc_succ_fvar, LNBotTerm.fv_fvar,
          Finset.mem_singleton] at hn
        subst hn
        exact Or.inl (Or.inl (by simp))
    | abs A b =>
      have ht' := ln_eq_of_destView.2.2.1 A b hdt; subst ht'
      rw [lnSubstCondDepth_abs, LNRowTerm.trunc_succ_abs, LNBotTerm.fv_abs] at hn
      rw [LNRowTerm.fv_abs]; exact ih m b hn
    | app a b =>
      have ht' := ln_eq_of_destView.2.2.2.1 a b hdt; subst ht'
      rw [lnSubstCondDepth_app, LNRowTerm.trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
      rw [LNRowTerm.fv_app]
      rcases hn with ha | hb
      · rcases ih m a ha with (h1 | h2) | h3
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rcases ih m b hb with (h1 | h2) | h3
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
    | zero =>
      rw [ln_eq_of_destView.2.2.2.2.1 hdt, lnSubstCondDepth_zero, LNRowTerm.trunc_succ_zero] at hn
      simp at hn
    | succ a =>
      have ht' := ln_eq_of_destView.2.2.2.2.2.1 a hdt; subst ht'
      rw [lnSubstCondDepth_succ, LNRowTerm.trunc_succ_succ, LNBotTerm.fv_succ] at hn
      rw [LNRowTerm.fv_succ]; exact ih m a hn
    | cond a b =>
      have ht' := ln_eq_of_destView.2.2.2.2.2.2 a b hdt; subst ht'
      rw [LNRowTerm.fv_cond]
      cases m with
      | zero =>
        rw [lnSubstCondDepth_cond_zero, LNRowTerm.trunc_succ_cond, LNBotTerm.fv_cond,
          Finset.mem_union] at hn
        rcases hn with ha | hb
        · rcases ih 0 a ha with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
        · rcases ih 0 b hb with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
      | succ m =>
        rw [lnSubstCondDepth_cond_succ, LNRowTerm.trunc_succ_cond, LNBotTerm.fv_cond,
          Finset.mem_union] at hn
        rcases hn with ha | hb
        · rcases ih (m + 1) a ha with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
        · rcases ih m b hb with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3

private lemma lnSubstCondDepth_zero_eq_substEnv (x : Var) (u u' t : LNRowTerm) :
    lnSubstCondDepth x u u' 0 t = LNRowTerm.substEnv (Function.update LNRowTerm.fvar x u) t := by
  apply LNRowTerm.ext_trunc
  intro n
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases hdt : t.destView with
    | bvar j => rw [ln_eq_of_destView.1 j hdt, lnSubstCondDepth_bvar, LNRowTerm.substEnv_bvar]
    | fvar y =>
      rw [ln_eq_of_destView.2.1 y hdt, lnSubstCondDepth_fvar, LNRowTerm.substEnv_fvar]
      by_cases hyx : y = x <;> simp [hyx]
    | abs A b =>
      rw [ln_eq_of_destView.2.2.1 A b hdt, lnSubstCondDepth_abs, LNRowTerm.substEnv_abs,
        LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs, ih]
    | app a b =>
      rw [ln_eq_of_destView.2.2.2.1 a b hdt, lnSubstCondDepth_app, LNRowTerm.substEnv_app,
        LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app, ih, ih]
    | zero =>
      rw [ln_eq_of_destView.2.2.2.2.1 hdt, lnSubstCondDepth_zero, LNRowTerm.substEnv_zero]
    | succ a =>
      rw [ln_eq_of_destView.2.2.2.2.2.1 a hdt, lnSubstCondDepth_succ, LNRowTerm.substEnv_succ,
        LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ, ih]
    | cond a b =>
      rw [ln_eq_of_destView.2.2.2.2.2.2 a b hdt, lnSubstCondDepth_cond_zero,
        LNRowTerm.substEnv_cond, LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond, ih, ih]

private lemma trunc_lnSubstCondDepth_of_le (x : Var) (u u' : LNRowTerm) {n m : ℕ} (hnm : n ≤ m)
    (t : LNRowTerm) :
    (lnSubstCondDepth x u u' m t).trunc n =
      (LNRowTerm.substEnv (Function.update LNRowTerm.fvar x u') t).trunc n := by
  induction n generalizing m t with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
      cases hdt : t.destView with
      | bvar j => rw [ln_eq_of_destView.1 j hdt, lnSubstCondDepth_bvar, LNRowTerm.substEnv_bvar]
      | fvar y =>
        rw [ln_eq_of_destView.2.1 y hdt, lnSubstCondDepth_fvar, LNRowTerm.substEnv_fvar]
        by_cases hyx : y = x <;> simp [hyx]
      | abs A b =>
        rw [ln_eq_of_destView.2.2.1 A b hdt, lnSubstCondDepth_abs, LNRowTerm.substEnv_abs,
          LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs, ih (Nat.le_succ_of_le hnm')]
      | app a b =>
        rw [ln_eq_of_destView.2.2.2.1 a b hdt, lnSubstCondDepth_app, LNRowTerm.substEnv_app,
          LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app,
          ih (Nat.le_succ_of_le hnm'), ih (Nat.le_succ_of_le hnm')]
      | zero =>
        rw [ln_eq_of_destView.2.2.2.2.1 hdt, lnSubstCondDepth_zero, LNRowTerm.substEnv_zero]
      | succ a =>
        rw [ln_eq_of_destView.2.2.2.2.2.1 a hdt, lnSubstCondDepth_succ, LNRowTerm.substEnv_succ,
          LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ, ih (Nat.le_succ_of_le hnm')]
      | cond a b =>
        rw [ln_eq_of_destView.2.2.2.2.2.2 a b hdt, lnSubstCondDepth_cond_succ,
          LNRowTerm.substEnv_cond, LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond,
          ih (Nat.le_succ_of_le hnm'), ih hnm']

private def substCondDepth (x : Var) (u u' : Term) (m : ℕ) (t : Term) : Term where
  ln := lnSubstCondDepth x u.ln u'.ln m t.ln
  lc := lnSubstCondDepth_lcAt u.lc u'.lc t.lc
  fv_finite := ((t.fv_finite.union u.fv_finite).union u'.fv_finite).subset
    (lnSubstCondDepth_fv_subset x u.ln u'.ln m t.ln)

private lemma substCondDepth_zero_eq (x : Var) (u u' t : Term) :
    substCondDepth x u u' 0 t = t.subst x u := by
  apply Term.ext
  change lnSubstCondDepth x u.ln u'.ln 0 t.ln = _
  rw [lnSubstCondDepth_zero_eq_substEnv, Term.subst_eq_simulSubst, Term.ln_simulSubst]
  congr 1; funext w; by_cases hw : w = x <;> simp [hw]

private lemma substCondDepth_tendsto (x : Var) (u u' t : Term) :
    Filter.Tendsto (fun m => substCondDepth x u u' m t) Filter.atTop (nhds (t.subst x u')) := by
  rw [Term.tendsto_iff_eventually_trunc_eq]
  intro n
  refine Filter.eventually_atTop.2 ⟨n, fun m hnm => ?_⟩
  rw [Term.trunc_eq_ln_trunc, Term.trunc_eq_ln_trunc]
  change (lnSubstCondDepth x u.ln u'.ln m t.ln).trunc n = _
  rw [trunc_lnSubstCondDepth_of_le x u.ln u'.ln hnm t.ln,
    Term.subst_eq_simulSubst, Term.ln_simulSubst]
  congr 2; funext w; by_cases hw : w = x <;> simp [hw]

private lemma substCondDepth_var (x : Var) (u u' : Term) (m : ℕ) (y : Var) :
    substCondDepth x u u' m (Term.var y) =
      if y = x then (if m = 0 then u else u') else Term.var y := by
  apply Term.ext
  simp only [substCondDepth, Term.ln_var, lnSubstCondDepth_fvar]
  by_cases hyx : y = x
  · subst hyx; by_cases hm : m = 0 <;> simp [hm]
  · simp [hyx]

private lemma substCondDepth_zero_term (x : Var) (u u' : Term) (m : ℕ) :
    substCondDepth x u u' m Term.zero = Term.zero := by
  apply Term.ext
  simp only [substCondDepth, Term.ln_zero]
  exact lnSubstCondDepth_zero x u.ln u'.ln m

private lemma substCondDepth_succ (x : Var) (u u' : Term) (m : ℕ) (a : Term) :
    substCondDepth x u u' m (Term.succ a) = Term.succ (substCondDepth x u u' m a) := by
  apply Term.ext
  simp only [substCondDepth, Term.ln_succ]
  exact lnSubstCondDepth_succ x u.ln u'.ln m a.ln

private lemma substCondDepth_app (x : Var) (u u' : Term) (m : ℕ) (a b : Term) :
    substCondDepth x u u' m (Term.app a b) =
      Term.app (substCondDepth x u u' m a) (substCondDepth x u u' m b) := by
  apply Term.ext
  simp only [substCondDepth, Term.ln_app]
  exact lnSubstCondDepth_app x u.ln u'.ln m a.ln b.ln

private lemma substCondDepth_cond_zero (x : Var) (u u' : Term) (a b : Term) :
    substCondDepth x u u' 0 (Term.cond a b) =
      Term.cond (substCondDepth x u u' 0 a) (substCondDepth x u u' 0 b) := by
  apply Term.ext
  simp only [substCondDepth, Term.ln_cond]
  exact lnSubstCondDepth_cond_zero x u.ln u'.ln a.ln b.ln

private lemma substCondDepth_cond_succ (x : Var) (u u' : Term) (m : ℕ) (a b : Term) :
    substCondDepth x u u' (m + 1) (Term.cond a b) =
      Term.cond (substCondDepth x u u' (m + 1) a) (substCondDepth x u u' m b) := by
  apply Term.ext
  simp only [substCondDepth, Term.ln_cond]
  exact lnSubstCondDepth_cond_succ x u.ln u'.ln m a.ln b.ln

private lemma substCondDepth_abs {x y : Var} {u u' : Term} (hyx : y ≠ x)
    (hyu : y ∉ u.fv) (hyu' : y ∉ u'.fv) (m : ℕ) (A : SimpleType) (a : Term) :
    substCondDepth x u u' m (Term.abs y A a) = Term.abs y A (substCondDepth x u u' m a) := by
  have hyu_ln : y ∉ u.ln.fv := fun h => by
    obtain ⟨n, hn⟩ := LNRowTerm.mem_fv_iff.1 h
    exact hyu (Term.mem_fv_iff.2 ⟨n, by rw [Term.trunc_eq_ln_trunc]; exact hn⟩)
  have hyu'_ln : y ∉ u'.ln.fv := fun h => by
    obtain ⟨n, hn⟩ := LNRowTerm.mem_fv_iff.1 h
    exact hyu' (Term.mem_fv_iff.2 ⟨n, by rw [Term.trunc_eq_ln_trunc]; exact hn⟩)
  apply Term.ext
  simp only [substCondDepth, Term.ln_abs]
  rw [lnSubstCondDepth_abs, lnSubstCondDepth_closeRec hyx hyu_ln hyu'_ln]

private lemma substCondDepth_step {c : ℕ} {x : Var} {u u' : Term} (hu : DeepRed c u u')
    (m : ℕ) :
    ∀ body : Term, FinCondBranching body →
      DeepRed (c + m) (substCondDepth x u u' m body) (substCondDepth x u u' (m + 1) body) := by
  induction m with
  | zero =>
    intro body hfin
    suffices ∀ k (t : Term), FinCondBranching t → (t.depthLeSet 0).ncard ≤ k →
        DeepRed c (substCondDepth x u u' 0 t) (substCondDepth x u u' 1 t) from
      this (body.depthLeSet 0).ncard body hfin le_rfl
    intro k
    induction k with
    | zero =>
      intro t ht hle
      exfalso
      have hpos : 0 < (t.depthLeSet 0).ncard :=
        (Set.ncard_pos (ht 0)).2 ⟨[], ⟨Term.isPos_nil t, by simp⟩⟩
      omega
    | succ k ihk =>
      intro t ht hle
      let avoid : Finset Var := {x} ∪ u.fvFinset ∪ u'.fvFinset
      rcases Term.cases_term_avoid avoid t with ⟨y, rfl⟩ | ⟨y, A, b, hy, rfl⟩ |
          ⟨a, b, rfl⟩ | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [substCondDepth_var, substCondDepth_var]
        by_cases hyx : y = x
        · simp [hyx, hu]
        · simp [hyx, DeepRed.refl]
      · simp only [avoid, Finset.mem_union, Finset.mem_singleton, Term.mem_fvFinset, not_or] at hy
        rw [substCondDepth_abs hy.1.1 hy.1.2 hy.2, substCondDepth_abs hy.1.1 hy.1.2 hy.2]
        have hlt := ncard_depth0_abs ht
        exact DeepRed.abs y A (ihk b (finCondBranching_abs_iff.1 ht) (by omega))
      · rw [substCondDepth_app, substCondDepth_app]
        have ⟨ha, hb⟩ := finCondBranching_app_iff.1 ht
        have hltL := ncard_depth0_app_left ht
        have hltR := ncard_depth0_app_right ht
        exact DeepRed.app (ihk a ha (by omega)) (ihk b hb (by omega))
      · rw [substCondDepth_zero_term, substCondDepth_zero_term]; exact DeepRed.refl _ _
      · rw [substCondDepth_succ, substCondDepth_succ]
        have ha := finCondBranching_succ_iff.1 ht
        have hlt := ncard_depth0_succ ht
        exact DeepRed.succ (ihk a ha (by omega))
      · rw [substCondDepth_cond_zero, substCondDepth_cond_succ]
        have ⟨ha, _⟩ := finCondBranching_cond_iff.1 ht
        have hlt := ncard_depth0_cond_left ht
        exact DeepRed.condL (ihk a ha (by omega))
  | succ m ihm =>
    intro body hfin
    suffices ∀ k (t : Term), FinCondBranching t → (t.depthLeSet 0).ncard ≤ k →
        DeepRed (c + (m + 1)) (substCondDepth x u u' (m + 1) t)
          (substCondDepth x u u' (m + 2) t) from
      this (body.depthLeSet 0).ncard body hfin le_rfl
    intro k
    induction k with
    | zero =>
      intro t ht hle
      exfalso
      have hpos : 0 < (t.depthLeSet 0).ncard :=
        (Set.ncard_pos (ht 0)).2 ⟨[], ⟨Term.isPos_nil t, by simp⟩⟩
      omega
    | succ k ihk =>
      intro t ht hle
      let avoid : Finset Var := {x} ∪ u.fvFinset ∪ u'.fvFinset
      rcases Term.cases_term_avoid avoid t with ⟨y, rfl⟩ | ⟨y, A, b, hy, rfl⟩ |
          ⟨a, b, rfl⟩ | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [substCondDepth_var, substCondDepth_var]
        by_cases hyx : y = x <;> simp [hyx, DeepRed.refl]
      · simp only [avoid, Finset.mem_union, Finset.mem_singleton, Term.mem_fvFinset, not_or] at hy
        rw [substCondDepth_abs hy.1.1 hy.1.2 hy.2, substCondDepth_abs hy.1.1 hy.1.2 hy.2]
        have hlt := ncard_depth0_abs ht
        exact DeepRed.abs y A (ihk b (finCondBranching_abs_iff.1 ht) (by omega))
      · rw [substCondDepth_app, substCondDepth_app]
        have ⟨ha, hb⟩ := finCondBranching_app_iff.1 ht
        have hltL := ncard_depth0_app_left ht
        have hltR := ncard_depth0_app_right ht
        exact DeepRed.app (ihk a ha (by omega)) (ihk b hb (by omega))
      · rw [substCondDepth_zero_term, substCondDepth_zero_term]; exact DeepRed.refl _ _
      · rw [substCondDepth_succ, substCondDepth_succ]
        have ha := finCondBranching_succ_iff.1 ht
        have hlt := ncard_depth0_succ ht
        exact DeepRed.succ (ihk a ha (by omega))
      · rw [substCondDepth_cond_succ, substCondDepth_cond_succ]
        have ⟨ha, hb⟩ := finCondBranching_cond_iff.1 ht
        have hltL := ncard_depth0_cond_left ht
        have hL := DeepRed.condL (s := substCondDepth x u u' m b) (ihk a ha (by omega))
        have hR := DeepRed.condR (t := substCondDepth x u u' (m + 2) a) (ihm b hb)
        exact hL.trans hR

/-- Right-substitution closure under `DeepRed`: if `body` has finite `cond`-branching and
`DeepRed c u u'`, then `DeepRed c (body.subst x u) (body.subst x u')`. -/
theorem DeepRed.subst_right {c : ℕ} {body u u' : Term} (hfin : FinCondBranching body)
    (x : Var) (hu : DeepRed c u u') :
    DeepRed c (body.subst x u) (body.subst x u') := by
  rw [← substCondDepth_zero_eq x u u' body]
  refine DeepRed.limit (f := fun m => substCondDepth x u u' m body) ?_ ?_
    (substCondDepth_tendsto x u u' body)
  · intro m
    induction m with
    | zero => exact DeepRed.refl c _
    | succ m ihm =>
      exact ihm.trans ((substCondDepth_step hu m body hfin).mono (Nat.le_add_right c m))
  · intro m
    exact substCondDepth_step hu m body hfin

end

end Papers.arxiv_2606_23573
