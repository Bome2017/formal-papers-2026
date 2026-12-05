module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_14677.Rewriting
public import Papers.arxiv_2606_14677.Invariants
public import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Well

/-!
# Normal Forms and Algorithm 1 for Detector Error Models

Formalization of Algorithm 1 and the normal form existence and uniqueness
theorem from Sections 3–4 of Mathys Rennela, *Quasilinear Equivalence
Checking for Detector Error Models* (`arXiv:2606.14677v1`).

## Main declarations

- **Algorithm 1 (`Normalise`)**:
  - `Papers.arxiv_2606_14677.DemTerm.topRawInstrs`,
    `Papers.arxiv_2606_14677.DemTerm.topRepeats`,
    `Papers.arxiv_2606_14677.evalRepeatList`,
    `Papers.arxiv_2606_14677.reduceRawInstrs`,
    `Papers.arxiv_2606_14677.sortCanonInstrs`,
    `Papers.arxiv_2606_14677.fuseSortedCanonInstrs`,
    `Papers.arxiv_2606_14677.normaliseFlatInstrs`,
    `Papers.arxiv_2606_14677.normalise`,
    `Papers.arxiv_2606_14677.normalise_unfold`,
    `Papers.arxiv_2606_14677.normaliseFlatInstrs_pairwise_lt`,
    `Papers.arxiv_2606_14677.normaliseFlatInstrs_isCanonicalList`.
- **Reduction modulo congruence and unique normal forms**:
  - `Papers.arxiv_2606_14677.ReducesModCong`,
    `Papers.arxiv_2606_14677.reducesModCong_normalise`,
    `Papers.arxiv_2606_14677.soundness_of_reducesModCong`,
    `Papers.arxiv_2606_14677.normalise_isNormalForm`,
    `Papers.arxiv_2606_14677.structCong_normalise_of_isNormalForm`,
    `Papers.arxiv_2606_14677.normalForm_exists`,
    `Papers.arxiv_2606_14677.normalise_eq_iff_scopeEquiv`,
    `Papers.arxiv_2606_14677.normalForm_unique`.

## Source correspondence

`arXiv:2606.14677v1` Section 4:

- `\label{alg:norm}`: `reduceRawInstrs`, `sortCanonInstrs`, `fuseSortedCanonInstrs`,
  `normaliseFlatInstrs`, `normalise`.
- `\label{thm:normalform}`: `normalForm_exists`, `normalForm_unique`,
  `normalise_eq_iff_scopeEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14677

/-! ### 1. Top-Level Instruction and Repeat Extraction -/

section TopExtraction

variable {D O : Type*}

/-- Ordered list of raw `(prob, targets)` instructions in the top-level scope of `t`
(excluding instructions nested inside `REPEAT` blocks). -/
def DemTerm.topRawInstrs : DemTerm D O → List (Prob × Multiset (D ⊕ O))
  | .empty => []
  | .error p S => [(p, S)]
  | .seq t₁ t₂ => t₁.topRawInstrs ++ t₂.topRawInstrs
  | .repeat _ _ => []

@[simp]
theorem DemTerm.topRawInstrs_empty :
    (DemTerm.empty : DemTerm D O).topRawInstrs = [] := rfl

@[simp]
theorem DemTerm.topRawInstrs_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).topRawInstrs = [(p, S)] := rfl

@[simp]
theorem DemTerm.topRawInstrs_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).topRawInstrs = t₁.topRawInstrs ++ t₂.topRawInstrs := rfl

@[simp]
theorem DemTerm.topRawInstrs_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).topRawInstrs = [] := rfl

/-- Ordered list of `(count, body)` pairs for top-level `REPEAT` blocks in `t`. -/
def DemTerm.topRepeats : DemTerm D O → List (ℕ+ × DemTerm D O)
  | .empty => []
  | .error _ _ => []
  | .seq t₁ t₂ => t₁.topRepeats ++ t₂.topRepeats
  | .repeat n body => [(n, body)]

@[simp]
theorem DemTerm.topRepeats_empty :
    (DemTerm.empty : DemTerm D O).topRepeats = [] := rfl

@[simp]
theorem DemTerm.topRepeats_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).topRepeats = [] := rfl

@[simp]
theorem DemTerm.topRepeats_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).topRepeats = t₁.topRepeats ++ t₂.topRepeats := rfl

@[simp]
theorem DemTerm.topRepeats_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).topRepeats = [(n, body)] := rfl

private lemma skeleton_eq_topRepeats_map (t : DemTerm D O) :
    t.skeleton = t.topRepeats.map fun nb ↦ SkeletonNode.node nb.1 nb.2.skeleton := by
  induction t with
  | empty => rfl
  | error _ _ => rfl
  | seq t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | «repeat» _ _ _ => rfl

private lemma topRepeats_map_snd_eq_topRepeatBodies (t : DemTerm D O) :
    t.topRepeats.map Prod.snd = t.topRepeatBodies := by
  induction t with
  | empty => rfl
  | error _ _ => rfl
  | seq t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | «repeat» _ _ _ => rfl

/-- Sequential evaluation of a list of top-level `(count, body)` repeat blocks. -/
def evalRepeatList : List (ℕ+ × DemTerm D O) → DemTerm D O
  | [] => .empty
  | [(n, body)] => .repeat n body
  | (n, body) :: rs => .seq (.repeat n body) (evalRepeatList rs)

@[simp]
theorem evalRepeatList_nil : evalRepeatList ([] : List (ℕ+ × DemTerm D O)) = .empty := rfl

@[simp]
theorem evalRepeatList_singleton (nb : ℕ+ × DemTerm D O) :
    evalRepeatList [nb] = .repeat nb.1 nb.2 := rfl

@[simp]
theorem evalRepeatList_cons_cons (nb₁ nb₂ : ℕ+ × DemTerm D O) (rs : List (ℕ+ × DemTerm D O)) :
    evalRepeatList (nb₁ :: nb₂ :: rs) = .seq (.repeat nb₁.1 nb₁.2) (evalRepeatList (nb₂ :: rs)) :=
  rfl

private lemma scopeDist_evalRepeatList [DecidableEq D] [DecidableEq O]
    (R : List (ℕ+ × DemTerm D O)) :
    scopeDist (evalRepeatList R) = PMF.pure 0 := by
  induction R with
  | nil => rfl
  | cons nb rs ih =>
    cases rs with
    | nil => rfl
    | cons nb₂ rs' => simp [ih]

private def evalRawInstrs : List (Prob × Multiset (D ⊕ O)) → DemTerm D O
  | [] => .empty
  | [e] => .error e.1 e.2
  | e :: es => .seq (.error e.1 e.2) (evalRawInstrs es)

private def joinTerms : DemTerm D O → DemTerm D O → DemTerm D O
  | .empty, u => u
  | t, .empty => t
  | t, u => .seq t u

/-- Multi-step reduction $t \to^* u$ in $\mathcal{R}$ modulo structural congruence
(associativity of sequential composition and same-scope commutativity Rule R4). -/
def ReducesModCong (t u : DemTerm D O) : Prop :=
  ∃ t', StructCong t t' ∧ Relation.ReflTransGen Step t' u

private lemma reducesModCong_refl (t : DemTerm D O) : ReducesModCong t t :=
  ⟨t, .refl t, Relation.ReflTransGen.refl⟩

private lemma reducesModCong_of_structCong {t₁ t₂ : DemTerm D O} (h : StructCong t₁ t₂) :
    ReducesModCong t₁ t₂ :=
  ⟨t₂, h, Relation.ReflTransGen.refl⟩

private lemma reducesModCong_of_stepStar {t₁ t₂ : DemTerm D O}
    (h : Relation.ReflTransGen Step t₁ t₂) :
    ReducesModCong t₁ t₂ :=
  ⟨t₁, .refl t₁, h⟩

private lemma step_star_post_structCong {a b c d : DemTerm D O}
    (hstep : Step a b) (hrest : Relation.ReflTransGen Step b c) (hsc : StructCong c d) :
    Relation.ReflTransGen Step a d := by
  induction hrest using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl => exact Relation.ReflTransGen.single (.struct_congr (.refl a) hstep hsc)
  | @head x y hxy hyz ih =>
    exact Relation.ReflTransGen.head hstep (ih hxy)

private lemma reducesModCong_trans {t₁ t₂ t₃ : DemTerm D O}
    (h₁ : ReducesModCong t₁ t₂) (h₂ : ReducesModCong t₂ t₃) :
    ReducesModCong t₁ t₃ := by
  rcases h₁ with ⟨m₁, hsc₁, hst₁⟩
  rcases h₂ with ⟨m₂, hsc₂, hst₂⟩
  cases Relation.ReflTransGen.cases_head hst₁ with
  | inl heq =>
    subst heq
    exact ⟨m₂, hsc₁.trans hsc₂, hst₂⟩
  | inr hex =>
    rcases hex with ⟨w, hstep, hrest⟩
    exact ⟨m₁, hsc₁, (step_star_post_structCong hstep hrest hsc₂).trans hst₂⟩

private lemma reducesModCong_seq {t₁ t₂ s₁ s₂ : DemTerm D O}
    (ht : ReducesModCong t₁ t₂) (hs : ReducesModCong s₁ s₂) :
    ReducesModCong (.seq t₁ s₁) (.seq t₂ s₂) := by
  rcases ht with ⟨m₁, hsc₁, hst₁⟩
  rcases hs with ⟨m₂, hsc₂, hst₂⟩
  refine ⟨.seq m₁ m₂, .trans (.seq_left hsc₁) (.seq_right hsc₂), ?_⟩
  have h1 : Relation.ReflTransGen Step (.seq m₁ m₂) (.seq t₂ m₂) := by
    induction hst₁ with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.seq_left hstep)
  have h2 : Relation.ReflTransGen Step (.seq t₂ m₂) (.seq t₂ s₂) := by
    induction hst₂ with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.seq_right hstep)
  exact h1.trans h2

private lemma reducesModCong_repeat (n : ℕ+) {t₁ t₂ : DemTerm D O} (ht : ReducesModCong t₁ t₂) :
    ReducesModCong (.repeat n t₁) (.repeat n t₂) := by
  rcases ht with ⟨m, hsc, hst⟩
  refine ⟨.repeat n m, .repeat_body n hsc, ?_⟩
  induction hst with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.repeat_body n hstep)

private lemma reducesModCong_joinTerms (t u : DemTerm D O) :
    ReducesModCong (.seq t u) (joinTerms t u) := by
  cases t <;> cases u <;> first
    | exact reducesModCong_of_stepStar (Relation.ReflTransGen.single (.r2c _))
    | exact reducesModCong_of_stepStar (Relation.ReflTransGen.single (.r2d _))
    | exact reducesModCong_refl _

private lemma joinTerms_empty_left (x : DemTerm D O) : joinTerms .empty x = x := by
  cases x <;> rfl

private lemma joinTerms_empty_right (x : DemTerm D O) : joinTerms x .empty = x := by
  cases x <;> rfl

private lemma joinTerms_eq_seq {x y : DemTerm D O} (hx : x ≠ .empty) (hy : y ≠ .empty) :
    joinTerms x y = .seq x y := by
  cases x <;> cases y <;> first | exact absurd rfl hx | exact absurd rfl hy | rfl

private lemma evalRawInstrs_ne_empty :
    ∀ {l : List (Prob × Multiset (D ⊕ O))}, l ≠ [] → evalRawInstrs l ≠ .empty
  | [], h => absurd rfl h
  | [_], _ => by simp [evalRawInstrs]
  | _ :: _ :: _, _ => by simp [evalRawInstrs]

private lemma evalRawInstrs_eq_empty_iff :
    ∀ l : List (Prob × Multiset (D ⊕ O)), evalRawInstrs l = .empty ↔ l = []
  | [] => by simp [evalRawInstrs]
  | [_] => by simp [evalRawInstrs]
  | _ :: _ :: _ => by simp [evalRawInstrs]

private lemma evalRepeatList_ne_empty :
    ∀ {r : List (ℕ+ × DemTerm D O)}, r ≠ [] → evalRepeatList r ≠ .empty
  | [], h => absurd rfl h
  | [_], _ => by simp [evalRepeatList]
  | _ :: _ :: _, _ => by simp [evalRepeatList]

private lemma evalCanonList_ne_empty :
    ∀ {l : List (CanonInstr D O)}, l ≠ [] → evalCanonList l ≠ .empty
  | [], h => absurd rfl h
  | [_], _ => by simp [evalCanonList_singleton, CanonInstr.toTerm_def]
  | _ :: _ :: _, _ => by simp [evalCanonList_cons_cons]

private lemma structCong_joinTerms_evalRawInstrs :
    ∀ l₁ l₂ : List (Prob × Multiset (D ⊕ O)),
      StructCong (joinTerms (evalRawInstrs l₁) (evalRawInstrs l₂)) (evalRawInstrs (l₁ ++ l₂))
  | [], _ => by
    rw [evalRawInstrs, joinTerms_empty_left, List.nil_append]
    exact .refl _
  | [a], [] => by
    rw [evalRawInstrs, joinTerms_empty_right, List.append_nil]
    exact .refl _
  | [a], [b] => .refl _
  | [a], b :: b₂ :: bs => .refl _
  | a :: a₂ :: as, [] => by
    rw [evalRawInstrs, joinTerms_empty_right, List.append_nil]
    exact .refl _
  | a :: a₂ :: as, [b] => by
    have h1 : joinTerms (evalRawInstrs (a :: a₂ :: as)) (evalRawInstrs [b]) =
        .seq (.seq (.error a.1 a.2) (evalRawInstrs (a₂ :: as))) (evalRawInstrs [b]) :=
      joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
        (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
    have h2 : StructCong (joinTerms (evalRawInstrs (a₂ :: as)) (evalRawInstrs [b]))
        (evalRawInstrs ((a₂ :: as) ++ [b])) :=
      structCong_joinTerms_evalRawInstrs (a₂ :: as) [b]
    rw [joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
      (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))] at h2
    rw [h1]
    exact .trans (.seq_assoc _ _ _) (.seq_right h2)
  | a :: a₂ :: as, b :: b₂ :: bs => by
    have h1 : joinTerms (evalRawInstrs (a :: a₂ :: as)) (evalRawInstrs (b :: b₂ :: bs)) =
        .seq (.seq (.error a.1 a.2) (evalRawInstrs (a₂ :: as)))
          (evalRawInstrs (b :: b₂ :: bs)) :=
      joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
        (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
    have h2 : StructCong (joinTerms (evalRawInstrs (a₂ :: as)) (evalRawInstrs (b :: b₂ :: bs)))
        (evalRawInstrs ((a₂ :: as) ++ (b :: b₂ :: bs))) :=
      structCong_joinTerms_evalRawInstrs (a₂ :: as) (b :: b₂ :: bs)
    rw [joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
      (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))] at h2
    rw [h1]
    exact .trans (.seq_assoc _ _ _) (.seq_right h2)

private lemma structCong_joinTerms_evalRepeatList :
    ∀ r₁ r₂ : List (ℕ+ × DemTerm D O),
      StructCong (joinTerms (evalRepeatList r₁) (evalRepeatList r₂)) (evalRepeatList (r₁ ++ r₂))
  | [], _ => by
    rw [evalRepeatList, joinTerms_empty_left, List.nil_append]
    exact .refl _
  | [a], [] => by
    rw [evalRepeatList, joinTerms_empty_right, List.append_nil]
    exact .refl _
  | [a], [b] => .refl _
  | [a], b :: b₂ :: bs => .refl _
  | a :: a₂ :: as, [] => by
    rw [evalRepeatList, joinTerms_empty_right, List.append_nil]
    exact .refl _
  | a :: a₂ :: as, [b] => by
    have h1 : joinTerms (evalRepeatList (a :: a₂ :: as)) (evalRepeatList [b]) =
        .seq (.seq (.repeat a.1 a.2) (evalRepeatList (a₂ :: as))) (evalRepeatList [b]) :=
      joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
        (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
    have h2 : StructCong (joinTerms (evalRepeatList (a₂ :: as)) (evalRepeatList [b]))
        (evalRepeatList ((a₂ :: as) ++ [b])) :=
      structCong_joinTerms_evalRepeatList (a₂ :: as) [b]
    rw [joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
      (evalRepeatList_ne_empty (List.cons_ne_nil _ _))] at h2
    rw [h1]
    exact .trans (.seq_assoc _ _ _) (.seq_right h2)
  | a :: a₂ :: as, b :: b₂ :: bs => by
    have h1 : joinTerms (evalRepeatList (a :: a₂ :: as)) (evalRepeatList (b :: b₂ :: bs)) =
        .seq (.seq (.repeat a.1 a.2) (evalRepeatList (a₂ :: as)))
          (evalRepeatList (b :: b₂ :: bs)) :=
      joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
        (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
    have h2 : StructCong (joinTerms (evalRepeatList (a₂ :: as)) (evalRepeatList (b :: b₂ :: bs)))
        (evalRepeatList ((a₂ :: as) ++ (b :: b₂ :: bs))) :=
      structCong_joinTerms_evalRepeatList (a₂ :: as) (b :: b₂ :: bs)
    rw [joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
      (evalRepeatList_ne_empty (List.cons_ne_nil _ _))] at h2
    rw [h1]
    exact .trans (.seq_assoc _ _ _) (.seq_right h2)

private lemma structCong_swap_repeatList_single_error
    (nb : ℕ+ × DemTerm D O) (rs : List (ℕ+ × DemTerm D O)) (p : Prob) (S : Multiset (D ⊕ O)) :
    StructCong (.seq (evalRepeatList (nb :: rs)) (.error p S))
      (.seq (.error p S) (evalRepeatList (nb :: rs))) := by
  induction rs generalizing nb with
  | nil => exact .symm (.error_repeat_comm p S nb.1 nb.2)
  | cons nb₂ rs' ih =>
    refine .trans (.seq_assoc _ _ _) (.trans (.seq_right (ih nb₂)) ?_)
    refine .trans (.symm (.seq_assoc _ _ _)) ?_
    refine .trans (.seq_left (.symm (.error_repeat_comm p S nb.1 nb.2))) ?_
    exact .seq_assoc _ _ _

private lemma structCong_swap_repeatList_rawInstrs
    (r : List (ℕ+ × DemTerm D O)) (l : List (Prob × Multiset (D ⊕ O))) :
    StructCong (joinTerms (evalRepeatList r) (evalRawInstrs l))
      (joinTerms (evalRawInstrs l) (evalRepeatList r)) := by
  cases r with
  | nil =>
    rw [evalRepeatList, joinTerms_empty_left, joinTerms_empty_right]
    exact .refl _
  | cons nb rs =>
    induction l with
    | nil =>
      rw [evalRawInstrs, joinTerms_empty_right, joinTerms_empty_left]
      exact .refl _
    | cons e es ih =>
      cases es with
      | nil =>
        rw [joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
          (evalRawInstrs_ne_empty (List.cons_ne_nil _ _)),
          joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
            (evalRepeatList_ne_empty (List.cons_ne_nil _ _))]
        exact structCong_swap_repeatList_single_error nb rs e.1 e.2
      | cons e₂ es' =>
        have hleft := structCong_swap_repeatList_single_error nb rs e.1 e.2
        have hih := ih
        rw [joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
          (evalRawInstrs_ne_empty (List.cons_ne_nil _ _)),
          joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
            (evalRepeatList_ne_empty (List.cons_ne_nil _ _))] at hih
        rw [joinTerms_eq_seq (evalRepeatList_ne_empty (List.cons_ne_nil _ _))
          (evalRawInstrs_ne_empty (List.cons_ne_nil _ _)),
          joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil _ _))
            (evalRepeatList_ne_empty (List.cons_ne_nil _ _))]
        exact .trans (.symm (.seq_assoc _ _ _))
          (.trans (.seq_left hleft) (.trans (.seq_assoc _ _ _)
            (.trans (.seq_right hih) (.symm (.seq_assoc _ _ _)))))

private lemma reducesModCong_joinTerms_interchange {A B C D : DemTerm D O}
    (hBC : StructCong (joinTerms B C) (joinTerms C B)) :
    ReducesModCong (.seq (joinTerms A B) (joinTerms C D))
      (joinTerms (joinTerms A C) (joinTerms B D)) := by
  cases A <;> cases B <;> cases C <;> cases D <;>
    dsimp only [joinTerms] at hBC ⊢ <;>
    first
    | exact reducesModCong_refl _
    | exact reducesModCong_joinTerms _ _
    | exact reducesModCong_of_structCong hBC
    | exact reducesModCong_of_structCong (.seq_assoc _ _ _)
    | exact reducesModCong_of_structCong (.symm (.seq_assoc _ _ _))
    | exact reducesModCong_of_structCong
        (.trans (.symm (.seq_assoc _ _ _)) (.trans (.seq_left hBC) (.seq_assoc _ _ _)))
    | exact reducesModCong_of_structCong
        (.trans (.seq_assoc _ _ _) (.trans (.seq_right hBC) (.symm (.seq_assoc _ _ _))))
    | exact reducesModCong_of_structCong
        (.trans (.seq_assoc _ _ _)
          (.trans (.seq_right (.symm (.seq_assoc _ _ _)))
            (.trans (.seq_right (.seq_left hBC))
              (.trans (.seq_right (.seq_assoc _ _ _))
                (.symm (.seq_assoc _ _ _))))))

private lemma structCong_ne_empty {t₁ t₂ : DemTerm D O} (h : StructCong t₁ t₂) :
    t₁ ≠ .empty ↔ t₂ ≠ .empty := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left _ _ => simp
  | seq_right _ _ => simp
  | repeat_body _ _ _ => simp
  | seq_assoc _ _ _ => simp
  | error_comm _ _ _ _ => simp
  | error_repeat_comm _ _ _ _ => simp

private lemma structCong_joinTerms_congr {A₁ A₂ B₁ B₂ : DemTerm D O}
    (hA : StructCong A₁ A₂) (hB : StructCong B₁ B₂) :
    StructCong (joinTerms A₁ B₁) (joinTerms A₂ B₂) := by
  by_cases hA₁ : A₁ = .empty
  · have hA₂ : A₂ = .empty := not_ne_iff.mp ((structCong_ne_empty hA).not.mp (not_not.mpr hA₁))
    rw [hA₁, hA₂, joinTerms_empty_left, joinTerms_empty_left]
    exact hB
  · have hA₂ : A₂ ≠ .empty := (structCong_ne_empty hA).mp hA₁
    by_cases hB₁ : B₁ = .empty
    · have hB₂ : B₂ = .empty := not_ne_iff.mp ((structCong_ne_empty hB).not.mp (not_not.mpr hB₁))
      rw [hB₁, hB₂, joinTerms_empty_right, joinTerms_empty_right]
      exact hA
    · have hB₂ : B₂ ≠ .empty := (structCong_ne_empty hB).mp hB₁
      rw [joinTerms_eq_seq hA₁ hB₁, joinTerms_eq_seq hA₂ hB₂]
      exact .trans (.seq_left hA) (.seq_right hB)

private lemma reducesModCong_top_decompose (t : DemTerm D O) :
    ReducesModCong t (joinTerms (evalRawInstrs t.topRawInstrs) (evalRepeatList t.topRepeats)) := by
  induction t with
  | empty => exact reducesModCong_refl _
  | error _ _ => exact reducesModCong_refl _
  | «repeat» _ _ => exact reducesModCong_refl _
  | seq t₁ t₂ ih₁ ih₂ =>
    refine reducesModCong_trans (reducesModCong_seq ih₁ ih₂) ?_
    refine reducesModCong_trans
      (reducesModCong_joinTerms_interchange
        (structCong_swap_repeatList_rawInstrs t₁.topRepeats t₂.topRawInstrs)) ?_
    have hI := structCong_joinTerms_evalRawInstrs t₁.topRawInstrs t₂.topRawInstrs
    have hR := structCong_joinTerms_evalRepeatList t₁.topRepeats t₂.topRepeats
    simp only [DemTerm.topRawInstrs_seq, DemTerm.topRepeats_seq]
    exact reducesModCong_of_structCong (structCong_joinTerms_congr hI hR)

end TopExtraction

/-! ### 2. Algorithm 1: DEM Term Normalisation -/

section NormaliseAlgorithm

variable {D O : Type*} [DecidableEq D] [DecidableEq O]

private lemma nodeCount_lt_of_mem_topRepeats {D O : Type*} :
    ∀ {t : DemTerm D O} {nb : ℕ+ × DemTerm D O},
      nb ∈ t.topRepeats → nb.2.nodeCount < t.nodeCount
  | .empty, _, h => by simp at h
  | .error _ _, _, h => by simp at h
  | .seq t₁ t₂, nb, h => by
    simp only [DemTerm.topRepeats_seq, List.mem_append, DemTerm.nodeCount_seq] at h ⊢
    rcases h with h1 | h2
    · have := nodeCount_lt_of_mem_topRepeats h1; omega
    · have := nodeCount_lt_of_mem_topRepeats h2; omega
  | .repeat n body, nb, h => by
    simp only [DemTerm.topRepeats_repeat, List.mem_singleton] at h
    rw [h]
    simp only [DemTerm.nodeCount_repeat]
    omega

/-- Steps 1–2 of Algorithm 1 (Rules R3 and R2a/R2b): reduce each instruction's target multiset to
its effective target finset and discard instructions with probability $0$ or empty target set. -/
noncomputable def reduceRawInstrs (l : List (Prob × Multiset (D ⊕ O))) : List (CanonInstr D O) :=
  l.filterMap fun ⟨p, S⟩ ↦
    if (p : ℝ) ≠ 0 ∧ (effectiveTargets S).Nonempty
      then some ⟨p, effectiveTargets S⟩
      else none

/-- Step 3 of Algorithm 1: sort canonical instructions by target set. -/
def sortCanonInstrs (ord : LinearOrder (Finset (D ⊕ O)))
    (l : List (CanonInstr D O)) : List (CanonInstr D O) :=
  l.mergeSort (fun a b ↦ @decide (ord.le a.targets b.targets) (ord.toDecidableLE _ _))

/-- Step 4 of Algorithm 1 (Rule R1): single-pass fusion of adjacent canonical instructions sharing
the same target set via `Prob.xorFold`. -/
def fuseSortedCanonInstrs : List (CanonInstr D O) → List (CanonInstr D O)
  | [] => []
  | [e] => [e]
  | e₁ :: e₂ :: rest =>
    if e₁.targets = e₂.targets then
      fuseSortedCanonInstrs (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest)
    else
      e₁ :: fuseSortedCanonInstrs (e₂ :: rest)
termination_by l => l.length

/-- Top-level flat normalisation (Steps 1–4 of Algorithm 1) producing a canonical instruction
list. -/
noncomputable def normaliseFlatInstrs (ord : LinearOrder (Finset (D ⊕ O)))
    (t : DemTerm D O) : List (CanonInstr D O) :=
  fuseSortedCanonInstrs (sortCanonInstrs ord (reduceRawInstrs t.topRawInstrs))

/-- Top-level flat normalisation of a `REPEAT` block is empty because its body belongs to a
nested scope. -/
@[simp]
theorem normaliseFlatInstrs_repeat (ord : LinearOrder (Finset (D ⊕ O)))
    (n : ℕ+) (body : DemTerm D O) :
    normaliseFlatInstrs ord (DemTerm.repeat n body) = [] := by
  simp [normaliseFlatInstrs, reduceRawInstrs, sortCanonInstrs, List.mergeSort_nil,
    fuseSortedCanonInstrs]

/-- Algorithm 1: recursive normalisation of a DEM term `t` across all
scopes. -/
noncomputable def normalise (ord : LinearOrder (Finset (D ⊕ O)))
    (t : DemTerm D O) : DemTerm D O :=
  let L := normaliseFlatInstrs ord t
  let R := t.topRepeats.attach.map fun ⟨nb, _⟩ ↦ (nb.1, normalise ord nb.2)
  match L, R with
  | [], [] => .empty
  | _ :: _, [] => evalCanonList L
  | [], _ :: _ => evalRepeatList R
  | _ :: _, _ :: _ => .seq (evalCanonList L) (evalRepeatList R)
termination_by t.nodeCount
decreasing_by
  exact nodeCount_lt_of_mem_topRepeats ‹_›

private lemma map_attach_eq {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.attach.map fun x ↦ f x.1) = l.map f
  | [] => rfl
  | hd :: tl => by
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (List.cons (f hd)) (map_attach_eq f tl)

/-- Unfolding equation for `normalise` in terms of `normaliseFlatInstrs` and `topRepeats`. -/
theorem normalise_unfold (ord : LinearOrder (Finset (D ⊕ O))) (t : DemTerm D O) :
    normalise ord t =
      let L := normaliseFlatInstrs ord t
      let R := t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)
      match L, R with
      | [], [] => .empty
      | _ :: _, [] => evalCanonList L
      | [], _ :: _ => evalRepeatList R
      | _ :: _, _ :: _ => .seq (evalCanonList L) (evalRepeatList R) := by
  rw [normalise]
  dsimp only
  rw [map_attach_eq (fun nb ↦ (nb.1, normalise ord nb.2)) t.topRepeats]
  rfl

private lemma reduceRawInstrs_nonzero_nonempty (l : List (Prob × Multiset (D ⊕ O))) :
    ∀ e ∈ reduceRawInstrs l, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty := by
  intro e he
  simp only [reduceRawInstrs, List.mem_filterMap] at he
  rcases he with ⟨⟨p, S⟩, _, hite⟩
  split_ifs at hite with hcond
  cases hite
  exact hcond

omit [DecidableEq D] [DecidableEq O] in
private lemma sortCanonInstrs_perm (ord : LinearOrder (Finset (D ⊕ O)))
    (l : List (CanonInstr D O)) :
    (sortCanonInstrs ord l).Perm l :=
  List.mergeSort_perm l _

omit [DecidableEq D] [DecidableEq O] in
private lemma sortCanonInstrs_pairwise (ord : LinearOrder (Finset (D ⊕ O)))
    (l : List (CanonInstr D O)) :
    (sortCanonInstrs ord l).Pairwise (fun a b ↦ ord.le a.targets b.targets) := by
  have hp := List.pairwise_mergeSort
    (le := fun a b : CanonInstr D O ↦
      @decide (ord.le a.targets b.targets) (ord.toDecidableLE _ _))
    (fun a b c h₁ h₂ ↦
      @decide_eq_true _ (ord.toDecidableLE _ _)
        (ord.le_trans _ _ _ (@of_decide_eq_true _ (ord.toDecidableLE _ _) h₁)
          (@of_decide_eq_true _ (ord.toDecidableLE _ _) h₂)))
    (fun a b ↦ by
      rcases ord.le_total a.targets b.targets with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (@decide_eq_true _ (ord.toDecidableLE _ _) h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (@decide_eq_true _ (ord.toDecidableLE _ _) h)))
    l
  exact hp.imp fun h ↦ @of_decide_eq_true _ (ord.toDecidableLE _ _) h

private lemma fuseSortedCanonInstrs_props (ord : LinearOrder (Finset (D ⊕ O))) :
    ∀ (l : List (CanonInstr D O)),
      (∀ e ∈ l, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty) →
      l.Pairwise (fun a b ↦ ord.le a.targets b.targets) →
      (∀ e ∈ fuseSortedCanonInstrs l, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty) ∧
        (fuseSortedCanonInstrs l).Pairwise (fun a b ↦ ord.lt a.targets b.targets) ∧
        (∀ x ∈ fuseSortedCanonInstrs l, ∀ y ∈ l.head?, ord.le y.targets x.targets)
  | [], _, _ => by simp [fuseSortedCanonInstrs]
  | [e], hne, _ => by
    simp [fuseSortedCanonInstrs, hne]
  | e₁ :: e₂ :: rest, hne, hpair => by
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨h1_le, hpair2⟩
    have h12 : ord.le e₁.targets e₂.targets := h1_le e₂ List.mem_cons_self
    simp only [fuseSortedCanonInstrs]
    split_ifs with heq
    · have hp12 : ((e₁.prob.xorFold e₂.prob : Prob) : ℝ) ≠ 0 := by
        intro h0
        have hzero : e₁.prob.xorFold e₂.prob = 0 := Prob.coe_injective h0
        exact (hne e₁ List.mem_cons_self).1
          (congrArg (fun p : Prob ↦ (p : ℝ)) ((Prob.xorFold_eq_zero_iff _ _).mp hzero).1)
      have hne' : ∀ e ∈ (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest),
          (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty := by
        intro e he
        rcases List.mem_cons.mp he with he_eq | hrest
        · rw [he_eq]
          exact ⟨hp12, (hne e₁ List.mem_cons_self).2⟩
        · exact hne e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
      have hpair' : (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest).Pairwise
          (fun a b ↦ ord.le a.targets b.targets) := by
        rw [List.pairwise_cons]
        refine ⟨fun b hb ↦ h1_le b (List.mem_cons_of_mem _ hb), ?_⟩
        exact (List.pairwise_cons.mp hpair2).2
      obtain ⟨ih_ne, ih_lt, ih_min⟩ :=
        fuseSortedCanonInstrs_props ord (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest) hne' hpair'
      refine ⟨ih_ne, ih_lt, fun x hx y hy ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]
      exact ih_min x hx (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ : CanonInstr D O)
        (by simp)
    · have hne2 : ∀ e ∈ (e₂ :: rest), (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty :=
        fun e he ↦ hne e (List.mem_cons_of_mem _ he)
      obtain ⟨ih_ne, ih_lt, ih_min⟩ := fuseSortedCanonInstrs_props ord (e₂ :: rest) hne2 hpair2
      have hlt12 : ord.lt e₁.targets e₂.targets := @lt_of_le_of_ne _ ord.toPartialOrder _ _ h12 heq
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with he_eq | he'
        · rw [he_eq]
          exact hne e₁ List.mem_cons_self
        · exact ih_ne e he'
      · rw [List.pairwise_cons]
        refine ⟨fun b hb ↦ @lt_of_lt_of_le _ ord.toPreorder _ _ _ hlt12 (ih_min b hb e₂ (by simp)),
          ih_lt⟩
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]
        rcases List.mem_cons.mp hx with hx_eq | hx'
        · rw [hx_eq]
          exact ord.le_refl _
        · exact @le_of_lt _ ord.toPreorder _ _
            (@lt_of_lt_of_le _ ord.toPreorder _ _ _ hlt12 (ih_min x hx' e₂ (by simp)))
termination_by l => l.length

/-- The target finsets of `normaliseFlatInstrs ord t` are strictly increasing under `ord`. -/
theorem normaliseFlatInstrs_pairwise_lt (ord : LinearOrder (Finset (D ⊕ O)))
    (t : DemTerm D O) :
    (normaliseFlatInstrs ord t).Pairwise (fun a b ↦ ord.lt a.targets b.targets) := by
  let l₀ := sortCanonInstrs ord (reduceRawInstrs t.topRawInstrs)
  have hne : ∀ e ∈ l₀, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty := fun e he ↦
    reduceRawInstrs_nonzero_nonempty t.topRawInstrs e ((sortCanonInstrs_perm ord _).mem_iff.mp he)
  exact (fuseSortedCanonInstrs_props ord l₀ hne (sortCanonInstrs_pairwise ord _)).2.1

/-- For every DEM term `t`, `normaliseFlatInstrs ord t` is a canonical instruction list. -/
theorem normaliseFlatInstrs_isCanonicalList (ord : LinearOrder (Finset (D ⊕ O)))
    (t : DemTerm D O) :
    IsCanonicalList (normaliseFlatInstrs ord t) := by
  let l₀ := sortCanonInstrs ord (reduceRawInstrs t.topRawInstrs)
  have hne : ∀ e ∈ l₀, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty := fun e he ↦
    reduceRawInstrs_nonzero_nonempty t.topRawInstrs e ((sortCanonInstrs_perm ord _).mem_iff.mp he)
  obtain ⟨h1, h2, _⟩ := fuseSortedCanonInstrs_props ord l₀ hne (sortCanonInstrs_pairwise ord _)
  refine ⟨h1, ?_⟩
  rw [List.Nodup, List.pairwise_map]
  exact h2.imp fun h ↦ @ne_of_lt _ ord.toPreorder _ _ h

end NormaliseAlgorithm

/-! ### 3. Reduction to Normal Form, Normal-Form Characterization, and Confluence -/

section ConfluenceAndNormalForms

variable {D O : Type*}

private lemma step_star_reduce_multiset_to_effective [DecidableEq D] [DecidableEq O]
    (p : Prob) (S : Multiset (D ⊕ O)) :
    Relation.ReflTransGen Step (.error p S) (.error p (effectiveTargets S).val) := by
  induction hcard : Multiset.card S using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hnodup : S.Nodup
    · have heff : (effectiveTargets S).val = S := by
        rw [Multiset.Nodup.ext (Finset.nodup _) hnodup]
        intro x
        rw [Finset.mem_val, mem_effectiveTargets_iff]
        by_cases hx : x ∈ S
        · rw [Multiset.count_eq_one_of_mem hnodup hx]
          exact iff_of_true odd_one hx
        · rw [Multiset.count_eq_zero_of_notMem hx]
          exact iff_of_false Nat.not_odd_zero hx
      rw [heff]
    · rw [Multiset.nodup_iff_count_le_one] at hnodup
      push Not at hnodup
      obtain ⟨x, hx2⟩ := hnodup
      have hxS : x ∈ S := by
        by_contra hnot
        rw [Multiset.count_eq_zero_of_notMem hnot] at hx2
        omega
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hxS
      have hxT : x ∈ T := by
        by_contra hnot
        rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hnot] at hx2
        omega
      obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hxT
      have hcomm : x ::ₘ x ::ₘ S' = S' + {x, x} := by
        rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      have hstep : Step (.error p (x ::ₘ x ::ₘ S')) (.error p S') := by
        rw [hcomm]
        cases x with
        | inl d => exact .r3b p S' d
        | inr o => exact .r3a p S' o
      have hlt : Multiset.card S' < n := by
        rw [← hcard]
        simp
      have heff_eq : effectiveTargets (x ::ₘ x ::ₘ S') = effectiveTargets S' :=
        effectiveTargets_add_pair S' x
      rw [heff_eq]
      exact Relation.ReflTransGen.head hstep (ih (Multiset.card S') hlt S' rfl)

private lemma step_star_single_raw_instr [DecidableEq D] [DecidableEq O]
    (p : Prob) (S : Multiset (D ⊕ O)) :
    Relation.ReflTransGen Step (.error p S)
      (if (p : ℝ) ≠ 0 ∧ (effectiveTargets S).Nonempty
        then .error p (effectiveTargets S).val
        else .empty) := by
  split_ifs with hcond
  · exact step_star_reduce_multiset_to_effective p S
  · rw [not_and_or, not_ne_iff, Finset.not_nonempty_iff_eq_empty] at hcond
    rcases hcond with hp0 | hemp
    · have hp : p = 0 := Prob.coe_injective hp0
      subst hp
      exact Relation.ReflTransGen.single (.r2a S)
    · refine Relation.ReflTransGen.trans (step_star_reduce_multiset_to_effective p S) ?_
      rw [hemp, Finset.empty_val]
      exact Relation.ReflTransGen.single (.r2b p)

private lemma step_star_seq_left {t₁ t₁' t₂ : DemTerm D O}
    (h : Relation.ReflTransGen Step t₁ t₁') :
    Relation.ReflTransGen Step (.seq t₁ t₂) (.seq t₁' t₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.seq_left hstep)

private lemma step_star_seq_right {t₁ t₂ t₂' : DemTerm D O}
    (h : Relation.ReflTransGen Step t₂ t₂') :
    Relation.ReflTransGen Step (.seq t₁ t₂) (.seq t₁ t₂') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.seq_right hstep)

private lemma step_star_evalRawInstrs_to_canon [DecidableEq D] [DecidableEq O] :
    ∀ l : List (Prob × Multiset (D ⊕ O)),
      Relation.ReflTransGen Step (evalRawInstrs l) (evalCanonList (reduceRawInstrs l))
  | [] => Relation.ReflTransGen.refl
  | [(p, S)] => by
    simp only [evalRawInstrs, reduceRawInstrs, List.filterMap_cons, List.filterMap_nil]
    split_ifs with hcond
    · simpa [hcond, CanonInstr.toTerm_def] using step_star_single_raw_instr p S
    · simpa [hcond] using step_star_single_raw_instr p S
  | (p, S) :: e₂ :: es => by
    have ih := step_star_evalRawInstrs_to_canon (e₂ :: es)
    have hhead := step_star_single_raw_instr p S
    simp only [evalRawInstrs, reduceRawInstrs] at ih ⊢
    by_cases hcond : (p : ℝ) ≠ 0 ∧ (effectiveTargets S).Nonempty
    · split_ifs at hhead
      have hcomb := (step_star_seq_left hhead).trans (step_star_seq_right ih)
      have hfilt :
          ((p, S) :: e₂ :: es).filterMap (fun x ↦
            if (x.1 : ℝ) ≠ 0 ∧ (effectiveTargets x.2).Nonempty
              then some (⟨x.1, effectiveTargets x.2⟩ : CanonInstr D O)
              else none) =
          ⟨p, effectiveTargets S⟩ ::
            (e₂ :: es).filterMap (fun x ↦
              if (x.1 : ℝ) ≠ 0 ∧ (effectiveTargets x.2).Nonempty
                then some (⟨x.1, effectiveTargets x.2⟩ : CanonInstr D O)
                else none) := by
        simp [hcond]
      rw [hfilt]
      cases hrem : (e₂ :: es).filterMap (fun x ↦
          if (x.1 : ℝ) ≠ 0 ∧ (effectiveTargets x.2).Nonempty
            then some (⟨x.1, effectiveTargets x.2⟩ : CanonInstr D O)
            else none) with
      | nil =>
        simp only [hrem, evalCanonList_nil, evalCanonList_singleton, CanonInstr.toTerm_def]
          at hcomb ⊢
        exact hcomb.tail (.r2d _)
      | cons c cs =>
        simp only [hrem, evalCanonList_cons_cons, CanonInstr.toTerm_def] at hcomb ⊢
        exact hcomb
    · split_ifs at hhead
      have hcomb := (step_star_seq_left hhead).trans (step_star_seq_right ih)
      have hfilt :
          ((p, S) :: e₂ :: es).filterMap (fun x ↦
            if (x.1 : ℝ) ≠ 0 ∧ (effectiveTargets x.2).Nonempty
              then some (⟨x.1, effectiveTargets x.2⟩ : CanonInstr D O)
              else none) =
          (e₂ :: es).filterMap (fun x ↦
            if (x.1 : ℝ) ≠ 0 ∧ (effectiveTargets x.2).Nonempty
              then some (⟨x.1, effectiveTargets x.2⟩ : CanonInstr D O)
              else none) := by
        simp [hcond]
      rw [hfilt]
      exact hcomb.tail (.r2c _)

private lemma structCong_evalCanonList_of_perm {L₁ L₂ : List (CanonInstr D O)}
    (h : L₁.Perm L₂) :
    StructCong (evalCanonList L₁) (evalCanonList L₂) := by
  induction h with
  | nil => exact .refl _
  | @cons a l₁ l₂ hperm ih =>
    cases l₁ with
    | nil =>
      cases h_nil : l₂ with
      | nil => exact .refl _
      | cons _ _ =>
        have hlen := hperm.length_eq
        simp [h_nil] at hlen
    | cons b bs =>
      cases l₂ with
      | nil =>
        have hlen := hperm.length_eq
        simp at hlen
      | cons c cs =>
        exact .seq_right ih
  | @swap a b l =>
    cases l with
    | nil => exact .error_comm _ _ _ _
    | cons c cs =>
      exact .trans (.symm (.seq_assoc _ _ _))
        (.trans (.seq_left (.error_comm _ _ _ _)) (.seq_assoc _ _ _))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private lemma step_star_fuseSortedCanonInstrs [DecidableEq D] [DecidableEq O] :
    ∀ l : List (CanonInstr D O),
      Relation.ReflTransGen Step (evalCanonList l) (evalCanonList (fuseSortedCanonInstrs l))
  | [] => by
    simp only [fuseSortedCanonInstrs]
    exact Relation.ReflTransGen.refl
  | [e] => by
    simp only [fuseSortedCanonInstrs]
    exact Relation.ReflTransGen.refl
  | e₁ :: e₂ :: rest => by
    by_cases heq : e₁.targets = e₂.targets
    · have hunfold : fuseSortedCanonInstrs (e₁ :: e₂ :: rest) =
          fuseSortedCanonInstrs (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest) := by
        conv_lhs => unfold fuseSortedCanonInstrs
        split_ifs
        rfl
      rw [hunfold]
      have hfuse : Step (.seq e₁.toTerm e₂.toTerm)
          (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ : CanonInstr D O).toTerm := by
        simp only [CanonInstr.toTerm_def]
        rw [← heq]
        exact .r1 e₁.prob e₂.prob e₁.targets.val
      have hstep : Step (evalCanonList (e₁ :: e₂ :: rest))
          (evalCanonList (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest)) := by
        cases rest with
        | nil => exact hfuse
        | cons e₃ es =>
          exact .struct_congr (.symm (.seq_assoc _ _ _)) (.seq_left hfuse) (.refl _)
      exact Relation.ReflTransGen.head hstep
        (step_star_fuseSortedCanonInstrs (⟨e₁.prob.xorFold e₂.prob, e₁.targets⟩ :: rest))
    · have hunfold : fuseSortedCanonInstrs (e₁ :: e₂ :: rest) =
          e₁ :: fuseSortedCanonInstrs (e₂ :: rest) := by
        conv_lhs => unfold fuseSortedCanonInstrs
        split_ifs
        rfl
      rw [hunfold]
      have ih := step_star_fuseSortedCanonInstrs (e₂ :: rest)
      cases hres : fuseSortedCanonInstrs (e₂ :: rest) with
      | nil =>
        rw [hres] at ih
        exact (step_star_seq_right ih).tail (.r2d _)
      | cons c cs =>
        rw [hres] at ih
        exact step_star_seq_right ih
termination_by l => l.length

private lemma reducesModCong_evalRepeatList_map [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) {R : List (ℕ+ × DemTerm D O)}
    (hrep : ∀ nb ∈ R, ReducesModCong nb.2 (normalise ord nb.2)) :
    ReducesModCong (evalRepeatList R)
      (evalRepeatList (R.map fun nb ↦ (nb.1, normalise ord nb.2))) := by
  induction R with
  | nil => exact reducesModCong_refl _
  | cons nb rs ih =>
    cases rs with
    | nil => exact reducesModCong_repeat nb.1 (hrep nb List.mem_cons_self)
    | cons nb₂ rs' =>
      exact reducesModCong_seq (reducesModCong_repeat nb.1 (hrep nb List.mem_cons_self))
        (ih (fun x hx ↦ hrep x (List.mem_cons_of_mem _ hx)))

/-- Every DEM term $t$ reduces in $\mathcal{R}$ modulo structural congruence to
`normalise ord t`. -/
theorem reducesModCong_normalise [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) (t : DemTerm D O) :
    ReducesModCong t (normalise ord t) := by
  induction hnc : t.nodeCount using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    have hrep : ∀ nb ∈ t.topRepeats, ReducesModCong nb.2 (normalise ord nb.2) := by
      intro nb hmem
      have hlt : nb.2.nodeCount < n := by
        rw [← hnc]
        exact nodeCount_lt_of_mem_topRepeats hmem
      exact ih nb.2.nodeCount hlt nb.2 rfl
    have h1 := reducesModCong_top_decompose t
    have hflat : ReducesModCong (evalRawInstrs t.topRawInstrs)
        (evalCanonList (normaliseFlatInstrs ord t)) := by
      refine reducesModCong_trans
        (reducesModCong_of_stepStar (step_star_evalRawInstrs_to_canon t.topRawInstrs)) ?_
      refine reducesModCong_trans (reducesModCong_of_structCong
        (structCong_evalCanonList_of_perm
          (sortCanonInstrs_perm ord (reduceRawInstrs t.topRawInstrs)).symm)) ?_
      exact reducesModCong_of_stepStar (step_star_fuseSortedCanonInstrs _)
    have hreps := reducesModCong_evalRepeatList_map ord hrep
    have h2 : ReducesModCong
        (joinTerms (evalRawInstrs t.topRawInstrs) (evalRepeatList t.topRepeats))
        (joinTerms (evalCanonList (normaliseFlatInstrs ord t))
          (evalRepeatList (t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)))) := by
      cases hI : t.topRawInstrs with
      | nil =>
        have hflat_nil : normaliseFlatInstrs ord t = [] := by
          simp [normaliseFlatInstrs, hI, reduceRawInstrs, sortCanonInstrs, List.mergeSort_nil,
            fuseSortedCanonInstrs]
        simp only [hflat_nil, evalRawInstrs, evalCanonList_nil, joinTerms_empty_left] at hreps ⊢
        exact hreps
      | cons e es =>
        simp only [hI] at hflat
        cases hR : t.topRepeats with
        | nil =>
          simp only [List.map_nil, evalRepeatList_nil, joinTerms_empty_right] at hflat ⊢
          exact hflat
        | cons nb rs =>
          simp only [hR] at hflat hreps ⊢
          rw [joinTerms_eq_seq (evalRawInstrs_ne_empty (List.cons_ne_nil e es))
            (evalRepeatList_ne_empty (List.cons_ne_nil nb rs))]
          exact reducesModCong_trans (reducesModCong_seq hflat hreps) (reducesModCong_joinTerms _ _)
    have hnorm_eq :
        joinTerms (evalCanonList (normaliseFlatInstrs ord t))
          (evalRepeatList (t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2))) =
        normalise ord t := by
      rw [normalise_unfold]
      cases hL : normaliseFlatInstrs ord t <;>
        cases hR : t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)
      · rfl
      · simp [evalCanonList_nil, joinTerms_empty_left]
      · simp [evalRepeatList_nil, joinTerms_empty_right]
      · rename_i a as b bs
        exact joinTerms_eq_seq (evalCanonList_ne_empty (List.cons_ne_nil a as))
          (evalRepeatList_ne_empty (List.cons_ne_nil b bs))
    rw [← hnorm_eq]
    exact reducesModCong_trans h1 h2

/-- Multi-step reduction modulo structural congruence preserves scope-local equivalence. -/
theorem soundness_of_reducesModCong [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h : ReducesModCong t₁ t₂) :
    ScopeEquiv t₁ t₂ := by
  rcases h with ⟨t', hsc, hst⟩
  exact scopeEquiv_trans hsc.scopeEquiv (soundness hst)

private def DemTerm.noSeqEmpty : DemTerm D O → Prop
  | .empty => True
  | .error _ _ => True
  | .seq t₁ t₂ => t₁ ≠ .empty ∧ t₂ ≠ .empty ∧ t₁.noSeqEmpty ∧ t₂.noSeqEmpty
  | .repeat _ body => body.noSeqEmpty

private lemma structCong_noSeqEmpty {t₁ t₂ : DemTerm D O} (h : StructCong t₁ t₂) :
    t₁.noSeqEmpty ↔ t₂.noSeqEmpty := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left h₁ ih =>
    simp only [DemTerm.noSeqEmpty]
    rw [structCong_ne_empty h₁, ih]
  | seq_right h₂ ih =>
    simp only [DemTerm.noSeqEmpty]
    rw [structCong_ne_empty h₂, ih]
  | repeat_body _ _ ih => exact ih
  | seq_assoc a b c =>
    cases a <;> cases b <;> cases c <;> simp [DemTerm.noSeqEmpty] <;> tauto
  | error_comm _ _ _ _ => simp [DemTerm.noSeqEmpty]
  | error_repeat_comm _ _ _ _ => simp [DemTerm.noSeqEmpty]

private lemma structCong_topRawInstrs_perm {t₁ t₂ : DemTerm D O} (h : StructCong t₁ t₂) :
    t₁.topRawInstrs.Perm t₂.topRawInstrs := by
  induction h with
  | refl _ => exact List.Perm.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left _ ih => exact ih.append_right _
  | seq_right _ ih => exact ih.append_left _
  | repeat_body _ _ _ => exact List.Perm.refl _
  | seq_assoc _ _ _ => simp [List.append_assoc]
  | error_comm _ _ _ _ => exact List.Perm.swap _ _ []
  | error_repeat_comm _ _ _ _ => simp

private def WellReducedTerm : DemTerm D O → Prop
  | t =>
    t.noSeqEmpty ∧
      (∀ e ∈ t.topRawInstrs, (e.1 : ℝ) ≠ 0 ∧ e.2.Nodup ∧ e.2 ≠ 0) ∧
      (t.topRawInstrs.map Prod.snd).Nodup ∧
      (∀ nb ∈ t.topRepeats, WellReducedTerm nb.2)
termination_by t => t.nodeCount
decreasing_by
  exact nodeCount_lt_of_mem_topRepeats ‹_›

private lemma wellReducedTerm_unfold (t : DemTerm D O) :
    WellReducedTerm t ↔
      t.noSeqEmpty ∧
        (∀ e ∈ t.topRawInstrs, (e.1 : ℝ) ≠ 0 ∧ e.2.Nodup ∧ e.2 ≠ 0) ∧
        (t.topRawInstrs.map Prod.snd).Nodup ∧
        (∀ nb ∈ t.topRepeats, WellReducedTerm nb.2) := by
  rw [WellReducedTerm]

private lemma wellReducedTerm_seq_iff (t₁ t₂ : DemTerm D O) :
    WellReducedTerm (.seq t₁ t₂) ↔
      t₁ ≠ .empty ∧ t₂ ≠ .empty ∧ WellReducedTerm t₁ ∧ WellReducedTerm t₂ ∧
        ∀ s₁ ∈ t₁.topRawInstrs.map Prod.snd, ∀ s₂ ∈ t₂.topRawInstrs.map Prod.snd, s₁ ≠ s₂ := by
  rw [wellReducedTerm_unfold, wellReducedTerm_unfold, wellReducedTerm_unfold]
  simp only [DemTerm.noSeqEmpty, DemTerm.topRawInstrs_seq, DemTerm.topRepeats_seq,
    List.mem_append, List.map_append, List.nodup_append]
  constructor
  · rintro ⟨⟨hne1, hne2, hns1, hns2⟩, hall, ⟨hn1, hn2, hdisj⟩, hrep⟩
    exact ⟨hne1, hne2,
      ⟨hns1, fun e he ↦ hall e (Or.inl he), hn1, fun nb hnb ↦ hrep nb (Or.inl hnb)⟩,
      ⟨hns2, fun e he ↦ hall e (Or.inr he), hn2, fun nb hnb ↦ hrep nb (Or.inr hnb)⟩,
      hdisj⟩
  · rintro ⟨hne1, hne2, ⟨hns1, hall1, hn1, hrep1⟩, ⟨hns2, hall2, hn2, hrep2⟩, hdisj⟩
    refine ⟨⟨hne1, hne2, hns1, hns2⟩, ?_, ⟨hn1, hn2, hdisj⟩, ?_⟩
    · rintro e (he | he)
      · exact hall1 e he
      · exact hall2 e he
    · rintro nb (hnb | hnb)
      · exact hrep1 nb hnb
      · exact hrep2 nb hnb

private lemma wellReducedTerm_repeat_iff (n : ℕ+) (body : DemTerm D O) :
    WellReducedTerm (.repeat n body) ↔ WellReducedTerm body := by
  rw [wellReducedTerm_unfold]
  simp only [DemTerm.noSeqEmpty, DemTerm.topRawInstrs_repeat, List.not_mem_nil, false_implies,
    implies_true, List.map_nil, List.nodup_nil, DemTerm.topRepeats_repeat, List.mem_singleton,
    forall_eq, true_and]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [wellReducedTerm_unfold] at h
  exact h.1

private lemma structCong_wellReducedTerm {t₁ t₂ : DemTerm D O} (h : StructCong t₁ t₂) :
    WellReducedTerm t₁ ↔ WellReducedTerm t₂ := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left h₁ ih =>
    rw [wellReducedTerm_seq_iff, wellReducedTerm_seq_iff, structCong_ne_empty h₁, ih]
    have hperm := (structCong_topRawInstrs_perm h₁).map Prod.snd
    refine ⟨fun ⟨a, b, c, d, hd⟩ ↦
        ⟨a, b, c, d, fun s₁ hx s₂ hy ↦ hd s₁ (hperm.mem_iff.mpr hx) s₂ hy⟩,
      fun ⟨a, b, c, d, hd⟩ ↦
        ⟨a, b, c, d, fun s₁ hx s₂ hy ↦ hd s₁ (hperm.mem_iff.mp hx) s₂ hy⟩⟩
  | seq_right h₂ ih =>
    rw [wellReducedTerm_seq_iff, wellReducedTerm_seq_iff, structCong_ne_empty h₂, ih]
    have hperm := (structCong_topRawInstrs_perm h₂).map Prod.snd
    refine ⟨fun ⟨a, b, c, d, hd⟩ ↦
        ⟨a, b, c, d, fun s₁ hx s₂ hy ↦ hd s₁ hx s₂ (hperm.mem_iff.mpr hy)⟩,
      fun ⟨a, b, c, d, hd⟩ ↦
        ⟨a, b, c, d, fun s₁ hx s₂ hy ↦ hd s₁ hx s₂ (hperm.mem_iff.mp hy)⟩⟩
  | repeat_body _ _ ih =>
    rw [wellReducedTerm_repeat_iff, wellReducedTerm_repeat_iff]
    exact ih
  | seq_assoc a b c =>
    rw [wellReducedTerm_unfold, wellReducedTerm_unfold]
    simp only [DemTerm.topRawInstrs_seq, DemTerm.topRepeats_seq, List.append_assoc,
      DemTerm.noSeqEmpty]
    cases a <;> cases b <;> cases c <;> simp <;> tauto
  | error_comm p₁ p₂ S₁ S₂ =>
    rw [wellReducedTerm_unfold, wellReducedTerm_unfold]
    simp only [DemTerm.noSeqEmpty, DemTerm.topRawInstrs_seq, DemTerm.topRawInstrs_error,
      DemTerm.topRepeats_seq, DemTerm.topRepeats_error, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons,
      List.map_nil, List.nodup_cons, List.nodup_nil, and_true, eq_comm]
    tauto
  | error_repeat_comm p S n body =>
    rw [wellReducedTerm_unfold, wellReducedTerm_unfold]
    simp [DemTerm.noSeqEmpty]

private lemma wellReducedTerm_evalCanonList {L : List (CanonInstr D O)}
    (hcan : IsCanonicalList L) :
    WellReducedTerm (evalCanonList L) := by
  induction L with
  | nil =>
    rw [wellReducedTerm_unfold]
    simp [DemTerm.noSeqEmpty]
  | cons e es ih =>
    have hcan_es : IsCanonicalList es :=
      ⟨fun x hx ↦ hcan.1 x (List.mem_cons_of_mem _ hx), (List.nodup_cons.mp hcan.2).2⟩
    cases es with
    | nil =>
      rw [wellReducedTerm_unfold]
      rcases hcan.1 e List.mem_cons_self with ⟨hp, hne⟩
      refine ⟨by simp [evalCanonList_singleton, CanonInstr.toTerm_def, DemTerm.noSeqEmpty],
        ?_, ?_, ?_⟩
      · simp [evalCanonList_singleton, CanonInstr.toTerm_def, hp, e.targets.nodup,
          Finset.val_eq_zero.not.mpr hne.ne_empty]
      · simp [evalCanonList_singleton, CanonInstr.toTerm_def]
      · simp [evalCanonList_singleton, CanonInstr.toTerm_def]
    | cons e₂ es' =>
      rw [evalCanonList_cons_cons, wellReducedTerm_seq_iff]
      have he : WellReducedTerm e.toTerm := by
        rw [wellReducedTerm_unfold]
        rcases hcan.1 e List.mem_cons_self with ⟨hp, hne⟩
        refine ⟨by simp [CanonInstr.toTerm_def, DemTerm.noSeqEmpty], ?_, ?_, ?_⟩
        · simp [CanonInstr.toTerm_def, hp, e.targets.nodup,
            Finset.val_eq_zero.not.mpr hne.ne_empty]
        · simp [CanonInstr.toTerm_def]
        · simp [CanonInstr.toTerm_def]
      refine ⟨by simp [CanonInstr.toTerm_def], by cases es' <;> simp [CanonInstr.toTerm_def],
        he, ih hcan_es, ?_⟩
      have htop_eval : ∀ M : List (CanonInstr D O),
          (evalCanonList M).topRawInstrs.map Prod.snd = M.map (fun x ↦ x.targets.val) := by
        intro M
        induction M with
        | nil => rfl
        | cons a ms ihm =>
          cases ms with
          | nil => simp [evalCanonList_singleton, CanonInstr.toTerm_def]
          | cons b bs => simp [evalCanonList_cons_cons, CanonInstr.toTerm_def, ihm]
      simp only [CanonInstr.toTerm_def, DemTerm.topRawInstrs_error, List.map_cons, List.map_nil,
        htop_eval, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      intro s₂ hmem_s₂ heq_val
      have hnotmem := (List.nodup_cons.mp hcan.2).1
      rw [List.map_cons, List.mem_cons, List.mem_map] at hnotmem
      rcases hmem_s₂ with rfl | hmem_es'
      · exact hnotmem (Or.inl (Finset.val_inj.mp heq_val))
      · rcases List.mem_map.mp hmem_es' with ⟨x, hx, rfl⟩
        exact hnotmem (Or.inr ⟨x, hx, (Finset.val_inj.mp heq_val).symm⟩)

private lemma wellReducedTerm_evalRepeatList {R : List (ℕ+ × DemTerm D O)}
    (hrep : ∀ nb ∈ R, WellReducedTerm nb.2) :
    WellReducedTerm (evalRepeatList R) := by
  induction R with
  | nil =>
    rw [wellReducedTerm_unfold]
    simp [DemTerm.noSeqEmpty]
  | cons nb rs ih =>
    cases rs with
    | nil =>
      rw [evalRepeatList_singleton, wellReducedTerm_repeat_iff]
      exact hrep nb List.mem_cons_self
    | cons nb₂ rs' =>
      rw [evalRepeatList_cons_cons, wellReducedTerm_seq_iff]
      refine ⟨by simp, by cases rs' <;> simp, ?_,
        ih (fun x hx ↦ hrep x (List.mem_cons_of_mem _ hx)), by simp⟩
      rw [wellReducedTerm_repeat_iff]
      exact hrep nb List.mem_cons_self

private lemma wellReducedTerm_normalise [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) (t : DemTerm D O) :
    WellReducedTerm (normalise ord t) := by
  induction hnc : t.nodeCount using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    have hrep : ∀ nb ∈ t.topRepeats, WellReducedTerm (normalise ord nb.2) := by
      intro nb hmem
      have hlt : nb.2.nodeCount < n := by
        rw [← hnc]
        exact nodeCount_lt_of_mem_topRepeats hmem
      exact ih nb.2.nodeCount hlt nb.2 rfl
    rw [normalise_unfold]
    have hcan := wellReducedTerm_evalCanonList (normaliseFlatInstrs_isCanonicalList ord t)
    have hreps := wellReducedTerm_evalRepeatList
      (R := t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2))
      (by
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact hrep)
    cases hL : normaliseFlatInstrs ord t <;>
      cases hR : t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)
    · rw [wellReducedTerm_unfold]; simp [DemTerm.noSeqEmpty]
    · simpa [hR] using hreps
    · simpa [hL] using hcan
    · rw [wellReducedTerm_seq_iff]
      rename_i a as b bs
      have hneL : evalCanonList (a :: as) ≠ .empty := by
        cases as <;> simp [evalCanonList_singleton, evalCanonList_cons_cons, CanonInstr.toTerm_def]
      have hneR : evalRepeatList (b :: bs) ≠ .empty := by
        cases bs <;> simp
      have htopR : (evalRepeatList (b :: bs)).topRawInstrs = [] := by
        clear hneR hreps hR hcan
        induction bs generalizing b with
        | nil => rfl
        | cons c cs ihc => simp [evalRepeatList_cons_cons, ihc]
      refine ⟨hneL, hneR, ?_, ?_, by simp [htopR]⟩
      · simpa [hL] using hcan
      · simpa [hR] using hreps

private lemma not_step_of_wellReducedTerm {t t' : DemTerm D O}
    (hw : WellReducedTerm t) (h : Step t t') : False := by
  induction h with
  | r1 p₁ p₂ S =>
    rw [wellReducedTerm_unfold] at hw
    simp at hw
  | r2a S =>
    rw [wellReducedTerm_unfold] at hw
    simp at hw
  | r2b p =>
    rw [wellReducedTerm_unfold] at hw
    simp at hw
  | r2c u =>
    rw [wellReducedTerm_unfold] at hw
    simp [DemTerm.noSeqEmpty] at hw
  | r2d u =>
    rw [wellReducedTerm_unfold] at hw
    simp [DemTerm.noSeqEmpty] at hw
  | r3a p S j =>
    classical
    rw [wellReducedTerm_unfold] at hw
    rcases hw with ⟨_, hall, _, _⟩
    have hnd := (hall (p, S + {Sum.inr j, Sum.inr j}) (by simp)).2.1
    have hcnt := (Multiset.nodup_iff_count_le_one.mp hnd) (Sum.inr j)
    rw [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_singleton_self] at hcnt
    omega
  | r3b p S i =>
    classical
    rw [wellReducedTerm_unfold] at hw
    rcases hw with ⟨_, hall, _, _⟩
    have hnd := (hall (p, S + {Sum.inl i, Sum.inl i}) (by simp)).2.1
    have hcnt := (Multiset.nodup_iff_count_le_one.mp hnd) (Sum.inl i)
    rw [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_singleton_self] at hcnt
    omega
  | seq_left _ ih =>
    rw [wellReducedTerm_seq_iff] at hw
    exact ih hw.2.2.1
  | seq_right _ ih =>
    rw [wellReducedTerm_seq_iff] at hw
    exact ih hw.2.2.2.1
  | repeat_body _ _ ih =>
    rw [wellReducedTerm_repeat_iff] at hw
    exact ih hw
  | struct_congr h₁ _ _ ih =>
    exact ih ((structCong_wellReducedTerm h₁).mp hw)

/-- Every normalised term `normalise ord t` is in normal form under $\mathcal{R}$ (no rewriting
rule applies to it). -/
theorem normalise_isNormalForm [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) (t : DemTerm D O) :
    IsNormalForm (normalise ord t) := by
  rintro ⟨t', hstep⟩
  exact not_step_of_wellReducedTerm (wellReducedTerm_normalise ord t) hstep

/-- Every normal form `t` is structurally congruent to `normalise ord t`. -/
theorem structCong_normalise_of_isNormalForm [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) {t : DemTerm D O} (hnf : IsNormalForm t) :
    StructCong t (normalise ord t) := by
  rcases reducesModCong_normalise ord t with ⟨t', hsc, hst⟩
  cases Relation.ReflTransGen.cases_head hst with
  | inl heq =>
    subst heq
    exact hsc
  | inr hex =>
    rcases hex with ⟨w, hstep, _⟩
    exact absurd ⟨w, .struct_congr hsc hstep (.refl w)⟩ hnf

/-- Existence of normal forms: every DEM term reduces modulo
structural congruence to a normal form in $\mathcal{R}$. -/
theorem normalForm_exists (t : DemTerm D O) :
    ∃ nf : DemTerm D O, ReducesModCong t nf ∧ IsNormalForm nf := by
  classical
  let ord : LinearOrder (Finset (D ⊕ O)) :=
    @WellFounded.wellOrderExtension _ (fun _ _ ↦ False) ⟨fun _ ↦ ⟨_, fun _ h ↦ False.elim h⟩⟩
  exact ⟨normalise ord t, reducesModCong_normalise ord t, normalise_isNormalForm ord t⟩

private lemma scopeDist_normalise_eq_evalCanonList [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) (t : DemTerm D O) :
    scopeDist (normalise ord t) = scopeDist (evalCanonList (normaliseFlatInstrs ord t)) := by
  rw [normalise_unfold]
  cases hL : normaliseFlatInstrs ord t <;>
    cases hR : t.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)
  · rfl
  · simp [scopeDist_evalRepeatList]
  · rfl
  · simp [scopeDist_evalRepeatList]

/-- Two DEM terms have identical `normalise ord` outputs if and only if they are scope-locally
equivalent ($t_1 \sim t_2 \iff \mathrm{nf}(t_1) = \mathrm{nf}(t_2)$). -/
theorem normalise_eq_iff_scopeEquiv [DecidableEq D] [DecidableEq O]
    (ord : LinearOrder (Finset (D ⊕ O))) (t₁ t₂ : DemTerm D O) :
    normalise ord t₁ = normalise ord t₂ ↔ ScopeEquiv t₁ t₂ := by
  constructor
  · intro heq
    have h₁ := soundness_of_reducesModCong (reducesModCong_normalise ord t₁)
    have h₂ := soundness_of_reducesModCong (reducesModCong_normalise ord t₂)
    rw [heq] at h₁
    exact scopeEquiv_trans h₁ (scopeEquiv_symm h₂)
  · induction hnc : t₁.nodeCount using Nat.strong_induction_on generalizing t₁ t₂ with
    | ind n ih =>
      intro hsim
      have htop_dist : scopeDist t₁ = scopeDist t₂ := by
        simpa using (scopeEquiv_iff.mp hsim).2 []
      have hcan_dist :
          scopeDist (evalCanonList (normaliseFlatInstrs ord t₁)) =
            scopeDist (evalCanonList (normaliseFlatInstrs ord t₂)) := by
        rw [← scopeDist_normalise_eq_evalCanonList ord t₁,
          ← scopeDist_normalise_eq_evalCanonList ord t₂]
        have hs₁ := (soundness_of_reducesModCong (reducesModCong_normalise ord t₁)).2 []
        have hs₂ := (soundness_of_reducesModCong (reducesModCong_normalise ord t₂)).2 []
        simp only [subtermAtScope_nil, Option.map_some, Option.some.injEq] at hs₁ hs₂
        rw [← hs₁, ← hs₂, htop_dist]
      have hperm : (normaliseFlatInstrs ord t₁).Perm (normaliseFlatInstrs ord t₂) :=
        canonList_perm_of_scopeDist_eq (normaliseFlatInstrs_isCanonicalList ord t₁)
          (normaliseFlatInstrs_isCanonicalList ord t₂) hcan_dist
      have hflat_eq : normaliseFlatInstrs ord t₁ = normaliseFlatInstrs ord t₂ :=
        hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₂ (@lt_asymm _ ord.toPreorder _ _ h₁))
          (normaliseFlatInstrs_pairwise_lt ord t₁) (normaliseFlatInstrs_pairwise_lt ord t₂)
      have hsk : t₁.topRepeats.map (fun nb ↦ SkeletonNode.node nb.1 nb.2.skeleton) =
          t₂.topRepeats.map (fun nb ↦ SkeletonNode.node nb.1 nb.2.skeleton) := by
        rw [← skeleton_eq_topRepeats_map, ← skeleton_eq_topRepeats_map]
        exact (scopeEquiv_iff.mp hsim).1
      have hlen : t₁.topRepeats.length = t₂.topRepeats.length := by
        have := congrArg List.length hsk
        simpa using this
      have hreps_eq :
          (t₁.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)) =
            (t₂.topRepeats.map fun nb ↦ (nb.1, normalise ord nb.2)) := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        simp only [List.length_map] at hi₁ hi₂
        simp only [List.getElem_map]
        have hnode_eq :
            SkeletonNode.node (t₁.topRepeats[i]).1 (t₁.topRepeats[i]).2.skeleton =
              SkeletonNode.node (t₂.topRepeats[i]).1 (t₂.topRepeats[i]).2.skeleton := by
          have := congrArg (fun l ↦ l[i]?) hsk
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at this
          exact this
        injection hnode_eq with hc_eq hsk_body
        have hb_sim : ScopeEquiv (t₁.topRepeats[i]).2 (t₂.topRepeats[i]).2 := by
          refine ⟨hsk_body, fun rest ↦ ?_⟩
          have hpath := (scopeEquiv_iff.mp hsim).2 (i :: rest)
          simp only [subtermAtScope_cons, ← topRepeats_map_snd_eq_topRepeatBodies,
            List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
            Option.map_some, Option.bind_some] at hpath
          exact hpath
        have hlt : (t₁.topRepeats[i]).2.nodeCount < n := by
          rw [← hnc]
          exact nodeCount_lt_of_mem_topRepeats (List.getElem_mem hi₁)
        exact Prod.ext hc_eq (ih (t₁.topRepeats[i]).2.nodeCount hlt (t₁.topRepeats[i]).2
          (t₂.topRepeats[i]).2 rfl hb_sim)
      rw [normalise_unfold, normalise_unfold]
      rw [hflat_eq, hreps_eq]

/-- Uniqueness of normal forms: any two normal forms of the same DEM
term $t$ are structurally congruent (equal up to same-scope instruction permutation). -/
theorem normalForm_unique {t nf₁ nf₂ : DemTerm D O}
    (h₁ : ReducesModCong t nf₁) (hnf₁ : IsNormalForm nf₁)
    (h₂ : ReducesModCong t nf₂) (hnf₂ : IsNormalForm nf₂) :
    StructCong nf₁ nf₂ := by
  classical
  let ord : LinearOrder (Finset (D ⊕ O)) :=
    @WellFounded.wellOrderExtension _ (fun _ _ ↦ False) ⟨fun _ ↦ ⟨_, fun _ h ↦ False.elim h⟩⟩
  have hsim : ScopeEquiv nf₁ nf₂ :=
    scopeEquiv_trans (scopeEquiv_symm (soundness_of_reducesModCong h₁))
      (soundness_of_reducesModCong h₂)
  have heq : normalise ord nf₁ = normalise ord nf₂ :=
    (normalise_eq_iff_scopeEquiv ord nf₁ nf₂).mpr hsim
  exact (structCong_normalise_of_isNormalForm ord hnf₁).trans
    (heq ▸ (structCong_normalise_of_isNormalForm ord hnf₂).symm)

end ConfluenceAndNormalForms

end Papers.arxiv_2606_14677

end
