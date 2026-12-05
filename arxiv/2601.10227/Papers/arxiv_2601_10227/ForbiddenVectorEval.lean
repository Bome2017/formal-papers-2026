module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.ForbiddenVector

/-!
# Computable Evaluator for the Vector of Forbidden Elements

This module defines a computable `Option ℕ` evaluator mirroring the iterative forbidden-vector
construction over `ℕ∞`, together with soundness theorems and a sorted-list bridge for evaluating
concrete examples in Section 2.1 and Section 3 of Lorenzo Campioni, *Unrefinable Partitions into
Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.toENatOpt`, `Papers.arxiv_2601_10227.optMin`,
  `Papers.arxiv_2601_10227.optAdd`, `Papers.arxiv_2601_10227.evalProgressionList`,
  `Papers.arxiv_2601_10227.evalMixedSumList`,
  `Papers.arxiv_2601_10227.evalClosureOnceList`, `Papers.arxiv_2601_10227.evalClosureList`,
  `Papers.arxiv_2601_10227.evalProcessPartList`,
  `Papers.arxiv_2601_10227.evalVectorOfList`: computable `Option ℕ` evaluators for the
  forbidden-vector steps.
- `Papers.arxiv_2601_10227.RepVec`, `Papers.arxiv_2601_10227.repVec_apply`,
  `Papers.arxiv_2601_10227.repVec_progression`, `Papers.arxiv_2601_10227.repVec_mixedSum`,
  `Papers.arxiv_2601_10227.repVec_closure`, `Papers.arxiv_2601_10227.repVec_processPart`,
  `Papers.arxiv_2601_10227.repVec_vectorOfList`,
  `Papers.arxiv_2601_10227.length_evalVectorOfList`,
  `Papers.arxiv_2601_10227.evalVectorOfList_def`,
  `Papers.arxiv_2601_10227.evalVectorOfList_append`,
  `Papers.arxiv_2601_10227.evalVectorOfList_snoc`,
  `Papers.arxiv_2601_10227.sort_le_eq_of_sorted`,
  `Papers.arxiv_2601_10227.forbiddenVector_eq_of_sorted`,
  `Papers.arxiv_2601_10227.list_ofFn_forbiddenVector_eq`,
  `Papers.arxiv_2601_10227.forbiddenVector_comp_cast_eq_of_list_ofFn`: representation soundness
  and sorted-list evaluation bridge for `forbiddenVector`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:156-204` (, computational bridge for Definition 4):
  `evalProgressionList`, `evalMixedSumList`, `evalClosureList`, `evalProcessPartList`,
  `evalVectorOfList`, `repVec_vectorOfList`, `forbiddenVector_eq_of_sorted`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_10227

section ComputableEvaluator

/-- Convert an `Option ℕ` entry (`none` representing `∞`) into `ℕ∞`. -/
@[expose] def toENatOpt : Option ℕ → ℕ∞
  | none => ⊤
  | some n => (n : ℕ∞)

/-- Minimum of two `Option ℕ` values where `none` represents `∞`. -/
@[expose] def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Addition of two `Option ℕ` values where `none` represents `∞`. -/
@[expose] def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

private lemma toENatOpt_optMin (x y : Option ℕ) :
    toENatOpt (optMin x y) = min (toENatOpt x) (toENatOpt y) := by
  cases x with
  | none => cases y <;> simp [toENatOpt, optMin]
  | some a =>
    cases y with
    | none => simp [toENatOpt, optMin]
    | some b =>
      simp only [toENatOpt, optMin, Nat.min_def]
      rcases le_or_gt a b with h | h
      · rw [ite_eq_left h, min_eq_left (ENat.natCast_le_natCast.mpr h)]
      · rw [ite_eq_right (not_le.mpr h),
          min_eq_right (ENat.natCast_le_natCast.mpr h.le)]

private lemma toENatOpt_optAdd (x y : Option ℕ) :
    toENatOpt (optAdd x y) = toENatOpt x + toENatOpt y := by
  cases x <;> cases y <;> rfl

private lemma finset_inf_eq_toENatOpt_foldr {α : Type*} [DecidableEq α] (l : List α)
    (f : α → ℕ∞) (g : α → Option ℕ) (hfg : ∀ x ∈ l, f x = toENatOpt (g x)) :
    l.toFinset.inf f = toENatOpt ((l.map g).foldr optMin none) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.toFinset_cons, Finset.inf_insert, List.map_cons, List.foldr_cons,
      toENatOpt_optMin, hfg a List.mem_cons_self,
      ih (fun x hx ↦ hfg x (List.mem_cons_of_mem a hx))]

/-- Computable list evaluator for `forbiddenProgressionStep`. -/
@[expose] def evalProgressionList (m₁ : ℕ) (l : List (Option ℕ)) (μ : ℕ) : List (Option ℕ) :=
  List.ofFn fun i : Fin m₁ ↦
    let vi := l.getD i.1 none
    let left := if i.1 = μ % m₁ then optMin vi (some μ) else vi
    let ks := (List.range (m₁ / Nat.gcd m₁ μ)).map (· + 1)
    let right := (ks.map fun k ↦
      if (m₁ + k * μ) % m₁ = i.1 then some (m₁ + k * μ) else none).foldr optMin none
    optMin left right

/-- Computable list evaluator for `forbiddenMixedSumStep`. -/
@[expose] def evalMixedSumList (m₁ : ℕ) (l : List (Option ℕ)) (μ : ℕ) : List (Option ℕ) :=
  List.ofFn fun i : Fin m₁ ↦
    let vi := l.getD i.1 none
    let right := ((List.finRange m₁).map fun j : Fin m₁ ↦
      if j.1 ≠ μ % m₁ ∧ (j.1 + μ) % m₁ = i.1 then optAdd (l.getD j.1 none) (some μ)
      else none).foldr optMin none
    optMin vi right

/-- Computable list evaluator for `forbiddenClosureOnce`. -/
@[expose] def evalClosureOnceList (m₁ : ℕ) (l : List (Option ℕ)) : List (Option ℕ) :=
  List.ofFn fun i : Fin m₁ ↦
    let vi := l.getD i.1 none
    let pairs := (List.finRange m₁).product (List.finRange m₁)
    let right := (pairs.map fun p : Fin m₁ × Fin m₁ ↦
      if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = i.1 then
        optAdd (l.getD p.1.1 none) (l.getD p.2.1 none)
      else none).foldr optMin none
    optMin vi right

/-- Computable list evaluator for `forbiddenClosure`. -/
@[expose] def evalClosureList (m₁ : ℕ) (l : List (Option ℕ)) : List (Option ℕ) :=
  (evalClosureOnceList m₁)^[m₁] l

/-- Computable list evaluator for `forbiddenProcessPart`. -/
@[expose] def evalProcessPartList (m₁ : ℕ) (l : List (Option ℕ)) (μ : ℕ) : List (Option ℕ) :=
  if 0 < m₁ then
    match l.getD (μ % m₁) none with
    | some cur =>
      if cur < μ then l
      else evalClosureList m₁ (evalMixedSumList m₁ (evalProgressionList m₁ l μ) μ)
    | none => evalClosureList m₁ (evalMixedSumList m₁ (evalProgressionList m₁ l μ) μ)
  else l

/-- Computable list evaluator for `forbiddenVectorOfList`. -/
@[expose] def evalVectorOfList (m₁ : ℕ) (mus : List ℕ) : List (Option ℕ) :=
  mus.foldl (evalProcessPartList m₁) (List.replicate m₁ none)

/-- Relation asserting that `vec : Fin m₁ → ℕ∞` is represented by `l : List (Option ℕ)`. -/
def RepVec {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) (l : List (Option ℕ)) : Prop :=
  ∀ i : Fin m₁, vec i = toENatOpt (l.getD i.1 none)

theorem repVec_def {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) (l : List (Option ℕ)) :
    RepVec vec l = ∀ i : Fin m₁, vec i = toENatOpt (l.getD i.1 none) := by
  rfl

@[simp]
theorem repVec_iff {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)} :
    RepVec vec l ↔ ∀ i : Fin m₁, vec i = toENatOpt (l.getD i.1 none) := by
  rfl

theorem repVec_apply {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)}
    (h : RepVec vec l) (i : Fin m₁) :
    vec i = toENatOpt (l.getD i.1 none) :=
  h i

private lemma getD_ofFn {m₁ : ℕ} (f : Fin m₁ → Option ℕ) (i : Fin m₁) :
    (List.ofFn f).getD i.1 none = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

/-- Soundness of `evalProgressionList` with respect to `forbiddenProgressionStep`. -/
theorem repVec_progression {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)}
    (hrep : RepVec vec l) (μ : ℕ) :
    RepVec (forbiddenProgressionStep m₁ vec μ) (evalProgressionList m₁ l μ) := by
  intro i
  rw [forbiddenProgressionStep_apply, evalProgressionList, getD_ofFn, toENatOpt_optMin]
  congr 1
  · split_ifs
    · rw [toENatOpt_optMin, hrep i]; rfl
    · exact hrep i
  · have hset : Finset.Icc 1 (m₁ / Nat.gcd m₁ μ) =
        ((List.range (m₁ / Nat.gcd m₁ μ)).map (· + 1)).toFinset := by
      ext k
      simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, List.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hset]
    exact finset_inf_eq_toENatOpt_foldr _ _ _ fun k _ ↦ by split_ifs <;> rfl

/-- Soundness of `evalMixedSumList` with respect to `forbiddenMixedSumStep`. -/
theorem repVec_mixedSum {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)}
    (hrep : RepVec vec l) (μ : ℕ) :
    RepVec (forbiddenMixedSumStep m₁ vec μ) (evalMixedSumList m₁ l μ) := by
  intro i
  rw [forbiddenMixedSumStep_apply, evalMixedSumList, getD_ofFn, toENatOpt_optMin, hrep i]
  congr 1
  have huniv : (Finset.univ : Finset (Fin m₁)) = (List.finRange m₁).toFinset := by
    ext j; simp
  rw [huniv]
  refine finset_inf_eq_toENatOpt_foldr _ _ _ fun j _ ↦ ?_
  split_ifs
  · rw [toENatOpt_optAdd, hrep j]; rfl
  · rfl

private lemma repVec_closureOnce {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)}
    (hrep : RepVec vec l) :
    RepVec (forbiddenClosureOnce m₁ vec) (evalClosureOnceList m₁ l) := by
  intro i
  rw [forbiddenClosureOnce_apply, evalClosureOnceList, getD_ofFn, toENatOpt_optMin, hrep i]
  congr 1
  have huniv : (Finset.univ : Finset (Fin m₁ × Fin m₁)) =
      ((List.finRange m₁).product (List.finRange m₁)).toFinset := by
    ext ⟨s, j⟩; simp
  rw [huniv]
  refine finset_inf_eq_toENatOpt_foldr _ _ _ fun p _ ↦ ?_
  split_ifs
  · rw [toENatOpt_optAdd, hrep p.1, hrep p.2]
  · rfl

/-- Soundness of `evalClosureList` with respect to `forbiddenClosure`. -/
theorem repVec_closure {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)}
    (hrep : RepVec vec l) :
    RepVec (forbiddenClosure m₁ vec) (evalClosureList m₁ l) := by
  rw [forbiddenClosure_def, evalClosureList]
  suffices ∀ n : ℕ, RepVec ((forbiddenClosureOnce m₁)^[n] vec)
      ((evalClosureOnceList m₁)^[n] l) from this m₁
  intro n
  induction n with
  | zero => exact hrep
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact repVec_closureOnce ih

/-- Soundness of `evalProcessPartList` with respect to `forbiddenProcessPart`. -/
theorem repVec_processPart {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} {l : List (Option ℕ)}
    (hrep : RepVec vec l) (μ : ℕ) :
    RepVec (forbiddenProcessPart m₁ vec μ) (evalProcessPartList m₁ l μ) := by
  rw [forbiddenProcessPart_def, evalProcessPartList]
  by_cases hm₁ : 0 < m₁
  · rw [dite_eq_left hm₁, ite_eq_left hm₁]
    have hr := hrep ⟨μ % m₁, Nat.mod_lt μ hm₁⟩
    cases hget : l.getD (μ % m₁) none with
    | none =>
      rw [hget] at hr
      dsimp only
      have hnlt : ¬ vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞) := by
        rw [hr]; exact not_lt_of_ge le_top
      rw [ite_eq_right hnlt]
      exact repVec_closure (repVec_mixedSum (repVec_progression hrep μ) μ)
    | some cur =>
      rw [hget] at hr
      dsimp only
      by_cases hlt : cur < μ
      · have hlt' : vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞) := by
          rw [hr]; exact ENat.natCast_lt_natCast.mpr hlt
        rw [ite_eq_left hlt', ite_eq_left hlt]
        exact hrep
      · have hnlt' : ¬ vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞) := by
          rw [hr]; exact mt ENat.natCast_lt_natCast.mp hlt
        rw [ite_eq_right hnlt', ite_eq_right hlt]
        exact repVec_closure (repVec_mixedSum (repVec_progression hrep μ) μ)
  · rw [dite_eq_right hm₁, ite_eq_right hm₁]
    exact hrep

/-- Soundness of `evalVectorOfList` with respect to `forbiddenVectorOfList`. -/
theorem repVec_vectorOfList (m₁ : ℕ) (mus : List ℕ) :
    RepVec (forbiddenVectorOfList m₁ mus) (evalVectorOfList m₁ mus) := by
  rw [forbiddenVectorOfList_def, evalVectorOfList]
  have hinit : RepVec (fun _ : Fin m₁ ↦ (⊤ : ℕ∞)) (List.replicate m₁ none) := by
    intro i
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]
    rfl
  suffices ∀ (ms : List ℕ) (vec : Fin m₁ → ℕ∞) (l : List (Option ℕ)),
      RepVec vec l →
      RepVec (ms.foldl (forbiddenProcessPart m₁) vec) (ms.foldl (evalProcessPartList m₁) l) from
    this mus _ _ hinit
  intro ms
  induction ms with
  | nil => intro _ _ h; exact h
  | cons a ms ih =>
    intro vec l h
    exact ih _ _ (repVec_processPart h a)

/-- Identification of `Finset.sort (· ≤ ·)` with an explicitly sorted nodup list having the same
membership. -/
theorem sort_le_eq_of_sorted {s : Finset ℕ} {l : List ℕ}
    (hnd : l.Nodup) (hpw : l.Pairwise (· ≤ ·)) (heq : ∀ x, x ∈ l ↔ x ∈ s) :
    s.sort (· ≤ ·) = l := by
  refine (List.perm_iff_count.mpr fun a ↦ ?_).eq_of_pairwise' (s.pairwise_sort (· ≤ ·)) hpw
  by_cases ha : a ∈ l
  · have has : a ∈ s := (heq a).mp ha
    rw [List.count_eq_one_of_mem hnd ha,
      List.count_eq_one_of_mem (s.sort_nodup (· ≤ ·)) ((s.mem_sort (· ≤ ·)).mpr has)]
  · have has : a ∉ s := fun hs ↦ ha ((heq a).mpr hs)
    rw [List.count_eq_zero.mpr ha,
      List.count_eq_zero.mpr (mt (s.mem_sort (· ≤ ·)).mp has)]

/-- Bridge identifying `forbiddenVector p` with `forbiddenVectorOfList` on a sorted list of
non-minimal missing parts. -/
theorem forbiddenVector_eq_of_sorted {N : ℕ} {p : N.Partition} {mus : List ℕ}
    (hnd : mus.Nodup) (hpw : mus.Pairwise (· ≤ ·))
    (heq : ∀ x, x ∈ mus ↔ x ∈ missingParts p ∧ x ≠ distinctMex p) :
    forbiddenVector p = forbiddenVectorOfList (distinctMex p) mus := by
  rw [forbiddenVector_def, sortedNonMexMissingParts_def]
  congr 1
  refine sort_le_eq_of_sorted hnd hpw fun x ↦ ?_
  rw [heq, Finset.mem_erase, and_comm]

private lemma length_evalClosureList (m₁ : ℕ) (l : List (Option ℕ)) (hl : l.length = m₁) :
    (evalClosureList m₁ l).length = m₁ := by
  rw [evalClosureList]
  cases m₁ with
  | zero => simpa using hl
  | succ k => rw [Function.iterate_succ_apply']; simp [evalClosureOnceList]

private lemma length_evalProcessPartList (m₁ : ℕ) (l : List (Option ℕ)) (μ : ℕ)
    (hl : l.length = m₁) :
    (evalProcessPartList m₁ l μ).length = m₁ := by
  rw [evalProcessPartList]
  split_ifs
  · cases l.getD (μ % m₁) none with
    | none => exact length_evalClosureList m₁ _ (by simp [evalMixedSumList])
    | some _ =>
      dsimp only; split_ifs
      · exact hl
      · exact length_evalClosureList m₁ _ (by simp [evalMixedSumList])
  · exact hl

/-- Length preservation for `evalVectorOfList`. -/
theorem length_evalVectorOfList (m₁ : ℕ) (mus : List ℕ) :
    (evalVectorOfList m₁ mus).length = m₁ := by
  rw [evalVectorOfList]
  suffices ∀ (ms : List ℕ) (l : List (Option ℕ)), l.length = m₁ →
      (ms.foldl (evalProcessPartList m₁) l).length = m₁ from
    this mus (List.replicate m₁ none) List.length_replicate
  intro ms
  induction ms with
  | nil => intro _ hl; exact hl
  | cons a ms ih => intro l hl; exact ih _ (length_evalProcessPartList m₁ l a hl)

/-- Definitional equation for `evalVectorOfList`. -/
theorem evalVectorOfList_def (m₁ : ℕ) (mus : List ℕ) :
    evalVectorOfList m₁ mus = mus.foldl (evalProcessPartList m₁) (List.replicate m₁ none) := by
  rfl

/-- Append-step identity for `evalVectorOfList`. -/
theorem evalVectorOfList_append (m₁ : ℕ) (xs ys : List ℕ) :
    evalVectorOfList m₁ (xs ++ ys) =
      ys.foldl (evalProcessPartList m₁) (evalVectorOfList m₁ xs) := by
  rw [evalVectorOfList_def, List.foldl_append, ← evalVectorOfList_def]

/-- Snoc-step identity for `evalVectorOfList`. -/
theorem evalVectorOfList_snoc (m₁ : ℕ) (mus : List ℕ) (μ : ℕ) :
    evalVectorOfList m₁ (mus ++ [μ]) =
      evalProcessPartList m₁ (evalVectorOfList m₁ mus) μ := by
  rw [evalVectorOfList_append]
  rfl

/-- Evaluation bridge expressing `List.ofFn (forbiddenVector p)` via `evalVectorOfList` on a
sorted list of non-minimal missing parts. -/
theorem list_ofFn_forbiddenVector_eq {N : ℕ} {p : N.Partition} {m₁ : ℕ}
    (hm : distinctMex p = m₁) {mus : List ℕ} (hnd : mus.Nodup) (hpw : mus.Pairwise (· ≤ ·))
    (heq : ∀ x, x ∈ mus ↔ x ∈ missingParts p ∧ x ≠ distinctMex p) :
    List.ofFn (forbiddenVector p) = (evalVectorOfList m₁ mus).map toENatOpt := by
  rw [forbiddenVector_eq_of_sorted hnd hpw heq]
  subst hm
  have hrep := repVec_vectorOfList (distinctMex p) mus
  have hlen := length_evalVectorOfList (distinctMex p) mus
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_
  have hi : i < distinctMex p := by simpa using hi1
  rw [List.getElem_ofFn, List.getElem_map, repVec_apply hrep ⟨i, hi⟩,
    List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]

/-- Cast-aligned `Fin m₁ → ℕ∞` vector equality deduced from `List.ofFn (forbiddenVector p)`. -/
theorem forbiddenVector_comp_cast_eq_of_list_ofFn {N : ℕ} {p : N.Partition} {m₁ : ℕ}
    (hm : distinctMex p = m₁) (v : Fin m₁ → ℕ∞)
    (hlist : List.ofFn (forbiddenVector p) = List.ofFn v) :
    forbiddenVector p ∘ Fin.cast hm.symm = v := by
  funext i
  have hi_m : i.1 < distinctMex p := hm ▸ i.2
  have hget := congrArg (fun l : List ℕ∞ ↦ l[i.1]?.getD ⊤) hlist
  have hl1 : (List.ofFn (forbiddenVector p))[i.1]?.getD ⊤ =
      forbiddenVector p (Fin.cast hm.symm i) := by
    rw [List.getElem?_eq_getElem (by simp [hi_m]), List.getElem_ofFn]; rfl
  have hl2 : (List.ofFn v)[i.1]?.getD ⊤ = v i := by
    rw [List.getElem?_eq_getElem (by simp [i.2]), List.getElem_ofFn]; rfl
  exact hl1.symm.trans (hget.trans hl2)

end ComputableEvaluator

end Papers.arxiv_2601_10227
