module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2608_10376.ChainEquiv
public import Papers.arxiv_2608_10376.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Online Revoking and Advice Models (`arXiv:2608.10376`)

Implements deterministic online revoking stream algorithms (`basicGreedyOnlineAlg`,
`revToLeftOnlineAlg`), proves stream-to-permutation cardinality and expected-size correspondences
(`basicGreedyOnlineAlg_select_card`, `revToLeftOnlineAlg_select_card`,
`expectedOnlineChainCard_basicGreedyOnlineAlg`, `expectedOnlineChainCard_revToLeftOnlineAlg`),
verifies memorylessness and one-directional left-overlap rejection for `RevtoL`, characterizes
`IsUnitSimpleChainList` via unordered unit-interval path isomorphisms, and proves non-vacuity of
`SolvesOptWithAdvice`.

## Main declarations

- `OnlineRevokingAlg.mem_select_of_mem_append`: suffix causality for deterministic online revoking
  algorithms.
- `basicGreedyOnlineAlg`, `revToLeftOnlineAlg`, `basicGreedyOnlineAlg_select_card`,
  `revToLeftOnlineAlg_select_card`, `expectedOnlineChainCard_basicGreedyOnlineAlg`,
  `expectedOnlineChainCard_revToLeftOnlineAlg`: concrete inhabitants of `OnlineRevokingAlg`,
  per-permutation cardinality equality, and random-order expected size correspondence.
- `revToLeftOnlineAlg_memoryless_step`, `revToLeftOnlineAlg_oneDirectional`: memoryless state
  transition depending only on currently held intervals and one-directional left-overlap rejection.
- `isUnitSimpleChainList_ofFn`, `IsUnitSimpleChainList.conflictGraph_indepNum`,
  `isUnitSimpleChainList_iff_unitPath`: simple-chain stream characterization, offline optimum
  equality `(intervalConflictGraph ...).indepNum = (pathGraph xs.length).indepNum`, and
  equivalence with unordered non-touching unit-interval path representations.
- `solvesOptWithAdvice_nonempty`, `nonvacuity_defs`: explicit advice solver witnessing
  `SolvesOptWithAdvice n n 𝒜` and joint non-vacuity checks.

## Source correspondence

- `arxivmain.tex:62, 84` (`fig:chain`): `isUnitSimpleChainList_ofFn`,
  `IsUnitSimpleChainList.conflictGraph_indepNum`, `isUnitSimpleChainList_iff_unitPath`.
- `arxivmain.tex:63, 157` (`fig:revtol`): `revToLeftOnlineAlg`,
  `revToLeftOnlineAlg_select_card`, `expectedOnlineChainCard_revToLeftOnlineAlg`,
  `revToLeftOnlineAlg_memoryless_step`, `revToLeftOnlineAlg_oneDirectional`.
- `arxivmain.tex:71-73, 100, 432, 462`: `OnlineRevokingAlg.mem_select_of_mem_append`,
  `solvesOptWithAdvice_nonempty`.
-/

public section

namespace Papers.arxiv_2608_10376

open SimpleGraph PaperLib.Combinatorics.IntervalGraph

/-- Lift `OnlineRevokingAlg.causal` to arbitrary suffixes `ys`: any prefix index surviving after
`xs ++ ys` was already selected after `xs`. -/
theorem OnlineRevokingAlg.mem_select_of_mem_append (A : OnlineRevokingAlg) :
    ∀ (ys xs : List RealInterval) (j : Fin xs.length),
      j.castLE (by simp) ∈ A.select (xs ++ ys) → j ∈ A.select xs := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil =>
    intro xs j hj
    have hfin : ∀ (l₁ l₂ : List RealInterval) (hl : l₁ = l₂)
        (k : Fin l₁.length), k ∈ A.select l₁ → Fin.cast (by rw [hl]) k ∈ A.select l₂ := by
      rintro l₁ _ rfl k hk; exact hk
    exact hfin (xs ++ []) xs (List.append_nil xs) _ hj
  | append_singleton ys y ih =>
    intro xs j hj
    have hassoc : (xs ++ (ys ++ [y])) = (xs ++ ys) ++ [y] := (List.append_assoc xs ys [y]).symm
    have hcast : ∀ (l₁ l₂ : List RealInterval) (hl : l₁ = l₂)
        (k : Fin l₁.length), k ∈ A.select l₁ → Fin.cast (by rw [hl]) k ∈ A.select l₂ := by
      rintro l₁ _ rfl k hk; exact hk
    have hj1 : (j.castLE (by simp) : Fin (xs ++ ys).length).castLE (by simp) ∈
        A.select ((xs ++ ys) ++ [y]) :=
      hcast _ _ hassoc _ hj
    have hj2 : (j.castLE (by simp) : Fin (xs ++ ys).length) ∈ A.select (xs ++ ys) :=
      A.causal (xs ++ ys) y _ hj1
    exact ih xs j hj2

noncomputable section StreamAlgs

private def streamIdxGo (step : (pref : List RealInterval) → Finset ℕ → RealInterval → Finset ℕ)
    (pref : List RealInterval) (S : Finset ℕ) : List RealInterval → Finset ℕ
  | [] => S
  | x :: rest => streamIdxGo step (pref ++ [x]) (step pref S x) rest

private lemma streamIdxGo_append
    (step : (pref : List RealInterval) → Finset ℕ → RealInterval → Finset ℕ)
    (pref xs ys : List RealInterval) (S : Finset ℕ) :
    streamIdxGo step pref S (xs ++ ys) =
      streamIdxGo step (pref ++ xs) (streamIdxGo step pref S xs) ys := by
  induction xs generalizing pref S with
  | nil => simp [streamIdxGo]
  | cons x xs ih =>
    simp only [List.cons_append, streamIdxGo]
    rw [ih (pref ++ [x])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma streamIdxGo_subset_lt
    (step : (pref : List RealInterval) → Finset ℕ → RealInterval → Finset ℕ)
    (hstep : ∀ pref S x, (∀ j ∈ S, j < pref.length) →
      ∀ k ∈ step pref S x, k < pref.length + 1)
    (pref rest : List RealInterval) (S : Finset ℕ) (hS : ∀ j ∈ S, j < pref.length) :
    ∀ j ∈ streamIdxGo step pref S rest, j < pref.length + rest.length := by
  induction rest generalizing pref S with
  | nil => simpa [streamIdxGo] using hS
  | cons x xs ih =>
    intro j hj
    simp only [streamIdxGo] at hj
    have hS' : ∀ k ∈ step pref S x, k < (pref ++ [x]).length := by
      intro k hk
      simp only [List.length_append, List.length_singleton]
      exact hstep pref S x hS k hk
    have hres := ih (pref ++ [x]) _ hS' j hj
    simp only [List.length_append, List.length_singleton] at hres
    simp only [List.length_cons]
    omega

private lemma streamIdxGo_indep
    (step : (pref : List RealInterval) → Finset ℕ → RealInterval → Finset ℕ)
    (hstep_lt : ∀ pref S x, (∀ j ∈ S, j < pref.length) →
      ∀ k ∈ step pref S x, k < pref.length + 1)
    (hstep_ind : ∀ pref S x, (∀ j ∈ S, j < pref.length) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ (hi : i < pref.length) (hj : j < pref.length),
        ¬ pref[i].Overlaps pref[j]) →
      ∀ i ∈ step pref S x, ∀ j ∈ step pref S x, i ≠ j →
        ∀ (hi : i < (pref ++ [x]).length) (hj : j < (pref ++ [x]).length),
        ¬ (pref ++ [x])[i].Overlaps (pref ++ [x])[j])
    (pref rest : List RealInterval) (S : Finset ℕ) (hSlt : ∀ j ∈ S, j < pref.length)
    (hSind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ (hi : i < pref.length) (hj : j < pref.length), ¬ pref[i].Overlaps pref[j]) :
    ∀ i ∈ streamIdxGo step pref S rest, ∀ j ∈ streamIdxGo step pref S rest, i ≠ j →
      ∀ (hi : i < (pref ++ rest).length) (hj : j < (pref ++ rest).length),
      ¬ (pref ++ rest)[i].Overlaps (pref ++ rest)[j] := by
  induction rest generalizing pref S with
  | nil =>
    intro i hi j hj hij hi' hj'
    simp only [streamIdxGo, List.append_nil] at hi hj hi' hj' ⊢
    exact hSind i hi j hj hij hi' hj'
  | cons x xs ih =>
    simp only [streamIdxGo]
    have hS'lt : ∀ k ∈ step pref S x, k < (pref ++ [x]).length := by
      intro k hk
      simp only [List.length_append, List.length_singleton]
      exact hstep_lt pref S x hSlt k hk
    have hres := ih (pref ++ [x]) _ hS'lt (hstep_ind pref S x hSlt hSind)
    simpa [List.append_assoc] using hres

private def basicGreedyStreamStep (pref : List RealInterval) (S : Finset ℕ) (x : RealInterval) :
    Finset ℕ :=
  @ite _ (∃ j ∈ S, ∃ hj : j < pref.length, pref[j].Overlaps x) (Classical.propDecidable _)
    S (insert pref.length S)

private def basicGreedyIdx (xs : List RealInterval) : Finset ℕ :=
  streamIdxGo basicGreedyStreamStep [] ∅ xs

/-- The basic greedy algorithm packaged as an `OnlineRevokingAlg`. -/
def basicGreedyOnlineAlg : OnlineRevokingAlg where
  select xs := Finset.univ.filter fun i : Fin xs.length ↦ i.val ∈ basicGreedyIdx xs
  valid xs := by
    rw [IsIndepSet]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rw [intervalConflictGraph_adj]
    rintro ⟨_, hov⟩
    have hind := streamIdxGo_indep basicGreedyStreamStep
      (fun pref S x hS k hk ↦ by
        rw [basicGreedyStreamStep] at hk
        by_cases hc : ∃ j ∈ S, ∃ hj : j < pref.length, pref[j].Overlaps x
        · simp only [hc, ↓reduceIte] at hk; exact Nat.lt_succ_of_lt (hS k hk)
        · simp only [hc, ↓reduceIte] at hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hS k hk'))
      (fun pref S x hSlt hSind a ha b hb hab ha' hb' ↦ by
        rw [basicGreedyStreamStep] at ha hb
        by_cases hcond : ∃ j ∈ S, ∃ hj : j < pref.length, pref[j].Overlaps x
        · simp only [hcond, ↓reduceIte] at ha hb
          exact (List.getElem_append_left (hSlt a ha) ▸
            List.getElem_append_left (hSlt b hb) ▸ hSind a ha b hb hab _ _)
        · simp only [hcond, ↓reduceIte] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha''
          · rcases Finset.mem_insert.mp hb with rfl | hb''
            · exact False.elim (hab rfl)
            · rw [List.getElem_append_right (le_refl _),
                List.getElem_append_left (hSlt b hb'')]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              intro h; exact hcond ⟨b, hb'', hSlt b hb'', h.symm⟩
          · rcases Finset.mem_insert.mp hb with rfl | hb''
            · rw [List.getElem_append_left (hSlt a ha''),
                List.getElem_append_right (le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              intro h; exact hcond ⟨a, ha'', hSlt a ha'', h⟩
            · rw [List.getElem_append_left (hSlt a ha''),
                List.getElem_append_left (hSlt b hb'')]
              exact hSind a ha'' b hb'' hab _ _)
      [] xs ∅ (by simp) (by simp)
    exact hind i.val hi j.val hj (Fin.val_ne_of_ne hij)
      (by simp) (by simp) (by simpa using hov)
  causal xs x j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    rw [basicGreedyIdx, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo] at hj
    rw [basicGreedyStreamStep] at hj
    by_cases hcond : ∃ r ∈ streamIdxGo basicGreedyStreamStep [] ∅ xs,
        ∃ hr : r < xs.length, xs[r].Overlaps x
    · simp only [hcond, ↓reduceIte] at hj; exact hj
    · simp only [hcond, ↓reduceIte] at hj
      rcases Finset.mem_insert.mp hj with hbad | hj'
      · exact False.elim (Nat.ne_of_lt j.isLt hbad)
      · exact hj'

private lemma mem_revFilter {pref : List RealInterval} {x : RealInterval} {S : Finset ℕ} {j : ℕ} :
    j ∈ @Finset.filter _ (fun j ↦ ∀ hj : j < pref.length, ¬ pref[j].Overlaps x)
      (fun _ ↦ Classical.propDecidable _) S ↔
      j ∈ S ∧ ∀ hj : j < pref.length, ¬ pref[j].Overlaps x :=
  @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) S j

private def revToLeftStreamStep (pref : List RealInterval) (S : Finset ℕ) (x : RealInterval) :
    Finset ℕ :=
  @ite _ (∃ j ∈ S, ∃ hj : j < pref.length, pref[j].IsLeftOverlap x) (Classical.propDecidable _)
    S (insert pref.length (@Finset.filter _
      (fun j ↦ ∀ hj : j < pref.length, ¬ pref[j].Overlaps x)
      (fun _ ↦ Classical.propDecidable _) S))

private def revToLeftIdx (xs : List RealInterval) : Finset ℕ :=
  streamIdxGo revToLeftStreamStep [] ∅ xs

/-- The `RevtoL` algorithm packaged as an `OnlineRevokingAlg`. -/
def revToLeftOnlineAlg : OnlineRevokingAlg where
  select xs := Finset.univ.filter fun i : Fin xs.length ↦ i.val ∈ revToLeftIdx xs
  valid xs := by
    rw [IsIndepSet]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rw [intervalConflictGraph_adj]
    rintro ⟨_, hov⟩
    have hind := streamIdxGo_indep revToLeftStreamStep
      (fun pref S x hS k hk ↦ by
        rw [revToLeftStreamStep] at hk
        by_cases hc : ∃ j ∈ S, ∃ hj : j < pref.length, pref[j].IsLeftOverlap x
        · simp only [hc, ↓reduceIte] at hk; exact Nat.lt_succ_of_lt (hS k hk)
        · simp only [hc, ↓reduceIte] at hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hS k (mem_revFilter.mp hk').1))
      (fun pref S x hSlt hSind a ha b hb hab ha' hb' ↦ by
        rw [revToLeftStreamStep] at ha hb
        by_cases hcond : ∃ j ∈ S, ∃ hj : j < pref.length, pref[j].IsLeftOverlap x
        · simp only [hcond, ↓reduceIte] at ha hb
          exact (List.getElem_append_left (hSlt a ha) ▸
            List.getElem_append_left (hSlt b hb) ▸ hSind a ha b hb hab _ _)
        · simp only [hcond, ↓reduceIte] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha''
          · rcases Finset.mem_insert.mp hb with rfl | hb''
            · exact False.elim (hab rfl)
            · have hbflt := mem_revFilter.mp hb''
              rw [List.getElem_append_right (le_refl _),
                List.getElem_append_left (hSlt b hbflt.1)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              intro h; exact hbflt.2 (hSlt b hbflt.1) h.symm
          · have haflt := mem_revFilter.mp ha''
            rcases Finset.mem_insert.mp hb with rfl | hb''
            · rw [List.getElem_append_left (hSlt a haflt.1),
                List.getElem_append_right (le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              exact haflt.2 (hSlt a haflt.1)
            · have hbflt := mem_revFilter.mp hb''
              rw [List.getElem_append_left (hSlt a haflt.1),
                List.getElem_append_left (hSlt b hbflt.1)]
              exact hSind a haflt.1 b hbflt.1 hab _ _)
      [] xs ∅ (by simp) (by simp)
    exact hind i.val hi j.val hj (Fin.val_ne_of_ne hij)
      (by simp) (by simp) (by simpa using hov)
  causal xs x j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    rw [revToLeftIdx, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo] at hj
    rw [revToLeftStreamStep] at hj
    by_cases hcond : ∃ r ∈ streamIdxGo revToLeftStreamStep [] ∅ xs,
        ∃ hr : r < xs.length, xs[r].IsLeftOverlap x
    · simp only [hcond, ↓reduceIte] at hj; exact hj
    · simp only [hcond, ↓reduceIte] at hj
      rcases Finset.mem_insert.mp hj with hbad | hj'
      · exact False.elim (Nat.ne_of_lt j.isLt hbad)
      · exact (mem_revFilter.mp hj').1

private lemma revToLeftIdx_subset_lt (xs : List RealInterval) :
    ∀ j ∈ revToLeftIdx xs, j < xs.length := by
  have hlt := streamIdxGo_subset_lt revToLeftStreamStep
    (fun pref S x hS k hk ↦ by
      rw [revToLeftStreamStep] at hk
      by_cases hc : ∃ j ∈ S, ∃ hj : j < pref.length, pref[j].IsLeftOverlap x
      · simp only [hc, ↓reduceIte] at hk; exact Nat.lt_succ_of_lt (hS k hk)
      · simp only [hc, ↓reduceIte] at hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hS k (mem_revFilter.mp hk').1))
    [] xs ∅ (by simp)
  simpa [revToLeftIdx] using hlt

private lemma basicGreedyIdx_eq_foldl {n : ℕ} (I : Fin n → RealInterval)
    (perm : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    streamIdxGo basicGreedyStreamStep [] ∅
        (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))) =
      ((List.take k (List.ofFn perm)).foldl (basicGreedyStep I) ∅).image
        (fun v ↦ (perm.symm v).val) := by
  induction k with
  | zero => simp [streamIdxGo]
  | succ k ih =>
    have hk' : k < n := by omega
    have ihk := ih (by omega)
    have htake1 : List.take (k + 1) (List.ofFn fun t : Fin n ↦ I (perm t)) =
        List.take k (List.ofFn fun t : Fin n ↦ I (perm t)) ++ [I (perm ⟨k, hk'⟩)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have htake2 : List.take (k + 1) (List.ofFn perm) =
        List.take k (List.ofFn perm) ++ [perm ⟨k, hk'⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake1, htake2, streamIdxGo_append, List.nil_append, List.foldl_append]
    simp only [streamIdxGo, List.foldl_cons, List.foldl_nil, basicGreedyStreamStep,
      basicGreedyStep_def]
    have hlen : (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))).length = k := by
      simp; omega
    rw [ihk]
    have hcond : (∃ j ∈ ((List.take k (List.ofFn perm)).foldl (basicGreedyStep I) ∅).image
          (fun v ↦ (perm.symm v).val),
          ∃ hj : j < (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))).length,
            (List.take k (List.ofFn fun t : Fin n ↦ I (perm t)))[j].Overlaps
              (I (perm ⟨k, hk'⟩))) ↔
        (∃ v ∈ (List.take k (List.ofFn perm)).foldl (basicGreedyStep I) ∅,
          (I v).Overlaps (I (perm ⟨k, hk'⟩))) := by
      constructor
      · rintro ⟨j, hjmem, hjlt, hov⟩
        rcases Finset.mem_image.mp hjmem with ⟨v, hv, rfl⟩
        have hvlt : (perm.symm v).val < k := by rw [← hlen]; exact hjlt
        have hget :
            (List.take k (List.ofFn fun t : Fin n ↦ I (perm t)))[(perm.symm v).val] = I v := by
          simp
        rw [hget] at hov
        exact ⟨v, hv, hov⟩
      · rintro ⟨v, hv, hov⟩
        have hvmem : v ∈ List.take k (List.ofFn perm) := by
          clear ihk hov
          suffices hsub : ∀ (l : List (Fin n)) (init : Finset (Fin n)),
              ∀ u ∈ l.foldl (basicGreedyStep I) init, u ∈ init ∨ u ∈ l by
            rcases hsub _ ∅ v hv with h0 | hmem
            · simp at h0
            · exact hmem
          intro l
          induction l with
          | nil => intro init u hu; exact Or.inl hu
          | cons a as iha =>
            intro init u hu
            rw [List.foldl_cons] at hu
            rcases iha _ u hu with hinit | hmem
            · rw [basicGreedyStep_def] at hinit
              by_cases hc : ∃ j ∈ init, (I j).Overlaps (I a)
              · simp only [hc, ↓reduceIte] at hinit; exact Or.inl hinit
              · simp only [hc, ↓reduceIte] at hinit
                rcases Finset.mem_insert.mp hinit with rfl | hinit'
                · exact Or.inr List.mem_cons_self
                · exact Or.inl hinit'
            · exact Or.inr (List.mem_cons_of_mem a hmem)
        have hvlt :
            (perm.symm v).val < (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))).length := by
          rw [hlen]
          rcases List.mem_iff_getElem.mp hvmem with ⟨t, ht, htv⟩
          have htlt : t < k := by
            have := List.length_take (i := k) (l := List.ofFn perm)
            omega
          have ht' : t < n := by omega
          have hget : (List.take k (List.ofFn perm))[t] = perm ⟨t, ht'⟩ := by simp
          rw [hget] at htv
          rw [← htv, perm.symm_apply_apply]
          exact htlt
        refine ⟨(perm.symm v).val, Finset.mem_image_of_mem _ hv, hvlt, ?_⟩
        simpa using hov
    split_ifs
    · rfl
    · exact False.elim (by rename_i h1 h2; exact h2 (hcond.mp h1))
    · exact False.elim (by rename_i h1 h2; exact h1 (hcond.mpr h2))
    · simp only [Finset.image_insert, hlen, Equiv.symm_apply_apply]

/-- Card of `basicGreedyOnlineAlg.select` on any permutation of `I` equals
`(basicGreedyFinset I perm).card`. -/
theorem basicGreedyOnlineAlg_select_card {n : ℕ} (I : Fin n → RealInterval)
    (perm : Equiv.Perm (Fin n)) :
    (basicGreedyOnlineAlg.select (List.ofFn fun t : Fin n ↦ I (perm t))).card =
      (basicGreedyFinset I perm).card := by
  set xs := List.ofFn fun t : Fin n ↦ I (perm t)
  have hgo : streamIdxGo basicGreedyStreamStep [] ∅ xs =
      (basicGreedyFinset I perm).image (fun v ↦ (perm.symm v).val) := by
    have htake := basicGreedyIdx_eq_foldl I perm n (le_refl n)
    have ht1 : List.take n (List.ofFn fun t : Fin n ↦ I (perm t)) = xs := by simp [xs]
    have ht2 : List.take n (List.ofFn perm) = List.ofFn perm := by simp
    rw [ht1, ht2, ← basicGreedyList_def, ← basicGreedyFinset_def] at htake
    exact htake
  have hinj : Function.Injective (fun v : Fin n ↦ (perm.symm v).val) :=
    Fin.val_injective.comp perm.symm.injective
  have hsub : ∀ j ∈ basicGreedyIdx xs, j < xs.length := by
    have hlt := streamIdxGo_subset_lt basicGreedyStreamStep
      (fun pref S x hS k hk ↦ by
        rw [basicGreedyStreamStep] at hk
        by_cases h : ∃ j ∈ S, ∃ hj : j < pref.length, pref[j].Overlaps x
        · simp only [h, ↓reduceIte] at hk; exact Nat.lt_succ_of_lt (hS k hk)
        · simp only [h, ↓reduceIte] at hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hS k hk'))
      [] xs ∅ (by simp)
    simpa [basicGreedyIdx] using hlt
  have hcard1 : (basicGreedyOnlineAlg.select xs).card = (basicGreedyIdx xs).card := by
    simp only [basicGreedyOnlineAlg]
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun a _ b _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    exact ⟨⟨j, hsub j hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  rw [hcard1, basicGreedyIdx, hgo, Finset.card_image_of_injective _ hinj]

private theorem mem_revToLeftStepFilter {n : ℕ} (I : Fin n → RealInterval) (i : Fin n)
    (S : Finset (Fin n)) (j : Fin n) :
    j ∈ @Finset.filter _ (fun j ↦ ¬ (I j).Overlaps (I i))
      (fun _ ↦ Classical.propDecidable _) S ↔
      j ∈ S ∧ ¬ (I j).Overlaps (I i) :=
  @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) S j

private lemma revToLeftIdx_eq_foldl {n : ℕ} (I : Fin n → RealInterval)
    (perm : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    streamIdxGo revToLeftStreamStep [] ∅
        (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))) =
      ((List.take k (List.ofFn perm)).foldl (revToLeftStep I) ∅).image
        (fun v ↦ (perm.symm v).val) := by
  induction k with
  | zero => simp [streamIdxGo]
  | succ k ih =>
    have hk' : k < n := by omega
    have ihk := ih (by omega)
    have htake1 : List.take (k + 1) (List.ofFn fun t : Fin n ↦ I (perm t)) =
        List.take k (List.ofFn fun t : Fin n ↦ I (perm t)) ++ [I (perm ⟨k, hk'⟩)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have htake2 : List.take (k + 1) (List.ofFn perm) =
        List.take k (List.ofFn perm) ++ [perm ⟨k, hk'⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake1, htake2, streamIdxGo_append, List.nil_append, List.foldl_append]
    simp only [streamIdxGo, List.foldl_cons, List.foldl_nil, revToLeftStreamStep,
      revToLeftStep_def]
    have hlen : (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))).length = k := by
      simp; omega
    rw [ihk]
    have hvmem : ∀ v ∈ (List.take k (List.ofFn perm)).foldl (revToLeftStep I) ∅,
        (perm.symm v).val < k := by
      clear ihk
      suffices hsub : ∀ (l : List (Fin n)) (init : Finset (Fin n)),
          ∀ u ∈ l.foldl (revToLeftStep I) init, u ∈ init ∨ u ∈ l by
        intro v hv
        rcases hsub _ ∅ v hv with h0 | hmem
        · simp at h0
        · rcases List.mem_iff_getElem.mp hmem with ⟨t, ht, htv⟩
          have htlt : t < k := by
            have := List.length_take (i := k) (l := List.ofFn perm)
            omega
          have ht' : t < n := by omega
          have hget : (List.take k (List.ofFn perm))[t] = perm ⟨t, ht'⟩ := by simp
          rw [hget] at htv
          rw [← htv, perm.symm_apply_apply]
          exact htlt
      intro l
      induction l with
      | nil => intro init u hu; exact Or.inl hu
      | cons a as iha =>
        intro init u hu
        rw [List.foldl_cons] at hu
        rcases iha _ u hu with hinit | hmem
        · rw [revToLeftStep_def] at hinit
          by_cases hc : ∃ j ∈ init, (I j).IsLeftOverlap (I a)
          · simp only [hc, ↓reduceIte] at hinit; exact Or.inl hinit
          · simp only [hc, ↓reduceIte] at hinit
            rcases Finset.mem_insert.mp hinit with rfl | hinit'
            · exact Or.inr List.mem_cons_self
            · exact Or.inl ((mem_revToLeftStepFilter I a init u).mp hinit').1
        · exact Or.inr (List.mem_cons_of_mem a hmem)
    have hcond : (∃ j ∈ ((List.take k (List.ofFn perm)).foldl (revToLeftStep I) ∅).image
          (fun v ↦ (perm.symm v).val),
          ∃ hj : j < (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))).length,
            (List.take k (List.ofFn fun t : Fin n ↦ I (perm t)))[j].IsLeftOverlap
              (I (perm ⟨k, hk'⟩))) ↔
        (∃ v ∈ (List.take k (List.ofFn perm)).foldl (revToLeftStep I) ∅,
          (I v).IsLeftOverlap (I (perm ⟨k, hk'⟩))) := by
      constructor
      · rintro ⟨j, hjmem, hjlt, hlo⟩
        rcases Finset.mem_image.mp hjmem with ⟨v, hv, rfl⟩
        have hvlt : (perm.symm v).val < k := by rw [← hlen]; exact hjlt
        have hget :
            (List.take k (List.ofFn fun t : Fin n ↦ I (perm t)))[(perm.symm v).val] = I v := by
          simp
        rw [hget] at hlo
        exact ⟨v, hv, hlo⟩
      · rintro ⟨v, hv, hlo⟩
        have hvlt :
            (perm.symm v).val < (List.take k (List.ofFn fun t : Fin n ↦ I (perm t))).length := by
          rw [hlen]; exact hvmem v hv
        refine ⟨(perm.symm v).val, Finset.mem_image_of_mem _ hv, hvlt, ?_⟩
        simpa using hlo
    split_ifs
    · rfl
    · exact False.elim (by rename_i h1 h2; exact h2 (hcond.mp h1))
    · exact False.elim (by rename_i h1 h2; exact h1 (hcond.mpr h2))
    · simp only [Finset.image_insert, hlen, Equiv.symm_apply_apply]
      congr 1
      ext j
      simp only [Finset.mem_image, mem_revFilter, mem_revToLeftStepFilter]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hno⟩
        refine ⟨v, ⟨hv, ?_⟩, rfl⟩
        have hvlt : (perm.symm v).val < k := hvmem v hv
        have hno' := hno (by rw [hlen]; exact hvlt)
        have hget :
            (List.take k (List.ofFn fun t : Fin n ↦ I (perm t)))[(perm.symm v).val] = I v := by
          simp
        rwa [hget] at hno'
      · rintro ⟨v, ⟨hv, hno⟩, rfl⟩
        refine ⟨⟨v, hv, rfl⟩, fun hjlt ↦ ?_⟩
        have hvlt : (perm.symm v).val < k := by rw [← hlen]; exact hjlt
        have hget :
            (List.take k (List.ofFn fun t : Fin n ↦ I (perm t)))[(perm.symm v).val] = I v := by
          simp
        rwa [hget]

/-- Card of `revToLeftOnlineAlg.select` on any permutation of `I` equals
`(revToLeftFinset I perm).card`. -/
theorem revToLeftOnlineAlg_select_card {n : ℕ} (I : Fin n → RealInterval)
    (perm : Equiv.Perm (Fin n)) :
    (revToLeftOnlineAlg.select (List.ofFn fun t : Fin n ↦ I (perm t))).card =
      (revToLeftFinset I perm).card := by
  set xs := List.ofFn fun t : Fin n ↦ I (perm t)
  have hgo : streamIdxGo revToLeftStreamStep [] ∅ xs =
      (revToLeftFinset I perm).image (fun v ↦ (perm.symm v).val) := by
    have htake := revToLeftIdx_eq_foldl I perm n (le_refl n)
    have ht1 : List.take n (List.ofFn fun t : Fin n ↦ I (perm t)) = xs := by simp [xs]
    have ht2 : List.take n (List.ofFn perm) = List.ofFn perm := by simp
    rw [ht1, ht2, ← revToLeftList_def, ← revToLeftFinset_def] at htake
    exact htake
  have hinj : Function.Injective (fun v : Fin n ↦ (perm.symm v).val) :=
    Fin.val_injective.comp perm.symm.injective
  have hsub : ∀ j ∈ revToLeftIdx xs, j < xs.length := revToLeftIdx_subset_lt xs
  have hcard1 : (revToLeftOnlineAlg.select xs).card = (revToLeftIdx xs).card := by
    simp only [revToLeftOnlineAlg]
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun a _ b _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    exact ⟨⟨j, hsub j hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  rw [hcard1, revToLeftIdx, hgo, Finset.card_image_of_injective _ hinj]

/-- Expected random-order selection size of `basicGreedyOnlineAlg` on `l : Fin n → ℝ` equals
`expectedChainCard basicGreedyFinset l`. -/
theorem expectedOnlineChainCard_basicGreedyOnlineAlg {n : ℕ} (l : Fin n → ℝ) :
    expectedOnlineChainCard basicGreedyOnlineAlg l = expectedChainCard basicGreedyFinset l := by
  rw [expectedOnlineChainCard_def, expectedChainCard_def]
  simp_rw [basicGreedyOnlineAlg_select_card (fun i ↦ unitIntervalAt (l i))]

/-- Expected random-order selection size of `revToLeftOnlineAlg` on `l : Fin n → ℝ` equals
`expectedChainCard revToLeftFinset l`. -/
theorem expectedOnlineChainCard_revToLeftOnlineAlg {n : ℕ} (l : Fin n → ℝ) :
    expectedOnlineChainCard revToLeftOnlineAlg l = expectedChainCard revToLeftFinset l := by
  rw [expectedOnlineChainCard_def, expectedChainCard_def]
  simp_rw [revToLeftOnlineAlg_select_card (fun i ↦ unitIntervalAt (l i))]

/-- One-directional left-overlap rejection of `revToLeftOnlineAlg`: upon arrival of `x` after `xs`,
the new interval `xs.length` is selected iff no currently held interval in
`revToLeftOnlineAlg.select xs` left-overlaps `x`, and any previously held index `j` survives iff
either `x` was rejected or `xs[j]` does not overlap `x`. -/
theorem revToLeftOnlineAlg_oneDirectional (xs : List RealInterval) (x : RealInterval) :
    ((⟨xs.length, by simp⟩ : Fin (xs ++ [x]).length) ∈ revToLeftOnlineAlg.select (xs ++ [x]) ↔
      ¬ ∃ j ∈ revToLeftOnlineAlg.select xs, xs[j].IsLeftOverlap x) ∧
    (∀ j : Fin xs.length,
      j.castLE (by simp) ∈ revToLeftOnlineAlg.select (xs ++ [x]) ↔
        j ∈ revToLeftOnlineAlg.select xs ∧
          ((⟨xs.length, by simp⟩ : Fin (xs ++ [x]).length) ∈
            revToLeftOnlineAlg.select (xs ++ [x]) → ¬ xs[j].Overlaps x)) := by
  have hcond_iff :
      (∃ r ∈ revToLeftIdx xs, ∃ hr : r < xs.length, xs[r].IsLeftOverlap x) ↔
      (∃ j ∈ revToLeftOnlineAlg.select xs, xs[j].IsLeftOverlap x) := by
    simp only [revToLeftOnlineAlg, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hlt, hlo⟩
      exact ⟨⟨r, hlt⟩, hr, hlo⟩
    · rintro ⟨j, hj, hlo⟩
      exact ⟨j.val, hj, j.isLt, hlo⟩
  have hlast :
      (⟨xs.length, by simp⟩ : Fin (xs ++ [x]).length) ∈ revToLeftOnlineAlg.select (xs ++ [x]) ↔
        ¬ ∃ j ∈ revToLeftOnlineAlg.select xs, xs[j].IsLeftOverlap x := by
    rw [← hcond_iff]
    simp only [revToLeftOnlineAlg, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [revToLeftIdx, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo,
      revToLeftStreamStep]
    by_cases hc : ∃ r ∈ streamIdxGo revToLeftStreamStep [] ∅ xs,
        ∃ hr : r < xs.length, xs[r].IsLeftOverlap x
    · rw [ite_eq_left hc]
      constructor
      · intro hmem
        have hlt := revToLeftIdx_subset_lt xs xs.length hmem
        omega
      · intro hbad
        exact False.elim (hbad hc)
    · rw [ite_eq_right hc]
      simp only [Finset.mem_insert, true_or]
      exact ⟨fun _ ↦ hc, fun _ ↦ trivial⟩
  refine ⟨hlast, fun j ↦ ?_⟩
  by_cases hc : ∃ r ∈ streamIdxGo revToLeftStreamStep [] ∅ xs,
      ∃ hr : r < xs.length, xs[r].IsLeftOverlap x
  · have hmem : j.castLE (by simp) ∈ revToLeftOnlineAlg.select (xs ++ [x]) ↔
        j ∈ revToLeftOnlineAlg.select xs := by
      simp only [revToLeftOnlineAlg, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
      rw [revToLeftIdx, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo,
        revToLeftStreamStep, ite_eq_left hc]
      rfl
    rw [hmem]
    constructor
    · intro hj
      refine ⟨hj, fun hlast' ↦ ?_⟩
      exfalso
      exact (hlast.mp hlast') (hcond_iff.mp hc)
    · exact fun h ↦ h.1
  · have hmem : j.castLE (by simp) ∈ revToLeftOnlineAlg.select (xs ++ [x]) ↔
        j ∈ revToLeftOnlineAlg.select xs ∧ ¬ xs[j.val].Overlaps x := by
      simp only [revToLeftOnlineAlg, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
      rw [revToLeftIdx, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo,
        revToLeftStreamStep, ite_eq_right hc]
      simp only [Finset.mem_insert, mem_revFilter]
      constructor
      · rintro (hbad | ⟨hjmem, hno⟩)
        · exact False.elim (Nat.ne_of_lt j.isLt hbad)
        · exact ⟨hjmem, hno j.isLt⟩
      · rintro ⟨hjmem, hno⟩
        exact Or.inr ⟨hjmem, fun _ ↦ hno⟩
    rw [hmem]
    have hlast' : (⟨xs.length, by simp⟩ : Fin (xs ++ [x]).length) ∈
        revToLeftOnlineAlg.select (xs ++ [x]) := hlast.mpr (fun h ↦ hc (hcond_iff.mpr h))
    exact ⟨fun ⟨hj, hno⟩ ↦ ⟨hj, fun _ ↦ hno⟩, fun ⟨hj, hno⟩ ↦ ⟨hj, hno hlast'⟩⟩

/-- Memorylessness of `revToLeftOnlineAlg` (`arxivmain.tex:63`): if two prefixes `xs₁` and `xs₂`
have matching currently selected interval multisets via a bijection `e` between
`revToLeftOnlineAlg.select xs₁` and `revToLeftOnlineAlg.select xs₂` preserving interval values,
then for any arriving interval `x`, `revToLeftOnlineAlg` accepts `x` on `xs₁ ++ [x]` iff it accepts
`x` on `xs₂ ++ [x]`, and `e` lifts to a value-preserving bijection between
`revToLeftOnlineAlg.select (xs₁ ++ [x])` and `revToLeftOnlineAlg.select (xs₂ ++ [x])`. -/
theorem revToLeftOnlineAlg_memoryless_step (xs₁ xs₂ : List RealInterval)
    (e : revToLeftOnlineAlg.select xs₁ ≃ revToLeftOnlineAlg.select xs₂)
    (he : ∀ i : revToLeftOnlineAlg.select xs₁, xs₁[i.1.val] = xs₂[(e i).1.val])
    (x : RealInterval) :
    ((⟨xs₁.length, by simp⟩ : Fin (xs₁ ++ [x]).length) ∈
        revToLeftOnlineAlg.select (xs₁ ++ [x]) ↔
      (⟨xs₂.length, by simp⟩ : Fin (xs₂ ++ [x]).length) ∈
        revToLeftOnlineAlg.select (xs₂ ++ [x])) ∧
    ∃ e' : revToLeftOnlineAlg.select (xs₁ ++ [x]) ≃ revToLeftOnlineAlg.select (xs₂ ++ [x]),
      ∀ i : revToLeftOnlineAlg.select (xs₁ ++ [x]),
        (xs₁ ++ [x])[i.1.val] = (xs₂ ++ [x])[(e' i).1.val] := by
  have h1 := revToLeftOnlineAlg_oneDirectional xs₁ x
  have h2 := revToLeftOnlineAlg_oneDirectional xs₂ x
  have hacc :
      (⟨xs₁.length, by simp⟩ : Fin (xs₁ ++ [x]).length) ∈
        revToLeftOnlineAlg.select (xs₁ ++ [x]) ↔
      (⟨xs₂.length, by simp⟩ : Fin (xs₂ ++ [x]).length) ∈
        revToLeftOnlineAlg.select (xs₂ ++ [x]) := by
    rw [h1.1, h2.1]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨j, hj, hlo⟩
      refine ⟨(e ⟨j, hj⟩).1, (e ⟨j, hj⟩).2, ?_⟩
      have hej : xs₁[j.val] = xs₂[(e ⟨j, hj⟩).1.val] := he ⟨j, hj⟩
      change RealInterval.IsLeftOverlap (xs₂[(e ⟨j, hj⟩).1.val]) x
      rwa [← hej]
    · rintro ⟨k, hk, hlo⟩
      refine ⟨(e.symm ⟨k, hk⟩).1, (e.symm ⟨k, hk⟩).2, ?_⟩
      have hek : xs₁[(e.symm ⟨k, hk⟩).1.val] = xs₂[(e (e.symm ⟨k, hk⟩)).1.val] :=
        he (e.symm ⟨k, hk⟩)
      simp only [Equiv.apply_symm_apply] at hek
      change RealInterval.IsLeftOverlap (xs₁[(e.symm ⟨k, hk⟩).1.val]) x
      rwa [hek]
  refine ⟨hacc, ?_⟩
  have hidx : ∀ (xs : List RealInterval) (k : Fin (xs ++ [x]).length),
      k = ⟨xs.length, by simp⟩ ∨ ∃ j : Fin xs.length, k = j.castLE (by simp) := by
    intro xs k
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (by simpa using k.isLt)) with hlast | hlt
    · exact Or.inl (Fin.ext hlast)
    · exact Or.inr ⟨⟨k.val, hlt⟩, Fin.ext rfl⟩
  have toFun_spec : ∀ a : revToLeftOnlineAlg.select (xs₁ ++ [x]),
      ∃ b : revToLeftOnlineAlg.select (xs₂ ++ [x]),
        (xs₁ ++ [x])[a.1.val] = (xs₂ ++ [x])[b.1.val] ∧
        (a.1 = ⟨xs₁.length, by simp⟩ → b.1 = ⟨xs₂.length, by simp⟩) ∧
        (∀ j : Fin xs₁.length, a.1 = j.castLE (by simp) →
          ∃ hj : j ∈ revToLeftOnlineAlg.select xs₁,
            b.1 = (e ⟨j, hj⟩).1.castLE (by simp)) := by
    intro ⟨a, ha⟩
    rcases hidx xs₁ a with rfl | ⟨j, rfl⟩
    · have ha2 : (⟨xs₂.length, by simp⟩ : Fin (xs₂ ++ [x]).length) ∈
          revToLeftOnlineAlg.select (xs₂ ++ [x]) := hacc.mp ha
      refine ⟨⟨⟨xs₂.length, by simp⟩, ha2⟩, ?_, fun _ ↦ rfl, fun j hj ↦ ?_⟩
      · simp
      · have : j.val = xs₁.length := congrArg Fin.val hj.symm
        omega
    · have ha1 := (h1.2 j).mp ha
      let j' : Fin xs₂.length := (e ⟨j, ha1.1⟩).1
      have hj'mem : j' ∈ revToLeftOnlineAlg.select xs₂ := (e ⟨j, ha1.1⟩).2
      have hsurv2 : j'.castLE (by simp) ∈ revToLeftOnlineAlg.select (xs₂ ++ [x]) := by
        refine (h2.2 j').mpr ⟨hj'mem, fun hlast2 ↦ ?_⟩
        have hno1 : ¬ xs₁[j.val].Overlaps x := ha1.2 (hacc.mpr hlast2)
        have hej : xs₁[j.val] = xs₂[(e ⟨j, ha1.1⟩).1.val] := he ⟨j, ha1.1⟩
        change ¬ xs₂[j'.val].Overlaps x
        dsimp only [j']
        rwa [← hej]
      refine ⟨⟨j'.castLE (by simp), hsurv2⟩, ?_, fun hbad ↦ ?_, fun j0 hj0 ↦ ?_⟩
      · change (xs₁ ++ [x])[j.val] = (xs₂ ++ [x])[j'.val]
        rw [List.getElem_append_left j.isLt, List.getElem_append_left j'.isLt]
        exact he ⟨j, ha1.1⟩
      · have : j.val = xs₁.length := congrArg Fin.val hbad
        omega
      · have hj0eq : j = j0 := Fin.ext (by
          have hv : (j.castLE (by simp) : Fin (xs₁ ++ [x]).length).val =
              (j0.castLE (by simp) : Fin (xs₁ ++ [x]).length).val := congrArg Fin.val hj0
          simpa using hv)
        subst hj0eq
        exact ⟨ha1.1, rfl⟩
  choose f hf_val hf_last hf_cast using toFun_spec
  have invFun_spec : ∀ b : revToLeftOnlineAlg.select (xs₂ ++ [x]),
      ∃ a : revToLeftOnlineAlg.select (xs₁ ++ [x]),
        (b.1 = ⟨xs₂.length, by simp⟩ → a.1 = ⟨xs₁.length, by simp⟩) ∧
        (∀ k : Fin xs₂.length, b.1 = k.castLE (by simp) →
          ∃ hk : k ∈ revToLeftOnlineAlg.select xs₂,
            a.1 = (e.symm ⟨k, hk⟩).1.castLE (by simp)) := by
    intro ⟨b, hb⟩
    rcases hidx xs₂ b with rfl | ⟨k, rfl⟩
    · have hb1 : (⟨xs₁.length, by simp⟩ : Fin (xs₁ ++ [x]).length) ∈
          revToLeftOnlineAlg.select (xs₁ ++ [x]) := hacc.mpr hb
      refine ⟨⟨⟨xs₁.length, by simp⟩, hb1⟩, fun _ ↦ rfl, fun k hk ↦ ?_⟩
      have : k.val = xs₂.length := congrArg Fin.val hk.symm
      omega
    · have hb2 := (h2.2 k).mp hb
      let k' : Fin xs₁.length := (e.symm ⟨k, hb2.1⟩).1
      have hk'mem : k' ∈ revToLeftOnlineAlg.select xs₁ := (e.symm ⟨k, hb2.1⟩).2
      have hsurv1 : k'.castLE (by simp) ∈ revToLeftOnlineAlg.select (xs₁ ++ [x]) := by
        refine (h1.2 k').mpr ⟨hk'mem, fun hlast1 ↦ ?_⟩
        have hno2 : ¬ xs₂[k.val].Overlaps x := hb2.2 (hacc.mp hlast1)
        have hek : xs₁[(e.symm ⟨k, hb2.1⟩).1.val] = xs₂[(e (e.symm ⟨k, hb2.1⟩)).1.val] :=
          he (e.symm ⟨k, hb2.1⟩)
        simp only [Equiv.apply_symm_apply] at hek
        change ¬ xs₁[k'.val].Overlaps x
        dsimp only [k']
        rwa [hek]
      refine ⟨⟨k'.castLE (by simp), hsurv1⟩, fun hbad ↦ ?_, fun k0 hk0 ↦ ?_⟩
      · have : k.val = xs₂.length := congrArg Fin.val hbad
        omega
      · have hk0eq : k = k0 := Fin.ext (by
          have hv : (k.castLE (by simp) : Fin (xs₂ ++ [x]).length).val =
              (k0.castLE (by simp) : Fin (xs₂ ++ [x]).length).val := congrArg Fin.val hk0
          simpa using hv)
        subst hk0eq
        exact ⟨hb2.1, rfl⟩
  choose g hg_last hg_cast using invFun_spec
  refine ⟨⟨f, g, fun a ↦ ?_, fun b ↦ ?_⟩, hf_val⟩
  · ext : 1
    rcases hidx xs₁ a.1 with ha | ⟨j, hj⟩
    · have hb := hf_last a ha
      exact (hg_last (f a) hb).trans ha.symm
    · obtain ⟨hjmem, hb⟩ := hf_cast a j hj
      obtain ⟨hkmem, ha'⟩ := hg_cast (f a) (e ⟨j, hjmem⟩).1 hb
      have heq : (e.symm ⟨(e ⟨j, hjmem⟩).1, hkmem⟩).1 = j := by
        have hsub : (⟨(e ⟨j, hjmem⟩).1, hkmem⟩ : revToLeftOnlineAlg.select xs₂) = e ⟨j, hjmem⟩ :=
          Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
      rw [ha', heq, ← hj]
  · ext : 1
    rcases hidx xs₂ b.1 with hb | ⟨k, hk⟩
    · have ha := hg_last b hb
      exact (hf_last (g b) ha).trans hb.symm
    · obtain ⟨hkmem, ha⟩ := hg_cast b k hk
      obtain ⟨hjmem, hb'⟩ := hf_cast (g b) (e.symm ⟨k, hkmem⟩).1 ha
      have heq : (e ⟨(e.symm ⟨k, hkmem⟩).1, hjmem⟩).1 = k := by
        have hsub : (⟨(e.symm ⟨k, hkmem⟩).1, hjmem⟩ : revToLeftOnlineAlg.select xs₁) =
            e.symm ⟨k, hkmem⟩ := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      rw [hb', heq, ← hk]

/-! ### Simple-Chain Stream Characterization and Advice Solver Non-Vacuity -/

/-- Any permutation `σ` of unit intervals over a simple chain `l` yields a
`IsUnitSimpleChainList`. -/
theorem isUnitSimpleChainList_ofFn {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l)
    (σ : Equiv.Perm (Fin n)) :
    IsUnitSimpleChainList (List.ofFn fun t : Fin n ↦ unitIntervalAt (l (σ t))) := by
  rw [isUnitSimpleChainList_def]
  set xs := List.ofFn fun t : Fin n ↦ unitIntervalAt (l (σ t))
  have hlen : xs.length = n := by simp [xs]
  let e : Fin xs.length ≃ Fin n := finCongr hlen
  refine ⟨l ∘ e, e.trans (σ.trans e.symm), ?_, ?_⟩
  · refine ⟨fun i j hij ↦ hl.strictMono hij, fun i hi ↦ hl.adj_overlap i (by omega),
      fun i j hij ↦ hl.nonadj_disjoint (e i) (e j) hij⟩
  · intro t
    simp [xs, e]
    rfl

/-- The conflict graph of any `IsUnitSimpleChainList` has independence number equal to
`(pathGraph xs.length).indepNum` (`OPT(xs)`). -/
theorem IsUnitSimpleChainList.conflictGraph_indepNum {xs : List RealInterval}
    (hxs : IsUnitSimpleChainList xs) :
    (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]).indepNum =
      (pathGraph xs.length).indepNum := by
  rw [isUnitSimpleChainList_def] at hxs
  rcases hxs with ⟨l, σ, hl, hxt⟩
  have hiso : (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]) ≃g
      pathGraph xs.length := by
    refine ⟨σ, fun {a b} ↦ ?_⟩
    simp only [intervalConflictGraph_adj, pathGraph_adj]
    rw [hxt a, hxt b, hl.overlaps_iff]
    constructor
    · rintro (hadj1 | hadj2)
      · exact ⟨fun heq ↦ by have := congrArg (fun x : Fin xs.length ↦ (σ x).val) heq; omega,
          Or.inr (Or.inl hadj1)⟩
      · exact ⟨fun heq ↦ by have := congrArg (fun x : Fin xs.length ↦ (σ x).val) heq; omega,
          Or.inr (Or.inr hadj2)⟩
    · rintro ⟨hne, h0 | hadj1 | hadj2⟩
      · exact False.elim (hne (σ.injective h0))
      · exact Or.inl hadj1
      · exact Or.inr hadj2
  obtain ⟨S, hS⟩ :=
    (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]).exists_isNIndepSet_indepNum
  obtain ⟨T, hT⟩ := (pathGraph xs.length).exists_isNIndepSet_indepNum
  apply le_antisymm
  · rw [← hS.card_eq]
    have hmap : (pathGraph xs.length).IsIndepSet
        (S.map hiso.toEquiv.toEmbedding : Set (Fin xs.length)) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hu hv
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      have hadj' : (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]).Adj u' v' :=
        hiso.map_rel_iff.mp hadj
      exact hS.isIndepSet hu' hv' (fun h ↦ huv (congrArg hiso h)) hadj'
    simpa using hmap.card_le_indepNum
  · rw [← hT.card_eq]
    have hmap : (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]).IsIndepSet
        (T.map hiso.symm.toEquiv.toEmbedding : Set (Fin xs.length)) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hu hv
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      have hadj' : (pathGraph xs.length).Adj u' v' := hiso.symm.map_rel_iff.mp hadj
      exact hT.isIndepSet hu' hv' (fun h ↦ huv (congrArg hiso.symm h)) hadj'
    simpa using hmap.card_le_indepNum

/-- Equivalence between `IsUnitSimpleChainList xs` and unordered non-touching unit-interval
representations whose `SimpleGraph.unitIntervalGraph` is isomorphic to `pathGraph xs.length`. -/
theorem isUnitSimpleChainList_iff_unitPath (xs : List RealInterval) :
    IsUnitSimpleChainList xs ↔
      (∃ f : Fin xs.length → ℝ,
        Function.Injective f ∧
        (∀ i j : Fin xs.length, |f i - f j| ≠ 1) ∧
        (∀ t : Fin xs.length, xs[t] = unitIntervalAt (f t)) ∧
        Nonempty (unitIntervalGraph f ≃g pathGraph xs.length)) := by
  rw [isUnitSimpleChainList_def]
  constructor
  · rintro ⟨l, σ, hl, hxt⟩
    refine ⟨l ∘ σ, hl.strictMono.injective.comp σ.injective, fun i j ↦ ?_, hxt, ?_⟩
    · intro habs
      dsimp only [Function.comp_apply] at habs
      rcases eq_or_ne (l (σ i) - l (σ j)) 1 with h1 | h1
      · have hlt : σ j < σ i := hl.strictMono.lt_iff_lt.mp (by linarith)
        rcases Nat.lt_or_ge (σ j).val.succ (σ i).val with h2 | h2
        · have hnd := hl.nonadj_disjoint (σ j) (σ i) h2
          linarith
        · have hadj : (σ j).val + 1 = (σ i).val := by
            have := Fin.lt_def.mp hlt; omega
          have hov' := hl.adj_overlap (σ j).val (by omega)
          have hi' : (⟨(σ j).val + 1, by omega⟩ : Fin xs.length) = σ i := Fin.ext hadj
          have hj' : (⟨(σ j).val, Nat.lt_of_succ_lt (by omega : (σ j).val + 1 < xs.length)⟩ :
              Fin xs.length) = σ j := Fin.ext rfl
          rw [hi', hj'] at hov'
          linarith
      · have h2 : l (σ j) - l (σ i) = 1 := by
          rcases le_total (l (σ i)) (l (σ j)) with hle | hge
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs
            linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at habs
            exact False.elim (h1 habs)
        have hlt : σ i < σ j := hl.strictMono.lt_iff_lt.mp (by linarith)
        rcases Nat.lt_or_ge (σ i).val.succ (σ j).val with h3 | h3
        · have hnd := hl.nonadj_disjoint (σ i) (σ j) h3
          linarith
        · have hadj : (σ i).val + 1 = (σ j).val := by
            have := Fin.lt_def.mp hlt; omega
          have hov' := hl.adj_overlap (σ i).val (by omega)
          have hi' : (⟨(σ i).val + 1, by omega⟩ : Fin xs.length) = σ j := Fin.ext hadj
          have hj' : (⟨(σ i).val, Nat.lt_of_succ_lt (by omega : (σ i).val + 1 < xs.length)⟩ :
              Fin xs.length) = σ i := Fin.ext rfl
          rw [hi', hj'] at hov'
          linarith
    · refine ⟨⟨σ, fun {a b} ↦ ?_⟩⟩
      have hadj : (unitIntervalGraph (l ∘ σ)).Adj a b ↔
          (unitIntervalGraph l).Adj (σ a) (σ b) := by
        simp only [unitIntervalGraph_adj_iff_abs_sub_le_one, Function.comp_apply,
          σ.injective.ne_iff]
      rw [hadj, hl.unitIntervalGraph_eq_pathGraph]
  · rintro ⟨f, hinj, hnotouch, hxt, hiso⟩
    obtain ⟨π, hsc⟩ :=
      exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph hinj hnotouch hiso
    refine ⟨f ∘ π, π.symm, hsc, fun t ↦ ?_⟩
    simp [hxt t]

private def adviceStreamStep {n : ℕ} (w : Fin n → Bool)
    (pref : List RealInterval) (S : Finset ℕ) (x : RealInterval) : Finset ℕ :=
  if h : pref.length < n then
    if w ⟨pref.length, h⟩ &&
        @decide (∀ j ∈ S, ∃ hj : j < pref.length, ¬ pref[j].Overlaps x)
          (Classical.propDecidable _) then
      insert pref.length S
    else S
  else S

private def adviceIdx {n : ℕ} (w : Fin n → Bool) (xs : List RealInterval) : Finset ℕ :=
  streamIdxGo (adviceStreamStep w) [] ∅ xs

private lemma adviceIdx_subset_lt {n : ℕ} (w : Fin n → Bool) (xs : List RealInterval) :
    ∀ j ∈ adviceIdx w xs, j < xs.length := by
  have hlt := streamIdxGo_subset_lt (adviceStreamStep w)
    (fun pref S x hS k hk ↦ by
      rw [adviceStreamStep] at hk
      split_ifs at hk with h1 h2
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hS k hk')
      · exact Nat.lt_succ_of_lt (hS k hk)
      · exact Nat.lt_succ_of_lt (hS k hk))
    [] xs ∅ (by simp)
  simpa [adviceIdx] using hlt

private def adviceOnlineAlg {n : ℕ} (w : Fin n → Bool) : OnlineRevokingAlg where
  select xs := Finset.univ.filter fun i : Fin xs.length ↦ i.val ∈ adviceIdx w xs
  valid xs := by
    rw [IsIndepSet]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rw [intervalConflictGraph_adj]
    rintro ⟨_, hov⟩
    have hind := streamIdxGo_indep (adviceStreamStep w)
      (fun pref S x hS k hk ↦ by
        rw [adviceStreamStep] at hk
        split_ifs at hk with h1 h2
        · rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hS k hk')
        · exact Nat.lt_succ_of_lt (hS k hk)
        · exact Nat.lt_succ_of_lt (hS k hk))
      (fun pref S x hSlt hSind a ha b hb hab ha' hb' ↦ by
        rw [adviceStreamStep] at ha hb
        split_ifs at ha hb with h1 h2
        · have hno : ∀ j ∈ S, ∃ hj : j < pref.length, ¬ pref[j].Overlaps x := by
            have h2' := (Bool.and_eq_true _ _).mp h2
            exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp h2'.2
          rcases Finset.mem_insert.mp ha with rfl | ha''
          · rcases Finset.mem_insert.mp hb with rfl | hb''
            · exact False.elim (hab rfl)
            · obtain ⟨hb'', hnob⟩ := hno b hb''
              rw [List.getElem_append_right (le_refl _), List.getElem_append_left hb'']
              simp only [Nat.sub_self, List.getElem_cons_zero]
              intro h; exact hnob h.symm
          · rcases Finset.mem_insert.mp hb with rfl | hb''
            · obtain ⟨ha'', hnoa⟩ := hno a ha''
              rw [List.getElem_append_left ha'', List.getElem_append_right (le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              exact hnoa
            · rw [List.getElem_append_left (hSlt a ha''),
                List.getElem_append_left (hSlt b hb'')]
              exact hSind a ha'' b hb'' hab _ _
        · exact (List.getElem_append_left (hSlt a ha) ▸
            List.getElem_append_left (hSlt b hb) ▸ hSind a ha b hb hab _ _)
        · exact (List.getElem_append_left (hSlt a ha) ▸
            List.getElem_append_left (hSlt b hb) ▸ hSind a ha b hb hab _ _))
      [] xs ∅ (by simp) (by simp)
    exact hind i.val hi j.val hj (Fin.val_ne_of_ne hij)
      (by simp) (by simp) (by simpa using hov)
  causal xs x j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    rw [adviceIdx, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo] at hj
    rw [adviceStreamStep] at hj
    split_ifs at hj with h1 h2
    · rcases Finset.mem_insert.mp hj with hbad | hj'
      · exact False.elim (Nat.ne_of_lt j.isLt hbad)
      · exact hj'
    · exact hj
    · exact hj

private lemma adviceIdx_eq_of_indep {n : ℕ} (w : Fin n → Bool) (xs : List RealInterval)
    (hlen : xs.length = n)
    (hindep : ∀ i j : Fin xs.length, i ≠ j → w ⟨i.val, by omega⟩ = true →
      w ⟨j.val, by omega⟩ = true → ¬ xs[i].Overlaps xs[j]) :
    ∀ k ≤ n, streamIdxGo (adviceStreamStep w) [] ∅ (xs.take k) =
      (Finset.range k).filter (fun j : ℕ ↦ ∃ hj : j < n, w ⟨j, hj⟩ = true) := by
  intro k
  induction k with
  | zero =>
    intro _
    ext j
    simp [streamIdxGo]
  | succ k ih =>
    intro hk
    have hk' : k < xs.length := by omega
    have ihk := ih (by omega)
    have htake : xs.take (k + 1) = xs.take k ++ [xs[k]] := List.take_succ_eq_append_getElem hk'
    rw [htake, streamIdxGo_append, List.nil_append, streamIdxGo, streamIdxGo, adviceStreamStep]
    have hlen_take : (xs.take k).length = k := List.length_take_of_le (by omega)
    have hlt_n : (xs.take k).length < n := by rw [hlen_take]; omega
    rw [dite_eq_left hlt_n]
    have hidx_eq : (⟨(xs.take k).length, hlt_n⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hlen_take
    rw [hidx_eq]
    by_cases hw : w ⟨k, hk⟩ = true
    · have hno : ∀ j ∈ streamIdxGo (adviceStreamStep w) [] ∅ (xs.take k),
          ∃ hj : j < (xs.take k).length, ¬ (xs.take k)[j].Overlaps xs[k] := by
        intro j hj
        rw [ihk] at hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rcases hj with ⟨hjlt, hjlt_n, hjw⟩
        have hjlt_xs : j < xs.length := by omega
        have hjlen : j < (xs.take k).length := by rw [hlen_take]; exact hjlt
        refine ⟨hjlen, ?_⟩
        rw [List.getElem_take]
        have hjne : (⟨j, hjlt_xs⟩ : Fin xs.length) ≠ ⟨k, hk'⟩ := by
          intro h
          have : j = k := congrArg Fin.val h
          omega
        exact hindep ⟨j, hjlt_xs⟩ ⟨k, hk'⟩ hjne hjw hw
      have hdec : @decide (∀ j ∈ streamIdxGo (adviceStreamStep w) [] ∅ (xs.take k),
          ∃ hj : j < (xs.take k).length, ¬ (xs.take k)[j].Overlaps xs[k])
          (Classical.propDecidable _) = true :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hno
      have hcond : (w ⟨k, hk⟩ &&
          @decide (∀ j ∈ streamIdxGo (adviceStreamStep w) [] ∅ (xs.take k),
            ∃ hj : j < (xs.take k).length, ¬ (xs.take k)[j].Overlaps xs[k])
            (Classical.propDecidable _)) = true := by
        rw [hw, hdec]
        rfl
      rw [ite_eq_left hcond, hlen_take, ihk]
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hmem
        rcases hmem with hjk | ⟨hjlt, hjlt_n, hjw⟩
        · exact ⟨hjk ▸ Nat.lt_succ_self k, hjk ▸ hk, hjk ▸ hw⟩
        · exact ⟨Nat.lt_succ_of_lt hjlt, hjlt_n, hjw⟩
      · rintro ⟨hjlt, hjlt_n, hjw⟩
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hjlt) with hjk | hjlt'
        · exact Or.inl hjk
        · exact Or.inr ⟨hjlt', hjlt_n, hjw⟩
    · have hwfalse : w ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hw
      have hcond : ¬ ((w ⟨k, hk⟩ &&
          @decide (∀ j ∈ streamIdxGo (adviceStreamStep w) [] ∅ (xs.take k),
            ∃ hj : j < (xs.take k).length, ¬ (xs.take k)[j].Overlaps xs[k])
            (Classical.propDecidable _)) = true) := by
        rw [hwfalse]
        simp
      rw [ite_eq_right hcond, ihk]
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hjlt, hjlt_n, hjw⟩
        exact ⟨Nat.lt_succ_of_lt hjlt, hjlt_n, hjw⟩
      · rintro ⟨hjlt, hjlt_n, hjw⟩
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hjlt) with rfl | hjlt'
        · exact False.elim (hw hjw)
        · exact ⟨hjlt', hjlt_n, hjw⟩

/-- Non-vacuity of `SolvesOptWithAdvice`: with `n` bits of advice, an online algorithm achieves
`(pathGraph n).indepNum` (`⌈n/2⌉`) on every unit-length simple-chain stream of length `n`. -/
theorem solvesOptWithAdvice_nonempty (n : ℕ) :
    ∃ 𝒜 : (Fin n → Bool) → OnlineRevokingAlg, SolvesOptWithAdvice n n 𝒜 := by
  refine ⟨adviceOnlineAlg, ?_⟩
  rw [solvesOptWithAdvice_def]
  intro xs hlen hchain
  rw [isUnitSimpleChainList_def] at hchain
  rcases hchain with ⟨l, σ, hl, hxt⟩
  let e : Fin xs.length ≃ Fin n := finCongr hlen
  let w : Fin n → Bool := fun t ↦ decide ((σ (e.symm t)).val % 2 = 0)
  refine ⟨w, ?_⟩
  have hindep : ∀ i j : Fin xs.length, i ≠ j → w ⟨i.val, by omega⟩ = true →
      w ⟨j.val, by omega⟩ = true → ¬ xs[i].Overlaps xs[j] := by
    intro i j hij hi hj hov
    have hi' : (σ i).val % 2 = 0 := by
      simpa [w, e] using hi
    have hj' : (σ j).val % 2 = 0 := by
      simpa [w, e] using hj
    rw [hxt i, hxt j, hl.overlaps_iff] at hov
    rcases hov with heq | hadj | hadj
    · exact hij (σ.injective heq)
    · omega
    · omega
  have hgo := adviceIdx_eq_of_indep w xs hlen hindep n (le_refl n)
  have htake : xs.take n = xs := List.take_of_length_le (le_of_eq hlen)
  rw [htake] at hgo
  have hsel : (adviceOnlineAlg w).select xs =
      Finset.univ.filter (fun t : Fin xs.length ↦ (σ t).val % 2 = 0) := by
    ext t
    simp only [adviceOnlineAlg, adviceIdx, hgo, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_range, true_and]
    constructor
    · rintro ⟨_, _, hwt⟩
      simpa [w, e] using hwt
    · intro ht
      refine ⟨by omega, by omega, ?_⟩
      simpa [w, e] using ht
  rw [hsel, pathGraph_indepNum]
  have hbij : (Finset.univ.filter (fun t : Fin xs.length ↦ (σ t).val % 2 = 0)).card =
      (Finset.univ : Finset (Fin ((n + 1) / 2))).card := by
    refine Finset.card_bij (fun t _ ↦ ⟨(σ t).val / 2, by have := (σ t).isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_) (fun k _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hv : (σ a).val / 2 = (σ b).val / 2 := congrArg Fin.val hab
      exact σ.injective (Fin.ext (by omega))
    · refine ⟨σ.symm ⟨2 * k.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        omega
      · ext
        simp only [Equiv.apply_symm_apply]
        omega
  simpa using hbij

/-- Witness of non-vacuity for `IsSimpleChain`, `OnlineRevokingAlg`, and `SolvesOptWithAdvice`. -/
theorem nonvacuity_defs (n : ℕ) :
    IsSimpleChain (canonicalSimpleChain n) ∧
      ((revToLeftOnlineAlg.select (List.ofFn fun t : Fin n ↦
          unitIntervalAt (canonicalSimpleChain n t))).card ≤ (pathGraph n).indepNum) := by
  refine ⟨isSimpleChain_canonicalSimpleChain n, ?_⟩
  set xs := List.ofFn fun t : Fin n ↦ unitIntervalAt (canonicalSimpleChain n t)
  have hvalid := revToLeftOnlineAlg.valid xs
  have hlen : xs.length = n := by simp [xs]
  have hgraph : (intervalConflictGraph fun i : Fin xs.length ↦ xs[i]) = pathGraph xs.length := by
    have hsc : IsSimpleChain (canonicalSimpleChain n ∘ finCongr hlen) := by
      have hcanon := isSimpleChain_canonicalSimpleChain n
      exact ⟨fun i j hij ↦ hcanon.strictMono hij, fun i hi ↦ hcanon.adj_overlap i (by omega),
        fun i j hij ↦ hcanon.nonadj_disjoint _ _ hij⟩
    have heq : (fun i : Fin xs.length ↦ xs[i]) =
        (fun i : Fin xs.length ↦ unitIntervalAt ((canonicalSimpleChain n ∘ finCongr hlen) i)) := by
      funext i
      simp [xs]
      rfl
    rw [heq, hsc.intervalConflictGraph_eq_pathGraph]
  rw [hgraph] at hvalid
  have hcard := pathGraph_isIndepSet_card_le hvalid
  rw [pathGraph_indepNum]
  omega

end StreamAlgs

end Papers.arxiv_2608_10376
