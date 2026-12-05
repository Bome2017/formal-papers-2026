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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2608_10376.ChainEquiv
public import Papers.arxiv_2608_10376.Defs
public import Papers.arxiv_2608_10376.OnlineModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Greedy in the Random-Order Model (`arXiv:2608.10376`, Theorem 1)

Formalizes Theorem 1 of Li, Lavasani, and Pankratov (`arxivmain.tex:118-124`), proving directly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the basic greedy
algorithm without revoking achieves exact random-order competitive ratio `1 - exp (-2)` on any
unit-length simple chain.

Following Freedman and Shepp (1962), conditioning on the first arriving interval splits the
remaining path into two independent subpaths of sizes `x - 1` and `n - 1 - x`, yielding the
recurrence `(n + 1) * E(n + 1) = (n + 1) + 2 * ∑ m < n, E(m)`, an exact closed-form formula in
terms of partial sums of `exp (-2)`, an `O(1)` asymptotic bound
`|E(n) - (1 - exp (-2))/2 * n| ≤ C`, and exact competitive ratio `1 - exp (-2)`.

## Main declarations

- `basicGreedyCount`, `expectedBasicGreedy`: total and expected number of intervals selected by
  basic greedy over `Equiv.Perm (Fin n)`.
- `expectedRandomOrderCard_basicGreedy`, `expectedChainCard_basicGreedy`,
  `expectedChainCard_basicGreedy_of_unitIntervalGraph_iso_pathGraph`: identification of
  `expectedRandomOrderCard basicGreedyFinset n` and `expectedChainCard basicGreedyFinset l` with
  `expectedBasicGreedy n` on any `IsSimpleChain l` or unit-interval graph isomorphic to a path.
- `expectedBasicGreedy_recurrence`, `expectedBasicGreedy_diff_recurrence`: Freedman–Shepp
  integral and difference recurrences.
- `expectedBasicGreedy_eq_taylor`: exact Taylor partial-sum formula for `expectedBasicGreedy n`.
- `freedman_shepp_bound`, `freedman_shepp_tendsto`: `O(1)` deviation bound and limiting density
  `(1 - Real.exp (-2)) / 2`.
- `basicGreedy_randomOrder_compRatio`, `basicGreedy_randomOrder_compRatio_forall_chain`,
  `basicGreedy_randomOrder_compRatio_uniform`: exact random-order competitive ratio
  `1 - Real.exp (-2)` on canonical, arbitrary, and uniform simple chains.
- `basicGreedyOnlineAlg_randomOrder_compRatio`,
  `basicGreedyOnlineAlg_randomOrder_compRatio_uniform`: exact random-order competitive ratio for
  the online algorithm `basicGreedyOnlineAlg`.

## Source correspondence

- `arxivmain.tex:78`, `arxivmain.tex:118-124`: Theorem 1 (unlabelled) and proof via Freedman–Shepp
  (1962).
-/

public section

namespace Papers.arxiv_2608_10376

noncomputable section

open SimpleGraph Finset PaperLib.Combinatorics.IntervalGraph

/-! ### Basic Greedy Count and Expected Value -/

/-- Total cardinality of basic greedy selections summed over all arrival permutations of
`Fin n`. -/
def basicGreedyCount (n : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), (pathGreedyFinset σ).card

/-- Definitional unfolding lemma for `basicGreedyCount`. -/
lemma basicGreedyCount_def (n : ℕ) :
    basicGreedyCount n = ∑ σ : Equiv.Perm (Fin n), (pathGreedyFinset σ).card := (rfl)

/-- Expected number of intervals selected by basic greedy on a simple chain of length `n`. -/
def expectedBasicGreedy (n : ℕ) : ℝ :=
  (basicGreedyCount n : ℝ) / (Nat.factorial n : ℝ)

/-- Definitional unfolding lemma for `expectedBasicGreedy`. -/
lemma expectedBasicGreedy_def (n : ℕ) :
    expectedBasicGreedy n = (basicGreedyCount n : ℝ) / (Nat.factorial n : ℝ) := (rfl)

/-- On any simple chain `l : Fin n → ℝ`, the expected cardinality of `basicGreedyFinset` equals
`expectedBasicGreedy n`. -/
theorem expectedChainCard_basicGreedy {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l) :
    expectedChainCard basicGreedyFinset l = expectedBasicGreedy n := by
  rw [expectedChainCard_def, expectedBasicGreedy_def, basicGreedyCount_def]
  simp_rw [hl.basicGreedyFinset_eq_pathGreedy]; push_cast; rfl

/-- On the canonical simple chain of size `n`, `expectedRandomOrderCard basicGreedyFinset n`
equals `expectedBasicGreedy n`. -/
theorem expectedRandomOrderCard_basicGreedy (n : ℕ) :
    expectedRandomOrderCard basicGreedyFinset n = expectedBasicGreedy n := by
  rw [expectedRandomOrderCard_def, expectedBasicGreedy_def, basicGreedyCount_def]
  simp_rw [(isSimpleChain_canonicalSimpleChain n).basicGreedyFinset_eq_pathGreedy]; push_cast; rfl

/-- On an empty chain, basic greedy selects `0` intervals in expectation. -/
theorem expectedBasicGreedy_zero : expectedBasicGreedy 0 = 0 := by
  rw [expectedBasicGreedy_def, basicGreedyCount_def]
  have hzero : ∀ σ : Equiv.Perm (Fin 0), (pathGreedyFinset σ).card = 0 := fun σ ↦ by
    rw [pathGreedyFinset_def, List.ofFn_zero, pathGreedyList_nil, Finset.card_empty]
  simp [hzero]

/-- On a chain of length `1`, basic greedy always selects the single interval. -/
theorem expectedBasicGreedy_one : expectedBasicGreedy 1 = 1 := by
  rw [expectedBasicGreedy_def, basicGreedyCount_def]
  have hone : ∀ σ : Equiv.Perm (Fin 1), (pathGreedyFinset σ).card = 1 := fun σ ↦ by
    rw [pathGreedyFinset_def, List.ofFn_succ, List.ofFn_zero, pathGreedyList_def,
      List.foldl_cons, List.foldl_nil, pathGreedyStep_def]
    simp
  simp [hone]

/-! ### Path Splitting After the First Arrival -/

private def leftEmbed {n : ℕ} (x : Fin (n + 1)) : Fin (x.val - 1) ↪ Fin (n + 1) where
  toFun k := ⟨k.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)

private def rightEmbed {n : ℕ} (x : Fin (n + 1)) : Fin (n - 1 - x.val) ↪ Fin (n + 1) where
  toFun k := ⟨k.val + x.val + 2, by omega⟩
  inj' a b h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)

private lemma leftEmbed_val {n : ℕ} (x : Fin (n + 1)) (k : Fin (x.val - 1)) :
    (leftEmbed x k).val = k.val := rfl

private lemma rightEmbed_val {n : ℕ} (x : Fin (n + 1)) (k : Fin (n - 1 - x.val)) :
    (rightEmbed x k).val = k.val + x.val + 2 := rfl

private def leftProj {n : ℕ} (x : Fin (n + 1)) (π : List (Fin (n + 1))) :
    List (Fin (x.val - 1)) :=
  π.filterMap fun j ↦ if h : j.val + 1 < x.val then some ⟨j.val, by omega⟩ else none

private def rightProj {n : ℕ} (x : Fin (n + 1)) (π : List (Fin (n + 1))) :
    List (Fin (n - 1 - x.val)) :=
  π.filterMap fun j ↦
    if h : x.val + 1 < j.val then some ⟨j.val - (x.val + 2), by omega⟩ else none

private lemma pathGreedyStep_union_map {N k : ℕ} (emb : Fin k ↪ Fin N) (T : Finset (Fin N))
    (S : Finset (Fin k)) (a : Fin k)
    (hsep : ∀ j ∈ T, j ≠ emb a ∧ j.val + 1 ≠ (emb a).val ∧ (emb a).val + 1 ≠ j.val)
    (hadj : ∀ m : Fin k, (emb m = emb a ∨ (emb m).val + 1 = (emb a).val ∨
        (emb a).val + 1 = (emb m).val) ↔ (m = a ∨ m.val + 1 = a.val ∨ a.val + 1 = m.val)) :
    pathGreedyStep N (T ∪ S.map emb) (emb a) = T ∪ (pathGreedyStep k S a).map emb := by
  rw [pathGreedyStep_def, pathGreedyStep_def]
  have hcond : (∃ j ∈ T ∪ S.map emb, j = emb a ∨ j.val + 1 = (emb a).val ∨
        (emb a).val + 1 = j.val) ↔
      (∃ m ∈ S, m = a ∨ m.val + 1 = a.val ∨ a.val + 1 = m.val) := by
    refine ⟨?_, fun ⟨m, hm, hr⟩ ↦
      ⟨emb m, Finset.mem_union_right _ (Finset.mem_map_of_mem _ hm), (hadj m).mpr hr⟩⟩
    rintro ⟨j, hj, hr⟩; rcases Finset.mem_union.mp hj with hjT | hjS
    · have ⟨h1, h2, h3⟩ := hsep j hjT; rcases hr with h | h | h <;> contradiction
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hjS; exact ⟨m, hm, (hadj m).mp hr⟩
  simp only [hcond]; split_ifs
  · rfl
  · rw [Finset.map_insert, Finset.union_insert]

private lemma pathGreedyList_foldl_split {n : ℕ} (x : Fin (n + 1)) (π : List (Fin (n + 1))) :
    ∀ (SL : Finset (Fin (x.val - 1))) (SR : Finset (Fin (n - 1 - x.val))),
      π.foldl (pathGreedyStep (n + 1))
          (insert x (SL.map (leftEmbed x) ∪ SR.map (rightEmbed x))) =
        insert x
          (((leftProj x π).foldl (pathGreedyStep (x.val - 1)) SL).map (leftEmbed x) ∪
            ((rightProj x π).foldl (pathGreedyStep (n - 1 - x.val)) SR).map (rightEmbed x)) := by
  induction π with
  | nil => intro SL SR; simp [leftProj, rightProj]
  | cons a π ih =>
    intro SL SR; rw [List.foldl_cons]
    by_cases hL : a.val + 1 < x.val
    · have ha : a = leftEmbed x ⟨a.val, by omega⟩ := Fin.ext rfl
      have hnotR : ¬ x.val + 1 < a.val := by omega
      have hstep := pathGreedyStep_union_map (leftEmbed x) (insert x (SR.map (rightEmbed x))) SL
        ⟨a.val, by omega⟩
        (fun j hj ↦ by
          simp only [mem_insert, mem_map] at hj
          rcases hj with rfl | ⟨m, _, rfl⟩
          · refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [leftEmbed_val] at this; omega,
              by rw [leftEmbed_val]; dsimp only; omega, by rw [leftEmbed_val]; dsimp only; omega⟩
          · have := rightEmbed_val x m
            refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [leftEmbed_val] at this; omega,
              by rw [leftEmbed_val]; dsimp only; omega, by rw [leftEmbed_val]; omega⟩)
        (fun m ↦ by simp only [Fin.ext_iff, leftEmbed_val])
      rw [Finset.union_comm (SL.map _), ← Finset.insert_union]
      nth_rw 1 [ha]; rw [hstep, Finset.insert_union, Finset.union_comm (SR.map _), ih]
      simp [leftProj, rightProj, hL, hnotR]
    · by_cases hR : x.val + 1 < a.val
      · have ha : a = rightEmbed x ⟨a.val - (x.val + 2), by omega⟩ :=
          Fin.ext (by rw [rightEmbed_val]; dsimp only; omega)
        have hstep := pathGreedyStep_union_map (rightEmbed x) (insert x (SL.map (leftEmbed x))) SR
          ⟨a.val - (x.val + 2), by omega⟩
          (fun j hj ↦ by
            simp only [mem_insert, mem_map] at hj
            rcases hj with rfl | ⟨m, _, rfl⟩
            · refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [rightEmbed_val] at this; omega,
                by rw [rightEmbed_val]; dsimp only; omega,
                by rw [rightEmbed_val]; dsimp only; omega⟩
            · have := leftEmbed_val x m
              refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [rightEmbed_val] at this; omega,
                by rw [rightEmbed_val]; dsimp only; omega,
                by rw [rightEmbed_val]; dsimp only; omega⟩)
          (fun m ↦ by simp only [Fin.ext_iff, rightEmbed_val]; omega)
        rw [← Finset.insert_union]; nth_rw 1 [ha]; rw [hstep, Finset.insert_union, ih]
        simp [leftProj, rightProj, hL, hR]
      · have hstep : pathGreedyStep (n + 1) (insert x (SL.map (leftEmbed x) ∪
              SR.map (rightEmbed x))) a =
            insert x (SL.map (leftEmbed x) ∪ SR.map (rightEmbed x)) := by
          rw [pathGreedyStep_def]
          have hex : ∃ j ∈ insert x (SL.map (leftEmbed x) ∪ SR.map (rightEmbed x)),
              j = a ∨ j.val + 1 = a.val ∨ a.val + 1 = j.val :=
            ⟨x, Finset.mem_insert_self _ _, by
              rcases lt_trichotomy a.val x.val with h | h | h
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inl (Fin.ext h).symm
              · exact Or.inr (Or.inl (by omega))⟩
          simp only [hex, ↓reduceIte]
        rw [hstep, ih]; simp [leftProj, rightProj, hL, hR]

private lemma pathGreedyList_cons_card {n : ℕ} (x : Fin (n + 1)) (π : List (Fin (n + 1))) :
    (pathGreedyList (n + 1) (x :: π)).card =
      1 + (pathGreedyList (x.val - 1) (leftProj x π)).card +
        (pathGreedyList (n - 1 - x.val) (rightProj x π)).card := by
  rw [pathGreedyList_def, List.foldl_cons]
  have h0 : pathGreedyStep (n + 1) ∅ x =
      insert x ((∅ : Finset (Fin (x.val - 1))).map (leftEmbed x) ∪
        (∅ : Finset (Fin (n - 1 - x.val))).map (rightEmbed x)) := by
    rw [pathGreedyStep_def]; simp
  rw [h0, pathGreedyList_foldl_split]
  let SL := (leftProj x π).foldl (pathGreedyStep (x.val - 1)) ∅
  let SR := (rightProj x π).foldl (pathGreedyStep (n - 1 - x.val)) ∅
  have hx_not_mem : x ∉ SL.map (leftEmbed x) ∪ SR.map (rightEmbed x) := by
    simp only [mem_union, mem_map]; rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
    · have := congrArg Fin.val hk; rw [leftEmbed_val] at this; omega
    · have := congrArg Fin.val hk; rw [rightEmbed_val] at this; omega
  have hdisj : Disjoint (SL.map (leftEmbed x)) (SR.map (rightEmbed x)) := by
    rw [Finset.disjoint_left]; rintro _ ha hb; simp only [mem_map] at ha hb
    rcases ha with ⟨k, _, rfl⟩; rcases hb with ⟨m, _, hm⟩
    have hv := congrArg Fin.val hm; rw [leftEmbed_val, rightEmbed_val] at hv; omega
  rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map]
  dsimp only [SL, SR]; rw [← pathGreedyList_def, ← pathGreedyList_def]; omega

/-! ### Permutation Averaging via Subgroup Action -/

private lemma list_ofFn_perm_of_nodup_mem {k : ℕ} {l : List (Fin k)}
    (hnodup : l.Nodup) (hmem : ∀ v : Fin k, v ∈ l) :
    ∃ π : Equiv.Perm (Fin k), List.ofFn π = l := by
  have hlen : l.length = k := by
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ = (Finset.univ : Finset (Fin k)).card := by congr 1; ext v; simp [hmem v]
      _ = k := Fintype.card_fin k
  let f : Fin k → Fin k := fun i ↦ l[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (by
    simpa using congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [f]⟩

private lemma sum_perm_filterMap_eq {n k : ℕ}
    (p : Fin n → Prop) [DecidablePred p] (e : Subtype p ≃ Fin k) (f : List (Fin k) → ℕ) :
    k.factorial * ∑ τ : Equiv.Perm (Fin n),
        f ((List.ofFn τ).filterMap fun u ↦ if h : p u then some (e ⟨u, h⟩) else none) =
      n.factorial * ∑ π : Equiv.Perm (Fin k), f (List.ofFn π) := by
  let proj : Fin n → Option (Fin k) := fun u ↦ if h : p u then some (e ⟨u, h⟩) else none
  let lift : Equiv.Perm (Fin k) → Equiv.Perm (Fin n) :=
    fun γ ↦ Equiv.Perm.ofSubtype (Equiv.permCongr e.symm γ)
  have hproj_lift : ∀ (γ : Equiv.Perm (Fin k)) (u : Fin n),
      proj (lift γ u) = Option.map γ (proj u) := fun γ u ↦ by
    by_cases h : p u
    · have hmem : p (lift γ u) := by
        dsimp [lift]; rw [Equiv.Perm.ofSubtype_apply_of_mem _ h]
        exact ((Equiv.permCongr e.symm γ) ⟨u, h⟩).2
      simp only [proj, h, hmem, ↓reduceDIte, Option.map_some]; congr 1
      have hsub : (⟨lift γ u, hmem⟩ : Subtype p) = Equiv.permCongr e.symm γ ⟨u, h⟩ :=
        Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem _ h)
      rw [hsub, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    · have hnot : lift γ u = u := Equiv.Perm.ofSubtype_apply_of_not_mem _ h
      have hnotmem : ¬ p (lift γ u) := by rwa [hnot]
      simp only [proj, h, hnotmem, ↓reduceDIte, Option.map_none]
  have hfilter_lift : ∀ (γ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)),
      (List.ofFn (lift γ * τ)).filterMap proj = ((List.ofFn τ).filterMap proj).map γ := by
    intro γ τ
    have hmul : List.ofFn (lift γ * τ) = (List.ofFn τ).map (lift γ) := by
      rw [← List.ofFn_comp']; rfl
    rw [hmul, List.filterMap_map]
    rw [show proj ∘ lift γ = fun u ↦ Option.map γ (proj u) from funext (hproj_lift γ),
      List.map_filterMap]
  have hperm_of : ∀ τ : Equiv.Perm (Fin n), ∃ π : Equiv.Perm (Fin k),
      List.ofFn π = (List.ofFn τ).filterMap proj := fun τ ↦ by
    refine list_ofFn_perm_of_nodup_mem ?_ ?_
    · refine List.Nodup.filterMap ?_ (List.nodup_ofFn.mpr τ.injective)
      intro a b v ha hb; rw [Option.mem_def] at ha hb
      by_cases hpa : p a
      · by_cases hpb : p b
        · simp only [proj, hpa, hpb, ↓reduceDIte, Option.some.injEq] at ha hb
          exact congrArg Subtype.val (e.injective (ha.trans hb.symm))
        · simp [proj, hpb] at hb
      · simp [proj, hpa] at ha
    · intro v; rw [List.mem_filterMap]
      exact ⟨(e.symm v).1, List.mem_ofFn.mpr ⟨τ.symm _, τ.apply_symm_apply _⟩,
        by simp [proj, (e.symm v).2]⟩
  have hLHS : k.factorial * ∑ τ : Equiv.Perm (Fin n), f ((List.ofFn τ).filterMap proj) =
      ∑ γ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin n),
        f ((List.ofFn (lift γ * τ)).filterMap proj) := by
    have hconst : ∑ _γ : Equiv.Perm (Fin k),
        ∑ τ : Equiv.Perm (Fin n), f ((List.ofFn τ).filterMap proj) =
        k.factorial * ∑ τ : Equiv.Perm (Fin n), f ((List.ofFn τ).filterMap proj) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    rw [← hconst]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact (Fintype.sum_equiv (Equiv.mulLeft (lift γ)) _ _ fun _ ↦ rfl).symm
  rw [hLHS]; simp_rw [hfilter_lift]; rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin n),
      (∑ γ : Equiv.Perm (Fin k), f (((List.ofFn τ).filterMap proj).map γ)) =
        ∑ π : Equiv.Perm (Fin k), f (List.ofFn π) := fun τ ↦ by
    obtain ⟨πτ, hπτ⟩ := hperm_of τ; rw [← hπτ]
    have hmap : ∀ γ : Equiv.Perm (Fin k), (List.ofFn πτ).map γ = List.ofFn (γ * πτ) :=
      fun γ ↦ by rw [← List.ofFn_comp']; rfl
    simp_rw [hmap]; exact Fintype.sum_equiv (Equiv.mulRight πτ) _ _ fun _ ↦ rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul]

private def leftEquiv {n : ℕ} (x : Fin (n + 1)) :
    {u : Fin n // (x.succAbove u).val + 1 < x.val} ≃ Fin (x.val - 1) where
  toFun u := ⟨(x.succAbove u.1).val, by have := u.2; omega⟩
  invFun k := ⟨⟨k.val, by omega⟩, by
    have hlt : (⟨k.val, by omega⟩ : Fin n).castSucc < x := by rw [Fin.lt_def]; simp; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp; omega⟩
  left_inv u := by
    apply Subtype.ext; apply Fin.ext; dsimp only; have hu := u.2
    have hlt : u.1.castSucc < x := by
      by_contra hge
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hge)] at hu
      have hle := Fin.le_def.mp (le_of_not_gt hge)
      simp only [Fin.val_succ, Fin.val_castSucc] at hu hle; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  right_inv k := by
    apply Fin.ext
    have hlt : (⟨k.val, by omega⟩ : Fin n).castSucc < x := by rw [Fin.lt_def]; simp; omega
    simp [Fin.succAbove_of_castSucc_lt _ _ hlt]

private def rightEquiv {n : ℕ} (x : Fin (n + 1)) :
    {u : Fin n // x.val + 1 < (x.succAbove u).val} ≃ Fin (n - 1 - x.val) where
  toFun u := ⟨(x.succAbove u.1).val - (x.val + 2), by have := u.2; omega⟩
  invFun k := ⟨⟨k.val + x.val + 1, by omega⟩, by
    have hle : x ≤ (⟨k.val + x.val + 1, by omega⟩ : Fin n).castSucc := by
      rw [Fin.le_def]; simp; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp⟩
  left_inv u := by
    apply Subtype.ext; apply Fin.ext; dsimp only; have hu := u.2
    have hle : x ≤ u.1.castSucc := by
      by_contra hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hlt)] at hu
      have hlt' := Fin.lt_def.mp (lt_of_not_ge hlt)
      simp only [Fin.val_castSucc] at hu hlt'; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle] at hu ⊢; simp only [Fin.val_succ] at hu ⊢; omega
  right_inv k := by
    apply Fin.ext
    have hle : x ≤ (⟨k.val + x.val + 1, by omega⟩ : Fin n).castSucc := by
      rw [Fin.le_def]; simp; omega
    simp [Fin.succAbove_of_le_castSucc _ _ hle]

private lemma sum_perm_proj_expected {n k : ℕ}
    (p : Fin n → Prop) [DecidablePred p] (e : Subtype p ≃ Fin k) :
    (∑ τ : Equiv.Perm (Fin n), ((pathGreedyList k ((List.ofFn τ).filterMap fun u ↦
        if h : p u then some (e ⟨u, h⟩) else none)).card : ℝ)) / (Nat.factorial n : ℝ) =
      expectedBasicGreedy k := by
  have hnat := sum_perm_filterMap_eq p e (fun l ↦ (pathGreedyList k l).card)
  have hcast : (k.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin n),
        ((pathGreedyList k ((List.ofFn τ).filterMap fun u ↦
          if h : p u then some (e ⟨u, h⟩) else none)).card : ℝ) =
      (n.factorial : ℝ) * (basicGreedyCount k : ℝ) := by
    exact_mod_cast (by simpa [basicGreedyCount_def, pathGreedyFinset_def] using hnat)
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [expectedBasicGreedy_def, div_eq_div_iff hfn hfk]; linarith

/-! ### Freedman–Shepp Recurrence and Closed Form -/

/-- Freedman–Shepp integral recurrence for the expected number of intervals selected by basic
greedy: `(n + 1) * E(n + 1) = (n + 1) + 2 * ∑ m < n, E(m)`. -/
theorem expectedBasicGreedy_recurrence (n : ℕ) :
    (n + 1 : ℝ) * expectedBasicGreedy (n + 1) =
      (n + 1 : ℝ) + 2 * ∑ m ∈ Finset.range n, expectedBasicGreedy m := by
  cases n with
  | zero => simp [expectedBasicGreedy_one]
  | succ m =>
    have hcount : basicGreedyCount (m + 2) =
        ∑ x : Fin (m + 2), ∑ τ : Equiv.Perm (Fin (m + 1)),
          (1 + (pathGreedyList (x.val - 1) (leftProj x ((List.ofFn τ).map x.succAbove))).card +
            (pathGreedyList (m - x.val) (rightProj x ((List.ofFn τ).map x.succAbove))).card) := by
      rw [basicGreedyCount_def, Fintype.sum_equiv (Equiv.Perm.decomposeFin' (n := m)) _
        (fun p ↦ (pathGreedyFinset (Equiv.Perm.decomposeFin'.symm p)).card) (fun σ ↦ by simp),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      have hofFn : List.ofFn (Equiv.Perm.decomposeFin'.symm (x, τ)) =
          x :: (List.ofFn τ).map x.succAbove := by
        rw [Equiv.Perm.decomposeFin'_symm, List.ofFn_succ, Equiv.Perm.decomposeFin'Symm_zero]
        congr 1; rw [← List.ofFn_comp']; rfl
      rw [pathGreedyFinset_def, hofFn, pathGreedyList_cons_card]; rfl
    have hdiv : ((m + 2 : ℕ) : ℝ) * expectedBasicGreedy (m + 2) =
        ∑ x : Fin (m + 2),
          (1 + expectedBasicGreedy (x.val - 1) + expectedBasicGreedy (m - x.val)) := by
      have hfn1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      rw [expectedBasicGreedy_def, hfac, ← mul_div_assoc,
        mul_div_mul_left _ _ (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0), hcount]
      push_cast; rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hLproj : (∑ τ : Equiv.Perm (Fin (m + 1)), ((pathGreedyList (x.val - 1)
          (leftProj x ((List.ofFn τ).map x.succAbove))).card : ℝ)) /
          ((m + 1).factorial : ℝ) = expectedBasicGreedy (x.val - 1) := by
        rw [Finset.sum_congr rfl fun τ _ ↦ by rw [leftProj, List.filterMap_map]]
        exact sum_perm_proj_expected (fun u ↦ (x.succAbove u).val + 1 < x.val) (leftEquiv x)
      have hRproj : (∑ τ : Equiv.Perm (Fin (m + 1)), ((pathGreedyList (m - x.val)
          (rightProj x ((List.ofFn τ).map x.succAbove))).card : ℝ)) /
          ((m + 1).factorial : ℝ) = expectedBasicGreedy (m - x.val) := by
        rw [Finset.sum_congr rfl fun τ _ ↦ by rw [rightProj, List.filterMap_map]]
        exact sum_perm_proj_expected (fun u ↦ x.val + 1 < (x.succAbove u).val) (rightEquiv x)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, div_self hfn1]
      rw [hLproj, hRproj]
    have hL : ∑ x : Fin (m + 2), expectedBasicGreedy (x.val - 1) =
        ∑ k ∈ Finset.range (m + 1), expectedBasicGreedy k := by
      rw [Fin.sum_univ_succ]; simp [expectedBasicGreedy_zero, Fin.sum_univ_eq_sum_range]
    have hR : ∑ x : Fin (m + 2), expectedBasicGreedy (m - x.val) =
        ∑ k ∈ Finset.range (m + 1), expectedBasicGreedy k := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [show m - (m + 1) = 0 by omega, expectedBasicGreedy_zero, add_zero,
        Fin.sum_univ_eq_sum_range (fun k ↦ expectedBasicGreedy (m - k)) (m + 1)]
      simp_rw [show ∀ k : ℕ, expectedBasicGreedy (m - k) = expectedBasicGreedy (m + 1 - 1 - k)
        from fun k ↦ by congr 1]
      exact Finset.sum_range_reflect (fun k ↦ expectedBasicGreedy k) (m + 1)
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, show m + 1 + 1 = m + 2 from rfl, hdiv]
    simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    rw [hL, hR]; push_cast; ring

/-- One-step difference recurrence for `n * expectedBasicGreedy n`: for `n ≥ 1`,
`(n + 1) * E(n + 1) - n * E(n) = 1 + 2 * E(n - 1)`. -/
theorem expectedBasicGreedy_diff_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℝ) * expectedBasicGreedy (n + 1)) - (n : ℝ) * expectedBasicGreedy n =
      1 + 2 * expectedBasicGreedy (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one]
  rw [expectedBasicGreedy_recurrence (k + 1),
    show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
    expectedBasicGreedy_recurrence k, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]; ring

private def taylorTerm (m : ℕ) : ℝ := (-2 : ℝ) ^ m / (Nat.factorial m : ℝ)
private def taylorPartialSum (k : ℕ) : ℝ := ∑ m ∈ Finset.range k, taylorTerm m

private lemma taylorTerm_succ (m : ℕ) :
    (m + 1 : ℝ) * taylorTerm (m + 1) = -2 * taylorTerm m := by
  simp only [taylorTerm, Nat.factorial_succ, pow_succ', Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private def taylorClosedForm (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) / 2) * (1 - taylorPartialSum (n + 1)) - taylorPartialSum n

private lemma taylorClosedForm_step (k : ℕ) :
    (k + 2 : ℝ) * taylorClosedForm (k + 2) - (k + 1 : ℝ) * taylorClosedForm (k + 1) =
      1 + 2 * taylorClosedForm k := by
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have h1 : taylorTerm (k + 1) = (-2 * taylorTerm k) / (k + 1 : ℝ) :=
    (eq_div_iff hk1).mpr ((mul_comm _ _).trans (taylorTerm_succ k))
  have h2 : taylorTerm (k + 2) = (-2 * taylorTerm (k + 1)) / (k + 2 : ℝ) :=
    (eq_div_iff hk2).mpr ((mul_comm _ _).trans (by exact_mod_cast taylorTerm_succ (k + 1)))
  simp only [taylorClosedForm, taylorPartialSum, Finset.sum_range_succ]
  push_cast; rw [h2, h1]; field_simp; ring

private lemma expectedBasicGreedy_eq_taylorClosedForm (n : ℕ) :
    expectedBasicGreedy n = taylorClosedForm n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  rcases n with _ | _ | k
  · simp [expectedBasicGreedy_zero, taylorClosedForm, taylorPartialSum, taylorTerm]
  · simp [expectedBasicGreedy_one, taylorClosedForm, taylorPartialSum, taylorTerm,
      Finset.sum_range_succ]; norm_num
  · have hrec := expectedBasicGreedy_diff_recurrence (n := k + 1) (by omega)
    have hcf := taylorClosedForm_step k
    have ih1 := ih k (by omega); have ih2 := ih (k + 1) (by omega)
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk2 (by push_cast at hrec ⊢; rw [ih1, ih2] at hrec; linarith)

/-- Exact closed-form Taylor identity for `expectedBasicGreedy n` (Freedman–Shepp 1962). -/
theorem expectedBasicGreedy_eq_taylor (n : ℕ) :
    expectedBasicGreedy n =
      ((n + 1 : ℝ) / 2) *
          (1 - ∑ m ∈ Finset.range (n + 1), (-2 : ℝ) ^ m / (Nat.factorial m : ℝ)) -
        (if n = 0 then 0 else
          ∑ m ∈ Finset.range n, (-2 : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
  rw [expectedBasicGreedy_eq_taylorClosedForm n]
  dsimp [taylorClosedForm, taylorPartialSum, taylorTerm]
  split_ifs with hn <;> [subst hn; skip] <;> simp

/-! ### Exponential Tail Bound and Competitive Ratio -/

private lemma exp_neg_two_tail_bound {n : ℕ} (hn : 3 ≤ n) :
    |Real.exp (-2) - taylorPartialSum n| ≤ (2 : ℝ) ^ n / (Nat.factorial n : ℝ) * 2 := by
  have hnorm : ‖(-2 : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast; omega
  have hc := Complex.exp_bound' (x := (-2 : ℂ)) (n := n) hnorm
  have hcast : ((Real.exp (-2) - taylorPartialSum n : ℝ) : ℂ) =
      Complex.exp (-2 : ℂ) - ∑ m ∈ Finset.range n, (-2 : ℂ) ^ m / (m.factorial : ℂ) := by
    simp [taylorPartialSum, taylorTerm, Complex.ofReal_exp]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at hc; simpa using hc

private lemma two_pow_succ_div_factorial_le (n : ℕ) :
    (2 : ℝ) ^ (n + 1) / (Nat.factorial n : ℝ) ≤ 4 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hstep : (2 : ℝ) ^ (k + 2) / ((k + 1).factorial : ℝ) =
          (2 / (k + 1 : ℝ)) * ((2 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast
        have hk1nz : (k + 1 : ℝ) ≠ 0 := by positivity
        have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k); field_simp
      have hfac : 2 / (k + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact hstep ▸ (mul_le_mul hfac ih (by positivity) (by norm_num)).trans_eq (one_mul 4)

/-- Freedman–Shepp `O(1)` asymptotic error bound: there exists `C` such that for every `n`,
`|expectedBasicGreedy n - ((1 - Real.exp (-2)) / 2 * n)| ≤ C`. -/
theorem freedman_shepp_bound :
    ∃ C : ℝ, ∀ n : ℕ, |expectedBasicGreedy n - ((1 - Real.exp (-2)) / 2 * (n : ℝ))| ≤ C := by
  refine ⟨10, fun n ↦ ?_⟩
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | hge2
  · rw [show n = 0 by omega, expectedBasicGreedy_zero]; simp
  · rw [expectedBasicGreedy_one, abs_le]; constructor <;> linarith
  · rw [expectedBasicGreedy_eq_taylorClosedForm n]
    have hsplit : taylorClosedForm n - ((1 - Real.exp (-2)) / 2 * (n : ℝ)) =
        ((n + 1 : ℝ) / 2) * (Real.exp (-2) - taylorPartialSum (n + 1)) +
          (1 - Real.exp (-2)) / 2 - taylorPartialSum n := by dsimp [taylorClosedForm]; ring
    have htail1 : |((n + 1 : ℝ) / 2) * (Real.exp (-2) - taylorPartialSum (n + 1))| ≤ 4 := by
      have hb := exp_neg_two_tail_bound (n := n + 1) (by omega)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 2)]
      have hmul : ((n + 1 : ℝ) / 2) * ((2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * 2) =
          (2 : ℝ) ^ (n + 1) / (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast
        have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n); field_simp
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
        (hmul ▸ two_pow_succ_div_factorial_le n)
    have htail2 : |taylorPartialSum n| ≤ 5 := by
      rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
      · have ht2 : taylorPartialSum 2 = -1 := by
          simp [taylorPartialSum, taylorTerm, Finset.sum_range_succ, Nat.factorial]; norm_num
        rw [ht2]; norm_num
      · have hb := exp_neg_two_tail_bound (n := n) hn3
        have hbd := hb.trans ((by rw [div_mul_eq_mul_div, ← pow_succ] :
          (2 : ℝ) ^ n / (n.factorial : ℝ) * 2 = (2 : ℝ) ^ (n + 1) / (n.factorial : ℝ)) ▸
            two_pow_succ_div_factorial_le n)
        have htri : |taylorPartialSum n| ≤ |Real.exp (-2)| +
            |Real.exp (-2) - taylorPartialSum n| := by
          simpa using abs_sub (Real.exp (-2)) (Real.exp (-2) - taylorPartialSum n)
        rw [abs_of_pos hexp_pos] at htri; linarith
    have hconst : |(1 - Real.exp (-2)) / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have h1 := abs_sub (((n + 1 : ℝ) / 2) * (Real.exp (-2) - taylorPartialSum (n + 1)) +
      (1 - Real.exp (-2)) / 2) (taylorPartialSum n)
    have h2 := abs_add_le
      (((n + 1 : ℝ) / 2) * (Real.exp (-2) - taylorPartialSum (n + 1))) ((1 - Real.exp (-2)) / 2)
    rw [hsplit]; linarith

/-- Limiting expected density of basic greedy selections:
`expectedBasicGreedy n / n → (1 - Real.exp (-2)) / 2` as `n → ∞`. -/
theorem freedman_shepp_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ expectedBasicGreedy n / (n : ℝ))
      Filter.atTop (nhds ((1 - Real.exp (-2)) / 2)) := by
  obtain ⟨C, hC⟩ := freedman_shepp_bound
  have hzero : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hzero)
    (by simpa using tendsto_const_nhds.add hzero) ?_ ?_ <;>
  · rw [Filter.eventually_atTop]; refine ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb := abs_le.mp (hC n)
    first
    | (rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']; linarith)
    | (rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']; linarith)

/-- Theorem 1 (`arxivmain.tex:118-124`): the basic greedy algorithm without revoking has exact
random-order competitive ratio `1 - Real.exp (-2)`. -/
theorem basicGreedy_randomOrder_compRatio :
    HasRandomOrderCompRatio (expectedRandomOrderCard basicGreedyFinset) (1 - Real.exp (-2)) := by
  rw [hasRandomOrderCompRatio_def]
  obtain ⟨C, hC⟩ := freedman_shepp_bound
  have hpos : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  constructor
  · rw [hasRandomOrderCompRatioAtLeast_def]; refine ⟨C + (1 - Real.exp (-2)) / 2, fun n ↦ ?_⟩
    rw [expectedRandomOrderCard_basicGreedy, pathGraph_indepNum]
    have hle : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      linarith [show (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 by
        exact_mod_cast Nat.mul_div_le (n + 1) 2]
    have hmul : (1 - Real.exp (-2)) * (((n + 1) / 2 : ℕ) : ℝ) ≤
        (1 - Real.exp (-2)) / 2 * (n : ℝ) + (1 - Real.exp (-2)) / 2 :=
      (mul_le_mul_of_nonneg_left hle hpos.le).trans_eq (by ring)
    have hlo := (abs_le.mp (hC n)).1; linarith
  · intro ρ' hρ' hleast
    rw [hasRandomOrderCompRatioAtLeast_def] at hleast; obtain ⟨b, hb⟩ := hleast
    have hδ : 0 < (ρ' - (1 - Real.exp (-2))) / 2 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((C + b) / ((ρ' - (1 - Real.exp (-2))) / 2))
    have hopt : (N : ℝ) / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
      linarith
    have hlow := hb N; rw [expectedRandomOrderCard_basicGreedy, pathGraph_indepNum] at hlow
    have hhigh := (abs_le.mp (hC N)).2
    have hmul : (ρ' / 2) * (N : ℝ) ≤ ρ' * (((N + 1) / 2 : ℕ) : ℝ) :=
      (by ring : (ρ' / 2) * (N : ℝ) = ρ' * ((N : ℝ) / 2)).symm ▸
        mul_le_mul_of_nonneg_left hopt (by linarith)
    have hcontra : C + b < ((ρ' - (1 - Real.exp (-2))) / 2) * (N : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hN
    linarith

/-- Theorem 1 (`arxivmain.tex:118-124`) for any family of unit simple chains `l n : Fin n → ℝ`:
basic greedy achieves exact random-order competitive ratio `1 - Real.exp (-2)`. -/
theorem basicGreedy_randomOrder_compRatio_forall_chain
    (l : ∀ n : ℕ, Fin n → ℝ) (hl : ∀ n, IsSimpleChain (l n)) :
    HasRandomOrderCompRatio (fun n ↦ expectedChainCard basicGreedyFinset (l n))
      (1 - Real.exp (-2)) := by
  convert basicGreedy_randomOrder_compRatio using 1
  funext n; rw [expectedChainCard_basicGreedy (hl n), expectedRandomOrderCard_basicGreedy n]

/-- Theorem 1 (`arxivmain.tex:78`, `arxivmain.tex:118-124`), uniform version across all chain
lengths `n` and all simple chains `l : Fin n → ℝ`: a single additive constant `b` works
simultaneously for all `(n, l)`, and no strictly larger ratio `ρ' > 1 - Real.exp (-2)` admits
such a bound. -/
theorem basicGreedy_randomOrder_compRatio_uniform :
    (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
      expectedChainCard basicGreedyFinset l ≥
        (1 - Real.exp (-2)) * ((pathGraph n).indepNum : ℝ) - b) ∧
    ∀ ρ' : ℝ, 1 - Real.exp (-2) < ρ' →
      ¬ (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
        expectedChainCard basicGreedyFinset l ≥ ρ' * ((pathGraph n).indepNum : ℝ) - b) := by
  have hcanon := basicGreedy_randomOrder_compRatio
  rw [hasRandomOrderCompRatio_def] at hcanon
  obtain ⟨hlow_canon, hhigh_canon⟩ := hcanon
  rw [hasRandomOrderCompRatioAtLeast_def] at hlow_canon
  obtain ⟨b, hb⟩ := hlow_canon
  refine ⟨⟨b, fun n l hl ↦ ?_⟩, fun ρ' hρ' ⟨b', hb'⟩ ↦ hhigh_canon ρ' hρ' ?_⟩
  · rw [expectedChainCard_basicGreedy hl, ← expectedRandomOrderCard_basicGreedy n]
    exact hb n
  · rw [hasRandomOrderCompRatioAtLeast_def]
    refine ⟨b', fun n ↦ ?_⟩
    rw [expectedRandomOrderCard_basicGreedy n,
      ← expectedChainCard_basicGreedy (isSimpleChain_canonicalSimpleChain n)]
    exact hb' n (canonicalSimpleChain n) (isSimpleChain_canonicalSimpleChain n)

/-- On any unit-interval family `l : Fin n → ℝ` with distinct endpoints and no touching
intervals whose `SimpleGraph.unitIntervalGraph l` is isomorphic to `pathGraph n`, the expected
cardinality of `basicGreedyFinset` equals `expectedBasicGreedy n`. -/
theorem expectedChainCard_basicGreedy_of_unitIntervalGraph_iso_pathGraph {n : ℕ} {l : Fin n → ℝ}
    (hinj : Function.Injective l) (hnotouch : ∀ i j : Fin n, |l i - l j| ≠ 1)
    (hiso : Nonempty (unitIntervalGraph l ≃g pathGraph n)) :
    expectedChainCard basicGreedyFinset l = expectedBasicGreedy n := by
  obtain ⟨π, hπ⟩ := exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph hinj hnotouch hiso
  rw [← expectedChainCard_basicGreedy_comp_perm l π, expectedChainCard_basicGreedy hπ]

/-- Theorem 1 (`arxivmain.tex:118-124`) for the concrete online algorithm `basicGreedyOnlineAlg`:
its expected random-order selection size achieves exact competitive ratio `1 - Real.exp (-2)`. -/
theorem basicGreedyOnlineAlg_randomOrder_compRatio :
    HasRandomOrderCompRatio
      (fun n ↦ expectedOnlineChainCard basicGreedyOnlineAlg (canonicalSimpleChain n))
      (1 - Real.exp (-2)) := by
  convert basicGreedy_randomOrder_compRatio using 1
  funext n
  rw [expectedOnlineChainCard_basicGreedyOnlineAlg, expectedRandomOrderCard_def,
    expectedChainCard_def]

/-- Theorem 1 (`arxivmain.tex:78`, `arxivmain.tex:118-124`), uniform version for the concrete online
algorithm `basicGreedyOnlineAlg` across all chain lengths `n` and all simple chains
`l : Fin n → ℝ`. -/
theorem basicGreedyOnlineAlg_randomOrder_compRatio_uniform :
    (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
      expectedOnlineChainCard basicGreedyOnlineAlg l ≥
        (1 - Real.exp (-2)) * ((pathGraph n).indepNum : ℝ) - b) ∧
    ∀ ρ' : ℝ, 1 - Real.exp (-2) < ρ' →
      ¬ (∃ b : ℝ, ∀ (n : ℕ) (l : Fin n → ℝ), IsSimpleChain l →
        expectedOnlineChainCard basicGreedyOnlineAlg l ≥
          ρ' * ((pathGraph n).indepNum : ℝ) - b) := by
  simpa only [expectedOnlineChainCard_basicGreedyOnlineAlg] using
    basicGreedy_randomOrder_compRatio_uniform

end

end Papers.arxiv_2608_10376
