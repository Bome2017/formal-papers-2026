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

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2608_10376.RevToLReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_10376.Defs

/-!
# Last-Arrival Decomposition and Difference Recurrence for `RevtoL` (`arXiv:2608.10376`)

Last-arrival decomposition of `dLastCount n` (`d_n = ∑_{i=1}^n p_i`), small exact values for
`n = 1, 2, 3`, the partition identity `dLastCount_eq_partition`, and the difference recurrence
`formula_dn_difference` (`thm:formula_dn_difference`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `dLastCount_one`, `DTotal_one`, `dLastCount_two`, `DTotal_two`, `dLastCount_three`,
  `DTotal_three`: exact values of `d_n` and `D_n` for `n = 1, 2, 3`.
- `dLastCount_eq_partition`: partition formula
  `d_n = (n - 1)! + 2 * d_{n-1, n-2} + ∑_{j=2}^{n-3} d_{n-1, j}` for `n ≥ 4`.
- `formula_dn_difference`: difference recurrence
  `d_{n,n} - d_{n,n-1} = 2 * d_{n-1,n-2} - d_{n-1,n-1} - d_{n-1,n-3}` for `n ≥ 4`
  (`thm:formula_dn_difference`).

## Source correspondence

- `arxivmain.tex:171-185` (`tab:data`): `dLastCount_one`, `DTotal_one`, `dLastCount_two`,
  `DTotal_two`, `dLastCount_three`, `DTotal_three`.
- `arxivmain.tex:205-266` (`thm:formula_dn_difference`): `dLastCount_eq_partition`,
  `formula_dn_difference`.
-/

public section

namespace Papers.arxiv_2608_10376

/-! ### Decomposition by Last Arrival (`thm:formula_dn_difference`) -/

private noncomputable def lastArrFun (m : ℕ) (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.lastCases k (k.succAbove ∘ τ)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at hxy
        exact False.elim ((Fin.succAbove_ne k (τ j)) hxy.symm)
    | cast i =>
      induction y using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_castSucc, Function.comp_apply, Fin.lastCases_last] at hxy
        exact False.elim ((Fin.succAbove_ne k (τ i)) hxy)
      | cast j =>
        simp only [Fin.lastCases_castSucc, Function.comp_apply] at hxy
        rw [τ.injective (Fin.succAbove_right_injective hxy)]

private noncomputable def lastArrEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun ⟨k, τ⟩ ↦ lastArrFun m k τ) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
    rintro ⟨k₁, τ₁⟩ ⟨k₂, τ₂⟩ h
    have hk : k₁ = k₂ := by
      have hlast := congrArg (· (Fin.last m)) h
      simpa [lastArrFun, Equiv.ofBijective_apply] using hlast
    subst hk
    have hτ : τ₁ = τ₂ := by
      ext j
      have hj := congrArg (· j.castSucc) h
      change (lastArrFun m k₁ τ₁) j.castSucc = (lastArrFun m k₁ τ₂) j.castSucc at hj
      simp only [lastArrFun, Equiv.ofBijective_apply, Fin.lastCases_castSucc,
        Function.comp_apply] at hj
      exact congrArg Fin.val (Fin.succAbove_right_injective hj)
    simp [hτ]

@[simp]
private lemma lastArrEquiv_apply_last {m : ℕ} (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    lastArrEquiv m (k, τ) (Fin.last m) = k := by
  change (lastArrFun m k τ) (Fin.last m) = k
  simp [lastArrFun, Equiv.ofBijective_apply]

@[simp]
private lemma lastArrEquiv_apply_castSucc {m : ℕ} (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (t : Fin m) : lastArrEquiv m (k, τ) t.castSucc = k.succAbove (τ t) := by
  change (lastArrFun m k τ) t.castSucc = k.succAbove (τ t)
  simp [lastArrFun, Equiv.ofBijective_apply]

private lemma pathRevToLeftFinset_lastArrEquiv {m : ℕ} (k : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) :
    pathRevToLeftFinset (lastArrEquiv m (k, τ)) =
      pathRevToLeftStep (m + 1) (pathRevToLeftList (m + 1) (List.ofFn (k.succAbove ∘ τ))) k := by
  have hlist : List.ofFn (lastArrEquiv m (k, τ)) = List.ofFn (k.succAbove ∘ τ) ++ [k] := by
    have hof := List.ofFn_succ' (fun t : Fin (m + 1) ↦ lastArrEquiv m (k, τ) t)
    rw [List.concat_eq_append] at hof
    rw [hof]
    congr 1
    · congr 1; funext t; exact lastArrEquiv_apply_castSucc k τ t
    · rw [lastArrEquiv_apply_last]
  rw [pathRevToLeftFinset_def, pathRevToLeftList_def, hlist, List.foldl_append, List.foldl_cons,
    List.foldl_nil, pathRevToLeftList_def]

private noncomputable def pLastCount (m : ℕ) (k : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
    Fin.last m ∈ pathRevToLeftFinset (lastArrEquiv m (k, τ))).card

private lemma dLastCount_succ_eq_sum_pLastCount (m : ℕ) :
    dLastCount (m + 1) = ∑ k : Fin (m + 1), pLastCount m k := by
  rw [dLastCount_apply, dEntry_eq_card (by omega) le_rfl]
  have hmk : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [hmk]
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
      Fin.last m ∈ pathRevToLeftFinset σ).card =
      (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin m) ↦
        Fin.last m ∈ pathRevToLeftFinset (lastArrEquiv m x)).card := by
    refine Finset.card_bij (fun σ _ ↦ (lastArrEquiv m).symm σ) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ (lastArrEquiv m).symm.injective h) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa [(lastArrEquiv m).apply_symm_apply] using hσ
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨lastArrEquiv m x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
        (lastArrEquiv m).symm_apply_apply x⟩
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pLastCount, Finset.card_filter]

/-! ### Small Exact Values (`n = 1, 2`) -/

/-- Exact value `dLastCount 1 = 1`. -/
@[simp]
theorem dLastCount_one : dLastCount 1 = 1 := by
  rw [dLastCount_apply, dEntry_eq_card le_rfl le_rfl]
  have hmk : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
  have h : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦
      (0 : Fin 1) ∈ pathRevToLeftFinset σ) = Finset.univ := by
    ext σ; rw [Subsingleton.elim σ 1]
    simp [pathRevToLeftFinset_def, pathRevToLeftList_def, pathRevToLeftStep_def]
  rw [hmk, h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]

/-- Exact value `DTotal 1 = 1`. -/
@[simp]
theorem DTotal_one : DTotal 1 = 1 := by simp [DTotal_succ]

/-- Exact value `dLastCount 2 = 0`. -/
@[simp]
theorem dLastCount_two : dLastCount 2 = 0 := by
  rw [dLastCount_apply, dEntry_eq_card (by omega) le_rfl]
  have hmk : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
  rw [hmk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  have hlist : List.ofFn σ = [σ 0, σ 1] := List.ofFn_succ.trans (by simp [List.ofFn_succ])
  rw [pathRevToLeftFinset_def, pathRevToLeftList_def, hlist]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize σ 0 = a at hne ⊢; generalize σ 1 = b at hne ⊢
  fin_cases a <;> fin_cases b <;> simp_all [pathRevToLeftStep_def]

/-- Exact value `DTotal 2 = 2`. -/
@[simp]
theorem DTotal_two : DTotal 2 = 2 := by simp [DTotal_succ]

/-! ### Partition Cases and Difference Formula (`thm:formula_dn_difference`) -/

private lemma pLastCount_last {m : ℕ} (hm : 1 ≤ m) :
    pLastCount m (Fin.last m) = Nat.factorial m - dLastCount m := by
  rw [pLastCount]
  have heq : ∀ τ : Equiv.Perm (Fin m),
      (Fin.last m ∈ pathRevToLeftFinset (lastArrEquiv m (Fin.last m, τ))) ↔
        (⟨m - 1, by omega⟩ : Fin m) ∉ pathRevToLeftFinset τ := by
    intro τ
    rw [pathRevToLeftFinset_lastArrEquiv]
    have hmap : List.ofFn ((Fin.last m).succAbove ∘ τ) =
        (List.ofFn τ).map (Fin.castLE (Nat.le_succ m)) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
      exact List.map_congr_left fun t _ ↦ by rw [Function.comp_apply, Fin.succAbove_last]; rfl
    rw [hmap, pathRevToLeftList_map_castLE, pathRevToLeftStep_def]
    have hcond : (∃ j ∈ (pathRevToLeftList m (List.ofFn τ)).map (Fin.castLEEmb (Nat.le_succ m)),
        j.val + 1 = (Fin.last m).val) ↔ (⟨m - 1, by omega⟩ : Fin m) ∈ pathRevToLeftFinset τ := by
      simp only [Finset.mem_map, Fin.castLEEmb_apply, Fin.val_last, pathRevToLeftFinset_def]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyval⟩
        have hy_lt := y.isLt
        rw [Fin.val_castLE] at hyval
        have hy' : y = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
        rwa [← hy']
      · exact fun hy ↦
          ⟨Fin.castLE (Nat.le_succ m) ⟨m - 1, by omega⟩, ⟨_, hy, rfl⟩, by simp; omega⟩
    by_cases h1 : ∃ j ∈ (pathRevToLeftList m (List.ofFn τ)).map (Fin.castLEEmb (Nat.le_succ m)),
        j.val + 1 = (Fin.last m).val
    · have hnotin : Fin.last m ∉
          (pathRevToLeftList m (List.ofFn τ)).map (Fin.castLEEmb (Nat.le_succ m)) := by
        simp only [Finset.mem_map, Fin.castLEEmb_apply]
        rintro ⟨y, _, hy⟩
        have hy_lt := y.isLt
        have := congrArg Fin.val hy
        simp only [Fin.val_castLE, Fin.val_last] at this
        omega
      simp only [h1, ↓reduceIte, hcond.mp h1, not_true_eq_false, iff_false]
      exact hnotin
    · have hnot : (⟨m - 1, by omega⟩ : Fin m) ∉ pathRevToLeftFinset τ :=
        fun hc ↦ h1 (hcond.mpr hc)
      simp only [h1, ↓reduceIte, hnot, not_false_eq_true, Finset.mem_insert, true_or]
  have hfilt : (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
      Fin.last m ∈ pathRevToLeftFinset (lastArrEquiv m (Fin.last m, τ))) =
      Finset.univ.filter (fun τ : Equiv.Perm (Fin m) ↦
        (⟨m - 1, by omega⟩ : Fin m) ∉ pathRevToLeftFinset τ) := by ext τ; simp [heq τ]
  rw [hfilt]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
    (p := fun τ : Equiv.Perm (Fin m) ↦ (⟨m - 1, by omega⟩ : Fin m) ∈ pathRevToLeftFinset τ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [dLastCount_apply, dEntry_eq_card hm le_rfl]
  omega

private lemma mem_foldl_preserve {n : ℕ} (a : Fin n) :
    ∀ (π : List (Fin n)) (S : Finset (Fin n)),
      a ∈ S → (∀ x ∈ π, x ≠ a ∧ x.val + 1 ≠ a.val) → a ∈ π.foldl (pathRevToLeftStep n) S
  | [], _, haS, _ => haS
  | y :: ys, S, haS, hys => by
    rw [List.foldl_cons]
    have hy := hys y List.mem_cons_self
    have haS' : a ∈ pathRevToLeftStep n S y := by
      rw [pathRevToLeftStep_def]; split_ifs
      · exact haS
      · simp [Finset.mem_insert, Finset.mem_filter, haS, hy.1.symm, hy.2]
    exact mem_foldl_preserve a ys _ haS' fun x hx ↦ hys x (List.mem_cons_of_mem y hx)

private lemma mem_foldl_of_nodup_no_left {n : ℕ} (a : Fin n) :
    ∀ (π : List (Fin n)) (S : Finset (Fin n)),
      π.Nodup → a ∈ π → (∀ j ∈ S, j.val + 1 ≠ a.val) → (∀ x ∈ π, x.val + 1 ≠ a.val) →
      a ∈ π.foldl (pathRevToLeftStep n) S
  | [], _, _, ha, _, _ => by simp at ha
  | y :: ys, S, hnodup, ha, hS, hπ => by
    rw [List.foldl_cons]
    rcases List.nodup_cons.mp hnodup with ⟨hy_notin, hys_nodup⟩
    rcases List.mem_cons.mp ha with rfl | hays
    · have hno : ¬ ∃ j ∈ S, j.val + 1 = a.val := fun ⟨j, hj, hja⟩ ↦ hS j hj hja
      have haS' : a ∈ pathRevToLeftStep n S a := by
        rw [pathRevToLeftStep_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hno h)]
        exact Finset.mem_insert_self a _
      exact mem_foldl_preserve a ys _ haS' fun x hx ↦
        ⟨fun heq ↦ hy_notin (heq ▸ hx), hπ x (List.mem_cons_of_mem a hx)⟩
    · have hS' : ∀ j ∈ pathRevToLeftStep n S y, j.val + 1 ≠ a.val := by
        intro j hj; rw [pathRevToLeftStep_def] at hj; split_ifs at hj
        · exact hS j hj
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hπ j List.mem_cons_self
          · exact hS j (Finset.mem_filter.mp hj').1
      exact mem_foldl_of_nodup_no_left a ys _ hys_nodup hays hS' fun x hx ↦
        hπ x (List.mem_cons_of_mem y hx)

private lemma pLastCount_prev {m' : ℕ} :
    pLastCount (m' + 2) ⟨m' + 1, by omega⟩ = dEntry (m' + 2) (m' + 1) := by
  let k : Fin (m' + 3) := ⟨m' + 1, by omega⟩
  have hk_succAbove_last : k.succAbove (Fin.last (m' + 1)) = Fin.last (m' + 2) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (show k ≤ (Fin.last (m' + 1)).castSucc by
      change (m' + 1 : ℕ) ≤ m' + 1; omega)]
    exact Fin.ext (by simp)
  have heq_mem : ∀ τ : Equiv.Perm (Fin (m' + 2)),
      (Fin.last (m' + 2) ∈ pathRevToLeftFinset (lastArrEquiv (m' + 2) (k, τ))) ↔
        (⟨m', by omega⟩ : Fin (m' + 3)) ∈
          pathRevToLeftList (m' + 3) (List.ofFn (k.succAbove ∘ τ)) := by
    intro τ
    rw [pathRevToLeftFinset_lastArrEquiv]
    let π₀ := List.ofFn (k.succAbove ∘ τ)
    let S₀ := pathRevToLeftList (m' + 3) π₀
    have hnodup : π₀.Nodup :=
      List.nodup_ofFn.mpr (Fin.succAbove_right_injective.comp τ.injective)
    have hlast_in_pi : Fin.last (m' + 2) ∈ π₀ :=
      List.mem_ofFn.mpr ⟨τ.symm (Fin.last (m' + 1)), by
        simp only [Function.comp_apply, Equiv.apply_symm_apply, hk_succAbove_last]⟩
    have hno_left : ∀ x ∈ π₀, x.val + 1 ≠ (Fin.last (m' + 2)).val := by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨t, rfl⟩
      intro hval
      simp only [Function.comp_apply, Fin.val_last] at hval
      have hkt : (k.succAbove (τ t)).val = m' + 1 := by omega
      exact Fin.succAbove_ne k (τ t) (Fin.ext (by change _ = m' + 1; exact hkt))
    have hlast_in_S₀ : Fin.last (m' + 2) ∈ S₀ := by
      dsimp only [S₀]; rw [pathRevToLeftList_def]
      exact mem_foldl_of_nodup_no_left (Fin.last (m' + 2)) π₀ ∅ hnodup hlast_in_pi
        (by simp) hno_left
    have hcond : (∃ j ∈ S₀, j.val + 1 = k.val) ↔ (⟨m', by omega⟩ : Fin (m' + 3)) ∈ S₀ := by
      constructor
      · rintro ⟨j, hj, hjk⟩
        have hj' : j = ⟨m', by omega⟩ :=
          Fin.ext (by change j.val = m'; simp [k] at hjk; omega)
        rwa [← hj']
      · exact fun hj ↦ ⟨⟨m', by omega⟩, hj, by simp [k]⟩
    change Fin.last (m' + 2) ∈ pathRevToLeftStep (m' + 3) S₀ k ↔
      (⟨m', by omega⟩ : Fin (m' + 3)) ∈ S₀
    rw [pathRevToLeftStep_def]
    by_cases h1 : ∃ j ∈ S₀, j.val + 1 = k.val
    · simp only [h1, ↓reduceIte, hlast_in_S₀, hcond.mp h1]
    · have hnot : (⟨m', by omega⟩ : Fin (m' + 3)) ∉ S₀ := fun hc ↦ h1 (hcond.mpr hc)
      have hnot_last : Fin.last (m' + 2) ∉
          insert k (S₀.filter fun j ↦ j ≠ k ∧ k.val + 1 ≠ j.val) := by
        simp only [Finset.mem_insert, Finset.mem_filter]
        rintro (heq | ⟨_, _, hne⟩)
        · have := congrArg Fin.val heq; simp [k] at this
        · exact hne (by simp [k])
      simp only [h1, ↓reduceIte, hnot, hnot_last]
  have hcomp_eq : ∀ (p : Fin (m' + 2)) (ρ : Equiv.Perm (Fin (m' + 1))),
      k.succAbove ∘ (insertLastEquiv (m' + 1) (p, ρ)) =
        @Fin.insertNth (m' + 1) (fun _ ↦ Fin (m' + 3)) p (Fin.last (m' + 2))
          (Fin.castLE (by omega : m' + 1 ≤ m' + 3) ∘ ρ) := by
    intro p ρ; funext t
    by_cases ht : t = p
    · subst ht; simp [hk_succAbove_last]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
      simp only [Function.comp_apply, insertLastEquiv_apply_succAbove,
        Fin.insertNth_apply_succAbove]
      have hlt : (ρ s).castSucc.castSucc < k := by change (ρ s).val < m' + 1; exact (ρ s).isLt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  have hcast_ne : ∀ (ρ : Equiv.Perm (Fin (m' + 1))) (s : Fin (m' + 1)),
      (Fin.castLE (by omega : m' + 1 ≤ m' + 3) ∘ ρ) s ≠ Fin.last (m' + 2) := by
    intro ρ s heq
    have := congrArg Fin.val heq; have hs := (ρ s).isLt; simp at this; omega
  have hdrop : ∀ (p : Fin (m' + 2)) (ρ : Equiv.Perm (Fin (m' + 1))),
      (⟨m', by omega⟩ : Fin (m' + 3)) ∈
          pathRevToLeftList (m' + 3)
            (List.ofFn (k.succAbove ∘ insertLastEquiv (m' + 1) (p, ρ))) ↔
        (⟨m', by omega⟩ : Fin (m' + 1)) ∈ pathRevToLeftFinset ρ := by
    intro p ρ
    rw [hcomp_eq]
    have hcast :
        (⟨m', by omega⟩ : Fin (m' + 3)) = (⟨m', by omega⟩ : Fin (m' + 2)).castSucc := rfl
    rw [hcast, pathRevToLeftList_drop_last,
      filter_ofFn_insertNth p (Fin.last (m' + 2)) _ (hcast_ne ρ)]
    have hmap : List.ofFn (Fin.castLE (by omega : m' + 1 ≤ m' + 3) ∘ ρ) =
        (List.ofFn ρ).map (Fin.castLE (by omega : m' + 1 ≤ m' + 3)) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
    rw [hmap, pathRevToLeftList_map_castLE, pathRevToLeftFinset_def]
    simp only [Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun ⟨y, hy, hye⟩ ↦ by
        have hy' : y = ⟨m', by omega⟩ := Fin.ext (by simpa using congrArg Fin.val hye)
        rwa [← hy'],
      fun hy ↦ ⟨⟨m', by omega⟩, hy, rfl⟩⟩
  have hbij : pLastCount (m' + 2) k =
      (Finset.univ.filter fun x : Fin (m' + 2) × Equiv.Perm (Fin (m' + 1)) ↦
        (⟨m', by omega⟩ : Fin (m' + 1)) ∈ pathRevToLeftFinset x.2).card := by
    rw [pLastCount]
    refine Finset.card_bij (fun τ _ ↦ (insertLastEquiv (m' + 1)).symm τ)
      (fun τ hτ ↦ ?_) (fun _ _ _ _ h ↦ (insertLastEquiv (m' + 1)).symm.injective h)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [heq_mem] at hτ
      have hτeq := (insertLastEquiv (m' + 1)).apply_symm_apply τ
      rcases hpair : (insertLastEquiv (m' + 1)).symm τ with ⟨p, ρ⟩
      rw [hpair] at hτeq
      rw [← hτeq] at hτ
      exact (hdrop p ρ).mp hτ
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with ⟨p, ρ⟩
      exact ⟨insertLastEquiv (m' + 1) (p, ρ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq_mem _).mpr ((hdrop p ρ).mpr hx)⟩,
        (insertLastEquiv (m' + 1)).symm_apply_apply _⟩
  rw [hbij]
  have hS : (Finset.univ.filter fun x : Fin (m' + 2) × Equiv.Perm (Fin (m' + 1)) ↦
      (⟨m', by omega⟩ : Fin (m' + 1)) ∈ pathRevToLeftFinset x.2) =
      Finset.univ ×ˢ (Finset.univ.filter fun ρ : Equiv.Perm (Fin (m' + 1)) ↦
        (⟨m', by omega⟩ : Fin (m' + 1)) ∈ pathRevToLeftFinset ρ) := by ext ⟨p, ρ⟩; simp
  rw [hS, Finset.card_product, Finset.card_fin,
    one_step_reduction (by omega : 1 ≤ m' + 1) (by omega : m' + 1 ≤ m' + 2 - 1)]
  rw [show m' + 2 - 1 = m' + 1 by rfl, dEntry_eq_card (by omega : 1 ≤ m' + 1) le_rfl]; rfl

private lemma blockB_foldl_iff {m k : ℕ} (hk : k + 2 ≤ m + 1) :
    let r := m - k
    let shiftB : Fin r → Fin (m + 1) := fun z ↦ ⟨k + 1 + z.val, by omega⟩
    ∀ (π : List (Fin (m + 1))), (∀ x ∈ π, x.val ≠ k) → ∀ (πB : List (Fin r)),
      π.filter (fun x ↦ decide (k < x.val)) = πB.map shiftB →
      ∀ (S₁ : Finset (Fin (m + 1))) (S₂ : Finset (Fin r)),
        (⟨k, by omega⟩ : Fin (m + 1)) ∉ S₁ →
        (∀ z : Fin r, shiftB z ∈ S₁ ↔ z ∈ S₂) →
        ∀ z : Fin r,
          shiftB z ∈ π.foldl (pathRevToLeftStep (m + 1)) S₁ ↔
            z ∈ πB.foldl (pathRevToLeftStep r) S₂ := by
  intro r shiftB π
  induction π with
  | nil =>
    intro _ πB hfilt S₁ S₂ _ hrel z
    have hnil : πB = [] := by cases πB with | nil => rfl | cons w ws => simp at hfilt
    subst hnil; exact hrel z
  | cons x xs ih =>
    intro hπ πB hfilt S₁ S₂ hkS₁ hrel z
    have hxne : x.val ≠ k := hπ x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y.val ≠ k := fun y hy ↦ hπ y (List.mem_cons_of_mem x hy)
    rw [List.foldl_cons]
    have hk_not : (⟨k, by omega⟩ : Fin (m + 1)) ∉ pathRevToLeftStep (m + 1) S₁ x := by
      rw [pathRevToLeftStep_def]; split_ifs
      · exact hkS₁
      · simp only [Finset.mem_insert, Finset.mem_filter]
        rintro (heq | ⟨h1, _⟩) <;> [exact hxne (congrArg Fin.val heq).symm; exact hkS₁ h1]
    by_cases hkx : k < x.val
    · have hfilt' : x :: xs.filter (fun y ↦ decide (k < y.val)) = πB.map shiftB := by
        simpa [List.filter_cons, hkx] using hfilt
      cases πB with
      | nil => simp at hfilt'
      | cons w ys =>
        simp only [List.map_cons, List.cons.injEq] at hfilt'
        rcases hfilt' with ⟨hwx, hys⟩
        rw [List.foldl_cons]
        have hshift_eq : ∀ a b : Fin r, shiftB a = shiftB b ↔ a = b := fun a b ↦
          ⟨fun hab ↦ Fin.ext (by have := congrArg Fin.val hab; simp [shiftB] at this; omega),
           congrArg shiftB⟩
        have hcond : (∃ j ∈ S₁, j.val + 1 = x.val) ↔ (∃ u ∈ S₂, u.val + 1 = w.val) := by
          constructor
          · rintro ⟨j, hjS₁, hjx⟩
            have hj_ge : k ≤ j.val := by
              have := congrArg Fin.val hwx; simp [shiftB] at this; omega
            have hj_ne : j.val ≠ k := fun hjk ↦ by
              have hj' : j = ⟨k, by omega⟩ := Fin.ext hjk
              exact hkS₁ (hj' ▸ hjS₁)
            have hj_gt : k < j.val := lt_of_le_of_ne hj_ge hj_ne.symm
            let u : Fin r := ⟨j.val - (k + 1), by omega⟩
            have hu : shiftB u = j := Fin.ext (by simp [shiftB, u]; omega)
            refine ⟨u, (hrel u).mp (hu ▸ hjS₁), ?_⟩
            have := congrArg Fin.val hwx; simp [shiftB, u] at this ⊢; omega
          · rintro ⟨u, huS₂, huw⟩
            refine ⟨shiftB u, (hrel u).mpr huS₂, ?_⟩
            have := congrArg Fin.val hwx; simp [shiftB] at this ⊢; omega
        have hrel' : ∀ u : Fin r, shiftB u ∈ pathRevToLeftStep (m + 1) S₁ x ↔
            u ∈ pathRevToLeftStep r S₂ w := by
          intro u
          rw [pathRevToLeftStep_def, pathRevToLeftStep_def]
          by_cases h1 : ∃ j ∈ S₁, j.val + 1 = x.val
          · simp only [h1, hcond.mp h1, ↓reduceIte, hrel u]
          · have h2 : ¬ ∃ j ∈ S₂, j.val + 1 = w.val := fun hc ↦ h1 (hcond.mpr hc)
            simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
            have hval_eq : (shiftB w).val + 1 ≠ (shiftB u).val ↔ w.val + 1 ≠ u.val := by
              simp [shiftB]; omega
            rw [hwx]
            simp only [ne_eq, hshift_eq, hrel u, hval_eq]
        exact ih hxs ys hys _ _ hk_not hrel' z
    · have hxk : x.val < k := by omega
      have hfilt' : xs.filter (fun y ↦ decide (k < y.val)) = πB.map shiftB := by
        simpa [List.filter_cons, hkx] using hfilt
      have hrel' : ∀ u : Fin r, shiftB u ∈ pathRevToLeftStep (m + 1) S₁ x ↔ u ∈ S₂ := by
        intro u
        rw [pathRevToLeftStep_def, ← hrel u]
        split_ifs
        · rfl
        · have hne1 : shiftB u ≠ x := fun heq ↦ by
            have := congrArg Fin.val heq; simp [shiftB] at this; omega
          have hne2 : x.val + 1 ≠ (shiftB u).val := by simp [shiftB]; omega
          simp [Finset.mem_insert, Finset.mem_filter, hne1, hne2]
      exact ih hxs πB hfilt' _ S₂ hk_not hrel' z

private lemma strictMono_perm_eq_id {r : ℕ} (g : Equiv.Perm (Fin r)) (hg : StrictMono g) :
    g = 1 := by
  have hle : ∀ (f : Fin r → Fin r), StrictMono f → ∀ z : Fin r, z ≤ f z := by
    intro f hf z
    obtain ⟨n, hn⟩ := z
    induction n with
    | zero => exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    | succ n ih =>
      have hlt : (⟨n, by omega⟩ : Fin r) < ⟨n + 1, hn⟩ := Fin.lt_def.mpr (by simp)
      have h1 := ih (by omega)
      have h2 := hf hlt
      have h3 : (f ⟨n, by omega⟩).val < (f ⟨n + 1, hn⟩).val := h2
      have h4 : n ≤ (f ⟨n, by omega⟩).val := h1
      exact Fin.le_iff_val_le_val.mpr (by simp; omega)
  have hginv : StrictMono g.symm := by
    intro a b hab
    by_contra hnot
    have hge := hg.monotone (le_of_not_gt hnot)
    simp only [Equiv.apply_symm_apply] at hge
    exact absurd hab (not_lt_of_ge hge)
  ext z
  simp only [Equiv.Perm.coe_one, id_eq]
  exact le_antisymm ((hle g.symm hginv (g z)).trans_eq (by simp)) (hle g hg z)

private lemma pLastCount_low {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 2) :
    pLastCount m ⟨k, by omega⟩ = dEntry m (m - k) := by
  let kFin : Fin (m + 1) := ⟨k, by omega⟩
  let r := m - k
  have hr : 2 ≤ r := by omega
  let shiftB : Fin r → Fin (m + 1) := fun z ↦ ⟨k + 1 + z.val, by omega⟩
  let shiftM : Fin r ≃ {x : Fin m // k ≤ x.val} :=
    { toFun := fun z ↦ ⟨⟨k + z.val, by omega⟩, by simp⟩
      invFun := fun x ↦ ⟨x.1.val - k, by have := x.2; omega⟩
      left_inv := fun z ↦ Fin.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by have := x.2; simp; omega)) }
  let R := {τ₀ : Equiv.Perm (Fin m) //
    ∀ t₁ t₂ : Fin m, t₁ < t₂ → k ≤ (τ₀ t₁).val → k ≤ (τ₀ t₂).val → τ₀ t₁ < τ₀ t₂}
  have hBcard : ∀ τ : Equiv.Perm (Fin m),
      (Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ t).val)).card = r := by
    intro τ
    rw [← Fintype.card_fin r, ← Finset.card_univ]
    refine Finset.card_bij (fun t _ ↦ (⟨(τ t).val - k, by omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_) (fun z _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact τ.injective (Fin.ext (by have := congrArg Fin.val hab; simp at this; omega))
    · exact ⟨τ.symm (shiftM z).1, by simp [shiftM], by simp [shiftM]⟩
  let toFun : R × Equiv.Perm (Fin r) → Equiv.Perm (Fin m) :=
    fun ⟨τ₀, ρ⟩ ↦ Equiv.Perm.ofSubtype (shiftM.permCongr ρ) * τ₀.1
  let invFun : Equiv.Perm (Fin m) → R × Equiv.Perm (Fin r) := fun τ ↦
    let B := Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ t).val)
    let e : Fin r ≃o B := B.orderIsoOfFin (hBcard τ)
    let ρ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective (fun z ↦ shiftM.symm ⟨τ (e z).1, (Finset.mem_filter.mp (e z).2).2⟩) <| by
        rw [Nat.bijective_iff_injective_and_card]
        refine ⟨fun a b hab ↦ ?_, rfl⟩
        exact e.injective (Subtype.ext (τ.injective
          (congrArg Subtype.val (shiftM.symm.injective hab))))
    let τ₀ : Equiv.Perm (Fin m) := (Equiv.Perm.ofSubtype (shiftM.permCongr ρ))⁻¹ * τ
    have hτ₀ : ∀ t₁ t₂ : Fin m, t₁ < t₂ → k ≤ (τ₀ t₁).val → k ≤ (τ₀ t₂).val → τ₀ t₁ < τ₀ t₂ := by
      intro t₁ t₂ ht h1 h2
      have hk1 : k ≤ (τ t₁).val := by
        simpa [τ₀, map_inv] using (Equiv.Perm.ofSubtype_apply_mem_iff_mem
          (p := fun x : Fin m ↦ k ≤ x.val) (shiftM.permCongr ρ)⁻¹ (τ t₁)).mp h1
      have hk2 : k ≤ (τ t₂).val := by
        simpa [τ₀, map_inv] using (Equiv.Perm.ofSubtype_apply_mem_iff_mem
          (p := fun x : Fin m ↦ k ≤ x.val) (shiftM.permCongr ρ)⁻¹ (τ t₂)).mp h2
      let b₁ : B := ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
      let b₂ : B := ⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩⟩
      have hzlt : e.symm b₁ < e.symm b₂ := by rw [← e.lt_iff_lt]; simpa [b₁, b₂] using ht
      have hval : ∀ z : Fin r, τ₀ (e z).1 = (shiftM z).1 := by
        intro z
        have hρz : (shiftM (ρ z)).1 = τ (e z).1 := by
          have hrz : ρ z = shiftM.symm ⟨τ (e z).1, (Finset.mem_filter.mp (e z).2).2⟩ := rfl
          simpa using congrArg Subtype.val (congrArg shiftM hrz)
        have hsub := Equiv.Perm.ofSubtype_apply_of_mem
          (shiftM.permCongr ρ)⁻¹ (shiftM (ρ z)).2
        have hinv : (shiftM.permCongr ρ)⁻¹ (shiftM (ρ z)) = shiftM z :=
          (shiftM.permCongr ρ).symm_apply_eq.mpr (by simp [Equiv.permCongr_apply])
        simp only [τ₀, Equiv.Perm.mul_apply, ← hρz, ← map_inv, hsub, hinv]
      have h1' : τ₀ t₁ = (shiftM (e.symm b₁)).1 := by simpa [b₁] using hval (e.symm b₁)
      have h2' : τ₀ t₂ = (shiftM (e.symm b₂)).1 := by simpa [b₂] using hval (e.symm b₂)
      rw [h1', h2']
      simp only [shiftM, Equiv.coe_fn_mk, Fin.mk_lt_mk]
      exact Nat.add_lt_add_left hzlt k
    (⟨τ₀, hτ₀⟩, ρ)
  have hτ₀_val_of_R : ∀ (τ₀ : Equiv.Perm (Fin m))
      (hτ₀ : ∀ t₁ t₂ : Fin m, t₁ < t₂ → k ≤ (τ₀ t₁).val → k ≤ (τ₀ t₂).val → τ₀ t₁ < τ₀ t₂)
      (z : Fin r),
      τ₀ ((Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ₀ t).val)).orderIsoOfFin (hBcard τ₀) z).1 =
        (shiftM z).1 := by
    intro τ₀ hτ₀ z
    let B := Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ₀ t).val)
    let e : Fin r ≃o B := B.orderIsoOfFin (hBcard τ₀)
    let g : Equiv.Perm (Fin r) :=
      Equiv.ofBijective (fun w ↦ shiftM.symm ⟨τ₀ (e w).1, (Finset.mem_filter.mp (e w).2).2⟩) <| by
        rw [Nat.bijective_iff_injective_and_card]
        refine ⟨fun a b hab ↦ ?_, rfl⟩
        exact e.injective (Subtype.ext (τ₀.injective
          (congrArg Subtype.val (shiftM.symm.injective hab))))
    have hg_mono : StrictMono g := by
      intro a b hab
      have ha := (Finset.mem_filter.mp (e a).2).2
      have hb := (Finset.mem_filter.mp (e b).2).2
      have hlt : (τ₀ (e a).1).val < (τ₀ (e b).1).val :=
        hτ₀ (e a).1 (e b).1 (e.strictMono hab) ha hb
      change (shiftM.symm ⟨τ₀ (e a).1, ha⟩).val < (shiftM.symm ⟨τ₀ (e b).1, hb⟩).val
      change (τ₀ (e a).1).val - k < (τ₀ (e b).1).val - k
      omega
    have hz : shiftM.symm ⟨τ₀ (e z).1, (Finset.mem_filter.mp (e z).2).2⟩ = z :=
      congrArg (· z) (strictMono_perm_eq_id g hg_mono)
    change τ₀ (e z).1 = (shiftM z).1
    simpa using congrArg Subtype.val (congrArg shiftM hz)
  let hsplit : R × Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin m) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        rintro ⟨⟨τ₀, hτ₀⟩, ρ⟩
        let τ := toFun (⟨τ₀, hτ₀⟩, ρ)
        have hB : Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ t).val) =
            Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ₀ t).val) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [τ, toFun]; rw [Equiv.Perm.mul_apply]
          exact Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun x : Fin m ↦ k ≤ x.val)
            (shiftM.permCongr ρ) (τ₀ t)
        let B₀ := Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ₀ t).val)
        let B₁ := Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ t).val)
        have he_eq : ∀ z : Fin r,
            (B₁.orderIsoOfFin (hBcard τ) z).1 = (B₀.orderIsoOfFin (hBcard τ₀) z).1 := by
          intro z
          have hmem : ∀ w : Fin r, B₀.orderEmbOfFin (hBcard τ₀) w ∈ B₁ := fun w ↦ by
            dsimp only [B₁]; rw [hB]; exact B₀.orderEmbOfFin_mem (hBcard τ₀) w
          have hemb := Finset.orderEmbOfFin_unique (hBcard τ) hmem
            (B₀.orderEmbOfFin (hBcard τ₀)).strictMono
          change B₁.orderEmbOfFin (hBcard τ) z = B₀.orderEmbOfFin (hBcard τ₀) z
          rw [hemb]
        have hρ_eq : (invFun τ).2 = ρ := by
          ext z
          change (shiftM.symm ⟨τ (B₁.orderIsoOfFin (hBcard τ) z).1, _⟩).val = (ρ z).val
          have hτ_val : τ (B₁.orderIsoOfFin (hBcard τ) z).1 = (shiftM (ρ z)).1 := by
            rw [he_eq z]
            change (Equiv.Perm.ofSubtype (shiftM.permCongr ρ))
              (τ₀ (B₀.orderIsoOfFin (hBcard τ₀) z).1) = (shiftM (ρ z)).1
            have hof := Equiv.Perm.ofSubtype_apply_of_mem (shiftM.permCongr ρ) (shiftM z).2
            rw [hτ₀_val_of_R τ₀ hτ₀ z, hof]
            simp [Equiv.permCongr_apply]
          have hsub : (⟨τ (B₁.orderIsoOfFin (hBcard τ) z).1,
              (Finset.mem_filter.mp (B₁.orderIsoOfFin (hBcard τ) z).2).2⟩ :
                {x : Fin m // k ≤ x.val}) = shiftM (ρ z) := Subtype.ext hτ_val
          rw [hsub, shiftM.symm_apply_apply]
        have hτ₀_eq : (invFun τ).1.1 = τ₀ := by
          change (Equiv.Perm.ofSubtype (shiftM.permCongr (invFun τ).2))⁻¹ * τ = τ₀
          rw [hρ_eq]; simp [τ, toFun]
        exact Prod.ext (Subtype.ext hτ₀_eq) hρ_eq
      right_inv := fun τ ↦ by simp [toFun, invFun] }
  have hstep_mem : ∀ (τ₀ : R) (ρ : Equiv.Perm (Fin r)),
      (Fin.last m ∈ pathRevToLeftFinset (lastArrEquiv m (kFin, toFun (τ₀, ρ)))) ↔
        (⟨r - 1, by omega⟩ : Fin r) ∈ pathRevToLeftFinset ρ := by
    rintro ⟨τ₀, hτ₀⟩ ρ
    let τ := toFun (⟨τ₀, hτ₀⟩, ρ)
    rw [pathRevToLeftFinset_lastArrEquiv]
    have hnot_last : kFin ≠ Fin.last m := fun heq ↦ by
      have := congrArg Fin.val heq; simp [kFin] at this; omega
    have hnot_prev : kFin.val + 1 ≠ m := by simp [kFin]; omega
    have hlast_step :
        Fin.last m ∈ pathRevToLeftStep (m + 1)
          (pathRevToLeftList (m + 1) (List.ofFn (kFin.succAbove ∘ τ))) kFin ↔
        Fin.last m ∈ pathRevToLeftList (m + 1) (List.ofFn (kFin.succAbove ∘ τ)) := by
      rw [pathRevToLeftStep_def]; split_ifs
      · rfl
      · simp [Finset.mem_insert, Finset.mem_filter, hnot_last.symm, hnot_prev]
    rw [hlast_step]
    have hk_succAbove_gt : ∀ x : Fin m, k < (kFin.succAbove x).val ↔ k ≤ x.val := by
      intro x
      by_cases hx : x.castSucc < kFin
      · have : x.val < k := hx
        rw [Fin.succAbove_of_castSucc_lt _ _ hx]; simp only [Fin.val_castSucc]; omega
      · have hle : kFin ≤ x.castSucc := le_of_not_gt hx
        have : k ≤ x.val := hle
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp only [Fin.val_succ]; omega
    have hk_succAbove_shiftM : ∀ u : Fin r, kFin.succAbove (shiftM u).1 = shiftB u := by
      intro u
      rw [Fin.succAbove_of_le_castSucc _ _ (show kFin ≤ (shiftM u).1.castSucc by
        change k ≤ k + u.val; omega)]
      exact Fin.ext (by simp [shiftM, shiftB]; omega)
    let B₀ := Finset.univ.filter (fun t : Fin m ↦ k ≤ (τ₀ t).val)
    let e₀ : Fin r ≃o B₀ := B₀.orderIsoOfFin (hBcard τ₀)
    have hfilt_eq : (List.ofFn (kFin.succAbove ∘ τ)).filter (fun x ↦ decide (k < x.val)) =
        (List.ofFn ρ).map shiftB := by
      rw [List.ofFn_eq_map, List.filter_map]
      have hpred : (fun x ↦ decide (k < x.val)) ∘ (kFin.succAbove ∘ τ) =
          (fun t : Fin m ↦ decide (k ≤ (τ₀ t).val)) := by
        funext t
        simp only [Function.comp_apply, hk_succAbove_gt]
        have hmem := Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun x : Fin m ↦ k ≤ x.val)
          (shiftM.permCongr ρ) (τ₀ t)
        change decide (k ≤ ((Equiv.Perm.ofSubtype (shiftM.permCongr ρ)) (τ₀ t)).val) =
          decide (k ≤ (τ₀ t).val)
        simp [hmem]
      rw [hpred]
      have hl_sort : (List.finRange m).filter (fun t : Fin m ↦ decide (k ≤ (τ₀ t).val)) =
          B₀.sort := by
        have hnodup :
            ((List.finRange m).filter (fun t : Fin m ↦ decide (k ≤ (τ₀ t).val))).Nodup :=
          (List.nodup_finRange m).filter _
        have hpw :
            ((List.finRange m).filter (fun t : Fin m ↦ decide (k ≤ (τ₀ t).val))).Pairwise
              (· ≤ ·) := (List.pairwise_lt_finRange m).imp le_of_lt |>.filter _
        have hto : ((List.finRange m).filter (fun t : Fin m ↦ decide (k ≤ (τ₀ t).val))).toFinset =
            B₀ := by ext t; simp [B₀]
        rw [← hto]; exact ((List.toFinset_sort (· ≤ ·) hnodup).mpr hpw).symm
      rw [hl_sort, ← Finset.listMap_orderEmbOfFin_finRange B₀ (hBcard τ₀), List.map_map,
        List.ofFn_eq_map, List.map_map]
      refine List.map_congr_left fun z _ ↦ ?_
      change kFin.succAbove ((Equiv.Perm.ofSubtype (shiftM.permCongr ρ)) (τ₀ (e₀ z).1)) =
        shiftB (ρ z)
      have hof := Equiv.Perm.ofSubtype_apply_of_mem (shiftM.permCongr ρ) (shiftM z).2
      rw [hτ₀_val_of_R τ₀ hτ₀ z, hof]
      simp only [Equiv.permCongr_apply, Subtype.coe_eta, Equiv.symm_apply_apply,
        hk_succAbove_shiftM]
    have hpi_ne : ∀ x ∈ List.ofFn (kFin.succAbove ∘ τ), x.val ≠ k := by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨t, rfl⟩
      exact fun heq ↦ Fin.succAbove_ne kFin (τ t) (Fin.ext heq)
    have hdec := blockB_foldl_iff (m := m) (k := k) (by omega)
      (List.ofFn (kFin.succAbove ∘ τ)) hpi_ne (List.ofFn ρ) hfilt_eq ∅ ∅
      (Finset.notMem_empty _) (fun _ ↦ by simp) ⟨r - 1, by omega⟩
    have hlast_shift : (⟨k + 1 + (r - 1), by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp; omega)
    simpa [pathRevToLeftList_def, pathRevToLeftFinset_def, hlast_shift] using hdec
  have hcount : pLastCount m kFin = Fintype.card R * dLastCount r := by
    rw [pLastCount]
    let S : Finset (R × Equiv.Perm (Fin r)) :=
      Finset.univ.filter fun x ↦ (⟨r - 1, by omega⟩ : Fin r) ∈ pathRevToLeftFinset x.2
    have hcard : (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
        Fin.last m ∈ pathRevToLeftFinset (lastArrEquiv m (kFin, τ))).card = S.card := by
      refine Finset.card_bij (fun τ _ ↦ hsplit.symm τ) (fun τ hτ ↦ ?_)
        (fun _ _ _ _ h ↦ hsplit.symm.injective h) (fun x hx ↦ ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        have heq : toFun (hsplit.symm τ) = τ := hsplit.apply_symm_apply τ
        rcases hpair : hsplit.symm τ with ⟨τ₀, ρ⟩
        rw [hpair] at heq
        exact (hstep_mem τ₀ ρ).mp (heq ▸ hτ)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases x with ⟨τ₀, ρ⟩
        exact ⟨hsplit (τ₀, ρ),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstep_mem τ₀ ρ).mpr hx⟩,
          hsplit.symm_apply_apply (τ₀, ρ)⟩
    rw [hcard]
    have hS : S = Finset.univ ×ˢ (Finset.univ.filter fun ρ : Equiv.Perm (Fin r) ↦
        (⟨r - 1, by omega⟩ : Fin r) ∈ pathRevToLeftFinset ρ) := by ext ⟨τ₀, ρ⟩; simp [S]
    rw [hS, Finset.card_product, Finset.card_univ, dLastCount_apply,
      dEntry_eq_card (by omega) le_rfl]
  have hRcard : Fintype.card R = m.descFactorial k := by
    have hprod := Fintype.card_congr hsplit
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin] at hprod
    exact Nat.mul_right_cancel (Nat.factorial_pos r)
      (hprod.trans (by rw [mul_comm, Nat.factorial_mul_descFactorial (show k ≤ m by omega)]))
  rw [hcount, hRcard, one_step_reduction_descFactorial (show 1 ≤ r by omega) (show r ≤ m by omega),
    show m - r = k by omega]

/-- Partition formula for `dLastCount n` (`n ≥ 4`):
`d_n = (n - 1)! + 2 * d_{n-1, n-2} + ∑_{j=2}^{n-3} d_{n-1, j}`. -/
theorem dLastCount_eq_partition (n : ℕ) (hn : 4 ≤ n) :
    dLastCount n = Nat.factorial (n - 1) + 2 * dEntry (n - 1) (n - 2) +
      ∑ j ∈ Finset.Icc 2 (n - 3), dEntry (n - 1) j := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n - 4, by omega⟩
  rw [show q + 4 - 1 = q + 3 by omega, show q + 4 - 2 = q + 2 by omega,
    show q + 4 - 3 = q + 1 by omega]
  rw [dLastCount_succ_eq_sum_pLastCount, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hlast : pLastCount (q + 3) (Fin.last (q + 3)) =
      Nat.factorial (q + 3) - dLastCount (q + 3) := pLastCount_last (by omega)
  have hprev : pLastCount (q + 3) (Fin.last (q + 2)).castSucc = dEntry (q + 3) (q + 2) := by
    have heq : (Fin.last (q + 2)).castSucc = (⟨q + 2, by omega⟩ : Fin (q + 4)) := Fin.ext (by simp)
    rw [heq]; exact pLastCount_prev (m' := q + 1)
  have h0 : pLastCount (q + 3) (0 : Fin (q + 2)).castSucc.castSucc = dLastCount (q + 3) := by
    have heq : (0 : Fin (q + 2)).castSucc.castSucc = (⟨0, by omega⟩ : Fin (q + 4)) :=
      Fin.ext (by simp)
    rw [heq, pLastCount_low (by omega) 0 (by omega), Nat.sub_zero, dLastCount_apply]
  have h1 : pLastCount (q + 3) (0 : Fin (q + 1)).succ.castSucc.castSucc =
      dEntry (q + 3) (q + 2) := by
    have heq : (0 : Fin (q + 1)).succ.castSucc.castSucc = (⟨1, by omega⟩ : Fin (q + 4)) :=
      Fin.ext (by simp)
    rw [heq, pLastCount_low (by omega) 1 (by omega), show q + 3 - 1 = q + 2 by omega]
  have hmid : (∑ t : Fin q, pLastCount (q + 3) t.succ.succ.castSucc.castSucc) =
      ∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 3) j := by
    have hterm : ∀ t : Fin q,
        pLastCount (q + 3) t.succ.succ.castSucc.castSucc = dEntry (q + 3) (q + 1 - t.val) := by
      intro t
      have heq : t.succ.succ.castSucc.castSucc = (⟨t.val + 2, by omega⟩ : Fin (q + 4)) :=
        Fin.ext (by simp)
      rw [heq, pLastCount_low (by omega) (t.val + 2) (by omega)]
      congr 1; omega
    simp_rw [hterm]
    refine Finset.sum_bij (fun t _ ↦ q + 1 - t.val) (fun t _ ↦ ?_) (fun a _ b _ hab ↦ ?_)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Icc]; have := t.isLt; omega
    · exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · simp only [Finset.mem_Icc] at hj
      exact ⟨⟨q + 1 - j, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  rw [hlast, hprev, h0, h1, hmid]
  have hle := dLastCount_le_factorial (q + 3)
  omega

/-- Exact value `dLastCount 3 = 4`. -/
@[simp]
theorem dLastCount_three : dLastCount 3 = 4 := by
  rw [dLastCount_succ_eq_sum_pLastCount, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  have h0 : pLastCount 2 (Fin.last 0).castSucc.castSucc = 0 := by
    rw [show (Fin.last 0).castSucc.castSucc = (⟨0, by omega⟩ : Fin 3) from rfl,
      pLastCount_low (by omega) 0 (by omega)]
    simp [← dLastCount_apply]
  have h1 : pLastCount 2 (Fin.last 1).castSucc = 2 := by
    rw [show (Fin.last 1).castSucc = (⟨0 + 1, by omega⟩ : Fin 3) from rfl,
      pLastCount_prev (m' := 0), one_step_reduction le_rfl (by omega)]
    simp [← dLastCount_apply]
  have h2 : pLastCount 2 (Fin.last 2) = 2 := by
    rw [pLastCount_last (by omega)]; simp
  rw [h0, h1, h2]; simp

/-- Exact value `DTotal 3 = 10`. -/
@[simp]
theorem DTotal_three : DTotal 3 = 10 := by simp [DTotal_succ]

/-- Difference recurrence for `d_n` (`thm:formula_dn_difference`): for `n ≥ 4`,
`(dEntry n n : ℤ) - dEntry n (n - 1) =
2 * dEntry (n - 1) (n - 2) - dEntry (n - 1) (n - 1) - dEntry (n - 1) (n - 3)`. -/
theorem formula_dn_difference :
    ∀ n ≥ 4, (dEntry n n : ℤ) - dEntry n (n - 1) =
      2 * (dEntry (n - 1) (n - 2) : ℤ) - dEntry (n - 1) (n - 1) - dEntry (n - 1) (n - 3) := by
  intro n hn
  rcases (by omega : n = 4 ∨ 5 ≤ n) with rfl | hn5
  · have hd4 : dEntry 4 4 = 6 := by
      rw [← dLastCount_apply, dLastCount_eq_partition 4 le_rfl]
      have h32 : dEntry 3 2 = 0 := by
        rw [one_step_reduction (by omega) (by omega), ← dLastCount_apply]; simp
      simp [h32, Nat.factorial_succ]
    have hd43 : dEntry 4 3 = 16 := by
      rw [one_step_reduction (by omega) (by omega), ← dLastCount_apply]; simp
    have hd32 : dEntry 3 2 = 0 := by
      rw [one_step_reduction (by omega) (by omega), ← dLastCount_apply]; simp
    have hd33 : dEntry 3 3 = 4 := by rw [← dLastCount_apply]; simp
    have hd31 : dEntry 3 1 = 6 := by
      rw [one_step_reduction (by omega) (by omega), one_step_reduction (by omega) (by omega),
        ← dLastCount_apply]; simp
    norm_num [hd4, hd43, hd32, hd33, hd31]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 5 := ⟨n - 5, by omega⟩
    have hp1 := dLastCount_eq_partition (q + 5) (by omega)
    have hp2 := dLastCount_eq_partition (q + 4) (by omega)
    rw [show q + 5 - 1 = q + 4 by omega, show q + 5 - 2 = q + 3 by omega,
      show q + 5 - 3 = q + 2 by omega, dLastCount_apply] at hp1
    rw [show q + 4 - 1 = q + 3 by omega, show q + 4 - 2 = q + 2 by omega,
      show q + 4 - 3 = q + 1 by omega, dLastCount_apply] at hp2
    have hred_n : dEntry (q + 5) (q + 4) = (q + 5) * dEntry (q + 4) (q + 4) :=
      one_step_reduction (by omega) (by omega)
    have hred_prev : dEntry (q + 4) (q + 2) = (q + 4) * dEntry (q + 3) (q + 2) :=
      one_step_reduction (by omega) (by omega)
    have hsum_red : (∑ j ∈ Finset.Icc 2 (q + 1), (q + 4) * dEntry (q + 3) j) =
        ∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 4) j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact (one_step_reduction (by have := (Finset.mem_Icc.mp hj).1; omega)
        (by have := (Finset.mem_Icc.mp hj).2; omega)).symm
    have hsum_top : (∑ j ∈ Finset.Icc 2 (q + 2), dEntry (q + 4) j) =
        (∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 4) j) + dEntry (q + 4) (q + 2) := by
      simpa using Finset.sum_Icc_succ_top (by omega : 2 ≤ q + 2) (fun j ↦ dEntry (q + 4) j)
    have hmul := congrArg ((q + 4) * ·) hp2
    rw [mul_add, mul_add, (Nat.factorial_succ (q + 3)).symm, Finset.mul_sum, hsum_red] at hmul
    have hmul' : (q + 4) * dEntry (q + 4) (q + 4) =
        Nat.factorial (q + 4) + 2 * dEntry (q + 4) (q + 2) +
          ∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 4) j := by linarith
    have hz1 : (dEntry (q + 5) (q + 5) : ℤ) =
        (Nat.factorial (q + 4) : ℤ) + 2 * dEntry (q + 4) (q + 3) +
          (∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 4) j : ℕ) + dEntry (q + 4) (q + 2) := by
      exact_mod_cast (show dEntry (q + 5) (q + 5) = Nat.factorial (q + 4) +
        2 * dEntry (q + 4) (q + 3) + ∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 4) j +
        dEntry (q + 4) (q + 2) by rw [hp1, hsum_top]; ring)
    have hz2 : ((q + 4 : ℕ) : ℤ) * dEntry (q + 4) (q + 4) =
        (Nat.factorial (q + 4) : ℤ) + 2 * dEntry (q + 4) (q + 2) +
          (∑ j ∈ Finset.Icc 2 (q + 1), dEntry (q + 4) j : ℕ) := by exact_mod_cast hmul'
    have hz3 : (dEntry (q + 5) (q + 4) : ℤ) =
        ((q + 4 : ℕ) : ℤ) * dEntry (q + 4) (q + 4) + dEntry (q + 4) (q + 4) := by
      exact_mod_cast (show dEntry (q + 5) (q + 4) =
        (q + 4) * dEntry (q + 4) (q + 4) + dEntry (q + 4) (q + 4) by rw [hred_n]; ring)
    rw [show q + 5 - 1 = q + 4 by omega, show q + 5 - 2 = q + 3 by omega,
      show q + 5 - 3 = q + 2 by omega]
    linarith

end Papers.arxiv_2608_10376
