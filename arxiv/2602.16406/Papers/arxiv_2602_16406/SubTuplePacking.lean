module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16406.SubBallAndBounds

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Channel Perturbation Tuple Packing for Substitution Codes

Disjoint multi-channel perturbation counting and asymptotic Hoeffding sphere-packing
reductions used in the proofs of Theorems 4.2, 4.3, Corollary 4.1, and Subsection 4.1.1 of
*Bounds and Constructions of Codes for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`).

## Main declarations

* `asymptotic_le_of_denom_le`: monotonicity of asymptotic upper bounds in the denominator
  constant.
* `maxSubCodeCard_asymptotic_of_letterFamily`: general asymptotic upper bound on
  $A_{q,k}^S(n; (e_1, \dots, e_k))$ from per-channel letter families with guaranteed
  single-coordinate perturbations.
* `maxSubCodeCard_asymptotic_of_sumWeight`: general asymptotic upper bound on
  $A_{q,k}^S(n; (e_1, \dots, e_k))$ from total single-coordinate perturbation counts across
  $\Phi_{q,k}$.

## Source correspondence

* `main.tex`, Section 4.1 (common tuple-selection packing and
  Hoeffding framework for `\label{thm_boundCECC2}`, `\label{thm_boundCECC3}`, and
  `\label{subsec_mdyq}`, lines 424–669).

## Formalization notes

None for lines 424–669.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Disjoint multi-channel perturbation counting and asymptotic reductions -/

section SharedConstructions

private noncomputable def validTupleFinset {q k n m : ℕ}
    (P : Fin m → Fin n → Finset (OrderedLetter q k)) :
    List (Fin m) → Finset (List (Fin n × OrderedLetter q k))
  | [] => {[]}
  | u :: rest =>
    (validTupleFinset P rest).biUnion fun xs ↦
      (Finset.univ \ (xs.map Prod.fst).toFinset).biUnion fun j ↦
        (P u j).image fun σ' ↦ (j, σ') :: xs

private lemma mem_validTupleFinset {q k n m : ℕ}
    {P : Fin m → Fin n → Finset (OrderedLetter q k)}
    {L : List (Fin m)} {xs : List (Fin n × OrderedLetter q k)}
    (hxs : xs ∈ validTupleFinset P L) :
    xs.length = L.length ∧ (xs.map Prod.fst).Nodup ∧
      ∀ (t : ℕ) (ht : t < L.length) (htx : t < xs.length),
        xs[t].2 ∈ P L[t] xs[t].1 := by
  induction L generalizing xs with
  | nil =>
    simp only [validTupleFinset, Finset.mem_singleton] at hxs
    subst hxs
    exact ⟨rfl, List.nodup_nil, fun t ht _ ↦ False.elim (Nat.not_lt_zero t ht)⟩
  | cons u rest ih =>
    simp only [validTupleFinset, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ,
      true_and, List.mem_toFinset, Finset.mem_image] at hxs
    rcases hxs with ⟨ys, hys, j, hj, σ', hσ', rfl⟩
    obtain ⟨hlen, hnodup, hmem⟩ := ih hys
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hj, hnodup⟩, fun t ht htx ↦ ?_⟩
    cases t with
    | zero => simpa using hσ'
    | succ t' =>
      exact hmem t' (Nat.succ_lt_succ_iff.mp ht) (Nat.succ_lt_succ_iff.mp htx)

private lemma card_validTupleFinset_const {q k n m : ℕ}
    {P : Fin m → Fin n → Finset (OrderedLetter q k)}
    {I : Fin m → Finset (Fin n)} {w : Fin m → ℕ}
    (hw : ∀ u : Fin m, ∀ j ∈ I u, w u ≤ (P u j).card)
    (L : List (Fin m)) (e_cap : ℕ) (hL_le : L.length ≤ e_cap) :
    (L.map fun u ↦ ((I u).card - e_cap) * w u).prod ≤ (validTupleFinset P L).card := by
  induction L with
  | nil => simp [validTupleFinset]
  | cons u rest ih =>
    have hrest_le : rest.length ≤ e_cap := Nat.le_trans (Nat.le_succ _) hL_le
    have hih := ih hrest_le
    have hstep : validTupleFinset P (u :: rest) =
        (validTupleFinset P rest).biUnion fun xs ↦
          (Finset.univ \ (xs.map Prod.fst).toFinset).biUnion fun j ↦
            (P u j).image fun σ' ↦ (j, σ') :: xs := rfl
    rw [hstep, Finset.card_biUnion]
    · simp only [List.map_cons, List.prod_cons]
      have hterm : ∀ xs ∈ validTupleFinset P rest,
          ((I u).card - e_cap) * w u ≤
            ((Finset.univ \ (xs.map Prod.fst).toFinset).biUnion fun j ↦
              (P u j).image fun σ' ↦ (j, σ') :: xs).card := by
        intro xs hxs
        have hlen := (mem_validTupleFinset hxs).1
        rw [Finset.card_biUnion]
        · have hsub : I u \ (xs.map Prod.fst).toFinset ⊆
              Finset.univ \ (xs.map Prod.fst).toFinset := fun j hj ↦ by
            rcases Finset.mem_sdiff.mp hj with ⟨_, hnot⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          have hsum_le :
              ∑ j ∈ I u \ (xs.map Prod.fst).toFinset, w u ≤
                ∑ j ∈ Finset.univ \ (xs.map Prod.fst).toFinset,
                  ((P u j).image fun σ' ↦ (j, σ') :: xs).card := by
            calc ∑ j ∈ I u \ (xs.map Prod.fst).toFinset, w u
                ≤ ∑ j ∈ I u \ (xs.map Prod.fst).toFinset,
                    ((P u j).image fun σ' ↦ (j, σ') :: xs).card := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  rw [Finset.card_image_of_injective _
                    (fun _ _ h ↦ (Prod.mk.inj (List.cons.inj h).1).2)]
                  exact hw u j (Finset.mem_sdiff.mp hj).1
              _ ≤ ∑ j ∈ Finset.univ \ (xs.map Prod.fst).toFinset,
                    ((P u j).image fun σ' ↦ (j, σ') :: xs).card :=
                  Finset.sum_le_sum_of_subset hsub
          have hcard_sdiff : (I u).card - e_cap ≤ (I u \ (xs.map Prod.fst).toFinset).card := by
            have h1 := Finset.card_sdiff_add_card_inter (I u) (xs.map Prod.fst).toFinset
            have h2 : (I u ∩ (xs.map Prod.fst).toFinset).card ≤
                (xs.map Prod.fst).toFinset.card := Finset.card_le_card Finset.inter_subset_right
            have h3 : (xs.map Prod.fst).toFinset.card ≤ rest.length := by
              calc (xs.map Prod.fst).toFinset.card
                  ≤ (xs.map Prod.fst).length := List.toFinset_card_le _
                _ = rest.length := by simp [hlen]
            omega
          calc ((I u).card - e_cap) * w u
              ≤ (I u \ (xs.map Prod.fst).toFinset).card * w u :=
                Nat.mul_le_mul_right _ hcard_sdiff
            _ = ∑ _j ∈ I u \ (xs.map Prod.fst).toFinset, w u := by simp
            _ ≤ _ := hsum_le
        · intro j₁ _ j₂ _ hj
          rw [Function.onFun, Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨_, _, h2⟩
          exact hj ((Prod.mk.inj (List.cons.inj h2).1).1.symm)
      calc ((I u).card - e_cap) * w u *
              (rest.map fun v ↦ ((I v).card - e_cap) * w v).prod
          = (rest.map fun v ↦ ((I v).card - e_cap) * w v).prod *
              (((I u).card - e_cap) * w u) := mul_comm _ _
        _ ≤ (validTupleFinset P rest).card * (((I u).card - e_cap) * w u) :=
            Nat.mul_le_mul_right _ hih
        _ = ∑ _xs ∈ validTupleFinset P rest, ((I u).card - e_cap) * w u := by simp
        _ ≤ _ := Finset.sum_le_sum hterm
    · intro xs₁ _ xs₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_biUnion.mp ha1 with ⟨_, _, h1⟩
      rcases Finset.mem_biUnion.mp ha2 with ⟨_, _, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne ((List.cons.inj heq).2.symm)

private lemma card_validTupleFinset_sum {q k n m : ℕ}
    {P : Fin m → Fin n → Finset (OrderedLetter q k)} {B : ℕ}
    (hB : ∀ u : Fin m, ∀ j : Fin n, (P u j).card ≤ B)
    (L : List (Fin m)) (e_cap : ℕ) (hL_le : L.length ≤ e_cap) :
    (L.map fun u ↦ (∑ j : Fin n, (P u j).card) - e_cap * B).prod ≤
      (validTupleFinset P L).card := by
  induction L with
  | nil => simp [validTupleFinset]
  | cons u rest ih =>
    have hrest_le : rest.length ≤ e_cap := Nat.le_trans (Nat.le_succ _) hL_le
    have hih := ih hrest_le
    have hstep : validTupleFinset P (u :: rest) =
        (validTupleFinset P rest).biUnion fun xs ↦
          (Finset.univ \ (xs.map Prod.fst).toFinset).biUnion fun j ↦
            (P u j).image fun σ' ↦ (j, σ') :: xs := rfl
    rw [hstep, Finset.card_biUnion]
    · simp only [List.map_cons, List.prod_cons]
      have hterm : ∀ xs ∈ validTupleFinset P rest,
          (∑ j : Fin n, (P u j).card) - e_cap * B ≤
            ((Finset.univ \ (xs.map Prod.fst).toFinset).biUnion fun j ↦
              (P u j).image fun σ' ↦ (j, σ') :: xs).card := by
        intro xs hxs
        have hlen := (mem_validTupleFinset hxs).1
        rw [Finset.card_biUnion]
        · have hsum_eq :
              ∑ j ∈ Finset.univ \ (xs.map Prod.fst).toFinset,
                ((P u j).image fun σ' ↦ (j, σ') :: xs).card =
                ∑ j ∈ Finset.univ \ (xs.map Prod.fst).toFinset, (P u j).card := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact Finset.card_image_of_injective _ fun _ _ h ↦
              (Prod.mk.inj (List.cons.inj h).1).2
          rw [hsum_eq]
          have hsub_sum := Finset.sum_sdiff (s₁ := (xs.map Prod.fst).toFinset)
            (s₂ := (Finset.univ : Finset (Fin n))) (Finset.subset_univ _)
            (f := fun j ↦ (P u j).card)
          have hused_le : ∑ j ∈ (xs.map Prod.fst).toFinset, (P u j).card ≤ e_cap * B := by
            calc ∑ j ∈ (xs.map Prod.fst).toFinset, (P u j).card
                ≤ ∑ _j ∈ (xs.map Prod.fst).toFinset, B :=
                  Finset.sum_le_sum fun j _ ↦ hB u j
              _ = (xs.map Prod.fst).toFinset.card * B := by simp
              _ ≤ e_cap * B := by
                  refine Nat.mul_le_mul_right _ ?_
                  calc (xs.map Prod.fst).toFinset.card
                      ≤ (xs.map Prod.fst).length := List.toFinset_card_le _
                    _ = rest.length := by simp [hlen]
                    _ ≤ e_cap := hrest_le
          omega
        · intro j₁ _ j₂ _ hj
          rw [Function.onFun, Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨_, _, h2⟩
          exact hj ((Prod.mk.inj (List.cons.inj h2).1).1.symm)
      calc ((∑ j : Fin n, (P u j).card) - e_cap * B) *
              (rest.map fun v ↦ (∑ j : Fin n, (P v j).card) - e_cap * B).prod
          = (rest.map fun v ↦ (∑ j : Fin n, (P v j).card) - e_cap * B).prod *
              ((∑ j : Fin n, (P u j).card) - e_cap * B) := mul_comm _ _
        _ ≤ (validTupleFinset P rest).card *
              ((∑ j : Fin n, (P u j).card) - e_cap * B) :=
            Nat.mul_le_mul_right _ hih
        _ = ∑ _xs ∈ validTupleFinset P rest,
              ((∑ j : Fin n, (P u j).card) - e_cap * B) := by simp
        _ ≤ _ := Finset.sum_le_sum hterm
    · intro xs₁ _ xs₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_biUnion.mp ha1 with ⟨_, _, h1⟩
      rcases Finset.mem_biUnion.mp ha2 with ⟨_, _, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne ((List.cons.inj heq).2.symm)

private noncomputable def seqOfTuple {q k n : ℕ} (c : OrderedSeq q k n)
    (xs : List (Fin n × OrderedLetter q k)) : OrderedSeq q k n :=
  fun j ↦ match xs.find? (fun p ↦ decide (p.1 = j)) with
    | some p => p.2
    | none => c j

private lemma seqOfTuple_get {q k n : ℕ} (c : OrderedSeq q k n)
    {xs : List (Fin n × OrderedLetter q k)} (hnodup : (xs.map Prod.fst).Nodup)
    (t : ℕ) (ht : t < xs.length) :
    seqOfTuple c xs xs[t].1 = xs[t].2 := by
  have hfind : xs.find? (fun p ↦ decide (p.1 = xs[t].1)) = some xs[t] := by
    induction xs generalizing t with
    | nil => simp at ht
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      cases t with
      | zero => simp [List.find?]
      | succ t' =>
        have ht' : t' < rest.length := Nat.succ_lt_succ_iff.mp ht
        have hne : a.1 ≠ rest[t'].1 := fun heq ↦
          hnodup.1 (List.mem_map.mpr ⟨rest[t'], List.getElem_mem _, heq.symm⟩)
        have hdec : decide (a.1 = rest[t'].1) = false := decide_eq_false hne
        simpa [List.find?, hdec] using ih hnodup.2 t' ht'
  simp [seqOfTuple, hfind]

private lemma seqOfTuple_eq_self_of_notMem {q k n : ℕ} (c : OrderedSeq q k n)
    {xs : List (Fin n × OrderedLetter q k)} {j : Fin n} (hj : j ∉ xs.map Prod.fst) :
    seqOfTuple c xs j = c j := by
  have hfind : xs.find? (fun p ↦ decide (p.1 = j)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp [show p.1 ≠ j from fun heq ↦ hj (List.mem_map.mpr ⟨p, hp, heq⟩)]
  simp [seqOfTuple, hfind]

private lemma card_fin_filter_getElem_eq_count {α : Type*} [DecidableEq α]
    (L : List α) (u : α) :
    (Finset.univ.filter fun t : Fin L.length ↦ L[t] = u).card = L.count u := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.count_cons]
    have hsplit :
        (Finset.univ.filter fun t : Fin (a :: rest).length ↦ (a :: rest)[t] = u).card =
          (if a = u then 1 else 0) +
            (Finset.univ.filter fun t : Fin rest.length ↦ rest[t] = u).card := by
      rw [Finset.card_filter]
      have hsum : (∑ t : Fin (a :: rest).length, if (a :: rest)[t] = u then 1 else 0) =
          ∑ t : Fin (rest.length + 1), if (a :: rest)[t.val] = u then 1 else 0 := rfl
      rw [hsum, Fin.sum_univ_succ, Finset.card_filter]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        eq_comm]
      rfl
    rw [hsplit, ih]
    by_cases hau : a = u <;> simp [hau, Nat.add_comm]

private def countList : ∀ {m : ℕ}, (Fin m → ℕ) → List (Fin m)
  | 0, _ => []
  | _ + 1, f => List.replicate (f 0) 0 ++ (countList fun i ↦ f i.succ).map Fin.succ

private lemma countList_count : ∀ {m : ℕ} (f : Fin m → ℕ) (u : Fin m),
    (countList f).count u = f u
  | 0, _, u => Fin.elim0 u
  | _ + 1, f, u => by
    rw [countList, List.count_append]
    refine Fin.cases ?_ (fun v ↦ ?_) u
    · have h0 : ((countList fun i ↦ f i.succ).map Fin.succ).count 0 = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩
        exact Fin.succ_ne_zero _ h
      simp [h0]
    · have h1 : (List.replicate (f 0) (0 : Fin (_ + 1))).count v.succ = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact Fin.succ_ne_zero v (List.eq_of_mem_replicate hmem)
      rw [h1, zero_add, List.count_map_of_injective _ Fin.succ (Fin.succ_injective _)]
      exact countList_count (fun i ↦ f i.succ) v

private lemma countList_length : ∀ {m : ℕ} (f : Fin m → ℕ),
    (countList f).length = ∑ u : Fin m, f u
  | 0, _ => rfl
  | _ + 1, f => by
    rw [countList, List.length_append, List.length_replicate, List.length_map,
      Fin.sum_univ_succ, countList_length]

private lemma prod_map_countList {m : ℕ} (f : Fin m → ℕ) (g : Fin m → ℕ) :
    ((countList f).map g).prod = ∏ u : Fin m, g u ^ f u := by
  induction m with
  | zero => simp [countList]
  | succ m ih =>
    rw [countList, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      List.map_map, Fin.prod_univ_succ]
    congr 1
    exact ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)

private lemma validTupleFinset_le_card_subBall {q k n m : ℕ} {e : Fin k → ℕ}
    (c : OrderedSeq q k n) (l : Fin m ↪o Fin k)
    (P : Fin m → Fin n → Finset (OrderedLetter q k))
    (hP : ∀ u j, P u j ⊆ singleCoordPerturbs q k (c j) (l u))
    (L : List (Fin m)) (hL_count : ∀ u : Fin m, L.count u = e (l u)) :
    (validTupleFinset P L).card ≤
      (subBall e c).card * (∏ u : Fin m, e (l u) ^ e (l u)) := by
  classical
  let φ : List (Fin n × OrderedLetter q k) → OrderedSeq q k n := seqOfTuple c
  have hmaps : ∀ xs ∈ validTupleFinset P L, φ xs ∈ subBall e c := by
    intro xs hxs
    obtain ⟨hlen, hnodup, hmem⟩ := mem_validTupleFinset hxs
    refine mem_subBall_iff.mpr fun r ↦ ?_
    by_cases hr : r ∈ Set.range l
    · rcases hr with ⟨u, rfl⟩
      let S_u : Finset (Fin n) :=
        (Finset.univ.filter fun t : Fin L.length ↦ L[t] = u).image
          fun t ↦ (xs[t.val]'(by omega)).1
      have hdiff_sub :
          (Finset.univ.filter fun j : Fin n ↦
            seqRow c (l u) j ≠ seqRow (φ xs) (l u) j) ⊆ S_u := by
        intro j hj
        have hne : (φ xs j).vec (l u) ≠ (c j).vec (l u) := by
          simpa [seqRow_apply, ne_eq, eq_comm] using (Finset.mem_filter.mp hj).2
        have hj_mem : j ∈ xs.map Prod.fst := by
          by_contra hnot
          exact hne (by
            dsimp only [φ]
            rw [seqOfTuple_eq_self_of_notMem c hnot])
        rcases List.mem_map.mp hj_mem with ⟨⟨j', σ'⟩, hp_mem, rfl⟩
        rcases List.mem_iff_getElem.mp hp_mem with ⟨t, ht_xs, hpt⟩
        have ht_L : t < L.length := by omega
        have hpert := mem_singleCoordPerturbs_iff.mp
          (hP L[t] xs[t].1 (hmem t ht_L ht_xs))
        have hget : φ xs xs[t].1 = xs[t].2 := seqOfTuple_get c hnodup t ht_xs
        have hLu : L[t] = u := by
          by_contra hne_u
          have hlu_ne : l u ≠ l L[t] := fun heq ↦ hne_u (l.injective heq).symm
          have hvec_eq := hpert.2 (l u) hlu_ne
          have h1 : (φ xs xs[t].1).vec (l u) = (c xs[t].1).vec (l u) := by
            rw [hget, hvec_eq]
          have hj_eq : j' = xs[t].1 := congrArg Prod.fst hpt.symm
          rw [hj_eq] at hne
          exact hne h1
        refine Finset.mem_image.mpr ⟨⟨t, ht_L⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLu⟩, ?_⟩
        exact congrArg Prod.fst hpt
      have hcard_Su : S_u.card ≤ e (l u) := by
        calc S_u.card
            ≤ (Finset.univ.filter fun t : Fin L.length ↦ L[t] = u).card :=
              Finset.card_image_le
          _ = L.count u := card_fin_filter_getElem_eq_count L u
          _ = e (l u) := hL_count u
      exact (Finset.card_le_card hdiff_sub).trans hcard_Su
    · have hzero : hammingDist (seqRow c r) (seqRow (φ xs) r) = 0 := by
        rw [hammingDist_eq_zero]
        funext j
        by_cases hj : j ∈ xs.map Prod.fst
        · rcases List.mem_map.mp hj with ⟨p, hp, rfl⟩
          rcases List.mem_iff_getElem.mp hp with ⟨t, ht_xs, hpt⟩
          have ht_L : t < L.length := by omega
          have hpert := mem_singleCoordPerturbs_iff.mp
            (hP L[t] xs[t].1 (hmem t ht_L ht_xs))
          have hget : φ xs xs[t].1 = xs[t].2 := seqOfTuple_get c hnodup t ht_xs
          have hne_r : r ≠ l L[t] := fun h ↦ hr ⟨L[t], h.symm⟩
          have heq_r : (φ xs xs[t].1).vec r = (c xs[t].1).vec r := by
            rw [hget]; exact hpert.2 r hne_r
          have hj_eq : p.1 = xs[t].1 := congrArg Prod.fst hpt.symm
          rw [seqRow_apply, seqRow_apply, hj_eq, heq_r]
        · rw [seqRow_apply, seqRow_apply]
          dsimp only [φ]
          rw [seqOfTuple_eq_self_of_notMem c hj]
      rw [hzero]
      exact Nat.zero_le _
  have hL_pos : ∀ t : Fin L.length, 0 < e (l L[t]) := by
    intro t
    rw [← hL_count L[t], List.count_pos_iff]
    exact List.getElem_mem t.isLt
  let S_diff (y : OrderedSeq q k n) (u : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ seqRow c (l u) j ≠ seqRow y (l u) j
  have hS_card : ∀ y ∈ subBall e c, ∀ u : Fin m, (S_diff y u).card ≤ e (l u) := by
    intro y hy u
    exact mem_subBall_iff.mp hy (l u)
  let enc (xs : List (Fin n × OrderedLetter q k)) :
      OrderedSeq q k n × ((t : Fin L.length) → Fin (e (l L[t]))) :=
    (φ xs, fun t ↦
      if h : xs ∈ validTupleFinset P L then
        have ht : t.val < xs.length := by rw [(mem_validTupleFinset h).1]; exact t.isLt
        have hj_mem : xs[t.val].1 ∈ S_diff (φ xs) L[t] := by
          have hpert := mem_singleCoordPerturbs_iff.mp
            (hP L[t] xs[t.val].1 ((mem_validTupleFinset h).2.2 t.val t.isLt ht))
          have hget : φ xs xs[t.val].1 = xs[t.val].2 :=
            seqOfTuple_get c (mem_validTupleFinset h).2.1 t.val ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [seqRow_apply, hget]
          exact hpert.1.symm
        Fin.castLE (hS_card (φ xs) (hmaps xs h) L[t])
          ((S_diff (φ xs) L[t]).equivFin ⟨xs[t.val].1, hj_mem⟩)
      else ⟨0, hL_pos t⟩)
  let targetSet : Finset (OrderedSeq q k n × ((t : Fin L.length) → Fin (e (l L[t])))) :=
    (subBall e c).product (Finset.univ : Finset ((t : Fin L.length) → Fin (e (l L[t]))))
  have henc_mem : Set.MapsTo enc (validTupleFinset P L) targetSet := by
    intro xs hxs
    rw [Finset.mem_coe, show targetSet = (subBall e c) ×ˢ
      (Finset.univ : Finset ((t : Fin L.length) → Fin (e (l L[t])))) from rfl,
      Finset.mem_product]
    exact ⟨hmaps xs (Finset.mem_coe.mp hxs), Finset.mem_univ _⟩
  have henc_inj : Set.InjOn enc (validTupleFinset P L) := by
    intro xs₁ h₁ xs₂ h₂ heq
    have h₁' : xs₁ ∈ validTupleFinset P L := Finset.mem_coe.mp h₁
    have h₂' : xs₂ ∈ validTupleFinset P L := Finset.mem_coe.mp h₂
    have hφ : φ xs₁ = φ xs₂ := congrArg Prod.fst heq
    have hidx := congrArg Prod.snd heq
    have hlen1 : xs₁.length = L.length := (mem_validTupleFinset h₁').1
    have hlen2 : xs₂.length = L.length := (mem_validTupleFinset h₂').1
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun t ht₁ ht₂ ↦ ?_
    have htL : t < L.length := by omega
    have ht_fun := congrFun hidx ⟨t, htL⟩
    dsimp only [enc] at ht_fun
    simp only [h₁', h₂', ↓reduceDIte] at ht_fun
    have hj_eq : xs₁[t].1 = xs₂[t].1 := by
      have hval := congrArg Fin.val ht_fun
      simp only [Fin.val_castLE] at hval
      have hequiv_val : ∀ {A₁ A₂ : Finset (Fin n)} (hA : A₁ = A₂) {x₁ : A₁} {x₂ : A₂},
          (A₁.equivFin x₁).val = (A₂.equivFin x₂).val → x₁.val = x₂.val := by
        rintro A₁ A₂ rfl ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
        exact congrArg Subtype.val (A₁.equivFin.injective (Fin.ext h))
      exact hequiv_val (congrArg (fun y ↦ S_diff y L[t]) hφ) hval
    have hsnd_eq : xs₁[t].2 = xs₂[t].2 := by
      have hg1 := seqOfTuple_get c (mem_validTupleFinset h₁').2.1 t ht₁
      have hg2 := seqOfTuple_get c (mem_validTupleFinset h₂').2.1 t ht₂
      calc xs₁[t].2 = φ xs₁ xs₁[t].1 := hg1.symm
        _ = φ xs₂ xs₂[t].1 := by rw [hφ, hj_eq]
        _ = xs₂[t].2 := hg2
    exact Prod.ext hj_eq hsnd_eq
  have hcard_le := Finset.card_le_card_of_injOn enc henc_mem henc_inj
  rw [show targetSet = (subBall e c) ×ˢ
      (Finset.univ : Finset ((t : Fin L.length) → Fin (e (l L[t])))) from rfl,
    Finset.card_product, Finset.card_univ, Fintype.card_pi] at hcard_le
  have hprod_eq :
      (∏ t : Fin L.length, Fintype.card (Fin (e (l L[t])))) =
        ∏ u : Fin m, e (l u) ^ e (l u) := by
    simp_rw [Fintype.card_fin]
    rw [← Finset.prod_fiberwise' Finset.univ (fun t : Fin L.length ↦ L[t]) (fun u ↦ e (l u))]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_const, card_fin_filter_getElem_eq_count L u, hL_count u]
  rwa [hprod_eq] at hcard_le

/-- Monotonicity of asymptotic upper bounds with respect to denominator lower bounds. -/
theorem asymptotic_le_of_denom_le {Q K_num D₁ D₂ : ℝ} {eTot : ℕ}
    (hQ : 0 ≤ Q) (hK : 0 ≤ K_num) (hD₁ : 0 < D₁) (hD_le : D₁ ≤ D₂) {f : ℕ → ℕ}
    (hbound : ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (f n : ℝ) ≤ (Q ^ (n + eTot) * K_num) / (D₂ * (n : ℝ) ^ eTot) * (1 + δ n)) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (f n : ℝ) ≤ (Q ^ (n + eTot) * K_num) / (D₁ * (n : ℝ) ^ eTot) * (1 + δ n) := by
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := hbound
  refine ⟨δ, hδ_lim, ?_⟩
  have hpos_ev : ∀ᶠ n in Filter.atTop, 0 ≤ 1 + δ n := by
    filter_upwards [hδ_lim.eventually (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
    linarith
  filter_upwards [hδ_ev, hpos_ev, Filter.eventually_ge_atTop 1] with n hfn h1δ hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnum_nn : 0 ≤ Q ^ (n + eTot) * K_num := mul_nonneg (pow_nonneg hQ _) hK
  have hdiv : (Q ^ (n + eTot) * K_num) / (D₂ * (n : ℝ) ^ eTot) ≤
      (Q ^ (n + eTot) * K_num) / (D₁ * (n : ℝ) ^ eTot) :=
    div_le_div_of_nonneg_left hnum_nn (mul_pos hD₁ (pow_pos hn_pos eTot))
      (mul_le_mul_of_nonneg_right hD_le (pow_nonneg hn_pos.le eTot))
  exact hfn.trans (mul_le_mul_of_nonneg_right hdiv h1δ)

/-- Asymptotic upper bound on $A_{q,k}^S(n; e)$ from per-channel letter families `A u` each
admitting at least `w u` single-coordinate perturbations at coordinate `l u`. -/
theorem maxSubCodeCard_asymptotic_of_letterFamily {q k m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m)
    {e : Fin k → ℕ} (l : Fin m ↪o Fin k) (he_pos : ∀ u : Fin m, 1 ≤ e (l u))
    (A : Fin m → Finset (OrderedLetter q k)) (hA_ne : ∀ u : Fin m, (A u).Nonempty)
    (w : Fin m → ℕ) (hw_pos : ∀ u : Fin m, 1 ≤ w u)
    (hpert : ∀ u : Fin m, ∀ σ ∈ A u, w u ≤ (singleCoordPerturbs q k σ (l u)).card) :
    let eTot : ℕ := ∑ u : Fin m, e (l u)
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + eTot) *
            ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))) /
            ((∏ u : Fin m, ((A u).card * w u : ℝ) ^ (e (l u))) * (n : ℝ) ^ eTot) *
              (1 + δ n) := by
  classical
  dsimp only
  let instNE : Nonempty (OrderedLetter q k) :=
    ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun _ _ _ ↦ le_rfl⟩⟩
  let eTot : ℕ := ∑ u : Fin m, e (l u)
  have heTot_pos : 1 ≤ eTot := by
    let u0 : Fin m := ⟨0, hm1⟩
    calc 1 ≤ e (l u0) := he_pos u0
      _ ≤ eTot :=
        Finset.single_le_sum (f := fun u : Fin m ↦ e (l u)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ u0)
  let Q : ℝ := (alphabetSize q k : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr (alphabetSize_pos (by omega))
  have hA_pos : ∀ u : Fin m, (0 : ℝ) < ((A u).card : ℝ) := fun u ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hA_ne u))
  have hw_rpos : ∀ u : Fin m, (0 : ℝ) < (w u : ℝ) := fun u ↦ Nat.cast_pos.mpr (hw_pos u)
  let K_num : ℝ := ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))
  let K_den : ℝ := ∏ u : Fin m, (((A u).card : ℝ) * (w u : ℝ)) ^ (e (l u))
  have hKnum_pos : 0 < K_num :=
    Finset.prod_pos fun u _ ↦ pow_pos (Nat.cast_pos.mpr (he_pos u)) _
  have hKden_pos : 0 < K_den :=
    Finset.prod_pos fun u _ ↦ pow_pos (mul_pos (hA_pos u) (hw_rpos u)) _
  let L : Fin m → ℕ → ℝ := fun u n ↦
    (n : ℝ) * ((A u).card : ℝ) / Q - Real.sqrt ((eTot : ℝ) * (n : ℝ) * Real.log n)
  let g : ℕ → ℝ := fun n ↦
    (∏ u : Fin m, ((L u n - (eTot : ℝ)) * (w u : ℝ)) ^ (e (l u))) / K_num
  have hL_div : ∀ u : Fin m,
      Filter.Tendsto (fun n : ℕ ↦ (L u n - (eTot : ℝ)) / (n : ℝ))
        Filter.atTop (nhds (((A u).card : ℝ) / Q)) := by
    intro u
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((A u).card : ℝ) / Q -
        Real.sqrt ((eTot : ℝ) * (n : ℝ) * Real.log n) / (n : ℝ) - (eTot : ℝ) / (n : ℝ))
        Filter.atTop (nhds (((A u).card : ℝ) / Q)) := by
      have hsq := tendsto_sqrt_mul_log_div (Nat.cast_nonneg eTot)
      have hed : Filter.Tendsto (fun n : ℕ ↦ (eTot : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.sub hsq).sub hed
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [L]
    field_simp
  have hL_ev : ∀ᶠ n in Filter.atTop, ∀ u : Fin m, (eTot : ℝ) < L u n := by
    rw [Filter.eventually_all]
    intro u
    have hpos : (0 : ℝ) < ((A u).card : ℝ) / Q := div_pos (hA_pos u) hQ_pos
    have hgt := ((hL_div u).eventually (eventually_gt_nhds hpos)).and (Filter.eventually_ge_atTop 1)
    filter_upwards [hgt] with n ⟨hn_div, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul : 0 < ((L u n - (eTot : ℝ)) / (n : ℝ)) * (n : ℝ) := mul_pos hn_div hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hg_pos : ∀ᶠ n in Filter.atTop, 0 < g n := by
    filter_upwards [hL_ev] with n hnL
    dsimp [g]
    refine div_pos (Finset.prod_pos fun u _ ↦ pow_pos ?_ _) hKnum_pos
    exact mul_pos (sub_pos.mpr (hnL u)) (hw_rpos u)
  have hg_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ eTot / g n) Filter.atTop
      (nhds (Q ^ eTot * K_num / K_den)) := by
    have hprod_lim : Filter.Tendsto
        (fun n : ℕ ↦ ∏ u : Fin m, (((L u n - (eTot : ℝ)) / (n : ℝ)) * (w u : ℝ)) ^ (e (l u)))
        Filter.atTop
        (nhds (∏ u : Fin m, ((((A u).card : ℝ) / Q) * (w u : ℝ)) ^ (e (l u)))) :=
      tendsto_finsetProd _ fun u _ ↦ ((hL_div u).mul_const (w u : ℝ)).pow _
    have hlim_eq :
        (∏ u : Fin m, ((((A u).card : ℝ) / Q) * (w u : ℝ)) ^ (e (l u))) = K_den / Q ^ eTot := by
      have hfac : ∀ u : Fin m,
          ((((A u).card : ℝ) / Q) * (w u : ℝ)) ^ (e (l u)) =
            (((A u).card : ℝ) * (w u : ℝ)) ^ (e (l u)) / Q ^ (e (l u)) := fun u ↦ by
        rw [div_mul_eq_mul_div, div_pow]
      simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      dsimp only [K_den, eTot]
    rw [hlim_eq] at hprod_lim
    have hinv_lim : Filter.Tendsto
        (fun n : ℕ ↦ K_num *
          (∏ u : Fin m, (((L u n - (eTot : ℝ)) / (n : ℝ)) * (w u : ℝ)) ^ (e (l u)))⁻¹)
        Filter.atTop (nhds (K_num * (K_den / Q ^ eTot)⁻¹)) :=
      (hprod_lim.inv₀ (div_ne_zero hKden_pos.ne' (pow_ne_zero _ hQ_pos.ne'))).const_mul K_num
    have htarget : K_num * (K_den / Q ^ eTot)⁻¹ = Q ^ eTot * K_num / K_den := by
      field_simp
    rw [htarget] at hinv_lim
    refine hinv_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [g]
    have hnpow : (n : ℝ) ^ eTot = ∏ u : Fin m, (n : ℝ) ^ (e (l u)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
    have hdiv_prod :
        (∏ u : Fin m, (((L u n - (eTot : ℝ)) / (n : ℝ)) * (w u : ℝ)) ^ (e (l u))) =
          (∏ u : Fin m, ((L u n - (eTot : ℝ)) * (w u : ℝ)) ^ (e (l u))) / (n : ℝ) ^ eTot := by
      have hfac : ∀ u : Fin m,
          (((L u n - (eTot : ℝ)) / (n : ℝ)) * (w u : ℝ)) ^ (e (l u)) =
            ((L u n - (eTot : ℝ)) * (w u : ℝ)) ^ (e (l u)) / (n : ℝ) ^ (e (l u)) := fun u ↦ by
        rw [div_mul_eq_mul_div, div_pow]
      simp_rw [hfac, Finset.prod_div_distrib, hnpow]
    rw [hdiv_prod]
    field_simp
  have hf_le : ∀ᶠ n in Filter.atTop,
      (maxSubCodeCard q k n e : ℝ) ≤ Q ^ n / g n + (m : ℝ) * Q ^ n / (n : ℝ) ^ (2 * eTot) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hL_ev, hg_pos] with n hn1 hLn hgn
    obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxSubCodeCard q k n e
    let C₁ : Finset (OrderedSeq q k n) := C.filter fun c ↦
      ∀ u : Fin m, L u n ≤ ((Finset.univ.filter fun j : Fin n ↦ c j ∈ A u).card : ℝ)
    let C₂ : Finset (OrderedSeq q k n) := C \ C₁
    have hsplit : C.card = C₁.card + C₂.card := by
      have hsub : C₁ ⊆ C := Finset.filter_subset _ C
      exact (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
    have hC2_le : (C₂.card : ℝ) ≤ (m : ℝ) * Q ^ n / (n : ℝ) ^ (2 * eTot) := by
      let Bad (u : Fin m) : Finset (OrderedSeq q k n) :=
        Finset.univ.filter fun s : Fin n → OrderedLetter q k ↦
          ((Finset.univ.filter fun j : Fin n ↦ s j ∈ A u).card : ℝ) < L u n
      have hsub2 : C₂ ⊆ Finset.univ.biUnion Bad := by
        intro c hc
        have hnot := (Finset.mem_sdiff.mp hc).2
        simp only [C₁, Finset.mem_filter, (Finset.mem_sdiff.mp hc).1, true_and,
          not_forall, not_le] at hnot
        rcases hnot with ⟨u, hu⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hbad_le : ∀ u : Fin m, ((Bad u).card : ℝ) ≤ Q ^ n / (n : ℝ) ^ (2 * eTot) := by
        intro u
        have hhoeff := card_count_lt_le_hoeffding (α := OrderedLetter q k) hn1 eTot (A u)
        rw [card_orderedLetter q k (by omega)] at hhoeff
        exact hhoeff
      calc (C₂.card : ℝ) ≤ ((Finset.univ.biUnion Bad).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub2)
        _ ≤ ((∑ u : Fin m, (Bad u).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr Finset.card_biUnion_le
        _ = ∑ u : Fin m, ((Bad u).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _u : Fin m, Q ^ n / (n : ℝ) ^ (2 * eTot) :=
            Finset.sum_le_sum fun u _ ↦ hbad_le u
        _ = (m : ℝ) * Q ^ n / (n : ℝ) ^ (2 * eTot) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
    have hC1_le : (C₁.card : ℝ) ≤ Q ^ n / g n := by
      have hC1_code : IsSubCECC e C₁ := fun c₁ hc₁ c₂ hc₂ y hy₁ hy₂ ↦
        hC c₁ (Finset.filter_subset _ C hc₁) c₂ (Finset.filter_subset _ C hc₂) y hy₁ hy₂
      have hball_ge : ∀ c ∈ C₁, g n ≤ ((subBall e c).card : ℝ) := by
        intro c hc
        let I (u : Fin m) : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ c j ∈ A u
        let P (u : Fin m) (j : Fin n) : Finset (OrderedLetter q k) :=
          if c j ∈ A u then singleCoordPerturbs q k (c j) (l u) else ∅
        have hP_sub : ∀ u j, P u j ⊆ singleCoordPerturbs q k (c j) (l u) := by
          intro u j
          dsimp [P]
          split_ifs <;> simp
        have hw_card : ∀ u : Fin m, ∀ j ∈ I u, w u ≤ (P u j).card := by
          intro u j hj
          have hjA : c j ∈ A u := (Finset.mem_filter.mp hj).2
          simp only [P, hjA, ↓reduceIte]
          exact hpert u (c j) hjA
        let L_list : List (Fin m) := countList (fun u ↦ e (l u))
        have hL_len : L_list.length ≤ eTot := by
          rw [countList_length]
        have hL_cnt : ∀ u : Fin m, L_list.count u = e (l u) := countList_count _
        have hcard_tup := card_validTupleFinset_const hw_card L_list eTot hL_len
        have hcard_ball := validTupleFinset_le_card_subBall c l P hP_sub L_list hL_cnt
        have hprod_tup :
            (∏ u : Fin m, (((I u).card - eTot) * w u) ^ (e (l u))) ≤
              (subBall e c).card * (∏ u : Fin m, e (l u) ^ e (l u)) := by
          rw [← prod_map_countList (fun u ↦ e (l u)) (fun u ↦ ((I u).card - eTot) * w u)]
          exact hcard_tup.trans hcard_ball
        have hfac_le : ∀ u : Fin m,
            (L u n - (eTot : ℝ)) * (w u : ℝ) ≤ ((((I u).card - eTot) * w u : ℕ) : ℝ) := by
          intro u
          have hcL : L u n ≤ ((I u).card : ℝ) := (Finset.mem_filter.mp hc).2 u
          have hlt : (eTot : ℝ) < ((I u).card : ℝ) := (hLn u).trans_le hcL
          have heTot_le : eTot ≤ (I u).card := Nat.le_of_lt (Nat.cast_lt.mp hlt)
          have hsub_le : L u n - (eTot : ℝ) ≤ ((I u).card - eTot : ℕ) := by
            rw [Nat.cast_sub heTot_le]
            exact sub_le_sub_right hcL _
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg _)
        have hprod_r :
            (∏ u : Fin m, ((L u n - (eTot : ℝ)) * (w u : ℝ)) ^ (e (l u))) ≤
              ((subBall e c).card : ℝ) * K_num := by
          calc (∏ u : Fin m, ((L u n - (eTot : ℝ)) * (w u : ℝ)) ^ (e (l u)))
              ≤ ∏ u : Fin m, ((((I u).card - eTot) * w u : ℕ) : ℝ) ^ (e (l u)) := by
                refine Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg
                  (mul_nonneg (sub_nonneg.mpr (hLn u).le) (Nat.cast_nonneg _)) _) fun u _ ↦ ?_
                exact pow_le_pow_left₀
                  (mul_nonneg (sub_nonneg.mpr (hLn u).le) (Nat.cast_nonneg _)) (hfac_le u) _
            _ = ((∏ u : Fin m, (((I u).card - eTot) * w u) ^ (e (l u)) : ℕ) : ℝ) := by
                push_cast; rfl
            _ ≤ (((subBall e c).card * (∏ u : Fin m, e (l u) ^ e (l u)) : ℕ) : ℝ) := by
                exact_mod_cast hprod_tup
            _ = ((subBall e c).card : ℝ) * K_num := by
                push_cast; rfl
        exact (div_le_iff₀ hKnum_pos).mpr hprod_r
      have hpack : (C₁.card : ℝ) * g n ≤ Q ^ n := by
        have hsum_balls : ∑ c ∈ C₁, (subBall e c).card = (C₁.biUnion (subBall e)).card :=
          (Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦
            pairwiseDisjoint_subBall hC1_code hc₁ hc₂ hne)).symm
        have hsum_r : ∑ _c ∈ C₁, g n ≤ (C₁.biUnion (subBall e)).card := by
          calc ∑ _c ∈ C₁, g n
              ≤ ∑ c ∈ C₁, ((subBall e c).card : ℝ) :=
                Finset.sum_le_sum fun c hc ↦ hball_ge c hc
            _ = ((∑ c ∈ C₁, (subBall e c).card : ℕ) : ℝ) := by push_cast; rfl
            _ = ((C₁.biUnion (subBall e)).card : ℝ) := by rw [hsum_balls]
        have huniv : ((C₁.biUnion (subBall e)).card : ℝ) ≤ Q ^ n := by
          have hcard_le := Finset.card_le_univ (C₁.biUnion (subBall e))
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            card_orderedLetter q k (by omega)] at hcard_le
          simpa [Q] using (show ((C₁.biUnion (subBall e)).card : ℝ) ≤
            (alphabetSize q k : ℝ) ^ n by exact_mod_cast hcard_le)
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum_r.trans huniv
      exact (le_div_iff₀ hgn).mpr hpack
    rw [← hC_card, hsplit, Nat.cast_add]
    exact add_le_add hC1_le hC2_le
  exact asymptotic_packing_of_tendsto hQ_pos hKnum_pos hKden_pos heTot_pos hg_pos hg_lim hf_le

/-- Asymptotic upper bound on $A_{q,k}^S(n; e)$ from total single-coordinate perturbation
weights summed across $\Phi_{q,k}$. -/
theorem maxSubCodeCard_asymptotic_of_sumWeight {q k m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m)
    {e : Fin k → ℕ} (l : Fin m ↪o Fin k) (he_pos : ∀ u : Fin m, 1 ≤ e (l u))
    (W : Fin m → ℕ) (hW_pos : ∀ u : Fin m, 1 ≤ W u)
    (hW_le : ∀ u : Fin m, W u ≤ ∑ σ : OrderedLetter q k, (singleCoordPerturbs q k σ (l u)).card) :
    let eTot : ℕ := ∑ u : Fin m, e (l u)
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + eTot) *
            ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))) /
            ((∏ u : Fin m, (W u : ℝ) ^ (e (l u))) * (n : ℝ) ^ eTot) * (1 + δ n) := by
  classical
  dsimp only
  let instNE : Nonempty (OrderedLetter q k) :=
    ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun _ _ _ ↦ le_rfl⟩⟩
  let eTot : ℕ := ∑ u : Fin m, e (l u)
  have heTot_pos : 1 ≤ eTot := by
    let u0 : Fin m := ⟨0, hm1⟩
    calc 1 ≤ e (l u0) := he_pos u0
      _ ≤ eTot :=
        Finset.single_le_sum (f := fun u : Fin m ↦ e (l u)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ u0)
  let Q : ℝ := (alphabetSize q k : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr (alphabetSize_pos (by omega))
  have hW_rpos : ∀ u : Fin m, (0 : ℝ) < (W u : ℝ) := fun u ↦ Nat.cast_pos.mpr (hW_pos u)
  let K_num : ℝ := ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))
  let K_den : ℝ := ∏ u : Fin m, (W u : ℝ) ^ (e (l u))
  have hKnum_pos : 0 < K_num :=
    Finset.prod_pos fun u _ ↦ pow_pos (Nat.cast_pos.mpr (he_pos u)) _
  have hKden_pos : 0 < K_den := Finset.prod_pos fun u _ ↦ pow_pos (hW_rpos u) _
  let B : ℕ := q - 1
  let L : Fin m → ℕ → ℝ := fun u n ↦
    (n : ℝ) * (W u : ℝ) / Q - Real.sqrt ((eTot : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n)
  let g : ℕ → ℝ := fun n ↦
    (∏ u : Fin m, (L u n - (eTot : ℝ) * (B : ℝ)) ^ (e (l u))) / K_num
  have hL_div : ∀ u : Fin m,
      Filter.Tendsto (fun n : ℕ ↦ (L u n - (eTot : ℝ) * (B : ℝ)) / (n : ℝ))
        Filter.atTop (nhds ((W u : ℝ) / Q)) := by
    intro u
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (W u : ℝ) / Q -
        Real.sqrt ((eTot : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n) / (n : ℝ) -
        ((eTot : ℝ) * (B : ℝ)) / (n : ℝ))
        Filter.atTop (nhds ((W u : ℝ) / Q)) := by
      have hsq := tendsto_sqrt_mul_log_div (by positivity : 0 ≤ (eTot : ℝ) * (B : ℝ) ^ 2)
      have hed : Filter.Tendsto (fun n : ℕ ↦ ((eTot : ℝ) * (B : ℝ)) / (n : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.sub hsq).sub hed
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [L]
    field_simp
  have hL_ev : ∀ᶠ n in Filter.atTop, ∀ u : Fin m, (eTot : ℝ) * (B : ℝ) < L u n := by
    rw [Filter.eventually_all]
    intro u
    have hpos : (0 : ℝ) < (W u : ℝ) / Q := div_pos (hW_rpos u) hQ_pos
    have hgt := ((hL_div u).eventually (eventually_gt_nhds hpos)).and (Filter.eventually_ge_atTop 1)
    filter_upwards [hgt] with n ⟨hn_div, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul : 0 < ((L u n - (eTot : ℝ) * (B : ℝ)) / (n : ℝ)) * (n : ℝ) := mul_pos hn_div hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hg_pos : ∀ᶠ n in Filter.atTop, 0 < g n := by
    filter_upwards [hL_ev] with n hnL
    dsimp [g]
    refine div_pos (Finset.prod_pos fun u _ ↦ pow_pos (sub_pos.mpr (hnL u)) _) hKnum_pos
  have hg_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ eTot / g n) Filter.atTop
      (nhds (Q ^ eTot * K_num / K_den)) := by
    have hprod_lim : Filter.Tendsto
        (fun n : ℕ ↦ ∏ u : Fin m, ((L u n - (eTot : ℝ) * (B : ℝ)) / (n : ℝ)) ^ (e (l u)))
        Filter.atTop
        (nhds (∏ u : Fin m, ((W u : ℝ) / Q) ^ (e (l u)))) :=
      tendsto_finsetProd _ fun u _ ↦ (hL_div u).pow _
    have hlim_eq : (∏ u : Fin m, ((W u : ℝ) / Q) ^ (e (l u))) = K_den / Q ^ eTot := by
      simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      dsimp only [K_den, eTot]
    rw [hlim_eq] at hprod_lim
    have hinv_lim : Filter.Tendsto
        (fun n : ℕ ↦ K_num *
          (∏ u : Fin m, ((L u n - (eTot : ℝ) * (B : ℝ)) / (n : ℝ)) ^ (e (l u)))⁻¹)
        Filter.atTop (nhds (K_num * (K_den / Q ^ eTot)⁻¹)) :=
      (hprod_lim.inv₀ (div_ne_zero hKden_pos.ne' (pow_ne_zero _ hQ_pos.ne'))).const_mul K_num
    have htarget : K_num * (K_den / Q ^ eTot)⁻¹ = Q ^ eTot * K_num / K_den := by
      field_simp
    rw [htarget] at hinv_lim
    refine hinv_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [g]
    have hnpow : (n : ℝ) ^ eTot = ∏ u : Fin m, (n : ℝ) ^ (e (l u)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
    have hdiv_prod :
        (∏ u : Fin m, ((L u n - (eTot : ℝ) * (B : ℝ)) / (n : ℝ)) ^ (e (l u))) =
          (∏ u : Fin m, (L u n - (eTot : ℝ) * (B : ℝ)) ^ (e (l u))) / (n : ℝ) ^ eTot := by
      simp_rw [div_pow, Finset.prod_div_distrib, hnpow]
    rw [hdiv_prod]
    field_simp
  have hf_le : ∀ᶠ n in Filter.atTop,
      (maxSubCodeCard q k n e : ℝ) ≤ Q ^ n / g n + (m : ℝ) * Q ^ n / (n : ℝ) ^ (2 * eTot) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hL_ev, hg_pos] with n hn1 hLn hgn
    obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxSubCodeCard q k n e
    let w_u (u : Fin m) (σ : OrderedLetter q k) : ℕ := (singleCoordPerturbs q k σ (l u)).card
    let C₁ : Finset (OrderedSeq q k n) := C.filter fun c ↦
      ∀ u : Fin m, L u n ≤ ((∑ j : Fin n, w_u u (c j)) : ℝ)
    let C₂ : Finset (OrderedSeq q k n) := C \ C₁
    have hsplit : C.card = C₁.card + C₂.card := by
      have hsub : C₁ ⊆ C := Finset.filter_subset _ C
      exact (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
    have hC2_le : (C₂.card : ℝ) ≤ (m : ℝ) * Q ^ n / (n : ℝ) ^ (2 * eTot) := by
      let Bad (u : Fin m) : Finset (OrderedSeq q k n) :=
        Finset.univ.filter fun s : Fin n → OrderedLetter q k ↦
          ((∑ j : Fin n, w_u u (s j)) : ℝ) < L u n
      have hsub2 : C₂ ⊆ Finset.univ.biUnion Bad := by
        intro c hc
        have hnot := (Finset.mem_sdiff.mp hc).2
        simp only [C₁, Finset.mem_filter, (Finset.mem_sdiff.mp hc).1, true_and,
          not_forall, not_le] at hnot
        rcases hnot with ⟨u, hu⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hbad_le : ∀ u : Fin m, ((Bad u).card : ℝ) ≤ Q ^ n / (n : ℝ) ^ (2 * eTot) := by
        intro u
        have hB : ∀ σ : OrderedLetter q k, w_u u σ ≤ B := fun σ ↦
          card_singleCoordPerturbs_le (by omega) σ (l u)
        have hhoeff := card_sum_lt_le_of_bounded hn1 eTot (w_u u) hB
        rw [card_orderedLetter q k (by omega)] at hhoeff
        have hsub_u : Bad u ⊆ Finset.univ.filter fun s : Fin n → OrderedLetter q k ↦
            ((∑ j : Fin n, w_u u (s j)) : ℝ) <
              (n : ℝ) * (∑ x : OrderedLetter q k, (w_u u x : ℝ)) / Q -
                Real.sqrt ((eTot : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n) := by
          intro s hs
          have hlt := (Finset.mem_filter.mp hs).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hlt ?_⟩
          have hW_r : (W u : ℝ) ≤ ∑ x : OrderedLetter q k, (w_u u x : ℝ) := by
            exact_mod_cast hW_le u
          exact sub_le_sub_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_r (Nat.cast_nonneg _))
              hQ_pos.le) _
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_u)).trans hhoeff
      calc (C₂.card : ℝ) ≤ ((Finset.univ.biUnion Bad).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub2)
        _ ≤ ((∑ u : Fin m, (Bad u).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr Finset.card_biUnion_le
        _ = ∑ u : Fin m, ((Bad u).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _u : Fin m, Q ^ n / (n : ℝ) ^ (2 * eTot) :=
            Finset.sum_le_sum fun u _ ↦ hbad_le u
        _ = (m : ℝ) * Q ^ n / (n : ℝ) ^ (2 * eTot) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
    have hC1_le : (C₁.card : ℝ) ≤ Q ^ n / g n := by
      have hC1_code : IsSubCECC e C₁ := fun c₁ hc₁ c₂ hc₂ y hy₁ hy₂ ↦
        hC c₁ (Finset.filter_subset _ C hc₁) c₂ (Finset.filter_subset _ C hc₂) y hy₁ hy₂
      have hball_ge : ∀ c ∈ C₁, g n ≤ ((subBall e c).card : ℝ) := by
        intro c hc
        let P (u : Fin m) (j : Fin n) : Finset (OrderedLetter q k) :=
          singleCoordPerturbs q k (c j) (l u)
        have hB : ∀ u : Fin m, ∀ j : Fin n, (P u j).card ≤ B := fun u j ↦
          card_singleCoordPerturbs_le (by omega) (c j) (l u)
        let L_list : List (Fin m) := countList (fun u ↦ e (l u))
        have hL_len : L_list.length ≤ eTot := by rw [countList_length]
        have hL_cnt : ∀ u : Fin m, L_list.count u = e (l u) := countList_count _
        have hcard_tup := card_validTupleFinset_sum hB L_list eTot hL_len
        have hcard_ball := validTupleFinset_le_card_subBall c l P (fun _ _ ↦ Subset.rfl)
          L_list hL_cnt
        have hprod_tup :
            (∏ u : Fin m, ((∑ j : Fin n, (P u j).card) - eTot * B) ^ (e (l u))) ≤
              (subBall e c).card * (∏ u : Fin m, e (l u) ^ e (l u)) := by
          rw [← prod_map_countList (fun u ↦ e (l u))
            (fun u ↦ (∑ j : Fin n, (P u j).card) - eTot * B)]
          exact hcard_tup.trans hcard_ball
        have hfac_le : ∀ u : Fin m,
            L u n - (eTot : ℝ) * (B : ℝ) ≤
              (((∑ j : Fin n, (P u j).card) - eTot * B : ℕ) : ℝ) := by
          intro u
          have hcL : L u n ≤ ((∑ j : Fin n, (P u j).card : ℕ) : ℝ) := by
            simpa [w_u, P] using (Finset.mem_filter.mp hc).2 u
          have heB_le : eTot * B ≤ ∑ j : Fin n, (P u j).card := by
            have hlt : ((eTot * B : ℕ) : ℝ) < ((∑ j : Fin n, (P u j).card : ℕ) : ℝ) := by
              rw [Nat.cast_mul]
              exact (hLn u).trans_le hcL
            exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
          rw [Nat.cast_sub heB_le, Nat.cast_mul]
          exact sub_le_sub_right hcL _
        have hprod_r :
            (∏ u : Fin m, (L u n - (eTot : ℝ) * (B : ℝ)) ^ (e (l u))) ≤
              ((subBall e c).card : ℝ) * K_num := by
          calc (∏ u : Fin m, (L u n - (eTot : ℝ) * (B : ℝ)) ^ (e (l u)))
              ≤ ∏ u : Fin m,
                  ((((∑ j : Fin n, (P u j).card) - eTot * B : ℕ) : ℝ)) ^ (e (l u)) := by
                refine Finset.prod_le_prod₀ (fun u _ ↦
                  pow_nonneg (sub_nonneg.mpr (hLn u).le) _) fun u _ ↦ ?_
                exact pow_le_pow_left₀ (sub_nonneg.mpr (hLn u).le) (hfac_le u) _
            _ = ((∏ u : Fin m, ((∑ j : Fin n, (P u j).card) - eTot * B) ^ (e (l u)) : ℕ) : ℝ) := by
                push_cast; rfl
            _ ≤ (((subBall e c).card * (∏ u : Fin m, e (l u) ^ e (l u)) : ℕ) : ℝ) := by
                exact_mod_cast hprod_tup
            _ = ((subBall e c).card : ℝ) * K_num := by push_cast; rfl
        exact (div_le_iff₀ hKnum_pos).mpr hprod_r
      have hpack : (C₁.card : ℝ) * g n ≤ Q ^ n := by
        have hsum_balls : ∑ c ∈ C₁, (subBall e c).card = (C₁.biUnion (subBall e)).card :=
          (Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦
            pairwiseDisjoint_subBall hC1_code hc₁ hc₂ hne)).symm
        have hsum_r : ∑ _c ∈ C₁, g n ≤ (C₁.biUnion (subBall e)).card := by
          calc ∑ _c ∈ C₁, g n
              ≤ ∑ c ∈ C₁, ((subBall e c).card : ℝ) :=
                Finset.sum_le_sum fun c hc ↦ hball_ge c hc
            _ = ((∑ c ∈ C₁, (subBall e c).card : ℕ) : ℝ) := by push_cast; rfl
            _ = ((C₁.biUnion (subBall e)).card : ℝ) := by rw [hsum_balls]
        have huniv : ((C₁.biUnion (subBall e)).card : ℝ) ≤ Q ^ n := by
          have hcard_le := Finset.card_le_univ (C₁.biUnion (subBall e))
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            card_orderedLetter q k (by omega)] at hcard_le
          simpa [Q] using (show ((C₁.biUnion (subBall e)).card : ℝ) ≤
            (alphabetSize q k : ℝ) ^ n by exact_mod_cast hcard_le)
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum_r.trans huniv
      exact (le_div_iff₀ hgn).mpr hpack
    rw [← hC_card, hsplit, Nat.cast_add]
    exact add_le_add hC1_le hC2_le
  exact asymptotic_packing_of_tendsto hQ_pos hKnum_pos hKden_pos heTot_pos hg_pos hg_lim hf_le

end SharedConstructions

end Papers.arxiv_2602_16406
