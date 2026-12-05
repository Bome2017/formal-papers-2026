module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16810.LOPOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Order Prepending, Acceptance Structure (`lem:accept`), and Hitting Pairs (`lem:pairs`)

This module formalizes Section 4.1.1 (`Main.tex:760-863`) of `arXiv:2602.16810`:
* **Lemma 4.6 (`lem:accept`, `Main.tex:765-778`)**: acceptance characterization for orders starting
  with `0` or `[i, 0]`,
* permutation-prepending combinatorics (`permOfList`, `prependOrder`, `eq_of_prependOrder_eq`),
* `$z$-good` terms (`IsGoodFor`, `Main.tex:784-789`),
* **Observation (`hitting-count`, `Main.tex:836-847`)**: lower bound on symmetric hitting pairs,
* **Lemma 4.8 (`lem:pairs`, `Main.tex:797-862`)**: the hitting-pair warmup bound
  `4 * |R| / 5 ≤ |Multi|` for `10 * k ≤ n`.
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL

/-! ### Acceptance Structure (`lem:accept`) and Order-Prepending Combinatorics -/

/-- **Lemma 4.6 (`lem:accept`, `Main.tex:765-778`)**: For a canonical term `t` containing `0`
(element `1` of the paper):
1. Orders starting with `0` can only be accepted by terms with `t.list.head? = some 0`.
2. Orders starting with `i, 0` (`i ≠ 0`) can only be accepted by terms with either
   `(t.list.head? = some 0 ∧ i ∉ t.supp)` or `t.list.take 2 = [i, 0]`. -/
theorem lem_accept {n : ℕ} (hn : 0 < n) (t : NormTerm n) (h0 : (⟨0, hn⟩ : Fin n) ∈ t.supp) :
    (∀ σ : Equiv.Perm (Fin n), σ ⟨0, hn⟩ = ⟨0, hn⟩ → t.accepts σ →
      t.list.head? = some ⟨0, hn⟩) ∧
    (∀ (hn2 : 1 < n) (σ : Equiv.Perm (Fin n)) (i : Fin n),
      σ ⟨0, hn⟩ = i → σ ⟨1, hn2⟩ = ⟨0, hn⟩ → t.accepts σ →
      (t.list.head? = some ⟨0, hn⟩ ∧ i ∉ t.supp) ∨ t.list.take 2 = [i, ⟨0, hn⟩]) := by
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ t.list := (t.mem_supp_iff _).mp h0
  constructor
  · intro σ hσ0 hacc
    cases hl : t.list with
    | nil => simp [hl] at h0_mem
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq]
      by_contra hne
      rw [hl, List.mem_cons] at h0_mem
      have h0_rest : (⟨0, hn⟩ : Fin n) ∈ rest := h0_mem.resolve_left (Ne.symm hne)
      have hpw := NormTerm.accepts_pairwise hacc
      rw [hl, List.pairwise_cons] at hpw
      have hlt := hpw.1 ⟨0, hn⟩ h0_rest
      have hpos : σ.symm ⟨0, hn⟩ = ⟨0, hn⟩ := by
        calc σ.symm ⟨0, hn⟩ = σ.symm (σ ⟨0, hn⟩) := by rw [hσ0]
          _ = ⟨0, hn⟩ := Equiv.symm_apply_apply σ _
      rw [hpos] at hlt
      have : (σ.symm a).1 < 0 := hlt
      omega
  · intro hn2 σ i hσ0 hσ1 hacc
    have hi_pos : σ.symm i = ⟨0, hn⟩ := by
      calc σ.symm i = σ.symm (σ ⟨0, hn⟩) := by rw [hσ0]
        _ = ⟨0, hn⟩ := Equiv.symm_apply_apply σ _
    have h0_pos : σ.symm ⟨0, hn⟩ = ⟨1, hn2⟩ := by
      calc σ.symm ⟨0, hn⟩ = σ.symm (σ ⟨1, hn2⟩) := by rw [hσ1]
        _ = ⟨1, hn2⟩ := Equiv.symm_apply_apply σ _
    cases hl : t.list with
    | nil => simp [hl] at h0_mem
    | cons a rest =>
      have hpw := NormTerm.accepts_pairwise hacc
      rw [hl, List.pairwise_cons] at hpw
      by_cases ha0 : a = ⟨0, hn⟩
      · subst ha0
        left
        refine ⟨by simp, fun hi_supp => ?_⟩
        have hi_mem : i ∈ ⟨0, hn⟩ :: rest := by rw [← hl]; exact (t.mem_supp_iff _).mp hi_supp
        have hi_ne : i ≠ ⟨0, hn⟩ := by
          intro h; subst h; rw [hi_pos] at h0_pos
          have := congrArg Fin.val h0_pos; simp at this
        have hi_rest : i ∈ rest := (List.mem_cons.mp hi_mem).resolve_left hi_ne
        have hlt := hpw.1 i hi_rest
        rw [hi_pos, h0_pos] at hlt
        have : (1 : ℕ) < 0 := hlt
        omega
      · right
        rw [hl, List.mem_cons] at h0_mem
        have h0_rest : (⟨0, hn⟩ : Fin n) ∈ rest := h0_mem.resolve_left (Ne.symm ha0)
        have ha_lt : σ.symm a < ⟨1, hn2⟩ := h0_pos ▸ hpw.1 ⟨0, hn⟩ h0_rest
        have ha_pos0 : σ.symm a = ⟨0, hn⟩ := by
          have h1 : (σ.symm a).1 < 1 := ha_lt
          exact Fin.ext (Nat.lt_one_iff.mp h1)
        have hai : a = i := σ.symm.injective (ha_pos0.trans hi_pos.symm)
        subst hai
        cases hrest : rest with
        | nil => simp [hrest] at h0_rest
        | cons b tail =>
          simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, true_and, and_true]
          by_contra hb0
          rw [hrest, List.mem_cons] at h0_rest
          have h0_tail : (⟨0, hn⟩ : Fin n) ∈ tail := h0_rest.resolve_left (Ne.symm hb0)
          rw [hrest, List.pairwise_cons] at hpw
          have hb_gt : ⟨0, hn⟩ < σ.symm b := hi_pos ▸ hpw.1 b List.mem_cons_self
          have hb_lt : σ.symm b < ⟨1, hn2⟩ := h0_pos ▸ hpw.2.1 ⟨0, hn⟩ h0_tail
          have h1 : (0 : ℕ) < (σ.symm b).1 := hb_gt
          have h2 : (σ.symm b).1 < 1 := hb_lt
          omega

/-- Construct a permutation `Equiv.Perm (Fin n)` from a `Nodup` list of length `n`. -/
noncomputable def permOfList {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup) (hlen : l.length = n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k : Fin n => l[k.1]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => by
        ext
        exact (List.Nodup.getElem_inj_iff hnd).mp hij, rfl⟩)

/-- The list of elements of `permOfList l hnd hlen` is `l`. -/
theorem map_finRange_permOfList {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup) (hlen : l.length = n) :
    (List.finRange n).map (permOfList l hnd hlen) = l := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  simp [permOfList]

/-- Prepend a `Nodup` prefix `pref` to the front of a total order `σ`, preserving the relative
order of all remaining elements. -/
noncomputable def prependOrder {n : ℕ} (pref : List (Fin n)) (hpref : pref.Nodup)
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let tail := ((List.finRange n).map σ).filter fun x => decide (x ∉ pref)
  have hnd : (pref ++ tail).Nodup := by
    rw [List.nodup_append]
    refine ⟨hpref, ((List.nodup_finRange n).map σ.injective).filter _, fun a ha b hb heq => ?_⟩
    subst heq
    have hb' := (List.mem_filter.mp hb).2
    exact (decide_eq_true_eq.mp hb') ha
  have hlen : (pref ++ tail).length = n := by
    have hperm : (pref ++ tail).Perm ((List.finRange n).map σ) := by
      refine (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange n).map σ.injective)).mpr
        fun a => ?_
      simp only [tail, List.mem_append, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · intro _; exact ⟨σ.symm a, σ.apply_symm_apply a⟩
      · intro _
        by_cases ha : a ∈ pref
        · exact Or.inl ha
        · exact Or.inr ⟨⟨σ.symm a, σ.apply_symm_apply a⟩, ha⟩
    rw [hperm.length_eq, List.length_map, List.length_finRange]
  permOfList (pref ++ tail) hnd hlen

/-- The list of elements of `prependOrder pref hpref σ`. -/
theorem map_finRange_prependOrder {n : ℕ} (pref : List (Fin n)) (hpref : pref.Nodup)
    (σ : Equiv.Perm (Fin n)) :
    (List.finRange n).map (prependOrder pref hpref σ) =
      pref ++ ((List.finRange n).map σ).filter fun x => decide (x ∉ pref) := by
  unfold prependOrder
  exact map_finRange_permOfList _ _ _

/-- Evaluating `prependOrder` on an index inside `pref` gives that prefix element. -/
theorem prependOrder_apply_lt {n : ℕ} (pref : List (Fin n)) (hpref : pref.Nodup)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.1 < pref.length) :
    prependOrder pref hpref σ k = pref[k.1]'hk := by
  simp only [prependOrder, permOfList, Equiv.ofBijective_apply]
  exact List.getElem_append_left hk

/-- Restricting `prependOrder pref hpref σ` to a set `S` is filtering `pref ++ rest` by `S`. -/
theorem restrictOrder_prependOrder {n : ℕ} (pref : List (Fin n)) (hpref : pref.Nodup)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (restrictOrder (prependOrder pref hpref σ) S).list =
      pref.filter (fun x => decide (x ∈ S)) ++
        (((List.finRange n).map σ).filter fun x => decide (x ∉ pref)).filter
          (fun x => decide (x ∈ S)) := by
  rw [restrictOrder_list, map_finRange_prependOrder, List.filter_append]

/-- If `S` is disjoint from `pref`, restricting `prependOrder pref hpref σ` to `S` equals
`restrictOrder σ S`. -/
theorem restrictOrder_prependOrder_of_disjoint {n : ℕ} (pref : List (Fin n)) (hpref : pref.Nodup)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hdisj : ∀ a ∈ pref, a ∉ S) :
    restrictOrder (prependOrder pref hpref σ) S = restrictOrder σ S := by
  ext1
  rw [restrictOrder_prependOrder]
  have h1 : pref.filter (fun x => decide (x ∈ S)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simpa using hdisj a ha
  rw [h1, List.nil_append, restrictOrder_list, List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  by_cases haS : a ∈ S
  · have hap : a ∉ pref := fun hp => hdisj a hp haS
    simp [haS, hap]
  · simp [haS]

/-- Filtering `prependOrder` onto `S` depends only on the `S`-elements of `pref` and their order. -/
theorem restrictOrder_prependOrder_insert_unused {n : ℕ}
    (pref₁ pref₂ : List (Fin n)) (hp1 : pref₁.Nodup) (hp2 : pref₂.Nodup)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hfilt : pref₁.filter (fun x => decide (x ∈ S)) = pref₂.filter (fun x => decide (x ∈ S)))
    (hdiff : ∀ x ∈ S, (x ∈ pref₁ ↔ x ∈ pref₂)) :
    restrictOrder (prependOrder pref₁ hp1 σ) S = restrictOrder (prependOrder pref₂ hp2 σ) S := by
  ext1
  rw [restrictOrder_prependOrder, restrictOrder_prependOrder, hfilt]
  congr 1
  rw [List.filter_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases hxS : x ∈ S
  · simp [hxS, hdiff x hxS]
  · simp [hxS]

/-- If `σ` already starts with `0`, prepending `[0]` fixes `σ`. -/
theorem prependOrder_singleton_zero {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hσ0 : σ ⟨0, hn⟩ = ⟨0, hn⟩) :
    prependOrder [⟨0, hn⟩] (by simp) σ = σ := by
  have hm : (List.finRange n).map σ =
      ⟨0, hn⟩ :: ((List.finRange n).map σ).filter
        fun x => decide (x ∉ ([⟨0, hn⟩] : List (Fin n))) := by
    have hne0 : (List.finRange n).map σ ≠ [] := by simp [Nat.ne_of_gt hn]
    cases hL : (List.finRange n).map σ with
    | nil => exact (hne0 hL).elim
    | cons head tail =>
      have hhd : head = ⟨0, hn⟩ := by
        have h0 := congrArg (fun l => l[0]?) hL
        have hlen : 0 < ((List.finRange n).map σ).length := by simp [hn]
        rw [List.getElem?_eq_getElem hlen] at h0
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hσ0,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      subst hhd
      have hnd : (⟨0, hn⟩ :: tail).Nodup := hL ▸ (List.nodup_finRange n).map σ.injective
      have hnot : (⟨0, hn⟩ : Fin n) ∉ tail := (List.nodup_cons.mp hnd).1
      have hft : tail.filter (fun x => decide (x ∉ ([⟨0, hn⟩] : List (Fin n)))) = tail :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true fun h => by
          rw [List.mem_singleton.mp h] at hx
          exact hnot hx
      rw [List.filter_cons]
      have h0in : decide ((⟨0, hn⟩ : Fin n) ∉ ([⟨0, hn⟩] : List (Fin n))) = false := by simp
      rw [h0in]
      simp only [Bool.false_eq_true, ↓reduceIte, hft]
  have hmaps : (List.finRange n).map (prependOrder [⟨0, hn⟩] (by simp) σ) =
      (List.finRange n).map σ := by
    rw [map_finRange_prependOrder]
    exact hm.symm
  apply Equiv.ext
  intro idx
  have hi := congrArg (fun l => l[idx.1]?) hmaps
  have hlen1 : idx.1 < ((List.finRange n).map (prependOrder [⟨0, hn⟩] (by simp) σ)).length := by
    simp [idx.2]
  have hlen2 : idx.1 < ((List.finRange n).map σ).length := by simp [idx.2]
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hi
  simpa using hi

private theorem filter_eq_of_mask_eq {α : Type*} (Q : α → Bool) :
    ∀ (l₁ l₂ : List α),
      l₁.length = l₂.length →
      (∀ (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), Q l₁[k] = Q l₂[k]) →
      l₁.filter Q = l₂.filter Q →
      ∀ (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), Q l₁[k] = true → l₁[k] = l₂[k]
  | [], _, _, _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | x₁ :: l₁, x₂ :: l₂, hlen, hQ, hfilt, k, h1, h2, hQk => by
    have hQ0 : Q x₁ = Q x₂ := hQ 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hlen' : l₁.length = l₂.length := Nat.succ.inj hlen
    have hQ' : ∀ (j : ℕ) (hj1 : j < l₁.length) (hj2 : j < l₂.length), Q l₁[j] = Q l₂[j] :=
      fun j hj1 hj2 => hQ (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
    cases hx1 : Q x₁
    · have hx2 : Q x₂ = false := hQ0.symm.trans hx1
      simp only [List.filter_cons, hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hfilt
      cases k with
      | zero => simp [hx1] at hQk
      | succ j =>
        exact filter_eq_of_mask_eq Q l₁ l₂ hlen' hQ' hfilt j
          (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hQk
    · have hx2 : Q x₂ = true := hQ0.symm.trans hx1
      simp only [List.filter_cons, hx1, hx2, ↓reduceIte, List.cons.injEq] at hfilt
      cases k with
      | zero => exact hfilt.1
      | succ j =>
        exact filter_eq_of_mask_eq Q l₁ l₂ hlen' hQ' hfilt.2 j
          (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hQk

/-- General injectivity lemma for `prependOrder`: if two permutations have the same `prependOrder`
for a prefix `pref` and assign the same positions to every element of `pref`, they are equal. -/
theorem eq_of_prependOrder_eq {n : ℕ} (pref : List (Fin n)) (hpref : pref.Nodup)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hpos : ∀ a ∈ pref, σ₁.symm a = σ₂.symm a)
    (hpre : prependOrder pref hpref σ₁ = prependOrder pref hpref σ₂) : σ₁ = σ₂ := by
  have hlist : ((List.finRange n).map σ₁).filter (fun x => decide (x ∉ pref)) =
      ((List.finRange n).map σ₂).filter (fun x => decide (x ∉ pref)) := by
    have hm := congrArg (fun π : Equiv.Perm (Fin n) => (List.finRange n).map π) hpre
    rw [map_finRange_prependOrder, map_finRange_prependOrder] at hm
    exact List.append_cancel_left hm
  let P : Fin n → Bool := fun x => decide (x ∉ pref)
  have hP_pos : ∀ k : Fin n, P (σ₁ k) = P (σ₂ k) := by
    intro k
    simp only [P, decide_eq_decide]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have hk : k = σ₁.symm (σ₁ k) := (Equiv.symm_apply_apply σ₁ k).symm
      rw [hk, hpos (σ₁ k) h, Equiv.apply_symm_apply]
      exact h
    · have hk : k = σ₂.symm (σ₂ k) := (Equiv.symm_apply_apply σ₂ k).symm
      rw [hk, ← hpos (σ₂ k) h, Equiv.apply_symm_apply]
      exact h
  apply Equiv.ext
  intro k
  by_cases hPk : P (σ₁ k) = true
  · have := filter_eq_of_mask_eq P ((List.finRange n).map σ₁) ((List.finRange n).map σ₂)
      (by simp) (fun j hj1 _ => by
        have hj : j < n := by simpa using hj1
        simpa using hP_pos ⟨j, hj⟩)
      hlist k.1 (by simp) (by simp) (by simpa using hPk)
    simpa using this
  · have hmem : σ₁ k ∈ pref := by simpa [P] using hPk
    have hk : k = σ₁.symm (σ₁ k) := (Equiv.symm_apply_apply σ₁ k).symm
    conv_rhs => rw [hk, hpos (σ₁ k) hmem, Equiv.apply_symm_apply]

/-! ### `$z$-Good` Terms, Hitting-Pair Observation, and Warmup (`lem:pairs`) -/

/-- A canonical term `t` is `σ`-good for `i` (`Main.tex:784-789`, where `σ` starts with `0` and
`i ≠ 0`): `t.list.take 2 = [i, 0]` and `t` accepts `prependOrder [i, 0] _ σ`. -/
@[expose] def IsGoodFor {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i ≠ ⟨0, hn⟩)
    (t : NormTerm n) : Prop :=
  t.list.take 2 = [i, ⟨0, hn⟩] ∧
    t.accepts (prependOrder [i, ⟨0, hn⟩] (by simp [hi]) σ)

/-- **Observation (`hitting-count`, `Main.tex:836-847`)**: Any irreflexive `{0, 1}`-relation `H`
on a finite set `U` of size `m` with `q` `1`-entries contains at least `q - m.choose 2` unordered
hitting pairs `{i, j}` (where both `H i j` and `H j i` hold). -/
theorem obs_hittingCount {α : Type*} [Fintype α] [DecidableEq α]
    (H : α → α → Bool) (hirrefl : ∀ a, H a a = false) :
    (Finset.univ.filter fun p : α × α => H p.1 p.2 = true).card ≤
      (Fintype.card α).choose 2 +
        ((Finset.univ : Finset α).powersetCard 2 |>.filter fun e : Finset α =>
          ∀ a ∈ e, ∀ b ∈ e, a ≠ b → H a b = true).card := by
  classical
  let E : Finset (Finset α) := (Finset.univ : Finset α).powersetCard 2
  let P : Finset (α × α) := Finset.univ.filter fun p => H p.1 p.2 = true
  let Hit : Finset (Finset α) :=
    E.filter fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → H a b = true
  have hmaps : ∀ p ∈ P, ({p.1, p.2} : Finset α) ∈ E := by
    intro p hp
    have hHp : H p.1 p.2 = true := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := by
      intro heq; rw [heq, hirrefl] at hHp; exact Bool.false_ne_true hHp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => ({p.1, p.2} : Finset α)) hmaps]
  have hfiber_le : ∀ e ∈ E,
      (P.filter fun p => ({p.1, p.2} : Finset α) = e).card ≤ 1 + if e ∈ Hit then 1 else 0 := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    have hsub : P.filter (fun p => ({p.1, p.2} : Finset α) = {a, b}) ⊆ {(a, b), (b, a)} := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hHp : H p.1 p.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hpne : p.1 ≠ p.2 := by
        intro heq; rw [heq, hirrefl] at hHp; exact Bool.false_ne_true hHp
      have h1 : p.1 ∈ ({a, b} : Finset α) := hp' ▸ Finset.mem_insert_self p.1 _
      have h2 : p.2 ∈ ({a, b} : Finset α) :=
        hp' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hpne (h1.trans h2.symm)).elim
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2
      · exact (hpne (h1.trans h2.symm)).elim
    by_cases hhit : ({a, b} : Finset α) ∈ Hit
    · simp only [hhit, ↓reduceIte]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [hhit, ↓reduceIte, Nat.add_zero]
      have hnot : ¬ (H a b = true ∧ H b a = true) := by
        rintro ⟨h1, h2⟩
        apply hhit
        refine Finset.mem_filter.mpr ⟨he, fun x hx y hy hxy => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact h1
        · exact h2
        · exact (hxy rfl).elim
      by_cases habT : H a b = true
      · have hbaF : H b a ≠ true := fun h => hnot ⟨habT, h⟩
        have hsub1 : P.filter (fun p => ({p.1, p.2} : Finset α) = {a, b}) ⊆ {(a, b)} := by
          intro p hp
          rcases Finset.mem_insert.mp (hsub hp) with h | h
          · exact Finset.mem_singleton.mpr h
          · have hpba := Finset.mem_singleton.mp h
            have hHp : H p.1 p.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [hpba] at hHp
            exact (hbaF hHp).elim
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : P.filter (fun p => ({p.1, p.2} : Finset α) = {a, b}) ⊆ {(b, a)} := by
          intro p hp
          rcases Finset.mem_insert.mp (hsub hp) with h | h
          · have hHp : H p.1 p.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [h] at hHp
            exact (habT hHp).elim
          · exact h
        exact (Finset.card_le_card hsub1).trans (by simp)
  calc ∑ e ∈ E, (P.filter fun p => ({p.1, p.2} : Finset α) = e).card
      ≤ ∑ e ∈ E, (1 + if e ∈ Hit then 1 else 0) := Finset.sum_le_sum hfiber_le
    _ = E.card + (E.filter (· ∈ Hit)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
          Nat.cast_id]
    _ = (Fintype.card α).choose 2 + Hit.card := by
        have hE : E.card = (Fintype.card α).choose 2 := by
          simp [E, Finset.card_powersetCard]
        have hH : E.filter (· ∈ Hit) = Hit := by
          ext e; simp only [Finset.mem_filter, Hit]; tauto
        rw [hE, hH]

/-- **Lemma 4.8 (`lem:pairs`, `Main.tex:797-862`)**: Let `N` be a normalized DNF of support size `k`
that weakens `M_0` on total orders (for `n ≥ 2`), and let `R` be the set of total orders rejected
by `N`. If `10 * k ≤ n`, then at least `4 * |R| / 5` total orders are accepted by more than one
term of `N`. -/
theorem lem_pairs {n : ℕ} (hn2 : 2 ≤ n) (k : ℕ) (N : List (NormTerm n))
    (hN : IsNormalizedDNF n (by omega) k N)
    (hW : IsOrderWeakeningM0 (by omega) N)
    (hk : 10 * k ≤ n) :
    (4 : ℝ) * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      normAccCount N σ = 0).card : ℝ) / 5 ≤
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      2 ≤ normAccCount N σ).card : ℝ) := by
  classical
  have hn : 0 < n := by omega
  let R : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => normAccCount N σ = 0
  let Multi : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => 2 ≤ normAccCount N σ
  rcases R.eq_empty_or_nonempty with hR_empty | hR_ne
  · change (4 : ℝ) * (R.card : ℝ) / 5 ≤ (Multi.card : ℝ)
    rw [hR_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
    exact Nat.cast_nonneg _
  have hN_ne : N ≠ [] := by
    intro hNil
    let τ := Equiv.swap (⟨0, hn⟩ : Fin n) ⟨1, hn2⟩
    have hτ0 : τ ⟨0, hn⟩ ≠ ⟨0, hn⟩ := by simp [τ, Fin.ext_iff]
    have hNτ := hW τ hτ0
    simp [hNil, normDNFToDNF_eq] at hNτ
  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil N hN_ne
  have hk_pos : 1 ≤ k := by
    have ⟨h0, hlen⟩ := hN t₀ ht₀
    have hcard_pos : 0 < t₀.supp.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩
    rw [NormTerm.card_supp, hlen] at hcard_pos
    omega
  have hn10 : 10 ≤ n := by omega
  have hR_starts0 : ∀ σ ∈ R, σ ⟨0, hn⟩ = ⟨0, hn⟩ := by
    intro σ hσ
    by_contra hne
    have hNσ := hW σ hne
    rw [normDNFToDNF_eq, DNF.eval_eq_true_iff] at hNσ
    obtain ⟨u, hu, hux⟩ := hNσ
    obtain ⟨t, htN, rfl⟩ := List.mem_map.mp hu
    have hacc : t.accepts σ := (t.eval_toTerm_orderToAssign_iff σ).mp hux
    have hpos : 0 < normAccCount N σ := by
      rw [normAccCount_eq]
      exact List.countP_pos_iff.mpr ⟨t, htN, decide_eq_true hacc⟩
    have h0 : normAccCount N σ = 0 := (Finset.mem_filter.mp hσ).2
    omega
  let U := { x : Fin n // x ≠ ⟨0, hn⟩ }
  have hcardU : Fintype.card U = n - 1 := by
    have : Fintype.card U = (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hex_good : ∀ σ ∈ R, ∀ a : U, ∃ t ∈ N, IsGoodFor hn σ a.1 a.2 t := by
    intro σ hσ a
    let π := prependOrder [a.1, ⟨0, hn⟩] (by simp [a.2]) σ
    have hπ0 : π ⟨0, hn⟩ = a.1 := prependOrder_apply_lt _ _ σ ⟨0, hn⟩ (by simp)
    have hπ1 : π ⟨1, hn2⟩ = ⟨0, hn⟩ := prependOrder_apply_lt _ _ σ ⟨1, hn2⟩ (by simp)
    have hNπ := hW π (by rw [hπ0]; exact a.2)
    rw [normDNFToDNF_eq, DNF.eval_eq_true_iff] at hNπ
    obtain ⟨u, hu, hux⟩ := hNπ
    obtain ⟨t, htN, rfl⟩ := List.mem_map.mp hu
    have hacc : t.accepts π := (t.eval_toTerm_orderToAssign_iff π).mp hux
    rcases (lem_accept hn t (hN t htN).1).2 hn2 π a.1 hπ0 hπ1 hacc with ⟨_, ha_not⟩ | htake
    · have hrest : restrictOrder π t.supp = restrictOrder σ t.supp := by
        rw [← prependOrder_singleton_zero hn σ (hR_starts0 σ hσ)]
        refine restrictOrder_prependOrder_insert_unused [a.1, ⟨0, hn⟩] [⟨0, hn⟩]
          (by simp [a.2]) (by simp) σ t.supp ?_ ?_
        · simp [List.filter_cons, ha_not]
        · intro x hx
          have hxa : x ≠ a.1 := fun h => ha_not (h ▸ hx)
          simp [hxa]
      have hacc_σ : t.accepts σ := by
        rw [t.accepts_iff_eq_restrictOrder σ rfl, ← hrest,
          ← t.accepts_iff_eq_restrictOrder π rfl]
        exact hacc
      have hpos : 0 < normAccCount N σ := by
        rw [normAccCount_eq]
        exact List.countP_pos_iff.mpr ⟨t, htN, decide_eq_true hacc_σ⟩
      have h0 : normAccCount N σ = 0 := (Finset.mem_filter.mp hσ).2
      omega
    · exact ⟨t, htN, htake, hacc⟩
  let H (σ : Equiv.Perm (Fin n)) (a b : U) : Bool :=
    decide (a ≠ b ∧ ∃ t ∈ N, IsGoodFor hn σ a.1 a.2 t ∧ b.1 ∉ t.supp)
  let Gen (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ.filter fun p : U × U => H σ p.1 p.2 = true ∧ H σ p.2 p.1 = true).image
      fun p => if h : p.1 ≠ p.2 then
        prependOrder [p.1.1, p.2.1, ⟨0, hn⟩] (by simp [Subtype.ext_iff.not.mp h, p.1.2, p.2.2]) σ
      else σ
  have hGen_sub : ∀ σ ∈ R, Gen σ ⊆ Multi := by
    intro σ _ ω hω
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
    simp only [H, decide_eq_true_eq] at h1 h2
    obtain ⟨hab, t₁, ht₁N, hg₁, hb_not⟩ := h1
    obtain ⟨_, t₂, ht₂N, hg₂, ha_not⟩ := h2
    have hite : (if h : a ≠ b then
        prependOrder [a.1, b.1, ⟨0, hn⟩] (by simp [Subtype.ext_iff.not.mp h, a.2, b.2]) σ
      else σ) = prependOrder [a.1, b.1, ⟨0, hn⟩]
        (by simp [Subtype.ext_iff.not.mp hab, a.2, b.2]) σ := by
      split_ifs
      rfl
    rw [hite]
    have hab' : a.1 ≠ b.1 := Subtype.ext_iff.not.mp hab
    let ω' := prependOrder [a.1, b.1, ⟨0, hn⟩] (by simp [hab', a.2, b.2]) σ
    have hacc₁ : t₁.accepts ω' := by
      have hrest : restrictOrder ω' t₁.supp =
          restrictOrder (prependOrder [a.1, ⟨0, hn⟩] (by simp [a.2]) σ) t₁.supp := by
        refine restrictOrder_prependOrder_insert_unused _ _ _ _ σ t₁.supp ?_ ?_
        · simp [List.filter_cons, hb_not]
        · intro x hx
          have hxb : x ≠ b.1 := fun h => hb_not (h ▸ hx)
          simp [hxb]
      rw [t₁.accepts_iff_eq_restrictOrder ω' rfl, hrest, ← t₁.accepts_iff_eq_restrictOrder _ rfl]
      exact hg₁.2
    have hacc₂ : t₂.accepts ω' := by
      have hrest : restrictOrder ω' t₂.supp =
          restrictOrder (prependOrder [b.1, ⟨0, hn⟩] (by simp [b.2]) σ) t₂.supp := by
        refine restrictOrder_prependOrder_insert_unused _ _ _ _ σ t₂.supp ?_ ?_
        · simp [List.filter_cons, ha_not]
        · intro x hx
          have hxa : x ≠ a.1 := fun h => ha_not (h ▸ hx)
          simp [hxa]
      rw [t₂.accepts_iff_eq_restrictOrder ω' rfl, hrest, ← t₂.accepts_iff_eq_restrictOrder _ rfl]
      exact hg₂.2
    have ht_ne : t₁ ≠ t₂ := by
      intro heq
      subst heq
      have h12 := hg₁.1.symm.trans hg₂.1
      simp only [List.cons.injEq] at h12
      exact hab' h12.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcnt : ∀ (L : List (NormTerm n)), t₁ ∈ L → t₂ ∈ L → t₁ ≠ t₂ →
        t₁.accepts ω' → t₂.accepts ω' → 2 ≤ L.countP fun t => decide (t.accepts ω') := by
      intro L
      induction L with
      | nil => intro h; simp at h
      | cons x L ih =>
        intro h1 h2 hne ha1 ha2
        rw [List.countP_cons]
        rcases List.mem_cons.mp h1 with rfl | h1L
        · have h2L : t₂ ∈ L := (List.mem_cons.mp h2).resolve_left (Ne.symm hne)
          have hpos : 1 ≤ L.countP fun t => decide (t.accepts ω') :=
            List.countP_pos_iff.mpr ⟨t₂, h2L, decide_eq_true ha2⟩
          rw [decide_eq_true ha1]
          simp only [↓reduceIte]
          omega
        · rcases List.mem_cons.mp h2 with rfl | h2L
          · have hpos : 1 ≤ L.countP fun t => decide (t.accepts ω') :=
              List.countP_pos_iff.mpr ⟨t₁, h1L, decide_eq_true ha1⟩
            rw [decide_eq_true ha2]
            simp only [↓reduceIte]
            omega
          · have := ih h1L h2L hne ha1 ha2
            omega
    rw [normAccCount_eq]
    exact hcnt N ht₁N ht₂N ht_ne hacc₁ hacc₂
  have hGen_card : ∀ σ ∈ R,
      2 * ((n - 1) * (n - k) - (n - 1).choose 2) ≤ (Gen σ).card := by
    intro σ hσ
    let P_hit : Finset (U × U) :=
      Finset.univ.filter fun p => H σ p.1 p.2 = true ∧ H σ p.2 p.1 = true
    have hinj : Set.InjOn (fun p : U × U => if h : p.1 ≠ p.2 then
        prependOrder [p.1.1, p.2.1, ⟨0, hn⟩] (by simp [Subtype.ext_iff.not.mp h, p.1.2, p.2.2]) σ
        else σ) P_hit := by
      intro p hp q hq heq
      have hpne : p.1 ≠ p.2 := by
        have := (Finset.mem_filter.mp hp).2.1
        simp only [H, decide_eq_true_eq] at this; exact this.1
      have hqne : q.1 ≠ q.2 := by
        have := (Finset.mem_filter.mp hq).2.1
        simp only [H, decide_eq_true_eq] at this; exact this.1
      dsimp only at heq
      split_ifs at heq
      have h0 : p.1.1 = q.1.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨0, hn⟩) heq
        simpa [prependOrder_apply_lt] using this
      have h1' : p.2.1 = q.2.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨1, hn2⟩) heq
        simpa [prependOrder_apply_lt] using this
      exact Prod.ext (Subtype.ext h0) (Subtype.ext h1')
    have hGen_eq : (Gen σ).card = P_hit.card := Finset.card_image_of_injOn hinj
    rw [hGen_eq]
    let Hit : Finset (Finset U) :=
      (Finset.univ : Finset U).powersetCard 2 |>.filter fun e =>
        ∀ a ∈ e, ∀ b ∈ e, a ≠ b → H σ a b = true
    have hP_hit_eq : P_hit.card = 2 * Hit.card := by
      have hmaps : ∀ p ∈ P_hit, ({p.1, p.2} : Finset U) ∈ Hit := by
        intro p hp
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        have hpne : p.1 ≠ p.2 := by simp only [H, decide_eq_true_eq] at h1; exact h1.1
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hpne⟩,
            fun a ha b hb hab => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact h1
        · exact h2
        · exact (hab rfl).elim
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : U × U => ({p.1, p.2} : Finset U)) hmaps]
      have hfib : ∀ e ∈ Hit, (P_hit.filter fun p => ({p.1, p.2} : Finset U) = e).card = 2 := by
        intro e he
        obtain ⟨heE, heH⟩ := Finset.mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp heE).2
        have hEq : P_hit.filter (fun p => ({p.1, p.2} : Finset U) = {a, b}) = {(a, b), (b, a)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P_hit,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨h1, _⟩, hp_eq⟩
            have hpne : p.1 ≠ p.2 := by simp only [H, decide_eq_true_eq] at h1; exact h1.1
            have h1m : p.1 ∈ ({a, b} : Finset U) := hp_eq ▸ Finset.mem_insert_self _ _
            have h2m : p.2 ∈ ({a, b} : Finset U) :=
              hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
            rcases h1m with h1m | h1m <;> rcases h2m with h2m | h2m
            · exact (hpne (h1m.trans h2m.symm)).elim
            · left; exact Prod.ext h1m h2m
            · right; exact Prod.ext h1m h2m
            · exact (hpne (h1m.trans h2m.symm)).elim
          · rintro (rfl | rfl)
            · refine ⟨⟨heH a (Finset.mem_insert_self _ _) b
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hab,
                heH b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) a
                (Finset.mem_insert_self _ _) (Ne.symm hab)⟩, rfl⟩
            · refine ⟨⟨heH b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) a
                (Finset.mem_insert_self _ _) (Ne.symm hab),
                heH a (Finset.mem_insert_self _ _) b
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hab⟩, Finset.pair_comm _ _⟩
        rw [hEq, Finset.card_pair]
        intro h
        exact hab (congrArg Prod.fst h)
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hP_hit_eq]
    have hq_ge : (n - 1) * (n - k) ≤
        (Finset.univ.filter fun p : U × U => H σ p.1 p.2 = true).card := by
      have hsplit : (Finset.univ.filter fun p : U × U => H σ p.1 p.2 = true).card =
          ∑ a : U, (Finset.univ.filter fun b : U => H σ a b = true).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
      rw [hsplit]
      have hrow : ∀ a : U, n - k ≤ (Finset.univ.filter fun b : U => H σ a b = true).card := by
        intro a
        obtain ⟨t, htN, hg⟩ := hex_good σ hσ a
        have hsub : (Finset.univ.filter fun b : U => b.1 ∉ t.supp) ⊆
            (Finset.univ.filter fun b : U => H σ a b = true) := by
          intro b hb
          have hb_not : b.1 ∉ t.supp := (Finset.mem_filter.mp hb).2
          have ha_mem : a.1 ∈ t.supp := by
            have h1 : a.1 ∈ t.list.take 2 := by rw [hg.1]; exact List.mem_cons_self
            exact (t.mem_supp_iff _).mpr (List.mem_of_mem_take h1)
          have hne : a ≠ b := fun h => hb_not (h ▸ ha_mem)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [H, decide_eq_true_eq]
          exact ⟨hne, t, htN, hg, hb_not⟩
        refine le_trans ?_ (Finset.card_le_card hsub)
        have hbij : (Finset.univ.filter fun b : U => b.1 ∉ t.supp).card =
            (Finset.univ \ t.supp).card := by
          refine Finset.card_bij (fun b _ => b.1) (fun b hb => ?_) (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ?_)
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
          · have hx_not : x ∉ t.supp := (Finset.mem_sdiff.mp hx).2
            have hx0 : x ≠ ⟨0, hn⟩ := fun h => hx_not (h ▸ (hN t htN).1)
            exact ⟨⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_not⟩, rfl⟩
        rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          NormTerm.card_supp, (hN t htN).2]
      calc (n - 1) * (n - k)
          = ∑ _a : U, (n - k) := by rw [Finset.sum_const, Finset.card_univ, hcardU, smul_eq_mul]
        _ ≤ ∑ a : U, (Finset.univ.filter fun b : U => H σ a b = true).card :=
            Finset.sum_le_sum fun a _ => hrow a
    have hhit_bound : (Finset.univ.filter fun p : U × U => H σ p.1 p.2 = true).card ≤
        (n - 1).choose 2 + Hit.card := by
      have h0 := obs_hittingCount (H σ) (fun a => by simp [H])
      rwa [hcardU] at h0
    omega
  have hfiber_le : ∀ ω ∈ Multi,
      (R.filter fun σ => ω ∈ Gen σ).card ≤ (n - 1) * (n - 2) := by
    intro ω _
    let Fib := R.filter fun σ => ω ∈ Gen σ
    change Fib.card ≤ (n - 1) * (n - 2)
    rcases Fib.eq_empty_or_nonempty with hfe | ⟨σ₀, hσ₀⟩
    · rw [hfe, Finset.card_empty]; exact Nat.zero_le _
    have hω_in : ω ∈ Gen σ₀ := (Finset.mem_filter.mp hσ₀).2
    obtain ⟨⟨a₀, b₀⟩, hp₀, hω_eq⟩ := Finset.mem_image.mp hω_in
    have hab₀ : a₀ ≠ b₀ := by
      have := (Finset.mem_filter.mp hp₀).2.1
      simp only [H, decide_eq_true_eq] at this; exact this.1
    have hω_eq' : prependOrder [a₀.1, b₀.1, ⟨0, hn⟩]
        (by simp [Subtype.ext_iff.not.mp hab₀, a₀.2, b₀.2]) σ₀ = ω := by
      split_ifs at hω_eq with hne₀
      · exact hω_eq
      · exact (hne₀ hab₀).elim
    have hω0 : ω ⟨0, hn⟩ = a₀.1 := by
      rw [← hω_eq']; exact prependOrder_apply_lt _ _ _ ⟨0, hn⟩ (by simp)
    have hω1 : ω ⟨1, hn2⟩ = b₀.1 := by
      rw [← hω_eq']; exact prependOrder_apply_lt _ _ _ ⟨1, hn2⟩ (by simp)
    let Pairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ ⟨0, hn⟩ ∧ p.2 ≠ ⟨0, hn⟩ ∧ p.1 ≠ p.2
    have hcardPairs : Pairs.card = (n - 1) * (n - 2) := by
      have h1 : Pairs.card =
          ∑ x ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).erase x).card := by
        have hstep : Pairs.card =
            ∑ x : Fin n, (Finset.univ.filter fun y : Fin n =>
              x ≠ ⟨0, hn⟩ ∧ y ≠ ⟨0, hn⟩ ∧ x ≠ y).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
        rw [hstep, ← Finset.sum_filter_ne_zero]
        have hsub : (Finset.univ.filter fun x : Fin n =>
            (Finset.univ.filter fun y : Fin n =>
              x ≠ ⟨0, hn⟩ ∧ y ≠ ⟨0, hn⟩ ∧ x ≠ y).card ≠ 0) ⊆
            Finset.univ.erase (⟨0, hn⟩ : Fin n) := by
          intro x hx
          have hne0 := (Finset.mem_filter.mp hx).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
          intro hx0
          apply hne0
          simp [hx0]
        rw [Finset.sum_subset hsub (fun x _ hxnot => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxnot
          exact hxnot)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hx).1
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm]
        tauto
      rw [h1]
      have hconst : ∀ x ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).erase x).card = n - 2 := by
        intro x hx
        rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [← hcardPairs]
    have hab₀' : a₀.1 ≠ b₀.1 := Subtype.ext_iff.not.mp hab₀
    have hpre_eq : ∀ σ ∈ Fib,
        prependOrder [a₀.1, b₀.1, ⟨0, hn⟩] (by simp [hab₀', a₀.2, b₀.2]) σ = ω := by
      intro σ hσ
      have hω_in' : ω ∈ Gen σ := (Finset.mem_filter.mp hσ).2
      obtain ⟨⟨a, b⟩, hp, hEq⟩ := Finset.mem_image.mp hω_in'
      have hab : a ≠ b := by
        have := (Finset.mem_filter.mp hp).2.1
        simp only [H, decide_eq_true_eq] at this; exact this.1
      have hEq' : prependOrder [a.1, b.1, ⟨0, hn⟩]
          (by simp [Subtype.ext_iff.not.mp hab, a.2, b.2]) σ = ω := by
        split_ifs at hEq with hne
        · exact hEq
        · exact (hne hab).elim
      have ha : a.1 = a₀.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨0, hn⟩) hEq'
        rw [prependOrder_apply_lt _ _ _ ⟨0, hn⟩ (by simp), hω0] at this
        exact this
      have hb : b.1 = b₀.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨1, hn2⟩) hEq'
        rw [prependOrder_apply_lt _ _ _ ⟨1, hn2⟩ (by simp), hω1] at this
        exact this
      have ha' : a = a₀ := Subtype.ext ha
      have hb' : b = b₀ := Subtype.ext hb
      subst ha'; subst hb'
      exact hEq'
    refine Finset.card_le_card_of_injOn (fun σ : Equiv.Perm (Fin n) => (σ.symm a₀.1, σ.symm b₀.1))
      (fun σ hσ => ?_) (fun σ₁ h₁ σ₂ h₂ heq => ?_)
    · have hσR : σ ∈ R := (Finset.mem_filter.mp hσ).1
      have hσ0 := hR_starts0 σ hσR
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro h0
        have := congrArg σ h0
        rw [Equiv.apply_symm_apply, hσ0] at this
        exact a₀.2 this
      · intro h0
        have := congrArg σ h0
        rw [Equiv.apply_symm_apply, hσ0] at this
        exact b₀.2 this
      · intro h
        exact hab₀' (σ.symm.injective h)
    · have h1R : σ₁ ∈ R := (Finset.mem_filter.mp h₁).1
      have h2R : σ₂ ∈ R := (Finset.mem_filter.mp h₂).1
      have h0_eq : σ₁.symm ⟨0, hn⟩ = σ₂.symm ⟨0, hn⟩ := by
        have h10 : σ₁.symm ⟨0, hn⟩ = ⟨0, hn⟩ := by
          calc σ₁.symm ⟨0, hn⟩ = σ₁.symm (σ₁ ⟨0, hn⟩) := by rw [hR_starts0 σ₁ h1R]
            _ = ⟨0, hn⟩ := Equiv.symm_apply_apply σ₁ _
        have h20 : σ₂.symm ⟨0, hn⟩ = ⟨0, hn⟩ := by
          calc σ₂.symm ⟨0, hn⟩ = σ₂.symm (σ₂ ⟨0, hn⟩) := by rw [hR_starts0 σ₂ h2R]
            _ = ⟨0, hn⟩ := Equiv.symm_apply_apply σ₂ _
        exact h10.trans h20.symm
      refine eq_of_prependOrder_eq [a₀.1, b₀.1, ⟨0, hn⟩] (by simp [hab₀', a₀.2, b₀.2])
        (fun x hx => ?_) ((hpre_eq σ₁ h₁).trans (hpre_eq σ₂ h₂).symm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact congrArg Prod.fst heq
      · exact congrArg Prod.snd heq
      · exact h0_eq
  have hdouble : ∑ σ ∈ R, (Gen σ).card = ∑ ω ∈ Multi, (R.filter fun σ => ω ∈ Gen σ).card := by
    have hlhs : ∑ σ ∈ R, (Gen σ).card =
        ∑ σ ∈ R, ∑ ω ∈ Multi, if ω ∈ Gen σ then 1 else 0 := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext ω
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hGen_sub σ hσ h, h⟩, fun h => h.2⟩
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hlower : R.card * (2 * ((n - 1) * (n - k) - (n - 1).choose 2)) ≤
      ∑ σ ∈ R, (Gen σ).card := by
    calc R.card * (2 * ((n - 1) * (n - k) - (n - 1).choose 2))
        = ∑ _σ ∈ R, (2 * ((n - 1) * (n - k) - (n - 1).choose 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ R, (Gen σ).card := Finset.sum_le_sum hGen_card
  have hupper : ∑ ω ∈ Multi, (R.filter fun σ => ω ∈ Gen σ).card ≤
      Multi.card * ((n - 1) * (n - 2)) := by
    calc ∑ ω ∈ Multi, (R.filter fun σ => ω ∈ Gen σ).card
        ≤ ∑ _ω ∈ Multi, ((n - 1) * (n - 2)) := Finset.sum_le_sum hfiber_le
      _ = Multi.card * ((n - 1) * (n - 2)) := by rw [Finset.sum_const, smul_eq_mul]
  have hineq_nat : R.card * (2 * ((n - 1) * (n - k) - (n - 1).choose 2)) ≤
      Multi.card * ((n - 1) * (n - 2)) :=
    hlower.trans (hdouble.le.trans hupper)
  have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    rw [Nat.choose_two_right]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd
  have h2 : (n - 1) * (n - 2) ≤ 2 * ((n - 1) * (n - k)) := by
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show k ≤ n by omega]
    nlinarith
  have hfactor : 4 * ((n - 1) * (n - 2)) ≤
      5 * (2 * ((n - 1) * (n - k) - (n - 1).choose 2)) := by
    have h1 : 2 * ((n - 1) * (n - k) - (n - 1).choose 2) =
        2 * ((n - 1) * (n - k)) - (n - 1) * (n - 2) := by
      rw [Nat.mul_sub_left_distrib, hch]
    rw [h1]
    zify [h2, show 1 ≤ n by omega, show 2 ≤ n by omega, show k ≤ n by omega]
    nlinarith
  have hpos_den : 0 < (n - 1) * (n - 2) := by
    exact Nat.mul_pos (by omega) (by omega)
  have h45 : 4 * R.card ≤ 5 * Multi.card := by
    have hmul : 4 * R.card * ((n - 1) * (n - 2)) ≤ 5 * Multi.card * ((n - 1) * (n - 2)) := by
      calc 4 * R.card * ((n - 1) * (n - 2))
          = R.card * (4 * ((n - 1) * (n - 2))) := by ring
        _ ≤ R.card * (5 * (2 * ((n - 1) * (n - k) - (n - 1).choose 2))) :=
            Nat.mul_le_mul_left _ hfactor
        _ = 5 * (R.card * (2 * ((n - 1) * (n - k) - (n - 1).choose 2))) := by ring
        _ ≤ 5 * (Multi.card * ((n - 1) * (n - 2))) := Nat.mul_le_mul_left 5 hineq_nat
        _ = 5 * Multi.card * ((n - 1) * (n - 2)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos_den
  change (4 : ℝ) * (R.card : ℝ) / 5 ≤ (Multi.card : ℝ)
  have h45R : (4 : ℝ) * (R.card : ℝ) ≤ 5 * (Multi.card : ℝ) := by exact_mod_cast h45
  linarith

end Papers.arxiv_2602_16810
