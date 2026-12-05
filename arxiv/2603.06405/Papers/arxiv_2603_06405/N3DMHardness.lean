module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2603_06405.N3DM
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Backward Correctness and Unconditional NP-Hardness of N3DM

This module completes the polynomial-time reduction `ThreeDimMatching → N3DM` introduced in
`Papers.arxiv_2603_06405.N3DM` by proving the backward (soundness) direction via base-`R` digit
decoding and `(a, b)` fiber-balancing, yielding unconditional `NP`-hardness of `N3DM` under
standard Lean axioms.

## Main results

* `Papers.arxiv_2603_06405.threeDimMatchingToN3DM_mem_iff`: exact bidirectional correctness of
  `threeDimMatchingToN3DM`.
* `Papers.arxiv_2603_06405.polyTimeReducible_threeDimMatching_n3dm`: `ThreeDimMatching` reduces
  in polynomial time to `N3DM`.
* `Papers.arxiv_2603_06405.n3dm_npHard`: `N3DM` is `NP`-hard unconditionally under standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2603_06405

open Cslib.Complexity Finset

/-! ### Private permutation and counting helpers -/

private theorem exists_perm_getElem_of_perm' {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ (hl : l₁.length = l₂.length) (e : Equiv.Perm (Fin l₁.length)),
      ∀ i : Fin l₁.length, l₂[(e i).1]'(by rw [← hl]; exact (e i).2) = l₁[i] := by
  induction h with
  | nil => exact ⟨rfl, Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨hl, e, he⟩ := ih
    let e' : Equiv.Perm (Fin (a :: l₁).length) :=
      { toFun := fun i =>
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else
            ⟨(e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1 + 1, by
              have := (e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).2
              simp⟩
        invFun := fun j =>
          if h0 : j.1 = 0 then ⟨0, by simp⟩
          else
            ⟨(e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).1 + 1, by
              have := (e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).2
              simp⟩
        left_inv := fun i => by
          apply Fin.ext
          by_cases h0 : i.1 = 0
          · simp [h0]
          · simp only [dite_eq_right h0]
            have hi : i.1 - 1 < l₁.length := by have := i.2; simp at this; omega
            have hne : (e ⟨i.1 - 1, hi⟩).1 + 1 ≠ 0 := by omega
            simp only [dite_eq_right hne, Nat.add_sub_cancel, Fin.eta]
            have hval := congrArg Fin.val (e.symm_apply_apply ⟨i.1 - 1, hi⟩)
            dsimp only at hval
            omega
        right_inv := fun j => by
          apply Fin.ext
          by_cases h0 : j.1 = 0
          · simp [h0]
          · simp only [dite_eq_right h0]
            have hj : j.1 - 1 < l₁.length := by have := j.2; simp at this; omega
            have hne : (e.symm ⟨j.1 - 1, hj⟩).1 + 1 ≠ 0 := by omega
            simp only [dite_eq_right hne, Nat.add_sub_cancel, Fin.eta]
            have hval := congrArg Fin.val (e.apply_symm_apply ⟨j.1 - 1, hj⟩)
            dsimp only at hval
            omega }
    refine ⟨by simp [hl], e', fun i => ?_⟩
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by simp⟩ := Fin.ext h0
      subst hi; simp [e']
    · simp only [e', Equiv.coe_fn_mk, dite_eq_right h0]
      have hi : i.1 - 1 < l₁.length := by have := i.2; simp at this; omega
      have h1 := he ⟨i.1 - 1, hi⟩
      simp only [List.getElem_cons_succ]
      rw [h1]
      rcases i with ⟨_ | k, hk⟩
      · exact absurd rfl h0
      · simp
  | @swap x y l =>
    let e : Equiv.Perm (Fin (y :: x :: l).length) := Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨rfl, e, fun i => ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · simp [e]
    · simp [e]
    · have h0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hev : e ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne h0 h1
      simp only [hev]; rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨hl₁, e₁, he₁⟩ := ih₁
    obtain ⟨hl₂, e₂, he₂⟩ := ih₂
    let castE : Equiv.Perm (Fin l₁.length) :=
      e₁.trans ((Fin.castOrderIso hl₁).toEquiv.trans
        (e₂.trans (Fin.castOrderIso hl₁).toEquiv.symm))
    refine ⟨hl₁.trans hl₂, castE, fun i => ?_⟩
    have h2 := he₂ (Fin.cast hl₁ (e₁ i))
    have h1 := he₁ i
    simpa [castE] using h2.trans h1

private theorem count_flatMap_replicate_of_inj' {q : ℕ} {f : ℕ → ℕ} {c : ℕ → ℕ}
    (_hf : ∀ i < q, ∀ j < q, f i = f j → i = j) (v : ℕ) :
    ((List.range q).flatMap fun i => List.replicate (c i) (f i)).count v =
      ∑ i ∈ Finset.range q, if f i = v then c i else 0 := by
  have haux : ∀ L : List ℕ, L.Nodup →
      (L.flatMap fun i => List.replicate (c i) (f i)).count v =
        ∑ i ∈ L.toFinset, if f i = v then c i else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      intro hnd
      obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.count_append, ih htnd, List.toFinset_cons,
        Finset.sum_insert (by simpa using hat), List.count_replicate]
      simp only [beq_iff_eq]
  have h := haux (List.range q) List.nodup_range
  rwa [List.toFinset_range] at h

private theorem count_map_range_of_inj' {q : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < q, ∀ j < q, f i = f j → i = j) (v : ℕ) :
    ((List.range q).map f).count v = if ∃ i < q, f i = v then 1 else 0 := by
  classical
  have haux : ((List.range q).map f).Nodup :=
    List.nodup_range.map_on fun i hi j hj h =>
      hf i (List.mem_range.mp hi) j (List.mem_range.mp hj) h
  by_cases h : ∃ i < q, f i = v
  · rw [ite_eq_left h, List.Nodup.count haux]
    obtain ⟨i, hi, rfl⟩ := h
    exact ite_eq_left (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · rw [ite_eq_right h, List.count_eq_zero]
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    exact h ⟨i, List.mem_range.mp hi, heq⟩

private theorem count_map_list' {α : Type*} (L : List α) (f : α → ℕ) (v : ℕ) :
    (L.map f).count v = L.countP (fun a => f a == v) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.count_cons, List.countP_cons, ih]

private theorem countP_eq_card_fin' {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = #{r : Fin L.length | p L[r] = true} := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ih]
    let emb : Fin t.length ↪ Fin (a :: t).length := Fin.succEmb _
    have hsplit : (Finset.univ.filter fun r : Fin (a :: t).length => p (a :: t)[r] = true) =
        (if p a = true then {(0 : Fin (a :: t).length)} else ∅) ∪
          (Finset.univ.filter fun r : Fin t.length => p t[r] = true).map emb := by
      ext r
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · by_cases hpa : p a = true <;> simp [hpa, emb]
      · by_cases hpa : p a = true <;> simp [hpa, emb]
    have hdisj : Disjoint (if p a = true then {(0 : Fin (a :: t).length)} else ∅)
        ((Finset.univ.filter fun r : Fin t.length => p t[r] = true).map emb) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨r', -, rfl⟩ := Finset.mem_map.mp hr2
      by_cases hpa : p a = true
      · simp only [ite_eq_left hpa, Finset.mem_singleton] at hr1
        exact Fin.succ_ne_zero r' hr1
      · simp [hpa] at hr1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

/-! ### Base-`R` digit decoding and triple classification -/

private theorem n3dm_triple_shape {q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    {L : List (ℕ × ℕ × ℕ)}
    (hX : (L.map (·.1)).Perm
      (((List.range q).map fun a => pack5 (3 * q + 6) 0 1 a 0 q) ++
       ((List.range q).flatMap fun a =>
         List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 (3 * q + 6) 0 0 a 0 q)) ++
       (T.map fun t => pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2))))
    (hY : (L.map (·.2.1)).Perm
      (((List.range q).map fun b => pack5 (3 * q + 6) 1 1 0 b 0) ++
       ((List.range q).flatMap fun b =>
         List.replicate (T.countP (fun t => t.2.1 == b) - 1) (pack5 (3 * q + 6) 1 0 0 b 0)) ++
       ((List.range q).map fun c => pack5 (3 * q + 6) 0 0 0 0 c) ++
       ((List.range q).flatMap fun c =>
         List.replicate (T.countP (fun t => t.2.2 == c) - 1) (pack5 (3 * q + 6) 0 2 0 0 c))))
    (hZ : (L.map (·.2.2)).Perm
      ((T.map fun t => pack5 (3 * q + 6) 0 0 (q - t.1) (q - t.2.1) 0) ++
       (T.map fun t => pack5 (3 * q + 6) 0 2 (q - t.1) (q - t.2.1) 0)))
    (hsum : ∀ p ∈ L, p.1 + p.2.1 + p.2.2 = pack5 (3 * q + 6) 1 2 q q q) :
    ∀ p ∈ L,
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
             pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0)) ∨
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 0 a 0 q, pack5 (3 * q + 6) 1 0 0 b 0,
             pack5 (3 * q + 6) 0 2 (q - a) (q - b) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 0 0 0 t.2.2,
             pack5 (3 * q + 6) 0 2 (q - t.1) (q - t.2.1) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 2 0 0 t.2.2,
             pack5 (3 * q + 6) 0 0 (q - t.1) (q - t.2.1) 0)) := by
  set R := 3 * q + 6
  have hmemX : ∀ u ∈ L.map (·.1),
      (∃ a < q, u = pack5 R 0 1 a 0 q) ∨
      (∃ a < q, u = pack5 R 0 0 a 0 q) ∨
      (∃ t ∈ T, u = pack5 R 1 0 t.1 t.2.1 (q - t.2.2)) := by
    intro u hu
    have hu' := hX.subset hu
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_replicate] at hu'
    rcases hu' with (⟨a, ha, rfl⟩ | ⟨a, ha, -, rfl⟩) | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
  have hmemY : ∀ u ∈ L.map (·.2.1),
      (∃ b < q, u = pack5 R 1 1 0 b 0) ∨
      (∃ b < q, u = pack5 R 1 0 0 b 0) ∨
      (∃ c < q, u = pack5 R 0 0 0 0 c) ∨
      (∃ c < q, u = pack5 R 0 2 0 0 c) := by
    intro u hu
    have hu' := hY.subset hu
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_replicate] at hu'
    rcases hu' with ((⟨b, hb, rfl⟩ | ⟨b, hb, -, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, -, rfl⟩
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr (Or.inl ⟨b, hb, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))
  have hmemZ : ∀ u ∈ L.map (·.2.2),
      (∃ t ∈ T, u = pack5 R 0 0 (q - t.1) (q - t.2.1) 0) ∨
      (∃ t ∈ T, u = pack5 R 0 2 (q - t.1) (q - t.2.1) 0) := by
    intro u hu
    have hu' := hZ.subset hu
    simp only [List.mem_append, List.mem_map] at hu'
    rcases hu' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  intro ⟨u, v, w⟩ hp
  have hsum_p := hsum (u, v, w) hp
  dsimp only at hsum_p
  have hu := hmemX u (List.mem_map.mpr ⟨(u, v, w), hp, rfl⟩)
  have hv_m := hmemY v (List.mem_map.mpr ⟨(u, v, w), hp, rfl⟩)
  have hw := hmemZ w (List.mem_map.mpr ⟨(u, v, w), hp, rfl⟩)
  rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩ <;>
  rcases hv_m with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
  rcases hw with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
  all_goals
    try (have ht_b := hbnd t ht)
    have ht'_b := hbnd t' ht'
    rw [pack5_add3] at hsum_p
    have hinj := pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hsum_p
  · exact Or.inl ⟨a, ha, b, hb, by rw [show t'.1 = a by omega, show t'.2.1 = b by omega]⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inl ⟨a, ha, b, hb, by rw [show t'.1 = a by omega, show t'.2.1 = b by omega]⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, by
      rw [show t'.1 = t.1 by omega, show t'.2.1 = t.2.1 by omega, show c = t.2.2 by omega]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t, ht, by
      rw [show t'.1 = t.1 by omega, show t'.2.1 = t.2.1 by omega, show c = t.2.2 by omega]⟩))
  · omega

/-! ### Backward direction: extracting a 3DM matching from an N3DM solution -/

private theorem n3dm_L1_countA {q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    {L1 : List (ℕ × ℕ × ℕ)}
    (hshape : ∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 1 a' 0 q, pack5 (3 * q + 6) 1 1 0 b' 0,
             pack5 (3 * q + 6) 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 0 a' 0 q, pack5 (3 * q + 6) 1 0 0 b' 0,
             pack5 (3 * q + 6) 0 2 (q - a') (q - b') 0)))
    {a : ℕ} (ha : a < q) :
    (L1.map (·.1)).count (pack5 (3 * q + 6) 0 1 a 0 q) =
      ∑ b ∈ Finset.range q,
        L1.count (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
          pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0) := by
  let _ := hbnd
  set R := 3 * q + 6
  rw [count_map_list']
  induction L1 with
  | nil => simp
  | cons p M' ih =>
    have hp := hshape p List.mem_cons_self
    have hM' : ∀ p' ∈ M', _ := fun p' hp' => hshape p' (List.mem_cons_of_mem _ hp')
    rw [List.countP_cons, ih hM']
    simp only [List.count_cons, Finset.sum_add_distrib]
    congr 1
    rcases hp with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩
    · by_cases hae : a' = a
      · subst hae
        simp only [beq_self_eq_true, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single b']
        · simp
        · intro b'' hb'' hne
          rw [ite_eq_right]
          intro hEq
          have hb''lt := Finset.mem_range.mp hb''
          simp only [beq_iff_eq, Prod.mk.injEq] at hEq
          exact hne (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq.2.1).2.2.2.1.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hb') hnot
      · have hne1 : (pack5 R 0 1 a' 0 q == pack5 R 0 1 a 0 q) = false := by
          simp only [beq_eq_false_iff_ne]
          intro hEq
          exact hae (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).2.2.1
        rw [hne1]
        symm
        refine Finset.sum_eq_zero fun b'' _ => ite_eq_right fun hEq => ?_
        simp only [beq_iff_eq, Prod.mk.injEq] at hEq
        exact hae (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq.1).2.2.1
    · have hne1 : (pack5 R 0 0 a' 0 q == pack5 R 0 1 a 0 q) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hEq
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).2.1
        omega
      rw [hne1]
      symm
      refine Finset.sum_eq_zero fun b'' _ => ite_eq_right fun hEq => ?_
      simp only [beq_iff_eq, Prod.mk.injEq] at hEq
      have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hEq.1).2.1
      omega

private theorem n3dm_L1_countB {q : ℕ}
    {L1 : List (ℕ × ℕ × ℕ)}
    (hshape : ∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 1 a' 0 q, pack5 (3 * q + 6) 1 1 0 b' 0,
             pack5 (3 * q + 6) 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 0 a' 0 q, pack5 (3 * q + 6) 1 0 0 b' 0,
             pack5 (3 * q + 6) 0 2 (q - a') (q - b') 0)))
    {b : ℕ} (hb : b < q) :
    (L1.map (·.2.1)).count (pack5 (3 * q + 6) 1 1 0 b 0) =
      ∑ a ∈ Finset.range q,
        L1.count (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
          pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0) := by
  set R := 3 * q + 6
  rw [count_map_list']
  induction L1 with
  | nil => simp
  | cons p M' ih =>
    have hp := hshape p List.mem_cons_self
    have hM' : ∀ p' ∈ M', _ := fun p' hp' => hshape p' (List.mem_cons_of_mem _ hp')
    rw [List.countP_cons, ih hM']
    simp only [List.count_cons, Finset.sum_add_distrib]
    congr 1
    rcases hp with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩
    · by_cases hbe : b' = b
      · subst hbe
        simp only [beq_self_eq_true, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single a']
        · simp
        · intro a'' ha'' hne
          rw [ite_eq_right]
          intro hEq
          have ha''lt := Finset.mem_range.mp ha''
          simp only [beq_iff_eq, Prod.mk.injEq] at hEq
          exact hne (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq.1).2.2.1.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr ha') hnot
      · have hne1 : (pack5 R 1 1 0 b' 0 == pack5 R 1 1 0 b 0) = false := by
          simp only [beq_eq_false_iff_ne]
          intro hEq
          exact hbe (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).2.2.2.1
        rw [hne1]
        symm
        refine Finset.sum_eq_zero fun a'' _ => ite_eq_right fun hEq => ?_
        simp only [beq_iff_eq, Prod.mk.injEq] at hEq
        exact hbe (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq.2.1).2.2.2.1
    · have hne1 : (pack5 R 1 0 0 b' 0 == pack5 R 1 1 0 b 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hEq
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).2.1
        omega
      rw [hne1]
      symm
      refine Finset.sum_eq_zero fun a'' _ => ite_eq_right fun hEq => ?_
      simp only [beq_iff_eq, Prod.mk.injEq] at hEq
      have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hEq.2.1).2.1
      omega

private theorem n3dm_L1_shape_and_split {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ)}
    (hX : (L.map (·.1)).Perm
      (((List.range q).map fun a => pack5 (3 * q + 6) 0 1 a 0 q) ++
        ((List.range q).flatMap fun a =>
          List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 (3 * q + 6) 0 0 a 0 q)) ++
        (T.map fun t => pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2))))
    (htriple_shape : ∀ p ∈ L,
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
             pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0)) ∨
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 0 a 0 q, pack5 (3 * q + 6) 1 0 0 b 0,
             pack5 (3 * q + 6) 0 2 (q - a) (q - b) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 0 0 0 t.2.2,
             pack5 (3 * q + 6) 0 2 (q - t.1) (q - t.2.1) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 2 0 0 t.2.2,
             pack5 (3 * q + 6) 0 0 (q - t.1) (q - t.2.1) 0))) :
    let R := 3 * q + 6
    let L1 := L.filter fun p => p.1 % R == 0
    let L2 := L.filter fun p => p.1 % R == 1
    (∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 R 0 1 a' 0 q, pack5 R 1 1 0 b' 0, pack5 R 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 R 0 0 a' 0 q, pack5 R 1 0 0 b' 0, pack5 R 0 2 (q - a') (q - b') 0))) ∧
    ((L2.map (·.1)).Perm (T.map fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2))) ∧
    L.Perm (L1 ++ L2) := by
  set R := 3 * q + 6
  set L1 := L.filter fun p => p.1 % R == 0
  set L2 := L.filter fun p => p.1 % R == 1
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1
    obtain ⟨hpL, hpd0⟩ := List.mem_filter.mp hp1
    simp only [beq_iff_eq] at hpd0
    rcases htriple_shape p hpL with h1 | h2 | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · have h0 := (pack5_mod_div (R := R) (a0 := 1) (a1 := 0) (a2 := t.1) (a3 := t.2.1)
        (a4 := q - t.2.2) (by omega) (by omega)).1
      rw [h0] at hpd0; omega
    · have h0 := (pack5_mod_div (R := R) (a0 := 1) (a1 := 0) (a2 := t.1) (a3 := t.2.1)
        (a4 := q - t.2.2) (by omega) (by omega)).1
      rw [h0] at hpd0; omega
  · have hfilt := hX.filter (fun u => u % R == 1)
    have hL2_eq : L2.map (·.1) = (L.map (·.1)).filter (fun u => u % R == 1) := by
      simp [L2, List.filter_map]; rfl
    rw [hL2_eq]
    refine hfilt.trans (List.Perm.of_eq ?_)
    simp only [List.filter_append]
    have hf1 : (((List.range q).map fun a => pack5 R 0 1 a 0 q).filter
        fun u => u % R == 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      have h0 := (pack5_mod_div (R := R) (a0 := 0) (a1 := 1) (a2 := a) (a3 := 0) (a4 := q)
        (by omega) (by omega)).1
      simp [h0]
    have hf2 : (((List.range q).flatMap fun a =>
        List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 R 0 0 a 0 q)).filter
        fun u => u % R == 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      obtain ⟨a, _, hrep⟩ := List.mem_flatMap.mp hu
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hrep
      have h0 := (pack5_mod_div (R := R) (a0 := 0) (a1 := 0) (a2 := a) (a3 := 0) (a4 := q)
        (by omega) (by omega)).1
      simp [h0]
    have hf3 : ((T.map fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2)).filter
        fun u => u % R == 1) = T.map fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2) := by
      rw [List.filter_eq_self]
      intro u hu
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      have h0 := (pack5_mod_div (R := R) (a0 := 1) (a1 := 0) (a2 := t.1) (a3 := t.2.1)
        (a4 := q - t.2.2) (by omega) (by omega)).1
      simp [h0]
    rw [hf1, hf2, hf3, List.nil_append, List.nil_append]
  · rw [List.perm_iff_count]
    intro p
    rw [List.count_append]
    by_cases hp : p ∈ L
    · have hd0 : p.1 % R = 0 ∨ p.1 % R = 1 := by
        rcases htriple_shape p hp with
          ⟨a, _, _, _, rfl⟩ | ⟨a, _, _, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
        · exact Or.inl (pack5_mod_div (R := R) (a0 := 0) (a1 := 1) (a2 := a) (a3 := 0) (a4 := q)
            (by omega) (by omega)).1
        · exact Or.inl (pack5_mod_div (R := R) (a0 := 0) (a1 := 0) (a2 := a) (a3 := 0) (a4 := q)
            (by omega) (by omega)).1
        · exact Or.inr (pack5_mod_div (R := R) (a0 := 1) (a1 := 0) (a2 := t.1) (a3 := t.2.1)
            (a4 := q - t.2.2) (by omega) (by omega)).1
        · exact Or.inr (pack5_mod_div (R := R) (a0 := 1) (a1 := 0) (a2 := t.1) (a3 := t.2.1)
            (a4 := q - t.2.2) (by omega) (by omega)).1
      rcases hd0 with h0 | h1
      · have h1' : (L.filter fun p => p.1 % R == 0).count p = L.count p := by
          rw [List.count_eq_countP, List.count_eq_countP, List.countP_filter]
          refine List.countP_congr fun x _ => ?_
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨And.left, fun hx => ⟨hx, hx ▸ h0⟩⟩
        have h2' : (L.filter fun p => p.1 % R == 1).count p = 0 :=
          List.count_eq_zero.mpr fun hm => by
            have := beq_iff_eq.mp (List.mem_filter.mp hm).2; omega
        omega
      · have h1' : (L.filter fun p => p.1 % R == 0).count p = 0 :=
          List.count_eq_zero.mpr fun hm => by
            have := beq_iff_eq.mp (List.mem_filter.mp hm).2; omega
        have h2' : (L.filter fun p => p.1 % R == 1).count p = L.count p := by
          rw [List.count_eq_countP, List.count_eq_countP, List.countP_filter]
          refine List.countP_congr fun x _ => ?_
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨And.left, fun hx => ⟨hx, hx ▸ h1⟩⟩
        omega
    · have h0 : L.count p = 0 := List.count_eq_zero.mpr hp
      have h1 : (L.filter fun p => p.1 % R == 0).count p = 0 :=
        List.count_eq_zero.mpr fun h => hp (List.mem_filter.mp h).1
      have h2 : (L.filter fun p => p.1 % R == 1).count p = 0 :=
        List.count_eq_zero.mpr fun h => hp (List.mem_filter.mp h).1
      omega

private theorem n3dm_L2_extract {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (htriple_shape : ∀ p ∈ L,
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
             pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0)) ∨
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 0 a 0 q, pack5 (3 * q + 6) 1 0 0 b 0,
             pack5 (3 * q + 6) 0 2 (q - a) (q - b) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 0 0 0 t.2.2,
             pack5 (3 * q + 6) 0 2 (q - t.1) (q - t.2.1) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 2 0 0 t.2.2,
             pack5 (3 * q + 6) 0 0 (q - t.1) (q - t.2.1) 0)))
    (hL2_map : ((L.filter fun p => p.1 % (3 * q + 6) == 1).map (·.1)).Perm
      (T.map fun t => pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2))) :
    let R := 3 * q + 6
    let L2 := L.filter fun p => p.1 % R == 1
    ∃ (e2 : Fin T.length ≃ Fin L2.length) (S : Finset (Fin T.length)),
      ∀ r : Fin T.length,
        (r ∈ S ∧ L2[e2 r] = (pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
            pack5 R 0 0 0 0 (T[r]).2.2, pack5 R 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0)) ∨
        (r ∉ S ∧ L2[e2 r] = (pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
            pack5 R 0 2 0 0 (T[r]).2.2, pack5 R 0 0 (q - (T[r]).1) (q - (T[r]).2.1) 0)) := by
  classical
  set R := 3 * q + 6
  set L2 := L.filter fun p => p.1 % R == 1
  have hbnd_fin : ∀ r : Fin T.length, (T[r]).1 < q ∧ (T[r]).2.1 < q ∧ (T[r]).2.2 < q := fun r =>
    hbnd _ (List.getElem_mem r.2)
  obtain ⟨hL2_len0, e2_0, he2_0⟩ := exists_perm_getElem_of_perm' hL2_map.symm
  let castT : Fin T.length ≃ Fin (T.map fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2)).length :=
    (Fin.castOrderIso (List.length_map _).symm).toEquiv
  let e2 : Fin T.length ≃ Fin L2.length :=
    castT.trans (e2_0.trans (Fin.castOrderIso (by simpa using hL2_len0)).toEquiv)
  have he2 : ∀ r : Fin T.length,
      (L2[e2 r]).1 = pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2) := by
    intro r
    have h0 := he2_0 (castT r)
    simp only [Fin.getElem_fin, List.getElem_map] at h0
    simpa [e2, castT] using h0
  let S : Finset (Fin T.length) := Finset.univ.filter fun r => ((L2[e2 r]).2.1 / R) % R = 0
  refine ⟨e2, S, fun r => ?_⟩
  have hp_L : L2[e2 r] ∈ L := (List.mem_filter.mp (List.getElem_mem _)).1
  have hp_fst := he2 r
  have htr := hbnd_fin r
  rcases htriple_shape _ hp_L with
    ⟨a, ha, b, hb, hpeq⟩ | ⟨a, ha, b, hb, hpeq⟩ | ⟨t', ht', hpeq⟩ | ⟨t', ht', hpeq⟩
  · have hfst : pack5 R 0 1 a 0 q = pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2) := by
      rw [← hp_fst, hpeq]
    have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hfst).1
    omega
  · have hfst : pack5 R 0 0 a 0 q = pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2) := by
      rw [← hp_fst, hpeq]
    have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hfst).1
    omega
  · have htr' := hbnd t' ht'
    have hfst : pack5 R 1 0 t'.1 t'.2.1 (q - t'.2.2) =
        pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2) := by rw [← hp_fst, hpeq]
    have hinj := pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hfst
    have hpeq' : L2[e2 r] = (pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
        pack5 R 0 0 0 0 (T[r]).2.2, pack5 R 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0) := by
      rw [hpeq, hinj.2.2.1, hinj.2.2.2.1, show t'.2.2 = (T[r]).2.2 by omega]
    have hd1_0 : ((L2[e2 r]).2.1 / R) % R = 0 := by
      rw [hpeq']
      exact (pack5_mod_div (R := R) (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := (T[r]).2.2)
        (by omega) (by omega)).2
    exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1_0⟩, hpeq'⟩
  · have htr' := hbnd t' ht'
    have hfst : pack5 R 1 0 t'.1 t'.2.1 (q - t'.2.2) =
        pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2) := by rw [← hp_fst, hpeq]
    have hinj := pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hfst
    have hpeq' : L2[e2 r] = (pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
        pack5 R 0 2 0 0 (T[r]).2.2, pack5 R 0 0 (q - (T[r]).1) (q - (T[r]).2.1) 0) := by
      rw [hpeq, hinj.2.2.1, hinj.2.2.2.1, show t'.2.2 = (T[r]).2.2 by omega]
    have hd1_2 : ((L2[e2 r]).2.1 / R) % R = 2 := by
      rw [hpeq']
      exact (pack5_mod_div (R := R) (a0 := 0) (a1 := 2) (a2 := 0) (a3 := 0) (a4 := (T[r]).2.2)
        (by omega) (by omega)).2
    refine Or.inr ⟨fun hmem => ?_, hpeq'⟩
    have := (Finset.mem_filter.mp hmem).2
    omega

private theorem n3dm_hab_balance {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {L L1 L2 : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hZ : (L.map (·.2.2)).Perm
      ((T.map fun t => pack5 (3 * q + 6) 0 0 (q - t.1) (q - t.2.1) 0) ++
        (T.map fun t => pack5 (3 * q + 6) 0 2 (q - t.1) (q - t.2.1) 0)))
    (hL1_shape : ∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 1 a' 0 q, pack5 (3 * q + 6) 1 1 0 b' 0,
             pack5 (3 * q + 6) 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 0 a' 0 q, pack5 (3 * q + 6) 1 0 0 b' 0,
             pack5 (3 * q + 6) 0 2 (q - a') (q - b') 0)))
    (hL_perm_split : L.Perm (L1 ++ L2))
    (e2 : Fin T.length ≃ Fin L2.length) (S : Finset (Fin T.length))
    (hL2_shape : ∀ r : Fin T.length,
      (r ∈ S ∧ L2[e2 r] = (pack5 (3 * q + 6) 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
          pack5 (3 * q + 6) 0 0 0 0 (T[r]).2.2,
          pack5 (3 * q + 6) 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0)) ∨
      (r ∉ S ∧ L2[e2 r] = (pack5 (3 * q + 6) 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
          pack5 (3 * q + 6) 0 2 0 0 (T[r]).2.2,
          pack5 (3 * q + 6) 0 0 (q - (T[r]).1) (q - (T[r]).2.1) 0))) :
    ∀ a < q, ∀ b < q,
      #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} =
        L1.count (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
          pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0) := by
  classical
  set R := 3 * q + 6
  have hbnd_fin : ∀ r : Fin T.length, (T[r]).1 < q ∧ (T[r]).2.1 < q ∧ (T[r]).2.2 < q := fun r =>
    hbnd _ (List.getElem_mem r.2)
  intro a ha b hb
  let zv := pack5 R 0 0 (q - a) (q - b) 0
  have hZ_cnt : (L.map (·.2.2)).count zv =
      #{r : Fin T.length | (T[r]).1 = a ∧ (T[r]).2.1 = b} := by
    rw [hZ.count_eq, List.count_append, count_map_list', count_map_list',
      countP_eq_card_fin', countP_eq_card_fin']
    have h2zero : #{r : Fin T.length |
        (pack5 R 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0 == zv) = true} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hEq
      have htr := hbnd_fin r
      simp only [beq_iff_eq] at hEq
      have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hEq).2.1
      omega
    rw [h2zero, Nat.add_zero]
    congr 1; ext r
    have htr := hbnd_fin r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    constructor
    · intro hEq
      have hinj := pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hEq
      omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  have hsplit_zv : (L.map (·.2.2)).count zv =
      (L1.map (·.2.2)).count zv + (L2.map (·.2.2)).count zv := by
    rw [(hL_perm_split.map (·.2.2)).count_eq, List.map_append, List.count_append]
  have hL2_zv : (L2.map (·.2.2)).count zv =
      #{r ∈ Finset.univ \ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} := by
    rw [count_map_list', countP_eq_card_fin']
    refine Finset.card_bij (fun i _ => e2.symm i)
      (fun i hi => ?_) (fun _ _ _ _ h => e2.symm.injective h) (fun r hr => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq,
        Finset.mem_sdiff] at hi ⊢
      have htr := hbnd_fin (e2.symm i)
      have hsh_i := hL2_shape (e2.symm i)
      simp only [Equiv.apply_symm_apply] at hsh_i
      rcases hsh_i with ⟨_, hsh⟩ | ⟨hrS, hsh⟩
      · have hEq : pack5 R 0 2 (q - (T[e2.symm i]).1) (q - (T[e2.symm i]).2.1) 0 = zv := by
          rw [← hi, hsh]
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).2.1
        omega
      · have hEq : pack5 R 0 0 (q - (T[e2.symm i]).1) (q - (T[e2.symm i]).2.1) 0 = zv := by
          rw [← hi, hsh]
        have hinj := pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq
        exact ⟨hrS, by omega, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hr
      refine ⟨e2 r, ?_, e2.symm_apply_apply r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      rcases hL2_shape r with ⟨hrS, _⟩ | ⟨_, hsh⟩
      · exact absurd hrS hr.1
      · rw [hsh]
        simp only [Fin.getElem_fin] at hr
        simp [zv, hr.2.1, hr.2.2]
  have hL1_zv : (L1.map (·.2.2)).count zv =
      L1.count (pack5 R 0 1 a 0 q, pack5 R 1 1 0 b 0, zv) := by
    rw [count_map_list']
    have hsub : ∀ p ∈ L1, (p.2.2 == zv) = true ↔
        (p == (pack5 R 0 1 a 0 q, pack5 R 1 1 0 b 0, zv)) = true := by
      intro p hp1
      rcases hL1_shape p hp1 with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩
      · simp only [beq_iff_eq, Prod.mk.injEq]
        constructor
        · intro hEq
          have hinj := pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq
          rw [show a' = a by omega, show b' = b by omega]
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨-, -, h3⟩; exact h3
      · simp only [beq_iff_eq, Prod.mk.injEq]
        constructor
        · intro hEq
          have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).2.1
          omega
        · rintro ⟨-, -, h3⟩
          have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) h3).2.1
          omega
    rw [List.countP_congr hsub, ← List.count_eq_countP]
  have hK_split :
      #{r : Fin T.length | (T[r]).1 = a ∧ (T[r]).2.1 = b} =
      #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} +
      #{r ∈ Finset.univ \ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} := by
    have hpart : (Finset.univ.filter fun r : Fin T.length => (T[r]).1 = a ∧ (T[r]).2.1 = b) =
        (S.filter fun r => (T[r]).1 = a ∧ (T[r]).2.1 = b) ∪
        ((Finset.univ \ S).filter fun r => (T[r]).1 = a ∧ (T[r]).2.1 = b) := by
      ext r; by_cases hrS : r ∈ S <;> simp [hrS]
    rw [hpart, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.1.2 hr1.1
  rw [hZ_cnt, hK_split, hL1_zv, hL2_zv] at hsplit_zv
  dsimp only [zv] at hsplit_zv
  omega

private theorem sum_range_ite_eq_zero {q : ℕ} {f g : ℕ → ℕ} {v : ℕ}
    (h : ∀ i < q, f i ≠ v) :
    ∑ i ∈ Finset.range q, (if f i = v then g i else 0) = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i (Finset.mem_range.mp hi))

private theorem n3dm_coordA_eq_one {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {L L1 : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hX : (L.map (·.1)).Perm
      (((List.range q).map fun a => pack5 (3 * q + 6) 0 1 a 0 q) ++
        ((List.range q).flatMap fun a =>
          List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 (3 * q + 6) 0 0 a 0 q)) ++
        (T.map fun t => pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2))))
    (hL1_shape : ∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 1 a' 0 q, pack5 (3 * q + 6) 1 1 0 b' 0,
             pack5 (3 * q + 6) 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 0 a' 0 q, pack5 (3 * q + 6) 1 0 0 b' 0,
             pack5 (3 * q + 6) 0 2 (q - a') (q - b') 0)))
    (hL_perm_split : L.Perm (L1 ++ L.filter fun p => p.1 % (3 * q + 6) == 1))
    {S : Finset (Fin T.length)}
    (hab_balance : ∀ a < q, ∀ b < q,
      #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} =
        L1.count (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
          pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0)) :
    ∀ a < q, #{r ∈ S | (T[r]).1 = a} = 1 := by
  classical
  set R := 3 * q + 6
  set L2 := L.filter fun p => p.1 % R == 1
  intro a ha
  have hsumA : #{r ∈ S | (T[r]).1 = a} =
      ∑ b ∈ Finset.range q, #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} := by
    have hfiber : (S.filter fun r => (T[r]).1 = a) =
        (Finset.range q).biUnion fun b =>
          S.filter fun r => (T[r]).1 = a ∧ (T[r]).2.1 = b := by
      ext r; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hrS, ha1⟩
        exact ⟨(T[r]).2.1, (hbnd _ (List.getElem_mem r.2)).2.1, hrS, ha1, rfl⟩
      · rintro ⟨_, _, hrS, ha1, _⟩; exact ⟨hrS, ha1⟩
    rw [hfiber, Finset.card_biUnion]
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact hne ((Finset.mem_filter.mp hr1).2.2.symm.trans (Finset.mem_filter.mp hr2).2.2)
  have hX_realA : (L1.map (·.1)).count (pack5 R 0 1 a 0 q) = 1 := by
    have h2zero : (L2.map (·.1)).count (pack5 R 0 1 a 0 q) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨p, hp2, hpeq⟩ := List.mem_map.mp hmem
      have hpd0 := beq_iff_eq.mp (List.mem_filter.mp hp2).2
      have h0 := (pack5_mod_div (R := R) (a0 := 0) (a1 := 1) (a2 := a) (a3 := 0) (a4 := q)
        (by omega) (by omega)).1
      rw [hpeq] at hpd0; omega
    have htot : (L.map (·.1)).count (pack5 R 0 1 a 0 q) = 1 := by
      rw [hX.count_eq, List.count_append, List.count_append]
      rw [count_map_range_of_inj' (fun i hi j hj h =>
        (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) h).2.2.1)]
      rw [count_flatMap_replicate_of_inj' (fun i hi j hj h =>
        (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) h).2.2.1)]
      rw [count_map_list']
      have hc1 : (if ∃ i < q, pack5 R 0 1 i 0 q = pack5 R 0 1 a 0 q then 1 else 0) = 1 :=
        ite_eq_left ⟨a, ha, rfl⟩
      have hc2 : ∑ i ∈ Finset.range q,
          (if pack5 R 0 0 i 0 q = pack5 R 0 1 a 0 q then T.countP (fun t => t.1 == i) - 1
           else 0) = 0 :=
        sum_range_ite_eq_zero fun i hi hEq => by
          have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).2.1
          omega
      have hc3 : T.countP
          (fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2) == pack5 R 0 1 a 0 q) = 0 := by
        rw [List.countP_eq_zero]
        intro t ht hEq
        have htb := hbnd t ht
        simp only [beq_iff_eq] at hEq
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).1
        omega
      omega
    have hsp : (L.map (·.1)).count (pack5 R 0 1 a 0 q) =
        (L1.map (·.1)).count (pack5 R 0 1 a 0 q) + (L2.map (·.1)).count (pack5 R 0 1 a 0 q) := by
      rw [(hL_perm_split.map (·.1)).count_eq, List.map_append, List.count_append]
    omega
  calc #{r ∈ S | (T[r]).1 = a}
      = ∑ b ∈ Finset.range q, #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} := hsumA
    _ = ∑ b ∈ Finset.range q,
          L1.count (pack5 R 0 1 a 0 q, pack5 R 1 1 0 b 0, pack5 R 0 0 (q - a) (q - b) 0) :=
        Finset.sum_congr rfl fun b hb => hab_balance a ha b (Finset.mem_range.mp hb)
    _ = (L1.map (·.1)).count (pack5 R 0 1 a 0 q) := (n3dm_L1_countA hbnd hL1_shape ha).symm
    _ = 1 := hX_realA

private theorem n3dm_coordB_eq_one {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {L L1 : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hY : (L.map (·.2.1)).Perm
      (((List.range q).map fun b => pack5 (3 * q + 6) 1 1 0 b 0) ++
        ((List.range q).flatMap fun b =>
          List.replicate (T.countP (fun t => t.2.1 == b) - 1) (pack5 (3 * q + 6) 1 0 0 b 0)) ++
        ((List.range q).map fun c => pack5 (3 * q + 6) 0 0 0 0 c) ++
        ((List.range q).flatMap fun c =>
          List.replicate (T.countP (fun t => t.2.2 == c) - 1) (pack5 (3 * q + 6) 0 2 0 0 c))))
    (htriple_shape : ∀ p ∈ L,
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
             pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0)) ∨
      (∃ a < q, ∃ b < q,
        p = (pack5 (3 * q + 6) 0 0 a 0 q, pack5 (3 * q + 6) 1 0 0 b 0,
             pack5 (3 * q + 6) 0 2 (q - a) (q - b) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 0 0 0 t.2.2,
             pack5 (3 * q + 6) 0 2 (q - t.1) (q - t.2.1) 0)) ∨
      (∃ t ∈ T,
        p = (pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2), pack5 (3 * q + 6) 0 2 0 0 t.2.2,
             pack5 (3 * q + 6) 0 0 (q - t.1) (q - t.2.1) 0)))
    (hL1_shape : ∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 1 a' 0 q, pack5 (3 * q + 6) 1 1 0 b' 0,
             pack5 (3 * q + 6) 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 0 a' 0 q, pack5 (3 * q + 6) 1 0 0 b' 0,
             pack5 (3 * q + 6) 0 2 (q - a') (q - b') 0)))
    (hL_perm_split : L.Perm (L1 ++ L.filter fun p => p.1 % (3 * q + 6) == 1))
    {S : Finset (Fin T.length)}
    (hab_balance : ∀ a < q, ∀ b < q,
      #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} =
        L1.count (pack5 (3 * q + 6) 0 1 a 0 q, pack5 (3 * q + 6) 1 1 0 b 0,
          pack5 (3 * q + 6) 0 0 (q - a) (q - b) 0)) :
    ∀ b < q, #{r ∈ S | (T[r]).2.1 = b} = 1 := by
  classical
  set R := 3 * q + 6
  set L2 := L.filter fun p => p.1 % R == 1
  intro b hb
  have hsumB : #{r ∈ S | (T[r]).2.1 = b} =
      ∑ a ∈ Finset.range q, #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} := by
    have hfiber : (S.filter fun r => (T[r]).2.1 = b) =
        (Finset.range q).biUnion fun a =>
          S.filter fun r => (T[r]).1 = a ∧ (T[r]).2.1 = b := by
      ext r; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hrS, hb1⟩
        exact ⟨(T[r]).1, (hbnd _ (List.getElem_mem r.2)).1, hrS, rfl, hb1⟩
      · rintro ⟨_, _, hrS, _, hb1⟩; exact ⟨hrS, hb1⟩
    rw [hfiber, Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact hne ((Finset.mem_filter.mp hr1).2.1.symm.trans (Finset.mem_filter.mp hr2).2.1)
  have hY_realB : (L1.map (·.2.1)).count (pack5 R 1 1 0 b 0) = 1 := by
    have h2zero : (L2.map (·.2.1)).count (pack5 R 1 1 0 b 0) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨p, hp2, hpeq⟩ := List.mem_map.mp hmem
      obtain ⟨hpL, hpd0⟩ := List.mem_filter.mp hp2
      simp only [beq_iff_eq] at hpd0
      rcases htriple_shape p hpL with
        ⟨a', _, _, _, rfl⟩ | ⟨a', _, _, _, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have h0 := (pack5_mod_div (R := R) (a0 := 0) (a1 := 1) (a2 := a') (a3 := 0) (a4 := q)
          (by omega) (by omega)).1
        rw [h0] at hpd0; omega
      · have h0 := (pack5_mod_div (R := R) (a0 := 0) (a1 := 0) (a2 := a') (a3 := 0) (a4 := q)
          (by omega) (by omega)).1
        rw [h0] at hpd0; omega
      · have htb := hbnd t ht
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hpeq).1
        omega
      · have htb := hbnd t ht
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hpeq).1
        omega
    have htot : (L.map (·.2.1)).count (pack5 R 1 1 0 b 0) = 1 := by
      rw [hY.count_eq, List.count_append, List.count_append, List.count_append]
      rw [count_map_range_of_inj' (fun i hi j hj h =>
        (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) h).2.2.2.1)]
      rw [count_flatMap_replicate_of_inj' (fun i hi j hj h =>
        (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) h).2.2.2.1)]
      rw [count_map_range_of_inj' (fun i hi j hj h =>
        (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) h).2.2.2.2)]
      rw [count_flatMap_replicate_of_inj' (fun i hi j hj h =>
        (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) h).2.2.2.2)]
      have hc1 : (if ∃ i < q, pack5 R 1 1 0 i 0 = pack5 R 1 1 0 b 0 then 1 else 0) = 1 :=
        ite_eq_left ⟨b, hb, rfl⟩
      have hc2 : ∑ i ∈ Finset.range q,
          (if pack5 R 1 0 0 i 0 = pack5 R 1 1 0 b 0 then T.countP (fun t => t.2.1 == i) - 1
           else 0) = 0 :=
        sum_range_ite_eq_zero fun i hi hEq => by
          have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).2.1
          omega
      have hc3 : (if ∃ i < q, pack5 R 0 0 0 0 i = pack5 R 1 1 0 b 0 then 1 else 0) = 0 :=
        ite_eq_right fun ⟨i, hi, hEq⟩ => by
          have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).1
          omega
      have hc4 : ∑ i ∈ Finset.range q,
          (if pack5 R 0 2 0 0 i = pack5 R 1 1 0 b 0 then T.countP (fun t => t.2.2 == i) - 1
           else 0) = 0 :=
        sum_range_ite_eq_zero fun i hi hEq => by
          have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hEq).1
          omega
      omega
    have hsp : (L.map (·.2.1)).count (pack5 R 1 1 0 b 0) =
        (L1.map (·.2.1)).count (pack5 R 1 1 0 b 0) +
          (L2.map (·.2.1)).count (pack5 R 1 1 0 b 0) := by
      rw [(hL_perm_split.map (·.2.1)).count_eq, List.map_append, List.count_append]
    omega
  calc #{r ∈ S | (T[r]).2.1 = b}
      = ∑ a ∈ Finset.range q, #{r ∈ S | (T[r]).1 = a ∧ (T[r]).2.1 = b} := hsumB
    _ = ∑ a ∈ Finset.range q,
          L1.count (pack5 R 0 1 a 0 q, pack5 R 1 1 0 b 0, pack5 R 0 0 (q - a) (q - b) 0) :=
        Finset.sum_congr rfl fun a ha => hab_balance a (Finset.mem_range.mp ha) b hb
    _ = (L1.map (·.2.1)).count (pack5 R 1 1 0 b 0) := (n3dm_L1_countB hL1_shape hb).symm
    _ = 1 := hY_realB

private theorem n3dm_coordC_eq_one {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {L L1 L2 : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hY : (L.map (·.2.1)).Perm
      (((List.range q).map fun b => pack5 (3 * q + 6) 1 1 0 b 0) ++
        ((List.range q).flatMap fun b =>
          List.replicate (T.countP (fun t => t.2.1 == b) - 1) (pack5 (3 * q + 6) 1 0 0 b 0)) ++
        ((List.range q).map fun c => pack5 (3 * q + 6) 0 0 0 0 c) ++
        ((List.range q).flatMap fun c =>
          List.replicate (T.countP (fun t => t.2.2 == c) - 1) (pack5 (3 * q + 6) 0 2 0 0 c))))
    (hL1_shape : ∀ p ∈ L1,
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 1 a' 0 q, pack5 (3 * q + 6) 1 1 0 b' 0,
             pack5 (3 * q + 6) 0 0 (q - a') (q - b') 0)) ∨
      (∃ a' < q, ∃ b' < q,
        p = (pack5 (3 * q + 6) 0 0 a' 0 q, pack5 (3 * q + 6) 1 0 0 b' 0,
             pack5 (3 * q + 6) 0 2 (q - a') (q - b') 0)))
    (hL_perm_split : L.Perm (L1 ++ L2))
    (e2 : Fin T.length ≃ Fin L2.length) (S : Finset (Fin T.length))
    (hL2_shape : ∀ r : Fin T.length,
      (r ∈ S ∧ L2[e2 r] = (pack5 (3 * q + 6) 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
          pack5 (3 * q + 6) 0 0 0 0 (T[r]).2.2,
          pack5 (3 * q + 6) 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0)) ∨
      (r ∉ S ∧ L2[e2 r] = (pack5 (3 * q + 6) 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2),
          pack5 (3 * q + 6) 0 2 0 0 (T[r]).2.2,
          pack5 (3 * q + 6) 0 0 (q - (T[r]).1) (q - (T[r]).2.1) 0))) :
    ∀ c < q, #{r ∈ S | (T[r]).2.2 = c} = 1 := by
  classical
  set R := 3 * q + 6
  have hbnd_fin : ∀ r : Fin T.length, (T[r]).1 < q ∧ (T[r]).2.1 < q ∧ (T[r]).2.2 < q := fun r =>
    hbnd _ (List.getElem_mem r.2)
  intro c hc
  have hL2_C : (L2.map (·.2.1)).count (pack5 R 0 0 0 0 c) = #{r ∈ S | (T[r]).2.2 = c} := by
    rw [count_map_list', countP_eq_card_fin']
    refine Finset.card_bij (fun i _ => e2.symm i)
      (fun i hi => ?_) (fun _ _ _ _ h => e2.symm.injective h) (fun r hr => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi ⊢
      have htr := hbnd_fin (e2.symm i)
      have hsh_i := hL2_shape (e2.symm i)
      simp only [Equiv.apply_symm_apply] at hsh_i
      rcases hsh_i with ⟨hrS, hsh⟩ | ⟨_, hsh⟩
      · have hEq : pack5 R 0 0 0 0 (T[e2.symm i]).2.2 = pack5 R 0 0 0 0 c := by rw [← hi, hsh]
        exact ⟨hrS, (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).2.2.2.2⟩
      · have hEq : pack5 R 0 2 0 0 (T[e2.symm i]).2.2 = pack5 R 0 0 0 0 c := by rw [← hi, hsh]
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).2.1
        omega
    · simp only [Finset.mem_filter] at hr
      refine ⟨e2 r, ?_, e2.symm_apply_apply r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      rcases hL2_shape r with ⟨_, hsh⟩ | ⟨hrS, _⟩
      · rw [hsh]; simp only [Fin.getElem_fin] at hr; simp [hr.2]
      · exact absurd hr.1 hrS
  have h1zero : (L1.map (·.2.1)).count (pack5 R 0 0 0 0 c) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨p, hp1, hpeq⟩ := List.mem_map.mp hmem
    rcases hL1_shape p hp1 with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩
    · have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hpeq).1
      omega
    · have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hpeq).1
      omega
  have htot : (L.map (·.2.1)).count (pack5 R 0 0 0 0 c) = 1 := by
    rw [hY.count_eq, List.count_append, List.count_append, List.count_append]
    rw [count_map_range_of_inj' (fun i hi j hj h =>
      (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) h).2.2.2.1)]
    rw [count_flatMap_replicate_of_inj' (fun i hi j hj h =>
      (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) h).2.2.2.1)]
    rw [count_map_range_of_inj' (fun i hi j hj h =>
      (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) h).2.2.2.2)]
    rw [count_flatMap_replicate_of_inj' (fun i hi j hj h =>
      (pack5_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) h).2.2.2.2)]
    have hc1 : (if ∃ i < q, pack5 R 1 1 0 i 0 = pack5 R 0 0 0 0 c then 1 else 0) = 0 :=
      ite_eq_right fun ⟨i, hi, hEq⟩ => by
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).1
        omega
    have hc2 : ∑ i ∈ Finset.range q,
        (if pack5 R 1 0 0 i 0 = pack5 R 0 0 0 0 c then T.countP (fun t => t.2.1 == i) - 1
         else 0) = 0 :=
      sum_range_ite_eq_zero fun i hi hEq => by
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).1
        omega
    have hc3 : (if ∃ i < q, pack5 R 0 0 0 0 i = pack5 R 0 0 0 0 c then 1 else 0) = 1 :=
      ite_eq_left ⟨c, hc, rfl⟩
    have hc4 : ∑ i ∈ Finset.range q,
        (if pack5 R 0 2 0 0 i = pack5 R 0 0 0 0 c then T.countP (fun t => t.2.2 == i) - 1
         else 0) = 0 :=
      sum_range_ite_eq_zero fun i hi hEq => by
        have := (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hEq).2.1
        omega
    omega
  have hsp : (L.map (·.2.1)).count (pack5 R 0 0 0 0 c) =
      (L1.map (·.2.1)).count (pack5 R 0 0 0 0 c) +
        (L2.map (·.2.1)).count (pack5 R 0 0 0 0 c) := by
    rw [(hL_perm_split.map (·.2.1)).count_eq, List.map_append, List.count_append]
  omega

private theorem mem_threeDimMatching_of_mem_n3dm {x : ThreeDimMatchingInstance}
    (hv : valid3DM x = true) (h : threeDimMatchingToN3DM x ∈ N3DM) :
    x ∈ ThreeDimMatching := by
  have hbnd : ∀ t ∈ x.triples, t.1 < x.size ∧ t.2.1 < x.size ∧ t.2.2 < x.size :=
    triples_lt_of_valid3DM hv
  rw [threeDimMatchingToN3DM_of_valid hv] at h
  obtain ⟨L, hX, hY, hZ, hsum⟩ := mem_N3DM_iff_exists_triples.mp h
  dsimp only at hX hY hZ hsum
  have htriple_shape := n3dm_triple_shape hbnd hX hY hZ hsum
  obtain ⟨hL1_shape, hL2_map, hL_perm_split⟩ := n3dm_L1_shape_and_split hX htriple_shape
  obtain ⟨e2, S, hL2_shape⟩ := n3dm_L2_extract hbnd htriple_shape hL2_map
  have hab_balance := n3dm_hab_balance hbnd hZ hL1_shape hL_perm_split e2 S hL2_shape
  rw [mem_threeDimMatching_iff]
  exact ⟨hbnd, S,
    n3dm_coordA_eq_one hbnd hX hL1_shape hL_perm_split hab_balance,
    n3dm_coordB_eq_one hbnd hY htriple_shape hL1_shape hL_perm_split hab_balance,
    n3dm_coordC_eq_one hbnd hY hL1_shape hL_perm_split e2 S hL2_shape⟩

/-- **Correctness of the reduction `ThreeDimMatching → N3DM`**. -/
theorem threeDimMatchingToN3DM_mem_iff (x : ThreeDimMatchingInstance) :
    threeDimMatchingToN3DM x ∈ N3DM ↔ x ∈ ThreeDimMatching := by
  by_cases hv : valid3DM x = true
  · exact ⟨mem_threeDimMatching_of_mem_n3dm hv, mem_n3dm_of_mem_threeDimMatching⟩
  · have hvf : valid3DM x = false := Bool.eq_false_iff.mpr hv
    refine iff_of_false ?_ fun hx => hv (valid3DM_of_mem hx)
    rw [threeDimMatchingToN3DM_of_invalid hvf]
    exact n3dmNoInstance_notMem

/-- `ThreeDimMatching` reduces in polynomial time to `N3DM`. -/
theorem polyTimeReducible_threeDimMatching_n3dm :
    PolyTimeReducible encThreeDimMatching encN3DM ThreeDimMatching N3DM :=
  ⟨threeDimMatchingToN3DM, computableInPolyTime_threeDimMatchingToN3DM,
    fun x => (threeDimMatchingToN3DM_mem_iff x).symm⟩

/-- **Numerical 3-Dimensional Matching (`N3DM`) is `NP`-hard** unconditionally under standard Lean
axioms. -/
theorem n3dm_npHard : NPHard encN3DM N3DM :=
  threeDimMatching_npHard.trans polyTimeReducible_threeDimMatching_n3dm

end Papers.arxiv_2603_06405
