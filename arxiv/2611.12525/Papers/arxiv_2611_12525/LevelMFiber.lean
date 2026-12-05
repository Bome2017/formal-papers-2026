module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/licenses/by/4.0/ -> https://arxiv.org/abs/2611.12525v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.ExcursionBijection
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Nat-Skeleton Cyclic Lemma and the Level-`m` Fiber Theorem

This module proves the level-`m` cyclic excursion factorization theorem (Theorem 2.2 / (2.5) of
the paper):

1. **Nat-skeleton DFS decoder**: `decodePosNat`, `decodeNegNat`, `decodePosForestNat`, and
   `decodeNegForestNat` mirror `decodePosForest` on the leaf-count lists `l₁, l₂ : List ℕ` and
   characterize `decodePosForest k₀ Lpos Lneg = some (_, [], [])` precisely by the Łukasiewicz
   positivity condition on `blockSums l₁ l₂` (`decodePosForest_iff_lukasiewicz`).
2. **Cyclic rotation and averaging**: `rotStepList` / `rotIterList` cyclically rotate
   `(Lpos, Lneg)` in `ExcListPair p r k₀`, shifting `blockSums` by `drop`/`take`. By
   `cyclic_lemma`, exactly `k₀` of the `p` cyclic shifts are valid DFS encodings.
3. **Level-`m` fiber theorem** (`bgwLaw_levelM_fiber_eq`, `bgwLaw_levelM_fiber_fin_eq`): for any
   `m ≥ 1` and `t₀ : TruncTree m` with `k₀ = vertexLabelCount m t₀ ≥ 1`, the `bgwLaw`
   weighted sum over `{t // truncateTree m t = t₀, len pos = p, len neg = r}` with any
   permutation-invariant functionals `gPos`, `gNeg` equals `(k₀ / p) * truncWeight m ξ η t₀`
   times the independent excursion sum over `ExcListPair p r k₀` (equivalently over
   `(Fin p → PosTree) × (Fin r → NegTree)` with total leaf counts `r` and `p - k₀`).
-/

public section

namespace Papers.arxiv_2611_12525

open scoped BigOperators ENNReal

/-! ### 1. Block sums and the Nat-skeleton DFS decoder -/

private theorem list_sum_take_le (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop k l, List.sum_append]
  exact Nat.le_add_right _ _

/-- Block sums of `l₂` of sizes specified by `l₁`: for `l₁ = [a₀, a₁, ...]`, partitions
`l₂` into consecutive blocks of lengths `a₀, a₁, ...` and returns their sums. -/
def blockSums : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l₁, l₂ => (l₂.take a).sum :: blockSums l₁ (l₂.drop a)

@[simp]
theorem blockSums_nil_left (l₂ : List ℕ) : blockSums [] l₂ = [] := by rw [blockSums]

@[simp]
theorem blockSums_cons_left (a : ℕ) (l₁ l₂ : List ℕ) :
    blockSums (a :: l₁) l₂ = (l₂.take a).sum :: blockSums l₁ (l₂.drop a) := by
  rw [blockSums]

theorem length_blockSums (l₁ l₂ : List ℕ) : (blockSums l₁ l₂).length = l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => rfl
  | cons a l₁ ih => simp [ih]

theorem sum_blockSums_of_sum_le {l₁ l₂ : List ℕ} (h : l₁.sum ≤ l₂.length) :
    (blockSums l₁ l₂).sum = (l₂.take l₁.sum).sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.sum_cons, blockSums_cons_left] at h ⊢
    have hle : l₁.sum ≤ (l₂.drop a).length := by rw [List.length_drop]; omega
    rw [ih hle, List.take_add, List.sum_append]

theorem take_sum_blockSums_of_sum_le {l₁ l₂ : List ℕ} (k : ℕ)
    (h : (l₁.take k).sum ≤ l₂.length) :
    ((blockSums l₁ l₂).take k).sum = (l₂.take (l₁.take k).sum).sum := by
  induction k generalizing l₁ l₂ with
  | zero => simp
  | succ k ih =>
    cases l₁ with
    | nil => simp
    | cons a l₁ =>
      simp only [List.take_succ_cons, List.sum_cons, blockSums_cons_left] at h ⊢
      have hle : (l₁.take k).sum ≤ (l₂.drop a).length := by rw [List.length_drop]; omega
      rw [ih hle, List.take_add, List.sum_append]

theorem blockSums_append_of_sum_eq {u₁ v₁ u₂ v₂ : List ℕ} (h : u₁.sum = u₂.length) :
    blockSums (u₁ ++ v₁) (u₂ ++ v₂) = blockSums u₁ u₂ ++ blockSums v₁ v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    have hu : u₂ = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst hu; simp
  | cons a u₁ ih =>
    simp only [List.sum_cons] at h
    have ha : a ≤ u₂.length := by omega
    simp only [List.cons_append, blockSums_cons_left, List.take_append_of_le_length ha,
      List.drop_append_of_le_length ha]
    congr 1
    exact ih (by rw [List.length_drop]; omega)

theorem blockSums_shiftStep {l₁ l₂ : List ℕ} (h12 : l₁.sum = l₂.length) :
    (match l₁ with
      | [] => blockSums [] l₂
      | a :: l₁' => blockSums (l₁' ++ [a]) (l₂.drop a ++ l₂.take a)) =
      (blockSums l₁ l₂).drop 1 ++ (blockSums l₁ l₂).take 1 := by
  cases l₁ with
  | nil => simp
  | cons a l₁ =>
    simp only [blockSums_cons_left, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    have ha : a ≤ l₂.length := by rw [← h12, List.sum_cons]; exact Nat.le_add_right _ _
    have hsum : l₁.sum = (l₂.drop a).length := by
      rw [List.length_drop, ← h12, List.sum_cons]; omega
    rw [blockSums_append_of_sum_eq hsum]
    congr 1
    simp only [blockSums_cons_left, blockSums_nil_left]
    have hlen : (l₂.take a).length = a := by rw [List.length_take]; omega
    rw [List.take_of_length_le (le_of_eq hlen)]

mutual
  /-- Nat-skeleton decoder for one positive tree, returning remaining suffixes `(r₁, r₂)`. -/
  def decodePosNat : ∀ (l₁ l₂ : List ℕ),
      Option { p : List ℕ × List ℕ // p.1.length + p.2.length < l₁.length + l₂.length }
    | [], _ => none
    | a :: l₁', l₂ =>
      match decodeNegForestNat a l₁' l₂ with
      | none => none
      | some ⟨p, hlen⟩ =>
        some ⟨p, by have hle : p.1.length + p.2.length ≤ l₁'.length + l₂.length := hlen
                    simp only [List.length_cons]; omega⟩
  termination_by l₁ l₂ => (l₁.length + l₂.length, 0)

  /-- Nat-skeleton decoder for one negative tree, returning remaining suffixes `(r₁, r₂)`. -/
  def decodeNegNat : ∀ (l₁ l₂ : List ℕ),
      Option { p : List ℕ × List ℕ // p.1.length + p.2.length < l₁.length + l₂.length }
    | _, [] => none
    | l₁, b :: l₂' =>
      match decodePosForestNat b l₁ l₂' with
      | none => none
      | some ⟨p, hlen⟩ =>
        some ⟨p, by have hle : p.1.length + p.2.length ≤ l₁.length + l₂'.length := hlen
                    simp only [List.length_cons]; omega⟩
  termination_by l₁ l₂ => (l₁.length + l₂.length, 0)

  /-- Nat-skeleton decoder for `n` positive trees. -/
  def decodePosForestNat : ℕ → ∀ (l₁ l₂ : List ℕ),
      Option { p : List ℕ × List ℕ // p.1.length + p.2.length ≤ l₁.length + l₂.length }
    | 0, l₁, l₂ => some ⟨(l₁, l₂), le_rfl⟩
    | n + 1, l₁, l₂ =>
      match decodePosNat l₁ l₂ with
      | none => none
      | some ⟨(r₁, r₂), hlen₁⟩ =>
        match decodePosForestNat n r₁ r₂ with
        | none => none
        | some ⟨p, hle₂⟩ =>
          some ⟨p, by
            have h1 : r₁.length + r₂.length < l₁.length + l₂.length := hlen₁
            have h2 : p.1.length + p.2.length ≤ r₁.length + r₂.length := hle₂
            omega⟩
  termination_by n l₁ l₂ => (l₁.length + l₂.length, n + 1)

  /-- Nat-skeleton decoder for `n` negative trees. -/
  def decodeNegForestNat : ℕ → ∀ (l₁ l₂ : List ℕ),
      Option { p : List ℕ × List ℕ // p.1.length + p.2.length ≤ l₁.length + l₂.length }
    | 0, l₁, l₂ => some ⟨(l₁, l₂), le_rfl⟩
    | n + 1, l₁, l₂ =>
      match decodeNegNat l₁ l₂ with
      | none => none
      | some ⟨(r₁, r₂), hlen₁⟩ =>
        match decodeNegForestNat n r₁ r₂ with
        | none => none
        | some ⟨p, hle₂⟩ =>
          some ⟨p, by
            have h1 : r₁.length + r₂.length < l₁.length + l₂.length := hlen₁
            have h2 : p.1.length + p.2.length ≤ r₁.length + r₂.length := hle₂
            omega⟩
  termination_by n l₁ l₂ => (l₁.length + l₂.length, n + 1)
end

private theorem decodeNat_eq_decode_aux :
    ∀ (N : ℕ) (Lpos : List PosTree) (Lneg : List NegTree),
      Lpos.length + Lneg.length ≤ N →
      (decodePosTree Lpos Lneg).map (fun p ↦
          (p.1.2.1.map (fun τ ↦ zeroLabelCount τ.1),
           p.1.2.2.map (fun τ ↦ zeroLabelCount τ.1))) =
        (decodePosNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
          (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).map Subtype.val ∧
      (decodeNegTree Lpos Lneg).map (fun p ↦
          (p.1.2.1.map (fun τ ↦ zeroLabelCount τ.1),
           p.1.2.2.map (fun τ ↦ zeroLabelCount τ.1))) =
        (decodeNegNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
          (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).map Subtype.val ∧
      (∀ n : ℕ,
        (decodePosForest n Lpos Lneg).map (fun p ↦
            (p.1.2.1.map (fun τ ↦ zeroLabelCount τ.1),
             p.1.2.2.map (fun τ ↦ zeroLabelCount τ.1))) =
          (decodePosForestNat n (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
            (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).map Subtype.val) ∧
      (∀ n : ℕ,
        (decodeNegForest n Lpos Lneg).map (fun p ↦
            (p.1.2.1.map (fun τ ↦ zeroLabelCount τ.1),
             p.1.2.2.map (fun τ ↦ zeroLabelCount τ.1))) =
          (decodeNegForestNat n (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
            (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).map Subtype.val) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Lpos Lneg hlenN
    let mapZ : List PosTree × List NegTree → List ℕ × List ℕ :=
      fun p ↦ (p.1.map (fun τ ↦ zeroLabelCount τ.1), p.2.map (fun τ ↦ zeroLabelCount τ.1))
    have hpos :
        (decodePosTree Lpos Lneg).map (fun p ↦ mapZ p.1.2) =
          (decodePosNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
            (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).map Subtype.val := by
      cases Lpos with
      | nil =>
        rw [decodePosTree_nil_map mapZ, List.map_nil, decodePosNat.eq_1]; rfl
      | cons τ Lpos' =>
        rw [List.map_cons, decodePosTree_cons_map mapZ, decodePosNat.eq_2]
        have hih := (ih (Lpos'.length + Lneg.length)
          (by simp only [List.length_cons] at hlenN; omega) Lpos' Lneg le_rfl).2.2.2
          (zeroLabelCount τ.1)
        change (decodeNegForest (zeroLabelCount τ.1) Lpos' Lneg).map
            (fun q ↦ mapZ q.1.2) = _ at hih
        rw [hih]
        cases decodeNegForestNat (zeroLabelCount τ.1)
            (Lpos'.map (fun τ ↦ zeroLabelCount τ.1))
            (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) <;> rfl
    have hneg :
        (decodeNegTree Lpos Lneg).map (fun p ↦ mapZ p.1.2) =
          (decodeNegNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
            (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).map Subtype.val := by
      cases Lneg with
      | nil =>
        rw [decodeNegTree_nil_map mapZ, List.map_nil, decodeNegNat.eq_1]; rfl
      | cons τ Lneg' =>
        rw [List.map_cons, decodeNegTree_cons_map mapZ, decodeNegNat.eq_2]
        have hih := (ih (Lpos.length + Lneg'.length)
          (by simp only [List.length_cons] at hlenN; omega) Lpos Lneg' le_rfl).2.2.1
          (zeroLabelCount τ.1)
        change (decodePosForest (zeroLabelCount τ.1) Lpos Lneg').map
            (fun q ↦ mapZ q.1.2) = _ at hih
        rw [hih]
        cases decodePosForestNat (zeroLabelCount τ.1)
            (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
            (Lneg'.map (fun τ ↦ zeroLabelCount τ.1)) <;> rfl
    refine ⟨hpos, hneg, ?_, ?_⟩
    · intro n
      induction n generalizing Lpos Lneg with
      | zero =>
        change (decodePosForest 0 Lpos Lneg).map (fun p ↦ mapZ p.1.2) = _
        rw [decodePosForest_zero_map mapZ, decodePosForestNat.eq_1]; rfl
      | succ n ihn =>
        have hsucc := decodePosForest_succ_map mapZ n Lpos Lneg
        change (decodePosForest (n + 1) Lpos Lneg).map (fun p ↦ mapZ p.1.2) = _
        rw [hsucc, decodePosForestNat.eq_2]
        cases h₁ : decodePosTree Lpos Lneg with
        | none =>
          cases h₂ : decodePosNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
              (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) with
          | none => rfl
          | some _ => rw [h₁, h₂] at hpos; simp at hpos
        | some q₁ =>
          cases h₂ : decodePosNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
              (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) with
          | none => rw [h₁, h₂] at hpos; simp at hpos
          | some q₂ =>
            rw [h₁, h₂] at hpos; simp only [Option.map_some, Option.some.injEq] at hpos
            dsimp only [mapZ] at hpos
            rw [Prod.mk.injEq] at hpos
            obtain ⟨hr1, hr2⟩ := hpos
            have hih := (ih (q₁.1.2.1.length + q₁.1.2.2.length)
              (Nat.lt_of_lt_of_le q₁.2 hlenN) q₁.1.2.1 q₁.1.2.2 le_rfl).2.2.1 n
            change (decodePosForest n q₁.1.2.1 q₁.1.2.2).map (fun p ↦ mapZ p.1.2) = _ at hih
            rw [hr1, hr2] at hih
            dsimp only
            rw [hih]
            cases decodePosForestNat n q₂.1.1 q₂.1.2 <;> rfl
    · intro n
      induction n generalizing Lpos Lneg with
      | zero =>
        change (decodeNegForest 0 Lpos Lneg).map (fun p ↦ mapZ p.1.2) = _
        rw [decodeNegForest_zero_map mapZ, decodeNegForestNat.eq_1]; rfl
      | succ n ihn =>
        have hsucc := decodeNegForest_succ_map mapZ n Lpos Lneg
        change (decodeNegForest (n + 1) Lpos Lneg).map (fun p ↦ mapZ p.1.2) = _
        rw [hsucc, decodeNegForestNat.eq_2]
        cases h₁ : decodeNegTree Lpos Lneg with
        | none =>
          cases h₂ : decodeNegNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
              (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) with
          | none => rfl
          | some _ => rw [h₁, h₂] at hneg; simp at hneg
        | some q₁ =>
          cases h₂ : decodeNegNat (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
              (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) with
          | none => rw [h₁, h₂] at hneg; simp at hneg
          | some q₂ =>
            rw [h₁, h₂] at hneg; simp only [Option.map_some, Option.some.injEq] at hneg
            dsimp only [mapZ] at hneg
            rw [Prod.mk.injEq] at hneg
            obtain ⟨hr1, hr2⟩ := hneg
            have hih := (ih (q₁.1.2.1.length + q₁.1.2.2.length)
              (Nat.lt_of_lt_of_le q₁.2 hlenN) q₁.1.2.1 q₁.1.2.2 le_rfl).2.2.2 n
            change (decodeNegForest n q₁.1.2.1 q₁.1.2.2).map (fun p ↦ mapZ p.1.2) = _ at hih
            rw [hr1, hr2] at hih
            dsimp only
            rw [hih]
            cases decodeNegForestNat n q₂.1.1 q₂.1.2 <;> rfl

private theorem decodePosForest_eq_nil_iff_nat {n : ℕ}
    {Lpos : List PosTree} {Lneg : List NegTree} :
    (∃ p, decodePosForest n Lpos Lneg = some p ∧ p.1.2.1 = [] ∧ p.1.2.2 = []) ↔
      ∃ q, decodePosForestNat n (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
        (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) = some q ∧ q.1 = ([], []) := by
  have h := (decodeNat_eq_decode_aux (Lpos.length + Lneg.length) Lpos Lneg le_rfl).2.2.1 n
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    rw [hp, Option.map_some] at h
    cases hnat : decodePosForestNat n (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
        (Lneg.map (fun τ ↦ zeroLabelCount τ.1)) with
    | none => rw [hnat] at h; simp at h
    | some q =>
      rw [hnat, Option.map_some, Option.some.injEq] at h
      exact ⟨q, rfl, by rw [← h, h1, h2]; simp⟩
  · rintro ⟨q, hq, hnil⟩
    rw [hq, Option.map_some] at h
    cases hdec : decodePosForest n Lpos Lneg with
    | none => rw [hdec] at h; simp at h
    | some p =>
      rw [hdec, Option.map_some, Option.some.injEq] at h
      rw [hnil, Prod.mk.injEq] at h
      exact ⟨p, rfl, List.map_eq_nil_iff.mp h.1, List.map_eq_nil_iff.mp h.2⟩

private theorem decodeNat_sound_aux :
    ∀ (N : ℕ) (l₁ l₂ : List ℕ), l₁.length + l₂.length ≤ N →
      (∀ p, decodePosNat l₁ l₂ = some p → ∃ u₁ u₂,
        l₁ = u₁ ++ p.1.1 ∧ l₂ = u₂ ++ p.1.2 ∧ 1 ≤ u₁.length ∧
        u₁.sum = u₂.length ∧ u₂.sum + 1 = u₁.length ∧
        ∀ k, 1 ≤ k → k < u₁.length → k ≤ (u₂.take (u₁.take k).sum).sum) ∧
      (∀ p, decodeNegNat l₁ l₂ = some p → ∃ w₁ w₂,
        l₁ = w₁ ++ p.1.1 ∧ l₂ = w₂ ++ p.1.2 ∧ 1 ≤ w₂.length ∧
        w₁.sum + 1 = w₂.length ∧ w₂.sum = w₁.length ∧
        ∀ j, j < w₁.length → j + 1 ≤ (w₂.take (1 + (w₁.take j).sum)).sum) ∧
      (∀ (n : ℕ) p, decodePosForestNat n l₁ l₂ = some p → ∃ u₁ u₂,
        l₁ = u₁ ++ p.1.1 ∧ l₂ = u₂ ++ p.1.2 ∧ n ≤ u₁.length ∧
        u₁.sum = u₂.length ∧ u₂.sum + n = u₁.length ∧
        ∀ k, 1 ≤ k → k < u₁.length → k < (u₂.take (u₁.take k).sum).sum + n) ∧
      (∀ (m : ℕ) p, decodeNegForestNat m l₁ l₂ = some p → ∃ v₁ v₂,
        l₁ = v₁ ++ p.1.1 ∧ l₂ = v₂ ++ p.1.2 ∧ m ≤ v₂.length ∧
        v₁.sum + m = v₂.length ∧ v₂.sum = v₁.length ∧
        ∀ j, j < v₁.length → j + 1 ≤ (v₂.take (m + (v₁.take j).sum)).sum) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l₁ l₂ hlenN
    have hpos : ∀ p, decodePosNat l₁ l₂ = some p → ∃ u₁ u₂,
        l₁ = u₁ ++ p.1.1 ∧ l₂ = u₂ ++ p.1.2 ∧ 1 ≤ u₁.length ∧
        u₁.sum = u₂.length ∧ u₂.sum + 1 = u₁.length ∧
        ∀ k, 1 ≤ k → k < u₁.length → k ≤ (u₂.take (u₁.take k).sum).sum := by
      intro p hp
      cases l₁ with
      | nil => simp [decodePosNat.eq_1] at hp
      | cons a l₁' =>
        rw [decodePosNat.eq_2] at hp
        cases hsub : decodeNegForestNat a l₁' l₂ with
        | none => simp [hsub] at hp
        | some q =>
          rw [hsub] at hp; simp only [Option.some.injEq] at hp; subst hp
          have ihq := (ih (l₁'.length + l₂.length)
            (by simp only [List.length_cons] at hlenN; omega) l₁' l₂ le_rfl).2.2.2 a q hsub
          rcases ihq with ⟨v₁, v₂, hv1, hv2, hmv, hvsum1, hvsum2, hvineq⟩
          refine ⟨a :: v₁, v₂, congrArg (a :: ·) hv1, hv2, by simp,
            by rw [List.sum_cons, Nat.add_comm]; exact hvsum1, by simp [hvsum2], ?_⟩
          intro k hk1 hk2
          cases k with
          | zero => omega
          | succ j =>
            simp only [List.take_succ_cons, List.sum_cons]
            simp only [List.length_cons] at hk2
            have hj : j < v₁.length := by omega
            exact hvineq j hj
    have hneg : ∀ p, decodeNegNat l₁ l₂ = some p → ∃ w₁ w₂,
        l₁ = w₁ ++ p.1.1 ∧ l₂ = w₂ ++ p.1.2 ∧ 1 ≤ w₂.length ∧
        w₁.sum + 1 = w₂.length ∧ w₂.sum = w₁.length ∧
        ∀ j, j < w₁.length → j + 1 ≤ (w₂.take (1 + (w₁.take j).sum)).sum := by
      intro p hp
      cases l₂ with
      | nil => simp [decodeNegNat.eq_1] at hp
      | cons b l₂' =>
        rw [decodeNegNat.eq_2] at hp
        cases hsub : decodePosForestNat b l₁ l₂' with
        | none => simp [hsub] at hp
        | some q =>
          rw [hsub] at hp; simp only [Option.some.injEq] at hp; subst hp
          have ihq := (ih (l₁.length + l₂'.length)
            (by simp only [List.length_cons] at hlenN; omega) l₁ l₂' le_rfl).2.2.1 b q hsub
          rcases ihq with ⟨z₁, z₂, hz1, hz2, hbz, hzsum1, hzsum2, hzineq⟩
          refine ⟨z₁, b :: z₂, hz1, congrArg (b :: ·) hz2, by simp,
            by simp [hzsum1], by rw [List.sum_cons, Nat.add_comm]; exact hzsum2, ?_⟩
          intro j hj
          rw [Nat.add_comm 1, List.take_succ_cons, List.sum_cons]
          by_cases hj0 : j = 0
          · subst hj0
            by_cases hb0 : b = 0
            · subst hb0
              rw [decodePosForestNat.eq_1] at hsub
              simp only [Option.some.injEq] at hsub
              have hlenz : z₁.length = 0 := by
                have h1 := congrArg (fun p ↦ p.1.1.length) hsub
                have h2 := congrArg List.length hz1
                rw [List.length_append] at h2; dsimp only at h1; omega
              omega
            · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
              simp; omega
          · have hlt := hzineq j (by omega) hj
            omega
    refine ⟨hpos, hneg, ?_, ?_⟩
    · intro n
      induction n generalizing l₁ l₂ with
      | zero =>
        intro p hp; rw [decodePosForestNat.eq_1] at hp
        simp only [Option.some.injEq] at hp; subst hp
        exact ⟨[], [], rfl, rfl, le_rfl, rfl, rfl, fun k hk1 hk2 ↦ by simp at hk2⟩
      | succ n ihn =>
        intro p hp; rw [decodePosForestNat.eq_2] at hp
        cases h₁ : decodePosNat l₁ l₂ with
        | none => simp [h₁] at hp
        | some q₁ =>
          rcases q₁ with ⟨⟨r₁, r₂⟩, hlen₁⟩
          rw [h₁] at hp; dsimp only at hp
          cases h₂ : decodePosForestNat n r₁ r₂ with
          | none => simp [h₂] at hp
          | some q₂ =>
            rcases q₂ with ⟨⟨r₁', r₂'⟩, hle₂⟩
            rw [h₂] at hp; simp only [Option.some.injEq] at hp; subst hp
            obtain ⟨t₁, t₂, ht1, ht2, htlen, htsum1, htsum2, htineq⟩ := hpos _ h₁
            have ihq := (ih (r₁.length + r₂.length)
              (Nat.lt_of_lt_of_le hlen₁ hlenN) r₁ r₂ le_rfl).2.2.1 n _ h₂
            rcases ihq with ⟨v₁, v₂, hv1, hv2, hvlen, hvsum1, hvsum2, hvineq⟩
            refine ⟨t₁ ++ v₁, t₂ ++ v₂,
              by calc l₁ = t₁ ++ r₁ := ht1
                   _ = t₁ ++ (v₁ ++ r₁') := by rw [hv1]
                   _ = (t₁ ++ v₁) ++ r₁' := (List.append_assoc _ _ _).symm,
              by calc l₂ = t₂ ++ r₂ := ht2
                   _ = t₂ ++ (v₂ ++ r₂') := by rw [hv2]
                   _ = (t₂ ++ v₂) ++ r₂' := (List.append_assoc _ _ _).symm,
              by simp only [List.length_append]; omega,
              by simp only [List.sum_append, List.length_append, htsum1, hvsum1],
              by simp only [List.sum_append, List.length_append]; omega, ?_⟩
            intro k hk1 hk2
            simp only [List.length_append] at hk2
            by_cases hk_lt : k < t₁.length
            · rw [List.take_append_of_le_length (Nat.le_of_lt hk_lt)]
              have hle_sum : (t₁.take k).sum ≤ t₂.length := by
                rw [← htsum1]; exact list_sum_take_le t₁ k
              rw [List.take_append_of_le_length hle_sum]
              have := htineq k hk1 hk_lt
              omega
            · have hk_ge : t₁.length ≤ k := by omega
              have htake1 : (t₁ ++ v₁).take k = t₁ ++ v₁.take (k - t₁.length) := by
                rw [List.take_append]; congr 1
                rw [List.take_of_length_le hk_ge]
              rw [htake1, List.sum_append, htsum1]
              have htake2 : (t₂ ++ v₂).take (t₂.length + (v₁.take (k - t₁.length)).sum) =
                  t₂ ++ v₂.take (v₁.take (k - t₁.length)).sum := by
                rw [List.take_append]; simp
              rw [htake2, List.sum_append]
              by_cases hkz : k - t₁.length = 0
              · have hk_eq : k = t₁.length := by omega
                have hv_pos : 1 ≤ n := by
                  by_contra hcon
                  simp only [not_le, Nat.lt_one_iff] at hcon
                  subst hcon
                  rw [decodePosForestNat.eq_1] at h₂
                  simp only [Option.some.injEq] at h₂
                  have hlenv : v₁.length = 0 := by
                    have h1 : r₁.length = r₁'.length :=
                      congrArg (fun p : {p : List ℕ × List ℕ // _} ↦ p.1.1.length) h₂
                    have h2 : r₁.length = v₁.length + r₁'.length := by
                      rw [hv1, List.length_append]
                    omega
                  omega
                rw [hkz, List.take_zero, List.sum_nil, List.take_zero, List.sum_nil, add_zero]
                omega
              · have hne : 1 ≤ k - t₁.length := Nat.pos_of_ne_zero hkz
                have hlt_v : k - t₁.length < v₁.length := by omega
                have := hvineq (k - t₁.length) hne hlt_v
                omega
    · intro m
      induction m generalizing l₁ l₂ with
      | zero =>
        intro p hp; rw [decodeNegForestNat.eq_1] at hp
        simp only [Option.some.injEq] at hp; subst hp
        exact ⟨[], [], rfl, rfl, le_rfl, rfl, rfl, fun j hj ↦ by simp at hj⟩
      | succ m ihm =>
        intro p hp; rw [decodeNegForestNat.eq_2] at hp
        cases h₁ : decodeNegNat l₁ l₂ with
        | none => simp [h₁] at hp
        | some q₁ =>
          rcases q₁ with ⟨⟨r₁, r₂⟩, hlen₁⟩
          rw [h₁] at hp; dsimp only at hp
          cases h₂ : decodeNegForestNat m r₁ r₂ with
          | none => simp [h₂] at hp
          | some q₂ =>
            rcases q₂ with ⟨⟨r₁', r₂'⟩, hle₂⟩
            rw [h₂] at hp; simp only [Option.some.injEq] at hp; subst hp
            obtain ⟨w₁, w₂, hw1, hw2, hwlen, hwsum1, hwsum2, hwineq⟩ := hneg _ h₁
            have ihq := (ih (r₁.length + r₂.length)
              (Nat.lt_of_lt_of_le hlen₁ hlenN) r₁ r₂ le_rfl).2.2.2 m _ h₂
            rcases ihq with ⟨v₁, v₂, hv1, hv2, hvlen, hvsum1, hvsum2, hvineq⟩
            refine ⟨w₁ ++ v₁, w₂ ++ v₂,
              by calc l₁ = w₁ ++ r₁ := hw1
                   _ = w₁ ++ (v₁ ++ r₁') := by rw [hv1]
                   _ = (w₁ ++ v₁) ++ r₁' := (List.append_assoc _ _ _).symm,
              by calc l₂ = w₂ ++ r₂ := hw2
                   _ = w₂ ++ (v₂ ++ r₂') := by rw [hv2]
                   _ = (w₂ ++ v₂) ++ r₂' := (List.append_assoc _ _ _).symm,
              by simp only [List.length_append]; omega,
              by simp only [List.sum_append, List.length_append]; omega,
              by simp only [List.sum_append, List.length_append, hwsum2, hvsum2], ?_⟩
            intro j hj
            simp only [List.length_append] at hj
            by_cases hj_lt : j < w₁.length
            · rw [List.take_append_of_le_length (Nat.le_of_lt hj_lt)]
              have hle_sum : m + 1 + (w₁.take j).sum ≤ w₂.length + v₂.length := by
                have := list_sum_take_le w₁ j; omega
              have hle_w : 1 + (w₁.take j).sum ≤ w₂.length := by
                have := list_sum_take_le w₁ j; omega
              have hge_take : (w₂.take (1 + (w₁.take j).sum)).sum ≤
                  ((w₂ ++ v₂).take (m + 1 + (w₁.take j).sum)).sum := by
                have hsplit : (w₂ ++ v₂).take (m + 1 + (w₁.take j).sum) =
                    w₂.take (1 + (w₁.take j).sum) ++
                      ((w₂ ++ v₂).take (m + 1 + (w₁.take j).sum)).drop
                        (1 + (w₁.take j).sum) := by
                  have hsub : ((w₂ ++ v₂).take (m + 1 + (w₁.take j).sum)).take
                      (1 + (w₁.take j).sum) = (w₂ ++ v₂).take (1 + (w₁.take j).sum) := by
                    rw [List.take_take, min_eq_left (by omega)]
                  conv_lhs =>
                    rw [← List.take_append_drop (1 + (w₁.take j).sum)
                      ((w₂ ++ v₂).take (m + 1 + (w₁.take j).sum)), hsub,
                      List.take_append_of_le_length hle_w]
                rw [hsplit, List.sum_append]; omega
              have := hwineq j hj_lt
              omega
            · have hj_ge : w₁.length ≤ j := by omega
              have htake1 : (w₁ ++ v₁).take j = w₁ ++ v₁.take (j - w₁.length) := by
                rw [List.take_append]; congr 1; rw [List.take_of_length_le hj_ge]
              rw [htake1, List.sum_append]
              have hadd : m + 1 + (w₁.sum + (v₁.take (j - w₁.length)).sum) =
                  w₂.length + (m + (v₁.take (j - w₁.length)).sum) := by omega
              rw [hadd, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left]
              rw [List.sum_append, hwsum2]
              have := hvineq (j - w₁.length) (by omega)
              omega

private theorem decodeNat_isSome_aux :
    ∀ (M : ℕ) (n : ℕ) (l₁ l₂ : List ℕ), l₁.length + l₂.length ≤ M →
      (l₁.sum ≤ l₂.length → l₂.sum + 1 ≤ l₁.length →
        (decodePosNat l₁ l₂).isSome) ∧
      (l₁.sum + 1 ≤ l₂.length → l₂.sum ≤ l₁.length →
        (decodeNegNat l₁ l₂).isSome) ∧
      (l₁.sum ≤ l₂.length → l₂.sum + n ≤ l₁.length →
        (decodePosForestNat n l₁ l₂).isSome) ∧
      (l₁.sum + n ≤ l₂.length → l₂.sum ≤ l₁.length →
        (decodeNegForestNat n l₁ l₂).isSome) := by
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro n
    induction n with
    | zero =>
      intro l₁ l₂ hlenM
      refine ⟨?_, ?_, by simp [decodePosForestNat.eq_1], by simp [decodeNegForestNat.eq_1]⟩
      · intro h1 h2
        cases l₁ with
        | nil => simp at h2
        | cons a l₁' =>
          simp only [List.sum_cons, List.length_cons] at h1 h2
          rw [decodePosNat.eq_2]
          have hsub := (ih (l₁'.length + l₂.length)
            (by simp only [List.length_cons] at hlenM; omega) a l₁' l₂ le_rfl).2.2.2
            (by omega) (by omega)
          cases hdec : decodeNegForestNat a l₁' l₂ with
          | none => simp [hdec] at hsub
          | some q => simp
      · intro h1 h2
        cases l₂ with
        | nil => simp at h1
        | cons b l₂' =>
          simp only [List.sum_cons, List.length_cons] at h1 h2
          rw [decodeNegNat.eq_2]
          have hsub := (ih (l₁.length + l₂'.length)
            (by simp only [List.length_cons] at hlenM; omega) b l₁ l₂' le_rfl).2.2.1
            (by omega) (by omega)
          cases hdec : decodePosForestNat b l₁ l₂' with
          | none => simp [hdec] at hsub
          | some q => simp
    | succ n ihn =>
      intro l₁ l₂ hlenM
      have h0 := ihn l₁ l₂ hlenM
      refine ⟨h0.1, h0.2.1, ?_, ?_⟩
      · intro h1 h2
        rw [decodePosForestNat.eq_2]
        have hpos := h0.1 h1 (by omega)
        cases hdec1 : decodePosNat l₁ l₂ with
        | none => simp [hdec1] at hpos
        | some q₁ =>
          rcases q₁ with ⟨⟨r₁, r₂⟩, hlt⟩
          obtain ⟨u₁, u₂, hu1, hu2, _, husum1, husum2, _⟩ :=
            (decodeNat_sound_aux (l₁.length + l₂.length) l₁ l₂ le_rfl).1 _ hdec1
          have hsum1 : l₁.sum = u₁.sum + r₁.sum := by
            have := congrArg List.sum hu1; simpa [List.sum_append] using this
          have hlen2 : l₂.length = u₂.length + r₂.length := by
            have := congrArg List.length hu2; simpa [List.length_append] using this
          have hsum2 : l₂.sum = u₂.sum + r₂.sum := by
            have := congrArg List.sum hu2; simpa [List.sum_append] using this
          have hlen1 : l₁.length = u₁.length + r₁.length := by
            have := congrArg List.length hu1; simpa [List.length_append] using this
          have hr1 : r₁.sum ≤ r₂.length := by omega
          have hr2 : r₂.sum + n ≤ r₁.length := by omega
          have hrest := (ih (r₁.length + r₂.length)
            (Nat.lt_of_lt_of_le hlt hlenM) n r₁ r₂ le_rfl).2.2.1 hr1 hr2
          cases hdec2 : decodePosForestNat n r₁ r₂ with
          | none => simp [hdec2] at hrest
          | some q₂ => simp [hdec2]
      · intro h1 h2
        rw [decodeNegForestNat.eq_2]
        have hneg := h0.2.1 (by omega) h2
        cases hdec1 : decodeNegNat l₁ l₂ with
        | none => simp [hdec1] at hneg
        | some q₁ =>
          rcases q₁ with ⟨⟨r₁, r₂⟩, hlt⟩
          obtain ⟨w₁, w₂, hw1, hw2, _, hwsum1, hwsum2, _⟩ :=
            (decodeNat_sound_aux (l₁.length + l₂.length) l₁ l₂ le_rfl).2.1 _ hdec1
          have hsum1 : l₁.sum = w₁.sum + r₁.sum := by
            have := congrArg List.sum hw1; simpa [List.sum_append] using this
          have hlen2 : l₂.length = w₂.length + r₂.length := by
            have := congrArg List.length hw2; simpa [List.length_append] using this
          have hsum2 : l₂.sum = w₂.sum + r₂.sum := by
            have := congrArg List.sum hw2; simpa [List.sum_append] using this
          have hlen1 : l₁.length = w₁.length + r₁.length := by
            have := congrArg List.length hw1; simpa [List.length_append] using this
          have hr1 : r₁.sum + n ≤ r₂.length := by omega
          have hr2 : r₂.sum ≤ r₁.length := by omega
          have hrest := (ih (r₁.length + r₂.length)
            (Nat.lt_of_lt_of_le hlt hlenM) n r₁ r₂ le_rfl).2.2.2 hr1 hr2
          cases hdec2 : decodeNegForestNat n r₁ r₂ with
          | none => simp [hdec2] at hrest
          | some q₂ => simp [hdec2]

/-- **DFS Nat-skeleton Łukasiewicz equivalence**: given `1 ≤ k₀`, `l₁.sum = l₂.length`,
and `l₂.sum + k₀ = l₁.length`, `decodePosForestNat k₀ l₁ l₂` consumes all
of `(l₁, l₂)` iff every proper nonempty prefix of `blockSums l₁ l₂` satisfies
`-(k₀ : ℤ) < ∑_{i < k} ((c_i : ℤ) - 1)`. -/
theorem decodePosForestNat_eq_nil_iff {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {l₁ l₂ : List ℕ}
    (h12 : l₁.sum = l₂.length) (h21 : l₂.sum + k₀ = l₁.length) :
    (∃ q, decodePosForestNat k₀ l₁ l₂ = some q ∧ q.1 = ([], [])) ↔
      ∀ k ∈ Finset.Ico 1 l₁.length,
        -(k₀ : ℤ) < (((blockSums l₁ l₂).take k).sum : ℤ) - (k : ℤ) := by
  constructor
  · rintro ⟨q, hq, hnil⟩ k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨u₁, u₂, hu1, hu2, _, husum1, _, hineq⟩ :=
      (decodeNat_sound_aux (l₁.length + l₂.length) l₁ l₂ le_rfl).2.2.1 k₀ q hq
    have hnil1 : q.1.1 = [] := congrArg Prod.fst hnil
    have hnil2 : q.1.2 = [] := congrArg Prod.snd hnil
    rw [hnil1, List.append_nil] at hu1
    rw [hnil2, List.append_nil] at hu2
    rw [hu1, hu2]
    have hle : (u₁.take k).sum ≤ u₂.length := by
      rw [← husum1]
      conv_rhs => rw [← List.take_append_drop k u₁, List.sum_append]
      exact Nat.le_add_right _ _
    rw [take_sum_blockSums_of_sum_le k hle]
    have hineq_k := hineq k hk.1 (by rw [← hu1]; exact hk.2)
    omega
  · intro hwalk
    have hsome := (decodeNat_isSome_aux (l₁.length + l₂.length) k₀ l₁ l₂ le_rfl).2.2.1
      (le_of_eq h12) (le_of_eq h21)
    cases hdec : decodePosForestNat k₀ l₁ l₂ with
    | none => simp [hdec] at hsome
    | some q =>
      obtain ⟨u₁, u₂, hu1, hu2, hlen_u, husum1, husum2, _⟩ :=
        (decodeNat_sound_aux (l₁.length + l₂.length) l₁ l₂ le_rfl).2.2.1 k₀ q hdec
      have hu1_eq : u₁.length = l₁.length := by
        by_contra hne
        have hlt : u₁.length < l₁.length := by
          have hlen1 := congrArg List.length hu1
          rw [List.length_append] at hlen1
          omega
        have hk := hwalk u₁.length (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
        have htake1 : l₁.take u₁.length = u₁ := by
          rw [hu1, List.take_left]
        have hle_sum : (l₁.take u₁.length).sum ≤ l₂.length := by
          rw [htake1, hu2, List.length_append, husum1]; omega
        rw [take_sum_blockSums_of_sum_le u₁.length hle_sum, htake1, husum1, hu2,
          List.take_left] at hk
        omega
      have hr1 : q.1.1 = [] := List.length_eq_zero_iff.mp (by
        have hlen1 := congrArg List.length hu1
        rw [List.length_append] at hlen1; omega)
      have hu2_eq : u₂.length = l₂.length := by
        rw [← h12, hu1, hr1, List.append_nil, husum1]
      have hr2 : q.1.2 = [] := List.length_eq_zero_iff.mp (by
        have hlen2 := congrArg List.length hu2
        rw [List.length_append] at hlen2; omega)
      exact ⟨q, rfl, Prod.ext hr1 hr2⟩

/-- **Excursion DFS Łukasiewicz characterization**: `decodePosForest k₀ Lpos Lneg` succeeds
with empty remainders iff the block-sum walk of `Lpos, Lneg` stays strictly above `-k₀`. -/
theorem decodePosForest_iff_lukasiewicz {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Lpos : List PosTree} {Lneg : List NegTree}
    (h12 : (Lpos.map (fun τ ↦ zeroLabelCount τ.1)).sum = Lneg.length)
    (h21 : (Lneg.map (fun τ ↦ zeroLabelCount τ.1)).sum + k₀ = Lpos.length) :
    (∃ p, decodePosForest k₀ Lpos Lneg = some p ∧ p.1.2.1 = [] ∧ p.1.2.2 = []) ↔
      ∀ k ∈ Finset.Ico 1 Lpos.length,
        -(k₀ : ℤ) < (((blockSums (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
          (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).take k).sum : ℤ) - (k : ℤ) := by
  rw [decodePosForest_eq_nil_iff_nat,
    decodePosForestNat_eq_nil_iff hk₀ (by simpa using h12) (by simpa using h21)]
  simp

/-! ### 2. Cyclic rotation of `(Lpos, Lneg)` and the Cyclic Lemma count -/

/-- The space of excursion-list pairs `(Lpos, Lneg)` of lengths `(p, r)` whose zero-label counts
sum to `r` and `p - k₀` respectively. -/
abbrev ExcListPair (p r k₀ : ℕ) : Type :=
  { x : List PosTree × List NegTree //
    x.1.length = p ∧ x.2.length = r ∧
    (x.1.map (fun τ ↦ zeroLabelCount τ.1)).sum = r ∧
    (x.2.map (fun τ ↦ zeroLabelCount τ.1)).sum + k₀ = p }

/-- Validity predicate on `ExcListPair p r k₀`: `(Lpos, Lneg)` is the DFS encoding of a
`k₀`-tuple of `WellLabelledTree 1`s. -/
def ValidExcList (p r k₀ : ℕ) (x : ExcListPair p r k₀) : Prop :=
  ∃ q, decodePosForest k₀ x.1.1 x.1.2 = some q ∧ q.1.2.1 = [] ∧ q.1.2.2 = []

theorem validExcList_iff_lukasiewicz {p r k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (x : ExcListPair p r k₀) :
    ValidExcList p r k₀ x ↔
      ∀ k ∈ Finset.Ico 1 p,
        -(k₀ : ℤ) < (((blockSums (x.1.1.map (fun τ ↦ zeroLabelCount τ.1))
          (x.1.2.map (fun τ ↦ zeroLabelCount τ.1))).take k).sum : ℤ) - (k : ℤ) := by
  have hx := x.2
  rw [ValidExcList, decodePosForest_iff_lukasiewicz hk₀ (by simpa [hx.2.1] using hx.2.2.1)
    (by simpa [hx.1] using hx.2.2.2), hx.1]

/-- One cyclic rotation step on `(Lpos, Lneg)`: moves the head `τ` of `Lpos` to the end and
rotates `Lneg` left by `zeroLabelCount τ.1`. -/
def rotStepPair : List PosTree × List NegTree → List PosTree × List NegTree
  | ([], Lneg) => ([], Lneg)
  | (τ :: Lpos, Lneg) =>
    (Lpos ++ [τ], Lneg.drop (zeroLabelCount τ.1) ++ Lneg.take (zeroLabelCount τ.1))

private theorem rotStepPair_perm (x : List PosTree × List NegTree) :
    (rotStepPair x).1.Perm x.1 ∧ (rotStepPair x).2.Perm x.2 := by
  rcases x with ⟨Lpos, Lneg⟩
  cases Lpos with
  | nil => simp [rotStepPair]
  | cons τ Lpos =>
    simp only [rotStepPair]
    refine ⟨List.perm_append_singleton τ Lpos, ?_⟩
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])

private theorem rotStepPair_iter_perm (k : ℕ) (x : List PosTree × List NegTree) :
    (rotStepPair^[k] x).1.Perm x.1 ∧ (rotStepPair^[k] x).2.Perm x.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := rotStepPair_perm (rotStepPair^[k] x)
    exact ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩

private theorem rotStepPair_iter_eq_drop_take (k : ℕ) {Lpos : List PosTree} {Lneg : List NegTree}
    (hk : k ≤ Lpos.length)
    (h12 : (Lpos.map (fun τ ↦ zeroLabelCount τ.1)).sum = Lneg.length) :
    (rotStepPair^[k] (Lpos, Lneg)).1 = Lpos.drop k ++ Lpos.take k ∧
      (rotStepPair^[k] (Lpos, Lneg)).2 =
        Lneg.drop ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum ++
          Lneg.take ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < Lpos.length := hk
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hk')
    have hpair : rotStepPair^[k] (Lpos, Lneg) =
        (Lpos.drop k ++ Lpos.take k,
         Lneg.drop ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum ++
           Lneg.take ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum) :=
      Prod.ext ih1 ih2
    have hsplit : Lpos.drop k = Lpos[k] :: Lpos.drop (k + 1) := List.drop_eq_getElem_cons hk'
    have htake : Lpos.take (k + 1) = Lpos.take k ++ [Lpos[k]] :=
      List.take_succ_eq_append_getElem hk'
    rw [Function.iterate_succ_apply', hpair, hsplit, List.cons_append]
    simp only [rotStepPair, List.append_assoc]
    refine ⟨by rw [htake], ?_⟩
    have hsum_le : ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum +
        zeroLabelCount Lpos[k].1 ≤ Lneg.length := by
      rw [← h12]
      have hle : ((Lpos.map (fun τ ↦ zeroLabelCount τ.1)).take (k + 1)).sum ≤
          (Lpos.map (fun τ ↦ zeroLabelCount τ.1)).sum := by
        conv_rhs =>
          rw [← List.take_append_drop (k + 1)
            (Lpos.map (fun τ ↦ zeroLabelCount τ.1)), List.sum_append]
        exact Nat.le_add_right _ _
      rw [← List.map_take, htake, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton] at hle
      exact hle
    have hlen_drop : (Lneg.drop ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum).length =
        Lneg.length - ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum := List.length_drop
    rw [List.drop_append_of_le_length (by omega), List.drop_drop,
      List.take_append_of_le_length (by omega), htake, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.append_assoc]
    congr 1
    have hlen1 : (Lneg.take ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum).length =
        ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum := by
      rw [List.length_take]; omega
    conv_rhs => rw [← List.take_append_drop
      ((Lpos.take k).map (fun τ ↦ zeroLabelCount τ.1)).sum Lneg]
    rw [List.take_append, hlen1]; simp

private theorem rotStepPair_iter_length_eq {p r k₀ : ℕ} (x : ExcListPair p r k₀) :
    rotStepPair^[p] x.1 = x.1 := by
  have hx := x.2
  have h := rotStepPair_iter_eq_drop_take p (le_of_eq hx.1.symm) (by rw [hx.2.2.1, hx.2.1])
  refine Prod.ext ?_ ?_
  · rw [h.1, List.drop_of_length_le (le_of_eq hx.1), List.nil_append,
      List.take_of_length_le (le_of_eq hx.1)]
  · rw [h.2, List.take_of_length_le (le_of_eq hx.1), hx.2.2.1,
      List.drop_of_length_le (le_of_eq hx.2.1), List.nil_append,
      List.take_of_length_le (le_of_eq hx.2.1)]

/-- Cyclic rotation equivalence on `ExcListPair p r k₀` by `s : Fin p` steps. -/
def rotIterEquiv (p r k₀ : ℕ) (s : Fin p) : ExcListPair p r k₀ ≃ ExcListPair p r k₀ where
  toFun x := ⟨rotStepPair^[s.1] x.1, by
    have hperm := rotStepPair_iter_perm s.1 x.1
    have hx := x.2
    refine ⟨hperm.1.length_eq.trans hx.1, hperm.2.length_eq.trans hx.2.1, ?_, ?_⟩
    · rw [(hperm.1.map _).sum_eq, hx.2.2.1]
    · rw [(hperm.2.map _).sum_eq, hx.2.2.2]⟩
  invFun x := ⟨rotStepPair^[p - s.1] x.1, by
    have hperm := rotStepPair_iter_perm (p - s.1) x.1
    have hx := x.2
    refine ⟨hperm.1.length_eq.trans hx.1, hperm.2.length_eq.trans hx.2.1, ?_, ?_⟩
    · rw [(hperm.1.map _).sum_eq, hx.2.2.1]
    · rw [(hperm.2.map _).sum_eq, hx.2.2.2]⟩
  left_inv x := Subtype.ext (by
    dsimp only
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt s.2)]
    exact rotStepPair_iter_length_eq x)
  right_inv x := Subtype.ext (by
    dsimp only
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt s.2)]
    exact rotStepPair_iter_length_eq x)

private theorem blockSums_rotStepPair {Lpos : List PosTree} {Lneg : List NegTree}
    (h12 : (Lpos.map (fun τ ↦ zeroLabelCount τ.1)).sum = Lneg.length) :
    blockSums ((rotStepPair (Lpos, Lneg)).1.map (fun τ ↦ zeroLabelCount τ.1))
      ((rotStepPair (Lpos, Lneg)).2.map (fun τ ↦ zeroLabelCount τ.1)) =
      (blockSums (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
        (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).drop 1 ++
      (blockSums (Lpos.map (fun τ ↦ zeroLabelCount τ.1))
        (Lneg.map (fun τ ↦ zeroLabelCount τ.1))).take 1 := by
  cases Lpos with
  | nil => simp [rotStepPair]
  | cons τ Lpos' =>
    simp only [rotStepPair, List.map_append, List.map_cons, List.map_drop, List.map_take]
    have hsum : (zeroLabelCount τ.1 ::
        Lpos'.map (fun τ ↦ zeroLabelCount τ.1)).sum =
        (Lneg.map (fun τ ↦ zeroLabelCount τ.1)).length := by
      rw [List.length_map, ← h12, List.map_cons]
    exact blockSums_shiftStep hsum

private theorem blockSums_rotIterPair (k : ℕ) {p r k₀ : ℕ} (hk : k ≤ p)
    (x : ExcListPair p r k₀) :
    blockSums ((rotStepPair^[k] x.1).1.map (fun τ ↦ zeroLabelCount τ.1))
      ((rotStepPair^[k] x.1).2.map (fun τ ↦ zeroLabelCount τ.1)) =
      (blockSums (x.1.1.map (fun τ ↦ zeroLabelCount τ.1))
        (x.1.2.map (fun τ ↦ zeroLabelCount τ.1))).drop k ++
      (blockSums (x.1.1.map (fun τ ↦ zeroLabelCount τ.1))
        (x.1.2.map (fun τ ↦ zeroLabelCount τ.1))).take k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p := hk
    have ihk := ih (Nat.le_of_lt hk')
    have hperm := rotStepPair_iter_perm k x.1
    have hx := x.2
    have h12 : ((rotStepPair^[k] x.1).1.map (fun τ ↦ zeroLabelCount τ.1)).sum =
        (rotStepPair^[k] x.1).2.length := by
      rw [(hperm.1.map _).sum_eq, hperm.2.length_eq, hx.2.2.1, hx.2.1]
    have hstep := blockSums_rotStepPair h12
    rw [Function.iterate_succ_apply']
    have hstep' :
        blockSums ((rotStepPair (rotStepPair^[k] x.1)).1.map (fun τ ↦ zeroLabelCount τ.1))
          ((rotStepPair (rotStepPair^[k] x.1)).2.map (fun τ ↦ zeroLabelCount τ.1)) =
        (blockSums ((rotStepPair^[k] x.1).1.map (fun τ ↦ zeroLabelCount τ.1))
          ((rotStepPair^[k] x.1).2.map (fun τ ↦ zeroLabelCount τ.1))).drop 1 ++
        (blockSums ((rotStepPair^[k] x.1).1.map (fun τ ↦ zeroLabelCount τ.1))
          ((rotStepPair^[k] x.1).2.map (fun τ ↦ zeroLabelCount τ.1))).take 1 := by
      conv_lhs => rw [← Prod.eta (rotStepPair^[k] x.1)]
      exact hstep
    rw [hstep', ihk]
    set bs := blockSums (x.1.1.map (fun τ ↦ zeroLabelCount τ.1))
      (x.1.2.map (fun τ ↦ zeroLabelCount τ.1))
    have hbs_len : bs.length = p := by
      dsimp only [bs]; rw [length_blockSums, List.length_map, hx.1]
    have hdrop1 : (bs.drop k ++ bs.take k).drop 1 = bs.drop (k + 1) ++ bs.take k := by
      rw [List.drop_append_of_le_length (by rw [List.length_drop, hbs_len]; omega),
        List.drop_drop, Nat.add_comm]
    have htake1 : (bs.drop k ++ bs.take k).take 1 = [bs[k]'(by omega)] := by
      rw [List.take_append_of_le_length (by rw [List.length_drop, hbs_len]; omega),
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
    rw [hdrop1, htake1, List.append_assoc, ← List.take_succ_eq_append_getElem (by omega)]

/-- For any `x : ExcListPair p r k₀` with `1 ≤ k₀`, exactly `k₀` of the `p` cyclic rotations
of `x` are valid DFS excursion encodings. -/
theorem card_valid_rotIter_eq {p r k₀ : ℕ} (hk₀ : 1 ≤ k₀) (x : ExcListPair p r k₀) :
    Nat.card { s : Fin p // ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) } = k₀ := by
  have hx := x.2
  have hp : 1 ≤ p := by omega
  let bs := blockSums (x.1.1.map (fun τ ↦ zeroLabelCount τ.1))
    (x.1.2.map (fun τ ↦ zeroLabelCount τ.1))
  have hbs_len : bs.length = p := by
    dsimp only [bs]; rw [length_blockSums, List.length_map, hx.1]
  let d : Fin p → ℕ := fun i ↦ bs[i.1]'(by rw [hbs_len]; exact i.2)
  have hbs_sum : bs.sum = (x.1.2.map (fun τ ↦ zeroLabelCount τ.1)).sum := by
    dsimp only [bs]
    rw [sum_blockSums_of_sum_le (by rw [List.length_map, hx.2.2.1, hx.2.1])]
    rw [show (List.map (fun τ : PosTree ↦ zeroLabelCount τ.1) x.1.1).sum =
        (List.map (fun τ : NegTree ↦ zeroLabelCount τ.1) x.1.2).length from
      by rw [List.length_map, hx.2.2.1, hx.2.1], List.take_length]
  have hsum_d : ∑ i : Fin p, ((d i : ℤ) - 1) = -(k₀ : ℤ) := by
    have h1 : (∑ i : Fin p, (d i : ℤ)) = (bs.sum : ℤ) := by
      have hfin : (∑ i : Fin p, d i) = bs.sum := by
        calc
          (∑ i : Fin p, d i) = ∑ i : Fin bs.length, bs[i.1] :=
            Fintype.sum_equiv (finCongr hbs_len.symm) _ _ fun i ↦ rfl
          _ = bs.sum := Fin.sum_univ_getElem bs
      exact_mod_cast hfin
    rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      hbs_sum]
    have h21 : (x.1.2.map (fun τ ↦ zeroLabelCount τ.1)).sum + k₀ = p := hx.2.2.2
    omega
  have hiff : ∀ s : Fin p,
      ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) ↔
        ∀ k ∈ Finset.Ico 1 p, -(k₀ : ℤ) < ∑ i ∈ Finset.range k,
          ((d ⟨(s.1 + i) % p, Nat.mod_lt _ hp⟩ : ℤ) - 1) := by
    intro s
    rw [validExcList_iff_lukasiewicz hk₀]
    simp only [rotIterEquiv, Equiv.coe_fn_mk]
    rw [blockSums_rotIterPair s.1 (Nat.le_of_lt s.2) x]
    have htake_sum : ∀ k ≤ p,
        (((bs.drop s.1 ++ bs.take s.1).take k).sum : ℤ) =
          ∑ i ∈ Finset.range k, (d ⟨(s.1 + i) % p, Nat.mod_lt _ hp⟩ : ℤ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hlt : k < (bs.drop s.1 ++ bs.take s.1).length := by
          rw [List.length_append, List.length_drop, List.length_take, hbs_len]; omega
        rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton,
          Nat.cast_add, ihk (Nat.le_of_lt hk), Finset.sum_range_succ]
        congr 1
        by_cases hsp : s.1 + k < p
        · rw [List.getElem_append_left (by rw [List.length_drop, hbs_len]; omega),
            List.getElem_drop]
          simp [d, Nat.mod_eq_of_lt hsp]
        · rw [List.getElem_append_right (by rw [List.length_drop, hbs_len]; omega),
            List.getElem_take]
          have hmod : (s.1 + k) % p = k - (p - s.1) := by
            have : s.1 + k = p + (k - (p - s.1)) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hidx : k - (bs.drop s.1).length = (s.1 + k) % p := by
            rw [List.length_drop, hbs_len, hmod]
          congr 1
          simp only [d, hidx]
    refine forall₂_congr fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hsum_eq := htake_sum k (Nat.le_of_lt hk.2)
    have hrhs : ∑ i ∈ Finset.range k, ((d ⟨(s.1 + i) % p, Nat.mod_lt _ hp⟩ : ℤ) - 1) =
        (((bs.drop s.1 ++ bs.take s.1).take k).sum : ℤ) - (k : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        hsum_eq]
    rw [hrhs]
  exact (Nat.card_congr (Equiv.subtypeEquivRight hiff)).trans (cyclic_lemma hp hk₀ d hsum_d)

/-! ### 3. The level-`m` fiber bijection and `bgwLaw_levelM_fiber_eq` -/

/-- The fiber of well-labelled trees rooted at `0` with prescribed level-`m` truncation `t₀` and
`(pos, neg)` excursion counts `(p, r)`. -/
abbrev LevelMFiber (m : ℕ) (t₀ : TruncTree m) (p r : ℕ) : Type :=
  { t : WellLabelledTree 0 //
    truncateTree (m : ℤ) t.1 = t₀.1 ∧
    (posExcursions m t.1).length = p ∧
    (negExcursions m t.1).length = r }

private theorem attach_map_shift_pos_m {m : ℕ} (us : List (WellLabelledTree 1))
    (l : List (OrderedTree ℤ)) (hl : l = us.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))
    (f : ∀ s ∈ l, WellLabelledTree 1)
    (hf : ∀ s h, (f s h).1 = shiftTree (-((m : ℤ) - 1)) s) :
    l.attach.map (fun p ↦ f p.1 p.2) = us := by
  refine List.ext_getElem (by rw [List.length_map, List.length_attach, hl, List.length_map])
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_attach]
  refine Subtype.ext ?_
  rw [hf]
  have hget : l[i]'(by rw [hl, List.length_map]; exact hi₂) =
      shiftTree ((m : ℤ) - 1) us[i].1 := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem, hl]
    simp [hi₂]
  rw [hget, shiftTree_shiftTree, neg_add_cancel, shiftTree_zero]

private theorem encodePosForest_injective {us₁ us₂ : List (WellLabelledTree 1)}
    (hlen : us₁.length = us₂.length) (h : encodePosForest us₁ = encodePosForest us₂) :
    us₁ = us₂ := by
  have h1 := decodePosForest_encode us₁ [] []
  have h2 := decodePosForest_encode us₂ [] []
  rw [hlen, h, List.append_nil, List.append_nil] at h1
  rw [List.append_nil, List.append_nil] at h2
  rw [h1, Option.some.injEq] at h2
  exact congrArg Prod.fst h2

private def levelMSubs (m : ℕ) (t : WellLabelledTree 0) : List (WellLabelledTree 1) :=
  (collectAtLabel (m : ℤ) t.1).attach.map fun p ↦
    ⟨shiftTree (-((m : ℤ) - 1)) p.1, by
      have ht := (isWellLabelled_iff 0 t.1).mp t.2
      have hsl := mem_collectAtLabel_wellLabelled ht.2 p.1 p.2
      have h := isWellLabelled_shiftTree (-((m : ℤ) - 1)) hsl
      rwa [show (m : ℤ) + -((m : ℤ) - 1) = 1 by ring] at h⟩

private theorem encodePosForest_levelMSubs {m : ℕ} (hm : 1 ≤ m) (t : WellLabelledTree 0) :
    (encodePosForest (levelMSubs m t)).1.map Subtype.val = posExcursions m t.1 ∧
    (encodePosForest (levelMSubs m t)).2.map Subtype.val = negExcursions m t.1 ∧
    ∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
      treeWeight ξ η t.1 =
        truncWeight (m : ℤ) ξ η (truncateTree (m : ℤ) t.1) *
        ((encodePosForest (levelMSubs m t)).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
        ((encodePosForest (levelMSubs m t)).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod := by
  have hex := encodePosForest_eq_excursions hm t
  have heq : levelMSubs m t =
      (collectAtLabel (m : ℤ) t.1).attach.map fun ⟨s, hs⟩ ↦
        ⟨shiftTree (-((m : ℤ) - 1)) s, by
          have ht := (isWellLabelled_iff 0 t.1).mp t.2
          have hsl := mem_collectAtLabel_wellLabelled ht.2 s hs
          simpa [sub_eq_add_neg] using isWellLabelled_shiftTree (-((m : ℤ) - 1)) hsl⟩ :=
    List.map_congr_left fun p _ ↦ Subtype.ext rfl
  rwa [heq]

private noncomputable def decodeSubs {p r k₀ : ℕ} {x : ExcListPair p r k₀}
    (hx : ValidExcList p r k₀ x) : List (WellLabelledTree 1) :=
  Classical.choose (decodePosForest_eq_some_iff.mp hx)

private theorem decodeSubs_spec {p r k₀ : ℕ} {x : ExcListPair p r k₀}
    (hx : ValidExcList p r k₀ x) :
    (decodeSubs hx).length = k₀ ∧ encodePosForest (decodeSubs hx) = x.1 :=
  Classical.choose_spec (decodePosForest_eq_some_iff.mp hx)

private theorem decodeSubs_encode {p r k₀ : ℕ} {x : ExcListPair p r k₀}
    (hx : ValidExcList p r k₀ x) (subs : List (WellLabelledTree 1))
    (hlen : subs.length = k₀) (henc : encodePosForest subs = x.1) :
    decodeSubs hx = subs :=
  encodePosForest_injective ((decodeSubs_spec hx).1.trans hlen.symm)
    ((decodeSubs_spec hx).2.trans henc.symm)

/-- Canonical bijection between `LevelMFiber m t₀ p r` and valid DFS excursion lists
`{x : ExcListPair p r k₀ // ValidExcList p r k₀ x}` where `k₀ = vertexLabelCount m t₀`. -/
noncomputable def levelMFiberEquiv {m : ℕ} (hm : 1 ≤ m) (t₀ : TruncTree m) (p r : ℕ) :
    LevelMFiber m t₀ p r ≃
      { x : ExcListPair p r (vertexLabelCount (m : ℤ) t₀.1) //
        ValidExcList p r (vertexLabelCount (m : ℤ) t₀.1) x } where
  toFun t := by
    let subs := levelMSubs m t.1
    have hex := encodePosForest_levelMSubs hm t.1
    have hsubs_len : subs.length = vertexLabelCount (m : ℤ) t₀.1 := by
      dsimp only [subs, levelMSubs]
      rw [List.length_map, List.length_attach, collectAtLabel_length, t.2.1]
    have hpos_eq : (encodePosForest subs).1.map Subtype.val = posExcursions m t.1.1 := hex.1
    have hneg_eq : (encodePosForest subs).2.map Subtype.val = negExcursions m t.1.1 := hex.2.1
    have hpos_len : (encodePosForest subs).1.length = p := by
      rw [← List.length_map (f := Subtype.val), hpos_eq, t.2.2.1]
    have hneg_len : (encodePosForest subs).2.length = r := by
      rw [← List.length_map (f := Subtype.val), hneg_eq, t.2.2.2]
    have hzc := encodePosForest_zeroCount subs
    have hx_mem : (encodePosForest subs).1.length = p ∧
        (encodePosForest subs).2.length = r ∧
        ((encodePosForest subs).1.map (fun τ ↦ zeroLabelCount τ.1)).sum = r ∧
        ((encodePosForest subs).2.map (fun τ ↦ zeroLabelCount τ.1)).sum +
          vertexLabelCount (m : ℤ) t₀.1 = p :=
      ⟨hpos_len, hneg_len,
        by rw [hzc.1, hneg_len],
        by rw [← hsubs_len, hzc.2, hpos_len]⟩
    refine ⟨⟨encodePosForest subs, hx_mem⟩, ?_⟩
    exact decodePosForest_eq_some_iff.mpr ⟨subs, hsubs_len, rfl⟩
  invFun x := by
    let subs := decodeSubs x.2
    have hsubs := decodeSubs_spec x.2
    have ht₀ := (isTruncatedAt_def (m : ℤ) t₀.1).mp t₀.2
    have ht₀wl := (isWellLabelled_iff 0 t₀.1).mp ht₀.1
    let grafted := (graftAtLabel (m : ℤ) t₀.1
      (subs.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))).1
    have hp := graftAtLabel_props (m : ℤ) t₀.1 ht₀.2.2
      (subs.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))
      (by simpa using hsubs.1)
      (fun s hs ↦ by
        simp only [List.mem_map] at hs
        rcases hs with ⟨u, _, rfl⟩
        have h := isWellLabelled_shiftTree ((m : ℤ) - 1) u.2
        rwa [show 1 + ((m : ℤ) - 1) = (m : ℤ) by ring] at h)
    have hwl : IsWellLabelled 0 grafted := by
      rw [isWellLabelled_iff]
      refine ⟨?_, hp.2.2.1 ht₀wl.2⟩
      rw [← truncateTree_label (m : ℤ) grafted, hp.1]; exact ht₀wl.1
    let t : WellLabelledTree 0 := ⟨grafted, hwl⟩
    have hex := encodePosForest_levelMSubs hm t
    have hsubs_eq : levelMSubs m t = subs := by
      rw [levelMSubs]
      exact attach_map_shift_pos_m subs (collectAtLabel (m : ℤ) grafted) hp.2.1
        (fun s hs ↦ ⟨shiftTree (-((m : ℤ) - 1)) s, by
          have hsl := mem_collectAtLabel_wellLabelled
            ((isWellLabelled_iff 0 t.1).mp t.2).2 s hs
          have h := isWellLabelled_shiftTree (-((m : ℤ) - 1)) hsl
          rwa [show (m : ℤ) + -((m : ℤ) - 1) = 1 by ring] at h⟩)
        (fun _ _ ↦ rfl)
    have hpos_eq : posExcursions m grafted = x.1.1.1.map Subtype.val := by
      have h := hex.1
      dsimp only [t] at h
      rw [hsubs_eq, hsubs.2] at h
      exact h.symm
    have hneg_eq : negExcursions m grafted = x.1.1.2.map Subtype.val := by
      have h := hex.2.1
      dsimp only [t] at h
      rw [hsubs_eq, hsubs.2] at h
      exact h.symm
    exact ⟨t, hp.1, by rw [hpos_eq, List.length_map, x.1.2.1],
      by rw [hneg_eq, List.length_map, x.1.2.2.1]⟩
  left_inv t := by
    refine Subtype.ext (Subtype.ext ?_)
    dsimp only
    rw [decodeSubs_encode _ (levelMSubs m t.1)
      (by dsimp only [levelMSubs]
          rw [List.length_map, List.length_attach, collectAtLabel_length, t.2.1]) rfl]
    have hcol : ((levelMSubs m t.1).map fun u ↦ shiftTree ((m : ℤ) - 1) u.1) =
        collectAtLabel (m : ℤ) t.1.1 := by
      dsimp only [levelMSubs]; rw [List.map_map]
      refine (List.map_congr_left
        (f := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1.1} ↦
          shiftTree ((m : ℤ) - 1) (shiftTree (-((m : ℤ) - 1)) p.1))
        (g := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1.1} ↦ p.1)
        fun p _ ↦ by simp [shiftTree_shiftTree, shiftTree_zero]).trans ?_
      induction (collectAtLabel (m : ℤ) t.1.1) <;> simp [*]
    rw [hcol]
    trans (graftAtLabel (m : ℤ) (truncateTree (m : ℤ) t.1.1) (collectAtLabel (m : ℤ) t.1.1)).1
    · rw [t.2.1]
    · exact congrArg Prod.fst (graftAtLabel_roundtrip (m : ℤ) t.1.1)
  right_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    dsimp only
    set subs := decodeSubs x.2
    have hsubs := decodeSubs_spec x.2
    have ht₀ := (isTruncatedAt_def (m : ℤ) t₀.1).mp t₀.2
    have hp := graftAtLabel_props (m : ℤ) t₀.1 ht₀.2.2
      (subs.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))
      (by simpa using hsubs.1)
      (fun s hs ↦ by
        simp only [List.mem_map] at hs
        rcases hs with ⟨u, _, rfl⟩
        have h := isWellLabelled_shiftTree ((m : ℤ) - 1) u.2
        rwa [show 1 + ((m : ℤ) - 1) = (m : ℤ) by ring] at h)
    have hwl : IsWellLabelled 0 (graftAtLabel (m : ℤ) t₀.1
        (subs.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))).1 :=
      (isWellLabelled_iff 0 _).mpr ⟨by
        rw [← truncateTree_label (m : ℤ), hp.1]
        exact ((isWellLabelled_iff 0 t₀.1).mp ht₀.1).1,
        hp.2.2.1 ((isWellLabelled_iff 0 t₀.1).mp ht₀.1).2⟩
    have hsubs_eq : levelMSubs m ⟨(graftAtLabel (m : ℤ) t₀.1
        (subs.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))).1, hwl⟩ = subs := by
      rw [levelMSubs]
      exact attach_map_shift_pos_m subs _ hp.2.1
        (fun s hs ↦ ⟨shiftTree (-((m : ℤ) - 1)) s, by
          have hsl := mem_collectAtLabel_wellLabelled
            ((isWellLabelled_iff 0 _).mp hwl).2 s hs
          have h := isWellLabelled_shiftTree (-((m : ℤ) - 1)) hsl
          rwa [show (m : ℤ) + -((m : ℤ) - 1) = 1 by ring] at h⟩)
        (fun _ _ ↦ rfl)
    change encodePosForest (levelMSubs m ⟨(graftAtLabel (m : ℤ) t₀.1
        (subs.map (fun u ↦ shiftTree ((m : ℤ) - 1) u.1))).1, hwl⟩) = x.1.1
    rw [hsubs_eq, hsubs.2]

/-- **Level-`m` Cyclic Fiber Factorization Theorem** (Theorem 2.2 / (2.5)): for any `m ≥ 1`,
truncated skeleton `t₀ : TruncTree m` with `k₀ = vertexLabelCount m t₀ ≥ 1`, excursion
counts `(p, r)`, and any permutation-invariant functionals `gPos`, `gNeg`, the `bgwLaw` weighted
sum over `LevelMFiber m t₀ p r` equals `(k₀ / p) * truncWeight m ξ η t₀` times the
independent excursion sum over `ExcListPair p r k₀`. -/
theorem bgwLaw_levelM_fiber_eq (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (t₀ : TruncTree m)
    (hk₀ : 1 ≤ vertexLabelCount (m : ℤ) t₀.1) (p r : ℕ)
    (gPos : List (OrderedTree ℤ) → ℝ≥0∞)
    (hgPos : ∀ l₁ l₂, l₁.Perm l₂ → gPos l₁ = gPos l₂)
    (gNeg : List (OrderedTree ℤ) → ℝ≥0∞)
    (hgNeg : ∀ l₁ l₂, l₁.Perm l₂ → gNeg l₁ = gNeg l₂) :
    (∑' t : LevelMFiber m t₀ p r,
      bgwLaw ξ η hξ₁ hξm 0 t.1 *
        gPos (posExcursions m t.1.1) * gNeg (negExcursions m t.1.1)) =
      (((vertexLabelCount (m : ℤ) t₀.1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
        truncWeight (m : ℤ) ξ η t₀.1) *
        ∑' x : ExcListPair p r (vertexLabelCount (m : ℤ) t₀.1),
          (x.1.1.map (fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1)).prod *
          (x.1.2.map (fun τ ↦ negExcLaw ξ η hξ₁ hξm τ.1)).prod *
          gPos (x.1.1.map Subtype.val) * gNeg (x.1.2.map Subtype.val) := by
  classical
  let k₀ := vertexLabelCount (m : ℤ) t₀.1
  let F : ExcListPair p r k₀ → ℝ≥0∞ := fun x ↦
    (x.1.1.map (fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1)).prod *
    (x.1.2.map (fun τ ↦ negExcLaw ξ η hξ₁ hξm τ.1)).prod *
    gPos (x.1.1.map Subtype.val) * gNeg (x.1.2.map Subtype.val)
  have hF_rot : ∀ (s : Fin p) (x : ExcListPair p r k₀),
      F (rotIterEquiv p r k₀ s x) = F x := by
    intro s x
    have hperm := rotStepPair_iter_perm s.1 x.1
    simp only [F, rotIterEquiv, Equiv.coe_fn_mk]
    have h1 : ((rotStepPair^[s.1] x.1).1.map (fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1)).prod =
        (x.1.1.map (fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1)).prod :=
      (hperm.1.map _).prod_eq
    have h2 : ((rotStepPair^[s.1] x.1).2.map (fun τ ↦ negExcLaw ξ η hξ₁ hξm τ.1)).prod =
        (x.1.2.map (fun τ ↦ negExcLaw ξ η hξ₁ hξm τ.1)).prod :=
      (hperm.2.map _).prod_eq
    rw [h1, h2, hgPos _ _ (hperm.1.map Subtype.val), hgNeg _ _ (hperm.2.map Subtype.val)]
  have hterm : ∀ t : LevelMFiber m t₀ p r,
      bgwLaw ξ η hξ₁ hξm 0 t.1 * gPos (posExcursions m t.1.1) * gNeg (negExcursions m t.1.1) =
        truncWeight (m : ℤ) ξ η t₀.1 * F (levelMFiberEquiv hm t₀ p r t).1 := by
    intro t
    have hex := encodePosForest_levelMSubs hm t.1
    rw [bgwLaw_apply, hex.2.2 ξ η, t.2.1]
    simp only [F, levelMFiberEquiv, Equiv.coe_fn_mk]
    have hpos_prod :
        ((encodePosForest (levelMSubs m t.1)).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod =
          ((encodePosForest (levelMSubs m t.1)).1.map
            (fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1)).prod := by
      congr 1; refine List.map_congr_left fun τ _ ↦ ?_
      exact (posExcLaw_eq_excTreeWeight ξ η hξ₁ hξm τ.2).symm
    have hneg_prod :
        ((encodePosForest (levelMSubs m t.1)).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod =
          ((encodePosForest (levelMSubs m t.1)).2.map
            (fun τ ↦ negExcLaw ξ η hξ₁ hξm τ.1)).prod := by
      congr 1; refine List.map_congr_left fun τ _ ↦ ?_
      exact (negExcLaw_eq_excTreeWeight ξ η hξ₁ hξm τ.2).symm
    rw [hpos_prod, hneg_prod, ← hex.1, ← hex.2.1]
    ring
  have hlhs :
      (∑' t : LevelMFiber m t₀ p r,
        bgwLaw ξ η hξ₁ hξm 0 t.1 *
          gPos (posExcursions m t.1.1) * gNeg (negExcursions m t.1.1)) =
        truncWeight (m : ℤ) ξ η t₀.1 *
          ∑' x : ExcListPair p r k₀, if ValidExcList p r k₀ x then F x else 0 := by
    calc
      (∑' t : LevelMFiber m t₀ p r,
          bgwLaw ξ η hξ₁ hξm 0 t.1 * gPos (posExcursions m t.1.1) *
            gNeg (negExcursions m t.1.1))
          = ∑' t : LevelMFiber m t₀ p r,
              truncWeight (m : ℤ) ξ η t₀.1 * F (levelMFiberEquiv hm t₀ p r t).1 := by
            refine tsum_congr hterm
      _ = ∑' y : {x : ExcListPair p r k₀ // ValidExcList p r k₀ x},
            truncWeight (m : ℤ) ξ η t₀.1 * F y.1 :=
          Equiv.tsum_eq (levelMFiberEquiv hm t₀ p r)
            (fun y ↦ truncWeight (m : ℤ) ξ η t₀.1 * F y.1)
      _ = truncWeight (m : ℤ) ξ η t₀.1 *
            ∑' y : {x : ExcListPair p r k₀ // ValidExcList p r k₀ x}, F y.1 :=
          ENNReal.tsum_mul_left
      _ = truncWeight (m : ℤ) ξ η t₀.1 *
            ∑' x : ExcListPair p r k₀, if ValidExcList p r k₀ x then F x else 0 := by
          congr 1
          have hsub : (∑' y : {x : ExcListPair p r k₀ // ValidExcList p r k₀ x}, F y.1) =
              ∑' x : ExcListPair p r k₀, if ValidExcList p r k₀ x then F x else 0 := by
            trans (∑' x : ↑{x : ExcListPair p r k₀ | ValidExcList p r k₀ x}, F x.1)
            · rfl
            · rw [tsum_subtype {x | ValidExcList p r k₀ x} F]
              refine tsum_congr fun x ↦ ?_
              simp [Set.indicator]
          exact hsub
  have havg :
      (p : ℝ≥0∞) *
          ∑' x : ExcListPair p r k₀, (if ValidExcList p r k₀ x then F x else 0) =
        (k₀ : ℝ≥0∞) * ∑' x : ExcListPair p r k₀, F x := by
    have hp_sum :
        (p : ℝ≥0∞) *
            ∑' x : ExcListPair p r k₀, (if ValidExcList p r k₀ x then F x else 0) =
          ∑ s : Fin p, ∑' x : ExcListPair p r k₀,
            if ValidExcList p r k₀ x then F x else 0 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hp_sum]
    have hrot_sum :
        (∑ s : Fin p, ∑' x : ExcListPair p r k₀, if ValidExcList p r k₀ x then F x else 0) =
          ∑ s : Fin p, ∑' x : ExcListPair p r k₀,
            if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then F x else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← (rotIterEquiv p r k₀ s).tsum_eq
        (fun y ↦ if ValidExcList p r k₀ y then F y else 0)]
      refine tsum_congr fun x ↦ ?_
      split_ifs <;> simp [hF_rot s x]
    have hswap :
        (∑ s : Fin p, ∑' x : ExcListPair p r k₀,
            if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then F x else 0) =
          ∑' x : ExcListPair p r k₀, ∑ s : Fin p,
            if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then F x else 0 := by
      induction (Finset.univ : Finset (Fin p)) using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        simp only [Finset.sum_insert ha, ih, ← tsum_add]
    rw [hrot_sum, hswap]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    have hcard :
        (∑ s : Fin p,
          (if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then (1 : ℝ≥0∞) else 0)) =
          (k₀ : ℝ≥0∞) := by
      have hsub :
          (∑ s : Fin p,
            (if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then (1 : ℝ≥0∞) else 0)) =
            ((Finset.univ.filter (fun s : Fin p ↦
              ValidExcList p r k₀ (rotIterEquiv p r k₀ s x))).card : ℝ≥0∞) := by
        simp [Finset.sum_boole]
      rw [hsub]
      congr 1
      have hnat := card_valid_rotIter_eq hk₀ x
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      exact hnat
    calc
      (∑ s : Fin p,
          if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then F x else 0)
          = ∑ s : Fin p,
              (if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then (1 : ℝ≥0∞) else 0) *
                F x := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            split_ifs <;> simp
      _ = (∑ s : Fin p,
              (if ValidExcList p r k₀ (rotIterEquiv p r k₀ s x) then (1 : ℝ≥0∞) else 0)) *
            F x := (Finset.sum_mul _ _ _).symm
      _ = (k₀ : ℝ≥0∞) * F x := by rw [hcard]
  by_cases hne : Nonempty (ExcListPair p r k₀)
  · obtain ⟨x⟩ := hne
    have hp_ge : 1 ≤ p := by have := x.2.2.2.2; omega
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
    have hdiv :
        ∑' x : ExcListPair p r k₀, (if ValidExcList p r k₀ x then F x else 0) =
          ((k₀ : ℝ≥0∞) / (p : ℝ≥0∞)) * ∑' x : ExcListPair p r k₀, F x := by
      have h1 :
          (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) *
            ∑' x : ExcListPair p r k₀, (if ValidExcList p r k₀ x then F x else 0)) =
            (p : ℝ≥0∞)⁻¹ * ((k₀ : ℝ≥0∞) * ∑' x : ExcListPair p r k₀, F x) := by
        rw [havg]
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul] at h1
      rw [h1, div_eq_mul_inv, mul_assoc, mul_left_comm (k₀ : ℝ≥0∞) (p : ℝ≥0∞)⁻¹]
    rw [hlhs, hdiv]
    dsimp only [k₀, F]
    ring
  · have hemp : IsEmpty (ExcListPair p r k₀) := not_nonempty_iff.mp hne
    rw [hlhs]
    simp

private def excListPairEquivFin (p r k₀ : ℕ) :
    ExcListPair p r k₀ ≃
      { x : (Fin p → PosTree) × (Fin r → NegTree) //
        (∑ i : Fin p, zeroLabelCount (x.1 i).1) = r ∧
        (∑ j : Fin r, zeroLabelCount (x.2 j).1) + k₀ = p } where
  toFun x := ⟨(fun i ↦ x.1.1[i.1]'(by rw [x.2.1]; exact i.2),
      fun j ↦ x.1.2[j.1]'(by rw [x.2.2.1]; exact j.2)),
      by
        have h1 : (∑ i : Fin p, zeroLabelCount (x.1.1[i.1]'(by rw [x.2.1]; exact i.2)).1) =
            (x.1.1.map (fun τ ↦ zeroLabelCount τ.1)).sum := by
          have hcast :
              (∑ i : Fin p, zeroLabelCount (x.1.1[i.1]'(by rw [x.2.1]; exact i.2)).1) =
                ∑ i : Fin x.1.1.length, zeroLabelCount x.1.1[i.1].1 :=
            Fintype.sum_equiv (finCongr x.2.1.symm) _ _ fun _ ↦ rfl
          rw [hcast, ← List.sum_ofFn]
          congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
        have h2 : (∑ j : Fin r, zeroLabelCount (x.1.2[j.1]'(by rw [x.2.2.1]; exact j.2)).1) =
            (x.1.2.map (fun τ ↦ zeroLabelCount τ.1)).sum := by
          have hcast :
              (∑ j : Fin r, zeroLabelCount (x.1.2[j.1]'(by rw [x.2.2.1]; exact j.2)).1) =
                ∑ j : Fin x.1.2.length, zeroLabelCount x.1.2[j.1].1 :=
            Fintype.sum_equiv (finCongr x.2.2.1.symm) _ _ fun _ ↦ rfl
          rw [hcast, ← List.sum_ofFn]
          congr 1; exact List.ext_getElem (by simp) fun j hj _ ↦ by simp
        exact ⟨h1.trans x.2.2.2.1, by rw [h2]; exact x.2.2.2.2⟩⟩
  invFun y := ⟨(List.ofFn y.1.1, List.ofFn y.1.2),
      ⟨List.length_ofFn, List.length_ofFn,
        by simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]; exact y.2.1,
        by simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]; exact y.2.2⟩⟩
  left_inv x := Subtype.ext (Prod.ext
      (List.ext_getElem (by simp [x.2.1]) fun i hi _ ↦ by simp)
      (List.ext_getElem (by simp [x.2.2.1]) fun j hj _ ↦ by simp))
  right_inv y := Subtype.ext (Prod.ext (funext fun i ↦ by simp)
      (funext fun j ↦ by simp))

/-- `Fin`-indexed version of `bgwLaw_levelM_fiber_eq`, matching the exact tuple sum in (2.5). -/
theorem bgwLaw_levelM_fiber_fin_eq (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (t₀ : TruncTree m)
    (hk₀ : 1 ≤ vertexLabelCount (m : ℤ) t₀.1) (p r : ℕ)
    (gPos : List (OrderedTree ℤ) → ℝ≥0∞)
    (hgPos : ∀ l₁ l₂, l₁.Perm l₂ → gPos l₁ = gPos l₂)
    (gNeg : List (OrderedTree ℤ) → ℝ≥0∞)
    (hgNeg : ∀ l₁ l₂, l₁.Perm l₂ → gNeg l₁ = gNeg l₂) :
    (∑' t : LevelMFiber m t₀ p r,
      bgwLaw ξ η hξ₁ hξm 0 t.1 *
        gPos (posExcursions m t.1.1) * gNeg (negExcursions m t.1.1)) =
      (((vertexLabelCount (m : ℤ) t₀.1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
        truncWeight (m : ℤ) ξ η t₀.1) *
        ∑' pair : { x : (Fin p → PosTree) × (Fin r → NegTree) //
            (∑ i : Fin p, zeroLabelCount (x.1 i).1) = r ∧
            (∑ j : Fin r, zeroLabelCount (x.2 j).1) + vertexLabelCount (m : ℤ) t₀.1 = p },
          (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (pair.1.1 i).1) *
          (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (pair.1.2 j).1) *
          gPos (List.ofFn (fun i : Fin p ↦ (pair.1.1 i).1)) *
          gNeg (List.ofFn (fun j : Fin r ↦ (pair.1.2 j).1)) := by
  rw [bgwLaw_levelM_fiber_eq ξ η hξ₁ hξm hm t₀ hk₀ p r gPos hgPos gNeg hgNeg]
  congr 1
  rw [← (excListPairEquivFin p r (vertexLabelCount (m : ℤ) t₀.1)).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [excListPairEquivFin, Equiv.coe_fn_mk]
  have h1 : (x.1.1.map (fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1)).prod =
      ∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1.1[i.1]'(by rw [x.2.1]; exact i.2)).1 := by
    have hcast :
        (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1.1[i.1]'(by rw [x.2.1]; exact i.2)).1) =
          ∏ i : Fin x.1.1.length, posExcLaw ξ η hξ₁ hξm x.1.1[i.1].1 :=
      Fintype.prod_equiv (finCongr x.2.1.symm) _ _ fun _ ↦ rfl
    rw [hcast, ← List.prod_ofFn]
    congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have h2 : (x.1.2.map (fun τ ↦ negExcLaw ξ η hξ₁ hξm τ.1)).prod =
      ∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (x.1.2[j.1]'(by rw [x.2.2.1]; exact j.2)).1 := by
    have hcast :
        (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (x.1.2[j.1]'(by rw [x.2.2.1]; exact j.2)).1) =
          ∏ j : Fin x.1.2.length, negExcLaw ξ η hξ₁ hξm x.1.2[j.1].1 :=
      Fintype.prod_equiv (finCongr x.2.2.1.symm) _ _ fun _ ↦ rfl
    rw [hcast, ← List.prod_ofFn]
    congr 1; exact List.ext_getElem (by simp) fun j hj _ ↦ by simp
  have hl1 : List.ofFn (fun i : Fin p ↦ (x.1.1[i.1]'(by rw [x.2.1]; exact i.2)).1) =
      x.1.1.map Subtype.val :=
    List.ext_getElem (by simp [x.2.1]) fun i hi _ ↦ by simp
  have hl2 : List.ofFn (fun j : Fin r ↦ (x.1.2[j.1]'(by rw [x.2.2.1]; exact j.2)).1) =
      x.1.2.map Subtype.val :=
    List.ext_getElem (by simp [x.2.2.1]) fun j hj _ ↦ by simp
  rw [h1, h2, hl1, hl2]

end Papers.arxiv_2611_12525

