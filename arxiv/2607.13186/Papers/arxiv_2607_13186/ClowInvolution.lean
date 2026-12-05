module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.Clows

/-!
# Right-to-Left First-Repeat Involution and Defected Clow Types

This module constructs the right-to-left first-repeat decomposition on non-nodup clow sequences,
the fixed-point-free sign-reversing involution pairing merged and split clow sequences via
adjacent swaps of distinct-row arcs, the orbit-invariant classification of defected clow
sequences into types `1`, `2`, and `3`, the unique-repeat characterization of type-`3` clow
sequences, and order-embedding functoriality on defected clow sequences under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2607_13186.defectClowIdx`, `Papers.arxiv_2607_13186.defectPosIdx`,
  `Papers.arxiv_2607_13186.defectPosIdx_pos`: right-to-left first-repeat clow and vertex
  indices on `NonNodupClowSeq n`.
* `Papers.arxiv_2607_13186.IsMerged`, `Papers.arxiv_2607_13186.IsSplit`: merged (intra-clow
  repeat) and split (later-cycle repeat) predicates.
* `Papers.arxiv_2607_13186.mvInvolution`, `Papers.arxiv_2607_13186.mvInvolutionN`:
  fixed-point-free sign-reversing involution on `NonNodupClowSeq n` and `DefectedClowSeq n`,
  with `mvInvolution_involutive`, `mvInvolution_ne_self`, `isMerged_mvInvolution_iff`,
  `totalLen_mvInvolution`, `lambdaWord_perm_mvInvolution`, and `sign_mvInvolution`.
* `Papers.arxiv_2607_13186.AdjRowNeqSwap`,
  `Papers.arxiv_2607_13186.adjRowNeqSwap_arcs_mvInvolution`: reflexive-transitive closure of
  adjacent arc swaps with distinct second coordinates connecting `C.1.arcs` and
  `(mvInvolution C).1.arcs`.
* `Papers.arxiv_2607_13186.ClowType`, `Papers.arxiv_2607_13186.prefixClows`,
  `Papers.arxiv_2607_13186.defectBlockPrefix`, `Papers.arxiv_2607_13186.clowType`:
  three-way classification of defected orbits and orbit-invariance theorems
  `clowType_mvInvolution`, `prefixClows_mvInvolution`, `defectBlockPrefix_mvInvolution`.
* `Papers.arxiv_2607_13186.type3_unique_repeat`: unique-repeat structure of type-`3` clow
  sequences.
* `Papers.arxiv_2607_13186.NonNodupClowSeq.mapOrderEmb`: order-embedding functoriality
  preserving defect indices, merged/split status, and clow type.

## Source correspondence

Formalizes material from `arXiv:2607.13186v1`:
* Subsection `ss:CF-MV-det` (`main.tex:2229-2263`): right-to-left merged/split decomposition
  (`defectClowIdx`, `defectPosIdx`, `IsMerged`, `IsSplit`), involution (`mvInvolution`), and
  distinct-row adjacent arc swaps (`AdjRowNeqSwap`, `adjRowNeqSwap_arcs_mvInvolution`).
* Subsection `ss:collective` (`main.tex:2568-2671`): Definitions `def:type1`, `def:type2`,
  `def:type3` (`ClowType`, `clowType`, `prefixClows`, `defectBlockPrefix`).
* Subsection `ss:cancellation` (`main.tex:2680-2762`): Remark `r:support-interval`
  (`NonNodupClowSeq.mapOrderEmb`) and Remark `r:type3-support` (`type3_unique_repeat`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### List splitting micro-helpers -/

private theorem drop_length_cons {α : Type*} (u : List α) (a : α) (v : List α) :
    (u ++ a :: v).drop (u.length + 1) = v := by
  have heq : u ++ a :: v = (u ++ [a]) ++ v := by simp
  rw [heq, show u.length + 1 = (u ++ [a]).length by simp, List.drop_left]

private theorem take_length_succ_cons {α : Type*} (u : List α) (a : α) (v : List α) :
    (u ++ a :: v).take (u.length + 1) = u ++ [a] := by
  have heq : u ++ a :: v = (u ++ [a]) ++ v := by simp
  rw [heq, show u.length + 1 = (u ++ [a]).length by simp, List.take_left]

private theorem split_take_getElem_drop {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]

private theorem drop_sublist_drop {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    List.Sublist (l.drop j) (l.drop i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [← List.drop_drop]
  exact List.drop_sublist k (l.drop i)

private theorem tail_append_of_ne_nil {α : Type*} {pref suf : List α} (hp : pref ≠ []) :
    (pref ++ suf).tail = pref.tail ++ suf := by
  conv_lhs => rw [← List.cons_head_tail hp, List.cons_append, List.tail_cons]

/-! ### Right-to-left first-repeat coordinates -/

/-- Flattened vertex list of the suffix `clows.drop p`. -/
@[expose]
def ClowSeq.suffixVerts {n : ℕ} (clows : List (Clow n)) (p : ℕ) : List (Fin n) :=
  ((clows.drop p).map Clow.verts).flatten

private theorem suffixVerts_zero {n : ℕ} (C : ClowSeq n) :
    ClowSeq.suffixVerts C.clows 0 = C.lambdaWord := rfl

private theorem suffixVerts_eq_cons_append {n : ℕ} (clows : List (Clow n)) {p : ℕ}
    (hp : p < clows.length) :
    ClowSeq.suffixVerts clows p = clows[p].verts ++ ClowSeq.suffixVerts clows (p + 1) := by
  simp only [ClowSeq.suffixVerts]
  rw [List.drop_eq_getElem_cons hp, List.map_cons, List.flatten_cons]

private theorem suffixVerts_nodup_mono {n : ℕ} {clows : List (Clow n)} {p q : ℕ} (hpq : p ≤ q)
    (h : (ClowSeq.suffixVerts clows p).Nodup) : (ClowSeq.suffixVerts clows q).Nodup :=
  h.sublist (((drop_sublist_drop clows hpq).map Clow.verts).flatten)

/-- Every `NonNodupClowSeq` has at least one constituent clow. -/
theorem NonNodupClowSeq.clows_length_pos {n : ℕ} (C : NonNodupClowSeq n) :
    0 < C.1.clows.length := by
  by_contra h
  have hnil : C.1.clows = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h)
  exact C.2 (by simp [ClowSeq.lambdaWord_def, hnil])

/-- Index $p$ of the rightmost clow where a vertex repetition occurs when reading from right to
left: the largest `p : Fin C.1.clows.length` such that `suffixVerts C.1.clows p` is not `Nodup`. -/
def defectClowIdx {n : ℕ} (C : NonNodupClowSeq n) : Fin C.1.clows.length :=
  let S : Finset (Fin C.1.clows.length) :=
    Finset.univ.filter (fun p ↦ ¬ (ClowSeq.suffixVerts C.1.clows p.val).Nodup)
  have h0 : (⟨0, C.clows_length_pos⟩ : Fin C.1.clows.length) ∈ S := by
    simp [S, suffixVerts_zero, C.2]
  S.max' ⟨_, h0⟩

/-- Characterization of `defectClowIdx C`: `p` is the unique clow index whose suffix starting at
`p` has a duplicate while the suffix starting at `p + 1` is `Nodup`. -/
theorem eq_defectClowIdx_iff {n : ℕ} (C : NonNodupClowSeq n) (p : Fin C.1.clows.length) :
    defectClowIdx C = p ↔
      ¬ (ClowSeq.suffixVerts C.1.clows p.val).Nodup ∧
        (ClowSeq.suffixVerts C.1.clows (p.val + 1)).Nodup := by
  let S : Finset (Fin C.1.clows.length) :=
    Finset.univ.filter (fun q ↦ ¬ (ClowSeq.suffixVerts C.1.clows q.val).Nodup)
  have h0 : (⟨0, C.clows_length_pos⟩ : Fin C.1.clows.length) ∈ S := by
    simp [S, suffixVerts_zero, C.2]
  change S.max' ⟨_, h0⟩ = p ↔ _
  constructor
  · rintro rfl
    set m := S.max' ⟨_, h0⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨_, h0⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
    refine ⟨hm_mem, ?_⟩
    by_cases hlt : m.val + 1 < C.1.clows.length
    · by_contra hnot
      have hmem' : (⟨m.val + 1, hlt⟩ : Fin C.1.clows.length) ∈ S := by simp [S, hnot]
      exact Nat.not_succ_le_self m.val (Fin.le_def.mp (Finset.le_max' S _ hmem'))
    · simp [ClowSeq.suffixVerts, List.drop_eq_nil_of_le (Nat.not_lt.mp hlt)]
  · rintro ⟨hnot, hnodup⟩
    have hp_mem : p ∈ S := by simp [S, hnot]
    set m := S.max' ⟨_, h0⟩
    rcases lt_or_eq_of_le (Finset.le_max' S p hp_mem) with hlt | heq
    · exfalso
      have hm_mem : m ∈ S := Finset.max'_mem S ⟨_, h0⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
      exact hm_mem (suffixVerts_nodup_mono (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) hnodup)
    · exact heq.symm

/-- The suffix starting at `(defectClowIdx C).val` is not duplicate-free. -/
theorem not_nodup_suffixVerts_defectClowIdx {n : ℕ} (C : NonNodupClowSeq n) :
    ¬ (ClowSeq.suffixVerts C.1.clows (defectClowIdx C).val).Nodup :=
  ((eq_defectClowIdx_iff C (defectClowIdx C)).mp rfl).1

/-- All clows strictly to the right of `defectClowIdx C` form a duplicate-free suffix of disjoint
simple cycles. -/
theorem nodup_suffixVerts_defectClowIdx_succ {n : ℕ} (C : NonNodupClowSeq n) :
    (ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1)).Nodup :=
  ((eq_defectClowIdx_iff C (defectClowIdx C)).mp rfl).2

/-- Index $j$ within `(C.1.clows[defectClowIdx C]).verts` of the first vertex from the right that
repeats a vertex further to the right in `C`. -/
def defectPosIdx {n : ℕ} (C : NonNodupClowSeq n) :
    Fin (C.1.clows[defectClowIdx C]).verts.length :=
  let Cp := C.1.clows[defectClowIdx C]
  let after := ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1)
  let T : Finset (Fin Cp.verts.length) :=
    Finset.univ.filter (fun j ↦ ¬ (Cp.verts.drop j.val ++ after).Nodup)
  have h0 : (⟨0, Cp.len_pos⟩ : Fin Cp.verts.length) ∈ T := by
    have heq : Cp.verts ++ after = ClowSeq.suffixVerts C.1.clows (defectClowIdx C).val :=
      (suffixVerts_eq_cons_append C.1.clows (defectClowIdx C).isLt).symm
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, List.drop_zero]
    exact heq ▸ not_nodup_suffixVerts_defectClowIdx C
  T.max' ⟨_, h0⟩

/-- Characterization of `defectPosIdx C`: `j` is the unique position in the defected clow whose
strict right suffix is `Nodup` and contains `Cp.verts[j]`. -/
theorem eq_defectPosIdx_iff {n : ℕ} (C : NonNodupClowSeq n)
    (j : Fin (C.1.clows[defectClowIdx C]).verts.length) :
    defectPosIdx C = j ↔
      (C.1.clows[defectClowIdx C]).verts[j] ∈
          (C.1.clows[defectClowIdx C]).verts.drop (j.val + 1) ++
            ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1) ∧
        ((C.1.clows[defectClowIdx C]).verts.drop (j.val + 1) ++
          ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1)).Nodup := by
  let Cp := C.1.clows[defectClowIdx C]
  let after := ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1)
  let T : Finset (Fin Cp.verts.length) :=
    Finset.univ.filter (fun i ↦ ¬ (Cp.verts.drop i.val ++ after).Nodup)
  have h0 : (⟨0, Cp.len_pos⟩ : Fin Cp.verts.length) ∈ T := by
    have heq : Cp.verts ++ after = ClowSeq.suffixVerts C.1.clows (defectClowIdx C).val :=
      (suffixVerts_eq_cons_append C.1.clows (defectClowIdx C).isLt).symm
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, List.drop_zero]
    exact heq ▸ not_nodup_suffixVerts_defectClowIdx C
  have hcons_iff : ¬ (Cp.verts.drop j.val ++ after).Nodup ∧
      (Cp.verts.drop (j.val + 1) ++ after).Nodup ↔
        Cp.verts[j] ∈ Cp.verts.drop (j.val + 1) ++ after ∧
          (Cp.verts.drop (j.val + 1) ++ after).Nodup := by
    rw [List.drop_eq_getElem_cons j.isLt, List.cons_append, List.nodup_cons]; tauto
  rw [← hcons_iff]
  change T.max' ⟨_, h0⟩ = j ↔ _
  constructor
  · rintro rfl
    set m := T.max' ⟨_, h0⟩
    have hm_mem : m ∈ T := Finset.max'_mem T ⟨_, h0⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
    refine ⟨hm_mem, ?_⟩
    by_cases hlt : m.val + 1 < Cp.verts.length
    · by_contra hnot
      have hmem' : (⟨m.val + 1, hlt⟩ : Fin Cp.verts.length) ∈ T := by simp [T, hnot]
      exact Nat.not_succ_le_self m.val (Fin.le_def.mp (Finset.le_max' T _ hmem'))
    · simpa [List.drop_eq_nil_of_le (Nat.not_lt.mp hlt), after] using
        nodup_suffixVerts_defectClowIdx_succ C
  · rintro ⟨hnot, hnodup⟩
    have hj_mem : j ∈ T := by simp [T, hnot]
    set m := T.max' ⟨_, h0⟩
    rcases lt_or_eq_of_le (Finset.le_max' T j hj_mem) with hlt | heq
    · exfalso
      have hm_mem : m ∈ T := Finset.max'_mem T ⟨_, h0⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
      have hsub := (drop_sublist_drop Cp.verts (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))).append
        (List.Sublist.refl after)
      exact hm_mem (hnodup.sublist hsub)
    · exact heq.symm

/-- Every vertex in `suffixVerts C.clows (p + 1)` is strictly larger than `(C.clows[p]).head`. -/
theorem head_lt_of_mem_suffixVerts_succ {n : ℕ} (C : ClowSeq n) {p : ℕ} (hp : p < C.clows.length)
    {x : Fin n} (hx : x ∈ ClowSeq.suffixVerts C.clows (p + 1)) :
    C.clows[p].head < x := by
  rw [ClowSeq.suffixVerts, List.mem_flatten] at hx
  obtain ⟨v, hv, hxv⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hQ
  simp only [List.length_drop] at hk
  rw [List.getElem_drop] at hxv
  have hlt_idx : p < p + 1 + k := by omega
  have hpw := List.pairwise_iff_getElem.mp C.heads_strictMono p (p + 1 + k)
    (by simpa using hp) (by simp; omega) hlt_idx
  simp only [List.getElem_map] at hpw
  exact hpw.trans_le ((C.clows[p + 1 + k]).head_le_of_mem x hxv)

/-- The first-repeat position `defectPosIdx C` inside the defected clow is strictly positive
because the head of `C_p` is strictly smaller than every vertex to its right. -/
theorem defectPosIdx_pos {n : ℕ} (C : NonNodupClowSeq n) : 0 < (defectPosIdx C).val := by
  by_contra hle
  have hj0 : (defectPosIdx C).val = 0 := Nat.eq_zero_of_not_pos hle
  obtain ⟨hmem, -⟩ := (eq_defectPosIdx_iff C (defectPosIdx C)).mp rfl
  let Cp := C.1.clows[defectClowIdx C]
  have hhd : Cp.verts[defectPosIdx C] = Cp.head := by
    change Cp.verts[(defectPosIdx C).val] = Cp.head
    simp only [hj0]; exact Cp.verts_getElem_zero
  change Cp.verts[defectPosIdx C] ∈ _ at hmem
  rw [hhd, hj0, zero_add, List.drop_one, List.mem_append] at hmem
  rcases hmem with htail | hafter
  · exact Cp.head_notMem_tail htail
  · exact lt_irrefl _ (head_lt_of_mem_suffixVerts_succ C.1 (defectClowIdx C).isLt hafter)

/-- A non-nodup clow sequence is merged (Case A) when the first-repeat vertex reappears inside the
tail of the defected clow itself. -/
@[expose]
def IsMerged {n : ℕ} (C : NonNodupClowSeq n) : Prop :=
  (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] ∈
    (C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1)

theorem isMerged_def {n : ℕ} (C : NonNodupClowSeq n) :
    IsMerged C ↔ (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] ∈
      (C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1) :=
  Iff.rfl

/-- Decidability of `IsMerged`. -/
instance instDecidablePredIsMerged {n : ℕ} : DecidablePred (@IsMerged n) :=
  fun C ↦ inferInstanceAs (Decidable ((C.1.clows[defectClowIdx C]).verts[defectPosIdx C] ∈
    (C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1)))

/-- A non-nodup clow sequence is split (Case B) when it is not merged. -/
@[expose]
def IsSplit {n : ℕ} (C : NonNodupClowSeq n) : Prop :=
  ¬ IsMerged C

@[simp]
theorem isSplit_iff {n : ℕ} (C : NonNodupClowSeq n) : IsSplit C ↔ ¬ IsMerged C := Iff.rfl

/-- Decidability of `IsSplit`. -/
instance instDecidablePredIsSplit {n : ℕ} : DecidablePred (@IsSplit n) :=
  fun C ↦ inferInstanceAs (Decidable (¬ IsMerged C))

/-! ### Distinct-column adjacent swaps -/

/-- Reflexive-transitive closure of adjacent swaps `(ℓ, r₂) :: (k, r₁) ~ (k, r₁) :: (ℓ, r₂)` of
directed arcs with distinct second coordinates (`r₁ ≠ r₂`). -/
inductive AdjRowNeqSwap {n : ℕ} : List (Fin n × Fin n) → List (Fin n × Fin n) → Prop
  | refl (w : List (Fin n × Fin n)) : AdjRowNeqSwap w w
  | swap (u v : List (Fin n × Fin n)) (ℓ k r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
      AdjRowNeqSwap (u ++ (ℓ, r₂) :: (k, r₁) :: v) (u ++ (k, r₁) :: (ℓ, r₂) :: v)
  | trans {w₁ w₂ w₃ : List (Fin n × Fin n)} :
      AdjRowNeqSwap w₁ w₂ → AdjRowNeqSwap w₂ w₃ → AdjRowNeqSwap w₁ w₃

/-- `AdjRowNeqSwap` is symmetric. -/
theorem AdjRowNeqSwap.symm {n : ℕ} {w₁ w₂ : List (Fin n × Fin n)}
    (h : AdjRowNeqSwap w₁ w₂) : AdjRowNeqSwap w₂ w₁ := by
  induction h with
  | refl w => exact .refl w
  | swap u v ℓ k r₁ r₂ hne => exact .swap u v k ℓ r₂ r₁ hne.symm
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

private theorem adjRowNeqSwap_single_past {n : ℕ} (pre suf : List (Fin n × Fin n))
    (x : Fin n × Fin n) :
    ∀ (ys : List (Fin n × Fin n)), (∀ y ∈ ys, x.2 ≠ y.2) →
      AdjRowNeqSwap (pre ++ x :: (ys ++ suf)) (pre ++ ys ++ x :: suf)
  | [], _ => by simp [AdjRowNeqSwap.refl]
  | y :: ys, hdisj => by
      have h1 : AdjRowNeqSwap (pre ++ x :: y :: (ys ++ suf)) (pre ++ y :: x :: (ys ++ suf)) :=
        AdjRowNeqSwap.swap pre (ys ++ suf) x.1 y.1 y.2 x.2 (hdisj y List.mem_cons_self).symm
      have h2 := adjRowNeqSwap_single_past (pre ++ [y]) suf x ys
        (fun z hz ↦ hdisj z (List.mem_cons_of_mem y hz))
      simp only [List.append_assoc, List.singleton_append] at h1 h2 ⊢
      exact h1.trans h2

private theorem adjRowNeqSwap_append_comm {n : ℕ} (pre suf : List (Fin n × Fin n)) :
    ∀ (xs ys : List (Fin n × Fin n)), (∀ x ∈ xs, ∀ y ∈ ys, x.2 ≠ y.2) →
      AdjRowNeqSwap (pre ++ xs ++ ys ++ suf) (pre ++ ys ++ xs ++ suf)
  | [], _, _ => by simp [AdjRowNeqSwap.refl]
  | x :: xs, ys, hdisj => by
      have ih := adjRowNeqSwap_append_comm (pre ++ [x]) suf xs ys
        (fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem x ha) b hb)
      have hstep := adjRowNeqSwap_single_past pre (xs ++ suf) x ys
        (fun b hb ↦ hdisj x List.mem_cons_self b hb)
      simp only [List.append_assoc, List.cons_append] at ih hstep ⊢
      exact ih.trans hstep

/-! ### Merged/split list combinatorics and `mvInvolution` -/

private def splitFirstOcc {α : Type*} [DecidableEq α] (e : α) :
    (l : List α) → e ∈ l → List α × List α
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h =>
      if hx : x = e then ([], xs)
      else
        let p := splitFirstOcc e xs (List.mem_of_ne_of_mem (Ne.symm hx) h)
        (x :: p.1, p.2)

private theorem splitFirstOcc_spec {α : Type*} [DecidableEq α] (e : α) :
    ∀ (l : List α) (h : e ∈ l),
      l = (splitFirstOcc e l h).1 ++ e :: (splitFirstOcc e l h).2 ∧
        e ∉ (splitFirstOcc e l h).1
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
      simp only [splitFirstOcc]
      split_ifs with hx
      · subst hx; exact ⟨rfl, List.not_mem_nil⟩
      · obtain ⟨heq, hnot⟩ := splitFirstOcc_spec e xs (List.mem_of_ne_of_mem (Ne.symm hx) h)
        exact ⟨congr_arg (x :: ·) heq,
          fun hm ↦ (List.mem_cons.mp hm).elim (fun h' ↦ hx h'.symm) hnot⟩

private theorem splitFirstOcc_eq_of_append {α : Type*} [DecidableEq α] (e : α) :
    ∀ (mid rest : List α), e ∉ mid →
      splitFirstOcc e (mid ++ e :: rest) (by simp) = (mid, rest)
  | [], rest, _ => by simp only [List.nil_append, splitFirstOcc, ↓reduceDIte]
  | x :: xs, rest, hnot => by
      have hne : x ≠ e := fun h ↦ hnot (h ▸ List.mem_cons_self)
      simp only [List.cons_append, splitFirstOcc, hne, ↓reduceDIte,
        splitFirstOcc_eq_of_append e xs rest (fun hm ↦ hnot (List.mem_cons_of_mem x hm))]

private def splitInsertByHead {n : ℕ} (D : Clow n) :
    List (Clow n) → List (Clow n) × List (Clow n)
  | [] => ([], [])
  | Q :: Qs =>
      if D.head < Q.head then ([], Q :: Qs)
      else
        let p := splitInsertByHead D Qs
        (Q :: p.1, p.2)

private theorem splitInsertByHead_spec {n : ℕ} (D : Clow n) :
    ∀ (ts : List (Clow n)),
      (ts.map Clow.head).Pairwise (· < ·) → (∀ Q ∈ ts, Q.head ≠ D.head) →
        ts = (splitInsertByHead D ts).1 ++ (splitInsertByHead D ts).2 ∧
          (∀ Q ∈ (splitInsertByHead D ts).1, Q.head < D.head) ∧
          (∀ Q ∈ (splitInsertByHead D ts).2, D.head < Q.head)
  | [], _, _ => ⟨rfl, by simp [splitInsertByHead], by simp [splitInsertByHead]⟩
  | Q :: Qs, hpw, hne => by
      rw [List.map_cons, List.pairwise_cons] at hpw
      simp only [splitInsertByHead]
      split_ifs with hlt
      · refine ⟨rfl, by simp, fun R hR ↦ ?_⟩
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hlt
        · exact hlt.trans (hpw.1 R.head (List.mem_map_of_mem hR'))
      · have hgt : Q.head < D.head := lt_of_le_of_ne (not_lt.mp hlt) (hne Q List.mem_cons_self)
        obtain ⟨hts, hl, hr⟩ := splitInsertByHead_spec D Qs hpw.2
          (fun R hR ↦ hne R (List.mem_cons_of_mem Q hR))
        refine ⟨by simp [← hts], fun R hR ↦ ?_, hr⟩
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hgt
        · exact hl R hR'

private theorem splitInsertByHead_eq_of_append {n : ℕ} (D : Clow n) :
    ∀ (l r : List (Clow n)),
      (∀ Q ∈ l, Q.head < D.head) → (∀ Q ∈ r, D.head < Q.head) →
        splitInsertByHead D (l ++ r) = (l, r)
  | [], [], _, _ => rfl
  | [], Q :: Qs, _, hr => by simp [splitInsertByHead, hr Q List.mem_cons_self]
  | Q :: Qs, r, hl, hr => by
      have hnot : ¬ D.head < Q.head := not_lt.mpr (hl Q List.mem_cons_self).le
      simp [splitInsertByHead, hnot,
        splitInsertByHead_eq_of_append D Qs r (fun R hR ↦ hl R (List.mem_cons_of_mem Q hR)) hr]

private theorem pairwise_lt_insert_middle {α : Type*} [Preorder α] {p l r : List α} {c d : α}
    (hpw : (p ++ c :: (l ++ r)).Pairwise (· < ·)) (hcd : c < d)
    (hld : ∀ x ∈ l, x < d) (hdr : ∀ x ∈ r, d < x) :
    (p ++ c :: (l ++ d :: r)).Pairwise (· < ·) := by
  rw [List.pairwise_append] at hpw ⊢
  obtain ⟨hp, hclr, hp_clr⟩ := hpw
  rw [List.pairwise_cons] at hclr ⊢
  obtain ⟨hc_lr, hlr⟩ := hclr
  rw [List.pairwise_append] at hlr ⊢
  refine ⟨hp, ⟨fun x hx ↦ ?_, hlr.1, List.pairwise_cons.mpr ⟨hdr, hlr.2.1⟩, fun x hx y hy ↦ ?_⟩,
    fun x hx y hy ↦ ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hc_lr x (List.mem_append_left _ hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hcd
      · exact hc_lr x (List.mem_append_right _ hx)
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact hld x hx
    · exact (hld x hx).trans (hdr y hy)
  · have hxc : x < c := hp_clr x hx c List.mem_cons_self
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxc
    · rcases List.mem_append.mp hy with hy | hy
      · exact hp_clr x hx y (List.mem_cons_of_mem c (List.mem_append_left _ hy))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hxc.trans hcd
        · exact hp_clr x hx y (List.mem_cons_of_mem c (List.mem_append_right _ hy))

private def splitAtVert {n : ℕ} (e : Fin n) :
    (ts : List (Clow n)) → e ∈ (ts.map Clow.verts).flatten →
      List (Clow n) × {D : Clow n // e ∈ D.verts} × List (Clow n)
  | [], he => absurd he (by simp)
  | Q :: Qs, he =>
      if hQ : e ∈ Q.verts then ([], ⟨Q, hQ⟩, Qs)
      else
        have hQs : e ∈ (Qs.map Clow.verts).flatten := by
          simp only [List.map_cons, List.flatten_cons, List.mem_append, hQ, false_or] at he
          exact he
        let p := splitAtVert e Qs hQs
        (Q :: p.1, p.2.1, p.2.2)

private theorem splitAtVert_spec {n : ℕ} (e : Fin n) :
    ∀ (ts : List (Clow n)) (he : e ∈ (ts.map Clow.verts).flatten),
      ts = (splitAtVert e ts he).1 ++ (splitAtVert e ts he).2.1.val :: (splitAtVert e ts he).2.2
  | [], he => absurd he (by simp)
  | Q :: Qs, _ => by
      simp only [splitAtVert]
      split_ifs
      · rfl
      · simp only [List.cons_append]; congr 1; exact splitAtVert_spec e Qs _

private theorem splitAtVert_eq_of_append {n : ℕ} (e : Fin n) :
    ∀ (l r : List (Clow n)) (D : Clow n) (hD : e ∈ D.verts), (∀ Q ∈ l, e ∉ Q.verts) →
      ∀ (he : e ∈ ((l ++ D :: r).map Clow.verts).flatten),
        splitAtVert e (l ++ D :: r) he = (l, ⟨D, hD⟩, r)
  | [], _, _, hD, _, _ => by simp [splitAtVert, hD]
  | Q :: Qs, r, D, hD, hl, _ => by
      have hQ : e ∉ Q.verts := hl Q List.mem_cons_self
      simp [splitAtVert, hQ,
        splitAtVert_eq_of_append e Qs r D hD (fun R hR ↦ hl R (List.mem_cons_of_mem Q hR))]

private theorem list_head_append {α : Type*} {pref suf : List α} (hp : pref ≠ [])
    (hne : pref ++ suf ≠ []) : (pref ++ suf).head hne = pref.head hp := by
  apply Option.some_inj.mp
  rw [← List.head?_eq_some_head, List.head?_append_of_ne_nil _ hp, List.head?_eq_some_head hp]

private theorem clow_head_of_append {n : ℕ} (C : Clow n) {pref suf : List (Fin n)}
    (hp : pref ≠ []) (hv : C.verts = pref ++ suf) : pref.head hp = C.head := by
  apply Option.some_inj.mp
  have := congr_arg List.head? hv.symm
  rwa [List.head?_append_of_ne_nil _ hp, List.head?_eq_some_head hp,
    List.head?_eq_some_head C.verts_ne_nil, ← Clow.head_def] at this

private structure MergedSplitData (n : ℕ) (A B : ClowSeq n) where
  prefClows : List (Clow n)
  leftTail : List (Clow n)
  rightTail : List (Clow n)
  pref : List (Fin n)
  mid : List (Fin n)
  rest : List (Fin n)
  cj : Fin n
  Cp : Clow n
  Cp' : Clow n
  D : Clow n
  pref_ne_nil : pref ≠ []
  hnodup_cyc : (cj :: mid).Nodup
  hD_eq : D = Clow.ofNodupList (cj :: mid) (List.cons_ne_nil cj mid) hnodup_cyc
  hCp : Cp.verts = pref ++ (cj :: mid) ++ (cj :: rest)
  hCp' : Cp'.verts = pref ++ (cj :: rest)
  hA : A.clows = prefClows ++ Cp :: (leftTail ++ rightTail)
  hB : B.clows = prefClows ++ Cp' :: (leftTail ++ D :: rightTail)
  hnodup_right : (mid ++ cj :: rest ++ ((leftTail ++ rightTail).map Clow.verts).flatten).Nodup

private theorem perm_flatten_insert {n : ℕ} (D : Clow n) (l r : List (Clow n)) :
    (((l ++ D :: r).map Clow.verts).flatten).Perm
      (D.verts ++ ((l ++ r).map Clow.verts).flatten) := by
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append .rfl

private theorem MergedSplitData.props {n : ℕ} {A B : ClowSeq n} (M : MergedSplitData n A B) :
    ¬ A.lambdaWord.Nodup ∧ ¬ B.lambdaWord.Nodup ∧
      ∀ (hA_nn : ¬ A.lambdaWord.Nodup) (hB_nn : ¬ B.lambdaWord.Nodup),
        (defectClowIdx ⟨A, hA_nn⟩).val = M.prefClows.length ∧
          (defectClowIdx ⟨B, hB_nn⟩).val = M.prefClows.length ∧
          (defectPosIdx ⟨A, hA_nn⟩).val = M.pref.length ∧
          (defectPosIdx ⟨B, hB_nn⟩).val = M.pref.length ∧
          IsMerged ⟨A, hA_nn⟩ ∧ ¬ IsMerged ⟨B, hB_nn⟩ := by
  let tailVerts := ((M.leftTail ++ M.rightTail).map Clow.verts).flatten
  have hD_perm : M.D.verts.Perm (M.cj :: M.mid) := by
    rw [M.hD_eq]; exact (Clow.isRotated_verts_ofNodupList _ _ _).symm.perm
  have hsufA_succ : ClowSeq.suffixVerts A.clows (M.prefClows.length + 1) = tailVerts := by
    simp only [ClowSeq.suffixVerts, M.hA, drop_length_cons]; rfl
  have hsufB_succ_perm : (ClowSeq.suffixVerts B.clows (M.prefClows.length + 1)).Perm
      ((M.cj :: M.mid) ++ tailVerts) := by
    simp only [ClowSeq.suffixVerts, M.hB, drop_length_cons]
    exact (perm_flatten_insert M.D M.leftTail M.rightTail).trans (hD_perm.append .rfl)
  have hnodup_A_succ : (ClowSeq.suffixVerts A.clows (M.prefClows.length + 1)).Nodup := by
    rw [hsufA_succ]; exact M.hnodup_right.sublist (List.sublist_append_right _ _)
  have hperm_B_right :
      (M.rest ++ ClowSeq.suffixVerts B.clows (M.prefClows.length + 1)).Perm
        (M.mid ++ M.cj :: M.rest ++ tailVerts) := by
    refine (List.Perm.refl M.rest |>.append hsufB_succ_perm).trans ?_
    have h1 : (M.rest ++ ((M.cj :: M.mid) ++ tailVerts)).Perm
        (((M.cj :: M.mid) ++ M.rest) ++ tailVerts) := by
      simp only [← List.append_assoc]; exact List.perm_append_comm.append .rfl
    have h2 : ((M.cj :: M.mid) ++ M.rest).Perm (M.mid ++ M.cj :: M.rest) := by
      simpa using (List.perm_middle (l₁ := M.mid) (a := M.cj) (l₂ := M.rest)).symm
    exact h1.trans (by simpa [List.append_assoc] using h2.append .rfl)
  have hnodup_B_right : (M.rest ++ ClowSeq.suffixVerts B.clows (M.prefClows.length + 1)).Nodup :=
    hperm_B_right.nodup_iff.mpr M.hnodup_right
  have hnodup_B_succ : (ClowSeq.suffixVerts B.clows (M.prefClows.length + 1)).Nodup :=
    hnodup_B_right.sublist (List.sublist_append_right _ _)
  have hnot_A_p : ¬ (ClowSeq.suffixVerts A.clows M.prefClows.length).Nodup := by
    intro hn
    have hA_eq := suffixVerts_eq_cons_append A.clows (by simp [M.hA] : M.prefClows.length < _)
    have hCp_eq : A.clows[M.prefClows.length]'(by simp [M.hA]) = M.Cp := by simp [M.hA]
    rw [hA_eq, hCp_eq] at hn
    have hcp_nd := hn.sublist (List.sublist_append_left _ _)
    rw [M.hCp, List.nodup_append] at hcp_nd
    exact hcp_nd.2.2 M.cj (List.mem_append_right _ List.mem_cons_self) M.cj List.mem_cons_self rfl
  have hnot_B_p : ¬ (ClowSeq.suffixVerts B.clows M.prefClows.length).Nodup := by
    intro hn
    have hB_eq := suffixVerts_eq_cons_append B.clows (by simp [M.hB] : M.prefClows.length < _)
    have hCp'_eq : B.clows[M.prefClows.length]'(by simp [M.hB]) = M.Cp' := by simp [M.hB]
    rw [hB_eq, hCp'_eq, List.nodup_append] at hn
    exact hn.2.2 M.cj (by simp [M.hCp']) M.cj (hsufB_succ_perm.mem_iff.mpr (by simp)) rfl
  have hA_nn : ¬ A.lambdaWord.Nodup := fun h ↦
    hnot_A_p (suffixVerts_nodup_mono (Nat.zero_le _) (by rwa [suffixVerts_zero]))
  have hB_nn : ¬ B.lambdaWord.Nodup := fun h ↦
    hnot_B_p (suffixVerts_nodup_mono (Nat.zero_le _) (by rwa [suffixVerts_zero]))
  refine ⟨hA_nn, hB_nn, fun _ _ ↦ ?_⟩
  have hpA : defectClowIdx ⟨A, hA_nn⟩ = ⟨M.prefClows.length, by simp [M.hA]⟩ :=
    (eq_defectClowIdx_iff ⟨A, hA_nn⟩ _).mpr ⟨hnot_A_p, hnodup_A_succ⟩
  have hpB : defectClowIdx ⟨B, hB_nn⟩ = ⟨M.prefClows.length, by simp [M.hB]⟩ :=
    (eq_defectClowIdx_iff ⟨B, hB_nn⟩ _).mpr ⟨hnot_B_p, hnodup_B_succ⟩
  have hgetA : A.clows[defectClowIdx ⟨A, hA_nn⟩] = M.Cp := by
    change A.clows[(defectClowIdx ⟨A, hA_nn⟩).val] = M.Cp; simp [hpA, M.hA]
  have hgetB : B.clows[defectClowIdx ⟨B, hB_nn⟩] = M.Cp' := by
    change B.clows[(defectClowIdx ⟨B, hB_nn⟩).val] = M.Cp'; simp [hpB, M.hB]
  have hCp_cons : M.Cp.verts = M.pref ++ M.cj :: (M.mid ++ M.cj :: M.rest) := by
    simp [M.hCp, List.append_assoc]
  have hltA : M.pref.length < (A.clows[defectClowIdx ⟨A, hA_nn⟩]).verts.length := by
    simp [hgetA, hCp_cons]
  have hjA : defectPosIdx ⟨A, hA_nn⟩ = ⟨M.pref.length, hltA⟩ := by
    rw [eq_defectPosIdx_iff]
    simp only [Fin.getElem_fin, hgetA, hCp_cons, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_cons_zero, drop_length_cons,
      show (defectClowIdx ⟨A, hA_nn⟩).val = M.prefClows.length by simp [hpA], hsufA_succ]
    exact ⟨by simp, by simpa [List.append_assoc, tailVerts] using M.hnodup_right⟩
  have hltB : M.pref.length < (B.clows[defectClowIdx ⟨B, hB_nn⟩]).verts.length := by
    simp [hgetB, M.hCp']
  have hjB : defectPosIdx ⟨B, hB_nn⟩ = ⟨M.pref.length, hltB⟩ := by
    rw [eq_defectPosIdx_iff]
    simp only [Fin.getElem_fin, hgetB, M.hCp', List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_cons_zero, drop_length_cons,
      show (defectClowIdx ⟨B, hB_nn⟩).val = M.prefClows.length by simp [hpB]]
    exact ⟨List.mem_append_right _ (hsufB_succ_perm.mem_iff.mpr (by simp)), hnodup_B_right⟩
  have hMergedA : IsMerged ⟨A, hA_nn⟩ := by
    rw [isMerged_def]
    change (A.clows[defectClowIdx ⟨A, hA_nn⟩]).verts[(defectPosIdx ⟨A, hA_nn⟩).val] ∈ _
    simp [hjA, hgetA, hCp_cons, drop_length_cons]
  have hNotMergedB : ¬ IsMerged ⟨B, hB_nn⟩ := by
    rw [isMerged_def]
    change (B.clows[defectClowIdx ⟨B, hB_nn⟩]).verts[(defectPosIdx ⟨B, hB_nn⟩).val] ∉ _
    simp only [hjB, hgetB, M.hCp', List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_cons_zero, drop_length_cons]
    have hnd := M.hnodup_right
    rw [List.append_assoc, List.nodup_append, List.cons_append, List.nodup_cons] at hnd
    exact fun h ↦ hnd.2.1.1 (List.mem_append_left _ h)
  exact ⟨by simp [hpA], by simp [hpB], by simp [hjA], by simp [hjB], hMergedA, hNotMergedB⟩

private def mergedStep {n : ℕ} (C : NonNodupClowSeq n) (hM : IsMerged C) :
    Σ B : ClowSeq n, MergedSplitData n C.1 B := by
  let p := defectClowIdx C
  let j := defectPosIdx C
  let Cp := C.1.clows[p]
  let cj := Cp.verts[j]
  let pref := Cp.verts.take j.val
  let rightPart := Cp.verts.drop (j.val + 1)
  have hj_pos : 0 < j.val := defectPosIdx_pos C
  have hpref_ne : pref ≠ [] := by simp [pref, Cp.verts_ne_nil, hj_pos.ne']
  have hCp_split : Cp.verts = pref ++ cj :: rightPart :=
    split_take_getElem_drop Cp.verts j.isLt
  obtain ⟨_, hnodup_right_all⟩ := (eq_defectPosIdx_iff C j).mp rfl
  let sp := splitFirstOcc cj rightPart hM
  let mid := sp.1
  let rest := sp.2
  obtain ⟨hrp_eq, hcj_not_mid⟩ := splitFirstOcc_spec cj rightPart hM
  have hCp_eq : Cp.verts = pref ++ (cj :: mid) ++ (cj :: rest) := by
    rw [hCp_split, hrp_eq, List.append_assoc, List.cons_append]
  have hCp_tl : Cp.verts.tail = pref.tail ++ (cj :: mid) ++ (cj :: rest) := by
    conv_lhs => rw [hCp_eq, ← List.cons_head_tail hpref_ne, List.cons_append,
      List.cons_append, List.tail_cons]
  let tailClows := C.1.clows.drop (p.val + 1)
  have hnodup_mr : (mid ++ cj :: rest ++ (tailClows.map Clow.verts).flatten).Nodup := by
    change (rightPart ++ ClowSeq.suffixVerts C.1.clows (p.val + 1)).Nodup at hnodup_right_all
    rw [hrp_eq] at hnodup_right_all
    simpa only [ClowSeq.suffixVerts, List.append_assoc, List.cons_append] using hnodup_right_all
  have hnodup_cyc : (cj :: mid).Nodup :=
    List.nodup_cons.mpr ⟨hcj_not_mid,
      (List.nodup_append.mp (hnodup_mr.sublist (List.sublist_append_left _ _))).1⟩
  let D := Clow.ofNodupList (cj :: mid) (List.cons_ne_nil cj mid) hnodup_cyc
  have hpref_hd : pref.head hpref_ne = Cp.head :=
    clow_head_of_append Cp hpref_ne hCp_split
  let Cp' : Clow n :=
    { verts := pref ++ (cj :: rest)
      verts_ne_nil := List.append_ne_nil_of_left_ne_nil hpref_ne _
      head_lt_tail := fun x hx ↦ by
        rw [list_head_append hpref_ne, hpref_hd]
        have htl' : (pref ++ (cj :: rest)).tail = pref.tail ++ (cj :: rest) := by
          conv_lhs => rw [← List.cons_head_tail hpref_ne, List.cons_append, List.tail_cons]
        rw [htl', List.mem_append] at hx
        refine Cp.head_lt_tail x (hCp_tl ▸ ?_)
        exact hx.elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h))
          (List.mem_append_right _) }
  have hCp'_hd : Cp'.head = Cp.head :=
    (clow_head_of_append Cp' hpref_ne rfl).symm.trans hpref_hd
  have hD_gt_Cp : Cp.head < D.head :=
    Cp.head_lt_tail D.head (hCp_tl ▸ List.mem_append_left _ (List.mem_append_right _
      ((Clow.mem_verts_ofNodupList _ _).mp D.head_mem_verts)))
  have hC_split : C.1.clows = C.1.clows.take p.val ++ Cp :: tailClows :=
    split_take_getElem_drop C.1.clows p.isLt
  have hpw_all := C.1.heads_strictMono
  rw [hC_split] at hpw_all
  have hpw_tail : (tailClows.map Clow.head).Pairwise (· < ·) := by
    rw [List.map_append, List.map_cons, List.pairwise_append] at hpw_all
    exact (List.pairwise_cons.mp hpw_all.2.1).2
  have hD_ne_tail : ∀ Q ∈ tailClows, Q.head ≠ D.head := by
    intro Q hQ hEq
    have hD_in_rp : D.head ∈ mid ++ cj :: rest := by
      rcases List.mem_cons.mp ((Clow.mem_verts_ofNodupList _ _).mp D.head_mem_verts) with h | h
      · rw [h]; simp
      · exact List.mem_append_left _ h
    have hQ_in_suf : Q.head ∈ (tailClows.map Clow.verts).flatten :=
      List.mem_flatten.mpr ⟨Q.verts, List.mem_map_of_mem hQ, Q.head_mem_verts⟩
    exact (List.nodup_append.mp hnodup_mr).2.2 _ hD_in_rp _ (hEq ▸ hQ_in_suf) rfl
  let ins := splitInsertByHead D tailClows
  obtain ⟨hts_eq, hl_lt, hr_lt⟩ := splitInsertByHead_spec D tailClows hpw_tail hD_ne_tail
  let B : ClowSeq n :=
    { clows := C.1.clows.take p.val ++ Cp' :: (ins.1 ++ D :: ins.2)
      heads_strictMono := by
        simp only [List.map_append, List.map_cons, hCp'_hd]
        rw [hts_eq, List.map_append, List.map_cons, List.map_append] at hpw_all
        refine pairwise_lt_insert_middle hpw_all hD_gt_Cp
          (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx; exact hl_lt Q hQ
        · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx; exact hr_lt Q hQ }
  exact ⟨B,
    { prefClows := C.1.clows.take p.val
      leftTail := ins.1
      rightTail := ins.2
      pref := pref
      mid := mid
      rest := rest
      cj := cj
      Cp := Cp
      Cp' := Cp'
      D := D
      pref_ne_nil := hpref_ne
      hnodup_cyc := hnodup_cyc
      hD_eq := rfl
      hCp := hCp_eq
      hCp' := rfl
      hA := hC_split.trans (by rw [hts_eq])
      hB := rfl
      hnodup_right := by rw [← hts_eq]; exact hnodup_mr }⟩

private def splitStep {n : ℕ} (C : NonNodupClowSeq n) (hS : ¬ IsMerged C) :
    Σ A : ClowSeq n, MergedSplitData n A C.1 := by
  let p := defectClowIdx C
  let j := defectPosIdx C
  let Cp' := C.1.clows[p]
  let cj := Cp'.verts[j]
  let pref := Cp'.verts.take j.val
  let rest := Cp'.verts.drop (j.val + 1)
  have hj_pos : 0 < j.val := defectPosIdx_pos C
  have hpref_ne : pref ≠ [] := by simp [pref, Cp'.verts_ne_nil, hj_pos.ne']
  have hCp'_eq : Cp'.verts = pref ++ cj :: rest :=
    split_take_getElem_drop Cp'.verts j.isLt
  obtain ⟨hmem_all, hnodup_right_all⟩ := (eq_defectPosIdx_iff C j).mp rfl
  let tailClows := C.1.clows.drop (p.val + 1)
  have hcj_in_tail : cj ∈ (tailClows.map Clow.verts).flatten :=
    (List.mem_append.mp hmem_all).resolve_left hS
  let sv := splitAtVert cj tailClows hcj_in_tail
  let leftTail := sv.1
  let D := sv.2.1.val
  have hcj_D : cj ∈ D.verts := sv.2.1.2
  let rightTail := sv.2.2
  have htail_eq : tailClows = leftTail ++ D :: rightTail := splitAtVert_spec cj tailClows _
  have hnodup_D : D.verts.Nodup := by
    have hnd := nodup_suffixVerts_defectClowIdx_succ C
    change (tailClows.map Clow.verts).flatten.Nodup at hnd
    rw [htail_eq, List.nodup_flatten] at hnd
    exact hnd.1 D.verts (List.mem_map_of_mem (by simp))
  let rot := D.verts.rotate (D.verts.idxOf cj)
  have hrot_ne : rot ≠ [] := List.rotate_eq_nil_iff.not.mpr D.verts_ne_nil
  have hrot_hd : rot.head hrot_ne = cj := by
    apply Option.some_inj.mp
    have hlt : D.verts.idxOf cj < D.verts.length := List.idxOf_lt_length_of_mem hcj_D
    rw [← List.head?_eq_some_head hrot_ne, List.head?_rotate hlt,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  let mid := rot.tail
  have hrot_eq : rot = cj :: mid := (hrot_hd ▸ List.cons_head_tail hrot_ne).symm
  have hnodup_cyc : (cj :: mid).Nodup := hrot_eq ▸ List.nodup_rotate.mpr hnodup_D
  have hD_eq : D = Clow.ofNodupList (cj :: mid) (List.cons_ne_nil cj mid) hnodup_cyc := by
    simpa [rot, hrot_eq] using (Clow.ofNodupList_rotate D hnodup_D (D.verts.idxOf cj)).symm
  have hC_split : C.1.clows = C.1.clows.take p.val ++ Cp' :: tailClows :=
    split_take_getElem_drop C.1.clows p.isLt
  have hpw_all := C.1.heads_strictMono
  rw [hC_split, List.map_append, List.map_cons, List.pairwise_append] at hpw_all
  have hCp'_lt_D : Cp'.head < D.head :=
    (List.pairwise_cons.mp hpw_all.2.1).1 D.head (List.mem_map_of_mem (htail_eq ▸ by simp))
  have hpref_hd : pref.head hpref_ne = Cp'.head :=
    clow_head_of_append Cp' hpref_ne hCp'_eq
  let Cp : Clow n :=
    { verts := pref ++ (cj :: mid) ++ (cj :: rest)
      verts_ne_nil := List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_left_ne_nil hpref_ne _) _
      head_lt_tail := fun x hx ↦ by
        have hhd : (pref ++ (cj :: mid) ++ (cj :: rest)).head
            (List.append_ne_nil_of_left_ne_nil
              (List.append_ne_nil_of_left_ne_nil hpref_ne _) _) = Cp'.head := by
          apply Option.some_inj.mp
          rw [← List.head?_eq_some_head, List.append_assoc,
            List.head?_append_of_ne_nil _ hpref_ne,
            List.head?_eq_some_head hpref_ne, hpref_hd]
        have htl : (pref ++ (cj :: mid) ++ (cj :: rest)).tail =
            pref.tail ++ (cj :: mid) ++ (cj :: rest) := by
          conv_lhs => rw [← List.cons_head_tail hpref_ne, List.cons_append,
            List.cons_append, List.tail_cons]
        have hCp'_tl : Cp'.verts.tail = pref.tail ++ (cj :: rest) := by
          conv_lhs => rw [hCp'_eq, ← List.cons_head_tail hpref_ne, List.cons_append,
            List.tail_cons]
        rw [hhd]
        rw [htl, List.mem_append, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact Cp'.head_lt_tail x (hCp'_tl ▸ List.mem_append_left _ hx)
        · exact hCp'_lt_D.trans_le (D.head_le_of_mem x (List.mem_rotate.mp (hrot_eq ▸ hx)))
        · exact Cp'.head_lt_tail x (hCp'_tl ▸ List.mem_append_right _ hx) }
  have hCp_hd : Cp.head = Cp'.head :=
    (clow_head_of_append Cp hpref_ne (List.append_assoc pref (cj :: mid) (cj :: rest))).symm.trans
      hpref_hd
  let prefClows := C.1.clows.take p.val
  let A : ClowSeq n :=
    { clows := prefClows ++ Cp :: (leftTail ++ rightTail)
      heads_strictMono := by
        have hsub : List.Sublist (leftTail ++ rightTail) tailClows := by
          rw [htail_eq]
          exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self D rightTail)
        have hsub_all : List.Sublist
            ((prefClows ++ Cp :: (leftTail ++ rightTail)).map Clow.head)
            ((prefClows ++ Cp' :: tailClows).map Clow.head) := by
          rw [List.map_append, List.map_append, List.map_cons, List.map_cons, hCp_hd]
          exact List.Sublist.append (List.Sublist.refl _) (List.cons_sublist_cons.mpr (hsub.map _))
        have hpw_orig := C.1.heads_strictMono
        rw [hC_split] at hpw_orig
        exact hpw_orig.sublist hsub_all }
  have hperm_nodup :
      (mid ++ cj :: rest ++ ((leftTail ++ rightTail).map Clow.verts).flatten).Perm
        (rest ++ (tailClows.map Clow.verts).flatten) := by
    have h1 : (tailClows.map Clow.verts).flatten.Perm
        (D.verts ++ ((leftTail ++ rightTail).map Clow.verts).flatten) := by
      rw [htail_eq]; exact perm_flatten_insert D leftTail rightTail
    have h2 : D.verts.Perm (cj :: mid) := hrot_eq ▸ (List.rotate_perm D.verts _).symm
    have h3 : (rest ++ ((cj :: mid) ++ ((leftTail ++ rightTail).map Clow.verts).flatten)).Perm
        (mid ++ cj :: rest ++ ((leftTail ++ rightTail).map Clow.verts).flatten) := by
      rw [← List.append_assoc]
      refine (List.perm_append_comm.append .rfl).trans ?_
      have hm' : (cj :: (mid ++ rest)).Perm (mid ++ cj :: rest) := List.perm_middle.symm
      simpa [List.append_assoc] using hm'.append .rfl
    exact ((List.Perm.refl rest |>.append (h1.trans (h2.append .rfl))).trans h3).symm
  exact ⟨A,
    { prefClows := prefClows
      leftTail := leftTail
      rightTail := rightTail
      pref := pref
      mid := mid
      rest := rest
      cj := cj
      Cp := Cp
      Cp' := Cp'
      D := D
      pref_ne_nil := hpref_ne
      hnodup_cyc := hnodup_cyc
      hD_eq := hD_eq
      hCp := rfl
      hCp' := hCp'_eq
      hA := rfl
      hB := hC_split.trans (by rw [htail_eq])
      hnodup_right := hperm_nodup.nodup_iff.mpr
        (by simpa [rest, Cp', p, ClowSeq.suffixVerts, tailClows] using hnodup_right_all) }⟩

/-- Right-to-left first-repeat involution on non-nodup clow sequences: splits the extracted cycle
out of the defected clow in Case A (`IsMerged`) and splices the matching cycle back in before
`defectPosIdx` in Case B (`IsSplit`). -/
def mvInvolution {n : ℕ} (C : NonNodupClowSeq n) : NonNodupClowSeq n :=
  if hM : IsMerged C then
    let step := mergedStep C hM
    ⟨step.1, step.2.props.2.1⟩
  else
    let step := splitStep C hM
    ⟨step.1, step.2.props.1⟩

private theorem exists_mergedSplitData_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    (IsMerged C ∧ Nonempty (MergedSplitData n C.1 (mvInvolution C).1)) ∨
      (¬ IsMerged C ∧ Nonempty (MergedSplitData n (mvInvolution C).1 C.1)) := by
  by_cases hM : IsMerged C
  · left; refine ⟨hM, ?_⟩; simp only [mvInvolution, hM, ↓reduceDIte]; exact ⟨(mergedStep C hM).2⟩
  · right; refine ⟨hM, ?_⟩; simp only [mvInvolution, hM, ↓reduceDIte]; exact ⟨(splitStep C hM).2⟩

/-- `mvInvolution` toggles `IsMerged`. -/
@[simp]
theorem isMerged_mvInvolution_iff {n : ℕ} (C : NonNodupClowSeq n) :
    IsMerged (mvInvolution C) ↔ ¬ IsMerged C := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨hM, ⟨M⟩⟩ | ⟨hS, ⟨M⟩⟩
  · simp [hM, (M.props.2.2 C.2 (mvInvolution C).2).2.2.2.2.2]
  · simp [hS, (M.props.2.2 (mvInvolution C).2 C.2).2.2.2.2.1]

/-- `mvInvolution` has no fixed points. -/
theorem mvInvolution_ne_self {n : ℕ} (C : NonNodupClowSeq n) : mvInvolution C ≠ C := by
  intro heq
  have h := isMerged_mvInvolution_iff C
  rw [heq] at h
  exact not_iff_self h.symm

private theorem mergedStep_of_data {n : ℕ} {A B : ClowSeq n} (M : MergedSplitData n A B)
    (hA_nn : ¬ A.lambdaWord.Nodup) (hM : IsMerged ⟨A, hA_nn⟩) :
    (mergedStep ⟨A, hA_nn⟩ hM).1 = B := by
  obtain ⟨hpA, _, hjA, _, _, _⟩ := M.props.2.2 hA_nn M.props.2.1
  let CA : NonNodupClowSeq n := ⟨A, hA_nn⟩
  have hgetA : A.clows[defectClowIdx CA] = M.Cp := by
    change A.clows[(defectClowIdx CA).val] = M.Cp; simp [CA, hpA, M.hA]
  have hCp_cons : M.Cp.verts = M.pref ++ M.cj :: (M.mid ++ M.cj :: M.rest) := by
    simp [M.hCp, List.append_assoc]
  have hpref_eq : (A.clows[defectClowIdx CA]).verts.take (defectPosIdx CA).val = M.pref := by
    simp [hgetA, CA, hjA, hCp_cons]
  have hcj_eq : (A.clows[defectClowIdx CA]).verts[defectPosIdx CA] = M.cj := by
    change (A.clows[defectClowIdx CA]).verts[(defectPosIdx CA).val] = M.cj
    simp [hgetA, CA, hjA, hCp_cons]
  have hrp_eq : (A.clows[defectClowIdx CA]).verts.drop ((defectPosIdx CA).val + 1) =
      M.mid ++ M.cj :: M.rest := by
    rw [show (defectPosIdx CA).val = M.pref.length from hjA, hgetA, hCp_cons, drop_length_cons]
  have hcj_not_mid : M.cj ∉ M.mid := (List.nodup_cons.mp M.hnodup_cyc).1
  have hsp_eq : splitFirstOcc ((A.clows[defectClowIdx CA]).verts[defectPosIdx CA])
      ((A.clows[defectClowIdx CA]).verts.drop ((defectPosIdx CA).val + 1)) hM =
      (M.mid, M.rest) := by
    have haux : ∀ (e : Fin n) (l : List (Fin n)) (_ : e = M.cj) (_ : l = M.mid ++ M.cj :: M.rest)
        (hm : e ∈ l), splitFirstOcc e l hm = (M.mid, M.rest) := by
      rintro _ _ rfl rfl _; exact splitFirstOcc_eq_of_append M.cj M.mid M.rest hcj_not_mid
    exact haux _ _ hcj_eq hrp_eq hM
  have htake_eq : A.clows.take (defectClowIdx CA).val = M.prefClows := by simp [CA, hpA, M.hA]
  have hdrop_eq : A.clows.drop ((defectClowIdx CA).val + 1) = M.leftTail ++ M.rightTail := by
    rw [show (defectClowIdx CA).val = M.prefClows.length from hpA, M.hA, drop_length_cons]
  have hpw_B := B.heads_strictMono
  rw [M.hB, List.map_append, List.map_cons, List.pairwise_append] at hpw_B
  have hpw_ldr := (List.pairwise_cons.mp hpw_B.2.1).2
  rw [List.map_append, List.map_cons, List.pairwise_append] at hpw_ldr
  have hl_lt : ∀ Q ∈ M.leftTail, Q.head < M.D.head := fun Q hQ ↦
    hpw_ldr.2.2 Q.head (List.mem_map_of_mem hQ) M.D.head List.mem_cons_self
  have hr_lt : ∀ Q ∈ M.rightTail, M.D.head < Q.head := fun Q hQ ↦
    (List.pairwise_cons.mp hpw_ldr.2.1).1 Q.head (List.mem_map_of_mem hQ)
  have hCp'_this : (mergedStep CA hM).2.Cp' = M.Cp' := by
    ext1
    change (A.clows[defectClowIdx CA]).verts.take (defectPosIdx CA).val ++
      ((A.clows[defectClowIdx CA]).verts[defectPosIdx CA] :: (splitFirstOcc _ _ hM).2) =
      M.Cp'.verts
    rw [hpref_eq, hsp_eq, hcj_eq, M.hCp']
  have hD_this : (mergedStep CA hM).2.D = M.D := by
    ext1
    have hverts : ∀ (c : Fin n) (m : List (Fin n)) (hnd : (c :: m).Nodup)
        (_ : c = M.cj) (_ : m = M.mid),
        (Clow.ofNodupList (c :: m) (List.cons_ne_nil c m) hnd).verts = M.D.verts := by
      rintro _ _ _ rfl rfl; rw [M.hD_eq]
    exact hverts _ _ _ hcj_eq (congr_arg Prod.fst hsp_eq)
  have hins_eq : splitInsertByHead (mergedStep CA hM).2.D
      (A.clows.drop ((defectClowIdx CA).val + 1)) = (M.leftTail, M.rightTail) := by
    rw [hD_this, hdrop_eq]
    exact splitInsertByHead_eq_of_append M.D M.leftTail M.rightTail hl_lt hr_lt
  ext1
  have hB_step := (mergedStep CA hM).2.hB
  have hpf_eq : (mergedStep CA hM).2.prefClows = M.prefClows := htake_eq
  have hl_eq : (mergedStep CA hM).2.leftTail = M.leftTail := congr_arg Prod.fst hins_eq
  have hr_eq : (mergedStep CA hM).2.rightTail = M.rightTail := congr_arg Prod.snd hins_eq
  change (mergedStep CA hM).1.clows = B.clows
  rw [hB_step, hpf_eq, hCp'_this, hl_eq, hD_this, hr_eq, M.hB]

private theorem splitStep_of_data {n : ℕ} {A B : ClowSeq n} (M : MergedSplitData n A B)
    (hB_nn : ¬ B.lambdaWord.Nodup) (hS : ¬ IsMerged ⟨B, hB_nn⟩) :
    (splitStep ⟨B, hB_nn⟩ hS).1 = A := by
  obtain ⟨_, hpB, _, hjB, _, _⟩ := M.props.2.2 M.props.1 hB_nn
  let CB : NonNodupClowSeq n := ⟨B, hB_nn⟩
  have hgetB : B.clows[defectClowIdx CB] = M.Cp' := by
    change B.clows[(defectClowIdx CB).val] = M.Cp'; simp [CB, hpB, M.hB]
  have hpref_eq : (B.clows[defectClowIdx CB]).verts.take (defectPosIdx CB).val = M.pref := by
    simp [hgetB, CB, hjB, M.hCp']
  have hcj_eq : (B.clows[defectClowIdx CB]).verts[defectPosIdx CB] = M.cj := by
    change (B.clows[defectClowIdx CB]).verts[(defectPosIdx CB).val] = M.cj
    simp [hgetB, CB, hjB, M.hCp']
  have hrest_eq : (B.clows[defectClowIdx CB]).verts.drop ((defectPosIdx CB).val + 1) = M.rest := by
    rw [show (defectPosIdx CB).val = M.pref.length from hjB, hgetB, M.hCp', drop_length_cons]
  have htake_eq : B.clows.take (defectClowIdx CB).val = M.prefClows := by simp [CB, hpB, M.hB]
  have hdrop_eq : B.clows.drop ((defectClowIdx CB).val + 1) =
      M.leftTail ++ M.D :: M.rightTail := by
    rw [show (defectClowIdx CB).val = M.prefClows.length from hpB, M.hB, drop_length_cons]
  have hcj_D : M.cj ∈ M.D.verts := by
    rw [M.hD_eq]; exact (Clow.mem_verts_ofNodupList _ _).mpr List.mem_cons_self
  have hcj_not_left : ∀ Q ∈ M.leftTail, M.cj ∉ Q.verts := by
    intro Q hQ hmem
    have hnd := M.hnodup_right
    rw [List.append_assoc, List.nodup_append, List.cons_append, List.nodup_cons] at hnd
    exact hnd.2.1.1 (List.mem_append_right _
      (List.mem_flatten.mpr ⟨Q.verts, List.mem_map_of_mem (List.mem_append_left _ hQ), hmem⟩))
  have hsv_aux : ∀ (e : Fin n) (ts : List (Clow n)) (he_eq : e = M.cj)
      (_ : ts = M.leftTail ++ M.D :: M.rightTail) (hmem : e ∈ (ts.map Clow.verts).flatten),
      splitAtVert e ts hmem = (M.leftTail, ⟨M.D, he_eq ▸ hcj_D⟩, M.rightTail) := by
    rintro _ _ rfl rfl hmem
    exact splitAtVert_eq_of_append M.cj M.leftTail M.rightTail M.D hcj_D hcj_not_left hmem
  have hsv_this := hsv_aux _ _ hcj_eq hdrop_eq
    ((List.mem_append.mp ((eq_defectPosIdx_iff CB (defectPosIdx CB)).mp rfl).1).resolve_left hS)
  have hl_eq : (splitStep CB hS).2.leftTail = M.leftTail := congr_arg Prod.fst hsv_this
  have hr_eq : (splitStep CB hS).2.rightTail = M.rightTail :=
    congr_arg (Prod.snd ∘ Prod.snd) hsv_this
  have hD_this : (splitStep CB hS).2.D = M.D :=
    congr_arg (Subtype.val ∘ Prod.fst ∘ Prod.snd) hsv_this
  have hrot_D : M.D.verts.rotate (M.D.verts.idxOf M.cj) = M.cj :: M.mid := by
    rw [M.hD_eq]; exact Clow.rotate_idxOf_head_ofNodupList M.cj M.mid M.hnodup_cyc
  have hCp_this : (splitStep CB hS).2.Cp = M.Cp := by
    ext1
    change (B.clows[defectClowIdx CB]).verts.take (defectPosIdx CB).val ++
      ((B.clows[defectClowIdx CB]).verts[defectPosIdx CB] ::
        (((splitStep CB hS).2.D).verts.rotate (((splitStep CB hS).2.D).verts.idxOf
          ((B.clows[defectClowIdx CB]).verts[defectPosIdx CB]))).tail) ++
      ((B.clows[defectClowIdx CB]).verts[defectPosIdx CB] ::
        (B.clows[defectClowIdx CB]).verts.drop ((defectPosIdx CB).val + 1)) = M.Cp.verts
    rw [hpref_eq, hcj_eq, hD_this, hrot_D, List.tail_cons, hrest_eq, M.hCp]
  ext1
  have hA_step := (splitStep CB hS).2.hA
  change (splitStep CB hS).1.clows = A.clows
  rw [hA_step, M.hA]
  have hpf_eq : (splitStep CB hS).2.prefClows = M.prefClows := htake_eq
  rw [hpf_eq, hCp_this, hl_eq, hr_eq]

/-- `mvInvolution` is an involution (`mvInvolution (mvInvolution C) = C`). -/
theorem mvInvolution_involutive {n : ℕ} : Function.Involutive (@mvInvolution n) := by
  intro C
  ext1
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · conv_lhs => rw [mvInvolution]
    split_ifs with h
    · exact absurd h ((M.props.2.2 C.2 (mvInvolution C).2).2.2.2.2.2)
    · exact splitStep_of_data M (mvInvolution C).2 h
  · conv_lhs => rw [mvInvolution]
    split_ifs with h
    · exact mergedStep_of_data M (mvInvolution C).2 h
    · exact absurd ((M.props.2.2 (mvInvolution C).2 C.2).2.2.2.2.1) h

@[simp]
theorem mvInvolution_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    mvInvolution (mvInvolution C) = C :=
  mvInvolution_involutive C

private theorem MergedSplitData.lambdaWord_perm {n : ℕ} {A B : ClowSeq n}
    (M : MergedSplitData n A B) : B.lambdaWord.Perm A.lambdaWord := by
  have hl_eq : (@Clow.lambdaWord n) = Clow.verts := funext Clow.lambdaWord_def
  simp only [ClowSeq.lambdaWord_def, hl_eq, M.hA, M.hB]
  rw [List.map_append (l₁ := M.prefClows), List.map_append (l₁ := M.prefClows),
    List.map_cons, List.map_cons, List.flatten_append, List.flatten_append,
    List.flatten_cons, List.flatten_cons]
  refine List.Perm.append .rfl ?_
  have h1 : (M.Cp'.verts ++ ((M.leftTail ++ M.D :: M.rightTail).map Clow.verts).flatten).Perm
      (M.Cp'.verts ++ (M.D.verts ++ ((M.leftTail ++ M.rightTail).map Clow.verts).flatten)) :=
    List.Perm.append .rfl (perm_flatten_insert M.D M.leftTail M.rightTail)
  have hD_perm : M.D.verts.Perm (M.cj :: M.mid) := by
    rw [M.hD_eq]; exact (Clow.isRotated_verts_ofNodupList _ _ _).symm.perm
  refine h1.trans ((List.Perm.append .rfl (hD_perm.append .rfl)).trans ?_)
  rw [← List.append_assoc, M.hCp', M.hCp]
  refine List.Perm.append ?_ .rfl
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append .rfl List.perm_append_comm

/-- `mvInvolution` preserves the multiset of vertices (`lambdaWord` up to `List.Perm`). -/
theorem lambdaWord_perm_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    (mvInvolution C).1.lambdaWord.Perm C.1.lambdaWord := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · exact M.lambdaWord_perm
  · exact M.lambdaWord_perm.symm

/-- `mvInvolution` preserves `totalLen`. -/
@[simp]
theorem totalLen_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    (mvInvolution C).1.totalLen = C.1.totalLen := by
  rw [← ClowSeq.length_lambdaWord, ← ClowSeq.length_lambdaWord]
  exact (lambdaWord_perm_mvInvolution C).length_eq

/-- Restriction of `mvInvolution` to a fixed-point-free involution equivalence on
`DefectedClowSeq n` ($\mathcal{C}_n^{\circ}$). -/
def mvInvolutionN (n : ℕ) : DefectedClowSeq n ≃ DefectedClowSeq n where
  toFun C :=
    let C' := mvInvolution ⟨C.1.1, C.2⟩
    ⟨⟨C'.1, (totalLen_mvInvolution ⟨C.1.1, C.2⟩).trans C.1.2⟩, C'.2⟩
  invFun C :=
    let C' := mvInvolution ⟨C.1.1, C.2⟩
    ⟨⟨C'.1, (totalLen_mvInvolution ⟨C.1.1, C.2⟩).trans C.1.2⟩, C'.2⟩
  left_inv C := by
    ext1; ext1; dsimp only; exact congr_arg Subtype.val (mvInvolution_involutive ⟨C.1.1, C.2⟩)
  right_inv C := by
    ext1; ext1; dsimp only; exact congr_arg Subtype.val (mvInvolution_involutive ⟨C.1.1, C.2⟩)

@[simp]
theorem coe_mvInvolutionN {n : ℕ} (C : DefectedClowSeq n) :
    (mvInvolutionN n C).1.1 = (mvInvolution ⟨C.1.1, C.2⟩).1 := by rfl

private theorem MergedSplitData.numClows_eq {n : ℕ} {A B : ClowSeq n}
    (M : MergedSplitData n A B) : B.numClows = A.numClows + 1 := by
  simp [ClowSeq.numClows_def, M.hA, M.hB]; omega

/-- In Case A (`IsMerged`), `mvInvolution` increases the number of clows by `1`. -/
theorem numClows_mvInvolution_of_isMerged {n : ℕ} {C : NonNodupClowSeq n} (hM : IsMerged C) :
    (mvInvolution C).1.numClows = C.1.numClows + 1 := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨hS, _⟩
  · exact M.numClows_eq
  · exact absurd hM hS

/-- `mvInvolution` reverses the combinatorial sign of every non-nodup clow sequence. -/
@[simp]
theorem sign_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    (mvInvolution C).1.sign = - C.1.sign := by
  have hsign_pair : ∀ {A B : ClowSeq n}, MergedSplitData n A B → B.sign = - A.sign := by
    intro A B M
    have hL : B.totalLen = A.totalLen := by
      rw [← ClowSeq.length_lambdaWord, ← ClowSeq.length_lambdaWord]
      exact M.lambdaWord_perm.length_eq
    have hk : B.numClows = A.numClows + 1 := M.numClows_eq
    have hle : B.numClows ≤ B.totalLen := B.numClows_le_totalLen
    have hexp : A.totalLen - A.numClows = (B.totalLen - B.numClows) + 1 := by omega
    rw [ClowSeq.sign_def, ClowSeq.sign_def, hexp, pow_succ, mul_neg_one, neg_neg]
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · exact hsign_pair M
  · rw [hsign_pair M, neg_neg]

private theorem arcs_split_merged {n : ℕ} {A B : ClowSeq n} (M : MergedSplitData n A B) :
    AdjRowNeqSwap A.arcs B.arcs := by
  let h := M.pref.head M.pref_ne_nil
  have hCp_hd : M.Cp.head = h :=
    (clow_head_of_append M.Cp M.pref_ne_nil (by rw [M.hCp, List.append_assoc])).symm
  have hCp'_hd : M.Cp'.head = h :=
    (clow_head_of_append M.Cp' M.pref_ne_nil M.hCp').symm
  let arcsPref := List.zip M.pref (M.pref.tail ++ [M.cj])
  let arcsCyc := List.zip (M.cj :: M.mid) (M.mid ++ [M.cj])
  let arcsRest := List.zip (M.cj :: M.rest) (M.rest ++ [h])
  have hpos_pref : 0 < M.pref.length := List.length_pos_of_ne_nil M.pref_ne_nil
  have hlen_pref : M.pref.length = (M.pref.tail ++ [M.cj]).length := by simp; omega
  have hCp_arcs : M.Cp.arcs = arcsPref ++ arcsCyc ++ arcsRest := by
    rw [Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, hCp_hd, M.hCp]
    have htl : (M.pref ++ (M.cj :: M.mid) ++ (M.cj :: M.rest)).tail ++ [h] =
        (M.pref.tail ++ [M.cj]) ++ (M.mid ++ [M.cj]) ++ (M.rest ++ [h]) := by
      rw [List.append_assoc M.pref, tail_append_of_ne_nil M.pref_ne_nil]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hlen_pc : (M.pref ++ (M.cj :: M.mid)).length =
        ((M.pref.tail ++ [M.cj]) ++ (M.mid ++ [M.cj])).length := by simp; omega
    rw [htl, List.zip_append hlen_pc, List.zip_append hlen_pref]
  have hCp'_arcs : M.Cp'.arcs = arcsPref ++ arcsRest := by
    rw [Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, hCp'_hd, M.hCp']
    have htl : (M.pref ++ (M.cj :: M.rest)).tail ++ [h] =
        (M.pref.tail ++ [M.cj]) ++ (M.rest ++ [h]) := by
      rw [tail_append_of_ne_nil M.pref_ne_nil]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [htl, List.zip_append hlen_pref]
  obtain ⟨r, hr⟩ := Clow.exists_rotate_eq_verts_ofNodupList (M.cj :: M.mid)
    (List.cons_ne_nil _ _) M.hnodup_cyc
  have hD_arcs : M.D.arcs = arcsCyc.rotate r := by
    have h1 : arcsCyc = List.zip (M.cj :: M.mid) ((M.cj :: M.mid).rotate 1) := by simp [arcsCyc]
    rw [h1, List.zip, List.zipWith_rotate_distrib _ _ _ r (by simp), ← List.zip,
      List.rotate_rotate, Nat.add_comm 1 r, ← List.rotate_rotate, M.hD_eq,
      Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_eq_rotate_one, ← hr]
  let preArcs := (M.prefClows.map Clow.arcs).flatten ++ arcsPref
  let midMove := arcsRest ++ (M.leftTail.map Clow.arcs).flatten
  let postArcs := (M.rightTail.map Clow.arcs).flatten
  have hA_arcs : A.arcs = preArcs ++ arcsCyc ++ midMove ++ postArcs := by
    simp [ClowSeq.arcs_def, M.hA, hCp_arcs, preArcs, midMove, postArcs, List.append_assoc]
  have hB_arcs : B.arcs = preArcs ++ midMove ++ M.D.arcs ++ postArcs := by
    simp [ClowSeq.arcs_def, M.hB, hCp'_arcs, preArcs, midMove, postArcs, List.append_assoc]
  have hcyc_snd : ∀ x ∈ arcsCyc, x.2 ∈ M.cj :: M.mid := by
    intro x hx
    have hsnd : x.2 ∈ arcsCyc.map Prod.snd := List.mem_map_of_mem hx
    rw [List.map_snd_zip (by simp)] at hsnd
    simpa [or_comm] using hsnd
  have hdisj1 : ∀ x ∈ arcsCyc, ∀ y ∈ midMove, x.2 ≠ y.2 := by
    intro x hx y hy hEq
    have hx_mem : x.2 ∈ M.cj :: M.mid := hcyc_snd x hx
    rcases List.mem_append.mp hy with hy_rest | hy_left
    · have hy_snd : y.2 ∈ M.rest ++ [h] := by
        have := List.mem_map_of_mem (f := Prod.snd) hy_rest
        rwa [List.map_snd_zip (by simp)] at this
      rcases List.mem_append.mp hy_snd with hy_r | hy_h
      · have hnd := M.hnodup_right
        rw [List.append_assoc, List.nodup_append] at hnd
        rcases List.mem_cons.mp hx_mem with hx_cj | hx_mid
        · rw [List.cons_append, List.nodup_cons] at hnd
          have hcj_r : M.cj ∈ M.rest := by rwa [← hx_cj, hEq]
          exact hnd.2.1.1 (List.mem_append_left _ hcj_r)
        · exact hnd.2.2 _ hx_mid _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (hEq ▸ hy_r))) rfl
      · rw [List.mem_singleton] at hy_h
        have hCp_tl : M.Cp.verts.tail = M.pref.tail ++ (M.cj :: M.mid) ++ (M.cj :: M.rest) := by
          rw [M.hCp, List.append_assoc M.pref, tail_append_of_ne_nil M.pref_ne_nil,
            ← List.append_assoc]
        have hlt : h < x.2 := hCp_hd ▸ M.Cp.head_lt_tail x.2
          (hCp_tl ▸ List.mem_append_left _ (List.mem_append_right _ hx_mem))
        exact hlt.ne (hy_h ▸ hEq.symm)
    · obtain ⟨w, hw, hyw⟩ := List.mem_flatten.mp hy_left
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hw
      have hy_Q : y.2 ∈ Q.verts :=
        Q.muWord_perm_lambdaWord.subset (Q.map_snd_arcs ▸ List.mem_map_of_mem hyw)
      have hy_suf : y.2 ∈ ((M.leftTail ++ M.rightTail).map Clow.verts).flatten :=
        List.mem_flatten.mpr ⟨Q.verts, List.mem_map_of_mem (List.mem_append_left _ hQ), hy_Q⟩
      have hx_rp : x.2 ∈ M.mid ++ M.cj :: M.rest := by
        rcases List.mem_cons.mp hx_mem with h' | hxm
        · rw [h']; simp
        · exact List.mem_append_left _ hxm
      exact (List.nodup_append.mp M.hnodup_right).2.2 _ hx_rp _ (hEq ▸ hy_suf) rfl
  have hstep1 := adjRowNeqSwap_append_comm preArcs postArcs arcsCyc midMove hdisj1
  let k := r % arcsCyc.length
  let u := arcsCyc.take k
  let v := arcsCyc.drop k
  have huv : arcsCyc = u ++ v := (List.take_append_drop k arcsCyc).symm
  have hnd_cyc_snd : (arcsCyc.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (by simp)]
    exact (List.perm_append_singleton M.cj M.mid).nodup_iff.mpr M.hnodup_cyc
  have hdisj2 : ∀ x ∈ u, ∀ y ∈ v, x.2 ≠ y.2 := by
    rw [huv, List.map_append, List.nodup_append] at hnd_cyc_snd
    exact fun x hx y hy hEq ↦
      hnd_cyc_snd.2.2 x.2 (List.mem_map_of_mem hx) y.2 (List.mem_map_of_mem hy) hEq
  have hstep2 := adjRowNeqSwap_append_comm (preArcs ++ midMove) postArcs u v hdisj2
  rw [List.append_assoc (preArcs ++ midMove) u v, ← huv] at hstep2
  rw [hA_arcs, hB_arcs, hD_arcs, List.rotate_eq_drop_append_take_mod]
  simpa only [u, v, k, List.append_assoc] using hstep1.trans hstep2

/-- For every non-nodup clow sequence `C`, `(mvInvolution C).1.arcs` is obtained from `C.1.arcs`
by a sequence of adjacent swaps of directed arcs with distinct second coordinates. -/
theorem adjRowNeqSwap_arcs_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    AdjRowNeqSwap C.1.arcs (mvInvolution C).1.arcs := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · exact arcs_split_merged M
  · exact (arcs_split_merged M).symm

/-! ### Orbit-invariant clow types 1, 2, and 3 -/

/-- Three-way classification of defected clow orbits. -/
inductive ClowType
  /-- Head $h$ of the defected clow is followed by at least one vertex before $e'$ (`j > 1`). -/
  | type1
  /-- $e'$ immediately follows $h$ (`j = 1`) and at least one clow precedes the defected clow
  (`p > 0`). -/
  | type2
  /-- $e'$ immediately follows $h$ (`j = 1`) in the very first clow (`p = 0`). -/
  | type3
  deriving DecidableEq

/-- Finite type instance for `ClowType`. -/
instance instFintypeClowType : Fintype ClowType where
  elems := {.type1, .type2, .type3}
  complete x := by cases x <;> simp

/-- Prefix of clows strictly preceding the defected clow `defectClowIdx C`. -/
@[expose]
def prefixClows {n : ℕ} (C : NonNodupClowSeq n) : List (Clow n) :=
  C.1.clows.take (defectClowIdx C).val

/-- Prefix `[h, t_1, ..., t_k, e']` of length `j + 1 ≥ 2` of the defected clow up to and including
`defectPosIdx C`. -/
@[expose]
def defectBlockPrefix {n : ℕ} (C : NonNodupClowSeq n) : List (Fin n) :=
  (C.1.clows[defectClowIdx C]).verts.take ((defectPosIdx C).val + 1)

/-- Type of a non-nodup clow sequence (and its `mvInvolution` orbit). -/
@[expose]
def clowType {n : ℕ} (C : NonNodupClowSeq n) : ClowType :=
  if 1 < (defectPosIdx C).val then .type1
  else if 0 < (defectClowIdx C).val then .type2
  else .type3

/-- `defectClowIdx` value is invariant under `mvInvolution`. -/
@[simp]
theorem val_defectClowIdx_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    (defectClowIdx (mvInvolution C)).val = (defectClowIdx C).val := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · obtain ⟨hpA, hpB, _⟩ := M.props.2.2 C.2 (mvInvolution C).2; exact hpB.trans hpA.symm
  · obtain ⟨hpA, hpB, _⟩ := M.props.2.2 (mvInvolution C).2 C.2; exact hpA.trans hpB.symm

/-- `defectPosIdx` value is invariant under `mvInvolution`. -/
@[simp]
theorem val_defectPosIdx_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    (defectPosIdx (mvInvolution C)).val = (defectPosIdx C).val := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · obtain ⟨_, _, hjA, hjB, _⟩ := M.props.2.2 C.2 (mvInvolution C).2; exact hjB.trans hjA.symm
  · obtain ⟨_, _, hjA, hjB, _⟩ := M.props.2.2 (mvInvolution C).2 C.2; exact hjA.trans hjB.symm

/-- `clowType` is invariant across each `{C, mvInvolution C}` orbit. -/
@[simp]
theorem clowType_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    clowType (mvInvolution C) = clowType C := by
  simp [clowType]

/-- `prefixClows` is invariant across each `{C, mvInvolution C}` orbit. -/
@[simp]
theorem prefixClows_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    prefixClows (mvInvolution C) = prefixClows C := by
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · obtain ⟨hpA, hpB, _⟩ := M.props.2.2 C.2 (mvInvolution C).2
    simp [prefixClows, hpA, hpB, M.hA, M.hB]
  · obtain ⟨hpA, hpB, _⟩ := M.props.2.2 (mvInvolution C).2 C.2
    simp [prefixClows, hpA, hpB, M.hA, M.hB]

/-- `defectBlockPrefix` is invariant across each `{C, mvInvolution C}` orbit. -/
@[simp]
theorem defectBlockPrefix_mvInvolution {n : ℕ} (C : NonNodupClowSeq n) :
    defectBlockPrefix (mvInvolution C) = defectBlockPrefix C := by
  have hpair : ∀ {A B : ClowSeq n} (M : MergedSplitData n A B)
      (hA : ¬ A.lambdaWord.Nodup) (hB : ¬ B.lambdaWord.Nodup),
      defectBlockPrefix ⟨B, hB⟩ = defectBlockPrefix ⟨A, hA⟩ := by
    intro A B M hA hB
    obtain ⟨hpA, hpB, hjA, hjB, _⟩ := M.props.2.2 hA hB
    have hgetA : A.clows[defectClowIdx ⟨A, hA⟩] = M.Cp := by
      change A.clows[(defectClowIdx ⟨A, hA⟩).val] = M.Cp; simp [hpA, M.hA]
    have hgetB : B.clows[defectClowIdx ⟨B, hB⟩] = M.Cp' := by
      change B.clows[(defectClowIdx ⟨B, hB⟩).val] = M.Cp'; simp [hpB, M.hB]
    have hCp_cons : M.Cp.verts = M.pref ++ M.cj :: (M.mid ++ M.cj :: M.rest) := by
      simp [M.hCp, List.append_assoc]
    simp only [defectBlockPrefix, hgetA, hgetB, hjA, hjB, hCp_cons, M.hCp',
      take_length_succ_cons]
  rcases exists_mergedSplitData_mvInvolution C with ⟨_, ⟨M⟩⟩ | ⟨_, ⟨M⟩⟩
  · exact hpair M C.2 (mvInvolution C).2
  · exact (hpair M (mvInvolution C).2 C.2).symm

/-- Unique-repeat structure of type-`3` non-nodup clow sequences: when `clowType C = .type3`,
`C.1.lambdaWord` has the form `h :: e' :: rest` with `defectBlockPrefix C = [h, e']`, `h < e'`,
`∀ x ∈ rest, h < x`, `rest.Nodup`, and `e' ∈ rest` (so `e'` is the unique repeated vertex). -/
theorem type3_unique_repeat {n : ℕ} (C : NonNodupClowSeq n) (ht : clowType C = .type3) :
    ∃ (h e' : Fin n) (rest : List (Fin n)),
      C.1.lambdaWord = h :: e' :: rest ∧
        defectBlockPrefix C = [h, e'] ∧
        h < e' ∧
        (∀ x ∈ rest, h < x) ∧
        rest.Nodup ∧
        e' ∈ rest := by
  have hj_pos : 0 < (defectPosIdx C).val := defectPosIdx_pos C
  have hj_not_gt : ¬ 1 < (defectPosIdx C).val := fun hgt ↦ by simp [clowType, hgt] at ht
  have hj1 : (defectPosIdx C).val = 1 := by omega
  have hp_not_pos : ¬ 0 < (defectClowIdx C).val := fun hp ↦ by
    simp [clowType, hj_not_gt, hp] at ht
  have hp0 : (defectClowIdx C).val = 0 := by omega
  let C0 : Clow n := C.1.clows[0]'(C.clows_length_pos)
  have hC0_def : C.1.clows[defectClowIdx C] = C0 := by
    change C.1.clows[(defectClowIdx C).val] = C0
    simp only [hp0, C0]
  have hlen2 : 2 ≤ C0.verts.length := by
    have hj_lt : (defectPosIdx C).val < (C.1.clows[defectClowIdx C]).verts.length :=
      (defectPosIdx C).isLt
    rw [hj1, hC0_def] at hj_lt; omega
  let h := C0.verts[0]'(by omega)
  let e' := C0.verts[1]'(by omega)
  let r0 := C0.verts.drop 2
  have hC0_eq : C0.verts = h :: e' :: r0 := by
    have h0 := List.drop_eq_getElem_cons (l := C0.verts) (i := 0) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := C0.verts) (i := 1) (by omega)
    simpa [h, e', r0] using h0.trans (congr_arg (h :: ·) h1)
  have hh_hd : h = C0.head := C0.verts_getElem_zero
  let after := ClowSeq.suffixVerts C.1.clows 1
  let rest := r0 ++ after
  have hlam : C.1.lambdaWord = h :: e' :: rest := by
    calc C.1.lambdaWord = ClowSeq.suffixVerts C.1.clows 0 := rfl
      _ = C0.verts ++ after := suffixVerts_eq_cons_append C.1.clows C.clows_length_pos
      _ = h :: e' :: rest := by simp [hC0_eq, rest]
  have hblk : defectBlockPrefix C = [h, e'] := by
    rw [defectBlockPrefix, hj1, hC0_def, hC0_eq]; rfl
  have hlt_e' : h < e' := hh_hd ▸ C0.head_lt_tail e' (by simp [hC0_eq])
  have hlt_rest : ∀ x ∈ rest, h < x := by
    intro x hx
    rw [hh_hd]
    rcases List.mem_append.mp hx with hxr0 | hxafter
    · exact C0.head_lt_tail x (by simp [hC0_eq, hxr0])
    · exact head_lt_of_mem_suffixVerts_succ C.1 C.clows_length_pos hxafter
  obtain ⟨he'_mem, hrest_nd⟩ := (eq_defectPosIdx_iff C (defectPosIdx C)).mp rfl
  have he'_eq : (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] = e' := by
    change (C.1.clows[defectClowIdx C]).verts[(defectPosIdx C).val] = e'
    simp [hj1, hC0_def, e']
  rw [he'_eq, hj1, hp0, hC0_def] at he'_mem
  rw [hj1, hp0, hC0_def] at hrest_nd
  exact ⟨h, e', rest, hlam, hblk, hlt_e', hlt_rest, hrest_nd, he'_mem⟩

/-! ### Order-embedding functoriality on `NonNodupClowSeq` -/

/-- Pushforward of a non-nodup clow sequence along `ι : Fin m ↪o Fin n`. -/
@[expose]
def NonNodupClowSeq.mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    NonNodupClowSeq n :=
  ⟨C.1.mapOrderEmb ι, (C.1.nodup_lambdaWord_mapOrderEmb ι).not.mpr C.2⟩

@[simp]
theorem NonNodupClowSeq.coe_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    (C.mapOrderEmb ι).1 = C.1.mapOrderEmb ι := rfl

private theorem suffixVerts_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (clows : List (Clow m))
    (p : ℕ) :
    ClowSeq.suffixVerts (clows.map (Clow.mapOrderEmb ι)) p =
      (ClowSeq.suffixVerts clows p).map ι := by
  simp [ClowSeq.suffixVerts, ← List.map_drop, List.map_flatten, List.map_map, Function.comp_def]

/-- `NonNodupClowSeq.mapOrderEmb` preserves `(defectClowIdx _).val`. -/
@[simp]
theorem val_defectClowIdx_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    (defectClowIdx (C.mapOrderEmb ι)).val = (defectClowIdx C).val := by
  let p := defectClowIdx C
  have hp_lt : p.val < (C.mapOrderEmb ι).1.clows.length := by simp [p.isLt]
  suffices defectClowIdx (C.mapOrderEmb ι) = ⟨p.val, hp_lt⟩ from congr_arg Fin.val this
  rw [eq_defectClowIdx_iff]
  simp only [NonNodupClowSeq.coe_mapOrderEmb, ClowSeq.clows_mapOrderEmb, suffixVerts_mapOrderEmb,
    List.nodup_map_iff ι.injective]
  exact ⟨not_nodup_suffixVerts_defectClowIdx C, nodup_suffixVerts_defectClowIdx_succ C⟩

private theorem getElem_defectClowIdx_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n)
    (C : NonNodupClowSeq m) :
    (C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)] =
      (C.1.clows[defectClowIdx C]).mapOrderEmb ι := by
  change (C.mapOrderEmb ι).1.clows[(defectClowIdx (C.mapOrderEmb ι)).val] =
    (C.1.clows[(defectClowIdx C).val]).mapOrderEmb ι
  simp [val_defectClowIdx_mapOrderEmb]

/-- `NonNodupClowSeq.mapOrderEmb` preserves `(defectPosIdx _).val`. -/
@[simp]
theorem val_defectPosIdx_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    (defectPosIdx (C.mapOrderEmb ι)).val = (defectPosIdx C).val := by
  let p := defectClowIdx C
  let j := defectPosIdx C
  have hget := getElem_defectClowIdx_mapOrderEmb ι C
  have hj_lt : j.val <
      ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts.length := by
    rw [hget, Clow.verts_mapOrderEmb, List.length_map]; exact j.isLt
  suffices defectPosIdx (C.mapOrderEmb ι) = ⟨j.val, hj_lt⟩ from congr_arg Fin.val this
  rw [eq_defectPosIdx_iff]
  change ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts[j.val] ∈ _ ∧ _
  have helem : ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts[j.val]'hj_lt =
      ι ((C.1.clows[p]).verts[j]) := by
    simp only [hget, Clow.verts_mapOrderEmb, List.getElem_map]; rfl
  have hdrop : ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts.drop
      (j.val + 1) = ((C.1.clows[p]).verts.drop (j.val + 1)).map ι := by
    rw [hget, Clow.verts_mapOrderEmb, ← List.map_drop]
  have hsuf : ClowSeq.suffixVerts (C.mapOrderEmb ι).1.clows
      ((defectClowIdx (C.mapOrderEmb ι)).val + 1) =
      (ClowSeq.suffixVerts C.1.clows (p.val + 1)).map ι := by
    simp [suffixVerts_mapOrderEmb, p]
  rw [helem, hdrop, hsuf, ← List.map_append, List.mem_map_of_injective ι.injective,
    List.nodup_map_iff ι.injective]
  exact (eq_defectPosIdx_iff C j).mp rfl

/-- `NonNodupClowSeq.mapOrderEmb` preserves `IsMerged`. -/
@[simp]
theorem isMerged_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    IsMerged (C.mapOrderEmb ι) ↔ IsMerged C := by
  rw [isMerged_def, isMerged_def]
  have hget := getElem_defectClowIdx_mapOrderEmb ι C
  have helem : ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts[
      defectPosIdx (C.mapOrderEmb ι)] =
      ι ((C.1.clows[defectClowIdx C]).verts[defectPosIdx C]) := by
    change ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts[
      (defectPosIdx (C.mapOrderEmb ι)).val] = _
    simp only [hget, Clow.verts_mapOrderEmb, List.getElem_map, val_defectPosIdx_mapOrderEmb]; rfl
  have hdrop : ((C.mapOrderEmb ι).1.clows[defectClowIdx (C.mapOrderEmb ι)]).verts.drop
      ((defectPosIdx (C.mapOrderEmb ι)).val + 1) =
      ((C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1)).map ι := by
    rw [val_defectPosIdx_mapOrderEmb, hget, Clow.verts_mapOrderEmb, ← List.map_drop]
  rw [helem, hdrop, List.mem_map_of_injective ι.injective]

/-- `NonNodupClowSeq.mapOrderEmb` preserves `clowType`. -/
@[simp]
theorem clowType_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    clowType (C.mapOrderEmb ι) = clowType C := by
  simp [clowType]

/-- `NonNodupClowSeq.mapOrderEmb` maps `prefixClows` by `Clow.mapOrderEmb ι`. -/
@[simp]
theorem prefixClows_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    prefixClows (C.mapOrderEmb ι) = (prefixClows C).map (Clow.mapOrderEmb ι) := by
  simp [prefixClows, ← List.map_take]

/-- `NonNodupClowSeq.mapOrderEmb` maps `defectBlockPrefix` by `ι`. -/
@[simp]
theorem defectBlockPrefix_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    defectBlockPrefix (C.mapOrderEmb ι) = (defectBlockPrefix C).map ι := by
  rw [defectBlockPrefix, val_defectPosIdx_mapOrderEmb, getElem_defectClowIdx_mapOrderEmb,
    Clow.verts_mapOrderEmb, ← List.map_take, defectBlockPrefix]

private def MergedSplitData.mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) {A B : ClowSeq m}
    (M : MergedSplitData m A B) : MergedSplitData n (A.mapOrderEmb ι) (B.mapOrderEmb ι) where
  prefClows := M.prefClows.map (Clow.mapOrderEmb ι)
  leftTail := M.leftTail.map (Clow.mapOrderEmb ι)
  rightTail := M.rightTail.map (Clow.mapOrderEmb ι)
  pref := M.pref.map ι
  mid := M.mid.map ι
  rest := M.rest.map ι
  cj := ι M.cj
  Cp := M.Cp.mapOrderEmb ι
  Cp' := M.Cp'.mapOrderEmb ι
  D := M.D.mapOrderEmb ι
  pref_ne_nil := by simp [M.pref_ne_nil]
  hnodup_cyc := by simpa using (List.nodup_map_iff ι.injective).mpr M.hnodup_cyc
  hD_eq := by
    have hD_cyc : (M.D.mapOrderEmb ι).IsCycle :=
      (M.D.isCycle_mapOrderEmb ι).mpr (M.hD_eq ▸ Clow.isCycle_ofNodupList _ _ _)
    have hrot_D : M.D.verts.rotate (M.D.verts.idxOf M.cj) = M.cj :: M.mid := by
      rw [M.hD_eq]; exact Clow.rotate_idxOf_head_ofNodupList M.cj M.mid M.hnodup_cyc
    have hrot_map : ((M.D.mapOrderEmb ι).verts).rotate (M.D.verts.idxOf M.cj) =
        ι M.cj :: M.mid.map ι := by
      rw [Clow.verts_mapOrderEmb, ← List.map_rotate, hrot_D, List.map_cons]
    have haux : ∀ (l : List (Fin n)) (hl : l ≠ []) (hnd : l.Nodup)
        (_ : l = ((M.D.mapOrderEmb ι).verts).rotate (M.D.verts.idxOf M.cj)),
        Clow.ofNodupList l hl hnd = M.D.mapOrderEmb ι := by
      rintro _ _ _ rfl
      exact Clow.ofNodupList_rotate (M.D.mapOrderEmb ι) hD_cyc (M.D.verts.idxOf M.cj)
    exact (haux _ _ _ hrot_map.symm).symm
  hCp := by simp [Clow.verts_mapOrderEmb, M.hCp]
  hCp' := by simp [Clow.verts_mapOrderEmb, M.hCp']
  hA := by simp [ClowSeq.clows_mapOrderEmb, M.hA]
  hB := by simp [ClowSeq.clows_mapOrderEmb, M.hB]
  hnodup_right := by
    have hmap : M.mid.map ι ++ ι M.cj :: M.rest.map ι ++
        (((M.leftTail.map (Clow.mapOrderEmb ι) ++
          M.rightTail.map (Clow.mapOrderEmb ι)).map Clow.verts).flatten) =
        (M.mid ++ M.cj :: M.rest ++
          ((M.leftTail ++ M.rightTail).map Clow.verts).flatten).map ι := by
      simp [List.map_flatten, List.map_map, Function.comp_def, List.append_assoc]
    rw [hmap, List.nodup_map_iff ι.injective]
    exact M.hnodup_right

/-- `mvInvolution` commutes with `NonNodupClowSeq.mapOrderEmb`. -/
@[simp]
theorem mvInvolution_mapOrderEmb {m n : ℕ} (ι : Fin m ↪o Fin n) (C : NonNodupClowSeq m) :
    mvInvolution (C.mapOrderEmb ι) = (mvInvolution C).mapOrderEmb ι := by
  ext1
  rcases exists_mergedSplitData_mvInvolution C with ⟨hM, ⟨M⟩⟩ | ⟨hS, ⟨M⟩⟩
  · conv_lhs => rw [mvInvolution]
    split_ifs with h
    · exact mergedStep_of_data (M.mapOrderEmb ι) (C.mapOrderEmb ι).2 h
    · exact absurd ((isMerged_mapOrderEmb ι C).mpr hM) h
  · conv_lhs => rw [mvInvolution]
    split_ifs with h
    · exact absurd h ((isMerged_mapOrderEmb ι C).not.mpr hS)
    · exact splitStep_of_data (M.mapOrderEmb ι) (C.mapOrderEmb ι).2 h
end Papers.arxiv_2607_13186
