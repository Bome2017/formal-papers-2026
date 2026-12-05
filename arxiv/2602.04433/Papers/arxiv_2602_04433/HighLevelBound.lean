module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.DeBruijnSubgraph

import Papers.arxiv_2602_04433.DegreeConstraints
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: High-Level Edge Bound (Section 3.4)

Formalization of Section 3.4 (`\label{lemma:NOS-bounds-high-level}`, Lemma 3.10) of Mitchell and
Wild (*New upper bounds for the period of a negative orientable sequence*, `arXiv:2602.04433v3`),
together with the vertex-class predicates and cardinalities used by Theorem 3.11:

* `Papers.arxiv_2602_04433.IsUnequalDegLeftVert`,
  `Papers.arxiv_2602_04433.IsUnequalDegRightVert`,
  `Papers.arxiv_2602_04433.IsParityVert`: vertex classes for Corollaries 3.4 and 3.8
* `Papers.arxiv_2602_04433.nonNegasymCount`, `Papers.arxiv_2602_04433.uOutVertCount`,
  `Papers.arxiv_2602_04433.uInVertCount`, `Papers.arxiv_2602_04433.parityVertCount`,
  `Papers.arxiv_2602_04433.maxUUInter`, `Papers.arxiv_2602_04433.maxUPInter`,
  `Papers.arxiv_2602_04433.maxPUInter`, `Papers.arxiv_2602_04433.maxPPInter`: cardinalities
  of $N_k(n)$, the vertex-excluded sets, and the maximum possible overlap sets
* `Papers.arxiv_2602_04433.negaSeqSubgraph_arcCount_le_high_level`: Lemma 3.10 in all four
  cases (`n = 2`, `n = 3`, `n = 4`, `4 < n`)

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Section 3.4, `\label{lemma:NOS-bounds-high-level}` (Lemma 3.10).

## Formalization notes

None for Lemma 3.10 (Remark 3.1 explains why small n <= 4 restrict the excluded vertex classes).
-/

public section

namespace Papers.arxiv_2602_04433

open Finset

section VertexClasses

/-- Vertex predicate for `U_out` (Corollary 3.4): left-sns $(n-1)$-tuples forced to have an
excluded outgoing edge in $B_k^-(n - 1)$ (`4 ≤ n`). -/
@[expose] def IsUnequalDegLeftVert (k n : ℕ) (v : DeBruijnVertex (ZMod k) (n - 1)) : Prop :=
  if n % 2 = 0 then ¬ IsNegativelyAlternating v ∧ IsLeftSns v
  else if k % 2 = 0 then ¬ IsUniform v ∧ ¬ IsAlternating v ∧ IsLeftSns v
  else ¬ IsUniform v ∧ IsLeftSns v

/-- Definitional unfolding of `IsUnequalDegLeftVert`. -/
theorem isUnequalDegLeftVert_def (k n : ℕ) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsUnequalDegLeftVert k n v =
      (if n % 2 = 0 then ¬ IsNegativelyAlternating v ∧ IsLeftSns v
      else if k % 2 = 0 then ¬ IsUniform v ∧ ¬ IsAlternating v ∧ IsLeftSns v
      else ¬ IsUniform v ∧ IsLeftSns v) := rfl

/-- Decidability of `IsUnequalDegLeftVert`. -/
instance instDecidablePredIsUnequalDegLeftVert (k n : ℕ) :
    DecidablePred (IsUnequalDegLeftVert k n) := fun v ↦ by
  rw [isUnequalDegLeftVert_def]; infer_instance

/-- Vertex predicate for `U_in` (Corollary 3.4): right-sns $(n-1)$-tuples forced to have an
excluded incoming edge in $B_k^-(n - 1)$ (`4 ≤ n`). -/
@[expose] def IsUnequalDegRightVert (k n : ℕ) (v : DeBruijnVertex (ZMod k) (n - 1)) : Prop :=
  if n % 2 = 0 then ¬ IsNegativelyAlternating v ∧ IsRightSns v
  else if k % 2 = 0 then ¬ IsUniform v ∧ ¬ IsAlternating v ∧ IsRightSns v
  else ¬ IsUniform v ∧ IsRightSns v

/-- Definitional unfolding of `IsUnequalDegRightVert`. -/
theorem isUnequalDegRightVert_def (k n : ℕ) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsUnequalDegRightVert k n v =
      (if n % 2 = 0 then ¬ IsNegativelyAlternating v ∧ IsRightSns v
      else if k % 2 = 0 then ¬ IsUniform v ∧ ¬ IsAlternating v ∧ IsRightSns v
      else ¬ IsUniform v ∧ IsRightSns v) := rfl

/-- Decidability of `IsUnequalDegRightVert`. -/
instance instDecidablePredIsUnequalDegRightVert (k n : ℕ) :
    DecidablePred (IsUnequalDegRightVert k n) := fun v ↦ by
  rw [isUnequalDegRightVert_def]; infer_instance

/-- Vertex predicate for `P_out` and `P_in` (Corollary 3.8): negasymmetric $(n-1)$-tuples of
odd degree in $B_k^-(n - 1)$. -/
@[expose] def IsParityVert (k n : ℕ) (v : DeBruijnVertex (ZMod k) (n - 1)) : Prop :=
  if k % 2 = 1 then IsNegasymmetric v ∧ ¬ IsUniform v
  else if n % 2 = 1 then
    IsNegasymmetric v ∧ (IsUniform v ∨ IsAlternating v) ∧
      ∀ i : Fin (n - 1), v.val[i.1]'(by rw [v.length_val]; exact i.2) = 0 ∨
        v.val[i.1]'(by rw [v.length_val]; exact i.2) = ((k / 2 : ℕ) : ZMod k)
  else IsNegasymmetric v ∧ IsNegativelyAlternating v

/-- Definitional unfolding of `IsParityVert`. -/
theorem isParityVert_def (k n : ℕ) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsParityVert k n v =
      (if k % 2 = 1 then IsNegasymmetric v ∧ ¬ IsUniform v
      else if n % 2 = 1 then
        IsNegasymmetric v ∧ (IsUniform v ∨ IsAlternating v) ∧
          ∀ i : Fin (n - 1), v.val[i.1]'(by rw [v.length_val]; exact i.2) = 0 ∨
            v.val[i.1]'(by rw [v.length_val]; exact i.2) = ((k / 2 : ℕ) : ZMod k)
      else IsNegasymmetric v ∧ IsNegativelyAlternating v) := rfl

/-- Decidability of `IsParityVert`. -/
instance instDecidablePredIsParityVert (k n : ℕ) :
    DecidablePred (IsParityVert k n) := fun v ↦ by
  rw [isParityVert_def]; infer_instance

@[simp]
theorem isUnequalDegRightVert_negRevTuple_iff {k n : ℕ} (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsUnequalDegRightVert k n (negRevTuple v) ↔ IsUnequalDegLeftVert k n v := by
  simp only [isUnequalDegRightVert_def, isUnequalDegLeftVert_def,
    isNegativelyAlternating_negRevTuple_iff, isRightSns_negRevTuple_iff, isUniform_negRevTuple_iff,
    isAlternating_negRevTuple_iff]

@[simp]
theorem isUnequalDegLeftVert_negRevTuple_iff {k n : ℕ} (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsUnequalDegLeftVert k n (negRevTuple v) ↔ IsUnequalDegRightVert k n v := by
  simpa only [negRevTuple_negRevTuple] using
    (isUnequalDegRightVert_negRevTuple_iff (k := k) (n := n) (negRevTuple v)).symm

@[simp]
theorem isParityVert_negRevTuple_iff {k n : ℕ} (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsParityVert k n (negRevTuple v) ↔ IsParityVert k n v := by
  simp only [isParityVert_def, isNegasymmetric_negRevTuple_iff, isUniform_negRevTuple_iff,
    isAlternating_negRevTuple_iff, isNegativelyAlternating_negRevTuple_iff]
  split_ifs with hk hn <;> try exact Iff.rfl
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩)
  · have hi := h ⟨n - 2 - i.1, by have := i.2; omega⟩
    have hidx : v.val[n - 1 - 1 - (n - 2 - i.1)]'(by
        rw [v.length_val]; have := i.2; omega) =
        v.val[i.1]'(by rw [v.length_val]; exact i.2) := by
      congr 1; have := i.2; omega
    rw [negRevTuple_getElem v (by have := i.2; omega), hidx] at hi
    rcases hi with h0 | hhalf
    · exact Or.inl (neg_eq_zero.mp h0)
    · right; have hev : Even k := Nat.even_iff.mpr (by omega)
      have hneg_half : -(((k / 2 : ℕ) : ZMod k)) = ((k / 2 : ℕ) : ZMod k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · exact (neg_eq_self_iff_zmod hkpos _).mpr (Or.inr ⟨hev, rfl⟩)
      rw [← hneg_half, neg_inj] at hhalf; exact hhalf
  · have hi := h ⟨n - 2 - i.1, by have := i.2; omega⟩
    dsimp only at hi
    have hidx : v.val[n - 1 - 1 - i.1]'(by rw [v.length_val]; have := i.2; omega) =
        v.val[n - 2 - i.1]'(by rw [v.length_val]; have := i.2; omega) := by congr 1
    rw [negRevTuple_getElem v i.2, hidx]
    rcases hi with h0 | hhalf
    · exact Or.inl (by rw [h0, neg_zero])
    · right; have hev : Even k := Nat.even_iff.mpr (by omega)
      have hneg_half : -(((k / 2 : ℕ) : ZMod k)) = ((k / 2 : ℕ) : ZMod k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · exact (neg_eq_self_iff_zmod hkpos _).mpr (Or.inr ⟨hev, rfl⟩)
      rw [hhalf, hneg_half]

/-- Disjointness of `U_out` and `P_out` vertex classes (`Lemma 3.5` + complementary clauses). -/
theorem disjoint_isUnequalDegLeftVert_isParityVert {k n : ℕ}
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    ¬ (IsUnequalDegLeftVert k n v ∧ IsParityVert k n v) := by
  rintro ⟨hl, hp⟩
  rw [isUnequalDegLeftVert_def] at hl; rw [isParityVert_def] at hp
  by_cases hk : k % 2 = 1
  · simp only [hk, ↓reduceIte] at hp
    have hl' : IsLeftSns v := by split_ifs at hl <;> [exact hl.2; exact hl.2.2; exact hl.2]
    exact hp.2 (isUniform_of_isLeftSns_of_isNegasymmetric hl' hp.1)
  · have hk0 : k % 2 = 0 := by omega
    by_cases hn : n % 2 = 0
    · have hn1 : n % 2 ≠ 1 := by omega
      simp only [hn, ↓reduceIte] at hl; simp only [hk, hn1, ↓reduceIte] at hp
      exact hl.1 hp.2
    · have hn1 : n % 2 = 1 := by omega
      simp only [hn, hk0, ↓reduceIte] at hl; simp only [hk, hn1, ↓reduceIte] at hp
      exact hp.2.1.elim hl.1 hl.2.1

/-- Disjointness of `U_in` and `P_in` vertex classes. -/
theorem disjoint_isUnequalDegRightVert_isParityVert {k n : ℕ}
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    ¬ (IsUnequalDegRightVert k n v ∧ IsParityVert k n v) := by
  intro ⟨hr, hp⟩
  exact disjoint_isUnequalDegLeftVert_isParityVert (negRevTuple v)
    ⟨(isUnequalDegLeftVert_negRevTuple_iff v).mpr hr, (isParityVert_negRevTuple_iff v).mpr hp⟩

end VertexClasses

section CountsAndExcludedSets

/-- Number of non-negasymmetric $k$-ary $n$-tuples $N_k(n)$. -/
@[expose] def nonNegasymCount (k n : ℕ) [NeZero k] : ℕ :=
  #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u}

/-- Definitional unfolding of `nonNegasymCount`. -/
theorem nonNegasymCount_def (k n : ℕ) [NeZero k] :
    nonNegasymCount k n = #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u} :=
  rfl

/-- Number of vertices in the `U_out` class. -/
@[expose] def uOutVertCount (k n : ℕ) [NeZero k] : ℕ :=
  #{v : DeBruijnVertex (ZMod k) (n - 1) | IsUnequalDegLeftVert k n v}

/-- Definitional unfolding of `uOutVertCount`. -/
theorem uOutVertCount_def (k n : ℕ) [NeZero k] :
    uOutVertCount k n = #{v : DeBruijnVertex (ZMod k) (n - 1) | IsUnequalDegLeftVert k n v} :=
  rfl

/-- Number of vertices in the `U_in` class. -/
@[expose] def uInVertCount (k n : ℕ) [NeZero k] : ℕ :=
  #{v : DeBruijnVertex (ZMod k) (n - 1) | IsUnequalDegRightVert k n v}

/-- Definitional unfolding of `uInVertCount`. -/
theorem uInVertCount_def (k n : ℕ) [NeZero k] :
    uInVertCount k n = #{v : DeBruijnVertex (ZMod k) (n - 1) | IsUnequalDegRightVert k n v} :=
  rfl

/-- Number of vertices in the `P` parity class. -/
@[expose] def parityVertCount (k n : ℕ) [NeZero k] : ℕ :=
  #{v : DeBruijnVertex (ZMod k) (n - 1) | IsParityVert k n v}

/-- Definitional unfolding of `parityVertCount`. -/
theorem parityVertCount_def (k n : ℕ) [NeZero k] :
    parityVertCount k n = #{v : DeBruijnVertex (ZMod k) (n - 1) | IsParityVert k n v} :=
  rfl

/-- Maximum possible cardinality of `U_out ∩ U_in`. -/
@[expose] def maxUUInter (k n : ℕ) [NeZero k] : ℕ :=
  #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
    IsUnequalDegLeftVert k n (prefixVertex u) ∧ IsUnequalDegRightVert k n (suffixVertex u)}

/-- Definitional unfolding of `maxUUInter`. -/
theorem maxUUInter_def (k n : ℕ) [NeZero k] :
    maxUUInter k n = #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
      IsUnequalDegLeftVert k n (prefixVertex u) ∧ IsUnequalDegRightVert k n (suffixVertex u)} :=
  rfl

/-- Maximum possible cardinality of `U_out ∩ P_in`. -/
@[expose] def maxUPInter (k n : ℕ) [NeZero k] : ℕ :=
  #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
    IsUnequalDegLeftVert k n (prefixVertex u) ∧ IsParityVert k n (suffixVertex u)}

/-- Definitional unfolding of `maxUPInter`. -/
theorem maxUPInter_def (k n : ℕ) [NeZero k] :
    maxUPInter k n = #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
      IsUnequalDegLeftVert k n (prefixVertex u) ∧ IsParityVert k n (suffixVertex u)} :=
  rfl

/-- Maximum possible cardinality of `P_out ∩ U_in`. -/
@[expose] def maxPUInter (k n : ℕ) [NeZero k] : ℕ :=
  #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
    IsParityVert k n (prefixVertex u) ∧ IsUnequalDegRightVert k n (suffixVertex u)}

/-- Definitional unfolding of `maxPUInter`. -/
theorem maxPUInter_def (k n : ℕ) [NeZero k] :
    maxPUInter k n = #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
      IsParityVert k n (prefixVertex u) ∧ IsUnequalDegRightVert k n (suffixVertex u)} :=
  rfl

/-- Maximum possible cardinality of `P_out ∩ P_in`. -/
@[expose] def maxPPInter (k n : ℕ) [NeZero k] : ℕ :=
  #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
    IsParityVert k n (prefixVertex u) ∧ IsParityVert k n (suffixVertex u)}

/-- Definitional unfolding of `maxPPInter`. -/
theorem maxPPInter_def (k n : ℕ) [NeZero k] :
    maxPPInter k n = #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u ∧
      IsParityVert k n (prefixVertex u) ∧ IsParityVert k n (suffixVertex u)} :=
  rfl

/-- Non-negasymmetric $n$-tuples not appearing as edges of `negaSeqSubgraph n m s hs`. -/
noncomputable def excludedEdges {k n m : ℕ} [NeZero k] (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) : Finset (DeBruijnVertex (ZMod k) n) := by
  classical
  exact Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
    ¬ IsNegasymmetric u ∧ ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)

@[simp]
theorem mem_excludedEdges {k n m : ℕ} [NeZero k] {s : ℤ → ZMod k}
    {hs : IsNegOrientableSeq n m s} {u : DeBruijnVertex (ZMod k) n} :
    u ∈ excludedEdges s hs ↔
      ¬ IsNegasymmetric u ∧ ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u) := by
  classical
  simp [excludedEdges]

theorem arcCount_add_excludedEdges_card {k n m : ℕ} [NeZero k] (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) :
    (negaSeqSubgraph n m s hs).spanningCoe.arcCount + (excludedEdges s hs).card =
      nonNegasymCount k n := by
  have hn := hs.isNWindowSeq.one_lt_n
  classical
  rw [card_arcs_subgraph_eq hn (negaSeqSubgraph n m s hs), excludedEdges, nonNegasymCount]
  have hsub : #{u : DeBruijnVertex (ZMod k) n |
        (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)} =
      #{u : DeBruijnVertex (ZMod k) n |
        ¬ IsNegasymmetric u ∧
          (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)} := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hadj ↦ ⟨?_, hadj⟩, And.right⟩
    have hle := Digraph.Subgraph.adj_mono (negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs) hadj
    exact (negDeBruijnSubgraph_adj_prefix_suffix k n hn u).mp hle
  rw [hsub]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ ¬ IsNegasymmetric u)
    (p := fun u ↦ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u))
  simp only [Finset.filter_filter] at hsplit; exact hsplit

private lemma chooseOutSubset {k n : ℕ} [NeZero k] {E : Finset (DeBruijnVertex (ZMod k) n)}
    (P : DeBruijnVertex (ZMod k) (n - 1) → Prop) [DecidablePred P]
    (hex : ∀ v, P v → ∃ u, prefixVertex u = v ∧ u ∈ E) :
    ∃ F : Finset (DeBruijnVertex (ZMod k) n),
      F ⊆ E ∧ F.card = #{v : DeBruijnVertex (ZMod k) (n - 1) | P v} ∧
        ∀ u ∈ F, P (prefixVertex u) := by
  classical
  let dflt : DeBruijnVertex (ZMod k) n := DeBruijnVertex.mk (List.replicate n 0) (by simp)
  let f : DeBruijnVertex (ZMod k) (n - 1) → DeBruijnVertex (ZMod k) n := fun v ↦
    if hv : P v then Classical.choose (hex v hv) else dflt
  have hf_spec : ∀ v (hv : P v), prefixVertex (f v) = v ∧ f v ∈ E := fun v hv ↦ by
    simpa [f, hv] using Classical.choose_spec (hex v hv)
  refine ⟨(Finset.univ.filter P).image f, ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact (hf_spec v (Finset.mem_filter.mp hv).2).2
  · refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
    have h1 := (hf_spec v₁ (Finset.mem_filter.mp hv₁).2).1
    have h2 := (hf_spec v₂ (Finset.mem_filter.mp hv₂).2).1
    rw [← h1, ← h2, heq]
  · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [(hf_spec v (Finset.mem_filter.mp hv).2).1]
    exact (Finset.mem_filter.mp hv).2

private lemma chooseInSubset {k n : ℕ} [NeZero k] {E : Finset (DeBruijnVertex (ZMod k) n)}
    (P : DeBruijnVertex (ZMod k) (n - 1) → Prop) [DecidablePred P]
    (hex : ∀ v, P v → ∃ u, suffixVertex u = v ∧ u ∈ E) :
    ∃ F : Finset (DeBruijnVertex (ZMod k) n),
      F ⊆ E ∧ F.card = #{v : DeBruijnVertex (ZMod k) (n - 1) | P v} ∧
        ∀ u ∈ F, P (suffixVertex u) := by
  classical
  let dflt : DeBruijnVertex (ZMod k) n := DeBruijnVertex.mk (List.replicate n 0) (by simp)
  let f : DeBruijnVertex (ZMod k) (n - 1) → DeBruijnVertex (ZMod k) n := fun v ↦
    if hv : P v then Classical.choose (hex v hv) else dflt
  have hf_spec : ∀ v (hv : P v), suffixVertex (f v) = v ∧ f v ∈ E := fun v hv ↦ by
    simpa [f, hv] using Classical.choose_spec (hex v hv)
  refine ⟨(Finset.univ.filter P).image f, ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact (hf_spec v (Finset.mem_filter.mp hv).2).2
  · refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
    have h1 := (hf_spec v₁ (Finset.mem_filter.mp hv₁).2).1
    have h2 := (hf_spec v₂ (Finset.mem_filter.mp hv₂).2).1
    rw [← h1, ← h2, heq]
  · intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [(hf_spec v (Finset.mem_filter.mp hv).2).1]
    exact (Finset.mem_filter.mp hv).2

private lemma exists_pOut_and_pIn_subsets {k n m : ℕ} [NeZero k] {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) :
    ∃ Pout Pin : Finset (DeBruijnVertex (ZMod k) n),
      Pout ⊆ excludedEdges s hs ∧ Pin ⊆ excludedEdges s hs ∧
        Pout.card = parityVertCount k n ∧ Pin.card = parityVertCount k n ∧
        (∀ u ∈ Pout, IsParityVert k n (prefixVertex u)) ∧
        (∀ u ∈ Pin, IsParityVert k n (suffixVertex u)) := by
  have hex : ∀ v, IsParityVert k n v →
      (∃ u, prefixVertex u = v ∧ u ∈ excludedEdges s hs) ∧
      (∃ u, suffixVertex u = v ∧ u ∈ excludedEdges s hs) := by
    intro v hv; rw [isParityVert_def] at hv
    have hpar : ((∃ u, prefixVertex u = v ∧ ¬ IsNegasymmetric u ∧
          ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u)) ∧
        (∃ u, suffixVertex u = v ∧ ¬ IsNegasymmetric u ∧
          ¬ (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u))) := by
      by_cases hk : k % 2 = 1
      · simp only [hk, ↓reduceIte] at hv
        exact (exists_excluded_by_parity_of_odd_k hs (Nat.odd_iff.mpr hk) hv.1 hv.2).1
      · have hke : Even k := Nat.even_iff.mpr (by omega)
        by_cases hn : n % 2 = 1
        · simp only [hk, hn, ↓reduceIte] at hv
          exact (exists_excluded_by_parity_of_odd_n_even_k hs (Nat.odd_iff.mpr hn) hke
            hv.1 hv.2.1 fun i hi ↦ hv.2.2 ⟨i, hi⟩).1
        · have hne : Even n := Nat.even_iff.mpr (by omega)
          simp only [hk, hn, ↓reduceIte] at hv
          exact (exists_excluded_by_parity_of_even_n_even_k hs hne hke hv.1 hv.2).1
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hnn, hna⟩ := hpar.1
      exact ⟨u, hu, mem_excludedEdges.mpr ⟨hnn, hna⟩⟩
    · obtain ⟨u, hu, hnn, hna⟩ := hpar.2
      exact ⟨u, hu, mem_excludedEdges.mpr ⟨hnn, hna⟩⟩
  obtain ⟨Pout, hPo_sub, hPo_card, hPo_pred⟩ :=
    chooseOutSubset (IsParityVert k n) fun v hv ↦ (hex v hv).1
  obtain ⟨Pin, hPi_sub, hPi_card, hPi_pred⟩ :=
    chooseInSubset (IsParityVert k n) fun v hv ↦ (hex v hv).2
  exact ⟨Pout, Pin, hPo_sub, hPi_sub, hPo_card, hPi_card, hPo_pred, hPi_pred⟩

private lemma exists_uOut_and_uIn_subsets {k n m : ℕ} [NeZero k] (hn4 : 4 ≤ n)
    {s : ℤ → ZMod k} (hs : IsNegOrientableSeq n m s) :
    ∃ Uout Uin : Finset (DeBruijnVertex (ZMod k) n),
      Uout ⊆ excludedEdges s hs ∧ Uin ⊆ excludedEdges s hs ∧
        Uout.card = uOutVertCount k n ∧ Uin.card = uInVertCount k n ∧
        (∀ u ∈ Uout, IsUnequalDegLeftVert k n (prefixVertex u)) ∧
        (∀ u ∈ Uin, IsUnequalDegRightVert k n (suffixVertex u)) := by
  have hexL : ∀ v, IsUnequalDegLeftVert k n v →
      ∃ u, prefixVertex u = v ∧ u ∈ excludedEdges s hs := by
    intro v hv; rw [isUnequalDegLeftVert_def] at hv
    have h :=
      if hn0 : n % 2 = 0 then
        by simp only [hn0, ↓reduceIte] at hv
           exact (exists_excluded_out_of_isLeftSns_of_even hn4 hs
             (Nat.even_iff.mpr hn0) hv.2 hv.1).1
      else if hk0 : k % 2 = 0 then
        by simp only [hn0, hk0, ↓reduceIte] at hv
           exact (exists_excluded_out_of_isLeftSns_of_odd_even hn4 hs
             (Nat.odd_iff.mpr (by omega)) (Nat.even_iff.mpr hk0) hv.1 hv.2.1 hv.2.2).1
      else
        by simp only [hn0, hk0, ↓reduceIte] at hv
           exact (exists_excluded_out_of_isLeftSns_of_odd_odd hn4 hs
             (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) hv.1 hv.2).1
    obtain ⟨u, hu, hnn, hna⟩ := h
    exact ⟨u, hu, mem_excludedEdges.mpr ⟨hnn, hna⟩⟩
  have hexR : ∀ v, IsUnequalDegRightVert k n v →
      ∃ u, suffixVertex u = v ∧ u ∈ excludedEdges s hs := by
    intro v hv; rw [isUnequalDegRightVert_def] at hv
    have h :=
      if hn0 : n % 2 = 0 then
        by simp only [hn0, ↓reduceIte] at hv
           exact (exists_excluded_in_of_isRightSns_of_even hn4 hs
             (Nat.even_iff.mpr hn0) hv.2 hv.1).1
      else if hk0 : k % 2 = 0 then
        by simp only [hn0, hk0, ↓reduceIte] at hv
           exact (exists_excluded_in_of_isRightSns_of_odd_even hn4 hs
             (Nat.odd_iff.mpr (by omega)) (Nat.even_iff.mpr hk0) hv.1 hv.2.1 hv.2.2).1
      else
        by simp only [hn0, hk0, ↓reduceIte] at hv
           exact (exists_excluded_in_of_isRightSns_of_odd_odd hn4 hs
             (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) hv.1 hv.2).1
    obtain ⟨u, hu, hnn, hna⟩ := h
    exact ⟨u, hu, mem_excludedEdges.mpr ⟨hnn, hna⟩⟩
  obtain ⟨Uout, hUo_sub, hUo_card, hUo_pred⟩ := chooseOutSubset (IsUnequalDegLeftVert k n) hexL
  obtain ⟨Uin, hUi_sub, hUi_card, hUi_pred⟩ := chooseInSubset (IsUnequalDegRightVert k n) hexR
  exact ⟨Uout, Uin, hUo_sub, hUi_sub, hUo_card, hUi_card, hUo_pred, hUi_pred⟩

/-- **Lemma 3.10**: High-level upper bound on the number
of edges `|B^-(S, n)|` in terms of `N_k(n)`, vertex-excluded set sizes, and maximum possible
overlap cardinalities. (Cast to `ℤ` to preclude natural-number subtraction truncation.) -/
theorem negaSeqSubgraph_arcCount_le_high_level {k n m : ℕ} [NeZero k] (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) :
    ((negaSeqSubgraph n m s hs).spanningCoe.arcCount : ℤ) ≤
      if n = 2 then (nonNegasymCount k 2 : ℤ) - (parityVertCount k 2 : ℤ)
      else if n = 3 then
        (nonNegasymCount k 3 : ℤ) - (parityVertCount k 3 : ℤ) - (parityVertCount k 3 : ℤ) +
          (maxPPInter k 3 : ℤ)
      else if n = 4 then
        (nonNegasymCount k 4 : ℤ) - (uOutVertCount k 4 : ℤ) - (parityVertCount k 4 : ℤ)
      else
        (nonNegasymCount k n : ℤ) - (uOutVertCount k n : ℤ) - (uInVertCount k n : ℤ) -
          (parityVertCount k n : ℤ) - (parityVertCount k n : ℤ) +
          (maxUPInter k n : ℤ) + (maxPUInter k n : ℤ) + (maxUUInter k n : ℤ) +
          (maxPPInter k n : ℤ) := by
  have hn := hs.isNWindowSeq.one_lt_n
  have hsum := arcCount_add_excludedEdges_card s hs
  obtain ⟨Pout, Pin, hPo_sub, hPi_sub, hPo_card, hPi_card, hPo_pred, hPi_pred⟩ :=
    exists_pOut_and_pIn_subsets hs
  have hE_nonneg : ∀ u ∈ excludedEdges s hs, ¬ IsNegasymmetric u := fun u hu ↦
    (mem_excludedEdges.mp hu).1
  by_cases hn2 : n = 2
  · subst hn2; simp only [↓reduceIte]
    have hle : Pout.card ≤ (excludedEdges s hs).card := Finset.card_le_card hPo_sub
    omega
  · by_cases hn3 : n = 3
    · subst hn3; simp only [hn2, ↓reduceIte]
      have hsub : Pout ∪ Pin ⊆ excludedEdges s hs := Finset.union_subset hPo_sub hPi_sub
      have hcardU := Finset.card_union_add_card_inter Pout Pin
      have hinter : (Pout ∩ Pin).card ≤ maxPPInter k 3 := Finset.card_le_card fun u hu ↦ by
        obtain ⟨huo, hui⟩ := Finset.mem_inter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hE_nonneg u (hPo_sub huo), hPo_pred u huo, hPi_pred u hui⟩
      have hle : (Pout ∪ Pin).card ≤ (excludedEdges s hs).card := Finset.card_le_card hsub
      omega
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨Uout, Uin, hUo_sub, hUi_sub, hUo_card, hUi_card, hUo_pred, hUi_pred⟩ :=
        exists_uOut_and_uIn_subsets hn4 hs
      have hdisjO : Disjoint Uout Pout := Finset.disjoint_left.mpr fun u huU huP ↦
        disjoint_isUnequalDegLeftVert_isParityVert (prefixVertex u)
          ⟨hUo_pred u huU, hPo_pred u huP⟩
      have hdisjI : Disjoint Uin Pin := Finset.disjoint_left.mpr fun u huU huP ↦
        disjoint_isUnequalDegRightVert_isParityVert (suffixVertex u)
          ⟨hUi_pred u huU, hPi_pred u huP⟩
      by_cases hn4' : n = 4
      · subst hn4'; simp only [hn2, hn3, ↓reduceIte]
        have hsub : Uout ∪ Pout ⊆ excludedEdges s hs := Finset.union_subset hUo_sub hPo_sub
        have hcard := Finset.card_union_of_disjoint hdisjO
        have hle : (Uout ∪ Pout).card ≤ (excludedEdges s hs).card := Finset.card_le_card hsub
        omega
      · simp only [hn2, hn3, hn4', ↓reduceIte]
        have hsub : (Uout ∪ Pout) ∪ (Uin ∪ Pin) ⊆ excludedEdges s hs :=
          Finset.union_subset (Finset.union_subset hUo_sub hPo_sub)
            (Finset.union_subset hUi_sub hPi_sub)
        have hcup := Finset.card_union_add_card_inter (Uout ∪ Pout) (Uin ∪ Pin)
        have hL := Finset.card_union_of_disjoint hdisjO
        have hR := Finset.card_union_of_disjoint hdisjI
        have hinter_eq : (Uout ∪ Pout) ∩ (Uin ∪ Pin) =
            ((Uout ∩ Uin) ∪ (Uout ∩ Pin)) ∪ ((Pout ∩ Uin) ∪ (Pout ∩ Pin)) := by
          ext u; simp only [Finset.mem_inter, Finset.mem_union]; tauto
        have hd1 : Disjoint (Uout ∩ Uin) (Uout ∩ Pin) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjI
        have hd2 : Disjoint (Pout ∩ Uin) (Pout ∩ Pin) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjI
        have hd3 : Disjoint ((Uout ∩ Uin) ∪ (Uout ∩ Pin)) ((Pout ∩ Uin) ∪ (Pout ∩ Pin)) :=
          Disjoint.mono (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
            (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) hdisjO
        have hcard_inter : ((Uout ∪ Pout) ∩ (Uin ∪ Pin)).card =
            (Uout ∩ Uin).card + (Uout ∩ Pin).card + (Pout ∩ Uin).card + (Pout ∩ Pin).card := by
          rw [hinter_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
            Finset.card_union_of_disjoint hd2]; ring
        have hUU : (Uout ∩ Uin).card ≤ maxUUInter k n := Finset.card_le_card fun u hu ↦ by
          obtain ⟨huo, hui⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hE_nonneg u (hUo_sub huo), hUo_pred u huo, hUi_pred u hui⟩
        have hUP : (Uout ∩ Pin).card ≤ maxUPInter k n := Finset.card_le_card fun u hu ↦ by
          obtain ⟨huo, hui⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hE_nonneg u (hUo_sub huo), hUo_pred u huo, hPi_pred u hui⟩
        have hPU : (Pout ∩ Uin).card ≤ maxPUInter k n := Finset.card_le_card fun u hu ↦ by
          obtain ⟨huo, hui⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hE_nonneg u (hPo_sub huo), hPo_pred u huo, hUi_pred u hui⟩
        have hPP : (Pout ∩ Pin).card ≤ maxPPInter k n := Finset.card_le_card fun u hu ↦ by
          obtain ⟨huo, hui⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hE_nonneg u (hPo_sub huo), hPo_pred u huo, hPi_pred u hui⟩
        have hle : ((Uout ∪ Pout) ∪ (Uin ∪ Pin)).card ≤ (excludedEdges s hs).card :=
          Finset.card_le_card hsub
        omega

end CountsAndExcludedSets

end Papers.arxiv_2602_04433
