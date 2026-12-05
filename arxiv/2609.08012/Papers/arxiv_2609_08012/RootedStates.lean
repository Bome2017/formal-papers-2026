module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Jacques Verstraete, "Kalai's
   Conjecture for Tight Trees", arXiv:2609.08012, https://arxiv.org/abs/2609.08012. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08012.MarkedStates

import Mathlib.Tactic.FinCases

/-!
# Rooted Good States and the Leaf-Attachment Inequality

This module formalizes rooted good states `C(S, e)` for finite `r`-uniform hypergraphs `S` in a
host `r`-uniform hypergraph `H` (`|V| = n ≥ r ≥ 2`), ordering invariance of the root edge, the
one-edge base identity `C(e, e) = M`, and the leaf-attachment inequality.

## Main declarations

- `KalaiTightTrees.rootPos`, `KalaiTightTrees.rootPos_def`, `KalaiTightTrees.rootPos_lt`,
  `KalaiTightTrees.rootPos_last`, `KalaiTightTrees.rootPos_injective`, `KalaiTightTrees.rootPos_le`,
  `KalaiTightTrees.image_apply_rootPos`, `KalaiTightTrees.root_align_iff_rootPos`: canonical root
  position embedding `(0, ..., r - 2, j)` inside `Fin n` and alignment characterizations.
- `KalaiTightTrees.IsGoodOrderedState`, `KalaiTightTrees.isGoodOrderedState_def`,
  `KalaiTightTrees.isGoodOrderedState_iff`: predicate characterizing marked states `(π, j)` that
  admit an embedding of `S` into `permPrefixVerts π j` sending an ordered edge `u` to positions
  `(0, ..., r - 2, j)`.
- `KalaiTightTrees.goodOrderedStates`, `KalaiTightTrees.goodOrderedStates_def`,
  `KalaiTightTrees.mem_goodOrderedStates_iff`,
  `KalaiTightTrees.goodOrderedStates_subset_markedStates`: finset of good states for `(S, u)`.
- `KalaiTightTrees.card_goodOrderedStates_comp_perm`,
  `KalaiTightTrees.card_goodOrderedStates_eq_of_image_eq`: root-ordering invariance.
- `KalaiTightTrees.goodStateCount`, `KalaiTightTrees.goodStateCount_def`,
  `KalaiTightTrees.goodStateCount_eq_card_goodOrderedStates`,
  `KalaiTightTrees.goodStateCount_le_card_markedStates`,
  `KalaiTightTrees.goodStateCount_singleEdge`,
  `KalaiTightTrees.goodStateCount_eq_zero_of_not_embeds`: unordered count `C(S, e)`, base
  identity `C(e, e) = M`, and vanishing without active-core embeddings.
- `KalaiTightTrees.goodStateCount_le_insertEdge_add`: leaf-attachment bound
  `C(S, f) ≤ C(T, insert z F) + W`.
- `KalaiTightTrees.fin3_singleEdge_leaf_witness`: concrete `Fin 3` equality witness.

## Source correspondence

- `TightTreesArxiv.tex` (Sections 4.1–4.2, lines 359–421):
  - Rooted states and ordering invariance (,
    , lines 359–386): `KalaiTightTrees.IsGoodOrderedState`,
    `KalaiTightTrees.goodOrderedStates`, `KalaiTightTrees.card_goodOrderedStates_comp_perm`,
    `KalaiTightTrees.card_goodOrderedStates_eq_of_image_eq`, `KalaiTightTrees.goodStateCount`,
    `KalaiTightTrees.goodStateCount_eq_card_goodOrderedStates`,
    `KalaiTightTrees.goodStateCount_le_card_markedStates`,
    `KalaiTightTrees.goodStateCount_eq_zero_of_not_embeds`.
  - One-edge base case (, lines 386–389):
    `KalaiTightTrees.goodStateCount_singleEdge`.
  - Adding a leaf (, , ,
    lines 391–421): `KalaiTightTrees.goodStateCount_le_insertEdge_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KalaiTightTrees

open scoped Finset Nat

section RootPosHelpers

private lemma fin_eq_sub_one_of_not_lt {r : ℕ} (hr : 2 ≤ r) {k : Fin r} (hk : ¬ k.1 < r - 1) :
    k = ⟨r - 1, by omega⟩ := by
  have hk_lt : k.1 < r := k.2; exact Fin.ext (by dsimp; omega)

/-- Position map sending `0, ..., r - 2` to `0, ..., r - 2` and `r - 1` to the marked index `j`
inside `Fin n`. -/
def rootPos {r n : ℕ} (hn : r ≤ n) (j : Fin n) (k : Fin r) : Fin n :=
  if k.1 < r - 1 then ⟨k.1, by omega⟩ else j

/-- Definitional unfolding of `rootPos hn j k`. -/
lemma rootPos_def {r n : ℕ} (hn : r ≤ n) (j : Fin n) (k : Fin r) :
    rootPos hn j k = if k.1 < r - 1 then ⟨k.1, by omega⟩ else j := rfl

/-- Evaluation of `rootPos hn j k` on the first `r - 1` indices. -/
lemma rootPos_lt {r n : ℕ} (hn : r ≤ n) (j : Fin n) {k : Fin r} (hk : k.1 < r - 1) :
    rootPos hn j k = ⟨k.1, by omega⟩ := by simp [rootPos_def, hk]

/-- Evaluation of `rootPos hn j` at the final index `r - 1`. -/
lemma rootPos_last {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (j : Fin n) :
    rootPos hn j ⟨r - 1, by omega⟩ = j := by simp [rootPos_def]

/-- Whenever `r - 1 ≤ j.1`, `rootPos hn j` is injective. -/
theorem rootPos_injective {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {j : Fin n} (hj : r - 1 ≤ j.1) :
    Function.Injective (rootPos hn j) := by
  intro k₁ k₂ hEq
  by_cases h₁ : k₁.1 < r - 1 <;> by_cases h₂ : k₂.1 < r - 1
  · simp only [rootPos_def, h₁, ↓reduceIte, h₂, Fin.ext_iff] at hEq; exact Fin.ext hEq
  · simp only [rootPos_def, h₁, ↓reduceIte, h₂] at hEq
    have hval := congrArg Fin.val hEq; dsimp at hval; omega
  · simp only [rootPos_def, h₁, ↓reduceIte, h₂] at hEq
    have hval := congrArg Fin.val hEq; dsimp at hval; omega
  · exact (fin_eq_sub_one_of_not_lt hr h₁).trans (fin_eq_sub_one_of_not_lt hr h₂).symm

/-- Whenever `r - 1 ≤ j.1`, every root position lies at or before `j`. -/
theorem rootPos_le {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {j : Fin n} (hj : r - 1 ≤ j.1)
    (k : Fin r) : rootPos hn j k ≤ j := by
  by_cases hk : k.1 < r - 1
  · rw [rootPos_lt hn j hk]; exact Fin.le_def.mpr (by dsimp; omega)
  · rw [fin_eq_sub_one_of_not_lt hr hk, rootPos_last hr hn]

/-- The image of `rootPos hn j` composed with `π` is `insert (π j) (permShadowSet hr hn π)`. -/
theorem image_apply_rootPos {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (π : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V)) :
    (Finset.univ : Finset (Fin r)).image (fun k ↦ π (rootPos hn j k)) =
      insert (π j) (permShadowSet hr hn π) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, mem_permShadowSet_iff]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 < r - 1
    · right; rw [rootPos_lt hn j hk, π.symm_apply_apply]; exact hk
    · left; rw [fin_eq_sub_one_of_not_lt hr hk, rootPos_last hr hn]
  · rintro (rfl | hv)
    · exact ⟨⟨r - 1, by omega⟩, by rw [rootPos_last hr hn]⟩
    · refine ⟨⟨(π.symm v).1, by omega⟩, ?_⟩
      rw [rootPos_lt hn j hv]
      have hidx : (⟨(π.symm v).1, by omega⟩ : Fin (Fintype.card V)) = π.symm v := Fin.ext rfl
      rw [hidx, π.apply_symm_apply]

/-- Alignment of the head `r - 1` entries and last entry of `u` with `π` at `(0, ..., r - 2, j)`
is equivalent to `∀ k, φ (u k) = π (rootPos hn j k)`. -/
theorem root_align_iff_rootPos {r : ℕ} {V U : Type*} [Fintype V] (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) {φ : U → V} {u : Fin r → U}
    {π : Fin (Fintype.card V) ≃ V} {j : Fin (Fintype.card V)} :
    ((∀ i : Fin (r - 1), φ (u ⟨i.1, by omega⟩) = π ⟨i.1, by omega⟩) ∧
      φ (u ⟨r - 1, by omega⟩) = π j) ↔
      ∀ k : Fin r, φ (u k) = π (rootPos hn j k) := by
  constructor
  · rintro ⟨hhead, hlast⟩ k
    by_cases hk : k.1 < r - 1
    · rw [rootPos_lt hn j hk]; exact hhead ⟨k.1, hk⟩
    · rw [fin_eq_sub_one_of_not_lt hr hk, rootPos_last hr hn]; exact hlast
  · intro hall
    exact ⟨fun i ↦ by have hi := hall ⟨i.1, by omega⟩; rwa [rootPos_lt hn j i.2] at hi,
      by have hl := hall ⟨r - 1, by omega⟩; rwa [rootPos_last hr hn] at hl⟩

end RootPosHelpers

section RootedStates

variable {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]

/-- A marked state `s = (π, j)` is **good for `(S, u)`** if `s ∈ markedStates H hr hn` and there
exists a map `φ : U → V` injective on `S.edges.biUnion id`, sending every edge of `S` into
`H.edges` and every vertex of `S` into `permPrefixVerts π j`, while sending the ordered edge `u`
to the positions `(0, ..., r - 2, j)` of `π`. -/
def IsGoodOrderedState (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) : Prop :=
  s ∈ markedStates H hr hn ∧
    ∃ φ : U → V,
      Set.InjOn φ (S.edges.biUnion id) ∧
      (∀ f ∈ S.edges, f.image φ ∈ H.edges) ∧
      (∀ x ∈ S.edges.biUnion id, φ x ∈ permPrefixVerts s.1 s.2) ∧
      (∀ i : Fin (r - 1), φ (u ⟨i.1, by omega⟩) = s.1 ⟨i.1, by omega⟩) ∧
      φ (u ⟨r - 1, by omega⟩) = s.1 s.2

/-- Definitional unfolding of `IsGoodOrderedState H hr hn S u s`. -/
lemma isGoodOrderedState_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    IsGoodOrderedState H hr hn S u s =
      (s ∈ markedStates H hr hn ∧
        ∃ φ : U → V,
          Set.InjOn φ (S.edges.biUnion id) ∧
          (∀ f ∈ S.edges, f.image φ ∈ H.edges) ∧
          (∀ x ∈ S.edges.biUnion id, φ x ∈ permPrefixVerts s.1 s.2) ∧
          (∀ i : Fin (r - 1), φ (u ⟨i.1, by omega⟩) = s.1 ⟨i.1, by omega⟩) ∧
          φ (u ⟨r - 1, by omega⟩) = s.1 s.2) :=
  rfl

/-- Characterization of `IsGoodOrderedState H hr hn S u s`. -/
@[simp, grind =]
lemma isGoodOrderedState_iff {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {S : TauCeti.UniformHypergraph r U} {u : Fin r → U}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} :
    IsGoodOrderedState H hr hn S u s ↔
      s ∈ markedStates H hr hn ∧
        ∃ φ : U → V,
          Set.InjOn φ (S.edges.biUnion id) ∧
          (∀ f ∈ S.edges, f.image φ ∈ H.edges) ∧
          (∀ x ∈ S.edges.biUnion id, φ x ∈ permPrefixVerts s.1 s.2) ∧
          (∀ i : Fin (r - 1), φ (u ⟨i.1, by omega⟩) = s.1 ⟨i.1, by omega⟩) ∧
          φ (u ⟨r - 1, by omega⟩) = s.1 s.2 :=
  Iff.rfl

/-- The finset of marked states that are good for `(S, u)`. -/
noncomputable def goodOrderedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U) :
    Finset ((Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) := by
  classical exact (markedStates H hr hn).filter (IsGoodOrderedState H hr hn S u)

/-- Definitional unfolding of `goodOrderedStates H hr hn S u`. -/
lemma goodOrderedStates_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U) :
    goodOrderedStates H hr hn S u =
      by classical exact (markedStates H hr hn).filter (IsGoodOrderedState H hr hn S u) :=
  rfl

/-- A state `s` lies in `goodOrderedStates H hr hn S u` iff `IsGoodOrderedState H hr hn S u s`. -/
@[simp, grind =]
lemma mem_goodOrderedStates_iff {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {S : TauCeti.UniformHypergraph r U} {u : Fin r → U}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} :
    s ∈ goodOrderedStates H hr hn S u ↔ IsGoodOrderedState H hr hn S u s := by
  classical
  rw [goodOrderedStates_def]
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro hs; exact (isGoodOrderedState_iff.mp hs).1

/-- Every state in `goodOrderedStates H hr hn S u` belongs to `markedStates H hr hn`. -/
lemma goodOrderedStates_subset_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U) :
    goodOrderedStates H hr hn S u ⊆ markedStates H hr hn :=
  fun _ hs ↦ (isGoodOrderedState_iff.mp (mem_goodOrderedStates_iff.mp hs)).1

end RootedStates

section OrderingInvariance

private def permuteRootPosFun {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (j : Fin n)
    (σ : Equiv.Perm (Fin r)) (p : Fin n) : Fin n :=
  if hp : p.1 < r - 1 then rootPos hn j (σ ⟨p.1, by omega⟩)
  else if p = j then rootPos hn j (σ ⟨r - 1, by omega⟩)
  else p

private lemma permuteRootPosFun_rootPos {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {j : Fin n}
    (hj : r - 1 ≤ j.1) (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    permuteRootPosFun hr hn j σ (rootPos hn j k) = rootPos hn j (σ k) := by
  by_cases hk : k.1 < r - 1
  · have hpos := rootPos_lt hn j hk
    have hlt : (rootPos hn j k).1 < r - 1 := by rw [hpos]; exact hk
    rw [permuteRootPosFun, dite_eq_left_of_eq_true (eq_true hlt)]
    congr 1; exact congrArg σ (Fin.ext (by simp [hpos]))
  · rw [fin_eq_sub_one_of_not_lt hr hk, rootPos_last hr hn]
    have hnot : ¬ j.1 < r - 1 := by omega
    simp only [permuteRootPosFun, hnot, ↓reduceDIte, ↓reduceIte]

private lemma permuteRootPosFun_left_inv {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {j : Fin n}
    (hj : r - 1 ≤ j.1) (σ : Equiv.Perm (Fin r)) (p : Fin n) :
    permuteRootPosFun hr hn j σ.symm (permuteRootPosFun hr hn j σ p) = p := by
  by_cases hp₁ : p.1 < r - 1
  · have hp_eq : p = rootPos hn j ⟨p.1, by omega⟩ :=
      (rootPos_lt hn j (k := ⟨p.1, by omega⟩) hp₁).symm
    conv_lhs => rhs; rw [hp_eq]
    rw [permuteRootPosFun_rootPos hr hn hj σ, permuteRootPosFun_rootPos hr hn hj σ.symm,
      σ.symm_apply_apply]
    exact hp_eq.symm
  · by_cases hp₂ : p = j
    · subst hp₂
      have hsub : permuteRootPosFun hr hn p σ p = rootPos hn p (σ ⟨r - 1, by omega⟩) := by
        simpa [rootPos_last hr hn] using permuteRootPosFun_rootPos hr hn hj σ ⟨r - 1, by omega⟩
      rw [hsub, permuteRootPosFun_rootPos hr hn hj σ.symm, σ.symm_apply_apply, rootPos_last hr hn]
    · simp [permuteRootPosFun, hp₁, hp₂]

private def permuteRootPosEquiv {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {j : Fin n}
    (hj : r - 1 ≤ j.1) (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin n) where
  toFun := permuteRootPosFun hr hn j σ
  invFun := permuteRootPosFun hr hn j σ.symm
  left_inv := permuteRootPosFun_left_inv hr hn hj σ
  right_inv p := by simpa using permuteRootPosFun_left_inv hr hn hj σ.symm p

private lemma permuteRootPosEquiv_le_iff {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {j : Fin n}
    (hj : r - 1 ≤ j.1) (σ : Equiv.Perm (Fin r)) (p : Fin n) :
    permuteRootPosEquiv hr hn hj σ p ≤ j ↔ p ≤ j := by
  change permuteRootPosFun hr hn j σ p ≤ j ↔ p ≤ j
  by_cases hp₁ : p.1 < r - 1
  · have hp_eq : p = rootPos hn j ⟨p.1, by omega⟩ :=
      (rootPos_lt hn j (k := ⟨p.1, by omega⟩) hp₁).symm
    have hq_le : permuteRootPosFun hr hn j σ p ≤ j := by
      conv_lhs => rhs; rw [hp_eq]
      rw [permuteRootPosFun_rootPos hr hn hj σ]; exact rootPos_le hr hn hj _
    exact iff_of_true hq_le (Fin.le_def.mpr (by omega))
  · by_cases hp₂ : p = j
    · subst hp₂
      have hsub : permuteRootPosFun hr hn p σ p = rootPos hn p (σ ⟨r - 1, by omega⟩) := by
        simpa [rootPos_last hr hn] using permuteRootPosFun_rootPos hr hn hj σ ⟨r - 1, by omega⟩
      rw [hsub]; exact iff_of_true (rootPos_le hr hn hj _) le_rfl
    · simp [permuteRootPosFun, hp₁, hp₂]

private def permuteMarkedState {r : ℕ} {V : Type*} [Fintype V] (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (σ : Equiv.Perm (Fin r))
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) :=
  if hj : r - 1 ≤ s.2.1 then ((permuteRootPosEquiv hr hn hj σ).trans s.1, s.2) else s

private lemma permuteMarkedState_eq_of_le {r : ℕ} {V : Type*} [Fintype V] (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (σ : Equiv.Perm (Fin r))
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} (hj : r - 1 ≤ s.2.1) :
    permuteMarkedState hr hn σ s = ((permuteRootPosEquiv hr hn hj σ).trans s.1, s.2) := by
  simp [permuteMarkedState, hj]

private lemma permuteMarkedState_symm_apply {r : ℕ} {V : Type*} [Fintype V] (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (σ : Equiv.Perm (Fin r))
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    permuteMarkedState hr hn σ.symm (permuteMarkedState hr hn σ s) = s := by
  by_cases hj : r - 1 ≤ s.2.1
  · rw [permuteMarkedState_eq_of_le hr hn σ hj,
      permuteMarkedState_eq_of_le hr hn σ.symm
        (s := ((permuteRootPosEquiv hr hn hj σ).trans s.1, s.2)) hj]
    ext1
    · ext i
      change s.1 (permuteRootPosFun hr hn s.2 σ (permuteRootPosFun hr hn s.2 σ.symm i)) = s.1 i
      have hrl := permuteRootPosFun_left_inv hr hn hj σ.symm i
      simp only [Equiv.symm_symm] at hrl; rw [hrl]
    · rfl
  · simp [permuteMarkedState, hj]

private lemma permPrefixVerts_permuteMarkedState {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {hr : 2 ≤ r} {hn : r ≤ Fintype.card V} {σ : Equiv.Perm (Fin r)}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} (hj : r - 1 ≤ s.2.1) :
    permPrefixVerts (permuteMarkedState hr hn σ s).1 (permuteMarkedState hr hn σ s).2 =
      permPrefixVerts s.1 s.2 := by
  rw [permuteMarkedState_eq_of_le hr hn σ hj]
  ext v; simp only [mem_permPrefixVerts_iff, Equiv.symm_trans_apply]
  exact permuteRootPosEquiv_le_iff hr hn hj σ.symm (s.1.symm v)

private lemma permuteMarkedState_mem_markedStates {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r} {hn : r ≤ Fintype.card V}
    {σ : Equiv.Perm (Fin r)} {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)}
    (hs : s ∈ markedStates H hr hn) :
    permuteMarkedState hr hn σ s ∈ markedStates H hr hn := by
  rw [mem_markedStates_iff] at hs ⊢
  rcases hs with ⟨hj, hed⟩
  rw [permuteMarkedState_eq_of_le hr hn σ hj]
  refine ⟨hj, ?_⟩
  have him :
      insert (((permuteRootPosEquiv hr hn hj σ).trans s.1) s.2)
          (permShadowSet hr hn ((permuteRootPosEquiv hr hn hj σ).trans s.1)) =
        insert (s.1 s.2) (permShadowSet hr hn s.1) := by
    rw [← image_apply_rootPos hr hn s.1 s.2,
      ← image_apply_rootPos hr hn ((permuteRootPosEquiv hr hn hj σ).trans s.1) s.2]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.trans_apply]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨σ k, congrArg s.1 (permuteRootPosFun_rootPos hr hn hj σ k).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨σ.symm k, congrArg s.1 ?_⟩
      change permuteRootPosFun hr hn s.2 σ (rootPos hn s.2 (σ.symm k)) = rootPos hn s.2 k
      rw [permuteRootPosFun_rootPos hr hn hj σ (σ.symm k), σ.apply_symm_apply]
  rwa [him]

private lemma isGoodOrderedState_permuteMarkedState {r : ℕ} {V U : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq U] {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {S : TauCeti.UniformHypergraph r U} {u : Fin r → U}
    {σ : Equiv.Perm (Fin r)} {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)}
    (hs : IsGoodOrderedState H hr hn S u s) :
    IsGoodOrderedState H hr hn S (u ∘ σ) (permuteMarkedState hr hn σ s) := by
  rw [isGoodOrderedState_iff] at hs ⊢
  rcases hs with ⟨hs_mk, φ, hφ_inj, hφ_hom, hφ_pref, hφ_head, hφ_last⟩
  have hj : r - 1 ≤ s.2.1 := (mem_markedStates_iff.mp hs_mk).1
  refine ⟨permuteMarkedState_mem_markedStates hs_mk, φ, hφ_inj, hφ_hom, ?_, ?_⟩
  · intro x hx; rw [permPrefixVerts_permuteMarkedState hj]; exact hφ_pref x hx
  · rw [root_align_iff_rootPos hr hn]
    have hφ_all := (root_align_iff_rootPos hr hn).mp ⟨hφ_head, hφ_last⟩
    intro k; rw [permuteMarkedState_eq_of_le hr hn σ hj]
    simp only [Function.comp_apply, Equiv.trans_apply]
    change φ (u (σ k)) = s.1 (permuteRootPosFun hr hn s.2 σ (rootPos hn s.2 k))
    rw [permuteRootPosFun_rootPos hr hn hj σ k, hφ_all (σ k)]

/-- Permuting the positions of the distinguished ordered edge `u` leaves the number of good
states unchanged. -/
theorem card_goodOrderedStates_comp_perm {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U)
    (σ : Equiv.Perm (Fin r)) :
    #(goodOrderedStates H hr hn S (u ∘ σ)) = #(goodOrderedStates H hr hn S u) := by
  symm
  refine Finset.card_bij (fun s _ ↦ permuteMarkedState hr hn σ s) ?_ ?_ ?_
  · intro s hs
    rw [mem_goodOrderedStates_iff] at hs ⊢
    exact isGoodOrderedState_permuteMarkedState hs
  · intro s₁ _ s₂ _ hEq
    have h := congrArg (permuteMarkedState hr hn σ.symm) hEq
    rwa [permuteMarkedState_symm_apply, permuteMarkedState_symm_apply] at h
  · intro t ht; rw [mem_goodOrderedStates_iff] at ht
    refine ⟨permuteMarkedState hr hn σ.symm t, mem_goodOrderedStates_iff.mpr ?_, ?_⟩
    · have ht' := isGoodOrderedState_permuteMarkedState (σ := σ.symm) ht
      have hcomp : (u ∘ σ) ∘ σ.symm = u := by ext k; simp
      rwa [hcomp] at ht'
    · simpa using permuteMarkedState_symm_apply hr hn σ.symm t

/-- Any two injective orderings of the same `r`-element subset of `U` yield the same number of
good states. -/
theorem card_goodOrderedStates_eq_of_image_eq {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) {u₁ u₂ : Fin r → U}
    (hu₁ : Function.Injective u₁) (hu₂ : Function.Injective u₂)
    (him : Finset.univ.image u₁ = Finset.univ.image u₂) :
    #(goodOrderedStates H hr hn S u₁) = #(goodOrderedStates H hr hn S u₂) := by
  classical
  have hmem₁ : ∀ k : Fin r, ∃ i : Fin r, u₁ i = u₂ k := fun k ↦ by
    have hk : u₂ k ∈ Finset.univ.image u₁ := by
      rw [him]; exact Finset.mem_image_of_mem u₂ (Finset.mem_univ k)
    rcases Finset.mem_image.mp hk with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  have hmem₂ : ∀ i : Fin r, ∃ k : Fin r, u₂ k = u₁ i := fun i ↦ by
    have hi : u₁ i ∈ Finset.univ.image u₂ := by
      rw [← him]; exact Finset.mem_image_of_mem u₁ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hi with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  let σ : Equiv.Perm (Fin r) :=
    { toFun := fun k ↦ (hmem₁ k).choose
      invFun := fun i ↦ (hmem₂ i).choose
      left_inv := fun k ↦
        hu₂ (((hmem₂ (hmem₁ k).choose).choose_spec).trans (hmem₁ k).choose_spec)
      right_inv := fun i ↦
        hu₁ (((hmem₁ (hmem₂ i).choose).choose_spec).trans (hmem₂ i).choose_spec) }
  have hcomp : u₁ ∘ σ = u₂ := by ext k; exact (hmem₁ k).choose_spec
  rw [← hcomp]
  exact (card_goodOrderedStates_comp_perm H hr hn S u₁ σ).symm

end OrderingInvariance

section GoodStateCount

variable {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]

/-- The number `C(S, e)` of marked states good for `S` rooted at an edge `e ∈ S.edges` (and `0`
if `e ∉ S.edges`). -/
noncomputable def goodStateCount (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (e : Finset U) : ℕ :=
  if he : e ∈ S.edges then
    #(goodOrderedStates H hr hn S
      (fun i : Fin r ↦ (e.equivFinOfCardEq (S.edge_card e he)).symm i))
  else 0

/-- Definitional unfolding of `goodStateCount H hr hn S e`. -/
lemma goodStateCount_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (e : Finset U) :
    goodStateCount H hr hn S e =
      if he : e ∈ S.edges then
        #(goodOrderedStates H hr hn S
          (fun i : Fin r ↦ (e.equivFinOfCardEq (S.edge_card e he)).symm i))
      else 0 :=
  rfl

/-- For any injective ordering `u : Fin r → U` of `e ∈ S.edges`, `goodStateCount H hr hn S e`
equals `#(goodOrderedStates H hr hn S u)`. -/
theorem goodStateCount_eq_card_goodOrderedStates (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {S : TauCeti.UniformHypergraph r U} {e : Finset U}
    (he : e ∈ S.edges) {u : Fin r → U} (hu_inj : Function.Injective u)
    (hu_im : Finset.univ.image u = e) :
    goodStateCount H hr hn S e = #(goodOrderedStates H hr hn S u) := by
  rw [goodStateCount_def, dite_eq_left_of_eq_true (eq_true he)]
  let u₀ : Fin r → U := fun i ↦ ((e.equivFinOfCardEq (S.edge_card e he)).symm i).1
  have hu₀_inj : Function.Injective u₀ :=
    Subtype.val_injective.comp (e.equivFinOfCardEq (S.edge_card e he)).symm.injective
  have hu₀_im : Finset.univ.image u₀ = e := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, u₀]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((e.equivFinOfCardEq (S.edge_card e he)).symm i).2,
      fun hx ↦ ⟨e.equivFinOfCardEq (S.edge_card e he) ⟨x, hx⟩, by simp⟩⟩
  exact card_goodOrderedStates_eq_of_image_eq H hr hn S hu₀_inj hu_inj (hu₀_im.trans hu_im.symm)

/-- The rooted good-state count never exceeds `#(markedStates H hr hn)`. -/
theorem goodStateCount_le_card_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (e : Finset U) :
    goodStateCount H hr hn S e ≤ #(markedStates H hr hn) := by
  rw [goodStateCount_def]
  split_ifs with he
  · exact Finset.card_le_card (goodOrderedStates_subset_markedStates H hr hn S _)
  · exact Nat.zero_le _

/-- **One-edge base identity** (`C(e, e) = M`): when `S` consists of the single hyperedge `e`,
every marked state is good for `(S, e)`. -/
theorem goodStateCount_singleEdge (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) {S : TauCeti.UniformHypergraph r U} {e : Finset U}
    (hS : S.edges = {e}) :
    goodStateCount H hr hn S e = #(markedStates H hr hn) := by
  have he : e ∈ S.edges := by rw [hS]; exact Finset.mem_singleton_self e
  let φ_eq := e.equivFinOfCardEq (S.edge_card e he)
  let u : Fin r → U := fun i ↦ (φ_eq.symm i).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp φ_eq.symm.injective
  have hu_im : Finset.univ.image u = e := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ_eq.symm i).2, fun hx ↦ ⟨φ_eq ⟨x, hx⟩, by simp⟩⟩
  rw [goodStateCount_eq_card_goodOrderedStates H hr hn he hu_inj hu_im]
  have hbi : S.edges.biUnion id = e := by rw [hS, Finset.singleton_biUnion, id_eq]
  have hsub : markedStates H hr hn ⊆ goodOrderedStates H hr hn S u := by
    rintro ⟨π, j⟩ hs
    rw [mem_markedStates_iff] at hs
    rcases hs with ⟨hj, hed⟩
    rw [mem_goodOrderedStates_iff, isGoodOrderedState_iff]
    refine ⟨mem_markedStates_iff.mpr ⟨hj, hed⟩, ?_⟩
    let φ : U → V := fun x ↦
      if hx : x ∈ e then π (rootPos hn j (φ_eq ⟨x, hx⟩)) else π j
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      rw [hbi] at hx₁ hx₂
      have hx₁' : x₁ ∈ e := hx₁; have hx₂' : x₂ ∈ e := hx₂
      simp only [φ, hx₁', ↓reduceDIte, hx₂'] at hEq
      exact congrArg Subtype.val (φ_eq.injective (rootPos_injective hr hn hj (π.injective hEq)))
    · intro f hf
      rw [hS, Finset.mem_singleton] at hf; rw [hf]
      have him_eq : Finset.image φ e = insert (π j) (permShadowSet hr hn π) := by
        rw [← image_apply_rootPos hr hn π j]
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx, hxv⟩ ↦ ⟨φ_eq ⟨x, hx⟩, by simpa [φ, hx] using hxv⟩,
          fun ⟨k, hkv⟩ ↦ ⟨(φ_eq.symm k).1, (φ_eq.symm k).2, by simp [φ, (φ_eq.symm k).2, hkv]⟩⟩
      rwa [him_eq]
    · intro x hx; rw [hbi] at hx; have hx' : x ∈ e := hx
      simp only [φ, hx', ↓reduceDIte]
      rw [mem_permPrefixVerts_iff, π.symm_apply_apply]; exact rootPos_le hr hn hj _
    · rw [root_align_iff_rootPos hr hn]; intro k
      have hk_mem : u k ∈ e := (φ_eq.symm k).2
      simp only [φ, hk_mem, ↓reduceDIte, u]
      have hidx : (⟨(φ_eq.symm k).1, hk_mem⟩ : ↥e) = φ_eq.symm k := Subtype.eta _ _
      rw [hidx, φ_eq.apply_symm_apply]
  exact le_antisymm
    (Finset.card_le_card (goodOrderedStates_subset_markedStates H hr hn S u))
    (Finset.card_le_card hsub)

/-- If no map injective on `S.edges.biUnion id` sends every hyperedge of `S` into `H.edges`, then
`goodStateCount H hr hn S e = 0`. -/
theorem goodStateCount_eq_zero_of_not_embeds (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (e : Finset U)
    (hno : ¬ ∃ φ : U → V, Set.InjOn φ (S.edges.biUnion id) ∧
      ∀ f ∈ S.edges, f.image φ ∈ H.edges) :
    goodStateCount H hr hn S e = 0 := by
  rw [goodStateCount_def]
  split_ifs with he
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs; rw [mem_goodOrderedStates_iff, isGoodOrderedState_iff] at hs
    rcases hs with ⟨-, φ, hφ_inj, hφ_hom, -⟩; exact hno ⟨φ, hφ_inj, hφ_hom⟩
  · rfl

end GoodStateCount

section LeafStep

private lemma extendSubOne_inj {r : ℕ} {U : Type*} (uF : Fin (r - 1) → U)
    (huF : Function.Injective uF) {w : U} (hw : ∀ i : Fin (r - 1), uF i ≠ w) :
    Function.Injective (fun k : Fin r ↦ if hk : k.1 < r - 1 then uF ⟨k.1, hk⟩ else w) := by
  intro k₁ k₂ hEq
  by_cases h₁ : k₁.1 < r - 1 <;> by_cases h₂ : k₂.1 < r - 1
  · simp only [h₁, ↓reduceDIte, h₂] at hEq
    exact Fin.ext (Fin.mk.inj (huF hEq))
  · simp only [h₁, ↓reduceDIte, h₂] at hEq; exact absurd hEq (hw ⟨k₁.1, h₁⟩)
  · simp only [h₁, ↓reduceDIte, h₂] at hEq; exact absurd hEq.symm (hw ⟨k₂.1, h₂⟩)
  · exact Fin.ext (by have := k₁.2; have := k₂.2; omega)

private lemma extendSubOne_image {r : ℕ} {U : Type*} [DecidableEq U] (hr : 2 ≤ r)
    {F : Finset U} (hF : #F = r - 1) (w : U) :
    let eF := F.equivFinOfCardEq hF
    let uF : Fin (r - 1) → U := fun i ↦ (eF.symm i).1
    Finset.univ.image (fun k : Fin r ↦ if hk : k.1 < r - 1 then uF ⟨k.1, hk⟩ else w) =
      insert w F := by
  intro eF uF; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 < r - 1
    · right; simp [hk, uF, (eF.symm ⟨k.1, hk⟩).2]
    · left; simp [hk]
  · rintro (rfl | hxF)
    · exact ⟨⟨r - 1, by omega⟩, by simp⟩
    · refine ⟨⟨(eF ⟨x, hxF⟩).1, by omega⟩, ?_⟩
      have hlt : (eF ⟨x, hxF⟩).1 < r - 1 := (eF ⟨x, hxF⟩).2
      simp [hlt, uF]

private lemma leaf_extend_isGoodOrderedState {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {S T : TauCeti.UniformHypergraph r U} {f F : Finset U} {z : U}
    (hfS : f ∈ S.edges) (hFf : F ⊆ f) (hz : z ∉ S.edges.biUnion id)
    (hT_edges : T.edges = insert (insert z F) S.edges)
    {uF : Fin (r - 1) → U} (huF_im : Finset.univ.image uF = F)
    {uS uT : Fin r → U}
    (huS_lt : ∀ i : Fin (r - 1), uS ⟨i.1, by omega⟩ = uF i)
    (huT_lt : ∀ i : Fin (r - 1), uT ⟨i.1, by omega⟩ = uF i)
    (huT_last : uT ⟨r - 1, by omega⟩ = z)
    {π : Fin (Fintype.card V) ≃ V} {i j : Fin (Fintype.card V)} (hij : i < j)
    (hj_mk : (π, j) ∈ markedStates H hr hn)
    (hi_good : IsGoodOrderedState H hr hn S uS (π, i)) :
    IsGoodOrderedState H hr hn T uT (π, j) := by
  rw [isGoodOrderedState_iff] at hi_good ⊢
  rcases hi_good with ⟨-, φ₀, hφ₀_inj, hφ₀_hom, hφ₀_pref, hφ₀_root, -⟩
  refine ⟨hj_mk, ?_⟩
  let φ : U → V := fun x ↦ if x = z then π j else φ₀ x
  have hφ_agree : ∀ x ∈ S.edges.biUnion id, φ x = φ₀ x := fun x hx ↦ by
    by_cases hxz : x = z
    · exact absurd (hxz ▸ hx) hz
    · simp [φ, hxz]
  have hπj_not_pref : ∀ x ∈ S.edges.biUnion id, φ₀ x ≠ π j := fun x hx hEq ↦ by
    have hmem := hφ₀_pref x hx
    rw [hEq, mem_permPrefixVerts_iff, π.symm_apply_apply] at hmem
    exact absurd hij (not_lt.mpr hmem)
  have hT_bi : T.edges.biUnion id = insert z (S.edges.biUnion id) := by
    rw [hT_edges, Finset.biUnion_insert, id_eq]; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, id_eq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun hxF ↦ Or.inr ⟨f, hfS, hFf hxF⟩) Or.inr,
      fun h ↦ h.elim (fun rfl ↦ Or.inl (Or.inl rfl)) Or.inr⟩
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT_bi]; intro x₁ hx₁ x₂ hx₂ hEq
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁S <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂S
    · rfl
    · simp only [φ, ↓reduceIte, hφ_agree x₂ hx₂S] at hEq
      exact absurd hEq.symm (hπj_not_pref x₂ hx₂S)
    · simp only [φ, ↓reduceIte, hφ_agree x₁ hx₁S] at hEq
      exact absurd hEq (hπj_not_pref x₁ hx₁S)
    · rw [hφ_agree x₁ hx₁S, hφ_agree x₂ hx₂S] at hEq; exact hφ₀_inj hx₁S hx₂S hEq
  · intro g hg; rw [hT_edges, Finset.mem_insert] at hg
    rcases hg with rfl | hgS
    · have hF_im : F.image φ = permShadowSet hr hn π := by
        rw [← huF_im, Finset.image_image]; ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_permShadowSet_iff,
          Function.comp_apply]
        constructor
        · rintro ⟨h, rfl⟩
          have huF_S : uF h ∈ S.edges.biUnion id := Finset.mem_biUnion.mpr
            ⟨f, hfS, hFf (huF_im ▸ Finset.mem_image_of_mem uF (Finset.mem_univ h))⟩
          rw [hφ_agree (uF h) huF_S, ← huS_lt h, hφ₀_root h, π.symm_apply_apply]; exact h.2
        · intro hv; refine ⟨⟨(π.symm v).1, hv⟩, ?_⟩
          have huF_S : uF ⟨(π.symm v).1, hv⟩ ∈ S.edges.biUnion id := Finset.mem_biUnion.mpr
            ⟨f, hfS, hFf (huF_im ▸ Finset.mem_image_of_mem uF (Finset.mem_univ _))⟩
          rw [hφ_agree _ huF_S, ← huS_lt ⟨(π.symm v).1, hv⟩, hφ₀_root ⟨(π.symm v).1, hv⟩]
          have hidx : (⟨(π.symm v).1, by omega⟩ : Fin (Fintype.card V)) = π.symm v :=
            Fin.ext rfl
          rw [hidx, π.apply_symm_apply]
      have he_im : (insert z F).image φ = insert (π j) (permShadowSet hr hn π) := by
        rw [Finset.image_insert, hF_im]; simp [φ]
      rw [he_im]; exact (mem_markedStates_iff.mp hj_mk).2
    · have hg_im : g.image φ = g.image φ₀ :=
        Finset.image_congr fun x hxg ↦ hφ_agree x (Finset.mem_biUnion.mpr ⟨g, hgS, hxg⟩)
      rw [hg_im]; exact hφ₀_hom g hgS
  · rw [hT_bi]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp only [φ, ↓reduceIte]; exact apply_mem_permPrefixVerts π j
    · rw [hφ_agree x hxS]; exact permPrefixVerts_mono π hij.le (hφ₀_pref x hxS)
  · intro h
    have huF_S : uF h ∈ S.edges.biUnion id :=
      Finset.mem_biUnion.mpr ⟨f, hfS, hFf (huF_im ▸ Finset.mem_image_of_mem uF (Finset.mem_univ h))⟩
    rw [huT_lt h, hφ_agree (uF h) huF_S, ← huS_lt h, hφ₀_root h]
  · rw [huT_last]; simp [φ]

/-- **Leaf-attachment inequality**: if `T` is obtained from `S` by attaching a new hyperedge
`insert z F` along an `(r - 1)`-subset `F ⊆ f` of an edge `f ∈ S.edges` using a fresh vertex
`z ∉ S.edges.biUnion id`, then `C(S, f) ≤ C(T, insert z F) + W`. -/
theorem goodStateCount_le_insertEdge_add {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {S T : TauCeti.UniformHypergraph r U} {f F : Finset U} {z : U}
    (hfS : f ∈ S.edges) (hFf : F ⊆ f) (hFcard : #F = r - 1)
    (hz : z ∉ S.edges.biUnion id) (he_card : #(insert z F) = r)
    (hT_edges : T.edges = insert (insert z F) S.edges) :
    goodStateCount H hr hn S f ≤
      goodStateCount H hr hn T (insert z F) + #(goodPermutations H hr hn) := by
  classical
  have hzF : z ∉ F := fun hz_mem ↦ by
    have hz_card := Finset.card_insert_of_mem hz_mem; rw [hz_card, hFcard] at he_card; omega
  have hsdiff_card : #(f \ F) = 1 := by
    rw [Finset.card_sdiff_of_subset hFf, S.edge_card f hfS, hFcard]; omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hy_mem : y ∈ f \ F := by rw [hy_eq]; exact Finset.mem_singleton_self y
  have hyf : y ∈ f := (Finset.mem_sdiff.mp hy_mem).1
  have hyF : y ∉ F := (Finset.mem_sdiff.mp hy_mem).2
  have hf_ins : f = insert y F := by
    ext x; simp only [Finset.mem_insert]
    refine ⟨fun hxf ↦ if hxF : x ∈ F then Or.inr hxF else Or.inl ?_,
      fun hx ↦ hx.elim (· ▸ hyf) fun hxF ↦ hFf hxF⟩
    have hxs : x ∈ f \ F := Finset.mem_sdiff.mpr ⟨hxf, hxF⟩
    rwa [hy_eq, Finset.mem_singleton] at hxs
  let eF := F.equivFinOfCardEq hFcard
  let uF : Fin (r - 1) → U := fun i ↦ (eF.symm i).1
  have huF_inj : Function.Injective uF := Subtype.val_injective.comp eF.symm.injective
  have huF_im : Finset.univ.image uF = F := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, uF]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eF.symm i).2, fun hx ↦ ⟨eF ⟨x, hx⟩, by simp⟩⟩
  let uS : Fin r → U := fun k ↦ if hk : k.1 < r - 1 then uF ⟨k.1, hk⟩ else y
  let uT : Fin r → U := fun k ↦ if hk : k.1 < r - 1 then uF ⟨k.1, hk⟩ else z
  have huS_inj : Function.Injective uS := extendSubOne_inj uF huF_inj fun i hEq ↦ by
    have hiF : uF i ∈ F := (eF.symm i).2
    exact hyF (hEq ▸ hiF)
  have huT_inj : Function.Injective uT := extendSubOne_inj uF huF_inj fun i hEq ↦ by
    have hiF : uF i ∈ F := (eF.symm i).2
    exact hzF (hEq ▸ hiF)
  have huS_im : Finset.univ.image uS = f := by rw [hf_ins]; exact extendSubOne_image hr hFcard y
  have huT_im : Finset.univ.image uT = insert z F := extendSubOne_image hr hFcard z
  have heT : insert z F ∈ T.edges := by rw [hT_edges]; exact Finset.mem_insert_self _ _
  rw [goodStateCount_eq_card_goodOrderedStates H hr hn hfS huS_inj huS_im,
    goodStateCount_eq_card_goodOrderedStates H hr hn heT huT_inj huT_im]
  let A := goodOrderedStates H hr hn S uS
  let B := goodOrderedStates H hr hn T uT
  let A_rest := A.filter fun s ↦ ∃ i : Fin (Fintype.card V), i < s.2 ∧ (s.1, i) ∈ A
  have hrest_sub : A_rest ⊆ B := fun s hs ↦ by
    rcases Finset.mem_filter.mp hs with ⟨hsA, i, hij, hiA⟩
    rw [mem_goodOrderedStates_iff] at hsA hiA ⊢
    exact leaf_extend_isGoodOrderedState H hr hn hfS hFf hz hT_edges huF_im
      (fun h ↦ by simp [uS, h.2]) (fun h ↦ by simp [uT, h.2]) (by simp [uT]) hij hsA.1 hiA
  have hfirst_le : #(A \ A_rest) ≤ #(goodPermutations H hr hn) := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro s hs; exact fst_mem_goodPermutations_of_mem_markedStates
        (goodOrderedStates_subset_markedStates H hr hn S uS (Finset.mem_sdiff.mp hs).1)
    · intro s₁ hs₁ s₂ hs₂ hEq
      rcases Finset.mem_sdiff.mp hs₁ with ⟨hs₁A, hs₁not⟩
      rcases Finset.mem_sdiff.mp hs₂ with ⟨hs₂A, hs₂not⟩
      rcases lt_trichotomy s₁.2 s₂.2 with hlt | heq2 | hgt
      · exact absurd (Finset.mem_filter.mpr ⟨hs₂A, s₁.2, hlt, hEq ▸ hs₁A⟩) hs₂not
      · exact Prod.ext hEq heq2
      · exact absurd (Finset.mem_filter.mpr ⟨hs₁A, s₂.2, hgt, hEq.symm ▸ hs₂A⟩) hs₁not
  have hsplit : #(A \ A_rest) + #A_rest = #A :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
  have hcard_rest : #A_rest ≤ #B := Finset.card_le_card hrest_sub
  change #A ≤ #B + #(goodPermutations H hr hn); omega

end LeafStep

section Witnesses

private lemma card_filter_markedStates_complete_fin3_eq_two :
    #((markedStates (TauCeti.UniformHypergraph.complete 2 (Fin 3)) (by decide)
      (by decide)).filter fun s ↦ s.2 = 2) = 6 := by
  have hbij :
      #((markedStates (TauCeti.UniformHypergraph.complete 2 (Fin 3)) (by decide)
          (by decide)).filter fun s ↦ s.2 = 2) =
        #(Finset.univ : Finset (Fin (Fintype.card (Fin 3)) ≃ Fin 3)) := by
    symm
    refine Finset.card_bij (fun π _ ↦ (π, 2)) ?_ ?_ ?_
    · intro π _
      have h12 : (2 - 1 : ℕ) ≤ (2 : Fin (Fintype.card (Fin 3))).1 := by decide
      refine Finset.mem_filter.mpr ⟨mem_markedStates_iff.mpr ⟨h12, ?_⟩, rfl⟩
      rw [TauCeti.UniformHypergraph.mem_edges_complete]
      exact insert_permShadowSet_card (by decide) (by decide) π h12
    · intro π₁ _ π₂ _ hEq; exact (Prod.ext_iff.mp hEq).1
    · rintro ⟨π, j⟩ hs; rcases Finset.mem_filter.mp hs with ⟨_, rfl⟩
      exact ⟨π, Finset.mem_univ π, rfl⟩
  rw [hbij, Finset.card_univ,
    Fintype.card_equiv (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv, Fintype.card_fin]
  decide

/-- Concrete `Fin 3` witness exercising `goodStateCount_singleEdge` and exact equality in
`goodStateCount_le_insertEdge_add`: for `H = complete 2 (Fin 3)`, attaching leaf `{1, 2}` to the
one-edge tree `{{0, 1}}` yields `12 = 6 + 6`. -/
theorem fin3_singleEdge_leaf_witness :
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 3)
    let S := (TauCeti.UniformHypergraph.empty 2 (Fin 3)).insertEdge {0, 1} (by decide)
    let T := S.insertEdge {1, 2} (by decide)
    goodStateCount H (by decide) (by decide) S {0, 1} = 12 ∧
      goodStateCount H (by decide) (by decide) T {1, 2} = 6 ∧
      #(goodPermutations H (by decide) (by decide)) = 6 ∧
      goodStateCount H (by decide) (by decide) S {0, 1} =
        goodStateCount H (by decide) (by decide) T {1, 2} +
          #(goodPermutations H (by decide) (by decide)) := by
  intro H S T
  have hw := complete_two_fin3_markedStates_witness; dsimp only at hw
  have hS_edges : S.edges = ({({0, 1} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    rw [TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_empty]; rfl
  have hS_cnt : goodStateCount H (by decide) (by decide) S {0, 1} = 12 := by
    rw [goodStateCount_singleEdge H (by decide) (by decide) hS_edges]; exact hw.2.2.2
  have hT_edges : T.edges = ({{1, 2}, {0, 1}} : Finset (Finset (Fin 3))) := by
    rw [TauCeti.UniformHypergraph.edges_insertEdge, hS_edges]
  have hT_bi : T.edges.biUnion id = Finset.univ := by rw [hT_edges]; decide
  let u : Fin 2 → Fin 3 := fun i ↦ if i.1 = 0 then 1 else 2
  have hu_inj : Function.Injective u := by decide
  have hu_im : Finset.univ.image u = {1, 2} := by decide
  have heT : ({1, 2} : Finset (Fin 3)) ∈ T.edges := by
    rw [hT_edges]; exact Finset.mem_insert_self _ _
  have hset_eq :
      goodOrderedStates H (by decide) (by decide) T u =
        (markedStates H (by decide) (by decide)).filter fun s ↦ s.2 = 2 := by
    ext ⟨π, j⟩; rw [mem_goodOrderedStates_iff, isGoodOrderedState_iff, Finset.mem_filter]
    constructor
    · rintro ⟨hs_mk, φ, hφ_inj, -, hφ_pref, -⟩; refine ⟨hs_mk, ?_⟩
      have hcard_le : #(T.edges.biUnion id) ≤ #(permPrefixVerts π j) := by
        rw [← Finset.card_image_of_injOn hφ_inj]
        exact Finset.card_le_card fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hφ_pref x hx
      rw [hT_bi, Finset.card_univ, Fintype.card_fin, card_permPrefixVerts] at hcard_le
      have hj_lt : j.1 < 3 := by simpa [Fintype.card_fin] using j.2
      have h2 : (2 : Fin (Fintype.card (Fin 3))).1 = 2 := by decide
      exact Fin.ext (by dsimp only; omega)
    · rintro ⟨hs_mk, rfl⟩; refine ⟨hs_mk, ?_⟩
      let φ : Fin 3 → Fin 3 := fun x ↦ if x = 1 then π 0 else if x = 2 then π 2 else π 1
      have hφ_inj : Function.Injective φ := by
        intro x₁ x₂ hEq; fin_cases x₁ <;> fin_cases x₂ <;> simp only [φ] at hEq
        all_goals first | rfl | exact absurd (Fin.ext_iff.mp (π.injective hEq)) (by decide)
      refine ⟨φ, hφ_inj.injOn, ?_, ?_, ?_, ?_⟩
      · intro f hf
        rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_image_of_injective f hφ_inj]
        exact T.edge_card f hf
      · intro x _; dsimp only; rw [mem_permPrefixVerts_iff]
        have hlt : (π.symm (φ x)).1 < 3 := by simpa [Fintype.card_fin] using (π.symm (φ x)).2
        have h2 : (2 : Fin (Fintype.card (Fin 3))).1 = 2 := by decide
        exact Fin.le_def.mpr (by rw [h2]; omega)
      · intro i; fin_cases i; simp [u, φ]
      · simp [u, φ]
  have hT_cnt : goodStateCount H (by decide) (by decide) T {1, 2} = 6 := by
    rw [goodStateCount_eq_card_goodOrderedStates H (by decide) (by decide) heT hu_inj hu_im,
      hset_eq]
    exact card_filter_markedStates_complete_fin3_eq_two
  refine ⟨hS_cnt, hT_cnt, hw.2.2.1, ?_⟩
  rw [hS_cnt, hT_cnt, hw.2.2.1]

end Witnesses

end KalaiTightTrees
