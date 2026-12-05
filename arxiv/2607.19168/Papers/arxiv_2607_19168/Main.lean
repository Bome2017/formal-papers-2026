module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omran Ahmadi, Hassan Norouzi, "On the Slice
   Rank of Tensors in P-Echelon Form", arXiv:2607.19168, https://arxiv.org/abs/2607.19168.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19168.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Slice Rank of Tensors in `P`-Echelon Form

This module formalizes the main theorems and supporting lemmas of Ahmadi and Norouzi (2026),
*On the Slice Rank of Tensors in `P`-Echelon Form* (`arXiv:2607.19168`), in Lean with standard
axioms:

1. **Diagonal Tensor Slice Rank and Order-One Counterexample**:
   - `diagonalTensor_finOne_counterexample` and `exists_diagonalTensor_finOne_sliceRank_ne_card`:
     explicit counterexamples at order `d = 1` where every nowhere-zero `1`-tensor is vacuously
     diagonal yet has slice rank `1 < |A|` when `2 ≤ |A|`.
   - `diagonalTensor_sliceRank`: Tao's diagonal tensor slice-rank identity `tensorSliceRank T = |A|`
     for order `2 ≤ d`.
2. **Sawin–Tao Maximal-Support Lemma and Coordinate Order Assignment**:
   - `sawinTao_cover_lemma`: Sawin–Tao's functional maximal-support covering bound for
     `d`-tensors (`1 ≤ d`) over finite linearly ordered sets and a field.
   - `exists_coordOrder_of_not_isIsolated`: if `2 ≤ d` and the Hasse diagram of a poset
     `P` on `Fin d` has no isolated vertex, assigning dual orders to maximal elements of `P` and
     original orders to non-maximal elements ensures that every `P`-echelon tuple `x` with
     `diagTuple d a ⪯ x` satisfies `x = diagTuple d a`.
3. **Full Slice Rank of `P`-Echelon Tensors**:
   - `sliceRank_eq_card_of_isTensorPEchelon` and `main_theorem_intro` (together with even- and
     odd-order specializations `sliceRank_pechelon_even` and `sliceRank_pechelon_odd`): if `2 ≤ d`,
     the Hasse diagram of `P` on `Fin d` has no isolated vertex, `A` is finite and linearly ordered,
     and `T : (Fin d → A) → F` is in `P`-echelon form with nonzero diagonal entries, then
     `tensorSliceRank T = Fintype.card A`.
4. **Intended-Domain Non-Vacuity Witnesses**:
   - `witness_oddOrder_nonDiagonal_pechelon` (odd order `d = 3`, non-diagonal `P`-echelon tensor)
     and `witness_disconnectedHasse_nonDiagonal_pechelon` (`d = 4`, disconnected Hasse diagram with
     no isolated vertices, non-diagonal `P`-echelon tensor).

## Main declarations

* `Papers.arxiv_2607_19168.diagonalTensor_finOne_counterexample`
* `Papers.arxiv_2607_19168.exists_diagonalTensor_finOne_sliceRank_ne_card`
* `Papers.arxiv_2607_19168.diagonalTensor_sliceRank`
* `Papers.arxiv_2607_19168.sawinTao_cover_lemma`
* `Papers.arxiv_2607_19168.exists_coordOrder_of_not_isIsolated`
* `Papers.arxiv_2607_19168.sliceRank_eq_card_of_isTensorPEchelon`
* `Papers.arxiv_2607_19168.main_theorem_intro`
* `Papers.arxiv_2607_19168.sliceRank_pechelon_even`
* `Papers.arxiv_2607_19168.sliceRank_pechelon_odd`
* `Papers.arxiv_2607_19168.witness_oddOrder_nonDiagonal_pechelon`
* `Papers.arxiv_2607_19168.witness_disconnectedHasse_nonDiagonal_pechelon`

## Source correspondence

* Ahmadi and Norouzi (2026), *On the Slice Rank of Tensors in `P`-Echelon Form*
  (`arXiv:2607.19168`):
  - Section 1, diagonal tensor slice-rank lemma:
    `diagonalTensor_sliceRank` (with order-one counterexample
    `diagonalTensor_finOne_counterexample`).
  - Section 1, Main theorem: `main_theorem_intro`,
    `sliceRank_pechelon_even`, `sliceRank_pechelon_odd`.
  - Section 2, Sawin–Tao lemma: `sawinTao_cover_lemma`.
  - Section 2, coordinate order-assignment lemma:
    `exists_coordOrder_of_not_isIsolated`.
  - Section 2, main theorem:
    `sliceRank_eq_card_of_isTensorPEchelon`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_19168

/-! ### 1. Diagonal Tensors and Order-One Counterexamples -/

/-- Counterexample at order `d = 1` showing that a diagonal `1`-tensor with nonzero diagonal
entries can have slice rank strictly smaller than `Fintype.card A`: on `Fin 1 → Fin 2` over `ℚ`,
the constant tensor `1` is diagonal with nonzero diagonal entries yet has `tensorSliceRank = 1`. -/
theorem diagonalTensor_finOne_counterexample :
    let T : (Fin 1 → Fin 2) → ℚ := fun _ ↦ 1
    IsDiagonalTensor T ∧ (∀ a : Fin 2, T (diagTuple 1 a) ≠ 0) ∧
      tensorSliceRank T ≠ Fintype.card (Fin 2) := by
  intro T
  have hdiag : IsDiagonalTensor T := fun x _ i j ↦ congrArg x (Subsingleton.elim i j)
  have hnonzero : ∀ a : Fin 2, T (diagTuple 1 a) ≠ 0 := fun _ ↦ one_ne_zero
  have hslice : IsTensorSlice T :=
    ⟨0, (fun _ ↦ 1), (fun _ ↦ 1), fun x ↦ by simp [T]⟩
  have hne : T ≠ 0 := fun h ↦ one_ne_zero (congrFun h (fun _ ↦ 0))
  have hrank : tensorSliceRank T = 1 := tensorSliceRank_eq_one_of_isTensorSlice hslice hne
  refine ⟨hdiag, hnonzero, ?_⟩
  rw [hrank, Fintype.card_fin]
  omega

/-- General order-one counterexample: for any finite type `A` with `2 ≤ Fintype.card A` and any
field `F`, the constant tensor `1` on `Fin 1 → A` is diagonal with nonzero diagonal entries yet
has `tensorSliceRank T = 1 ≠ Fintype.card A`. -/
theorem exists_diagonalTensor_finOne_sliceRank_ne_card {A F : Type*}
    [Fintype A] [Field F] (hA : 2 ≤ Fintype.card A) :
    ∃ T : (Fin 1 → A) → F,
      IsDiagonalTensor T ∧ (∀ a : A, T (diagTuple 1 a) ≠ 0) ∧
        tensorSliceRank T ≠ Fintype.card A := by
  let T : (Fin 1 → A) → F := fun _ ↦ 1
  have hdiag : IsDiagonalTensor T := fun x _ i j ↦ congrArg x (Subsingleton.elim i j)
  have hnonzero : ∀ a : A, T (diagTuple 1 a) ≠ 0 := fun _ ↦ one_ne_zero
  have hslice : IsTensorSlice T :=
    ⟨0, (fun _ ↦ 1), (fun _ ↦ 1), fun x ↦ by simp [T]⟩
  have hne : T ≠ 0 := fun h ↦ by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    exact one_ne_zero (congrFun h (fun _ ↦ a))
  have hrank : tensorSliceRank T = 1 := tensorSliceRank_eq_one_of_isTensorSlice hslice hne
  refine ⟨T, hdiag, hnonzero, ?_⟩
  omega

/-- **Tao's Diagonal Tensor Slice-Rank Lemma** (for `2 ≤ d`): over any field `F`, if
`T : (Fin d → A) → F` is a diagonal `d`-tensor (`2 ≤ d`) with nonzero diagonal entries on a
finite type `A`, then `tensorSliceRank T = Fintype.card A`. -/
theorem diagonalTensor_sliceRank {d : ℕ} (hd : 2 ≤ d) {A F : Type*}
    [Fintype A] [Field F] {T : (Fin d → A) → F}
    (hdiag : IsDiagonalTensor T) (hnonzero : ∀ a : A, T (diagTuple d a) ≠ 0) :
    let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    tensorSliceRank T = Fintype.card A := by
  let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  simpa [Fintype.card_fin] using
    tensorSliceRank_diag_eq_card (by simpa [Fintype.card_fin] using hd) hnonzero hdiag

/-! ### 2. Sawin–Tao Lemma and Coordinate Order Assignment -/

/-- **Sawin–Tao Maximal-Support Cover Lemma**: for `1 ≤ d`, finite linearly ordered coordinate
types `A i` (`i : Fin d`), a field `F`, and a tensor `T : (∀ i : Fin d, A i) → F`, the slice rank
of `T` is bounded below by the minimum total `j`-projection cardinality of a cover of
`maxTensorSupport T` by `d` subsets `C j`. -/
theorem sawinTao_cover_lemma {d : ℕ} (hd : 1 ≤ d)
    {A : Fin d → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {F : Type*} [Field F] (T : (∀ i : Fin d, A i) → F) :
    let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    sInf {n : ℕ | ∃ C : Fin d → Finset (∀ i : Fin d, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin d, ((C j).image (fun x ↦ x j)).card} ≤ tensorSliceRank T := by
  let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  exact sInf_cover_maxTensorSupport_le_tensorSliceRank T

/-- **Coordinate Order Assignment Lemma**: let `P` be a partial order on `Fin d` (`2 ≤ d`) whose
Hasse diagram has no isolated vertex, and let `A` be a linearly ordered type. Assigning the dual
order (`true`) to each maximal element of `P` and the original order (`false`) to each non-maximal
element of `P` ensures that every `P`-echelon tuple `x : Fin d → A` dominating `diagTuple d a` in
the resulting product order equals `diagTuple d a`. -/
theorem exists_coordOrder_of_not_isIsolated {d : ℕ} (hd : 2 ≤ d)
    (P : PartialOrder (Fin d))
    (hiso : ∀ v : Fin d, ¬ (hasseDiagram P).IsIsolated v)
    {A : Type*} [LinearOrder A] :
    ∃ rev : Fin d → Bool,
      ∀ (a : A) (x : Fin d → A),
        IsPEchelon P x →
        (∀ j : Fin d, orientedRel (rev j) (diagTuple d a j) (x j)) →
        x = diagTuple d a := by
  classical
  have hpos : 0 < d := by omega
  let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hpos
  let isMaxP : Fin d → Prop := fun j ↦ ∀ k : Fin d, P.le j k → P.le k j
  let rev : Fin d → Bool := fun j ↦ decide (isMaxP j)
  refine ⟨rev, fun a x hx hax ↦ ?_⟩
  ext j
  simp only [diagTuple_apply]
  by_cases hj : isMaxP j
  · have hrev_j : rev j = true := decide_eq_true hj
    have hxj_le : x j ≤ a := by
      simpa [rev, hrev_j] using hax j
    have hnot_iso : ∃ k : Fin d, (hasseDiagram P).Adj j k := by
      by_contra hno
      push Not at hno
      exact hiso j hno
    obtain ⟨k, hadj⟩ := hnot_iso
    rw [hasseDiagram_adj] at hadj
    have hkj : @CovBy (Fin d) P.toLT k j := by
      rcases hadj with hjk | hkj
      · have hlt : P.lt j k := @CovBy.lt (Fin d) P.toLT j k hjk
        obtain ⟨hle, hnle⟩ := (@lt_iff_le_not_ge (Fin d) P.toPreorder j k).mp hlt
        exact absurd (hj k hle) hnle
      · exact hkj
    have hlt_kj : P.lt k j := @CovBy.lt (Fin d) P.toLT k j hkj
    obtain ⟨hkj_le, hjk_nle⟩ := (@lt_iff_le_not_ge (Fin d) P.toPreorder k j).mp hlt_kj
    have hk_nmax : ¬ isMaxP k := fun hmax ↦ hjk_nle (hmax j hkj_le)
    have hrev_k : rev k = false := decide_eq_false hk_nmax
    have ha_le_xk : a ≤ x k := by
      simpa [rev, hrev_k] using hax k
    have hxk_le_xj : x k ≤ x j := hx k j hkj_le
    exact le_antisymm hxj_le (ha_le_xk.trans hxk_le_xj)
  · have hrev_j : rev j = false := decide_eq_false hj
    have ha_le_xj : a ≤ x j := by
      simpa [rev, hrev_j] using hax j
    obtain ⟨m, hjm, hm_max⟩ :=
      @Finset.exists_le_maximal (Fin d) P.toPreorder j Finset.univ (Finset.mem_univ j)
    have hm_isMax : isMaxP m := fun k hmk ↦ hm_max.2 (Finset.mem_univ k) hmk
    have hrev_m : rev m = true := decide_eq_true hm_isMax
    have hxm_le : x m ≤ a := by
      simpa [rev, hrev_m] using hax m
    have hxj_le_xm : x j ≤ x m := hx j m hjm
    exact le_antisymm (hxj_le_xm.trans hxm_le) ha_le_xj

/-! ### 3. Main Theorem: Full Slice Rank of `P`-Echelon Tensors -/

/-- **Main Theorem (Slice Rank of `P`-Echelon Tensors)**: let `2 ≤ d`, let `P` be a partial
order on `Fin d` whose Hasse diagram has no isolated vertex, let `A` be a finite linearly ordered
type, and let `F` be a field. If `T : (Fin d → A) → F` is in `P`-echelon form and has nonzero
diagonal entries (`T (diagTuple d a) ≠ 0` for all `a : A`), then
`tensorSliceRank T = Fintype.card A`. -/
theorem sliceRank_eq_card_of_isTensorPEchelon {d : ℕ} (hd : 2 ≤ d)
    (P : PartialOrder (Fin d))
    (hiso : ∀ v : Fin d, ¬ (hasseDiagram P).IsIsolated v)
    {A : Type*} [Fintype A] [LinearOrder A]
    {F : Type*} [Field F]
    {T : (Fin d → A) → F}
    (hpech : IsTensorPEchelon P T)
    (hdiag : ∀ a : A, T (diagTuple d a) ≠ 0) :
    let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    tensorSliceRank T = Fintype.card A := by
  classical
  let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  refine le_antisymm (tensorSliceRank_le_card T) ?_
  obtain ⟨rev, hrev⟩ := exists_coordOrder_of_not_isIsolated hd P hiso (A := A)
  let B : Fin d → Type _ := fun j ↦ OrientedCoord A (rev j)
  let φ : ∀ j : Fin d, A ≃ B j := fun j ↦ orientedCoordEquiv A (rev j)
  let T' : (∀ j : Fin d, B j) → F := fun y ↦ T (fun j ↦ (φ j).symm (y j))
  have hrank : tensorSliceRank T' = tensorSliceRank T :=
    tensorSliceRank_comp_coordEquiv (fun j ↦ (φ j).symm) T
  obtain ⟨C, hU, hcard⟩ := exists_cover_maxTensorSupport_le_tensorSliceRank T'
  let diagB : A → ∀ j : Fin d, B j := fun a j ↦ φ j a
  have hdiag_mem : ∀ a : A, diagB a ∈ maxTensorSupport T' := by
    intro a
    rw [mem_maxTensorSupport]
    refine ⟨?_, fun y hyT hle ↦ ?_⟩
    · have harg : (fun j : Fin d ↦ (φ j).symm (diagB a j)) = diagTuple d a := by
        ext j
        simp [diagB]
      simpa [T', harg] using hdiag a
    · let x : Fin d → A := fun j ↦ (φ j).symm (y j)
      have hx_pech : IsPEchelon P x := hpech x hyT
      have hax : ∀ j : Fin d, orientedRel (rev j) (diagTuple d a j) (x j) := by
        intro j
        rw [orientedRel_iff_orientedCoord_le]
        simpa [diagB, φ, x] using hle j
      have hx_eq : x = diagTuple d a := hrev a x hx_pech hax
      ext j
      have hxj : (φ j).symm (y j) = a := by simpa [x] using congrFun hx_eq j
      exact (φ j).symm.injective (by simpa [diagB] using hxj)
  have hsub : (Finset.univ : Finset A) ⊆
      Finset.univ.biUnion (fun j : Fin d ↦
        ((C j).image (fun y ↦ y j)).map (φ j).symm.toEmbedding) := by
    intro a _
    have ha_max : diagB a ∈ Finset.univ.biUnion C := by
      rw [hU]
      exact hdiag_mem a
    obtain ⟨j, _, hjC⟩ := Finset.mem_biUnion.mp ha_max
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_map.mpr ⟨diagB a j, ?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨diagB a, hjC, rfl⟩
    · simp [diagB]
  calc Fintype.card A
      = (Finset.univ : Finset A).card := rfl
    _ ≤ (Finset.univ.biUnion (fun j : Fin d ↦
          ((C j).image (fun y ↦ y j)).map (φ j).symm.toEmbedding)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin d, (((C j).image (fun y ↦ y j)).map (φ j).symm.toEmbedding).card :=
        Finset.card_biUnion_le
    _ = ∑ j : Fin d, ((C j).image (fun y ↦ y j)).card :=
        Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
    _ ≤ tensorSliceRank T' := hcard
    _ = tensorSliceRank T := hrank

/-- **Introduction Main Theorem**: every `d`-tensor (`2 ≤ d`) in `P`-echelon form with nonzero
diagonal entries, where the Hasse diagram of `P` on `Fin d` has no isolated vertex, has slice rank
`Fintype.card A` regardless of the parity of `d`. -/
theorem main_theorem_intro {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [LinearOrder A]
    {F : Type*} [Field F]
    (P : PartialOrder (Fin d))
    (hiso : ∀ v : Fin d, ¬ (hasseDiagram P).IsIsolated v)
    {T : (Fin d → A) → F}
    (hpech : IsTensorPEchelon P T)
    (hdiag : ∀ a : A, T (diagTuple d a) ≠ 0) :
    let instNonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    tensorSliceRank T = Fintype.card A :=
  sliceRank_eq_card_of_isTensorPEchelon hd P hiso hpech hdiag

/-- Even-order specialization of the main theorem (`d = 2 * k` with `1 ≤ k`). -/
theorem sliceRank_pechelon_even {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Fintype A] [LinearOrder A]
    {F : Type*} [Field F]
    (P : PartialOrder (Fin (2 * k)))
    (hiso : ∀ v : Fin (2 * k), ¬ (hasseDiagram P).IsIsolated v)
    {T : (Fin (2 * k) → A) → F}
    (hpech : IsTensorPEchelon P T)
    (hdiag : ∀ a : A, T (diagTuple (2 * k) a) ≠ 0) :
    let instNonempty : Nonempty (Fin (2 * k)) := Fin.pos_iff_nonempty.mp (by omega)
    tensorSliceRank T = Fintype.card A :=
  sliceRank_eq_card_of_isTensorPEchelon (by omega) P hiso hpech hdiag

/-- Odd-order specialization of the main theorem (`d = 2 * k + 1` with `1 ≤ k`). -/
theorem sliceRank_pechelon_odd {k : ℕ} (hk : 1 ≤ k)
    {A : Type*} [Fintype A] [LinearOrder A]
    {F : Type*} [Field F]
    (P : PartialOrder (Fin (2 * k + 1)))
    (hiso : ∀ v : Fin (2 * k + 1), ¬ (hasseDiagram P).IsIsolated v)
    {T : (Fin (2 * k + 1) → A) → F}
    (hpech : IsTensorPEchelon P T)
    (hdiag : ∀ a : A, T (diagTuple (2 * k + 1) a) ≠ 0) :
    let instNonempty : Nonempty (Fin (2 * k + 1)) := Fin.pos_iff_nonempty.mp (by omega)
    tensorSliceRank T = Fintype.card A :=
  sliceRank_eq_card_of_isTensorPEchelon (by omega) P hiso hpech hdiag

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

@[instance_reducible]
private def starPosetThree : PartialOrder (Fin 3) where
  le r s := r = s ∨ (r = 0 ∧ (s = 1 ∨ s = 2))
  lt r s := r = 0 ∧ (s = 1 ∨ s = 2)
  le_refl r := Or.inl rfl
  le_trans r s t hrs hst := by
    fin_cases r <;> fin_cases s <;> fin_cases t <;> revert hrs hst <;> decide
  lt_iff_le_not_ge r s := by
    fin_cases r <;> fin_cases s <;> decide
  le_antisymm r s hrs hsr := by
    fin_cases r <;> fin_cases s <;> revert hrs hsr <;> decide

private lemma starPosetThree_covBy_zero_one : @CovBy (Fin 3) starPosetThree.toLT 0 1 := by
  refine ⟨⟨rfl, Or.inl rfl⟩, fun c h0c hc1 ↦ ?_⟩
  rcases hc1 with ⟨rfl, _⟩
  rcases h0c with ⟨_, h | h⟩ <;> cases h

private lemma starPosetThree_covBy_zero_two : @CovBy (Fin 3) starPosetThree.toLT 0 2 := by
  refine ⟨⟨rfl, Or.inr rfl⟩, fun c h0c hc2 ↦ ?_⟩
  rcases hc2 with ⟨rfl, _⟩
  rcases h0c with ⟨_, h | h⟩ <;> cases h

/-- Non-vacuity witness for odd tensor order (`d = 3`): on `Fin 3 → Fin 2` over `ℚ` with the
star poset `0 <_P 1, 0 <_P 2`, the non-diagonal `P`-echelon indicator tensor satisfies every
hypothesis of the main theorem and has `tensorSliceRank = 2`. -/
theorem witness_oddOrder_nonDiagonal_pechelon :
    ∃ (P : PartialOrder (Fin 3)) (T : (Fin 3 → Fin 2) → ℚ),
      (∀ v : Fin 3, ¬ (hasseDiagram P).IsIsolated v) ∧
      IsTensorPEchelon P T ∧
      ¬ IsDiagonalTensor T ∧
      (∀ a : Fin 2, T (diagTuple 3 a) ≠ 0) ∧
      tensorSliceRank T = 2 := by
  classical
  let T : (Fin 3 → Fin 2) → ℚ := fun x ↦ if IsPEchelon starPosetThree x then 1 else 0
  have hiso : ∀ v : Fin 3, ¬ (hasseDiagram starPosetThree).IsIsolated v := by
    intro v hv
    fin_cases v
    · exact hv 1 (Or.inl starPosetThree_covBy_zero_one)
    · exact hv 0 (Or.inr starPosetThree_covBy_zero_one)
    · exact hv 0 (Or.inr starPosetThree_covBy_zero_two)
  have hpech : IsTensorPEchelon starPosetThree T := by
    intro x hx
    dsimp only [T] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx
  have hndiag : ¬ IsDiagonalTensor T := by
    intro hdiag
    let x011 : Fin 3 → Fin 2 := ![0, 1, 1]
    have hx_pech : IsPEchelon starPosetThree x011 := by
      intro r s hrs
      rcases hrs with rfl | ⟨rfl, rfl | rfl⟩
      · exact le_rfl
      · exact Fin.zero_le _
      · exact Fin.zero_le _
    have hx_ne : T x011 ≠ 0 := by
      dsimp only [T]
      rw [ite_eq_left hx_pech]
      exact one_ne_zero
    have heq : x011 0 = x011 1 := hdiag x011 hx_ne 0 1
    simp [x011] at heq
  have hdiag : ∀ a : Fin 2, T (diagTuple 3 a) ≠ 0 := fun a ↦ by
    dsimp only [T]
    rw [ite_eq_left (isPEchelon_diagTuple starPosetThree a)]
    exact one_ne_zero
  have hrank : tensorSliceRank T = 2 := by
    simpa [Fintype.card_fin] using
      sliceRank_eq_card_of_isTensorPEchelon (by decide) starPosetThree hiso hpech hdiag
  exact ⟨starPosetThree, T, hiso, hpech, hndiag, hdiag, hrank⟩

@[instance_reducible]
private def matchingPosetFour : PartialOrder (Fin 4) where
  le r s := r = s ∨ (r = 0 ∧ s = 1) ∨ (r = 2 ∧ s = 3)
  lt r s := (r = 0 ∧ s = 1) ∨ (r = 2 ∧ s = 3)
  le_refl r := Or.inl rfl
  le_trans r s t hrs hst := by
    fin_cases r <;> fin_cases s <;> fin_cases t <;> revert hrs hst <;> decide
  lt_iff_le_not_ge r s := by
    fin_cases r <;> fin_cases s <;> decide
  le_antisymm r s hrs hsr := by
    fin_cases r <;> fin_cases s <;> revert hrs hsr <;> decide

private lemma matchingPosetFour_covBy_01 : @CovBy (Fin 4) matchingPosetFour.toLT 0 1 := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun c h0c hc1 ↦ ?_⟩
  rcases hc1 with ⟨rfl, _⟩ | ⟨rfl, h⟩
  · rcases h0c with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · cases h

private lemma matchingPosetFour_covBy_23 : @CovBy (Fin 4) matchingPosetFour.toLT 2 3 := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, fun c h2c hc3 ↦ ?_⟩
  rcases hc3 with ⟨rfl, h⟩ | ⟨rfl, _⟩
  · cases h
  · rcases h2c with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

/-- Non-vacuity witness for disconnected Hasse diagrams without isolated vertices: on
`Fin 4 → Fin 2` over `ZMod 3` with the disjoint-edges poset `0 <_P 1, 2 <_P 3`, the Hasse diagram
is disconnected yet has no isolated vertex, and the non-diagonal `P`-echelon indicator tensor has
`tensorSliceRank = 2`. -/
theorem witness_disconnectedHasse_nonDiagonal_pechelon :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (P : PartialOrder (Fin 4)) (T : (Fin 4 → Fin 2) → ZMod 3),
      (∀ v : Fin 4, ¬ (hasseDiagram P).IsIsolated v) ∧
      ¬ (hasseDiagram P).Connected ∧
      IsTensorPEchelon P T ∧
      ¬ IsDiagonalTensor T ∧
      (∀ a : Fin 2, T (diagTuple 4 a) ≠ 0) ∧
      tensorSliceRank T = 2 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T : (Fin 4 → Fin 2) → ZMod 3 := fun x ↦ if IsPEchelon matchingPosetFour x then 1 else 0
  have hiso : ∀ v : Fin 4, ¬ (hasseDiagram matchingPosetFour).IsIsolated v := by
    intro v hv
    fin_cases v
    · exact hv 1 (Or.inl matchingPosetFour_covBy_01)
    · exact hv 0 (Or.inr matchingPosetFour_covBy_01)
    · exact hv 3 (Or.inl matchingPosetFour_covBy_23)
    · exact hv 2 (Or.inr matchingPosetFour_covBy_23)
  have hdisc : ¬ (hasseDiagram matchingPosetFour).Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn 0 2
    have hcomp : ∀ u v : Fin 4, (hasseDiagram matchingPosetFour).Adj u v →
        (u.val ≤ 1 ↔ v.val ≤ 1) := by
      intro u v huv
      rw [hasseDiagram_adj] at huv
      rcases huv with ⟨huv, _⟩ | ⟨hvu, _⟩
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases hvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hwalk : ∀ {u v : Fin 4}, (hasseDiagram matchingPosetFour).Walk u v →
        (u.val ≤ 1 ↔ v.val ≤ 1) := by
      intro u v p
      induction p with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hcomp _ _ hadj).trans ih
    have h02 := (hwalk w).mp (by decide : (0 : Fin 4).val ≤ 1)
    exact absurd h02 (by decide)
  have hpech : IsTensorPEchelon matchingPosetFour T := by
    intro x hx
    dsimp only [T] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx
  have hndiag : ¬ IsDiagonalTensor T := by
    intro hdiag
    let x0100 : Fin 4 → Fin 2 := ![0, 1, 0, 0]
    have hx_pech : IsPEchelon matchingPosetFour x0100 := by
      intro r s hrs
      rcases hrs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · exact Fin.zero_le _
      · exact le_rfl
    have hx_ne : T x0100 ≠ 0 := by
      dsimp only [T]
      rw [ite_eq_left hx_pech]
      exact one_ne_zero
    have heq : x0100 0 = x0100 1 := hdiag x0100 hx_ne 0 1
    simp [x0100] at heq
  have hdiag : ∀ a : Fin 2, T (diagTuple 4 a) ≠ 0 := fun a ↦ by
    dsimp only [T]
    rw [ite_eq_left (isPEchelon_diagTuple matchingPosetFour a)]
    exact one_ne_zero
  have hrank : tensorSliceRank T = 2 := by
    simpa [Fintype.card_fin] using
      sliceRank_eq_card_of_isTensorPEchelon (by decide) matchingPosetFour hiso hpech hdiag
  exact ⟨matchingPosetFour, T, hiso, hdisc, hpech, hndiag, hdiag, hrank⟩

end Papers.arxiv_2607_19168

end
