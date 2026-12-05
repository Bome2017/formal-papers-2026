module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.TransferMatrix
public import Papers.arxiv_2610_20006.EventSequences
public import Papers.arxiv_2610_20006.WordWeights
public import Papers.arxiv_2610_20006.StokesProjection
public import Mathlib.Data.List.Rotate

import Mathlib.Tactic.FinCases

/-!
# Higher-Grade Ordering Degeneracy and Multi-Well Embeddings

Formalizes the concrete ordering-degeneracy witnesses and multi-well embeddings of Section 8.3
(`subsec:tripleHigher`, `fig:twoWords`, Eqs. `eq:twABExcursionsExample`--
`eq:tripleSameRootPhysicalAlias`) of Behtash and Kamata (`arXiv:2610.20006v1`):

* Elementary triple-well excursions $\mathsf{x}: 2 \to 1 \to 2$ and
  $\mathsf{y}: 2 \to 3 \to 2$, the grade-6 ordering-degenerate pair $\varpi_1 = \mathsf{yyxyyx}$
  and $\varpi_2 = \mathsf{yxyyyx}$, rotation/reversal inequivalence, identical counts
  $\mathbf{k} = (2, 4)$, $\mathbf{R} = (2, 2, 4)$, $\mathbf{X} = (0, 4, 0)$, identical
  `perPoly` and rooted channel products $\mathcal{A}_\varsigma(\varpi_1) =
  \mathcal{A}_\varsigma(\varpi_2)$, distinct cyclic symmetry factors ($\mathsf{s} = 2$ vs. $1$),
  and strictness $\mathcal{V}_{\mathrm{coeff}}^{(K)} \subsetneq \mathcal{V}_{\mathrm{spec}}^{(K,
  \pm)}$ on the `AttTensor` realization (`localAttTensor_threeStage_strict_tripleWell`).
* Primitive grade-7 triple-well pair $\mathsf{xyxyyyy}$ and $\mathsf{xyyxyyy}$, and primitive
  grade-5 four-well pair $w_A = (1, 2, 3, 2, 3, 2, 3, 4, 3, 2)$ and
  $w_B = (1, 2, 3, 2, 3, 4, 3, 2, 3, 2)$.
* Canonical consecutive-block embedding `embedBlock` showing that ordering degeneracy and
  three-stage filtration strictness persist for every $N \ge 3$ once grade 6 is included
  (`multiWell_ordering_degeneracy_ge_three`, `localAttTensor_threeStage_strict_ge_three`).

## Source correspondence

`arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`: Section 8.3 (`subsec:tripleHigher`,
Eqs. `eq:twABExcursionsExample`--`eq:tripleSameRootPhysicalAlias`, `fig:twoWords`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20006

open Finset

/-! ### Part 1: Rotation Decidability Helper -/

section Helpers

private theorem isRotated_iff_fin {α : Type*} (l₁ l₂ : List α) (hpos : 0 < l₁.length) :
    l₁.IsRotated l₂ ↔ ∃ m : Fin l₁.length, l₁.rotate m.val = l₂ := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % l₁.length, Nat.mod_lt n hpos⟩, ?_⟩
    rw [← List.rotate_mod l₁ n]
  · rintro ⟨m, hm⟩
    exact ⟨m.val, hm⟩

end Helpers

/-! ### Part 2: Triple-Well Excursions, Grade-6 Pair, and Grade-7 Primitive Pair -/

section TripleWellDegeneracy

/-- Elementary excursion $\mathsf{x}: 2 \to 1 \to 2$ represented in 0-based `Fin 3` (`[1, 0]`,
`eq:twABExcursionsExample`). -/
@[expose]
def twExcursionX : List (Fin 3) := [1, 0]

/-- Elementary excursion $\mathsf{y}: 2 \to 3 \to 2$ represented in 0-based `Fin 3` (`[1, 2]`,
`eq:twABExcursionsExample`). -/
@[expose]
def twExcursionY : List (Fin 3) := [1, 2]

/-- Grade-six triple-well word $\varpi_1 = \mathsf{yyxyyx}$ (`eq:twTwoWordsExample`,
`fig:twoWords`). -/
@[expose]
def varpi1 : ClosedEventSeq 3 where
  wells := twExcursionY ++ twExcursionY ++ twExcursionX ++ twExcursionY ++
    twExcursionY ++ twExcursionX
  nonempty := by decide
  step_adj := by decide

/-- Grade-six triple-well word $\varpi_2 = \mathsf{yxyyyx}$ (`eq:twTwoWordsExample`,
`fig:twoWords`). -/
@[expose]
def varpi2 : ClosedEventSeq 3 where
  wells := twExcursionY ++ twExcursionX ++ twExcursionY ++ twExcursionY ++
    twExcursionY ++ twExcursionX
  nonempty := by decide
  step_adj := by decide

theorem varpi1_grade : varpi1.grade = 6 := by decide
theorem varpi2_grade : varpi2.grade = 6 := by decide

/-- $\varpi_1$ and $\varpi_2$ are inequivalent under cyclic rotations and time reversal
(`subsec:tripleHigher`, `fig:twoWords`). -/
theorem varpi1_not_rot_or_rev_varpi2 :
    ¬ varpi1.wells.IsRotated varpi2.wells ∧ ¬ varpi1.wells.IsRotated varpi2.rev.wells := by
  refine ⟨?_, ?_⟩
  · rw [isRotated_iff_fin _ _ varpi1.length_pos]; decide
  · rw [isRotated_iff_fin _ _ varpi1.length_pos]; decide

theorem varpi1_ne_varpi2 : varpi1 ≠ varpi2 := by
  intro h
  exact varpi1_not_rot_or_rev_varpi2.1 (h ▸ ⟨0, by simp⟩)

/-- Exact shared count signature $\mathbf{k} = (2, 4)$, $\mathbf{R} = (2, 2, 4)$,
$\mathbf{X} = (0, 4, 0)$ (`eq:twSameCountsExample`). -/
theorem varpi1_countSignature_explicit :
    varpi1.barrierCount = ![2, 4] ∧ varpi1.reflCount = ![2, 2, 4] ∧
      varpi1.transCount = ![0, 4, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> decide

theorem varpi1_countSignature_eq_varpi2 : varpi1.countSignature = varpi2.countSignature := by
  ext i <;> fin_cases i <;> decide

theorem varpi2_countSignature_explicit :
    varpi2.barrierCount = ![2, 4] ∧ varpi2.reflCount = ![2, 2, 4] ∧
      varpi2.transCount = ![0, 4, 0] := by
  have h := varpi1_countSignature_eq_varpi2
  exact ⟨(ClosedEventSeq.barrierCount_eq_of_countSignature h).symm.trans
      varpi1_countSignature_explicit.1,
    (ClosedEventSeq.reflCount_eq_of_countSignature h).symm.trans
      varpi1_countSignature_explicit.2.1,
    (ClosedEventSeq.transCount_eq_of_countSignature h).symm.trans
      varpi1_countSignature_explicit.2.2⟩

theorem varpi1_perPoly_eq_varpi2 : perPoly varpi1 = perPoly varpi2 :=
  (perPoly_eq_iff_countSignature_eq varpi1 varpi2).mpr varpi1_countSignature_eq_varpi2

theorem varpi1_piWeightPoly_eq_varpi2 : piWeightPoly varpi1 = piWeightPoly varpi2 :=
  piWeightPoly_eq_of_countSignature_eq varpi1_countSignature_eq_varpi2

theorem varpi1_wordPeriod_eq_varpi2 {R : Type*} [CommRing R] (imag : R) (u r : Fin 3 → R)
    (B : Fin 2 → R) :
    wordPeriod imag u r B varpi1 = wordPeriod imag u r B varpi2 :=
  wordPeriod_eq_of_countSignature_eq imag u r B varpi1_countSignature_eq_varpi2

theorem varpi1_firstEvent_eq_varpi2 : varpi1.firstEvent = varpi2.firstEvent := by decide

/-- **Equal rooted transfer-matrix channel operator product** (`eq:tripleSameRootPhysicalAlias`):
$\mathcal{A}_\varsigma(\varpi_1) = \mathcal{A}_\varsigma(\varpi_2)$. -/
theorem varpi1_channelOpProd_eq_varpi2 {R : Type*} [CommRing R] (imag : R) (u r : Fin 3 → R)
    (b : Fin 2 → R) :
    channelOpProd (transferMatrix imag u r b) varpi1.firstEvent varpi1.eventCycleTail =
      channelOpProd (transferMatrix imag u r b) varpi2.firstEvent varpi2.eventCycleTail := by
  rw [channelOpProd_eq_wordPeriod_smul, channelOpProd_eq_wordPeriod_smul,
    varpi1_firstEvent_eq_varpi2, varpi1_wordPeriod_eq_varpi2]

/-- $\varpi_1 = (\mathsf{yyx})^2$ has cyclic symmetry $\mathsf{s}(\varpi_1) = 2$ (non-primitive),
whereas $\varpi_2$ is primitive with $\mathsf{s}(\varpi_2) = 1$ (`subsec:tripleHigher`). -/
theorem varpi_cyclicSymmetry_distinct :
    varpi1.cyclicSymmetry = 2 ∧ ¬ varpi1.IsPrimitive ∧
      varpi2.cyclicSymmetry = 1 ∧ varpi2.IsPrimitive ∧
      varpi1.cyclicClass.card = 6 ∧ varpi2.cyclicClass.card = 12 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h := varpi1.cyclicClass_card_mul_cyclicSymmetry
    have hg : varpi1.grade = 6 := varpi1_grade
    have hs : varpi1.cyclicSymmetry = 2 := by decide
    rw [hg, hs] at h
    omega
  · have h := varpi2.cyclicClass_card_mul_cyclicSymmetry
    have hg : varpi2.grade = 6 := varpi2_grade
    have hs : varpi2.cyclicSymmetry = 1 := by decide
    rw [hg, hs] at h
    omega

/-- Strictness of the third projection stage in the triple well for every $K \ge 6$ and both
lateral sectors (`eq:physicalKernelFiltrationPhysics`, `fig:threeStages`,
`eq:twTwoWordsExample`). -/
theorem localAttTensor_threeStage_strict_tripleWell {K : ℕ} (hK : 6 ≤ K) (σ : Lateral) :
    let HOccMod (w : ClosedEventSeqLe 3 K) := AttTensor w.1.totalReflCount × ℤ
    let HGrpMod (w : ClosedEventSeqLe 3 K) := AttTensor w.1.totalReflCount
    let G (w : ClosedEventSeqLe 3 K) : HOccMod w →ₗ[ℤ] HGrpMod w := LinearMap.fst ℤ _ _
    let n (w : ClosedEventSeqLe 3 K) : HGrpMod w →ₗ[ℤ] ℤ := attTensorCovector w.1.totalReflCount
    vCoeffK G n < vSpecK G n σ := by
  intro HOccMod HGrpMod G n
  let w₁ : ClosedEventSeqLe 3 K := ⟨varpi1, varpi1_grade.symm ▸ hK⟩
  let w₂ : ClosedEventSeqLe 3 K := ⟨varpi2, varpi2_grade.symm ▸ hK⟩
  have hne : w₁ ≠ w₂ := fun h ↦ varpi1_ne_varpi2 (congrArg Subtype.val h)
  exact vCoeffK_lt_vSpecK_of_pair G n σ hne varpi1_countSignature_eq_varpi2
    (upperTensor w₁.1.totalReflCount, (0 : ℤ))
    (upperTensor w₂.1.totalReflCount, (0 : ℤ))
    (by norm_num : (1 : ℤ) ≠ 0)
    (attTensorCovector_upper w₁.1.totalReflCount)
    (attTensorCovector_upper w₂.1.totalReflCount)

/-- First primitive triple-well ordering-degenerate pair at grade 7: $\mathsf{xyxyyyy}$
(`subsec:tripleHigher`). -/
@[expose]
def twPrim1 : ClosedEventSeq 3 where
  wells := twExcursionX ++ twExcursionY ++ twExcursionX ++ twExcursionY ++
    twExcursionY ++ twExcursionY ++ twExcursionY
  nonempty := by decide
  step_adj := by decide

/-- First primitive triple-well ordering-degenerate pair at grade 7: $\mathsf{xyyxyyy}$
(`subsec:tripleHigher`). -/
@[expose]
def twPrim2 : ClosedEventSeq 3 where
  wells := twExcursionX ++ twExcursionY ++ twExcursionY ++ twExcursionX ++
    twExcursionY ++ twExcursionY ++ twExcursionY
  nonempty := by decide
  step_adj := by decide

theorem twPrim_pair_properties :
    twPrim1.grade = 7 ∧ twPrim2.grade = 7 ∧
      twPrim1.IsPrimitive ∧ twPrim2.IsPrimitive ∧
      twPrim1.countSignature = twPrim2.countSignature ∧
      perPoly twPrim1 = perPoly twPrim2 ∧
      ¬ twPrim1.wells.IsRotated twPrim2.wells ∧
      ¬ twPrim1.wells.IsRotated twPrim2.rev.wells := by
  have hsig : twPrim1.countSignature = twPrim2.countSignature := by
    ext i <;> fin_cases i <;> decide
  have hnot1 : ¬ twPrim1.wells.IsRotated twPrim2.wells := by
    rw [isRotated_iff_fin _ _ twPrim1.length_pos]; decide
  have hnot2 : ¬ twPrim1.wells.IsRotated twPrim2.rev.wells := by
    rw [isRotated_iff_fin _ _ twPrim1.length_pos]; decide
  exact ⟨by decide, by decide, by decide, by decide, hsig,
    (perPoly_eq_iff_countSignature_eq twPrim1 twPrim2).mpr hsig, hnot1, hnot2⟩

theorem twPrim1_channelOpProd_eq_twPrim2 {R : Type*} [CommRing R] (imag : R) (u r : Fin 3 → R)
    (b : Fin 2 → R) :
    channelOpProd (transferMatrix imag u r b) twPrim1.firstEvent twPrim1.eventCycleTail =
      channelOpProd (transferMatrix imag u r b) twPrim2.firstEvent twPrim2.eventCycleTail := by
  have hfe : twPrim1.firstEvent = twPrim2.firstEvent := by decide
  have hper := wordPeriod_eq_of_countSignature_eq imag u r (fun e ↦ b e ^ 2)
    twPrim_pair_properties.2.2.2.2.1
  rw [channelOpProd_eq_wordPeriod_smul, channelOpProd_eq_wordPeriod_smul, hfe, hper]

end TripleWellDegeneracy

/-! ### Part 3: Four-Well Primitive Grade-5 Pair -/

section FourWellDegeneracy

/-- Primitive grade-5 four-well sequence $w_A = (1, 2, 3, 2, 3, 2, 3, 4, 3, 2)$ in 0-based
`Fin 4` (`subsec:tripleHigher`). -/
@[expose]
def fourWellWordA : ClosedEventSeq 4 where
  wells := [0, 1, 2, 1, 2, 1, 2, 3, 2, 1]
  nonempty := by decide
  step_adj := by decide

/-- Primitive grade-5 four-well sequence $w_B = (1, 2, 3, 2, 3, 4, 3, 2, 3, 2)$ in 0-based
`Fin 4` (`subsec:tripleHigher`). -/
@[expose]
def fourWellWordB : ClosedEventSeq 4 where
  wells := [0, 1, 2, 1, 2, 3, 2, 1, 2, 1]
  nonempty := by decide
  step_adj := by decide

theorem fourWell_pair_properties :
    fourWellWordA.grade = 5 ∧ fourWellWordB.grade = 5 ∧
      fourWellWordA.IsPrimitive ∧ fourWellWordB.IsPrimitive ∧
      fourWellWordA.barrierCount = ![1, 3, 1] ∧
      fourWellWordA.reflCount = ![1, 2, 2, 1] ∧
      fourWellWordA.transCount = ![0, 2, 2, 0] ∧
      fourWellWordA.countSignature = fourWellWordB.countSignature ∧
      perPoly fourWellWordA = perPoly fourWellWordB ∧
      ¬ fourWellWordA.wells.IsRotated fourWellWordB.wells ∧
      ¬ fourWellWordA.wells.IsRotated fourWellWordB.rev.wells := by
  have hb : fourWellWordA.barrierCount = ![1, 3, 1] := by ext i; fin_cases i <;> decide
  have hr : fourWellWordA.reflCount = ![1, 2, 2, 1] := by ext i; fin_cases i <;> decide
  have ht : fourWellWordA.transCount = ![0, 2, 2, 0] := by ext i; fin_cases i <;> decide
  have hsig : fourWellWordA.countSignature = fourWellWordB.countSignature := by
    ext i <;> fin_cases i <;> decide
  have hnot1 : ¬ fourWellWordA.wells.IsRotated fourWellWordB.wells := by
    rw [isRotated_iff_fin _ _ fourWellWordA.length_pos]; decide
  have hnot2 : ¬ fourWellWordA.wells.IsRotated fourWellWordB.rev.wells := by
    rw [isRotated_iff_fin _ _ fourWellWordA.length_pos]; decide
  exact ⟨by decide, by decide, by decide, by decide, hb, hr, ht, hsig,
    (perPoly_eq_iff_countSignature_eq fourWellWordA fourWellWordB).mpr hsig, hnot1, hnot2⟩

theorem fourWell_channelOpProd_eq {R : Type*} [CommRing R] (imag : R) (u r : Fin 4 → R)
    (b : Fin 3 → R) :
    channelOpProd (transferMatrix imag u r b) fourWellWordA.firstEvent
        fourWellWordA.eventCycleTail =
      channelOpProd (transferMatrix imag u r b) fourWellWordB.firstEvent
        fourWellWordB.eventCycleTail := by
  have hfe : fourWellWordA.firstEvent = fourWellWordB.firstEvent := by decide
  have hper := wordPeriod_eq_of_countSignature_eq imag u r (fun e ↦ b e ^ 2)
    fourWell_pair_properties.2.2.2.2.2.2.2.1
  rw [channelOpProd_eq_wordPeriod_smul, channelOpProd_eq_wordPeriod_smul, hfe, hper]

end FourWellDegeneracy

/-! ### Part 4: Canonical Consecutive-Block Embedding for All $N \ge 3$ -/

section MultiWellEmbedding

/-- Canonical embedding of a triple-well `ClosedEventSeq 3` into a consecutive three-well block
`{offset, offset + 1, offset + 2}` of an $N$-well chain (`offset + 3 ≤ N`). -/
@[expose]
def embedBlock (N offset : ℕ) (hoff : offset + 3 ≤ N) (w : ClosedEventSeq 3) :
    ClosedEventSeq N where
  wells := w.wells.map fun v ↦ ⟨v.val + offset, by omega⟩
  nonempty := by simpa using w.nonempty
  step_adj := fun j ↦ by
    have hs := w.step_adj ⟨j.val, by simpa using j.isLt⟩
    have hmod :
        (j.val + 1) % (w.wells.map fun v : Fin 3 ↦ (⟨v.val + offset, by omega⟩ : Fin N)).length =
        (j.val + 1) % w.wells.length := by simp
    simp only [Fin.getElem_fin, List.getElem_map] at hs ⊢
    rcases hs with h | h <;> [left; right] <;> simp only [hmod] <;> omega

@[simp]
theorem embedBlock_length (N offset : ℕ) (hoff : offset + 3 ≤ N) (w : ClosedEventSeq 3) :
    (embedBlock N offset hoff w).wells.length = w.wells.length := by
  simp [embedBlock]

@[simp]
theorem embedBlock_grade (N offset : ℕ) (hoff : offset + 3 ≤ N) (w : ClosedEventSeq 3) :
    (embedBlock N offset hoff w).grade = w.grade := by
  rw [ClosedEventSeq.grade_def, ClosedEventSeq.grade_def, embedBlock_length]

private theorem embedBlock_wellAt (N offset : ℕ) (hoff : offset + 3 ≤ N)
    (w : ClosedEventSeq 3) (i : ℕ) :
    ((embedBlock N offset hoff w).wellAt i).val = (w.wellAt i).val + offset := by
  simp [ClosedEventSeq.wellAt_def, embedBlock]

private theorem embedBlock_eventAt (N offset : ℕ) (hoff : offset + 3 ≤ N)
    (w : ClosedEventSeq 3) (j : Fin (embedBlock N offset hoff w).wells.length) :
    let j' : Fin w.wells.length := ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩
    (embedBlock N offset hoff w).eventAt j =
      ⟨⟨(w.eventAt j').barrier.val + offset, by have := (w.eventAt j').barrier.isLt; omega⟩,
        (w.eventAt j').dir⟩ := by
  intro j'
  have h0 : ((embedBlock N offset hoff w).wellAt j.val).val = (w.wellAt j'.val).val + offset :=
    embedBlock_wellAt N offset hoff w j.val
  have h1 : ((embedBlock N offset hoff w).wellAt (j.val + 1)).val =
      (w.wellAt (j'.val + 1)).val + offset :=
    embedBlock_wellAt N offset hoff w (j.val + 1)
  let b := (w.eventAt j').barrier
  cases hdir : (w.eventAt j').dir
  · have he : w.eventAt j' = ⟨b, false⟩ := OrientedEvent.ext rfl hdir
    obtain ⟨hL, hR⟩ := (w.eventAt_eq_false_iff j' b).mp he
    exact ((embedBlock N offset hoff w).eventAt_eq_false_iff j
      ⟨b.val + offset, by have := b.isLt; omega⟩).mpr
      ⟨by rw [h0, hL]; dsimp; omega, by rw [h1, hR]⟩
  · have he : w.eventAt j' = ⟨b, true⟩ := OrientedEvent.ext rfl hdir
    obtain ⟨hL, hR⟩ := (w.eventAt_eq_true_iff j' b).mp he
    exact ((embedBlock N offset hoff w).eventAt_eq_true_iff j
      ⟨b.val + offset, by have := b.isLt; omega⟩).mpr
      ⟨by rw [h0, hL], by rw [h1, hR]; dsimp; omega⟩

private theorem embedBlock_isReflAt_iff (N offset : ℕ) (hoff : offset + 3 ≤ N)
    (w : ClosedEventSeq 3) (j : Fin (embedBlock N offset hoff w).wells.length) :
    (embedBlock N offset hoff w).IsReflAt j ↔
      w.IsReflAt ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩ := by
  rw [ClosedEventSeq.isReflAt_def, ClosedEventSeq.isReflAt_def, Fin.ext_iff, Fin.ext_iff,
    embedBlock_wellAt, embedBlock_wellAt]
  have hp : ((embedBlock N offset hoff w).prevIdx j).val =
      (w.prevIdx ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩).val := by
    simp only [ClosedEventSeq.prevIdx_val, embedBlock_length]
  rw [hp]; dsimp; omega

theorem embedBlock_rev_wells (N offset : ℕ) (hoff : offset + 3 ≤ N) (w : ClosedEventSeq 3) :
    (embedBlock N offset hoff w).rev.wells = (embedBlock N offset hoff w.rev).wells := by
  simp only [ClosedEventSeq.rev_wells, embedBlock, List.map_reverse]

theorem embedBlock_isRotated_iff (N offset : ℕ) (hoff : offset + 3 ≤ N)
    (w₁ w₂ : ClosedEventSeq 3) :
    (embedBlock N offset hoff w₁).wells.IsRotated (embedBlock N offset hoff w₂).wells ↔
      w₁.wells.IsRotated w₂.wells := by
  have hinj : Function.Injective (fun v : Fin 3 ↦ (⟨v.val + offset, by omega⟩ : Fin N)) :=
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  constructor
  · rintro ⟨k, hk⟩
    dsimp only [embedBlock] at hk
    rw [← List.map_rotate] at hk
    exact ⟨k, List.map_injective_iff.mpr hinj hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp only [embedBlock]
    rw [← List.map_rotate, hk]

theorem embedBlock_countSignature_eq (N offset : ℕ) (hoff : offset + 3 ≤ N)
    {w₁ w₂ : ClosedEventSeq 3} (hsig : w₁.countSignature = w₂.countSignature) :
    (embedBlock N offset hoff w₁).countSignature =
      (embedBlock N offset hoff w₂).countSignature := by
  have hbar := ClosedEventSeq.barrierCount_eq_of_countSignature hsig
  have href := ClosedEventSeq.reflCount_eq_of_countSignature hsig
  have htr := ClosedEventSeq.transCount_eq_of_countSignature hsig
  have hbar_emb : ∀ (w : ClosedEventSeq 3) (e : Fin (N - 1)),
      (embedBlock N offset hoff w).barrierCount e =
        if h : offset ≤ e.val ∧ e.val < offset + 2 then w.barrierCount ⟨e.val - offset, by omega⟩
        else 0 := fun w e ↦ by
    rw [ClosedEventSeq.barrierCount_def, ClosedEventSeq.forwardBarrierCount_def]
    split_ifs with h
    · rw [ClosedEventSeq.barrierCount_def, ClosedEventSeq.forwardBarrierCount_def]
      refine Finset.card_bij (fun j _ ↦ ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        (fun a _ b _ eq ↦ Fin.ext (Fin.mk.inj eq))
        (fun i hi ↦ ⟨⟨i.val, (embedBlock_length N offset hoff w).symm ▸ i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      · have hj' := (Finset.mem_filter.mp hj).2
        have hev := embedBlock_eventAt N offset hoff w j
        have hb := congrArg (fun x : OrientedEvent N ↦ x.barrier.val) (hev.symm.trans hj')
        have hd := congrArg OrientedEvent.dir (hev.symm.trans hj')
        exact OrientedEvent.ext (Fin.ext (by dsimp at hb ⊢; omega)) hd
      · have hi' := (Finset.mem_filter.mp hi).2
        let j : Fin (embedBlock N offset hoff w).wells.length :=
          ⟨i.val, (embedBlock_length N offset hoff w).symm ▸ i.isLt⟩
        have hev := embedBlock_eventAt N offset hoff w j
        have hb := congrArg (fun x : OrientedEvent 3 ↦ x.barrier.val) hi'
        have hd := congrArg OrientedEvent.dir hi'
        have hb' : ((embedBlock N offset hoff w).eventAt j).barrier.val = e.val := by
          have hval := congrArg (fun x : OrientedEvent N ↦ x.barrier.val) hev
          have hfi :
              (⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩ : Fin w.wells.length) = i :=
            Fin.ext rfl
          dsimp only at hval hb
          rw [hfi] at hval
          omega
        have hd' : ((embedBlock N offset hoff w).eventAt j).dir = true :=
          (congrArg OrientedEvent.dir hev).trans (by change (w.eventAt i).dir = true; exact hd)
        exact OrientedEvent.ext (Fin.ext hb') hd'
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
      intro j hev
      have hev' := embedBlock_eventAt N offset hoff w j
      have hb_val := congrArg (fun x : OrientedEvent N ↦ x.barrier.val) (hev'.symm.trans hev)
      have hb := (w.eventAt ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩).barrier.isLt
      dsimp at hb_val; exact h ⟨by omega, by omega⟩
  have hrefl_emb : ∀ (w : ClosedEventSeq 3) (v : Fin N),
      (embedBlock N offset hoff w).reflCount v =
        if h : offset ≤ v.val ∧ v.val < offset + 3 then w.reflCount ⟨v.val - offset, by omega⟩
        else 0 := fun w v ↦ by
    rw [ClosedEventSeq.reflCount_def]
    split_ifs with h
    · rw [ClosedEventSeq.reflCount_def]
      refine Finset.card_bij (fun j _ ↦ ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        (fun a _ b _ eq ↦ Fin.ext (Fin.mk.inj eq))
        (fun i hi ↦ ⟨⟨i.val, (embedBlock_length N offset hoff w).symm ▸ i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      · rcases (Finset.mem_filter.mp hj).2 with ⟨hv, href'⟩
        refine ⟨Fin.ext (by
          have := congrArg Fin.val hv; rw [embedBlock_wellAt] at this; dsimp; omega), ?_⟩
        exact (embedBlock_isReflAt_iff N offset hoff w j).mp href'
      · rcases (Finset.mem_filter.mp hi).2 with ⟨hv, href'⟩
        let j : Fin (embedBlock N offset hoff w).wells.length :=
          ⟨i.val, (embedBlock_length N offset hoff w).symm ▸ i.isLt⟩
        refine ⟨Fin.ext (by
          have := congrArg Fin.val hv; rw [embedBlock_wellAt]; dsimp at this ⊢; omega), ?_⟩
        exact (embedBlock_isReflAt_iff N offset hoff w j).mpr href'
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, not_and,
        true_implies]
      intro j hv _
      have := congrArg Fin.val hv; rw [embedBlock_wellAt] at this
      have := (w.wellAt j.val).isLt; exact h ⟨by omega, by omega⟩
  have htrans_emb : ∀ (w : ClosedEventSeq 3) (v : Fin N),
      (embedBlock N offset hoff w).transCount v =
        if h : offset ≤ v.val ∧ v.val < offset + 3 then w.transCount ⟨v.val - offset, by omega⟩
        else 0 := fun w v ↦ by
    rw [ClosedEventSeq.transCount_def]
    split_ifs with h
    · rw [ClosedEventSeq.transCount_def]
      refine Finset.card_bij (fun j _ ↦ ⟨j.val, embedBlock_length N offset hoff w ▸ j.isLt⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        (fun a _ b _ eq ↦ Fin.ext (Fin.mk.inj eq))
        (fun i hi ↦ ⟨⟨i.val, (embedBlock_length N offset hoff w).symm ▸ i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      · rcases (Finset.mem_filter.mp hj).2 with ⟨hv, htr'⟩
        refine ⟨Fin.ext (by
          have := congrArg Fin.val hv; rw [embedBlock_wellAt] at this; dsimp; omega), ?_⟩
        exact mt (embedBlock_isReflAt_iff N offset hoff w j).mpr htr'
      · rcases (Finset.mem_filter.mp hi).2 with ⟨hv, htr'⟩
        let j : Fin (embedBlock N offset hoff w).wells.length :=
          ⟨i.val, (embedBlock_length N offset hoff w).symm ▸ i.isLt⟩
        refine ⟨Fin.ext (by
          have := congrArg Fin.val hv; rw [embedBlock_wellAt]; dsimp at this ⊢; omega), ?_⟩
        exact mt (embedBlock_isReflAt_iff N offset hoff w j).mp htr'
    · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, not_and,
        true_implies]
      intro j hv _
      have := congrArg Fin.val hv; rw [embedBlock_wellAt] at this
      have := (w.wellAt j.val).isLt; exact h ⟨by omega, by omega⟩
  ext x
  · rw [ClosedEventSeq.countSignature_barriers, ClosedEventSeq.countSignature_barriers,
      hbar_emb w₁ x, hbar_emb w₂ x]
    split_ifs with h <;> [rw [hbar]; rfl]
  · rw [ClosedEventSeq.countSignature_refls, ClosedEventSeq.countSignature_refls,
      hrefl_emb w₁ x, hrefl_emb w₂ x]
    split_ifs with h <;> [rw [href]; rfl]
  · rw [ClosedEventSeq.countSignature_trans, ClosedEventSeq.countSignature_trans,
      htrans_emb w₁ x, htrans_emb w₂ x]
    split_ifs with h <;> [rw [htr]; rfl]

/-- **Universal multi-well ordering degeneracy for all $N \ge 3$** (`subsec:tripleHigher`):
for every $N \ge 3$ and any consecutive three-well block `offset + 3 ≤ N`, the embedded pair
$(\varpi_1, \varpi_2)$ provides two rotation/reversal-inequivalent grade-6 sequences with identical
count signatures, identical formal observable polynomials `perPoly` and `piWeightPoly`, and
identical rooted transfer-matrix channel products. -/
theorem multiWell_ordering_degeneracy_ge_three (N offset : ℕ) (hoff : offset + 3 ≤ N) :
    let w₁ := embedBlock N offset hoff varpi1
    let w₂ := embedBlock N offset hoff varpi2
    w₁.grade = 6 ∧ w₂.grade = 6 ∧
      ¬ w₁.wells.IsRotated w₂.wells ∧ ¬ w₁.wells.IsRotated w₂.rev.wells ∧
      w₁.countSignature = w₂.countSignature ∧
      perPoly w₁ = perPoly w₂ ∧ piWeightPoly w₁ = piWeightPoly w₂ ∧
      (∀ {R : Type*} [CommRing R] (imag : R) (u r : Fin N → R) (b : Fin (N - 1) → R),
        channelOpProd (transferMatrix imag u r b) w₁.firstEvent w₁.eventCycleTail =
          channelOpProd (transferMatrix imag u r b) w₂.firstEvent w₂.eventCycleTail) := by
  intro w₁ w₂
  have hg1 : w₁.grade = 6 := (embedBlock_grade N offset hoff varpi1).trans varpi1_grade
  have hg2 : w₂.grade = 6 := (embedBlock_grade N offset hoff varpi2).trans varpi2_grade
  have hnot1 : ¬ w₁.wells.IsRotated w₂.wells := by
    rw [embedBlock_isRotated_iff]; exact varpi1_not_rot_or_rev_varpi2.1
  have hnot2 : ¬ w₁.wells.IsRotated w₂.rev.wells := by
    change ¬ (embedBlock N offset hoff varpi1).wells.IsRotated
      (embedBlock N offset hoff varpi2).rev.wells
    rw [embedBlock_rev_wells, embedBlock_isRotated_iff]
    exact varpi1_not_rot_or_rev_varpi2.2
  have hsig : w₁.countSignature = w₂.countSignature :=
    embedBlock_countSignature_eq N offset hoff varpi1_countSignature_eq_varpi2
  refine ⟨hg1, hg2, hnot1, hnot2, hsig,
    (perPoly_eq_iff_countSignature_eq w₁ w₂).mpr hsig,
    piWeightPoly_eq_of_countSignature_eq hsig, ?_⟩
  intro R _ imag u r b
  have hfe : w₁.firstEvent = w₂.firstEvent := by
    have hfv := varpi1_firstEvent_eq_varpi2
    rw [ClosedEventSeq.firstEvent_def, ClosedEventSeq.firstEvent_def] at hfv ⊢
    have h1 := embedBlock_eventAt N offset hoff varpi1 ⟨0, w₁.length_pos⟩
    have h2 := embedBlock_eventAt N offset hoff varpi2 ⟨0, w₂.length_pos⟩
    have h1b := congrArg (fun x : OrientedEvent N ↦ x.barrier.val) h1
    have h2b := congrArg (fun x : OrientedEvent N ↦ x.barrier.val) h2
    have h1d := congrArg OrientedEvent.dir h1
    have h2d := congrArg OrientedEvent.dir h2
    have hfb := congrArg (fun x : OrientedEvent 3 ↦ x.barrier.val) hfv
    have hfd := congrArg OrientedEvent.dir hfv
    dsimp only at h1b h2b hfb
    exact OrientedEvent.ext (Fin.ext (by rw [h1b, h2b, hfb])) (h1d.trans (hfd.trans h2d.symm))
  rw [channelOpProd_eq_wordPeriod_smul, channelOpProd_eq_wordPeriod_smul, hfe,
    wordPeriod_eq_of_countSignature_eq imag u r (fun e ↦ b e ^ 2) hsig]

/-- Strictness of the three-stage kernel filtration for every $N \ge 3$ and every $K \ge 6$ on the
`AttTensor` realization (`fig:threeStages`, `subsec:tripleHigher`). -/
theorem localAttTensor_threeStage_strict_ge_three {N K : ℕ} (hN : 3 ≤ N) (hK : 6 ≤ K)
    (σ : Lateral) :
    let HOccMod (w : ClosedEventSeqLe N K) := AttTensor w.1.totalReflCount × ℤ
    let HGrpMod (w : ClosedEventSeqLe N K) := AttTensor w.1.totalReflCount
    let G (w : ClosedEventSeqLe N K) : HOccMod w →ₗ[ℤ] HGrpMod w := LinearMap.fst ℤ _ _
    let n (w : ClosedEventSeqLe N K) : HGrpMod w →ₗ[ℤ] ℤ := attTensorCovector w.1.totalReflCount
    vCoeffK G n < vSpecK G n σ := by
  intro HOccMod HGrpMod G n
  have hoff : 0 + 3 ≤ N := by omega
  have hdeg := multiWell_ordering_degeneracy_ge_three.{0} N 0 hoff
  let w₁ : ClosedEventSeqLe N K :=
    ⟨embedBlock N 0 hoff varpi1, hdeg.1.symm ▸ hK⟩
  let w₂ : ClosedEventSeqLe N K :=
    ⟨embedBlock N 0 hoff varpi2, hdeg.2.1.symm ▸ hK⟩
  have hne : w₁ ≠ w₂ := fun h ↦ by
    have hw : (embedBlock N 0 hoff varpi1).wells = (embedBlock N 0 hoff varpi2).wells :=
      congrArg (fun x : ClosedEventSeqLe N K ↦ x.1.wells) h
    exact hdeg.2.2.1 ⟨0, (List.rotate_zero _).trans hw⟩
  exact vCoeffK_lt_vSpecK_of_pair G n σ hne hdeg.2.2.2.2.1
    (upperTensor w₁.1.totalReflCount, (0 : ℤ))
    (upperTensor w₂.1.totalReflCount, (0 : ℤ))
    (by norm_num : (1 : ℤ) ≠ 0)
    (attTensorCovector_upper w₁.1.totalReflCount)
    (attTensorCovector_upper w₂.1.totalReflCount)

end MultiWellEmbedding

end Papers.arxiv_2610_20006
