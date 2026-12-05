module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2602_19989.OneShotBlocks
public import Papers.arxiv_2602_19989.OneShotBlockSets
public import Papers.arxiv_2602_19989.OneShotModel
public import Papers.arxiv_2602_19989.Permissibility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Realized Block Sequences and Full Ordering (`2 ≤ s`)

Constructs the block-level sequence `oneShotBlockSeq` and full concatenated ordering `oneShotSeq`
in the multi-block regime (`2 ≤ s`, `arXiv:2602.19989v1`, Section 2.3), together with coordinate
support localization (`coordSupportOfBlock`), conditioning invariance lemmas, inter-block
permissibility (`oneShotBlockSeq_isPermissiblePair`), and `Finset.IsOrdering` preservation.

## Main declarations

* `Papers.arxiv_2602_19989.oneShotBlockSeq`: realized `Fin q → G` ordering of quarter block
  `idx : Fin (4 * s)` at sample `ω`.
* `Papers.arxiv_2602_19989.coordSupportOfBlock`,
  `Papers.arxiv_2602_19989.card_coordSupportOfBlock_le`,
  `Papers.arxiv_2602_19989.oneShotBlockSeq_eq_of_eqOn`: local coordinate support (`≤ 3`
  coordinates) and agreement lemmas.
* `Papers.arxiv_2602_19989.oneShotBlockSeq_eq_of_eqOn_ne_permPair`,
  `Papers.arxiv_2602_19989.oneShotBlockSeq_eq_of_eqOn_compl_quarterZero`,
  `Papers.arxiv_2602_19989.oneShotBlockSeq_eq_of_eqOn_compl_quarterThree`,
  `Papers.arxiv_2602_19989.oneShotBlockSeq_pair_fst`,
  `Papers.arxiv_2602_19989.oneShotBlockSeq_pair_snd`: conditioning-invariance and decoding bridges
  for Type II anti-concentration.
* `Papers.arxiv_2602_19989.oneShotBlockSeq_isPermissiblePair`,
  `Papers.arxiv_2602_19989.oneShotSeq`,
  `Papers.arxiv_2602_19989.oneShotSeq_isOrdering`: boundary permissibility and full ordering
  proof.

## Source correspondence

* Section 2.3 of
  `new.tex` (`arXiv:2602.19989v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Realized Quarter-Block Sequences and Local Coordinate Support (`2 ≤ s`) -/

/-- The realized ordering `Fin q → G` of quarter block `idx : Fin (4 * s)` at sample `ω`. -/
noncomputable def oneShotBlockSeq {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (idx : Fin (4 * s)) :
    Fin q → G :=
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  if h0 : idx.1 = 0 then
    fun i ↦ (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1
  else if htop : idx.1 = 4 * s - 1 then
    fun i ↦ (e_last ((ω .tail).raw.down ⟨3 * q + i.1, by omega⟩)).1
  else
    let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let T_A := oneShotBlockSet hq hs hD4 e₀ e_last ω idxA
    let T_B := oneShotBlockSet hq hs hD4 e₀ e_last ω idxB
    have hA_card : #T_A = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxA
    have hB_card : #T_B = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxB
    have hA_diss : AddDissociated (T_A : Set G) := (hD_diss (blockOfIdx idxA)).subset
      (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxA))
    have hB_diss : AddDissociated (T_B : Set G) := (hD_diss (blockOfIdx idxB)).subset
      (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxB))
    let p := pairedBlockOrderings T_A T_B hA_card hB_card hA_diss hB_diss hKq
      (ω (.permPair r)).raw.down
    if idx.1 = 2 * r.1 + 1 then p.1 else p.2

/-- Coordinates on which `oneShotBlockSeq ... ω idx` depends (`≤ 3` coordinates). -/
@[expose] def coordSupportOfBlock {s : ℕ} (hs : 2 ≤ s) (idx : Fin (4 * s)) :
    Finset (OneShotCoord s) :=
  if h0 : idx.1 = 0 then {.head}
  else if htop : idx.1 = 4 * s - 1 then {.tail}
  else
    let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    {coordOfBlock hs (blockOfIdx idxA), coordOfBlock hs (blockOfIdx idxB), .permPair r}

/-- Definitional unfolding of `coordSupportOfBlock`. -/
theorem coordSupportOfBlock_def {s : ℕ} (hs : 2 ≤ s) (idx : Fin (4 * s)) :
    coordSupportOfBlock hs idx =
      if h0 : idx.1 = 0 then {.head}
      else if htop : idx.1 = 4 * s - 1 then {.tail}
      else
        let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
        let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
        let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
        {coordOfBlock hs (blockOfIdx idxA), coordOfBlock hs (blockOfIdx idxB), .permPair r} :=
  rfl

theorem card_coordSupportOfBlock_le {s : ℕ} (hs : 2 ≤ s) (idx : Fin (4 * s)) :
    #(coordSupportOfBlock hs idx) ≤ 3 := by
  dsimp only [coordSupportOfBlock]
  split_ifs
  · simp
  · simp
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))

theorem coordOfBlock_mem_coordSupportOfBlock {s : ℕ} (hs : 2 ≤ s) (idx : Fin (4 * s)) :
    coordOfBlock hs (blockOfIdx idx) ∈ coordSupportOfBlock hs idx := by
  dsimp only [coordSupportOfBlock]
  split_ifs with h0 htop
  · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
    rw [hidx, blockOfIdx_zero (by omega), coordOfBlock_head]
    exact Finset.mem_singleton_self _
  · have hidx : idx = ⟨4 * s - 1, by omega⟩ := Fin.ext htop
    rw [hidx, blockOfIdx_last (by omega), coordOfBlock_tail]
    exact Finset.mem_singleton_self _
  · have hidx : idx.1 = 2 * ((idx.1 - 1) / 2) + 1 ∨ idx.1 = 2 * ((idx.1 - 1) / 2) + 2 := by
      have := idx.2; omega
    rcases hidx with h1 | h2
    · have ha : idx = ⟨2 * ((idx.1 - 1) / 2) + 1, by have := idx.2; omega⟩ := Fin.ext h1
      rw [← ha]
      exact Finset.mem_insert_self _ _
    · have hb : idx = ⟨2 * ((idx.1 - 1) / 2) + 2, by have := idx.2; omega⟩ := Fin.ext h2
      rw [← hb]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private lemma oneShotBlockSeq_mid_eq_of_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    {idx : Fin (4 * s)} (h0 : idx.1 ≠ 0) (htop : idx.1 ≠ 4 * s - 1)
    (hTA : let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
      let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
      oneShotBlockSet hq hs hD4 e₀ e_last ω₁ ⟨2 * r.1 + 1, by have := r.2; omega⟩ =
        oneShotBlockSet hq hs hD4 e₀ e_last ω₂ ⟨2 * r.1 + 1, by have := r.2; omega⟩)
    (hTB : let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
      let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
      oneShotBlockSet hq hs hD4 e₀ e_last ω₁ ⟨2 * r.1 + 2, by have := r.2; omega⟩ =
        oneShotBlockSet hq hs hD4 e₀ e_last ω₂ ⟨2 * r.1 + 2, by have := r.2; omega⟩)
    (hu : let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
      (ω₁ (.permPair r)).raw.down = (ω₂ (.permPair r)).raw.down) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₁ idx =
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₂ idx := by
  dsimp only [oneShotBlockSeq]
  rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right htop, dite_eq_right htop]
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
  let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
  let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
  have hp := pairedBlockOrderings_congr hTA hTB
    (card_oneShotBlockSet hq hs hD_card e₀ e_last ω₁ idxA)
    (card_oneShotBlockSet hq hs hD_card e₀ e_last ω₂ idxA)
    (card_oneShotBlockSet hq hs hD_card e₀ e_last ω₁ idxB)
    (card_oneShotBlockSet hq hs hD_card e₀ e_last ω₂ idxB)
    ((hD_diss (blockOfIdx idxA)).subset (Finset.coe_subset.mpr
      (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω₁ idxA)))
    ((hD_diss (blockOfIdx idxA)).subset (Finset.coe_subset.mpr
      (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω₂ idxA)))
    ((hD_diss (blockOfIdx idxB)).subset (Finset.coe_subset.mpr
      (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω₁ idxB)))
    ((hD_diss (blockOfIdx idxB)).subset (Finset.coe_subset.mpr
      (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω₂ idxB)))
    hKq hu
  by_cases hleft : idx.1 = 2 * ((idx.1 - 1) / 2) + 1
  · rw [ite_eq_left hleft, ite_eq_left hleft]; exact congrArg Prod.fst hp
  · rw [ite_eq_right hleft, ite_eq_right hleft]; exact congrArg Prod.snd hp

theorem oneShotBlockSeq_eq_of_eqOn {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v} (idx : Fin (4 * s))
    (heq : ∀ v ∈ coordSupportOfBlock hs idx, ω₁ v = ω₂ v) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₁ idx =
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₂ idx := by
  by_cases h0 : idx.1 = 0
  · dsimp only [oneShotBlockSeq]
    rw [dite_eq_left h0, dite_eq_left h0]
    have hmem : (.head : OneShotCoord s) ∈ coordSupportOfBlock hs idx := by
      rw [coordSupportOfBlock, dite_eq_left h0]
      exact Finset.mem_singleton_self _
    rw [heq .head hmem]
  · by_cases htop : idx.1 = 4 * s - 1
    · dsimp only [oneShotBlockSeq]
      rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left htop, dite_eq_left htop]
      have hmem : (.tail : OneShotCoord s) ∈ coordSupportOfBlock hs idx := by
        rw [coordSupportOfBlock, dite_eq_right h0, dite_eq_left htop]
        exact Finset.mem_singleton_self _
      rw [heq .tail hmem]
    · let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
      let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
      let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
      have hsupp : coordSupportOfBlock hs idx =
          {coordOfBlock hs (blockOfIdx idxA), coordOfBlock hs (blockOfIdx idxB), .permPair r} := by
        rw [coordSupportOfBlock, dite_eq_right h0, dite_eq_right htop]
      have hmemA : coordOfBlock hs (blockOfIdx idxA) ∈ coordSupportOfBlock hs idx := by
        rw [hsupp]; exact Finset.mem_insert_self _ _
      have hmemB : coordOfBlock hs (blockOfIdx idxB) ∈ coordSupportOfBlock hs idx := by
        rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hmemR : OneShotCoord.permPair r ∈ coordSupportOfBlock hs idx := by
        rw [hsupp]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
      have hTA := oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idxA (heq _ hmemA)
      have hTB := oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idxB (heq _ hmemB)
      have hu : (ω₁ (.permPair r)).raw.down = (ω₂ (.permPair r)).raw.down :=
        congrArg (fun c : CoordVal D m (oneShotPairMod q) (.permPair r) ↦ c.raw.down)
          (heq (.permPair r) hmemR)
      exact oneShotBlockSeq_mid_eq_of_eq hq hs hD_card hD_diss e₀ e_last hKq h0 htop hTA hTB hu

theorem oneShotBlockSeq_eq_of_eqOn_ne_permPair {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    (r : Fin (2 * s - 1)) {idx : Fin (4 * s)}
    (hA : idx.1 ≠ 2 * r.1 + 1) (hB : idx.1 ≠ 2 * r.1 + 2)
    (heq : ∀ v, v ≠ .permPair r → ω₁ v = ω₂ v) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₁ idx =
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₂ idx := by
  refine oneShotBlockSeq_eq_of_eqOn hq hs hD_card hD_diss e₀ e_last hKq idx fun v hv ↦ heq v ?_
  intro hEq
  rw [hEq] at hv
  dsimp only [coordSupportOfBlock] at hv
  split_ifs at hv with h0 htop
  · simp at hv
  · simp at hv
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact (coordOfBlock_ne_permPair hs _ r) h.symm
    · exact (coordOfBlock_ne_permPair hs _ r) h.symm
    · injection h with hr_eq
      have hdiv : (idx.1 - 1) / 2 = r.1 := Fin.ext_iff.mp hr_eq.symm
      have := idx.2
      omega

theorem oneShotBlockSeq_eq_of_eqOn_compl_quarterZero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    {idx : Fin (4 * s)} (hidx : idx.1 ≠ 0) (heq_other : ∀ v, v ≠ .head → ω₁ v = ω₂ v)
    (heq_head : ∀ j : Fin m, q ≤ j.1 → (ω₁ .head).raw.down j = (ω₂ .head).raw.down j) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₁ idx =
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₂ idx := by
  by_cases htop : idx.1 = 4 * s - 1
  · dsimp only [oneShotBlockSeq]
    rw [dite_eq_right hidx, dite_eq_right hidx, dite_eq_left htop, dite_eq_left htop,
      heq_other .tail (by simp)]
  · let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    have hA_ne : idxA.1 ≠ 0 := by dsimp [idxA]; omega
    have hB_ne : idxB.1 ≠ 0 := by dsimp [idxB]; omega
    have hTA := oneShotBlockSet_eq_of_eqOn_compl_quarterZero hq hs hD4 e₀ e_last hA_ne
      heq_other heq_head
    have hTB := oneShotBlockSet_eq_of_eqOn_compl_quarterZero hq hs hD4 e₀ e_last hB_ne
      heq_other heq_head
    have hu : (ω₁ (.permPair r)).raw.down = (ω₂ (.permPair r)).raw.down :=
      congrArg (fun c : CoordVal D m (oneShotPairMod q) (.permPair r) ↦ c.raw.down)
        (heq_other (.permPair r) (by simp))
    exact oneShotBlockSeq_mid_eq_of_eq hq hs hD_card hD_diss e₀ e_last hKq hidx htop hTA hTB hu

theorem oneShotBlockSeq_eq_of_eqOn_compl_quarterThree {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    {idx : Fin (4 * s)} (hidx : idx.1 ≠ 4 * s - 1) (heq_other : ∀ v, v ≠ .tail → ω₁ v = ω₂ v)
    (heq_tail : ∀ j : Fin m, j.1 < 3 * q → (ω₁ .tail).raw.down j = (ω₂ .tail).raw.down j) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₁ idx =
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₂ idx := by
  by_cases h0 : idx.1 = 0
  · dsimp only [oneShotBlockSeq]
    rw [dite_eq_left h0, dite_eq_left h0, heq_other .head (by simp)]
  · let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    have hA_ne : idxA.1 ≠ 4 * s - 1 := by have := r.2; dsimp [idxA]; omega
    have hB_ne : idxB.1 ≠ 4 * s - 1 := by have := r.2; dsimp [idxB]; omega
    have hTA := oneShotBlockSet_eq_of_eqOn_compl_quarterThree hq hs hD4 e₀ e_last hA_ne
      heq_other heq_tail
    have hTB := oneShotBlockSet_eq_of_eqOn_compl_quarterThree hq hs hD4 e₀ e_last hB_ne
      heq_other heq_tail
    have hu : (ω₁ (.permPair r)).raw.down = (ω₂ (.permPair r)).raw.down :=
      congrArg (fun c : CoordVal D m (oneShotPairMod q) (.permPair r) ↦ c.raw.down)
        (heq_other (.permPair r) (by simp))
    exact oneShotBlockSeq_mid_eq_of_eq hq hs hD_card hD_diss e₀ e_last hKq h0 hidx hTA hTB hu

theorem oneShotBlockSeq_isOrdering {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (idx : Fin (4 * s)) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    Function.Injective (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idx) ∧
      (∀ i : Fin q,
        oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idx i ∈
          oneShotBlockSet hq hs hD4 e₀ e_last ω idx) ∧
      ∑ i : Fin q, oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idx i =
        ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x := by
  dsimp only [oneShotBlockSeq]
  split_ifs with hzero htop hleft
  · have hidx0 : idx = idxOfBlockQuarter ⟨0, by omega⟩ 0 := by
      rw [idxOfBlockQuarter_zero_zero (by omega)]
      exact Fin.ext hzero
    have hT_eq : oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx =
        permBlockSet hq e₀ (ω .head).raw.down 0 := by
      have hb0 : blockOfIdx idx = ⟨0, by omega⟩ := by rw [hidx0, blockOfIdx_idxOfBlockQuarter]
      have hq0 : quarterOfIdx idx = 0 := by rw [hidx0, quarterOfIdx_idxOfBlockQuarter]
      rw [oneShotBlockSet_blockZero hq hs _ e₀ e_last ω hb0, hq0]
    have hinj :
        Function.Injective (fun i : Fin q ↦ (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1) := by
      intro i₁ i₂ hEq
      have h1 := Fin.ext_iff.mp ((ω .head).raw.down.injective (e₀.injective (Subtype.ext hEq)))
      dsimp only at h1
      exact Fin.ext h1
    have hmem : ∀ i : Fin q, (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1 ∈
        oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx := by
      intro i
      rw [hT_eq, mem_permBlockSet_iff]
      exact ⟨⟨i.1, by omega⟩, (mem_quarterFin_iff 0 _).mpr ⟨by simp, by simp [i.2]⟩, rfl⟩
    have hsum : ∑ i : Fin q, (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1 =
        ∑ x ∈ oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx, x := by
      rw [hT_eq, sum_permBlockSet_eq]
      symm
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by
          have := (mem_quarterFin_iff 0 j).mp hj; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by have hv := Fin.ext_iff.mp h; dsimp only at hv; exact Fin.ext hv)
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, (mem_quarterFin_iff 0 _).mpr ⟨by simp, by simp [i.2]⟩,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    exact ⟨hinj, hmem, hsum⟩
  · have hidxL : idx = idxOfBlockQuarter ⟨s - 1, by omega⟩ 3 := by
      rw [idxOfBlockQuarter_last_three (by omega)]
      exact Fin.ext htop
    have hT_eq : oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx =
        permBlockSet hq e_last (ω .tail).raw.down 3 := by
      have hbl : blockOfIdx idx = ⟨s - 1, by omega⟩ := by
        rw [hidxL, blockOfIdx_idxOfBlockQuarter]
      have hq3 : quarterOfIdx idx = 3 := by rw [hidxL, quarterOfIdx_idxOfBlockQuarter]
      rw [oneShotBlockSet_blockLast hq hs _ e₀ e_last ω hbl, hq3]
    have hinj : Function.Injective
        (fun i : Fin q ↦ (e_last ((ω .tail).raw.down ⟨3 * q + i.1, by omega⟩)).1) := by
      intro i₁ i₂ hEq
      have hv := Fin.ext_iff.mp ((ω .tail).raw.down.injective (e_last.injective (Subtype.ext hEq)))
      dsimp only at hv
      exact Fin.ext (by omega)
    have hmem : ∀ i : Fin q, (e_last ((ω .tail).raw.down ⟨3 * q + i.1, by omega⟩)).1 ∈
        oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx := by
      intro i
      rw [hT_eq, mem_permBlockSet_iff]
      refine ⟨⟨3 * q + i.1, by omega⟩, (mem_quarterFin_iff 3 _).mpr ⟨by simp, by simp; omega⟩, rfl⟩
    have hsum : ∑ i : Fin q, (e_last ((ω .tail).raw.down ⟨3 * q + i.1, by omega⟩)).1 =
        ∑ x ∈ oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx, x := by
      rw [hT_eq, sum_permBlockSet_eq]
      symm
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - 3 * q, by
          have := (mem_quarterFin_iff 3 j).mp hj; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ h₁ j₂ h₂ hEq ↦ by
          have hm₁ := (mem_quarterFin_iff 3 j₁).mp h₁
          have hm₂ := (mem_quarterFin_iff 3 j₂).mp h₂
          have hv := Fin.ext_iff.mp hEq
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun i _ ↦ ⟨⟨3 * q + i.1, by omega⟩,
          (mem_quarterFin_iff 3 _).mpr ⟨by simp, by simp; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun j hj ↦ by
          have hm := (mem_quarterFin_iff 3 j).mp hj
          have hfin : (⟨3 * q + (j.1 - 3 * q), by omega⟩ : Fin m) = ⟨j.1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin])
    exact ⟨hinj, hmem, hsum⟩
  · let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    let T_A := oneShotBlockSet hq hs hD4 e₀ e_last ω idxA
    let T_B := oneShotBlockSet hq hs hD4 e₀ e_last ω idxB
    have hA_card : #T_A = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxA
    have hB_card : #T_B = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxB
    have hA_diss : AddDissociated (T_A : Set G) := (hD_diss (blockOfIdx idxA)).subset
      (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxA))
    have hB_diss : AddDissociated (T_B : Set G) := (hD_diss (blockOfIdx idxB)).subset
      (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxB))
    have hord := (pairedBlockOrderings_ordering T_A T_B hA_card hB_card hA_diss hB_diss hKq
      (ω (.permPair r)).raw.down).1
    have hidx_eq : idx = idxA := Fin.ext hleft
    have hTA_eq : T_A = oneShotBlockSet hq hs hD4 e₀ e_last ω idx :=
      congrArg (oneShotBlockSet hq hs hD4 e₀ e_last ω) hidx_eq.symm
    refine ⟨hord.1, fun i ↦ ?_, ?_⟩
    · rw [← hTA_eq]
      exact hord.2.1 i
    · rw [← hTA_eq]
      exact hord.2.2
  · let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    let T_A := oneShotBlockSet hq hs hD4 e₀ e_last ω idxA
    let T_B := oneShotBlockSet hq hs hD4 e₀ e_last ω idxB
    have hA_card : #T_A = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxA
    have hB_card : #T_B = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxB
    have hA_diss : AddDissociated (T_A : Set G) := (hD_diss (blockOfIdx idxA)).subset
      (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxA))
    have hB_diss : AddDissociated (T_B : Set G) := (hD_diss (blockOfIdx idxB)).subset
      (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxB))
    have hord := (pairedBlockOrderings_ordering T_A T_B hA_card hB_card hA_diss hB_diss hKq
      (ω (.permPair r)).raw.down).2
    have hidx_eq : idx = idxB := Fin.ext (by have := idx.2; dsimp only [idxB, r]; omega)
    have hTB_eq : T_B = oneShotBlockSet hq hs hD4 e₀ e_last ω idx :=
      congrArg (oneShotBlockSet hq hs hD4 e₀ e_last ω) hidx_eq.symm
    refine ⟨hord.1, fun i ↦ ?_, ?_⟩
    · rw [← hTB_eq]
      exact hord.2.1 i
    · rw [← hTB_eq]
      exact hord.2.2

theorem oneShotBlockSeq_pair_fst {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (r : Fin (2 * s - 1)) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let T_A := oneShotBlockSet hq hs hD4 e₀ e_last ω idxA
    let T_B := oneShotBlockSet hq hs hD4 e₀ e_last ω idxB
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idxA =
      (pairedBlockOrderings T_A T_B
        (card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxA)
        (card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxB)
        ((hD_diss (blockOfIdx idxA)).subset
          (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxA)))
        ((hD_diss (blockOfIdx idxB)).subset
          (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxB)))
        hKq (ω (.permPair r)).raw.down).1 := by
  dsimp only [oneShotBlockSeq]
  let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
  let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
  rw [dite_eq_right (by omega), dite_eq_right (by have := r.2; omega)]
  have hltA : idxA.1 = 2 * ((idxA.1 - 1) / 2) + 1 := by dsimp [idxA]; omega
  rw [ite_eq_left hltA]
  let rA : Fin (2 * s - 1) := ⟨(idxA.1 - 1) / 2, by have := r.2; dsimp [idxA]; omega⟩
  let idxA₁ : Fin (4 * s) := ⟨2 * rA.1 + 1, by have := rA.2; omega⟩
  let idxB₁ : Fin (4 * s) := ⟨2 * rA.1 + 2, by have := rA.2; omega⟩
  have hrA : rA = r := Fin.ext (by dsimp only [rA, idxA]; omega)
  have hidxA_eq : idxA₁ = idxA := Fin.ext (by dsimp only [idxA₁, rA, idxA]; omega)
  have hidxB_eq : idxB₁ = idxB := Fin.ext (by dsimp only [idxB₁, rA, idxA, idxB]; omega)
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  have hTA : oneShotBlockSet hq hs hD4 e₀ e_last ω idxA₁ =
      oneShotBlockSet hq hs hD4 e₀ e_last ω idxA := by rw [hidxA_eq]
  have hTB : oneShotBlockSet hq hs hD4 e₀ e_last ω idxB₁ =
      oneShotBlockSet hq hs hD4 e₀ e_last ω idxB := by rw [hidxB_eq]
  have hu : (ω (.permPair rA)).raw.down = (ω (.permPair r)).raw.down :=
    congrArg (fun x : Fin (2 * s - 1) ↦ (ω (.permPair x)).raw.down) hrA
  exact congrArg Prod.fst (pairedBlockOrderings_congr hTA hTB _ _ _ _ _ _ _ _ hKq hu)

theorem oneShotBlockSeq_pair_snd {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (r : Fin (2 * s - 1)) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
    let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
    let T_A := oneShotBlockSet hq hs hD4 e₀ e_last ω idxA
    let T_B := oneShotBlockSet hq hs hD4 e₀ e_last ω idxB
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idxB =
      (pairedBlockOrderings T_A T_B
        (card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxA)
        (card_oneShotBlockSet hq hs hD_card e₀ e_last ω idxB)
        ((hD_diss (blockOfIdx idxA)).subset
          (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxA)))
        ((hD_diss (blockOfIdx idxB)).subset
          (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxB)))
        hKq (ω (.permPair r)).raw.down).2 := by
  dsimp only [oneShotBlockSeq]
  let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
  let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
  rw [dite_eq_right (by omega), dite_eq_right (by have := r.2; omega)]
  have hltB : idxB.1 ≠ 2 * ((idxB.1 - 1) / 2) + 1 := by dsimp [idxB]; omega
  rw [ite_eq_right hltB]
  let rB : Fin (2 * s - 1) := ⟨(idxB.1 - 1) / 2, by have := r.2; dsimp [idxB]; omega⟩
  let idxA₁ : Fin (4 * s) := ⟨2 * rB.1 + 1, by have := rB.2; omega⟩
  let idxB₁ : Fin (4 * s) := ⟨2 * rB.1 + 2, by have := rB.2; omega⟩
  have hrB : rB = r := Fin.ext (by dsimp only [rB, idxB]; omega)
  have hidxA_eq : idxA₁ = idxA := Fin.ext (by dsimp only [idxA₁, rB, idxA, idxB]; omega)
  have hidxB_eq : idxB₁ = idxB := Fin.ext (by dsimp only [idxB₁, rB, idxB]; omega)
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  have hTA : oneShotBlockSet hq hs hD4 e₀ e_last ω idxA₁ =
      oneShotBlockSet hq hs hD4 e₀ e_last ω idxA := by rw [hidxA_eq]
  have hTB : oneShotBlockSet hq hs hD4 e₀ e_last ω idxB₁ =
      oneShotBlockSet hq hs hD4 e₀ e_last ω idxB := by rw [hidxB_eq]
  have hu : (ω (.permPair rB)).raw.down = (ω (.permPair r)).raw.down :=
    congrArg (fun x : Fin (2 * s - 1) ↦ (ω (.permPair x)).raw.down) hrB
  exact congrArg Prod.snd (pairedBlockOrderings_congr hTA hTB _ _ _ _ _ _ _ _ hKq hu)

theorem oneShotBlockSeq_isPermissiblePair {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (r : Fin (2 * s - 1)) :
    IsPermissiblePair K
      (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω
        ⟨2 * r.1 + 1, by have := r.2; omega⟩)
      (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω
        ⟨2 * r.1 + 2, by have := r.2; omega⟩) := by
  rw [oneShotBlockSeq_pair_fst hq hs hD_card hD_diss e₀ e_last hKq ω r,
    oneShotBlockSeq_pair_snd hq hs hD_card hD_diss e₀ e_last hKq ω r]
  exact pairedBlockOrderings_isPermissiblePair _ _ _ _ _ _ hKq _

theorem oneShotBlockSeq_zero_apply {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (i : Fin q) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω ⟨0, by omega⟩ i =
      (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1 := by
  simp only [oneShotBlockSeq, ↓reduceDIte]

theorem oneShotBlockSeq_last_apply {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (i : Fin q) :
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω ⟨4 * s - 1, by omega⟩ i =
      (e_last ((ω .tail).raw.down ⟨3 * q + i.1, by omega⟩)).1 := by
  dsimp only [oneShotBlockSeq]
  rw [dite_eq_right (by omega), dite_eq_left rfl]

/-! ### 2. Full Concatenated Ordering (`2 ≤ s`) -/

/-- The realized sequence `rev p, t_0, ..., t_{4s-1}, n` for `2 ≤ s`. -/
noncomputable def oneShotSeq {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    Fin (m_p + (4 * s) * q + m_n) → G :=
  revConcatBlocks p (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n

theorem oneShotSeq_eq {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    oneShotSeq hq hs hD_card hD_diss e₀ e_last hKq p n ω =
      revConcatBlocks p (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n := by
  simp only [oneShotSeq]

theorem oneShotSeq_isOrdering {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {P N A : Finset G} {p : Fin #P → G} {n : Fin #N → G}
    (hp : P.IsOrdering p) (hn : N.IsOrdering n) (hPN : Disjoint P N)
    (hPD : ∀ ℓ : Fin s, Disjoint P (D ℓ) ∧ Disjoint N (D ℓ))
    (hunion : P ∪ N ∪ Finset.univ.biUnion D = A)
    (hcard : #P + (4 * s) * q + #N = #A)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    A.IsOrdering (oneShotSeq hq hs hD_card hD_diss e₀ e_last hKq p n ω ∘ Fin.cast hcard.symm) := by
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  let T := oneShotBlockSet hq hs hD4 e₀ e_last ω
  have hunionT : P ∪ N ∪ Finset.univ.biUnion T = A := by
    rw [← hunion]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, hx⟩
      exact ⟨blockOfIdx idx, oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx hx⟩
    · rintro ⟨ℓ, hx⟩
      have hbi := biUnion_partsOfBlock_oneShotBlockSet hq hs hD_card e₀ e_last ω ℓ
      rw [← hbi] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨idx, _, hxT⟩
      exact ⟨idx, hxT⟩
  refine revConcatBlocks_isOrdering hp (fun idx ↦ ?_) hn hPN
    (fun idx ↦ Finset.disjoint_of_subset_right
      (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx) (hPD (blockOfIdx idx)).1)
    (fun idx ↦ Finset.disjoint_of_subset_right
      (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx) (hPD (blockOfIdx idx)).2)
    (oneShotBlockSet_disjoint hq hs hD4 hD_pair e₀ e_last ω) hunionT hcard
  have hord := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx
  exact ⟨hord.1, hord.2.1⟩

end Papers.arxiv_2602_19989
