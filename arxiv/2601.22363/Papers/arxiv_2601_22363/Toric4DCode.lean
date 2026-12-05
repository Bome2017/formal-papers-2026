module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.ExplicitQBP2D

import Mathlib.Tactic.FinCases

/-!
# 4D Toric Code `(4, 2, 1)` of `rep1DCode L`

Formalizes the `(4, 2, 1)` QBP realization of the self-correcting 4D toric code from four copies
of `rep1DCode L` (`arXiv:2601.22363v1`):

1. **Code definition and parameters (`toric4DCode`)**:
   commuting CSS code on `6 * L ^ 4` plaquette qubits with `logicalDim = 6`.
2. **Weights and degrees (`2 ≤ L`)**:
   `xCheckWeight = 6`, `xCheckDegree = 4`, `zCheckWeight = 6`, `zCheckDegree = 4`.
3. **Loop-like `Z`-error syndromes (`QBP20260129.tex:240`, Fig. 2(b))**:
   every `Z`-syndrome is a 1-cycle of `C^{TP}` with even vertex degree
   (`toric4DCode_zSyndrome_cycle`, `toric4DCode_zSyndrome_even_vertex_parity`), and a rectangular
   `a × b` membrane error produces the closed boundary loop of weight `2 * (a + b)`
   (`toric4DRectMembrane_zSyndrome`).

## Main declarations

* `Papers.«arxiv-2601.22363».toric4DCode`, `toric4DCode_def`, `toric4DCode_commutes`,
  `toric4DCode_card_qubits`, `toric4DCode_logicalDim`, `toric4DCode_hX_apply`,
  `toric4DCode_hZ_apply`.
* `Papers.«arxiv-2601.22363».toric4DCode_xCheckWeight`, `toric4DCode_xCheckDegree`,
  `toric4DCode_zCheckWeight`, `toric4DCode_zCheckDegree`.
* `Papers.«arxiv-2601.22363».toric4DCode_zSyndrome_cycle`, `isLinkAtVertex`,
  `toric4DCode_zSyndrome_even_vertex_parity`, `rectPlaquette`, `link0`, `link1`,
  `toric4DRectMembrane`, `toric4DRectMembrane_zSyndrome`.

## Source correspondence

* `QBP20260129.tex:233-244` (Fig. 2): `(4, 2, 1)` 4D toric code weights (`6, 4, 6, 4`), logical
  dimension `6`, and loop-like `Z`-error syndromes.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. 4D Toric Code `(4, 2, 1)` of `rep1DCode L` -/

section Toric4D

private abbrev Rep4Idx (L : ℕ) := Π _ : Fin 4, Fin L ⊕ Fin L
private abbrev T4Idx (L d : ℕ) := TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) d
private lemma one_le_two : 1 ≤ 2 := by decide

/-- The 4D toric code `(4, 2, 1)` QBP of four copies of `rep1DCode L` (`[NeZero L]`). -/
noncomputable def toric4DCode (L : ℕ) [NeZero L] :
    CSSCode
      (TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2)
      (TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1)
      (Σ I : {I : Finset (Fin 4) // I.card = 3},
        SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
          (hgpBranch one_le_two I.2).support) :=
  qbpExplicitCSSCode (fun _ : Fin 4 ↦ rep1DCode L) one_le_two
    (fun I : {I : Finset (Fin 4) // I.card = 3} ↦ hgpBranch one_le_two I.2)

/-- Definitional unfolding of `toric4DCode`. -/
theorem toric4DCode_def (L : ℕ) [NeZero L] :
    toric4DCode L =
      qbpExplicitCSSCode (fun _ : Fin 4 ↦ rep1DCode L) one_le_two
        (fun I : {I : Finset (Fin 4) // I.card = 3} ↦ hgpBranch one_le_two I.2) :=
  (rfl)

theorem toric4DCode_commutes (L : ℕ) [NeZero L] : (toric4DCode L).Commutes :=
  qbpExplicitCSSCode_commutes _ _ _

theorem toric4DCode_card_qubits (L : ℕ) :
    Fintype.card (TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) = 6 * L ^ 4 := by
  rw [← finrank_tpChainGroup, finrank_tpChainGroup_uniform, show Nat.choose 4 2 = 6 by decide]

theorem toric4DCode_logicalDim (L : ℕ) [NeZero L] : (toric4DCode L).logicalDim = 6 := by
  rw [toric4DCode, qbpExplicitCSSCode_logicalDim,
    (qbpHomology1_hgp_equiv_tpHomology _ one_le_two).finrank_eq, finrank_tpHomology_rep1D]
  decide

private noncomputable def boundaryMat4D (L : ℕ) [NeZero L] (x y : Rep4Idx L) : ZMod 2 :=
  (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
    (tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) (globalBasis x)) y

private lemma toric4DCode_hX_eq_boundaryMat4D (L : ℕ) [NeZero L] (j : T4Idx L 1) (q : T4Idx L 2) :
    (toric4DCode L).hX j q = boundaryMat4D L q.1 j.1 := by
  rw [toric4DCode, qbpExplicitCSSCode_hX_apply, boundaryMat4D, tpBoundaryMap_def,
    qbpBoundary1Poly_def, tpBoundaryPoly_def]

private lemma toric4DCode_hZ_eq_boundaryMat4D (L : ℕ) [NeZero L]
    (I : {I : Finset (Fin 4) // I.card = 3})
    (s : SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
      (hgpBranch one_le_two I.2).support)
    (q : T4Idx L 2) : (toric4DCode L).hZ ⟨I, s⟩ q = boundaryMat4D L s.1 q.1 := by
  have h := qbpExplicitCSSCode_hZ_apply (fun _ : Fin 4 ↦ rep1DCode L) one_le_two
    (fun I : {I : Finset (Fin 4) // I.card = 3} ↦ hgpBranch one_le_two I.2) I s q
  have hs : (globalBasis s.1 : GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)) ∈
      sectorSubmodule (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
        (hgpBranch one_le_two I.2).support := by
    rw [sectorSubmodule_def]; exact Submodule.subset_span ⟨s, rfl⟩
  rw [toric4DCode, h, hgpBranch_poly, ← restrictPoly_elemSym_univ I.1 1,
    ← polyRep_restrictPoly_on_sector _ (hgpBranch_support one_le_two I.2).le
      (elemSym Finset.univ 1) hs,
    ← tpBoundaryPoly_def, ← tpBoundaryMap_def]
  rfl

/-- Explicit `hX` parity-check matrix entry of `toric4DCode L`. -/
theorem toric4DCode_hX_apply (L : ℕ) [NeZero L]
    (j : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1)
    (q : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) :
    (toric4DCode L).hX j q =
      (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
        (tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) (globalBasis q.1)) j.1 :=
  toric4DCode_hX_eq_boundaryMat4D L j q

/-- Explicit `hZ` parity-check matrix entry of `toric4DCode L`. -/
theorem toric4DCode_hZ_apply (L : ℕ) [NeZero L]
    (I : {I : Finset (Fin 4) // I.card = 3})
    (s : SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
      (hgpBranch one_le_two I.2).support)
    (q : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) :
    (toric4DCode L).hZ ⟨I, s⟩ q =
      (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
        (tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) (globalBasis s.1)) q.1 :=
  toric4DCode_hZ_eq_boundaryMat4D L I s q

private lemma fin_ne_add_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Fin L) : b ≠ b + 1 := by
  intro h
  have h1 : (1 : Fin L) = 0 := add_left_cancel (h.symm.trans (add_zero b).symm)
  have hv := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv

private lemma rep1D_single_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b c : Fin L) :
    (rep1DCode L).δ (Pi.single b 1) c ≠ 0 ↔ c = b ∨ c = b + 1 := by
  rw [rep1DCode_δ_single]
  have hL1 : L ≠ 1 := by omega
  by_cases hcb : c = b <;> by_cases hcb1 : c = b + 1
  · exact absurd (hcb.symm.trans hcb1) (fin_ne_add_one hL b)
  · simp [hcb, hL1]
  · simp [hcb1, hL1]
  · simp [hcb, hcb1]

private lemma boundaryMat4D_ne_zero_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L) {x y : Rep4Idx L} :
    boundaryMat4D L x y ≠ 0 ↔ ∃ (k : Fin 4) (b c : Fin L),
      (∀ i ≠ k, y i = x i) ∧ x k = .inl b ∧ y k = .inr c ∧ (c = b ∨ c = b + 1) := by
  rw [boundaryMat4D, repr_tpBoundaryMap_globalBasis]
  refine ⟨fun hne ↦ ?_, fun ⟨k, b, c, ho, hxk, hyk, hbc⟩ ↦ ?_⟩
  · obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hk with ho
    · cases hxk : x k with
      | inl b => cases hyk : y k with
        | inl _ => rw [hxk, hyk] at hk; simp at hk
        | inr c =>
          rw [hxk, hyk] at hk
          exact ⟨k, b, c, ho, hxk, hyk, (rep1D_single_ne_zero hL b c).mp hk⟩
      | inr _ => rw [hxk] at hk; cases y k <;> simp at hk
    · exact absurd rfl hk
  · rw [Finset.sum_eq_single k (fun k' _ hk' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ho h, hxk, hyk]
      exact (rep1D_single_ne_zero hL b c).mpr hbc
    · split_ifs with ho'
      · have h := ho k' hk'
        cases hxk' : x k' <;> cases hyk' : y k'
        all_goals first | rfl | (rw [hxk', hyk'] at h; cases h)
      · rfl

private lemma boundaryMat4D_eq_ite {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x y : Rep4Idx L) :
    boundaryMat4D L x y = if ∃ (k : Fin 4) (b c : Fin L),
      (∀ i ≠ k, y i = x i) ∧ x k = .inl b ∧ y k = .inr c ∧ (c = b ∨ c = b + 1) then 1 else 0 := by
  classical
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (boundaryMat4D L x y) with h | h
  · rw [h]; exact (ite_eq_right_iff.mpr fun hex ↦
      absurd ((boundaryMat4D_ne_zero_iff hL).mpr hex) (not_not.mpr h)).symm
  · rw [h]; exact (ite_eq_left_iff.mpr fun hex ↦
      absurd ((boundaryMat4D_ne_zero_iff hL).mp (by simp [h])) hex).symm

private lemma card_upper_neighbors {L : ℕ} [NeZero L] (hL : 2 ≤ L) {d : ℕ} (y : T4Idx L d) :
    (Finset.univ.filter fun x : T4Idx L (d + 1) ↦ boundaryMat4D L x.1 y.1 ≠ 0).card =
      (4 - d) * 2 := by
  classical
  let f : ({k : Fin 4 // k ∈ (bitSupport y.1)ᶜ} × Bool) → T4Idx L (d + 1) := fun ⟨⟨k, hk⟩, fl⟩ ↦
    let b : Fin L := match y.1 k with | .inr c => (if fl then c else c - 1) | .inl b => b
    ⟨Function.update y.1 k (.inl b), by
      have hb : bitSupport (Function.update y.1 k (.inl b)) = insert k (bitSupport y.1) := by
        ext i
        by_cases hik : i = k <;> simp [hik, mem_bitSupport_iff, Function.update_of_ne]
      have hk_not : k ∉ bitSupport y.1 := Finset.mem_compl.mp hk
      rw [hb, Finset.card_insert_of_notMem hk_not, y.2]⟩
  have hinj : Function.Injective f := fun ⟨⟨k₁, hk₁⟩, fl₁⟩ ⟨⟨k₂, hk₂⟩, fl₂⟩ h ↦ by
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      have h0 := congrFun (congrArg Subtype.val h) k₁
      simp only [f, Function.update_self, Function.update_of_ne hne] at h0
      cases hyk : y.1 k₁ with
      | inl b => exact absurd ((mem_bitSupport_iff y.1 k₁).mpr ⟨b, hyk⟩) (Finset.mem_compl.mp hk₁)
      | inr c => rw [hyk] at h0; cases h0
    subst hk_eq
    have hkval := congrFun (congrArg Subtype.val h) k₁
    cases hyk : y.1 k₁ with
    | inl b => exact absurd ((mem_bitSupport_iff y.1 k₁).mpr ⟨b, hyk⟩) (Finset.mem_compl.mp hk₁)
    | inr c =>
      simp only [f, Function.update_self, hyk, Sum.inl.injEq] at hkval
      cases fl₁ <;> cases fl₂ <;> first | rfl |
        exact absurd (hkval.symm.trans (sub_add_cancel c 1).symm) (fin_ne_add_one hL (c - 1)) |
        exact absurd (hkval.trans (sub_add_cancel c 1).symm) (fin_ne_add_one hL (c - 1))
  have hS : (Finset.univ.filter fun x : T4Idx L (d + 1) ↦ boundaryMat4D L x.1 y.1 ≠ 0) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      boundaryMat4D_ne_zero_iff hL]
    refine ⟨fun ⟨k, b, c, ho, hxk, hyk, hbc⟩ ↦ ?_, fun ⟨⟨⟨k, hk⟩, fl⟩, hx⟩ ↦ ?_⟩
    · have hk_not : k ∈ (bitSupport y.1)ᶜ := Finset.mem_compl.mpr fun hm ↦ by
        obtain ⟨_, hb'⟩ := (mem_bitSupport_iff y.1 k).mp hm
        rw [hyk] at hb'
        cases hb'
      refine ⟨(⟨k, hk_not⟩, decide (c = b)), Subtype.ext (funext fun i ↦ ?_)⟩
      by_cases hik : i = k
      · subst hik
        simp only [f, Function.update_self, hxk, hyk]
        rcases hbc with rfl | rfl <;> [simp; simp [(fin_ne_add_one hL _).symm]]
      · simp [f, hik, ho i hik]
    · subst hx
      cases hyk : y.1 k with
      | inl b => exact absurd ((mem_bitSupport_iff y.1 k).mpr ⟨b, hyk⟩) (Finset.mem_compl.mp hk)
      | inr c => exact ⟨k, if fl then c else c - 1, c, fun i hi ↦ by simp [f, hi],
          by simp [f, hyk], hyk, by cases fl <;> simp⟩
  rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_bool, y.2]

private lemma card_lower_neighbors {L : ℕ} [NeZero L] (hL : 2 ≤ L) {d : ℕ} (x : T4Idx L (d + 1)) :
    (Finset.univ.filter fun y : T4Idx L d ↦ boundaryMat4D L x.1 y.1 ≠ 0).card = (d + 1) * 2 := by
  classical
  let f : ({k : Fin 4 // k ∈ bitSupport x.1} × Bool) → T4Idx L d := fun ⟨⟨k, hk⟩, fl⟩ ↦
    let c : Fin L := match x.1 k with | .inl b => (if fl then b else b + 1) | .inr c => c
    ⟨Function.update x.1 k (.inr c), by
      have hb : bitSupport (Function.update x.1 k (.inr c)) = (bitSupport x.1).erase k := by
        ext i; by_cases hik : i = k <;> simp [hik, mem_bitSupport_iff, Function.update_of_ne]
      rw [hb, Finset.card_erase_of_mem hk, x.2]; omega⟩
  have hinj : Function.Injective f := fun ⟨⟨k₁, hk₁⟩, fl₁⟩ ⟨⟨k₂, hk₂⟩, fl₂⟩ h ↦ by
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      have h0 := congrFun (congrArg Subtype.val h) k₁
      simp only [f, Function.update_self, Function.update_of_ne hne] at h0
      obtain ⟨b, hxk⟩ := (mem_bitSupport_iff x.1 k₁).mp hk₁
      rw [hxk] at h0
      cases h0
    subst hk_eq
    have hkval := congrFun (congrArg Subtype.val h) k₁
    obtain ⟨b, hxk⟩ := (mem_bitSupport_iff x.1 k₁).mp hk₁
    simp only [f, Function.update_self, hxk, Sum.inr.injEq] at hkval
    cases fl₁ <;> cases fl₂ <;> first | rfl |
      exact absurd hkval.symm (fin_ne_add_one hL b) | exact absurd hkval (fin_ne_add_one hL b)
  have hS : (Finset.univ.filter fun y : T4Idx L d ↦ boundaryMat4D L x.1 y.1 ≠ 0) =
      Finset.univ.image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      boundaryMat4D_ne_zero_iff hL]
    refine ⟨fun ⟨k, b, c, ho, hxk, hyk, hbc⟩ ↦ ⟨(⟨k, (mem_bitSupport_iff x.1 k).mpr ⟨b, hxk⟩⟩,
        decide (c = b)), Subtype.ext (funext fun i ↦ ?_)⟩, fun ⟨⟨⟨k, hk⟩, fl⟩, hy⟩ ↦ ?_⟩
    · by_cases hik : i = k
      · subst hik
        simp only [f, Function.update_self, hxk, hyk]
        rcases hbc with rfl | rfl <;> [simp; simp [(fin_ne_add_one hL _).symm]]
      · simp [f, hik, ho i hik]
    · subst hy
      obtain ⟨b, hxk⟩ := (mem_bitSupport_iff x.1 k).mp hk
      exact ⟨k, b, if fl then b else b + 1, fun i hi ↦ by simp [f, hi], hxk,
        by simp [f, hxk], by cases fl <;> simp⟩
  rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_coe, x.2, Fintype.card_bool]

theorem toric4DCode_xCheckWeight (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (j : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1) :
    (toric4DCode L).xCheckWeight j = 6 := by
  rw [CSSCode.xCheckWeight_def, CSSCode.xSupport_def, CSSCode.support_def]
  simp_rw [Matrix.row_apply, toric4DCode_hX_eq_boundaryMat4D]
  simpa using card_upper_neighbors hL j

theorem toric4DCode_xCheckDegree (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (q : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) :
    (toric4DCode L).xCheckDegree q = 4 := by
  rw [CSSCode.xCheckDegree_def, CSSCode.xChecksOf_def, CSSCode.support_def]
  simp_rw [Matrix.col_apply, toric4DCode_hX_eq_boundaryMat4D]
  simpa using card_lower_neighbors hL q

theorem toric4DCode_zCheckWeight (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (z : Σ I : {I : Finset (Fin 4) // I.card = 3},
      SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
        (hgpBranch one_le_two I.2).support) :
    (toric4DCode L).zCheckWeight z = 6 := by
  rw [CSSCode.zCheckWeight_def, CSSCode.zSupport_def, CSSCode.support_def]
  simp_rw [Matrix.row_apply, toric4DCode_hZ_eq_boundaryMat4D L z.1 z.2]
  exact card_lower_neighbors hL ⟨z.2.1, by rw [z.2.2, hgpBranch_support one_le_two z.1.2, z.1.2]⟩

theorem toric4DCode_zCheckDegree (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (q : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) :
    (toric4DCode L).zCheckDegree q = 4 := by
  rw [CSSCode.zCheckDegree_def, CSSCode.zChecksOf_def, CSSCode.support_def]
  let S := Finset.univ.filter fun x : T4Idx L 3 ↦ boundaryMat4D L x.1 q.1 ≠ 0
  let T := Finset.univ.filter fun z :
      Σ I : {I : Finset (Fin 4) // I.card = 3},
        SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
          (hgpBranch one_le_two I.2).support ↦
      (toric4DCode L).hZ z q ≠ 0
  let e : {x // x ∈ S} ≃ {z // z ∈ T} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨⟨bitSupport x.1, x.2⟩,
        ⟨x.1, (hgpBranch_support one_le_two x.2).symm⟩⟩, by
        simpa [T, toric4DCode_hZ_eq_boundaryMat4D] using (Finset.mem_filter.mp hx).2⟩
      invFun := fun ⟨⟨⟨I, hI⟩, s⟩, hs⟩ ↦
        ⟨⟨s.1, by rw [s.2, hgpBranch_support one_le_two hI, hI]⟩, by
          simpa [S, ← toric4DCode_hZ_eq_boundaryMat4D] using (Finset.mem_filter.mp hs).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨I, hI⟩, ⟨s1, hs1⟩⟩, hs⟩ ↦ by
        have hIeq : bitSupport s1 = I := hs1.trans (hgpBranch_support one_le_two hI)
        subst hIeq
        rfl }
  change T.card = 4
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe]
  simpa [S] using card_upper_neighbors hL q

/-- **Loop-like `Z`-error syndrome condition (`QBP20260129.tex:240`, Fig. 2(b))**:
the `X`-syndrome of any `Z`-error `e` in `toric4DCode L` is a 1-cycle of `C^{TP}`. -/
theorem toric4DCode_zSyndrome_cycle (L : ℕ) [NeZero L]
    (e : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 → ZMod 2) :
    tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L)
      ((tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1).symm
        ((toric4DCode L).zSyndrome e) :
        GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)) = 0 := by
  classical
  have hsyn : (toric4DCode L).zSyndrome e =
      tpBasisEquiv _ _ 1 (qbpBoundary1 (fun _ : Fin 4 ↦ rep1DCode L) 2 1 (by decide)
        ((tpBasisEquiv _ _ 2).symm e)) := by
    rw [toric4DCode]
    exact qbpExplicitCSSCode_zSyndrome _ _ _ e
  rw [hsyn, LinearEquiv.symm_apply_apply, coe_qbpBoundary1_apply, qbpBoundary1Poly_def,
    ← tpBoundaryPoly_def, ← tpBoundaryMap_def, tpBoundaryMap_apply_self]

/-- Predicate asserting that a 1-cell link `x` has vertex `v : Fin 4 → Fin L` as an endpoint. -/
def isLinkAtVertex {L : ℕ} [NeZero L] (v : Fin 4 → Fin L)
    (x : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1) : Prop :=
  ∃ (k : Fin 4) (b : Fin L),
    (∀ i, x.1 i = if i = k then .inl b else .inr (v i)) ∧ (v k = b ∨ v k = b + 1)

/-- At every vertex `v`, an even number of links are excited in any `Z`-error syndrome. -/
theorem toric4DCode_zSyndrome_even_vertex_parity (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (e : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 → ZMod 2)
    (v : Fin 4 → Fin L) [DecidablePred (isLinkAtVertex v)] :
    Even ((CSSCode.support ((toric4DCode L).zSyndrome e)).filter (isLinkAtVertex v)).card := by
  classical
  let s := (toric4DCode L).zSyndrome e
  let v0 : Rep4Idx L := fun i ↦ .inr (v i)
  have h0 : (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
      (tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L)
        ((tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1).symm s :
          GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L))) v0 = 0 := by
    rw [toric4DCode_zSyndrome_cycle L e, map_zero, Finsupp.zero_apply]
  have hs_exp : ((tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1).symm s :
      GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)) =
      ∑ x : T4Idx L 1, s x • globalBasis x.1 := by
    conv_lhs => rw [show s = ∑ x, s x • Pi.single x (1 : ZMod 2) from
      funext fun y ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
    change (tpChainGroup _ _ 1).subtype _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul]
    exact congrArg (s x • ·) (tpBasisEquiv_symm_single _ _ 1 x)
  rw [hs_exp, map_sum, ← Module.Basis.coord_apply, map_sum] at h0
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply] at h0
  have hterm : ∀ x : T4Idx L 1, s x * boundaryMat4D L x.1 v0 =
      if x ∈ CSSCode.support s ∧ isLinkAtVertex v x then (1 : ZMod 2) else 0 := fun x ↦ by
    have hiff : boundaryMat4D L x.1 v0 ≠ 0 ↔ isLinkAtVertex v x := by
      rw [boundaryMat4D_ne_zero_iff hL]
      refine ⟨fun ⟨k, b, c, ho, hxk, hyk, hbc⟩ ↦ ⟨k, b, fun i ↦ ?_, ?_⟩,
        fun ⟨k, b, hx, hbc⟩ ↦ ⟨k, b, v k, fun i hi ↦ by simp [v0, hx i, hi], by simp [hx k],
          rfl, hbc⟩⟩
      · by_cases hik : i = k
        · subst hik; simp [hxk]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]; exact (ho i hik).symm
      · exact (by simpa [v0] using hyk.symm : c = v k) ▸ hbc
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (s x) with hs0 | hs1 <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (boundaryMat4D L x.1 v0) with hb0 | hb1
    · simp [hs0]
    · simp [hs0]
    · simp [hb0, hiff.not.mp (not_not.mpr hb0)]
    · simp [hs1, hb1, CSSCode.mem_support_iff, hiff.mp (by simp [hb1])]
  change ∑ x, s x * boundaryMat4D L x.1 v0 = 0 at h0
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
  rw [show (Finset.univ.filter fun x ↦ x ∈ CSSCode.support s ∧ isLinkAtVertex v x) =
      (CSSCode.support s).filter (isLinkAtVertex v) from by ext; simp] at h0
  exact ZMod.natCast_eq_zero_iff_even.mp h0

/-- Rectangular `(0, 1)`-plane plaquette `(x₀, x₁)` in the 4D toric lattice. -/
def rectPlaquette {L : ℕ} [NeZero L] (x₀ x₁ : Fin L) :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 :=
  ⟨![.inl x₀, .inl x₁, .inr 0, .inr 0], by
    have hb : bitSupport (![.inl x₀, .inl x₁, .inr 0, .inr 0] : Rep4Idx L) = {0, 1} := by
      ext i; fin_cases i <;> simp [mem_bitSupport_iff]
    rw [hb]; decide⟩

/-- Direction-0 link at `(u₀, u₁, 0, 0)` in the 4D toric lattice. -/
def link0 {L : ℕ} [NeZero L] (u₀ u₁ : Fin L) :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1 :=
  ⟨![.inl u₀, .inr u₁, .inr 0, .inr 0], by
    have hb : bitSupport (![.inl u₀, .inr u₁, .inr 0, .inr 0] : Rep4Idx L) = {0} := by
      ext i; fin_cases i <;> simp [mem_bitSupport_iff]
    rw [hb]; rfl⟩

/-- Direction-1 link at `(u₀, u₁, 0, 0)` in the 4D toric lattice. -/
def link1 {L : ℕ} [NeZero L] (u₀ u₁ : Fin L) :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1 :=
  ⟨![.inr u₀, .inl u₁, .inr 0, .inr 0], by
    have hb : bitSupport (![.inr u₀, .inl u₁, .inr 0, .inr 0] : Rep4Idx L) = {1} := by
      ext i; fin_cases i <;> simp [mem_bitSupport_iff]
    rw [hb]; rfl⟩

/-- Rectangular `(0, 1)`-plane membrane of `a × b` plaquettes in the 4D toric code. -/
def toric4DRectMembrane (L a b : ℕ) [NeZero L] :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 → ZMod 2 :=
  fun q ↦ if ∃ x₀ x₁ : Fin L, x₀.1 < a ∧ x₁.1 < b ∧ q = rectPlaquette x₀ x₁ then 1 else 0

private lemma sum_rect_edge {L b : ℕ} [NeZero L] (hL : 2 ≤ L) (hb1 : 1 ≤ b) (hbL : b < L)
    (u : Fin L) :
    (∑ x : Fin L, if x.1 < b ∧ (u = x ∨ u = x + 1) then (1 : ZMod 2) else 0) ≠ 0 ↔
      u.1 = 0 ∨ u.1 = b := by
  have hne : u ≠ u - 1 := fun h ↦ fin_ne_add_one hL (u - 1) (by rw [sub_add_cancel]; exact h.symm)
  have hsum : (∑ x : Fin L, if x.1 < b ∧ (u = x ∨ u = x + 1) then (1 : ZMod 2) else 0) =
      (if u.1 < b then 1 else 0) + (if (u - 1).1 < b then 1 else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u, u - 1} : Finset (Fin L))) (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by
        rintro (rfl | rfl) <;> [exact hx.1 rfl; exact hx.2 (by simp)])), Finset.sum_pair hne]
    congr 1 <;> simp [sub_add_cancel, fin_ne_add_one hL]
  rw [hsum]
  have hnz : ((if u.1 < b then (1 : ZMod 2) else 0) + (if (u - 1).1 < b then 1 else 0) ≠ 0) ↔
      ((u.1 < b) ≠ ((u - 1).1 < b)) := by
    by_cases p1 : u.1 < b <;> by_cases p2 : (u - 1).1 < b <;>
      simp only [p1, p2, ↓reduceIte, ne_eq, add_zero, zero_add] <;> decide
  refine hnz.trans ?_
  by_cases hu0 : u = 0
  · subst hu0
    have hpred : (0 - 1 : Fin L).1 = L - 1 := by
      rw [show (0 - 1 : Fin L) = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ from
        sub_eq_of_eq_add (Fin.ext (by simp [Fin.val_add, Nat.sub_add_cancel (NeZero.pos L)]))]
    have h0lt : (0 : Fin L).1 < b := by simp; omega
    have hnlt : ¬((0 - 1 : Fin L).1 < b) := by rw [hpred]; omega
    rw [eq_true h0lt, eq_false hnlt]; simp
  · have hupos : 0 < u.1 := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
    have hpred : (u - 1).1 = u.1 - 1 := by
      rw [show u - 1 = ⟨u.1 - 1, by omega⟩ from sub_eq_of_eq_add (Fin.ext (by
        simp [Fin.val_add, Nat.sub_add_cancel hupos, Nat.mod_eq_of_lt u.2]))]
    rw [hpred]
    have hiff : ((u.1 < b) ≠ (u.1 - 1 < b)) ↔ u.1 = b := by
      by_cases h1 : u.1 < b <;> by_cases h2 : u.1 - 1 < b <;> simp [h1, h2] <;> omega
    rw [hiff]; exact ⟨Or.inr, fun h ↦ h.resolve_left hupos.ne'⟩

private lemma boundaryMat4D_rect_link0 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u₀ u₁ x₀ x₁ : Fin L) :
    boundaryMat4D L (rectPlaquette x₀ x₁).1 (link0 u₀ u₁).1 =
      if x₀ = u₀ ∧ (u₁ = x₁ ∨ u₁ = x₁ + 1) then 1 else 0 := by
  rw [boundaryMat4D_eq_ite hL]; congr 1; apply propext
  refine ⟨fun ⟨k, b, c, ho, hxk, hyk, hbc⟩ ↦ ?_,
    fun ⟨hx, hu⟩ ↦ ⟨1, x₁, u₁, fun i hi ↦ ?_, rfl, rfl, hu⟩⟩
  · fin_cases k
    · cases ho 1 (by decide)
    · have h0 := ho 0 (by decide)
      simp only [rectPlaquette, link0, Matrix.cons_val_zero] at h0 hxk hyk
      cases hxk; cases hyk; exact ⟨(Sum.inl.inj h0).symm, hbc⟩
    · cases ho 1 (by decide)
    · cases ho 1 (by decide)
  · fin_cases i <;> simp [rectPlaquette, link0, hx] at hi ⊢

private lemma boundaryMat4D_rect_link1 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u₀ u₁ x₀ x₁ : Fin L) :
    boundaryMat4D L (rectPlaquette x₀ x₁).1 (link1 u₀ u₁).1 =
      if x₁ = u₁ ∧ (u₀ = x₀ ∨ u₀ = x₀ + 1) then 1 else 0 := by
  rw [boundaryMat4D_eq_ite hL]; congr 1; apply propext
  refine ⟨fun ⟨k, b, c, ho, hxk, hyk, hbc⟩ ↦ ?_,
    fun ⟨hx, hu⟩ ↦ ⟨0, x₀, u₀, fun i hi ↦ ?_, rfl, rfl, hu⟩⟩
  · fin_cases k
    · have h1 := ho 1 (by decide)
      simp only [rectPlaquette, link1, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 hxk hyk
      cases hxk; cases hyk; exact ⟨(Sum.inl.inj h1).symm, hbc⟩
    · cases ho 0 (by decide)
    · cases ho 0 (by decide)
    · cases ho 0 (by decide)
  · fin_cases i <;> simp [rectPlaquette, link1, hx] at hi ⊢

private lemma sum_rect_box {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a b : ℕ} (hb1 : 1 ≤ b) (hbL : b < L)
    (u₀ u₁ : Fin L) :
    (∑ x₀ : Fin L, ∑ x₁ : Fin L, if x₀.1 < a ∧ x₁.1 < b then
      if x₀ = u₀ ∧ (u₁ = x₁ ∨ u₁ = x₁ + 1) then (1 : ZMod 2) else 0 else 0) ≠ 0 ↔
      u₀.1 < a ∧ (u₁.1 = 0 ∨ u₁.1 = b) := by
  have hsum : (∑ x₀ : Fin L, ∑ x₁ : Fin L, if x₀.1 < a ∧ x₁.1 < b then
        if x₀ = u₀ ∧ (u₁ = x₁ ∨ u₁ = x₁ + 1) then (1 : ZMod 2) else 0 else 0) =
      if u₀.1 < a then ∑ x₁ : Fin L, if x₁.1 < b ∧ (u₁ = x₁ ∨ u₁ = x₁ + 1) then (1 : ZMod 2)
        else 0 else 0 := by
    rw [Finset.sum_eq_single u₀ (fun _ _ hx0 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx0])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hu0 : u₀.1 < a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      by_cases h1 : x₁.1 < b <;> by_cases h2 : u₁ = x₁ ∨ u₁ = x₁ + 1 <;> simp [hu0, h1, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hu0]
  rw [hsum]
  by_cases hu0 : u₀.1 < a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h, sum_rect_edge hL hb1 hbL u₁]
    exact ⟨fun h ↦ ⟨hu0, h⟩, And.right⟩
  · simp [hu0]

/-- Exact closed-loop syndrome characterization and weight `2 * (a + b)` for the rectangular
membrane `toric4DRectMembrane L a b` (`1 ≤ a < L`, `1 ≤ b < L`). -/
theorem toric4DRectMembrane_zSyndrome {L a b : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) :
    (∀ j : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 1,
      j ∈ CSSCode.support ((toric4DCode L).zSyndrome (toric4DRectMembrane L a b)) ↔
        (∃ u₀ u₁ : Fin L, u₀.1 < a ∧ (u₁.1 = 0 ∨ u₁.1 = b) ∧ j = link0 u₀ u₁) ∨
        (∃ u₀ u₁ : Fin L, u₁.1 < b ∧ (u₀.1 = 0 ∨ u₀.1 = a) ∧ j = link1 u₀ u₁)) ∧
    (CSSCode.support ((toric4DCode L).zSyndrome (toric4DRectMembrane L a b))).card =
      2 * (a + b) := by
  classical
  have hinj0 : Function.Injective (fun p : Fin L × Fin L ↦ link0 p.1 p.2) := fun _ _ h ↦
    Prod.ext (by simpa [link0] using congrFun (congrArg Subtype.val h) 0)
      (by simpa [link0] using congrFun (congrArg Subtype.val h) 1)
  have hinj1 : Function.Injective (fun p : Fin L × Fin L ↦ link1 p.1 p.2) := fun _ _ h ↦
    Prod.ext (by simpa [link1] using congrFun (congrArg Subtype.val h) 0)
      (by simpa [link1] using congrFun (congrArg Subtype.val h) 1)
  have hinjR : Function.Injective (fun p : Fin L × Fin L ↦ rectPlaquette p.1 p.2) := fun _ _ h ↦
    Prod.ext (by simpa [rectPlaquette] using congrFun (congrArg Subtype.val h) 0)
      (by simpa [rectPlaquette] using congrFun (congrArg Subtype.val h) 1)
  have hsyn_eval (j) : (toric4DCode L).zSyndrome (toric4DRectMembrane L a b) j =
      ∑ x₀ : Fin L, ∑ x₁ : Fin L,
        if x₀.1 < a ∧ x₁.1 < b then boundaryMat4D L (rectPlaquette x₀ x₁).1 j.1 else 0 := by
    rw [CSSCode.zSyndrome_def, Matrix.mulVec_apply, dotProduct]
    simp_rw [Matrix.row_apply, toric4DCode_hX_eq_boundaryMat4D]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun q ↦
      toric4DRectMembrane L a b q ≠ 0)) (fun q _ hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq; simp [hq])]
    have hbij : (Finset.univ.filter fun q ↦ toric4DRectMembrane L a b q ≠ 0) =
        ((Finset.univ : Finset (Fin L × Fin L)).filter
          fun p ↦ p.1.1 < a ∧ p.2.1 < b).image (fun p ↦ rectPlaquette p.1 p.2) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        toric4DRectMembrane, ne_eq, ite_eq_right_iff, not_forall]
      exact ⟨fun ⟨⟨x₀, x₁, hx⟩, _⟩ ↦ ⟨(x₀, x₁), ⟨hx.1, hx.2.1⟩, hx.2.2.symm⟩,
        fun ⟨p, hp, hq⟩ ↦ ⟨⟨p.1, p.2, hp.1, hp.2, hq.symm⟩, one_ne_zero⟩⟩
    rw [hbij, Finset.sum_image (fun p _ p' _ h ↦ hinjR h), ← Fintype.sum_prod_type',
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · dsimp only [toric4DRectMembrane]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨p.1, p.2, hp.1, hp.2, rfl⟩ h), mul_one]
    · rfl
  have hsum0 (u₀ u₁ : Fin L) :
      (∑ x₀ : Fin L, ∑ x₁ : Fin L, if x₀.1 < a ∧ x₁.1 < b then
        boundaryMat4D L (rectPlaquette x₀ x₁).1 (link0 u₀ u₁).1 else 0) ≠ 0 ↔
        u₀.1 < a ∧ (u₁.1 = 0 ∨ u₁.1 = b) := by
    simp_rw [boundaryMat4D_rect_link0 hL]; exact sum_rect_box hL hb1 hbL u₀ u₁
  have hsum1 (u₀ u₁ : Fin L) :
      (∑ x₀ : Fin L, ∑ x₁ : Fin L, if x₀.1 < a ∧ x₁.1 < b then
        boundaryMat4D L (rectPlaquette x₀ x₁).1 (link1 u₀ u₁).1 else 0) ≠ 0 ↔
        u₁.1 < b ∧ (u₀.1 = 0 ∨ u₀.1 = a) := by
    simp_rw [boundaryMat4D_rect_link1 hL]; rw [Finset.sum_comm]
    simp_rw [and_comm (a := _ < a)]; exact sum_rect_box hL ha1 haL u₁ u₀
  have hmem (j) : j ∈ CSSCode.support ((toric4DCode L).zSyndrome (toric4DRectMembrane L a b)) ↔
      (∃ u₀ u₁ : Fin L, u₀.1 < a ∧ (u₁.1 = 0 ∨ u₁.1 = b) ∧ j = link0 u₀ u₁) ∨
      (∃ u₀ u₁ : Fin L, u₁.1 < b ∧ (u₀.1 = 0 ∨ u₀.1 = a) ∧ j = link1 u₀ u₁) := by
    rw [CSSCode.mem_support_iff, hsyn_eval]
    refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨x₀, _, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨x₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
      by_cases hx : x₀.1 < a ∧ x₁.1 < b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hne1
        obtain ⟨k, _, c', ho, hxk, hyk, _⟩ := (boundaryMat4D_ne_zero_iff hL).mp hne1
        fin_cases k
        · have hj_eq : j = link1 c' x₁ := Subtype.ext (funext fun i ↦ by
            fin_cases i <;> first | exact hyk | exact (ho _ (by decide)).trans rfl)
          rw [hj_eq] at hne
          exact Or.inr ⟨c', x₁, (hsum1 c' x₁).mp hne |>.1, (hsum1 c' x₁).mp hne |>.2, hj_eq⟩
        · have hj_eq : j = link0 x₀ c' := Subtype.ext (funext fun i ↦ by
            fin_cases i <;> first | exact hyk | exact (ho _ (by decide)).trans rfl)
          rw [hj_eq] at hne
          exact Or.inl ⟨x₀, c', (hsum0 x₀ c').mp hne |>.1, (hsum0 x₀ c').mp hne |>.2, hj_eq⟩
        · cases hxk
        · cases hxk
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hne1; exact absurd rfl hne1
    · rcases h with ⟨u₀, u₁, h0, h1, rfl⟩ | ⟨u₀, u₁, h1, h0, rfl⟩
      · exact (hsum0 u₀ u₁).mpr ⟨h0, h1⟩
      · exact (hsum1 u₀ u₁).mpr ⟨h1, h0⟩
  refine ⟨hmem, ?_⟩
  let A := ((Finset.univ.filter fun u₀ : Fin L ↦ u₀.1 < a) ×ˢ
    ({⟨0, NeZero.pos L⟩, ⟨b, hbL⟩} : Finset (Fin L))).image (fun p ↦ link0 p.1 p.2)
  let B := (({⟨0, NeZero.pos L⟩, ⟨a, haL⟩} : Finset (Fin L)) ×ˢ
    (Finset.univ.filter fun u₁ : Fin L ↦ u₁.1 < b)).image (fun p ↦ link1 p.1 p.2)
  have hsupp : CSSCode.support ((toric4DCode L).zSyndrome (toric4DRectMembrane L a b)) = A ∪ B := by
    ext j; rw [hmem, Finset.mem_union]
    simp only [A, B, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Prod.exists]
    exact ⟨fun h ↦ h.elim (fun ⟨u₀, u₁, h⟩ ↦ Or.inl ⟨u₀, u₁, ⟨h.1, h.2.1⟩, h.2.2.symm⟩)
        (fun ⟨u₀, u₁, h⟩ ↦ Or.inr ⟨u₀, u₁, ⟨h.2.1, h.1⟩, h.2.2.symm⟩),
      fun h ↦ h.elim (fun ⟨u₀, u₁, h1, h2⟩ ↦ Or.inl ⟨u₀, u₁, h1.1, h1.2, h2.symm⟩)
        (fun ⟨u₀, u₁, h1, h2⟩ ↦ Or.inr ⟨u₀, u₁, h1.2, h1.1, h2.symm⟩)⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hjA
    obtain ⟨_, _, hq⟩ := Finset.mem_image.mp hjB
    have h0 := congrFun (congrArg Subtype.val hq) 0
    simp [link0, link1] at h0
  have hcard (n : ℕ) (hn : n ≤ L) : (Finset.univ.filter fun u : Fin L ↦ u.1 < n).card = n :=
    (Fintype.card_coe _).symm.trans ((Fintype.card_congr
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, (Finset.mem_filter.mp hu).2⟩
        invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n))
  rw [hsupp, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj0,
    Finset.card_image_of_injective _ hinj1, Finset.card_product, Finset.card_product,
    Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; omega),
    Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; omega),
    hcard a haL.le, hcard b hbL.le, mul_comm a 2, ← mul_add]

theorem toric4DCode_plaquette_syndrome_card (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (CSSCode.support ((toric4DCode L).zSyndrome (toric4DRectMembrane L 1 1))).card = 4 := by
  simpa using (toric4DRectMembrane_zSyndrome hL le_rfl (by omega) le_rfl (by omega)).2

theorem toric4DCode_membrane2x1_syndrome_card (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (CSSCode.support ((toric4DCode L).zSyndrome (toric4DRectMembrane L 2 1))).card = 6 := by
  simpa using
    (toric4DRectMembrane_zSyndrome (by omega : 2 ≤ L) (by decide) (by omega) le_rfl (by omega)).2

end Toric4D

end Papers.arxiv_2601_22363
