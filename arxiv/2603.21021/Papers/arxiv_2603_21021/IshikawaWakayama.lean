module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu
   Kumari, Markus Reibnegger, Marcus Schönfelder, Atsuro Yoshida, "More minor summation
   formulae", arXiv:2603.21021, https://arxiv.org/abs/2603.21021. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21021.Basic

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Papers.arxiv_2603_21021.PfaffianExpansion
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Ishikawa--Wakayama Pfaffian Minor Summation and Okada's Formula

Formalization of Section 5.2 (`\label{sec:IsWa}`, `\label{lem:IsWa}`, `\label{eq:inv}`,
`\label{thm:IsWa}`, `\label{eq:IsWa}`) and Section 1 Okada's minor summation formula
(`\label{thm:Okada}`, `\label{eq:MS}`, together with the odd-size matrix augmentation) of
Chern et al., *More minor summation formulae* (`minorsum.tex`):

1. **Word inversion count and disjoint column shuffle (`wordInvCount`)**:
   counts inversions `(j, k) ∈ J × K` with `k < j`, proves vanishing of `colConcat A A J K hk`
   when `J` and `K` overlap (`det_colConcat_eq_zero_of_not_disjoint`), and identifies
   `(colConcat A A J K hk).det = (-1 : R) ^ wordInvCount J.val K.val * (subCols A I).det`
   via `Set.powersetCard.permOfDisjoint` and `TauCeti.sign_eq_neg_one_pow_card_inversion`.
2. **Inversion-signed strict-upper minor identity (`\label{lem:IsWa}`, `\label{eq:inv}`)**:
   `sum_inv_det_submatrix_strictUpper_eq_principalSubPfaffian` reduces to `Finset.univ` on
   `Fin (2 * k)` and proves by induction on `k` via column-`0` vanishing and row-`0` Laplace
   expansion matching `Matrix.IsAlternating.pfaffian_succ` that the signed sum over partitions
   `J ⊔ K = I` of `det ((strictUpperExtract Y)_{J,K})` equals `Y.principalSubPfaffian`.
3. **Ishikawa--Wakayama Pfaffian minor summation (`\label{thm:IsWa}`, `\label{eq:IsWa}`)**:
   `sum_principalSubPfaffian_mul_det_subCols` proves
   `∑ I, Y.principalSubPfaffian I * (subCols A I).det = evenPfaffian hm (A * Y * Aᵀ)` over any
   commutative ring `R` for alternating `Y` (via `evenPfaffian_mul_sub_mul_transpose` and
   `Y = strictUpperExtract Y - (strictUpperExtract Y)ᵀ`), together with the `2`-torsion-free
   skew-symmetric corollary `sum_principalSubPfaffian_mul_det_subCols_of_transpose_eq_neg`.
4. **Okada's minor summation formula (`\label{thm:Okada}`, `\label{eq:MS}`) and odd-`m`
   augmentation**: `sum_det_subCols_of_even` specializes `Y = upperOnesAlt R n`, and
   `sum_det_subCols_of_odd` applies the even-size theorem to the `(m + 1) × (n + 1)`
   augmented matrix `okadaAugment A`.
5. **Non-vacuity witnesses**: concrete `[Nontrivial R]` evaluations for `m = 4, n = 4`
   (`\label{lem:IsWa}` with nonzero inversion count), `m = 2, n = 3` (`\label{thm:IsWa}` and
   even `\label{thm:Okada}`), and `m = 3, n = 4` (odd-`m` augmentation), all with nonzero outputs.

## Main declarations

* `wordInvCount`, `wordInvCount_def`, `wordInvCount_zero`,
  `det_colConcat_eq_zero_of_not_disjoint`,
  `det_colConcat_eq_neg_one_pow_wordInvCount`.
* `strictUpperExtract`, `strictUpperExtract_def`,
  `strictUpperExtract_apply`,
  `sum_inv_det_submatrix_strictUpper_eq_principalSubPfaffian`.
* `sum_principalSubPfaffian_mul_det_subCols`,
  `sum_principalSubPfaffian_mul_det_subCols_of_transpose_eq_neg`.
* `sum_det_subCols_of_even`, `okadaAugment`, `okadaAugment_def`,
  `okadaAugment_apply`, `sum_det_subCols_of_odd`.
* `sum_inv_det_submatrix_strictUpper_nontrivial_fin_four`,
  `sum_principalSubPfaffian_mul_det_subCols_nontrivial_fin_two_three`,
  `sum_det_subCols_of_even_nontrivial_fin_two_three`,
  `sum_det_subCols_of_odd_nontrivial_fin_three_four`.

## Source correspondence

* `minorsum.tex`:
  - Section 5.2 (`\label{sec:IsWa}`): `\label{lem:IsWa}` (`\label{eq:inv}`),
    `\label{thm:IsWa}` (`\label{eq:IsWa}`).
  - Section 1: `\label{thm:Okada}` (`\label{eq:MS}`), odd-`m` augmentation remark
    (lines 161--172).

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

/-! ### 1. Word Inversion Count and Disjoint Column Shuffle -/

section WordInversion
/-- The inversion count of the concatenated increasing words of `J, K ⊆ Fin n`, defined as the
number of pairs `(j, k) ∈ J × K` with `k < j`. -/
def wordInvCount {n : ℕ} (J K : Finset (Fin n)) : ℕ :=
  ((J ×ˢ K).filter fun p ↦ p.2 < p.1).card
/-- Definitional unfolding of `wordInvCount`. -/
theorem wordInvCount_def {n : ℕ} (J K : Finset (Fin n)) :
    wordInvCount J K = ((J ×ˢ K).filter fun p ↦ p.2 < p.1).card := rfl

@[simp]
theorem wordInvCount_zero (J K : Finset (Fin 0)) : wordInvCount J K = 0 := by
  have hJ : J = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
  simp [wordInvCount_def, hJ]

@[simp]
theorem wordInvCount_empty_left {n : ℕ} (K : Finset (Fin n)) : wordInvCount ∅ K = 0 := by
  simp [wordInvCount_def]

@[simp]
theorem wordInvCount_empty_right {n : ℕ} (J : Finset (Fin n)) : wordInvCount J ∅ = 0 := by
  simp [wordInvCount_def]
private theorem wordInvCount_eq_sum_left {n : ℕ} (J K : Finset (Fin n)) :
    wordInvCount J K = ∑ j ∈ J, (K.filter (· < j)).card := by
  classical
  rw [wordInvCount_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter _ _).symm
private theorem wordInvCount_eq_sum_right {n : ℕ} (J K : Finset (Fin n)) :
    wordInvCount J K = ∑ k ∈ K, (J.filter (k < ·)).card := by
  classical
  rw [wordInvCount_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.card_filter _ _).symm
private theorem wordInvCount_map {a b : ℕ} (f : Fin a ↪o Fin b) (J K : Finset (Fin a)) :
    wordInvCount (J.map f.toEmbedding) (K.map f.toEmbedding) = wordInvCount J K := by
  classical
  rw [wordInvCount_def, wordInvCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (f.injective (congrArg Prod.fst h))
      (f.injective (congrArg Prod.snd h)))
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, f.lt_iff_lt.mpr hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hq
    obtain ⟨⟨⟨x, hx, hxq1⟩, ⟨y, hy, hyq2⟩⟩, hlt⟩ := hq
    have hlt' : f x > f y := by
      change f.toEmbedding y < f.toEmbedding x
      rw [hxq1, hyq2]; exact hlt
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
      f.lt_iff_lt.mp hlt'⟩, Prod.ext hxq1 hyq2⟩
private theorem wordInvCount_insert_left {n : ℕ} {a : Fin n} {J K : Finset (Fin n)}
    (ha : a ∉ J) :
    wordInvCount (insert a J) K = (K.filter (· < a)).card + wordInvCount J K := by
  rw [wordInvCount_eq_sum_left, Finset.sum_insert ha, ← wordInvCount_eq_sum_left]
private theorem wordInvCount_insert_right {n : ℕ} {b : Fin n} {J K : Finset (Fin n)}
    (hb : b ∉ K) :
    wordInvCount J (insert b K) = (J.filter (b < ·)).card + wordInvCount J K := by
  rw [wordInvCount_eq_sum_right, Finset.sum_insert hb, ← wordInvCount_eq_sum_right]
/-- If `J` and `K` are not disjoint, `colConcat A A J K hk` repeats a column of `A` and has zero
determinant. -/
theorem det_colConcat_eq_zero_of_not_disjoint {m n k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (J : Set.powersetCard (Fin n) k₁)
    (K : Set.powersetCard (Fin n) k₂) (hk : k₁ + k₂ = m) (hnot : ¬ Disjoint J.val K.val) :
    (colConcat A A J K hk).det = 0 := by
  classical
  rw [Finset.not_disjoint_iff] at hnot
  obtain ⟨x, hxJ, hxK⟩ := hnot
  obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J x).mpr hxJ
  obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K x).mpr hxK
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha hb
  let c₁ : Fin m := Fin.cast hk (Fin.castAdd k₂ a)
  let c₂ : Fin m := Fin.cast hk (Fin.natAdd k₁ b)
  have hne : c₁ ≠ c₂ := fun h ↦ by
    have hval := congrArg Fin.val h
    simp only [c₁, c₂, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  refine Matrix.det_zero_of_column_eq hne fun i ↦ ?_
  rw [colConcat_apply_castAdd, colConcat_apply_natAdd, subCols_apply, subCols_apply, ha, hb]
private theorem orderEmbOfFin_cast_eq_of_eq {n p q : ℕ} {S T : Finset (Fin n)}
    (hST : S = T) (hS : S.card = p) (hT : T.card = q) (hpq : p = q) (x : Fin p) :
    S.orderEmbOfFin hS x = T.orderEmbOfFin hT (finCongr hpq x) := by
  subst hpq hST
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
/-- Determinant of a disjoint column concatenation `A^J A^K` equals `(-1)^inv(J K) * det (A^I)`
when `J` and `K` partition `I`. -/
theorem det_colConcat_eq_neg_one_pow_wordInvCount {m n k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (J : Set.powersetCard (Fin n) k₁)
    (K : Set.powersetCard (Fin n) k₂) (I : Set.powersetCard (Fin n) m) (hk : k₁ + k₂ = m)
    (hdisj : Disjoint J.val K.val) (hunion : J.val ∪ K.val = I.val) :
    (colConcat A A J K hk).det = (-1 : R) ^ wordInvCount J.val K.val * (subCols A I).det := by
  classical
  let p : Equiv.Perm (Fin (k₁ + k₂)) := Set.powersetCard.permOfDisjoint hdisj
  let e : Fin (k₁ + k₂) ≃ Fin m := finCongr hk
  let σ : Equiv.Perm (Fin m) := e.permCongr p
  have hUI : (Set.powersetCard.disjUnion hdisj).val = I.val := by
    rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union, hunion]
  have hsplit (x : Fin (k₁ + k₂)) :
      (hx : x.1 < k₁) → finSumFinEquiv.symm x = Sum.inl ⟨x.1, hx⟩ := fun _ ↦
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
  have hsplitR (x : Fin (k₁ + k₂)) :
      (hx : ¬ x.1 < k₁) → finSumFinEquiv.symm x = Sum.inr ⟨x.1 - k₁, by omega⟩ := fun _ ↦
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by dsimp; omega))
  have hcol : colConcat A A J K hk = (subCols A I).submatrix id σ := by
    ext i c
    simp only [submatrix_apply, id_eq, subCols_apply, σ, Equiv.permCongr_apply, e]
    rw [orderEmbOfFin_cast_eq_of_eq hUI.symm I.prop
      (Set.powersetCard.disjUnion hdisj).prop hk.symm]
    have hperm := Set.powersetCard.orderEmbOfFin_permOfDisjoint J K hdisj ((finCongr hk).symm c)
    have hcast : finCongr hk.symm ((finCongr hk) (p ((finCongr hk).symm c))) =
        p ((finCongr hk).symm c) := rfl
    rw [hcast, hperm, colConcat_apply]
    by_cases hc : c.1 < k₁
    · rw [hsplit ((finCongr hk).symm c) hc, Sum.elim_inl, dite_eq_left hc]; rfl
    · rw [hsplitR ((finCongr hk).symm c) hc, Sum.elim_inr, dite_eq_right hc]; rfl
  have hp_inv : (Finset.univ.inversions p).card = wordInvCount J.val K.val := by
    rw [Finset.inversions_univ, wordInvCount_def]
    let embU := (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
      (Set.powersetCard.disjUnion hdisj).prop
    have hp_val (x : Fin (k₁ + k₂)) :
        embU (p x) =
          Sum.elim (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)
            (finSumFinEquiv.symm x) :=
      Set.powersetCard.orderEmbOfFin_permOfDisjoint J K hdisj x
    refine Finset.card_bij (fun x _ ↦ (embU (p x.1), embU (p x.2))) (fun x hx ↦ ?_)
      (fun _ _ _ _ heq ↦ Prod.ext (p.injective (embU.injective (congrArg Prod.fst heq)))
        (p.injective (embU.injective (congrArg Prod.snd heq))))
      (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
      have hltU : embU (p x.2) < embU (p x.1) := embU.lt_iff_lt.mpr hx.2
      rw [hp_val x.1, hp_val x.2] at hltU
      by_cases h1 : x.1.1 < k₁ <;> by_cases h2 : x.2.1 < k₁
      · rw [hsplit x.1 h1, hsplit x.2 h2, Sum.elim_inl, Sum.elim_inl] at hltU
        have hlt_a := (J.val.orderEmbOfFin J.prop).lt_iff_lt.mp hltU
        exact absurd hx.1 (not_lt.mpr (le_of_lt hlt_a))
      · refine ⟨⟨?_, ?_⟩, embU.lt_iff_lt.mpr hx.2⟩
        · rw [hp_val, hsplit x.1 h1, Sum.elim_inl]; exact Finset.orderEmbOfFin_mem J.val J.prop _
        · rw [hp_val, hsplitR x.2 h2, Sum.elim_inr]; exact Finset.orderEmbOfFin_mem K.val K.prop _
      · exact absurd hx.1 (Fin.not_lt.mpr (by change x.2.1 ≤ x.1.1; omega))
      · rw [hsplitR x.1 h1, hsplitR x.2 h2, Sum.elim_inr, Sum.elim_inr] at hltU
        have hlt_b : x.2.1 - k₁ < x.1.1 - k₁ := (K.val.orderEmbOfFin K.prop).lt_iff_lt.mp hltU
        have h12 : x.1.1 < x.2.1 := hx.1; omega
    · simp only [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, hq2⟩, hlt⟩ := hq
      obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J q.1).mpr hq1
      obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K q.2).mpr hq2
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha hb
      let x₁ : Fin (k₁ + k₂) := Fin.castAdd k₂ a
      let x₂ : Fin (k₁ + k₂) := Fin.natAdd k₁ b
      have hx1 : embU (p x₁) = q.1 := by
        rw [hp_val, hsplit x₁ (by simp [x₁]), Sum.elim_inl]; exact ha
      have hx2 : embU (p x₂) = q.2 := by
        rw [hp_val, hsplitR x₂ (by simp [x₂]), Sum.elim_inr]; convert hb using 2; ext; simp [x₂]
      refine ⟨(x₁, x₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hx1 hx2⟩
      · simp only [x₁, x₂, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
      · exact embU.lt_iff_lt.mp (by rw [hx1, hx2]; exact hlt)
  rw [hcol, Matrix.det_permute', show Equiv.Perm.sign σ = Equiv.Perm.sign p from
      Equiv.Perm.sign_permCongr e p, TauCeti.sign_eq_neg_one_pow_card_inversion p, hp_inv]
  simp
end WordInversion

/-! ### 2. Strict-Upper Extraction and Lemma `\label{lem:IsWa}` -/

section StrictUpperLemma
/-- Strict upper-triangular extraction of `Y : Matrix (Fin n) (Fin n) R`, setting entries with
`j ≤ i` to `0`. -/
def strictUpperExtract {n : ℕ} {R : Type*} [Zero R] (Y : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i < j then Y i j else 0
/-- Definitional unfolding of `strictUpperExtract`. -/
theorem strictUpperExtract_def {n : ℕ} {R : Type*} [Zero R] (Y : Matrix (Fin n) (Fin n) R) :
    strictUpperExtract Y = Matrix.of fun i j ↦ if i < j then Y i j else 0 := rfl

@[simp, grind =]
theorem strictUpperExtract_apply {n : ℕ} {R : Type*} [Zero R] (Y : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : strictUpperExtract Y i j = if i < j then Y i j else 0 := rfl
private theorem strictUpperExtract_sub_transpose {n : ℕ} {R : Type*} [AddGroup R]
    {Y : Matrix (Fin n) (Fin n) R} (hY : Y.IsAlternating) :
    strictUpperExtract Y - (strictUpperExtract Y)ᵀ = Y := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.not_gt]
  · simp [hY.diag_eq_zero i]
  · simp [hji, hji.not_gt, hY.apply_symm j i]
private theorem strictUpperExtract_submatrix_of_strictMono {k n : ℕ} {R : Type*} [Zero R]
    (Y : Matrix (Fin n) (Fin n) R) {f : Fin k → Fin n} (hf : StrictMono f) :
    (strictUpperExtract Y).submatrix f f = strictUpperExtract (Y.submatrix f f) := by
  ext i j
  simp [hf.lt_iff_lt]

private theorem card_filter_lt_orderEmbOfFin_aux {m k : ℕ} (K : Finset (Fin m)) (hK : K.card = k)
    (c : Fin k) : (K.filter (· < K.orderEmbOfFin hK c)).card = (c : ℕ) := by
  let emb := K.orderEmbOfFin hK
  have hbij : (Finset.Iio c).card = (K.filter (· < emb c)).card := by
    refine Finset.card_bij (fun r _ ↦ emb r)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem K hK r,
        emb.lt_iff_lt.mpr (Finset.mem_Iio.mp hr)⟩)
      (fun _ _ _ _ heq ↦ emb.injective heq) (fun x hx ↦ ?_)
    have hx' := Finset.mem_filter.mp hx
    have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx'.1
    obtain ⟨r, rfl⟩ := hmem
    exact ⟨r, Finset.mem_Iio.mpr (emb.lt_iff_lt.mp hx'.2), rfl⟩
  rw [← hbij, Fin.card_Iio]

private theorem neg_one_pow_eq_of_add_even {R : Type*} [Ring R] {a b : ℕ}
    (h : Even (a + b)) : (-1 : R) ^ a = (-1 : R) ^ b := by
  obtain ⟨t, ht⟩ := h
  calc (-1 : R) ^ a
      = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ (a + b) * (-1 : R) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : R) ^ b := by rw [ht, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private def stepElem (k : ℕ) (b : Fin (2 * k + 1)) : Fin (2 * (k + 1)) :=
  Fin.cast (by omega) b.succ

private def stepEmb (k : ℕ) (b : Fin (2 * k + 1)) : Fin (2 * k) ↪o Fin (2 * (k + 1)) :=
  OrderEmbedding.ofStrictMono (fun j ↦ Fin.cast (by omega) (b.succAbove j).succ)
    (fun j₁ j₂ hj ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_right
      ((Fin.strictMono_succAbove b) hj) 1))

private theorem stepEmb_ne_zero (k : ℕ) (b : Fin (2 * k + 1)) (j : Fin (2 * k)) :
    stepEmb k b j ≠ 0 := fun h ↦
  Fin.succ_ne_zero (b.succAbove j) (Fin.ext (congrArg Fin.val h))

private theorem stepEmb_ne_stepElem (k : ℕ) (b : Fin (2 * k + 1)) (j : Fin (2 * k)) :
    stepEmb k b j ≠ stepElem k b := by
  intro h
  apply Fin.succAbove_ne b j
  exact Fin.succ_injective _ (Fin.ext (congrArg Fin.val h))

private theorem exists_stepEmb_eq {k : ℕ} {b : Fin (2 * k + 1)} {y : Fin (2 * (k + 1))}
    (hy0 : y ≠ 0) (hyb : y ≠ stepElem k b) : ∃ j : Fin (2 * k), stepEmb k b j = y := by
  have hy_pos : 0 < y.1 := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
  let z : Fin (2 * k + 1) := ⟨y.1 - 1, by have := y.isLt; omega⟩
  have hzb : z ≠ b := fun h ↦ hyb (Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [z] at hv
    simp only [stepElem, Fin.val_cast, Fin.val_succ]
    omega))
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hzb
  refine ⟨j, Fin.ext ?_⟩
  have hv := congrArg Fin.val hj
  change ((b.succAbove j).succ : ℕ) = y.1
  rw [Fin.val_succ, hv]
  dsimp [z]
  omega

private theorem orderEmbOfFin_erase_insert_eq {k : ℕ} {b : Fin (2 * k + 1)}
    (S : Set.powersetCard (Fin (2 * (k + 1))) (k + 1)) (S₀ : Set.powersetCard (Fin (2 * k)) k)
    {x : Fin (2 * (k + 1))} (hx : x ∉ S₀.val.map (stepEmb k b).toEmbedding)
    {g : Fin k → Fin (k + 1)} (hg : StrictMono g)
    (hg_ne : ∀ r : Fin k, S.val.orderEmbOfFin S.prop (g r) ≠ x)
    (hS : S.val = insert x (S₀.val.map (stepEmb k b).toEmbedding))
    (r : Fin k) :
    S.val.orderEmbOfFin S.prop (g r) = stepEmb k b (S₀.val.orderEmbOfFin S₀.prop r) := by
  have hxS : x ∈ S.val := by rw [hS]; exact Finset.mem_insert_self _ _
  have hcard : (S.val.erase x).card = k := by rw [Finset.card_erase_of_mem hxS, S.prop]; omega
  have hL : (fun i : Fin k ↦ S.val.orderEmbOfFin S.prop (g i)) =
      (S.val.erase x).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_erase.mpr ⟨hg_ne i, Finset.orderEmbOfFin_mem S.val S.prop (g i)⟩)
      ((S.val.orderEmbOfFin S.prop).strictMono.comp hg)
  have hR : (fun i : Fin k ↦ stepEmb k b (S₀.val.orderEmbOfFin S₀.prop i)) =
      (S.val.erase x).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hx (heq ▸ Finset.mem_map.mpr
          ⟨S₀.val.orderEmbOfFin S₀.prop i, Finset.orderEmbOfFin_mem S₀.val S₀.prop i, rfl⟩),
        by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨S₀.val.orderEmbOfFin S₀.prop i, Finset.orderEmbOfFin_mem S₀.val S₀.prop i, rfl⟩)⟩)
      ((stepEmb k b).strictMono.comp (S₀.val.orderEmbOfFin S₀.prop).strictMono)
  exact congrFun (hL.trans hR.symm) r

private theorem orderEmbOfFin_comp_succ_eq {k : ℕ} {b : Fin (2 * k + 1)}
    (J : Set.powersetCard (Fin (2 * (k + 1))) (k + 1)) (J₀ : Set.powersetCard (Fin (2 * k)) k)
    (hJ : J.val = insert 0 (J₀.val.map (stepEmb k b).toEmbedding)) :
    J.val.orderEmbOfFin J.prop 0 = 0 ∧
      ∀ a : Fin k,
        J.val.orderEmbOfFin J.prop a.succ = stepEmb k b (J₀.val.orderEmbOfFin J₀.prop a) := by
  have h0J : (0 : Fin (2 * (k + 1))) ∈ J.val := by rw [hJ]; exact Finset.mem_insert_self _ _
  obtain ⟨a₀, ha₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J 0).mpr h0J
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha₀
  have hJ0 : J.val.orderEmbOfFin J.prop 0 = 0 :=
    le_antisymm ((J.val.orderEmbOfFin J.prop).monotone (Fin.zero_le a₀) |>.trans ha₀.le)
      (Fin.zero_le _)
  refine ⟨hJ0, orderEmbOfFin_erase_insert_eq J J₀ (fun h ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact stepEmb_ne_zero k b j hj)
    Fin.strictMono_succ (fun r heq ↦ by
      have hlt := (J.val.orderEmbOfFin J.prop).strictMono (Fin.succ_pos r)
      rw [hJ0, heq] at hlt; exact lt_irrefl _ hlt) hJ⟩

private theorem orderEmbOfFin_comp_succAbove_eq {k : ℕ} {b : Fin (2 * k + 1)}
    (K : Set.powersetCard (Fin (2 * (k + 1))) (k + 1)) (K₀ : Set.powersetCard (Fin (2 * k)) k)
    (c : Fin (k + 1)) (hc : K.val.orderEmbOfFin K.prop c = stepElem k b)
    (hK : K.val = insert (stepElem k b) (K₀.val.map (stepEmb k b).toEmbedding)) (d : Fin k) :
    K.val.orderEmbOfFin K.prop (c.succAbove d) =
      stepEmb k b (K₀.val.orderEmbOfFin K₀.prop d) :=
  orderEmbOfFin_erase_insert_eq K K₀
    (fun h ↦ by obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact stepEmb_ne_stepElem k b j hj)
    (Fin.strictMono_succAbove c)
    (fun r heq ↦ Fin.succAbove_ne c r ((K.val.orderEmbOfFin K.prop).injective (heq.trans hc.symm)))
    hK d

private theorem sign_step_eq {k : ℕ} {R : Type*} [CommRing R] {b : Fin (2 * k + 1)}
    {J K : Set.powersetCard (Fin (2 * (k + 1))) (k + 1)}
    {J₀ K₀ : Set.powersetCard (Fin (2 * k)) k} {c : Fin (k + 1)}
    (hdisj : Disjoint J.val K.val) (hunion : J.val ∪ K.val = Finset.univ)
    (hJ : J.val = insert 0 (J₀.val.map (stepEmb k b).toEmbedding))
    (hK : K.val = insert (stepElem k b) (K₀.val.map (stepEmb k b).toEmbedding))
    (hc : K.val.orderEmbOfFin K.prop c = stepElem k b) :
    (-1 : R) ^ ((k + 1).choose 2 + wordInvCount J.val K.val + (c : ℕ)) =
      (-1 : R) ^ ((b : ℕ) + k.choose 2 + wordInvCount J₀.val K₀.val) := by
  classical
  have h0_notMem : (0 : Fin (2 * (k + 1))) ∉ J₀.val.map (stepEmb k b).toEmbedding := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact stepEmb_ne_zero k b j hj
  have hfb_notMem : stepElem k b ∉ K₀.val.map (stepEmb k b).toEmbedding := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact stepEmb_ne_stepElem k b j hj
  have hinv_step :
      wordInvCount J.val K.val =
        (J.val.filter (stepElem k b < ·)).card + wordInvCount J₀.val K₀.val := by
    rw [hJ, wordInvCount_insert_left h0_notMem]
    have hK0 : (K.val.filter (· < 0)).card = 0 := by simp
    rw [hK0, zero_add, hK, wordInvCount_insert_right hfb_notMem,
      wordInvCount_map (stepEmb k b) J₀.val K₀.val]
    congr 2
    ext y
    simp only [Finset.mem_filter]
    constructor
    · intro hy; exact ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩
    · intro hy
      rcases Finset.mem_insert.mp hy.1 with rfl | hy1
      · exact absurd hy.2 (Fin.not_lt_zero _)
      · exact ⟨hy1, hy.2⟩
  let j_lt := (J.val.filter (· < stepElem k b)).card
  let j_gt := (J.val.filter (stepElem k b < ·)).card
  have hxb_notMem : stepElem k b ∉ J.val :=
    Finset.disjoint_right.mp hdisj (by rw [hK]; exact Finset.mem_insert_self _ _)
  have hj_part : j_lt + j_gt = k + 1 := by
    have hdisj_j : Disjoint (J.val.filter (· < stepElem k b)) (J.val.filter (stepElem k b < ·)) :=
      Finset.disjoint_left.mpr fun y hy1 hy2 ↦
        lt_asymm (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
    have hunion_j : J.val.filter (· < stepElem k b) ∪ J.val.filter (stepElem k b < ·) = J.val := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
      rcases lt_trichotomy y (stepElem k b) with hlt | rfl | hgt
      · exact Or.inl ⟨hy, hlt⟩
      · exact absurd hy hxb_notMem
      · exact Or.inr ⟨hy, hgt⟩
    have hcard_u := Finset.card_union_of_disjoint hdisj_j
    rw [hunion_j, J.prop] at hcard_u; exact hcard_u.symm
  have hc_eq : (K.val.filter (· < stepElem k b)).card = (c : ℕ) := by
    rw [← hc]; exact card_filter_lt_orderEmbOfFin_aux K.val K.prop c
  have hlt_part : j_lt + (c : ℕ) = (b : ℕ) + 1 := by
    have hdisj_lt : Disjoint (J.val.filter (· < stepElem k b)) (K.val.filter (· < stepElem k b)) :=
      Finset.disjoint_left.mpr fun y hy1 hy2 ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1
    have hunion_lt : J.val.filter (· < stepElem k b) ∪ K.val.filter (· < stepElem k b) =
        Finset.Iio (stepElem k b) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iio]
      refine ⟨fun h ↦ h.elim And.right And.right, fun hy ↦ ?_⟩
      rcases Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ y) with hyJ | hyK
      · exact Or.inl ⟨hyJ, hy⟩
      · exact Or.inr ⟨hyK, hy⟩
    have hcard_u := Finset.card_union_of_disjoint hdisj_lt
    rw [hunion_lt, Fin.card_Iio, hc_eq] at hcard_u
    have hb_val : (stepElem k b : ℕ) = (b : ℕ) + 1 := rfl; omega
  have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
  refine neg_one_pow_eq_of_add_even ?_
  rw [hinv_step, hchoose]
  exact ⟨k.choose 2 + wordInvCount J₀.val K₀.val + (k + (b : ℕ) + 1 - j_lt), by omega⟩

private theorem lift_disjoint_and_union {k : ℕ} (b : Fin (2 * k + 1))
    {J₀ K₀ : Set.powersetCard (Fin (2 * k)) k}
    (hdisj0 : Disjoint J₀.val K₀.val) (hunion0 : J₀.val ∪ K₀.val = Finset.univ) :
    let Jval := insert (0 : Fin (2 * (k + 1))) (J₀.val.map (stepEmb k b).toEmbedding)
    let Kval := insert (stepElem k b) (K₀.val.map (stepEmb k b).toEmbedding)
    Disjoint Jval Kval ∧ Jval ∪ Kval = Finset.univ := by
  intro Jval Kval
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hyJ hyK
    simp only [Jval, Kval, Finset.mem_insert, Finset.mem_map] at hyJ hyK
    rcases hyJ with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hyK with h2 | ⟨j₂, hj₂, h2⟩
    · exact absurd h2.symm (by simp [stepElem])
    · exact stepEmb_ne_zero k b j₂ h2
    · exact stepEmb_ne_stepElem k b j₁ h2
    · have heq := (stepEmb k b).injective h2
      subst heq
      exact Finset.disjoint_left.mp hdisj0 hj₁ hj₂
  · ext y
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Jval, Kval, Finset.mem_insert,
      Finset.mem_map]
    by_cases hy0 : y = 0
    · exact Or.inl (Or.inl hy0)
    · by_cases hyb : y = stepElem k b
      · exact Or.inr (Or.inl hyb)
      · obtain ⟨j, hj⟩ := exists_stepEmb_eq hy0 hyb
        have hj_u : j ∈ J₀.val ∪ K₀.val := by rw [hunion0]; exact Finset.mem_univ j
        rcases Finset.mem_union.mp hj_u with hj1 | hj2
        · exact Or.inl (Or.inr ⟨j, hj1, hj⟩)
        · exact Or.inr (Or.inr ⟨j, hj2, hj⟩)

private def stepLiftJ (k : ℕ) (b : Fin (2 * k + 1))
    (J₀ : Set.powersetCard (Fin (2 * k)) k) :
    Set.powersetCard (Fin (2 * (k + 1))) (k + 1) :=
  ⟨insert 0 (J₀.val.map (stepEmb k b).toEmbedding), by
    have h0 : (0 : Fin (2 * (k + 1))) ∉ J₀.val.map (stepEmb k b).toEmbedding := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact stepEmb_ne_zero k b j hj
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem h0, Finset.card_map, J₀.prop]⟩

private def stepLiftK (k : ℕ) (b : Fin (2 * k + 1))
    (K₀ : Set.powersetCard (Fin (2 * k)) k) :
    Set.powersetCard (Fin (2 * (k + 1))) (k + 1) :=
  ⟨insert (stepElem k b) (K₀.val.map (stepEmb k b).toEmbedding), by
    have hfb : stepElem k b ∉ K₀.val.map (stepEmb k b).toEmbedding := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact stepEmb_ne_stepElem k b j hj
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hfb, Finset.card_map, K₀.prop]⟩

private theorem stepEmb_filter_map {k : ℕ} (b : Fin (2 * k + 1))
    (S : Finset (Fin (2 * (k + 1)))) (h0 : (0 : Fin (2 * (k + 1))) ∉ S)
    (hb : stepElem k b ∉ S) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ stepEmb k b j ∈ S).map (stepEmb k b).toEmbedding =
      S := by
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj, hjy⟩ ↦ hjy ▸ hj, fun hyS ↦ ?_⟩
  obtain ⟨j, rfl⟩ := exists_stepEmb_eq (fun h ↦ h0 (h ▸ hyS)) (fun h ↦ hb (h ▸ hyS))
  exact ⟨j, hyS, rfl⟩

private theorem sum_inv_det_strictUpper_succ_lhs {k : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R) :
    ∑ J : Set.powersetCard (Fin (2 * (k + 1))) (k + 1),
      ∑ K : Set.powersetCard (Fin (2 * (k + 1))) (k + 1),
        (if Disjoint J.val K.val ∧ J.val ∪ K.val = Finset.univ then
          (-1 : R) ^ ((k + 1).choose 2 + wordInvCount J.val K.val) *
            ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
              (K.val.orderEmbOfFin K.prop)).det
         else 0) =
      ∑ x ∈ (Finset.univ.filter fun p : Set.powersetCard (Fin (2 * (k + 1))) (k + 1) ×
          Set.powersetCard (Fin (2 * (k + 1))) (k + 1) ↦
          Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ ∧
            (0 : Fin (2 * (k + 1))) ∈ p.1.val) ×ˢ (Finset.univ : Finset (Fin (k + 1))),
        (-1 : R) ^ ((k + 1).choose 2 + wordInvCount x.1.1.val x.1.2.val + (x.2 : ℕ)) *
          Y 0 (x.1.2.val.orderEmbOfFin x.1.2.prop x.2) *
          (((strictUpperExtract Y).submatrix (x.1.1.val.orderEmbOfFin x.1.1.prop)
            (x.1.2.val.orderEmbOfFin x.1.2.prop)).submatrix
            (0 : Fin (k + 1)).succAbove x.2.succAbove).det := by
  classical
  let S_L : Finset (Set.powersetCard (Fin (2 * (k + 1))) (k + 1) ×
      Set.powersetCard (Fin (2 * (k + 1))) (k + 1)) :=
    Finset.univ.filter fun p ↦
      Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ ∧ (0 : Fin (2 * (k + 1))) ∈ p.1.val
  have hcol0 (J K : Set.powersetCard (Fin (2 * (k + 1))) (k + 1))
      (hpart : Disjoint J.val K.val ∧ J.val ∪ K.val = Finset.univ)
      (h0J : (0 : Fin (2 * (k + 1))) ∉ J.val) :
      ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
        (K.val.orderEmbOfFin K.prop)).det = 0 := by
    have h0K : (0 : Fin (2 * (k + 1))) ∈ K.val :=
      (Finset.mem_union.mp (by rw [hpart.2]; simp)).resolve_left h0J
    obtain ⟨c₀, hc₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K 0).mpr h0K
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hc₀
    have hK0 : K.val.orderEmbOfFin K.prop 0 = 0 :=
      le_antisymm ((K.val.orderEmbOfFin K.prop).monotone (Fin.zero_le c₀) |>.trans hc₀.le)
        (Fin.zero_le _)
    refine Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt
      ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
        (K.val.orderEmbOfFin K.prop)) Finset.univ {0} (by simp) fun r _ j hj ↦ ?_
    rw [Finset.mem_singleton] at hj; subst hj; simp [hK0]
  rw [← Fintype.sum_prod_type']
  have hfilt :
      ∑ p : Set.powersetCard (Fin (2 * (k + 1))) (k + 1) ×
          Set.powersetCard (Fin (2 * (k + 1))) (k + 1),
          (if Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ then
            (-1 : R) ^ ((k + 1).choose 2 + wordInvCount p.1.val p.2.val) *
              ((strictUpperExtract Y).submatrix (p.1.val.orderEmbOfFin p.1.prop)
                (p.2.val.orderEmbOfFin p.2.prop)).det
           else 0) =
        ∑ p ∈ S_L,
          (-1 : R) ^ ((k + 1).choose 2 + wordInvCount p.1.val p.2.val) *
            ((strictUpperExtract Y).submatrix (p.1.val.orderEmbOfFin p.1.prop)
              (p.2.val.orderEmbOfFin p.2.prop)).det := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ
    · by_cases h0 : (0 : Fin (2 * (k + 1))) ∈ p.1.val
      · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hp.2, h0⟩]
      · rw [ite_eq_left hp, ite_eq_right (fun h ↦ h0 h.2.2), hcol0 p.1 p.2 hp h0, mul_zero]
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp ⟨h.1, h.2.1⟩)]
  have hsum_L :
      ∑ p ∈ S_L,
          (-1 : R) ^ ((k + 1).choose 2 + wordInvCount p.1.val p.2.val) *
            ((strictUpperExtract Y).submatrix (p.1.val.orderEmbOfFin p.1.prop)
              (p.2.val.orderEmbOfFin p.2.prop)).det =
        ∑ p ∈ S_L, ∑ c : Fin (k + 1),
          (-1 : R) ^ ((k + 1).choose 2 + wordInvCount p.1.val p.2.val + (c : ℕ)) *
            Y 0 (p.2.val.orderEmbOfFin p.2.prop c) *
            (((strictUpperExtract Y).submatrix (p.1.val.orderEmbOfFin p.1.prop)
              (p.2.val.orderEmbOfFin p.2.prop)).submatrix
              (0 : Fin (k + 1)).succAbove c.succAbove).det := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hdisj, _, h0J⟩ := hp
    obtain ⟨a₀, ha₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem p.1 0).mpr h0J
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha₀
    have hJ0 : p.1.val.orderEmbOfFin p.1.prop 0 = 0 :=
      le_antisymm ((p.1.val.orderEmbOfFin p.1.prop).monotone (Fin.zero_le a₀) |>.trans ha₀.le)
        (Fin.zero_le _)
    let M := (strictUpperExtract Y).submatrix (p.1.val.orderEmbOfFin p.1.prop)
      (p.2.val.orderEmbOfFin p.2.prop)
    rw [Matrix.det_succ_row M 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h0K : (0 : Fin (2 * (k + 1))) ∉ p.2.val := Finset.disjoint_left.mp hdisj h0J
    have hcpos : (0 : Fin (2 * (k + 1))) < p.2.val.orderEmbOfFin p.2.prop c :=
      Fin.pos_iff_ne_zero.mpr fun heq ↦ h0K (heq ▸ Finset.orderEmbOfFin_mem p.2.val p.2.prop c)
    have hM0c : M 0 c = Y 0 (p.2.val.orderEmbOfFin p.2.prop c) := by simp [M, hJ0, hcpos]
    rw [hM0c, Fin.val_zero, zero_add, pow_add]; ring
  rw [hfilt, hsum_L, ← Finset.sum_product']

private noncomputable def stepLiftC (k : ℕ) (b : Fin (2 * k + 1))
    (K₀ : Set.powersetCard (Fin (2 * k)) k) : Fin (k + 1) :=
  ((stepLiftK k b K₀).val.orderIsoOfFin (stepLiftK k b K₀).prop).symm
    ⟨stepElem k b, Finset.mem_insert_self _ _⟩

private theorem stepLiftC_apply (k : ℕ) (b : Fin (2 * k + 1))
    (K₀ : Set.powersetCard (Fin (2 * k)) k) :
    (stepLiftK k b K₀).val.orderEmbOfFin (stepLiftK k b K₀).prop (stepLiftC k b K₀) =
      stepElem k b :=
  congrArg Subtype.val
    (((stepLiftK k b K₀).val.orderIsoOfFin (stepLiftK k b K₀).prop).apply_symm_apply _)

private theorem sum_inv_det_strictUpper_univ_succ_rhs {k : ℕ} {R : Type*} [CommRing R]
    {Y : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R} (hY : Y.IsAlternating)
    (ih : ∀ b : Fin (2 * k + 1),
      (hY.submatrix (stepEmb k b)).pfaffian =
        ∑ q ∈ (Finset.univ.filter fun q : Fin (2 * k + 1) ×
            (Set.powersetCard (Fin (2 * k)) k × Set.powersetCard (Fin (2 * k)) k) ↦
            Disjoint q.2.1.val q.2.2.val ∧ q.2.1.val ∪ q.2.2.val = Finset.univ).filter
            (fun q ↦ q.1 = b),
          (-1 : R) ^ (k.choose 2 + wordInvCount q.2.1.val q.2.2.val) *
            (((strictUpperExtract Y).submatrix (stepEmb k b) (stepEmb k b)).submatrix
              (q.2.1.val.orderEmbOfFin q.2.1.prop)
              (q.2.2.val.orderEmbOfFin q.2.2.prop)).det) :
    Y.pfaffian =
      ∑ q ∈ Finset.univ.filter fun q : Fin (2 * k + 1) ×
          (Set.powersetCard (Fin (2 * k)) k × Set.powersetCard (Fin (2 * k)) k) ↦
          Disjoint q.2.1.val q.2.2.val ∧ q.2.1.val ∪ q.2.2.val = Finset.univ,
        (-1 : R) ^ ((q.1 : ℕ) + k.choose 2 + wordInvCount q.2.1.val q.2.2.val) *
          Y 0 (stepElem k q.1) *
          (((strictUpperExtract Y).submatrix (stepEmb k q.1) (stepEmb k q.1)).submatrix
            (q.2.1.val.orderEmbOfFin q.2.1.prop)
            (q.2.2.val.orderEmbOfFin q.2.2.prop)).det := by
  classical
  let S_R := Finset.univ.filter fun q : Fin (2 * k + 1) ×
      (Set.powersetCard (Fin (2 * k)) k × Set.powersetCard (Fin (2 * k)) k) ↦
      Disjoint q.2.1.val q.2.2.val ∧ q.2.1.val ∪ q.2.2.val = Finset.univ
  rw [← hY.pfaffian_eq_pfaffian, hY.pfaffian_succ]
  have hterm (b : Fin (2 * k + 1)) :
      (-1 : R) ^ (b : ℕ) * Y 0 (Fin.cast (by omega) b.succ) *
          (hY.submatrix (fun j : Fin (2 * k) ↦
            Fin.cast (by omega) (b.succAbove j).succ)).pfaffian =
        ∑ q ∈ S_R.filter (fun q ↦ q.1 = b),
          (-1 : R) ^ ((q.1 : ℕ) + k.choose 2 + wordInvCount q.2.1.val q.2.2.val) *
            Y 0 (stepElem k q.1) *
            (((strictUpperExtract Y).submatrix (stepEmb k q.1) (stepEmb k q.1)).submatrix
              (q.2.1.val.orderEmbOfFin q.2.1.prop)
              (q.2.2.val.orderEmbOfFin q.2.2.prop)).det := by
    have hpf := IsAlternating.pfaffian_eq_of_eq
      (hY.submatrix (fun j : Fin (2 * k) ↦ Fin.cast (by omega) (b.succAbove j).succ))
      (hY.submatrix (stepEmb k b)) rfl fun _ _ ↦ rfl
    rw [hpf, ih b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqb : q.1 = b := (Finset.mem_filter.mp hq).2
    subst hqb
    change (-1 : R) ^ (q.1 : ℕ) * Y 0 (stepElem k q.1) * _ = _
    rw [pow_add, pow_add]; ring
  have hbi :
      Finset.univ.biUnion (fun b : Fin (2 * k + 1) ↦ S_R.filter (fun q ↦ q.1 = b)) = S_R := by
    ext q; rw [Finset.mem_biUnion]
    exact ⟨fun ⟨_, _, hq⟩ ↦ (Finset.mem_filter.mp hq).1,
      fun hq ↦ ⟨q.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩⟩
  have hsum_bi :
      ∑ q ∈ S_R, (-1 : R) ^ ((q.1 : ℕ) + k.choose 2 + wordInvCount q.2.1.val q.2.2.val) *
          Y 0 (stepElem k q.1) *
          (((strictUpperExtract Y).submatrix (stepEmb k q.1) (stepEmb k q.1)).submatrix
            (q.2.1.val.orderEmbOfFin q.2.1.prop) (q.2.2.val.orderEmbOfFin q.2.2.prop)).det =
        ∑ b : Fin (2 * k + 1), ∑ q ∈ S_R.filter (fun q ↦ q.1 = b),
          (-1 : R) ^ ((q.1 : ℕ) + k.choose 2 + wordInvCount q.2.1.val q.2.2.val) *
            Y 0 (stepElem k q.1) *
            (((strictUpperExtract Y).submatrix (stepEmb k q.1) (stepEmb k q.1)).submatrix
              (q.2.1.val.orderEmbOfFin q.2.1.prop) (q.2.2.val.orderEmbOfFin q.2.2.prop)).det := by
    nth_rw 1 [← hbi]
    refine Finset.sum_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    exact hne (((Finset.mem_filter.mp h1).2.symm).trans (Finset.mem_filter.mp h2).2)
  rw [hsum_bi]
  exact Finset.sum_congr rfl fun b _ ↦ hterm b

private theorem sum_inv_det_submatrix_strictUpper_univ {R : Type*} [CommRing R] :
    ∀ (k : ℕ) {Y : Matrix (Fin (2 * k)) (Fin (2 * k)) R}, Y.IsAlternating →
      ∑ J : Set.powersetCard (Fin (2 * k)) k, ∑ K : Set.powersetCard (Fin (2 * k)) k,
          (if Disjoint J.val K.val ∧ J.val ∪ K.val = Finset.univ then
            (-1 : R) ^ (k.choose 2 + wordInvCount J.val K.val) *
              ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
                (K.val.orderEmbOfFin K.prop)).det
           else 0) =
        Y.pfaffian
  | 0, Y, hY => by
    have huniq : ∀ S : Set.powersetCard (Fin 0) 0, S = ⟨∅, rfl⟩ := fun S ↦
      Subtype.ext (Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)
    rw [Finset.sum_eq_single ⟨∅, rfl⟩, Finset.sum_eq_single ⟨∅, rfl⟩]
    · simp [Matrix.det_isEmpty, pfaffian_zero_dim]
    · intro K _ hK; exact absurd (huniq K) hK
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro J _ hJ; exact absurd (huniq J) hJ
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | k + 1, Y, hY => by
    classical
    let S_L : Finset (Set.powersetCard (Fin (2 * (k + 1))) (k + 1) ×
        Set.powersetCard (Fin (2 * (k + 1))) (k + 1)) :=
      Finset.univ.filter fun p ↦
        Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ ∧
          (0 : Fin (2 * (k + 1))) ∈ p.1.val
    let S_R : Finset (Fin (2 * k + 1) ×
        (Set.powersetCard (Fin (2 * k)) k × Set.powersetCard (Fin (2 * k)) k)) :=
      Finset.univ.filter fun q ↦
        Disjoint q.2.1.val q.2.2.val ∧ q.2.1.val ∪ q.2.2.val = Finset.univ
    have ih_fb (b : Fin (2 * k + 1)) :
        (hY.submatrix (stepEmb k b)).pfaffian =
          ∑ q ∈ S_R.filter (fun q ↦ q.1 = b),
            (-1 : R) ^ (k.choose 2 + wordInvCount q.2.1.val q.2.2.val) *
              (((strictUpperExtract Y).submatrix (stepEmb k b) (stepEmb k b)).submatrix
                (q.2.1.val.orderEmbOfFin q.2.1.prop)
                (q.2.2.val.orderEmbOfFin q.2.2.prop)).det := by
      rw [(hY.submatrix (stepEmb k b)).pfaffian_eq_pfaffian,
        ← sum_inv_det_submatrix_strictUpper_univ k (hY.submatrix (stepEmb k b)),
        ← Fintype.sum_prod_type',
        ← Finset.sum_filter (p := fun p : Set.powersetCard (Fin (2 * k)) k ×
          Set.powersetCard (Fin (2 * k)) k ↦
          Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ)]
      refine Finset.sum_bij (fun p _ ↦ (b, p))
        (fun p hp ↦ by
          simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp, trivial⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun q hq ↦ by
          simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩, Prod.ext hq.2.symm rfl⟩)
        (fun p _ ↦ by rw [strictUpperExtract_submatrix_of_strictMono Y (stepEmb k b).strictMono])
    rw [sum_inv_det_strictUpper_succ_lhs Y, sum_inv_det_strictUpper_univ_succ_rhs hY ih_fb]
    symm
    refine Finset.sum_bij
      (fun q _ ↦ ((stepLiftJ k q.1 q.2.1, stepLiftK k q.1 q.2.2), stepLiftC k q.1 q.2.2))
      ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hdisj, hunion⟩ := lift_disjoint_and_union q.1 hq.1 hq.2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdisj, hunion, Finset.mem_insert_self _ _⟩, Finset.mem_univ _⟩
    · intro q₁ _ q₂ _ heq
      have hJK := (Prod.mk.inj heq).1
      have hstep : stepElem k q₁.1 = stepElem k q₂.1 := by
        rw [← stepLiftC_apply k q₁.1 q₁.2.2, ← stepLiftC_apply k q₂.1 q₂.2.2,
          (Prod.mk.inj hJK).2, (Prod.mk.inj heq).2]
      have hb_eq : q₁.1 = q₂.1 := Fin.succ_injective _ (Fin.ext (congrArg Fin.val hstep))
      rcases q₁ with ⟨b₁, J₁, K₁⟩; rcases q₂ with ⟨b₂, J₂, K₂⟩
      dsimp only at hb_eq; subst hb_eq
      have h0_nm (S : Finset (Fin (2 * k))) :
          (0 : Fin (2 * (k + 1))) ∉ S.map (stepEmb k b₁).toEmbedding := fun h ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact stepEmb_ne_zero k b₁ j hj
      have hb_nm (S : Finset (Fin (2 * k))) :
          stepElem k b₁ ∉ S.map (stepEmb k b₁).toEmbedding := fun h ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact stepEmb_ne_stepElem k b₁ j hj
      have hJ_map : J₁.val.map (stepEmb k b₁).toEmbedding =
          J₂.val.map (stepEmb k b₁).toEmbedding := by
        have her := congrArg (fun S ↦ Finset.erase S 0) (congrArg Subtype.val (Prod.mk.inj hJK).1)
        dsimp only [stepLiftJ] at her
        rwa [Finset.erase_insert (h0_nm _), Finset.erase_insert (h0_nm _)] at her
      have hK_map : K₁.val.map (stepEmb k b₁).toEmbedding =
          K₂.val.map (stepEmb k b₁).toEmbedding := by
        have her := congrArg (fun S ↦ Finset.erase S (stepElem k b₁))
          (congrArg Subtype.val (Prod.mk.inj hJK).2)
        dsimp only [stepLiftK] at her
        rwa [Finset.erase_insert (hb_nm _), Finset.erase_insert (hb_nm _)] at her
      rw [Subtype.ext (Finset.map_injective _ hJ_map), Subtype.ext (Finset.map_injective _ hK_map)]
    · intro x hx
      rw [Finset.mem_product] at hx
      have hxL := hx.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxL
      obtain ⟨hdisj, hunion, h0J⟩ := hxL
      rcases x with ⟨⟨J, K⟩, c⟩
      dsimp only at hdisj hunion h0J
      have h0K : (0 : Fin (2 * (k + 1))) ∉ K.val := Finset.disjoint_left.mp hdisj h0J
      have hc_pos : 0 < (K.val.orderEmbOfFin K.prop c : ℕ) :=
        Nat.pos_of_ne_zero fun h ↦
          h0K ((Fin.ext h : K.val.orderEmbOfFin K.prop c = 0) ▸
            Finset.orderEmbOfFin_mem K.val K.prop c)
      let b : Fin (2 * k + 1) := ⟨(K.val.orderEmbOfFin K.prop c : ℕ) - 1, by
        have := (K.val.orderEmbOfFin K.prop c).isLt; omega⟩
      have hstep_c : stepElem k b = K.val.orderEmbOfFin K.prop c := Fin.ext (by
        simp only [stepElem, Fin.val_cast, Fin.val_succ, b]; omega)
      have hstep_K : stepElem k b ∈ K.val := hstep_c ▸ Finset.orderEmbOfFin_mem K.val K.prop c
      have hstep_J : stepElem k b ∉ J.val := Finset.disjoint_right.mp hdisj hstep_K
      let J₀set : Finset (Fin (2 * k)) := Finset.univ.filter fun j ↦ stepEmb k b j ∈ J.val
      let K₀set : Finset (Fin (2 * k)) := Finset.univ.filter fun j ↦ stepEmb k b j ∈ K.val
      have hJ₀_eq : J₀set = Finset.univ.filter fun j ↦ stepEmb k b j ∈ J.val.erase 0 := by
        ext j; simp only [J₀set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨stepEmb_ne_zero k b j, h⟩, fun h ↦ h.2⟩
      have hK₀_eq : K₀set =
          Finset.univ.filter fun j ↦ stepEmb k b j ∈ K.val.erase (stepElem k b) := by
        ext j; simp only [K₀set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨stepEmb_ne_stepElem k b j, h⟩, fun h ↦ h.2⟩
      have hJ₀_map : J₀set.map (stepEmb k b).toEmbedding = J.val.erase 0 := by
        rw [hJ₀_eq]
        exact stepEmb_filter_map b (J.val.erase 0) (Finset.notMem_erase 0 J.val)
          (fun h ↦ hstep_J (Finset.mem_of_mem_erase h))
      have hK₀_map : K₀set.map (stepEmb k b).toEmbedding = K.val.erase (stepElem k b) := by
        rw [hK₀_eq]
        exact stepEmb_filter_map b (K.val.erase (stepElem k b))
          (fun h ↦ h0K (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ K.val)
      have hJ₀_card : J₀set.card = k := by
        have hcm := Finset.card_map (stepEmb k b).toEmbedding (s := J₀set)
        rw [hJ₀_map, Finset.card_erase_of_mem h0J, J.prop] at hcm; omega
      have hK₀_card : K₀set.card = k := by
        have hcm := Finset.card_map (stepEmb k b).toEmbedding (s := K₀set)
        rw [hK₀_map, Finset.card_erase_of_mem hstep_K, K.prop] at hcm; omega
      let J₀ : Set.powersetCard (Fin (2 * k)) k := ⟨J₀set, hJ₀_card⟩
      let K₀ : Set.powersetCard (Fin (2 * k)) k := ⟨K₀set, hK₀_card⟩
      refine ⟨(b, (J₀, K₀)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [J₀, K₀, J₀set, K₀set] at hj1 hj2
        rw [Finset.mem_filter] at hj1 hj2
        exact Finset.disjoint_left.mp hdisj hj1.2 hj2.2
      · ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, J₀, K₀, J₀set, K₀set]
        rw [Finset.mem_filter, Finset.mem_filter]
        simpa [Finset.mem_univ] using Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ _)
      · have hJeq : stepLiftJ k b J₀ = J := Subtype.ext (by
          dsimp only [stepLiftJ, J₀]; rw [hJ₀_map, Finset.insert_erase h0J])
        have hKeq : stepLiftK k b K₀ = K := Subtype.ext (by
          dsimp only [stepLiftK, K₀]; rw [hK₀_map, Finset.insert_erase hstep_K])
        have hc_eq : stepLiftC k b K₀ = c := by
          apply (K.val.orderEmbOfFin K.prop).injective
          have hc1 := stepLiftC_apply k b K₀
          rw [hKeq] at hc1
          exact hc1.trans hstep_c
        exact Prod.ext (Prod.ext hJeq hKeq) hc_eq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hdisj, hunion⟩ := lift_disjoint_and_union q.1 hq.1 hq.2
      have hsign := sign_step_eq (R := R) (J := stepLiftJ k q.1 q.2.1)
        (K := stepLiftK k q.1 q.2.2) (J₀ := q.2.1) (K₀ := q.2.2) (c := stepLiftC k q.1 q.2.2)
        hdisj hunion rfl rfl (stepLiftC_apply k q.1 q.2.2)
      have hmat :
          (((strictUpperExtract Y).submatrix
              ((stepLiftJ k q.1 q.2.1).val.orderEmbOfFin (stepLiftJ k q.1 q.2.1).prop)
              ((stepLiftK k q.1 q.2.2).val.orderEmbOfFin (stepLiftK k q.1 q.2.2).prop)).submatrix
              (0 : Fin (k + 1)).succAbove (stepLiftC k q.1 q.2.2).succAbove) =
            ((strictUpperExtract Y).submatrix (stepEmb k q.1) (stepEmb k q.1)).submatrix
              (q.2.1.val.orderEmbOfFin q.2.1.prop) (q.2.2.val.orderEmbOfFin q.2.2.prop) := by
        ext a d; simp only [submatrix_apply, Fin.zero_succAbove]
        rw [(orderEmbOfFin_comp_succ_eq (stepLiftJ k q.1 q.2.1) q.2.1 rfl).2 a,
          orderEmbOfFin_comp_succAbove_eq (stepLiftK k q.1 q.2.2) q.2.2 (stepLiftC k q.1 q.2.2)
            (stepLiftC_apply k q.1 q.2.2) rfl d]
      rw [stepLiftC_apply k q.1 q.2.2, hmat, ← hsign, add_assoc]

/-- **Inversion-signed strict-upper minor identity**:
for any even `m : ℕ`, alternating matrix `Y : Matrix (Fin n) (Fin n) R`, and `m`-subset
`I ⊆ Fin n`, summing
`(-1) ^ ((m / 2).choose 2 + wordInvCount J K) * det (strictUpperExtract Y)_{J, K}`
over all ordered partitions `J ⊔ K = I` of size `m / 2` equals `Y.principalSubPfaffian I`. -/
theorem sum_inv_det_submatrix_strictUpper_eq_principalSubPfaffian {m n : ℕ} {R : Type*}
    [CommRing R] (hm : Even m) {Y : Matrix (Fin n) (Fin n) R} (hY : Y.IsAlternating)
    (I : Set.powersetCard (Fin n) m) :
    ∑ J : Set.powersetCard (Fin n) (m / 2), ∑ K : Set.powersetCard (Fin n) (m / 2),
        (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
          (-1 : R) ^ ((m / 2).choose 2 + wordInvCount J.val K.val) *
            ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
              (K.val.orderEmbOfFin K.prop)).det
         else 0) =
      Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ := by
  classical
  let k := m / 2
  have hk : m = 2 * k := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)).symm
  let S_even : EvenFinset n := ⟨I.val, by rw [I.prop]; exact hm⟩
  let emb : Fin (2 * k) ↪o Fin n := I.val.orderEmbOfFin (by rw [I.prop, hk])
  have hpf : Y.principalSubPfaffian S_even = (Y.submatrix emb emb).pfaffian :=
    principalSubPfaffian_eq_of_strictMono Y S_even emb.strictMono
      (fun a ↦ Finset.orderEmbOfFin_mem I.val (by rw [I.prop, hk]) a)
      (by dsimp only [S_even]; rw [I.prop, hk])
  rw [hpf, ← sum_inv_det_submatrix_strictUpper_univ k (hY.submatrix emb),
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Finset.sum_filter (p := fun p : Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k ↦
      Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = I.val),
    ← Finset.sum_filter (p := fun p : Set.powersetCard (Fin (2 * k)) k ×
      Set.powersetCard (Fin (2 * k)) k ↦
      Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = Finset.univ)]
  symm
  let mapEmb (S : Set.powersetCard (Fin (2 * k)) k) : Set.powersetCard (Fin n) k :=
    ⟨S.val.map emb.toEmbedding, by rw [Set.powersetCard.mem_iff, Finset.card_map, S.prop]⟩
  refine Finset.sum_bij (fun p _ ↦ (mapEmb p.1, mapEmb p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hy1
      obtain ⟨a₂, ha₂, haeq⟩ := Finset.mem_map.mp hy2
      exact Finset.disjoint_left.mp hp.1 ha₁ (emb.injective haeq ▸ ha₂)
    · ext y; simp only [Finset.mem_union, Finset.mem_map, mapEmb]
      constructor
      · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) <;> exact Finset.orderEmbOfFin_mem I.val _ _
      · intro hy
        obtain ⟨a, rfl⟩ : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
        rcases Finset.mem_union.mp (by rw [hp.2]; exact Finset.mem_univ a) with h1 | h2
        · exact Or.inl ⟨a, h1, rfl⟩
        · exact Or.inr ⟨a, h2, rfl⟩
  · intro p₁ _ p₂ _ heq
    have h1 := Finset.map_injective emb.toEmbedding (congrArg Subtype.val (Prod.mk.inj heq).1)
    have h2 := Finset.map_injective emb.toEmbedding (congrArg Subtype.val (Prod.mk.inj heq).2)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hp_map (S : Finset (Fin n)) (hS : S ⊆ I.val) :
        (S.preimage emb emb.injective.injOn).map emb.toEmbedding = S := by
      ext y; simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨a, ha, haeq⟩ ↦ haeq ▸ ha, fun hy ↦ ?_⟩
      obtain ⟨a, ha⟩ : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hS hy
      exact ⟨a, by rwa [show (emb : Fin (2 * k) → Fin n) a = y from ha], ha⟩
    have hp₁_map := hp_map q.1.val (fun y hy ↦ by rw [← hq.2]; exact Finset.mem_union_left _ hy)
    have hp₂_map := hp_map q.2.val (fun y hy ↦ by rw [← hq.2]; exact Finset.mem_union_right _ hy)
    let p₁ : Set.powersetCard (Fin (2 * k)) k := ⟨q.1.val.preimage emb emb.injective.injOn, by
      have := Finset.card_map emb.toEmbedding (s := q.1.val.preimage emb emb.injective.injOn)
      rw [hp₁_map, q.1.prop] at this; exact this.symm⟩
    let p₂ : Set.powersetCard (Fin (2 * k)) k := ⟨q.2.val.preimage emb emb.injective.injOn, by
      have := Finset.card_map emb.toEmbedding (s := q.2.val.preimage emb emb.injective.injOn)
      rw [hp₂_map, q.2.prop] at this; exact this.symm⟩
    refine ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Prod.ext (Subtype.ext hp₁_map) (Subtype.ext hp₂_map)⟩
    · rw [Finset.disjoint_left]; intro a ha1 ha2
      dsimp only [p₁] at ha1; dsimp only [p₂] at ha2
      exact Finset.disjoint_left.mp hq.1 (Finset.mem_preimage.mp ha1) (Finset.mem_preimage.mp ha2)
    · ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      have ha : emb a ∈ q.1.val ∪ q.2.val := by
        rw [hq.2]; exact Finset.orderEmbOfFin_mem I.val (by rw [I.prop, hk]) a
      dsimp only [p₁, p₂]
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact Or.inl (Finset.mem_preimage.mpr h1)
      · exact Or.inr (Finset.mem_preimage.mpr h2)
  · intro p _
    have hmap_emb (S : Set.powersetCard (Fin (2 * k)) k) :
        ⇑((mapEmb S).val.orderEmbOfFin (mapEmb S).prop) =
          ⇑emb ∘ ⇑(S.val.orderEmbOfFin S.prop) :=
      (Finset.orderEmbOfFin_unique (mapEmb S).prop
        (fun a ↦ Finset.mem_map.mpr ⟨S.val.orderEmbOfFin S.prop a,
          Finset.orderEmbOfFin_mem S.val S.prop a, rfl⟩)
        (emb.strictMono.comp (S.val.orderEmbOfFin S.prop).strictMono)).symm
    have hmat :
        (strictUpperExtract Y).submatrix ((mapEmb p.1).val.orderEmbOfFin (mapEmb p.1).prop)
            ((mapEmb p.2).val.orderEmbOfFin (mapEmb p.2).prop) =
          (strictUpperExtract (Y.submatrix emb emb)).submatrix
            (p.1.val.orderEmbOfFin p.1.prop) (p.2.val.orderEmbOfFin p.2.prop) := by
      rw [hmap_emb p.1, hmap_emb p.2, ← strictUpperExtract_submatrix_of_strictMono Y emb.strictMono]
      rfl
    rw [wordInvCount_map emb p.1.val p.2.val, hmat]

end StrictUpperLemma

/-! ### 3. Ishikawa--Wakayama Pfaffian Minor Summation Formula -/

section IshikawaWakayama

/-- **Ishikawa--Wakayama Pfaffian minor summation formula**:
for any even `m : ℕ`, `A : Matrix (Fin m) (Fin n) R`, and alternating matrix
`Y : Matrix (Fin n) (Fin n) R` over an arbitrary commutative ring `R`,
`∑ I, Y.principalSubPfaffian I * det (A^I) = evenPfaffian hm (A * Y * Aᵀ)`. -/
theorem sum_principalSubPfaffian_mul_det_subCols {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A : Matrix (Fin m) (Fin n) R) {Y : Matrix (Fin n) (Fin n) R}
    (hY : Y.IsAlternating) :
    ∑ I : Set.powersetCard (Fin n) m,
        Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ * (subCols A I).det =
      evenPfaffian hm (A * Y * Aᵀ) := by
  classical
  let X : Matrix (Fin n) (Fin n) R := strictUpperExtract Y
  have hXY : A * Y * Aᵀ = A * X * Aᵀ - A * Xᵀ * Aᵀ := by
    rw [← strictUpperExtract_sub_transpose hY, Matrix.mul_sub, Matrix.sub_mul]
  have hk : m / 2 + m / 2 = m := by obtain ⟨k, rfl⟩ := hm; omega
  rw [hXY, evenPfaffian_mul_sub_mul_transpose hm A A X, minorSumF_def, Finset.mul_sum]
  have hterm (J : Set.powersetCard (Fin n) (m / 2)) :
      (-1 : R) ^ (m / 2).choose 2 *
          ∑ K : Set.powersetCard (Fin n) (m / 2),
            (X.submatrix (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)).det *
              (colConcat A A J K hk).det =
        ∑ K : Set.powersetCard (Fin n) (m / 2), ∑ I : Set.powersetCard (Fin n) m,
          (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
            (-1 : R) ^ ((m / 2).choose 2 + wordInvCount J.val K.val) *
              (X.submatrix (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)).det
           else 0) * (subCols A I).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hdisj : Disjoint J.val K.val
    · let I₀ : Set.powersetCard (Fin n) m :=
        ⟨J.val ∪ K.val, by
          rw [Set.powersetCard.mem_iff, Finset.card_union_of_disjoint hdisj, J.prop, K.prop, hk]⟩
      rw [Finset.sum_eq_single I₀]
      · rw [ite_eq_left ⟨hdisj, rfl⟩,
          det_colConcat_eq_neg_one_pow_wordInvCount A J K I₀ hk hdisj rfl, pow_add]; ring
      · intro I _ hI
        simp [show J.val ∪ K.val ≠ I.val from fun h ↦ hI (Subtype.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ I₀) hmem
    · rw [det_colConcat_eq_zero_of_not_disjoint A J K hk hdisj, mul_zero, mul_zero]
      exact (Finset.sum_eq_zero (f := fun I : Set.powersetCard (Fin n) m ↦
        (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
          (-1 : R) ^ ((m / 2).choose 2 + wordInvCount J.val K.val) *
            (X.submatrix (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)).det
         else 0) * (subCols A I).det) fun I _ ↦ by simp [hdisj]).symm
  rw [Finset.sum_congr rfl fun J _ ↦ hterm J, Finset.sum_comm]
  have hswap :
      (∑ K : Set.powersetCard (Fin n) (m / 2), ∑ J : Set.powersetCard (Fin n) (m / 2),
          ∑ I : Set.powersetCard (Fin n) m,
            (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
              (-1 : R) ^ ((m / 2).choose 2 + wordInvCount J.val K.val) *
                (X.submatrix (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)).det
             else 0) * (subCols A I).det) =
        ∑ I : Set.powersetCard (Fin n) m,
          (∑ J : Set.powersetCard (Fin n) (m / 2), ∑ K : Set.powersetCard (Fin n) (m / 2),
            (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
              (-1 : R) ^ ((m / 2).choose 2 + wordInvCount J.val K.val) *
                (X.submatrix (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)).det
             else 0)) * (subCols A I).det := by
    rw [Finset.sum_comm]
    trans ∑ J : Set.powersetCard (Fin n) (m / 2), ∑ I : Set.powersetCard (Fin n) m,
        ∑ K : Set.powersetCard (Fin n) (m / 2),
          (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
            (-1 : R) ^ ((m / 2).choose 2 + wordInvCount J.val K.val) *
              (X.submatrix (J.val.orderEmbOfFin J.prop) (K.val.orderEmbOfFin K.prop)).det
           else 0) * (subCols A I).det
    · exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ ↦ ?_; simp_rw [← Finset.sum_mul]
  rw [hswap]; symm
  exact Finset.sum_congr rfl fun I _ ↦
    congrArg (· * (subCols A I).det)
      (sum_inv_det_submatrix_strictUpper_eq_principalSubPfaffian hm hY I)

/-- **Ishikawa--Wakayama Pfaffian minor summation for skew-symmetric matrices in `2`-torsion-free
rings**: whenever doubling has trivial kernel (`∀ x : R, x + x = 0 → x = 0`), `Yᵀ = -Y` suffices
in place of `Y.IsAlternating`. -/
theorem sum_principalSubPfaffian_mul_det_subCols_of_transpose_eq_neg {m n : ℕ} {R : Type*}
    [CommRing R] (h2 : ∀ x : R, x + x = 0 → x = 0) (hm : Even m)
    (A : Matrix (Fin m) (Fin n) R) {Y : Matrix (Fin n) (Fin n) R} (hY : Yᵀ = -Y) :
    ∑ I : Set.powersetCard (Fin n) m,
        Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ * (subCols A I).det =
      evenPfaffian hm (A * Y * Aᵀ) :=
  sum_principalSubPfaffian_mul_det_subCols hm A ((isAlternating_iff_transpose_eq_neg h2 Y).mpr hY)

end IshikawaWakayama

/-! ### 4. Okada's Minor Summation Formula and Odd-`m` Matrix Augmentation -/

section Okada

/-- **Okada's minor summation formula**: for any even `m : ℕ` and
`A : Matrix (Fin m) (Fin n) R` over a commutative ring `R`,
`∑_{|I| = m} det (A^I) = evenPfaffian hm (A * U_n * Aᵀ - A * U_nᵀ * Aᵀ)`. -/
theorem sum_det_subCols_of_even {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A : Matrix (Fin m) (Fin n) R) :
    ∑ I : Set.powersetCard (Fin n) m, (subCols A I).det =
      evenPfaffian hm (A * strictUpperOnes n R * Aᵀ - A * (strictUpperOnes n R)ᵀ * Aᵀ) := by
  have h := sum_principalSubPfaffian_mul_det_subCols hm A (isAlternating_upperOnesAlt R n)
  have hY : A * upperOnesAlt R n * Aᵀ =
      A * strictUpperOnes n R * Aᵀ - A * (strictUpperOnes n R)ᵀ * Aᵀ := by
    rw [← strictUpperOnes_sub_transpose_eq_upperOnesAlt n R, Matrix.mul_sub, Matrix.sub_mul]
  rw [hY] at h
  simpa only [principalSubPfaffian_upperOnesAlt, one_mul] using h

/-- Bordered `(m + 1) × (n + 1)` matrix augmentation of `A : Matrix (Fin m) (Fin n) R` for
evaluating odd-size minor sums via Okada's even-size formula: places `A` in the upper-left
`m × n` block, `1` at `(Fin.last m, Fin.last n)`, and `0` elsewhere on the last row and column.
-/
def okadaAugment {m n : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if (j : ℕ) < n then 0 else 1

/-- Definitional unfolding of `okadaAugment`. -/
theorem okadaAugment_def {m n : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin m) (Fin n) R) :
    okadaAugment A = Matrix.of fun (i : Fin (m + 1)) (j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if (j : ℕ) < n then 0 else 1 := rfl

@[simp, grind =]
theorem okadaAugment_apply {m n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    okadaAugment A i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if (j : ℕ) < n then 0 else 1 := rfl

/-- Upper-left `m × n` block evaluation of `okadaAugment`. -/
theorem okadaAugment_castSucc_castSucc {m n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    okadaAugment A i.castSucc j.castSucc = A i j := by simp [okadaAugment_apply, i.isLt, j.isLt]

/-- Upper-right column evaluation of `okadaAugment`. -/
theorem okadaAugment_castSucc_last {m n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    okadaAugment A i.castSucc (Fin.last n) = 0 := by simp [okadaAugment_apply, i.isLt]

/-- Lower-left row evaluation of `okadaAugment`. -/
theorem okadaAugment_last_castSucc {m n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    okadaAugment A (Fin.last m) j.castSucc = 0 := by simp [okadaAugment_apply, j.isLt]

/-- Bottom-right `(Fin.last m, Fin.last n)` corner evaluation of `okadaAugment`. -/
theorem okadaAugment_last_last {m n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin m) (Fin n) R) :
    okadaAugment A (Fin.last m) (Fin.last n) = 1 := by simp [okadaAugment_apply]

@[simp]
theorem map_okadaAugment {m n : ℕ} {R S F : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S]
    (f : F) (A : Matrix (Fin m) (Fin n) R) :
    (okadaAugment A).map f = okadaAugment (A.map f) := by
  ext i j; simp only [Matrix.map_apply, okadaAugment_apply]; split_ifs <;> simp

/-- **Odd-size Okada minor summation via matrix augmentation**: for any odd `m : ℕ` and
`A : Matrix (Fin m) (Fin n) R` over a commutative ring `R`,
`∑_{|I| = m} det (A^I)` equals Okada's even-size Pfaffian evaluated on `okadaAugment A`. -/
theorem sum_det_subCols_of_odd {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Odd m) (A : Matrix (Fin m) (Fin n) R) :
    ∑ I : Set.powersetCard (Fin n) m, (subCols A I).det =
      evenPfaffian hm.add_one
        (okadaAugment A * strictUpperOnes (n + 1) R * (okadaAugment A)ᵀ -
          okadaAugment A * (strictUpperOnes (n + 1) R)ᵀ * (okadaAugment A)ᵀ) := by
  classical
  rw [← sum_det_subCols_of_even hm.add_one (okadaAugment A)]
  let S_last : Finset (Set.powersetCard (Fin (n + 1)) (m + 1)) :=
    Finset.univ.filter fun J ↦ Fin.last n ∈ J.val
  have hzero (J : Set.powersetCard (Fin (n + 1)) (m + 1)) (hnot : Fin.last n ∉ J.val) :
      (subCols (okadaAugment A) J).det = 0 := by
    refine Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt (subCols (okadaAugment A) J)
      {Fin.last m} Finset.univ (by simp) fun r hr c _ ↦ ?_
    rw [Finset.mem_singleton] at hr; subst hr
    have hc_lt : (J.val.orderEmbOfFin J.prop c : ℕ) < n :=
      Fin.val_lt_last fun heq ↦ hnot (heq ▸ Finset.orderEmbOfFin_mem J.val J.prop c)
    simp [subCols_apply, okadaAugment_apply, hc_lt]
  have hsum_filt :
      ∑ J : Set.powersetCard (Fin (n + 1)) (m + 1), (subCols (okadaAugment A) J).det =
        ∑ J ∈ S_last, (subCols (okadaAugment A) J).det :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun J _ hJ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ; exact hzero J hJ).symm
  rw [hsum_filt]
  let liftI (I : Set.powersetCard (Fin n) m) : Set.powersetCard (Fin (n + 1)) (m + 1) :=
    ⟨insert (Fin.last n) (I.val.map Fin.castSuccEmb), by
      have hnot : Fin.last n ∉ I.val.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, Finset.card_map, I.prop]⟩
  refine Finset.sum_bij (fun I _ ↦ liftI I)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
    (fun I₁ _ I₂ _ heq ↦ ?_) (fun J hJ ↦ ?_) (fun I _ ↦ ?_)
  · have h1 : Fin.last n ∉ I₁.val.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    have h2 : Fin.last n ∉ I₂.val.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    have her := congrArg (fun S ↦ Finset.erase S (Fin.last n)) (congrArg Subtype.val heq)
    rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
    exact Subtype.ext (Finset.map_injective Fin.castSuccEmb her)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_last] at hJ
    let Iset : Finset (Fin n) := (J.val.erase (Fin.last n)).preimage Fin.castSucc
      (Fin.castSucc_injective n).injOn
    have hI_map : Iset.map Fin.castSuccEmb = J.val.erase (Fin.last n) := by
      ext x; refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun a ↦ ?_) x
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_erase,
        Fin.castSucc_ne_last, ne_eq, not_false_eq_true, true_and, Iset, Finset.mem_preimage]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ (Fin.castSucc_injective n hba) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hI_card : Iset.card = m := by
      have := Finset.card_map Fin.castSuccEmb (s := Iset)
      rw [hI_map, Finset.card_erase_of_mem hJ, J.prop] at this; omega
    refine ⟨⟨Iset, hI_card⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only [liftI]; rw [hI_map, Finset.insert_erase hJ]
  · let J := liftI I
    have hlast_J : Fin.last n ∈ J.val := Finset.mem_insert_self _ _
    have hJ_last : J.val.orderEmbOfFin J.prop (Fin.last m) = Fin.last n := by
      obtain ⟨c, hc⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J (Fin.last n)).mpr
        hlast_J
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hc
      exact le_antisymm (Fin.le_last _) (hc ▸ (J.val.orderEmbOfFin J.prop).monotone (Fin.le_last c))
    have hJ_castSucc (c : Fin m) :
        J.val.orderEmbOfFin J.prop c.castSucc = (I.val.orderEmbOfFin I.prop c).castSucc := by
      have hcard_er : (J.val.erase (Fin.last n)).card = m := by
        rw [Finset.card_erase_of_mem hlast_J, J.prop]; omega
      have hL : (fun r : Fin m ↦ J.val.orderEmbOfFin J.prop r.castSucc) =
          (J.val.erase (Fin.last n)).orderEmbOfFin hcard_er :=
        Finset.orderEmbOfFin_unique hcard_er (fun r ↦ Finset.mem_erase.mpr
          ⟨fun heq ↦ lt_irrefl _ (by
            have hlt := (J.val.orderEmbOfFin J.prop).strictMono (Fin.castSucc_lt_last r)
            rwa [hJ_last, heq] at hlt), Finset.orderEmbOfFin_mem J.val J.prop r.castSucc⟩)
          ((J.val.orderEmbOfFin J.prop).strictMono.comp Fin.strictMono_castSucc)
      have hR : (fun r : Fin m ↦ (I.val.orderEmbOfFin I.prop r).castSucc) =
          (J.val.erase (Fin.last n)).orderEmbOfFin hcard_er :=
        Finset.orderEmbOfFin_unique hcard_er (fun r ↦ Finset.mem_erase.mpr
          ⟨Fin.castSucc_ne_last _, Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨I.val.orderEmbOfFin I.prop r, Finset.orderEmbOfFin_mem I.val I.prop r, rfl⟩)⟩)
          (Fin.strictMono_castSucc.comp (I.val.orderEmbOfFin I.prop).strictMono)
      exact congrFun (hL.trans hR.symm) c
    let M := subCols (okadaAugment A) J
    rw [Matrix.det_succ_row M (Fin.last m), Finset.sum_eq_single (Fin.last m)]
    · have hpow : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hdiag : M (Fin.last m) (Fin.last m) = 1 := by simp [M, subCols_apply, hJ_last]
      have hsub : M.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = subCols A I := by
        ext r c; simp [M, Fin.succAbove_last, subCols_apply, hJ_castSucc]
      rw [hpow, one_mul, hdiag, one_mul, hsub]
    · intro c _ hc
      obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hc
      have h0 : M (Fin.last m) c'.castSucc = 0 := by simp [M, subCols_apply, hJ_castSucc]
      simp [h0]
    · intro hmem; exact absurd (Finset.mem_univ (Fin.last m)) hmem

end Okada

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuity

private lemma orderEmbOfFin_pair_iw {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    ⇑(({a, b} : Finset (Fin n)).orderEmbOfFin hcard) = ![a, b] :=
  (Finset.orderEmbOfFin_unique hcard (fun x ↦ by fin_cases x <;> simp)
    fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all).symm

private lemma orderEmbOfFin_pair_of_eq {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 2)
    {a b : Fin n} (hab : a < b) (heq : S = {a, b}) :
    ⇑(S.orderEmbOfFin hS) = ![a, b] := heq ▸ orderEmbOfFin_pair_iw hab (heq ▸ hS)

private lemma orderEmbOfFin_triple_iw {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (hcard : ({a, b, c} : Finset (Fin n)).card = 3) :
    ⇑(({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard) = ![a, b, c] :=
  (Finset.orderEmbOfFin_unique hcard (fun x ↦ by fin_cases x <;> simp)
    fun x y hxy ↦ by have hac := hab.trans hbc; fin_cases x <;> fin_cases y <;> simp_all).symm

private lemma orderEmbOfFin_triple_of_eq {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 3)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) (heq : S = {a, b, c}) :
    ⇑(S.orderEmbOfFin hS) = ![a, b, c] := heq ▸ orderEmbOfFin_triple_iw hab hbc (heq ▸ hS)

/-- Concrete `m = 4, n = 4` non-vacuity check for the inversion-signed strict-upper minor identity:
evaluated on `symplecticBlockDiag 2 R`, the unique contributing partition `J = {0, 2}`,
`K = {1, 3}` has nonzero inversion count `wordInvCount J K = 1`, and both sides evaluate
independently to `1 ≠ 0`. -/
theorem sum_inv_det_submatrix_strictUpper_nontrivial_fin_four
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 4 := ⟨2, rfl⟩
    let Y := symplecticBlockDiag 2 R
    let I : Set.powersetCard (Fin 4) 4 := ⟨Finset.univ, by simp⟩
    let J₀ : Set.powersetCard (Fin 4) 2 :=
      ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let K₀ : Set.powersetCard (Fin 4) 2 :=
      ⟨{1, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    wordInvCount J₀.val K₀.val = 1 ∧
      (∑ J : Set.powersetCard (Fin 4) (4 / 2), ∑ K : Set.powersetCard (Fin 4) (4 / 2),
        (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
          (-1 : R) ^ ((4 / 2).choose 2 + wordInvCount J.val K.val) *
            ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
              (K.val.orderEmbOfFin K.prop)).det
         else 0)) = 1 ∧
      Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ = 1 ∧
      Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ ≠ 0 := by
  intro hm Y I J₀ K₀
  have hinv : wordInvCount J₀.val K₀.val = 1 := by decide
  have hJ0 : ⇑(J₀.val.orderEmbOfFin J₀.prop) = ![0, 2] :=
    orderEmbOfFin_pair_iw (by decide) J₀.prop
  have hK0 : ⇑(K₀.val.orderEmbOfFin K₀.prop) = ![1, 3] :=
    orderEmbOfFin_pair_iw (by decide) K₀.prop
  have hRHS : Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ = 1 := by
    rw [principalSubPfaffian_eq_of_strictMono Y ⟨I.val, by rw [I.prop]; exact hm⟩
        (m := 2) (f := id) strictMono_id (fun _ ↦ Finset.mem_univ _) (by simp [I]),
      submatrix_id_id, ← (isAlternating_symplecticBlockDiag 2 R).pfaffian_eq_pfaffian,
      pfaffian_symplecticBlockDiag]
  have hLHS :
      (∑ J : Set.powersetCard (Fin 4) (4 / 2), ∑ K : Set.powersetCard (Fin 4) (4 / 2),
        (if Disjoint J.val K.val ∧ J.val ∪ K.val = I.val then
          (-1 : R) ^ ((4 / 2).choose 2 + wordInvCount J.val K.val) *
            ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
              (K.val.orderEmbOfFin K.prop)).det
         else 0)) = 1 := by
    have hvanish (J K : Set.powersetCard (Fin 4) (4 / 2)) (hne : J ≠ J₀ ∨ K ≠ K₀)
        (hdisj : Disjoint J.val K.val) (hunion : J.val ∪ K.val = I.val) :
        ((strictUpperExtract Y).submatrix (J.val.orderEmbOfFin J.prop)
          (K.val.orderEmbOfFin K.prop)).det = 0 := by
      have hj01 : J.val.orderEmbOfFin J.prop 0 < J.val.orderEmbOfFin J.prop 1 :=
        (J.val.orderEmbOfFin J.prop).strictMono (by decide : (0 : Fin 2) < 1)
      have hJ_val : J.val = {J.val.orderEmbOfFin J.prop 0, J.val.orderEmbOfFin J.prop 1} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [J.prop, Finset.card_pair hj01.ne])).symm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.orderEmbOfFin_mem J.val J.prop 0
        · rw [Finset.mem_singleton.mp hx1]; exact Finset.orderEmbOfFin_mem J.val J.prop 1
      by_cases hj0_zero : J.val.orderEmbOfFin J.prop 0 = 0
      · by_cases hj1_two : J.val.orderEmbOfFin J.prop 1 = 2
        · have hJ_eq : J = J₀ := Subtype.ext (by rw [hJ_val, hj0_zero, hj1_two])
          have hK_eq : K = K₀ := Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hxK ↦ by
            have hnx : x ∉ J₀.val := Finset.disjoint_right.mp (hJ_eq ▸ hdisj) hxK
            fin_cases x <;> first | exact absurd (by decide) hnx | exact (by decide))
            (by rw [K.prop, K₀.prop]))
          exact absurd (Or.elim hne (fun h ↦ h hJ_eq) (fun h ↦ h hK_eq)) id
        · refine Matrix.det_eq_zero_of_row_eq_zero (1 : Fin (4 / 2)) fun c ↦ ?_
          rw [submatrix_apply, strictUpperExtract_apply]
          have hcK := Finset.orderEmbOfFin_mem K.val K.prop c
          have hne_c : K.val.orderEmbOfFin K.prop c ≠ J.val.orderEmbOfFin J.prop 1 := fun h ↦
            Finset.disjoint_left.mp hdisj (Finset.orderEmbOfFin_mem J.val J.prop 1) (h ▸ hcK)
          rw [hj0_zero] at hj01
          generalize J.val.orderEmbOfFin J.prop 1 = x at hj01 hj1_two hne_c ⊢
          fin_cases x
          · exact absurd hj01 (lt_irrefl _)
          · split_ifs with hlt
            · have hlt' : (1 : ℕ) < (K.val.orderEmbOfFin K.prop c : ℕ) := hlt
              have hne_div : (1 : ℕ) / 2 ≠ (K.val.orderEmbOfFin K.prop c : ℕ) / 2 := by omega
              simp [Y, symplecticBlockDiag_apply, hne_div]
            · rfl
          · exact absurd rfl hj1_two
          · split_ifs with hlt
            · have := (K.val.orderEmbOfFin K.prop c).isLt
              have hlt' : (3 : ℕ) < (K.val.orderEmbOfFin K.prop c : ℕ) := hlt; omega
            · rfl
      · have h0_notJ : (0 : Fin 4) ∉ J.val := by
          rw [hJ_val, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · exact hj0_zero h.symm
          · exact Fin.not_lt_zero _ (h ▸ hj01)
        have h0K : (0 : Fin 4) ∈ K.val :=
          (Finset.mem_union.mp (by rw [hunion]; simp [I])).resolve_left h0_notJ
        obtain ⟨c₀, hc₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K 0).mpr h0K
        rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hc₀
        have hK0' : K.val.orderEmbOfFin K.prop 0 = 0 :=
          le_antisymm ((K.val.orderEmbOfFin K.prop).monotone (Fin.zero_le c₀) |>.trans hc₀.le)
            (Fin.zero_le _)
        exact Matrix.det_eq_zero_of_column_eq_zero 0 fun r ↦ by simp [hK0']
    rw [Finset.sum_eq_single J₀]
    · rw [Finset.sum_eq_single K₀]
      · have hdisj0 : Disjoint J₀.val K₀.val := by decide
        have hunion0 : J₀.val ∪ K₀.val = I.val := by decide
        rw [ite_eq_left ⟨hdisj0, hunion0⟩, hinv, show (4 / 2 : ℕ).choose 2 + 1 = 2 by decide,
          neg_one_sq, one_mul, Matrix.det_fin_two]
        simp [hJ0, hK0, Y, symplecticBlockDiag_apply]
      · intro K _ hK; split_ifs with hp
        · rw [hvanish J₀ K (Or.inr hK) hp.1 hp.2, mul_zero]
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ K₀) hmem
    · intro J _ hJ; refine Finset.sum_eq_zero fun K _ ↦ ?_; split_ifs with hp
      · rw [hvanish J K (Or.inl hJ) hp.1 hp.2, mul_zero]
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ J₀) hmem
  refine ⟨hinv, hLHS, hRHS, hRHS ▸ one_ne_zero⟩

/-- Concrete `m = 2, n = 3` non-vacuity check for the Ishikawa--Wakayama Pfaffian minor summation:
both sides evaluate independently to `1 ≠ 0` over any nontrivial commutative ring `R`. -/
theorem sum_principalSubPfaffian_mul_det_subCols_nontrivial_fin_two_three
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 2 := even_two
    let A : Matrix (Fin 2) (Fin 3) R := Matrix.of fun i j ↦
      if i.1 = j.1 ∨ (i = 1 ∧ j = 2) then 1 else 0
    let Y : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦
      if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0
    Y.IsAlternating ∧
      (∑ I : Set.powersetCard (Fin 3) 2,
        Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ * (subCols A I).det) = 1 ∧
      evenPfaffian hm (A * Y * Aᵀ) = 1 ∧
      evenPfaffian hm (A * Y * Aᵀ) ≠ 0 := by
  intro hm A Y
  have hY : Y.IsAlternating := isAlternating_iff.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Y],
     fun i ↦ by fin_cases i <;> simp [Y]⟩
  have hRHS : evenPfaffian hm (A * Y * Aᵀ) = 1 := by
    have hM : A * Y * Aᵀ = upperOnesAlt R 2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Y, upperOnesAlt_apply, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hM, evenPfaffian_eq_of_strictMono hm (upperOnesAlt R 2) (k := 1) (f := id)
        strictMono_id rfl, submatrix_id_id,
      ← (isAlternating_upperOnesAlt R (2 * 1)).pfaffian_eq_pfaffian, pfaffian_upperOnesAlt]
  let e : Fin 3 ≃ Set.powersetCard (Fin 3) 2 :=
    Set.powersetCard.ofSingleton.trans
      (Set.powersetCard.compl (show 2 + 1 = Fintype.card (Fin 3) by decide))
  have hLHS :
      (∑ I : Set.powersetCard (Fin 3) 2,
        Y.principalSubPfaffian ⟨I.val, by rw [I.prop]; exact hm⟩ * (subCols A I).det) = 1 := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    have hs0 : ⟨(e 0).val, by rw [(e 0).prop]; exact hm⟩ =
        EvenFinset.pair (show (1 : Fin 3) < 2 by decide) := Subtype.ext (by decide)
    have hs1 : ⟨(e 1).val, by rw [(e 1).prop]; exact hm⟩ =
        EvenFinset.pair (show (0 : Fin 3) < 2 by decide) := Subtype.ext (by decide)
    have hs2 : ⟨(e 2).val, by rw [(e 2).prop]; exact hm⟩ =
        EvenFinset.pair (show (0 : Fin 3) < 1 by decide) := Subtype.ext (by decide)
    have he1 := orderEmbOfFin_pair_of_eq (e 1).prop (by decide : (0 : Fin 3) < 2) (by decide)
    rw [hs0, hs1, hs2, principalSubPfaffian_pair, principalSubPfaffian_pair,
      principalSubPfaffian_pair]
    have hdet1 : (subCols A (e 1)).det = 1 := by
      rw [Matrix.det_fin_two]; simp [subCols_apply, he1, A]
    simp [Y, hdet1]
  refine ⟨hY, hLHS, hRHS, ?_⟩
  rw [hRHS]
  exact one_ne_zero

/-- Concrete `m = 2, n = 3` non-vacuity check for Okada's even minor summation formula:
all three `2 × 2` minors of `A` are nonzero (`1, -1, -1`), and both sides evaluate independently
to `-1 ≠ 0` over every nontrivial commutative ring `R`. -/
theorem sum_det_subCols_of_even_nontrivial_fin_two_three
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 2 := even_two
    let A : Matrix (Fin 2) (Fin 3) R := Matrix.of fun i j ↦
      if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 1)) then 1 else 0
    (∑ I : Set.powersetCard (Fin 3) 2, (subCols A I).det) = -1 ∧
      evenPfaffian hm (A * strictUpperOnes 3 R * Aᵀ - A * (strictUpperOnes 3 R)ᵀ * Aᵀ) = -1 ∧
      (∑ I : Set.powersetCard (Fin 3) 2, (subCols A I).det) ≠ 0 := by
  intro hm A
  have hRHS :
      evenPfaffian hm (A * strictUpperOnes 3 R * Aᵀ - A * (strictUpperOnes 3 R)ᵀ * Aᵀ) = -1 := by
    have hM : A * strictUpperOnes 3 R * Aᵀ - A * (strictUpperOnes 3 R)ᵀ * Aᵀ =
        -(upperOnesAlt R 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, strictUpperOnes_apply, upperOnesAlt_apply, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hM, evenPfaffian_neg, evenPfaffian_eq_of_strictMono hm (upperOnesAlt R 2) (k := 1)
        (f := id) strictMono_id rfl, submatrix_id_id,
      ← (isAlternating_upperOnesAlt R (2 * 1)).pfaffian_eq_pfaffian, pfaffian_upperOnesAlt]
    simp
  let e : Fin 3 ≃ Set.powersetCard (Fin 3) 2 :=
    Set.powersetCard.ofSingleton.trans
      (Set.powersetCard.compl (show 2 + 1 = Fintype.card (Fin 3) by decide))
  have hLHS : (∑ I : Set.powersetCard (Fin 3) 2, (subCols A I).det) = -1 := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    have he0 := orderEmbOfFin_pair_of_eq (e 0).prop (by decide : (1 : Fin 3) < 2) (by decide)
    have he1 := orderEmbOfFin_pair_of_eq (e 1).prop (by decide : (0 : Fin 3) < 2) (by decide)
    have he2 := orderEmbOfFin_pair_of_eq (e 2).prop (by decide : (0 : Fin 3) < 1) (by decide)
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [subCols_apply, he0, he1, he2, A]
  refine ⟨hLHS, hRHS, ?_⟩
  rw [hLHS]
  exact neg_ne_zero.mpr one_ne_zero

/-- Concrete `m = 3, n = 4` non-vacuity check for odd-size Okada matrix augmentation
(`sum_det_subCols_of_odd`): three `3 × 3` minors are nonzero (`1, 1, -1`), and both sides
evaluate independently to `1 ≠ 0` over every nontrivial commutative ring `R`. -/
theorem sum_det_subCols_of_odd_nontrivial_fin_three_four
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Odd 3 := ⟨1, rfl⟩
    let A : Matrix (Fin 3) (Fin 4) R := Matrix.of fun i j ↦
      if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) then 1
      else 0
    (∑ I : Set.powersetCard (Fin 4) 3, (subCols A I).det) = 1 ∧
      evenPfaffian hm.add_one
        (okadaAugment A * strictUpperOnes 5 R * (okadaAugment A)ᵀ -
          okadaAugment A * (strictUpperOnes 5 R)ᵀ * (okadaAugment A)ᵀ) = 1 ∧
      (∑ I : Set.powersetCard (Fin 4) 3, (subCols A I).det) ≠ 0 := by
  intro hm A
  have hRHS :
      evenPfaffian hm.add_one
        (okadaAugment A * strictUpperOnes 5 R * (okadaAugment A)ᵀ -
          okadaAugment A * (strictUpperOnes 5 R)ᵀ * (okadaAugment A)ᵀ) = 1 := by
    let M := okadaAugment A * strictUpperOnes 5 R * (okadaAugment A)ᵀ -
      okadaAugment A * (strictUpperOnes 5 R)ᵀ * (okadaAugment A)ᵀ
    rw [evenPfaffian_eq_of_strictMono hm.add_one M (k := 2) (f := id) strictMono_id rfl,
      pfaffian_fin_four]
    have hM (i j : Fin 4) (hij : i < j) :
        M i j = if i = 0 ∧ j = 1 then 0 else if i = 0 ∧ j = 2 then 3
          else if i = 1 ∧ j = 3 then 1 else 2 := by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals simp [M, A, okadaAugment_apply, strictUpperOnes_apply, Matrix.mul_apply,
        Fin.sum_univ_five]
      all_goals ring
    simp only [submatrix_id_id, hM 0 1 (by decide), hM 2 3 (by decide), hM 0 2 (by decide),
      hM 1 3 (by decide), hM 0 3 (by decide), hM 1 2 (by decide)]
    norm_num
  let e : Fin 4 ≃ Set.powersetCard (Fin 4) 3 :=
    Set.powersetCard.ofSingleton.trans
      (Set.powersetCard.compl (show 3 + 1 = Fintype.card (Fin 4) by decide))
  have hLHS : (∑ I : Set.powersetCard (Fin 4) 3, (subCols A I).det) = 1 := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_four]
    have he0 := orderEmbOfFin_triple_of_eq (e 0).prop (by decide : (1 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) (by decide)
    have he1 := orderEmbOfFin_triple_of_eq (e 1).prop (by decide : (0 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) (by decide)
    have he2 := orderEmbOfFin_triple_of_eq (e 2).prop (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 3) (by decide)
    have he3 := orderEmbOfFin_triple_of_eq (e 3).prop (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2) (by decide)
    rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [subCols_apply, he0, he1, he2, he3, A]
  refine ⟨hLHS, hRHS, ?_⟩
  rw [hLHS]
  exact one_ne_zero

end NonVacuity

end Papers.arxiv_2603_21021
