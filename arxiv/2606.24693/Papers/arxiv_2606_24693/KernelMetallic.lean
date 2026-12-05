module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24693.Applications
public import Papers.arxiv_2606_24693.KernelMethod

/-!
# Kernel Method Cardinalities and Nullities for Metallic Mean Wang Tiles

This module formalizes the exact edge-label and tile cardinalities and the kernel-method rank and
nullity statistics for the metallic mean Wang tile family $\mathcal{C}_n$ (`metallicStripedSet n`)
from Kari, Labbé, and Mostert (`arXiv:2606.24693v1`):

* Exact label-set cardinality `#V_n = 3 * n + 4` for all `n : ℕ` (`card_metallicLabelSet`), exact
  tile-set cardinality `#\mathcal{C}_n = n ^ 2 + 8 * n + 13` for all `n ≥ 1`
  (`card_metallicChipTiles`), and the `n = 1` witness `#V_1 = 7 ≠ 6`, `#\mathcal{C}_1 = 22 ≠ 16`
  (`metallic_table1_n1_witness`).
* Exact real nullity `4` and rank `6 * n + 4` for the boundary-incidence map and matrix of
  `metallicStripedSet n` for all `n ≥ 1` (`finrank_ker_incidenceLinMap_metallicStripedSet`,
  `rank_incidenceIntMatrix_metallicStripedSet`).
* Exact real nullity `6` and rank `6 * n + 6` for the pullback difference map and augmented matrix
  of `metallicStripedSet n` for all `n ≥ 1` (`finrank_ker_pullbackDiff_metallicStripedSet`,
  `finrank_ker_augmentedIntMatrix_metallicStripedSet`,
  `rank_augmentedIntMatrix_metallicStripedSet`).

## Main declarations

* `metallicLabelEquiv`, `instFintypeMetallicLabelSet`, `card_metallicLabelSet`,
  `card_metallicChipTiles`, `metallic_table1_n1_witness`.
* `finrank_ker_incidenceLinMap_metallicStripedSet`, `rank_incidenceIntMatrix_metallicStripedSet`,
  `finrank_ker_pullbackDiff_metallicStripedSet`,
  `finrank_ker_augmentedIntMatrix_metallicStripedSet`,
  `rank_augmentedIntMatrix_metallicStripedSet`.

## Source correspondence

* `main.tex`:  (lines
  1935–2002) and row 6 of  (line 2568).

## Formalization Notes

* In row 6 of  (`main.tex` line 2568), $\mathcal{C}_n$ is
  listed with `#I = #J = 3(n + 1)` and `#\mathcal{C}_n = (n + 3)^2`. From
   (`main.tex` lines 1935–2002), `#V_n = 3n + 4` for all
  `n : ℕ` (`card_metallicLabelSet`) and `#\mathcal{C}_n = n^2 + 8n + 13` for `n ≥ 1`
  (`card_metallicChipTiles`), with `n = 1` witness `#V_1 = 7 ≠ 6` and `#\mathcal{C}_1 = 22 ≠ 16`
  (`metallic_table1_n1_witness`). The nullities `4` and `6` hold verbatim for all `n ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

open Dynamics

section MetallicMeanStats

private lemma finrank_ker_augmented_eq_pullbackDiff {I J : Type*} [Fintype I] [Fintype J]
    (S : StripedWangSet I J) :
    Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (pullbackDiff (S.stripeLinMap ℝ) (S.incidenceLinMap ℝ))) := by
  let e := LinearEquiv.sumArrowLequivProdArrow StripeType (I ⊕ J) ℝ ℝ
  have hcomp : (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin =
      (pullbackDiff (S.stripeLinMap ℝ) (S.incidenceLinMap ℝ)).comp e.toLinearMap := by
    ext v t; exact congrFun (S.mulVecLin_augmentedIntMatrix_apply ℝ v) t
  rw [hcomp]; exact LinearEquiv.finrank_eq (e.ofSubmodules _ _ (by ext x; simp [LinearMap.mem_ker]))

/-- Canonical equivalence partitioning `↥(metallicLabelSet n)` into `(0, 0, c)` (`Fin (n + 2)`),
`(0, 1, c + 1)` (`Fin (n + 1)`), and `(1, 1, c + 1)` (`Fin (n + 1)`). -/
def metallicLabelEquiv (n : ℕ) :
    ↥(metallicLabelSet n) ≃ Fin (n + 2) ⊕ (Fin (n + 1) ⊕ Fin (n + 1)) where
  toFun v :=
    if v.1.1 = 0 then
      if v.1.2.1 = 0 then Sum.inl ⟨v.1.2.2.toNat, by
        have hv := mem_metallicLabelSet_iff.mp v.2; omega⟩
      else Sum.inr (Sum.inl ⟨(v.1.2.2 - 1).toNat, by
        have hv := mem_metallicLabelSet_iff.mp v.2; omega⟩)
    else Sum.inr (Sum.inr ⟨(v.1.2.2 - 1).toNat, by
      have hv := mem_metallicLabelSet_iff.mp v.2; omega⟩)
  invFun
    | Sum.inl k => ⟨(0, 0, (k : ℤ)), by simp; omega⟩
    | Sum.inr (Sum.inl k) => ⟨(0, 1, (k : ℤ) + 1), by simp; omega⟩
    | Sum.inr (Sum.inr k) => ⟨(1, 1, (k : ℤ) + 1), by simp; omega⟩
  left_inv v := by
    have hv := mem_metallicLabelSet_iff.mp v.2
    by_cases h0 : v.1.1 = 0 <;> by_cases h1 : v.1.2.1 = 0 <;> (ext <;> simp [h0, h1] <;> omega)
  right_inv x := by rcases x with k | (k | k) <;> simp

/-- Canonical `Fintype` instance on `↥(metallicLabelSet n)` induced by `metallicLabelEquiv n`. -/
instance instFintypeMetallicLabelSet (n : ℕ) : Fintype ↥(metallicLabelSet n) :=
  Fintype.ofEquiv _ (metallicLabelEquiv n).symm

/-- For every `n : ℕ`, `metallicLabelSet n` has exact cardinality `3 * n + 4`. -/
theorem card_metallicLabelSet (n : ℕ) : Nat.card ↥(metallicLabelSet n) = 3 * n + 4 := by
  rw [Nat.card_congr (metallicLabelEquiv n)]; simp only [Nat.card_sum, Nat.card_fin]; omega

private def m00 (n c : ℕ) (hc : c ≤ n + 1) : ↥(metallicLabelSet n) :=
  ⟨(0, 0, (c : ℤ)), by simp; omega⟩
private def m01 (n c : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ n + 1) : ↥(metallicLabelSet n) :=
  ⟨(0, 1, (c : ℤ)), by simp; omega⟩
private def m11 (n c : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ n + 1) : ↥(metallicLabelSet n) :=
  ⟨(1, 1, (c : ℤ)), by simp; omega⟩

private lemma chipPair_mem_bounds {n : ℕ} {u v : ↥(metallicLabelSet n)}
    (htu : metallicTheta n u.1 v.1 ∈ metallicLabelSet n) :
    (u.1.1 = 0 → v.1.1 = 0 → (v.1.2.1 = 0 → v.1.2.2 = (n : ℤ)) ∧ (n : ℤ) ≤ v.1.2.2) ∧
    (u.1.1 = 0 → v.1.1 ≠ 0 → u.1.2.2 ≤ (n : ℤ) ∧ (n : ℤ) ≤ v.1.2.2) ∧
    (u.1.1 ≠ 0 → v.1.1 ≠ 0 → u.1.2.2 ≤ (n : ℤ)) := by
  have hu := mem_metallicLabelSet_iff.mp u.2; have hv := mem_metallicLabelSet_iff.mp v.2
  have hm := mem_metallicLabelSet_iff.mp htu
  simp only [metallicTheta_fst, metallicTheta_snd_fst, metallicTheta_snd_snd] at hm
  refine ⟨fun hu0 hv0 ↦ ?_, fun hu0 hv0 ↦ ?_, fun hu0 hv0 ↦ ?_⟩
  · simp only [hu0, hv0, ↓reduceIte] at hm; exact ⟨fun h1 ↦ by omega, by omega⟩
  · simp only [hu0, hv0, ↓reduceIte] at hm; exact ⟨by omega, by omega⟩
  · simp only [hu0, hv0, ↓reduceIte] at hm; omega

private def chipBlock00 (n : ℕ) (hn : 1 ≤ n) : Fin 3 → ↥(metallicLabelSet n)
  | ⟨0, _⟩ => m00 n n (by omega)
  | ⟨1, _⟩ => m01 n n hn (by omega)
  | ⟨2, _⟩ => m01 n (n + 1) (by omega) (by omega)
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private def chipBlock01L (n : ℕ) : Fin (n + 1) ⊕ Fin n → ↥(metallicLabelSet n)
  | Sum.inl k => m00 n k.1 (by omega)
  | Sum.inr k => m01 n (k.1 + 1) (by omega) (by omega)

private def chipBlock01R (n : ℕ) (hn : 1 ≤ n) : Fin 2 → ↥(metallicLabelSet n)
  | ⟨0, _⟩ => m11 n n hn (by omega)
  | ⟨1, _⟩ => m11 n (n + 1) (by omega) (by omega)
  | ⟨_ + 2, h⟩ => absurd h (by omega)

private def chipPairToFun (n : ℕ) :
    {p : ↥(metallicLabelSet n) × ↥(metallicLabelSet n) //
      metallicTheta n p.1.1 p.2.1 ∈ metallicLabelSet n ∧
      metallicTheta n p.2.1 p.1.1 ∈ metallicLabelSet n} →
      (Fin 3 × Fin 3) ⊕ ((Fin (n + 1) ⊕ Fin n) × Fin 2) ⊕
        (Fin 2 × (Fin (n + 1) ⊕ Fin n)) ⊕ (Fin n × Fin n)
  | ⟨⟨u, v⟩, htu, htv⟩ =>
    have hu := mem_metallicLabelSet_iff.mp u.2; have hv := mem_metallicLabelSet_iff.mp v.2
    have hbu := chipPair_mem_bounds (u := u) (v := v) htu
    have hbv := chipPair_mem_bounds (u := v) (v := u) htv
    if hu0 : u.1.1 = 0 then
      if hv0 : v.1.1 = 0 then
        Sum.inl (if u.1.2.1 = 0 then 0 else if u.1.2.2 = (n : ℤ) then 1 else 2,
          if v.1.2.1 = 0 then 0 else if v.1.2.2 = (n : ℤ) then 1 else 2)
      else Sum.inr (Sum.inl (
        if hu1 : u.1.2.1 = 0 then Sum.inl ⟨u.1.2.2.toNat, by have := (hbu.2.1 hu0 hv0).1; omega⟩
        else Sum.inr ⟨(u.1.2.2 - 1).toNat, by have := (hbu.2.1 hu0 hv0).1; omega⟩,
        if v.1.2.2 = (n : ℤ) then 0 else 1))
    else if hv0 : v.1.1 = 0 then
      Sum.inr (Sum.inr (Sum.inl (if u.1.2.2 = (n : ℤ) then 0 else 1,
        if hv1 : v.1.2.1 = 0 then Sum.inl ⟨v.1.2.2.toNat, by have := (hbv.2.1 hv0 hu0).1; omega⟩
        else Sum.inr ⟨(v.1.2.2 - 1).toNat, by have := (hbv.2.1 hv0 hu0).1; omega⟩)))
    else Sum.inr (Sum.inr (Sum.inr (
      ⟨(u.1.2.2 - 1).toNat, by have := hbu.2.2 hu0 hv0; omega⟩,
      ⟨(v.1.2.2 - 1).toNat, by have := hbv.2.2 hv0 hu0; omega⟩)))

private def chipPairEquiv {n : ℕ} (hn : 1 ≤ n) :
    {p : ↥(metallicLabelSet n) × ↥(metallicLabelSet n) //
      metallicTheta n p.1.1 p.2.1 ∈ metallicLabelSet n ∧
      metallicTheta n p.2.1 p.1.1 ∈ metallicLabelSet n} ≃
      (Fin 3 × Fin 3) ⊕ ((Fin (n + 1) ⊕ Fin n) × Fin 2) ⊕
        (Fin 2 × (Fin (n + 1) ⊕ Fin n)) ⊕ (Fin n × Fin n) where
  toFun := chipPairToFun n
  invFun
    | Sum.inl (a, b) => ⟨(chipBlock00 n hn a, chipBlock00 n hn b), by
        fin_cases a <;> fin_cases b <;>
          (simp only [chipBlock00, m00, m01, mem_metallicLabelSet_iff, metallicTheta_fst,
            metallicTheta_snd_fst, metallicTheta_snd_snd, ↓reduceIte, Nat.cast_add, Nat.cast_one]
           omega)⟩
    | Sum.inr (Sum.inl (a, b)) => ⟨(chipBlock01L n a, chipBlock01R n hn b), by
        rcases a with k | k <;> fin_cases b <;>
          (simp only [chipBlock01L, chipBlock01R, m00, m01, m11, mem_metallicLabelSet_iff,
            metallicTheta_fst, metallicTheta_snd_fst, metallicTheta_snd_snd, ↓reduceIte,
            one_ne_zero, Nat.cast_add, Nat.cast_one]; omega)⟩
    | Sum.inr (Sum.inr (Sum.inl (a, b))) => ⟨(chipBlock01R n hn a, chipBlock01L n b), by
        fin_cases a <;> rcases b with k | k <;>
          (simp only [chipBlock01L, chipBlock01R, m00, m01, m11, mem_metallicLabelSet_iff,
            metallicTheta_fst, metallicTheta_snd_fst, metallicTheta_snd_snd, ↓reduceIte,
            one_ne_zero, Nat.cast_add, Nat.cast_one]; omega)⟩
    | Sum.inr (Sum.inr (Sum.inr (a, b))) =>
        ⟨(m11 n (a.1 + 1) (by omega) (by omega), m11 n (b.1 + 1) (by omega) (by omega)), by
          simp only [m11, mem_metallicLabelSet_iff, metallicTheta_fst, metallicTheta_snd_fst,
            metallicTheta_snd_snd, one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; omega⟩
  left_inv p := by
    rcases p with ⟨⟨u, v⟩, htu, htv⟩
    have hu := mem_metallicLabelSet_iff.mp u.2; have hv := mem_metallicLabelSet_iff.mp v.2
    have hbu := chipPair_mem_bounds (u := u) (v := v) htu
    have hbv := chipPair_mem_bounds (u := v) (v := u) htv
    have h00 : ∀ w : ↥(metallicLabelSet n), w.1.1 = 0 →
        ((w.1.2.1 = 0 → w.1.2.2 = (n : ℤ)) ∧ (n : ℤ) ≤ w.1.2.2) →
        chipBlock00 n hn (if w.1.2.1 = 0 then 0 else if w.1.2.2 = (n : ℤ) then 1 else 2) = w :=
      fun w hw0 hwn ↦ by
        have hwm := mem_metallicLabelSet_iff.mp w.2
        by_cases h1 : w.1.2.1 = 0 <;> by_cases h2 : w.1.2.2 = (n : ℤ) <;>
          exact Subtype.ext (by ext <;> simp [h1, h2, chipBlock00, m00, m01] <;> omega)
    have hR : ∀ w : ↥(metallicLabelSet n), w.1.1 ≠ 0 → (n : ℤ) ≤ w.1.2.2 →
        chipBlock01R n hn (if w.1.2.2 = (n : ℤ) then 0 else 1) = w := fun w hw0 hwn ↦ by
      have hwm := mem_metallicLabelSet_iff.mp w.2
      by_cases h2 : w.1.2.2 = (n : ℤ) <;>
        exact Subtype.ext (by ext <;> simp [h2, chipBlock01R, m11] <;> omega)
    by_cases hu0 : u.1.1 = 0 <;> by_cases hv0 : v.1.1 = 0 <;>
      simp only [chipPairToFun, hu0, hv0, ↓reduceDIte]
    · exact Subtype.ext (Prod.ext (h00 u hu0 (hbv.1 hv0 hu0)) (h00 v hv0 (hbu.1 hu0 hv0)))
    · refine Subtype.ext (Prod.ext ?_ (hR v hv0 (hbu.2.1 hu0 hv0).2))
      dsimp only; split_ifs with hu1 <;>
        exact Subtype.ext (by ext <;> simp [hu1, chipBlock01L, m00, m01] <;> omega)
    · refine Subtype.ext (Prod.ext (hR u hu0 (hbv.2.1 hv0 hu0).2) ?_)
      dsimp only; split_ifs with hv1 <;>
        exact Subtype.ext (by ext <;> simp [hv1, chipBlock01L, m00, m01] <;> omega)
    · exact Subtype.ext (Prod.ext
        (Subtype.ext (by ext <;> simp only [m11, Nat.cast_add, Nat.cast_one] <;> omega))
        (Subtype.ext (by ext <;> simp only [m11, Nat.cast_add, Nat.cast_one] <;> omega)))
  right_inv x := by
    have hne : (n : ℤ) + 1 ≠ (n : ℤ) := by omega
    rcases x with ⟨a, b⟩ | ⟨⟨a, b⟩ | ⟨⟨a, b⟩ | ⟨a, b⟩⟩⟩
    · fin_cases a <;> fin_cases b <;> simp [chipPairToFun, chipBlock00, m00, m01, hne]
    · rcases a with k | k <;> fin_cases b <;>
        (simp only [chipPairToFun, chipBlock01L, chipBlock01R, m00, m01, m11, ↓reduceDIte,
          ↓reduceIte, one_ne_zero, Nat.cast_add, Nat.cast_one, hne, Sum.inr.injEq, Sum.inl.injEq,
          Prod.mk.injEq, Fin.ext_iff]; omega)
    · fin_cases a <;> rcases b with k | k <;>
        (simp only [chipPairToFun, chipBlock01L, chipBlock01R, m00, m01, m11, ↓reduceDIte,
          ↓reduceIte, one_ne_zero, Nat.cast_add, Nat.cast_one, hne, Sum.inr.injEq, Sum.inl.injEq,
          Prod.mk.injEq, Fin.ext_iff]; omega)
    · simp only [chipPairToFun, m11, one_ne_zero, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff]; omega

/-- For every `n ≥ 1`, `metallicChipTiles n` has exact cardinality `n ^ 2 + 8 * n + 13`. -/
theorem card_metallicChipTiles {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(metallicChipTiles n) = n ^ 2 + 8 * n + 13 := by
  let e1 : ↥(metallicChipTiles n) ≃
      {p : ↥(metallicLabelSet n) × ↥(metallicLabelSet n) //
        metallicTheta n p.1.1 p.2.1 ∈ metallicLabelSet n ∧
        metallicTheta n p.2.1 p.1.1 ∈ metallicLabelSet n} :=
    { toFun := fun t ↦ ⟨(t.1.west, t.1.south), by
        rcases mem_metallicChipTiles_iff.mp t.2 with ⟨u, v, hu, hv, ht⟩; rw [ht]; exact ⟨hu, hv⟩⟩
      invFun := fun p ↦ ⟨⟨⟨metallicTheta n p.1.1.1 p.1.2.1, p.2.1⟩,
        ⟨metallicTheta n p.1.2.1 p.1.1.1, p.2.2⟩, p.1.1, p.1.2⟩,
        mem_metallicChipTiles_iff.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
      left_inv := fun ⟨_, ht⟩ ↦ by
        rcases mem_metallicChipTiles_iff.mp ht with ⟨u, v, hu, hv, rfl⟩; rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  rw [Nat.card_congr (e1.trans (chipPairEquiv hn))]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]; ring

/-- Concrete witness at `n = 1` separating the exact label and tile counts `(7, 22)` of
`metallicLabelSet 1` and `metallicChipTiles 1` from `3 * (1 + 1) = 6` and `(1 + 3) ^ 2 = 16`. -/
theorem metallic_table1_n1_witness :
    Nat.card ↥(metallicLabelSet 1) = 7 ∧ 7 ≠ 3 * (1 + 1) ∧
      Nat.card ↥(metallicChipTiles 1) = 22 ∧ 22 ≠ (1 + 3) ^ 2 :=
  ⟨(card_metallicLabelSet 1).trans (by norm_num), by decide,
    (card_metallicChipTiles (n := 1) le_rfl).trans (by norm_num), by decide⟩

private lemma metallic_diff_chip {n : ℕ} {s : StripeType → ℝ}
    {ℓ : ↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ}
    (hker : (s, ℓ) ∈ LinearMap.ker
      (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
        ((metallicStripedSet n).incidenceLinMap ℝ)))
    (u v e_out n_out : ↥(metallicLabelSet n)) (st : StripeType)
    (he : e_out.1 = metallicTheta n u.1 v.1) (hn : n_out.1 = metallicTheta n v.1 u.1)
    (hst : st = if 1 - u.1.1 = 1 then if 1 - v.1.1 = 1 then .boxplus else .boxminus
      else if 1 - v.1.1 = 1 then .boxbar else .square) :
    (ℓ (Sum.inl e_out) - ℓ (Sum.inl u)) + (ℓ (Sum.inr n_out) - ℓ (Sum.inr v)) = s st := by
  have hu : metallicTheta n u.1 v.1 ∈ metallicLabelSet n := he ▸ e_out.2
  have hv : metallicTheta n v.1 u.1 ∈ metallicLabelSet n := hn ▸ n_out.2
  let t : WangTile ↥(metallicLabelSet n) ↥(metallicLabelSet n) :=
    ⟨⟨metallicTheta n u.1 v.1, hu⟩, ⟨metallicTheta n v.1 u.1, hv⟩, u, v⟩
  have ht : t ∈ (metallicStripedSet n).tiles := mem_metallicChipTiles_iff.mpr ⟨u, v, hu, hv, rfl⟩
  have h0 := congrFun (LinearMap.mem_ker.mp hker) ⟨t, ht⟩
  have hst' : (metallicStripedSet n).stripeTypeOf t = st := by
    classical
    rw [(metallicStripedSet n).stripeTypeOf_def, metallicStripedSet_hOnes, metallicStripedSet_vOnes]
    simp [t, metallicTheta_fst, hst]
  simp only [pullbackDiff_apply, Pi.sub_apply, StripedWangSet.incidenceLinMap_apply,
    StripedWangSet.stripeLinMap_apply, Pi.zero_apply, hst'] at h0
  have he' : (⟨metallicTheta n u.1 v.1, hu⟩ : ↥(metallicLabelSet n)) = e_out := Subtype.ext he.symm
  have hn' : (⟨metallicTheta n v.1 u.1, hv⟩ : ↥(metallicLabelSet n)) = n_out := Subtype.ext hn.symm
  dsimp only [t] at h0; rw [he', hn'] at h0; linarith

private lemma linear_of_step_one {N : ℕ} (hN : 1 ≤ N) (f : ∀ c : ℕ, 1 ≤ c → c ≤ N → ℝ) {δ : ℝ}
    (h : ∀ c (hc1 : 1 ≤ c) (hc : c + 1 ≤ N), f (c + 1) (by omega) hc - f c hc1 (by omega) = δ) :
    ∀ c (hc1 : 1 ≤ c) (hc : c ≤ N),
      f c hc1 hc = f 1 le_rfl hN + ((c : ℝ) - 1) * δ := fun c hc1 hc ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc1
  induction k with
  | zero => simp
  | succ k ih =>
    have := h (k + 1) (by omega) hc; have := ih (by omega) (by omega); push_cast at *; linarith

private lemma linear_of_step_zero {N : ℕ} (f : ∀ c : ℕ, c ≤ N → ℝ) {δ : ℝ}
    (h : ∀ c (hc : c + 1 ≤ N), f (c + 1) hc - f c (by omega) = δ) :
    ∀ c (hc : c ≤ N), f c hc = f 0 (Nat.zero_le N) + (c : ℝ) * δ := fun c hc ↦ by
  induction c with
  | zero => simp
  | succ c ih => have := h c hc; have := ih (by omega); push_cast; linarith

private lemma metallic_pullbackDiff_relations {n : ℕ} (hn : 1 ≤ n)
    {s : StripeType → ℝ} {ℓ : ↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ}
    (hker : (s, ℓ) ∈ LinearMap.ker
      (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
        ((metallicStripedSet n).incidenceLinMap ℝ))) :
    let α₁ := ℓ (Sum.inl (m11 n 2 (by omega) (by omega))) -
      ℓ (Sum.inl (m11 n 1 (by omega) (by omega)))
    let α₂ := ℓ (Sum.inr (m11 n 2 (by omega) (by omega))) -
      ℓ (Sum.inr (m11 n 1 (by omega) (by omega)))
    (α₁ + α₂ = s .square) ∧
    (∀ c (hc1 : 1 ≤ c) (hc : c ≤ n + 1), ℓ (Sum.inl (m11 n c hc1 hc)) =
      ℓ (Sum.inl (m11 n 1 (by omega) (by omega))) + ((c : ℝ) - 1) * α₁) ∧
    (∀ c (hc1 : 1 ≤ c) (hc : c ≤ n + 1), ℓ (Sum.inr (m11 n c hc1 hc)) =
      ℓ (Sum.inr (m11 n 1 (by omega) (by omega))) + ((c : ℝ) - 1) * α₂) ∧
    (∀ c (hc : c ≤ n + 1), ℓ (Sum.inl (m00 n c hc)) =
      ℓ (Sum.inl (m00 n 0 (by omega))) + (c : ℝ) * (s .boxminus + ((n : ℝ) - 1) * α₂)) ∧
    (∀ c (hc : c ≤ n + 1), ℓ (Sum.inr (m00 n c hc)) =
      ℓ (Sum.inr (m00 n 0 (by omega))) + (c : ℝ) * (s .boxbar + ((n : ℝ) - 1) * α₁)) ∧
    (∀ c (hc : c ≤ n), ℓ (Sum.inl (m01 n (c + 1) (by omega) (by omega))) =
      ℓ (Sum.inl (m00 n c (by omega))) + s .boxminus + (n : ℝ) * α₂) ∧
    (∀ c (hc : c ≤ n), ℓ (Sum.inr (m01 n (c + 1) (by omega) (by omega))) =
      ℓ (Sum.inr (m00 n c (by omega))) + s .boxbar + (n : ℝ) * α₁) := by
  intro α₁ α₂
  have h11 : α₁ + α₂ = s .square := metallic_diff_chip hker
    (m11 n 1 (by omega) (by omega)) (m11 n 1 (by omega) (by omega))
    (m11 n 2 (by omega) (by omega)) (m11 n 2 (by omega) (by omega)) .square
    (by simp [m11, metallicTheta_def]) (by simp [m11, metallicTheta_def]) (by simp [m11])
  have hI11 := linear_of_step_one (N := n + 1) (by omega)
    (fun c hc1 hc ↦ ℓ (Sum.inl (m11 n c hc1 hc))) (δ := α₁) fun c hc1 hc ↦ by
    have hs := metallic_diff_chip hker (m11 n c hc1 (by omega)) (m11 n 1 (by omega) (by omega))
      (m11 n (c + 1) (by omega) hc) (m11 n 2 (by omega) (by omega)) .square
      (by simp [m11, metallicTheta_def]) (by simp [m11, metallicTheta_def]) (by simp [m11])
    linarith
  have hJ11 := linear_of_step_one (N := n + 1) (by omega)
    (fun c hc1 hc ↦ ℓ (Sum.inr (m11 n c hc1 hc))) (δ := α₂) fun c hc1 hc ↦ by
    have hs := metallic_diff_chip hker (m11 n 1 (by omega) (by omega)) (m11 n c hc1 (by omega))
      (m11 n 2 (by omega) (by omega)) (m11 n (c + 1) (by omega) hc) .square
      (by simp [m11, metallicTheta_def]) (by simp [m11, metallicTheta_def]) (by simp [m11])
    linarith
  have hI00 := linear_of_step_zero (N := n + 1) (fun c hc ↦ ℓ (Sum.inl (m00 n c hc)))
    (δ := s .boxminus + ((n : ℝ) - 1) * α₂) fun c hc ↦ by
    have hs := metallic_diff_chip hker (m00 n c (by omega)) (m11 n n hn (by omega))
      (m00 n (c + 1) hc) (m11 n 1 (by omega) (by omega)) .boxminus
      (by simp [m00, m11, metallicTheta_def]) (by simp [m00, m11, metallicTheta_def])
      (by simp [m00, m11])
    have hJn := hJ11 n hn (by omega); linarith
  have hJ00 := linear_of_step_zero (N := n + 1) (fun c hc ↦ ℓ (Sum.inr (m00 n c hc)))
    (δ := s .boxbar + ((n : ℝ) - 1) * α₁) fun c hc ↦ by
    have hs := metallic_diff_chip hker (m11 n n hn (by omega)) (m00 n c (by omega))
      (m11 n 1 (by omega) (by omega)) (m00 n (c + 1) hc) .boxbar
      (by simp [m00, m11, metallicTheta_def]) (by simp [m00, m11, metallicTheta_def])
      (by simp [m00, m11])
    have hIn := hI11 n hn (by omega); linarith
  have hI01 : ∀ c (hc : c ≤ n), ℓ (Sum.inl (m01 n (c + 1) (by omega) (by omega))) =
      ℓ (Sum.inl (m00 n c (by omega))) + s .boxminus + (n : ℝ) * α₂ := fun c hc ↦ by
    have hs := metallic_diff_chip hker (m00 n c (by omega)) (m11 n (n + 1) (by omega) (by omega))
      (m01 n (c + 1) (by omega) (by omega)) (m11 n 1 (by omega) (by omega)) .boxminus
      (by simp [m00, m01, m11, metallicTheta_def]) (by simp [m00, m11, metallicTheta_def])
      (by simp [m00, m11])
    have hJn1 := hJ11 (n + 1) (by omega) (by omega); push_cast at hJn1; linarith
  have hJ01 : ∀ c (hc : c ≤ n), ℓ (Sum.inr (m01 n (c + 1) (by omega) (by omega))) =
      ℓ (Sum.inr (m00 n c (by omega))) + s .boxbar + (n : ℝ) * α₁ := fun c hc ↦ by
    have hs := metallic_diff_chip hker (m11 n (n + 1) (by omega) (by omega)) (m00 n c (by omega))
      (m11 n 1 (by omega) (by omega)) (m01 n (c + 1) (by omega) (by omega)) .boxbar
      (by simp [m00, m11, metallicTheta_def]) (by simp [m00, m01, m11, metallicTheta_def])
      (by simp [m00, m11])
    have hIn1 := hI11 (n + 1) (by omega) (by omega); push_cast at hIn1; linarith
  exact ⟨h11, hI11, hJ11, hI00, hJ00, hI01, hJ01⟩

private lemma metallic_mem_span_of_ker_incidenceLinMap {n : ℕ} (hn : 1 ≤ n)
    {ℓ : ↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ}
    (hker : ℓ ∈ LinearMap.ker ((metallicStripedSet n).incidenceLinMap ℝ)) :
    ℓ ∈ Submodule.span ℝ
      ({(metallicStripedSet n).kHZero, (metallicStripedSet n).kHOne,
        (metallicStripedSet n).kVZero, (metallicStripedSet n).kVOne} :
          Set (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ)) := by
  have hpker : ((0 : StripeType → ℝ), ℓ) ∈ LinearMap.ker
      (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
        ((metallicStripedSet n).incidenceLinMap ℝ)) := by
    rw [LinearMap.mem_ker, pullbackDiff_apply, map_zero, sub_zero, LinearMap.mem_ker.mp hker]
  obtain ⟨h11, hI11, hJ11, hI00, hJ00, hI01, hJ01⟩ := metallic_pullbackDiff_relations hn hpker
  set α₁ := ℓ (Sum.inl (m11 n 2 (by omega) (by omega))) -
    ℓ (Sum.inl (m11 n 1 (by omega) (by omega)))
  set α₂ := ℓ (Sum.inr (m11 n 2 (by omega) (by omega))) -
    ℓ (Sum.inr (m11 n 1 (by omega) (by omega)))
  simp only [Pi.zero_apply] at h11
  have hα2 : α₂ = -α₁ := by linarith
  have hboxp := metallic_diff_chip hpker (m01 n n hn (by omega)) (m00 n n (by omega))
    (m00 n 0 (by omega)) (m00 n 1 (by omega)) .boxplus
    (by simp [m01, m00, metallicTheta_def]) (by simp [m01, m00, metallicTheta_def])
    (by simp [m01, m00])
  have hm01n : m01 n ((n - 1) + 1) (by omega) (by omega) = m01 n n hn (by omega) :=
    Subtype.ext (by simp [m01]; omega)
  have hI_01n := hI01 (n - 1) (by omega)
  rw [hm01n, hI00 (n - 1) (by omega), hα2,
    show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one]] at hI_01n
  have hJ_001 := hJ00 1 (by omega); have hJ_00n := hJ00 n (by omega)
  have hnα : (n : ℝ) * α₁ = 0 := by
    simp only [Pi.zero_apply, zero_add] at hboxp hI_01n hJ_001 hJ_00n
    ring_nf at hI_01n hJ_001 hJ_00n; linarith
  have hα1_zero : α₁ = 0 := (mul_eq_zero.mp hnα).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hα2_zero : α₂ = 0 := by linarith
  rw [(metallicStripedSet n).mem_span_partitionIndicators_iff]
  have h11_eq : ∀ (x : ↥(metallicLabelSet n)) (hx : x.1.1 = 1),
      x = m11 n x.1.2.2.toNat (by have := mem_metallicLabelSet_iff.mp x.2; omega)
        (by have := mem_metallicLabelSet_iff.mp x.2; omega) := fun x hx ↦
    Subtype.ext (by have := mem_metallicLabelSet_iff.mp x.2; ext <;> simp [m11, hx] <;> omega)
  have h00_eq : ∀ (x : ↥(metallicLabelSet n)) (h0 : x.1.1 = 0) (h1 : x.1.2.1 = 0),
      x = m00 n x.1.2.2.toNat (by have := mem_metallicLabelSet_iff.mp x.2; omega) := fun x h0 h1 ↦
    Subtype.ext (by have := mem_metallicLabelSet_iff.mp x.2; (ext <;> simp [m00, h0, h1]); omega)
  have h01_eq : ∀ (x : ↥(metallicLabelSet n)) (hx0 : x.1.1 = 0) (_ : x.1.2.1 ≠ 0),
      x = m01 n ((x.1.2.2 - 1).toNat + 1) (by omega)
        (by have := mem_metallicLabelSet_iff.mp x.2; omega) := fun x hx0 _ ↦
    Subtype.ext (by have := mem_metallicLabelSet_iff.mp x.2; ext <;> simp [m01, hx0] <;> omega)
  have hI11c : ∀ i ∈ (metallicStripedSet n).hZeros,
      ℓ (Sum.inl i) = ℓ (Sum.inl (m11 n 1 (by omega) (by omega))) := fun i hi ↦ by
    have := mem_metallicLabelSet_iff.mp i.2
    rw [metallicStripedSet_hZeros, Set.mem_compl_iff, Set.mem_ofPred_eq] at hi
    rw [h11_eq i (by omega), hI11 _ (by omega) (by omega), hα1_zero, mul_zero, add_zero]
  have hI0c : ∀ i ∈ (metallicStripedSet n).hOnes,
      ℓ (Sum.inl i) = ℓ (Sum.inl (m00 n 0 (by omega))) := fun i hi ↦ by
    have := mem_metallicLabelSet_iff.mp i.2; rw [metallicStripedSet_hOnes, Set.mem_ofPred_eq] at hi
    by_cases hi1 : i.1.2.1 = 0
    · rw [h00_eq i (by omega) hi1, hI00 _ (by omega), hα2_zero]; simp
    · rw [h01_eq i (by omega) hi1, hI01 _ (by omega), hI00 _ (by omega), hα2_zero]; simp
  have hJ11c : ∀ j ∈ (metallicStripedSet n).vZeros,
      ℓ (Sum.inr j) = ℓ (Sum.inr (m11 n 1 (by omega) (by omega))) := fun j hj ↦ by
    have := mem_metallicLabelSet_iff.mp j.2
    rw [metallicStripedSet_vZeros, Set.mem_compl_iff, Set.mem_ofPred_eq] at hj
    rw [h11_eq j (by omega), hJ11 _ (by omega) (by omega), hα2_zero, mul_zero, add_zero]
  have hJ0c : ∀ j ∈ (metallicStripedSet n).vOnes,
      ℓ (Sum.inr j) = ℓ (Sum.inr (m00 n 0 (by omega))) := fun j hj ↦ by
    have := mem_metallicLabelSet_iff.mp j.2; rw [metallicStripedSet_vOnes, Set.mem_ofPred_eq] at hj
    by_cases hj1 : j.1.2.1 = 0
    · rw [h00_eq j (by omega) hj1, hJ00 _ (by omega), hα1_zero]; simp
    · rw [h01_eq j (by omega) hj1, hJ01 _ (by omega), hJ00 _ (by omega), hα1_zero]; simp
  exact ⟨fun i₁ h₁ i₂ h₂ ↦ (hI11c i₁ h₁).trans (hI11c i₂ h₂).symm,
    fun i₁ h₁ i₂ h₂ ↦ (hI0c i₁ h₁).trans (hI0c i₂ h₂).symm,
    fun j₁ h₁ j₂ h₂ ↦ (hJ11c j₁ h₁).trans (hJ11c j₂ h₂).symm,
    fun j₁ h₁ j₂ h₂ ↦ (hJ0c j₁ h₁).trans (hJ0c j₂ h₂).symm⟩

/-- For every `n ≥ 1`, the boundary-incidence linear map of `metallicStripedSet n` has real
nullity `4`. -/
theorem finrank_ker_incidenceLinMap_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker ((metallicStripedSet n).incidenceLinMap ℝ)) = 4 := by
  have hge := (metallicStripedSet n).four_le_finrank_ker_incidenceLinMap_of_part_nonempty ℝ
    (nonempty_part_metallicStripedSet hn)
  let S_gen : Finset (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ) :=
    {(metallicStripedSet n).kHZero, (metallicStripedSet n).kHOne,
      (metallicStripedSet n).kVZero, (metallicStripedSet n).kVOne}
  have hle_ker : LinearMap.ker ((metallicStripedSet n).incidenceLinMap ℝ) ≤
      Submodule.span ℝ (S_gen : Set _) :=
    fun _ hℓ ↦ by simpa [S_gen] using metallic_mem_span_of_ker_incidenceLinMap hn hℓ
  have hcard : S_gen.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) _)) _)
  have hle :=
    (Submodule.finrank_mono hle_ker).trans ((finrank_span_finset_le_card S_gen).trans hcard)
  omega

/-- For every `n ≥ 1`, the boundary-incidence matrix of `metallicStripedSet n` has real rank
`6 * n + 4`. -/
theorem rank_incidenceIntMatrix_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) :
    ((metallicStripedSet n).incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 6 * n + 4 := by
  have hmap := (metallicStripedSet n).mulVecLin_incidenceIntMatrix ℝ
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((metallicStripedSet n).incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin
  have hker : Module.finrank ℝ (LinearMap.ker
      ((metallicStripedSet n).incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 4 := by
    rw [show (Int.cast : ℤ → ℝ) = algebraMap ℤ ℝ from rfl, hmap]
    exact finrank_ker_incidenceLinMap_metallicStripedSet hn
  rw [hker, Module.finrank_pi, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    card_metallicLabelSet n] at hrn
  change ((metallicStripedSet n).incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank + 4 = _ at hrn
  omega

private def metallicQuadRow0 (n : ℕ) :
    (StripeType → ℝ) × (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ) :=
  (quadVertex 1 (1 - (n : ℝ)) 1 (-(n : ℝ)),
    Sum.elim (fun u ↦ (metallicVV2 n u).1) (fun v ↦ (metallicHH2 n v).1))

private def metallicQuadRow1 (n : ℕ) :
    (StripeType → ℝ) × (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ) :=
  (quadVertex 1 1 (1 - (n : ℝ)) (-(n : ℝ)),
    Sum.elim (fun u ↦ (metallicVV2 n u).2) (fun v ↦ (metallicHH2 n v).2))

private lemma metallic_quad_solution_mem_ker (n : ℕ) :
    metallicQuadRow0 n ∈ LinearMap.ker (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
        ((metallicStripedSet n).incidenceLinMap ℝ)) ∧
      metallicQuadRow1 n ∈ LinearMap.ker (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
        ((metallicStripedSet n).incidenceLinMap ℝ)) := by
  have hd := determinesQuadWith_metallicStripedSet n
  constructor <;>
    · rw [LinearMap.mem_ker]; ext ⟨t, ht⟩
      have heq := hd.eq_quadVertex_stripeTypeOf ht
      simp only [pullbackDiff_apply, Pi.sub_apply, StripedWangSet.incidenceLinMap_apply,
        StripedWangSet.stripeLinMap_apply, Pi.zero_apply, metallicQuadRow0, metallicQuadRow1,
        Sum.elim_inl, Sum.elim_inr]
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      cases hst : (metallicStripedSet n).stripeTypeOf t <;> simp [hst] at h1 h2 ⊢ <;> linarith

/-- For every `n ≥ 1`, the pullback difference map
`pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ) ((metallicStripedSet n).incidenceLinMap ℝ)`
has kernel dimension `6`. -/
theorem finrank_ker_pullbackDiff_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
      ((metallicStripedSet n).incidenceLinMap ℝ))) = 6 := by
  have hquad_lower : (2 : ℤ) ≤ (Module.finrank ℝ (LinearMap.ker
      ((metallicStripedSet n).augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker ((metallicStripedSet n).incidenceLinMap ℝ)) : ℤ) := by
    rw [(metallicStripedSet n).kernel_nullity_iff_exists_quad (nonempty_part_metallicStripedSet hn)]
    refine ⟨fun u ↦ (u.1.2.1, u.1.2.2), fun v ↦ (v.1.2.2, v.1.2.1),
      (1, 1), (1 - (n : ℤ), 1), (1, 1 - (n : ℤ)), (-(n : ℤ), -(n : ℤ)), ?_, ?_⟩
    · rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, areCollinearSet_origin_four_iff]
      intro hcol
      have hdet := hcol (intPoint (1 - (n : ℤ), 1)) (by simp) (intPoint (-(n : ℤ), -(n : ℤ)))
        (by simp)
      simp only [det2_def, intPoint_fst, intPoint_snd, Int.cast_sub, Int.cast_one,
        Int.cast_natCast, Int.cast_neg] at hdet
      exact Nat.cast_ne_zero.mpr (by omega) (show (n : ℝ) = 0 by nlinarith)
    · have hvv : (intPoint ∘ fun u : ↥(metallicLabelSet n) ↦ (u.1.2.1, u.1.2.2)) =
          metallicVV2 n := by ext u <;> rfl
      have hhh : (intPoint ∘ fun v : ↥(metallicLabelSet n) ↦ (v.1.2.2, v.1.2.1)) =
          metallicHH2 n := by ext v <;> rfl
      rw [hvv, hhh]; simpa [intPoint_def] using determinesQuadWith_metallicStripedSet n
  have hge : 6 ≤ Module.finrank ℝ (LinearMap.ker
      (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
        ((metallicStripedSet n).incidenceLinMap ℝ))) := by
    rw [← finrank_ker_augmented_eq_pullbackDiff (metallicStripedSet n)]
    have h4 := finrank_ker_incidenceLinMap_metallicStripedSet hn; omega
  obtain ⟨hrow0, hrow1⟩ := metallic_quad_solution_mem_ker n
  let G : Finset ((StripeType → ℝ) × (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ)) :=
    {(0, (metallicStripedSet n).kHZero), (0, (metallicStripedSet n).kHOne),
      (0, (metallicStripedSet n).kVZero), (0, (metallicStripedSet n).kVOne),
      metallicQuadRow0 n, metallicQuadRow1 n}
  have hle_ker : LinearMap.ker (pullbackDiff ((metallicStripedSet n).stripeLinMap ℝ)
      ((metallicStripedSet n).incidenceLinMap ℝ)) ≤ Submodule.span ℝ (G : Set _) := by
    rintro ⟨s, ℓ⟩ hker
    let α₁ := ℓ (Sum.inl (m11 n 2 (by omega) (by omega))) -
      ℓ (Sum.inl (m11 n 1 (by omega) (by omega)))
    let α₂ := ℓ (Sum.inr (m11 n 2 (by omega) (by omega))) -
      ℓ (Sum.inr (m11 n 1 (by omega) (by omega)))
    let x' := (s, ℓ) - α₂ • metallicQuadRow0 n - α₁ • metallicQuadRow1 n
    have hx' : (x'.1, x'.2) ∈ LinearMap.ker (pullbackDiff
        ((metallicStripedSet n).stripeLinMap ℝ) ((metallicStripedSet n).incidenceLinMap ℝ)) :=
      Submodule.sub_mem _ (Submodule.sub_mem _ hker (Submodule.smul_mem _ _ hrow0))
        (Submodule.smul_mem _ _ hrow1)
    obtain ⟨h11, _, _, hI00, hJ00, hI01, hJ01⟩ := metallic_pullbackDiff_relations hn hx'
    have hα'1 : x'.2 (Sum.inl (m11 n 2 (by omega) (by omega))) -
        x'.2 (Sum.inl (m11 n 1 (by omega) (by omega))) = 0 := by
      simp only [x', metallicQuadRow0, metallicQuadRow1, m11, Prod.snd_sub, Prod.smul_snd,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, metallicVV2_fst, metallicVV2_snd,
        α₁]
      push_cast; ring
    have hα'2 : x'.2 (Sum.inr (m11 n 2 (by omega) (by omega))) -
        x'.2 (Sum.inr (m11 n 1 (by omega) (by omega))) = 0 := by
      simp only [x', metallicQuadRow0, metallicQuadRow1, m11, Prod.snd_sub, Prod.smul_snd,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, metallicHH2_fst, metallicHH2_snd,
        α₂]
      push_cast; ring
    have hsq0 : x'.1 .square = 0 := by linarith
    have hp1 := metallic_diff_chip hx' (m00 n n (by omega)) (m00 n n (by omega))
      (m00 n 0 (by omega)) (m00 n 0 (by omega)) .boxplus
      (by simp [m00, metallicTheta_def]) (by simp [m00, metallicTheta_def]) (by simp [m00])
    have hp2 := metallic_diff_chip hx' (m01 n n hn (by omega)) (m00 n n (by omega))
      (m00 n 0 (by omega)) (m00 n 1 (by omega)) .boxplus
      (by simp [m01, m00, metallicTheta_def]) (by simp [m01, m00, metallicTheta_def])
      (by simp [m01, m00])
    have hp3 := metallic_diff_chip hx' (m00 n n (by omega)) (m01 n n hn (by omega))
      (m00 n 1 (by omega)) (m00 n 0 (by omega)) .boxplus
      (by simp [m01, m00, metallicTheta_def]) (by simp [m01, m00, metallicTheta_def])
      (by simp [m01, m00])
    have hm01n : m01 n ((n - 1) + 1) (by omega) (by omega) = m01 n n hn (by omega) :=
      Subtype.ext (by simp [m01]; omega)
    have hI00n := hI00 n (by omega); have hJ00n := hJ00 n (by omega)
    have hI001 := hI00 1 (by omega); have hJ001 := hJ00 1 (by omega)
    have hI01n := hI01 (n - 1) (by omega); have hJ01n := hJ01 (n - 1) (by omega)
    rw [hm01n, hI00 (n - 1) (by omega)] at hI01n; rw [hm01n, hJ00 (n - 1) (by omega)] at hJ01n
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast] at hI01n hJ01n; rw [hα'1] at hJ00n hJ001 hJ01n; rw [hα'2] at hI00n hI001 hI01n
    simp only [mul_zero, add_zero] at hI00n hJ00n hI001 hJ001 hI01n hJ01n
    ring_nf at hI00n hJ00n hI001 hJ001 hI01n hJ01n
    have hbb0 : x'.1 .boxbar = 0 := by linarith
    have hbm0 : x'.1 .boxminus = 0 := by linarith
    rw [hbb0, mul_zero, zero_add] at hJ00n; rw [hbm0, mul_zero, add_zero] at hI00n
    have hbp0 : x'.1 .boxplus = 0 := by linarith
    have hs'_zero : x'.1 = 0 := by ext st; cases st <;> simp [hsq0, hbm0, hbb0, hbp0]
    have hℓ'_ker : x'.2 ∈ LinearMap.ker ((metallicStripedSet n).incidenceLinMap ℝ) := by
      rw [LinearMap.mem_ker]; have h0 := LinearMap.mem_ker.mp hx'
      rw [pullbackDiff_apply, hs'_zero, map_zero, sub_zero] at h0; exact h0
    have hℓ'_span := metallic_mem_span_of_ker_incidenceLinMap hn hℓ'_ker
    let ι2 : (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ) →ₗ[ℝ]
        (StripeType → ℝ) × (↥(metallicLabelSet n) ⊕ ↥(metallicLabelSet n) → ℝ) :=
      LinearMap.inr ℝ _ _
    have hx'_span : x' ∈ Submodule.span ℝ (G : Set _) := by
      rw [show x' = ι2 x'.2 by ext <;> simp [ι2, hs'_zero]]
      have hmap_mem := Submodule.mem_map_of_mem (f := ι2) hℓ'_span
      rw [LinearMap.map_span] at hmap_mem
      refine Submodule.span_mono ?_ hmap_mem
      rintro _ ⟨v, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [G, ι2]
    have hr0G : metallicQuadRow0 n ∈ Submodule.span ℝ (G : Set _) :=
      Submodule.subset_span (by simp [G])
    have hr1G : metallicQuadRow1 n ∈ Submodule.span ℝ (G : Set _) :=
      Submodule.subset_span (by simp [G])
    rw [show (s, ℓ) = x' + α₂ • metallicQuadRow0 n + α₁ • metallicQuadRow1 n by
      simp only [x']; abel]
    exact Submodule.add_mem _ (Submodule.add_mem _ hx'_span (Submodule.smul_mem _ _ hr0G))
      (Submodule.smul_mem _ _ hr1G)
  have hcard : G.card ≤ 6 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) _)) _)) _)) _)
  have hle := (Submodule.finrank_mono hle_ker).trans ((finrank_span_finset_le_card G).trans hcard)
  omega

/-- For every `n ≥ 1`, the augmented matrix of `metallicStripedSet n` has real nullity `6`. -/
theorem finrank_ker_augmentedIntMatrix_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker
      ((metallicStripedSet n).augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 :=
  (finrank_ker_augmented_eq_pullbackDiff (metallicStripedSet n)).trans
    (finrank_ker_pullbackDiff_metallicStripedSet hn)

/-- For every `n ≥ 1`, the augmented matrix of `metallicStripedSet n` has real rank `6 * n + 6`. -/
theorem rank_augmentedIntMatrix_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) :
    ((metallicStripedSet n).augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 6 * n + 6 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((metallicStripedSet n).augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin
  rw [finrank_ker_augmentedIntMatrix_metallicStripedSet hn, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_sum, StripeType.card,
    ← Nat.card_eq_fintype_card, card_metallicLabelSet n] at hrn
  change ((metallicStripedSet n).augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank + 6 = _ at hrn
  omega

end MetallicMeanStats

end Papers.arxiv_2606_24693
