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
# Kernel Method Statistics for Ammann 16/17 and Penrose 24 Wang Tiles

This module formalizes the kernel-method matrices and exact rank/nullity statistics for Ammann's
16-tile set, its 17-tile extension, and the 24-tile Penrose Wang set from Kari, Labbé, and Mostert
(`arXiv:2606.24693v1`):

1. **Ammann 16 & 17**: exact matrices `ammannKernelAugMatrix`, `ammannKernelIncMatrix`,
   `ammannKernelK`, `ammannKernelVH`, `ammannKernelVHPrime`, certified ranks/nullities (`8, 4, 10,
   6`, stacked nullity `2`), and `ammann17StripedSet` (nullity drop to `5`, rank-`2` quadrilateral
   obstruction, and periodic tiling).
2. **Penrose 24**: exact matrices `penroseKernelAugMatrix`, `penroseKernelIncMatrix`,
   `penroseKernelK`, `penroseKernelVH`, `penroseKernelVHPrime`, reindexing along
   `PenroseColor.kernelOrderEquiv`, and certified ranks/nullities (`14, 6, 16, 8`, stacked `2`).

## Main declarations

* `ammannKernelAugMatrix`, `ammannKernelIncMatrix`, `ammannKernelK`, `ammannKernelVH`,
  `ammannKernelVHPrime`, `indexedAugmentedIntMatrix_ammannTile_eq`,
  `indexedIncidenceIntMatrix_ammannTile_eq`, `ammannKernelAugMatrix_rank_and_ker`,
  `ammannKernelIncMatrix_rank_and_ker`, `ammannKernelStackedMatrix_rank_and_ker`,
  `finrank_ker_incidenceLinMap_ammannStripedSet`,
  `finrank_ker_augmentedIntMatrix_ammannStripedSet`: Ammann 16 matrices and statistics.
* `ammann17Tile`, `ammann17StripedSet`, `card_ammann17StripedSet_tiles`,
  `finrank_ker_incidenceLinMap_ammann17StripedSet`,
  `finrank_ker_augmentedIntMatrix_ammann17StripedSet`,
  `not_exists_kernel_matrices_ammann17StripedSet`,
  `not_exists_determinesQuadWith_ammann17StripedSet`, `hasPeriodicTiling_ammann17StripedSet`:
  Ammann 17 nullity drop, obstruction, and periodic tiling.
* `penroseKernelAugMatrix`, `penroseKernelIncMatrix`, `penroseKernelK`, `penroseKernelVH`,
  `penroseKernelVHPrime`, `indexedAugmentedIntMatrix_penroseTile_eq`,
  `indexedIncidenceIntMatrix_penroseTile_eq`, `penroseKernelAugMatrix_rank_and_ker`,
  `penroseKernelIncMatrix_rank_and_ker`, `penroseKernelStackedMatrix_rank_and_ker`,
  `finrank_ker_incidenceLinMap_penroseStripedSet`,
  `finrank_ker_augmentedIntMatrix_penroseStripedSet`: Penrose 24 matrices and statistics.

## Source correspondence

* `main.tex`:  (rows 1, 2),
  lines 2586–2605, and  (lines 2608–2613).
* `SAGEOUTPUTS/kernel_method_Ammann.tex` and
  `SAGEOUTPUTS/kernel_method_penrose_24.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

open Dynamics

section Helpers

private lemma rank_and_ker_transfer {ι₁ ι₂ κ₁ κ₂ κ₃ : Type*}
    [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (A₁ : Matrix ι₁ κ₁ ℤ) (A₂ : Matrix ι₂ κ₂ ℤ) (e₁₂ : κ₁ ≃ κ₂) (e₂₃ : κ₂ ≃ κ₃)
    {M : Matrix ι₂ κ₃ ℤ} (heq : A₂.submatrix id e₂₃.symm = M)
    (hker : Module.finrank ℝ (LinearMap.ker (A₁.map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (A₂.map (Int.cast : ℤ → ℝ)).mulVecLin))
    {r d : ℕ} (hr : (M.map (Int.cast : ℤ → ℝ)).rank = r)
    (hd : Module.finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = d) :
    (A₁.map (Int.cast : ℤ → ℝ)).rank = r ∧
      Module.finrank ℝ (LinearMap.ker (A₁.map (Int.cast : ℤ → ℝ)).mulVecLin) = d := by
  have hsub : (A₂.submatrix id e₂₃.symm).map (Int.cast : ℤ → ℝ) =
      (A₂.map (Int.cast : ℤ → ℝ)).submatrix (Equiv.refl ι₂) e₂₃.symm := rfl
  have hrk : (M.map (Int.cast : ℤ → ℝ)).rank = (A₂.map (Int.cast : ℤ → ℝ)).rank := by
    rw [← heq, hsub, Matrix.rank_submatrix _ (Equiv.refl ι₂) e₂₃.symm]
  have hc23 : Fintype.card κ₂ = Fintype.card κ₃ := Fintype.card_congr e₂₃
  have h1 := LinearMap.finrank_range_add_finrank_ker (A₁.map (Int.cast : ℤ → ℝ)).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (A₂.map (Int.cast : ℤ → ℝ)).mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin
  rw [Module.finrank_pi, Fintype.card_congr e₁₂, hc23] at h1
  rw [Module.finrank_pi, hc23] at h2; rw [Module.finrank_pi] at h3
  change (A₁.map (Int.cast : ℤ → ℝ)).rank + _ = _ at h1
  change (A₂.map (Int.cast : ℤ → ℝ)).rank + _ = _ at h2
  change (M.map (Int.cast : ℤ → ℝ)).rank + _ = _ at h3
  exact ⟨by omega, by omega⟩

private lemma rank_and_finrank_ker_incidence_of_equiv {I J ι : Type*} {m : ℕ}
    [Fintype I] [Fintype J] (S : StripedWangSet I J) {τ : ι → WangTile I J}
    (hτ : Set.range τ = S.tiles) (e : I ⊕ J ≃ Fin m) {M : Matrix ι (Fin m) ℤ}
    (heq : (indexedIncidenceIntMatrix τ).submatrix id e.symm = M) {r d : ℕ}
    (hr : (M.map (Int.cast : ℤ → ℝ)).rank = r)
    (hd : Module.finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = d) :
    (S.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = r ∧
      Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) = d := by
  have hmap : (S.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin = S.incidenceLinMap ℝ :=
    S.mulVecLin_incidenceIntMatrix ℝ
  have hres := rank_and_ker_transfer S.incidenceIntMatrix (indexedIncidenceIntMatrix τ)
    (Equiv.refl _) e heq (by rw [hmap]; exact S.finrank_ker_incidenceLinMap_eq_indexed hτ) hr hd
  exact ⟨hres.1, by rw [← hmap]; exact hres.2⟩

private lemma rank_and_finrank_ker_augmented_of_equiv {I J ι : Type*} {m : ℕ}
    [Fintype I] [Fintype J] (S : StripedWangSet I J) {τ : ι → WangTile I J}
    (hτ : Set.range τ = S.tiles) (e : Fin 4 ⊕ (I ⊕ J) ≃ Fin m) {M : Matrix ι (Fin m) ℤ}
    (heq : (S.indexedAugmentedIntMatrix τ).submatrix id e.symm = M) {r d : ℕ}
    (hr : (M.map (Int.cast : ℤ → ℝ)).rank = r)
    (hd : Module.finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = d) :
    (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = r ∧
      Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) =
        d :=
  rank_and_ker_transfer S.augmentedIntMatrix (S.indexedAugmentedIntMatrix τ)
    (StripeType.equivFin4.sumCongr (Equiv.refl _)) e heq
    (S.finrank_ker_augmentedIntMatrix_eq_indexed hτ) hr hd

end Helpers

/-! ### Ammann 16 Wang tiles: kernel-method matrices and statistics -/

section Ammann16

/-- The $16 \times 16$ augmented integer matrix `(-S | ℳ)` for Ammann's 16 Wang tiles. -/
def ammannKernelAugMatrix : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of ![
    ![-1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 1],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
    ![0, -1, 0, 0, 0, 0, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0]]

/-- The $16 \times 12$ boundary-incidence block `ℳ` for Ammann's 16 Wang tiles. -/
def ammannKernelIncMatrix : Matrix (Fin 16) (Fin 12) ℤ :=
  Matrix.of ![
    ![1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
    ![0, 0, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![-1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0]]

/-- The $4 \times 12$ kernel basis matrix `K` for `ammannKernelIncMatrix`. -/
def ammannKernelK : Matrix (Fin 4) (Fin 12) ℤ :=
  Matrix.of ![
    ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]]

/-- The $2 \times 16$ matrix `(M_ABCD | V | H)` spanning the kernel of the stacked Ammann matrix. -/
def ammannKernelVH : Matrix (Fin 2) (Fin 16) ℤ :=
  Matrix.of ![
    ![2, 0, 2, -2, 0, 0, -1, 1, 1, -1, 1, -1, 0, 0, 2, -2],
    ![0, 2, -2, 0, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1]]

/-- The gcd-reduced nonnegative integer matrix `(M_ABCD | V' | H')` for Ammann 16. -/
def ammannKernelVHPrime : Matrix (Fin 2) (Fin 16) ℤ :=
  Matrix.of ![
    ![1, 0, 1, -1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0],
    ![0, 1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1]]

/-- Zero-padded `4 × 16` matrix `(0 | ammannKernelK)`. -/
def ammannKernelPadK : Matrix (Fin 4) (Fin 16) ℤ :=
  Matrix.of fun r c ↦ if c.1 < 4 then 0 else ammannKernelK r ⟨c.1 - 4, by omega⟩

/-- Stacked `20 × 16` matrix `Matrix.fromRows ammannKernelAugMatrix (0 | ammannKernelK)`. -/
def ammannKernelStackedMatrix : Matrix (Fin 16 ⊕ Fin 4) (Fin 16) ℤ :=
  Matrix.fromRows ammannKernelAugMatrix ammannKernelPadK

/-- Kernel basis `6 × 16` matrix for `ammannKernelAugMatrix`, stacking `(0 | K)` and `VH`. -/
def ammannKernelAugKer : Matrix (Fin 6) (Fin 16) ℤ :=
  Matrix.of fun r c ↦
    if h : r.1 < 4 then ammannKernelPadK ⟨r.1, h⟩ c else ammannKernelVH ⟨r.1 - 4, by omega⟩ c

/-- Column equivalence `Fin 6 ⊕ Fin 6 ≃ Fin 12` for Ammann 16 edge colors. -/
def ammannIncEquiv : Fin 6 ⊕ Fin 6 ≃ Fin 12 := finSumFinEquiv

/-- Column equivalence `Fin 4 ⊕ (Fin 6 ⊕ Fin 6) ≃ Fin 16` for Ammann 16 augmented columns. -/
def ammannAugEquiv : Fin 4 ⊕ (Fin 6 ⊕ Fin 6) ≃ Fin 16 :=
  ((Equiv.refl (Fin 4)).sumCongr ammannIncEquiv).trans finSumFinEquiv

private def ammannAugComputed (i j : Fin 16) : ℤ :=
  match ammannAugEquiv.symm j with
  | Sum.inl c => -(if StripeType.equivFin4
      (if i.1 = 0 then .square else if i.1 ≤ 7 then .boxplus
       else if i.1 ≤ 11 then .boxminus else .boxbar) = c then 1 else 0)
  | Sum.inr (Sum.inl x) =>
    (if (ammannTile i).east = x then 1 else 0) - (if (ammannTile i).west = x then 1 else 0)
  | Sum.inr (Sum.inr y) =>
    (if (ammannTile i).north = y then 1 else 0) - (if (ammannTile i).south = y then 1 else 0)

/-- Reindexing `ammannStripedSet.indexedAugmentedIntMatrix ammannTile` along `ammannAugEquiv`
yields `ammannKernelAugMatrix`. -/
theorem indexedAugmentedIntMatrix_ammannTile_eq :
    (ammannStripedSet.indexedAugmentedIntMatrix ammannTile).submatrix id ammannAugEquiv.symm =
      ammannKernelAugMatrix := by
  have hcomp : (ammannStripedSet.indexedAugmentedIntMatrix ammannTile).submatrix id
      ammannAugEquiv.symm = Matrix.of ammannAugComputed := by
    ext i j; dsimp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, ammannAugComputed]
    rcases ammannAugEquiv.symm j with c | (x | y) <;>
      simp [StripedWangSet.indexedAugmentedIntMatrix_def, stripeTypeOf_ammannTile]
  rw [hcomp]; ext i j; revert j; fin_cases i <;> decide

/-- Reindexing `indexedIncidenceIntMatrix ammannTile` along `ammannIncEquiv` yields
`ammannKernelIncMatrix`. -/
theorem indexedIncidenceIntMatrix_ammannTile_eq :
    (indexedIncidenceIntMatrix ammannTile).submatrix id ammannIncEquiv.symm =
      ammannKernelIncMatrix := by
  rw [indexedIncidenceIntMatrix_eq]; ext i j; revert j; fin_cases i <;> decide

private def ammAugRho : Fin 10 → Fin 16 := ![0, 1, 2, 3, 4, 5, 8, 10, 12, 14]
private def ammAugGamma : Fin 10 → Fin 16 := ![0, 1, 2, 3, 4, 6, 7, 8, 10, 12]
private def ammAugWA : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![-1, 0, 0, 1, 0, -1, -1, 1, -1, 1], ![0, 1, -1, 1, 0, -1, 0, -1, 0, 0],
  ![0, -1, 0, -1, 1, 1, 0, 0, 0, -1], ![0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  ![0, 1, 0, 1, -1, -1, 0, 0, -1, 1], ![0, 2, 0, 1, -1, -2, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, -2, 0, 0, 0, 0], ![0, 2, -1, 2, 0, -3, 0, 0, 0, 0],
  ![0, -1, 0, 0, 1, 0, -1, 1, 0, 0], ![0, -1, 0, -1, 1, 1, 0, 0, 0, 0]]
private def ammAugSigmaK : Fin 6 → Fin 16 := ![0, 1, 4, 6, 10, 12]
private def ammAugWK : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![
  ![0, 1, -1, 0, 1, 0], ![-1, -1, 1, 1, 0, 1], ![2, 0, 0, 0, 0, 0],
  ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 2, 0, 0]]
private def ammIncRho : Fin 8 → Fin 16 := ![0, 1, 2, 3, 4, 5, 8, 10]
private def ammIncGamma : Fin 8 → Fin 12 := ![0, 2, 3, 4, 6, 8, 9, 10]
private def ammIncWA : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![1, 1, 1, 0, -1, 0, 1, 0], ![0, 1, 1, 0, -1, -1, 0, 1], ![0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 1], ![0, -1, -1, 0, 1, 0, -1, 0], ![0, -1, -1, -1, 1, 1, 0, -1],
  ![0, -1, 0, -1, 0, 1, 0, 0], ![0, -1, -1, -1, 0, 1, 0, -1]]
private def ammIncSigmaK : Fin 4 → Fin 12 := ![0, 2, 6, 8]
private def ammIncWK : Matrix (Fin 4) (Fin 4) ℤ := 1
private def ammStkRho : Fin 14 → Fin 16 ⊕ Fin 4 := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3,
  Sum.inl 4, Sum.inl 5, Sum.inl 8, Sum.inl 10, Sum.inl 12, Sum.inl 14, Sum.inr 0, Sum.inr 1,
  Sum.inr 2, Sum.inr 3]
private def ammStkGamma : Fin 14 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]
private def ammStkWA : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
  ![-4, 0, 0, 4, 0, -4, -4, 4, -4, 4, 0, 0, 0, 0], ![0, 2, -4, 2, 2, -2, 0, -4, 0, 0, 0, 0, 0, -2],
  ![0, -2, 0, -2, 2, 2, 0, 0, 0, -4, 0, 0, 0, 2], ![0, -4, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, -1, -1, 0, 0, -2, 2, 2, 0, 0, -1], ![0, -1, 0, -1, 1, 1, 0, 0, 2, -2, 2, 0, 0, 1],
  ![0, 2, 1, -1, -2, 0, 0, 0, 0, 0, 0, 1, 0, -1], ![0, 0, 1, 1, 0, -2, 0, 0, 0, 0, 0, 1, 0, 1],
  ![0, 2, -3, 3, 2, -4, 0, 0, 0, 0, 0, 1, 0, -1], ![0, -4, 1, -3, 0, 6, 0, 0, 0, 0, 0, 1, 0, 1],
  ![0, -1, 0, 1, 1, -1, -2, 2, 0, 0, 0, 0, 2, 1], ![0, 1, 0, -1, -1, 1, 2, -2, 0, 0, 0, 0, 2, -1],
  ![0, -2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 2, 0, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 2]]
private def ammStkSigmaK : Fin 2 → Fin 16 := ![0, 1]
private def ammStkWK : Matrix (Fin 2) (Fin 2) ℤ := 1

/-- Real rank `10`, kernel dimension `6`, and kernel span for `ammannKernelAugMatrix`. -/
theorem ammannKernelAugMatrix_rank_and_ker :
    let AR := ammannKernelAugMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 6 → Fin 16 → ℝ := fun j k ↦ (ammannKernelAugKer j k : ℝ)
    AR.rank = 10 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 10 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 6 ∧
      LinearIndependent ℝ KRow ∧ LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates ammannKernelAugMatrix ammannKernelAugKer ammAugRho
    ammAugGamma ammAugWA (qA := 1) (by decide) (by ext i j; revert j; fin_cases i <;> decide)
    ammAugSigmaK ammAugWK (qK := 2) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) rfl

/-- Real rank `8`, kernel dimension `4`, and kernel span by rows of `ammannKernelK` for
`ammannKernelIncMatrix`. -/
theorem ammannKernelIncMatrix_rank_and_ker :
    let AR := ammannKernelIncMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 4 → Fin 12 → ℝ := fun j k ↦ (ammannKernelK j k : ℝ)
    AR.rank = 8 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 8 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 4 ∧
      LinearIndependent ℝ KRow ∧ LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates ammannKernelIncMatrix ammannKernelK ammIncRho
    ammIncGamma ammIncWA (qA := 1) (by decide) (by ext i j; revert j; fin_cases i <;> decide)
    ammIncSigmaK ammIncWK (qK := 1) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) rfl

/-- Real rank `14`, kernel dimension `2`, and kernel span by rows of `ammannKernelVH` for the
stacked $20 \times 16$ matrix `ammannKernelStackedMatrix`. -/
theorem ammannKernelStackedMatrix_rank_and_ker :
    let AR := ammannKernelStackedMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 2 → Fin 16 → ℝ := fun j k ↦ (ammannKernelVH j k : ℝ)
    AR.rank = 14 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 14 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 2 ∧
      LinearIndependent ℝ KRow ∧ LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates ammannKernelStackedMatrix ammannKernelVH ammStkRho
    ammStkGamma ammStkWA (qA := 4) (by decide) (by ext i j; revert j; fin_cases i <;> decide)
    ammStkSigmaK ammStkWK (qK := 2) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; rcases i with i | i <;> fin_cases i <;> decide) rfl

/-- The gcd-reduced nonnegative Ammann matrix `ammannKernelVHPrime` lies in the right kernel of
`ammannKernelAugMatrix`. -/
theorem ammannKernelAugMatrix_mul_VHPrime_transpose :
    ammannKernelAugMatrix * ammannKernelVHPrime.transpose = 0 := by
  ext i j; revert j; fin_cases i <;> decide

/-- All `V'` and `H'` entries (`4 ≤ j.1`) of `ammannKernelVHPrime` are nonnegative. -/
theorem ammannKernelVHPrime_nonneg :
    ∀ (r : Fin 2) (j : Fin 16), 4 ≤ j.1 → 0 ≤ ammannKernelVHPrime r j := fun r ↦ by
  fin_cases r <;> decide

private lemma ammannStripedSet_inc_stats :
    (ammannStripedSet.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 8 ∧
      Module.finrank ℝ (LinearMap.ker (ammannStripedSet.incidenceLinMap ℝ)) = 4 :=
  rank_and_finrank_ker_incidence_of_equiv ammannStripedSet ammannStripedSet_tiles ammannIncEquiv
    indexedIncidenceIntMatrix_ammannTile_eq ammannKernelIncMatrix_rank_and_ker.1
    ammannKernelIncMatrix_rank_and_ker.2.2.1

private lemma ammannStripedSet_aug_stats :
    (ammannStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 10 ∧
      Module.finrank ℝ
        (LinearMap.ker (ammannStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) =
        6 :=
  rank_and_finrank_ker_augmented_of_equiv ammannStripedSet ammannStripedSet_tiles ammannAugEquiv
    indexedAugmentedIntMatrix_ammannTile_eq ammannKernelAugMatrix_rank_and_ker.1
    ammannKernelAugMatrix_rank_and_ker.2.2.1

/-- The boundary-incidence linear map of `ammannStripedSet` has real nullity `4`. -/
theorem finrank_ker_incidenceLinMap_ammannStripedSet :
    Module.finrank ℝ (LinearMap.ker (ammannStripedSet.incidenceLinMap ℝ)) = 4 :=
  ammannStripedSet_inc_stats.2

/-- The boundary-incidence matrix of `ammannStripedSet` has real rank `8`. -/
theorem rank_incidenceIntMatrix_ammannStripedSet :
    (ammannStripedSet.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 8 :=
  ammannStripedSet_inc_stats.1

/-- The augmented matrix of `ammannStripedSet` has real rank `10`. -/
theorem rank_augmentedIntMatrix_ammannStripedSet :
    (ammannStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 10 :=
  ammannStripedSet_aug_stats.1

/-- The augmented matrix of `ammannStripedSet` has real nullity `6`. -/
theorem finrank_ker_augmentedIntMatrix_ammannStripedSet :
    Module.finrank ℝ
      (LinearMap.ker (ammannStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 :=
  ammannStripedSet_aug_stats.2

end Ammann16

/-! ### Ammann 17 extension: nullity drop, obstruction, and periodic tiling -/

section Ammann17

/-- The 17-tile extension of Ammann's set obtained by adjoining `⟨0, 0, 0, 0⟩` as tile `16`. -/
def ammann17Tile : Fin 17 → WangTile (Fin 6) (Fin 6) :=
  Fin.snoc ammannTile ⟨0, 0, 0, 0⟩

theorem ammann17Tile_def : ammann17Tile = Fin.snoc ammannTile ⟨0, 0, 0, 0⟩ := rfl
@[simp, grind =] theorem ammann17Tile_castSucc (i : Fin 16) :
    ammann17Tile i.castSucc = ammannTile i := by simp [ammann17Tile_def]
@[simp, grind =] theorem ammann17Tile_last :
    ammann17Tile (Fin.last 16) = ⟨0, 0, 0, 0⟩ := by rw [ammann17Tile_def, Fin.snoc_last]

/-- All 17 tiles of `ammann17Tile` are pairwise distinct. -/
theorem ammann17Tile_injective : Function.Injective ammann17Tile :=
  Fin.snoc_injective_of_injective ammannTile_injective fun ⟨i, hi⟩ ↦ by fin_cases i <;> nomatch hi

/-- The 17-tile striped Wang set adjoining `⟨0, 0, 0, 0⟩` to `ammannStripedSet`. -/
def ammann17StripedSet : StripedWangSet (Fin 6) (Fin 6) :=
  StripedWangSet.ofSets (Set.range ammann17Tile) {c : Fin 6 | 2 ≤ c.1} {c : Fin 6 | 2 ≤ c.1}
    (by rintro _ ⟨i, rfl⟩; induction i using Fin.lastCases with
      | last => rw [ammann17Tile_last]
      | cast i' =>
        rw [ammann17Tile_castSucc]
        exact ammannStripedSet.east_mem_hOnes_iff_west_mem_hOnes ⟨i', rfl⟩)
    (by rintro _ ⟨i, rfl⟩; induction i using Fin.lastCases with
      | last => rw [ammann17Tile_last]
      | cast i' =>
        rw [ammann17Tile_castSucc]
        exact ammannStripedSet.north_mem_vOnes_iff_south_mem_vOnes ⟨i', rfl⟩)

@[simp, grind =] theorem ammann17StripedSet_tiles :
    ammann17StripedSet.tiles = Set.range ammann17Tile := rfl

/-- `ammann17StripedSet.tiles` has cardinality `17`. -/
theorem card_ammann17StripedSet_tiles : Nat.card ↥ammann17StripedSet.tiles = 17 := by
  rw [ammann17StripedSet_tiles]
  exact (Nat.card_congr (Equiv.ofInjective ammann17Tile ammann17Tile_injective).symm).trans
    (Nat.card_fin 17)

private lemma stripeTypeOf_ammann17_eq (t : WangTile (Fin 6) (Fin 6)) :
    ammann17StripedSet.stripeTypeOf t = ammannStripedSet.stripeTypeOf t := by
  classical
  by_cases he : t.east ∈ ({c : Fin 6 | 2 ≤ c.1} : Set (Fin 6)) <;>
    by_cases hn : t.north ∈ ({c : Fin 6 | 2 ≤ c.1} : Set (Fin 6)) <;>
    simp [StripedWangSet.stripeTypeOf_def, he, hn, ammann17StripedSet, ammannStripedSet_hOnes,
      ammannStripedSet_vOnes]

/-- Every stripe part of `ammann17StripedSet` is nonempty. -/
theorem nonempty_part_ammann17StripedSet (s : StripeType) :
    (ammann17StripedSet.part s).Nonempty := by
  obtain ⟨t, ht⟩ := nonempty_part_ammannStripedSet s
  have hmem16 : t ∈ ammannStripedSet.tiles := ammannStripedSet.part_subset_tiles s ht
  have hmem17 : t ∈ ammann17StripedSet.tiles := by
    rcases hmem16 with ⟨i, rfl⟩; exact ⟨i.castSucc, ammann17Tile_castSucc i⟩
  rw [ammannStripedSet.mem_part_iff_stripeTypeOf hmem16] at ht
  exact ⟨t, (ammann17StripedSet.mem_part_iff_stripeTypeOf hmem17 s).mpr
    ((stripeTypeOf_ammann17_eq t).trans ht)⟩

/-- The $17 \times 16$ augmented integer matrix `(-S | ℳ)` for `ammann17StripedSet`. -/
def ammann17KernelAugMatrix : Matrix (Fin 17) (Fin 16) ℤ :=
  Matrix.of (Fin.snoc ammannKernelAugMatrix
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

/-- The $17 \times 12$ boundary-incidence matrix `ℳ` for `ammann17StripedSet`. -/
def ammann17KernelIncMatrix : Matrix (Fin 17) (Fin 12) ℤ :=
  Matrix.of (Fin.snoc ammannKernelIncMatrix 0)

/-- The $5 \times 16$ kernel basis matrix for `ammann17KernelAugMatrix`. -/
def ammann17KernelAugKer : Matrix (Fin 5) (Fin 16) ℤ :=
  Matrix.of fun r c ↦ if h : r.1 < 4 then ammannKernelPadK ⟨r.1, h⟩ c else ammannKernelVH 1 c

private lemma stripeTypeOf_ammann17Tile (i : Fin 17) :
    ammann17StripedSet.stripeTypeOf (ammann17Tile i) =
      if i.1 = 0 ∨ i.1 = 16 then .square else if i.1 ≤ 7 then .boxplus
      else if i.1 ≤ 11 then .boxminus else .boxbar := by
  classical
  rw [stripeTypeOf_ammann17_eq]
  induction i using Fin.lastCases with
  | last =>
    rw [ammann17Tile_last]
    simp [ammannStripedSet.stripeTypeOf_def, ammannStripedSet_hOnes, ammannStripedSet_vOnes]
  | cast i' =>
    have hne16 : i'.1 ≠ 16 := i'.isLt.ne
    rw [ammann17Tile_castSucc, stripeTypeOf_ammannTile]; simp [Fin.val_castSucc, hne16]

private def ammann17AugComputed (i : Fin 17) (j : Fin 16) : ℤ :=
  match ammannAugEquiv.symm j with
  | Sum.inl c => -(if StripeType.equivFin4
      (if i.1 = 0 ∨ i.1 = 16 then .square else if i.1 ≤ 7 then .boxplus
       else if i.1 ≤ 11 then .boxminus else .boxbar) = c then 1 else 0)
  | Sum.inr (Sum.inl x) =>
    (if (ammann17Tile i).east = x then 1 else 0) - (if (ammann17Tile i).west = x then 1 else 0)
  | Sum.inr (Sum.inr y) =>
    (if (ammann17Tile i).north = y then 1 else 0) - (if (ammann17Tile i).south = y then 1 else 0)

/-- Reindexing `ammann17StripedSet.indexedAugmentedIntMatrix ammann17Tile` along `ammannAugEquiv`
yields `ammann17KernelAugMatrix`. -/
theorem indexedAugmentedIntMatrix_ammann17Tile_eq :
    (ammann17StripedSet.indexedAugmentedIntMatrix ammann17Tile).submatrix id ammannAugEquiv.symm =
      ammann17KernelAugMatrix := by
  have hcomp : (ammann17StripedSet.indexedAugmentedIntMatrix ammann17Tile).submatrix id
      ammannAugEquiv.symm = Matrix.of ammann17AugComputed := by
    ext i j; dsimp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, ammann17AugComputed]
    rcases ammannAugEquiv.symm j with c | (x | y) <;>
      simp [StripedWangSet.indexedAugmentedIntMatrix_def, stripeTypeOf_ammann17Tile]
  rw [hcomp]; ext i j; revert j; fin_cases i <;> decide

/-- Reindexing `indexedIncidenceIntMatrix ammann17Tile` along `ammannIncEquiv` yields
`ammann17KernelIncMatrix`. -/
theorem indexedIncidenceIntMatrix_ammann17Tile_eq :
    (indexedIncidenceIntMatrix ammann17Tile).submatrix id ammannIncEquiv.symm =
      ammann17KernelIncMatrix := by
  rw [indexedIncidenceIntMatrix_eq]; ext i j; revert j; fin_cases i <;> decide

private def amm17AugRho : Fin 11 → Fin 17 := ![0, 1, 2, 3, 4, 5, 8, 10, 12, 14, 16]
private def amm17AugGamma : Fin 11 → Fin 16 := ![0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13]
private def amm17AugWA : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![2, 1, -1, -1, 0, 1, 2, -3, 2, -2, -2],
  ![-1, -1, 0, 0, 1, 0, -1, 1, -1, 0, 1], ![-1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 1],
  ![2, 1, 0, -1, -1, 1, 2, -2, 1, -1, -2], ![2, 2, 0, -1, -1, 0, 2, -2, 2, -2, -2],
  ![1, 1, 0, 0, 0, -1, 1, -1, 1, -1, -1], ![3, 2, -1, -1, 0, 0, 3, -3, 3, -3, -3],
  ![-1, -1, 0, 1, 1, -1, -2, 2, -1, 1, 1], ![-1, -1, 0, 0, 1, 0, -1, 1, -1, 1, 1],
  ![1, 0, 0, -1, 0, 1, 1, -1, 1, -1, -1]]
private def amm17AugSigmaK : Fin 5 → Fin 16 := ![1, 4, 6, 10, 12]
private def amm17AugWK : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
  ![-1, -1, 1, 1, 1], ![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0]]

private lemma ammann17StripedSet_inc_stats :
    (ammann17StripedSet.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 8 ∧
      Module.finrank ℝ (LinearMap.ker (ammann17StripedSet.incidenceLinMap ℝ)) = 4 := by
  have hc := rank_and_ker_eq_span_of_int_certificates ammann17KernelIncMatrix ammannKernelK
    (Fin.castSucc ∘ ammIncRho) ammIncGamma ammIncWA (qA := 1) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide) ammIncSigmaK ammIncWK (qK := 1) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) rfl
  exact rank_and_finrank_ker_incidence_of_equiv ammann17StripedSet ammann17StripedSet_tiles
    ammannIncEquiv indexedIncidenceIntMatrix_ammann17Tile_eq hc.1 hc.2.2.1

private lemma ammann17StripedSet_aug_stats :
    (ammann17StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 11 ∧
      Module.finrank ℝ (LinearMap.ker
        (ammann17StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 5 := by
  have hc := rank_and_ker_eq_span_of_int_certificates ammann17KernelAugMatrix ammann17KernelAugKer
    amm17AugRho amm17AugGamma amm17AugWA (qA := 1) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide) amm17AugSigmaK amm17AugWK (qK := 2) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) rfl
  exact rank_and_finrank_ker_augmented_of_equiv ammann17StripedSet ammann17StripedSet_tiles
    ammannAugEquiv indexedAugmentedIntMatrix_ammann17Tile_eq hc.1 hc.2.2.1

/-- The boundary-incidence linear map of `ammann17StripedSet` still has real nullity `4`. -/
theorem finrank_ker_incidenceLinMap_ammann17StripedSet :
    Module.finrank ℝ (LinearMap.ker (ammann17StripedSet.incidenceLinMap ℝ)) = 4 :=
  ammann17StripedSet_inc_stats.2

/-- The boundary-incidence matrix of `ammann17StripedSet` still has real rank `8`. -/
theorem rank_incidenceIntMatrix_ammann17StripedSet :
    (ammann17StripedSet.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 8 :=
  ammann17StripedSet_inc_stats.1

/-- Adjoining `(0, 0, 0, 0)` increases the rank of the augmented matrix from `10` to `11`. -/
theorem rank_augmentedIntMatrix_ammann17StripedSet :
    (ammann17StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 11 :=
  ammann17StripedSet_aug_stats.1

/-- Adjoining `(0, 0, 0, 0)` reduces the nullity of the augmented matrix from `6` to `5`. -/
theorem finrank_ker_augmentedIntMatrix_ammann17StripedSet :
    Module.finrank ℝ (LinearMap.ker
      (ammann17StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 5 :=
  ammann17StripedSet_aug_stats.2

/-- Because `5 - 4 = 1 < 2`, `ammann17StripedSet` admits no rank-`2` integer kernel matrix
`(M_ABCD | V | H)`. -/
theorem not_exists_kernel_matrices_ammann17StripedSet :
    ¬ ∃ (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) (Fin 6) ℤ)
        (H : Matrix (Fin 2) (Fin 6) ℤ),
      (M_ABCD.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      ammann17StripedSet.augmentedIntMatrix *
        (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0 := by
  rw [← ammann17StripedSet.kernel_nullity_iff_exists_matrices nonempty_part_ammann17StripedSet,
    finrank_ker_augmentedIntMatrix_ammann17StripedSet,
    finrank_ker_incidenceLinMap_ammann17StripedSet]
  omega

/-- Because `5 - 4 = 1 < 2`, `ammann17StripedSet` cannot determine a non-collinear lattice
quadrilateral `ABDC`. -/
theorem not_exists_determinesQuadWith_ammann17StripedSet :
    ¬ ∃ (vv : Fin 6 → ℤ × ℤ) (hh : Fin 6 → ℤ × ℤ) (A B C D : ℤ × ℤ),
      ¬ AreCollinearSet
        ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) ∧
      ammann17StripedSet.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
        (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  rw [← ammann17StripedSet.kernel_nullity_iff_exists_quad nonempty_part_ammann17StripedSet,
    finrank_ker_augmentedIntMatrix_ammann17StripedSet,
    finrank_ker_incidenceLinMap_ammann17StripedSet]
  omega

/-- The 17-tile extension `ammann17StripedSet` admits a periodic tiling using the constant
monochromatic tile `⟨0, 0, 0, 0⟩`. -/
theorem hasPeriodicTiling_ammann17StripedSet :
    WangSet.HasPeriodicTiling ammann17StripedSet.tiles :=
  ⟨fun _ ↦ ⟨0, 0, 0, 0⟩, ⟨fun _ ↦ ⟨Fin.last 16, ammann17Tile_last⟩, fun _ ↦ ⟨rfl, rfl⟩⟩,
    ⟨(1, 0), by decide, rfl⟩⟩

end Ammann17

/-! ### Penrose 24 Wang tiles: kernel-method matrices and statistics -/

section Penrose24

/-- The $24 \times 24$ augmented integer matrix `(-S | ℳ)` for the 24 Penrose Wang tiles. -/
def penroseKernelAugMatrix : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of ![
    ![0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0],
    ![0, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
    ![0, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]]

/-- The $24 \times 20$ boundary-incidence block `ℳ` for the 24 Penrose Wang tiles. -/
def penroseKernelIncMatrix : Matrix (Fin 24) (Fin 20) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]]

/-- The $6 \times 20$ kernel basis matrix `K` for `penroseKernelIncMatrix`. -/
def penroseKernelK : Matrix (Fin 6) (Fin 20) ℤ :=
  Matrix.of ![
    ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
    ![-1, 1, 0, 0, 1, -1, 0, 0, 2, -2, 1, -1, 0, 0, -1, 1, 0, 0, -2, 2],
    ![3, 3, -3, -3, -4, -4, 2, 2, 2, 2, -3, -3, 3, 3, 4, 4, -2, -2, -2, -2]]

/-- The $2 \times 24$ matrix `(M_ABCD | V | H)` spanning the kernel of the stacked Penrose
matrix. -/
def penroseKernelVH : Matrix (Fin 2) (Fin 24) ℤ :=
  Matrix.of ![
    ![2, 4, -2, -2, 1, -1, -2, 2, 0, 0, -3, 3, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0],
    ![0, 6, -6, 0, 1, -1, -3, 3, -1, 1, -3, 3, 1, -1, -1, 1, 3, -3, 1, -1, 3, -3, -1, 1]]

/-- The gcd-reduced nonnegative integer matrix `(M_ABCD | V' | H')` for Penrose 24. -/
def penroseKernelVHPrime : Matrix (Fin 2) (Fin 24) ℤ :=
  Matrix.of ![
    ![2, 4, -2, -2, 3, 1, 0, 4, 3, 3, 0, 6, 4, 2, 1, 1, 2, 0, 2, 0, 1, 1, 1, 1],
    ![0, 3, -3, 0, 2, 1, 0, 3, 1, 2, 0, 3, 2, 1, 1, 2, 3, 0, 2, 1, 3, 0, 1, 2]]

/-- Zero-padded `6 × 24` matrix `(0 | penroseKernelK)`. -/
def penroseKernelPadK : Matrix (Fin 6) (Fin 24) ℤ :=
  Matrix.of fun r c ↦ if c.1 < 4 then 0 else penroseKernelK r ⟨c.1 - 4, by omega⟩

/-- Stacked `30 × 24` matrix `Matrix.fromRows penroseKernelAugMatrix (0 | penroseKernelK)`. -/
def penroseKernelStackedMatrix : Matrix (Fin 24 ⊕ Fin 6) (Fin 24) ℤ :=
  Matrix.fromRows penroseKernelAugMatrix penroseKernelPadK

/-- Kernel basis `8 × 24` matrix for `penroseKernelAugMatrix`, stacking `(0 | K)` and `VH`. -/
def penroseKernelAugKer : Matrix (Fin 8) (Fin 24) ℤ :=
  Matrix.of fun r c ↦
    if h : r.1 < 6 then penroseKernelPadK ⟨r.1, h⟩ c else penroseKernelVH ⟨r.1 - 6, by omega⟩ c

/-- Column equivalence `PenroseColor ⊕ PenroseColor ≃ Fin 20` ordered by
`PenroseColor.kernelOrderEquiv` (`E, F, I, J, A, B, C, D, G, H`). -/
def penroseIncEquiv : PenroseColor ⊕ PenroseColor ≃ Fin 20 :=
  (PenroseColor.kernelOrderEquiv.sumCongr PenroseColor.kernelOrderEquiv).trans finSumFinEquiv

/-- Column equivalence `Fin 4 ⊕ (PenroseColor ⊕ PenroseColor) ≃ Fin 24` for Penrose 24. -/
def penroseAugEquiv : Fin 4 ⊕ (PenroseColor ⊕ PenroseColor) ≃ Fin 24 :=
  ((Equiv.refl (Fin 4)).sumCongr penroseIncEquiv).trans finSumFinEquiv

private def penroseAugComputed (i j : Fin 24) : ℤ :=
  match penroseAugEquiv.symm j with
  | Sum.inl c => -(if StripeType.equivFin4
      (if i.1 = 2 ∨ i.1 = 3 then .square
       else if i.1 = 10 ∨ i.1 = 11 ∨ i.1 = 12 ∨ i.1 = 13 ∨ i.1 = 20 ∨ i.1 = 21 then .boxminus
       else if i.1 = 8 ∨ i.1 = 9 ∨ i.1 = 14 ∨ i.1 = 15 ∨ i.1 = 22 ∨ i.1 = 23 then .boxbar
       else .boxplus) = c then 1 else 0)
  | Sum.inr (Sum.inl x) =>
    (if (penroseTile i).east = x then 1 else 0) - (if (penroseTile i).west = x then 1 else 0)
  | Sum.inr (Sum.inr y) =>
    (if (penroseTile i).north = y then 1 else 0) - (if (penroseTile i).south = y then 1 else 0)

/-- Reindexing `penroseStripedSet.indexedAugmentedIntMatrix penroseTile` along `penroseAugEquiv`
yields `penroseKernelAugMatrix`. -/
theorem indexedAugmentedIntMatrix_penroseTile_eq :
    (penroseStripedSet.indexedAugmentedIntMatrix penroseTile).submatrix id penroseAugEquiv.symm =
      penroseKernelAugMatrix := by
  have hcomp : (penroseStripedSet.indexedAugmentedIntMatrix penroseTile).submatrix id
      penroseAugEquiv.symm = Matrix.of penroseAugComputed := by
    ext i j; dsimp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, penroseAugComputed]
    rcases penroseAugEquiv.symm j with c | (x | y) <;>
      simp [StripedWangSet.indexedAugmentedIntMatrix_def, stripeTypeOf_penroseTile]
  rw [hcomp]; ext i j; revert j; fin_cases i <;> decide

/-- Reindexing `indexedIncidenceIntMatrix penroseTile` along `penroseIncEquiv` yields
`penroseKernelIncMatrix`. -/
theorem indexedIncidenceIntMatrix_penroseTile_eq :
    (indexedIncidenceIntMatrix penroseTile).submatrix id penroseIncEquiv.symm =
      penroseKernelIncMatrix := by
  rw [indexedIncidenceIntMatrix_eq]; ext i j; revert j; fin_cases i <;> decide

private def penAugRho : Fin 16 → Fin 24 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 20, 22]
private def penAugGamma : Fin 16 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 20]
private def penAugWA : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of ![
  ![-1, 2, 1, -2, 0, -1, -1, 2, -1, 1, 1, 0, 1, 1, -2, -2],
  ![-1, -2, 0, 0, 1, 1, 0, 0, 0, -1, 0, -1, 0, 1, 1, 0],
  ![1, -1, -1, 1, 0, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 1],
  ![0, 1, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
  ![1, -1, -1, 1, 0, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 2],
  ![2, -2, -2, 2, 0, 0, 0, -1, -1, 0, -2, 2, -1, 0, 0, 3],
  ![0, -1, 0, 0, 1, 0, -1, 1, -1, 0, 0, 0, 0, 1, 0, 0],
  ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![-1, -2, 0, 0, 2, 0, -1, 2, -2, 0, 0, 0, 0, 2, 0, 0],
  ![-1, -1, 0, 0, 1, 1, -1, 1, -1, 0, 0, 0, 0, 1, 0, 0],
  ![0, -1, 0, 0, 0, 1, 0, -1, 1, -1, 0, 0, 0, 0, 1, 0],
  ![0, -1, 0, 0, 0, 1, 1, -2, 2, -1, 0, -1, 0, -1, 2, 0],
  ![-1, -1, 0, 0, 0, 2, 1, -2, 2, -2, 1, -2, 0, -1, 3, 0],
  ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0]]
private def penAugSigmaK : Fin 8 → Fin 24 := ![0, 1, 4, 5, 6, 8, 14, 18]
private def penAugWK : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![0, -6, -6, 0, 2, 0, 6, -4], ![3, -4, -3, 4, 2, -1, 0, 2],
  ![3, 10, 9, -10, -6, 1, 0, 0], ![3, -2, -3, 2, 6, 1, 0, 0],
  ![6, -8, -6, 8, 0, -2, 0, 0], ![0, 12, 0, 0, 0, 0, 0, 0],
  ![0, 0, 12, 0, 0, 0, 0, 0], ![0, 0, 0, 12, 0, 0, 0, 0]]
private def penIncRho : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 20]
private def penIncGamma : Fin 14 → Fin 20 := ![0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17]
private def penIncWA : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
  ![-2, 2, 0, -2, -2, 0, -2, 0, -2, 0, 0, 0, 0, -2],
  ![-1, 2, 0, -2, -1, -1, -2, 2, -2, 1, 0, 1, 1, -3],
  ![-2, 0, -2, -2, -2, 0, -4, 0, -2, 0, -2, 2, 2, -4],
  ![-1, -2, 0, 0, 1, 1, -2, 0, 0, -1, 0, -1, 1, 1],
  ![0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0, -1, -1, 1],
  ![-1, 0, 0, 0, 1, -1, -2, 2, -2, 1, 0, 1, 1, -1],
  ![-2, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0],
  ![0, -2, 0, 0, 0, 2, 0, -2, 2, -2, 0, 0, 0, 2],
  ![1, -2, 0, 0, 1, 1, 2, -2, 2, -1, 0, -1, -1, 3],
  ![0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, -2, 4],
  ![1, 2, 0, 0, -1, -1, 0, 0, 0, 1, 0, 1, -1, -1],
  ![1, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, 1, -1],
  ![-1, 0, 0, 0, -1, 1, 0, -2, 2, -1, 0, -1, -1, 1]]
private def penIncSigmaK : Fin 6 → Fin 20 := ![0, 1, 2, 4, 10, 14]
private def penIncWK : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![
  ![3, 10, 9, -10, -6, 1], ![3, -2, -3, 2, 6, 1], ![6, -8, -6, 8, 0, -2],
  ![0, 12, 0, 0, 0, 0], ![0, 0, 12, 0, 0, 0], ![0, 0, 0, 12, 0, 0]]
private def penStkRho : Fin 22 → Fin 24 ⊕ Fin 6 := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3,
  Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 12, Sum.inl 13,
  Sum.inl 14, Sum.inl 16, Sum.inl 20, Sum.inl 22, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
  Sum.inr 4, Sum.inr 5]
private def penStkGamma : Fin 22 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]
private def penStkWA : Matrix (Fin 22) (Fin 22) ℤ := Matrix.of ![
  ![-86, 422, 198, -366, -76, -260, 0, 240, -72, 168, 186, -60, 210, 0, -294, -378, 0, 0, 0, 112,
    42, 4],
  ![32, -536, -60, 60, 208, 128, 0, -144, 144, -168, -120, -48, 0, 168, 168, 0, 0, 0, 0, 56, 0,
    20],
  ![50, 118, -78, 78, -116, -52, 168, 48, -216, 0, -30, -12, -126, -168, 42, 126, 0, 0, 0, 56, 42,
    -16],
  ![-82, 82, -30, 30, -92, 92, -168, -72, 72, 0, -18, 60, -42, 0, -42, 42, 0, 0, 0, -112, -42,
    -4],
  ![-56, 56, 105, -105, 14, -14, 0, 0, 0, 0, 84, -84, 84, 0, 0, -84, 42, 0, 0, 28, 0, 7],
  ![32, -32, -39, 39, -2, 2, 0, 24, -24, 0, -36, 36, -84, 0, 0, 84, 42, 0, 0, -28, 0, -1],
  ![80, -80, -171, 171, -26, 26, 0, -24, -144, 0, -132, 132, -84, 0, 0, 252, 42, 0, 0, -28, 0,
    -13],
  ![-56, 56, 105, -105, 14, -14, 0, 0, 168, 0, 84, -84, 84, 0, 0, -252, 42, 0, 0, 28, 0, 7],
  ![17, 67, 39, -39, -26, -58, 0, 60, -60, 0, 57, -78, 21, 0, 21, -21, 0, 28, 0, 28, 21, -6],
  ![15, -99, -15, 15, 66, 18, 0, -36, 36, 0, -9, 30, -21, 0, -21, 21, 0, 28, 0, -28, -21, -2],
  ![-65, 317, 9, -9, -118, 34, 0, -12, 12, 0, 39, -18, -21, -168, -21, 21, 0, 28, 0, -84, -21,
    -10],
  ![49, -301, -21, 21, 182, -98, 0, 84, -84, 0, -63, 42, 21, 168, 21, -21, 0, 28, 0, 84, 21, 14],
  ![-31, -53, 3, -3, -2, 86, 0, -60, 60, 0, -15, -6, 21, 0, 21, -21, 0, 28, 0, 28, 21, 6],
  ![15, 69, -15, 15, -102, 18, 0, -36, 36, 0, -9, 30, -21, 0, -21, 21, 0, 28, 0, -28, -21, -2],
  ![13, 71, 36, -36, -52, -32, 0, 36, -36, 0, 9, 54, 21, 0, -63, -21, 0, 0, 42, 28, 21, -5],
  ![11, -95, -18, 18, 40, 44, 0, -60, 60, 0, -57, -6, -21, 0, 63, 21, 0, 0, 42, -28, -21, -1],
  ![-37, -215, -54, 54, 64, 188, 0, -180, 180, -168, 39, -102, -21, 0, 231, 21, 0, 0, 42, -28,
    -21, 11],
  ![13, 239, 36, -36, -52, -200, 0, 204, -204, 168, 9, 54, 21, 0, -231, -21, 0, 0, 42, 28, 21,
    -5],
  ![80, -80, -24, 24, 16, -16, 0, -24, 24, 0, -48, 48, 0, 0, 0, 0, 0, 0, 0, 56, 0, 8],
  ![-2, -166, -54, 54, 92, 76, -168, -96, 96, 0, -66, 108, -42, 168, -42, 42, 0, 0, 0, -56, -42,
    4],
  ![-38, 206, 66, -66, -100, -68, 168, 24, -24, 0, 90, -132, 42, -168, 42, -42, 0, 0, 0, 112, 42,
    -8],
  ![-40, 40, 12, -12, -8, 8, 0, 96, -96, 0, 24, -24, 0, 0, 0, 0, 0, 0, 0, 56, 0, -4]]
private def penStkSigmaK : Fin 2 → Fin 24 := ![0, 1]
private def penStkWK : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, -2], ![0, 1]]

/-- Real rank `16`, kernel dimension `8`, and kernel span for `penroseKernelAugMatrix`. -/
theorem penroseKernelAugMatrix_rank_and_ker :
    let AR := penroseKernelAugMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 8 → Fin 24 → ℝ := fun j k ↦ (penroseKernelAugKer j k : ℝ)
    AR.rank = 16 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 16 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 8 ∧
      LinearIndependent ℝ KRow ∧ LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates penroseKernelAugMatrix penroseKernelAugKer penAugRho
    penAugGamma penAugWA (qA := 1) (by decide) (by ext i j; revert j; fin_cases i <;> decide)
    penAugSigmaK penAugWK (qK := 12) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) rfl

/-- Real rank `14`, kernel dimension `6`, and kernel span by rows of `penroseKernelK` for
`penroseKernelIncMatrix`. -/
theorem penroseKernelIncMatrix_rank_and_ker :
    let AR := penroseKernelIncMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 6 → Fin 20 → ℝ := fun j k ↦ (penroseKernelK j k : ℝ)
    AR.rank = 14 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 14 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 6 ∧
      LinearIndependent ℝ KRow ∧ LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates penroseKernelIncMatrix penroseKernelK penIncRho
    penIncGamma penIncWA (qA := 2) (by decide) (by ext i j; revert j; fin_cases i <;> decide)
    penIncSigmaK penIncWK (qK := 12) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) rfl

/-- Real rank `22`, kernel dimension `2`, and kernel span by rows of `penroseKernelVH` for the
stacked $30 \times 24$ matrix `penroseKernelStackedMatrix`. -/
theorem penroseKernelStackedMatrix_rank_and_ker :
    let AR := penroseKernelStackedMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 2 → Fin 24 → ℝ := fun j k ↦ (penroseKernelVH j k : ℝ)
    AR.rank = 22 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 22 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 2 ∧
      LinearIndependent ℝ KRow ∧ LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates penroseKernelStackedMatrix penroseKernelVH penStkRho
    penStkGamma penStkWA (qA := 168) (by decide) (by ext i j; revert j; fin_cases i <;> decide)
    penStkSigmaK penStkWK (qK := 6) (by decide)
    (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; rcases i with i | i <;> fin_cases i <;> decide) rfl

/-- The gcd-reduced nonnegative Penrose matrix `penroseKernelVHPrime` lies in the right kernel of
`penroseKernelAugMatrix`. -/
theorem penroseKernelAugMatrix_mul_VHPrime_transpose :
    penroseKernelAugMatrix * penroseKernelVHPrime.transpose = 0 := by
  ext i j; revert j; fin_cases i <;> decide

/-- All `V'` and `H'` entries (`4 ≤ j.1`) of `penroseKernelVHPrime` are nonnegative. -/
theorem penroseKernelVHPrime_nonneg :
    ∀ (r : Fin 2) (j : Fin 24), 4 ≤ j.1 → 0 ≤ penroseKernelVHPrime r j := fun r ↦ by
  fin_cases r <;> decide

private lemma penroseStripedSet_inc_stats :
    (penroseStripedSet.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 14 ∧
      Module.finrank ℝ (LinearMap.ker (penroseStripedSet.incidenceLinMap ℝ)) = 6 :=
  rank_and_finrank_ker_incidence_of_equiv penroseStripedSet penroseStripedSet_tiles penroseIncEquiv
    indexedIncidenceIntMatrix_penroseTile_eq penroseKernelIncMatrix_rank_and_ker.1
    penroseKernelIncMatrix_rank_and_ker.2.2.1

private lemma penroseStripedSet_aug_stats :
    (penroseStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 16 ∧
      Module.finrank ℝ
        (LinearMap.ker (penroseStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) =
        8 :=
  rank_and_finrank_ker_augmented_of_equiv penroseStripedSet penroseStripedSet_tiles penroseAugEquiv
    indexedAugmentedIntMatrix_penroseTile_eq penroseKernelAugMatrix_rank_and_ker.1
    penroseKernelAugMatrix_rank_and_ker.2.2.1

/-- The boundary-incidence linear map of `penroseStripedSet` has real nullity `6`. -/
theorem finrank_ker_incidenceLinMap_penroseStripedSet :
    Module.finrank ℝ (LinearMap.ker (penroseStripedSet.incidenceLinMap ℝ)) = 6 :=
  penroseStripedSet_inc_stats.2

/-- The boundary-incidence matrix of `penroseStripedSet` has real rank `14`. -/
theorem rank_incidenceIntMatrix_penroseStripedSet :
    (penroseStripedSet.incidenceIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 14 :=
  penroseStripedSet_inc_stats.1

/-- The augmented matrix of `penroseStripedSet` has real rank `16`. -/
theorem rank_augmentedIntMatrix_penroseStripedSet :
    (penroseStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).rank = 16 :=
  penroseStripedSet_aug_stats.1

/-- The augmented matrix of `penroseStripedSet` has real nullity `8`. -/
theorem finrank_ker_augmentedIntMatrix_penroseStripedSet :
    Module.finrank ℝ
      (LinearMap.ker (penroseStripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 8 :=
  penroseStripedSet_aug_stats.2

end Penrose24

end Papers.arxiv_2606_24693
