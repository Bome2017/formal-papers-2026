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

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2606_24693.KernelMethod
public import Papers.arxiv_2606_24693.QuadrilateralCriterion
public import Papers.arxiv_2606_24693.StripeDensity

import Mathlib.Tactic.LinearCombination

/-!
# Kernel Method Proofs for $U_{19}$, $Z_{16}$, and Jeandel–Rao $T_7$

Kernel-method non-periodicity and stripe-density proofs for `arXiv:2606.24693v1`:

1. **19 self-similar tiles ($U_{19}$)** (`{A, B, C, E, G, I} ⊔ {D, F, H, J}`,
   `{K, M, N, P} ⊔ {L, O}`): ranks `14`/`12`, nullities `6`/`4`, duplicate columns `D = F`, `G = I`,
   quadrilaterals `(1, 0), (0, 1), (-1, -1), (-1, 0)` and `(-1, 1), (0, -2), (1, 1), (1, -1)`,
   `HasNoPeriodicTiling`, stripe densities `φ⁻²`, `u19Tile` / `u19StripedSet`.
2. **16 self-similar tiles ($Z_{16}$)** (`{A, B, C, E, I} ⊔ {D, H, J}`, `{K, M, N, P} ⊔ {L, O}`):
   ranks `12`/`10`, nullities `6`/`4`, quadrilaterals `(1, 0), (1, 1), (-2, -1), (-1, 0)` and
   `(-1, -1), (-1, 2), (2, -1), (1, 1)`, `HasNoPeriodicTiling`, stripe densities `φ⁻²`,
   `z16Tile` / `z16StripedSet`, quotient `u19ToZ16Horiz` (`F ↦ D`, `G ↦ I`).
3. **Jeandel–Rao $T_7$** (20 tiles, 13 horizontal, 4 vertical colors): ranks `15`/`13`, nullities
   `6`/`4`, quadrilaterals `(1, 0), (0, 1), (-1, -1), (-1, 0)` and
   `(1, 1), (0, 1), (-1, -2), (-1, -1)`, `HasNoPeriodicTiling`, stripe densities `φ⁻²`,
   `t7Tile` / `t7StripedSet`.

## Main declarations

* Shared: `inv_goldenRatio_sq_eq_two_sub`, `inv_goldenRatio_sq_mem_Icc`,
  `inv_goldenRatio_sq_quad_eq_zero`, `hasStripeDensities_inv_goldenRatio_sq`, `augColEquiv`,
  `zeroKMatrix`, `augKerMatrix`.
* $U_{19}$: `U19Horiz`, `SelfSimilarVert`, `u19AugMatrix`, `u19IncMatrix`, `u19KMatrix`, `u19VH`,
  `u19VHPrime`, `u19VV`, `u19HH`, `u19VVPrime`, `u19HHPrime`, `u19VH_dup_cols`,
  `u19VHPrime_dup_cols`, `u19_matrix_kernel_eqs`, `u19AugMatrix_rank_and_ker`,
  `u19IncMatrix_rank_and_ker`, `u19_stripePartition_and_injective_of_matrix`,
  `determinesQuadWith_of_u19AugMatrix`, `kernel_nonperiodic_and_density_of_u19AugMatrix`,
  `u19Tile`, `u19StripedSet`.
* $Z_{16}$: `Z16Horiz`, `z16AugMatrix`, `z16IncMatrix`, `z16KMatrix`, `z16VH`, `z16VHPrime`,
  `z16VVPrime`, `z16HHPrime`, `z16_matrix_kernel_eqs`, `z16AugMatrix_rank_and_ker`,
  `z16IncMatrix_rank_and_ker`, `z16_stripePartition_and_injective_of_matrix`,
  `determinesQuadWith_of_z16AugMatrix`, `kernel_nonperiodic_and_density_of_z16AugMatrix`, `z16Tile`,
  `z16StripedSet`, `u19ToZ16Horiz`, `u19ToZ16Horiz_preimage_hOnes`, `map_u19ToZ16Horiz_tiles`.
* $T_7$: `T7Horiz`, `T7Vert`, `t7AugMatrix`, `t7IncMatrix`, `t7KMatrix`, `t7VH`, `t7VHPrime`,
  `t7VVPrime`, `t7HHPrime`, `t7_matrix_kernel_eqs`, `t7AugMatrix_rank_and_ker`,
  `t7IncMatrix_rank_and_ker`, `t7_stripePartition_and_injective_of_matrix`,
  `determinesQuadWith_of_t7AugMatrix`, `kernel_nonperiodic_and_density_of_t7AugMatrix`, `t7Tile`,
  `t7StripedSet`.

## Source correspondence

* `main.tex` (lines 2620–2739, 3688–3718):
  , ,
  .
* `SAGEOUTPUTS/kernel_method_self_similar_19.tex`,
  `kernel_method_self_similar_16.tex`, and `kernel_method_jeandel_rao_P3_T7.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Shared golden-ratio density, linear pushforward, and kernel-certificate helpers -/

/-- The squared reciprocal golden ratio equals `2 - Real.goldenRatio`. -/
theorem inv_goldenRatio_sq_eq_two_sub :
    (Real.goldenRatio)⁻¹ ^ 2 = 2 - Real.goldenRatio := by
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]; ring

/-- `(Real.goldenRatio)⁻¹ ^ 2` lies in `[0, 1]`. -/
theorem inv_goldenRatio_sq_mem_Icc : (Real.goldenRatio)⁻¹ ^ 2 ∈ Set.Icc 0 1 := by
  rw [inv_goldenRatio_sq_eq_two_sub]
  exact ⟨by linarith [Real.goldenRatio_lt_two], by linarith [Real.one_lt_goldenRatio]⟩

/-- `(Real.goldenRatio)⁻¹ ^ 2` solves `x ^ 2 - 3 * x + 1 = 0`. -/
theorem inv_goldenRatio_sq_quad_eq_zero :
    ((Real.goldenRatio)⁻¹ ^ 2) ^ 2 - 3 * (Real.goldenRatio)⁻¹ ^ 2 + 1 = 0 := by
  rw [inv_goldenRatio_sq_eq_two_sub]; linear_combination Real.goldenRatio_sq

/-- Shared density uniqueness criterion for striped Wang sets whose determinant conditions reduce
the coordinatewise quadrilateral system to `α ^ 2 - 3 * α + 1 = 0`. -/
theorem hasStripeDensities_inv_goldenRatio_sq {I J : Type*} (S : StripedWangSet I J)
    (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ} (hQ : S.DeterminesQuad A B C D)
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0)
    (hquad : ∀ α : ℝ,
      (A.1 - B.1 - C.1 + D.1) * α ^ 2 + (B.1 + C.1 - 2 * A.1) * α + A.1 = 0 →
      (A.2 - B.2 - C.2 + D.2) * α ^ 2 + (B.2 + C.2 - 2 * A.2) * α + A.2 = 0 →
      α ^ 2 - 3 * α + 1 = 0)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    S.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
      S.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) := by
  refine hasStripeDensities_of_det_conditions_unique S hfin hQ hAD hBC hBD ?_ hw
  intro α hα hq1 hq2
  have hfac : (α - (Real.goldenRatio)⁻¹ ^ 2) * (α + (Real.goldenRatio)⁻¹ ^ 2 - 3) = 0 := by
    linear_combination hquad α hq1 hq2 - inv_goldenRatio_sq_quad_eq_zero
  have hneg : α + (Real.goldenRatio)⁻¹ ^ 2 - 3 < 0 := by
    linarith [hα.2, inv_goldenRatio_sq_mem_Icc.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hneg.ne)

private lemma not_isSquare_five_int : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r (-3) with h | h; · nlinarith
  rcases le_or_gt r 2 with h2 | h2; · interval_cases r <;> norm_num at hr
  nlinarith

private lemma determinesQuad_linear_image {I J : Type*} {S : StripedWangSet I J}
    {A B C D : ℝ × ℝ} (hQ : S.DeterminesQuad A B C D) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    S.DeterminesQuad
      (a₁₁ * A.1 + a₁₂ * A.2, a₂₁ * A.1 + a₂₂ * A.2)
      (a₁₁ * B.1 + a₁₂ * B.2, a₂₁ * B.1 + a₂₂ * B.2)
      (a₁₁ * C.1 + a₁₂ * C.2, a₂₁ * C.1 + a₂₂ * C.2)
      (a₁₁ * D.1 + a₁₂ * D.2, a₂₁ * D.1 + a₂₂ * D.2) := by
  rcases S.determinesQuad_iff.mp hQ with ⟨vv, hh, hd⟩
  let L : ℝ × ℝ →+ ℝ × ℝ :=
    { toFun := fun p ↦ (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2)
      map_zero' := by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp <;> ring }
  refine ⟨fun i ↦ L (vv i), fun j ↦ L (hh j), fun s t ht ↦ ?_⟩
  have hL : L (vv t.east + hh t.north - vv t.west - hh t.south) =
      L (vv t.east) + L (hh t.north) - L (vv t.west) - L (hh t.south) := by
    simp only [map_sub, map_add]
  rw [← hL, hd s t ht]; cases s <;> rfl

/-- Canonical column equivalence `Fin 4 ⊕ (I ⊕ J) ≃ Fin (4 + nE)` induced by
`eE : I ⊕ J ≃ Fin nE`. -/
def augColEquiv {I J : Type*} {nE : ℕ} (eE : I ⊕ J ≃ Fin nE) :
    Fin 4 ⊕ (I ⊕ J) ≃ Fin (4 + nE) :=
  ((Equiv.refl (Fin 4)).sumCongr eE).trans finSumFinEquiv

@[simp] theorem augColEquiv_inl {I J : Type*} {nE : ℕ} (eE : I ⊕ J ≃ Fin nE) (c : Fin 4) :
    augColEquiv eE (Sum.inl c) = Fin.castAdd nE c := rfl
@[simp] theorem augColEquiv_inr {I J : Type*} {nE : ℕ} (eE : I ⊕ J ≃ Fin nE) (x : I ⊕ J) :
    augColEquiv eE (Sum.inr x) = Fin.natAdd 4 (eE x) := rfl

/-- Prepends four zero columns to a `4 × n` incidence-kernel basis matrix `K`, forming `(0 | K)`. -/
def zeroKMatrix {n : ℕ} (K : Matrix (Fin 4) (Fin n) ℤ) : Matrix (Fin 4) (Fin (4 + n)) ℤ :=
  Matrix.of fun r c ↦ if hc : c.1 < 4 then 0 else K r ⟨c.1 - 4, by omega⟩

/-- Stacks `(0 | K)` above a `2 × (4 + n)` kernel matrix `(ABCD | V' | H')` to form a `6 × (4 + n)`
basis for the right kernel of `(-S | ℳ)`. -/
def augKerMatrix {n : ℕ} (K : Matrix (Fin 4) (Fin n) ℤ)
    (VH : Matrix (Fin 2) (Fin (4 + n)) ℤ) : Matrix (Fin 6) (Fin (4 + n)) ℤ :=
  Matrix.of fun r c ↦
    if hr : r.1 < 4 then zeroKMatrix K ⟨r.1, hr⟩ c else VH ⟨r.1 - 4, by omega⟩ c

private lemma rank_two_of_det_ne_zero {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℤ)
    (c₀ c₁ : Fin n) (hdet : M 0 c₀ * M 1 c₁ - M 1 c₀ * M 0 c₁ ≠ 0) :
    (M.map (Int.cast : ℤ → ℝ)).rank = 2 := by
  have hdetR : (M 0 c₀ : ℝ) * (M 1 c₁ : ℝ) - (M 1 c₀ : ℝ) * (M 0 c₁ : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  have hli : LinearIndependent ℝ (M.map (Int.cast : ℤ → ℝ)).row := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    have h0 := congrFun ha c₀; have h1 := congrFun ha c₁
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.row_apply, Matrix.map_apply] at h0 h1
    have ha0 : a 0 * ((M 0 c₀ : ℝ) * (M 1 c₁ : ℝ) - (M 1 c₀ : ℝ) * (M 0 c₁ : ℝ)) = 0 := by
      linear_combination (M 1 c₁ : ℝ) * h0 - (M 1 c₀ : ℝ) * h1
    have ha1 : a 1 * ((M 0 c₀ : ℝ) * (M 1 c₁ : ℝ) - (M 1 c₀ : ℝ) * (M 0 c₁ : ℝ)) = 0 := by
      linear_combination -(M 0 c₁ : ℝ) * h0 + (M 0 c₀ : ℝ) * h1
    fin_cases j <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hdetR
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]

private lemma matrix_kernel_eqs_of_checks {m nE : ℕ}
    (A : Matrix (Fin m) (Fin (4 + nE)) ℤ) (K : Matrix (Fin 4) (Fin nE) ℤ)
    (VH VH' : Matrix (Fin 2) (Fin (4 + nE)) ℤ)
    (h1 : A * VH.transpose = 0) (h2 : A * VH'.transpose = 0)
    (h3 : A.submatrix id (Fin.natAdd 4) * K.transpose = 0)
    (h4 : zeroKMatrix K * VH.transpose = 0)
    (h5 : VH.submatrix id (Fin.castAdd nE) 0 0 * VH.submatrix id (Fin.castAdd nE) 1 1 -
      VH.submatrix id (Fin.castAdd nE) 1 0 * VH.submatrix id (Fin.castAdd nE) 0 1 ≠ 0)
    (h6 : VH'.submatrix id (Fin.castAdd nE) 0 0 * VH'.submatrix id (Fin.castAdd nE) 1 1 -
      VH'.submatrix id (Fin.castAdd nE) 1 0 * VH'.submatrix id (Fin.castAdd nE) 0 1 ≠ 0) :
    A * VH.transpose = 0 ∧ A * VH'.transpose = 0 ∧
      A.submatrix id (Fin.natAdd 4) * K.transpose = 0 ∧
      zeroKMatrix K * VH.transpose = 0 ∧
      ((VH.submatrix id (Fin.castAdd nE)).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      ((VH'.submatrix id (Fin.castAdd nE)).map (Int.cast : ℤ → ℝ)).rank = 2 :=
  ⟨h1, h2, h3, h4, rank_two_of_det_ne_zero _ 0 1 h5, rank_two_of_det_ne_zero _ 0 1 h6⟩

private lemma finrank_ker_submatrix_equiv {ι κ κ' : Type*} [Fintype κ] [Fintype κ']
    (B : Matrix ι κ' ℤ) (e : κ ≃ κ') :
    Module.finrank ℝ (LinearMap.ker ((B.submatrix id e).map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (B.map (Int.cast : ℤ → ℝ)).mulVecLin) := by
  classical
  let eVec : (κ' → ℝ) ≃ₗ[ℝ] (κ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  have hmem (w : κ' → ℝ) :
      w ∈ LinearMap.ker (B.map (Int.cast : ℤ → ℝ)).mulVecLin ↔
        eVec w ∈ LinearMap.ker ((B.submatrix id e).map (Int.cast : ℤ → ℝ)).mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
    refine forall_congr' fun r ↦ ?_
    have hsum : ((B.submatrix id e).map (Int.cast : ℤ → ℝ)).mulVec (eVec w) r =
        (B.map (Int.cast : ℤ → ℝ)).mulVec w r := by
      simp only [Matrix.mulVec, dotProduct]; exact Fintype.sum_equiv e _ _ fun c ↦ by simp [eVec]
    rw [hsum]
  have hmap : (LinearMap.ker (B.map (Int.cast : ℤ → ℝ)).mulVecLin).map eVec.toLinearMap =
      LinearMap.ker ((B.submatrix id e).map (Int.cast : ℤ → ℝ)).mulVecLin := by
    ext v; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ hvw ▸ (hmem w).mp hw,
      fun hv ↦ ⟨eVec.symm v, (hmem (eVec.symm v)).mpr (by simpa using hv), by simp⟩⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective eVec.toLinearMap eVec.injective _).finrank_eq.symm

private lemma augMatrix_eq_submatrix {I J : Type*} {m nE : ℕ}
    (S : StripedWangSet I J) (τ : Fin m → WangTile I J) (eE : I ⊕ J ≃ Fin nE)
    (A0 : Matrix (Fin m) (Fin (4 + nE)) ℤ)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id (augColEquiv eE).symm = A0) :
    S.indexedAugmentedIntMatrix τ = A0.submatrix id (augColEquiv eE) := by
  rw [← hmat, Matrix.submatrix_submatrix, Function.id_comp]; ext r c; simp

private lemma incMatrix_eq_submatrix {I J : Type*} {m nE : ℕ}
    (S : StripedWangSet I J) (τ : Fin m → WangTile I J) (eE : I ⊕ J ≃ Fin nE)
    (A0 : Matrix (Fin m) (Fin (4 + nE)) ℤ)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id (augColEquiv eE).symm = A0) :
    indexedIncidenceIntMatrix τ = (A0.submatrix id (Fin.natAdd 4)).submatrix id eE := by
  ext k x
  have h := congrFun (congrFun (augMatrix_eq_submatrix S τ eE A0 hmat) k) (Sum.inr x)
  simpa [StripedWangSet.indexedAugmentedIntMatrix_def] using h

private lemma determinesQuadWith_of_augMatrix_eq {I J : Type*} {m nE : ℕ} [Finite I] [Finite J]
    (S : StripedWangSet I J) (τ : Fin m → WangTile I J) (hτ : Set.range τ = S.tiles)
    (eE : I ⊕ J ≃ Fin nE) (A0 : Matrix (Fin m) (Fin (4 + nE)) ℤ)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id (augColEquiv eE).symm = A0)
    (WH0 : Matrix (Fin 2) (Fin (4 + nE)) ℤ) (hprod : A0 * WH0.transpose = 0)
    (vv : I → ℤ × ℤ) (hh : J → ℤ × ℤ) (A B C D : ℤ × ℤ)
    (hWH : (Matrix.fromCols (quadFin4Matrix A B C D)
      (Matrix.fromCols (pairIntMatrix vv) (pairIntMatrix hh))).submatrix
      id (augColEquiv eE).symm = WH0) :
    S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
      (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  cases nonempty_fintype I; cases nonempty_fintype J
  refine S.determinesQuadWith_of_indexed_kernel_maps hτ ?_
  have hA1 := augMatrix_eq_submatrix S τ eE A0 hmat
  have hW1 : Matrix.fromCols (quadFin4Matrix A B C D)
      (Matrix.fromCols (pairIntMatrix vv) (pairIntMatrix hh)) =
      WH0.submatrix id (augColEquiv eE) := by
    rw [← hWH, Matrix.submatrix_submatrix, Function.id_comp]; ext r c; simp
  rw [hA1, hW1, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hprod]; rfl

private lemma indexedAugmentedIntMatrix_submatrix_eq {I J : Type*} {m nE : ℕ}
    [DecidableEq I] [DecidableEq J] (S : StripedWangSet I J) (τ : Fin m → WangTile I J)
    (eE : I ⊕ J ≃ Fin nE) (st : Fin m → StripeType) (hst : ∀ i, S.stripeTypeOf (τ i) = st i) :
    (S.indexedAugmentedIntMatrix τ).submatrix id (augColEquiv eE).symm =
      Matrix.of fun i j ↦ match (augColEquiv eE).symm j with
        | Sum.inl c => -if StripeType.equivFin4 (st i) = c then 1 else 0
        | Sum.inr (Sum.inl x) =>
            (if (τ i).east = x then 1 else 0) - (if (τ i).west = x then 1 else 0)
        | Sum.inr (Sum.inr y) =>
            (if (τ i).north = y then 1 else 0) - (if (τ i).south = y then 1 else 0) := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    StripedWangSet.indexedAugmentedIntMatrix_def]
  rcases (augColEquiv eE).symm j with c | (x | y)
  · simp [StripedWangSet.indexedStripeIntMatrix_apply, hst i]
  · simp
  · simp

private def findRow {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin n → ℤ) : Fin m :=
  ((List.finRange m).find? fun k ↦ (List.finRange n).all fun c ↦ r c == A k c).getD 0

private lemma stripePartition_injective_card_parts_of_augMatrix_eq
    {I J : Type*} {m nE : ℕ} [NeZero m]
    (S : StripedWangSet I J) (τ : Fin m → WangTile I J) (hτ : Set.range τ = S.tiles)
    (eE : I ⊕ J ≃ Fin nE) (A0 : Matrix (Fin m) (Fin (4 + nE)) ℤ)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id (augColEquiv eE).symm = A0)
    (H1 : Set I) (V1 : Set J)
    (hwitH : ∀ i : I, (∃ k : Fin m, A0 k (Fin.natAdd 4 (eE (Sum.inl i))) ≠ 0) ∧
      (∀ k : Fin m, A0 k (Fin.natAdd 4 (eE (Sum.inl i))) ≠ 0 →
        (i ∈ H1 ↔ A0 k (Fin.castAdd nE 1) = -1 ∨ A0 k (Fin.castAdd nE 3) = -1)))
    (hwitV : ∀ j : J, (∃ k : Fin m, A0 k (Fin.natAdd 4 (eE (Sum.inr j))) ≠ 0) ∧
      (∀ k : Fin m, A0 k (Fin.natAdd 4 (eE (Sum.inr j))) ≠ 0 →
        (j ∈ V1 ↔ A0 k (Fin.castAdd nE 2) = -1 ∨ A0 k (Fin.castAdd nE 3) = -1)))
    (hinv : ∀ i : Fin m, findRow A0 (A0 i) = i)
    (hwit : ∀ s : StripeType, ∃ k : Fin m, A0 k (Fin.castAdd nE (StripeType.equivFin4 s)) = -1) :
    S.hOnes = H1 ∧ S.vOnes = V1 ∧ Function.Injective τ ∧ Nat.card ↥S.tiles = m ∧
      (∀ s : StripeType, (S.part s).Nonempty) := by
  classical
  have hneg (k : Fin m) (s : StripeType) :
      A0 k (Fin.castAdd nE (StripeType.equivFin4 s)) = -1 ↔ S.stripeTypeOf (τ k) = s := by
    have h := congrFun (congrFun (augMatrix_eq_submatrix S τ eE A0 hmat) k)
      (Sum.inl (StripeType.equivFin4 s))
    simp only [StripedWangSet.indexedAugmentedIntMatrix_def, Matrix.fromCols_apply_inl,
      Matrix.neg_apply, StripedWangSet.indexedStripeIntMatrix_apply, Matrix.submatrix_apply,
      id_eq, augColEquiv_inl] at h
    rw [← h]; split_ifs with heq
    · exact iff_of_true (by decide) (StripeType.equivFin4.injective heq)
    · exact iff_of_false (by decide) fun hs ↦ heq (congrArg StripeType.equivFin4 hs)
  have hstripe (k : Fin m) :
      ((τ k).east ∈ S.hOnes ↔ A0 k (Fin.castAdd nE 1) = -1 ∨ A0 k (Fin.castAdd nE 3) = -1) ∧
      ((τ k).north ∈ S.vOnes ↔ A0 k (Fin.castAdd nE 2) = -1 ∨ A0 k (Fin.castAdd nE 3) = -1) := by
    have h1 := hneg k .boxminus; have h2 := hneg k .boxbar; have h3 := hneg k .boxplus
    simp only [StripeType.equivFin4_boxminus, StripeType.equivFin4_boxbar,
      StripeType.equivFin4_boxplus] at h1 h2 h3
    rw [h1, h2, h3, S.stripeTypeOf_def]
    by_cases he : (τ k).east ∈ S.hOnes <;> by_cases hn : (τ k).north ∈ S.vOnes <;> simp [he, hn]
  have hpart : S.hOnes = H1 ∧ S.vOnes = V1 := by
    refine ⟨Set.ext fun i ↦ ?_, Set.ext fun j ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (hwitH i).1
      have hmem : (τ k).east = i ∨ (τ k).west = i := by
        have h := congrFun (congrFun (incMatrix_eq_submatrix S τ eE A0 hmat) k) (Sum.inl i)
        simp only [Matrix.submatrix_apply, id_eq, indexedIncidenceIntMatrix_inl] at h
        by_cases he : (τ k).east = i <;> by_cases hw : (τ k).west = i <;> simp_all
      have heq : i ∈ S.hOnes ↔ (τ k).east ∈ S.hOnes := hmem.elim (fun h ↦ h ▸ Iff.rfl)
        (fun h ↦ h ▸ (S.east_mem_hOnes_iff_west_mem_hOnes (hτ ▸ ⟨k, rfl⟩)).symm)
      exact heq.trans ((hstripe k).1.trans ((hwitH i).2 k hk).symm)
    · obtain ⟨k, hk⟩ := (hwitV j).1
      have hmem : (τ k).north = j ∨ (τ k).south = j := by
        have h := congrFun (congrFun (incMatrix_eq_submatrix S τ eE A0 hmat) k) (Sum.inr j)
        simp only [Matrix.submatrix_apply, id_eq, indexedIncidenceIntMatrix_inr] at h
        by_cases hn : (τ k).north = j <;> by_cases hs : (τ k).south = j <;> simp_all
      have heq : j ∈ S.vOnes ↔ (τ k).north ∈ S.vOnes := hmem.elim (fun h ↦ h ▸ Iff.rfl)
        (fun h ↦ h ▸ (S.north_mem_vOnes_iff_south_mem_vOnes (hτ ▸ ⟨k, rfl⟩)).symm)
      exact heq.trans ((hstripe k).2.trans ((hwitV j).2 k hk).symm)
  have hinj : Function.Injective τ := by
    intro i j hij
    have hrow : A0 i = A0 j := by
      ext c; rw [← congrFun (congrFun hmat i) c, ← congrFun (congrFun hmat j) c]
      simp only [Matrix.submatrix_apply, id_eq, StripedWangSet.indexedAugmentedIntMatrix_def]
      rcases (augColEquiv eE).symm c with s | (a | b) <;>
        simp [StripedWangSet.indexedStripeIntMatrix_apply, hij]
    rw [← hinv i, ← hinv j, hrow]
  refine ⟨hpart.1, hpart.2, hinj,
    by rw [← hτ]; exact (Nat.card_congr (Equiv.ofInjective τ hinj).symm).trans (Nat.card_fin m),
    fun s ↦ ?_⟩
  obtain ⟨k, hk⟩ := hwit s
  exact ⟨τ k, (S.mem_part_iff_stripeTypeOf (hτ ▸ ⟨k, rfl⟩) s).mpr ((hneg k s).mp hk)⟩

private lemma kernel_nonperiodic_and_density_of_augMatrix_eq {I J : Type*} {m nE : ℕ}
    [Fintype I] [Fintype J] (S : StripedWangSet I J) (τ : Fin m → WangTile I J)
    (hτ : Set.range τ = S.tiles) (eE : I ⊕ J ≃ Fin nE) (A0 : Matrix (Fin m) (Fin (4 + nE)) ℤ)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id (augColEquiv eE).symm = A0)
    (hinc : Module.finrank ℝ
      (LinearMap.ker ((A0.submatrix id (Fin.natAdd 4)).map (Int.cast : ℤ → ℝ)).mulVecLin) = 4)
    (haug : Module.finrank ℝ (LinearMap.ker (A0.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6)
    {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0)
    (hdisc : (B.1 + C.1) ^ 2 - 4 * A.1 * D.1 = 5)
    (hquad : ∀ α : ℝ,
      ((intPoint A).1 - (intPoint B).1 - (intPoint C).1 + (intPoint D).1) * α ^ 2 +
        ((intPoint B).1 + (intPoint C).1 - 2 * (intPoint A).1) * α + (intPoint A).1 = 0 →
      ((intPoint A).2 - (intPoint B).2 - (intPoint C).2 + (intPoint D).2) * α ^ 2 +
        ((intPoint B).2 + (intPoint C).2 - 2 * (intPoint A).2) * α + (intPoint A).2 = 0 →
      α ^ 2 - 3 * α + 1 = 0) :
    Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling S.tiles ∧
    (∀ w : ℤ × ℤ → WangTile I J, IsWangTiling S.tiles w →
      S.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        S.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) := by
  have h1 : Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) = 4 := by
    rw [S.finrank_ker_incidenceLinMap_eq_indexed hτ, incMatrix_eq_submatrix S τ eE A0 hmat,
      finrank_ker_submatrix_equiv, hinc]
  have h2 : Module.finrank ℝ
      (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 := by
    rw [S.finrank_ker_augmentedIntMatrix_eq_indexed hτ, augMatrix_eq_submatrix S τ eE A0 hmat,
      finrank_ker_submatrix_equiv, haug]
  exact ⟨h1, h2, hasNoPeriodicTiling_of_determinesQuad_finite S hQ hAD hBC hBD
    (Or.inl ⟨by rw [hdisc]; norm_num, by rw [hdisc]; exact not_isSquare_five_int⟩),
    fun w hw ↦ hasStripeDensities_inv_goldenRatio_sq S S.tiles.toFinite hQ
      (by simp only [det2_intPoint]; exact_mod_cast hAD)
      (by simp only [det2_intPoint]; exact_mod_cast hBC)
      (by simp only [det2_intPoint]; exact_mod_cast hBD) hquad hw⟩

/-! ### The 19 self-similar Wang tiles (U₁₉) -/

/-- The 10 horizontal (East/West) edge colors of the 19-tile self-similar Wang set, partitioned
into unstriped `{A, B, C, E, G, I}` and striped `{D, F, H, J}`. -/
inductive U19Horiz | A | B | C | D | E | F | G | H | I | J
  deriving DecidableEq, Repr, Inhabited

namespace U19Horiz
/-- Canonical column order `A, B, C, E, G, I | D, F, H, J` on `U19Horiz`. -/
def kernelOrderEquiv : U19Horiz ≃ Fin 10 where
  toFun
    | .A => 0 | .B => 1 | .C => 2 | .E => 3 | .G => 4
    | .I => 5 | .D => 6 | .F => 7 | .H => 8 | .J => 9
  invFun
    | ⟨0, _⟩ => .A | ⟨1, _⟩ => .B | ⟨2, _⟩ => .C | ⟨3, _⟩ => .E | ⟨4, _⟩ => .G
    | ⟨5, _⟩ => .I | ⟨6, _⟩ => .D | ⟨7, _⟩ => .F | ⟨8, _⟩ => .H | ⟨9, _⟩ => .J
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Canonical `Fintype` instance on `U19Horiz`. -/
instance instFintype : Fintype U19Horiz := Fintype.ofEquiv (Fin 10) kernelOrderEquiv.symm
@[simp] theorem card : Fintype.card U19Horiz = 10 :=
  (Fintype.card_congr kernelOrderEquiv).trans (Fintype.card_fin 10)
end U19Horiz

/-- The 6 vertical (North/South) edge colors shared by the 19-tile and 16-tile self-similar Wang
sets, partitioned into unstriped `{K, M, N, P}` and striped `{L, O}`. -/
inductive SelfSimilarVert | K | L | M | N | O | P
  deriving DecidableEq, Repr, Inhabited

namespace SelfSimilarVert
/-- Canonical column order `K, M, N, P | L, O` on `SelfSimilarVert`. -/
def kernelOrderEquiv : SelfSimilarVert ≃ Fin 6 where
  toFun | .K => 0 | .M => 1 | .N => 2 | .P => 3 | .L => 4 | .O => 5
  invFun | ⟨0, _⟩ => .K | ⟨1, _⟩ => .M | ⟨2, _⟩ => .N | ⟨3, _⟩ => .P | ⟨4, _⟩ => .L | ⟨5, _⟩ => .O
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Canonical `Fintype` instance on `SelfSimilarVert`. -/
instance instFintype : Fintype SelfSimilarVert := Fintype.ofEquiv (Fin 6) kernelOrderEquiv.symm
@[simp] theorem card : Fintype.card SelfSimilarVert = 6 :=
  (Fintype.card_congr kernelOrderEquiv).trans (Fintype.card_fin 6)
end SelfSimilarVert

/-- Canonical edge-column ordering on `U19Horiz ⊕ SelfSimilarVert`. -/
def u19EdgeEquiv : U19Horiz ⊕ SelfSimilarVert ≃ Fin 16 :=
  (U19Horiz.kernelOrderEquiv.sumCongr SelfSimilarVert.kernelOrderEquiv).trans finSumFinEquiv
/-- Canonical augmented-matrix column ordering on `Fin 4 ⊕ (U19Horiz ⊕ SelfSimilarVert)`. -/
def u19AugEquiv : Fin 4 ⊕ (U19Horiz ⊕ SelfSimilarVert) ≃ Fin 20 := augColEquiv u19EdgeEquiv

/-- Compiled `19 × 20` augmented matrix `(-S | ℳ)` for the 19-tile self-similar Wang set. -/
def u19AugMatrix : Matrix (Fin 19) (Fin 20) ℤ := Matrix.of ![
  ![0,0,0,-1,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0], ![0,0,0,-1,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,-1,1],
  ![0,-1,0,0,0,0,0,0,0,0,0,-1,0,1,0,1,0,-1,0,0], ![0,-1,0,0,0,0,0,0,0,0,1,-1,0,0,-1,1,0,0,0,0],
  ![0,-1,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0], ![0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],
  ![0,-1,0,0,0,0,0,0,0,0,0,-1,1,0,1,0,0,-1,0,0], ![0,-1,0,0,0,0,0,0,0,0,-1,0,1,0,1,0,0,-1,0,0],
  ![0,0,-1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0], ![0,0,-1,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,1,-1],
  ![0,0,-1,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0], ![0,0,-1,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,1,-1],
  ![-1,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0], ![-1,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0],
  ![-1,0,0,0,0,0,0,0,-1,1,0,0,0,0,-1,0,0,1,0,0], ![-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0],
  ![-1,0,0,0,0,-1,0,0,0,1,0,0,0,0,1,-1,0,0,0,0], ![-1,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  ![-1,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,0,1,-1,0,0]]
/-- Compiled `19 × 16` edge-incidence matrix `ℳ` for the 19-tile self-similar Wang set. -/
def u19IncMatrix : Matrix (Fin 19) (Fin 16) ℤ := u19AugMatrix.submatrix id (Fin.natAdd 4)
/-- Four partition-indicator rows `K` generating the right kernel of `u19IncMatrix`. -/
def u19KMatrix : Matrix (Fin 4) (Fin 16) ℤ := Matrix.of ![
  ![1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0], ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1]]
/-- Compiled `2 × 20` right-kernel matrix `(ABCD | V | H)` for `u19AugMatrix`. -/
def u19VH : Matrix (Fin 2) (Fin 20) ℤ := Matrix.of ![
  ![2, 0, -2, -2, -2, -2, 2, 2, 0, 0, -1, -1, 1, 1, -1, -1, 1, 1, 0, 0],
  ![0, 4, -4, 0, 0, -4, 4, 0, 0, 0, -1, -1, 3, -1, 0, 4, -4, 0, -2, 2]]
/-- Nonnegative gcd-reduced `2 × 20` right-kernel matrix `(ABCD | V' | H')` for `u19AugMatrix`. -/
def u19VHPrime : Matrix (Fin 2) (Fin 20) ℤ := Matrix.of ![
  ![1, 0, -1, -1, 0, 0, 2, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
  ![0, 1, -1, 0, 1, 0, 2, 1, 1, 1, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1]]

/-- Integer East/West vector map `V` from `(ABCD | V | H)` for `U19Horiz`. -/
def u19VV : U19Horiz → ℤ × ℤ
  | .A => (-2, 0) | .B => (-2, -4) | .C => (2, 4) | .E => (2, 0) | .G => (0, 0)
  | .I => (0, 0) | .D => (-1, -1) | .F => (-1, -1) | .H => (1, 3) | .J => (1, -1)
/-- Integer North/South vector map `H` from `(ABCD | V | H)` for `SelfSimilarVert`. -/
def u19HH : SelfSimilarVert → ℤ × ℤ
  | .K => (-1, 0) | .M => (-1, 4) | .N => (1, -4) | .P => (1, 0) | .L => (0, -2) | .O => (0, 2)
/-- Nonnegative integer East/West vector map `V'` from `(ABCD | V' | H')` for `U19Horiz`. -/
def u19VVPrime : U19Horiz → ℤ × ℤ
  | .A => (0, 1) | .B => (0, 0) | .C => (2, 2) | .E => (2, 1) | .G => (1, 1)
  | .I => (1, 1) | .D => (0, 0) | .F => (0, 0) | .H => (1, 1) | .J => (1, 0)
/-- Nonnegative North/South vector map `H'` from `(ABCD | V' | H')` for `SelfSimilarVert`. -/
def u19HHPrime : SelfSimilarVert → ℤ × ℤ
  | .K => (0, 1) | .M => (0, 2) | .N => (1, 0) | .P => (1, 1) | .L => (0, 0) | .O => (0, 1)

/-- Every coordinate of `u19VVPrime` and `u19HHPrime` is nonnegative. -/
theorem u19VVPrime_hhPrime_nonneg :
    (∀ i : U19Horiz, 0 ≤ (u19VVPrime i).1 ∧ 0 ≤ (u19VVPrime i).2) ∧
      (∀ j : SelfSimilarVert, 0 ≤ (u19HHPrime j).1 ∧ 0 ≤ (u19HHPrime j).2) :=
  ⟨fun i ↦ by cases i <;> decide, fun j ↦ by cases j <;> decide⟩

/-- Duplicate columns `D = F` and `G = I` in `u19VH` and `u19VV`. -/
theorem u19VH_dup_cols :
    (fun r : Fin 2 ↦ u19VH r (u19AugEquiv (Sum.inr (Sum.inl .D)))) =
      (fun r : Fin 2 ↦ u19VH r (u19AugEquiv (Sum.inr (Sum.inl .F)))) ∧
    (fun r : Fin 2 ↦ u19VH r (u19AugEquiv (Sum.inr (Sum.inl .G)))) =
      (fun r : Fin 2 ↦ u19VH r (u19AugEquiv (Sum.inr (Sum.inl .I)))) ∧
    u19VV .D = u19VV .F ∧ u19VV .G = u19VV .I := by decide

/-- Duplicate columns `D = F` and `G = I` in `u19VHPrime` and `u19VVPrime`. -/
theorem u19VHPrime_dup_cols :
    (fun r : Fin 2 ↦ u19VHPrime r (u19AugEquiv (Sum.inr (Sum.inl .D)))) =
      (fun r : Fin 2 ↦ u19VHPrime r (u19AugEquiv (Sum.inr (Sum.inl .F)))) ∧
    (fun r : Fin 2 ↦ u19VHPrime r (u19AugEquiv (Sum.inr (Sum.inl .G)))) =
      (fun r : Fin 2 ↦ u19VHPrime r (u19AugEquiv (Sum.inr (Sum.inl .I)))) ∧
    u19VVPrime .D = u19VVPrime .F ∧ u19VVPrime .G = u19VVPrime .I := by decide

/-- Kernel identities and rank-`2` quadrilateral checks for `u19AugMatrix` and `u19IncMatrix`. -/
theorem u19_matrix_kernel_eqs :
    u19AugMatrix * u19VH.transpose = 0 ∧ u19AugMatrix * u19VHPrime.transpose = 0 ∧
    u19IncMatrix * u19KMatrix.transpose = 0 ∧ zeroKMatrix u19KMatrix * u19VH.transpose = 0 ∧
    ((u19VH.submatrix id (Fin.castAdd 16)).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
    ((u19VHPrime.submatrix id (Fin.castAdd 16)).map (Int.cast : ℤ → ℝ)).rank = 2 :=
  matrix_kernel_eqs_of_checks u19AugMatrix u19KMatrix u19VH u19VHPrime
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    (by decide) (by decide)

private def u19AugWA : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
  ![1,-1,1,0,0,0,-1,0,0,0,0,1,-1,-1], ![1,-1,0,0,-1,0,0,0,0,0,0,0,0,0],
  ![-1,1,-1,0,0,0,1,0,-1,0,0,-2,1,1], ![-2,1,-1,0,1,0,0,0,0,0,0,0,0,0],
  ![-1,1,-1,0,0,0,1,0,-1,0,1,-2,1,1], ![-1,1,-1,0,0,0,1,1,-1,0,0,-2,1,1],
  ![1,-1,1,0,0,0,-1,0,1,-1,0,1,0,-1], ![1,-1,1,0,0,0,-1,0,0,0,0,1,0,-1],
  ![0,0,0,0,0,0,0,0,0,0,0,-1,1,0], ![-1,1,-2,1,0,0,1,0,0,0,0,0,0,0],
  ![-1,1,-1,0,1,0,0,0,0,0,0,0,0,0], ![1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,1,-1,0,0,0,1,0,0,0,0,0,0,0], ![-1,1,0,0,1,-1,0,0,0,0,0,0,0,0]]
private def u19AugWKA : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![
  ![0,0,0,0,1,0], ![-1,0,-1,0,0,1], ![1,0,0,0,0,0], ![0,1,0,0,0,0],
  ![0,0,1,0,0,0], ![0,0,0,1,0,0]]
private def u19IncWM : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of ![
  ![-1,1,0,0,1,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1,0,0,0,0],![-1,1,0,0,1,0,0,0,1,-1,0,1],
  ![0,0,0,0,0,0,0,0,0,0,0,1],![-1,1,0,0,1,0,0,0,1,0,0,1],![1,0,-1,1,-1,0,1,0,0,0,0,0],
  ![1,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0],![1,0,0,0,-1,0,1,0,0,0,0,0],
  ![1,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,-1,0,0,0,0,0,0],![1,-1,0,0,-1,0,0,0,0,0,0,0]]

/-- Over `ℝ`, `u19AugMatrix` has rank `14`, nullity `6`, and kernel spanned by `augKerMatrix`. -/
theorem u19AugMatrix_rank_and_ker :
    let AR := u19AugMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 6 → Fin 20 → ℝ := fun j c ↦ (augKerMatrix u19KMatrix u19VHPrime j c : ℝ)
    AR.rank = 14 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 14 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 6 ∧ LinearIndependent ℝ KRow ∧
      LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates u19AugMatrix (augKerMatrix u19KMatrix u19VHPrime)
    ![0,1,2,3,4,5,6,8,9,10,11,12,13,14] ![0,1,2,3,4,5,6,7,8,10,11,12,14,16] u19AugWA one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) ![0,1,4,10,14,18] u19AugWKA one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    rfl

/-- Over `ℝ`, `u19IncMatrix` has rank `12`, nullity `4`, and kernel spanned by `u19KMatrix`. -/
theorem u19IncMatrix_rank_and_ker :
    let MR := u19IncMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 4 → Fin 16 → ℝ := fun j c ↦ (u19KMatrix j c : ℝ)
    MR.rank = 12 ∧ Module.finrank ℝ (LinearMap.range MR.mulVecLin) = 12 ∧
      Module.finrank ℝ (LinearMap.ker MR.mulVecLin) = 4 ∧ LinearIndependent ℝ KRow ∧
      LinearMap.ker MR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates u19IncMatrix u19KMatrix
    ![0,1,2,3,4,5,6,8,9,10,11,13] ![0,1,2,3,4,6,7,8,10,11,12,14] u19IncWM one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) ![0,6,10,14] (1 : Matrix (Fin 4) (Fin 4) ℤ)
    one_ne_zero (by ext i j; revert j; fin_cases i <;> decide) u19_matrix_kernel_eqs.2.2.1 rfl

/-- Set matching `u19AugMatrix` has `hOnes = {.D, .F, .H, .J}`, `vOnes = {.L, .O}`, card `19`. -/
theorem u19_stripePartition_and_injective_of_matrix
    (S : StripedWangSet U19Horiz SelfSimilarVert)
    {τ : Fin 19 → WangTile U19Horiz SelfSimilarVert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id u19AugEquiv.symm = u19AugMatrix) :
    S.hOnes = {.D, .F, .H, .J} ∧ S.vOnes = {.L, .O} ∧ Function.Injective τ ∧
      Nat.card ↥S.tiles = 19 ∧ (∀ s : StripeType, (S.part s).Nonempty) :=
  stripePartition_injective_card_parts_of_augMatrix_eq S τ hτ u19EdgeEquiv u19AugMatrix hmat
    {.D, .F, .H, .J} {.L, .O} (fun i ↦ by cases i <;> decide) (fun j ↦ by cases j <;> decide)
    (fun i ↦ by fin_cases i <;> rfl) (fun s ↦ by cases s <;> decide)

/-- Set matching `u19AugMatrix` determines `(1,0),(0,1),(-1,-1),(-1,0)` and
`(-1,1),(0,-2),(1,1),(1,-1)`. -/
theorem determinesQuadWith_of_u19AugMatrix
    (S : StripedWangSet U19Horiz SelfSimilarVert)
    {τ : Fin 19 → WangTile U19Horiz SelfSimilarVert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id u19AugEquiv.symm = u19AugMatrix) :
    S.DeterminesQuadWith (intPoint ∘ u19VVPrime) (intPoint ∘ u19HHPrime)
      (1, 0) (0, 1) (-1, -1) (-1, 0) ∧ S.DeterminesQuad (-1, 1) (0, -2) (1, 1) (1, -1) := by
  have hqR : S.DeterminesQuadWith (intPoint ∘ u19VVPrime) (intPoint ∘ u19HHPrime)
      (1, 0) (0, 1) (-1, -1) (-1, 0) := by
    simpa [intPoint_def] using determinesQuadWith_of_augMatrix_eq S τ hτ u19EdgeEquiv u19AugMatrix
      hmat u19VHPrime u19_matrix_kernel_eqs.2.1 u19VVPrime u19HHPrime
      (1, 0) (0, 1) (-1, -1) (-1, 0) (by ext r j; revert j; fin_cases r <;> decide)
  exact ⟨hqR, by convert determinesQuad_linear_image ⟨_, _, hqR⟩ (-1) 0 1 (-2) <;> norm_num⟩

/-- Any set matching `u19AugMatrix` has nullities `4`/`6`, is aperiodic, with densities `φ⁻²`. -/
theorem kernel_nonperiodic_and_density_of_u19AugMatrix
    (S : StripedWangSet U19Horiz SelfSimilarVert)
    {τ : Fin 19 → WangTile U19Horiz SelfSimilarVert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id u19AugEquiv.symm = u19AugMatrix) :
    Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling S.tiles ∧
    (∀ w : ℤ × ℤ → WangTile U19Horiz SelfSimilarVert, IsWangTiling S.tiles w →
      S.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        S.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) :=
  kernel_nonperiodic_and_density_of_augMatrix_eq S τ hτ u19EdgeEquiv u19AugMatrix hmat
    u19IncMatrix_rank_and_ker.2.2.1 u19AugMatrix_rank_and_ker.2.2.1
    (A := (1, 0)) (B := (0, 1)) (C := (-1, -1)) (D := (-1, 0))
    (by simpa [intPoint_def] using ⟨_, _, (determinesQuadWith_of_u19AugMatrix S hτ hmat).1⟩)
    (by decide) (by decide) (by decide) (by decide)
    (fun α hq1 _ ↦ by simp only [intPoint_def] at hq1; linear_combination hq1)

/-- Concrete 19-tile realization `τ₀..τ₁₈` of `U₁₉`, compatible with `z16Tile` (`F↦D`, `G↦I`). -/
def u19Tile : Fin 19 → WangTile U19Horiz SelfSimilarVert
  | ⟨0,_⟩ => ⟨.F,.L,.J,.L⟩ | ⟨1,_⟩ => ⟨.F,.O,.H,.L⟩ | ⟨2,_⟩ => ⟨.J,.M,.F,.P⟩
  | ⟨3,_⟩ => ⟨.D,.M,.F,.K⟩ | ⟨4,_⟩ => ⟨.H,.K,.J,.K⟩ | ⟨5,_⟩ => ⟨.D,.P,.D,.N⟩
  | ⟨6,_⟩ => ⟨.H,.K,.F,.P⟩ | ⟨7,_⟩ => ⟨.H,.K,.D,.P⟩ | ⟨8,_⟩ => ⟨.B,.L,.I,.L⟩
  | ⟨9,_⟩ => ⟨.G,.L,.E,.O⟩ | ⟨10,_⟩ => ⟨.G,.L,.C,.L⟩ | ⟨11,_⟩ => ⟨.A,.L,.I,.O⟩
  | ⟨12,_⟩ => ⟨.E,.K,.G,.K⟩ | ⟨13,_⟩ => ⟨.E,.K,.I,.K⟩ | ⟨14,_⟩ => ⟨.I,.P,.G,.K⟩
  | ⟨15,_⟩ => ⟨.I,.P,.I,.K⟩ | ⟨16,_⟩ => ⟨.I,.K,.B,.M⟩ | ⟨17,_⟩ => ⟨.I,.K,.A,.K⟩
  | ⟨18,_⟩ => ⟨.C,.N,.I,.P⟩ | ⟨_ + 19, h⟩ => absurd h (by omega)

/-- Concrete striped Wang set `u19StripedSet` realizing `u19AugMatrix`. -/
def u19StripedSet : StripedWangSet U19Horiz SelfSimilarVert :=
  StripedWangSet.ofSets (Set.range u19Tile) {.D, .F, .H, .J} {.L, .O}
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide) (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)

/-- The reindexed augmented matrix of `u19StripedSet` along `u19Tile` equals `u19AugMatrix`. -/
theorem indexedAugmentedIntMatrix_u19Tile :
    (u19StripedSet.indexedAugmentedIntMatrix u19Tile).submatrix id u19AugEquiv.symm =
      u19AugMatrix := by
  rw [u19AugEquiv, indexedAugmentedIntMatrix_submatrix_eq u19StripedSet u19Tile u19EdgeEquiv
    (fun i ↦ if i.1 < 2 then .boxplus else if i.1 < 8 then .boxminus
      else if i.1 < 12 then .boxbar else .square) (fun i ↦ by
      classical
      rw [u19StripedSet.stripeTypeOf_def]; fin_cases i <;> simp [u19StripedSet, u19Tile])]
  ext i j; revert j; fin_cases i <;> decide

/-- `u19Tile` is injective and `u19StripedSet.tiles` has cardinality `19`. -/
theorem u19Tile_injective_and_card :
    Function.Injective u19Tile ∧ Nat.card ↥u19StripedSet.tiles = 19 :=
  let h := u19_stripePartition_and_injective_of_matrix u19StripedSet rfl
    indexedAugmentedIntMatrix_u19Tile; ⟨h.2.2.1, h.2.2.2.1⟩

/-- Every stripe part `u19StripedSet.part s` is nonempty. -/
theorem nonempty_part_u19StripedSet (s : StripeType) : (u19StripedSet.part s).Nonempty :=
  (u19_stripePartition_and_injective_of_matrix u19StripedSet rfl
    indexedAugmentedIntMatrix_u19Tile).2.2.2.2 s

/-- `u19StripedSet` determines `(1,0),(0,1),(-1,-1),(-1,0)` and `(-1,1),(0,-2),(1,1),(1,-1)`. -/
theorem determinesQuad_u19StripedSet :
    u19StripedSet.DeterminesQuadWith (intPoint ∘ u19VVPrime) (intPoint ∘ u19HHPrime)
      (1, 0) (0, 1) (-1, -1) (-1, 0) ∧
      u19StripedSet.DeterminesQuad (-1, 1) (0, -2) (1, 1) (1, -1) :=
  determinesQuadWith_of_u19AugMatrix u19StripedSet rfl indexedAugmentedIntMatrix_u19Tile

/-- `u19StripedSet` has nullities `4`/`6`, no periodic tiling, and stripe densities `φ⁻²`. -/
theorem u19StripedSet_kernel_nonperiodic_and_density :
    Module.finrank ℝ (LinearMap.ker (u19StripedSet.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ
      (LinearMap.ker (u19StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling u19StripedSet.tiles ∧
    (∀ w : ℤ × ℤ → WangTile U19Horiz SelfSimilarVert, IsWangTiling u19StripedSet.tiles w →
      u19StripedSet.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        u19StripedSet.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) :=
  kernel_nonperiodic_and_density_of_u19AugMatrix u19StripedSet rfl indexedAugmentedIntMatrix_u19Tile

/-! ### The 16 self-similar Wang tiles (Z₁₆) and quotient from U₁₉ -/

/-- The 8 horizontal (East/West) edge colors of the 16-tile self-similar Wang set, partitioned
into unstriped `{A, B, C, E, I}` and striped `{D, H, J}`. -/
inductive Z16Horiz | A | B | C | D | E | H | I | J
  deriving DecidableEq, Repr, Inhabited

namespace Z16Horiz
/-- Canonical column order `A, B, C, E, I | D, H, J` on `Z16Horiz`. -/
def kernelOrderEquiv : Z16Horiz ≃ Fin 8 where
  toFun | .A => 0 | .B => 1 | .C => 2 | .E => 3 | .I => 4 | .D => 5 | .H => 6 | .J => 7
  invFun
    | ⟨0, _⟩ => .A | ⟨1, _⟩ => .B | ⟨2, _⟩ => .C | ⟨3, _⟩ => .E
    | ⟨4, _⟩ => .I | ⟨5, _⟩ => .D | ⟨6, _⟩ => .H | ⟨7, _⟩ => .J
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Canonical `Fintype` instance on `Z16Horiz`. -/
instance instFintype : Fintype Z16Horiz := Fintype.ofEquiv (Fin 8) kernelOrderEquiv.symm
@[simp] theorem card : Fintype.card Z16Horiz = 8 :=
  (Fintype.card_congr kernelOrderEquiv).trans (Fintype.card_fin 8)
end Z16Horiz

/-- Canonical edge-column ordering on `Z16Horiz ⊕ SelfSimilarVert`. -/
def z16EdgeEquiv : Z16Horiz ⊕ SelfSimilarVert ≃ Fin 14 :=
  (Z16Horiz.kernelOrderEquiv.sumCongr SelfSimilarVert.kernelOrderEquiv).trans finSumFinEquiv
/-- Canonical augmented-matrix column ordering on `Fin 4 ⊕ (Z16Horiz ⊕ SelfSimilarVert)`. -/
def z16AugEquiv : Fin 4 ⊕ (Z16Horiz ⊕ SelfSimilarVert) ≃ Fin 18 := augColEquiv z16EdgeEquiv

/-- Compiled `16 × 18` augmented matrix `(-S | ℳ)` for the 16-tile self-similar Wang set. -/
def z16AugMatrix : Matrix (Fin 16) (Fin 18) ℤ := Matrix.of ![
  ![0,0,0,-1,0,0,0,0,0,1,0,-1,0,0,0,0,0,0], ![0,0,0,-1,0,0,0,0,0,1,-1,0,0,0,0,0,-1,1],
  ![0,-1,0,0,0,0,0,0,0,-1,0,1,0,1,0,-1,0,0], ![0,-1,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
  ![0,-1,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0], ![0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],
  ![0,-1,0,0,0,0,0,0,0,-1,1,0,1,0,0,-1,0,0], ![0,0,-1,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0],
  ![0,0,-1,0,0,0,0,-1,1,0,0,0,0,0,0,0,1,-1], ![0,0,-1,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0],
  ![0,0,-1,0,1,0,0,0,-1,0,0,0,0,0,0,0,1,-1], ![-1,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0],
  ![-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0], ![-1,0,0,0,0,-1,0,0,1,0,0,0,1,-1,0,0,0,0],
  ![-1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0], ![-1,0,0,0,0,0,1,0,-1,0,0,0,0,0,1,-1,0,0]]
/-- Compiled `16 × 14` edge-incidence matrix `ℳ` for the 16-tile self-similar Wang set. -/
def z16IncMatrix : Matrix (Fin 16) (Fin 14) ℤ := z16AugMatrix.submatrix id (Fin.natAdd 4)
/-- Four partition-indicator rows `K` generating the right kernel of `z16IncMatrix`. -/
def z16KMatrix : Matrix (Fin 4) (Fin 14) ℤ := Matrix.of ![
  ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]]
/-- Compiled `2 × 18` right-kernel matrix `(ABCD | V | H)` for `z16AugMatrix`. -/
def z16VH : Matrix (Fin 2) (Fin 18) ℤ := Matrix.of ![
  ![2, 2, -4, -2, -2, -4, 4, 2, 0, -2, 2, 0, -1, 1, -1, 1, -1, 1],
  ![0, 6, -6, 0, 0, -6, 6, 0, 0, -2, 4, -2, 0, 6, -6, 0, -3, 3]]
/-- Nonnegative gcd-reduced `2 × 18` right-kernel matrix `(ABCD | V' | H')` for `z16AugMatrix`. -/
def z16VHPrime : Matrix (Fin 2) (Fin 18) ℤ := Matrix.of ![
  ![1, 1, -2, -1, 1, 0, 4, 3, 2, 0, 2, 1, 0, 1, 0, 1, 0, 1],
  ![0, 1, -1, 0, 1, 0, 2, 1, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1]]

/-- Nonnegative integer East/West vector map `V'` from `(ABCD | V' | H')` for `Z16Horiz`. -/
def z16VVPrime : Z16Horiz → ℤ × ℤ
  | .A => (1, 1) | .B => (0, 0) | .C => (4, 2) | .E => (3, 1)
  | .I => (2, 1) | .D => (0, 0) | .H => (2, 1) | .J => (1, 0)
/-- Nonnegative North/South vector map `H'` from `(ABCD | V' | H')` for `SelfSimilarVert`. -/
def z16HHPrime : SelfSimilarVert → ℤ × ℤ
  | .K => (0, 1) | .M => (1, 2) | .N => (0, 0) | .P => (1, 1) | .L => (0, 0) | .O => (1, 1)

/-- Every coordinate of `z16VVPrime` and `z16HHPrime` is nonnegative. -/
theorem z16VVPrime_hhPrime_nonneg :
    (∀ i : Z16Horiz, 0 ≤ (z16VVPrime i).1 ∧ 0 ≤ (z16VVPrime i).2) ∧
      (∀ j : SelfSimilarVert, 0 ≤ (z16HHPrime j).1 ∧ 0 ≤ (z16HHPrime j).2) :=
  ⟨fun i ↦ by cases i <;> decide, fun j ↦ by cases j <;> decide⟩

/-- Kernel identities and rank-`2` quadrilateral checks for `z16AugMatrix` and `z16IncMatrix`. -/
theorem z16_matrix_kernel_eqs :
    z16AugMatrix * z16VH.transpose = 0 ∧ z16AugMatrix * z16VHPrime.transpose = 0 ∧
    z16IncMatrix * z16KMatrix.transpose = 0 ∧ zeroKMatrix z16KMatrix * z16VH.transpose = 0 ∧
    ((z16VH.submatrix id (Fin.castAdd 14)).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
    ((z16VHPrime.submatrix id (Fin.castAdd 14)).map (Int.cast : ℤ → ℝ)).rank = 2 :=
  matrix_kernel_eqs_of_checks z16AugMatrix z16KMatrix z16VH z16VHPrime
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    (by decide) (by decide)

private def z16AugWA : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of ![
  ![1,-1,0,1,-1,0,0,0,0,0,0,-1],![1,-1,0,0,-1,0,0,0,0,0,0,0],![-1,1,0,-1,1,0,0,-1,0,0,-1,1],
  ![-2,1,-1,0,1,0,0,0,0,0,0,0],![-1,1,0,-1,1,0,0,-1,0,1,-1,1],![-1,1,0,-1,1,0,1,-1,0,0,-1,1],
  ![1,-1,0,1,-1,0,0,1,-1,0,1,-1],![1,-1,0,1,-1,0,0,0,0,0,1,-1],![-1,1,-1,0,1,0,0,0,0,0,0,0],
  ![1,-1,0,0,0,0,0,0,0,0,0,0],![-1,1,0,-1,1,0,0,0,0,0,0,0],![-1,1,0,0,1,-1,0,0,0,0,0,0]]
private def z16AugWKA : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![
  ![0,0,1,0,1,-1], ![-1,0,-1,0,0,1], ![1,0,0,0,0,0], ![0,1,0,0,0,0],
  ![0,0,1,0,0,0], ![0,0,0,1,0,0]]
private def z16IncWM : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![-1,1,0,0,1,0,0,0,0,1],![0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,-1,0],
  ![1,-1,0,0,-1,0,0,-1,0,0],![1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0],
  ![1,0,1,-1,0,0,0,0,0,0],![1,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,-1,0,0,0,0],
  ![1,-1,0,0,-1,0,0,0,0,0]]

/-- Over `ℝ`, `z16AugMatrix` has rank `12`, nullity `6`, and kernel spanned by `augKerMatrix`. -/
theorem z16AugMatrix_rank_and_ker :
    let AR := z16AugMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 6 → Fin 18 → ℝ := fun j c ↦ (augKerMatrix z16KMatrix z16VHPrime j c : ℝ)
    AR.rank = 12 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 12 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 6 ∧ LinearIndependent ℝ KRow ∧
      LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates z16AugMatrix (augKerMatrix z16KMatrix z16VHPrime)
    ![0,1,2,3,4,5,7,8,9,10,11,12] ![0,1,2,3,4,5,6,7,9,10,12,14] z16AugWA one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) ![0,1,4,9,12,16] z16AugWKA one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    rfl

/-- Over `ℝ`, `z16IncMatrix` has rank `10`, nullity `4`, and kernel spanned by `z16KMatrix`. -/
theorem z16IncMatrix_rank_and_ker :
    let MR := z16IncMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 4 → Fin 14 → ℝ := fun j c ↦ (z16KMatrix j c : ℝ)
    MR.rank = 10 ∧ Module.finrank ℝ (LinearMap.range MR.mulVecLin) = 10 ∧
      Module.finrank ℝ (LinearMap.ker MR.mulVecLin) = 4 ∧ LinearIndependent ℝ KRow ∧
      LinearMap.ker MR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates z16IncMatrix z16KMatrix
    ![0,1,2,3,4,5,7,8,9,10] ![0,1,2,3,5,6,8,9,10,12] z16IncWM one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) ![0,5,8,12] (1 : Matrix (Fin 4) (Fin 4) ℤ)
    one_ne_zero (by ext i j; revert j; fin_cases i <;> decide) z16_matrix_kernel_eqs.2.2.1 rfl

/-- Set matching `z16AugMatrix` has `hOnes = {.D, .H, .J}`, `vOnes = {.L, .O}`, card `16`. -/
theorem z16_stripePartition_and_injective_of_matrix
    (S : StripedWangSet Z16Horiz SelfSimilarVert)
    {τ : Fin 16 → WangTile Z16Horiz SelfSimilarVert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id z16AugEquiv.symm = z16AugMatrix) :
    S.hOnes = {.D, .H, .J} ∧ S.vOnes = {.L, .O} ∧ Function.Injective τ ∧
      Nat.card ↥S.tiles = 16 ∧ (∀ s : StripeType, (S.part s).Nonempty) :=
  stripePartition_injective_card_parts_of_augMatrix_eq S τ hτ z16EdgeEquiv z16AugMatrix hmat
    {.D, .H, .J} {.L, .O} (fun i ↦ by cases i <;> decide) (fun j ↦ by cases j <;> decide)
    (fun i ↦ by fin_cases i <;> rfl) (fun s ↦ by cases s <;> decide)

/-- Set matching `z16AugMatrix` determines `(1,0),(1,1),(-2,-1),(-1,0)` and
`(-1,-1),(-1,2),(2,-1),(1,1)`. -/
theorem determinesQuadWith_of_z16AugMatrix
    (S : StripedWangSet Z16Horiz SelfSimilarVert)
    {τ : Fin 16 → WangTile Z16Horiz SelfSimilarVert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id z16AugEquiv.symm = z16AugMatrix) :
    S.DeterminesQuadWith (intPoint ∘ z16VVPrime) (intPoint ∘ z16HHPrime)
      (1, 0) (1, 1) (-2, -1) (-1, 0) ∧ S.DeterminesQuad (-1, -1) (-1, 2) (2, -1) (1, 1) := by
  have hqR : S.DeterminesQuadWith (intPoint ∘ z16VVPrime) (intPoint ∘ z16HHPrime)
      (1, 0) (1, 1) (-2, -1) (-1, 0) := by
    simpa [intPoint_def] using determinesQuadWith_of_augMatrix_eq S τ hτ z16EdgeEquiv z16AugMatrix
      hmat z16VHPrime z16_matrix_kernel_eqs.2.1 z16VVPrime z16HHPrime
      (1, 0) (1, 1) (-2, -1) (-1, 0) (by ext r j; revert j; fin_cases r <;> decide)
  exact ⟨hqR, by convert determinesQuad_linear_image ⟨_, _, hqR⟩ (-1) 0 (-1) 3 <;> norm_num⟩

/-- Any set matching `z16AugMatrix` has nullities `4`/`6`, is aperiodic, with densities `φ⁻²`. -/
theorem kernel_nonperiodic_and_density_of_z16AugMatrix
    (S : StripedWangSet Z16Horiz SelfSimilarVert)
    {τ : Fin 16 → WangTile Z16Horiz SelfSimilarVert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id z16AugEquiv.symm = z16AugMatrix) :
    Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling S.tiles ∧
    (∀ w : ℤ × ℤ → WangTile Z16Horiz SelfSimilarVert, IsWangTiling S.tiles w →
      S.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        S.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) :=
  kernel_nonperiodic_and_density_of_augMatrix_eq S τ hτ z16EdgeEquiv z16AugMatrix hmat
    z16IncMatrix_rank_and_ker.2.2.1 z16AugMatrix_rank_and_ker.2.2.1
    (A := (1, 0)) (B := (1, 1)) (C := (-2, -1)) (D := (-1, 0))
    (by simpa [intPoint_def] using ⟨_, _, (determinesQuadWith_of_z16AugMatrix S hτ hmat).1⟩)
    (by decide) (by decide) (by decide) (by decide)
    (fun α hq1 _ ↦ by simp only [intPoint_def] at hq1; linear_combination hq1)

/-- Concrete 16-tile realization `τ₀..τ₁₅` of `Z₁₆`. -/
def z16Tile : Fin 16 → WangTile Z16Horiz SelfSimilarVert
  | ⟨0,_⟩ => ⟨.D,.L,.J,.L⟩ | ⟨1,_⟩ => ⟨.D,.O,.H,.L⟩ | ⟨2,_⟩ => ⟨.J,.M,.D,.P⟩
  | ⟨3,_⟩ => ⟨.D,.M,.D,.K⟩ | ⟨4,_⟩ => ⟨.H,.K,.J,.K⟩ | ⟨5,_⟩ => ⟨.D,.P,.D,.N⟩
  | ⟨6,_⟩ => ⟨.H,.K,.D,.P⟩ | ⟨7,_⟩ => ⟨.B,.L,.I,.L⟩ | ⟨8,_⟩ => ⟨.I,.L,.E,.O⟩
  | ⟨9,_⟩ => ⟨.I,.L,.C,.L⟩ | ⟨10,_⟩ => ⟨.A,.L,.I,.O⟩ | ⟨11,_⟩ => ⟨.E,.K,.I,.K⟩
  | ⟨12,_⟩ => ⟨.I,.P,.I,.K⟩ | ⟨13,_⟩ => ⟨.I,.K,.B,.M⟩ | ⟨14,_⟩ => ⟨.I,.K,.A,.K⟩
  | ⟨15,_⟩ => ⟨.C,.N,.I,.P⟩ | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Concrete striped Wang set `z16StripedSet` realizing `z16AugMatrix`. -/
def z16StripedSet : StripedWangSet Z16Horiz SelfSimilarVert :=
  StripedWangSet.ofSets (Set.range z16Tile) {.D, .H, .J} {.L, .O}
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide) (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)

/-- The reindexed augmented matrix of `z16StripedSet` along `z16Tile` equals `z16AugMatrix`. -/
theorem indexedAugmentedIntMatrix_z16Tile :
    (z16StripedSet.indexedAugmentedIntMatrix z16Tile).submatrix id z16AugEquiv.symm =
      z16AugMatrix := by
  rw [z16AugEquiv, indexedAugmentedIntMatrix_submatrix_eq z16StripedSet z16Tile z16EdgeEquiv
    (fun i ↦ if i.1 < 2 then .boxplus else if i.1 < 7 then .boxminus
      else if i.1 < 11 then .boxbar else .square) (fun i ↦ by
      classical
      rw [z16StripedSet.stripeTypeOf_def]; fin_cases i <;> simp [z16StripedSet, z16Tile])]
  ext i j; revert j; fin_cases i <;> decide

/-- `z16Tile` is injective and `z16StripedSet.tiles` has cardinality `16`. -/
theorem z16Tile_injective_and_card :
    Function.Injective z16Tile ∧ Nat.card ↥z16StripedSet.tiles = 16 :=
  let h := z16_stripePartition_and_injective_of_matrix z16StripedSet rfl
    indexedAugmentedIntMatrix_z16Tile; ⟨h.2.2.1, h.2.2.2.1⟩

/-- Every stripe part `z16StripedSet.part s` is nonempty. -/
theorem nonempty_part_z16StripedSet (s : StripeType) : (z16StripedSet.part s).Nonempty :=
  (z16_stripePartition_and_injective_of_matrix z16StripedSet rfl
    indexedAugmentedIntMatrix_z16Tile).2.2.2.2 s

/-- `z16StripedSet` determines `(1,0),(1,1),(-2,-1),(-1,0)` and `(-1,-1),(-1,2),(2,-1),(1,1)`. -/
theorem determinesQuad_z16StripedSet :
    z16StripedSet.DeterminesQuadWith (intPoint ∘ z16VVPrime) (intPoint ∘ z16HHPrime)
      (1, 0) (1, 1) (-2, -1) (-1, 0) ∧
      z16StripedSet.DeterminesQuad (-1, -1) (-1, 2) (2, -1) (1, 1) :=
  determinesQuadWith_of_z16AugMatrix z16StripedSet rfl indexedAugmentedIntMatrix_z16Tile

/-- `z16StripedSet` has nullities `4`/`6`, no periodic tiling, and stripe densities `φ⁻²`. -/
theorem z16StripedSet_kernel_nonperiodic_and_density :
    Module.finrank ℝ (LinearMap.ker (z16StripedSet.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ
      (LinearMap.ker (z16StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling z16StripedSet.tiles ∧
    (∀ w : ℤ × ℤ → WangTile Z16Horiz SelfSimilarVert, IsWangTiling z16StripedSet.tiles w →
      z16StripedSet.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        z16StripedSet.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) :=
  kernel_nonperiodic_and_density_of_z16AugMatrix z16StripedSet rfl indexedAugmentedIntMatrix_z16Tile

/-- Horizontal label identification `F ↦ D`, `G ↦ I` collapsing `U19Horiz` onto `Z16Horiz`. -/
def u19ToZ16Horiz : U19Horiz → Z16Horiz
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E
  | .F => .D | .G => .I | .H => .H | .I => .I | .J => .J

/-- `u19ToZ16Horiz` preserves horizontal stripe membership (`u19StripedSet` vs `z16StripedSet`). -/
theorem u19ToZ16Horiz_preimage_hOnes :
    u19ToZ16Horiz ⁻¹' z16StripedSet.hOnes = u19StripedSet.hOnes := by
  ext c; cases c <;> simp [u19ToZ16Horiz, z16StripedSet, u19StripedSet]

private def u19ToZ16Idx : Fin 19 → Fin 16 :=
  ![0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11, 11, 12, 12, 13, 14, 15]
private def z16ToU19Idx : Fin 16 → Fin 19 :=
  ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18]

/-- Identifying `F ↦ D` and `G ↦ I` maps `u19StripedSet.tiles` onto `z16StripedSet.tiles`. -/
theorem map_u19ToZ16Horiz_tiles :
    WangTile.map u19ToZ16Horiz id '' u19StripedSet.tiles = z16StripedSet.tiles := by
  have hfwd (i : Fin 19) : (u19Tile i).map u19ToZ16Horiz id = z16Tile (u19ToZ16Idx i) := by
    fin_cases i <;> rfl
  have hbwd (j : Fin 16) : (u19Tile (z16ToU19Idx j)).map u19ToZ16Horiz id = z16Tile j := by
    fin_cases j <;> rfl
  ext t
  simp only [Set.mem_image, u19StripedSet, z16StripedSet, StripedWangSet.ofSets_tiles,
    Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨u19ToZ16Idx i, hi ▸ (hfwd i).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨z16ToU19Idx j, hj ▸ hbwd j⟩⟩

/-! ### The 20-tile Jeandel–Rao Wang set (T₇) -/

/-- The 13 horizontal (East/West) edge colors of the Jeandel–Rao `T₇` Wang tile set, partitioned
into 7 unstriped and 6 striped colors. -/
inductive T7Horiz
  | c203300 | c210300 | c210331 | c211031 | c211131 | c211300 | c213300
  | c20300 | c20331 | c21031 | c21131 | c21300 | c21331
  deriving DecidableEq, Repr, Inhabited

namespace T7Horiz
/-- Canonical column order on `T7Horiz` (`7` unstriped colors followed by `6` striped colors). -/
def kernelOrderEquiv : T7Horiz ≃ Fin 13 where
  toFun
    | .c203300 => 0 | .c210300 => 1 | .c210331 => 2 | .c211031 => 3 | .c211131 => 4
    | .c211300 => 5 | .c213300 => 6 | .c20300 => 7 | .c20331 => 8 | .c21031 => 9
    | .c21131 => 10 | .c21300 => 11 | .c21331 => 12
  invFun
    | ⟨0, _⟩ => .c203300 | ⟨1, _⟩ => .c210300 | ⟨2, _⟩ => .c210331 | ⟨3, _⟩ => .c211031
    | ⟨4, _⟩ => .c211131 | ⟨5, _⟩ => .c211300 | ⟨6, _⟩ => .c213300 | ⟨7, _⟩ => .c20300
    | ⟨8, _⟩ => .c20331 | ⟨9, _⟩ => .c21031 | ⟨10, _⟩ => .c21131 | ⟨11, _⟩ => .c21300
    | ⟨12, _⟩ => .c21331
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Canonical `Fintype` instance on `T7Horiz`. -/
instance instFintype : Fintype T7Horiz := Fintype.ofEquiv (Fin 13) kernelOrderEquiv.symm
@[simp] theorem card : Fintype.card T7Horiz = 13 :=
  (Fintype.card_congr kernelOrderEquiv).trans (Fintype.card_fin 13)
end T7Horiz

/-- The 4 vertical (North/South) edge colors of the Jeandel–Rao `T₇` Wang tile set, partitioned
into unstriped `{c51, c60}` and striped `{c0, c1}`. -/
inductive T7Vert | c51 | c60 | c0 | c1
  deriving DecidableEq, Repr, Inhabited

namespace T7Vert
/-- Canonical column order `51, 60 | 0, 1` on `T7Vert`. -/
def kernelOrderEquiv : T7Vert ≃ Fin 4 where
  toFun | .c51 => 0 | .c60 => 1 | .c0 => 2 | .c1 => 3
  invFun | ⟨0, _⟩ => .c51 | ⟨1, _⟩ => .c60 | ⟨2, _⟩ => .c0 | ⟨3, _⟩ => .c1
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Canonical `Fintype` instance on `T7Vert`. -/
instance instFintype : Fintype T7Vert := Fintype.ofEquiv (Fin 4) kernelOrderEquiv.symm
@[simp] theorem card : Fintype.card T7Vert = 4 :=
  (Fintype.card_congr kernelOrderEquiv).trans (Fintype.card_fin 4)
end T7Vert

/-- Canonical edge-column ordering on `T7Horiz ⊕ T7Vert`. -/
def t7EdgeEquiv : T7Horiz ⊕ T7Vert ≃ Fin 17 :=
  (T7Horiz.kernelOrderEquiv.sumCongr T7Vert.kernelOrderEquiv).trans finSumFinEquiv
/-- Canonical augmented-matrix column ordering on `Fin 4 ⊕ (T7Horiz ⊕ T7Vert)`. -/
def t7AugEquiv : Fin 4 ⊕ (T7Horiz ⊕ T7Vert) ≃ Fin 21 := augColEquiv t7EdgeEquiv

/-- Compiled `20 × 21` augmented matrix `(-S | ℳ)` for the Jeandel–Rao `T₇` Wang tile set. -/
def t7AugMatrix : Matrix (Fin 20) (Fin 21) ℤ := Matrix.of ![
  ![0,0,0,-1,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0],![0,0,0,-1,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0],
  ![0,0,0,-1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,-1,1],![0,0,-1,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  ![0,0,-1,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,-1,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,1,-1],
  ![0,0,-1,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],![0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],
  ![0,-1,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,1,-1,0,0],![0,-1,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0],
  ![0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0],![0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,1,-1,0,0],
  ![0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,1,-1,0,0],![-1,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,-1,1,0,0],
  ![-1,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,-1,1,0,0],![-1,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![-1,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0]]
/-- Compiled `20 × 17` edge-incidence matrix `ℳ` for the Jeandel–Rao `T₇` Wang tile set. -/
def t7IncMatrix : Matrix (Fin 20) (Fin 17) ℤ := t7AugMatrix.submatrix id (Fin.natAdd 4)
/-- Four partition-indicator rows `K` generating the right kernel of `t7IncMatrix`. -/
def t7KMatrix : Matrix (Fin 4) (Fin 17) ℤ := Matrix.of ![
  ![1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,1,1,1,1,1,1,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0], ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1]]
/-- Compiled `2 × 21` right-kernel matrix `(ABCD | V | H)` for `t7AugMatrix`. -/
def t7VH : Matrix (Fin 2) (Fin 21) ℤ := Matrix.of ![
  ![6, 0, -6, -6, -6, 0, 0, 6, 6, 0, -6, -2, -2, 4, 4, -2, -2, -3, 3, 0, 0],
  ![0, 14, -14, 0, -6, -6, -6, -6, 8, 8, 8, -7, -7, -7, 7, 7, 7, 7, -7, -7, 7]]
/-- Nonnegative gcd-reduced `2 × 21` right-kernel matrix `(ABCD | V' | H')` for `t7AugMatrix`. -/
def t7VHPrime : Matrix (Fin 2) (Fin 21) ℤ := Matrix.of ![
  ![1, 0, -1, -1, 0, 1, 1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0],
  ![0, 1, -1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1]]

/-- Nonnegative integer East/West vector map `V'` from `(ABCD | V' | H')` for `T7Horiz`. -/
def t7VVPrime : T7Horiz → ℤ × ℤ
  | .c203300 => (0, 0) | .c210300 => (1, 0) | .c210331 => (1, 0) | .c211031 => (2, 0)
  | .c211131 => (2, 1) | .c211300 => (1, 1) | .c213300 => (0, 1) | .c20300 => (0, 0)
  | .c20331 => (0, 0) | .c21031 => (1, 0) | .c21131 => (1, 1) | .c21300 => (0, 1)
  | .c21331 => (0, 1)
/-- Nonnegative integer North/South vector map `H'` from `(ABCD | V' | H')` for `T7Vert`. -/
def t7HHPrime : T7Vert → ℤ × ℤ
  | .c51 => (0, 1) | .c60 => (1, 0) | .c0 => (0, 0) | .c1 => (0, 1)

/-- Every coordinate of `t7VVPrime` and `t7HHPrime` is nonnegative. -/
theorem t7VVPrime_hhPrime_nonneg :
    (∀ i : T7Horiz, 0 ≤ (t7VVPrime i).1 ∧ 0 ≤ (t7VVPrime i).2) ∧
      (∀ j : T7Vert, 0 ≤ (t7HHPrime j).1 ∧ 0 ≤ (t7HHPrime j).2) :=
  ⟨fun i ↦ by cases i <;> decide, fun j ↦ by cases j <;> decide⟩

/-- Kernel identities and rank-`2` quadrilateral checks for `t7AugMatrix` and `t7IncMatrix`. -/
theorem t7_matrix_kernel_eqs :
    t7AugMatrix * t7VH.transpose = 0 ∧ t7AugMatrix * t7VHPrime.transpose = 0 ∧
    t7IncMatrix * t7KMatrix.transpose = 0 ∧ zeroKMatrix t7KMatrix * t7VH.transpose = 0 ∧
    ((t7VH.submatrix id (Fin.castAdd 17)).map (Int.cast : ℤ → ℝ)).rank = 2 ∧
    ((t7VHPrime.submatrix id (Fin.castAdd 17)).map (Int.cast : ℤ → ℝ)).rank = 2 :=
  matrix_kernel_eqs_of_checks t7AugMatrix t7KMatrix t7VH t7VHPrime
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    (by decide) (by decide)

private def t7AugWA : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![0,0,0,1,-1,0,0,0,0,0,0,0,1,-1,-1], ![0,1,-1,0,0,0,0,-1,0,-1,1,0,0,0,0],
  ![0,0,0,-2,1,0,0,0,0,0,0,0,-2,1,1], ![0,-2,1,0,0,0,0,1,-1,2,-2,0,0,0,0],
  ![0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0], ![0,0,0,1,0,-1,0,0,0,0,0,1,0,-1,0],
  ![0,0,0,1,0,-1,0,0,0,0,0,0,1,-1,0], ![0,0,0,2,-1,-1,0,0,0,0,0,1,2,-2,-1],
  ![0,0,0,3,-2,-1,0,0,0,0,0,0,3,-2,-1], ![0,0,0,2,-1,-1,0,0,0,0,0,0,2,-1,-1],
  ![-1,0,1,0,0,0,0,0,0,1,-1,0,0,0,0], ![-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,1,0,0,0,0,0,-1,1,-1,1,0,0,0,0], ![-1,2,-1,0,0,0,0,-1,1,-2,2,0,0,0,0],
  ![-1,1,0,0,0,0,0,-1,0,0,1,0,0,0,0]]
private def t7AugWKA : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![
  ![0,0,0,0,1,0], ![0,0,-1,0,0,1], ![1,0,0,0,0,0], ![0,1,0,0,0,0],
  ![0,0,1,0,0,0], ![0,0,0,1,0,0]]
private def t7IncWM : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of ![
  ![0,1,-1,0,0,-1,1,-1,0,-1,1,0,0], ![0,-1,0,1,0,-1,0,0,-1,1,-1,1,-1],
  ![0,0,-1,0,0,-1,0,-1,-1,0,0,0,-1], ![0,0,-1,0,0,-1,0,-1,-1,0,0,1,-1],
  ![0,0,-1,0,-1,-1,0,-1,-1,0,0,0,-1], ![0,1,-1,0,0,-1,0,-1,0,-1,1,0,0],
  ![-1,1,0,0,0,0,0,-1,0,0,0,0,0], ![-1,1,0,0,0,0,0,-1,0,-1,1,0,0],
  ![-1,0,0,0,0,0,0,-1,0,0,0,0,0], ![-1,0,0,0,0,0,0,0,0,0,0,0,0],
  ![-1,1,0,0,0,0,0,-1,0,0,1,0,0], ![0,1,0,0,0,0,0,0,1,-1,1,0,0],
  ![0,1,-1,0,0,0,0,-1,0,-1,1,0,0]]

/-- Over `ℝ`, `t7AugMatrix` has rank `15`, nullity `6`, and kernel spanned by `augKerMatrix`. -/
theorem t7AugMatrix_rank_and_ker :
    let AR := t7AugMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 6 → Fin 21 → ℝ := fun j c ↦ (augKerMatrix t7KMatrix t7VHPrime j c : ℝ)
    AR.rank = 15 ∧ Module.finrank ℝ (LinearMap.range AR.mulVecLin) = 15 ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = 6 ∧ LinearIndependent ℝ KRow ∧
      LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates t7AugMatrix (augKerMatrix t7KMatrix t7VHPrime)
    ![0,1,2,3,4,5,6,7,8,9,10,13,14,15,17] ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,15] t7AugWA one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) ![0,1,4,11,17,19] t7AugWKA one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) (by ext i j; revert j; fin_cases i <;> decide)
    rfl

/-- Over `ℝ`, `t7IncMatrix` has rank `13`, nullity `4`, and kernel spanned by `t7KMatrix`. -/
theorem t7IncMatrix_rank_and_ker :
    let MR := t7IncMatrix.map (Int.cast : ℤ → ℝ)
    let KRow : Fin 4 → Fin 17 → ℝ := fun j c ↦ (t7KMatrix j c : ℝ)
    MR.rank = 13 ∧ Module.finrank ℝ (LinearMap.range MR.mulVecLin) = 13 ∧
      Module.finrank ℝ (LinearMap.ker MR.mulVecLin) = 4 ∧ LinearIndependent ℝ KRow ∧
      LinearMap.ker MR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
  rank_and_ker_eq_span_of_int_certificates t7IncMatrix t7KMatrix
    ![0,1,2,3,4,5,6,7,8,9,10,13,15] ![0,1,2,3,4,5,7,8,9,10,11,13,15] t7IncWM one_ne_zero
    (by ext i j; revert j; fin_cases i <;> decide) ![0,7,13,15] (1 : Matrix (Fin 4) (Fin 4) ℤ)
    one_ne_zero (by ext i j; revert j; fin_cases i <;> decide) t7_matrix_kernel_eqs.2.2.1 rfl

/-- Set matching `t7AugMatrix` has 6 striped horizontal colors, `vOnes = {.c0, .c1}`, card `20`. -/
theorem t7_stripePartition_and_injective_of_matrix
    (S : StripedWangSet T7Horiz T7Vert)
    {τ : Fin 20 → WangTile T7Horiz T7Vert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id t7AugEquiv.symm = t7AugMatrix) :
    S.hOnes = {.c20300, .c20331, .c21031, .c21131, .c21300, .c21331} ∧ S.vOnes = {.c0, .c1} ∧
      Function.Injective τ ∧ Nat.card ↥S.tiles = 20 ∧ (∀ s : StripeType, (S.part s).Nonempty) :=
  stripePartition_injective_card_parts_of_augMatrix_eq S τ hτ t7EdgeEquiv t7AugMatrix hmat
    {.c20300, .c20331, .c21031, .c21131, .c21300, .c21331} {.c0, .c1}
    (fun i ↦ by cases i <;> decide) (fun j ↦ by cases j <;> decide)
    (fun i ↦ by fin_cases i <;> rfl) (fun s ↦ by cases s <;> decide)

/-- Set matching `t7AugMatrix` determines `(1,0),(0,1),(-1,-1),(-1,0)` and
`(1,1),(0,1),(-1,-2),(-1,-1)`. -/
theorem determinesQuadWith_of_t7AugMatrix
    (S : StripedWangSet T7Horiz T7Vert)
    {τ : Fin 20 → WangTile T7Horiz T7Vert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id t7AugEquiv.symm = t7AugMatrix) :
    S.DeterminesQuadWith (intPoint ∘ t7VVPrime) (intPoint ∘ t7HHPrime)
      (1, 0) (0, 1) (-1, -1) (-1, 0) ∧ S.DeterminesQuad (1, 1) (0, 1) (-1, -2) (-1, -1) := by
  have hqR : S.DeterminesQuadWith (intPoint ∘ t7VVPrime) (intPoint ∘ t7HHPrime)
      (1, 0) (0, 1) (-1, -1) (-1, 0) := by
    simpa [intPoint_def] using determinesQuadWith_of_augMatrix_eq S τ hτ t7EdgeEquiv t7AugMatrix
      hmat t7VHPrime t7_matrix_kernel_eqs.2.1 t7VVPrime t7HHPrime
      (1, 0) (0, 1) (-1, -1) (-1, 0) (by ext r j; revert j; fin_cases r <;> decide)
  exact ⟨hqR, by convert determinesQuad_linear_image ⟨_, _, hqR⟩ 1 0 1 1 <;> norm_num⟩

/-- Any set matching `t7AugMatrix` has nullities `4`/`6`, is aperiodic, with densities `φ⁻²`. -/
theorem kernel_nonperiodic_and_density_of_t7AugMatrix
    (S : StripedWangSet T7Horiz T7Vert)
    {τ : Fin 20 → WangTile T7Horiz T7Vert} (hτ : Set.range τ = S.tiles)
    (hmat : (S.indexedAugmentedIntMatrix τ).submatrix id t7AugEquiv.symm = t7AugMatrix) :
    Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling S.tiles ∧
    (∀ w : ℤ × ℤ → WangTile T7Horiz T7Vert, IsWangTiling S.tiles w →
      S.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        S.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) :=
  kernel_nonperiodic_and_density_of_augMatrix_eq S τ hτ t7EdgeEquiv t7AugMatrix hmat
    t7IncMatrix_rank_and_ker.2.2.1 t7AugMatrix_rank_and_ker.2.2.1
    (A := (1, 0)) (B := (0, 1)) (C := (-1, -1)) (D := (-1, 0))
    (by simpa [intPoint_def] using ⟨_, _, (determinesQuadWith_of_t7AugMatrix S hτ hmat).1⟩)
    (by decide) (by decide) (by decide) (by decide)
    (fun α hq1 _ ↦ by simp only [intPoint_def] at hq1; linear_combination hq1)

/-- Concrete 20-tile realization `τ₀..τ₁₉` of the Jeandel–Rao `T₇` Wang tile set. -/
def t7Tile : Fin 20 → WangTile T7Horiz T7Vert
  | ⟨0, _⟩ => ⟨.c21331, .c0, .c21131, .c0⟩ | ⟨1, _⟩ => ⟨.c20300, .c0, .c21031, .c0⟩
  | ⟨2, _⟩ => ⟨.c20331, .c1, .c21131, .c0⟩ | ⟨3, _⟩ => ⟨.c210300, .c0, .c211031, .c1⟩
  | ⟨4, _⟩ => ⟨.c210331, .c0, .c211131, .c0⟩ | ⟨5, _⟩ => ⟨.c213300, .c0, .c211300, .c1⟩
  | ⟨6, _⟩ => ⟨.c203300, .c0, .c211300, .c0⟩ | ⟨7, _⟩ => ⟨.c21131, .c51, .c21031, .c51⟩
  | ⟨8, _⟩ => ⟨.c21031, .c51, .c20331, .c60⟩ | ⟨9, _⟩ => ⟨.c21300, .c51, .c20331, .c51⟩
  | ⟨10, _⟩ => ⟨.c21300, .c51, .c20300, .c51⟩ | ⟨11, _⟩ => ⟨.c21131, .c51, .c21331, .c60⟩
  | ⟨12, _⟩ => ⟨.c21131, .c51, .c21300, .c60⟩ | ⟨13, _⟩ => ⟨.c211031, .c51, .c210331, .c51⟩
  | ⟨14, _⟩ => ⟨.c211031, .c51, .c210300, .c51⟩ | ⟨15, _⟩ => ⟨.c211300, .c60, .c210331, .c51⟩
  | ⟨16, _⟩ => ⟨.c211300, .c60, .c210300, .c51⟩ | ⟨17, _⟩ => ⟨.c211131, .c51, .c211300, .c51⟩
  | ⟨18, _⟩ => ⟨.c210300, .c51, .c203300, .c51⟩ | ⟨19, _⟩ => ⟨.c211300, .c51, .c213300, .c51⟩
  | ⟨_ + 20, h⟩ => absurd h (by omega)

/-- Concrete striped Wang set `t7StripedSet` realizing `t7AugMatrix`. -/
def t7StripedSet : StripedWangSet T7Horiz T7Vert :=
  StripedWangSet.ofSets (Set.range t7Tile)
    {.c20300, .c20331, .c21031, .c21131, .c21300, .c21331} {.c0, .c1}
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide) (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)

/-- The reindexed augmented matrix of `t7StripedSet` along `t7Tile` equals `t7AugMatrix`. -/
theorem indexedAugmentedIntMatrix_t7Tile :
    (t7StripedSet.indexedAugmentedIntMatrix t7Tile).submatrix id t7AugEquiv.symm =
      t7AugMatrix := by
  rw [t7AugEquiv, indexedAugmentedIntMatrix_submatrix_eq t7StripedSet t7Tile t7EdgeEquiv
    (fun i ↦ if i.1 < 3 then .boxplus else if i.1 < 7 then .boxbar
      else if i.1 < 13 then .boxminus else .square) (fun i ↦ by
      classical
      rw [t7StripedSet.stripeTypeOf_def]; fin_cases i <;> simp [t7StripedSet, t7Tile])]
  ext i j; revert j; fin_cases i <;> decide

/-- `t7Tile` is injective and `t7StripedSet.tiles` has cardinality `20`. -/
theorem t7Tile_injective_and_card :
    Function.Injective t7Tile ∧ Nat.card ↥t7StripedSet.tiles = 20 :=
  let h := t7_stripePartition_and_injective_of_matrix t7StripedSet rfl
    indexedAugmentedIntMatrix_t7Tile; ⟨h.2.2.1, h.2.2.2.1⟩

/-- Every stripe part `t7StripedSet.part s` is nonempty. -/
theorem nonempty_part_t7StripedSet (s : StripeType) : (t7StripedSet.part s).Nonempty :=
  (t7_stripePartition_and_injective_of_matrix t7StripedSet rfl
    indexedAugmentedIntMatrix_t7Tile).2.2.2.2 s

/-- `t7StripedSet` determines `(1,0),(0,1),(-1,-1),(-1,0)` and `(1,1),(0,1),(-1,-2),(-1,-1)`. -/
theorem determinesQuad_t7StripedSet :
    t7StripedSet.DeterminesQuadWith (intPoint ∘ t7VVPrime) (intPoint ∘ t7HHPrime)
      (1, 0) (0, 1) (-1, -1) (-1, 0) ∧
      t7StripedSet.DeterminesQuad (1, 1) (0, 1) (-1, -2) (-1, -1) :=
  determinesQuadWith_of_t7AugMatrix t7StripedSet rfl indexedAugmentedIntMatrix_t7Tile

/-- `t7StripedSet` has nullities `4`/`6`, no periodic tiling, and stripe densities `φ⁻²`. -/
theorem t7StripedSet_kernel_nonperiodic_and_density :
    Module.finrank ℝ (LinearMap.ker (t7StripedSet.incidenceLinMap ℝ)) = 4 ∧
    Module.finrank ℝ
      (LinearMap.ker (t7StripedSet.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) = 6 ∧
    WangSet.HasNoPeriodicTiling t7StripedSet.tiles ∧
    (∀ w : ℤ × ℤ → WangTile T7Horiz T7Vert, IsWangTiling t7StripedSet.tiles w →
      t7StripedSet.HasVertStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2) ∧
        t7StripedSet.HasHorizStripeDensity w ((Real.goldenRatio)⁻¹ ^ 2)) :=
  kernel_nonperiodic_and_density_of_t7AugMatrix t7StripedSet rfl indexedAugmentedIntMatrix_t7Tile

end Papers.arxiv_2606_24693
