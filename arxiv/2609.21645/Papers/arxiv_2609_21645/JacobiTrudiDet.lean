module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2609_21645.FixedPointTransform
public import TauCeti.Combinatorics.Young.BetaNumbers

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# General Vandermonde and Jacobi--Trudi Determinantal Formula

This module formalizes the general polynomial Vandermonde determinant and the Jacobi--Trudi
determinantal representation of the fixed-point transform $\Phi_\lambda(1 + t)$ from
*Even-Intersecting Families of Permutations* (`arXiv:2609.21645`), together with the beta-number
and expansion-coefficient primitives `rowCount`, `jtBeta`, `jtDelta`, and `jtCoeff`.

## Main declarations

* `Papers.arxiv_2609_21645.det_eval_polynomial_eq_prod_mul_vandermonde`
* `Papers.arxiv_2609_21645.rowCount`, `Papers.arxiv_2609_21645.jtBeta`,
  `Papers.arxiv_2609_21645.jtDelta`, `Papers.arxiv_2609_21645.jtCoeff`
* `Papers.arxiv_2609_21645.fixedPointTransform_eq_det_truncExp`
* `Papers.arxiv_2609_21645.rowLen_int_sub_eq_firstRowLen_sub_jtDelta`

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):

* Lemma `lem:General_Vandermonde` (L587): `det_eval_polynomial_eq_prod_mul_vandermonde`.
* Lemma `lem:Jacobu-Trudi` (L788--860): `fixedPointTransform_eq_det_truncExp`,
  `rowCount`, `jtBeta`, `jtDelta`, `jtCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset TauCeti

/-! ### Section 1: General Polynomial Vandermonde Determinant -/

section GeneralVandermonde

/-- **General Vandermonde Determinant** (`lem:General_Vandermonde`): if each polynomial `P j` has
`natDegree ≤ j` and `j`-th coefficient `a j`, then
`det [P_j(x_i)] = (∏ j, a_j) ∏_{i<j} (x_j - x_i)`. -/
theorem det_eval_polynomial_eq_prod_mul_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (P : Fin n → Polynomial R) (a : Fin n → R)
    (hdeg : ∀ j, (P j).natDegree ≤ j) (hcoeff : ∀ j, (P j).coeff j = a j) :
    (Matrix.of fun i j : Fin n ↦ (P j).eval (x i)).det =
      (∏ j : Fin n, a j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  have hmul := Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x P hdeg
  have htri : (Matrix.of fun i j : Fin n ↦ (P j).coeff i).IsUpperTriangular :=
    Matrix.matrixOfPolynomials_isUpperTriangular P hdeg
  have hdet_tri : (Matrix.of fun i j : Fin n ↦ (P j).coeff i).det = ∏ j : Fin n, a j := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_congr rfl fun j _ ↦ hcoeff j
  rw [hmul, Matrix.det_mul, Matrix.det_vandermonde, hdet_tri, mul_comm]

end GeneralVandermonde

/-! ### Section 2: Beta Numbers, Coefficients, and Determinantal Formula -/

section JacobiTrudiDet

/-- Number of nonzero rows `r = λ.parts.card = (ofPartition λ).colLen 0`. -/
def rowCount {n : ℕ} (μ : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition μ).colLen 0

/-- Definitional unfolding of `rowCount`. -/
theorem rowCount_def {n : ℕ} (μ : n.Partition) :
    rowCount μ = (YoungDiagram.ofPartition μ).colLen 0 := (rfl)

theorem rowCount_eq_card_parts {n : ℕ} (μ : n.Partition) :
    rowCount μ = μ.parts.card := by
  rw [rowCount_def, YoungDiagram.colLen_zero_ofPartition]

theorem rowCount_pos {n : ℕ} (hn : 0 < n) (μ : n.Partition) : 0 < rowCount μ := by
  rw [rowCount_eq_card_parts]
  refine Multiset.card_pos.mpr fun h0 ↦ ?_
  have hs := μ.parts_sum
  rw [h0, Multiset.sum_zero] at hs
  omega

theorem rowLen_pos_of_lt_rowCount {n : ℕ} (μ : n.Partition) {i : ℕ} (hi : i < rowCount μ) :
    0 < (YoungDiagram.ofPartition μ).rowLen i := by
  rw [rowCount_def] at hi
  exact (YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr hi : (i, 0) ∈ YoungDiagram.ofPartition μ))

/-- Beta numbers `l_i := λ_i + r - 1 - i` (0-indexed) for `i : Fin (rowCount μ)`. -/
def jtBeta {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) : ℕ :=
  (YoungDiagram.ofPartition μ).betaNumber (rowCount μ) i

/-- Definitional unfolding of `jtBeta`. -/
theorem jtBeta_def {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    jtBeta μ i = (YoungDiagram.ofPartition μ).betaNumber (rowCount μ) i := (rfl)

theorem jtBeta_eq {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    jtBeta μ i = (YoungDiagram.ofPartition μ).rowLen i + (rowCount μ - 1 - i) := by
  rw [jtBeta_def, YoungDiagram.betaNumber_def]

theorem strictAnti_jtBeta {n : ℕ} (μ : n.Partition) : StrictAnti (jtBeta μ) :=
  YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition μ) (rowCount μ)

theorem jtBeta_pos {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) : 0 < jtBeta μ i := by
  rw [jtBeta_eq]
  have hr := rowLen_pos_of_lt_rowCount μ i.isLt
  omega

theorem jtBeta_zero_eq {n : ℕ} (μ : n.Partition) (h : 0 < rowCount μ) :
    jtBeta μ ⟨0, h⟩ = firstRowLen μ + rowCount μ - 1 := by
  rw [jtBeta_eq, firstRowLen_def]
  change (YoungDiagram.ofPartition μ).rowLen 0 + (rowCount μ - 1 - 0) = _
  omega

/-- Beta-number gaps `δ_i := l_0 - l_i` for `i : Fin (rowCount μ)`. -/
def jtDelta {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) : ℕ :=
  jtBeta μ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - jtBeta μ i

/-- Definitional unfolding of `jtDelta`. -/
theorem jtDelta_def {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    jtDelta μ i = jtBeta μ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - jtBeta μ i := (rfl)

@[simp]
theorem jtDelta_zero {n : ℕ} (μ : n.Partition) (h : 0 < rowCount μ) :
    jtDelta μ ⟨0, h⟩ = 0 := by
  simp [jtDelta_def]

/-- `jtDelta μ` is strictly increasing in the row index `i`. -/
theorem strictMono_jtDelta {n : ℕ} (μ : n.Partition) : StrictMono (jtDelta μ) := by
  intro i j hij
  have h0i : jtBeta μ i ≤ jtBeta μ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
    by_cases hi0 : (i : ℕ) = 0
    · have : i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := Fin.ext hi0
      rw [this]
    · exact (strictAnti_jtBeta μ (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0))).le
  have hji : jtBeta μ j < jtBeta μ i := strictAnti_jtBeta μ hij
  rw [jtDelta_def, jtDelta_def]
  omega

theorem jtDelta_pos_of_pos {n : ℕ} {μ : n.Partition} {i : Fin (rowCount μ)}
    (hi : 0 < (i : ℕ)) : 0 < jtDelta μ i := by
  have h0lt : (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin (rowCount μ)) < i := Fin.mk_lt_mk.mpr hi
  simpa [jtDelta_zero] using strictMono_jtDelta μ h0lt

theorem jtBeta_add_jtDelta {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    jtBeta μ i + jtDelta μ i = jtBeta μ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  have hle : jtBeta μ i ≤ jtBeta μ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
    by_cases hi0 : (i : ℕ) = 0
    · have : i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := Fin.ext hi0
      rw [this]
    · exact (strictAnti_jtBeta μ (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0))).le
  rw [jtDelta_def]
  exact Nat.add_sub_cancel' hle

theorem rowLen_int_sub_eq_firstRowLen_sub_jtDelta {n : ℕ} (μ : n.Partition)
    (i : Fin (rowCount μ)) :
    ((YoungDiagram.ofPartition μ).rowLen (i : ℕ) : ℤ) - (i : ℤ) =
      (firstRowLen μ : ℤ) - (jtDelta μ i : ℤ) := by
  have hpos : 0 < rowCount μ := Nat.zero_lt_of_lt i.isLt
  have hle : jtBeta μ i ≤ jtBeta μ ⟨0, hpos⟩ := by
    rw [← jtBeta_add_jtDelta μ i]
    exact Nat.le_add_right _ _
  have hδ : (jtDelta μ i : ℤ) = (jtBeta μ ⟨0, hpos⟩ : ℤ) - (jtBeta μ i : ℤ) := by
    rw [jtDelta_def, Nat.cast_sub hle]
  have h0 := jtBeta_zero_eq μ hpos
  have hi := jtBeta_eq μ i
  have hir : (i : ℕ) ≤ rowCount μ - 1 := Nat.le_pred_of_lt i.isLt
  have hr1 : 1 ≤ rowCount μ := hpos
  omega

/-- Expansion coefficients `c_i` from `lem:Jacobu-Trudi`. -/
noncomputable def jtCoeff {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) : ℝ :=
  (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
    if p ≠ i ∧ q ≠ i then ((jtBeta μ p : ℝ) - (jtBeta μ q : ℝ)) else 1) /
  (∏ p : Fin (rowCount μ), if p ≠ i then ((jtBeta μ p).factorial : ℝ) else 1)

/-- Definitional unfolding of `jtCoeff`. -/
theorem jtCoeff_def {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    jtCoeff μ i =
      (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
        if p ≠ i ∧ q ≠ i then ((jtBeta μ p : ℝ) - (jtBeta μ q : ℝ)) else 1) /
      (∏ p : Fin (rowCount μ), if p ≠ i then ((jtBeta μ p).factorial : ℝ) else 1) := (rfl)

private noncomputable def thetaHom (t : ℝ) : TauCeti.SymmetricFunction ℝ →ₐ[ℝ] ℝ :=
  (MvPolynomial.aeval fun r : ℕ ↦ truncExp ((r : ℤ) + 1) t).comp
    (TauCeti.SymmetricFunction.hsymmAlgEquiv ℝ).symm.toAlgHom

private theorem thetaHom_of_stableHsymm (t : ℝ) (m : ℕ) :
    thetaHom t (DirectSum.of _ m (stableHsymm ℝ m)) = truncExp (m : ℤ) t := by
  cases m with
  | zero =>
    rw [stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, map_one,
      Nat.cast_zero, truncExp_zero]
  | succ r =>
    simp only [thetaHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X]
    push_cast
    rfl

private noncomputable def stableHsymmInt (m : ℤ) : TauCeti.SymmetricFunction ℝ :=
  if 0 ≤ m then DirectSum.of _ m.toNat (stableHsymm ℝ m.toNat) else 0

private theorem thetaHom_stableHsymmInt (t : ℝ) (m : ℤ) :
    thetaHom t (stableHsymmInt m) = truncExp m t := by
  by_cases hm : 0 ≤ m
  · simp only [stableHsymmInt, ite_eq_left hm, thetaHom_of_stableHsymm]
    rw [Int.toNat_of_nonneg hm]
  · simp only [stableHsymmInt, ite_eq_right hm, map_zero]
    exact (truncExp_of_neg (not_le.mp hm) t).symm

private theorem specialization_stableHsymmInt (d : ℕ) (m : ℤ) :
    TauCeti.SymmetricFunction.specialization ℝ d (stableHsymmInt m) =
      hsymmInt (Fin d) ℝ m := by
  by_cases hm : 0 ≤ m
  · simp only [stableHsymmInt, ite_eq_left hm, TauCeti.SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableHsymm]
    exact (hsymmInt_of_nonneg hm).symm
  · simp only [stableHsymmInt, ite_eq_right hm, map_zero]
    exact (hsymmInt_of_neg (not_le.mp hm)).symm

private theorem of_stableSchur_eq_det_stableHsymmInt {n : ℕ} (μ : n.Partition) :
    (DirectSum.of _ n (stableSchur ℝ μ) : TauCeti.SymmetricFunction ℝ) =
      (Matrix.of fun i j : Fin (rowCount μ) ↦
        stableHsymmInt
          (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [TauCeti.SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableSchur,
    AlgHom.map_det, schurPoly_eq_det_hsymmInt μ (r := rowCount μ) (by rw [rowCount_eq_card_parts])]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    specialization_stableHsymmInt]

private theorem prod_map_ite_one_add {R : Type*} [CommRing R] (t : R) (M : Multiset ℕ) :
    (M.map fun k ↦ if k = 1 then 1 + t else 1).prod = (1 + t) ^ M.count 1 := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a p ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons, ih]
    by_cases ha : a = 1
    · subst ha; simp [pow_add, pow_one]; ring
    · simp [ite_eq_right ha, ite_eq_right (Ne.symm ha)]

private theorem thetaHom_stablePsumPart_of_forall {t : ℝ} {m : ℕ} (ρ : m.Partition)
    (h : ∀ k ∈ ρ.parts, ∀ hk : k ≠ 0,
      thetaHom t (DirectSum.of _ k (stablePsum ℝ hk)) = if k = 1 then 1 + t else 1) :
    thetaHom t (DirectSum.of _ m (stablePsumPartBases ℝ ρ)) = (1 + t) ^ partMultiplicity ρ 1 := by
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases ℝ ρ, map_multiset_prod, Multiset.map_pmap,
    partMultiplicity_eq_count]
  have hpmap : Multiset.pmap
      (fun k hk ↦ thetaHom t (DirectSum.of _ k (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk))))
      ρ.parts (fun _ hk ↦ ρ.parts_pos hk) =
      ρ.parts.map (fun k ↦ if k = 1 then 1 + t else 1) := by
    rw [← Multiset.pmap_eq_map (fun k : ℕ ↦ 0 < k) (fun k ↦ if k = 1 then 1 + t else 1)
      ρ.parts (fun _ hk ↦ ρ.parts_pos hk)]
    exact Multiset.pmap_congr ρ.parts fun k hkmem hk _ ↦
      h k hkmem (Nat.pos_iff_ne_zero.mp hk)
  rw [hpmap, prod_map_ite_one_add]

private theorem thetaHom_of_stablePsum (t : ℝ) :
    ∀ k : ℕ, (hk : k ≠ 0) →
      thetaHom t (DirectSum.of _ k (stablePsum ℝ hk)) = if k = 1 then 1 + t else 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0
    let seq : ℕ → ℝ := fun r ↦ if r = 1 then 1 + t else 1
    let term : (ℕ → ℝ) → ℕ → PowerSeries ℝ := fun g r ↦
      PowerSeries.expand (max r 1) (by omega)
        (PowerSeries.rescale (algebraMap ℚ ℝ (r : ℚ)⁻¹ * g r) (PowerSeries.exp ℝ))
    have hterm_eq : ∀ g : ℕ → ℝ,
        (∏ r ∈ (Finset.Icc 1 m).attach,
          PowerSeries.expand r.1 (by have := (Finset.mem_Icc.mp r.2).1; omega)
            (PowerSeries.rescale (algebraMap ℚ ℝ (r.1 : ℚ)⁻¹ * g r.1) (PowerSeries.exp ℝ))) =
          ∏ r ∈ Finset.Icc 1 m, term g r := fun g ↦ by
      rw [← Finset.prod_attach (Finset.Icc 1 m) (term g)]
      exact Finset.prod_congr rfl fun r _ ↦ by
        simp only [term, max_eq_left (Finset.mem_Icc.mp r.2).1]
    have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hm0⟩
    have hsplit : ∏ r ∈ Finset.Icc 1 m, term seq r =
        PowerSeries.rescale t (PowerSeries.exp ℝ) *
          ∏ r ∈ Finset.Icc 1 m, term (fun _ ↦ 1) r := by
      rw [← Finset.mul_prod_erase (Finset.Icc 1 m) (term seq) h1mem,
        ← Finset.mul_prod_erase (Finset.Icc 1 m) (term (fun _ ↦ 1)) h1mem]
      have hs1 : term seq 1 =
          PowerSeries.rescale t (PowerSeries.exp ℝ) * term (fun _ ↦ 1) 1 := by
        simp only [term, max_self, PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one,
          inv_one, map_one, one_mul, seq, ↓reduceIte]
        rw [add_comm (1 : ℝ) t]
        exact (PowerSeries.exp_mul_exp_eq_exp_add t 1).symm
      have hrest : ∏ r ∈ (Finset.Icc 1 m).erase 1, term seq r =
          ∏ r ∈ (Finset.Icc 1 m).erase 1, term (fun _ ↦ 1) r :=
        Finset.prod_congr rfl fun r hr ↦ by
          simp only [term, seq, ite_eq_right (Finset.mem_erase.mp hr).1]
      rw [hs1, hrest, mul_assoc]
    have hcoeff_ones : ∀ r ≤ m,
        PowerSeries.coeff r (∏ k ∈ Finset.Icc 1 m, term (fun _ ↦ 1) k) = 1 := fun r hr ↦ by
      rw [← hterm_eq (fun _ ↦ 1), trunc_cycleIndex_eq m (fun _ ↦ 1) hr]
      simp only [Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one,
        eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      exact TauCeti.sum_inv_zPart r
    have heq_trunc : truncExp (m : ℤ) t =
        ∑ ρ : m.Partition, (zPart ρ : ℝ)⁻¹ * (1 + t) ^ partMultiplicity ρ 1 := by
      have hlhs : PowerSeries.coeff m (∏ r ∈ Finset.Icc 1 m, term seq r) =
          ∑ ρ : m.Partition, (zPart ρ : ℝ)⁻¹ * (1 + t) ^ partMultiplicity ρ 1 := by
        rw [← hterm_eq seq, trunc_cycleIndex_eq m seq le_rfl]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, partMultiplicity_eq_count,
          ← prod_map_ite_one_add t ρ.parts]
      have hrhs : PowerSeries.coeff m (PowerSeries.rescale t (PowerSeries.exp ℝ) *
            ∏ r ∈ Finset.Icc 1 m, term (fun _ ↦ 1) r) = truncExp (m : ℤ) t := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          truncExp_natCast]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          hcoeff_ones (m - j) (Nat.sub_le m j), mul_one, eq_ratCast, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast, mul_one_div]
      rw [← hrhs, ← hlhs, hsplit]
    have hhsymm : (∑ ρ : m.Partition,
        (zPart ρ : ℝ)⁻¹ * thetaHom t (DirectSum.of _ m (stablePsumPartBases ℝ ρ))) =
        truncExp (m : ℤ) t := by
      have h := congrArg (fun x ↦ thetaHom t (DirectSum.of _ m x))
        (sum_inv_zPart_smul_stablePsumPart ℝ m)
      rw [thetaHom_of_stableHsymm, map_sum, map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [← Rat.cast_smul_eq_qsmul ℝ, DirectSum.of_smul, map_smul, smul_eq_mul,
        Rat.cast_inv, Rat.cast_natCast]
    have hsum_eq := heq_trunc.symm.trans hhsymm.symm
    have hother : ∀ ρ : m.Partition, ρ ≠ Nat.Partition.indiscrete m →
        (zPart ρ : ℝ)⁻¹ * (1 + t) ^ partMultiplicity ρ 1 =
          (zPart ρ : ℝ)⁻¹ * thetaHom t (DirectSum.of _ m (stablePsumPartBases ℝ ρ)) := by
      intro ρ hρne
      congr 1
      symm
      refine thetaHom_stablePsumPart_of_forall ρ fun k hk hk0 ↦ ih k ?_ hk0
      have hkle : k ≤ m := ρ.parts_sum ▸ Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) k hk
      refine lt_of_le_of_ne hkle ?_
      rintro rfl
      apply hρne
      ext1
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hk
      have hsum := ρ.parts_sum
      rw [hs, Multiset.sum_cons] at hsum
      have hs0 : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun y hy ↦ by
        have hypos := ρ.parts_pos (hs ▸ Multiset.mem_cons_of_mem hy)
        have hyle : y ≤ s.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) y hy
        omega
      rw [hs, hs0, Multiset.cons_zero, Nat.Partition.indiscrete_parts hm0]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Nat.Partition.indiscrete m)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Nat.Partition.indiscrete m))]
      at hsum_eq
    have hrest_eq :
        ∑ ρ ∈ Finset.univ.erase (Nat.Partition.indiscrete m),
          (zPart ρ : ℝ)⁻¹ * (1 + t) ^ partMultiplicity ρ 1 =
        ∑ ρ ∈ Finset.univ.erase (Nat.Partition.indiscrete m),
          (zPart ρ : ℝ)⁻¹ * thetaHom t (DirectSum.of _ m (stablePsumPartBases ℝ ρ)) :=
      Finset.sum_congr rfl fun ρ hρ ↦ hother ρ (Finset.mem_erase.mp hρ).1
    rw [hrest_eq] at hsum_eq
    have hzpos : (zPart (Nat.Partition.indiscrete m) : ℝ)⁻¹ ≠ 0 := by
      rw [TauCeti.zPart_indiscrete hm0]; positivity
    have hind := mul_left_cancel₀ hzpos (add_right_cancel hsum_eq)
    rw [stablePsumPart_indiscrete_bases hm0] at hind
    rw [← hind, partMultiplicity_eq_count, Nat.Partition.indiscrete_parts hm0,
      Multiset.count_singleton]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · simp [ite_eq_right hm1, ite_eq_right (Ne.symm hm1)]

private theorem thetaHom_of_stablePsumPart (t : ℝ) {n : ℕ} (ρ : n.Partition) :
    thetaHom t (DirectSum.of _ n (stablePsumPartBases ℝ ρ)) =
      (1 + t) ^ partMultiplicity ρ 1 :=
  thetaHom_stablePsumPart_of_forall ρ fun k _ hk0 ↦ thetaHom_of_stablePsum t k hk0

private theorem of_stableSchur_eq_sum_stablePsumPart {n : ℕ} (μ : n.Partition) :
    (DirectSum.of _ n (stableSchur ℝ μ) : TauCeti.SymmetricFunction ℝ) =
      ∑ ρ : n.Partition,
        ((spechtCharValue μ ρ : ℝ) / (zPart ρ : ℝ)) •
          DirectSum.of _ n (stablePsumPartBases ℝ ρ) := by
  have h1 : ∑ ρ : n.Partition, ((spechtCharValue μ ρ : ℝ) / (zPart ρ : ℝ)) •
        stablePsumPartBases ℝ ρ =
      ∑ ν : n.Partition,
        (((∑ ρ : n.Partition,
          (symmetricCharacterTable n μ ρ *
            symmetricCharacterTable n ν ρ : ℚ) / zPart ρ : ℚ) : ℝ)) •
          stableSchur ℝ ν := by
    simp_rw [stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur, Finset.smul_sum]
    have hcast : ∀ (ρ ν : n.Partition),
        ((spechtCharValue μ ρ : ℝ) / (zPart ρ : ℝ)) •
          (spechtCharValue ν ρ • stableSchur ℝ ν) =
          ((((symmetricCharacterTable n μ ρ *
            symmetricCharacterTable n ν ρ : ℚ) / zPart ρ : ℚ) : ℝ)) •
            stableSchur ℝ ν := fun ρ ν ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ (spechtCharValue ν ρ) (stableSchur ℝ ν), smul_smul,
        symmetricCharacterTable_apply, symmetricCharacterTable_apply]
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast]
      ring_nf
    simp_rw [hcast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    rfl
  have horth : ∀ ν : n.Partition,
      ((∑ ρ : n.Partition,
        (symmetricCharacterTable n μ ρ *
          symmetricCharacterTable n ν ρ : ℚ) / zPart ρ : ℚ) : ℝ) =
        if μ = ν then 1 else 0 := fun ν ↦ by
    rw [TauCeti.sum_symmetricCharacterTable_mul_div_zPart μ ν]
    split_ifs <;> simp
  have hsum_schur :
      ∑ ν : n.Partition,
        (((∑ ρ : n.Partition,
          (symmetricCharacterTable n μ ρ *
            symmetricCharacterTable n ν ρ : ℚ) / zPart ρ : ℚ) : ℝ)) •
          stableSchur ℝ ν = stableSchur ℝ μ := by
    simp_rw [horth]
    rw [Finset.sum_eq_single μ
        (fun ν _ hν ↦ by rw [ite_eq_right hν.symm, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left rfl, one_smul]
  rw [hsum_schur] at h1
  rw [← h1, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [DirectSum.of_smul]

/-- **Jacobi--Trudi determinantal formula for the fixed-point transform** (`lem:Jacobu-Trudi`,
part 1): `Φ_μ(1 + t) = det [E_{μ_i - i + j}(t)]_{0 ≤ i, j < r}`. -/
theorem fixedPointTransform_eq_det_truncExp {n : ℕ} (μ : n.Partition) (t : ℝ) :
    fixedPointTransform μ (1 + t) =
      (Matrix.of fun i j : Fin (rowCount μ) ↦
        truncExp (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) t).det := by
  have htheta := congrArg (thetaHom t) (of_stableSchur_eq_det_stableHsymmInt μ)
  rw [AlgHom.map_det] at htheta
  have hrhs : (thetaHom t).mapMatrix
      (Matrix.of fun i j : Fin (rowCount μ) ↦
        stableHsymmInt (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) =
      Matrix.of fun i j : Fin (rowCount μ) ↦
        truncExp (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) t := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, thetaHom_stableHsymmInt]
  have hlhs : thetaHom t (DirectSum.of _ n (stableSchur ℝ μ)) =
      fixedPointTransform μ (1 + t) := by
    rw [of_stableSchur_eq_sum_stablePsumPart μ, map_sum, fixedPointTransform_def]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [map_smul, smul_eq_mul, thetaHom_of_stablePsumPart]
    ring
  rw [hlhs, hrhs] at htheta
  exact htheta

end JacobiTrudiDet

end Papers.arxiv_2609_21645
