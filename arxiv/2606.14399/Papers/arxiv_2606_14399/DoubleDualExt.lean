module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.Defs
public import Papers.arxiv_2606_14399.DualStructure
public import Papers.arxiv_2606_14399.DoubleDualConj
public import Papers.arxiv_2606_14399.DoubleDualReduce
public import Papers.arxiv_2606_14399.DoubleDual

import Mathlib.Data.Matrix.Mul

/-!
# Double-Dual Duality Representation, $\mathrm{Ext}^1_\tau$, and Cartier--Nishi Sufficiency

This module proves the duality and extension representation theorems for upper-triangular block
dual $t$-modules in `arXiv:2606.14399`:
1. `upperBlockDualTModule_representsDual` and `dualTriangular_dblDual_representsDual`:
   `dblDualFromUpper ψ₁ ψ₂ Δ` represents $\mathrm{Ext}^1_{0,\tau}((\psi_2^\vee, \Delta; 0,
   \psi_1^\vee), C)$ over all extensions $L/K$.
2. `upperBlockExtMatrix`, `extOneFromUpper`, `extOneFromUpper_representsExtOne`, and
   `extOneFromUpper_isShortExact`: explicit extension $t$-module $E$ representing
   $\mathrm{Ext}^1_\tau$ and split Weil--Barsotti sequence
   $0 \to (\Upsilon^\vee)^\vee \to E \to \mathbb{G}_{a,K}^s \to 0$.
3. `cartierNishi_of_inDerIn`: $a_{r_1}{\delta^\vee}^\vee b_{r_2}^{-1}-\delta \in
   \mathrm{Der}_{\mathrm{in}}(\psi_2,\psi_1)$ implies `CartierNishi`.

## Source correspondence

* `DDC.tex:314-323, 528-544`: `upperBlockDualTModule_representsDual`, `upperBlockExtMatrix`,
  `extOneFromUpper_representsExtOne`, `extOneFromUpper_isShortExact`, `cartierNishi_of_inDerIn`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_14399
open Matrix DrinfeldModular TauCeti.OreExtension
universe u v w

private abbrev FSP := FrobeniusSkewPoly
private abbrev bcPoly (F : Type u) (K : Type v) (L : Type w) [Field F] [Fintype F] [CommRing K]
    [Algebra F K] [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :=
  baseChangeAlgHom F K (Algebra.algHom F K L)
private abbrev BC {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]
    {θ : K} {d : ℕ} (Φ : TModule F K θ d) (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] := Φ.baseChange (Algebra.algHom F K L)
private abbrev CL (F : Type u) {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K] (θ : K)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :=
  (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule
section
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K] {θ : K} {d : ℕ}
  (Φ : TModule F K θ d) (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
private abbrev DerZ := derZeroSubmodule (BC Φ L) (CL F θ L)
private abbrev ExtZ := ExtZeroOne (BC Φ L) (CL F θ L)
private abbrev Bid := Biderivation (BC Φ L) (CL F θ L)
private abbrev Ext1 := ExtOne (BC Φ L) (CL F θ L)
end

/-! ### 1. Base-Changed Row Reduction Modulo Dual Drinfeld Modules -/

section RowReduction
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma fsp_ext {R : Type w} [CommRing R] [Algebra F R] {p q : FSP F R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h
private lemma neg_inner_apply {R : Type*} [Ring R] {m : ℕ} (A : Matrix (Fin 1) (Fin m) R)
    (B : Matrix (Fin m) (Fin m) R) (C : Matrix (Fin 1) (Fin 1) R) (j : Fin m) :
    ((-A) * B - C * (-A)) 0 j = -((A * B - C * A) 0 j) := by simp; abel

section
variable (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

private lemma extZ_mk_eq_atX {θ : K} {d : ℕ} {Φ : TModule F K θ d} {δ₁ δ₂ : DerZ Φ L}
    (h : δ₁.1 Polynomial.X = δ₂.1 Polynomial.X) : ExtZeroOne.mk δ₁ = ExtZeroOne.mk δ₂ :=
  congrArg ExtZeroOne.mk (Subtype.ext (Biderivation.ext_atX h))
private lemma extOne_mk_eq_atX {θ : K} {d : ℕ} {Φ : TModule F K θ d} {δ₁ δ₂ : Bid Φ L}
    (h : δ₁ Polynomial.X = δ₂ Polynomial.X) : ExtOne.mk δ₁ = ExtOne.mk δ₂ :=
  congrArg ExtOne.mk (Biderivation.ext_atX h)
private lemma eval_X_pow (n : ℕ) (x : L) :
    evalLinearHom F K L (X ^ n) x = x ^ (Nat.card F ^ n) := by
  induction n with | zero => simp | succ _ ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, evalLinearHom_X, ih, pow_succ, pow_mul]
private lemma cl_mul {θ : K} {m : ℕ} (M : Matrix (Fin 1) (Fin m) (FSP F L)) (k : Fin m) :
    ((CL F θ L).atT * M) 0 k = (C ((Algebra.algHom F K L) θ) + X) * M 0 k := by
  simp [Matrix.mul_apply]
private abbrev bcDr {θ : K} (ψ : DrinfeldModule F K θ) :
    DrinfeldModule F L ((Algebra.algHom F K L) θ) :=
  ψ.baseChange (Algebra.algHom F K L) (by rw [natDegree_baseChangeAlgHom]; exact ψ.pos_rank)
private lemma bcDr_rank {θ : K} (ψ : DrinfeldModule F K θ) : (bcDr L ψ).rank = ψ.rank := by
  rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
    ← DrinfeldModule.rank_def]
private lemma bcDr_rank_sub {θ : K} (ψ : DrinfeldModule F K θ) :
    (bcDr L ψ).rank - 1 = ψ.rank - 1 := congrArg (· - 1) (bcDr_rank L ψ)
private def rowSymb {θ : K} (ψ : DrinfeldModule F K θ)
    (r : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L)) :
    Fin ((bcDr L ψ).rank - 1) → ℕ →₀ FSP F L := fun j ↦
  Finsupp.onFinset (Finset.range ((r 0 (Fin.cast (bcDr_rank_sub L ψ) j)).natDegree + 1))
    (fun n ↦ if 1 ≤ n then C ((r 0 (Fin.cast (bcDr_rank_sub L ψ) j)).coeff n) else 0)
    fun _ hne ↦ by
      by_contra h; exact hne (by simp [coeff_eq_zero_of_natDegree_lt (by simpa using h)])
private lemma rowSymb_apply {θ : K} (ψ : DrinfeldModule F K θ)
    (r : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L)) (j : Fin ((bcDr L ψ).rank - 1)) (n : ℕ) :
    rowSymb L ψ r j n = if 1 ≤ n then C ((r 0 (Fin.cast (bcDr_rank_sub L ψ) j)).coeff n)
      else 0 := Finsupp.onFinset_apply
private lemma interpRow_rowSymb {θ : K} (ψ : DrinfeldModule F K θ)
    (r : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L))
    (hr0 : ∀ j, diffConstAlgHom F L (r 0 j) = 0) (j : Fin ((bcDr L ψ).rank - 1)) :
    interpRow (F := F) (K := L) L (rowSymb L ψ r) (1 : L) 0 j =
      r 0 (Fin.cast (bcDr_rank_sub L ψ) j) := by
  refine fsp_ext fun n ↦ ?_; rw [interpRow_apply, coeff_interpSymb, rowSymb_apply]
  rcases eq_or_ne n 0 with rfl | hn <;>
    simp [*, ← diffConstAlgHom_eq_coeff_zero, evalLinearHom_C, Nat.one_le_iff_ne_zero]
private lemma dualDrinfeld_bc_eq_cast {θ : K} (ψ : DrinfeldModule F K θ)
    (i j : Fin (ψ.rank - 1)) : (BC (dualDrinfeld ψ) L).atT i j =
      ((dualDrinfeld (bcDr L ψ)).baseChange (AlgHom.id F L)).atT
        (Fin.cast (bcDr_rank_sub L ψ).symm i) (Fin.cast (bcDr_rank_sub L ψ).symm j) := by
  have hlc : (bcDr L ψ).leadCoeff = Algebra.algHom F K L ψ.leadCoeff := by
    rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def, ← ψ.leadCoeff_def]
  refine fsp_ext fun n ↦ ?_; simp only [TModule.baseChange_atT, Matrix.map_apply,
    dualDrinfeld_atT, dualDrinfeldMatrix_apply, Fin.val_cast, bcDr_rank L ψ, hlc,
    DrinfeldModule.baseChange_atT, coeff_baseChangeAlgHom, AlgHom.id_apply]
  split_ifs <;> rcases n with _ | _ | _ | n <;> simp [frobPow_apply]

private lemma exists_reduceRow {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (r : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L))
    (hr0 : ∀ j, diffConstAlgHom F L (r 0 j) = 0) :
    ∃ (y : L) (U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L)),
      r - Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦
          if j.1 + 1 < ψ.rank - 1 then 0 else C y * X) =
        U * (BC (dualDrinfeld ψ) L).atT - (CL F θ L).atT * U := by
  let y := evalLinearHom F L L (reduceModDualDrinfeld (bcDr L ψ) (rowSymb L ψ r)) 1
  obtain ⟨U', hU'⟩ := reduceModDualDrinfeld_spec (bcDr L ψ) ((bcDr_rank L ψ).symm ▸ hr)
    (rowSymb L ψ r) (fun _ ↦ by simp [rowSymb_apply]) L 1
  let e := (Fin.castOrderIso (bcDr_rank_sub L ψ)).toEquiv
  let U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L) := Matrix.of fun i j ↦ U' i (e.symm j)
  refine ⟨y, U, Matrix.ext fun i j ↦ ?_⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
  have hcol := congrFun (congrFun hU' 0) (e.symm j)
  have hAlg : Algebra.algHom F L L = AlgHom.id F L := rfl
  simp only [Matrix.sub_apply, Matrix.of_apply, interpRow_rowSymb L ψ r hr0] at hcol
  have hmul : (U' * ((dualDrinfeld (bcDr L ψ)).baseChange (Algebra.algHom F L L)).atT) 0
      (e.symm j) = (U * (BC (dualDrinfeld ψ) L).atT) 0 j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, U]; rw [← e.symm.sum_comp _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hAlg]
    exact congrArg (U' 0 (e.symm m) * ·) (dualDrinfeld_bc_eq_cast L ψ m j).symm
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.of_apply, ← hmul, ← show ((carlitzTModule F L
      ((Algebra.algHom F L L) ((Algebra.algHom F K L) θ))).toTModule.atT * U') 0 (e.symm j) =
      ((CL F θ L).atT * U) 0 j by simp [Matrix.mul_apply, U, hAlg]]
  simpa [e, y, bcDr_rank L ψ] using hcol

private lemma singleBlock_zero_of_inner {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    {y : L} {U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FSP F L)}
    (h : Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦
          if j.1 + 1 < ψ.rank - 1 then 0 else C y * X) =
        U * (BC (dualDrinfeld ψ) L).atT - (CL F θ L).atT * U) : y = 0 ∧ U = 0 := by
  have hX : (X : FSP F L) ≠ 0 := fun h0 ↦ by simpa using congrArg natDegree h0
  have hC {z : L} (hz : (C z : FSP F L) = 0) : z = 0 := by
    simpa using congrArg (fun p : FSP F L ↦ p.coeff 0) hz
  have hU : U = 0 := dualDrinfeld_baseChange_unique_reduced ψ hr (Algebra.algHom F K L) U
    (fun m hm ↦ by rw [← h, Matrix.of_apply]; simp [hm]) fun _ ↦ by
      rw [← h, Matrix.of_apply]; simp only [show ¬ (ψ.rank - 2 + 1 < ψ.rank - 1) by omega,
        ↓reduceIte]; by_cases hy : y = 0 <;> [simp [hy];
        rw [natDegree_mul_of_ne_zero (fun h0 ↦ hy (hC h0)) hX, natDegree_C, natDegree_X]]
  rw [hU, Matrix.zero_mul, Matrix.mul_zero, sub_zero] at h
  have hcol : (0 : FSP F L) = C y * X := by
    simpa [show ¬ (ψ.rank - 2 + 1 < ψ.rank - 1) by omega]
      using congrFun (congrFun h 0) ⟨ψ.rank - 2, by omega⟩
  exact ⟨hC ((noZeroDivisors_frobeniusSkewPoly.eq_zero_or_eq_zero_of_mul_eq_zero
    hcol.symm).resolve_right hX), hU⟩

end
end RowReduction

/-! ### 2. Duality Representation for `upperBlockDualTModule` (`[KK25, Lem 9.2]`) -/

section UpperBlockDualRep
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private def blockRow {R : Type*} {m₂ m₁ : ℕ} (u₂ : Matrix (Fin 1) (Fin m₂) R)
    (u₁ : Matrix (Fin 1) (Fin m₁) R) : Matrix (Fin 1) (Fin (m₂ + m₁)) R :=
  Matrix.of fun _ k ↦ Fin.addCases (u₂ 0) (u₁ 0) k

section
variable (L : Type w) [Field L] [Algebra F L] {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
private def udRow (v : Fin 2 → L) :
    Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L) := blockRow
  (Matrix.of fun _ (i : Fin (ψ₂.rank - 1)) ↦ if i.1 + 1 < ψ₂.rank - 1 then 0 else C (v 0) * X)
  (Matrix.of fun _ (j : Fin (ψ₁.rank - 1)) ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else C (v 1) * X)
private lemma diffConst_udRow (v : Fin 2 → L) (k : Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) :
    diffConstAlgHom F L (udRow L ψ₁ ψ₂ v 0 k) = 0 := by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> (simp [udRow, blockRow]; split_ifs <;> simp)
private lemma udRow_add (v w : Fin 2 → L) :
    udRow L ψ₁ ψ₂ (v + w) = udRow L ψ₁ ψ₂ v + udRow L ψ₁ ψ₂ w := Matrix.ext fun _ k ↦ by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
    (simp [udRow, blockRow]; split_ifs <;> simp [add_mul])
private lemma udRow_smul (c : F) (v : Fin 2 → L) :
    udRow L ψ₁ ψ₂ (c • v) = c • udRow L ψ₁ ψ₂ v := Matrix.ext fun _ k ↦ by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [udRow, blockRow]
private lemma udRow_zero : udRow L ψ₁ ψ₂ (0 : Fin 2 → L) = 0 := by
  simpa using udRow_smul L ψ₁ ψ₂ 0 0
end

section
variable (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

private lemma dd_dblDual_actX {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (c : L) :
    let f := Algebra.algHom F K L; let μ := c ^ Nat.card F * f (frobPow F K 1 ψ.leadCoeff)
    let U := -rowV F ψ.rank μ 0
    Matrix.of (fun (_ : Fin 1) (m : Fin (ψ.rank - 1)) ↦ if m.1 + 1 < ψ.rank - 1 then 0 else
        C (evalLinearHom F K L (dblDualDrinfeld ψ).atT c) * X) -
      (CL F θ L).atT * Matrix.of (fun (_ : Fin 1) (m : Fin (ψ.rank - 1)) ↦
        if m.1 + 1 < ψ.rank - 1 then 0 else C c * X) =
      U * (BC (dualDrinfeld ψ) L).atT - (CL F θ L).atT * U := by
  intro f μ U; have ha0 : f ψ.leadCoeff ≠ 0 := by simp [DrinfeldModule.leadCoeff_ne_zero]
  have hfp1 : f (frobPow F K 1 ψ.leadCoeff) ≠ 0 := by
    rw [frobPow_apply, map_pow]; exact pow_ne_zero _ ha0
  have hAlg (x : K) : algebraMap K L x = f x := rfl
  have hev : evalLinearHom F K L (dblDualDrinfeld ψ).atT c = f θ * c +
      ∑ j ∈ Finset.Icc 1 ψ.rank, f (ψ.atT.coeff j / ψ.leadCoeff) * frobPow F L (j - 1) μ := by
    have hsum : (∑ j ∈ Finset.range (ψ.rank + 1), C (ψ.atT.coeff j) * (X : FSP F K) ^ j) =
        ψ.atT := fsp_ext fun n ↦ by
      rw [finsetSum_coeff]; simp only [C_mul_X_pow_eq_monomial, coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range]; split_ifs with h <;>
        [rfl; exact (coeff_eq_zero_of_natDegree_lt (by rw [← ψ.rank_def]; omega)).symm]
    rw [dblDualDrinfeld_atT, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      evalLinearHom_C, evalLinearHom_C]; conv_lhs => rw [← hsum]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
      show Finset.Ico 1 (ψ.rank + 1) = Finset.Icc 1 ψ.rank from by ext; simp, mul_add,
      show algebraMap K L (ψ.leadCoeff⁻¹) * (evalLinearHom F K L (C (ψ.atT.coeff 0) *
        (X : FSP F K) ^ 0) (algebraMap K L ψ.leadCoeff * c)) = f θ * c by
        simp [evalLinearHom_C, ← diffConstAlgHom_eq_coeff_zero, ψ.diffConst_eq, hAlg]
        field_simp, Finset.mul_sum]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; dsimp only [μ]
    rw [map_mul (evalLinearHom F K L), mul_apply_eq_comp, evalLinearHom_C, eval_X_pow, map_div₀,
      frobPow_apply, frobPow_apply, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_one]
    simp_rw [← pow_succ', Nat.sub_add_cancel hj1, hAlg]; rw [map_inv₀]; field_simp
  refine Matrix.ext fun i m ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
  have hW := baseChange_innerBideriv_rowW ψ hr f (l := 0) (by omega) μ 0 m
  rw [show rowW F ψ.rank 0 μ 0 = rowV F ψ.rank μ 0 from Matrix.ext fun _ _ ↦ by simp] at hW
  rw [neg_inner_apply, hW]; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
    DrinfeldModule.toTModule_atT, Matrix.of_apply, carlitzTModule_atT, frobPow_zero, sub_self,
    map_zero, zero_mul, pow_zero, mul_one, zero_add, Nat.sub_zero]
  by_cases hm : m.1 + 1 < ψ.rank - 1; · simp [hm]
  · simp only [hm, show ¬ (m.1 + 1 < 0) by omega, show m.1 + 1 ≠ 0 by omega, ↓reduceIte, pow_one]
    dsimp only [μ]; rw [mul_div_cancel_right₀ _ hfp1, hev, add_mul, ← mul_assoc, ← C_mul,
      ← mul_assoc (X : FSP F L), tau_mul_C, frobPow_one, mul_assoc, ← pow_two, map_add, add_mul]
    simp only [f, μ, frobPow_one, Nat.card_eq_fintype_card]; abel

private lemma blockRow_inner {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0)
    (u₂ : Matrix (Fin 1) (Fin (ψ₂.rank - 1)) (FSP F L))
    (u₁ : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FSP F L)) :
    let Φ := upperBlockDualTModule ψ₁ ψ₂ Δ hΔ
    (∀ i, (blockRow u₂ u₁ * (BC Φ L).atT - (CL F θ L).atT * blockRow u₂ u₁) 0
        (Fin.castAdd (ψ₁.rank - 1) i) =
      (u₂ * (BC (dualDrinfeld ψ₂) L).atT - (CL F θ L).atT * u₂) 0 i) ∧
    (∀ j, (blockRow u₂ u₁ * (BC Φ L).atT - (CL F θ L).atT * blockRow u₂ u₁) 0
        (Fin.natAdd (ψ₂.rank - 1) j) = (u₂ * Δ.map (bcPoly F K L)) 0 j +
          (u₁ * (BC (dualDrinfeld ψ₁) L).atT - (CL F θ L).atT * u₁) 0 j) :=
  ⟨fun _ ↦ by simp [blockRow, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_add,
      TModule.baseChange_atT, upperBlockDualTModule_atT],
   fun _ ↦ by simp only [blockRow, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_add,
      Fin.sum_univ_one, TModule.baseChange_atT, Matrix.map_apply, upperBlockDualTModule_atT,
      Fin.addCases_left, finBlockMatrix_castAdd_natAdd, finBlockMatrix_natAdd_natAdd,
      Fin.addCases_right, Matrix.of_apply]; abel⟩

private def udDer0 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    (Fin 2 → L) →ₗ[F] DerZ (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L where
  toFun v := ⟨Biderivation.ofMatrix (udRow L ψ₁ ψ₂ v), by
    rw [mem_derZeroSubmodule_iff, Biderivation.ofMatrix_X]
    ext i _; obtain rfl : i = 0 := Subsingleton.elim _ _; simp [diffConst_udRow]⟩
  map_add' _ _ := Subtype.ext (Biderivation.ext_atX (by simp [udRow_add]))
  map_smul' _ _ := Subtype.ext (Biderivation.ext_atX (by simp [udRow_smul]))

private lemma ud_exists {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0)
    (β : DerZ (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L) :
    ∃ (v : Fin 2 → L) (U : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L)),
      udRow L ψ₁ ψ₂ v - β.1 Polynomial.X =
        U * (BC (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L).atT - (CL F θ L).atT * U := by
  have hmem := mem_derZeroSubmodule_iff.mp β.2
  let r₂ := Matrix.of fun (_ : Fin 1) i ↦ β.1 Polynomial.X 0 (Fin.castAdd (ψ₁.rank - 1) i)
  let r₁ := Matrix.of fun (_ : Fin 1) j ↦ β.1 Polynomial.X 0 (Fin.natAdd (ψ₂.rank - 1) j)
  obtain ⟨y₂, U₂, hU₂⟩ := exists_reduceRow L ψ₂ hr₂ r₂ fun i ↦ by
    simpa [r₂] using congrFun (congrFun hmem 0) (Fin.castAdd (ψ₁.rank - 1) i)
  obtain ⟨y₁, U₁, hU₁⟩ := exists_reduceRow L ψ₁ hr₁ (r₁ - U₂ * Δ.map (bcPoly F K L)) fun j ↦ by
    have hj : diffConstAlgHom F L (β.1 Polynomial.X 0 (Fin.natAdd (ψ₂.rank - 1) j)) = 0 := by
      simpa using congrFun (congrFun hmem 0) (Fin.natAdd (ψ₂.rank - 1) j)
    simp [r₁, Matrix.sub_apply, Matrix.mul_apply, diffConstAlgHom_baseChange, hΔ, hj]
  obtain ⟨hbl2, hbl1⟩ := blockRow_inner L ψ₁ ψ₂ Δ hΔ (-U₂) (-U₁)
  refine ⟨![y₂, y₁], blockRow (-U₂) (-U₁), Matrix.ext fun i k ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _; exact Fin.addCases
    (fun m ↦ by rw [hbl2 m, neg_inner_apply, ← congrFun (congrFun hU₂ 0) m]
                simp [r₂, udRow, blockRow])
    (fun j ↦ by rw [hbl1 j, neg_inner_apply, ← congrFun (congrFun hU₁ 0) j]
                simp [r₁, udRow, blockRow]; abel) k

private lemma ud_unique {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0)
    (M : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L)) {v v' : Fin 2 → L}
    {U U' : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L)}
    (h : udRow L ψ₁ ψ₂ v - M =
      U * (BC (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L).atT - (CL F θ L).atT * U)
    (h' : udRow L ψ₁ ψ₂ v' - M =
      U' * (BC (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L).atT - (CL F θ L).atT * U') : v = v' := by
  have hd : udRow L ψ₁ ψ₂ (v - v') = (U - U') * (BC (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L).atT -
      (CL F θ L).atT * (U - U') := by
    have h0 := congrArg₂ (· - ·) h h'; rw [sub_sub_sub_cancel_right, sub_sub_sub_comm,
      ← Matrix.sub_mul, ← Matrix.mul_sub] at h0
    rwa [sub_eq_add_neg, udRow_add, show -v' = (-1 : F) • v' from by ext _; simp,
      udRow_smul, neg_one_smul, ← sub_eq_add_neg]
  let u₂ := Matrix.of fun (_ : Fin 1) i ↦ (U - U') 0 (Fin.castAdd (ψ₁.rank - 1) i)
  let u₁ := Matrix.of fun (_ : Fin 1) j ↦ (U - U') 0 (Fin.natAdd (ψ₂.rank - 1) j)
  rw [show U - U' = blockRow u₂ u₁ from Matrix.ext fun i k ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _; exact Fin.addCases
      (fun _ ↦ by simp [blockRow, u₂]) (fun _ ↦ by simp [blockRow, u₁]) k] at hd
  obtain ⟨hbl2, hbl1⟩ := blockRow_inner L ψ₁ ψ₂ Δ hΔ u₂ u₁
  obtain ⟨hv₀, hu₂⟩ := singleBlock_zero_of_inner L ψ₂ hr₂ (y := (v - v') 0)
    (Matrix.ext fun i m ↦ by obtain rfl : i = 0 := Subsingleton.elim _ _
                             rw [← hbl2 m, ← hd]; simp [udRow, blockRow])
  obtain ⟨hv₁, _⟩ := singleBlock_zero_of_inner L ψ₁ hr₁ (y := (v - v') 1) (Matrix.ext fun i j ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hj := congrFun (congrFun hd 0) (Fin.natAdd (ψ₂.rank - 1) j)
    rw [hbl1 j, hu₂, Matrix.zero_mul, Matrix.zero_apply, zero_add] at hj
    rw [← hj]; simp [udRow, blockRow])
  exact sub_eq_zero.mp (funext fun k ↦ by fin_cases k <;> assumption)

private def udBwdMap {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    DerZ (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L →ₗ[F] (Fin 2 → L) :=
  let ex (β) := ud_exists L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ β
  { toFun := fun β ↦ (ex β).choose
    map_add' := fun β₁ β₂ ↦ ud_unique L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ ((β₁ + β₂).1 Polynomial.X)
      (ex (β₁ + β₂)).choose_spec.choose_spec
      (U' := (ex β₁).choose_spec.choose + (ex β₂).choose_spec.choose) (by
        have hs := congrArg₂ (· + ·)
          (ex β₁).choose_spec.choose_spec (ex β₂).choose_spec.choose_spec
        rw [sub_add_sub_comm, sub_add_sub_comm, ← udRow_add, ← Matrix.add_mul, ← Matrix.mul_add]
          at hs; simpa only [Submodule.coe_add, Biderivation.coe_add, Pi.add_apply] using hs)
    map_smul' := fun c β ↦ ud_unique L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ ((c • β).1 Polynomial.X)
      (ex (c • β)).choose_spec.choose_spec (U' := c • (ex β).choose_spec.choose) (by
        have hsm := congrArg (c • ·) (ex β).choose_spec.choose_spec
        rwa [smul_sub, ← udRow_smul, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul] at hsm) }

private lemma ud_invs {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    (∀ v, udBwdMap L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (udDer0 L ψ₁ ψ₂ Δ hΔ v) = v) ∧
    (∀ β : DerZ (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L,
      (udDer0 L ψ₁ ψ₂ Δ hΔ (udBwdMap L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ β)).1 - β.1 ∈
        derInSubmodule (BC (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L) (CL F θ L)) :=
  ⟨fun v ↦ ud_unique L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ ((udDer0 L ψ₁ ψ₂ Δ hΔ v).1 Polynomial.X)
      (ud_exists L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ _).choose_spec.choose_spec (U' := 0) (by simp [udDer0]),
   fun β ↦ mem_derInSubmodule_iff_atX.mpr
    ⟨(ud_exists L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ β).choose_spec.choose, by
      simpa [udDer0, udBwdMap] using (ud_exists L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ β).choose_spec.choose_spec⟩⟩

private lemma ud_equiv_X {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) (v : Fin 2 → L) :
    ∃ U : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L),
      udRow L ψ₁ ψ₂ ((dblDualFromUpper ψ₁ ψ₂ Δ).pointAction L Polynomial.X v) -
          (CL F θ L).atT * udRow L ψ₁ ψ₂ v =
        U * (BC (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) L).atT - (CL F θ L).atT * U := by
  let μ₀ := (v 0) ^ Nat.card F * (Algebra.algHom F K L) (frobPow F K 1 ψ₂.leadCoeff)
  let μ₁ := (v 1) ^ Nat.card F * (Algebra.algHom F K L) (frobPow F K 1 ψ₁.leadCoeff)
  obtain ⟨U₁, hU₁⟩ := dblDualBideriv_spec ψ₁ ψ₂ hr₁ hr₂ Δ hΔ L (v 0)
  let u₂ := -rowV F ψ₂.rank μ₀ 0; let u₁ := -U₁ - rowV F ψ₁.rank μ₁ 0
  refine ⟨blockRow u₂ u₁, Matrix.ext fun i k ↦ ?_⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨hbl2, hbl1⟩ := blockRow_inner L ψ₁ ψ₂ Δ hΔ u₂ u₁
  refine Fin.addCases (fun m ↦ ?_) (fun j ↦ ?_) k
  · rw [hbl2 m]; simpa [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
      DrinfeldModule.toTModule_atT, Matrix.of_apply, carlitzTModule_atT, udRow, blockRow,
      TModule.matrixApply_apply, u₂, μ₀] using
      congrFun (congrFun (dd_dblDual_actX L ψ₂ hr₂ (v 0)) 0) m
  · rw [hbl1 j]; dsimp only [u₁, u₂]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
    rw [sub_sub_sub_comm, ← Matrix.sub_apply, ← Matrix.sub_apply, neg_inner_apply, Matrix.neg_mul,
      Matrix.neg_apply, ← congrFun (congrFun hU₁ 0) j]
    have hdd := congrArg (-·) (congrFun (congrFun (dd_dblDual_actX L ψ₁ hr₁ (v 1)) 0) j)
    rw [neg_inner_apply, neg_neg] at hdd
    simp only [Matrix.sub_apply, Matrix.neg_apply, cl_mul, udRow, blockRow, Matrix.of_apply,
      Fin.addCases_right, TModule.pointAction_X, TModule.matrixApply_apply, dblDualFromUpper_atT,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, bcPoly] at hdd ⊢
    dsimp only [μ₁] at hdd ⊢; rw [← hdd]; dsimp only [μ₀]
    by_cases hj : j.1 + 1 < ψ₁.rank - 1 <;> [simp only [hj, ↓reduceIte, mul_zero, sub_zero];
      simp only [hj, ↓reduceIte, map_add, add_mul]] <;> abel

end

private lemma equivariant_of_X {θ : K} {m : ℕ} {M : TModule F K θ m}
    (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (Y : Type*) [AddCommGroup Y] [Module F Y] [Module (Polynomial F) Y]
    (e : (Fin m → L) →+ Y)
    (heS : ∀ (c : F) (w : Fin m → L), e (c • w) = c • e w)
    (hC : ∀ (c : F) (y : Y), (Polynomial.C c : Polynomial F) • y = c • y)
    (heX : ∀ w, e (M.pointAction L Polynomial.X w) = (Polynomial.X : Polynomial F) • e w)
    (a : Polynomial F) (v : Fin m → L) : e (M.pointAction L a v) = a • e v := by
  induction a using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_smul]
  | monomial n _ =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, hC, ← Polynomial.smul_eq_C_mul,
      map_smul, LinearMap.smul_apply, heS]; congr 1
    induction n with | zero => simp | succ _ ihk =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, mul_smul, heX, ihk]

/-- The double-dual triangular $t$-module `dblDualFromUpper ψ₁ ψ₂ Δ` represents
$\mathrm{Ext}^1_{0,\tau}(\Upsilon^\vee, C)$ for every upper-triangular block dual
$(\psi_2^\vee, \Delta; 0, \psi_1^\vee)$ with $\mathrm{rk}\,\psi_1, \mathrm{rk}\,\psi_2 \ge 2$
and $\partial \Delta = 0$ (`DDC.tex:537-544`, `[KK25, Lem 9.2]`). -/
theorem upperBlockDualTModule_representsDual {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    RepresentsDual (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) (dblDualFromUpper ψ₁ ψ₂ Δ) := by
  let Φ := upperBlockDualTModule ψ₁ ψ₂ Δ hΔ
  let eEquiv (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
      (Fin 2 → L) ≃+ ExtZ Φ L :=
    { toFun := (derZeroInSubmodule _ _).mkQ.comp (udDer0 L ψ₁ ψ₂ Δ hΔ), map_add' := map_add _
      invFun := Submodule.liftQ (derZeroInSubmodule _ _) (udBwdMap L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ)
        fun β hβ ↦ by
          obtain ⟨U, hU⟩ := mem_derInSubmodule_iff_atX.mp (by
            simpa using (ExtZeroOne.mk_eq_mk_iff (δ₁ := β) (δ₂ := 0)).mp
              ((Submodule.Quotient.mk_eq_zero _).mpr hβ))
          refine ud_unique L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (β.1 Polynomial.X)
            (ud_exists L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ β).choose_spec.choose_spec (U' := -U)
            (by rw [udRow_zero, zero_sub, hU, Matrix.neg_mul, Matrix.mul_neg]; abel)
      left_inv := (ud_invs L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ).1
      right_inv := fun y ↦ ExtZeroOne.induction_on y fun β ↦
        ExtZeroOne.mk_eq_mk_iff.mpr ((ud_invs L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ).2 β) }
  rw [representsDual_iff]
  refine ⟨fun L _ _ _ _ ↦ eEquiv L, fun L _ _ _ _ a v ↦ ?_, fun L₁ L₂ _ _ _ _ _ _ _ _ g v ↦ ?_⟩
  · refine equivariant_of_X L (ExtZ Φ L) (eEquiv L).toAddMonoidHom
      (fun c w ↦ by change ExtZeroOne.mk (udDer0 L ψ₁ ψ₂ Δ hΔ (c • w)) =
        c • ExtZeroOne.mk (udDer0 L ψ₁ ψ₂ Δ hΔ w); rw [map_smul, ExtZeroOne.mk_smul])
      (fun c y ↦ ExtZeroOne.induction_on y fun δ ↦ by
        rw [ExtZeroOne.smul_mk, ← ExtZeroOne.mk_smul]; exact extZ_mk_eq_atX L
          (by simp [Biderivation.smulPoly_apply, TModule.eval_C, Matrix.smul_mul]))
      (fun w ↦ ?_) a v
    change ExtZeroOne.mk (udDer0 L ψ₁ ψ₂ Δ hΔ _) =
      Polynomial.X • ExtZeroOne.mk (udDer0 L ψ₁ ψ₂ Δ hΔ w)
    rw [ExtZeroOne.smul_mk, ExtZeroOne.mk_eq_mk_iff, mem_derInSubmodule_iff_atX]
    simpa [udDer0, Biderivation.smulPoly_apply, TModule.eval_X] using
      ud_equiv_X L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ w
  · change ExtZeroOne.mk (udDer0 L₂ ψ₁ ψ₂ Δ hΔ (g ∘ v)) =
      ExtZeroOne.mapFieldHom Φ g (ExtZeroOne.mk (udDer0 L₁ ψ₁ ψ₂ Δ hΔ v))
    rw [ExtZeroOne.mapFieldHom_mk]; refine extZ_mk_eq_atX L₂ (Matrix.ext fun i k ↦ ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k
      <;> simp [udDer0, udRow, blockRow] <;> split_ifs <;> simp [AlgHom.restrictScalars_apply]

/-- `dblDualFromUpper ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ)` represents the dual of `dualTriangular`
for all Drinfeld modules $\psi_1, \psi_2$ of rank $\ge 2$ (`DDC.tex:537-544`). -/
theorem dualTriangular_dblDual_representsDual {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) :
    RepresentsDual (dualTriangular ψ₁ ψ₂ δ) (dblDualFromUpper ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ)) :=
  RepresentsDual.ofEquiv (TModule.Equiv.ofConj 1 1 (Matrix.mul_one 1) (Matrix.mul_one 1)
      (by rw [Matrix.one_mul, Matrix.mul_one, dualTriangular_atT, upperBlockDualTModule_atT]))
    (TModule.Equiv.refl _)
    (upperBlockDualTModule_representsDual ψ₁ ψ₂ hr₁ hr₂ (dualBideriv ψ₁ ψ₂ δ)
      (diffConst_dualBideriv ψ₁ ψ₂ δ))

end UpperBlockDualRep

/-! ### 3. Representation of $\mathrm{Ext}^1_\tau$ and the Split Weil--Barsotti Sequence -/

section ExtOneRepresentation
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private def basisRow {m : ℕ} (i₀ : Fin m) : Fin m → ℕ →₀ FSP F K :=
  fun i ↦ Finsupp.single 1 (if i = i₀ then (X : FSP F K) else 0)
private lemma diffConst_basisRow {m : ℕ} (i₀ i : Fin m) (n : ℕ) :
    diffConstAlgHom F K (basisRow i₀ i n) = 0 := by
  dsimp [basisRow]; rw [Finsupp.single_apply]; split_ifs <;> simp
private lemma interpRow_basisRow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {m : ℕ} (i₀ i : Fin m) (c : L) :
    interpRow (F := F) (K := K) L (basisRow i₀) c 0 i =
      if i = i₀ then C (c ^ Nat.card F) * X else 0 := by
  refine fsp_ext fun n ↦ ?_; rw [interpRow_apply, coeff_interpSymb]; dsimp [basisRow]
  rw [Finsupp.single_apply]; rcases eq_or_ne n 1 with rfl | hn
  · by_cases hi : i = i₀ <;> simp [*, evalLinearHom_X, coeff_C_mul, coeff_X]
  · by_cases hi : i = i₀ <;> simp [*, hn.symm, coeff_C_mul, coeff_X]

private def basisCoupling {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K)) (i₀ : Fin (ψ₂.rank - 1)) :
    Fin (ψ₁.rank - 1) → ℕ →₀ FSP F K := fun j ↦ Finsupp.onFinset
  (Finset.range ((Finset.univ.sup fun i : Fin (ψ₂.rank - 1) ↦ (Δ i j).natDegree) + 1))
  (fun n ↦ -∑ i : Fin (ψ₂.rank - 1),
    if i₀.1 < i.1 then C ((Δ i j).coeff n) * X ^ (i.1 - i₀.1) else 0)
  (fun _ hne ↦ by
    by_contra h; rw [Finset.mem_range, Nat.lt_succ_iff] at h; exact hne (by simp [fun i ↦
      coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := fun i ↦ (Δ i j).natDegree)
        (Finset.mem_univ i)).trans_lt (Nat.not_le.mp h))]))
private lemma basisCoupling_apply {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K)) (i₀ : Fin (ψ₂.rank - 1))
    (j : Fin (ψ₁.rank - 1)) (n : ℕ) : basisCoupling ψ₁ ψ₂ Δ i₀ j n = -∑ i : Fin (ψ₂.rank - 1),
      if i₀.1 < i.1 then C ((Δ i j).coeff n) * X ^ (i.1 - i₀.1) else 0 := Finsupp.onFinset_apply
private lemma diffConst_basisCoupling {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K)) (i₀ : Fin (ψ₂.rank - 1))
    (j : Fin (ψ₁.rank - 1)) (n : ℕ) : diffConstAlgHom F K (basisCoupling ψ₁ ψ₂ Δ i₀ j n) = 0 := by
  rw [basisCoupling_apply, map_neg, map_sum, neg_eq_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> simp; omega
private lemma interpRow_basisCoupling (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K)) (i₀ : Fin (ψ₂.rank - 1))
    (c : L) : interpRow (F := F) (K := K) L (basisCoupling ψ₁ ψ₂ Δ i₀) c =
      -(rowW F ψ₂.rank (i₀.1 + 1) (c ^ Nat.card F) 0 * Δ.map (bcPoly F K L)) := by
  refine Matrix.ext fun i j ↦ fsp_ext fun n ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [interpRow_apply, coeff_interpSymb, basisCoupling_apply, Matrix.neg_apply, coeff_neg,
    Matrix.mul_apply, finsetSum_coeff]
  simp only [map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [rowW_apply, Matrix.map_apply]
  by_cases h : i₀.1 < m.1
  · simp only [h, show ¬ m.1 < i₀.1 + 1 by omega, ↓reduceIte, pow_zero, mul_one]
    rw [map_mul, mul_apply_eq_comp, evalLinearHom_C, eval_X_pow, coeff_C_mul,
      coeff_baseChangeAlgHom, frobPow_apply, ← pow_mul, ← pow_succ',
      show m.1 - (i₀.1 + 1) + 1 = m.1 - i₀.1 by omega, mul_comm]; rfl
  · simp [h, show m.1 < i₀.1 + 1 by omega]

/-- The upper-right extension matrix `B ∈ Mat_{2 × ((r₂-1)+(r₁-1))}(K{τ})` representing the
$(\theta + \tau)$-action on `Ext¹_τ(Υ^∨, C)` (`DDC.tex:528-535`, `[GKK, Lem 3.2]`). -/
def upperBlockExtMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    Matrix (Fin 2) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FrobeniusSkewPoly F K) :=
  Matrix.of fun r k ↦ Fin.addCases (fun i₀ ↦ if r = 0 then reduceModDualDrinfeld ψ₂ (basisRow i₀)
      else if i₀.1 + 1 < ψ₂.rank - 1 then reduceModDualDrinfeld ψ₁ (basisCoupling ψ₁ ψ₂ Δ i₀)
      else 0) (fun j₁ ↦ if r = 0 then 0 else reduceModDualDrinfeld ψ₁ (basisRow j₁)) k

/-- Every entry of `upperBlockExtMatrix` has vanishing constant-term differential. -/
theorem diffConst_upperBlockExtMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (r : Fin 2) (k : Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) :
    diffConstAlgHom F K (upperBlockExtMatrix ψ₁ ψ₂ Δ r k) = 0 := Fin.addCases (fun i₀ ↦ by
    simp only [upperBlockExtMatrix, Matrix.of_apply, Fin.addCases_left]; split_ifs
    exacts [diffConst_reduceModDualDrinfeld _ _ (diffConst_basisRow i₀),
      diffConst_reduceModDualDrinfeld _ _ (diffConst_basisCoupling ψ₁ ψ₂ Δ i₀), by simp])
    (fun j₁ ↦ by
      simp only [upperBlockExtMatrix, Matrix.of_apply, Fin.addCases_right]; split_ifs
      exacts [by simp, diffConst_reduceModDualDrinfeld _ _ (diffConst_basisRow j₁)]) k

/-- The Anderson $t$-module $E$ of dimension $2 + (r_2 - 1) + (r_1 - 1)$ representing
$\mathrm{Ext}^1_\tau(\Upsilon^\vee, C)$ for an upper-triangular block dual $t$-module
(`DDC.tex:528-535`, `[GKK, Lem 3.2]`). -/
def extOneFromUpper {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (_hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    TModule F K θ (2 + ((ψ₂.rank - 1) + (ψ₁.rank - 1))) :=
  TModule.mkOfNoNilpotence (finBlockMatrix (dblDualFromUpper ψ₁ ψ₂ Δ).atT
    (upperBlockExtMatrix ψ₁ ψ₂ Δ) 0
    (trivialTModule F K θ ((ψ₂.rank - 1) + (ψ₁.rank - 1))).atT) (by
    have hdd (ψ : DrinfeldModule F K θ) : diffConstAlgHom F K (dblDualDrinfeld ψ).atT = θ := by
      simp only [dblDualDrinfeld_atT, map_mul, diffConstAlgHom_C, ψ.diffConst_eq]
      rw [mul_right_comm, inv_mul_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ), one_mul]
    have hne (a : Fin 2) (b : Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) :
        Fin.castAdd ((ψ₂.rank - 1) + (ψ₁.rank - 1)) a ≠ Fin.natAdd 2 b := fun h ↦ by
      have := a.isLt; simp [Fin.ext_iff] at h; omega
    refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · fin_cases i₁ <;> fin_cases j₁
      exacts [by simpa using hdd ψ₂, by simp, by simp [diffConst_dblDualBideriv],
        by simpa using hdd ψ₁]
    · simp [hne i₁ j₂, diffConst_upperBlockExtMatrix]
    · simp [(hne j₁ i₂).symm]
    · simp [trivialTModule_atT, Fin.ext_iff, Matrix.one_apply]; split_ifs <;> simp_all)

@[simp, grind =] theorem extOneFromUpper_atT {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) : (extOneFromUpper ψ₁ ψ₂ Δ hΔ).atT =
      finBlockMatrix (dblDualFromUpper ψ₁ ψ₂ Δ).atT (upperBlockExtMatrix ψ₁ ψ₂ Δ) 0
        (trivialTModule F K θ ((ψ₂.rank - 1) + (ψ₁.rank - 1))).atT := by simp [extOneFromUpper]

private lemma ext_coord_castAdd_inner (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) (i₀ : Fin (ψ₂.rank - 1)) (c : L) :
    let Φ := upperBlockDualTModule ψ₁ ψ₂ Δ hΔ
    let w : Fin 2 → L := fun r ↦
      evalLinearHom F K L (upperBlockExtMatrix ψ₁ ψ₂ Δ r (Fin.castAdd (ψ₁.rank - 1) i₀)) c
    let M : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L) :=
      blockRow (Matrix.of fun _ m ↦ if m = i₀ then C (c ^ Nat.card F) * X else 0) 0
    ∃ U : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L),
      udRow L ψ₁ ψ₂ w - M = U * (BC Φ L).atT - (CL F θ L).atT * U := by
  intro Φ w M; let f := Algebra.algHom F K L
  obtain ⟨U₂', hU₂'⟩ := reduceModDualDrinfeld_spec ψ₂ hr₂ (basisRow i₀)
    (fun _ ↦ by simp [basisRow]) L c
  rw [show evalLinearHom F K L (reduceModDualDrinfeld ψ₂ (basisRow i₀)) c = w 0 by
    simp [w, upperBlockExtMatrix]] at hU₂'; by_cases hi₀ : i₀.1 + 1 < ψ₂.rank - 1
  · let R₂ := rowW F ψ₂.rank (i₀.1 + 1) (c ^ Nat.card F) 0
    let S : L := ∑ j ∈ Finset.Icc (i₀.1 + 2) ψ₂.rank,
      f (ψ₂.atT.coeff j / ψ₂.leadCoeff) * frobPow F L (j - (i₀.1 + 1) - 1) (c ^ Nat.card F)
    have hR₂ : interpRow (F := F) (K := K) L (basisRow i₀) c - Matrix.of (fun _ m ↦
          if m.1 + 1 < ψ₂.rank - 1 then 0 else C S * X) =
        R₂ * (BC (dualDrinfeld ψ₂) L).atT - (CL F θ L).atT * R₂ := Matrix.ext fun i m ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hW := baseChange_innerBideriv_rowW ψ₂ hr₂ f (l := i₀.1 + 1) hi₀ (c ^ Nat.card F) 0 m
      simp only [frobPow_zero, sub_self, map_zero, zero_mul, pow_zero, mul_one,
        show i₀.1 + 1 ≠ 0 by omega, ↓reduceIte, add_zero, zero_sub] at hW
      rw [hW, Matrix.sub_apply, Matrix.of_apply, interpRow_basisRow]
      rcases eq_or_ne m i₀ with rfl | hm1; · simp [hi₀]
      by_cases hm2 : m.1 + 1 < i₀.1 + 1 <;> by_cases hm4 : m.1 + 1 < ψ₂.rank - 1 <;>
        simp [hm1, hm2, hm4, Fin.ext_iff.ne.mp hm1, S, show i₀.1 + 1 + 1 = i₀.1 + 2 from rfl]
      omega
    obtain ⟨_, hU₂_eq⟩ := singleBlock_zero_of_inner L ψ₂ hr₂ (y := S - w 0) (U := U₂' - R₂)
      (by have hsub := congrArg₂ (· - ·) hU₂' hR₂; rw [sub_sub_sub_comm, sub_self, zero_sub,
            neg_sub, sub_sub_sub_comm, ← Matrix.sub_mul, ← Matrix.mul_sub] at hsub
          rw [← hsub]; refine Matrix.ext fun _ m ↦ ?_; simp; split_ifs <;> simp [sub_mul])
    rw [sub_eq_zero.mp hU₂_eq] at hU₂'
    obtain ⟨U₁', hU₁'⟩ := reduceModDualDrinfeld_spec ψ₁ hr₁ (basisCoupling ψ₁ ψ₂ Δ i₀)
      (fun j ↦ by rw [basisCoupling_apply]; simp [← diffConstAlgHom_eq_coeff_zero, hΔ]) L c
    rw [show evalLinearHom F K L (reduceModDualDrinfeld ψ₁ (basisCoupling ψ₁ ψ₂ Δ i₀)) c = w 1 by
      simp [w, upperBlockExtMatrix, hi₀], interpRow_basisCoupling L ψ₁ ψ₂ Δ i₀ c] at hU₁'
    obtain ⟨hbl2, hbl1⟩ := blockRow_inner L ψ₁ ψ₂ Δ hΔ (-R₂) (-U₁')
    refine ⟨blockRow (-R₂) (-U₁'), Matrix.ext fun i k ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _; refine Fin.addCases (fun m ↦ ?_) (fun j ↦ ?_) k
    · rw [hbl2 m, neg_inner_apply]; have hm := congrFun (congrFun hU₂' 0) m
      simp only [Matrix.sub_apply, Matrix.of_apply, interpRow_basisRow] at hm
      simp only [udRow, M, blockRow, Matrix.sub_apply, Matrix.of_apply, Fin.addCases_left]
      rw [← hm]; abel
    · rw [hbl1 j, neg_inner_apply]; have hj := congrFun (congrFun hU₁' 0) j
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.neg_apply] at hj
      simp only [udRow, M, blockRow, Matrix.sub_apply, Matrix.of_apply, Fin.addCases_right,
        Matrix.neg_mul, Matrix.neg_apply, Matrix.zero_apply]; dsimp only [R₂]; rw [← hj]; abel
  · obtain ⟨_, hU₂0⟩ := singleBlock_zero_of_inner L ψ₂ hr₂ (y := c ^ Nat.card F - w 0) (U := U₂')
      (by rw [← hU₂']; refine Matrix.ext fun i m ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
          rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, interpRow_basisRow]
          by_cases hm : m.1 + 1 < ψ₂.rank - 1
          · simp [hm, Fin.ext_iff.ne.mpr (by omega : m.1 ≠ i₀.1)]
          · obtain rfl : m = i₀ := Fin.ext (by have := m.isLt; omega); simp [hi₀, sub_mul])
    rw [hU₂0, Matrix.zero_mul, Matrix.mul_zero, sub_zero] at hU₂'
    refine ⟨0, Matrix.ext fun i k ↦ ?_⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Fin.addCases (fun m ↦ ?_)
      (fun _ ↦ by simp [udRow, M, blockRow, w, upperBlockExtMatrix, hi₀]) k
    have hm := congrFun (congrFun hU₂' 0) m
    rw [Matrix.sub_apply, Matrix.of_apply, interpRow_basisRow, Matrix.zero_apply] at hm
    simp only [udRow, M, blockRow, Matrix.sub_apply, Matrix.of_apply, Fin.addCases_left,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, sub_zero]
    rw [← neg_eq_zero, neg_sub]; exact hm

private lemma ext_triv_inner (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FSP F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0)
    (v : Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) :
    let Φ := upperBlockDualTModule ψ₁ ψ₂ Δ hΔ
    let w := TModule.matrixApply L (upperBlockExtMatrix ψ₁ ψ₂ Δ) v
    let M : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L) :=
      Matrix.of fun _ k ↦ C ((v k) ^ Nat.card F) * X
    ∃ U : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L),
      udRow L ψ₁ ψ₂ w - M = U * (BC Φ L).atT - (CL F θ L).atT * U := by
  intro Φ w M
  have hne (m : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1)) : Fin.castAdd (ψ₁.rank - 1) m ≠
      Fin.natAdd (ψ₂.rank - 1) j := fun h ↦ by have := m.isLt; simp [Fin.ext_iff] at h; omega
  have hsingle (k : Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) :
      ∃ U : Matrix (Fin 1) (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1))) (FSP F L),
        udRow L ψ₁ ψ₂ (fun r ↦ evalLinearHom F K L (upperBlockExtMatrix ψ₁ ψ₂ Δ r k) (v k)) -
            Matrix.of (fun _ k' ↦ if k' = k then C ((v k) ^ Nat.card F) * X else 0) =
          U * (BC Φ L).atT - (CL F θ L).atT * U := by
    refine Fin.addCases (fun i₀ ↦ ?_) (fun j₁ ↦ ?_) k
    · obtain ⟨U, hU⟩ := ext_coord_castAdd_inner L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ i₀ (v (Fin.castAdd _ i₀))
      refine ⟨U, ?_⟩; convert hU using 2; exact Matrix.ext fun _ k' ↦ Fin.addCases
        (fun _ ↦ by simp [blockRow, Fin.castAdd_inj])
        (fun j ↦ by simp [blockRow, (hne i₀ j).symm]) k'
    · obtain ⟨U₁, hU₁⟩ := reduceModDualDrinfeld_spec ψ₁ hr₁ (basisRow j₁)
        (fun _ ↦ by simp [basisRow]) L (v (Fin.natAdd _ j₁))
      obtain ⟨hbl2, hbl1⟩ := blockRow_inner L ψ₁ ψ₂ Δ hΔ 0 (-U₁)
      refine ⟨blockRow 0 (-U₁), Matrix.ext fun i k' ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _; refine Fin.addCases
        (fun m ↦ by rw [hbl2 m]; simp [udRow, blockRow, upperBlockExtMatrix, hne m j₁])
        (fun j ↦ by
          rw [hbl1 j, neg_inner_apply]; have hj := congrFun (congrFun hU₁ 0) j
          simp only [Matrix.sub_apply, Matrix.of_apply, interpRow_basisRow] at hj
          simp only [udRow, blockRow, upperBlockExtMatrix, Matrix.sub_apply, Matrix.of_apply,
            Fin.addCases_right, Matrix.zero_mul, Matrix.zero_apply, zero_add, Fin.natAdd_inj,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ← hj, neg_sub]) k'
  choose Uf hUf using hsingle; refine ⟨∑ k, Uf k, ?_⟩
  have hud : udRow L ψ₁ ψ₂ w = ∑ k, udRow L ψ₁ ψ₂ (fun r ↦
      evalLinearHom F K L (upperBlockExtMatrix ψ₁ ψ₂ Δ r k) (v k)) := Matrix.ext fun _ m ↦ by
    rw [Matrix.sum_apply]; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) m <;>
      simp [udRow, blockRow, w, TModule.matrixApply_apply] <;> split_ifs <;> simp [Finset.sum_mul]
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_congr rfl fun k _ ↦ hUf k, Finset.sum_sub_distrib, hud]
  congr 1; exact Matrix.ext fun _ _ ↦ by rw [Matrix.sum_apply]; simp [M]

private abbrev eHd {s : ℕ} {α : Type*} (v : Fin (2 + s) → α) : Fin 2 → α :=
  fun i ↦ v (Fin.castAdd s i)
private abbrev eTl {s : ℕ} {α : Type*} (v : Fin (2 + s) → α) : Fin s → α :=
  fun k ↦ v (Fin.natAdd 2 k)

/-- The extension $t$-module `extOneFromUpper ψ₁ ψ₂ Δ hΔ` represents
$\mathrm{Ext}^1_\tau((\psi_2^\vee, \Delta; 0, \psi_1^\vee), C)$ over all field extensions $L / K$
whenever $\mathrm{rk}\,\psi_1, \mathrm{rk}\,\psi_2 \ge 2$ and $\partial \Delta = 0$
(`DDC.tex:528-535`, `[GKK, Lem 3.2]`). -/
theorem extOneFromUpper_representsExtOne {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    RepresentsExtOne (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ) (extOneFromUpper ψ₁ ψ₂ Δ hΔ) := by
  let Φ := upperBlockDualTModule ψ₁ ψ₂ Δ hΔ; let E := extOneFromUpper ψ₁ ψ₂ Δ hΔ
  let s := (ψ₂.rank - 1) + (ψ₁.rank - 1)
  let extBideriv (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
      (Fin (2 + s) → L) →ₗ[F] Bid Φ L :=
    { toFun := fun v ↦ Biderivation.ofMatrix
        (Matrix.of (fun _ k ↦ C (eTl v k)) + udRow L ψ₁ ψ₂ (eHd v))
      map_add' := fun u v ↦ Biderivation.ext_atX (Matrix.ext fun _ _ ↦ by
        simp [show eHd (u + v) = eHd u + eHd v from rfl, udRow_add, eTl]; abel)
      map_smul' := fun c v ↦ Biderivation.ext_atX (Matrix.ext fun _ _ ↦ by
        simp [show eHd (c • v) = c • eHd v from rfl, udRow_smul, eTl]) }
  let eEquiv (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
      (Fin (2 + s) → L) ≃+ Ext1 Φ L :=
    let γZero : Bid Φ L →ₗ[F] DerZ Φ L :=
      { toFun := fun γ ↦ ⟨Biderivation.ofMatrix (γ Polynomial.X - Matrix.of fun _ k ↦
            C (diffConstAlgHom F L (γ Polynomial.X 0 k))), mem_derZeroSubmodule_iff.mpr <| by
          rw [Biderivation.ofMatrix_X]; ext i _
          obtain rfl : i = 0 := Subsingleton.elim _ _; simp⟩
        map_add' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by ext _ _; simp; abel))
        map_smul' := fun _ _ ↦ Subtype.ext (Biderivation.ext_atX (by ext _ _; simp [smul_sub])) }
    let extBwdMap : Bid Φ L →ₗ[F] (Fin (2 + s) → L) :=
      { toFun := fun γ ↦ Fin.addCases (udBwdMap L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (γZero γ))
          (fun k ↦ diffConstAlgHom F L (γ Polynomial.X 0 k))
        map_add' := fun _ _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
        map_smul' := fun _ _ ↦ by
          ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp }
    { toFun := (derInSubmodule _ _).mkQ.comp (extBideriv L), map_add' := map_add _
      invFun := Submodule.liftQ (derInSubmodule _ _) extBwdMap fun γ hγ ↦ by
        have hdiff (k : Fin s) : diffConstAlgHom F L (γ Polynomial.X 0 k) = 0 := by
          simpa using congrFun (congrFun (mem_derZeroSubmodule_iff.mp
            (derInSubmodule_le_derZeroSubmodule (TModule.baseChange_noNilpotence
              (Algebra.algHom F K L) (upperBlockDualTModule_noNilpotence ψ₁ ψ₂ Δ hΔ))
              (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule_noNilpotence hγ)) 0) k
        obtain ⟨U, hU⟩ := mem_derInSubmodule_iff_atX.mp hγ
        have hγX : (γZero γ).1 Polynomial.X = γ Polynomial.X := Matrix.ext fun i k ↦ by
          obtain rfl : i = 0 := Subsingleton.elim _ _; simp [γZero, hdiff k]
        have hker : udBwdMap L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (γZero γ) = 0 :=
          ud_unique L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (γ Polynomial.X) (U' := -U)
            (by rw [← hγX]; exact (ud_exists L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ _).choose_spec.choose_spec)
            (by rw [udRow_zero, zero_sub, hU, Matrix.neg_mul, Matrix.mul_neg]; abel)
        ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [extBwdMap, hker, hdiff]
      left_inv := fun v ↦ by
        have hγ₀ : γZero (extBideriv L v) = udDer0 L ψ₁ ψ₂ Δ hΔ (eHd v) := Subtype.ext
          (Biderivation.ext_atX (Matrix.ext fun i _ ↦ by
            obtain rfl : i = 0 := Subsingleton.elim _ _
            simp [γZero, extBideriv, udDer0, diffConst_udRow]))
        change extBwdMap (extBideriv L v) = v; ext i; refine Fin.addCases (fun m ↦ by
          simpa [extBwdMap, hγ₀] using congrFun ((ud_invs L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ).1 (eHd v)) m)
          (fun _ ↦ by simp [extBwdMap, extBideriv, diffConst_udRow, eTl]) i
      right_inv := fun y ↦ ExtOne.induction_on y fun γ ↦ by
        change ExtOne.mk (extBideriv L (extBwdMap γ)) = ExtOne.mk γ
        rw [ExtOne.mk_eq_mk_iff, mem_derInSubmodule_iff_atX]
        obtain ⟨U, hU⟩ :=
          mem_derInSubmodule_iff_atX.mp ((ud_invs L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ).2 (γZero γ))
        refine ⟨U, ?_⟩; rw [← hU]; refine Matrix.ext fun i k ↦ ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        have heHd : eHd (extBwdMap γ) = udBwdMap L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (γZero γ) :=
          funext fun _ ↦ by simp [extBwdMap, eHd]
        simp only [Biderivation.coe_sub, Pi.sub_apply, Matrix.sub_apply, extBideriv,
          LinearMap.coe_mk, AddHom.coe_mk, Biderivation.ofMatrix_X, Matrix.add_apply,
          Matrix.of_apply, eTl, udDer0, heHd]
        simp only [extBwdMap, γZero, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right,
          Biderivation.ofMatrix_X, Matrix.sub_apply, Matrix.of_apply]; abel }
  rw [representsExtOne_iff]
  refine ⟨fun L _ _ _ _ ↦ eEquiv L, fun L _ _ _ _ a v ↦ ?_, fun L₁ L₂ _ _ _ _ _ _ _ _ g v ↦ ?_⟩
  · refine equivariant_of_X L (Ext1 Φ L) (eEquiv L).toAddMonoidHom
      (fun c w ↦ by change ExtOne.mk (extBideriv L (c • w)) =
        c • ExtOne.mk (extBideriv L w); rw [map_smul, ExtOne.mk_smul])
      (fun c y ↦ ExtOne.induction_on y fun δ ↦ by
        rw [ExtOne.smul_mk, ← ExtOne.mk_smul]; exact extOne_mk_eq_atX L
          (by simp [Biderivation.smulPoly_apply, TModule.eval_C, Matrix.smul_mul]))
      (fun w ↦ ?_) a v
    change ExtOne.mk (extBideriv L (E.pointAction L Polynomial.X w)) =
      Polynomial.X • ExtOne.mk (extBideriv L w)
    rw [ExtOne.smul_mk, ExtOne.mk_eq_mk_iff, mem_derInSubmodule_iff_atX]
    have hact_dbl : eHd (E.pointAction L Polynomial.X w) =
        (dblDualFromUpper ψ₁ ψ₂ Δ).pointAction L Polynomial.X (eHd w) +
          TModule.matrixApply L (upperBlockExtMatrix ψ₁ ψ₂ Δ) (eTl w) := funext fun _ ↦ by
      simp [eHd, eTl, s, TModule.matrixApply_apply, E, extOneFromUpper_atT, Fin.sum_univ_add]
    have hact_triv : eTl (E.pointAction L Polynomial.X w) =
        fun k ↦ (Algebra.algHom F K L) θ * eTl w k := funext fun k ↦ by
      dsimp only [eTl]
      rw [TModule.pointAction_X, TModule.matrixApply_apply, extOneFromUpper_atT, Fin.sum_univ_add]
      simp only [finBlockMatrix_natAdd_castAdd, finBlockMatrix_natAdd_natAdd, trivialTModule_atT,
        Matrix.zero_apply, map_zero, LinearMap.zero_apply, Finset.sum_const_zero,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, zero_add]
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm]) (by simp)]
      simp only [↓reduceIte, evalLinearHom_C]; rfl
    obtain ⟨U₁, hU₁⟩ := ud_equiv_X L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (eHd w)
    obtain ⟨U₂, hU₂⟩ := ext_triv_inner L ψ₁ ψ₂ hr₁ hr₂ Δ hΔ (eTl w)
    refine ⟨U₁ + U₂, ?_⟩; have hsum := congrArg₂ (· + ·) hU₁ hU₂
    rw [sub_add_sub_comm (U₁ * _), ← Matrix.add_mul, ← Matrix.mul_add] at hsum; rw [← hsum]
    refine Matrix.ext fun i k ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
    have hdbl := congrFun (congrFun (congrArg (udRow L ψ₁ ψ₂) hact_dbl) 0) k
    rw [udRow_add, Matrix.add_apply] at hdbl
    simp only [Biderivation.coe_sub, Pi.sub_apply, Matrix.sub_apply, extBideriv,
      Biderivation.smulPoly_apply, TModule.eval_X, Biderivation.ofMatrix_X, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.of_apply, cl_mul]
    rw [hdbl, hact_triv, mul_add, add_mul, ← C_mul, tau_mul_C, frobPow_one]; abel
  · change ExtOne.mk (extBideriv L₂ (g ∘ v)) =
      ExtOne.mapFieldHom Φ g (ExtOne.mk (extBideriv L₁ v))
    rw [ExtOne.mapFieldHom_mk]; refine extOne_mk_eq_atX L₂ (Matrix.ext fun _ k ↦ ?_)
    simp only [extBideriv, LinearMap.coe_mk, AddHom.coe_mk, Biderivation.ofMatrix_X,
      Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, baseChangeAlgHom_C,
      AlgHom.restrictScalars_apply]; congr 1
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [udRow, blockRow] <;>
      split_ifs <;> simp [AlgHom.restrictScalars_apply]

/-- Canonical split Weil--Barsotti short exact sequence
$0 \to (\Upsilon^\vee)^\vee \xrightarrow{\iota} E \xrightarrow{\pi} \mathbb{G}_{a,K}^s \to 0$
where $E = \mathrm{extOneFromUpper}\,\psi_1\,\psi_2\,\Delta$ (`DDC.tex:314-323`,
`[KK25, Thm 9.1]`). -/
theorem extOneFromUpper_isShortExact {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    let s := (ψ₂.rank - 1) + (ψ₁.rank - 1); let E := extOneFromUpper ψ₁ ψ₂ Δ hΔ
    let ι : TModule.Hom (dblDualFromUpper ψ₁ ψ₂ Δ) E :=
      { mat := Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then 1 else 0) (fun _ ↦ 0) i
        comm := Matrix.ext fun i _ ↦ by refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
          simp [E, Matrix.mul_apply, Fin.sum_univ_add] }
    let π : TModule.Hom E (trivialTModule F K θ s) :=
      { mat := Matrix.of fun i j ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ if i = j₂ then 1 else 0) j
        comm := Matrix.ext fun _ j ↦ by refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
          simp [E, s, Matrix.mul_apply, Fin.sum_univ_add] }
    TModule.IsShortExact ι π := by
  intro s E ι π; have hne (a : Fin 2) (b : Fin s) : Fin.castAdd s a ≠ Fin.natAdd 2 b :=
    fun h ↦ by have := a.isLt; simp [Fin.ext_iff] at h; omega
  refine TModule.isShortExact_of_split ι π
    (Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ if i = j₁ then 1 else 0) (fun _ ↦ 0) j)
    (Matrix.of fun i j ↦ Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ if i₂ = j then 1 else 0) i)
    (Matrix.ext fun _ _ ↦ by simp [ι, π, s, Matrix.mul_apply, Fin.sum_univ_add])
    (Matrix.ext fun _ _ ↦ by simp [ι, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply])
    (Matrix.ext fun _ _ ↦ by simp [π, s, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply])
    (Matrix.ext fun i j ↦ by refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun _ ↦ ?_) (fun j₂ ↦ by
      simp [ι, π, s, Matrix.mul_apply, hne i₁ j₂]) j) (fun i₂ ↦ Fin.addCases (fun j₁ ↦ by
      simp [ι, π, s, Matrix.mul_apply, (hne j₁ i₂).symm]) (fun _ ↦ ?_) j) i <;>
      simp [ι, π, s, Matrix.mul_apply, Matrix.one_apply])

end ExtOneRepresentation

/-! ### 4. Cartier--Nishi Sufficiency Criterion (`[KK25, Thm 9.1]`) -/

section CartierNishiSufficiency
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Sufficiency of the inner-biderivation criterion
$a_{r_1} {\delta^\vee}^\vee b_{r_2}^{-1} - \delta \in \mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$
for the full Cartier--Nishi and Weil--Barsotti property `CartierNishi` on
$\Upsilon(\psi_1, \psi_2, \delta)$ (`DDC.tex:314-323, 369-373`, `[KK25, Thm 9.1]`). -/
theorem cartierNishi_of_inDerIn {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (hδ : diffConstAlgHom F K δ = 0) (h : InDerIn ψ₁ ψ₂
      (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) * C (ψ₂.leadCoeff⁻¹) - δ)) :
    CartierNishi F K (triangularTModule F K ψ₁ ψ₂ δ) := by
  let Δ := dualBideriv ψ₁ ψ₂ δ; have hΔ := diffConst_dualBideriv ψ₁ ψ₂ δ
  let Φdual := dualTriangular ψ₁ ψ₂ δ; let Φdbl := dblDualFromUpper ψ₁ ψ₂ Δ
  let s := (ψ₂.rank - 1) + (ψ₁.rank - 1); let E := extOneFromUpper ψ₁ ψ₂ Δ hΔ
  let eDbl : TModule.Equiv Φdbl (triangularTModule F K ψ₁ ψ₂ δ) :=
    (TModule.Equiv.ofConj 1 1 (Matrix.mul_one 1) (Matrix.mul_one 1)
      (by simp [Φdbl, dblDualFromUpper_def, Δ])).trans (dblDualEquivOfInDerIn h)
  let ι₀ : TModule.Hom Φdbl E :=
    { mat := Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then 1 else 0) (fun _ ↦ 0) i
      comm := Matrix.ext fun i _ ↦ by refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
        simp [E, Φdbl, Matrix.mul_apply, Fin.sum_univ_add] }
  let π₀ : TModule.Hom E (trivialTModule F K θ s) :=
    { mat := Matrix.of fun i j ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ if i = j₂ then 1 else 0) j
      comm := Matrix.ext fun _ j ↦ by refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
        simp [E, s, Matrix.mul_apply, Fin.sum_univ_add] }
  obtain ⟨hcomp, hL⟩ := (TModule.isShortExact_iff ι₀ π₀).mp
    (extOneFromUpper_isShortExact ψ₁ ψ₂ Δ hΔ)
  rw [cartierNishi_iff]; refine ⟨s, 2, 2 + s, s, Φdual, Φdbl, E, ι₀.comp eDbl.invHom, π₀,
    dualTriangular_representsDual ψ₁ ψ₂ δ hr₁ hr₂ hδ,
    dualTriangular_dblDual_representsDual ψ₁ ψ₂ δ hr₁ hr₂, ⟨eDbl⟩,
    RepresentsExtOne.ofEquiv (TModule.Equiv.ofConj 1 1 (Matrix.mul_one 1) (Matrix.mul_one 1)
      (by rw [Matrix.one_mul, Matrix.mul_one, dualTriangular_atT, upperBlockDualTModule_atT]))
      (TModule.Equiv.refl _) (extOneFromUpper_representsExtOne ψ₁ ψ₂ hr₁ hr₂ Δ hΔ),
    (TModule.isShortExact_iff _ _).mpr ⟨by simp [TModule.Hom.comp_mat, ← Matrix.mul_assoc, hcomp],
      fun L _ _ _ _ ↦ ?_⟩⟩; obtain ⟨hinj, hsurj, hrange⟩ := hL L
  have hle (x) : eDbl.toHom.apply L (eDbl.invHom.apply L x) = x := by
    simp [← TModule.matrixApply_mul, eDbl.right_inv, TModule.matrixApply_one]
  refine ⟨fun x y hxy ↦ ?_, hsurj, Set.ext fun z ↦ ⟨fun ⟨x, hx⟩ ↦ hrange ▸
    ⟨eDbl.invHom.apply L x, by rwa [← TModule.Hom.apply_comp]⟩, fun hz ↦ ?_⟩⟩
  · rw [TModule.Hom.apply_comp, TModule.Hom.apply_comp] at hxy; rw [← hle x, ← hle y, hinj hxy]
  · rcases hrange.symm ▸ hz with ⟨y, rfl⟩; refine ⟨eDbl.toHom.apply L y, ?_⟩
    rw [TModule.Hom.apply_comp]; simp [← TModule.matrixApply_mul, eDbl.left_inv,
      TModule.matrixApply_one]

end CartierNishiSufficiency
end Papers.arxiv_2606_14399
end
