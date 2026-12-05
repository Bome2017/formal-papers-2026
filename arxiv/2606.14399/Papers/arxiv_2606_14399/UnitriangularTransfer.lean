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
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Unitriangular Inner-Biderivation Transfer for Double Duals

This module proves the exact invariance of the inner-biderivation criterion under unitriangular
shifts $\delta_0 \in \mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ (`inDerIn_dblDual_of_inDerIn`)
used in the proof of Theorem 6.3 (`thm:main`) of `arXiv:2606.14399`.

## Main declarations

* `Papers.arxiv_2606_14399.inDerIn_dblDual_of_inDerIn`

## Source correspondence

* `DDC.tex:960-990, 1020-1026`: `dualBideriv_of_inDerIn`, `inDerIn_dblDual_of_inDerIn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

section PfvHelper

private def pfvLocal (F : Type u) (L : Type w) [Field F] [Fintype F] [Field L] [Algebra F L]
    (m : ℕ) (v : Fin m → L) : FrobeniusSkewPoly F L :=
  ∑ i : Fin m, C (v i) * X ^ (i.1 + 1)

private lemma coeff_pfvLocal (F : Type u) (L : Type w) [Field F] [Fintype F] [Field L] [Algebra F L]
    {m : ℕ} (v : Fin m → L) (n : ℕ) :
    (pfvLocal F L m v).coeff n = if h : 0 < n ∧ n - 1 < m then v ⟨n - 1, h.2⟩ else 0 := by
  dsimp [pfvLocal]; rw [finsetSum_coeff]
  simp_rw [C_mul_X_pow_eq_monomial, coeff_monomial]; split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n - 1, hn.2⟩ (fun _ _ hi ↦ by
        split_ifs <;> [exact absurd (Fin.ext (by dsimp; omega)) hi; rfl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Nat.sub_add_cancel hn.1]
  · exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> first | omega | rfl

private lemma pfvLocal_natDegree_lt (F : Type u) (L : Type w) [Field F] [Fintype F] [Field L]
    [Algebra F L] {m : ℕ} (v : Fin m → L) : (pfvLocal F L m v).natDegree < m + 1 :=
  Nat.lt_succ_of_le (natDegree_le_iff.mpr fun _ _ ↦ by
    rw [coeff_pfvLocal]; split_ifs <;> first | omega | rfl)

end PfvHelper

section UnitriangularDerIn

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma fsp_ext {R : Type w} [CommRing R] [Algebra F R] {p q : FrobeniusSkewPoly F R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h

private lemma bc_pos {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree := by
  rw [natDegree_baseChangeAlgHom]; exact ψ.pos_rank

private lemma bc_rank {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f hpos).rank = ψ.rank := by
  rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
    ← DrinfeldModule.rank_def]

private lemma algMap_frobPow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (a : K) :
    (Algebra.algHom F K L) (frobPow F K k a) = frobPow F L k ((Algebra.algHom F K L) a) := by
  rw [frobPow_apply, frobPow_apply, map_pow]

private lemma eval_C_mul (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (a : K) (p : FrobeniusSkewPoly F K) (x : L) :
    evalLinearHom F K L (C a * p) x = (Algebra.algHom F K L) a * evalLinearHom F K L p x := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C]; rfl

private lemma evalLinearHom_X_pow_local (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (n : ℕ) (x : L) :
    evalLinearHom F K L (X ^ n) x = x ^ (Nat.card F ^ n) := by
  induction n with | zero => simp | succ k ih =>
    rw [pow_succ', map_mul]
    change evalLinearHom F K L X (evalLinearHom F K L (X ^ k) x) = _
    rw [evalLinearHom_X, ih, pow_succ, pow_mul]

private lemma coeff_X_pow_mul_local {L : Type w} [Field L] [Algebra F L] (k : ℕ)
    (p : FrobeniusSkewPoly F L) (n : ℕ) :
    (X ^ k * p).coeff n = if k ≤ n then frobPow F L k (p.coeff (n - k)) else 0 := by
  induction k generalizing n with | zero => simp | succ k ih =>
    rw [pow_succ', mul_assoc]; cases n with
    | zero => simp [coeff_X_mul_zero]
    | succ m =>
      rw [coeff_X_mul_succ, ih m]; simp [frobPow_add, frobPow_one, Nat.succ_sub_succ_eq_sub,
        FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card]

private noncomputable def riSeq (u : FrobeniusSkewPoly F K) (j n : ℕ) : FrobeniusSkewPoly F K :=
  if j + 1 ≤ n then C (-(frobPow F K (j + 1) (u.coeff (n - (j + 1))))) else 0

private lemma riSeq_eq_zero (u : FrobeniusSkewPoly F K) (j n : ℕ)
    (hn : j + 1 + u.natDegree < n) : riSeq u j n = 0 := by
  dsimp [riSeq]; split_ifs with h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, neg_zero, C.map_zero]
  · rfl

private def drSymbStep {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : ℕ)
    (P : ℕ → FrobeniusSkewPoly F K) (n : ℕ) : FrobeniusSkewPoly F K :=
  let k := d - ψ₂.rank
  let M := C ((frobPow F K k ψ₂.leadCoeff)⁻¹) * P d
  P n - (if k ≤ n ∧ n - k ≤ ψ₂.rank then C (frobPow F K k (ψ₂.atT.coeff (n - k))) * M else 0)
    + (if n = k then C θ * M else 0) + (if n = k + 1 then X * M else 0)

private def drSymbLoop {θ : K} (ψ₂ : DrinfeldModule F K θ) :
    ℕ → (ℕ → FrobeniusSkewPoly F K) → (ℕ → FrobeniusSkewPoly F K)
  | 0, P => P
  | d + 1, P => if ψ₂.rank ≤ d + 1 then drSymbLoop ψ₂ d (drSymbStep ψ₂ (d + 1) P) else P

private lemma drSymbLoop_coeff_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : ℕ)
    {P : ℕ → FrobeniusSkewPoly F K} (hP0 : P 0 = 0) : drSymbLoop ψ₂ d P 0 = 0 := by
  induction d generalizing P with
  | zero => exact hP0
  | succ d ih =>
    dsimp [drSymbLoop]; split_ifs <;> [refine ih ?_; exact hP0]
    dsimp [drSymbStep]; by_cases hk : d + 1 - ψ₂.rank = 0
    · simp [hk, hP0, ← diffConstAlgHom_eq_coeff_zero, ψ₂.diffConst_eq]
    · simp [hk, show (0 : ℕ) ≠ d + 1 - ψ₂.rank by omega, hP0]

private lemma drSymbLoop_eq_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank) (d : ℕ)
    {P : ℕ → FrobeniusSkewPoly F K} (hP : ∀ m, d < m → P m = 0) {m : ℕ}
    (hm : ψ₂.rank ≤ m) : drSymbLoop ψ₂ d P m = 0 := by
  induction d generalizing P with
  | zero => exact hP m (by omega)
  | succ d ih =>
    dsimp [drSymbLoop]; split_ifs with h <;> [refine ih fun k hk ↦ ?_; exact hP m (by omega)]
    dsimp [drSymbStep]; simp only [show k ≠ d + 1 - ψ₂.rank by omega,
      show k ≠ d + 1 - ψ₂.rank + 1 by omega, ↓reduceIte, add_zero]
    rcases eq_or_lt_of_le (by omega : d + 1 ≤ k) with rfl | hlt
    · have hfp : frobPow F K (d + 1 - ψ₂.rank) ψ₂.leadCoeff ≠ 0 :=
        frobPow_apply F K _ _ ▸ pow_ne_zero _ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂)
      have hlc : ψ₂.atT.coeff ψ₂.rank = ψ₂.leadCoeff := by
        rw [ψ₂.leadCoeff_def, leadingCoeff_def, ψ₂.rank_def]
      simp only [show d + 1 - ψ₂.rank ≤ d + 1 ∧ d + 1 - (d + 1 - ψ₂.rank) ≤ ψ₂.rank by omega,
        and_self, ↓reduceIte]
      rw [show d + 1 - (d + 1 - ψ₂.rank) = ψ₂.rank by omega, hlc, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hfp, C_one, one_mul, sub_self]
    · split_ifs
      · omega
      · simp [hP k hlt]

private def symIpoly (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (N : ℕ) (P : ℕ → FrobeniusSkewPoly F K) (c : L) : FrobeniusSkewPoly F L :=
  ∑ n ∈ Finset.range (N + 1), C (evalLinearHom F K L (P n) c) * X ^ n

private lemma coeff_symIpoly (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (N : ℕ) (P : ℕ → FrobeniusSkewPoly F K) (c : L) (n : ℕ) :
    (symIpoly L N P c).coeff n = if n ≤ N then evalLinearHom F K L (P n) c else 0 := by
  rw [symIpoly, finsetSum_coeff]; simp_rw [C_mul_X_pow_eq_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']; simp

private lemma symIpoly_step (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ₂ : DrinfeldModule F K θ) {d N : ℕ}
    (hd : ψ₂.rank ≤ d) (hdN : d ≤ N) (P : ℕ → FrobeniusSkewPoly F K) (c : L) :
    let f := Algebra.algHom F K L; let k := d - ψ₂.rank
    let μ := evalLinearHom F K L (C ((frobPow F K k ψ₂.leadCoeff)⁻¹) * P d) c
    let u := C μ * X ^ k
    symIpoly L N (drSymbStep ψ₂ d P) c =
      symIpoly L N P c -
        (u * baseChangeAlgHom F K f ψ₂.atT - (C (f θ) + X) * u) := by
  intro f k μ u; refine fsp_ext fun n ↦ ?_
  rw [coeff_sub, coeff_sub, coeff_symIpoly, coeff_symIpoly]
  have hrpos : 0 < ψ₂.rank := ψ₂.rank_def ▸ ψ₂.pos_rank
  have h1 : (u * baseChangeAlgHom F K f ψ₂.atT).coeff n =
      if k ≤ n then μ * frobPow F L k (f (ψ₂.atT.coeff (n - k))) else 0 := by
    dsimp [u]; rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul_local, coeff_baseChangeAlgHom]
    split_ifs <;> simp [f]
  have h2 : ((C (f θ) + X) * u).coeff n =
      (if n = k then f θ * μ else 0) + (if n = k + 1 then μ ^ Nat.card F else 0) := by
    dsimp [u]; rw [add_mul, ← mul_assoc, ← C_mul, ← mul_assoc (X : FrobeniusSkewPoly F L),
      tau_mul_C, frobPow_one, mul_assoc, ← pow_succ', C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial, coeff_add, coeff_monomial, coeff_monomial]
    by_cases h : n = k <;> by_cases h' : n = k + 1 <;> simp [h, h', eq_comm]
  rw [h1, h2]; by_cases hnN : n ≤ N
  · have hev (Q : Prop) [Decidable Q] (p : FrobeniusSkewPoly F K) :
        evalLinearHom F K L (if Q then p else 0) c =
          if Q then evalLinearHom F K L p c else 0 := by split_ifs <;> simp
    have hM1 (a : K) : evalLinearHom F K L
        (C a * (C (frobPow F K (d - ψ₂.rank) ψ₂.leadCoeff)⁻¹ * P d)) c = f a * μ :=
      eval_C_mul L a _ c
    have hM3 : evalLinearHom F K L
        (X * (C (frobPow F K (d - ψ₂.rank) ψ₂.leadCoeff)⁻¹ * P d)) c = μ ^ Nat.card F := by
      rw [map_mul, mul_apply_eq_comp, evalLinearHom_X]
    have hfp_f (r : ℕ) (a : K) :
        f (frobPow F K r a) = frobPow F L r ((Algebra.algHom F K L) a) := algMap_frobPow L r a
    dsimp [k]; simp only [hnN, ↓reduceIte, drSymbStep, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, hev, hM1, hM3, hfp_f]
    by_cases hle : n - (d - ψ₂.rank) ≤ ψ₂.rank
    · by_cases hk : d - ψ₂.rank ≤ n <;> simp only [hk, hle, and_self, false_and, ↓reduceIte] <;>
        split_ifs <;> first | omega | ((try dsimp [f]); ring)
    · have hklt : ψ₂.atT.natDegree < n - (d - ψ₂.rank) := by rw [← ψ₂.rank_def]; omega
      simp [hle, coeff_eq_zero_of_natDegree_lt hklt, show n ≠ d - ψ₂.rank by omega,
        show n ≠ d - ψ₂.rank + 1 by omega]
  · have hlt : ψ₂.atT.natDegree < n - k := by rw [← ψ₂.rank_def]; omega
    simp [hnN, show n ≠ k by dsimp [k]; omega, show n ≠ k + 1 by dsimp [k]; omega,
      coeff_eq_zero_of_natDegree_lt hlt]

private lemma symIpoly_loop (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ₂ : DrinfeldModule F K θ) {d N : ℕ}
    (hdN : d ≤ N) (P : ℕ → FrobeniusSkewPoly F K) (c : L) :
    ∃ u : FrobeniusSkewPoly F L,
      symIpoly L N P c - symIpoly L N (drSymbLoop ψ₂ d P) c =
        u * baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT -
          (C ((Algebra.algHom F K L) θ) + X) * u := by
  induction d generalizing P with
  | zero => exact ⟨0, by simp [drSymbLoop]⟩
  | succ d ih =>
    by_cases h : ψ₂.rank ≤ d + 1
    · obtain ⟨u_ih, huh⟩ := ih (by omega) (drSymbStep ψ₂ (d + 1) P)
      refine ⟨C (evalLinearHom F K L (C (frobPow F K (d + 1 - ψ₂.rank) ψ₂.leadCoeff)⁻¹ *
          P (d + 1)) c) * X ^ (d + 1 - ψ₂.rank) + u_ih, ?_⟩
      rw [show drSymbLoop ψ₂ (d + 1) P = drSymbLoop ψ₂ d (drSymbStep ψ₂ (d + 1) P) by
          simp [drSymbLoop, h],
        ← sub_add_sub_cancel (symIpoly L N P c) (symIpoly L N (drSymbStep ψ₂ (d + 1) P) c),
        huh, symIpoly_step L ψ₂ h hdN P c]
      simp only [add_mul, mul_add]; abel
    · exact ⟨0, by simp [drSymbLoop, h]⟩

private def drSymbMat {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (u : FrobeniusSkewPoly F K) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K) :=
  let N := max (ψ₁.rank + u.natDegree) ψ₂.rank
  Matrix.of fun i j ↦ drSymbLoop ψ₂ N (riSeq u j.1) (i.1 + 1)

private lemma dd_actX_sub_local (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (v : Fin (ψ.rank - 1) → L) :
    let f := Algebra.algHom F K L
    let u : FrobeniusSkewPoly F L :=
      C ((v ⟨ψ.rank - 2, by omega⟩) ^ Nat.card F / f ψ.leadCoeff)
    pfvLocal F L (ψ.rank - 1) ((dualDrinfeld ψ).pointAction L Polynomial.X v) -
        (C (f θ) + X) * pfvLocal F L (ψ.rank - 1) v =
      (-u) * baseChangeAlgHom F K f ψ.atT - (C (f θ) + X) * (-u) := by
  intro f u; let last : Fin (ψ.rank - 1) := ⟨ψ.rank - 2, by omega⟩
  let c := v last; let μ := c ^ Nat.card F / f ψ.leadCoeff
  have hAlg (x : K) : algebraMap K L x = f x := rfl
  have haR : f ψ.leadCoeff ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr
    (DrinfeldModule.leadCoeff_ne_zero F K ψ)
  have hact (i : Fin (ψ.rank - 1)) : (dualDrinfeld ψ).pointAction L Polynomial.X v i =
      f θ * v i + (if h : 0 < i.1 then (v ⟨i.1 - 1, by omega⟩) ^ Nat.card F else 0) -
        f (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * c ^ Nat.card F +
        (if i.1 = 0 then f ((frobPow F K 1 ψ.leadCoeff)⁻¹) * (c ^ Nat.card F) ^ Nat.card F
          else 0) := by
    simp only [TModule.pointAction_X, TModule.matrixApply_apply, dualDrinfeld_atT]
    have hsplit (m : Fin (ψ.rank - 1)) : evalLinearHom F K L (dualDrinfeldMatrix ψ i m) (v m) =
        (if i = m then f θ * v m else 0) + (if i.1 = m.1 + 1 then (v m) ^ Nat.card F else 0) +
        (if m = last then -f (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * c ^ Nat.card F +
          (if i.1 = 0 then f ((frobPow F K 1 ψ.leadCoeff)⁻¹) * (c ^ Nat.card F) ^ Nat.card F
            else 0) else 0) := by
      rw [dualDrinfeldMatrix_apply]; by_cases hm : m.1 + 1 < ψ.rank - 1
      · simp only [hm, ↓reduceIte, show m ≠ last from fun h ↦ by subst h; dsimp [last] at hm; omega,
          map_add, LinearMap.add_apply, apply_ite (evalLinearHom F K L · (v m)), map_zero,
          LinearMap.zero_apply, evalLinearHom_C, evalLinearHom_X, Fin.ext_iff, add_zero, f]; rfl
      · obtain rfl : m = last := Fin.ext (by have := m.isLt; dsimp [last]; omega)
        have hne : i.1 ≠ last.1 + 1 := by have := i.isLt; dsimp [last]; omega
        simp only [hm, ↓reduceIte, hne,
          show i.1 = ψ.rank - 2 ↔ i = last from by simp [Fin.ext_iff, last], add_zero, map_add,
          map_sub, LinearMap.add_apply, LinearMap.sub_apply, eval_C_mul, evalLinearHom_X, c, f]
        by_cases h1 : i = last
        · subst h1; by_cases h0 : last.1 = 0
          · simp only [h0, ↓reduceIte, pow_two, map_mul, mul_apply_eq_comp, evalLinearHom_C,
              evalLinearHom_X, hAlg]
            ring
          · simp only [h0, ↓reduceIte, map_zero, LinearMap.zero_apply, evalLinearHom_C, hAlg]
            ring
        · by_cases h0 : i.1 = 0
          · simp only [h1, h0, ↓reduceIte, pow_two, map_mul, mul_apply_eq_comp, evalLinearHom_C,
              evalLinearHom_X, hAlg, map_zero, LinearMap.zero_apply]
            ring
          · simp only [h1, h0, ↓reduceIte, map_zero, LinearMap.zero_apply]
            ring
    have hS2 : (∑ m : Fin (ψ.rank - 1), if i.1 = m.1 + 1 then (v m) ^ Nat.card F else 0) =
        if h : 0 < i.1 then (v ⟨i.1 - 1, by omega⟩) ^ Nat.card F else 0 := by
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩ (fun _ _ hm ↦ by
            split_ifs <;> [exact absurd (Fin.ext (by dsimp; omega)) hm; rfl])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Nat.sub_add_cancel hi]
      · exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> first | omega | rfl
    rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hS2]; simp only [Finset.mem_univ, ↓reduceIte]; ring
  refine fsp_ext fun n ↦ ?_
  have hr1 : ((-u) * baseChangeAlgHom F K f ψ.atT).coeff n = -(μ * f (ψ.atT.coeff n)) := by
    rw [show (-u : FrobeniusSkewPoly F L) = C (-μ) from by simp [u, μ, c, last], coeff_C_mul,
      coeff_baseChangeAlgHom, neg_mul]
  have hr2 : ((C (f θ) + X) * (-u)).coeff n =
      -(if n = 0 then f θ * μ else 0) - (if n = 1 then μ ^ Nat.card F else 0) := by
    rw [mul_neg, coeff_neg, show u = C μ from by simp [u, μ, c, last], add_mul, ← C_mul,
      tau_mul_C, frobPow_one, coeff_add, coeff_C, ← pow_one (X : FrobeniusSkewPoly F L),
      C_mul_X_pow_eq_monomial, coeff_monomial]; split_ifs <;> first | omega | ring
  rw [coeff_sub, coeff_sub, hr1, hr2, add_mul, coeff_add, coeff_C_mul,
    ← pow_one (X : FrobeniusSkewPoly F L), coeff_X_pow_mul_local]; simp_rw [coeff_pfvLocal]
  by_cases hn0 : n = 0
  · subst hn0; simp [ψ.diffConst_eq ▸ (diffConstAlgHom_eq_coeff_zero F K ψ.atT).symm, mul_comm]
  · by_cases hnlt : n < ψ.rank
    · have hact' := hact ⟨n - 1, by omega⟩
      simp only [show n - 1 < ψ.rank - 1 by omega, Nat.pos_of_ne_zero hn0, and_self, ↓reduceDIte]
      by_cases hn1 : n = 1
      · subst hn1; simp only [Nat.sub_self, lt_self_iff_false, ↓reduceDIte, hact', ↓reduceIte,
          false_and, map_zero, map_div₀, map_inv₀, frobPow_one, map_pow]
        dsimp [μ]; rw [div_pow]; field_simp; ring
      · simp only [show 1 ≤ n by omega, ↓reduceIte, show 0 < n - 1 ∧ n - 1 - 1 < ψ.rank - 1 by
          omega, ↓reduceDIte, hact', show n - 1 ≠ 0 by omega, hn0, hn1,
          show n - 1 + 1 = n by omega, frobPow_one, map_div₀]; dsimp [μ]; field_simp; ring
    · by_cases hneq : n = ψ.rank
      · subst hneq; have hlc : ψ.atT.coeff ψ.rank = ψ.leadCoeff := by
          rw [ψ.leadCoeff_def, leadingCoeff_def, ψ.rank_def]
        simp only [show ¬(0 < ψ.rank ∧ ψ.rank - 1 < ψ.rank - 1) by omega, ↓reduceDIte,
          show 1 ≤ ψ.rank by omega, ↓reduceIte, show 0 < ψ.rank - 1 ∧ ψ.rank - 1 - 1 < ψ.rank - 1
          by omega, show (⟨ψ.rank - 1 - 1, by omega⟩ : Fin (ψ.rank - 1)) = last from
          Fin.ext (by dsimp [last]; omega), hlc, show ψ.rank ≠ 0 by omega,
          show ψ.rank ≠ 1 by omega, frobPow_one]; dsimp [μ, c]; rw [div_mul_cancel₀ _ haR]; ring
      · have hq0 : ψ.atT.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [← ψ.rank_def]; omega)
        simp only [show ¬(0 < n ∧ n - 1 < ψ.rank - 1) by omega, ↓reduceDIte, show ¬(0 < n - 1 ∧
          n - 1 - 1 < ψ.rank - 1) by omega, hq0, hn0, show n ≠ 1 by omega, ↓reduceIte, map_zero,
          mul_zero, sub_zero, zero_sub, neg_zero]; split_ifs <;> simp

private lemma dualBideriv_of_inDerIn {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) (u : FrobeniusSkewPoly F K) :
    drSymbMat ψ₁ ψ₂ u * (dualDrinfeld ψ₁).atT - (dualDrinfeld ψ₂).atT * drSymbMat ψ₁ ψ₂ u =
      dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u) := by
  let L := AlgebraicClosure K; have : Infinite L := infinite_of_isAlgClosed L
  let f := Algebra.algHom F K L
  have hAlg (x : K) : algebraMap K L x = f x := rfl
  let hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree := bc_pos ψ₂ f
  let ψ₂L := ψ₂.baseChange f hpos₂
  have hr₂L : 2 ≤ ψ₂L.rank := by rw [bc_rank]; exact hr₂
  let M := drSymbMat ψ₁ ψ₂ u
  let D₁ := (dualDrinfeld ψ₁).atT; let D₂ := (dualDrinfeld ψ₂).atT
  have hdiff₀ : diffConstAlgHom F K (u * ψ₂.atT - ψ₁.atT * u) = 0 := by
    simp only [map_sub, map_mul, ψ₂.diffConst_eq, ψ₁.diffConst_eq]; ring
  have hm_rem (j : Fin (ψ₁.rank - 1)) (c : L) :
      remModDrinfeld ψ₂L hr₂L (-(C c * X ^ (j.1 + 1)) * baseChangeAlgHom F K f u) =
        pfvLocal F L (ψ₂.rank - 1) (fun i ↦ evalLinearHom F K L (M i j) c) := by
    let N := max (ψ₁.rank + u.natDegree) ψ₂.rank
    let Pj := drSymbLoop ψ₂ N (riSeq u j.1)
    have hPj0 : Pj 0 = 0 := drSymbLoop_coeff_zero ψ₂ N (by simp [riSeq])
    have hPjg : ∀ m, ψ₂.rank ≤ m → Pj m = 0 := fun m hm ↦
      drSymbLoop_eq_zero ψ₂ hr₂ N (fun m' hm' ↦ riSeq_eq_zero u j.1 m' (by
        have := j.isLt; omega)) hm
    have hpf : pfvLocal F L (ψ₂.rank - 1) (fun i ↦ evalLinearHom F K L (M i j) c) =
        symIpoly L N Pj c := by
      refine fsp_ext fun n ↦ ?_; rw [coeff_pfvLocal, coeff_symIpoly]
      split_ifs with hn hnN hnN'
      · have hj1 : M ⟨n - 1, hn.2⟩ j = Pj n := by
          dsimp [M, drSymbMat, Pj]; rw [Nat.sub_add_cancel hn.1]
        exact congrArg (evalLinearHom F K L · c) hj1
      · exact absurd (show n ≤ N by omega) hnN
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp [hPj0]
        · simp [hPjg n (by omega)]
      · rfl
    have hinit : symIpoly L N (riSeq u j.1) c =
        -(C c * X ^ (j.1 + 1)) * baseChangeAlgHom F K f u := by
      refine fsp_ext fun n ↦ ?_
      rw [coeff_symIpoly, neg_mul, coeff_neg, mul_assoc, coeff_C_mul, coeff_X_pow_mul_local,
        coeff_baseChangeAlgHom]
      by_cases hjn : j.1 + 1 ≤ n
      · have hmul : evalLinearHom F K L (C (-(frobPow F K (j.1 + 1) (u.coeff (n - (j.1 + 1))))))
            c = -(c * frobPow F L (j.1 + 1) (f (u.coeff (n - (j.1 + 1))))) := by
          rw [evalLinearHom_C, map_neg, hAlg, algMap_frobPow]; ring
        by_cases hnN : n ≤ N
        · simp only [hnN, ↓reduceIte, riSeq, hjn, hmul]
        · have hut : u.natDegree < n - (j.1 + 1) := by have := j.isLt; omega
          simp [hnN, coeff_eq_zero_of_natDegree_lt hut]
      · simp [riSeq, hjn]
    obtain ⟨q, hq⟩ := symIpoly_loop L ψ₂ (le_rfl : N ≤ N) (riSeq u j.1) c
    have hdeg : (pfvLocal F L (ψ₂.rank - 1) (fun i ↦ evalLinearHom F K L (M i j) c)).natDegree <
        ψ₂L.rank := by
      rw [bc_rank]; exact (pfvLocal_natDegree_lt F L _).trans_le (by omega)
    refine (eq_quotModDrinfeld_and_remModDrinfeld ψ₂L hr₂L q _ hdeg ?_).2.symm
    dsimp [ψ₂L]; rw [DrinfeldModule.baseChange_atT, hpf, ← hinit, ← hq]; abel
  have hcol (j : Fin (ψ₁.rank - 1)) (c : L) :
      pfvLocal F L (ψ₂.rank - 1) (fun i ↦ evalLinearHom F K L ((M * D₁ - D₂ * M) i j) c) =
        pfvLocal F L (ψ₂.rank - 1)
          (fun i ↦ evalLinearHom F K L (dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u) i j) c) := by
    let D : FrobeniusSkewPoly F L := C (f θ) + X
    have hrem_pfv (g : Fin (ψ₂.rank - 1) → L) :
        remModDrinfeld ψ₂L hr₂L (pfvLocal F L (ψ₂.rank - 1) g) = pfvLocal F L (ψ₂.rank - 1) g := by
      have hdeg : (pfvLocal F L (ψ₂.rank - 1) g).natDegree < ψ₂L.rank := by
        rw [bc_rank]; exact (pfvLocal_natDegree_lt F L _).trans_le (by omega)
      exact (eq_quotModDrinfeld_and_remModDrinfeld ψ₂L hr₂L 0 _ hdeg (by simp)).2.symm
    have hrem_mul (a b : FrobeniusSkewPoly F L) (h : remModDrinfeld ψ₂L hr₂L a = b) :
        remModDrinfeld ψ₂L hr₂L (D * a) = remModDrinfeld ψ₂L hr₂L (D * b) := by
      let q := quotModDrinfeld ψ₂L hr₂L a
      have ha : a = (q * ψ₂L.atT - D * q) + b := by
        rw [← h]; exact (quotModDrinfeld_add_remModDrinfeld ψ₂L hr₂L a).symm
      rw [ha, mul_add, mul_sub, ← mul_assoc D q ψ₂L.atT, remModDrinfeld_add,
        remModDrinfeld_inner ψ₂L hr₂L (D * q), zero_add]
    have hrem_sum (s : Finset (Fin (ψ₁.rank - 1)))
        (g : Fin (ψ₁.rank - 1) → FrobeniusSkewPoly F L) :
        remModDrinfeld ψ₂L hr₂L (∑ x ∈ s, g x) = ∑ x ∈ s, remModDrinfeld ψ₂L hr₂L (g x) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [remModDrinfeld_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, remModDrinfeld_add, ih, Finset.sum_insert ha]
    let v : Fin (ψ₂.rank - 1) → L := fun r ↦ evalLinearHom F K L (M r j) c
    have hD2M (i : Fin (ψ₂.rank - 1)) : evalLinearHom F K L ((D₂ * M) i j) c =
        (dualDrinfeld ψ₂).pointAction L Polynomial.X v i := by
      rw [Matrix.mul_apply, map_sum, LinearMap.sum_apply, TModule.pointAction_X,
        TModule.matrixApply_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, mul_apply_eq_comp]
    have hrem_D2M : remModDrinfeld ψ₂L hr₂L (pfvLocal F L (ψ₂.rank - 1) (fun i ↦
        evalLinearHom F K L ((D₂ * M) i j) c)) =
        remModDrinfeld ψ₂L hr₂L (D * (-(C c * X ^ (j.1 + 1)) * baseChangeAlgHom F K f u)) := by
      simp_rw [hD2M]
      have hact := dd_actX_sub_local L ψ₂ hr₂ v
      let uv : FrobeniusSkewPoly F L :=
        C ((v ⟨ψ₂.rank - 2, by omega⟩) ^ Nat.card F / f ψ₂.leadCoeff)
      have hsplit_v : pfvLocal F L (ψ₂.rank - 1) ((dualDrinfeld ψ₂).pointAction L Polynomial.X v) =
          D * pfvLocal F L (ψ₂.rank - 1) v + ((-uv) * ψ₂L.atT - D * (-uv)) := by
        dsimp [ψ₂L, D, uv]; rw [DrinfeldModule.baseChange_atT, ← hact]; abel
      rw [hsplit_v, remModDrinfeld_add, remModDrinfeld_inner, add_zero]
      exact (hrem_mul _ _ (hm_rem j c)).symm
    have heval_C_X (p : FrobeniusSkewPoly F K) (a : K) (k : ℕ) (x : L) :
        evalLinearHom F K L (p * (C a * X ^ k)) x =
          evalLinearHom F K L p (f a * frobPow F L k x) := by
      rw [map_mul, mul_apply_eq_comp]; congr 1
      rw [map_mul, mul_apply_eq_comp, evalLinearHom_C, evalLinearHom_X_pow_local, frobPow_apply]
      rfl
    have heval_X (p : FrobeniusSkewPoly F K) (x : L) :
        evalLinearHom F K L (p * X) x = evalLinearHom F K L p (frobPow F L 1 x) := by
      rw [map_mul, mul_apply_eq_comp, evalLinearHom_X, frobPow_one]
    have hpfv_add (g₁ g₂ : Fin (ψ₂.rank - 1) → L) :
        pfvLocal F L (ψ₂.rank - 1) (fun i ↦ g₁ i + g₂ i) =
          pfvLocal F L (ψ₂.rank - 1) g₁ + pfvLocal F L (ψ₂.rank - 1) g₂ := by
      simp [pfvLocal, map_add, add_mul, Finset.sum_add_distrib]
    have hpfv_sub (g₁ g₂ : Fin (ψ₂.rank - 1) → L) :
        pfvLocal F L (ψ₂.rank - 1) (fun i ↦ g₁ i - g₂ i) =
          pfvLocal F L (ψ₂.rank - 1) g₁ - pfvLocal F L (ψ₂.rank - 1) g₂ := by
      simp [pfvLocal, map_sub, sub_mul, Finset.sum_sub_distrib]
    have hpfv_sum (s : Finset (Fin (ψ₁.rank - 1))) (g : Fin (ψ₁.rank - 1) → Fin (ψ₂.rank - 1) → L) :
        pfvLocal F L (ψ₂.rank - 1) (fun i ↦ ∑ x ∈ s, g x i) =
          ∑ x ∈ s, pfvLocal F L (ψ₂.rank - 1) (g x) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [pfvLocal]
      | insert a s ha ih => simp [Finset.sum_insert ha, hpfv_add, ih]
    conv_lhs => rw [← hrem_pfv _]
    conv_rhs => rw [← hrem_pfv _]
    have hsplit_lhs : (fun i ↦ evalLinearHom F K L ((M * D₁ - D₂ * M) i j) c) =
        fun i ↦ evalLinearHom F K L ((M * D₁) i j) c - evalLinearHom F K L ((D₂ * M) i j) c :=
      funext fun _ ↦ by simp
    rw [hsplit_lhs, hpfv_sub, remModDrinfeld_sub, hrem_D2M]
    by_cases hj : j.1 + 1 < ψ₁.rank - 1
    · let j' : Fin (ψ₁.rank - 1) := ⟨j.1 + 1, hj⟩
      have hMD1 (i : Fin (ψ₂.rank - 1)) :
          evalLinearHom F K L ((M * D₁) i j) c =
            evalLinearHom F K L (M i j) (f θ * c) +
              evalLinearHom F K L (M i j') (frobPow F L 1 c) := by
        rw [Matrix.mul_apply, map_sum, LinearMap.sum_apply]
        have hterm (k : Fin (ψ₁.rank - 1)) :
            evalLinearHom F K L (M i k * D₁ k j) c =
              (if k = j then evalLinearHom F K L (M i j) (f θ * c) else 0) +
              (if k = j' then evalLinearHom F K L (M i j') (frobPow F L 1 c) else 0) := by
          dsimp [D₁]; rw [dualDrinfeld_atT, dualDrinfeldMatrix_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          by_cases hk1 : k = j <;> by_cases hk2 : k = j'
          · exfalso; have := congrArg Fin.val (hk1.symm.trans hk2); dsimp [j'] at this; omega
          · have hne_jj : j.1 ≠ j.1 + 1 := by omega
            simp only [hk1, show j ≠ j' from fun h ↦ hk2 (hk1.trans h), hne_jj, ↓reduceIte,
              add_zero]
            have h00 : (C θ : FrobeniusSkewPoly F K) = C θ * X ^ 0 := by simp
            rw [h00, heval_C_X (M i j) θ 0 c]; simp
          · have heq_j' : j'.1 = j.1 + 1 := rfl
            simp only [hk2, show j' ≠ j from fun h ↦ hk1 (hk2.trans h), heq_j',
              show j.1 + 1 ≠ j.1 by omega, ↓reduceIte, zero_add]
            exact heval_X (M i j') c
          · simp [hk1, hk2, show k.1 ≠ j.1 from fun h ↦ hk1 (Fin.ext h),
              show k.1 ≠ j.1 + 1 from fun h ↦ hk2 (Fin.ext h)]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']; simp
      simp_rw [hMD1]; rw [hpfv_add, remModDrinfeld_add, hrem_pfv, hrem_pfv,
        ← hm_rem j (f θ * c), ← hm_rem j' (frobPow F L 1 c), ← remModDrinfeld_add,
        ← remModDrinfeld_sub]
      have hD_cancel :
          (-(C (f θ * c) * X ^ (j.1 + 1)) * baseChangeAlgHom F K f u +
            -(C (frobPow F L 1 c) * X ^ (j'.1 + 1)) * baseChangeAlgHom F K f u) -
            D * (-(C c * X ^ (j.1 + 1)) * baseChangeAlgHom F K f u) = 0 := by
        rw [← add_mul, ← mul_assoc D, ← sub_mul]
        convert zero_mul (baseChangeAlgHom F K f u) using 2
        dsimp [D, j']
        rw [mul_neg, add_mul, ← mul_assoc (C (f θ)), ← C_mul, ← mul_assoc X, tau_mul_C,
          mul_assoc (C _), ← pow_succ', frobPow_one]
        abel
      rw [hD_cancel, remModDrinfeld_zero]
      have h0 : pfvLocal F L (ψ₂.rank - 1)
          (fun i ↦ evalLinearHom F K L (dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u) i j) c) =
          0 := by
        simp [pfvLocal, dualBideriv_eq_zero_of_ne_last _ _ _ _ j hj]
      rw [h0, remModDrinfeld_zero]
    · have hj_eq : j = ⟨ψ₁.rank - 2, by have := j.isLt; omega⟩ :=
        Fin.ext (by have := j.isLt; dsimp; omega)
      rw [hj_eq]
      have hMD1 (i : Fin (ψ₂.rank - 1)) :
          evalLinearHom F K L ((M * D₁) i ⟨ψ₁.rank - 2, by omega⟩) c =
            evalLinearHom F K L (M i ⟨ψ₁.rank - 2, by omega⟩) (f θ * c) -
              (∑ k : Fin (ψ₁.rank - 1), evalLinearHom F K L (M i k)
                (f (ψ₁.atT.coeff (k.1 + 1) / ψ₁.leadCoeff) * frobPow F L 1 c)) +
              evalLinearHom F K L (M i ⟨0, by omega⟩)
                (f ((frobPow F K 1 ψ₁.leadCoeff)⁻¹) * frobPow F L 2 c) := by
        rw [Matrix.mul_apply, map_sum, LinearMap.sum_apply]
        have hterm (k : Fin (ψ₁.rank - 1)) :
            evalLinearHom F K L (M i k * D₁ k ⟨ψ₁.rank - 2, by omega⟩) c =
              (if k = ⟨ψ₁.rank - 2, by omega⟩ then
                evalLinearHom F K L (M i ⟨ψ₁.rank - 2, by omega⟩) (f θ * c) else 0) -
              evalLinearHom F K L (M i k)
                (f (ψ₁.atT.coeff (k.1 + 1) / ψ₁.leadCoeff) * frobPow F L 1 c) +
              (if k = ⟨0, by omega⟩ then evalLinearHom F K L (M i ⟨0, by omega⟩)
                (f ((frobPow F K 1 ψ₁.leadCoeff)⁻¹) * frobPow F L 2 c) else 0) := by
          dsimp [D₁]; rw [dualDrinfeld_atT, dualDrinfeldMatrix_apply]
          simp only [show ¬((⟨ψ₁.rank - 2, by omega⟩ : Fin (ψ₁.rank - 1)).1 + 1 < ψ₁.rank - 1)
            by dsimp; omega, ↓reduceIte]
          rw [mul_add, mul_sub, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
          congr 1
          · congr 1
            · by_cases hk : k.1 = ψ₁.rank - 2
              · simp only [show k = ⟨ψ₁.rank - 2, by omega⟩ from Fin.ext hk, ↓reduceIte]
                have h00 : (C θ : FrobeniusSkewPoly F K) = C θ * X ^ 0 := by simp
                rw [h00, heval_C_X (M i _) θ 0 c]; simp
              · simp [hk, show k ≠ ⟨ψ₁.rank - 2, by omega⟩ from fun h ↦ hk (congrArg Fin.val h)]
            · rw [← pow_one (X : FrobeniusSkewPoly F K)]; exact heval_C_X _ _ 1 c
          · by_cases hk0 : k.1 = 0
            · simp only [show k = ⟨0, by omega⟩ from Fin.ext hk0, ↓reduceIte]
              exact heval_C_X (M i ⟨0, by omega⟩) ((frobPow F K 1 ψ₁.leadCoeff)⁻¹) 2 c
            · simp [hk0, show k ≠ ⟨0, by omega⟩ from fun h ↦ hk0 (congrArg Fin.val h)]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
      simp_rw [hMD1]; rw [hpfv_add, hpfv_sub, hpfv_sum, remModDrinfeld_add, remModDrinfeld_sub,
        hrem_sum Finset.univ _, hrem_pfv, hrem_pfv]
      simp_rw [hrem_pfv]
      rw [← hm_rem ⟨ψ₁.rank - 2, by omega⟩ (f θ * c),
        ← hm_rem ⟨0, by omega⟩ (f ((frobPow F K 1 ψ₁.leadCoeff)⁻¹) * frobPow F L 2 c)]
      simp_rw [fun x ↦ (hm_rem x (f (ψ₁.atT.coeff (x.1 + 1) / ψ₁.leadCoeff) *
        frobPow F L 1 c)).symm]
      rw [← hrem_sum Finset.univ _, ← remModDrinfeld_sub, ← remModDrinfeld_add,
        ← remModDrinfeld_sub]
      let α : L := frobPow F L 1 c / f ψ₁.leadCoeff
      have hα_mul (a : K) : f (a / ψ₁.leadCoeff) * frobPow F L 1 c = α * f a := by
        rw [map_div₀]; dsimp [α]; ring
      have hα_frob : f ((frobPow F K 1 ψ₁.leadCoeff)⁻¹) * frobPow F L 2 c = frobPow F L 1 α := by
        dsimp [α]; rw [map_inv₀, algMap_frobPow, frobPow_apply, frobPow_apply, frobPow_apply,
          frobPow_apply, div_pow, inv_mul_eq_div, pow_one, ← pow_mul, pow_two]
      have ha0 : f ψ₁.leadCoeff ≠ 0 :=
        (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr
          (DrinfeldModule.leadCoeff_ne_zero F K ψ₁)
      have hpoly_eq :
          (-(C (f θ * c) * X ^ (ψ₁.rank - 2 + 1)) -
            ∑ k : Fin (ψ₁.rank - 1), -(C (f (ψ₁.atT.coeff (k.1 + 1) / ψ₁.leadCoeff) *
              frobPow F L 1 c) * X ^ (k.1 + 1)) +
            -(C (f ((frobPow F K 1 ψ₁.leadCoeff)⁻¹) * frobPow F L 2 c) * X ^ (0 + 1))) -
          D * -(C c * X ^ (ψ₁.rank - 2 + 1)) =
          C α * baseChangeAlgHom F K f ψ₁.atT - D * C α := by
        refine fsp_ext fun n ↦ ?_
        have hDr : (D * -(C c * X ^ (ψ₁.rank - 2 + 1))).coeff n =
            -(if n = ψ₁.rank - 1 then f θ * c else 0) -
            (if n = ψ₁.rank then frobPow F L 1 c else 0) := by
          rw [mul_neg, coeff_neg, show ψ₁.rank - 2 + 1 = ψ₁.rank - 1 by omega]
          dsimp [D]; rw [add_mul, ← mul_assoc (C (f θ)), ← C_mul, ← mul_assoc X, tau_mul_C,
            mul_assoc (C _), ← pow_succ', frobPow_one, coeff_add,
            C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
          split_ifs <;> first | omega | simp
        have hR : (C α * baseChangeAlgHom F K f ψ₁.atT - D * C α).coeff n =
            α * f (ψ₁.atT.coeff n) -
              ((if n = 0 then f θ * α else 0) + (if n = 1 then frobPow F L 1 α else 0)) := by
          rw [coeff_sub, coeff_C_mul, coeff_baseChangeAlgHom]; congr 1
          dsimp [D]; rw [add_mul, ← C_mul, tau_mul_C, frobPow_one, coeff_add, coeff_C,
            ← pow_one (X : FrobeniusSkewPoly F L), C_mul_X_pow_eq_monomial, coeff_monomial]
          simp [eq_comm]
        rw [coeff_sub, hDr, hR, coeff_add, coeff_sub, coeff_neg, coeff_neg, finsetSum_coeff]
        simp_rw [coeff_neg, C_mul_X_pow_eq_monomial, coeff_monomial, hα_mul, hα_frob,
          show ψ₁.rank - 2 + 1 = ψ₁.rank - 1 by omega]
        have hsum_k : (∑ k : Fin (ψ₁.rank - 1), -(if k.1 + 1 = n then α * f (ψ₁.atT.coeff (k.1 + 1))
            else 0)) = if 1 ≤ n ∧ n < ψ₁.rank then -(α * f (ψ₁.atT.coeff n)) else 0 := by
          split_ifs with hn
          · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩
              (fun k _ hk ↦ neg_eq_zero.mpr (ite_eq_right_iff.mpr fun h0 ↦
                absurd (Fin.ext (by dsimp; omega)) hk))
              (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
            simp [Nat.sub_add_cancel hn.1]
          · exact Finset.sum_eq_zero fun k _ ↦ neg_eq_zero.mpr (ite_eq_right_iff.mpr fun h0 ↦ by
              have := k.isLt; omega)
        rw [hsum_k]
        rcases lt_trichotomy n ψ₁.rank with hlt | rfl | hgt
        · rcases eq_or_ne n 0 with rfl | hn0
          · have hψ1_0 : f (ψ₁.atT.coeff 0) = f θ := by
              rw [← diffConstAlgHom_eq_coeff_zero, ψ₁.diffConst_eq]
            have hc2 : ψ₁.rank - 1 ≠ 0 := by omega
            have hc3 : (0 : ℕ) ≠ ψ₁.rank - 1 := by omega
            have hc4 : (0 : ℕ) ≠ ψ₁.rank := by omega
            simp [hc2, hc3, hc4, hψ1_0]; ring
          · rcases eq_or_ne n 1 with rfl | hn1
            · have hc1 : (1 ≤ 1 ∧ 1 < ψ₁.rank) ↔ True := iff_of_true ⟨le_rfl, hlt⟩ True.intro
              have hc2 : (1 : ℕ) ≠ ψ₁.rank := by omega
              have h1eq : (ψ₁.rank - 1 = 1) ↔ (1 = ψ₁.rank - 1) := eq_comm
              simp only [hc1, ↓reduceIte, hc2, Nat.zero_add, one_ne_zero, h1eq]
              split_ifs <;> ring
            · have hc1 : (1 ≤ n ∧ n < ψ₁.rank) ↔ True := iff_of_true ⟨by omega, hlt⟩ True.intro
              have hc2 : n ≠ ψ₁.rank := by omega
              have h1eq : (ψ₁.rank - 1 = n) ↔ (n = ψ₁.rank - 1) := eq_comm
              simp only [hc1, ↓reduceIte, hc2, Nat.zero_add, hn0, hn1, Ne.symm hn1, h1eq]
              split_ifs <;> ring
        · have hlc : ψ₁.atT.coeff ψ₁.rank = ψ₁.leadCoeff := by
            rw [ψ₁.leadCoeff_def, leadingCoeff_def, ψ₁.rank_def]
          have hc1 : ¬ (1 ≤ ψ₁.rank ∧ ψ₁.rank < ψ₁.rank) := by omega
          have hc2 : ψ₁.rank - 1 ≠ ψ₁.rank := by omega
          have hc3 : ψ₁.rank ≠ ψ₁.rank - 1 := by omega
          have hc4 : ψ₁.rank ≠ 0 := by omega
          have hc5 : ψ₁.rank ≠ 1 := by omega
          have hc6 : (1 : ℕ) ≠ ψ₁.rank := by omega
          simp only [hc1, ↓reduceIte, hc2, hc3, hc4, hc5, hc6, Nat.zero_add, hlc]
          dsimp [α]; rw [div_mul_cancel₀ _ ha0]; ring
        · have hq0 : ψ₁.atT.coeff n = 0 :=
            coeff_eq_zero_of_natDegree_lt (by rw [← ψ₁.rank_def]; omega)
          have hc1 : ¬ (1 ≤ n ∧ n < ψ₁.rank) := by omega
          have hc2 : ψ₁.rank - 1 ≠ n := by omega
          have hc3 : n ≠ ψ₁.rank - 1 := by omega
          have hc4 : n ≠ ψ₁.rank := by omega
          have hc5 : n ≠ 0 := by omega
          have hc6 : n ≠ 1 := by omega
          have hc7 : (1 : ℕ) ≠ n := by omega
          simp [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hq0]
      rw [← Finset.sum_mul, ← sub_mul, ← add_mul, ← mul_assoc D, ← sub_mul, hpoly_eq]
      have hcomm_id : (C α * baseChangeAlgHom F K f ψ₁.atT - D * C α) * baseChangeAlgHom F K f u =
          -(C α * baseChangeAlgHom F K f (u * ψ₂.atT - ψ₁.atT * u)) +
            ((C α * baseChangeAlgHom F K f u) * ψ₂L.atT -
              D * (C α * baseChangeAlgHom F K f u)) := by
        dsimp [ψ₂L]; rw [DrinfeldModule.baseChange_atT, map_sub, map_mul, map_mul]
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      rw [hcomm_id, remModDrinfeld_add, remModDrinfeld_inner, add_zero]
      dsimp [α]; rw [frobPow_one (F := F) (K := L) c]
      exact (dualBideriv_eval_spec ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u) hr₁ hr₂ hdiff₀ L c).symm
  refine Matrix.ext fun i j ↦ ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_evalLinearHom_eq_zero (F := F) (K := K) L fun c ↦ ?_
  have h0 := congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff (i.1 + 1)) (hcol j c)
  rw [coeff_pfvLocal, coeff_pfvLocal] at h0
  simp only [Nat.succ_pos, Nat.add_sub_cancel, i.isLt, and_self, ↓reduceDIte] at h0
  dsimp [M, D₁, D₂] at h0
  simpa [map_sub] using sub_eq_zero.mpr h0

private noncomputable def wRow0 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank)
    (u : FrobeniusSkewPoly F K) : Fin (ψ₁.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K := fun j ↦
  let p := drSymbMat ψ₁ ψ₂ u ⟨ψ₂.rank - 2, by omega⟩ j
  Finsupp.onFinset (Finset.range (p.natDegree + 2))
    (fun n ↦ if 1 ≤ n then C (frobPow F K 1 (p.coeff (n - 1))) else 0)
    fun n hne ↦ by
      by_contra hn; apply hne; rw [Finset.mem_range, Nat.lt_succ_iff] at hn
      by_cases h1 : 1 ≤ n
      · simp [h1, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n - 1)]
      · simp [h1]

private lemma wRow0_apply {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank)
    (u : FrobeniusSkewPoly F K) (j : Fin (ψ₁.rank - 1)) (n : ℕ) :
    wRow0 ψ₁ ψ₂ hr₂ u j n = if 1 ≤ n then
      C (frobPow F K 1 ((drSymbMat ψ₁ ψ₂ u ⟨ψ₂.rank - 2, by omega⟩ j).coeff (n - 1))) else 0 := by
  let p := drSymbMat ψ₁ ψ₂ u ⟨ψ₂.rank - 2, by omega⟩ j
  let g : ℕ → FrobeniusSkewPoly F K :=
    fun m ↦ if 1 ≤ m then C (frobPow F K 1 (p.coeff (m - 1))) else 0
  have hg : ∀ m, g m ≠ 0 → m ∈ Finset.range (p.natDegree + 2) := fun m hne ↦ by
    by_contra hn; apply hne; rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    by_cases h1 : 1 ≤ m
    · simp [g, h1, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m - 1)]
    · simp [g, h1]
  exact Finsupp.onFinset_apply (s := Finset.range (p.natDegree + 2)) (f := g) (hf := hg) (a := n)

private lemma dd_dblDual_actX_local (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (c : L) :
    let f := Algebra.algHom F K L; let μ := c ^ Nat.card F * f (frobPow F K 1 ψ.leadCoeff)
    let U := -rowV F ψ.rank μ 0
    Matrix.of (fun (_ : Fin 1) (m : Fin (ψ.rank - 1)) ↦ if m.1 + 1 < ψ.rank - 1 then 0 else
        C (evalLinearHom F K L (dblDualDrinfeld ψ).atT c) * X) -
      (C (f θ) + X : FrobeniusSkewPoly F L) • Matrix.of (fun (_ : Fin 1) (m : Fin (ψ.rank - 1)) ↦
        if m.1 + 1 < ψ.rank - 1 then 0 else C c * X) =
      U * ((dualDrinfeld ψ).baseChange f).atT -
        (carlitzTModule F L (f θ)).toTModule.atT * U := by
  intro f μ U; have ha0 : f ψ.leadCoeff ≠ 0 := by simp [DrinfeldModule.leadCoeff_ne_zero]
  have hfp1 : f (frobPow F K 1 ψ.leadCoeff) ≠ 0 := by
    rw [frobPow_apply, map_pow]; exact pow_ne_zero _ ha0
  have hAlg (x : K) : algebraMap K L x = f x := rfl
  have hev : evalLinearHom F K L (dblDualDrinfeld ψ).atT c = f θ * c +
      ∑ j ∈ Finset.Icc 1 ψ.rank, f (ψ.atT.coeff j / ψ.leadCoeff) * frobPow F L (j - 1) μ := by
    have hsum :
        (∑ j ∈ Finset.range (ψ.rank + 1), C (ψ.atT.coeff j) * (X : FrobeniusSkewPoly F K) ^ j) =
          ψ.atT := fsp_ext fun n ↦ by
      rw [finsetSum_coeff]; simp only [C_mul_X_pow_eq_monomial, coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range]; split_ifs with h <;>
        [rfl; exact (coeff_eq_zero_of_natDegree_lt (by rw [← ψ.rank_def]; omega)).symm]
    rw [dblDualDrinfeld_atT, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      evalLinearHom_C, evalLinearHom_C]; conv_lhs => rw [← hsum]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
      show Finset.Ico 1 (ψ.rank + 1) = Finset.Icc 1 ψ.rank from by ext; simp, mul_add,
      show algebraMap K L (ψ.leadCoeff⁻¹) * (evalLinearHom F K L (C (ψ.atT.coeff 0) *
        (X : FrobeniusSkewPoly F K) ^ 0) (algebraMap K L ψ.leadCoeff * c)) = f θ * c by
        simp [evalLinearHom_C, ← diffConstAlgHom_eq_coeff_zero, ψ.diffConst_eq, hAlg]
        field_simp, Finset.mul_sum]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; dsimp only [μ]
    rw [map_mul (evalLinearHom F K L), mul_apply_eq_comp, evalLinearHom_C,
      evalLinearHom_X_pow_local, map_div₀, frobPow_apply, frobPow_apply, map_pow, mul_pow,
      mul_pow, ← pow_mul, ← pow_mul, pow_one]
    simp_rw [← pow_succ', Nat.sub_add_cancel hj1, hAlg]; rw [map_inv₀]; field_simp
  refine Matrix.ext fun i m ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
  have hW := baseChange_innerBideriv_rowW ψ hr f (l := 0) (by omega) μ 0 m
  rw [show rowW F ψ.rank 0 μ 0 = rowV F ψ.rank μ 0 from Matrix.ext fun _ _ ↦ by simp] at hW
  rw [show ((-rowV F ψ.rank μ 0) * ((dualDrinfeld ψ).baseChange f).atT -
      (carlitzTModule F L (f θ)).toTModule.atT * (-rowV F ψ.rank μ 0)) 0 m =
      -((rowV F ψ.rank μ 0 * ((dualDrinfeld ψ).baseChange f).atT -
      (carlitzTModule F L (f θ)).toTModule.atT * rowV F ψ.rank μ 0) 0 m) by
      simp [Matrix.sub_apply]; abel, hW]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    frobPow_zero, sub_self, map_zero, zero_mul, pow_zero, mul_one, Nat.sub_zero, Nat.zero_add]
  by_cases hm : m.1 + 1 < ψ.rank - 1; · simp [hm]
  · simp only [hm, show ¬ (m.1 + 1 < 0) by omega, show m.1 + 1 ≠ 0 by omega, ↓reduceIte, pow_one]
    dsimp only [μ]; rw [mul_div_cancel_right₀ _ hfp1, hev, add_mul, ← mul_assoc, ← C_mul,
      ← mul_assoc (X : FrobeniusSkewPoly F L) _ _, tau_mul_C, frobPow_one, mul_assoc,
      ← pow_two, map_add, add_mul]
    simp only [f, μ, frobPow_one, Nat.card_eq_fintype_card]; abel

private lemma interpRow_wRow0 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank)
    (u : FrobeniusSkewPoly F K) (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (x : L) :
    interpRow (F := F) (K := K) L (wRow0 ψ₁ ψ₂ hr₂ u) x =
      Matrix.of (fun (_ : Fin 1) (m : Fin (ψ₂.rank - 1)) ↦
        if m.1 + 1 < ψ₂.rank - 1 then 0 else C x * X) *
        (drSymbMat ψ₁ ψ₂ u).map (baseChangeAlgHom F K (Algebra.algHom F K L)) := by
  let f := Algebra.algHom F K L
  have hAlg (a : K) : algebraMap K L a = f a := rfl
  let last₂ : Fin (ψ₂.rank - 1) := ⟨ψ₂.rank - 2, by omega⟩
  refine Matrix.ext fun i j ↦ fsp_ext fun n ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [interpRow_apply, coeff_interpSymb, wRow0_apply, Matrix.mul_apply,
    Finset.sum_eq_single last₂
      (fun m _ hm ↦ by
        have hm_lt : m.1 + 1 < ψ₂.rank - 1 := by
          have := m.isLt; have : m.1 ≠ ψ₂.rank - 2 := fun h ↦ hm (Fin.ext h); omega
        rw [Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hm_lt h), zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp only [Matrix.of_apply, show ¬ (last₂.1 + 1 < ψ₂.rank - 1) by dsimp [last₂]; omega,
    ↓reduceIte, Matrix.map_apply]
  rw [mul_assoc (C x), ← pow_one (X : FrobeniusSkewPoly F L), coeff_C_mul,
    coeff_X_pow_mul_local, coeff_baseChangeAlgHom]
  split_ifs with h1
  · rw [evalLinearHom_C, hAlg, algMap_frobPow, frobPow_one]; ring
  · simp

/-- Exact invariance of the inner-biderivation criterion under unitriangular shifts
`δ₀ ∈ Der_in(ψ₂, ψ₁)` (`DDC.tex:960-990`). -/
theorem inDerIn_dblDual_of_inDerIn {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) {δ₀ : FrobeniusSkewPoly F K}
    (hδ₀ : InDerIn ψ₁ ψ₂ δ₀) :
    InDerIn ψ₁ ψ₂
      (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ₀) * C (ψ₂.leadCoeff⁻¹)) := by
  obtain ⟨u, rfl⟩ := (inDerIn_iff ψ₁ ψ₂ δ₀).mp hδ₀
  let P₀ := reduceModDualDrinfeld ψ₁ (wRow0 ψ₁ ψ₂ hr₂ u)
  let M := drSymbMat ψ₁ ψ₂ u
  let D₁ := (dualDrinfeld ψ₁).atT; let D₂ := (dualDrinfeld ψ₂).atT
  have hM : dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u) = M * D₁ - D₂ * M :=
    (dualBideriv_of_inDerIn ψ₁ ψ₂ hr₁ hr₂ u).symm
  have hdbl : dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u)) =
      (dblDualDrinfeld ψ₁).atT * P₀ - P₀ * (dblDualDrinfeld ψ₂).atT := by
    symm; rw [dblDualBideriv_unique_of_inner ψ₁ ψ₂ hr₁ hr₂ _ (diffConst_dualBideriv ψ₁ ψ₂ _) _]
    intro L _ _ _ _ c
    let f := Algebra.algHom F K L
    let D : FrobeniusSkewPoly F L := C (f θ) + X
    have hsmul_mat {m : ℕ} (A : Matrix (Fin 1) (Fin m) (FrobeniusSkewPoly F L)) :
        D • A = (carlitzTModule F L (f θ)).toTModule.atT * A :=
      Matrix.ext fun i k ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, D]
    let μ := c ^ Nat.card F * f (frobPow F K 1 ψ₂.leadCoeff)
    let V := rowV F ψ₂.rank μ 0
    let M_L := M.map (baseChangeAlgHom F K f)
    let D₁L := ((dualDrinfeld ψ₁).baseChange f).atT
    let D₂L := ((dualDrinfeld ψ₂).baseChange f).atT
    let E₀ (x : L) : Matrix (Fin 1) (Fin (ψ₂.rank - 1)) (FrobeniusSkewPoly F L) :=
      Matrix.of fun _ m ↦ if m.1 + 1 < ψ₂.rank - 1 then 0 else C x * X
    let E₁ (x : L) : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L) :=
      Matrix.of fun _ j ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else C x * X
    let c₂ := evalLinearHom F K L (dblDualDrinfeld ψ₂).atT c
    let p₁ := evalLinearHom F K L P₀ c
    have hw0 : ∀ j, wRow0 ψ₁ ψ₂ hr₂ u j 0 = 0 := fun j ↦ by simp [wRow0_apply]
    obtain ⟨U₁, hU₁⟩ := reduceModDualDrinfeld_spec ψ₁ hr₁ (wRow0 ψ₁ ψ₂ hr₂ u) hw0 L c
    obtain ⟨U₂, hU₂⟩ := reduceModDualDrinfeld_spec ψ₁ hr₁ (wRow0 ψ₁ ψ₂ hr₂ u) hw0 L c₂
    have hD2 : E₀ c₂ - D • E₀ c = (-V) * D₂L - (carlitzTModule F L (f θ)).toTModule.atT * (-V) :=
      dd_dblDual_actX_local L ψ₂ hr₂ c
    have hD1 : E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) - D • E₁ p₁ =
        (-rowV F ψ₁.rank (p₁ ^ Nat.card F * f (frobPow F K 1 ψ₁.leadCoeff)) 0) * D₁L -
          (carlitzTModule F L (f θ)).toTModule.atT *
            (-rowV F ψ₁.rank (p₁ ^ Nat.card F * f (frobPow F K 1 ψ₁.leadCoeff)) 0) :=
      dd_dblDual_actX_local L ψ₁ hr₁ p₁
    let V₁ := rowV F ψ₁.rank (p₁ ^ Nat.card F * f (frobPow F K 1 ψ₁.leadCoeff)) 0
    refine ⟨-(V * M_L) + D • U₁ - U₂ + V₁, ?_⟩
    have hΔL : (dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u)).map (baseChangeAlgHom F K f) =
        M_L * D₁L - D₂L * M_L := by
      dsimp [M_L, D₁L, D₂L]; rw [hM]; ext i k
      simp [Matrix.mul_apply, D₁, D₂, TModule.baseChange_atT]
    have hev₁ : evalLinearHom F K L ((dblDualDrinfeld ψ₁).atT * P₀ - P₀ * (dblDualDrinfeld ψ₂).atT)
        c = evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁ - evalLinearHom F K L P₀ c₂ := by
      rw [map_sub, LinearMap.sub_apply, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
    have hE₁ : E₁ (evalLinearHom F K L ((dblDualDrinfeld ψ₁).atT * P₀ -
        P₀ * (dblDualDrinfeld ψ₂).atT) c) =
        E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) - E₁ (evalLinearHom F K L P₀ c₂) := by
      refine Matrix.ext fun i j ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [E₁, Matrix.sub_apply, Matrix.of_apply, hev₁]; split_ifs <;> simp [map_sub, sub_mul]
    have hinterp₁ : E₀ c * M_L = E₁ p₁ + (U₁ * D₁L - D • U₁) := by
      rw [← interpRow_wRow0 ψ₁ ψ₂ hr₂ u L c, hsmul_mat]; rw [← hU₁]; abel
    have hinterp₂ : E₀ c₂ * M_L = E₁ (evalLinearHom F K L P₀ c₂) + (U₂ * D₁L - D • U₂) := by
      rw [← interpRow_wRow0 ψ₁ ψ₂ hr₂ u L c₂, hsmul_mat]; rw [← hU₂]; abel
    have hD_E0 : (D • E₀ c) * M_L = D • (E₀ c * M_L) :=
      Matrix.ext fun i k ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hD2' : V * D₂L = (D • V) + (D • E₀ c) - E₀ c₂ := by
      have h0 : E₀ c₂ - D • E₀ c = -(V * D₂L) + D • V := by
        rw [← hsmul_mat] at hD2
        simpa [Matrix.neg_mul, smul_neg, sub_neg_eq_add] using hD2
      calc V * D₂L = D • V - (-(V * D₂L) + D • V) := by abel
        _ = D • V - (E₀ c₂ - D • E₀ c) := by rw [← h0]
        _ = (D • V) + (D • E₀ c) - E₀ c₂ := by abel
    have hD1' : D • E₁ p₁ = E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) +
        (V₁ * D₁L - D • V₁) := by
      have h0 : E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) - D • E₁ p₁ =
          -(V₁ * D₁L) + D • V₁ := by
        change E₁ _ - D • E₁ p₁ = (-V₁) * D₁L - (carlitzTModule F L (f θ)).toTModule.atT * (-V₁)
          at hD1
        rw [← hsmul_mat] at hD1
        simpa [Matrix.neg_mul, smul_neg, sub_neg_eq_add] using hD1
      calc D • E₁ p₁ = E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) -
            (E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) - D • E₁ p₁) := by abel
        _ = E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) - (-(V₁ * D₁L) + D • V₁) := by
            rw [h0]
        _ = E₁ (evalLinearHom F K L (dblDualDrinfeld ψ₁).atT p₁) + (V₁ * D₁L - D • V₁) := by abel
    have hE1_goal : Matrix.of (fun (_ : Fin 1) (j : Fin (ψ₁.rank - 1)) ↦
        if j.1 + 1 < ψ₁.rank - 1 then 0 else
          C (evalLinearHom F K L ((dblDualDrinfeld ψ₁).atT * P₀ -
            P₀ * (dblDualDrinfeld ψ₂).atT) c) * X) =
        E₁ (evalLinearHom F K L ((dblDualDrinfeld ψ₁).atT * P₀ -
          P₀ * (dblDualDrinfeld ψ₂).atT) c) := rfl
    change -(V * (dualBideriv ψ₁ ψ₂ (u * ψ₂.atT - ψ₁.atT * u)).map (baseChangeAlgHom F K f)) - _ = _
    rw [hΔL, hE1_goal, hE₁, Matrix.mul_sub, ← Matrix.mul_assoc V D₂L M_L, hD2', Matrix.sub_mul,
      Matrix.add_mul, hD_E0, hinterp₁, hinterp₂]
    have hsmul_distrib {n : ℕ} (A B : Matrix (Fin 1) (Fin n) (FrobeniusSkewPoly F L)) :
        D • (A + B) = D • A + D • B := smul_add D A B
    have hsmul_sub {n : ℕ} (A B : Matrix (Fin 1) (Fin n) (FrobeniusSkewPoly F L)) :
        D • (A - B) = D • A - D • B := smul_sub D A B
    have hsmul_mul {m n : ℕ} (A : Matrix (Fin 1) (Fin m) (FrobeniusSkewPoly F L))
        (B : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F L)) :
        D • (A * B) = (D • A) * B := Matrix.ext fun i k ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hsmul_V : (D • V) * M_L = D • (V * M_L) := (hsmul_mul V M_L).symm
    rw [hsmul_distrib, hsmul_sub, hD1', hsmul_mul U₁ D₁L, hsmul_V, ← hsmul_mat]
    dsimp only [D₁L]
    simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, hsmul_distrib,
      hsmul_sub, smul_neg]
    abel
  rw [hdbl, inDerIn_iff]
  refine ⟨-(C ψ₁.leadCoeff * P₀ * C (ψ₂.leadCoeff⁻¹)), ?_⟩
  have h1 : (C (ψ₁.leadCoeff) : FrobeniusSkewPoly F K) * C (ψ₁.leadCoeff⁻¹) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁), C_one]
  have h2 : (C (ψ₂.leadCoeff) : FrobeniusSkewPoly F K) * C (ψ₂.leadCoeff⁻¹) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂), C_one]
  simp only [dblDualDrinfeld_atT, mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc]
  rw [← mul_assoc (C ψ₁.leadCoeff) (C (ψ₁.leadCoeff⁻¹)), h1, one_mul, h2, mul_one]
  abel

end UnitriangularDerIn

end Papers.arxiv_2606_14399

end
