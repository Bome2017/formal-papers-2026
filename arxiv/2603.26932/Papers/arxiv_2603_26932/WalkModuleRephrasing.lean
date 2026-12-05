module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26932.ModulePieces
public import Papers.arxiv_2603_26932.WalkCharacterization

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal

/-!
# Module-Theoretic Rephrasing of the Walk-Matrix Condition (`arXiv:2603.26932v1`, §3.1)

This module formalizes Section 3.1 (`Regarding the walk matrix`, `main.tex` lines 476–539) of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms. None of the results in Section 3
require the integer matrix `M` to be symmetric.

## Main declarations

* `matrixCokerEquivPiQuotOfSNF`: Smith normal form cokernel decomposition
  `matrixCoker N ≃ₗ[ℤ] ∀ i : Fin n, ℤ ⧸ Ideal.span {d i}` (`eq:ShyQuote`).
* `not_prime_sq_dvd_det_iff_padicGroupPiece`, `not_prime_sq_dvd_det_walkMatrix_iff`:
  characterization of `¬ ((p : ℤ) ^ 2 ∣ det W)` via `coker(W)_p ∈ {0, ℤ / pℤ}` (Lemma 3.1,
  `lem: psquared_to_cokergroup`).
* `walkMatrix_mulVec_eq_aeval_finDegPoly`, `range_mulVec_walkMatrix_eq_aeval_range`,
  `map_ofVec_range_walkMatrix_eq_span`: Cayley–Hamilton identity identifying `Im(W)` with the
  `ℤ[X]`-span of `ζ` under `Q(X) • v = Q(M) v`.
* `walkCokerModule`, `walkCokerEquivMatrixCoker`, `walkCokerEquivCharVecCoker`: canonical
  `ℤ[X]`-module presentation of `coker(W)` and the linearization isomorphism
  `coker(W) ≃ₗ[ℤ[X]] coker(M - X I, ζ)` (`eq:DampQuote`).
* `isUnit_algebraMap_localPieceRing_of_not_dvd_mod`,
  `not_prime_sq_dvd_det_walkMatrix_iff_localModulePiece`,
  `squarefree_det_walkMatrix_iff_localModulePiece`: local `(p, β)`-module rephrasing of
  `p ^ 2 ∤ det(W)` and square-freeness of `det(W)` (Proposition 3.2,
  `prop: ModuleRephrasingWalkDet`).

## Source correspondence

* Section 3.1, Lemma 3.1 (`\label{lem: psquared_to_cokergroup}`, `\label{eq:ShyQuote}`,
  `main.tex` lines 485–502): `matrixCokerEquivPiQuotOfSNF`,
  `not_prime_sq_dvd_det_iff_padicGroupPiece`, `not_prime_sq_dvd_det_walkMatrix_iff`.
* Section 3.1, Walk-span identity and `eq:DampQuote` (`main.tex` lines 504–514):
  `walkMatrix_mulVec_eq_aeval_finDegPoly`, `range_mulVec_walkMatrix_eq_aeval_range`,
  `map_ofVec_range_walkMatrix_eq_span`, `walkCokerModule`, `walkCokerEquivMatrixCoker`,
  `walkCokerEquivCharVecCoker`.
* Section 3.1, Proposition 3.2 (`\label{prop: ModuleRephrasingWalkDet}`, `main.tex`
  lines 522–538): `not_prime_sq_dvd_det_walkMatrix_iff_localModulePiece`,
  `squarefree_det_walkMatrix_iff_localModulePiece`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Matrix
open Matrix Polynomial DirectSum

/-! ### 1. Smith normal form cokernel decomposition and Lemma 3.1 -/

/-- Smith normal form cokernel isomorphism `matrixCoker N ≃ₗ[R] ∀ i : Fin n, R ⧸ Ideal.span {d i}`
whenever `L * N * Q = Matrix.diagonal d` with unimodular matrices `L, Q` over `R` (`eq:ShyQuote`).
-/
noncomputable def matrixCokerEquivPiQuotOfSNF {R : Type*} [CommRing R] {n : ℕ}
    {N L Q : Matrix (Fin n) (Fin n) R} {d : Fin n → R} (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hSNF : L * N * Q = Matrix.diagonal d) :
    matrixCoker N ≃ₗ[R] ∀ i : Fin n, (R ⧸ Ideal.span {d i}) := by
  let uL : (Matrix (Fin n) (Fin n) R)ˣ := ((Matrix.isUnit_iff_isUnit_det L).mpr hL).unit
  let uQ : (Matrix (Fin n) (Fin n) R)ˣ := ((Matrix.isUnit_iff_isUnit_det Q).mpr hQ).unit
  have huL_val : (uL : Matrix (Fin n) (Fin n) R) = L := rfl
  have huQ_val : (uQ : Matrix (Fin n) (Fin n) R) = Q := rfl
  let eL : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { Matrix.mulVecLin L with
      invFun := Matrix.mulVecLin (↑uL⁻¹ : Matrix (Fin n) (Fin n) R)
      left_inv := fun x ↦ by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, ← huL_val, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, ← huL_val, Units.mul_inv, Matrix.one_mulVec] }
  have heL_apply (v : Fin n → R) : eL v = L *ᵥ v := rfl
  have hmap_range :
      (LinearMap.range (Matrix.mulVecLin N)).map (eL : (Fin n → R) →ₗ[R] (Fin n → R)) =
        LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d)) := by
    rw [← hSNF]; ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, heL_apply,
      Matrix.mulVecLin_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨(↑uQ⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ x, ?_⟩
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← huQ_val, Units.mul_inv, Matrix.mul_one]
    · rintro ⟨x, rfl⟩
      exact ⟨N *ᵥ (Q *ᵥ x), ⟨Q *ᵥ x, rfl⟩,
        by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  let eCoker₁ : matrixCoker N ≃ₗ[R] matrixCoker (Matrix.diagonal d) :=
    Submodule.Quotient.equiv _ _ eL hmap_range
  let πDiag : (Fin n → R) →ₗ[R] ∀ i : Fin n, (R ⧸ Ideal.span {d i}) :=
    LinearMap.pi fun i ↦ (Ideal.Quotient.mkₐ R (Ideal.span {d i})).toLinearMap.comp
      (LinearMap.proj i)
  have hπ_surj : Function.Surjective πDiag := fun g ↦ by
    choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (g i)
    exact ⟨y, _root_.funext hy⟩
  have hπ_ker : LinearMap.ker πDiag = LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d)) := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply, funext_iff,
      πDiag, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Pi.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun hdvd ↦ ?_, fun ⟨x, hx⟩ i ↦
      ⟨x i, by simpa [Matrix.mulVec_diagonal] using (hx i).symm⟩⟩
    choose x hx using hdvd
    exact ⟨x, fun i ↦ by simpa [Matrix.mulVec_diagonal] using (hx i).symm⟩
  let eCoker₂ : matrixCoker (Matrix.diagonal d) ≃ₗ[R] ∀ i : Fin n, (R ⧸ Ideal.span {d i}) :=
    (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective πDiag hπ_surj)
  exact eCoker₁.trans eCoker₂

private lemma finset_prod_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Int.natAbs_mul, ih, Finset.prod_insert ha]

private lemma prime_pow_dvd_iff_le_padicValNat (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ≠ 0)
    (r : ℕ) :
    p ^ r ∣ m ↔ r ≤ padicValNat p m := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    have hsucc : padicValNat p m + 1 ≤ r := by omega
    have hdvd1 : p ^ (padicValNat p m + 1) ∣ m.divMaxPow p * p ^ padicValNat p m := by
      rw [Nat.divMaxPow_mul_pow_padicValNat]
      exact (Nat.pow_dvd_pow p hsucc).trans hdvd
    rw [pow_succ', mul_comm p, mul_comm (m.divMaxPow p),
      Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)] at hdvd1
    exact Nat.not_dvd_divMaxPow hp1 hm hdvd1
  · exact (Nat.pow_dvd_pow p hle).trans
      (Dvd.intro_left (m.divMaxPow p) (Nat.divMaxPow_mul_pow_padicValNat p m))

private lemma padicValNat_mul_of_ne_zero (p : ℕ) [Fact p.Prime] {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have hp : p.Prime := Fact.out
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hdecomp : (a.divMaxPow p * b.divMaxPow p) * p ^ (padicValNat p a + padicValNat p b) =
      a * b := by
    calc (a.divMaxPow p * b.divMaxPow p) * p ^ (padicValNat p a + padicValNat p b)
        = (a.divMaxPow p * p ^ padicValNat p a) * (b.divMaxPow p * p ^ padicValNat p b) := by ring
      _ = a * b := by
          rw [Nat.divMaxPow_mul_pow_padicValNat, Nat.divMaxPow_mul_pow_padicValNat]
  have hge : padicValNat p a + padicValNat p b ≤ padicValNat p (a * b) :=
    (prime_pow_dvd_iff_le_padicValNat p hab _).mp
      ⟨a.divMaxPow p * b.divMaxPow p, by rw [← hdecomp]; ring⟩
  have hnot : ¬ (padicValNat p a + padicValNat p b + 1 ≤ padicValNat p (a * b)) := by
    intro hle
    have hdvd : p ^ (padicValNat p a + padicValNat p b + 1) ∣
        (a.divMaxPow p * b.divMaxPow p) * p ^ (padicValNat p a + padicValNat p b) := by
      rw [hdecomp]
      exact (prime_pow_dvd_iff_le_padicValNat p hab _).mpr hle
    rw [pow_succ', mul_comm p, mul_comm (a.divMaxPow p * b.divMaxPow p),
      Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpb
    · exact Nat.not_dvd_divMaxPow hp.one_lt ha hpa
    · exact Nat.not_dvd_divMaxPow hp.one_lt hb hpb
  omega

private lemma padicValNat_finset_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      have hnot : ¬ (1 ≤ padicValNat p 1) := by
        rw [← prime_pow_dvd_iff_le_padicValNat p one_ne_zero 1, pow_one]
        exact (Fact.out : p.Prime).not_dvd_one
      omega
  | insert a s ha ih =>
      have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hprod0 : (∏ i ∈ s, f i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, padicValNat_mul_of_ne_zero p ha0 hprod0,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- General square integer matrix criterion: `p ∤ det(N)` if and only if `coker(N)_p` is trivial
(`Subsingleton`). -/
theorem not_prime_dvd_det_iff_padicGroupPiece {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] :
    ¬ ((p : ℤ) ∣ N.det) ↔ Subsingleton (padicGroupPiece p (matrixCoker N)) := by
  classical
  let hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨L, Q, d, hL, hQ, hSNF⟩ := N.exists_mul_mul_eq_diagonal
  let k : Fin n → ℕ := fun i ↦ (d i).natAbs
  have hdet_natAbs : N.det.natAbs = ∏ i : Fin n, k i := by
    have hdet_eq : (L * N * Q).det.natAbs = (∏ i : Fin n, d i).natAbs := by
      rw [hSNF, Matrix.det_diagonal]
    rwa [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_of_isUnit hL, Int.natAbs_of_isUnit hQ, one_mul, mul_one,
      finset_prod_natAbs] at hdet_eq
  let ePiece : padicGroupPiece p (matrixCoker N) ≃+ ⨁ i : Fin n, padicCyclicPiece p (k i) :=
    padicGroupPieceOfPiCyclic p
      ((matrixCokerEquivPiQuotOfSNF hL hQ hSNF).toAddEquiv.trans
        (AddEquiv.piCongrRight fun i ↦
          (Ideal.quotEquivOfEq (Int.span_natAbs (d i)).symm).toAddEquiv))
  by_cases hex0 : ∃ i : Fin n, k i = 0
  · obtain ⟨i₀, hi₀⟩ := hex0
    have hdet0 : N.det = 0 :=
      Int.natAbs_eq_zero.mp (hdet_natAbs.trans (Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀))
    refine ⟨fun hndvd ↦ absurd (hdet0 ▸ dvd_zero (p : ℤ)) hndvd, fun hsub _ ↦ ?_⟩
    have hsub_ds : Subsingleton (⨁ i : Fin n, padicCyclicPiece p (k i)) :=
      ePiece.symm.toEquiv.subsingleton
    have hinj : Function.Injective
        (DirectSum.of (fun i : Fin n ↦ padicCyclicPiece p (k i)) i₀) :=
      DirectSum.of_injective i₀
    have hsub_cyc : Subsingleton (padicCyclicPiece p (k i₀)) := hinj.subsingleton
    rw [hi₀, padicCyclicPiece_zero] at hsub_cyc
    exact one_ne_zero (Subsingleton.elim (1 : ℤ_[p]) 0)
  · push Not at hex0
    have hdet_ne : N.det.natAbs ≠ 0 := hdet_natAbs ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hex0 i
    have hdvd_iff : (p : ℤ) ∣ N.det ↔ 1 ≤ ∑ i : Fin n, padicValNat p (k i) := by
      conv_lhs =>
        rw [← Int.dvd_natAbs, Int.ofNat_dvd, ← pow_one p,
          prime_pow_dvd_iff_le_padicValNat p hdet_ne 1, hdet_natAbs,
          padicValNat_finset_prod p Finset.univ k fun i _ ↦ hex0 i]
    let eCycZMod (i : Fin n) : padicCyclicPiece p (k i) ≃+ ZMod (p ^ padicValNat p (k i)) :=
      match hk : k i, hex0 i with
      | 0, h0 => absurd rfl h0
      | m + 1, _ => (Int.quotientSpanNatEquivZMod (p ^ padicValNat p (m + 1))).toAddEquiv
    let ePiZMod : padicGroupPiece p (matrixCoker N) ≃+
        ∀ i : Fin n, ZMod (p ^ padicValNat p (k i)) :=
      ePiece.trans
        ((DirectSum.linearEquivFunOnFintype ℤ (Fin n) _).toAddEquiv.trans
          (AddEquiv.piCongrRight eCycZMod))
    have hcard : Nat.card (padicGroupPiece p (matrixCoker N)) =
        p ^ (∑ i : Fin n, padicValNat p (k i)) := by
      rw [Nat.card_congr ePiZMod.toEquiv, Nat.card_pi]
      exact (Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod _).trans
        (Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ padicValNat p (k i)) p)
    rw [hdvd_iff, not_le]
    refine ⟨fun hlt ↦ ?_, fun hsub ↦ ?_⟩
    · have hall0 : ∀ i : Fin n, padicValNat p (k i) = 0 := fun i ↦ by
        have := Finset.single_le_sum (f := fun j ↦ padicValNat p (k j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have : ∀ i : Fin n, Subsingleton (ZMod (p ^ padicValNat p (k i))) := fun i ↦ by
        rw [hall0 i, pow_zero]; infer_instance
      exact ePiZMod.toEquiv.subsingleton
    · have : Unique (padicGroupPiece p (matrixCoker N)) := uniqueOfSubsingleton 0
      have hc1 : Nat.card (padicGroupPiece p (matrixCoker N)) = 1 := Nat.card_unique
      rw [hcard] at hc1
      by_contra hge1
      have hpos : 1 ≤ ∑ i : Fin n, padicValNat p (k i) := by omega
      have hge_p : p ≤ p ^ (∑ i : Fin n, padicValNat p (k i)) := by
        simpa using Nat.pow_le_pow_right hp.pos hpos
      have hp1 := hp.one_lt
      omega

/-- General square integer matrix criterion: `p ^ 2 ∤ det(N)` if and only if `coker(N)_p` is
trivial or isomorphic as an additive group to `ZMod p`. -/
theorem not_prime_sq_dvd_det_iff_padicGroupPiece {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] :
    ¬ ((p : ℤ) ^ 2 ∣ N.det) ↔
      Subsingleton (padicGroupPiece p (matrixCoker N)) ∨
        Nonempty (padicGroupPiece p (matrixCoker N) ≃+ ZMod p) := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨L, Q, d, hL, hQ, hSNF⟩ := N.exists_mul_mul_eq_diagonal
  let k : Fin n → ℕ := fun i ↦ (d i).natAbs
  have hdet_natAbs : N.det.natAbs = ∏ i : Fin n, k i := by
    have hdet_eq : (L * N * Q).det.natAbs = (∏ i : Fin n, d i).natAbs := by
      rw [hSNF, Matrix.det_diagonal]
    rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_of_isUnit hL, Int.natAbs_of_isUnit hQ, one_mul, mul_one,
      finset_prod_natAbs] at hdet_eq
    exact hdet_eq
  let ePiNat : matrixCoker N ≃+ ∀ i : Fin n, (ℤ ⧸ Ideal.span {(k i : ℤ)}) :=
    (matrixCokerEquivPiQuotOfSNF hL hQ hSNF).toAddEquiv.trans
      (AddEquiv.piCongrRight fun i ↦
        (Ideal.quotEquivOfEq (Int.span_natAbs (d i)).symm).toAddEquiv)
  let ePiece : padicGroupPiece p (matrixCoker N) ≃+ ⨁ i : Fin n, padicCyclicPiece p (k i) :=
    padicGroupPieceOfPiCyclic p ePiNat
  by_cases hex0 : ∃ i : Fin n, k i = 0
  · obtain ⟨i₀, hi₀⟩ := hex0
    have hdet0 : N.det = 0 :=
      Int.natAbs_eq_zero.mp (hdet_natAbs.trans
        (Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀))
    have hdvd0 : (p : ℤ) ^ 2 ∣ N.det := by rw [hdet0]; exact dvd_zero _
    have hinj : Function.Injective
        (DirectSum.of (fun i : Fin n ↦ padicCyclicPiece p (k i)) i₀) :=
      DirectSum.of_injective i₀
    have hinf_padic : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p])
      Nat.cast_injective
    have hinf_cyc : Infinite (padicCyclicPiece p (k i₀)) := by
      rw [hi₀, padicCyclicPiece_zero]; exact hinf_padic
    have hinf_ds : Infinite (⨁ i : Fin n, padicCyclicPiece p (k i)) :=
      Infinite.of_injective _ hinj
    have hinf : Infinite (padicGroupPiece p (matrixCoker N)) :=
      Infinite.of_injective ePiece.symm ePiece.symm.injective
    refine ⟨fun h ↦ absurd hdvd0 h, fun h ↦ ?_⟩
    rcases h with hsub | hZ
    · exact (_root_.not_finite (padicGroupPiece p (matrixCoker N))).elim
    · obtain ⟨eZ⟩ := hZ
      have : Finite (padicGroupPiece p (matrixCoker N)) := Finite.of_equiv (ZMod p) eZ.symm.toEquiv
      exact (_root_.not_finite (padicGroupPiece p (matrixCoker N))).elim
  · push Not at hex0
    have hprod_ne : (∏ i : Fin n, k i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hex0 i
    have hdet_ne : N.det.natAbs ≠ 0 := hdet_natAbs ▸ hprod_ne
    have hval_sum : padicValNat p N.det.natAbs = ∑ i : Fin n, padicValNat p (k i) := by
      rw [hdet_natAbs]
      exact padicValNat_finset_prod p Finset.univ k (fun i _ ↦ hex0 i)
    have hdvd_iff : (p : ℤ) ^ 2 ∣ N.det ↔ 2 ≤ ∑ i : Fin n, padicValNat p (k i) := by
      rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.ofNat_dvd,
        prime_pow_dvd_iff_le_padicValNat p hdet_ne 2, hval_sum]
    let eCycZMod (i : Fin n) : padicCyclicPiece p (k i) ≃+ ZMod (p ^ padicValNat p (k i)) :=
      match hk : k i, hex0 i with
      | 0, h0 => absurd rfl h0
      | m + 1, _ => (Int.quotientSpanNatEquivZMod (p ^ padicValNat p (m + 1))).toAddEquiv
    let ePiZMod : padicGroupPiece p (matrixCoker N) ≃+
        ∀ i : Fin n, ZMod (p ^ padicValNat p (k i)) :=
      ePiece.trans
        ((DirectSum.linearEquivFunOnFintype ℤ (Fin n) _).toAddEquiv.trans
          (AddEquiv.piCongrRight eCycZMod))
    have hfin : Finite (padicGroupPiece p (matrixCoker N)) :=
      Finite.of_equiv _ ePiZMod.symm.toEquiv
    have hcard : Nat.card (padicGroupPiece p (matrixCoker N)) =
        p ^ (∑ i : Fin n, padicValNat p (k i)) := by
      calc Nat.card (padicGroupPiece p (matrixCoker N))
          = ∏ i : Fin n, Nat.card (ZMod (p ^ padicValNat p (k i))) := by
              rw [Nat.card_congr ePiZMod.toEquiv, Nat.card_pi]
        _ = ∏ i : Fin n, p ^ padicValNat p (k i) :=
              Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod _
        _ = p ^ (∑ i : Fin n, padicValNat p (k i)) :=
              Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ padicValNat p (k i)) p
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    refine ⟨fun hnot ↦ ?_, fun h ↦ ?_⟩
    · rw [hdvd_iff, not_le] at hnot
      have hcases : (∑ i : Fin n, padicValNat p (k i)) = 0 ∨
          (∑ i : Fin n, padicValNat p (k i)) = 1 := by omega
      rcases hcases with h0 | h1
      · left
        have hall0 : ∀ i : Fin n, padicValNat p (k i) = 0 := fun i ↦ by
          have := Finset.single_le_sum (f := fun j ↦ padicValNat p (k j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        have : ∀ i : Fin n, Subsingleton (ZMod (p ^ padicValNat p (k i))) := fun i ↦ by
          rw [hall0 i, pow_zero]; infer_instance
        exact ePiZMod.toEquiv.subsingleton
      · right
        have hex1 : ∃ i₀ : Fin n, padicValNat p (k i₀) ≠ 0 := by
          by_contra hall; push Not at hall; simp [hall] at h1
        obtain ⟨i₀, hi₀_ne⟩ := hex1
        have hi₀_le : padicValNat p (k i₀) ≤ ∑ i : Fin n, padicValNat p (k i) :=
          Finset.single_le_sum (f := fun j ↦ padicValNat p (k j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hi₀_eq : padicValNat p (k i₀) = 1 := by omega
        have hother0 : ∀ j : Fin n, j ≠ i₀ → padicValNat p (k j) = 0 := fun j hj ↦ by
          have hpair : padicValNat p (k i₀) + padicValNat p (k j) ≤
              ∑ i : Fin n, padicValNat p (k i) := by
            simpa [Finset.sum_pair hj.symm] using
              Finset.sum_le_sum_of_subset (f := fun i ↦ padicValNat p (k i))
                (Finset.subset_univ {i₀, j})
          omega
        have hother_sub : ∀ j : Fin n, j ≠ i₀ →
            Subsingleton (ZMod (p ^ padicValNat p (k j))) := fun j hj ↦ by
          rw [hother0 j hj, pow_zero]; infer_instance
        let proj : (∀ i : Fin n, ZMod (p ^ padicValNat p (k i))) ≃+
            ZMod (p ^ padicValNat p (k i₀)) :=
          { toFun := fun f ↦ f i₀
            invFun := fun x j ↦ if h : j = i₀ then h ▸ x else 0
            left_inv := fun f ↦ _root_.funext fun j ↦ by
              by_cases hj : j = i₀
              · subst hj; simp
              · simp only [hj, ↓reduceDIte]
                have := hother_sub j hj
                exact Subsingleton.elim _ _
            right_inv := fun x ↦ by simp
            map_add' := fun _ _ ↦ rfl }
        let ePow1 : ZMod (p ^ padicValNat p (k i₀)) ≃+ ZMod p :=
          (ZMod.ringEquivCongr (by rw [hi₀_eq, pow_one])).toAddEquiv
        exact ⟨ePiZMod.trans (proj.trans ePow1)⟩
    · rw [hdvd_iff]
      intro hge2
      have hpow_ge : p ^ 2 ≤ p ^ (∑ i : Fin n, padicValNat p (k i)) :=
        Nat.pow_le_pow_right (by omega) hge2
      rcases h with hsub | hZ
      · have : Unique (padicGroupPiece p (matrixCoker N)) := uniqueOfSubsingleton 0
        have hc1 : Nat.card (padicGroupPiece p (matrixCoker N)) = 1 := Nat.card_unique
        rw [hcard] at hc1
        nlinarith
      · obtain ⟨eZ⟩ := hZ
        have hcp : Nat.card (padicGroupPiece p (matrixCoker N)) = p := by
          rw [Nat.card_congr eZ.toEquiv, Nat.card_zmod]
        rw [hcard] at hcp
        nlinarith

/-- Lemma 3.1 (`lem: psquared_to_cokergroup`, `arXiv:2603.26932v1`): for any `n × n` integer
matrix `M`, integer vector `ζ`, and prime `p`, `p ^ 2 ∤ det(walkMatrix M ζ)` if and only if
`coker(walkMatrix M ζ)_p` is trivial or isomorphic to `ℤ / pℤ`. -/
theorem not_prime_sq_dvd_det_walkMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ : Fin n → ℤ) (p : ℕ) [Fact p.Prime] :
    ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix M ζ).det) ↔
      Subsingleton (padicGroupPiece p (matrixCoker (walkMatrix M ζ))) ∨
        Nonempty (padicGroupPiece p (matrixCoker (walkMatrix M ζ)) ≃+ ZMod p) :=
  not_prime_sq_dvd_det_iff_padicGroupPiece (walkMatrix M ζ) p

/-! ### 2. Cayley–Hamilton walk-span identity and linearization isomorphism (`eq:DampQuote`) -/

/-- Multiplying `walkMatrix M ζ` by `v : Fin n → ℤ` evaluates `finDegPoly v` at `M` on `ζ`. -/
theorem walkMatrix_mulVec_eq_aeval_finDegPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ v : Fin n → ℤ) :
    walkMatrix M ζ *ᵥ v = (Polynomial.aeval M (finDegPoly v)) *ᵥ ζ := by
  rw [finDegPoly_def, map_sum, Matrix.sum_mulVec]
  ext i
  simp only [Matrix.mulVec, dotProduct, walkMatrix_apply, Finset.sum_apply, map_mul,
    Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Walk-span identity (`main.tex` line 506): the column space of `walkMatrix M ζ` equals
`{ Q(M) ζ | Q ∈ ℤ[X] }` by the Cayley–Hamilton theorem. -/
theorem range_mulVec_walkMatrix_eq_aeval_range {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ : Fin n → ℤ) :
    Set.range (Matrix.mulVec (walkMatrix M ζ)) =
      { w : Fin n → ℤ | ∃ Q : Polynomial ℤ, (Polynomial.aeval M Q) *ᵥ ζ = w } := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨finDegPoly v, (walkMatrix_mulVec_eq_aeval_finDegPoly M ζ v).symm⟩
  · rintro ⟨Q, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, Subsingleton.elim _ _⟩
    · have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
      have hnd : M.charpoly.natDegree = n := by
        rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]
      let r : Polynomial ℤ := Q %ₘ M.charpoly
      have haev_eq : Polynomial.aeval M Q = Polynomial.aeval M r := by
        conv_lhs => rw [← Polynomial.modByMonic_add_div Q M.charpoly]
        rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
      let v : Fin n → ℤ := fun j ↦ r.coeff j.1
      have hfin : finDegPoly v = r := by
        ext k; rw [coeff_finDegPoly]; split_ifs with hk
        · rfl
        · symm
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hdeg := Polynomial.degree_modByMonic_lt Q hmon
            rw [Polynomial.degree_eq_natDegree hmon.ne_zero,
              Polynomial.degree_eq_natDegree hr0, hnd] at hdeg
            have hlt : r.natDegree < n := WithBot.coe_lt_coe.mp hdeg
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      refine ⟨v, ?_⟩
      rw [walkMatrix_mulVec_eq_aeval_finDegPoly, hfin, ← haev_eq]

/-- Under `MatrixActionModule.ofVec M`, the `ℤ`-column space of `walkMatrix M ζ` equals the
`ℤ[X]`-submodule generated by `ζ`. -/
theorem map_ofVec_range_walkMatrix_eq_span {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ : Fin n → ℤ) :
    (LinearMap.range (Matrix.mulVecLin (walkMatrix M ζ))).map
        (MatrixActionModule.ofVec M).toLinearMap =
      (Submodule.span (Polynomial ℤ) {MatrixActionModule.ofVec M ζ}).restrictScalars ℤ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    change MatrixActionModule.ofVec M w ∈
      Submodule.span (Polynomial ℤ) {MatrixActionModule.ofVec M ζ}
    rw [Submodule.mem_span_singleton]
    have hw' : w ∈ Set.range (Matrix.mulVec (walkMatrix M ζ)) := hw
    rw [range_mulVec_walkMatrix_eq_aeval_range] at hw'
    obtain ⟨Q, rfl⟩ := hw'
    exact ⟨Q, MatrixActionModule.smul_ofVec M Q ζ⟩
  · intro x hx
    change x ∈ Submodule.span (Polynomial ℤ) {MatrixActionModule.ofVec M ζ} at hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨Q, rfl⟩ := hx
    rw [MatrixActionModule.smul_ofVec]
    have hmem : (Polynomial.aeval M Q) *ᵥ ζ ∈ Set.range (Matrix.mulVec (walkMatrix M ζ)) := by
      rw [range_mulVec_walkMatrix_eq_aeval_range]; exact ⟨Q, rfl⟩
    exact ⟨(Polynomial.aeval M Q) *ᵥ ζ, hmem, rfl⟩

/-- Canonical `ℤ[X]`-module presentation `(ℤ^n, M) ⧸ ℤ[X] • ζ` of `coker(walkMatrix M ζ)`
(`main.tex` lines 509–512). -/
abbrev walkCokerModule {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) : Type :=
  MatrixActionModule M ⧸ Submodule.span (Polynomial ℤ) {MatrixActionModule.ofVec M ζ}

/-- Canonical `ℤ`-linear equivalence `walkCokerModule M ζ ≃ₗ[ℤ] matrixCoker (walkMatrix M ζ)`. -/
noncomputable def walkCokerEquivMatrixCoker {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ : Fin n → ℤ) :
    walkCokerModule M ζ ≃ₗ[ℤ] matrixCoker (walkMatrix M ζ) :=
  (Submodule.Quotient.equiv
    (LinearMap.range (Matrix.mulVecLin (walkMatrix M ζ)))
    ((Submodule.span (Polynomial ℤ) {MatrixActionModule.ofVec M ζ}).restrictScalars ℤ)
    (MatrixActionModule.ofVec M)
    (map_ofVec_range_walkMatrix_eq_span M ζ)).symm

/-- Linearization isomorphism `walkCokerModule M ζ ≃ₗ[ℤ[X]] matrixVecCoker (M - X • 1) ζ`
(`eq:DampQuote`, `main.tex` line 512). -/
noncomputable def walkCokerEquivCharVecCoker {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ : Fin n → ℤ) :
    walkCokerModule M ζ ≃ₗ[Polynomial ℤ]
      matrixVecCoker (charLinearMatrix M) (embedConstVec ζ) := by
  let I : Submodule (Polynomial ℤ) (Fin n → Polynomial ℤ) :=
    LinearMap.range (Matrix.mulVecLin (charLinearMatrix M))
  let J : Submodule (Polynomial ℤ) (Fin n → Polynomial ℤ) :=
    Submodule.span (Polynomial ℤ) {embedConstVec ζ}
  have hmap_span :
      (Submodule.span (Polynomial ℤ) {MatrixActionModule.ofVec M ζ}).map
          (matrixActionEquivCoker M).toLinearMap =
        Submodule.span (Polynomial ℤ) {matrixCokerMk (charLinearMatrix M) (embedConstVec ζ)} := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
      matrixActionEquivCoker_ofVec]
  let e₁ : walkCokerModule M ζ ≃ₗ[Polynomial ℤ]
      (matrixCoker (charLinearMatrix M) ⧸
        Submodule.span (Polynomial ℤ) {matrixCokerMk (charLinearMatrix M) (embedConstVec ζ)}) :=
    Submodule.Quotient.equiv _ _ (matrixActionEquivCoker M) hmap_span
  have hI0 : I.map I.mkQ = ⊥ := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_bot]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact (Submodule.Quotient.mk_eq_zero I).mpr hx,
      fun hy ↦ ⟨0, zero_mem I, hy.symm ▸ map_zero I.mkQ⟩⟩
  have hsup_map :
      Submodule.span (Polynomial ℤ) {matrixCokerMk (charLinearMatrix M) (embedConstVec ζ)} =
        (I ⊔ J).map I.mkQ := by
    rw [Submodule.map_sup, hI0, bot_sup_eq, Submodule.map_span, Set.image_singleton]
    rfl
  have hrange_eq : I ⊔ J = LinearMap.range
      (Matrix.mulVecLin (concatCols (charLinearMatrix M) (vecToCol (embedConstVec ζ)))) := by
    rw [range_mulVecLin_concatCols, range_mulVecLin_vecToCol]
  exact e₁.trans
    ((Submodule.quotEquivOfEq _ _ hsup_map).trans
      ((Submodule.quotientQuotientEquivQuotient I (I ⊔ J) le_sup_left).trans
        (Submodule.quotEquivOfEq _ _ hrange_eq)))

/-- Every `matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)` is finitely generated over `ℤ`.
-/
theorem moduleFinite_int_matrixVecCoker_charLinearMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ζ : Fin n → ℤ) :
    Module.Finite ℤ (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)) :=
  Module.Finite.equiv
    ((walkCokerEquivMatrixCoker M ζ).symm.trans
      ((walkCokerEquivCharVecCoker M ζ).restrictScalars ℤ))

/-! ### 3. Units in `LocalPieceRing` and Proposition 3.2 -/

/-- If `β mod p` is irreducible and does not divide `f mod p`, then `f` maps to a unit in
`LocalPieceRing p β`. -/
theorem isUnit_algebraMap_localPieceRing_of_not_dvd_mod (p : ℕ) [Fact p.Prime]
    {β f : Polynomial ℤ} (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (hndvd : ¬ (β.map (Int.castRingHom (ZMod p)) ∣ f.map (Int.castRingHom (ZMod p)))) :
    IsUnit (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hmem
  have hres0 : IsLocalRing.residue (LocalPieceRing p β)
      (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hmk0 : residueFieldEquivPolyZModQuot p hirr
      (IsLocalRing.residue (LocalPieceRing p β)
        (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f)) = 0 := by
    rw [hres0, map_zero]
  rw [residueFieldEquivPolyZModQuot_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hmk0
  exact hndvd hmk0

/-- Canonical `ℤ[X]`-linear isomorphism `(ℤ[X] ⧸ (p, β)) ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (β mod p)`. -/
noncomputable def quotMaxIdealZXLinearEquiv (p : ℕ) (β : Polynomial ℤ) :
    (Polynomial ℤ ⧸ maxIdealZX p β) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}) :=
  { (quotMaxIdealZXEquiv p β).toAddEquiv with
    map_smul' := fun g q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change quotMaxIdealZXEquiv p β (Ideal.Quotient.mk (maxIdealZX p β) (g * f)) =
        g • quotMaxIdealZXEquiv p β (Ideal.Quotient.mk (maxIdealZX p β) f)
      rw [quotMaxIdealZXEquiv_mk, quotMaxIdealZXEquiv_mk, Polynomial.map_mul]
      rfl }

/-- Additive group isomorphism `(ZMod p)[X] ⧸ (X - c) ≃+ ZMod p`. -/
noncomputable def polyZModQuotLinearAddEquivZMod (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C c}) ≃+ ZMod p := by
  have : Unique (Fin (Polynomial.X - Polynomial.C c).natDegree) := by
    rw [Polynomial.natDegree_X_sub_C]; infer_instance
  exact ((polyQuotMonicLinearEquiv (Polynomial.monic_X_sub_C c)).trans
    (LinearEquiv.funUnique _ (ZMod p) (ZMod p))).toAddEquiv

private theorem polyIntModuleEquivOfAddEquivZMod (p : ℕ) [Fact p.Prime]
    {N : Type*} [AddCommGroup N] [Module (Polynomial ℤ) N] (eZ : N ≃+ ZMod p) :
    ∃ a : ℤ, Nonempty (N ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let g₀ : N := eZ.symm 1
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (eZ ((Polynomial.X : Polynomial ℤ) • g₀))
  refine ⟨a, ?_⟩
  let raw : Polynomial ℤ →ₗ[Polynomial ℤ] N := LinearMap.toSpanSingleton (Polynomial ℤ) N g₀
  have hC_smul : ∀ (b : ℤ) (x : N), (Polynomial.C b : Polynomial ℤ) • x = b • x := fun b x ↦ by
    change (algebraMap ℤ (Polynomial ℤ) b) • x = b • x
    rw [eq_intCast, Int.cast_smul_eq_zsmul]
  have hraw_surj : Function.Surjective raw := fun y ↦ by
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (eZ y)
    refine ⟨Polynomial.C b, ?_⟩
    change (Polynomial.C b : Polynomial ℤ) • g₀ = y
    rw [hC_smul]
    apply eZ.injective
    rw [map_zsmul, eZ.apply_symm_apply, zsmul_eq_mul, mul_one, hb]
  have hp_ker : (p : Polynomial ℤ) ∈ LinearMap.ker raw := by
    rw [LinearMap.mem_ker]
    change (p : Polynomial ℤ) • g₀ = 0
    rw [Nat.cast_smul_eq_nsmul]
    apply eZ.injective
    rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hXa_ker : Polynomial.X - Polynomial.C a ∈ LinearMap.ker raw := by
    rw [LinearMap.mem_ker]
    change (Polynomial.X - Polynomial.C a : Polynomial ℤ) • g₀ = 0
    rw [sub_smul, hC_smul]
    apply eZ.injective
    rw [map_sub, map_zsmul, eZ.apply_symm_apply, zsmul_eq_mul, mul_one, ha, sub_self, map_zero]
  have hle_ker : maxIdealZX p (Polynomial.X - Polynomial.C a) ≤ LinearMap.ker raw := by
    rw [maxIdealZX_def, Ideal.span_le]
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf'
    · exact hp_ker
    · rw [Set.mem_singleton_iff.mp hf']; exact hXa_ker
  have hmap_Xa : (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (a : ZMod p) := by simp
  have hmax : (maxIdealZX p (Polynomial.X - Polynomial.C a)).IsMaximal :=
    isMaximal_maxIdealZX p (hmap_Xa ▸ Polynomial.irreducible_X_sub_C (a : ZMod p))
  have hker_ne_top : LinearMap.ker raw ≠ ⊤ := by
    intro htop
    have h1 : (1 : Polynomial ℤ) ∈ LinearMap.ker raw := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h1
    change (1 : Polynomial ℤ) • g₀ = 0 at h1
    rw [one_smul] at h1
    have h10 : (1 : ZMod p) = 0 := by
      rw [← eZ.apply_symm_apply 1]
      exact (congr_arg eZ h1).trans (map_zero eZ)
    exact one_ne_zero h10
  have hker_eq : LinearMap.ker raw = maxIdealZX p (Polynomial.X - Polynomial.C a) :=
    (hmax.eq_of_le hker_ne_top hle_ker).symm
  let e₁ : N ≃ₗ[Polynomial ℤ] (Polynomial ℤ ⧸ maxIdealZX p (Polynomial.X - Polynomial.C a)) :=
    (LinearMap.quotKerEquivOfSurjective raw hraw_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ hker_eq)
  have hspan_eq :
      Ideal.span {((Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)))} =
        Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)} := by
    rw [hmap_Xa]
  let e₂ : (Polynomial (ZMod p) ⧸
      Ideal.span {((Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)))}) ≃ₗ[
        Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)}) :=
    (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) hspan_eq).toLinearEquiv
  exact ⟨e₁.trans ((quotMaxIdealZXLinearEquiv p (Polynomial.X - Polynomial.C a)).trans e₂)⟩

private theorem subsingleton_of_isUnit_algebraMap_ann {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] {f : R}
    (hu : IsUnit (algebraMap R A f)) (hann : ∀ z : M, f • z = 0) :
    Subsingleton M := by
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : M, z = 0 := fun z ↦ by
    have hu_smul : u • z = 0 := by
      rw [Units.smul_def, hu_eq, IsScalarTower.algebraMap_smul, hann z]
    calc z = (1 : Aˣ) • z := (one_smul _ z).symm
      _ = (u⁻¹ * u) • z := by rw [inv_mul_cancel]
      _ = u⁻¹ • (u • z) := mul_smul u⁻¹ u z
      _ = 0 := by rw [hu_smul, smul_zero]
  exact (h0 x).trans (h0 y).symm

/-- Proposition 3.2 (`prop: ModuleRephrasingWalkDet`, `arXiv:2603.26932v1`): for any `n × n`
integer matrix `M`, integer vector `ζ`, and prime `p`, `p ^ 2 ∤ det(walkMatrix M ζ)` if and only if
either all local pieces `coker(M - X I, ζ)_{p, β}` vanish, or there is `a ∈ ℤ` such that
`coker(M - X I, ζ)_{p, X - a} ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (X - a)` and all other local pieces vanish. -/
theorem not_prime_sq_dvd_det_walkMatrix_iff_localModulePiece {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) (p : ℕ) [Fact p.Prime] :
    ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix M ζ).det) ↔
      (∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
        Subsingleton (localModulePiece p β
          (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)))) ∨
      (∃ a : ℤ,
        Nonempty (localModulePiece p (Polynomial.X - Polynomial.C a)
          (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)) ≃ₗ[Polynomial ℤ]
            (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) ∧
        ∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
          β.map (Int.castRingHom (ZMod p)) ≠ Polynomial.X - Polynomial.C (a : ZMod p) →
          Subsingleton (localModulePiece p β
            (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)))) := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let 𝓜 := matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)
  have _ : Module.Finite ℤ 𝓜 := moduleFinite_int_matrixVecCoker_charLinearMatrix M ζ
  let ePadic : padicGroupPiece p (matrixCoker (walkMatrix M ζ)) ≃+ padicGroupPiece p 𝓜 :=
    (padicGroupPiece.mapAddEquiv p (walkCokerEquivMatrixCoker M ζ).symm.toAddEquiv).trans
      (padicGroupPiece.mapLinearEquiv p (walkCokerEquivCharVecCoker M ζ)).toAddEquiv
  let F (γ : MonicIrredPoly (ZMod p)) := localModulePiece p (liftMonicPoly γ.1) 𝓜
  let eDS : padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ] ⨁ γ : MonicIrredPoly (ZMod p), F γ :=
    padicGroupPieceEquivDirectSumLocalModulePieceLift p 𝓜
  rw [not_prime_sq_dvd_det_walkMatrix_iff]
  refine ⟨fun hW ↦ ?_, fun hmod ↦ ?_⟩
  · rcases hW with hsubW | hZW
    · left
      have hsubM : Subsingleton (padicGroupPiece p 𝓜) := ePadic.symm.toEquiv.subsingleton
      have hsubDS : Subsingleton (⨁ γ : MonicIrredPoly (ZMod p), F γ) :=
        eDS.symm.toEquiv.subsingleton
      intro β hβ hirr
      let γ : MonicIrredPoly (ZMod p) := ⟨β.map (Int.castRingHom (ZMod p)), hβ.map _, hirr⟩
      have hsubF : Subsingleton (F γ) :=
        Function.Injective.subsingleton (DirectSum.of_injective γ)
      have hmap_eq : β.map (Int.castRingHom (ZMod p)) =
          (liftMonicPoly γ.1).map (Int.castRingHom (ZMod p)) :=
        (map_liftMonicPoly γ.1 γ.2.1).symm
      exact (localModulePieceCongr hmap_eq 𝓜).toEquiv.subsingleton
    · right
      obtain ⟨eZW⟩ := hZW
      let eZ : padicGroupPiece p 𝓜 ≃+ ZMod p := ePadic.symm.trans eZW
      obtain ⟨a, ⟨eQuot⟩⟩ := polyIntModuleEquivOfAddEquivZMod p eZ
      have hXa_ann_quot : ∀ q : Polynomial (ZMod p) ⧸
          Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)},
          (Polynomial.X - Polynomial.C a : Polynomial ℤ) • q = 0 := fun q ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk _
          (((Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p))) * g) = 0
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right g _ (Ideal.mem_span_singleton_self _)
      have hXa_ann_F : ∀ (γ : MonicIrredPoly (ZMod p)) (x : F γ),
          (Polynomial.X - Polynomial.C a : Polynomial ℤ) • x = 0 := fun γ x ↦ by
        let ιγ : F γ →ₗ[Polynomial ℤ]
            (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)}) :=
          (eDS.symm.trans eQuot).toLinearMap.comp
            (DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ)
        have hι_inj : Function.Injective ιγ :=
          (eDS.symm.trans eQuot).injective.comp fun u v h ↦
            DirectSum.of_injective γ (by simpa [DirectSum.lof_eq_of] using h)
        apply hι_inj
        rw [map_smul, map_zero, hXa_ann_quot]
      refine ⟨a, ?_, ?_⟩
      · let γ₀ : MonicIrredPoly (ZMod p) :=
          ⟨Polynomial.X - Polynomial.C (a : ZMod p),
            Polynomial.monic_X_sub_C _, Polynomial.irreducible_X_sub_C _⟩
        have hother_sub : ∀ γ : MonicIrredPoly (ZMod p), γ ≠ γ₀ → Subsingleton (F γ) :=
            fun γ hγ ↦ by
          have hndvd : ¬ ((liftMonicPoly γ.1).map (Int.castRingHom (ZMod p)) ∣
              (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p))) := by
            rw [map_liftMonicPoly γ.1 γ.2.1, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C, eq_intCast]
            intro hdvd
            have hassoc := γ.2.2.associated_of_dvd (Polynomial.irreducible_X_sub_C _) hdvd
            exact hγ (Subtype.ext
              (Polynomial.eq_of_monic_of_associated γ.2.1 (Polynomial.monic_X_sub_C _) hassoc))
          exact subsingleton_of_isUnit_algebraMap_ann
            (isUnit_algebraMap_localPieceRing_of_not_dvd_mod p
              (irreducible_map_liftMonicPoly γ) hndvd)
            (hXa_ann_F γ)
        let projγ₀ : (⨁ γ : MonicIrredPoly (ZMod p), F γ) ≃ₗ[Polynomial ℤ] F γ₀ :=
          LinearEquiv.ofLinearMap
            (DirectSum.component (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀)
            (DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀)
            (LinearMap.ext fun x ↦ DirectSum.component.lof_self (Polynomial ℤ) γ₀ x)
            (LinearMap.ext fun y ↦ DFinsupp.ext fun γ ↦ by
              simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
              by_cases hγ : γ = γ₀
              · subst hγ; exact DirectSum.of_eq_same γ₀ (y γ₀)
              · have := hother_sub γ hγ; exact Subsingleton.elim _ _)
        have hmap_eq : (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)) =
            (liftMonicPoly γ₀.1).map (Int.castRingHom (ZMod p)) := by
          rw [map_liftMonicPoly γ₀.1 γ₀.2.1]; simp [γ₀]
        exact ⟨(localModulePieceCongr hmap_eq 𝓜).trans (projγ₀.symm.trans (eDS.symm.trans eQuot))⟩
      · intro β hβ hirr hne
        let γ : MonicIrredPoly (ZMod p) := ⟨β.map (Int.castRingHom (ZMod p)), hβ.map _, hirr⟩
        have hndvd : ¬ (β.map (Int.castRingHom (ZMod p)) ∣
            (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p))) := by
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast]
          intro hdvd
          have hassoc := hirr.associated_of_dvd (Polynomial.irreducible_X_sub_C _) hdvd
          exact hne (Polynomial.eq_of_monic_of_associated (hβ.map _)
            (Polynomial.monic_X_sub_C _) hassoc)
        have hmap_eq : β.map (Int.castRingHom (ZMod p)) =
            (liftMonicPoly γ.1).map (Int.castRingHom (ZMod p)) :=
          (map_liftMonicPoly γ.1 γ.2.1).symm
        have hXa_ann_β : ∀ x : localModulePiece p β 𝓜,
            (Polynomial.X - Polynomial.C a : Polynomial ℤ) • x = 0 := fun x ↦ by
          apply (localModulePieceCongr hmap_eq 𝓜).injective
          rw [map_smul, map_zero, hXa_ann_F]
        exact subsingleton_of_isUnit_algebraMap_ann
          (isUnit_algebraMap_localPieceRing_of_not_dvd_mod p hirr hndvd) hXa_ann_β
  · rcases hmod with hall | ⟨a, ⟨e_a⟩, hrest⟩
    · left
      have hsubF : ∀ γ : MonicIrredPoly (ZMod p), Subsingleton (F γ) := fun γ ↦
        hall (liftMonicPoly γ.1) (monic_liftMonicPoly γ.1) (irreducible_map_liftMonicPoly γ)
      have hsubDS : Subsingleton (⨁ γ : MonicIrredPoly (ZMod p), F γ) :=
        ⟨fun x y ↦ DFinsupp.ext fun γ ↦ Subsingleton.elim _ _⟩
      have hsubM : Subsingleton (padicGroupPiece p 𝓜) := eDS.toEquiv.subsingleton
      exact ePadic.toEquiv.subsingleton
    · right
      let γ₀ : MonicIrredPoly (ZMod p) :=
        ⟨Polynomial.X - Polynomial.C (a : ZMod p),
          Polynomial.monic_X_sub_C _, Polynomial.irreducible_X_sub_C _⟩
      have hother_sub : ∀ γ : MonicIrredPoly (ZMod p), γ ≠ γ₀ → Subsingleton (F γ) :=
          fun γ hγ ↦ by
        refine hrest (liftMonicPoly γ.1) (monic_liftMonicPoly γ.1)
          (irreducible_map_liftMonicPoly γ) ?_
        rw [map_liftMonicPoly γ.1 γ.2.1]
        exact fun h ↦ hγ (Subtype.ext h)
      let projγ₀ : (⨁ γ : MonicIrredPoly (ZMod p), F γ) ≃ₗ[Polynomial ℤ] F γ₀ :=
        LinearEquiv.ofLinearMap
          (DirectSum.component (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀)
          (DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀)
          (LinearMap.ext fun x ↦ DirectSum.component.lof_self (Polynomial ℤ) γ₀ x)
          (LinearMap.ext fun y ↦ DFinsupp.ext fun γ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
            by_cases hγ : γ = γ₀
            · subst hγ; exact DirectSum.of_eq_same γ₀ (y γ₀)
            · have := hother_sub γ hγ; exact Subsingleton.elim _ _)
      have hmap_eq : (liftMonicPoly γ₀.1).map (Int.castRingHom (ZMod p)) =
          (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)) := by
        rw [map_liftMonicPoly γ₀.1 γ₀.2.1]; simp [γ₀]
      let eZ : padicGroupPiece p 𝓜 ≃+ ZMod p :=
        eDS.toAddEquiv.trans
          (projγ₀.toAddEquiv.trans
            ((localModulePieceCongr hmap_eq 𝓜).toAddEquiv.trans
              (e_a.toAddEquiv.trans (polyZModQuotLinearAddEquivZMod p (a : ZMod p)))))
      exact ⟨ePadic.trans eZ⟩

/-- Global square-free corollary (`main.tex` lines 537–538): `det(walkMatrix M ζ)` is square-free
in `ℤ` if and only if for every prime `p`, the `(p, β)`-module condition of Proposition 3.2 holds.
-/
theorem squarefree_det_walkMatrix_iff_localModulePiece {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    Squarefree (walkMatrix M ζ).det ↔
      ∀ (p : ℕ) (hp : p.Prime),
        let _ : Fact p.Prime := ⟨hp⟩
        (∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
          Subsingleton (localModulePiece p β
            (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)))) ∨
        (∃ a : ℤ,
          Nonempty (localModulePiece p (Polynomial.X - Polynomial.C a)
            (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)) ≃ₗ[Polynomial ℤ]
              (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) ∧
          ∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
            β.map (Int.castRingHom (ZMod p)) ≠ Polynomial.X - Polynomial.C (a : ZMod p) →
            Subsingleton (localModulePiece p β
              (matrixVecCoker (charLinearMatrix M) (embedConstVec ζ)))) := by
  rw [int_squarefree_iff_forall_prime_not_sq_dvd]
  refine forall₂_congr fun p hp ↦ ?_
  let _ : Fact p.Prime := ⟨hp⟩
  exact not_prime_sq_dvd_det_walkMatrix_iff_localModulePiece M ζ p

end Papers.arxiv_2603_26932

end
