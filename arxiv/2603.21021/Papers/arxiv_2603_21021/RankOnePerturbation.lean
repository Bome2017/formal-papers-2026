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

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate
import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Determinant of an Alternating Matrix Plus a Rank-One Matrix

This module formalizes the rank-one perturbation determinant factorizations for alternating (and,
under `2`-torsion-freeness, skew-symmetric) matrices over arbitrary commutative rings `R` from
Chern et al., *More minor summation formulae* (`minorsum.tex`):

1. **Even-size rank-one perturbation (`det_add_vecMulVec_of_even`)**: for `Even m` and an
   alternating `m × m` matrix `Y`, `det (Y + vecMulVec a b)` equals
   `Pf(Y) * (Pf(Y) + ∑_{i < j} (-1)^(i + j + 1) * (a_i b_j - a_j b_i) * Pf(Y(i, j)))`,
   together with its `2`-torsion-free skew-symmetric form
   `det_add_vecMulVec_of_even_of_transpose_eq_neg`. Proved algebraically via the universal
   polynomial ring over `ℤ`, its fraction field, `Matrix.pfaffianAdjugate_mul`, Cayley's identity,
   and `Matrix.det_one_add_replicateCol_mul_replicateRow`.
2. **Odd-size rank-one perturbation (`det_add_vecMulVec_of_odd`)**: for `Odd m` and an
   alternating `m × m` matrix `Y`,
   `det (Y + vecMulVec a b) = (∑ i, (-1)^i a_i Pf(Y(i))) * (∑ j, (-1)^j b_j Pf(Y(j)))`,
   together with `det_add_vecMulVec_of_odd_of_transpose_eq_neg`. Proved algebraically by
   bordering `Y` to an `(m + 1) × (m + 1)` matrix and polarizing the symmetric bilinear form in
   `(a, b)` over the universal polynomial ring over `ℤ`.
3. **Symmetric rank-one specializations (`a = b`)**: both the even-size identity
   `det (Y + vecMulVec a a) = Pf(Y)^2 = det Y` and the odd-size square identity
   `det (Y + vecMulVec a a) = (∑ i, (-1)^i a_i Pf(Y(i)))^2`, along with their `2`-torsion-free
   corollaries.
4. **Non-vacuity and characteristic-`2` sharpness checks**: nontrivial checks in dimensions
   `2, 3, 4` with `a ≠ 0`, `b ≠ 0`, `a ≠ b`, and nonzero determinant, plus `ZMod 2`
   counterexamples showing that `Yᵀ = -Y` without `Y.IsAlternating` fails both factorizations.

## Main declarations

* `det_add_vecMulVec_of_even`, `det_add_vecMulVec_of_even_of_transpose_eq_neg`:
  even-size rank-one perturbation factorization (`\label{prop:1}`, `\label{eq:2}`).
* `det_add_vecMulVec_of_odd`, `det_add_vecMulVec_of_odd_of_transpose_eq_neg`:
  odd-size rank-one perturbation factorization (`\label{prop:2}`, `\label{eq:5}`).
* `det_add_vecMulVec_self_of_even`, `det_add_vecMulVec_self_eq_det_of_even`,
  `det_add_vecMulVec_self_of_odd`,
  `det_add_vecMulVec_self_of_even_of_transpose_eq_neg`,
  `det_add_vecMulVec_self_eq_det_of_even_of_transpose_eq_neg`,
  `det_add_vecMulVec_self_of_odd_of_transpose_eq_neg`:
  symmetric rank-one perturbations (`\label{cor:5}`).
* `exists_det_add_vecMulVec_of_even_nontrivial_fin_four`,
  `det_add_vecMulVec_of_even_int_fin_four`,
  `exists_det_add_vecMulVec_of_odd_nontrivial_fin_three`,
  `exists_det_add_vecMulVec_self_nontrivial`,
  `exists_zmod_two_transpose_eq_neg_det_add_vecMulVec_even_ne`,
  `exists_zmod_two_transpose_eq_neg_det_add_vecMulVec_odd_ne`:
  concrete non-vacuity and characteristic-`2` sharpness witnesses.

## Source correspondence

* `minorsum.tex`:
  - Section 2 (`\label{sec:Y+M}`): `\label{prop:1}` (`\label{eq:2}`), `\label{prop:2}`
    (`\label{eq:5}`).
  - Section 5.1 (`\label{sec:sym}`): `\label{cor:5}`.

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

/-! ### 1. Even-Size Rank-One Perturbations -/

section EvenRankOne

private theorem neg_one_pow_sub_sub_one_eq_add_add_one {R : Type*} [Ring R] {m : ℕ}
    {i j : Fin m} (hij : i < j) :
    (-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) = (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) := by
  have hij' : (i : ℕ) < (j : ℕ) := hij
  have heven : (j : ℕ) - (i : ℕ) - 1 + ((i : ℕ) + (j : ℕ) + 1) = 2 * (j : ℕ) := by omega
  have hprod : (-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) * (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) = 1 := by
    rw [← pow_add, heven, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1)
      = (-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) *
          ((-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1)) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = ((-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) * (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1)) *
          (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) := (mul_assoc _ _ _).symm
    _ = (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) := by rw [hprod, one_mul]

private theorem dotProduct_pfaffianAdjugate_mulVec {m : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (a b : Fin (2 * m) → R) :
    b ⬝ᵥ (pfaffianAdjugate Y *ᵥ a) =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if hij : i < j then
          (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
            Y.principalSubPfaffian
              (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                (EvenFinset.mem_univ j) hij.ne)
        else 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  have hsplit (i j : Fin (2 * m)) :
      b i * (pfaffianAdjugate Y i j * a j) =
        (if i < j then -(pfaffianAdjugate Y j i * a j * b i) else 0) +
          (if j < i then pfaffianAdjugate Y i j * a j * b i else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceIte, hij.not_gt, add_zero]
      rw [(isAlternating_pfaffianAdjugate Y).apply_symm j i]
      ring
    · simp only [lt_irrefl, ↓reduceIte, add_zero, pfaffianAdjugate_apply_diag, zero_mul,
        mul_zero]
    · simp only [hji.not_gt, ↓reduceIte, hji, zero_add]
      ring
  have hrow (i : Fin (2 * m)) :
      ∑ j : Fin (2 * m), b i * (pfaffianAdjugate Y i j * a j) =
        (∑ j : Fin (2 * m), if i < j then -(pfaffianAdjugate Y j i * a j * b i) else 0) +
          (∑ j : Fin (2 * m), if j < i then pfaffianAdjugate Y i j * a j * b i else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if j < i then pfaffianAdjugate Y i j * a j * b i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte, ↓reduceIte, pfaffianAdjugate_apply_of_gt Y hij,
      neg_one_pow_sub_sub_one_eq_add_add_one hij]
    ring
  · simp only [hij, ↓reduceDIte, ↓reduceIte, add_zero]

private theorem map_ofStrictUpper_sumInl {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) (hY : Y.IsAlternating)
    (a b : Fin n → R) :
    let Idx := StrictUpperIdx n ⊕ Fin n ⊕ Fin n
    let Y_u : Matrix (Fin n) (Fin n) (MvPolynomial Idx ℤ) :=
      ofStrictUpper (fun e ↦ MvPolynomial.X (Sum.inl e))
    let φ : MvPolynomial Idx ℤ →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim (fun e ↦ Y e.1.1 e.1.2) (Sum.elim a b))
    Y_u.map φ = Y := by
  intro Idx Y_u φ
  refine ext_of_lt_of_transpose_eq_neg
    (transpose_map_of_transpose_eq_neg φ (transpose_ofStrictUpper _))
    hY.transpose_eq_neg
    (fun i ↦ by dsimp only [Y_u]; rw [Matrix.map_apply, ofStrictUpper_apply_diag, map_zero])
    hY.diag_eq_zero fun i j hij ↦ ?_
  dsimp only [Y_u]
  rw [Matrix.map_apply, ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩]
  dsimp only [φ]
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private theorem det_add_vecMulVec_of_even_succ {k : ℕ} {R : Type*} [CommRing R]
    {Y : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R} (hY : Y.IsAlternating)
    (a b : Fin (2 * (k + 1)) → R) :
    (Y + vecMulVec a b).det =
      Y.pfaffian *
        (Y.pfaffian +
          ∑ i : Fin (2 * (k + 1)), ∑ j : Fin (2 * (k + 1)),
            if hij : i < j then
              (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
                Y.principalSubPfaffian
                  (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                    (EvenFinset.mem_univ j) hij.ne)
            else 0) := by
  let n := 2 * (k + 1)
  let Idx := StrictUpperIdx n ⊕ Fin n ⊕ Fin n
  let A := MvPolynomial Idx ℤ
  let Y_u : Matrix (Fin n) (Fin n) A := ofStrictUpper (fun e ↦ MvPolynomial.X (Sum.inl e))
  let a_u : Fin n → A := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inl i))
  let b_u : Fin n → A := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inr i))
  have hY_u : Y_u.IsAlternating := isAlternating_ofStrictUpper _
  have hp_u_ne : Y_u.pfaffian ≠ 0 := by
    intro h0
    let ψ : A →+* ℤ :=
      MvPolynomial.eval₂Hom (RingHom.id ℤ)
        (Sum.elim (fun e ↦ altSymplectic ℤ (k + 1) e.1.1 e.1.2) (fun _ ↦ 0))
    have hY_psi : Y_u.map ψ = altSymplectic ℤ (k + 1) := by
      refine ext_of_lt_of_transpose_eq_neg
        (transpose_map_of_transpose_eq_neg ψ (transpose_ofStrictUpper _))
        (transpose_altSymplectic ℤ (k + 1))
        (fun i ↦ by dsimp only [Y_u]; rw [Matrix.map_apply, ofStrictUpper_apply_diag, map_zero])
        (altSymplectic_apply_self ℤ (k + 1)) fun i j hij ↦ ?_
      dsimp only [Y_u]
      rw [Matrix.map_apply, ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩]
      dsimp only [ψ]
      rw [MvPolynomial.eval₂Hom_X']
      rfl
    have hpf1 : ψ Y_u.pfaffian = 1 := by
      rw [ψ.map_pfaffian, hY_psi, pfaffian_altSymplectic]
    rw [h0, map_zero] at hpf1
    exact zero_ne_one hpf1
  let F := FractionRing A
  let ι : A →+* F := algebraMap A F
  have hinj : Function.Injective ι := IsFractionRing.injective A F
  let YF : Matrix (Fin n) (Fin n) F := Y_u.map ι
  let aF : Fin n → F := fun i ↦ ι (a_u i)
  let bF : Fin n → F := fun i ↦ ι (b_u i)
  have hYF : YF.IsAlternating := hY_u.map ι
  let p : F := YF.pfaffian
  have hp_eq : p = ι Y_u.pfaffian := (ι.map_pfaffian Y_u).symm
  have hp_ne : p ≠ 0 := by
    rw [hp_eq]
    exact fun h ↦ hp_u_ne (hinj (h.trans (map_zero ι).symm))
  have hYF_det : YF.det = p ^ 2 :=
    (pfaffian_sq_eq_det hYF.transpose_eq_neg hYF.diag_eq_zero).symm
  have hadj_mul : pfaffianAdjugate YF * YF = p • 1 := pfaffianAdjugate_mul hYF
  have hadj_det : (pfaffianAdjugate YF).det = p ^ (2 * k) := by
    have hdet := congrArg Matrix.det hadj_mul
    rw [det_mul, hYF_det, det_smul, Fintype.card_fin, det_one, mul_one] at hdet
    have hpow : p ^ n = p ^ (2 * k) * p ^ 2 := by
      rw [← pow_add, show n = 2 * k + 2 from rfl]
    rw [hpow] at hdet
    exact mul_right_cancel₀ (pow_ne_zero 2 hp_ne) hdet
  let u : Fin n → F := pfaffianAdjugate YF *ᵥ aF
  have hmul : pfaffianAdjugate YF * (YF + vecMulVec aF bF) =
      p • (1 + replicateCol Unit (p⁻¹ • u) * replicateRow Unit bF) := by
    have hrk : pfaffianAdjugate YF * vecMulVec aF bF =
        replicateCol Unit u * replicateRow Unit bF := by
      rw [vecMulVec_eq Unit aF bF, ← Matrix.mul_assoc, ← replicateCol_mulVec]
    have hsmul : p • (replicateCol Unit (p⁻¹ • u) * replicateRow Unit bF) =
        replicateCol Unit u * replicateRow Unit bF := by
      rw [← Matrix.smul_mul, ← replicateCol_smul, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
    calc pfaffianAdjugate YF * (YF + vecMulVec aF bF)
        = pfaffianAdjugate YF * YF + pfaffianAdjugate YF * vecMulVec aF bF := mul_add _ _ _
      _ = p • 1 + replicateCol Unit u * replicateRow Unit bF := by rw [hadj_mul, hrk]
      _ = p • 1 + p • (replicateCol Unit (p⁻¹ • u) * replicateRow Unit bF) := by rw [hsmul]
      _ = p • (1 + replicateCol Unit (p⁻¹ • u) * replicateRow Unit bF) := (smul_add _ _ _).symm
  have hdet_eq := congrArg Matrix.det hmul
  rw [det_mul, hadj_det, det_smul, Fintype.card_fin,
    det_one_add_replicateCol_mul_replicateRow] at hdet_eq
  have hrhs_det : p ^ n * (1 + bF ⬝ᵥ (p⁻¹ • u)) = p ^ (2 * k) * (p * (p + bF ⬝ᵥ u)) := by
    rw [dotProduct_smul, smul_eq_mul]
    have hn : p ^ n = p ^ (2 * k) * p * p := by
      rw [show n = 2 * k + 1 + 1 by omega, pow_succ, pow_succ, mul_assoc]
    rw [hn]
    calc (p ^ (2 * k) * p * p) * (1 + p⁻¹ * (bF ⬝ᵥ u))
        = p ^ (2 * k) * (p * (p + (p * p⁻¹) * (bF ⬝ᵥ u))) := by ring
      _ = p ^ (2 * k) * (p * (p + bF ⬝ᵥ u)) := by rw [mul_inv_cancel₀ hp_ne, one_mul]
  rw [hrhs_det] at hdet_eq
  have hF_eq : (YF + vecMulVec aF bF).det = p * (p + bF ⬝ᵥ u) :=
    mul_left_cancel₀ (pow_ne_zero (2 * k) hp_ne) hdet_eq
  rw [dotProduct_pfaffianAdjugate_mulVec] at hF_eq
  have hA_eq :
      (Y_u + vecMulVec a_u b_u).det =
        Y_u.pfaffian *
          (Y_u.pfaffian +
            ∑ i : Fin n, ∑ j : Fin n,
              if hij : i < j then
                (-1 : A) ^ ((i : ℕ) + (j : ℕ) + 1) * (a_u i * b_u j - a_u j * b_u i) *
                  Y_u.principalSubPfaffian
                    (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                      (EvenFinset.mem_univ j) hij.ne)
              else 0) := by
    apply hinj
    have hmat_map : (Y_u + vecMulVec a_u b_u).map ι = YF + vecMulVec aF bF := by
      ext i j
      simp [YF, aF, bF, vecMulVec_apply]
    have hsum_map :
        ι (∑ i : Fin n, ∑ j : Fin n,
            if hij : i < j then
              (-1 : A) ^ ((i : ℕ) + (j : ℕ) + 1) * (a_u i * b_u j - a_u j * b_u i) *
                Y_u.principalSubPfaffian
                  (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                    (EvenFinset.mem_univ j) hij.ne)
            else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            if hij : i < j then
              (-1 : F) ^ ((i : ℕ) + (j : ℕ) + 1) * (aF i * bF j - aF j * bF i) *
                YF.principalSubPfaffian
                  (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                    (EvenFinset.mem_univ j) hij.ne)
            else 0 := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · simp only [map_mul, map_sub, map_pow, map_neg, map_one, ι.map_principalSubPfaffian]
        rfl
      · simp
    rw [ι.map_det, RingHom.mapMatrix_apply, hmat_map, map_mul, map_add, ι.map_pfaffian,
      hsum_map]
    exact hF_eq
  let φ : A →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun e ↦ Y e.1.1 e.1.2) (Sum.elim a b))
  have hY_phi : Y_u.map φ = Y := map_ofStrictUpper_sumInl Y hY a b
  have ha_phi : ∀ i, φ (a_u i) = a i := fun i ↦ by
    dsimp only [a_u, φ]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hb_phi : ∀ i, φ (b_u i) = b i := fun i ↦ by
    dsimp only [b_u, φ]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hmat_phi : (Y_u + vecMulVec a_u b_u).map φ = Y + vecMulVec a b := by
    ext i j
    have hY_ij : φ (Y_u i j) = Y i j := by rw [← Matrix.map_apply (f := φ), hY_phi]
    simp [vecMulVec_apply, ha_phi, hb_phi, hY_ij]
  have hres := congrArg φ hA_eq
  have hsum_phi :
      φ (∑ i : Fin n, ∑ j : Fin n,
          if hij : i < j then
            (-1 : A) ^ ((i : ℕ) + (j : ℕ) + 1) * (a_u i * b_u j - a_u j * b_u i) *
              Y_u.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                  (EvenFinset.mem_univ j) hij.ne)
          else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if hij : i < j then
            (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
              Y.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                  (EvenFinset.mem_univ j) hij.ne)
          else 0 := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp only [map_mul, map_sub, map_pow, map_neg, map_one, φ.map_principalSubPfaffian,
        hY_phi, ha_phi, hb_phi]
    · simp
  rw [φ.map_det, RingHom.mapMatrix_apply, hmat_phi, map_mul, map_add, φ.map_pfaffian, hY_phi,
    hsum_phi] at hres
  exact hres

/-- **Even-size rank-one perturbation determinant factorization**: for an even-size alternating
matrix `Y : Matrix (Fin m) (Fin m) R` and vectors `a, b : Fin m → R` over any commutative ring `R`,
`(Y + vecMulVec a b).det` factors as `evenPfaffian hm Y` times `evenPfaffian hm Y` plus the
signed sum over `i < j` of `(a i * b j - a j * b i)` times the complementary principal
sub-Pfaffian on `(EvenFinset.univEven hm).erasePair`. -/
theorem det_add_vecMulVec_of_even {m : ℕ} {R : Type*} [CommRing R] (hm : Even m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a b : Fin m → R) :
    (Y + vecMulVec a b).det =
      evenPfaffian hm Y *
        (evenPfaffian hm Y +
          ∑ i : Fin m, ∑ j : Fin m,
            if hij : i < j then
              (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
                Y.principalSubPfaffian
                  ((EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
                    (EvenFinset.mem_univEven hm j) hij.ne)
            else 0) := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hm
  subst hk
  cases k with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Fin.elim0 i⟩
    rw [evenPfaffian_zero hm Y, det_isEmpty, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      mul_one]
  | succ k =>
    rw [evenPfaffian_eq_pfaffian hm Y]
    have hset (i j : Fin (2 * (k + 1))) (hij : i ≠ j) :
        (EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
            (EvenFinset.mem_univEven hm j) hij =
          EvenFinset.univ.erasePair (EvenFinset.mem_univ i) (EvenFinset.mem_univ j) hij :=
      Subtype.ext (by rw [EvenFinset.val_erasePair, EvenFinset.val_univEven,
        EvenFinset.val_erasePair, EvenFinset.val_univ])
    simp_rw [hset]
    exact det_add_vecMulVec_of_even_succ hY a b

/-- **Even-size rank-one perturbation determinant factorization for skew-symmetric matrices in
`2`-torsion-free rings**: whenever doubling has trivial kernel (`∀ x : R, x + x = 0 → x = 0`),
`Yᵀ = -Y` suffices in place of `Y.IsAlternating`. -/
theorem det_add_vecMulVec_of_even_of_transpose_eq_neg {m : ℕ} {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) (hm : Even m) {Y : Matrix (Fin m) (Fin m) R}
    (hY : Yᵀ = -Y) (a b : Fin m → R) :
    (Y + vecMulVec a b).det =
      evenPfaffian hm Y *
        (evenPfaffian hm Y +
          ∑ i : Fin m, ∑ j : Fin m,
            if hij : i < j then
              (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
                Y.principalSubPfaffian
                  ((EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
                    (EvenFinset.mem_univEven hm j) hij.ne)
            else 0) :=
  det_add_vecMulVec_of_even hm ((isAlternating_iff_transpose_eq_neg h2 Y).mpr hY) a b

end EvenRankOne

/-! ### 2. Odd-Size Rank-One Perturbations -/

section OddRankOne

private def borderMat {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (a b : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 b j) (fun r ↦ Fin.cases (-a r) (Y r) j) i

@[simp]
private theorem borderMat_zero_zero {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (a b : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) :
    borderMat a b Y 0 0 = 0 := rfl

@[simp]
private theorem borderMat_zero_succ {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (a b : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    borderMat a b Y 0 j.succ = b j := rfl

@[simp]
private theorem borderMat_succ_zero {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (a b : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    borderMat a b Y i.succ 0 = -a i := rfl

@[simp]
private theorem borderMat_succ_succ {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (a b : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    borderMat a b Y i.succ j.succ = Y i j := rfl

private theorem det_add_vecMulVec_eq_det_borderMat {m : ℕ} {R : Type*} [CommRing R]
    (hm : Odd m) {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a b : Fin m → R) :
    (Y + vecMulVec a b).det = (borderMat a b Y).det := by
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (borderMat a b Y).updateRow 0 (Fin.cases 1 b)
  have hM₁_schur : M₁.det = (Y + vecMulVec a b).det := by
    let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
    have he0 : e (.inl 0) = 0 := Fin.ext rfl
    have hes (r : Fin m) : e (.inr r) = r.succ := Fin.ext (Nat.add_comm 1 (r : ℕ))
    have hsub : M₁.submatrix e e =
        fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) (replicateRow (Fin 1) b)
          (replicateCol (Fin 1) (-a)) Y := by
      ext (i | i) (j | j)
      · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [M₁, he0]
      · rw [Subsingleton.elim i 0]
        simp [M₁, he0, hes]
      · rw [Subsingleton.elim j 0]
        simp [M₁, he0, hes]
      · simp [M₁, hes]
    have hdet1 : M₁.det = (M₁.submatrix e e).det := (det_submatrix_equiv_self e M₁).symm
    have hprod : Y - replicateCol (Fin 1) (-a) * replicateRow (Fin 1) b = Y + vecMulVec a b := by
      ext i j
      simp [Matrix.mul_apply, vecMulVec_apply]
    rw [hdet1, hsub, det_fromBlocks_one₁₁, hprod]
  let r₀ : Fin (m + 1) → R := Pi.single 0 1
  let r₁ : Fin (m + 1) → R := Fin.cases 0 b
  have hrow0 : (Fin.cases 1 b : Fin (m + 1) → R) = r₀ + r₁ := by
    ext j
    cases j using Fin.cases with
    | zero => simp [r₀, r₁]
    | succ j => simp [r₀, r₁, Fin.succ_ne_zero]
  have hM₁_border : M₁.det = (borderMat a b Y).det := by
    dsimp [M₁]
    rw [hrow0, det_updateRow_add]
    have hzero : ((borderMat a b Y).updateRow 0 r₀).det = 0 := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp only [updateRow_self, Fin.val_zero, pow_zero, one_mul]
      have hr₀0 : r₀ 0 = 1 := Pi.single_eq_same 0 1
      have hsub_Y :
          ((borderMat a b Y).updateRow 0 r₀).submatrix
              Fin.succ (0 : Fin (m + 1)).succAbove = Y := by
        ext i j
        simp [r₀, Fin.succ_ne_zero]
      have hrest :
          ∑ j : Fin m, (-1 : R) ^ ((j.succ : Fin (m + 1)) : ℕ) * r₀ j.succ *
            (((borderMat a b Y).updateRow 0 r₀).submatrix
              Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hr₀j : r₀ j.succ = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1
        rw [hr₀j, mul_zero, zero_mul]
      rw [hr₀0, one_mul, hsub_Y, hrest, add_zero]
      exact hY.det_eq_zero_of_odd (by simpa using hm)
    have hupd : (borderMat a b Y).updateRow 0 r₁ = borderMat a b Y := by
      ext i j
      cases i using Fin.cases with
      | zero => cases j using Fin.cases <;> simp [r₁]
      | succ i => simp [r₁]
    rw [hzero, zero_add, hupd]
  exact hM₁_schur.symm.trans hM₁_border

private noncomputable def oddLinearForm {m : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    (a : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) : R :=
  ∑ i : Fin m, (-1 : R) ^ (i : ℕ) * a i * Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)

private theorem oddLinearForm_add {m : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    (a₁ a₂ : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) :
    oddLinearForm hm (a₁ + a₂) Y = oddLinearForm hm a₁ Y + oddLinearForm hm a₂ Y := by
  simp only [oddLinearForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem det_borderMat_self {m : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a : Fin m → R) :
    (borderMat a a Y).det = oddLinearForm hm a Y ^ 2 := by
  have hodd := hm
  obtain ⟨k, rfl⟩ := hodd
  let e : Fin (2 * (k + 1)) ≃ Fin ((2 * k + 1) + 1) := finCongr (by omega)
  let B : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R := (borderMat a a Y).submatrix e e
  have hB_alt : B.IsAlternating := by
    refine IsAlternating.submatrix ?_ e
    refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · ext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · simp
      · simp
      · rw [transpose_apply, borderMat_succ_succ, Matrix.neg_apply, borderMat_succ_succ,
          hY.apply_symm]
    · cases i using Fin.cases with
      | zero => simp
      | succ i => simp [hY.diag_eq_zero]
  have hdet_B : (borderMat a a Y).det = B.det := (det_submatrix_equiv_self e _).symm
  rw [hdet_B, ← pfaffian_sq_eq_det hB_alt.transpose_eq_neg hB_alt.diag_eq_zero]
  congr 1
  rw [pfaffian_succ]
  simp only [oddLinearForm]
  have he0 : e 0 = 0 := Fin.ext rfl
  have hes (j : Fin (2 * k + 1)) : e j.succ = j.succ := Fin.ext rfl
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0j : B 0 j.succ = a j := by
    change borderMat a a Y (e 0) (e j.succ) = a j
    rw [he0, hes, borderMat_zero_succ]
  have hsub :
      (B.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian =
        Y.principalSubPfaffian (EvenFinset.eraseSingle hm j) := by
    symm
    have hcard : (EvenFinset.eraseSingle hm j).1.card = 2 * k := by
      rw [EvenFinset.card_eraseSingle]
      omega
    rw [principalSubPfaffian_eq_of_strictMono Y (EvenFinset.eraseSingle hm j)
      (Fin.strictMono_succAbove j)
      (fun r ↦ (EvenFinset.mem_eraseSingle_iff hm j _).mpr (Fin.succAbove_ne j r))
      hcard]
    congr 1
  rw [h0j, hsub]

private theorem det_borderMat_add_right {m : ℕ} {R : Type*} [CommRing R]
    (a b₁ b₂ : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) :
    (borderMat a (b₁ + b₂) Y).det = (borderMat a b₁ Y).det + (borderMat a b₂ Y).det := by
  have hmat : borderMat a (b₁ + b₂) Y =
      (borderMat a b₁ Y).updateRow 0 (Fin.cases 0 b₁ + Fin.cases 0 b₂) := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp
    | succ i => cases j using Fin.cases <;> simp
  have h1 : (borderMat a b₁ Y).updateRow 0 (Fin.cases 0 b₁) = borderMat a b₁ Y := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp
    | succ i => simp
  have h2 : (borderMat a b₁ Y).updateRow 0 (Fin.cases 0 b₂) = borderMat a b₂ Y := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp
    | succ i => cases j using Fin.cases <;> simp
  rw [hmat, det_updateRow_add, h1, h2]

private theorem det_borderMat_add_left {m : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ b : Fin m → R) (Y : Matrix (Fin m) (Fin m) R) :
    (borderMat (a₁ + a₂) b Y).det = (borderMat a₁ b Y).det + (borderMat a₂ b Y).det := by
  have hmat : borderMat (a₁ + a₂) b Y =
      (borderMat a₁ b Y).updateCol 0 (Fin.cases 0 (-a₁) + Fin.cases 0 (-a₂)) := by
    ext i j
    cases j using Fin.cases with
    | zero => cases i using Fin.cases <;> simp [add_comm]
    | succ j => cases i using Fin.cases <;> simp
  have h1 : (borderMat a₁ b Y).updateCol 0 (Fin.cases 0 (-a₁)) = borderMat a₁ b Y := by
    ext i j
    cases j using Fin.cases with
    | zero => cases i using Fin.cases <;> simp
    | succ j => simp
  have h2 : (borderMat a₁ b Y).updateCol 0 (Fin.cases 0 (-a₂)) = borderMat a₂ b Y := by
    ext i j
    cases j using Fin.cases with
    | zero => cases i using Fin.cases <;> simp
    | succ j => cases i using Fin.cases <;> simp
  rw [hmat, det_updateCol_add, h1, h2]

private theorem det_borderMat_swap {m : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Yᵀ = -Y) (a b : Fin m → R) :
    (borderMat a b Y).det = (borderMat b a Y).det := by
  have hy (r s : Fin m) : Y s r = -Y r s := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hY r) s
  have htr : (borderMat a b Y)ᵀ = -borderMat b a Y := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · simp
    · simp
    · rw [transpose_apply, borderMat_succ_succ, Matrix.neg_apply, borderMat_succ_succ, hy]
  calc (borderMat a b Y).det
      = (borderMat a b Y)ᵀ.det := (det_transpose _).symm
    _ = (-borderMat b a Y).det := by rw [htr]
    _ = (-1 : R) ^ (m + 1) * (borderMat b a Y).det := by rw [det_neg, Fintype.card_fin]
    _ = (borderMat b a Y).det := by rw [hm.add_one.neg_one_pow, one_mul]

/-- **Odd-size rank-one perturbation determinant factorization**: for an odd-size alternating
matrix `Y : Matrix (Fin m) (Fin m) R` and vectors `a, b : Fin m → R` over any commutative ring `R`,
`(Y + vecMulVec a b).det` factors as the product of the signed cofactor linear forms
`(∑ i, (-1)^i * a i * Y.principalSubPfaffian (EvenFinset.eraseSingle hm i))` and
`(∑ j, (-1)^j * b j * Y.principalSubPfaffian (EvenFinset.eraseSingle hm j))`. -/
theorem det_add_vecMulVec_of_odd {m : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a b : Fin m → R) :
    (Y + vecMulVec a b).det =
      (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * a i *
          Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) *
        (∑ j : Fin m, (-1 : R) ^ (j : ℕ) * b j *
          Y.principalSubPfaffian (EvenFinset.eraseSingle hm j)) := by
  let Idx := StrictUpperIdx m ⊕ Fin m ⊕ Fin m
  let A := MvPolynomial Idx ℤ
  let Y_u : Matrix (Fin m) (Fin m) A := ofStrictUpper (fun e ↦ MvPolynomial.X (Sum.inl e))
  let a_u : Fin m → A := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inl i))
  let b_u : Fin m → A := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inr i))
  have hY_u : Y_u.IsAlternating := isAlternating_ofStrictUpper _
  have hpol_l :
      (borderMat (a_u + b_u) (a_u + b_u) Y_u).det =
        (borderMat a_u a_u Y_u).det + (2 : A) * (borderMat a_u b_u Y_u).det +
          (borderMat b_u b_u Y_u).det := by
    rw [det_borderMat_add_left, det_borderMat_add_right, det_borderMat_add_right,
      det_borderMat_swap hm hY_u.transpose_eq_neg b_u a_u]
    ring
  have hpol_r :
      (borderMat (a_u + b_u) (a_u + b_u) Y_u).det =
        (borderMat a_u a_u Y_u).det +
          (2 : A) * (oddLinearForm hm a_u Y_u * oddLinearForm hm b_u Y_u) +
          (borderMat b_u b_u Y_u).det := by
    rw [det_borderMat_self hm hY_u (a_u + b_u), oddLinearForm_add, add_sq,
      ← det_borderMat_self hm hY_u a_u, ← det_borderMat_self hm hY_u b_u]
    ring
  have htwo_eq :
      (2 : A) * (borderMat a_u b_u Y_u).det =
        (2 : A) * (oddLinearForm hm a_u Y_u * oddLinearForm hm b_u Y_u) := by
    have hdiff := hpol_l.symm.trans hpol_r
    linear_combination hdiff
  have h2_ne : (2 : A) ≠ 0 := by
    intro h2
    have hc := congrArg (MvPolynomial.constantCoeff (R := ℤ) (σ := Idx)) h2
    rw [map_ofNat, map_zero] at hc
    omega
  have hborder_eq :
      (borderMat a_u b_u Y_u).det = oddLinearForm hm a_u Y_u * oddLinearForm hm b_u Y_u :=
    mul_left_cancel₀ h2_ne htwo_eq
  have hA_eq :
      (Y_u + vecMulVec a_u b_u).det = oddLinearForm hm a_u Y_u * oddLinearForm hm b_u Y_u :=
    (det_add_vecMulVec_eq_det_borderMat hm hY_u a_u b_u).trans hborder_eq
  let φ : A →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun e ↦ Y e.1.1 e.1.2) (Sum.elim a b))
  have hY_phi : Y_u.map φ = Y := map_ofStrictUpper_sumInl Y hY a b
  have ha_phi : ∀ i, φ (a_u i) = a i := fun i ↦ by
    dsimp only [a_u, φ]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hb_phi : ∀ i, φ (b_u i) = b i := fun i ↦ by
    dsimp only [b_u, φ]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hmat_phi : (Y_u + vecMulVec a_u b_u).map φ = Y + vecMulVec a b := by
    ext i j
    have hY_ij : φ (Y_u i j) = Y i j := by rw [← Matrix.map_apply (f := φ), hY_phi]
    simp [vecMulVec_apply, ha_phi, hb_phi, hY_ij]
  have hL_phi (x_u : Fin m → A) (x : Fin m → R) (hx : ∀ i, φ (x_u i) = x i) :
      φ (oddLinearForm hm x_u Y_u) = oddLinearForm hm x Y := by
    simp only [oddLinearForm, map_sum, map_mul, map_pow, map_neg, map_one,
      φ.map_principalSubPfaffian, hY_phi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx i]
  have hres := congrArg φ hA_eq
  rw [φ.map_det, RingHom.mapMatrix_apply, hmat_phi, map_mul, hL_phi a_u a ha_phi,
    hL_phi b_u b hb_phi] at hres
  exact hres

/-- **Odd-size rank-one perturbation determinant factorization for skew-symmetric matrices in
`2`-torsion-free rings**: whenever doubling has trivial kernel (`∀ x : R, x + x = 0 → x = 0`),
`Yᵀ = -Y` suffices in place of `Y.IsAlternating`. -/
theorem det_add_vecMulVec_of_odd_of_transpose_eq_neg {m : ℕ} {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) (hm : Odd m) {Y : Matrix (Fin m) (Fin m) R}
    (hY : Yᵀ = -Y) (a b : Fin m → R) :
    (Y + vecMulVec a b).det =
      (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * a i *
          Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) *
        (∑ j : Fin m, (-1 : R) ^ (j : ℕ) * b j *
          Y.principalSubPfaffian (EvenFinset.eraseSingle hm j)) :=
  det_add_vecMulVec_of_odd hm ((isAlternating_iff_transpose_eq_neg h2 Y).mpr hY) a b

end OddRankOne

/-! ### 3. Symmetric Rank-One Perturbations (`a = b`) -/

section SymmetricRankOne

/-- **Even-size symmetric rank-one perturbation**: for an even-size alternating matrix `Y`,
`(Y + vecMulVec a a).det = evenPfaffian hm Y ^ 2`. -/
theorem det_add_vecMulVec_self_of_even {m : ℕ} {R : Type*} [CommRing R] (hm : Even m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a : Fin m → R) :
    (Y + vecMulVec a a).det = evenPfaffian hm Y ^ 2 := by
  rw [det_add_vecMulVec_of_even hm hY a a]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m,
        if hij : i < j then
          (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * a j - a j * a i) *
            Y.principalSubPfaffian
              ((EvenFinset.univEven hm).erasePair (EvenFinset.mem_univEven hm i)
                (EvenFinset.mem_univEven hm j) hij.ne)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [mul_comm (a j) (a i), sub_self, mul_zero, zero_mul]
    · rfl
  rw [hsum, add_zero, sq]

/-- **Even-size symmetric rank-one invariance of the determinant**: for an even-size alternating
matrix `Y`, adding a symmetric rank-one matrix `vecMulVec a a` leaves the determinant unchanged:
`(Y + vecMulVec a a).det = Y.det`. -/
theorem det_add_vecMulVec_self_eq_det_of_even {m : ℕ} {R : Type*} [CommRing R] (hm : Even m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a : Fin m → R) :
    (Y + vecMulVec a a).det = Y.det := by
  rw [det_add_vecMulVec_self_of_even hm hY a, IsAlternating.evenPfaffian_sq_eq_det hY hm]

/-- **Odd-size symmetric rank-one perturbation**: for an odd-size alternating matrix `Y`,
`(Y + vecMulVec a a).det` equals
`(∑ i, (-1)^i * a i * Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) ^ 2`. -/
theorem det_add_vecMulVec_self_of_odd {m : ℕ} {R : Type*} [CommRing R] (hm : Odd m)
    {Y : Matrix (Fin m) (Fin m) R} (hY : Y.IsAlternating) (a : Fin m → R) :
    (Y + vecMulVec a a).det =
      (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * a i *
        Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) ^ 2 := by
  rw [det_add_vecMulVec_of_odd hm hY a a, sq]

/-- **Even-size symmetric rank-one perturbation for skew-symmetric matrices in `2`-torsion-free
rings**: `(Y + vecMulVec a a).det = evenPfaffian hm Y ^ 2`. -/
theorem det_add_vecMulVec_self_of_even_of_transpose_eq_neg {m : ℕ} {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) (hm : Even m) {Y : Matrix (Fin m) (Fin m) R}
    (hY : Yᵀ = -Y) (a : Fin m → R) :
    (Y + vecMulVec a a).det = evenPfaffian hm Y ^ 2 :=
  det_add_vecMulVec_self_of_even hm ((isAlternating_iff_transpose_eq_neg h2 Y).mpr hY) a

/-- **Even-size symmetric rank-one invariance for skew-symmetric matrices in `2`-torsion-free
rings**: `(Y + vecMulVec a a).det = Y.det`. -/
theorem det_add_vecMulVec_self_eq_det_of_even_of_transpose_eq_neg {m : ℕ} {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) (hm : Even m) {Y : Matrix (Fin m) (Fin m) R}
    (hY : Yᵀ = -Y) (a : Fin m → R) :
    (Y + vecMulVec a a).det = Y.det :=
  det_add_vecMulVec_self_eq_det_of_even hm ((isAlternating_iff_transpose_eq_neg h2 Y).mpr hY) a

/-- **Odd-size symmetric rank-one perturbation for skew-symmetric matrices in `2`-torsion-free
rings**: `(Y + vecMulVec a a).det` equals
`(∑ i, (-1)^i * a i * Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) ^ 2`. -/
theorem det_add_vecMulVec_self_of_odd_of_transpose_eq_neg {m : ℕ} {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) (hm : Odd m) {Y : Matrix (Fin m) (Fin m) R}
    (hY : Yᵀ = -Y) (a : Fin m → R) :
    (Y + vecMulVec a a).det =
      (∑ i : Fin m, (-1 : R) ^ (i : ℕ) * a i *
        Y.principalSubPfaffian (EvenFinset.eraseSingle hm i)) ^ 2 :=
  det_add_vecMulVec_self_of_odd hm ((isAlternating_iff_transpose_eq_neg h2 Y).mpr hY) a

end SymmetricRankOne

/-! ### 4. Concrete Non-Vacuity and Characteristic-2 Sharpness Checks -/

section Witnesses

private theorem evenPfaffian_upperOnesAlt {R : Type*} [CommRing R] {m : ℕ} (hm : Even m) :
    evenPfaffian hm (upperOnesAlt R m) = 1 := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hm
  subst hk
  rw [evenPfaffian_eq_pfaffian, ← (isAlternating_upperOnesAlt R (2 * k)).pfaffian_eq_pfaffian,
    pfaffian_upperOnesAlt]

private theorem sum_upperOnesAlt_erasePair_fin_four {R : Type*} [CommRing R]
    (hm : Even 4) (a b : Fin 4 → R) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      if hij : i < j then
        (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
          (upperOnesAlt R 4).principalSubPfaffian
            ((EvenFinset.univEven hm).erasePair
              (EvenFinset.mem_univEven hm i)
              (EvenFinset.mem_univEven hm j) hij.ne)
      else 0) =
      (a 0 * b 1 - a 1 * b 0) - (a 0 * b 2 - a 2 * b 0) + (a 0 * b 3 - a 3 * b 0) +
        (a 1 * b 2 - a 2 * b 1) - (a 1 * b 3 - a 3 * b 1) + (a 2 * b 3 - a 3 * b 2) := by
  simp only [principalSubPfaffian_upperOnesAlt, mul_one]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  have hlt : ∀ x y : Fin 4, x < y ↔ (x : ℕ) < (y : ℕ) := fun _ _ ↦ Fin.lt_def
  simp only [hlt]
  norm_num
  ring

/-- Concrete `[Nontrivial]` non-vacuity check in dimension `4` for
`det_add_vecMulVec_of_even`: `a ≠ 0`, `b ≠ 0`, `a ≠ b`, and
`(Y + vecMulVec a b).det = -1 ≠ 0` over every nontrivial commutative ring `R`. -/
theorem exists_det_add_vecMulVec_of_even_nontrivial_fin_four
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (Y : Matrix (Fin 4) (Fin 4) R) (a b : Fin 4 → R),
      Y.IsAlternating ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (Y + vecMulVec a b).det = -1 ∧ (Y + vecMulVec a b).det ≠ 0 ∧
        (Y + vecMulVec a b).det =
          evenPfaffian (by decide : Even 4) Y *
            (evenPfaffian (by decide : Even 4) Y +
              ∑ i : Fin 4, ∑ j : Fin 4,
                if hij : i < j then
                  (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
                    Y.principalSubPfaffian
                      ((EvenFinset.univEven (by decide : Even 4)).erasePair
                        (EvenFinset.mem_univEven (by decide : Even 4) i)
                        (EvenFinset.mem_univEven (by decide : Even 4) j) hij.ne)
                else 0) := by
  let Y : Matrix (Fin 4) (Fin 4) R := upperOnesAlt R 4
  let a : Fin 4 → R := ![0, 1, 0, 0]
  let b : Fin 4 → R := ![1, 0, 0, 1]
  have hY : Y.IsAlternating := isAlternating_upperOnesAlt R 4
  have hpf : evenPfaffian (by decide : Even 4) Y = 1 := evenPfaffian_upperOnesAlt _
  have hdet : (Y + vecMulVec a b).det = -1 := by
    rw [det_add_vecMulVec_of_even (by decide : Even 4) hY a b, hpf]
    dsimp only [Y]
    rw [sum_upperOnesAlt_erasePair_fin_four]
    have ha0 : a 0 = 0 := rfl
    have ha1 : a 1 = 1 := rfl
    have ha2 : a 2 = 0 := rfl
    have ha3 : a 3 = 0 := rfl
    have hb0 : b 0 = 1 := rfl
    have hb1 : b 1 = 0 := rfl
    have hb2 : b 2 = 0 := rfl
    have hb3 : b 3 = 1 := rfl
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    ring
  refine ⟨Y, a, b, hY, ?_, ?_, ?_, hdet, ?_,
    det_add_vecMulVec_of_even (by decide : Even 4) hY a b⟩
  · intro h0
    have h1 := congrFun h0 1
    simp [a] at h1
  · intro h0
    have h1 := congrFun h0 0
    simp [b] at h1
  · intro h0
    have h1 := congrFun h0 0
    simp [a, b] at h1
  · rw [hdet]
    exact neg_ne_zero.mpr one_ne_zero

/-- Concrete `ℤ` non-vacuity check in dimension `4` for `det_add_vecMulVec_of_even` with
both the correction sum (`1 ≠ 0`) and `(Y + vecMulVec a b).det = 2 ≠ 0` nontrivial. -/
theorem det_add_vecMulVec_of_even_int_fin_four :
    let Y : Matrix (Fin 4) (Fin 4) ℤ := upperOnesAlt ℤ 4
    let a : Fin 4 → ℤ := ![1, 0, 0, 0]
    let b : Fin 4 → ℤ := ![0, 1, 0, 0]
    Y.IsAlternating ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (Y + vecMulVec a b).det = 2 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        if hij : i < j then
          (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
            Y.principalSubPfaffian
              ((EvenFinset.univEven (by decide : Even 4)).erasePair
                (EvenFinset.mem_univEven (by decide : Even 4) i)
                (EvenFinset.mem_univEven (by decide : Even 4) j) hij.ne)
        else 0) = 1 := by
  dsimp only
  refine ⟨isAlternating_upperOnesAlt ℤ 4, by decide, by decide, by decide, ?_, ?_⟩
  · rw [det_add_vecMulVec_of_even (by decide : Even 4) (isAlternating_upperOnesAlt ℤ 4),
      evenPfaffian_upperOnesAlt, sum_upperOnesAlt_erasePair_fin_four]
    decide
  · rw [sum_upperOnesAlt_erasePair_fin_four]
    decide

/-- Concrete `[Nontrivial]` non-vacuity check in dimension `3` for
`det_add_vecMulVec_of_odd`: `a ≠ 0`, `b ≠ 0`, `a ≠ b`, and `(Y + vecMulVec a b).det = 1 ≠ 0`
over every nontrivial commutative ring `R`. -/
theorem exists_det_add_vecMulVec_of_odd_nontrivial_fin_three
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (Y : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R),
      Y.IsAlternating ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (Y + vecMulVec a b).det = 1 ∧ (Y + vecMulVec a b).det ≠ 0 ∧
        (Y + vecMulVec a b).det =
          (∑ i : Fin 3, (-1 : R) ^ (i : ℕ) * a i *
              Y.principalSubPfaffian (EvenFinset.eraseSingle (by decide : Odd 3) i)) *
            (∑ j : Fin 3, (-1 : R) ^ (j : ℕ) * b j *
              Y.principalSubPfaffian (EvenFinset.eraseSingle (by decide : Odd 3) j)) := by
  let Y : Matrix (Fin 3) (Fin 3) R := upperOnesAlt R 3
  let a : Fin 3 → R := ![1, 1, 1]
  let b : Fin 3 → R := ![1, 0, 0]
  have hY : Y.IsAlternating := isAlternating_upperOnesAlt R 3
  have hm : Odd 3 := by decide
  have hdet : (Y + vecMulVec a b).det = 1 := by
    rw [det_add_vecMulVec_of_odd hm hY a b]
    simp only [Y, principalSubPfaffian_upperOnesAlt, mul_one, Fin.sum_univ_three]
    simp [a, b]
  refine ⟨Y, a, b, hY, ?_, ?_, ?_, hdet, ?_, det_add_vecMulVec_of_odd hm hY a b⟩
  · intro h0
    have h1 := congrFun h0 0
    simp [a] at h1
  · intro h0
    have h1 := congrFun h0 0
    simp [b] at h1
  · intro h0
    have h1 := congrFun h0 1
    simp [a, b] at h1
  · rw [hdet]
    exact one_ne_zero

/-- Concrete `[Nontrivial]` non-vacuity checks in dimensions `2` and `3` for the symmetric
rank-one perturbation formulas (`a = b`, `a ≠ 0`, nonzero determinant `1`). -/
theorem exists_det_add_vecMulVec_self_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ (Y : Matrix (Fin 2) (Fin 2) R) (a : Fin 2 → R),
      Y.IsAlternating ∧ a ≠ 0 ∧ (Y + vecMulVec a a).det = 1 ∧ (Y + vecMulVec a a).det ≠ 0 ∧
        (Y + vecMulVec a a).det = evenPfaffian (by decide : Even 2) Y ^ 2 ∧
        (Y + vecMulVec a a).det = Y.det) ∧
    (∃ (Y : Matrix (Fin 3) (Fin 3) R) (a : Fin 3 → R),
      Y.IsAlternating ∧ a ≠ 0 ∧ (Y + vecMulVec a a).det = 1 ∧ (Y + vecMulVec a a).det ≠ 0 ∧
        (Y + vecMulVec a a).det =
          (∑ i : Fin 3, (-1 : R) ^ (i : ℕ) * a i *
            Y.principalSubPfaffian (EvenFinset.eraseSingle (by decide : Odd 3) i)) ^ 2) := by
  refine ⟨⟨upperOnesAlt R 2, ![1, 1], isAlternating_upperOnesAlt R 2, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨upperOnesAlt R 3, ![1, 1, 1], isAlternating_upperOnesAlt R 3, ?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have h1 := congrFun h0 0
    simp at h1
  · rw [det_add_vecMulVec_self_of_even (by decide : Even 2) (isAlternating_upperOnesAlt R 2),
      evenPfaffian_upperOnesAlt, one_pow]
  · rw [det_add_vecMulVec_self_of_even (by decide : Even 2) (isAlternating_upperOnesAlt R 2),
      evenPfaffian_upperOnesAlt, one_pow]
    exact one_ne_zero
  · exact det_add_vecMulVec_self_of_even (by decide : Even 2) (isAlternating_upperOnesAlt R 2)
      ![1, 1]
  · exact det_add_vecMulVec_self_eq_det_of_even (by decide : Even 2)
      (isAlternating_upperOnesAlt R 2) ![1, 1]
  · intro h0
    have h1 := congrFun h0 0
    simp at h1
  · rw [det_add_vecMulVec_self_of_odd (by decide : Odd 3) (isAlternating_upperOnesAlt R 3)]
    simp [principalSubPfaffian_upperOnesAlt, Fin.sum_univ_three]
  · rw [det_add_vecMulVec_self_of_odd (by decide : Odd 3) (isAlternating_upperOnesAlt R 3)]
    simp only [principalSubPfaffian_upperOnesAlt, mul_one, Fin.sum_univ_three]
    norm_num
  · exact det_add_vecMulVec_self_of_odd (by decide : Odd 3)
      (isAlternating_upperOnesAlt R 3) ![1, 1, 1]

/-- **Characteristic-`2` sharpness for even-size rank-one perturbations**: over `ZMod 2` in
dimension `2`, the identity matrix `Y = 1` satisfies `Yᵀ = -Y`, while `¬ Y.IsAlternating`,
`a ≠ 0`, `b ≠ 0`, `a ≠ b`, `(Y + vecMulVec a b).det = 1`, and the even-size factorization formula
evaluates to `0 ≠ 1`. -/
theorem exists_zmod_two_transpose_eq_neg_det_add_vecMulVec_even_ne :
    ∃ (Y : Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Fin 2 → ZMod 2),
      Yᵀ = -Y ∧ ¬ Y.IsAlternating ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (Y + vecMulVec a b).det ≠
          evenPfaffian (even_two_mul 1) Y *
            (evenPfaffian (even_two_mul 1) Y +
              ∑ i : Fin 2, ∑ j : Fin 2,
                if hij : i < j then
                  (-1 : ZMod 2) ^ ((i : ℕ) + (j : ℕ) + 1) * (a i * b j - a j * b i) *
                    Y.principalSubPfaffian
                      ((EvenFinset.univEven (even_two_mul 1)).erasePair
                        (EvenFinset.mem_univEven (even_two_mul 1) i)
                        (EvenFinset.mem_univEven (even_two_mul 1) j) hij.ne)
                else 0) := by
  let Y : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let a : Fin 2 → ZMod 2 := ![1, 0]
  let b : Fin 2 → ZMod 2 := ![0, 1]
  have htr : Yᵀ = -Y := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hnalt : ¬ Y.IsAlternating := fun h ↦ one_ne_zero (h.diag_eq_zero 0)
  have hpf0 : evenPfaffian (even_two_mul 1) Y = 0 := by
    rw [evenPfaffian_eq_pfaffian, pfaffian_fin_two]
    rfl
  have hdet1 : (Y + vecMulVec a b).det = 1 := by
    rw [det_fin_two]
    decide
  refine ⟨Y, a, b, htr, hnalt, by decide, by decide, by decide, ?_⟩
  rw [hpf0, zero_mul, hdet1]
  exact one_ne_zero

/-- **Characteristic-`2` sharpness for odd-size rank-one perturbations**: over `ZMod 2` in
dimension `3`, the identity matrix `Y = 1` satisfies `Yᵀ = -Y`, while `¬ Y.IsAlternating`,
`a ≠ 0`, `b ≠ 0`, `a ≠ b`, `(Y + vecMulVec a b).det = 1`, and the odd-size factorization formula
evaluates to `0 ≠ 1`. -/
theorem exists_zmod_two_transpose_eq_neg_det_add_vecMulVec_odd_ne :
    ∃ (Y : Matrix (Fin 3) (Fin 3) (ZMod 2)) (a b : Fin 3 → ZMod 2),
      Yᵀ = -Y ∧ ¬ Y.IsAlternating ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (Y + vecMulVec a b).det ≠
          (∑ i : Fin 3, (-1 : ZMod 2) ^ (i : ℕ) * a i *
              Y.principalSubPfaffian (EvenFinset.eraseSingle (by decide : Odd 3) i)) *
            (∑ j : Fin 3, (-1 : ZMod 2) ^ (j : ℕ) * b j *
              Y.principalSubPfaffian (EvenFinset.eraseSingle (by decide : Odd 3) j)) := by
  let Y : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
  let a : Fin 3 → ZMod 2 := ![1, 0, 0]
  let b : Fin 3 → ZMod 2 := ![0, 1, 0]
  have htr : Yᵀ = -Y := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hnalt : ¬ Y.IsAlternating := fun h ↦ one_ne_zero (h.diag_eq_zero 0)
  have hsub0 (i : Fin 3) :
      Y.principalSubPfaffian (EvenFinset.eraseSingle (by decide : Odd 3) i) = 0 := by
    let S := EvenFinset.eraseSingle (by decide : Odd 3) i
    have hcard : S.1.card = 2 * 1 := by
      rw [EvenFinset.card_eraseSingle]
    change Y.principalSubPfaffian S = 0
    rw [principalSubPfaffian_eq_of_strictMono Y S (S.1.orderEmbOfFin hcard).strictMono
      (fun k ↦ Finset.orderEmbOfFin_mem S.1 hcard k) hcard, pfaffian_fin_two, submatrix_apply]
    have hne : S.1.orderEmbOfFin hcard 0 ≠ S.1.orderEmbOfFin hcard 1 :=
      (S.1.orderEmbOfFin hcard).injective.ne (by decide)
    simp [Y, hne]
  have hdet1 : (Y + vecMulVec a b).det = 1 := by
    rw [det_fin_three]
    decide
  refine ⟨Y, a, b, htr, hnalt, by decide, by decide, by decide, ?_⟩
  simp_rw [hsub0, mul_zero, Finset.sum_const_zero, zero_mul, hdet1]
  exact one_ne_zero

end Witnesses

end Papers.arxiv_2603_21021
