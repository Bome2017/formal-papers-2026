module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2608_02734.FejerRiesz

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unitary $4 \times 4$ Matrix Polynomial Completion and Factorization

This module builds on `FejerRiesz` to prove:

* `exists_unitary_matrix_poly_of_parity_polys`: given real even/odd polynomials
  $p_{\mathrm{even}}, p_{\mathrm{odd}}$ of degree $\le d$ satisfying
  $p_{\mathrm{even}}(x)^2 + p_{\mathrm{odd}}(x)^2 \le 1$ on $[-1, 1]$, constructs a $4 \times 4$
  matrix polynomial $M(w) = \sum_{k=0}^d M_k w^k$ unitary on $|w| = 1$ whose phase-unshifted
  $(0, 0)$-block under $H_2 = I_2 \otimes H$ evaluates to
  $p_{\mathrm{even}}(\cos \theta) + i p_{\mathrm{odd}}(\cos \theta)$ at $w = e^{\pm 2 i \theta}$.
* `unitary_matrix_poly_factorization`: every $4 \times 4$ matrix polynomial $M(w)$ of degree
  $\le N$ unitary on $|w| = 1$ factors into $N$ diagonal-phase steps
  $M(w) = R_N D_{r_N}(w) \cdots R_1 D_{r_1}(w) R_0$ with $R_j \in U(4)$ and
  $D_r(w) = \mathrm{diag}(w, \dots, w, 1, \dots, 1)$.
-/

public section

open Filter Set Polynomial
open scoped Real Topology Matrix

namespace Papers.arxiv_2608_02734

/-! ### Auxiliary Polynomial & Summation Lemmas -/

private theorem coeff_comp_neg_X (p : Polynomial ℝ) (j : ℕ) :
    (p.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]; ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow]
    have h1 : Polynomial.C a * ((-1 : Polynomial ℝ) ^ n * Polynomial.X ^ n) =
        Polynomial.monomial n (a * (-1 : ℝ) ^ n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one]; ring
    rw [h1, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp; ring
    · simp [h]

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-! ### Unitary $4 \times 4$ Matrix Polynomial Completion from Parity Polynomials -/

/-- The unitary $4 \times 4$ Hadamard-block gate $H_2 = I_2 \otimes H$ on `Fin 4`. -/
noncomputable def hadamard4 : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  Matrix.of ![
    ![s, s, 0, 0],
    ![s, -s, 0, 0],
    ![0, 0, s, s],
    ![0, 0, s, -s]
  ]

theorem hadamard4_mem_unitaryGroup : hadamard4 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change hadamard4ᴴ * hadamard4 = 1
  ext i j
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  fin_cases i <;> fin_cases j <;>
    simp [hadamard4, Matrix.mul_apply, Fin.sum_univ_four, hs2] <;>
    norm_num

/-- Diagonal phase matrix $D_r(w) = \mathrm{diag}(w, \dots, w, 1, \dots, 1)$ on `Fin 4`
with $w$ on the first $r$ entries ($i < r$) and $1$ on the remaining entries ($i \ge r$). -/
def diagPhase4 (r : Fin 5) (w : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i : Fin 4 => if i.1 < r.1 then w else 1

theorem diagPhase4_mulVec (r : Fin 5) (w : ℂ) (u : Fin 4 → ℂ) (i : Fin 4) :
    (diagPhase4 r w *ᵥ u) i = (if i.1 < r.1 then w else 1) * u i := by
  simp [diagPhase4, Matrix.mulVec_diagonal]

theorem diagPhase4_mem_unitaryGroup (r : Fin 5) {w : ℂ} (hw : ‖w‖ = 1) :
    diagPhase4 r w ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (diagPhase4 r w)ᴴ * diagPhase4 r w = 1
  ext i j
  have hww : starRingEnd ℂ w * w = 1 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hw, one_pow, Complex.ofReal_one]
  simp only [diagPhase4, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs <;> simp [hww]
  · simp [hij]

/-- Evaluate a degree-$\le N$ matrix polynomial $M(w) = \sum_{k=0}^{N} M_k w^k$. -/
def evalMatrixPoly (N : ℕ) (M : ℕ → Matrix (Fin 4) (Fin 4) ℂ) (w : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ k ∈ Finset.range (N + 1), w ^ k • M k

/-- Diagonal phase matrix $D_e(z) = \mathrm{diag}(1, z, 1, z)$ used for even degree $d$. -/
def diagEven (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i : Fin 4 => if i = 1 ∨ i = 3 then z else 1

/-- Left diagonal phase matrix $D_L(z) = \mathrm{diag}(1, z^{-1}, z^{-1}, 1)$ for odd $d$. -/
noncomputable def diagOddL (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i : Fin 4 => if i = 1 ∨ i = 2 then z⁻¹ else 1

/-- Right diagonal phase matrix $D_R(z) = \mathrm{diag}(z, 1, 1, z)$ for odd $d$. -/
def diagOddR (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i : Fin 4 => if i = 0 ∨ i = 3 then z else 1

theorem diagEven_mulVec (z : ℂ) (u : Fin 4 → ℂ) (i : Fin 4) :
    (diagEven z *ᵥ u) i = (if i = 1 ∨ i = 3 then z else 1) * u i := by
  simp [diagEven, Matrix.mulVec_diagonal]

theorem diagEven_inv_mulVec {z : ℂ} (hz : z ≠ 0) (u : Fin 4 → ℂ) (i : Fin 4) :
    ((diagEven z)⁻¹ *ᵥ u) i = (if i = 1 ∨ i = 3 then z⁻¹ else 1) * u i := by
  have hinv : (diagEven z)⁻¹ =
      Matrix.diagonal fun j : Fin 4 => if j = 1 ∨ j = 3 then z⁻¹ else 1 := by
    refine Matrix.inv_eq_left_inv ?_
    unfold diagEven
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;> simp [hz]
    · simp [hab]
  rw [hinv, Matrix.mulVec_diagonal]

theorem diagOddL_inv_mulVec {z : ℂ} (hz : z ≠ 0) (u : Fin 4 → ℂ) (i : Fin 4) :
    ((diagOddL z)⁻¹ *ᵥ u) i = (if i = 1 ∨ i = 2 then z else 1) * u i := by
  have hinv : (diagOddL z)⁻¹ =
      Matrix.diagonal fun j : Fin 4 => if j = 1 ∨ j = 2 then z else 1 := by
    refine Matrix.inv_eq_left_inv ?_
    unfold diagOddL
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;> simp [hz]
    · simp [hab]
  rw [hinv, Matrix.mulVec_diagonal]

theorem diagOddR_inv_mulVec {z : ℂ} (hz : z ≠ 0) (u : Fin 4 → ℂ) (i : Fin 4) :
    ((diagOddR z)⁻¹ *ᵥ u) i = (if i = 0 ∨ i = 3 then z⁻¹ else 1) * u i := by
  have hinv : (diagOddR z)⁻¹ =
      Matrix.diagonal fun j : Fin 4 => if j = 0 ∨ j = 3 then z⁻¹ else 1 := by
    refine Matrix.inv_eq_left_inv ?_
    unfold diagOddR
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;> simp [hz]
    · simp [hab]
  rw [hinv, Matrix.mulVec_diagonal]

private theorem eval_even_poly_laurent {d : ℕ} {p : Polynomial ℝ}
    (hdeg : p.natDegree ≤ d) (heven : p.comp (-Polynomial.X) = p) :
    ∃ A : ℂ[X], A.natDegree ≤ 2 * (d / 2) ∧
      ∀ θ : ℝ,
        Complex.exp (-((2 * (d / 2) : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            A.eval (Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I)) =
          Complex.ofReal (p.eval (Real.cos θ)) := by
  set m : ℕ := d / 2
  have hodd_zero : ∀ j : ℕ, Odd j → p.coeff j = 0 := by
    intro j hj
    have hc := congrArg (fun q => q.coeff j) heven
    rw [coeff_comp_neg_X, hj.neg_one_pow, neg_one_mul] at hc
    linarith
  let A : ℂ[X] := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (((p.coeff (2 * k) : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * k))⁻¹) *
      (Polynomial.X ^ (m - k) * (Polynomial.X + 1) ^ (2 * k))
  refine ⟨A, ?_, fun θ => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hX1 : (Polynomial.X + (1 : ℂ[X])).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_; simp
    have hpow : ((Polynomial.X + (1 : ℂ[X])) ^ (2 * k)).natDegree ≤ 2 * k :=
      le_trans Polynomial.natDegree_pow_le (by have := Nat.mul_le_mul_left (2 * k) hX1; omega)
    rw [Polynomial.natDegree_X_pow]
    omega
  · set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_sq : Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) = z ^ 2 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hz_inv : Complex.exp (-(θ : ℂ) * Complex.I) = z⁻¹ := by
      dsimp only [z]; rw [← Complex.exp_neg]; congr 1; ring
    have hcos : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
      dsimp only [z]
      rw [← hz_inv, Complex.exp_ofReal_mul_I]
      have hneg : Complex.exp (-(θ : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hneg]; ring
    have hsum_p : Complex.ofReal (p.eval (Real.cos θ)) =
        ∑ k ∈ Finset.range (m + 1), ((p.coeff (2 * k) : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ (2 * k) := by
      have hp_lt : p.natDegree < 2 * m + 2 := by dsimp only [m]; omega
      have hp : p.eval (Real.cos θ) =
          ∑ j ∈ Finset.range (2 * m + 2), p.coeff j * Real.cos θ ^ j :=
        Polynomial.eval_eq_sum_range' hp_lt (Real.cos θ)
      rw [hp, Complex.ofReal_sum]
      have hsplit : ∑ j ∈ Finset.range (2 * m + 2),
          ((p.coeff j * Real.cos θ ^ j : ℝ) : ℂ) =
          ∑ k ∈ Finset.range (m + 1),
            (((p.coeff (2 * k) * Real.cos θ ^ (2 * k) : ℝ) : ℂ) +
             ((p.coeff (2 * k + 1) * Real.cos θ ^ (2 * k + 1) : ℝ) : ℂ)) := by
        have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [h2, sum_range_two_mul]
      rw [hsplit]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hodd_zero (2 * k + 1) ⟨k, rfl⟩, zero_mul, Complex.ofReal_zero, add_zero,
        Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hsum_p]
    dsimp only [A]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, hz_sq]
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hpref : Complex.exp (-((2 * m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) = (z ^ (2 * m))⁻¹ := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    rw [hpref, hcos, div_pow, div_eq_mul_inv]
    have hpow_id : (z ^ (2 * m))⁻¹ * ((z ^ 2) ^ (m - k) * (z ^ 2 + 1) ^ (2 * k)) =
        (z + z⁻¹) ^ (2 * k) := by
      have h1 : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp [hz_ne]
      have hexp : 2 * (m - k) + 2 * k = 2 * m := by omega
      rw [h1, mul_pow, ← pow_mul]
      calc
        (z ^ (2 * m))⁻¹ * (z ^ (2 * (m - k)) * (z ^ (2 * k) * (z + z⁻¹) ^ (2 * k)))
            = ((z ^ (2 * m))⁻¹ * (z ^ (2 * (m - k)) * z ^ (2 * k))) * (z + z⁻¹) ^ (2 * k) := by
                ring
        _ = ((z ^ (2 * m))⁻¹ * z ^ (2 * m)) * (z + z⁻¹) ^ (2 * k) := by rw [← pow_add, hexp]
        _ = (z + z⁻¹) ^ (2 * k) := by rw [inv_mul_cancel₀ (pow_ne_zero (2 * m) hz_ne), one_mul]
    calc
      (z ^ (2 * m))⁻¹ * (((p.coeff (2 * k) : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * k))⁻¹ *
          ((z ^ 2) ^ (m - k) * (z ^ 2 + 1) ^ (2 * k)))
          = ((p.coeff (2 * k) : ℝ) : ℂ) *
              ((z ^ (2 * m))⁻¹ * ((z ^ 2) ^ (m - k) * (z ^ 2 + 1) ^ (2 * k))) *
              ((2 : ℂ) ^ (2 * k))⁻¹ := by ring
      _ = ((p.coeff (2 * k) : ℝ) : ℂ) * ((z + z⁻¹) ^ (2 * k) * ((2 : ℂ) ^ (2 * k))⁻¹) := by
            rw [hpow_id]; ring

private theorem eval_odd_poly_laurent {d : ℕ} {p : Polynomial ℝ}
    (hdeg : p.natDegree ≤ d) (hodd : p.comp (-Polynomial.X) = -p) :
    ∃ B : ℂ[X], B.natDegree ≤ (if Even d then d - 1 else d) ∧
      ∀ θ : ℝ,
        Complex.exp (-(((if Even d then d - 1 else d : ℕ) : ℂ)) * (θ : ℂ) * Complex.I) *
            B.eval (Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I)) =
          Complex.I * Complex.ofReal (p.eval (Real.cos θ)) := by
  have heven_zero : ∀ j : ℕ, Even j → p.coeff j = 0 := by
    intro j hj
    have hc := congrArg (fun q => q.coeff j) hodd
    rw [coeff_comp_neg_X, hj.neg_one_pow, one_mul, Polynomial.coeff_neg] at hc
    linarith
  by_cases hd0 : d = 0
  · subst hd0
    have hp0 : p = 0 := by
      have h1 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [h1, heven_zero 0 ⟨0, rfl⟩, map_zero]
    exact ⟨0, by simp, fun θ => by rw [hp0]; simp⟩
  set m : ℕ := (d - 1) / 2
  have h2m1 : 2 * m + 1 = if Even d then d - 1 else d := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have he : Even (k + k) := ⟨k, rfl⟩
      simp only [he, ↓reduceIte]; dsimp only [m]; omega
    · have hne : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simp only [hne, ↓reduceIte]; dsimp only [m]; omega
  let B : ℂ[X] := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (Complex.I * ((p.coeff (2 * k + 1) : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * k + 1))⁻¹) *
      (Polynomial.X ^ (m - k) * (Polynomial.X + 1) ^ (2 * k + 1))
  refine ⟨B, ?_, fun θ => ?_⟩
  · rw [← h2m1]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hX1 : (Polynomial.X + (1 : ℂ[X])).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_; simp
    have hpow : ((Polynomial.X + (1 : ℂ[X])) ^ (2 * k + 1)).natDegree ≤ 2 * k + 1 :=
      le_trans Polynomial.natDegree_pow_le (by have := Nat.mul_le_mul_left (2 * k + 1) hX1; omega)
    rw [Polynomial.natDegree_X_pow]
    omega
  · rw [← h2m1]
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_sq : Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) = z ^ 2 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hz_inv : Complex.exp (-(θ : ℂ) * Complex.I) = z⁻¹ := by
      dsimp only [z]; rw [← Complex.exp_neg]; congr 1; ring
    have hcos : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
      dsimp only [z]
      rw [← hz_inv, Complex.exp_ofReal_mul_I]
      have hneg : Complex.exp (-(θ : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hneg]; ring
    have hsum_p : Complex.I * Complex.ofReal (p.eval (Real.cos θ)) =
        ∑ k ∈ Finset.range (m + 1),
          Complex.I * ((p.coeff (2 * k + 1) : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ (2 * k + 1) := by
      have hp_deg_le : p.natDegree < 2 * (m + 1) := by
        by_cases hp0 : p = 0
        · subst hp0; simp
        · have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
          have hnd_not_even : ¬Even p.natDegree := fun he => hlc (heven_zero _ he)
          rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have hlt : p.natDegree < k + k := by
              rcases lt_or_eq_of_le hdeg with h | h
              · exact h
              · exact absurd (h ▸ ⟨k, rfl⟩) hnd_not_even
            dsimp only [m]; omega
          · dsimp only [m]; omega
      have hp : p.eval (Real.cos θ) =
          ∑ j ∈ Finset.range (2 * (m + 1)), p.coeff j * Real.cos θ ^ j :=
        Polynomial.eval_eq_sum_range' hp_deg_le (Real.cos θ)
      rw [hp, Complex.ofReal_sum, Finset.mul_sum, sum_range_two_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heven_zero (2 * k) (even_two_mul k), zero_mul, Complex.ofReal_zero, mul_zero, zero_add,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [hsum_p]
    dsimp only [B]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, hz_sq]
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hpref : Complex.exp (-((2 * m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
        (z ^ (2 * m + 1))⁻¹ := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    rw [hpref, hcos, div_pow, div_eq_mul_inv]
    have hpow_id : (z ^ (2 * m + 1))⁻¹ * ((z ^ 2) ^ (m - k) * (z ^ 2 + 1) ^ (2 * k + 1)) =
        (z + z⁻¹) ^ (2 * k + 1) := by
      have h1 : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp [hz_ne]
      have hexp : 2 * (m - k) + (2 * k + 1) = 2 * m + 1 := by omega
      rw [h1, mul_pow, ← pow_mul]
      calc
        (z ^ (2 * m + 1))⁻¹ * (z ^ (2 * (m - k)) * (z ^ (2 * k + 1) * (z + z⁻¹) ^ (2 * k + 1)))
            = ((z ^ (2 * m + 1))⁻¹ * (z ^ (2 * (m - k)) * z ^ (2 * k + 1))) *
                (z + z⁻¹) ^ (2 * k + 1) := by ring
        _ = ((z ^ (2 * m + 1))⁻¹ * z ^ (2 * m + 1)) * (z + z⁻¹) ^ (2 * k + 1) := by
              rw [← pow_add, hexp]
        _ = (z + z⁻¹) ^ (2 * k + 1) := by
              rw [inv_mul_cancel₀ (pow_ne_zero (2 * m + 1) hz_ne), one_mul]
    calc
      (z ^ (2 * m + 1))⁻¹ * (Complex.I * ((p.coeff (2 * k + 1) : ℝ) : ℂ) *
          ((2 : ℂ) ^ (2 * k + 1))⁻¹ * ((z ^ 2) ^ (m - k) * (z ^ 2 + 1) ^ (2 * k + 1)))
          = Complex.I * ((p.coeff (2 * k + 1) : ℝ) : ℂ) *
              ((z ^ (2 * m + 1))⁻¹ * ((z ^ 2) ^ (m - k) * (z ^ 2 + 1) ^ (2 * k + 1))) *
              ((2 : ℂ) ^ (2 * k + 1))⁻¹ := by ring
      _ = Complex.I * ((p.coeff (2 * k + 1) : ℝ) : ℂ) *
            ((z + z⁻¹) ^ (2 * k + 1) * ((2 : ℂ) ^ (2 * k + 1))⁻¹) := by
            rw [hpow_id]; ring

/-- Core $4 \times 4$ unitary matrix polynomial completion: given real even/odd polynomials
$p_{\mathrm{even}}, p_{\mathrm{odd}}$ of degree $\le d$ satisfying
$p_{\mathrm{even}}(x)^2 + p_{\mathrm{odd}}(x)^2 \le 1$ on $[-1, 1]$, constructs a degree-$\le d$
matrix polynomial $M(w) = \sum_{k=0}^d M_k w^k$ unitary on $|w| = 1$ such that the phase-unshifted
matrix $U_0(e^{i\theta})$ has $(0, 0)$ entry of $H_2 U_0(e^{i\theta}) H_2$ equal to
$p_{\mathrm{even}}(\cos \theta) + i p_{\mathrm{odd}}(\cos \theta)$. -/
theorem exists_unitary_matrix_poly_of_parity_polys {d : ℕ} {pEven pOdd : Polynomial ℝ}
    (hdegE : pEven.natDegree ≤ d) (hdegO : pOdd.natDegree ≤ d)
    (heven : pEven.comp (-Polynomial.X) = pEven) (hodd : pOdd.comp (-Polynomial.X) = -pOdd)
    (hbdd : ∀ x ∈ Icc (-1 : ℝ) 1, pEven.eval x ^ 2 + pOdd.eval x ^ 2 ≤ 1) :
    ∃ M : ℕ → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ φ : ℝ, evalMatrixPoly d M (Complex.exp ((φ : ℂ) * Complex.I)) ∈
        Matrix.unitaryGroup (Fin 4) ℂ) ∧
      (∀ θ : ℝ,
        let z := Complex.exp ((θ : ℂ) * Complex.I)
        let U₀ :=
          if Even d then
            (diagEven z)⁻¹ * ((z ^ d)⁻¹ • evalMatrixPoly d M (z ^ 2)) * diagEven z
          else
            (diagOddL z)⁻¹ * ((z ^ d)⁻¹ • evalMatrixPoly d M (z ^ 2)) * (diagOddR z)⁻¹
        (hadamard4 * U₀ * hadamard4) 0 0 =
          Complex.ofReal (pEven.eval (Real.cos θ)) +
            Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ))) := by
  obtain ⟨A, hA_deg, hA_eval⟩ := eval_even_poly_laurent hdegE heven
  obtain ⟨B, hB_deg, hB_eval⟩ := eval_odd_poly_laurent hdegO hodd
  have hunitary_U0 : ∀ (a b c : ℂ), (a.im = 0) → (b.re = 0) →
      (a.re ^ 2 + b.im ^ 2 + ‖c‖ ^ 2 = 1) →
      Matrix.of ![
        ![a, b, c, 0],
        ![b, a, 0, c],
        ![-(starRingEnd ℂ c), 0, a, -b],
        ![0, -(starRingEnd ℂ c), -b, a]
      ] ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    intro a b c ha hb hnorm
    have ha_conj : starRingEnd ℂ a = a := Complex.conj_eq_iff_im.mpr ha
    have hb_conj : starRingEnd ℂ b = -b := Complex.ext (by simp [hb]) (by simp)
    have ha2 : a * a = ((a.re ^ 2 : ℝ) : ℂ) := by
      have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simp [ha])
      conv_lhs => rw [ha_eq]
      push_cast; ring
    have hb2 : (-b) * b = ((b.im ^ 2 : ℝ) : ℂ) := by
      have hb_eq : b = (b.im : ℂ) * Complex.I := Complex.ext (by simp [hb]) (by simp)
      conv_lhs => rw [hb_eq]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hc2 : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have hsum1 : a * a + (-b) * b + c * starRingEnd ℂ c = 1 := by
      rw [ha2, hb2, hc2]
      exact_mod_cast hnorm
    rw [Matrix.mem_unitaryGroup_iff']
    change _ᴴ * _ = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, RCLike.star_def, map_neg,
        map_zero, ha_conj, hb_conj, Complex.conj_conj];
       first | ring1 | linear_combination hsum1)
  have hH2_00 : ∀ (a b c : ℂ),
      (hadamard4 * Matrix.of ![
        ![a, b, c, 0],
        ![b, a, 0, c],
        ![-(starRingEnd ℂ c), 0, a, -b],
        ![0, -(starRingEnd ℂ c), -b, a]
      ] * hadamard4) 0 0 = a + b := by
    intro a b c
    have hs2 : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp [hadamard4, Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (a + b) * hs2
  let mkM (Pmat : Fin 4 → Fin 4 → ℂ[X]) : ℕ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun k => Matrix.of fun i j => (Pmat i j).coeff k
  have hmkM_eval : ∀ (Pmat : Fin 4 → Fin 4 → ℂ[X]),
      (∀ i j, (Pmat i j).natDegree ≤ d) →
      ∀ (w : ℂ) (i j : Fin 4),
        evalMatrixPoly d (mkM Pmat) w i j = (Pmat i j).eval w := by
    intro Pmat hPdeg w i j
    simp only [evalMatrixPoly, mkM, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hPdeg i j)) w]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  by_cases hd_even : Even d
  · have h2m : 2 * (d / 2) = d := by obtain ⟨k, rfl⟩ := hd_even; omega
    rw [h2m] at hA_deg hA_eval
    simp only [hd_even, ↓reduceIte] at hB_deg hB_eval
    set Q : ℂ[X] := Polynomial.X ^ d - A ^ 2 + (if d = 0 then 0 else Polynomial.X * B ^ 2)
    have hQ_deg : Q.natDegree ≤ 2 * d := by
      dsimp only [Q]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_X_pow]; omega
        · exact le_trans (Polynomial.natDegree_pow_le) (by omega)
      · split_ifs with hd0
        · simp
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X]
          have := Polynomial.natDegree_pow_le (p := B) (n := 2)
          omega
    have hQ_eval : ∀ φ : ℝ,
        Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
            Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) =
          ((1 - (pEven.eval (Real.cos (φ / 2)) ^ 2 +
            pOdd.eval (Real.cos (φ / 2)) ^ 2) : ℝ) : ℂ) := by
      intro φ
      set θ : ℝ := φ / 2
      have h2θ : (2 : ℂ) * (θ : ℂ) * Complex.I = (φ : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      have hA_sq : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
          (A.eval (Complex.exp ((φ : ℂ) * Complex.I))) ^ 2 =
          ((pEven.eval (Real.cos θ) ^ 2 : ℝ) : ℂ) := by
        have hA := hA_eval θ
        rw [h2θ] at hA
        have hsq := congrArg (fun u : ℂ => u ^ 2) hA
        rw [mul_pow, ← Complex.exp_nat_mul] at hsq
        have hexp : (2 : ℕ) * (-(d : ℂ) * (θ : ℂ) * Complex.I) =
            -(d : ℂ) * (φ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
        rw [hexp] at hsq
        simpa [Complex.ofReal_pow] using hsq
      have hB_sq : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
          (if d = 0 then (0 : ℂ) else Complex.exp ((φ : ℂ) * Complex.I) *
            (B.eval (Complex.exp ((φ : ℂ) * Complex.I))) ^ 2) =
          -((pOdd.eval (Real.cos θ) ^ 2 : ℝ) : ℂ) := by
        split_ifs with hd0
        · subst hd0
          have hp0 : pOdd = 0 := by
            have h1 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdegO)
            have hc0 : pOdd.coeff 0 = 0 := by
              have hc := congrArg (fun q => q.coeff 0) hodd
              rw [coeff_comp_neg_X, pow_zero, one_mul, Polynomial.coeff_neg] at hc
              linarith
            rw [h1, hc0, map_zero]
          simp [hp0]
        · have hB := hB_eval θ
          rw [h2θ] at hB
          have hsq := congrArg (fun u : ℂ => u ^ 2) hB
          rw [mul_pow, ← Complex.exp_nat_mul, mul_pow, Complex.I_sq] at hsq
          have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
          have hexp : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
              Complex.exp ((φ : ℂ) * Complex.I) =
              Complex.exp ((2 : ℕ) * (-((d - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add]
            congr 1
            rw [Nat.cast_sub hd_pos, Nat.cast_one]
            dsimp only [θ]; push_cast; ring
          rw [← mul_assoc, hexp, hsq]
          push_cast; ring
      dsimp only [Q]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        apply_ite (Polynomial.eval (Complex.exp ((φ : ℂ) * Complex.I))),
        Polynomial.eval_zero, Polynomial.eval_mul]
      rw [mul_add, mul_sub, hA_sq, hB_sq]
      have hwd : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
          (Complex.exp ((φ : ℂ) * Complex.I)) ^ d = 1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        have : -(d : ℂ) * (φ : ℂ) * Complex.I + (d : ℂ) * ((φ : ℂ) * Complex.I) = 0 := by ring
        rw [this, Complex.exp_zero]
      rw [hwd]
      push_cast; ring
    obtain ⟨c, hc_deg, hc_eq⟩ := fejer_riesz d Q hQ_deg fun φ => by
      rw [hQ_eval φ]
      refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re]
      have hmem : Real.cos (φ / 2) ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      linarith [hbdd _ hmem]
    set cs : ℂ[X] := polyRecip d c
    set Bw : ℂ[X] := if d = 0 then 0 else Polynomial.X * B
    set B0 : ℂ[X] := if d = 0 then 0 else B
    let Pmat : Fin 4 → Fin 4 → ℂ[X] := fun i j =>
      match i.1, j.1 with
      | 0, 0 => A | 0, 1 => B0 | 0, 2 => c | 0, 3 => 0
      | 1, 0 => Bw | 1, 1 => A | 1, 2 => 0 | 1, 3 => c
      | 2, 0 => -cs | 2, 1 => 0 | 2, 2 => A | 2, 3 => -B0
      | 3, 0 => 0 | 3, 1 => -cs | 3, 2 => -Bw | 3, 3 => A
      | _, _ => 0
    have hPdeg : ∀ i j, (Pmat i j).natDegree ≤ d := by
      intro i j
      have hB0_deg : B0.natDegree ≤ d := by
        dsimp only [B0]; split_ifs <;> [simp; omega]
      have hBw_deg : Bw.natDegree ≤ d := by
        dsimp only [Bw]; split_ifs with hd0
        · simp
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X]; omega
      have hcs_deg : cs.natDegree ≤ d := polyRecip_natDegree_le d c
      fin_cases i <;> fin_cases j <;>
        simp [Pmat, hA_deg, hB0_deg, hBw_deg, hc_deg, hcs_deg, Polynomial.natDegree_neg]
    have hM_decomp : ∀ θ : ℝ,
        let z := Complex.exp ((θ : ℂ) * Complex.I)
        let a : ℂ := Complex.ofReal (pEven.eval (Real.cos θ))
        let b : ℂ := Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ))
        let cval : ℂ := (z ^ d)⁻¹ * c.eval (z ^ 2)
        (z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2) =
          diagEven z * Matrix.of ![
            ![a, b, cval, 0],
            ![b, a, 0, cval],
            ![-(starRingEnd ℂ cval), 0, a, -b],
            ![0, -(starRingEnd ℂ cval), -b, a]
          ] * (diagEven z)⁻¹ := by
      intro θ z a b cval
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hz_sq : z ^ 2 = Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hzd_inv : (z ^ d)⁻¹ = Complex.exp (-(d : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp only [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
      have hA_val : (z ^ d)⁻¹ * A.eval (z ^ 2) = a := by
        rw [hzd_inv, hz_sq]; exact hA_eval θ
      have hB0_val : (z ^ d)⁻¹ * B0.eval (z ^ 2) = b * z⁻¹ := by
        dsimp only [B0]
        split_ifs with hd0
        · subst hd0
          have hp0 : pOdd = 0 := by
            have h1 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdegO)
            have hc0 : pOdd.coeff 0 = 0 := by
              have hc := congrArg (fun q => q.coeff 0) hodd
              rw [coeff_comp_neg_X, pow_zero, one_mul, Polynomial.coeff_neg] at hc
              linarith
            rw [h1, hc0, map_zero]
          simp [b, hp0]
        · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
          have hB := hB_eval θ
          rw [← hz_sq] at hB
          have hexp : (z ^ d)⁻¹ =
              Complex.exp (-((d - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * z⁻¹ := by
            dsimp only [z]
            rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
            congr 1; rw [Nat.cast_sub hd1, Nat.cast_one]; ring
          rw [hexp, mul_comm _ z⁻¹, mul_assoc, hB]; ring
      have hBw_val : (z ^ d)⁻¹ * Bw.eval (z ^ 2) = z * b := by
        dsimp only [Bw]
        split_ifs with hd0
        · subst hd0
          have hp0 : pOdd = 0 := by
            have h1 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdegO)
            have hc0 : pOdd.coeff 0 = 0 := by
              have hc := congrArg (fun q => q.coeff 0) hodd
              rw [coeff_comp_neg_X, pow_zero, one_mul, Polynomial.coeff_neg] at hc
              linarith
            rw [h1, hc0, map_zero]
          simp [b, hp0]
        · rw [Polynomial.eval_mul, Polynomial.eval_X]
          have h1 : (z ^ d)⁻¹ * (z ^ 2 * B.eval (z ^ 2)) =
              z ^ 2 * ((z ^ d)⁻¹ * B0.eval (z ^ 2)) := by
            simp only [B0, hd0, ↓reduceIte]; ring
          rw [h1, hB0_val]; field_simp [hz_ne]
      have hcs_val : (z ^ d)⁻¹ * cs.eval (z ^ 2) = starRingEnd ℂ cval := by
        dsimp only [cs, cval]
        rw [hz_sq, show (2 : ℂ) * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I
            by push_cast; ring,
          polyRecip_eval_circle d hc_deg (2 * θ), map_mul, hzd_inv, ← Complex.exp_conj]
        have hconj_exp : starRingEnd ℂ (-(d : ℂ) * (θ : ℂ) * Complex.I) =
            (d : ℂ) * (θ : ℂ) * Complex.I := by simp [Complex.conj_I]
        rw [hconj_exp, ← mul_assoc, ← Complex.exp_add]
        have hexp : -(d : ℂ) * (θ : ℂ) * Complex.I + (d : ℂ) * ((2 * θ : ℝ) : ℂ) * Complex.I =
            (d : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
        rw [hexp]
      have hdiag_inv : (diagEven z)⁻¹ = diagEven z⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        unfold diagEven
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]; split_ifs <;> simp [hz_ne]
        · simp [hab]
      rw [hdiag_inv]
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, hmkM_eval Pmat hPdeg (z ^ 2) i j]
      simp only [diagEven, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hcval_eq : (z ^ d)⁻¹ * c.eval (z ^ 2) = cval := rfl
      have hza : ∀ x : ℂ, z * x * z⁻¹ = x := fun x => by field_simp [hz_ne]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [Pmat];
         simp [hA_val, hB0_val, hBw_val, hcs_val, hcval_eq, hza])
    refine ⟨mkM Pmat, ?_, ?_⟩
    · intro φ
      set θ : ℝ := φ / 2
      set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hz_sq : z ^ 2 = Complex.exp ((φ : ℂ) * Complex.I) := by
        dsimp only [z, θ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hU0_u : Matrix.of ![
          ![Complex.ofReal (pEven.eval (Real.cos θ)),
            Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ)),
            (z ^ d)⁻¹ * c.eval (z ^ 2), 0],
          ![Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ)),
            Complex.ofReal (pEven.eval (Real.cos θ)), 0,
            (z ^ d)⁻¹ * c.eval (z ^ 2)],
          ![-(starRingEnd ℂ ((z ^ d)⁻¹ * c.eval (z ^ 2))), 0,
            Complex.ofReal (pEven.eval (Real.cos θ)),
            -(Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ)))],
          ![0, -(starRingEnd ℂ ((z ^ d)⁻¹ * c.eval (z ^ 2))),
            -(Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ))),
            Complex.ofReal (pEven.eval (Real.cos θ))]
        ] ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        refine hunitary_U0 _ _ _ (Complex.ofReal_im _) (by simp) ?_
        have hc_norm : ‖(z ^ d)⁻¹ * c.eval (z ^ 2)‖ ^ 2 =
            1 - (pEven.eval (Real.cos θ) ^ 2 + pOdd.eval (Real.cos θ) ^ 2) := by
          rw [norm_mul, norm_inv, norm_pow, hz_norm, one_pow, inv_one, one_mul, hz_sq]
          have h := hc_eq φ
          rw [hQ_eval φ] at h
          have hre := congrArg Complex.re h
          rw [Complex.ofReal_re, Complex.ofReal_re] at hre
          exact hre.symm
        simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, one_mul, zero_add]
        linarith
      have hDe_u : diagEven z ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        change (diagEven z)ᴴ * diagEven z = 1
        ext i j
        have hzz : starRingEnd ℂ z * z = 1 := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hz_norm, one_pow,
            Complex.ofReal_one]
        simp only [diagEven, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; split_ifs <;> simp [hzz]
        · simp [hij]
      have hDe_inv_u : (diagEven z)⁻¹ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        have hinv : (diagEven z)⁻¹ = (diagEven z)ᴴ := by
          have h := (Matrix.mem_unitaryGroup_iff').mp hDe_u
          exact Matrix.inv_eq_left_inv h
        rw [hinv, Matrix.mem_unitaryGroup_iff']
        change ((diagEven z)ᴴ)ᴴ * (diagEven z)ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff).mp hDe_u
      have hprod_u : (z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2) ∈
          Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [hM_decomp θ]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hDe_u hU0_u) hDe_inv_u
      rw [← hz_sq]
      rw [Matrix.mem_unitaryGroup_iff'] at hprod_u ⊢
      change ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ *
        ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2)) = 1 at hprod_u
      change (evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ * evalMatrixPoly d (mkM Pmat) (z ^ 2) = 1
      have hzd_norm : ‖z ^ d‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
      have hzd_mul : starRingEnd ℂ (z ^ d)⁻¹ * (z ^ d)⁻¹ = 1 := by
        rw [map_inv₀, ← mul_inv, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hzd_norm,
          one_pow, Complex.ofReal_one, inv_one]
      have hsc : ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ *
          ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2)) =
          (starRingEnd ℂ (z ^ d)⁻¹ * (z ^ d)⁻¹) •
            ((evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ * evalMatrixPoly d (mkM Pmat) (z ^ 2)) := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl
      rw [hsc, hzd_mul, one_smul] at hprod_u
      exact hprod_u
    · intro θ
      simp only [hd_even, ↓reduceIte]
      set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hDe_inv_mul : (diagEven z)⁻¹ * diagEven z = 1 := by
        refine Matrix.nonsing_inv_mul _ ?_
        unfold diagEven
        rw [Matrix.det_diagonal]
        exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> simp [hz_ne])
      rw [hM_decomp θ]
      have hcancel : ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
          (diagEven z)⁻¹ * (diagEven z * X * (diagEven z)⁻¹) * diagEven z = X := fun X => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDe_inv_mul, Matrix.one_mul,
          Matrix.mul_assoc, hDe_inv_mul, Matrix.mul_one]
      rw [hcancel]
      exact hH2_00 _ _ _
  · have hd_odd : Odd d := Nat.not_even_iff_odd.mp hd_even
    have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd_odd; omega
    have h2m : 2 * (d / 2) = d - 1 := by obtain ⟨k, rfl⟩ := hd_odd; omega
    rw [h2m] at hA_deg hA_eval
    simp only [hd_even, ↓reduceIte] at hB_deg hB_eval
    set Q : ℂ[X] := Polynomial.X ^ d - Polynomial.X * A ^ 2 + B ^ 2
    have hQ_deg : Q.natDegree ≤ 2 * d := by
      dsimp only [Q]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_X_pow]; omega
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X]
          have := Polynomial.natDegree_pow_le (p := A) (n := 2)
          omega
      · exact le_trans Polynomial.natDegree_pow_le (by omega)
    have hQ_eval : ∀ φ : ℝ,
        Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
            Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) =
          ((1 - (pEven.eval (Real.cos (φ / 2)) ^ 2 +
            pOdd.eval (Real.cos (φ / 2)) ^ 2) : ℝ) : ℂ) := by
      intro φ
      set θ : ℝ := φ / 2
      have h2θ : (2 : ℂ) * (θ : ℂ) * Complex.I = (φ : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      have hA_sq : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
          (Complex.exp ((φ : ℂ) * Complex.I) * (A.eval (Complex.exp ((φ : ℂ) * Complex.I))) ^ 2) =
          ((pEven.eval (Real.cos θ) ^ 2 : ℝ) : ℂ) := by
        have hA := hA_eval θ
        rw [h2θ] at hA
        have hsq := congrArg (fun u : ℂ => u ^ 2) hA
        rw [mul_pow, ← Complex.exp_nat_mul] at hsq
        have hexp : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
            Complex.exp ((φ : ℂ) * Complex.I) =
            Complex.exp ((2 : ℕ) * (-((d - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1
          rw [Nat.cast_sub hd1, Nat.cast_one]; dsimp only [θ]; push_cast; ring
        rw [← mul_assoc, hexp]
        simpa [Complex.ofReal_pow] using hsq
      have hB_sq : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
          (B.eval (Complex.exp ((φ : ℂ) * Complex.I))) ^ 2 =
          -((pOdd.eval (Real.cos θ) ^ 2 : ℝ) : ℂ) := by
        have hB := hB_eval θ
        rw [h2θ] at hB
        have hsq := congrArg (fun u : ℂ => u ^ 2) hB
        rw [mul_pow, ← Complex.exp_nat_mul, mul_pow, Complex.I_sq] at hsq
        have hexp : (2 : ℕ) * (-(d : ℂ) * (θ : ℂ) * Complex.I) =
            -(d : ℂ) * (φ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
        rw [hexp] at hsq
        rw [hsq]; push_cast; ring
      dsimp only [Q]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul]
      rw [mul_add, mul_sub, hA_sq, hB_sq]
      have hwd : Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
          (Complex.exp ((φ : ℂ) * Complex.I)) ^ d = 1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        have : -(d : ℂ) * (φ : ℂ) * Complex.I + (d : ℂ) * ((φ : ℂ) * Complex.I) = 0 := by ring
        rw [this, Complex.exp_zero]
      rw [hwd]; push_cast; ring
    obtain ⟨c, hc_deg, hc_eq⟩ := fejer_riesz d Q hQ_deg fun φ => by
      rw [hQ_eval φ]
      refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re]
      have hmem : Real.cos (φ / 2) ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      linarith [hbdd _ hmem]
    set cs : ℂ[X] := polyRecip d c
    set Aw : ℂ[X] := Polynomial.X * A
    let Pmat : Fin 4 → Fin 4 → ℂ[X] := fun i j =>
      match i.1, j.1 with
      | 0, 0 => Aw | 0, 1 => B | 0, 2 => c | 0, 3 => 0
      | 1, 0 => B | 1, 1 => A | 1, 2 => 0 | 1, 3 => c
      | 2, 0 => -cs | 2, 1 => 0 | 2, 2 => A | 2, 3 => -B
      | 3, 0 => 0 | 3, 1 => -cs | 3, 2 => -B | 3, 3 => Aw
      | _, _ => 0
    have hPdeg : ∀ i j, (Pmat i j).natDegree ≤ d := by
      intro i j
      have hAw_deg : Aw.natDegree ≤ d := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X]; omega
      have hA_le : A.natDegree ≤ d := by omega
      have hcs_deg : cs.natDegree ≤ d := polyRecip_natDegree_le d c
      fin_cases i <;> fin_cases j <;>
        simp [Pmat, hA_le, hAw_deg, hB_deg, hc_deg, hcs_deg, Polynomial.natDegree_neg]
    have hM_decomp : ∀ θ : ℝ,
        let z := Complex.exp ((θ : ℂ) * Complex.I)
        let a : ℂ := Complex.ofReal (pEven.eval (Real.cos θ))
        let b : ℂ := Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ))
        let cval : ℂ := (z ^ d)⁻¹ * c.eval (z ^ 2)
        (z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2) =
          diagOddL z * Matrix.of ![
            ![a, b, cval, 0],
            ![b, a, 0, cval],
            ![-(starRingEnd ℂ cval), 0, a, -b],
            ![0, -(starRingEnd ℂ cval), -b, a]
          ] * diagOddR z := by
      intro θ z a b cval
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hz_sq : z ^ 2 = Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hzd_inv : (z ^ d)⁻¹ = Complex.exp (-(d : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp only [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
      have hA_val : (z ^ d)⁻¹ * A.eval (z ^ 2) = z⁻¹ * a := by
        have hA := hA_eval θ
        rw [← hz_sq] at hA
        have hexp : (z ^ d)⁻¹ =
            z⁻¹ * Complex.exp (-((d - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
          dsimp only [z]
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1; rw [Nat.cast_sub hd1, Nat.cast_one]; ring
        rw [hexp, mul_assoc, hA]
      have hAw_val : (z ^ d)⁻¹ * Aw.eval (z ^ 2) = a * z := by
        dsimp only [Aw]
        rw [Polynomial.eval_mul, Polynomial.eval_X]
        have h1 : (z ^ d)⁻¹ * (z ^ 2 * A.eval (z ^ 2)) = z ^ 2 * ((z ^ d)⁻¹ * A.eval (z ^ 2)) := by
          ring
        rw [h1, hA_val]; field_simp [hz_ne]
      have hB_val : (z ^ d)⁻¹ * B.eval (z ^ 2) = b := by
        rw [hzd_inv, hz_sq]; exact hB_eval θ
      have hcs_val : (z ^ d)⁻¹ * cs.eval (z ^ 2) = starRingEnd ℂ cval := by
        dsimp only [cs, cval]
        rw [hz_sq, show (2 : ℂ) * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I
            by push_cast; ring,
          polyRecip_eval_circle d hc_deg (2 * θ), map_mul, hzd_inv, ← Complex.exp_conj]
        have hconj_exp : starRingEnd ℂ (-(d : ℂ) * (θ : ℂ) * Complex.I) =
            (d : ℂ) * (θ : ℂ) * Complex.I := by simp [Complex.conj_I]
        rw [hconj_exp, ← mul_assoc, ← Complex.exp_add]
        have hexp : -(d : ℂ) * (θ : ℂ) * Complex.I + (d : ℂ) * ((2 * θ : ℝ) : ℂ) * Complex.I =
            (d : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
        rw [hexp]
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, hmkM_eval Pmat hPdeg (z ^ 2) i j]
      simp only [diagOddL, diagOddR, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hcval_eq : (z ^ d)⁻¹ * c.eval (z ^ 2) = cval := rfl
      have hza : ∀ x : ℂ, z⁻¹ * x * z = x := fun x => by field_simp [hz_ne]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [Pmat];
         simp [hA_val, hAw_val, hB_val, hcs_val, hcval_eq, hza])
    refine ⟨mkM Pmat, ?_, ?_⟩
    · intro φ
      set θ : ℝ := φ / 2
      set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hz_sq : z ^ 2 = Complex.exp ((φ : ℂ) * Complex.I) := by
        dsimp only [z, θ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hU0_u : Matrix.of ![
          ![Complex.ofReal (pEven.eval (Real.cos θ)),
            Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ)),
            (z ^ d)⁻¹ * c.eval (z ^ 2), 0],
          ![Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ)),
            Complex.ofReal (pEven.eval (Real.cos θ)), 0,
            (z ^ d)⁻¹ * c.eval (z ^ 2)],
          ![-(starRingEnd ℂ ((z ^ d)⁻¹ * c.eval (z ^ 2))), 0,
            Complex.ofReal (pEven.eval (Real.cos θ)),
            -(Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ)))],
          ![0, -(starRingEnd ℂ ((z ^ d)⁻¹ * c.eval (z ^ 2))),
            -(Complex.I * Complex.ofReal (pOdd.eval (Real.cos θ))),
            Complex.ofReal (pEven.eval (Real.cos θ))]
        ] ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        refine hunitary_U0 _ _ _ (Complex.ofReal_im _) (by simp) ?_
        have hc_norm : ‖(z ^ d)⁻¹ * c.eval (z ^ 2)‖ ^ 2 =
            1 - (pEven.eval (Real.cos θ) ^ 2 + pOdd.eval (Real.cos θ) ^ 2) := by
          rw [norm_mul, norm_inv, norm_pow, hz_norm, one_pow, inv_one, one_mul, hz_sq]
          have h := hc_eq φ
          rw [hQ_eval φ] at h
          have hre := congrArg Complex.re h
          rw [Complex.ofReal_re, Complex.ofReal_re] at hre
          exact hre.symm
        simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, one_mul, zero_add]
        linarith
      have hDL_u : diagOddL z ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        change (diagOddL z)ᴴ * diagOddL z = 1
        ext i j
        have hzz : (starRingEnd ℂ z)⁻¹ * z⁻¹ = 1 := by
          rw [← mul_inv, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hz_norm,
            one_pow, Complex.ofReal_one, inv_one]
        simp only [diagOddL, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; split_ifs <;> simp [hzz]
        · simp [hij]
      have hDR_u : diagOddR z ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        change (diagOddR z)ᴴ * diagOddR z = 1
        ext i j
        have hzz : starRingEnd ℂ z * z = 1 := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hz_norm, one_pow,
            Complex.ofReal_one]
        simp only [diagOddR, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; split_ifs <;> simp [hzz]
        · simp [hij]
      have hprod_u : (z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2) ∈
          Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [hM_decomp θ]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hDL_u hU0_u) hDR_u
      rw [← hz_sq]
      rw [Matrix.mem_unitaryGroup_iff'] at hprod_u ⊢
      change ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ *
        ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2)) = 1 at hprod_u
      change (evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ * evalMatrixPoly d (mkM Pmat) (z ^ 2) = 1
      have hzd_norm : ‖z ^ d‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
      have hzd_mul : starRingEnd ℂ (z ^ d)⁻¹ * (z ^ d)⁻¹ = 1 := by
        rw [map_inv₀, ← mul_inv, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hzd_norm,
          one_pow, Complex.ofReal_one, inv_one]
      have hsc : ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ *
          ((z ^ d)⁻¹ • evalMatrixPoly d (mkM Pmat) (z ^ 2)) =
          (starRingEnd ℂ (z ^ d)⁻¹ * (z ^ d)⁻¹) •
            ((evalMatrixPoly d (mkM Pmat) (z ^ 2))ᴴ * evalMatrixPoly d (mkM Pmat) (z ^ 2)) := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl
      rw [hsc, hzd_mul, one_smul] at hprod_u
      exact hprod_u
    · intro θ
      simp only [hd_even, ↓reduceIte]
      set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hDL_inv : (diagOddL z)⁻¹ * diagOddL z = 1 := by
        refine Matrix.nonsing_inv_mul _ ?_
        unfold diagOddL
        rw [Matrix.det_diagonal]
        exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
          by split_ifs <;> simp [inv_ne_zero hz_ne])
      have hDR_inv : diagOddR z * (diagOddR z)⁻¹ = 1 := by
        refine Matrix.mul_nonsing_inv _ ?_
        unfold diagOddR
        rw [Matrix.det_diagonal]
        exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> simp [hz_ne])
      rw [hM_decomp θ]
      have hcancel : ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
          (diagOddL z)⁻¹ * (diagOddL z * X * diagOddR z) * (diagOddR z)⁻¹ = X := fun X => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDL_inv, Matrix.one_mul,
          Matrix.mul_assoc, hDR_inv, Matrix.mul_one]
      rw [hcancel]
      exact hH2_00 _ _ _

/-! ### Universal $4 \times 4$ Unitary Matrix Polynomial Factorization -/

/-- Evaluate a list of factored $4 \times 4$ diagonal-phase steps:
`evalFactorization [(R_N, r_N), ..., (R_1, r_1)] R_0 w = R_N D_{r_N}(w) ⋯ R_1 D_{r_1}(w) R_0`. -/
def evalFactorization (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) (w : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  match steps with
  | [] => R₀.1
  | (R, r) :: rest => R.1 * diagPhase4 r w * evalFactorization rest R₀ w

theorem evalFactorization_nil (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) (w : ℂ) :
    evalFactorization [] R₀ w = R₀.1 := by rfl

theorem evalFactorization_cons (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5)
    (rest : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) (w : ℂ) :
    evalFactorization ((R, r) :: rest) R₀ w =
      R.1 * diagPhase4 r w * evalFactorization rest R₀ w := by rfl

private theorem unitary_split_orthogonal (S : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) :
    ∃ (r : Fin 5) (V : Matrix.unitaryGroup (Fin 4) ℂ),
      (∀ x ∈ S, ∀ i : Fin 4, r.1 ≤ i.1 → (V.1 *ᵥ x.ofLp) i = 0) ∧
      (∀ y ∈ Sᗮ, ∀ i : Fin 4, i.1 < r.1 → (V.1 *ᵥ y.ofLp) i = 0) := by
  set rNat : ℕ := Module.finrank ℂ S
  have hr_le : rNat ≤ 4 := by
    have h := Submodule.finrank_le S
    simpa [finrank_euclideanSpace_fin] using h
  set r : Fin 5 := ⟨rNat, Nat.lt_succ_of_le hr_le⟩
  have hdim_sum : Module.finrank ℂ S + Module.finrank ℂ Sᗮ = 4 := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    simpa [finrank_euclideanSpace_fin] using h
  let b₁ : OrthonormalBasis (Fin rNat) ℂ S := stdOrthonormalBasis ℂ S
  let b₂ : OrthonormalBasis (Fin (4 - rNat)) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr (by omega))
  let e : Fin 4 → EuclideanSpace ℂ (Fin 4) := fun i =>
    if h : i.1 < rNat then (b₁ ⟨i.1, h⟩ : EuclideanSpace ℂ (Fin 4))
    else (b₂ ⟨i.1 - rNat, by omega⟩ : EuclideanSpace ℂ (Fin 4))
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [e]
    by_cases hi : i.1 < rNat <;> by_cases hj : j.1 < rNat
    · simp only [hi, hj, ↓reduceDIte]
      change inner ℂ (b₁ ⟨i.1, hi⟩) (b₁ ⟨j.1, hj⟩) = _
      rw [orthonormal_iff_ite.mp b₁.orthonormal]
      simp [Fin.ext_iff]
    · simp only [hi, hj, ↓reduceDIte]
      have hmem1 : (b₁ ⟨i.1, hi⟩ : EuclideanSpace ℂ (Fin 4)) ∈ S := (b₁ ⟨i.1, hi⟩).2
      have hmem2 : (b₂ ⟨j.1 - rNat, by omega⟩ : EuclideanSpace ℂ (Fin 4)) ∈ Sᗮ :=
        (b₂ ⟨j.1 - rNat, by omega⟩).2
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [(Submodule.mem_orthogonal S _).mp hmem2 _ hmem1]
      simp [hij]
    · simp only [hi, hj, ↓reduceDIte]
      have hmem1 : (b₂ ⟨i.1 - rNat, by omega⟩ : EuclideanSpace ℂ (Fin 4)) ∈ Sᗮ :=
        (b₂ ⟨i.1 - rNat, by omega⟩).2
      have hmem2 : (b₁ ⟨j.1, hj⟩ : EuclideanSpace ℂ (Fin 4)) ∈ S := (b₁ ⟨j.1, hj⟩).2
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [← inner_conj_symm, (Submodule.mem_orthogonal S _).mp hmem1 _ hmem2, map_zero]
      simp [hij]
    · simp only [hi, hj, ↓reduceDIte]
      change inner ℂ (b₂ ⟨i.1 - rNat, by omega⟩) (b₂ ⟨j.1 - rNat, by omega⟩) = _
      rw [orthonormal_iff_ite.mp b₂.orthonormal]
      have hiff : (⟨i.1 - rNat, by omega⟩ : Fin (4 - rNat)) = ⟨j.1 - rNat, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp [hiff]
  let Vmat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => starRingEnd ℂ (e i j)
  have hV_mul_conj : Vmat * Vmatᴴ = 1 := by
    ext i j
    simp only [Vmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def, Complex.conj_conj, Matrix.one_apply]
    have hinner : inner ℂ (e i) (e j) = ∑ k : Fin 4, starRingEnd ℂ (e i k) * e j k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [← hinner, orthonormal_iff_ite.mp he_ortho i j]
  have hV_mem : Vmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr hV_mul_conj
  refine ⟨r, ⟨Vmat, hV_mem⟩, ?_, ?_⟩
  · intro x hx i hi
    have hmul : (Vmat *ᵥ x.ofLp) i = inner ℂ (e i) x := by
      simp only [Vmat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hmul]
    have hnot : ¬ (i.1 < rNat) := not_lt.mpr hi
    dsimp only [e]
    simp only [hnot, ↓reduceDIte]
    have hmem : (b₂ ⟨i.1 - rNat, by omega⟩ : EuclideanSpace ℂ (Fin 4)) ∈ Sᗮ :=
      (b₂ ⟨i.1 - rNat, by omega⟩).2
    rw [← inner_conj_symm, (Submodule.mem_orthogonal S _).mp hmem x hx, map_zero]
  · intro y hy i hi
    have hmul : (Vmat *ᵥ y.ofLp) i = inner ℂ (e i) y := by
      simp only [Vmat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hmul]
    have hi' : i.1 < rNat := hi
    dsimp only [e]
    simp only [hi', ↓reduceDIte]
    exact (Submodule.mem_orthogonal S _).mp hy _ (b₁ ⟨i.1, hi'⟩).2

/-- **Universal $4 \times 4$ unitary matrix polynomial factorization**: every matrix polynomial
$M(w) = \sum_{k=0}^N M_k w^k \in M_4(\mathbb{C})[w]$ that is unitary on the unit circle $|w| = 1$
factors into $N$ diagonal-phase steps $M(w) = R_N D_{r_N}(w) \cdots R_1 D_{r_1}(w) R_0$ with
$R_j \in U(4)$ and $r_j \in \{0, 1, 2, 3, 4\}$. -/
theorem unitary_matrix_poly_factorization : ∀ (N : ℕ) (M : ℕ → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ φ : ℝ, evalMatrixPoly N M (Complex.exp ((φ : ℂ) * Complex.I)) ∈
      Matrix.unitaryGroup (Fin 4) ℂ) →
    ∃ (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
      (R₀ : Matrix.unitaryGroup (Fin 4) ℂ),
      steps.length = N ∧
      ∀ w : ℂ, evalMatrixPoly N M w = evalFactorization steps R₀ w := by
  intro N
  induction N with
  | zero =>
    intro M hU
    have h0 : M 0 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      simpa [evalMatrixPoly] using hU 0
    refine ⟨[], ⟨M 0, h0⟩, rfl, fun w => ?_⟩
    simp [evalMatrixPoly, evalFactorization]
  | succ N ih =>
    intro M hU
    have hortho : (M 0)ᴴ * M (N + 1) = 0 := by
      ext a b
      let P : ℂ[X] := ∑ j ∈ Finset.range (N + 2), ∑ k ∈ Finset.range (N + 2),
        Polynomial.C (((M j)ᴴ * M k) a b) * Polynomial.X ^ (N + 1 + k - j)
      let Q : ℂ[X] := Polynomial.C ((1 : Matrix (Fin 4) (Fin 4) ℂ) a b) * Polynomial.X ^ (N + 1)
      have hPQ : P = Q := by
        refine poly_eq_of_eval_eq_on_circle fun φ => ?_
        set w : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
        have hw_conj : starRingEnd ℂ w = w⁻¹ := by
          dsimp only [w]
          rw [← Complex.exp_conj, ← Complex.exp_neg]
          congr 1; simp [Complex.conj_I]
        have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
        have hu : (evalMatrixPoly (N + 1) M w)ᴴ * evalMatrixPoly (N + 1) M w = 1 :=
          (Matrix.mem_unitaryGroup_iff').mp (hU φ)
        have hab := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℂ => w ^ (N + 1) * X a b) hu
        dsimp only [evalMatrixPoly] at hab
        simp only [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum] at hab
        have hLHS : P.eval w = w ^ (N + 1) *
            (∑ j ∈ Finset.range (N + 2), ∑ k ∈ Finset.range (N + 2),
              (w ^ j • M j)ᴴ * (w ^ k • M k)) a b := by
          dsimp only [P]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp only [Polynomial.coe_evalRingHom, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hj_le : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.smul_apply, smul_eq_mul, star_pow, RCLike.star_def, hw_conj, inv_pow]
          have hpow : w ^ (N + 1 + k - j) = w ^ (N + 1) * ((w ^ j)⁻¹ * w ^ k) := by
            field_simp [pow_ne_zero j hw_ne]
            rw [← pow_add, show N + 1 + k - j + j = N + 1 + k by omega, pow_add]
          rw [hpow]; ring
        have hRHS : Q.eval w = w ^ (N + 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) a b := by
          dsimp only [Q]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          ring
        rw [hLHS, hRHS]
        rw [Finset.sum_comm] at hab
        exact hab
      have hcoeff := congrArg (fun R : ℂ[X] => R.coeff (2 * (N + 1))) hPQ
      have hQ_coeff : Q.coeff (2 * (N + 1)) = 0 := by
        dsimp only [Q]
        have hne : 2 * (N + 1) ≠ N + 1 := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      have hP_coeff : P.coeff (2 * (N + 1)) = ((M 0)ᴴ * M (N + 1)) a b := by
        dsimp only [P]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        have hinner : ∀ j ∈ Finset.range (N + 2),
            (∑ k ∈ Finset.range (N + 2),
              Polynomial.C (((M j)ᴴ * M k) a b) * Polynomial.X ^ (N + 1 + k - j)).coeff
              (2 * (N + 1)) =
            ∑ k ∈ Finset.range (N + 2),
              (Polynomial.C (((M j)ᴴ * M k) a b) * Polynomial.X ^ (N + 1 + k - j)).coeff
                (2 * (N + 1)) := fun j _ => by
          rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
        rw [Finset.sum_congr rfl hinner]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single (N + 1)]
          · simp [show N + 1 + (N + 1) - 0 = 2 * (N + 1) by omega]
          · intro k hk hkne
            have hk_le : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hne : 2 * (N + 1) ≠ N + 1 + k := by omega
            simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro j hj hj0
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk_le : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne : 2 * (N + 1) ≠ N + 1 + k - j := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hP_coeff, hQ_coeff] at hcoeff
      exact hcoeff
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
      LinearMap.range (Matrix.toEuclideanLin (M (N + 1)))
    obtain ⟨r, V, hVS, hVS_perp⟩ := unitary_split_orthogonal S
    have hV_top : ∀ i : Fin 4, r.1 ≤ i.1 → ∀ j : Fin 4, (V.1 * M (N + 1)) i j = 0 := by
      intro i hi j
      let ej : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
      have hmem : Matrix.toEuclideanLin (M (N + 1)) ej ∈ S := ⟨ej, rfl⟩
      have h0 := hVS _ hmem i hi
      have heq : (V.1 *ᵥ (Matrix.toEuclideanLin (M (N + 1)) ej).ofLp) i =
          (V.1 * M (N + 1)) i j := by
        change (V.1 *ᵥ (M (N + 1) *ᵥ Pi.single j 1)) i = _
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec_single]
      rwa [heq] at h0
    have hV_bot : ∀ i : Fin 4, i.1 < r.1 → ∀ j : Fin 4, (V.1 * M 0) i j = 0 := by
      intro i hi j
      let ej : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
      let y : EuclideanSpace ℂ (Fin 4) := Matrix.toEuclideanLin (M 0) ej
      have hy_mem : y ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨u, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change (star (M (N + 1) *ᵥ u.ofLp)) ⬝ᵥ (M 0 *ᵥ Pi.single j 1) = 0
        have hdot : (star (M (N + 1) *ᵥ u.ofLp)) ⬝ᵥ (M 0 *ᵥ Pi.single j 1) =
            (star u.ofLp) ⬝ᵥ (((M (N + 1))ᴴ * M 0) *ᵥ Pi.single j 1) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
        have hortho' : (M (N + 1))ᴴ * M 0 = 0 := by
          have h := congrArg Matrix.conjTranspose hortho
          rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_zero] at h
        rw [hdot, hortho', Matrix.zero_mulVec, dotProduct_zero]
      have h0 := hVS_perp y hy_mem i hi
      have heq : (V.1 *ᵥ y.ofLp) i = (V.1 * M 0) i j := by
        change (V.1 *ᵥ (M 0 *ᵥ Pi.single j 1)) i = _
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec_single]
      rwa [heq] at h0
    let M' : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k =>
      Matrix.of fun i j => if i.1 < r.1 then (V.1 * M (k + 1)) i j else (V.1 * M k) i j
    have hshift : ∀ w : ℂ,
        diagPhase4 r w * evalMatrixPoly N M' w = V.1 * evalMatrixPoly (N + 1) M w := by
      intro w
      ext i j
      simp only [diagPhase4, Matrix.diagonal_mul, evalMatrixPoly, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, M', Matrix.of_apply, Matrix.mul_sum, Matrix.mul_smul]
      split_ifs with hi
      · rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : w ^ 0 * (V.1 * M 0) i j = 0 := by rw [hV_bot i hi j, mul_zero]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; ring
      · rw [one_mul]
        conv_rhs => rw [Finset.sum_range_succ]
        have htop : w ^ (N + 1) * (V.1 * M (N + 1)) i j = 0 := by
          rw [hV_top i (not_lt.mp hi) j, mul_zero]
        rw [htop, add_zero]
    have hM'_unitary : ∀ φ : ℝ, evalMatrixPoly N M' (Complex.exp ((φ : ℂ) * Complex.I)) ∈
        Matrix.unitaryGroup (Fin 4) ℂ := by
      intro φ
      set w : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
      have hD_u : diagPhase4 r w ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
        diagPhase4_mem_unitaryGroup r (Complex.norm_exp_ofReal_mul_I φ)
      have hD_conj_u : (diagPhase4 r w)ᴴ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        change ((diagPhase4 r w)ᴴ)ᴴ * (diagPhase4 r w)ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff).mp hD_u
      have hEq : evalMatrixPoly N M' w =
          (diagPhase4 r w)ᴴ * (V.1 * evalMatrixPoly (N + 1) M w) := by
        have hDhD : (diagPhase4 r w)ᴴ * diagPhase4 r w = 1 := (Matrix.mem_unitaryGroup_iff').mp hD_u
        rw [← hshift w, ← Matrix.mul_assoc, hDhD, Matrix.one_mul]
      rw [hEq]
      exact Submonoid.mul_mem _ hD_conj_u (Submonoid.mul_mem _ V.2 (hU φ))
    obtain ⟨steps, R₀, hlen, hfact⟩ := ih M' hM'_unitary
    let Vadj : Matrix.unitaryGroup (Fin 4) ℂ := ⟨V.1ᴴ, by
      rw [Matrix.mem_unitaryGroup_iff']
      change (V.1ᴴ)ᴴ * V.1ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff).mp V.2⟩
    refine ⟨(Vadj, r) :: steps, R₀, by simp [hlen], fun w => ?_⟩
    simp only [evalFactorization]
    rw [← hfact w, Matrix.mul_assoc, hshift w, ← Matrix.mul_assoc]
    have hVV : V.1ᴴ * V.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp V.2
    change evalMatrixPoly (N + 1) M w = V.1ᴴ * V.1 * evalMatrixPoly (N + 1) M w
    rw [hVV, Matrix.one_mul]

end Papers.arxiv_2608_02734
