module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2603_10728.Defs

/-!
# Bivariate Symmetric Homogenization for the Chebyshev Positive Cone

This module develops the bivariate symmetric homogenization map `homogBivar` into
`MvPolynomial (Fin 2) ℤ` for Mario DeFranco, *On the leading and penultimate leading coefficients
for NRS(2) applied to a cubic polynomial* (`arXiv:2603.10728`), using standard Lean axioms.

## Main declarations

- Linearity of `homogBivar`: `homogBivar_zero`, `homogBivar_add`, `homogBivar_sub`,
  `homogBivar_sum`, `homogBivar_smul`.
- Explicit action on rescaled Chebyshev polynomials `Polynomial.Chebyshev.S ℤ k`:
  `homogBivar_chebyshevS_self`, `homogBivar_chebyshevS`,
  `isHomogeneous_homogBivar_chebyshevS_of_parity`, `coeff_homogBivar_chebyshevS_nonneg`,
  `homogBivar_chebyshevS_ne_zero`.
- Positivity, evaluation at `(1, 1)`, and non-vanishing on the Chebyshev positive cone `IsCHPos`:
  `coeff_homogBivar_nonneg_of_mem_chPos`, `eval_homogBivar_one_eq_eval_two`,
  `eval_two_pos_of_isCHPos_ne_zero`, `homogBivar_ne_zero_of_isCHPos_ne_zero`.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial

public section

/-! ### 1. Linearity of `homogBivar` -/

/-- `homogBivar d` maps the zero polynomial to zero. -/
@[simp] theorem homogBivar_zero (d : ℕ) : homogBivar d 0 = 0 := by
  simp [homogBivar_def]

/-- `homogBivar d` preserves addition. -/
theorem homogBivar_add (d : ℕ) (p q : ℤ[X]) :
    homogBivar d (p + q) = homogBivar d p + homogBivar d q := by
  simp only [homogBivar_def, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- `homogBivar d` preserves subtraction. -/
theorem homogBivar_sub (d : ℕ) (p q : ℤ[X]) :
    homogBivar d (p - q) = homogBivar d p - homogBivar d q := by
  simp only [homogBivar_def, Polynomial.coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- `homogBivar d` preserves finite sums. -/
theorem homogBivar_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    homogBivar d (∑ i ∈ s, f i) = ∑ i ∈ s, homogBivar d (f i) :=
  map_sum ({
    toFun := homogBivar d
    map_zero' := homogBivar_zero d
    map_add' := homogBivar_add d } : ℤ[X] →+ MvPolynomial (Fin 2) ℤ) f s

/-- `homogBivar d` commutes with `ℤ`-scalar multiplication. -/
theorem homogBivar_smul (a : ℤ) (d : ℕ) (p : ℤ[X]) :
    homogBivar d (a • p) = a • homogBivar d p := by
  simp only [homogBivar_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, mul_assoc,
    MvPolynomial.smul_eq_C_mul, Finset.mul_sum]

/-! ### 2. Action on rescaled Chebyshev polynomials `Polynomial.Chebyshev.S` -/

private theorem homogBivar_multiset_sum (d : ℕ) (M : Multiset ℤ[X]) :
    homogBivar d M.sum = (M.map (homogBivar d)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [Multiset.sum_cons, homogBivar_add, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem natDegree_chebyshevS_natCast_le {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.S R n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Polynomial.natDegree_X_le
  | more n ih0 ih1 =>
    push_cast
    rw [Polynomial.Chebyshev.S_add_two]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add Polynomial.natDegree_X_le ih1).trans (by omega)))
      (ih0.trans (by omega)))

private theorem coeff_chebyshevS_natCast_self {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.S R n).coeff n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih1 =>
    push_cast at ih1 ⊢
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih1,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_chebyshevS_natCast_le n).trans_lt (by omega)),
      sub_zero]

private theorem coeff_chebyshevS_natCast_of_parity {R : Type*} [CommRing R] {n j : ℕ}
    (h : n % 2 ≠ j % 2) : (Polynomial.Chebyshev.S R n).coeff j = 0 := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero => simp [Polynomial.coeff_one, show j ≠ 0 from fun h0 ↦ h (by simp [h0])]
  | one =>
    have hj : 1 ≠ j := fun h1 ↦ h (by simp [h1])
    simp [Polynomial.coeff_X, hj]
  | more n ih0 ih1 =>
    push_cast at ih0 ih1 ⊢
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.coeff_sub]
    rcases j with _ | j
    · rw [Polynomial.coeff_X_mul_zero, ih0 (by omega), sub_zero]
    · rw [Polynomial.coeff_X_mul, ih1 (by omega), ih0 (by omega), sub_zero]

private theorem homogBivar_X_mul (d : ℕ) (p : ℤ[X]) :
    homogBivar (d + 1) (X * p) = (MvPolynomial.X 0 + MvPolynomial.X 1) * homogBivar d p := by
  rw [homogBivar_def, homogBivar_def, Finset.sum_range_succ', Polynomial.coeff_X_mul_zero,
    map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_X_mul, show (d + 1 - (j + 1)) / 2 = (d - j) / 2 by omega, pow_succ]
  ring

private theorem homogBivar_add_two_of_natDegree_le {d : ℕ} {p : ℤ[X]} (hp : p.natDegree ≤ d) :
    homogBivar (d + 2) p = (MvPolynomial.X 0 * MvPolynomial.X 1) * homogBivar d p := by
  rw [homogBivar_def, homogBivar_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
    map_zero, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (d + 2 - j) / 2 = (d - j) / 2 + 1 by omega, pow_succ]
  ring

private noncomputable def bivarHomoSum (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ j ∈ Finset.range (k + 1), MvPolynomial.X 0 ^ (k - j) * MvPolynomial.X 1 ^ j

private theorem bivarHomoSum_add_two (k : ℕ) :
    bivarHomoSum (k + 2) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * bivarHomoSum (k + 1) -
        (MvPolynomial.X 0 * MvPolynomial.X 1) * bivarHomoSum k := by
  have h1 :
      MvPolynomial.X 0 * bivarHomoSum (k + 1) =
        ∑ j ∈ Finset.range (k + 2), MvPolynomial.X 0 ^ (k + 2 - j) * MvPolynomial.X 1 ^ j := by
    rw [bivarHomoSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 2 - j = (k + 1 - j) + 1 by omega, pow_succ']
    ring
  have h2 :
      MvPolynomial.X 1 * bivarHomoSum (k + 1) =
        (MvPolynomial.X 0 * MvPolynomial.X 1) * bivarHomoSum k + MvPolynomial.X 1 ^ (k + 2) := by
    rw [bivarHomoSum, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    conv_rhs => rw [bivarHomoSum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (by simp [pow_succ'])
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    ring
  rw [add_mul, h1, h2, bivarHomoSum, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_mul]
  ring

/-- At degree bound `k`, `homogBivar k (S ℤ k)` equals the complete homogeneous symmetric
polynomial $\sum_{j=0}^k X_0^{k-j} X_1^j$. -/
theorem homogBivar_chebyshevS_self (k : ℕ) :
    homogBivar k (Polynomial.Chebyshev.S ℤ k) =
      ∑ j ∈ Finset.range (k + 1), MvPolynomial.X 0 ^ (k - j) * MvPolynomial.X 1 ^ j := by
  change homogBivar k (Polynomial.Chebyshev.S ℤ k) = bivarHomoSum k
  induction k using Nat.twoStepInduction with
  | zero => simp [homogBivar_def, bivarHomoSum]
  | one => simp [homogBivar_def, bivarHomoSum, Finset.sum_range_succ]
  | more k ih0 ih1 =>
    push_cast at ih0 ih1 ⊢
    rw [Polynomial.Chebyshev.S_add_two, homogBivar_sub, homogBivar_X_mul,
      homogBivar_add_two_of_natDegree_le (natDegree_chebyshevS_natCast_le k),
      ih1, ih0, bivarHomoSum_add_two]

private theorem homogBivar_chebyshevS_succ_self (k : ℕ) :
    homogBivar (k + 1) (Polynomial.Chebyshev.S ℤ k) =
      homogBivar k (Polynomial.Chebyshev.S ℤ k) := by
  rw [homogBivar_def, homogBivar_def, Finset.sum_range_succ,
    Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_chebyshevS_natCast_le k).trans_lt (Nat.lt_succ_self k)),
    map_zero, zero_mul, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hp : k % 2 = j % 2
  · rw [show (k + 1 - j) / 2 = (k - j) / 2 by omega]
  · simp [coeff_chebyshevS_natCast_of_parity hp]

/-- For `k ≤ d`, `homogBivar d (S ℤ k)` factors as `(X 0 * X 1) ^ ((d - k) / 2)` times
`homogBivar k (S ℤ k)`. -/
theorem homogBivar_chebyshevS {d k : ℕ} (hkd : k ≤ d) :
    homogBivar d (Polynomial.Chebyshev.S ℤ k) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((d - k) / 2) *
        homogBivar k (Polynomial.Chebyshev.S ℤ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkd
  rw [Nat.add_sub_cancel_left]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [homogBivar_chebyshevS_succ_self]
    · have ihm := ih m (by omega) (Nat.le_add_right k m)
      rw [show k + (m + 2) = (k + m) + 2 by omega,
        homogBivar_add_two_of_natDegree_le ((natDegree_chebyshevS_natCast_le k).trans (by omega)),
        ihm, show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ']
      ring

/-- For `k ≤ d` with `d % 2 = k % 2`, `homogBivar d (S ℤ k)` is homogeneous of total degree `d`. -/
theorem isHomogeneous_homogBivar_chebyshevS_of_parity {d k : ℕ} (hkd : k ≤ d)
    (hp : d % 2 = k % 2) :
    (homogBivar d (Polynomial.Chebyshev.S ℤ k)).IsHomogeneous d := by
  rw [homogBivar_chebyshevS hkd, homogBivar_chebyshevS_self, Finset.mul_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (MvPolynomial.X (R := ℤ) (0 : Fin 2) * MvPolynomial.X 1).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X ℤ 1)
  have h2 := h1.pow ((d - k) / 2)
  have h3 := ((MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).pow (k - j)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).pow j)
  convert h2.mul h3 using 1
  omega

/-- Every coefficient of `homogBivar d (S ℤ k)` (`k ≤ d`) is nonnegative. -/
theorem coeff_homogBivar_chebyshevS_nonneg {d k : ℕ} (hkd : k ≤ d) (α : Fin 2 →₀ ℕ) :
    0 ≤ (homogBivar d (Polynomial.Chebyshev.S ℤ k)).coeff α := by
  rw [homogBivar_chebyshevS hkd, homogBivar_chebyshevS_self, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hmon :
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ ((d - k) / 2) *
          (MvPolynomial.X 0 ^ (k - j) * MvPolynomial.X 1 ^ j) =
        MvPolynomial.monomial
          (Finsupp.single 0 ((d - k) / 2 + (k - j)) + Finsupp.single 1 ((d - k) / 2 + j)) 1 := by
    rw [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
    simp only [MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℤ)) ?_
    ext i
    rcases i with ⟨_ | _ | _, hi⟩
    · simp
    · simp
    · omega
  rw [hmon, MvPolynomial.coeff_monomial]
  split_ifs <;> decide

/-- For `k ≤ d`, `homogBivar d (S ℤ k)` is nonzero. -/
theorem homogBivar_chebyshevS_ne_zero {d k : ℕ} (hkd : k ≤ d) :
    homogBivar d (Polynomial.Chebyshev.S ℤ k) ≠ 0 := by
  intro hzero
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) hzero
  rw [homogBivar_chebyshevS hkd, homogBivar_chebyshevS_self, MvPolynomial.eval_mul,
    MvPolynomial.eval_pow, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_sum,
    map_zero] at hev
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, one_mul,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hev
  omega

/-! ### 3. Positivity, evaluation at `(1, 1)`, and non-vanishing on `IsCHPos` -/

private theorem exists_multisetNat_of_isCHPos {p : ℤ[X]} (hp : IsCHPos p) :
    ∃ M : Multiset ℕ, p = (M.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum := by
  rcases (isCHPos_def p).mp hp with ⟨M, hM, rfl⟩
  refine ⟨M.map Int.toNat, ?_⟩
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i hi ↦ ?_
  simp [Int.toNat_of_nonneg (hM i hi)]

/-- Every polynomial in `IsCHPos` of `natDegree ≤ d` has nonnegative bivariate homogenization
coefficients. -/
theorem coeff_homogBivar_nonneg_of_mem_chPos {d : ℕ} {p : ℤ[X]} (hp : IsCHPos p)
    (hdeg : p.natDegree ≤ d) (α : Fin 2 →₀ ℕ) :
    0 ≤ (homogBivar d p).coeff α := by
  rcases exists_multisetNat_of_isCHPos hp with ⟨M, rfl⟩
  have hle_deg : ∀ k ∈ M, k ≤ (M.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum.natDegree := by
    intro k₀ hk₀
    classical
    let m := M.toFinset.max' ⟨k₀, Multiset.mem_toFinset.mpr hk₀⟩
    have hm_mem : m ∈ M := Multiset.mem_toFinset.mp (M.toFinset.max'_mem _)
    have hm_max : ∀ k ∈ M, k ≤ m :=
      fun k hk ↦ M.toFinset.le_max' k (Multiset.mem_toFinset.mpr hk)
    have hpos : 1 ≤ (M.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum.coeff m := by
      let cHom : ℤ[X] →+ ℤ :=
        { toFun := fun p : ℤ[X] ↦ p.coeff m
          map_zero' := Polynomial.coeff_zero m
          map_add' := fun p q ↦ Polynomial.coeff_add p q m }
      change 1 ≤ cHom (M.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum
      rw [map_multiset_sum, Multiset.map_map, ← Multiset.cons_erase hm_mem, Multiset.map_cons,
        Multiset.sum_cons]
      change 1 ≤ (Polynomial.Chebyshev.S ℤ ↑m).coeff m +
          ((M.erase m).map fun k : ℕ ↦ (Polynomial.Chebyshev.S ℤ ↑k).coeff m).sum
      rw [coeff_chebyshevS_natCast_self]
      refine le_add_of_nonneg_right (Multiset.sum_nonneg fun c hc ↦ ?_)
      rcases Multiset.mem_map.mp hc with ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (hm_max k (Multiset.mem_of_mem_erase hk)) with rfl | hk_lt
      · rw [coeff_chebyshevS_natCast_self]
        exact zero_le_one
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_chebyshevS_natCast_le k).trans_lt hk_lt)]
    exact (hm_max k₀ hk₀).trans
      (Polynomial.le_natDegree_of_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hpos)))
  rw [homogBivar_multiset_sum, Multiset.map_map,
    ← MvPolynomial.coeffAddMonoidHom_apply (R := ℤ) (σ := Fin 2) α,
    map_multiset_sum, Multiset.map_map]
  refine Multiset.sum_nonneg fun c hc ↦ ?_
  rcases Multiset.mem_map.mp hc with ⟨k, hk, rfl⟩
  exact coeff_homogBivar_chebyshevS_nonneg ((hle_deg k hk).trans hdeg) α

private theorem eval_two_nonneg_of_isCHPos {p : ℤ[X]} (hp : IsCHPos p) : 0 ≤ p.eval 2 := by
  rcases exists_multisetNat_of_isCHPos hp with ⟨M, rfl⟩
  clear hp
  induction M using Multiset.induction_on with
  | empty => simp
  | cons i M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.eval_add,
      Polynomial.Chebyshev.S_eval_two, Int.cast_natCast]
    have hi : (0 : ℤ) ≤ (i : ℤ) + 1 := by omega
    exact add_nonneg hi ih

/-- Every nonzero polynomial in `IsCHPos` is strictly positive at `X = 2`. -/
theorem eval_two_pos_of_isCHPos_ne_zero {p : ℤ[X]} (hp : IsCHPos p) (hne : p ≠ 0) :
    0 < p.eval 2 := by
  rcases exists_multisetNat_of_isCHPos hp with ⟨M, rfl⟩
  clear hp
  induction M using Multiset.induction_on with
  | empty => simp at hne
  | cons i M _ =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.eval_add,
      Polynomial.Chebyshev.S_eval_two, Int.cast_natCast]
    have hM_chPos : IsCHPos (M.map fun j : ℕ ↦ Polynomial.Chebyshev.S ℤ j).sum := by
      rw [isCHPos_def]
      refine ⟨M.map Nat.cast, fun x hx ↦ ?_, by rw [Multiset.map_map]; rfl⟩
      rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
      exact Nat.cast_nonneg j
    have hnonneg : 0 ≤ ((M.map fun j : ℕ ↦ Polynomial.Chebyshev.S ℤ j).sum).eval 2 :=
      eval_two_nonneg_of_isCHPos hM_chPos
    omega

/-- Evaluating `homogBivar d p` at `(1, 1)` recovers `p.eval 2` whenever `p.natDegree ≤ d`. -/
theorem eval_homogBivar_one_eq_eval_two {d : ℕ} {p : ℤ[X]} (hdeg : p.natDegree ≤ d) :
    (homogBivar d p).eval (fun _ ↦ 1) = p.eval 2 := by
  rw [homogBivar_def, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
    MvPolynomial.eval_add, MvPolynomial.eval_X]
  ring

/-- Non-vanishing of `homogBivar d p` for any nonzero `p ∈ IsCHPos` of `natDegree ≤ d`. -/
theorem homogBivar_ne_zero_of_isCHPos_ne_zero {d : ℕ} {p : ℤ[X]} (hp : IsCHPos p) (hne : p ≠ 0)
    (hdeg : p.natDegree ≤ d) : homogBivar d p ≠ 0 := by
  intro hzero
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) hzero
  rw [eval_homogBivar_one_eq_eval_two hdeg, map_zero] at hev
  have hpos := eval_two_pos_of_isCHPos_ne_zero hp hne
  omega

end
end Papers.arxiv_2603_10728
