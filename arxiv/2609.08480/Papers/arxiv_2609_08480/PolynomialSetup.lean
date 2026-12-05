module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality

import PaperLib.Analysis.OrthogonalPolynomials.GeneralizedHermite
import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Monic Laguerre Polynomials, Zero Interlacing, and Hermite–Laguerre Bridge (`arXiv:2609.08480`)

Formalizes the polynomial infrastructure for K. Castillo, *Symmetric products of Laguerre zeros*
(`arXiv:2609.08480`, CC0 1.0 public domain, `ProductLaguerre.tex`):
the monic Laguerre normalization `monicGenLaguerre`, its three-term recurrence, derivative
identities, ODE, and non-common-zero property; strict interlacing of generalized Laguerre zeros
(`-1 < α`) and the symmetric-pair interlacing chain; the extreme-zero product
`laguerreExtremeZeroProduct`; and the Hermite–Laguerre bridge relating the positive physicists'
Hermite zeros `hermitePosZero` and `hermiteExtremeZeroProduct` to generalized Laguerre zeros at
parameters `-1 / 2` and `1 / 2`.

## Main declarations

* `monicGenLaguerre`, `monicGenLaguerre_def`, `monicGenLaguerre_zero`, `monicGenLaguerre_one`,
  `coeff_monicGenLaguerre`, `degree_monicGenLaguerre`, `natDegree_monicGenLaguerre`,
  `monicGenLaguerre_monic`, `monicGenLaguerre_ne_zero`, `eval_monicGenLaguerre`,
  `eval_monicGenLaguerre_eq_zero_iff`, `roots_monicGenLaguerre`, `splits_monicGenLaguerre`,
  `nodup_roots_monicGenLaguerre`, `eval_monicGenLaguerre_genLaguerreZero`: monic generalized
  Laguerre polynomials and their basic degree, evaluation, and root API.
* `monicGenLaguerre_recurrence`, `X_mul_derivative_monicGenLaguerre`,
  `X_mul_derivative_monicGenLaguerre_pred`, `monicGenLaguerre_ode`,
  `monicGenLaguerre_pred_ne_zero_of_eval_eq_zero`: three-term recurrence, derivative identities,
  differential equation, and non-vanishing of `p_{m-1}` at roots of `p_m`.
* `genLaguerreZero_interlace`, `genLaguerreZero_symmetric_interlacing`,
  `laguerreExtremeZeroProduct`, `laguerreExtremeZeroProduct_def`,
  `laguerreExtremeZeroProduct_zero`, `laguerreExtremeZeroProduct_of_pos`,
  `laguerreExtremeZeroProduct_pos`: strict interlacing of consecutive Laguerre zeros, symmetric
  interlacing chain, and extreme Laguerre zero product.
* `physicistsHermite_two_mul_eq_genLaguerre`, `physicistsHermite_two_mul_add_one_eq_genLaguerre`,
  `hermitePosZero`, `hermitePosZero_def`, `hermitePosZero_pos`, `strictMono_hermitePosZero`,
  `eval_hermitePosZero`, `hermiteExtremeZeroProduct`, `hermiteExtremeZeroProduct_def`,
  `hermiteExtremeZeroProduct_zero`, `hermiteExtremeZeroProduct_one`,
  `hermiteExtremeZeroProduct_of_two_le`, `hermiteExtremeZeroProduct_pos`,
  `hermitePosZero_two_mul_sq`, `hermitePosZero_two_mul_add_one_sq`,
  `hermiteExtremeZeroProduct_two_mul_sq`, `hermiteExtremeZeroProduct_two_mul_add_one_sq`:
  Hermite–Laguerre bridge for both parities and the squared positive Hermite zero identifications.

## Source correspondence

`ProductLaguerre.tex`:

* Section 1 (`\label{eq:hermite-laguerre}` and monic Laguerre setup):
  `monicGenLaguerre`, `laguerreExtremeZeroProduct`,
  `physicistsHermite_two_mul_eq_genLaguerre`, `physicistsHermite_two_mul_add_one_eq_genLaguerre`,
  `hermitePosZero`, `hermiteExtremeZeroProduct`, `hermitePosZero_two_mul_sq`,
  `hermitePosZero_two_mul_add_one_sq`, `hermiteExtremeZeroProduct_two_mul_sq`,
  `hermiteExtremeZeroProduct_two_mul_add_one_sq`.
* Section 2 (monic Laguerre recurrence, derivative identities, ODE, and
  `\label{eq:interlacing-AabB}`):
  `monicGenLaguerre_recurrence`, `X_mul_derivative_monicGenLaguerre`,
  `X_mul_derivative_monicGenLaguerre_pred`, `monicGenLaguerre_ode`,
  `monicGenLaguerre_pred_ne_zero_of_eval_eq_zero`, `genLaguerreZero_interlace`,
  `genLaguerreZero_symmetric_interlacing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08480

open Finset PaperLib.Polynomial Polynomial
open scoped Nat

/-! ### Section 1: Monic Generalized Laguerre Polynomials -/

private lemma monicGenLaguerre_scale_ne_zero (m : ℕ) :
    (-1 : ℝ) ^ m * (m ! : ℝ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

/-- Monic normalization of the generalized Laguerre polynomial of degree `m` and parameter `α`:
`p_m(x) = (-1) ^ m * m! * L_m^{(α)}(x)`. -/
noncomputable def monicGenLaguerre (α : ℝ) (m : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ m * (m ! : ℝ)) * genLaguerre ℝ α m

/-- Definitional expansion of `monicGenLaguerre`. -/
theorem monicGenLaguerre_def (α : ℝ) (m : ℕ) :
    monicGenLaguerre α m = C ((-1 : ℝ) ^ m * (m ! : ℝ)) * genLaguerre ℝ α m :=
  rfl

/-- The degree-`0` monic generalized Laguerre polynomial is `1`. -/
@[simp]
theorem monicGenLaguerre_zero (α : ℝ) : monicGenLaguerre α 0 = 1 := by
  simp [monicGenLaguerre_def]

/-- The degree-`1` monic generalized Laguerre polynomial is `X - C (α + 1)`. -/
theorem monicGenLaguerre_one (α : ℝ) : monicGenLaguerre α 1 = X - C (α + 1) := by
  rw [monicGenLaguerre_def, genLaguerre_one]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, map_neg, map_one]
  ring

/-- Coefficient of `X ^ k` in `monicGenLaguerre α m`. -/
theorem coeff_monicGenLaguerre (α : ℝ) (m k : ℕ) :
    (monicGenLaguerre α m).coeff k = (-1 : ℝ) ^ m * (m ! : ℝ) * (genLaguerre ℝ α m).coeff k := by
  rw [monicGenLaguerre_def, coeff_C_mul]

/-- The degree of `monicGenLaguerre α m` in `WithBot ℕ` is `m`. -/
@[simp]
theorem degree_monicGenLaguerre (α : ℝ) (m : ℕ) : (monicGenLaguerre α m).degree = m := by
  rw [monicGenLaguerre_def, degree_C_mul (monicGenLaguerre_scale_ne_zero m), degree_genLaguerre]

/-- The natural degree of `monicGenLaguerre α m` is `m`. -/
@[simp]
theorem natDegree_monicGenLaguerre (α : ℝ) (m : ℕ) : (monicGenLaguerre α m).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_monicGenLaguerre α m)

/-- Every `monicGenLaguerre α m` is monic. -/
theorem monicGenLaguerre_monic (α : ℝ) (m : ℕ) : (monicGenLaguerre α m).Monic := by
  have hlc : (genLaguerre ℝ α m).coeff m = (-1 : ℝ) ^ m / (m ! : ℝ) := by simp
  rw [Monic, ← coeff_natDegree, natDegree_monicGenLaguerre, coeff_monicGenLaguerre, hlc]
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℝ) ^ m * (m ! : ℝ) * ((-1 : ℝ) ^ m / (m ! : ℝ))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m ! : ℝ) / (m ! : ℝ)) := by ring
    _ = 1 := by rw [hsq, div_self hm, mul_one]

/-- Every `monicGenLaguerre α m` is nonzero. -/
theorem monicGenLaguerre_ne_zero (α : ℝ) (m : ℕ) : monicGenLaguerre α m ≠ 0 :=
  (monicGenLaguerre_monic α m).ne_zero

/-- Pointwise evaluation of `monicGenLaguerre α m` in terms of `genLaguerre ℝ α m`. -/
@[simp]
theorem eval_monicGenLaguerre (α : ℝ) (m : ℕ) (x : ℝ) :
    (monicGenLaguerre α m).eval x = (-1 : ℝ) ^ m * (m ! : ℝ) * (genLaguerre ℝ α m).eval x := by
  rw [monicGenLaguerre_def, eval_mul, eval_C]

/-- A real number `x` is a root of `monicGenLaguerre α m` if and only if it is a root of
`genLaguerre ℝ α m`. -/
theorem eval_monicGenLaguerre_eq_zero_iff (α : ℝ) (m : ℕ) (x : ℝ) :
    (monicGenLaguerre α m).eval x = 0 ↔ (genLaguerre ℝ α m).eval x = 0 := by
  rw [eval_monicGenLaguerre, mul_eq_zero]
  exact or_iff_right (monicGenLaguerre_scale_ne_zero m)

/-- The root multiset of `monicGenLaguerre α m` equals that of `genLaguerre ℝ α m`. -/
theorem roots_monicGenLaguerre (α : ℝ) (m : ℕ) :
    (monicGenLaguerre α m).roots = (genLaguerre ℝ α m).roots := by
  rw [monicGenLaguerre_def, roots_C_mul _ (monicGenLaguerre_scale_ne_zero m)]

/-- For `-1 < α`, `monicGenLaguerre α m` splits over `ℝ`. -/
theorem splits_monicGenLaguerre {α : ℝ} (hα : -1 < α) (m : ℕ) :
    (monicGenLaguerre α m).Splits := by
  rw [splits_iff_card_roots, roots_monicGenLaguerre, card_roots_genLaguerre hα m,
    natDegree_monicGenLaguerre]

/-- For `-1 < α`, all roots of `monicGenLaguerre α m` are simple. -/
theorem nodup_roots_monicGenLaguerre {α : ℝ} (hα : -1 < α) (m : ℕ) :
    (monicGenLaguerre α m).roots.Nodup := by
  rw [roots_monicGenLaguerre]
  exact nodup_roots_genLaguerre hα m

/-- For `-1 < α`, `monicGenLaguerre α m` vanishes at every ordered Laguerre zero
`genLaguerreZero α m k`. -/
@[simp 1100]
theorem eval_monicGenLaguerre_genLaguerreZero {α : ℝ} (hα : -1 < α) (m : ℕ) (k : Fin m) :
    (monicGenLaguerre α m).eval (genLaguerreZero α m k) = 0 := by
  rw [eval_monicGenLaguerre, eval_genLaguerreZero hα, mul_zero]

/-- Three-term recurrence for `monicGenLaguerre` (`1 ≤ k`):
`p_{k+1} = (X - (2k + α + 1)) p_k - k(k + α) p_{k-1}`. -/
theorem monicGenLaguerre_recurrence (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    monicGenLaguerre α (k + 1) =
      (X - C (2 * (k : ℝ) + α + 1)) * monicGenLaguerre α k -
        C ((k : ℝ) * ((k : ℝ) + α)) * monicGenLaguerre α (k - 1) := by
  have hrec := congrArg (C ((-1 : ℝ) ^ (k + 1) * (k ! : ℝ)) * ·)
    (genLaguerre_mul_succ_of_one_le ℝ α hk)
  have hfac_succ : ((k + 1 : ℕ)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac_pred : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hpow1 : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by rw [pow_succ]; ring
  have hpow2 : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring
  have h1 : C ((-1 : ℝ) ^ (k + 1) * (k ! : ℝ)) *
        ((C (2 * (k : ℝ) + α + 1) - X) * genLaguerre ℝ α k) =
      (X - C (2 * (k : ℝ) + α + 1)) * (C ((-1 : ℝ) ^ k * (k ! : ℝ)) * genLaguerre ℝ α k) := by
    rw [hpow1, show -(-1 : ℝ) ^ k * (k ! : ℝ) = -((-1 : ℝ) ^ k * (k ! : ℝ)) by ring, map_neg]
    ring
  have h2 : C ((-1 : ℝ) ^ (k + 1) * (k ! : ℝ)) *
        (C ((k : ℝ) + α) * genLaguerre ℝ α (k - 1)) =
      C ((k : ℝ) * ((k : ℝ) + α)) *
        (C ((-1 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ)) * genLaguerre ℝ α (k - 1)) := by
    rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, hpow2, hfac_pred]
    congr 2
    ring
  rw [monicGenLaguerre_def, monicGenLaguerre_def, monicGenLaguerre_def]
  rw [← mul_assoc, ← C_mul,
    show (-1 : ℝ) ^ (k + 1) * (k ! : ℝ) * ((k : ℝ) + 1) =
      (-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ)! : ℝ)) by rw [hfac_succ]; ring] at hrec
  rw [hrec, mul_sub, h1, h2]

/-- Weighted derivative identity for `monicGenLaguerre`:
`X * p_m' = m p_m + m(m + α) p_{m-1}`. -/
theorem X_mul_derivative_monicGenLaguerre (α : ℝ) (m : ℕ) :
    X * (monicGenLaguerre α m).derivative =
      C (m : ℝ) * monicGenLaguerre α m +
        C ((m : ℝ) * ((m : ℝ) + α)) * monicGenLaguerre α (m - 1) := by
  cases m with
  | zero => simp
  | succ n =>
    have hd := congrArg (C ((-1 : ℝ) ^ (n + 1) * (((n + 1)! : ℕ) : ℝ)) * ·)
      (X_mul_derivative_genLaguerre_succ ℝ α n)
    have hfac : (((n + 1)! : ℕ) : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [monicGenLaguerre_def, monicGenLaguerre_def, Nat.add_sub_cancel, derivative_C_mul,
      mul_left_comm X (C ((-1 : ℝ) ^ (n + 1) * (((n + 1)! : ℕ) : ℝ))), hd, mul_sub]
    simp only [Nat.cast_add, Nat.cast_one]
    have h1 : C ((-1 : ℝ) ^ (n + 1) * (((n + 1)! : ℕ) : ℝ)) *
          (C ((n : ℝ) + 1) * genLaguerre ℝ α (n + 1)) =
        C ((n : ℝ) + 1) *
          (C ((-1 : ℝ) ^ (n + 1) * (((n + 1)! : ℕ) : ℝ)) * genLaguerre ℝ α (n + 1)) := by
      ring
    have h2 : -(C ((-1 : ℝ) ^ (n + 1) * (((n + 1)! : ℕ) : ℝ)) *
          (C ((n : ℝ) + α + 1) * genLaguerre ℝ α n)) =
        C (((n : ℝ) + 1) * (((n : ℝ) + 1) + α)) *
          (C ((-1 : ℝ) ^ n * (n ! : ℝ)) * genLaguerre ℝ α n) := by
      rw [← mul_assoc, ← C_mul, ← neg_mul, ← C_neg, ← mul_assoc, ← C_mul]
      congr 2
      rw [hpow, hfac]
      ring
    rw [sub_eq_add_neg, h1, h2]

/-- Shifted weighted derivative identity (`1 ≤ n`):
`X * p_{n-1}' = (X - (n + α)) p_{n-1} - p_n`. -/
theorem X_mul_derivative_monicGenLaguerre_pred (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    X * (monicGenLaguerre α (n - 1)).derivative =
      (X - C ((n : ℝ) + α)) * monicGenLaguerre α (n - 1) - monicGenLaguerre α n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  cases k with
  | zero =>
    simp only [zero_add, monicGenLaguerre_zero, derivative_one, mul_zero, mul_one,
      monicGenLaguerre_one, Nat.cast_one]
    rw [show (1 : ℝ) + α = α + 1 by ring, sub_self]
  | succ m =>
    have hrec := monicGenLaguerre_recurrence α (k := m + 1) (by omega)
    have hder := X_mul_derivative_monicGenLaguerre α (m + 1)
    rw [Nat.add_sub_cancel] at hder hrec
    push_cast at hder hrec ⊢
    linear_combination (norm := (simp only [map_add, map_mul, map_ofNat, map_one]; ring_nf))
      hder + hrec

/-- Second-order generalized Laguerre differential equation for `monicGenLaguerre`:
`X * p_m'' + (C (α + 1) - X) * p_m' + C m * p_m = 0`. -/
theorem monicGenLaguerre_ode (α : ℝ) (m : ℕ) :
    X * (monicGenLaguerre α m).derivative.derivative +
      (C (α + 1) - X) * (monicGenLaguerre α m).derivative +
      C (m : ℝ) * monicGenLaguerre α m = 0 := by
  have hode := congrArg (C ((-1 : ℝ) ^ m * (m ! : ℝ)) * ·) (genLaguerre_ode ℝ α m)
  rw [monicGenLaguerre_def, derivative_C_mul, derivative_C_mul]
  rw [mul_zero, mul_add, mul_add] at hode
  linear_combination hode

/-- For `-1 < α` and `1 ≤ m`, `p_{m-1}` does not vanish at any zero of `p_m`. -/
theorem monicGenLaguerre_pred_ne_zero_of_eval_eq_zero {α : ℝ} (hα : -1 < α) {m : ℕ}
    (hm : 1 ≤ m) {x : ℝ} (hx : (monicGenLaguerre α m).eval x = 0) :
    (monicGenLaguerre α (m - 1)).eval x ≠ 0 := by
  intro hxpred
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel] at hxpred
  have hxL : (genLaguerre ℝ α (k + 1)).eval x = 0 :=
    (eval_monicGenLaguerre_eq_zero_iff α (k + 1) x).mp hx
  have hxpos : 0 < x := pos_of_mem_roots_genLaguerre hα (k + 1)
    ((mem_roots (genLaguerre_ne_zero ℝ α (k + 1))).mpr hxL)
  have hder_eval := congrArg (eval x) (X_mul_derivative_monicGenLaguerre α (k + 1))
  simp only [eval_mul, eval_X, eval_add, eval_C, Nat.add_sub_cancel, hx, mul_zero, hxpred,
    add_zero] at hder_eval
  have hp_der : (monicGenLaguerre α (k + 1)).derivative.eval x = 0 :=
    (mul_eq_zero.mp hder_eval).resolve_left hxpos.ne'
  have hL_der : (genLaguerre ℝ α (k + 1)).derivative.eval x = 0 := by
    rw [monicGenLaguerre_def, derivative_C_mul, eval_mul, eval_C, mul_eq_zero] at hp_der
    exact hp_der.resolve_left (monicGenLaguerre_scale_ne_zero (k + 1))
  obtain ⟨u, v, huv⟩ := separable_genLaguerre hα (k + 1)
  have huv_eval := congrArg (eval x) huv
  simp only [eval_add, eval_mul, eval_one, hxL, hL_der, mul_zero, add_zero] at huv_eval
  exact zero_ne_one huv_eval

/-! ### Section 2: Strict Interlacing of Laguerre Zeros -/

private lemma monicGenLaguerre_eq_nodal {α : ℝ} (hα : -1 < α) (n : ℕ) :
    monicGenLaguerre α n = Lagrange.nodal univ (genLaguerreZero α n) := by
  have hnodup := nodup_roots_monicGenLaguerre hα n
  have hval : (monicGenLaguerre α n).roots.toFinset.val = (monicGenLaguerre α n).roots :=
    Multiset.dedup_eq_self.mpr hnodup
  have hset : (monicGenLaguerre α n).roots.toFinset = univ.image (genLaguerreZero α n) := by
    ext x
    rw [Multiset.mem_toFinset, roots_monicGenLaguerre,
      mem_roots_genLaguerre_iff_exists_genLaguerreZero hα]
    simp [eq_comm]
  have hprod : (Multiset.map (fun x ↦ X - C x) (univ.image (genLaguerreZero α n)).val).prod =
      Lagrange.nodal univ (genLaguerreZero α n) := by
    rw [Lagrange.nodal_eq]
    change ∏ x ∈ univ.image (genLaguerreZero α n), (X - C x) = _
    exact Finset.prod_image fun a _ b _ hab ↦ (strictMono_genLaguerreZero hα n).injective hab
  conv_lhs =>
    rw [(splits_monicGenLaguerre hα n).eq_prod_roots,
      (monicGenLaguerre_monic α n).leadingCoeff, C_1, one_mul, ← hval, hset, hprod]

private lemma monicGenLaguerre_deriv_sign {α : ℝ} (hα : -1 < α) (k : ℕ) (j : Fin (k + 1)) :
    0 < (-1 : ℝ) ^ (k - j.val) *
      (monicGenLaguerre α (k + 1)).derivative.eval (genLaguerreZero α (k + 1) j) := by
  let r := genLaguerreZero α (k + 1)
  have hr_mono := strictMono_genLaguerreZero hα (k + 1)
  have hder : (monicGenLaguerre α (k + 1)).derivative.eval (r j) =
      ∏ l ∈ univ.erase j, (r j - r l) := by
    rw [monicGenLaguerre_eq_nodal hα (k + 1),
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ j), Lagrange.eval_nodal]
  let sLt : Finset (Fin (k + 1)) := (univ.erase j).filter (· < j)
  let sGt : Finset (Fin (k + 1)) := (univ.erase j).filter (j < ·)
  have hdisj : Disjoint sLt sGt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : univ.erase j = sLt ∪ sGt := by
    ext l
    simp only [sLt, sGt, mem_union, mem_filter, mem_erase]
    constructor
    · intro ⟨hlj, hl⟩
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · exact Or.inl ⟨⟨hlj, hl⟩, hlt⟩
      · exact Or.inr ⟨⟨hlj, hl⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hsGt_eq : sGt = univ.filter (j < ·) := by
    ext l
    simp only [sGt, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
  have hcard : sGt.card = k - j.val := by
    rw [hsGt_eq]
    have himg : (univ.filter (j < ·)).image Fin.val = Ico (j.val + 1) (k + 1) := by
      ext m
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨Nat.succ_le_of_lt hl, l.isLt⟩
      · intro ⟨hm1, hm2⟩
        exact ⟨⟨m, hm2⟩, hm1, rfl⟩
    rw [← card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    omega
  rw [hder, hunion, prod_union hdisj, ← hcard,
    show (-1 : ℝ) ^ sGt.card = ∏ _l ∈ sGt, (-1 : ℝ) by simp,
    ← mul_assoc, mul_comm (∏ _l ∈ sGt, (-1 : ℝ)), mul_assoc, ← prod_mul_distrib]
  refine mul_pos (prod_pos fun l hl ↦ ?_) (prod_pos fun l hl ↦ ?_)
  · have hlj : l < j := (mem_filter.mp hl).2
    exact sub_pos.mpr (hr_mono hlj)
  · have hjl : j < l := (mem_filter.mp hl).2
    have hsub : r l - r j > 0 := sub_pos.mpr (hr_mono hjl)
    linarith

/-- **Strict interlacing of generalized Laguerre zeros** (`-1 < α`): the `k` zeros of
`L_k^{(α)}` strictly interlace the `k + 1` zeros of `L_{k+1}^{(α)}`. -/
theorem genLaguerreZero_interlace {α : ℝ} (hα : -1 < α) (k : ℕ) (i : Fin k) :
    genLaguerreZero α (k + 1) i.castSucc < genLaguerreZero α k i ∧
      genLaguerreZero α k i < genLaguerreZero α (k + 1) i.succ := by
  let r := genLaguerreZero α (k + 1)
  let p := monicGenLaguerre α k
  let q := monicGenLaguerre α (k + 1)
  have hrel : ∀ j : Fin (k + 1),
      r j * q.derivative.eval (r j) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1 + α) * p.eval (r j) := fun j ↦ by
    have h := congrArg (eval (r j)) (X_mul_derivative_monicGenLaguerre α (k + 1))
    simp only [r, eval_mul, eval_X, eval_add, eval_C, Nat.add_sub_cancel,
      eval_monicGenLaguerre_genLaguerreZero hα, mul_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hc_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 + α) :=
    mul_pos (by positivity) (by linarith)
  have hsign : ∀ j : Fin (k + 1), 0 < (-1 : ℝ) ^ (k - j.val) * p.eval (r j) := fun j ↦ by
    have hrpos := genLaguerreZero_pos hα (k + 1) j
    have hdpos := monicGenLaguerre_deriv_sign hα k j
    have hmul : (((k : ℝ) + 1) * ((k : ℝ) + 1 + α)) * ((-1 : ℝ) ^ (k - j.val) * p.eval (r j)) =
        r j * ((-1 : ℝ) ^ (k - j.val) * q.derivative.eval (r j)) := by
      calc (((k : ℝ) + 1) * ((k : ℝ) + 1 + α)) * ((-1 : ℝ) ^ (k - j.val) * p.eval (r j))
          = (-1 : ℝ) ^ (k - j.val) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + α) * p.eval (r j)) := by
              ring
        _ = (-1 : ℝ) ^ (k - j.val) * (r j * q.derivative.eval (r j)) := by rw [← hrel j]
        _ = r j * ((-1 : ℝ) ^ (k - j.val) * q.derivative.eval (r j)) := by ring
    exact pos_of_mul_pos_right (hmul ▸ mul_pos hrpos hdpos) hc_pos.le
  have hex : ∀ j : Fin k, ∃ z ∈ Set.Ioo (r j.castSucc) (r j.succ),
      (genLaguerre ℝ α k).eval z = 0 := by
    intro j
    have hs1 := hsign j.castSucc
    have hs2 := hsign j.succ
    have hpow_prod : (-1 : ℝ) ^ (k - j.castSucc.val) * (-1 : ℝ) ^ (k - j.succ.val) = -1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [← pow_add, show (k - j.val) + (k - (j.val + 1)) = 2 * (k - (j.val + 1)) + 1 by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hprod_neg : p.eval (r j.castSucc) * p.eval (r j.succ) < 0 := by
      have hpos := mul_pos hs1 hs2
      have heq : ((-1 : ℝ) ^ (k - j.castSucc.val) * p.eval (r j.castSucc)) *
          ((-1 : ℝ) ^ (k - j.succ.val) * p.eval (r j.succ)) =
          -(p.eval (r j.castSucc) * p.eval (r j.succ)) := by
        calc _ = ((-1 : ℝ) ^ (k - j.castSucc.val) * (-1 : ℝ) ^ (k - j.succ.val)) *
              (p.eval (r j.castSucc) * p.eval (r j.succ)) := by ring
          _ = _ := by rw [hpow_prod]; ring
      linarith
    have hne1 : p.eval (r j.castSucc) ≠ 0 := left_ne_zero_of_mul (ne_of_lt hprod_neg)
    have hne2 : p.eval (r j.succ) ≠ 0 := right_ne_zero_of_mul (ne_of_lt hprod_neg)
    have hle : r j.castSucc ≤ r j.succ :=
      (strictMono_genLaguerreZero hα (k + 1) j.castSucc_lt_succ).le
    have hz_Icc : ∃ z ∈ Set.Icc (r j.castSucc) (r j.succ), p.eval z = 0 := by
      rcases lt_trichotomy (p.eval (r j.castSucc)) 0 with hneg1 | heq1 | hpos1
      · have hpos2 : 0 < p.eval (r j.succ) := by nlinarith
        exact intermediate_value_Icc hle p.continuous.continuousOn ⟨hneg1.le, hpos2.le⟩
      · exact absurd heq1 hne1
      · have hneg2 : p.eval (r j.succ) < 0 := by nlinarith
        exact intermediate_value_Icc' hle p.continuous.continuousOn ⟨hneg2.le, hpos1.le⟩
    obtain ⟨z, hzIcc, hz0⟩ := hz_Icc
    refine ⟨z, ⟨lt_of_le_of_ne hzIcc.1 ?_, lt_of_le_of_ne hzIcc.2 ?_⟩,
      (eval_monicGenLaguerre_eq_zero_iff α k z).mp hz0⟩
    · intro h; exact hne1 (h ▸ hz0)
    · intro h; exact hne2 (h.symm ▸ hz0)
  choose z hzIoo hz_root using hex
  have hz_mono : StrictMono z := fun a b hab ↦
    ((hzIoo a).2.trans_le ((strictMono_genLaguerreZero hα (k + 1)).monotone
      (show a.succ ≤ b.castSucc by change a.val + 1 ≤ b.val; omega))).trans (hzIoo b).1
  have hz_mem : ∀ j : Fin k, z j ∈ (genLaguerre ℝ α k).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (genLaguerre_ne_zero ℝ α k), IsRoot.def]
    exact hz_root j
  have hcard := card_roots_toFinset_genLaguerre hα k
  have huniq := Finset.orderEmbOfFin_unique hcard hz_mem hz_mono
  have hi_eq : z i = genLaguerreZero α k i := by
    simp only [genLaguerreZero_def, hcard, ↓reduceDIte]
    exact congrFun huniq i
  exact hi_eq ▸ hzIoo i

/-- Symmetric-pair interlacing chain (`-1 < α`, `2 ≤ m`, `1 ≤ j ≤ m / 2`):
`x_{j, m} < x_{j, m-1} ≤ x_{m-j, m-1} < x_{m+1-j, m}` (0-indexed). -/
theorem genLaguerreZero_symmetric_interlacing {α : ℝ} (hα : -1 < α) {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ m / 2) :
    genLaguerreZero α m ⟨j - 1, by omega⟩ < genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩ ∧
      genLaguerreZero α (m - 1) ⟨j - 1, by omega⟩ ≤
        genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩ ∧
      genLaguerreZero α (m - 1) ⟨m - j - 1, by omega⟩ <
        genLaguerreZero α m ⟨m - j, by omega⟩ := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 := (genLaguerreZero_interlace hα k ⟨j - 1, by omega⟩).1
    have h2 := (strictMono_genLaguerreZero hα k).monotone
      (show (⟨j - 1, by omega⟩ : Fin k) ≤ ⟨k + 1 - j - 1, by omega⟩ by
        change j - 1 ≤ k + 1 - j - 1; omega)
    have h3 := (genLaguerreZero_interlace hα k ⟨k + 1 - j - 1, by omega⟩).2
    have hcast : (⟨j - 1, by omega⟩ : Fin k).castSucc = ⟨j - 1, by omega⟩ := rfl
    have hsucc : (⟨k + 1 - j - 1, by omega⟩ : Fin k).succ = ⟨k + 1 - j, by omega⟩ := by
      ext; simp; omega
    rw [hcast] at h1
    rw [hsucc] at h3
    exact ⟨h1, h2, h3⟩

/-- Product of the smallest and largest positive zeros of `genLaguerre ℝ α m` for `0 < m`
(and `0` for `m = 0`). -/
noncomputable def laguerreExtremeZeroProduct (α : ℝ) (m : ℕ) : ℝ :=
  if hm : 0 < m then
    genLaguerreZero α m ⟨0, hm⟩ * genLaguerreZero α m ⟨m - 1, Nat.sub_lt hm one_pos⟩
  else 0

/-- Definitional expansion of `laguerreExtremeZeroProduct`. -/
theorem laguerreExtremeZeroProduct_def (α : ℝ) (m : ℕ) :
    laguerreExtremeZeroProduct α m =
      if hm : 0 < m then
        genLaguerreZero α m ⟨0, hm⟩ * genLaguerreZero α m ⟨m - 1, Nat.sub_lt hm one_pos⟩
      else 0 :=
  rfl

/-- At `m = 0`, `laguerreExtremeZeroProduct α 0 = 0`. -/
@[simp]
theorem laguerreExtremeZeroProduct_zero (α : ℝ) : laguerreExtremeZeroProduct α 0 = 0 := by
  simp [laguerreExtremeZeroProduct_def]

/-- For `0 < m`, `laguerreExtremeZeroProduct α m` equals the product of the first and last zeros
of `genLaguerre ℝ α m`. -/
theorem laguerreExtremeZeroProduct_of_pos (α : ℝ) {m : ℕ} (hm : 0 < m) :
    laguerreExtremeZeroProduct α m =
      genLaguerreZero α m ⟨0, hm⟩ * genLaguerreZero α m ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
  simp [laguerreExtremeZeroProduct_def, hm]

/-- For `-1 < α` and `0 < m`, `laguerreExtremeZeroProduct α m` is strictly positive. -/
theorem laguerreExtremeZeroProduct_pos {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 0 < m) :
    0 < laguerreExtremeZeroProduct α m := by
  rw [laguerreExtremeZeroProduct_of_pos α hm]
  exact mul_pos (genLaguerreZero_pos hα m _) (genLaguerreZero_pos hα m _)

/-! ### Section 3: Hermite–Laguerre Bridge -/

private lemma ascPochhammer_eval_half_mul_eq_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (2⁻¹ : ℝ) * 2 ^ (2 * n) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    push_cast
    calc ((ascPochhammer ℝ k).eval (2⁻¹ : ℝ) * ((2⁻¹ : ℝ) + k)) *
          2 ^ (2 * k + 1 + 1) * (((k : ℝ) + 1) * (k ! : ℝ))
        = ((ascPochhammer ℝ k).eval (2⁻¹ : ℝ) * 2 ^ (2 * k) * (k ! : ℝ)) *
            (2 * ((2⁻¹ : ℝ) + k)) * (2 * ((k : ℝ) + 1)) := by ring
      _ = ((2 * k)! : ℝ) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by
            rw [ih]
            ring
      _ = (((2 * k + 1 : ℝ) + 1) * ((2 * k + 1 : ℝ) * ((2 * k)! : ℝ))) := by ring

/-- Even-degree Hermite–Laguerre identity:
`H_{2n}(X) = (-1) ^ n * 2 ^ (2n) * n! * L_n^{(-1/2)}(X ^ 2)`. -/
theorem physicistsHermite_two_mul_eq_genLaguerre (n : ℕ) :
    (physicistsHermite (2 * n)).map (Int.castRingHom ℝ) =
      C ((-1 : ℝ) ^ n * 2 ^ (2 * n) * (n ! : ℝ)) * (genLaguerre ℝ (-2⁻¹) n).comp (X ^ 2) := by
  have hμ : ∀ k < n, (0 : ℝ) + 2⁻¹ + (k : ℝ) ≠ 0 := fun k _ ↦ by positivity
  have h1 := genHermite_zero_param ℝ (2 * n)
  have h2 := genHermite_two_mul_eq_genLaguerre ℝ (μ := (0 : ℝ)) hμ
  rw [zero_sub, zero_add] at h2
  have hconst : (-1 : ℝ) ^ n * ((2 * n)! : ℝ) / (ascPochhammer ℝ n).eval (2⁻¹ : ℝ) =
      (-1 : ℝ) ^ n * 2 ^ (2 * n) * (n ! : ℝ) := by
    have hpoch : (ascPochhammer ℝ n).eval (2⁻¹ : ℝ) ≠ 0 :=
      ascPochhammer_pos n (2⁻¹ : ℝ) (by norm_num) |>.ne'
    rw [div_eq_iff hpoch, ← ascPochhammer_eval_half_mul_eq_factorial n]
    ring
  rw [← h1, h2, hconst]

/-- Odd-degree Hermite–Laguerre identity:
`H_{2n+1}(X) = (-1) ^ n * 2 ^ (2n+1) * n! * X * L_n^{(1/2)}(X ^ 2)`. -/
theorem physicistsHermite_two_mul_add_one_eq_genLaguerre (n : ℕ) :
    (physicistsHermite (2 * n + 1)).map (Int.castRingHom ℝ) =
      C ((-1 : ℝ) ^ n * 2 ^ (2 * n + 1) * (n ! : ℝ)) * X *
        (genLaguerre ℝ (2⁻¹) n).comp (X ^ 2) := by
  have hμ : ∀ k < n + 1, (0 : ℝ) + 2⁻¹ + (k : ℝ) ≠ 0 := fun k _ ↦ by positivity
  have h1 := genHermite_zero_param ℝ (2 * n + 1)
  have h2 := genHermite_two_mul_add_one_eq_genLaguerre ℝ (μ := (0 : ℝ)) hμ
  rw [zero_add] at h2
  have hconst : (-1 : ℝ) ^ n * ((2 * n + 1)! : ℝ) / (ascPochhammer ℝ (n + 1)).eval (2⁻¹ : ℝ) =
      (-1 : ℝ) ^ n * 2 ^ (2 * n + 1) * (n ! : ℝ) := by
    have hpoch : (ascPochhammer ℝ (n + 1)).eval (2⁻¹ : ℝ) ≠ 0 :=
      ascPochhammer_pos (n + 1) (2⁻¹ : ℝ) (by norm_num) |>.ne'
    rw [div_eq_iff hpoch, ascPochhammer_succ_eval, Nat.factorial_succ (2 * n), Nat.cast_mul]
    have hm := ascPochhammer_eval_half_mul_eq_factorial n
    calc (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) * ((2 * n)! : ℝ))
        = (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
            ((ascPochhammer ℝ n).eval (2⁻¹ : ℝ) * 2 ^ (2 * n) * (n ! : ℝ)) := by
            rw [hm]; push_cast; ring
      _ = (-1 : ℝ) ^ n * 2 ^ (2 * n + 1) * (n ! : ℝ) *
            ((ascPochhammer ℝ n).eval (2⁻¹ : ℝ) * (2⁻¹ + (n : ℝ))) := by ring
  rw [← h1, h2, hconst]

/-- The `k`-th smallest strictly positive zero of `physicistsHermiteR N` (`k : Fin (N / 2)`). -/
noncomputable def hermitePosZero (N : ℕ) (k : Fin (N / 2)) : ℝ :=
  hermiteZero N ⟨(N + 1) / 2 + k.val, by omega⟩

/-- Definitional expansion of `hermitePosZero`. -/
theorem hermitePosZero_def (N : ℕ) (k : Fin (N / 2)) :
    hermitePosZero N k = hermiteZero N ⟨(N + 1) / 2 + k.val, by omega⟩ :=
  rfl

/-- Every `hermitePosZero N k` is strictly positive. -/
theorem hermitePosZero_pos (N : ℕ) (k : Fin (N / 2)) : 0 < hermitePosZero N k := by
  rw [hermitePosZero_def]
  rcases Nat.even_or_odd N with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hlt : Fin.rev (⟨(n + n + 1) / 2 + k.val, by omega⟩ : Fin (n + n)) <
        ⟨(n + n + 1) / 2 + k.val, by omega⟩ := by
      change (Fin.rev _).val < _
      simp only [Fin.val_rev]
      omega
    have hmono := strictMono_hermiteZero (n + n) hlt
    rw [hermiteZero_rev] at hmono
    linarith
  · have hlt : (⟨n, by omega⟩ : Fin (2 * n + 1)) < ⟨(2 * n + 1 + 1) / 2 + k.val, by omega⟩ := by
      change n < (2 * n + 1 + 1) / 2 + k.val
      omega
    have hmono := strictMono_hermiteZero (2 * n + 1) hlt
    rw [hermiteZero_mid_odd] at hmono
    exact hmono

/-- The positive Hermite zeros `hermitePosZero N` are strictly increasing in `k : Fin (N / 2)`. -/
theorem strictMono_hermitePosZero (N : ℕ) : StrictMono (hermitePosZero N) := fun i j hij ↦ by
  rw [hermitePosZero_def, hermitePosZero_def]
  exact strictMono_hermiteZero N (by change (N + 1) / 2 + i.val < (N + 1) / 2 + j.val; omega)

/-- Every `hermitePosZero N k` is a root of `physicistsHermiteR N`. -/
theorem eval_hermitePosZero (N : ℕ) (k : Fin (N / 2)) :
    (physicistsHermiteR N).eval (hermitePosZero N k) = 0 := by
  rw [hermitePosZero_def]
  exact eval_hermiteZero N _

/-- Product of the smallest and largest positive zeros of `physicistsHermiteR N` when `2 ≤ N`
(and `0` for `N < 2`). -/
noncomputable def hermiteExtremeZeroProduct (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then
    hermitePosZero N ⟨0, by omega⟩ * hermitePosZero N ⟨N / 2 - 1, by omega⟩
  else 0

/-- Definitional expansion of `hermiteExtremeZeroProduct`. -/
theorem hermiteExtremeZeroProduct_def (N : ℕ) :
    hermiteExtremeZeroProduct N =
      if hN : 2 ≤ N then
        hermitePosZero N ⟨0, by omega⟩ * hermitePosZero N ⟨N / 2 - 1, by omega⟩
      else 0 :=
  rfl

/-- At `N = 0`, `hermiteExtremeZeroProduct 0 = 0`. -/
@[simp]
theorem hermiteExtremeZeroProduct_zero : hermiteExtremeZeroProduct 0 = 0 := by
  simp [hermiteExtremeZeroProduct_def]

/-- At `N = 1`, `hermiteExtremeZeroProduct 1 = 0`. -/
@[simp]
theorem hermiteExtremeZeroProduct_one : hermiteExtremeZeroProduct 1 = 0 := by
  simp [hermiteExtremeZeroProduct_def]

/-- For `2 ≤ N`, `hermiteExtremeZeroProduct N` equals the product of the smallest and largest
positive zeros of `physicistsHermiteR N`. -/
theorem hermiteExtremeZeroProduct_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    hermiteExtremeZeroProduct N =
      hermitePosZero N ⟨0, by omega⟩ * hermitePosZero N ⟨N / 2 - 1, by omega⟩ := by
  simp [hermiteExtremeZeroProduct_def, hN]

/-- For `2 ≤ N`, `hermiteExtremeZeroProduct N` is strictly positive. -/
theorem hermiteExtremeZeroProduct_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < hermiteExtremeZeroProduct N := by
  rw [hermiteExtremeZeroProduct_of_two_le hN]
  exact mul_pos (hermitePosZero_pos N _) (hermitePosZero_pos N _)

private lemma hermitePosZero_sq_eq_genLaguerreZero {N n : ℕ} (hN : N / 2 = n) {α : ℝ}
    (hα : -1 < α) (hroot : ∀ k : Fin n, (genLaguerre ℝ α n).eval
      (hermitePosZero N ⟨k.val, by omega⟩ ^ 2) = 0) (k : Fin n) :
    hermitePosZero N ⟨k.val, by omega⟩ ^ 2 = genLaguerreZero α n k := by
  let f : Fin n → ℝ := fun j ↦ hermitePosZero N ⟨j.val, by omega⟩ ^ 2
  have hf_mono : StrictMono f := fun i j hij ↦ by
    have hi_pos : 0 < hermitePosZero N ⟨i.val, by omega⟩ := hermitePosZero_pos N _
    have hj_pos : 0 < hermitePosZero N ⟨j.val, by omega⟩ := hermitePosZero_pos N _
    have hlt : hermitePosZero N ⟨i.val, by omega⟩ < hermitePosZero N ⟨j.val, by omega⟩ :=
      strictMono_hermitePosZero N (by change i.val < j.val; exact hij)
    exact (sq_lt_sq₀ hi_pos.le hj_pos.le).mpr hlt
  have hf_mem : ∀ j : Fin n, f j ∈ (genLaguerre ℝ α n).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (genLaguerre_ne_zero ℝ α n), IsRoot.def]
    exact hroot j
  have hcard := card_roots_toFinset_genLaguerre hα n
  have huniq := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  simpa only [genLaguerreZero_def, hcard, ↓reduceDIte, f] using congrFun huniq k

/-- Squared even-degree positive Hermite zeros equal generalized Laguerre zeros at `α = -1 / 2`. -/
theorem hermitePosZero_two_mul_sq (n : ℕ) (k : Fin n) :
    hermitePosZero (2 * n) ⟨k.val, by omega⟩ ^ 2 = genLaguerreZero (-2⁻¹) n k := by
  refine hermitePosZero_sq_eq_genLaguerreZero (N := 2 * n) (by omega) (by norm_num) ?_ k
  intro j
  have hbridge := congrArg (eval (hermitePosZero (2 * n) ⟨j.val, by omega⟩))
    (physicistsHermite_two_mul_eq_genLaguerre n)
  rw [← physicistsHermiteR_def, eval_hermitePosZero, eval_mul, eval_C, eval_comp, eval_pow,
    eval_X] at hbridge
  have hne : (-1 : ℝ) ^ n * 2 ^ (2 * n) * (n ! : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  exact (mul_eq_zero.mp hbridge.symm).resolve_left hne

/-- Squared odd-degree positive Hermite zeros equal generalized Laguerre zeros at `α = 1 / 2`. -/
theorem hermitePosZero_two_mul_add_one_sq (n : ℕ) (k : Fin n) :
    hermitePosZero (2 * n + 1) ⟨k.val, by omega⟩ ^ 2 = genLaguerreZero (2⁻¹) n k := by
  refine hermitePosZero_sq_eq_genLaguerreZero (N := 2 * n + 1) (by omega) (by norm_num) ?_ k
  intro j
  have hbridge := congrArg (eval (hermitePosZero (2 * n + 1) ⟨j.val, by omega⟩))
    (physicistsHermite_two_mul_add_one_eq_genLaguerre n)
  rw [← physicistsHermiteR_def, eval_hermitePosZero, eval_mul, eval_mul, eval_C, eval_X,
    eval_comp, eval_pow, eval_X] at hbridge
  have hcne : (-1 : ℝ) ^ n * 2 ^ (2 * n + 1) * (n ! : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hxpos : 0 < hermitePosZero (2 * n + 1) ⟨j.val, by omega⟩ := hermitePosZero_pos _ _
  exact (mul_eq_zero.mp hbridge.symm).resolve_left (mul_ne_zero hcne hxpos.ne')

/-- For `1 ≤ m`, the squared extreme positive Hermite zero product at degree `2m` equals
`laguerreExtremeZeroProduct (-2⁻¹) m`. -/
theorem hermiteExtremeZeroProduct_two_mul_sq {m : ℕ} (hm : 1 ≤ m) :
    hermiteExtremeZeroProduct (2 * m) ^ 2 = laguerreExtremeZeroProduct (-2⁻¹) m := by
  rw [hermiteExtremeZeroProduct_of_two_le (by omega), laguerreExtremeZeroProduct_of_pos _ hm,
    mul_pow, ← hermitePosZero_two_mul_sq m ⟨0, hm⟩,
    ← hermitePosZero_two_mul_sq m ⟨m - 1, Nat.sub_lt hm one_pos⟩]
  have hidx : (⟨2 * m / 2 - 1, by omega⟩ : Fin (2 * m / 2)) = ⟨m - 1, by omega⟩ := by
    ext; simp
  rw [hidx]

/-- For `1 ≤ m`, the squared extreme positive Hermite zero product at degree `2m + 1` equals
`laguerreExtremeZeroProduct (2⁻¹) m`. -/
theorem hermiteExtremeZeroProduct_two_mul_add_one_sq {m : ℕ} (hm : 1 ≤ m) :
    hermiteExtremeZeroProduct (2 * m + 1) ^ 2 = laguerreExtremeZeroProduct (2⁻¹) m := by
  rw [hermiteExtremeZeroProduct_of_two_le (by omega), laguerreExtremeZeroProduct_of_pos _ hm,
    mul_pow, ← hermitePosZero_two_mul_add_one_sq m ⟨0, hm⟩,
    ← hermitePosZero_two_mul_add_one_sq m ⟨m - 1, Nat.sub_lt hm one_pos⟩]
  have hidx : (⟨(2 * m + 1) / 2 - 1, by omega⟩ : Fin ((2 * m + 1) / 2)) = ⟨m - 1, by omega⟩ := by
    ext; simp; omega
  rw [hidx]

end Papers.arxiv_2609_08480
