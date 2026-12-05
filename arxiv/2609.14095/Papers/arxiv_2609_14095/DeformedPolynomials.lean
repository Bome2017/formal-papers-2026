module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Rigidity Property
   of the Deformed q-Exponential Function", arXiv:2609.14095, https://arxiv.org/abs/2609.14095.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Basic.Complex.Basic

import PaperLib.Analysis.QCalculus.QGauss

/-!
# $(u, v)$-Deformed Homogeneous Polynomials and Coefficient Constraints

This module develops the algebraic theory of the $(u, v)$-deformed homogeneous polynomials
$$R_n(x, y; u, v \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{\binom{n-k}{2}} v^{\binom{k}{2}}
  x^{n-k} y^k$$
and their specialization to the alternating coefficient polynomials
$$P_n(u, v; q) := R_n(1, -1; u, v \mid q)
  = \sum_{k=0}^n (-1)^k \binom{n}{k}_q u^{\binom{n-k}{2}} v^{\binom{k}{2}},$$
which govern the multiplicative inversion problem $e_q(z, u) e_q(-z, v) = 1$ in
Ronald Orozco López, *A Rigidity Property of the Deformed q-Exponential Function*
(`arXiv:2609.14095`).

Working characteristic-free over commutative semirings, commutative rings, and integral domains
before specializing to characteristic-zero fields, $\mathbb{R}$, and $\mathbb{C}$, we establish
the symmetry and homogeneity laws of $R_n$ and $P_n$, the vanishing of $P_n(1, q; q)$ and
$P_n(q, 1; q)$ for $n \ge 1$ via Cauchy's finite $q$-binomial theorem, the closed forms of $P_2$,
$P_3$, and $P_4(u, u; q)$, the affine-line and cubic-branch splitting of $P_2 = P_3 = 0$, the
odd-index diagonal vanishing $P_{2n+1}(u, u; q) = 0$, the exclusion of the symmetric branch
$u = v$ via $P_2(u, u; q) = P_4(u, u; q) = 0$, and the exact reduction of the nonsymmetric branch
$u \ne v$ to the classical Jackson pairs $(1, q)$ and $(q, 1)$.

## Main declarations

- `Papers.arxiv_2609_14095.deformedHomogPoly`, `Papers.arxiv_2609_14095.deformedHomogPoly_def`,
  `Papers.arxiv_2609_14095.deformedHomogPoly_zero`, `Papers.arxiv_2609_14095.deformedHomogPoly_one`,
  `deformedHomogPoly_swap`, `deformedHomogPoly_smul`,
  `Papers.arxiv_2609_14095.map_deformedHomogPoly`: $(u, v)$-deformed homogeneous polynomials
  $R_n(x, y; u, v \mid q)$ over commutative semirings, low-degree evaluations,
  $(x, u) \leftrightarrow (y, v)$ symmetry, homogeneity of degree $n$ in $(x, y)$, and
  ring-homomorphism compatibility.
- `Papers.arxiv_2609_14095.deformedCoeffPoly`, `Papers.arxiv_2609_14095.deformedCoeffPoly_def`,
  `deformedCoeffPoly_eq_sum`, `deformedCoeffPoly_zero`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_one`, `Papers.arxiv_2609_14095.map_deformedCoeffPoly`,
  `deformedCoeffPoly_swap`: alternating coefficient polynomials $P_n(u, v; q)$ over
  commutative rings and their signed parameter-swap law $P_n(v, u; q) = (-1)^n P_n(u, v; q)$.
- `Papers.arxiv_2609_14095.deformedCoeffPoly_one_self_of_pos`,
  `deformedCoeffPoly_self_one_of_pos`: vanishing of $P_n(1, q; q)$ and $P_n(q, 1; q)$
  for all $n \ge 1$ over any commutative ring.
- `deformedCoeffPoly_two`, `deformedCoeffPoly_three`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_three_expanded`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_two_and_three_eq_zero_iff`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_three_eq_zero_iff`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_two_and_three_eq_zero_iff_branches`,
  `Papers.arxiv_2609_14095.eq_or_quad_of_deformedCoeffPoly_two_three_eq_zero`,
  `deformedCoeffPoly_two_and_three_eq_zero_branches`: closed formulas for $P_2$ and $P_3$
  and decomposition of $P_2 = P_3 = 0$ into the symmetric and quadratic branches.
- `Papers.arxiv_2609_14095.deformedCoeffPoly_odd_diag`: odd-index diagonal vanishing
  $P_{2n+1}(u, u; q) = 0$ over any commutative ring.
- `deformedCoeffPoly_four_diag`, `deformedCoeffPoly_four_midpoint`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_pos`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_ne_claimed_of_pos`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_half_witness`,
  `Papers.arxiv_2609_14095.not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero_of_ne`,
  `Papers.arxiv_2609_14095.not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero`,
  `not_exists_real_deformedCoeffPoly_two_and_four_diag_eq_zero`: diagonal quartic
  evaluation $P_4((1 + q)/2, (1 + q)/2; q) = (1 + q)^2 (1 - q)^4 / 32$, discrepancy witnesses for
  the intermediate formula in the source proof, and inconsistency of $P_2(u, u; q) = P_4(u, u; q)
  = 0$ for $0 < q < 1$ (and over any characteristic-zero field for $q \notin \{-1, 1\}$).
- `Papers.arxiv_2609_14095.eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero`,
  `eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero_complex`: nonsymmetric-branch
  classification $(u, v) \in \{(1, q), (q, 1)\}$ when $P_2(u, v; q) = P_3(u, v; q) = 0$ and
  $u \ne v$.

## Source correspondence

All references point to `main.tex`:
- Section 3.1, Eq. (2) (line 143): `Papers.arxiv_2609_14095.deformedHomogPoly`,
  `Papers.arxiv_2609_14095.deformedHomogPoly_def`, `Papers.arxiv_2609_14095.deformedHomogPoly_zero`,
  `Papers.arxiv_2609_14095.deformedHomogPoly_one`, `Papers.arxiv_2609_14095.deformedHomogPoly_swap`,
  `Papers.arxiv_2609_14095.deformedHomogPoly_smul`, `Papers.arxiv_2609_14095.map_deformedHomogPoly`.
- Section 3.2, Eqs. (4)–(5) (lines 157–162):
  `Papers.arxiv_2609_14095.deformedCoeffPoly`, `Papers.arxiv_2609_14095.deformedCoeffPoly_def`,
  `deformedCoeffPoly_eq_sum`, `deformedCoeffPoly_zero`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_one`, `Papers.arxiv_2609_14095.map_deformedCoeffPoly`,
  `deformedCoeffPoly_swap`, `deformedCoeffPoly_one_self_of_pos`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_self_one_of_pos`.
- Section 3.4, Proposition 2 (line 183): `Papers.arxiv_2609_14095.deformedCoeffPoly_two`.
- Section 3.4, Proposition 3 (lines 187–194): `Papers.arxiv_2609_14095.deformedCoeffPoly_three`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_three_expanded`.
- Section 3.4, Lemma 1 (lines 199–222):
  `Papers.arxiv_2609_14095.deformedCoeffPoly_two_and_three_eq_zero_iff`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_three_eq_zero_iff`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_two_and_three_eq_zero_iff_branches`,
  `Papers.arxiv_2609_14095.eq_or_quad_of_deformedCoeffPoly_two_three_eq_zero`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_two_and_three_eq_zero_branches`.
- Section 4.1, Proposition 4 (lines 231–252):
  `Papers.arxiv_2609_14095.deformedCoeffPoly_odd_diag`.
- Section 4.1, Lemma 2 (lines 263–281):
  `deformedCoeffPoly_four_diag`, `deformedCoeffPoly_four_midpoint`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_pos`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_ne_claimed_of_pos`,
  `Papers.arxiv_2609_14095.deformedCoeffPoly_four_midpoint_half_witness`,
  `Papers.arxiv_2609_14095.not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero_of_ne`,
  `Papers.arxiv_2609_14095.not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero`,
  `Papers.arxiv_2609_14095.not_exists_real_deformedCoeffPoly_two_and_four_diag_eq_zero`.
- Section 4.2, Lemma 3 (lines 288–313):
  `Papers.arxiv_2609_14095.eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero`,
  `Papers.arxiv_2609_14095.eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero_complex`.
-/

@[expose] public section

namespace Papers.arxiv_2609_14095

open QCalculus

/-! ### $(u, v)$-deformed homogeneous polynomials -/

section DeformedHomogPoly

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The $(u, v)$-deformed homogeneous polynomial
$R_n(x, y; u, v \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{\binom{n-k}{2}} v^{\binom{k}{2}}
x^{n-k} y^k$ over a commutative semiring `R`. -/
def deformedHomogPoly (x y u v q : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * u ^ (n - k).choose 2 * v ^ k.choose 2 * x ^ (n - k) * y ^ k

/-- Explicit finite-sum expansion of `Papers.arxiv_2609_14095.deformedHomogPoly`. -/
theorem deformedHomogPoly_def (x y u v q : R) (n : ℕ) :
    deformedHomogPoly x y u v q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ (n - k).choose 2 * v ^ k.choose 2 * x ^ (n - k) * y ^ k :=
  rfl

/-- At degree $n = 0$, $R_0(x, y; u, v \mid q) = 1$ in any commutative semiring `R`. -/
@[simp, grind =]
theorem deformedHomogPoly_zero (x y u v q : R) :
    deformedHomogPoly x y u v q 0 = 1 := by
  simp [deformedHomogPoly_def]

/-- At degree $n = 1$, $R_1(x, y; u, v \mid q) = x + y$ in any commutative semiring `R`. -/
@[simp, grind =]
theorem deformedHomogPoly_one (x y u v q : R) :
    deformedHomogPoly x y u v q 1 = x + y := by
  rw [deformedHomogPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Simultaneous transposition of $(x, y)$ and $(u, v)$ leaves $R_n(x, y; u, v \mid q)$ invariant:
$R_n(y, x; v, u \mid q) = R_n(x, y; u, v \mid q)$ in any commutative semiring `R`. -/
theorem deformedHomogPoly_swap (x y u v q : R) (n : ℕ) :
    deformedHomogPoly y x v u q n = deformedHomogPoly x y u v q n := by
  rw [deformedHomogPoly_def, deformedHomogPoly_def, ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, QAnalogue.qBinom_sub_self q hle]
  ring

/-- Homogeneity of degree $n$ in $(x, y)$:
$R_n(c x, c y; u, v \mid q) = c^n R_n(x, y; u, v \mid q)$ in any commutative semiring `R`. -/
theorem deformedHomogPoly_smul (c x y u v q : R) (n : ℕ) :
    deformedHomogPoly (c * x) (c * y) u v q n = c ^ n * deformedHomogPoly x y u v q n := by
  rw [deformedHomogPoly_def, deformedHomogPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : c ^ (n - k) * c ^ k = c ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc
    QAnalogue.qBinom q n k * u ^ (n - k).choose 2 * v ^ k.choose 2 *
        (c * x) ^ (n - k) * (c * y) ^ k
      = (c ^ (n - k) * c ^ k) *
          (QAnalogue.qBinom q n k * u ^ (n - k).choose 2 *
            v ^ k.choose 2 * x ^ (n - k) * y ^ k) := by
        rw [mul_pow, mul_pow]
        ring
    _ = c ^ n *
          (QAnalogue.qBinom q n k * u ^ (n - k).choose 2 *
            v ^ k.choose 2 * x ^ (n - k) * y ^ k) := by
        rw [hpow]

/-- Every ring homomorphism between commutative semirings preserves
`Papers.arxiv_2609_14095.deformedHomogPoly`. -/
theorem map_deformedHomogPoly (f : R →+* S) (x y u v q : R) (n : ℕ) :
    f (deformedHomogPoly x y u v q n) =
      deformedHomogPoly (f x) (f y) (f u) (f v) (f q) n := by
  simp [deformedHomogPoly_def, QAnalogue.map_qBinom]

end DeformedHomogPoly

/-! ### Alternating coefficient polynomials $P_n(u, v; q)$ -/

section DeformedCoeffPoly

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The alternating coefficient polynomial $P_n(u, v; q) := R_n(1, -1; u, v \mid q)$ over a
commutative ring `R`. -/
def deformedCoeffPoly (u v q : R) (n : ℕ) : R :=
  deformedHomogPoly 1 (-1) u v q n

/-- Defining specialization $P_n(u, v; q) = R_n(1, -1; u, v \mid q)$ of
`Papers.arxiv_2609_14095.deformedCoeffPoly`. -/
theorem deformedCoeffPoly_def (u v q : R) (n : ℕ) :
    deformedCoeffPoly u v q n = deformedHomogPoly 1 (-1) u v q n :=
  rfl

/-- Explicit alternating Gaussian $q$-binomial sum expansion
$P_n(u, v; q) = \sum_{k=0}^n (-1)^k \binom{n}{k}_q u^{\binom{n-k}{2}} v^{\binom{k}{2}}$ in any
commutative ring `R`. -/
theorem deformedCoeffPoly_eq_sum (u v q : R) (n : ℕ) :
    deformedCoeffPoly u v q n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * QAnalogue.qBinom q n k * u ^ (n - k).choose 2 * v ^ k.choose 2 := by
  rw [deformedCoeffPoly_def, deformedHomogPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow]
  ring

/-- Constant-term evaluation $P_0(u, v; q) = 1$ in any commutative ring `R`. -/
@[simp, grind =]
theorem deformedCoeffPoly_zero (u v q : R) :
    deformedCoeffPoly u v q 0 = 1 := by
  simp [deformedCoeffPoly_def]

/-- Linear-term vanishing $P_1(u, v; q) = 0$ in any commutative ring `R`. -/
@[simp, grind =]
theorem deformedCoeffPoly_one (u v q : R) :
    deformedCoeffPoly u v q 1 = 0 := by
  simp [deformedCoeffPoly_def]

/-- Every ring homomorphism between commutative rings preserves
`Papers.arxiv_2609_14095.deformedCoeffPoly`. -/
theorem map_deformedCoeffPoly (f : R →+* S) (u v q : R) (n : ℕ) :
    f (deformedCoeffPoly u v q n) = deformedCoeffPoly (f u) (f v) (f q) n := by
  simp [deformedCoeffPoly_def, map_deformedHomogPoly]

/-- Parameter-transposition parity law $P_n(v, u; q) = (-1)^n P_n(u, v; q)$ in any commutative
ring `R`. -/
theorem deformedCoeffPoly_swap (u v q : R) (n : ℕ) :
    deformedCoeffPoly v u q n = (-1 : R) ^ n * deformedCoeffPoly u v q n := by
  rw [deformedCoeffPoly_def, deformedCoeffPoly_def, ← deformedHomogPoly_swap,
    ← deformedHomogPoly_smul (-1 : R) 1 (-1) u v q n]
  congr 1 <;> ring

private lemma deformedCoeffPoly_one_self_eq_qPochhammer (q : R) (n : ℕ) :
    deformedCoeffPoly 1 q q n = TauCeti.qPochhammer 1 q n := by
  rw [deformedCoeffPoly_eq_sum, qPochhammer_eq_sum_qBinom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_pow]
  ring

/-- At the classical Jackson pair $(u, v) = (1, q)$, every positive-index coefficient polynomial
$P_n(1, q; q)$ vanishes in any commutative ring `R`. -/
theorem deformedCoeffPoly_one_self_of_pos (q : R) {n : ℕ} (hn : 1 ≤ n) :
    deformedCoeffPoly 1 q q n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [deformedCoeffPoly_one_self_eq_qPochhammer, TauCeti.qPochhammer_one_left_succ]

/-- At the transposed Jackson pair $(u, v) = (q, 1)$, every positive-index coefficient polynomial
$P_n(q, 1; q)$ vanishes in any commutative ring `R`. -/
theorem deformedCoeffPoly_self_one_of_pos (q : R) {n : ℕ} (hn : 1 ≤ n) :
    deformedCoeffPoly q 1 q n = 0 := by
  rw [deformedCoeffPoly_swap 1 q q n, deformedCoeffPoly_one_self_of_pos q hn, mul_zero]

/-! ### Low-degree evaluations and geometry of the first constraints -/

/-- Closed formula $P_2(u, v; q) = u + v - (1 + q)$ in any commutative ring `R`. -/
theorem deformedCoeffPoly_two (u v q : R) :
    deformedCoeffPoly u v q 2 = u + v - (1 + q) := by
  rw [deformedCoeffPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1choose : (1 : ℕ).choose 2 = 0 := rfl
  simp only [Nat.sub_zero, Nat.reduceSub, h1choose, Nat.choose_self, Nat.choose_zero_succ,
    pow_zero, pow_one, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right,
    QAnalogue.qBinom_self]
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  ring

/-- Expanded cubic formula
$P_3(u, v; q) = u^3 - (1 + q + q^2) u + (1 + q + q^2) v - v^3$ in any commutative ring `R`. -/
theorem deformedCoeffPoly_three_expanded (u v q : R) :
    deformedCoeffPoly u v q 3 =
      u ^ 3 - (1 + q + q ^ 2) * u + (1 + q + q ^ 2) * v - v ^ 3 := by
  rw [deformedCoeffPoly_eq_sum]
  iterate 3 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one]
  have h32 : QAnalogue.qBinom q 3 2 = QAnalogue.qBinom q 3 1 :=
    QAnalogue.qBinom_sub_self q (by omega : 1 ≤ 3)
  have h3choose : (3 : ℕ).choose 2 = 3 := rfl
  have h1choose : (1 : ℕ).choose 2 = 0 := rfl
  simp only [Nat.sub_zero, Nat.reduceSub, h3choose, h1choose, Nat.choose_self,
    Nat.choose_zero_succ, pow_zero, pow_one, h32, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_one_right, QAnalogue.qBinom_self]
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  ring

/-- Factored cubic formula
$P_3(u, v; q) = (u - v)(u^2 + u v + v^2 - (1 + q + q^2))$ in any commutative ring `R`. -/
theorem deformedCoeffPoly_three (u v q : R) :
    deformedCoeffPoly u v q 3 = (u - v) * (u ^ 2 + u * v + v ^ 2 - (1 + q + q ^ 2)) := by
  rw [deformedCoeffPoly_three_expanded]
  ring

/-- Over any commutative ring `R`, the simultaneous constraints $P_2(u, v; q) = 0$ and
$P_3(u, v; q) = 0$ cut out the intersection of the affine line $u + v = 1 + q$ with the cubic locus
$(u - v)(u^2 + u v + v^2 - (1 + q + q^2)) = 0$. -/
theorem deformedCoeffPoly_two_and_three_eq_zero_iff (u v q : R) :
    deformedCoeffPoly u v q 2 = 0 ∧ deformedCoeffPoly u v q 3 = 0 ↔
      u + v = 1 + q ∧ (u - v) * (u ^ 2 + u * v + v ^ 2 - (1 + q + q ^ 2)) = 0 := by
  rw [deformedCoeffPoly_two, deformedCoeffPoly_three, sub_eq_zero]

/-! ### Odd-index diagonal vanishing and diagonal quartic evaluation -/

private lemma neg_one_pow_odd_sub {n k : ℕ} (hk : k ≤ 2 * n + 1) :
    (-1 : R) ^ (2 * n + 1 - k) = -((-1 : R) ^ k) := by
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (2 * n + 1 - k)
      = (-1 : R) ^ (2 * n + 1 - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ (2 * n + 1 - k) * (-1 : R) ^ k) * (-1 : R) ^ k := by ring
    _ = (-1 : R) ^ (2 * n + 1) * (-1 : R) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    _ = -((-1 : R) ^ k) := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

/-- Along the symmetric diagonal $u = v$, every odd-index coefficient polynomial
$P_{2n+1}(u, u; q)$ vanishes in any commutative ring `R`. -/
theorem deformedCoeffPoly_odd_diag (u q : R) (n : ℕ) :
    deformedCoeffPoly u u q (2 * n + 1) = 0 := by
  rw [deformedCoeffPoly_eq_sum]
  have hpair :
      (∑ k ∈ Finset.range (2 * n + 2),
          (-1 : R) ^ k * QAnalogue.qBinom q (2 * n + 1) k *
            u ^ (2 * n + 1 - k).choose 2 * u ^ k.choose 2) =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ k * QAnalogue.qBinom q (2 * n + 1) k *
              u ^ (2 * n + 1 - k).choose 2 * u ^ k.choose 2 +
            (-1 : R) ^ (2 * n + 1 - k) * QAnalogue.qBinom q (2 * n + 1) (2 * n + 1 - k) *
              u ^ (2 * n + 1 - (2 * n + 1 - k)).choose 2 * u ^ (2 * n + 1 - k).choose 2) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show n + 1 + (n + 1 - 1 - k) = 2 * n + 1 - k by omega]
  rw [hpair]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k ≤ 2 * n + 1 := by
    have := Finset.mem_range.mp hk
    omega
  have hsub : 2 * n + 1 - (2 * n + 1 - k) = k := by omega
  rw [hsub, QAnalogue.qBinom_sub_self q hk', neg_one_pow_odd_sub hk']
  ring

/-- Along the symmetric diagonal $u = v$, the fourth coefficient polynomial evaluates to
$P_4(u, u; q) = 2 u^6 - 2(1 + q + q^2 + q^3) u^3 + (1 + q + 2 q^2 + q^3 + q^4) u^2$ in any
commutative ring `R`. -/
theorem deformedCoeffPoly_four_diag (u q : R) :
    deformedCoeffPoly u u q 4 =
      2 * u ^ 6 - 2 * (1 + q + q ^ 2 + q ^ 3) * u ^ 3 +
        (1 + q + 2 * q ^ 2 + q ^ 3 + q ^ 4) * u ^ 2 := by
  rw [deformedCoeffPoly_eq_sum]
  iterate 4 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one]
  have h43 : QAnalogue.qBinom q 4 3 = QAnalogue.qBinom q 4 1 :=
    QAnalogue.qBinom_sub_self q (by omega : 1 ≤ 4)
  have h42 : QAnalogue.qBinom q 4 2 = q ^ 2 * QAnalogue.qBinom q 3 2 + QAnalogue.qBinom q 3 1 :=
    QAnalogue.qBinom_succ_succ q 3 1
  have h32 : QAnalogue.qBinom q 3 2 = QAnalogue.qBinom q 3 1 :=
    QAnalogue.qBinom_sub_self q (by omega : 1 ≤ 3)
  have h4choose : (4 : ℕ).choose 2 = 6 := rfl
  have h3choose : (3 : ℕ).choose 2 = 3 := rfl
  have h1choose : (1 : ℕ).choose 2 = 0 := rfl
  simp only [Nat.sub_zero, Nat.reduceSub, h4choose, h3choose, h1choose, Nat.choose_self,
    Nat.choose_zero_succ, pow_zero, pow_one, h43, h42, h32, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_one_right, QAnalogue.qBinom_self]
  rw [QAnalogue.qInt_succ q 3, QAnalogue.qInt_succ q 2, QAnalogue.qInt_succ q 1,
    QAnalogue.qInt_one_right, pow_one]
  ring

end DeformedCoeffPoly

/-! ### Branch splitting and nonsymmetric Jackson classification over integral domains -/

section DomainBranches

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, $P_3(u, v; q) = 0$ if and only if $u = v$ or
$u^2 + u v + v^2 = 1 + q + q^2$. -/
theorem deformedCoeffPoly_three_eq_zero_iff (u v q : R) :
    deformedCoeffPoly u v q 3 = 0 ↔ u = v ∨ u ^ 2 + u * v + v ^ 2 = 1 + q + q ^ 2 := by
  rw [deformedCoeffPoly_three, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Over an integral domain `R`, $P_2(u, v; q) = 0$ and $P_3(u, v; q) = 0$ hold simultaneously if
and only if $u + v = 1 + q$ and either $u = v$ or $u^2 + u v + v^2 = 1 + q + q^2$. -/
theorem deformedCoeffPoly_two_and_three_eq_zero_iff_branches (u v q : R) :
    deformedCoeffPoly u v q 2 = 0 ∧ deformedCoeffPoly u v q 3 = 0 ↔
      u + v = 1 + q ∧ (u = v ∨ u ^ 2 + u * v + v ^ 2 = 1 + q + q ^ 2) := by
  rw [deformedCoeffPoly_two_and_three_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Over an integral domain `R`, every common solution of $P_2(u, v; q) = 0$ and
$P_3(u, v; q) = 0$ lies on the symmetric branch $u = v$ or on the quadratic branch
$u^2 + u v + v^2 = 1 + q + q^2$. -/
theorem eq_or_quad_of_deformedCoeffPoly_two_three_eq_zero {u v q : R}
    (h2 : deformedCoeffPoly u v q 2 = 0) (h3 : deformedCoeffPoly u v q 3 = 0) :
    u = v ∨ u ^ 2 + u * v + v ^ 2 = 1 + q + q ^ 2 :=
  ((deformedCoeffPoly_two_and_three_eq_zero_iff_branches u v q).mp ⟨h2, h3⟩).2

/-- Over an integral domain `R`, every nonsymmetric ($u \ne v$) solution of $P_2(u, v; q) = 0$ and
$P_3(u, v; q) = 0$ is one of the two classical Jackson pairs $(1, q)$ or $(q, 1)$. -/
theorem eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero {u v q : R}
    (h2 : deformedCoeffPoly u v q 2 = 0) (h3 : deformedCoeffPoly u v q 3 = 0) (huv : u ≠ v) :
    (u, v) = (1, q) ∨ (u, v) = (q, 1) := by
  obtain ⟨hsum, hbranch⟩ := (deformedCoeffPoly_two_and_three_eq_zero_iff_branches u v q).mp ⟨h2, h3⟩
  have hquad : u ^ 2 + u * v + v ^ 2 = 1 + q + q ^ 2 := hbranch.resolve_left huv
  have hprod : (u - 1) * (u - q) = 0 := by
    calc
      (u - 1) * (u - q)
        = (u ^ 2 + u * v + v ^ 2 - (1 + q + q ^ 2)) - (u + v - (1 + q)) * (v + 1 + q) := by ring
      _ = 0 := by rw [hquad, hsum]; ring
  rcases mul_eq_zero.mp hprod with hu1 | huq
  · have hu : u = 1 := sub_eq_zero.mp hu1
    have hv : v = q := by
      calc
        v = (u + v) - u := by ring
        _ = (1 + q) - 1 := by rw [hsum, hu]
        _ = q := by ring
    exact Or.inl (Prod.ext hu hv)
  · have hu : u = q := sub_eq_zero.mp huq
    have hv : v = 1 := by
      calc
        v = (u + v) - u := by ring
        _ = (1 + q) - q := by rw [hsum, hu]
        _ = 1 := by ring
    exact Or.inr (Prod.ext hu hv)

end DomainBranches

/-! ### Exclusion of the symmetric branch and complex/real specializations -/

section SymmetricExclusionAndComplex

/-- Over any field `K` of characteristic zero, evaluating $P_4(u, u; q)$ at the unique root
$u = (1 + q) / 2$ of $P_2(u, u; q) = 0$ yields $(1 + q)^2 (1 - q)^4 / 32$. -/
theorem deformedCoeffPoly_four_midpoint {K : Type*} [Field K] [CharZero K] (q : K) :
    deformedCoeffPoly ((1 + q) / 2) ((1 + q) / 2) q 4 = (1 + q) ^ 2 * (1 - q) ^ 4 / 32 := by
  rw [deformedCoeffPoly_four_diag]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h32 : (32 : K) ≠ 0 := by norm_num
  field_simp [h2, h32]
  ring

/-- Over any field `K` of characteristic zero, the diagonal system $P_2(u, u; q) = 0$ and
$P_4(u, u; q) = 0$ has no solution whenever $q \ne 1$ and $q \ne -1$. -/
theorem not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero_of_ne
    {K : Type*} [Field K] [CharZero K] {q : K} (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1) :
    ¬ ∃ u : K, deformedCoeffPoly u u q 2 = 0 ∧ deformedCoeffPoly u u q 4 = 0 := by
  rintro ⟨u, h2, h4⟩
  rw [deformedCoeffPoly_two, sub_eq_zero] at h2
  have htwo : (2 : K) ≠ 0 := by norm_num
  have hu : u = (1 + q) / 2 := by
    apply mul_right_cancel₀ htwo
    calc
      u * 2 = u + u := by ring
      _ = 1 + q := h2
      _ = (1 + q) / 2 * 2 := (div_mul_cancel₀ (1 + q) htwo).symm
  rw [hu, deformedCoeffPoly_four_midpoint] at h4
  have hadd : 1 + q ≠ 0 := fun h ↦ hq_neg1 (eq_neg_of_add_eq_zero_right h)
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h32 : (32 : K) ≠ 0 := by norm_num
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hadd) (pow_ne_zero 4 hsub)) h32 h4

/-- For $0 < q < 1$ in $\mathbb{R}$, the midpoint evaluation
$P_4((1 + q)/2, (1 + q)/2; q) = (1 + q)^2 (1 - q)^4 / 32$ is strictly positive. -/
theorem deformedCoeffPoly_four_midpoint_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < deformedCoeffPoly ((1 + q) / 2) ((1 + q) / 2) q 4 := by
  rw [deformedCoeffPoly_four_midpoint]
  have hadd : 0 < 1 + q := by linarith
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  positivity

/-- For every $q \in (0, 1)$, the true midpoint value $P_4((1 + q)/2, (1 + q)/2; q)$ differs from
$\frac{(1 + q)^2}{32}(5 + 4q + 14q^2 + 4q^3 + 5q^4)$. -/
theorem deformedCoeffPoly_four_midpoint_ne_claimed_of_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    deformedCoeffPoly ((1 + q) / 2) ((1 + q) / 2) q 4 ≠
      (1 + q) ^ 2 / 32 * (5 + 4 * q + 14 * q ^ 2 + 4 * q ^ 3 + 5 * q ^ 4) := by
  rw [deformedCoeffPoly_four_midpoint]
  have hsub_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hsub_lt : 1 - q < 1 := by linarith
  have hpow_lt : (1 - q) ^ 4 < 1 := pow_lt_one₀ hsub_nonneg hsub_lt (by omega)
  have hclaimed_gt : 1 < 5 + 4 * q + 14 * q ^ 2 + 4 * q ^ 3 + 5 * q ^ 4 := by
    have hpos : 0 < 4 * q + 14 * q ^ 2 + 4 * q ^ 3 + 5 * q ^ 4 := by positivity
    linarith
  have hfac_pos : 0 < (1 + q) ^ 2 / 32 := by positivity
  have hlt :
      (1 + q) ^ 2 * (1 - q) ^ 4 / 32 <
        (1 + q) ^ 2 / 32 * (5 + 4 * q + 14 * q ^ 2 + 4 * q ^ 3 + 5 * q ^ 4) := by
    calc
      (1 + q) ^ 2 * (1 - q) ^ 4 / 32
        = (1 + q) ^ 2 / 32 * (1 - q) ^ 4 := by ring
      _ < (1 + q) ^ 2 / 32 * (5 + 4 * q + 14 * q ^ 2 + 4 * q ^ 3 + 5 * q ^ 4) :=
        mul_lt_mul_of_pos_left (hpow_lt.trans hclaimed_gt) hfac_pos
  exact hlt.ne

/-- Concrete evaluation at $q = 1 / 2 \in (0, 1)$ comparing
$P_4(3 / 4, 3 / 4; 1 / 2) = 9 / 2048$ against
$\frac{(1 + 1/2)^2}{32}(5 + 4(1/2) + 14(1/2)^2 + 4(1/2)^3 + 5(1/2)^4) = 1629 / 2048$. -/
theorem deformedCoeffPoly_four_midpoint_half_witness :
    deformedCoeffPoly ((1 + (1 / 2 : ℝ)) / 2) ((1 + (1 / 2 : ℝ)) / 2) (1 / 2) 4 = 9 / 2048 ∧
      (1 + (1 / 2 : ℝ)) ^ 2 / 32 *
        (5 + 4 * (1 / 2 : ℝ) + 14 * (1 / 2 : ℝ) ^ 2 + 4 * (1 / 2 : ℝ) ^ 3 +
          5 * (1 / 2 : ℝ) ^ 4) = 1629 / 2048 := by
  rw [deformedCoeffPoly_four_midpoint]
  norm_num

/-- For $0 < q < 1$, the complex symmetric system $P_2(u, u; q) = 0$ and $P_4(u, u; q) = 0$ has no
solution $u \in \mathbb{C}$. -/
theorem not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    ¬ ∃ u : ℂ, deformedCoeffPoly u u (q : ℂ) 2 = 0 ∧ deformedCoeffPoly u u (q : ℂ) 4 = 0 := by
  have hq1' : (q : ℂ) ≠ 1 := by exact_mod_cast hq1.ne
  have hq_neg1' : (q : ℂ) ≠ -1 := by exact_mod_cast (by linarith : q ≠ -1)
  exact not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero_of_ne hq1' hq_neg1'

/-- For $0 < q < 1$, the real symmetric system $P_2(u, u; q) = 0$ and $P_4(u, u; q) = 0$ has no
solution $u \in \mathbb{R}$. -/
theorem not_exists_real_deformedCoeffPoly_two_and_four_diag_eq_zero {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    ¬ ∃ u : ℝ, deformedCoeffPoly u u q 2 = 0 ∧ deformedCoeffPoly u u q 4 = 0 :=
  not_exists_deformedCoeffPoly_two_and_four_diag_eq_zero_of_ne hq1.ne (by linarith)

/-- For complex parameters $u, v \in \mathbb{C}$ and real base $q \in \mathbb{R}$, the constraints
$P_2(u, v; q) = 0$ and $P_3(u, v; q) = 0$ hold simultaneously if and only if $u + v = 1 + q$ and
either $u = v$ or $u^2 + u v + v^2 = 1 + q + q^2$. -/
theorem deformedCoeffPoly_two_and_three_eq_zero_branches (u v : ℂ) (q : ℝ) :
    deformedCoeffPoly u v (q : ℂ) 2 = 0 ∧ deformedCoeffPoly u v (q : ℂ) 3 = 0 ↔
      u + v = 1 + (q : ℂ) ∧ (u = v ∨ u ^ 2 + u * v + v ^ 2 = 1 + (q : ℂ) + (q : ℂ) ^ 2) :=
  deformedCoeffPoly_two_and_three_eq_zero_iff_branches u v (q : ℂ)

/-- For complex parameters $u, v \in \mathbb{C}$ with $u \ne v$ and real base $q \in \mathbb{R}$,
the constraints $P_2(u, v; q) = 0$ and $P_3(u, v; q) = 0$ force $(u, v) = (1, q)$ or
$(u, v) = (q, 1)$. -/
theorem eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero_complex {q : ℝ} {u v : ℂ}
    (h2 : deformedCoeffPoly u v (q : ℂ) 2 = 0) (h3 : deformedCoeffPoly u v (q : ℂ) 3 = 0)
    (huv : u ≠ v) :
    (u, v) = (1, (q : ℂ)) ∨ (u, v) = ((q : ℂ), 1) :=
  eq_jackson_pair_of_deformedCoeffPoly_two_three_eq_zero h2 h3 huv

end SymmetricExclusionAndComplex

end Papers.arxiv_2609_14095
