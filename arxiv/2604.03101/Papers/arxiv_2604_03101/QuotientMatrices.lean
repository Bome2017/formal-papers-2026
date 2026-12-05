module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "Spectral Properties of
   Zero-Divisor Graphs of Truncated Polynomial Rings", arXiv:2604.03101,
   https://arxiv.org/abs/2604.03101v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings",
arXiv:2604.03101 (v1), https://arxiv.org/abs/2604.03101v1.
Original paper copyright (c) 2026 Bilal Ahmad Rather, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2604_03101/README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import Papers.arxiv_2604_03101.TruncatedPolyRing

/-!
# Equitable Quotient Matrices and Laplacian Quotient Spectra for Truncated Polynomial Rings

This module develops the unified `(c - 1) × (c - 1)` equitable quotient matrices and explicit
Laplacian quotient eigenpairs for the zero-divisor graph $\Gamma(R)$ of the truncated polynomial
ring $R = \mathbb{Z}_p[X] / \langle X^c \rangle$ (`TruncatedPoly p c`) simultaneously for both
even ($c = 2b$, $c - 1 = 2b - 1$, $\lfloor c / 2 \rfloor = b$) and odd ($c = 2b + 1$,
$c - 1 = 2b$, $\lfloor c / 2 \rfloor = b$) exponents $c \ge 2$:

1. **Stratum parameters and quotient matrices**
   (`namespace Papers.arxiv_2604_03101.TruncatedPoly`):
   stratum cardinalities $n_{i+1}$ (`stratumSize`) with geometric interval and tail sums, stratum
   degrees $d_{i+1}$ (`stratumDeg`), zero-sum block $A_\alpha$-eigenvalues $\lambda_{i+1}(\alpha)$
   (`zeroSumConvexAdjEig`), diagonal degree quotient matrix $D^\ast$ (`degQuotientMatrix`),
   adjacency quotient matrix $Q$ (`adjQuotientMatrix`, identified with
   `Matrix.blockEquitableQuotient`), convex $A_\alpha$ quotient matrix
   $B(\alpha) = \alpha D^\ast + (1 - \alpha) Q$ (`convexAdjQuotientMatrix`), signless Laplacian
   quotient matrix $D^\ast + Q$ (`signlessLapQuotientMatrix`), and Laplacian quotient matrix
   $\overline{L} = D^\ast - Q$ (`lapQuotientMatrix`).
2. **Explicit Laplacian quotient eigenvectors and characteristic polynomial**:
   the all-ones kernel vector $\overline{L}\mathbf{1} = 0$, the explicit lower eigenvectors
   $v^{(k)}$ ($1 \le k < c / 2$) and upper eigenvectors $w^{(k)}$ ($c / 2 < k \le c - 1$) with
   eigenvalue $p^k - 1$, and the closed-form factorization of `(lapQuotientMatrix p c).charpoly` and
   its multiset of roots.
3. **Worked quotient matrix examples**:
   explicit entrywise evaluations of the $5 \times 5$ quotient matrices at $(p, c) = (2, 6)$ and the
   $4 \times 4$ quotient matrices at $(p, c) = (2, 5)$.

## Main declarations

* **Stratum parameters and quotient matrices**
  (`namespace Papers.arxiv_2604_03101.TruncatedPoly`):
  `TruncatedPoly.stratumSize`, `TruncatedPoly.stratumSize_def`,
  `TruncatedPoly.stratumSize_eq_card_minDegStratum`, `TruncatedPoly.one_le_stratumSize`,
  `TruncatedPoly.sum_stratumSize_Icc`, `TruncatedPoly.sum_stratumSize_tail`,
  `TruncatedPoly.stratumDeg`, `TruncatedPoly.stratumDeg_def`,
  `TruncatedPoly.stratumDeg_of_lt`, `TruncatedPoly.stratumDeg_of_le`,
  `TruncatedPoly.degree_eq_stratumDeg`, `TruncatedPoly.cast_stratumDeg`,
  `TruncatedPoly.zeroSumConvexAdjEig`, `TruncatedPoly.zeroSumConvexAdjEig_def`,
  `TruncatedPoly.zeroSumConvexAdjEig_zero`,
  `TruncatedPoly.two_mul_zeroSumConvexAdjEig_half`,
  `TruncatedPoly.sub_zeroSumConvexAdjEig_div`,
  `TruncatedPoly.zeroSumConvexAdjEig_eq_mul_stratumDeg_sub`,
  `TruncatedPoly.degQuotientMatrix`, `TruncatedPoly.degQuotientMatrix_def`,
  `TruncatedPoly.degQuotientMatrix_apply`, `TruncatedPoly.adjQuotientMatrix`,
  `TruncatedPoly.adjQuotientMatrix_def`, `TruncatedPoly.adjQuotientMatrix_apply`,
  `TruncatedPoly.adjQuotientMatrix_eq_blockEquitableQuotient`,
  `TruncatedPoly.convexAdjQuotientMatrix`, `TruncatedPoly.convexAdjQuotientMatrix_def`,
  `TruncatedPoly.convexAdjQuotientMatrix_apply`,
  `TruncatedPoly.convexAdjQuotientMatrix_apply_self_of_lt`,
  `TruncatedPoly.convexAdjQuotientMatrix_apply_self_of_le`,
  `TruncatedPoly.convexAdjQuotientMatrix_apply_of_ne_of_le`,
  `TruncatedPoly.convexAdjQuotientMatrix_apply_of_ne_of_lt`,
  `TruncatedPoly.convexAdjQuotientMatrix_zero`,
  `TruncatedPoly.convexAdjQuotientMatrix_one`,
  `TruncatedPoly.signlessLapQuotientMatrix`,
  `TruncatedPoly.signlessLapQuotientMatrix_def`,
  `TruncatedPoly.signlessLapQuotientMatrix_apply`,
  `TruncatedPoly.two_smul_convexAdjQuotientMatrix_half`,
  `TruncatedPoly.lapQuotientMatrix`, `TruncatedPoly.lapQuotientMatrix_def`,
  `TruncatedPoly.lapQuotientMatrix_apply`,
  `TruncatedPoly.sub_convexAdjQuotientMatrix_div`,
  `TruncatedPoly.lapQuotientMatrix_apply_cases`.
* **Laplacian quotient eigenvectors, characteristic polynomial, and examples**
  (`namespace Papers.arxiv_2604_03101.TruncatedPoly`):
  `TruncatedPoly.sum_adjQuotientMatrix_row`, `TruncatedPoly.lapQuotientMatrix_mulVec_one`,
  `TruncatedPoly.lapQuotientLowerGamma`, `TruncatedPoly.lapQuotientLowerEigvec`,
  `TruncatedPoly.lapQuotientLowerEigvec_def`,
  `TruncatedPoly.lapQuotientLowerEigvec_ne_zero`,
  `TruncatedPoly.lapQuotientMatrix_mulVec_lowerEigvec`,
  `TruncatedPoly.lapQuotientUpperDelta`, `TruncatedPoly.lapQuotientUpperEigvec`,
  `TruncatedPoly.lapQuotientUpperEigvec_def`,
  `TruncatedPoly.lapQuotientUpperEigvec_ne_zero`,
  `TruncatedPoly.lapQuotientMatrix_mulVec_upperEigvec`,
  `TruncatedPoly.charpoly_lapQuotientMatrix`,
  `TruncatedPoly.roots_charpoly_lapQuotientMatrix`,
  `TruncatedPoly.adjQuotientMatrix_two_six`,
  `TruncatedPoly.convexAdjQuotientMatrix_two_six`,
  `TruncatedPoly.adjQuotientMatrix_two_five`,
  `TruncatedPoly.convexAdjQuotientMatrix_two_five`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{spectra thm even}`, `\label{L integral even}` (including
  `\eqref{eq:general-sum}`, `\eqref{eq:tail-sum}`, `\eqref{eq:v-k}`, `\eqref{eq:w-k}`), and Example
  2.3 ($p = 2, b = 3$): unified at $c = 2b$.
* `\label{spectra thm odd}`, `\label{L integral odd}` (including
  `\eqref{eq:v-k-def}`, `\eqref{eq:gamma-k-small}`, `\eqref{eq:w-k-def}`,
  `\eqref{eq:gamma-k-large}`), and Example 3.3 ($p = 2, b = 2$): unified at $c = 2b + 1$.

## Formalization Notes

None in the quotient matrices or Laplacian quotient eigenpair computations.
-/

public section

open Matrix
open scoped Polynomial

namespace Papers.arxiv_2604_03101

namespace TruncatedPoly

/-! ### 1. Unified Stratum Parameters and Equitable Quotient Matrices -/

/-- Cardinality $n_{i+1} = (p - 1) p^{c - 2 - i}$ of the `(i.1 + 1)`-th minimal-degree stratum for
`i : Fin (c - 1)`. -/
def stratumSize (p c : ℕ) (i : Fin (c - 1)) : ℕ := (p - 1) * p ^ (c - 2 - i.1)

/-- Definitional unfolding of `TruncatedPoly.stratumSize`. -/
theorem stratumSize_def (p c : ℕ) (i : Fin (c - 1)) :
    stratumSize p c i = (p - 1) * p ^ (c - 2 - i.1) := by rfl

/-- Agreement between `stratumSize p c i` and `(minDegStratum p c (i.1 + 1)).card` for `2 ≤ c`. -/
theorem stratumSize_eq_card_minDegStratum {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (i : Fin (c - 1)) :
    stratumSize p c i = (minDegStratum p c (i.1 + 1)).card := by
  have hi_lt : i.1 + 1 < c :=
    (Nat.add_lt_add_right i.2 1).trans_eq (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hc))
  rw [stratumSize_def, card_minDegStratum (Nat.le_add_left 1 i.1) hi_lt,
    show c - 1 - (i.1 + 1) = c - 2 - i.1 by omega]

/-- Every stratum has positive cardinality (`1 ≤ stratumSize p c i`) when `p` is prime. -/
theorem one_le_stratumSize (p c : ℕ) [Fact p.Prime] (i : Fin (c - 1)) :
    1 ≤ stratumSize p c i := by
  rw [stratumSize_def]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact mul_pos (Nat.sub_pos_of_lt hp2) (pow_pos (Nat.pos_of_ne_zero (by omega)) _)

/-- Geometric interval sum of `stratumSize` (`1 ≤ a ≤ d ≤ c - 1`):
$\sum_{a \le j + 1 \le d} n_{j+1} = p^{c - a} - p^{c - 1 - d}$. -/
theorem sum_stratumSize_Icc {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) {a d : ℕ}
    (ha : 1 ≤ a) (had : a ≤ d) (hdc : d ≤ c - 1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (c - 1) ↦ a ≤ j.1 + 1 ∧ j.1 + 1 ≤ d),
        (stratumSize p c j : ℝ)) =
      (p : ℝ) ^ (c - a) - (p : ℝ) ^ (c - 1 - d) := by
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (c - 1) ↦ a ≤ j.1 + 1 ∧ j.1 + 1 ≤ d),
          (stratumSize p c j : ℝ)) =
        ∑ m ∈ Finset.Icc a d, (((p - 1) * p ^ (c - 1 - m) : ℕ) : ℝ) :=
    Finset.sum_nbij' (fun j ↦ j.1 + 1)
      (fun m ↦ ⟨(m - 1) % (c - 1), Nat.mod_lt _ (by omega)⟩)
      (fun j hj ↦ Finset.mem_Icc.mpr ((Finset.mem_filter.mp hj).2))
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.mod_eq_of_lt (by omega : m - 1 < c - 1)]
        omega)
      (fun j _ ↦ Fin.ext (by dsimp; exact Nat.mod_eq_of_lt j.2))
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (fun j _ ↦ by rw [stratumSize_def, show c - 2 - j.1 = c - 1 - (j.1 + 1) by omega])
  have htel :
      ∀ m ∈ Finset.Icc a d,
        (((p - 1) * p ^ (c - 1 - m) : ℕ) : ℝ) =
          (p : ℝ) ^ (c - m) - (p : ℝ) ^ (c - 1 - m) := fun m hm ↦ by
    have hm_le : m ≤ c - 1 := (Finset.mem_Icc.mp hm).2.trans hdc
    push_cast [Nat.cast_sub (Fact.out : p.Prime).pos]
    rw [show c - m = (c - 1 - m) + 1 by omega, pow_succ']; ring
  have hrev :
      (∑ m ∈ Finset.Icc a d, ((p : ℝ) ^ (c - m) - (p : ℝ) ^ (c - 1 - m))) =
        ∑ t ∈ Finset.range (d + 1 - a),
          ((p : ℝ) ^ (c - 1 - d + (t + 1)) - (p : ℝ) ^ (c - 1 - d + t)) :=
    Finset.sum_nbij' (fun m ↦ d - m) (fun t ↦ d - t)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega)
      (fun t ht ↦ by rw [Finset.mem_range] at ht; omega)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [show c - 1 - d + (d - m + 1) = c - m by omega,
          show c - 1 - d + (d - m) = c - 1 - m by omega])
  rw [hbij, Finset.sum_congr rfl htel, hrev,
    Finset.sum_range_sub (fun t ↦ (p : ℝ) ^ (c - 1 - d + t)),
    show c - 1 - d + (d + 1 - a) = c - a by omega, add_zero]

/-- Geometric tail sum of `stratumSize` (`1 ≤ r ≤ c - 1`):
$\sum_{c - r \le j + 1} n_{j+1} = p^r - 1$. -/
theorem sum_stratumSize_tail {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) {r : ℕ}
    (hr1 : 1 ≤ r) (hrc : r ≤ c - 1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (c - 1) ↦ c - r ≤ j.1 + 1),
        (stratumSize p c j : ℝ)) = (p : ℝ) ^ r - 1 := by
  have hflt :
      Finset.univ.filter (fun j : Fin (c - 1) ↦ c - r ≤ j.1 + 1) =
        Finset.univ.filter (fun j : Fin (c - 1) ↦ c - r ≤ j.1 + 1 ∧ j.1 + 1 ≤ c - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
  rw [hflt, sum_stratumSize_Icc hc (by omega) (by omega) (le_refl _),
    show c - (c - r) = r by omega, Nat.sub_self, pow_zero]

/-- Vertex degree $d_{i+1}$ on the `(i.1 + 1)`-th minimal-degree stratum (`i : Fin (c - 1)`):
$p^{i+1} - 1$ if $2(i + 1) < c$, and $p^{i+1} - 2$ otherwise. -/
def stratumDeg (p c : ℕ) (i : Fin (c - 1)) : ℕ :=
  if 2 * (i.1 + 1) < c then p ^ (i.1 + 1) - 1 else p ^ (i.1 + 1) - 2

/-- Definitional unfolding of `TruncatedPoly.stratumDeg`. -/
theorem stratumDeg_def (p c : ℕ) (i : Fin (c - 1)) :
    stratumDeg p c i =
      if 2 * (i.1 + 1) < c then p ^ (i.1 + 1) - 1 else p ^ (i.1 + 1) - 2 := by rfl

/-- Evaluation of `stratumDeg p c i` in the lower independent-stratum regime `2 * (i.1 + 1) < c`. -/
theorem stratumDeg_of_lt {p c : ℕ} {i : Fin (c - 1)} (h : 2 * (i.1 + 1) < c) :
    stratumDeg p c i = p ^ (i.1 + 1) - 1 := by simp [stratumDeg, h]

/-- Evaluation of `stratumDeg p c i` in the upper clique-stratum regime `c ≤ 2 * (i.1 + 1)`. -/
theorem stratumDeg_of_le {p c : ℕ} {i : Fin (c - 1)} (h : c ≤ 2 * (i.1 + 1)) :
    stratumDeg p c i = p ^ (i.1 + 1) - 2 := by simp [stratumDeg, not_lt_of_ge h]

/-- Agreement between `stratumDeg p c i` and vertex degrees in `minDegStratum p c (i.1 + 1)`. -/
theorem degree_eq_stratumDeg {p c : ℕ} [Fact p.Prime] {i : Fin (c - 1)}
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p c)}
    (hv : v ∈ minDegStratum p c (i.1 + 1)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).degree v = stratumDeg p c i :=
  degree_of_mem_minDegStratum hv

/-- Real-cast formula for `stratumDeg` when `p` is prime. -/
theorem cast_stratumDeg {p c : ℕ} [Fact p.Prime] (i : Fin (c - 1)) :
    (stratumDeg p c i : ℝ) =
      if 2 * (i.1 + 1) < c then (p : ℝ) ^ (i.1 + 1) - 1 else (p : ℝ) ^ (i.1 + 1) - 2 := by
  have hp2 : 2 ≤ p ^ (i.1 + 1) :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (Nat.succ_ne_zero i.1) p)
  rw [stratumDeg_def]
  split_ifs
  · push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ (i.1 + 1))]; rfl
  · push_cast [Nat.cast_sub hp2]; rfl

/-- The $A_\alpha$-eigenvalue $\lambda_{i+1}(\alpha)$ on the zero-sum subspace $W_{i+1}$ supported
on `minDegStratum p c (i.1 + 1)` (multiplicity `stratumSize p c i - 1`). -/
def zeroSumConvexAdjEig (p c : ℕ) (α : ℝ) (i : Fin (c - 1)) : ℝ :=
  if 2 * (i.1 + 1) < c then α * ((p : ℝ) ^ (i.1 + 1) - 1)
  else α * ((p : ℝ) ^ (i.1 + 1) - 1) - 1

/-- Definitional unfolding of `TruncatedPoly.zeroSumConvexAdjEig`. -/
theorem zeroSumConvexAdjEig_def (p c : ℕ) (α : ℝ) (i : Fin (c - 1)) :
    zeroSumConvexAdjEig p c α i =
      if 2 * (i.1 + 1) < c then α * ((p : ℝ) ^ (i.1 + 1) - 1)
      else α * ((p : ℝ) ^ (i.1 + 1) - 1) - 1 := by rfl

/-- Specialization of `zeroSumConvexAdjEig` at `α = 0` (adjacency zero-sum eigenvalues `0` and
`-1`). -/
@[simp, grind =]
theorem zeroSumConvexAdjEig_zero (p c : ℕ) (i : Fin (c - 1)) :
    zeroSumConvexAdjEig p c 0 i = if 2 * (i.1 + 1) < c then 0 else -1 := by
  simp [zeroSumConvexAdjEig]

/-- Twice `zeroSumConvexAdjEig` at `α = 1 / 2` (signless Laplacian zero-sum eigenvalues
$p^{i+1} - 1$ and $p^{i+1} - 3$). -/
@[grind =]
theorem two_mul_zeroSumConvexAdjEig_half (p c : ℕ) (i : Fin (c - 1)) :
    2 * zeroSumConvexAdjEig p c (1 / 2) i =
      if 2 * (i.1 + 1) < c then (p : ℝ) ^ (i.1 + 1) - 1 else (p : ℝ) ^ (i.1 + 1) - 3 := by
  rw [zeroSumConvexAdjEig_def]; split_ifs <;> ring

/-- Divided difference of `zeroSumConvexAdjEig` at distinct parameters `α ≠ β` recovers the
Laplacian zero-sum eigenvalue $p^{i+1} - 1$. -/
theorem sub_zeroSumConvexAdjEig_div (p c : ℕ) {α β : ℝ} (hαβ : α ≠ β) (i : Fin (c - 1)) :
    (zeroSumConvexAdjEig p c α i - zeroSumConvexAdjEig p c β i) / (α - β) =
      (p : ℝ) ^ (i.1 + 1) - 1 := by
  have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  rw [zeroSumConvexAdjEig_def, zeroSumConvexAdjEig_def]
  split_ifs <;> · apply (div_eq_iff hne).mpr; ring

/-- Algebraic relation connecting `zeroSumConvexAdjEig`, `stratumDeg`, and the intra-block clique
indicator. -/
theorem zeroSumConvexAdjEig_eq_mul_stratumDeg_sub {p c : ℕ} [Fact p.Prime] (α : ℝ)
    (i : Fin (c - 1)) :
    zeroSumConvexAdjEig p c α i =
      α * (stratumDeg p c i : ℝ) - (1 - α) * (if 2 * (i.1 + 1) < c then 0 else 1) := by
  rw [zeroSumConvexAdjEig_def, cast_stratumDeg]; split_ifs <;> ring

/-- Diagonal degree quotient matrix $D^\ast = \mathrm{diag}(d_1, \dots, d_{c - 1})$. -/
def degQuotientMatrix (p c : ℕ) : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ :=
  Matrix.diagonal fun i ↦ (stratumDeg p c i : ℝ)

/-- Definitional unfolding of `TruncatedPoly.degQuotientMatrix`. -/
theorem degQuotientMatrix_def (p c : ℕ) :
    degQuotientMatrix p c = Matrix.diagonal fun i ↦ (stratumDeg p c i : ℝ) := by rfl

/-- Entrywise evaluation of `degQuotientMatrix`. -/
@[simp, grind =]
theorem degQuotientMatrix_apply (p c : ℕ) (i j : Fin (c - 1)) :
    degQuotientMatrix p c i j = if i = j then (stratumDeg p c i : ℝ) else 0 := by
  simp [degQuotientMatrix, Matrix.diagonal_apply]

/-- Adjacency equitable quotient matrix $Q = (Q_{ij})$ of $\Gamma(\mathbb{Z}_p[X]/\langle X^c
\rangle)$ with respect to the minimal-degree strata $V_1, \dots, V_{c - 1}$. -/
def adjQuotientMatrix (p c : ℕ) : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if 2 * (i.1 + 1) < c then 0 else ((stratumSize p c i - 1 : ℕ) : ℝ))
    else (if c ≤ (i.1 + 1) + (j.1 + 1) then (stratumSize p c j : ℝ) else 0)

/-- Definitional unfolding of `TruncatedPoly.adjQuotientMatrix`. -/
theorem adjQuotientMatrix_def (p c : ℕ) :
    adjQuotientMatrix p c =
      Matrix.of fun i j ↦
        if i = j then (if 2 * (i.1 + 1) < c then 0 else ((stratumSize p c i - 1 : ℕ) : ℝ))
        else (if c ≤ (i.1 + 1) + (j.1 + 1) then (stratumSize p c j : ℝ) else 0) := by rfl

/-- Entrywise evaluation of `adjQuotientMatrix`. -/
@[simp, grind =]
theorem adjQuotientMatrix_apply (p c : ℕ) (i j : Fin (c - 1)) :
    adjQuotientMatrix p c i j =
      if i = j then (if 2 * (i.1 + 1) < c then 0 else ((stratumSize p c i - 1 : ℕ) : ℝ))
      else (if c ≤ (i.1 + 1) + (j.1 + 1) then (stratumSize p c j : ℝ) else 0) := by rfl

/-- Identification of `adjQuotientMatrix p c` with `Matrix.blockEquitableQuotient` for the minimal
degree partition. -/
theorem adjQuotientMatrix_eq_blockEquitableQuotient (p c : ℕ) :
    adjQuotientMatrix p c =
      Matrix.blockEquitableQuotient (stratumSize p c)
        (fun i ↦ if 2 * (i.1 + 1) < c then 0 else 1)
        (Matrix.of fun i j ↦ if c ≤ (i.1 + 1) + (j.1 + 1) then 1 else 0) := by
  ext i j
  rw [adjQuotientMatrix_apply, Matrix.blockEquitableQuotient_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Convex $A_\alpha$ equitable quotient matrix $B(\alpha) = \alpha D^\ast + (1 - \alpha) Q$. -/
def convexAdjQuotientMatrix (p c : ℕ) (α : ℝ) : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ :=
  α • degQuotientMatrix p c + (1 - α) • adjQuotientMatrix p c

/-- Definitional unfolding of `TruncatedPoly.convexAdjQuotientMatrix`. -/
theorem convexAdjQuotientMatrix_def (p c : ℕ) (α : ℝ) :
    convexAdjQuotientMatrix p c α =
      α • degQuotientMatrix p c + (1 - α) • adjQuotientMatrix p c := by rfl

/-- Entrywise evaluation of `convexAdjQuotientMatrix`. -/
@[simp, grind =]
theorem convexAdjQuotientMatrix_apply (p c : ℕ) (α : ℝ) (i j : Fin (c - 1)) :
    convexAdjQuotientMatrix p c α i j =
      α * degQuotientMatrix p c i j + (1 - α) * adjQuotientMatrix p c i j := by rfl

/-- Diagonal entry of `convexAdjQuotientMatrix` when `2 * (i.1 + 1) < c`. -/
theorem convexAdjQuotientMatrix_apply_self_of_lt (p c : ℕ) (α : ℝ) {i : Fin (c - 1)}
    (h : 2 * (i.1 + 1) < c) :
    convexAdjQuotientMatrix p c α i i = α * (stratumDeg p c i : ℝ) := by simp [h]

/-- Diagonal entry of `convexAdjQuotientMatrix` when `c ≤ 2 * (i.1 + 1)`. -/
theorem convexAdjQuotientMatrix_apply_self_of_le (p c : ℕ) (α : ℝ) {i : Fin (c - 1)}
    (h : c ≤ 2 * (i.1 + 1)) :
    convexAdjQuotientMatrix p c α i i =
      α * (stratumDeg p c i : ℝ) + (1 - α) * ((stratumSize p c i - 1 : ℕ) : ℝ) := by
  simp [not_lt_of_ge h]

/-- Off-diagonal entry of `convexAdjQuotientMatrix` when `c ≤ (i.1 + 1) + (j.1 + 1)`. -/
theorem convexAdjQuotientMatrix_apply_of_ne_of_le (p c : ℕ) (α : ℝ) {i j : Fin (c - 1)}
    (hij : i ≠ j) (h : c ≤ (i.1 + 1) + (j.1 + 1)) :
    convexAdjQuotientMatrix p c α i j = (1 - α) * (stratumSize p c j : ℝ) := by simp [hij, h]

/-- Off-diagonal entry of `convexAdjQuotientMatrix` when `(i.1 + 1) + (j.1 + 1) < c`. -/
theorem convexAdjQuotientMatrix_apply_of_ne_of_lt (p c : ℕ) (α : ℝ) {i j : Fin (c - 1)}
    (hij : i ≠ j) (h : (i.1 + 1) + (j.1 + 1) < c) :
    convexAdjQuotientMatrix p c α i j = 0 := by simp [hij, not_le_of_gt h]

/-- At `α = 0`, `convexAdjQuotientMatrix p c 0` equals `adjQuotientMatrix p c`. -/
@[simp, grind =]
theorem convexAdjQuotientMatrix_zero (p c : ℕ) :
    convexAdjQuotientMatrix p c 0 = adjQuotientMatrix p c := by simp [convexAdjQuotientMatrix]

/-- At `α = 1`, `convexAdjQuotientMatrix p c 1` equals `degQuotientMatrix p c`. -/
@[simp, grind =]
theorem convexAdjQuotientMatrix_one (p c : ℕ) :
    convexAdjQuotientMatrix p c 1 = degQuotientMatrix p c := by simp [convexAdjQuotientMatrix]

/-- Signless Laplacian equitable quotient matrix $D^\ast + Q$. -/
def signlessLapQuotientMatrix (p c : ℕ) : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ :=
  degQuotientMatrix p c + adjQuotientMatrix p c

/-- Definitional unfolding of `TruncatedPoly.signlessLapQuotientMatrix`. -/
theorem signlessLapQuotientMatrix_def (p c : ℕ) :
    signlessLapQuotientMatrix p c = degQuotientMatrix p c + adjQuotientMatrix p c := by rfl

/-- Entrywise evaluation of `signlessLapQuotientMatrix`. -/
@[simp, grind =]
theorem signlessLapQuotientMatrix_apply (p c : ℕ) (i j : Fin (c - 1)) :
    signlessLapQuotientMatrix p c i j =
      degQuotientMatrix p c i j + adjQuotientMatrix p c i j := by rfl

/-- Twice `convexAdjQuotientMatrix p c (1 / 2)` equals `signlessLapQuotientMatrix p c`
($2 B(1/2) = D^\ast + Q$). -/
@[grind =]
theorem two_smul_convexAdjQuotientMatrix_half (p c : ℕ) :
    (2 : ℝ) • convexAdjQuotientMatrix p c (1 / 2) = signlessLapQuotientMatrix p c := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, convexAdjQuotientMatrix_apply,
    signlessLapQuotientMatrix_apply]
  ring

/-- Laplacian equitable quotient matrix $\overline{L} = D^\ast - Q$. -/
def lapQuotientMatrix (p c : ℕ) : Matrix (Fin (c - 1)) (Fin (c - 1)) ℝ :=
  degQuotientMatrix p c - adjQuotientMatrix p c

/-- Definitional unfolding of `TruncatedPoly.lapQuotientMatrix`. -/
theorem lapQuotientMatrix_def (p c : ℕ) :
    lapQuotientMatrix p c = degQuotientMatrix p c - adjQuotientMatrix p c := by rfl

/-- Entrywise evaluation of `lapQuotientMatrix`. -/
@[simp, grind =]
theorem lapQuotientMatrix_apply (p c : ℕ) (i j : Fin (c - 1)) :
    lapQuotientMatrix p c i j = degQuotientMatrix p c i j - adjQuotientMatrix p c i j := by rfl

/-- Divided difference `(α - β)⁻¹ • (B(α) - B(β))` for `α ≠ β` recovers `lapQuotientMatrix p c`. -/
theorem sub_convexAdjQuotientMatrix_div (p c : ℕ) {α β : ℝ} (hαβ : α ≠ β) :
    (α - β)⁻¹ • (convexAdjQuotientMatrix p c α - convexAdjQuotientMatrix p c β) =
      lapQuotientMatrix p c := by
  have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, convexAdjQuotientMatrix_apply,
    lapQuotientMatrix_apply, smul_eq_mul]
  field_simp [hne]; ring

/-- Explicit entrywise formula for `lapQuotientMatrix p c` (`p` prime): diagonal entries equal
$p^{i+1} - 1$ for $2(i+1) < c$ and $p^{i+1} - 1 - n_{i+1}$ for $c \le 2(i+1)$, while off-diagonal
entries equal $-n_{j+1}$ if $c \le (i+1)+(j+1)$ and $0$ otherwise. -/
theorem lapQuotientMatrix_apply_cases {p c : ℕ} [Fact p.Prime] (i j : Fin (c - 1)) :
    lapQuotientMatrix p c i j =
      if i = j then
        (if 2 * (i.1 + 1) < c then (p : ℝ) ^ (i.1 + 1) - 1
         else (p : ℝ) ^ (i.1 + 1) - 1 - (stratumSize p c i : ℝ))
      else
        (if c ≤ (i.1 + 1) + (j.1 + 1) then -(stratumSize p c j : ℝ) else 0) := by
  rw [lapQuotientMatrix_apply, degQuotientMatrix_apply, adjQuotientMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [cast_stratumDeg]
    have hns : 1 ≤ stratumSize p c i := one_le_stratumSize p c i
    simp only [↓reduceIte]
    split_ifs <;> (push_cast [Nat.cast_sub hns]; ring)
  · simp only [hij, ↓reduceIte, zero_sub]
    split_ifs <;> ring

/-! ### 2. Explicit Laplacian Quotient Eigenvectors and Characteristic Polynomial -/

/-- Row sums of `adjQuotientMatrix p c` equal `stratumDeg p c` (`2 ≤ c`, `p` prime). -/
theorem sum_adjQuotientMatrix_row {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) (i : Fin (c - 1)) :
    ∑ j : Fin (c - 1), adjQuotientMatrix p c i j = (stratumDeg p c i : ℝ) := by
  have hi_lt : i.1 + 1 < c :=
    (Nat.add_lt_add_right i.2 1).trans_eq (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hc))
  have htail :=
    sum_stratumSize_tail (p := p) hc (Nat.le_add_left 1 i.1) (by omega : i.1 + 1 ≤ c - 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), cast_stratumDeg]
  let T := Finset.univ.filter fun j : Fin (c - 1) ↦ c - (i.1 + 1) ≤ j.1 + 1
  have hcongr :
      ∑ j ∈ T.erase i, adjQuotientMatrix p c i j = ∑ j ∈ T.erase i, (stratumSize p c j : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : i ≠ j := hj.1.symm
      have hle : c ≤ (i.1 + 1) + (j.1 + 1) := by omega
      simp [adjQuotientMatrix_apply, hne, hle]
  have hsub : T.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ _)
  have hoff : ∑ j ∈ Finset.univ.erase i, adjQuotientMatrix p c i j =
      ∑ j ∈ T.erase i, (stratumSize p c j : ℝ) := by
    rw [← hcongr, ← Finset.sum_subset hsub]
    intro j hj hnot
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hnotT : j ∉ T := fun hm ↦ hnot (Finset.mem_erase.mpr ⟨hne.symm, hm⟩)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnotT
    have hlt' : ¬ (c ≤ (i.1 + 1) + (j.1 + 1)) := by omega
    simp [adjQuotientMatrix_apply, hne, hlt']
  rw [hoff]
  by_cases h2i : 2 * (i.1 + 1) < c
  · have hnotMem : i ∉ T := by simp [T]; omega
    simp only [adjQuotientMatrix_apply, ↓reduceIte, h2i, Finset.erase_eq_of_notMem hnotMem]
    simpa [T] using htail
  · have hmem : i ∈ T := by simp [T]; omega
    have hns : 1 ≤ stratumSize p c i := one_le_stratumSize p c i
    have hsplit : (stratumSize p c i : ℝ) + ∑ j ∈ T.erase i, (stratumSize p c j : ℝ) =
        (p : ℝ) ^ (i.1 + 1) - 1 := by rwa [← Finset.add_sum_erase _ _ hmem] at htail
    simp only [adjQuotientMatrix_apply, ↓reduceIte, h2i]
    push_cast [Nat.cast_sub hns]
    linarith

/-- The all-ones vector `1` lies in the kernel of `lapQuotientMatrix p c` (`2 ≤ c`, `p` prime):
$\overline{L}\mathbf{1} = 0$. -/
theorem lapQuotientMatrix_mulVec_one {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    lapQuotientMatrix p c *ᵥ 1 = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply,
    lapQuotientMatrix_apply, Finset.sum_sub_distrib, degQuotientMatrix_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, sum_adjQuotientMatrix_row hc i, sub_self]

/-- Scalar $\gamma_k = (\sum_{k < j + 1 \le c - 1 - k} n_{j+1}) / n_k$ appearing in the lower
Laplacian quotient eigenvector $v^{(k)}$ (`1 ≤ k < c / 2`). -/
noncomputable def lapQuotientLowerGamma (p c k : ℕ) : ℝ :=
  ((p : ℝ) ^ (c - 1 - k) - (p : ℝ) ^ k) / (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ)

/-- Lower Laplacian quotient eigenvector $v^{(k)} \in \mathbb{R}^{c - 1}$ (`1 ≤ k < c / 2`)
corresponding to eigenvalue $p^k - 1$. -/
noncomputable def lapQuotientLowerEigvec (p c k : ℕ) (j : Fin (c - 1)) : ℝ :=
  if j.1 + 1 < k then 0
  else if j.1 + 1 = k then -lapQuotientLowerGamma p c k
  else if j.1 + 1 ≤ c - 1 - k then 1
  else 0

/-- Definitional unfolding of `TruncatedPoly.lapQuotientLowerEigvec`. -/
theorem lapQuotientLowerEigvec_def (p c k : ℕ) (j : Fin (c - 1)) :
    lapQuotientLowerEigvec p c k j =
      if j.1 + 1 < k then 0
      else if j.1 + 1 = k then -lapQuotientLowerGamma p c k
      else if j.1 + 1 ≤ c - 1 - k then 1
      else 0 := by rfl

/-- For `1 ≤ k` and `k < c / 2`, `lapQuotientLowerEigvec p c k` is nonzero (its `k`-th coordinate
index `⟨k, _⟩`, representing stratum `k + 1`, equals `1`). -/
theorem lapQuotientLowerEigvec_ne_zero {p c k : ℕ} (hk1 : 1 ≤ k) (hk : k < c / 2) :
    lapQuotientLowerEigvec p c k ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨k, by omega⟩
  simp only [lapQuotientLowerEigvec_def, Pi.zero_apply] at hval
  split_ifs at hval <;> first | exact one_ne_zero hval | omega

private lemma mul_lapQuotientLowerGamma {p c k : ℕ} [Fact p.Prime] :
    (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) * lapQuotientLowerGamma p c k =
      (p : ℝ) ^ (c - 1 - k) - (p : ℝ) ^ k := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hden_pos : 0 < (p - 1) * p ^ (c - 1 - k) :=
    mul_pos (Nat.sub_pos_of_lt hp2) (pow_pos (by omega) _)
  have hden_ne : (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  rw [lapQuotientLowerGamma, mul_div_cancel₀ _ hden_ne]

/-- Eigenvalue equation $\overline{L} v^{(k)} = (p^k - 1) v^{(k)}$ for `1 ≤ k < c / 2`. -/
theorem lapQuotientMatrix_mulVec_lowerEigvec {p c k : ℕ} [Fact p.Prime]
    (hk1 : 1 ≤ k) (hk : k < c / 2) :
    lapQuotientMatrix p c *ᵥ lapQuotientLowerEigvec p c k =
      ((p : ℝ) ^ k - 1) • lapQuotientLowerEigvec p c k := by
  have hc : 2 ≤ c := by omega
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  by_cases hi_lt : i.1 + 1 < k
  · have hvi : lapQuotientLowerEigvec p c k i = 0 := by simp [lapQuotientLowerEigvec_def, hi_lt]
    have hoff : ∑ x ∈ Finset.univ.erase i,
        lapQuotientMatrix p c i x * lapQuotientLowerEigvec p c k x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases hj_supp : k ≤ j.1 + 1 ∧ j.1 + 1 ≤ c - 1 - k
        · have hlt' : ¬ (c ≤ (i.1 + 1) + (j.1 + 1)) := by omega
          simp [hne, hlt']
        · have hvj : lapQuotientLowerEigvec p c k j = 0 := by
            rw [lapQuotientLowerEigvec_def]; split_ifs <;> first | rfl | omega
          rw [hvj, mul_zero]
    rw [hvi, mul_zero, zero_add, hoff, mul_zero]
  · by_cases hi_eq : i.1 + 1 = k
    · have hoff : ∑ x ∈ Finset.univ.erase i,
          lapQuotientMatrix p c i x * lapQuotientLowerEigvec p c k x = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          by_cases hj_supp : j.1 + 1 ≤ c - 1 - k
          · have hlt' : ¬ (c ≤ (i.1 + 1) + (j.1 + 1)) := by omega
            simp [hne, hlt']
          · have hvj : lapQuotientLowerEigvec p c k j = 0 := by
              rw [lapQuotientLowerEigvec_def]; split_ifs <;> first | rfl | omega
            rw [hvj, mul_zero]
      have h2k : 2 * k < c := by omega
      have hdiag : lapQuotientMatrix p c i i = (p : ℝ) ^ k - 1 := by
        rw [lapQuotientMatrix_apply_cases]; simp [hi_eq, h2k]
      rw [hoff, add_zero, hdiag]
    · by_cases hi_mid : i.1 + 1 ≤ c - 1 - k
      · have hvi : lapQuotientLowerEigvec p c k i = 1 := by
          simp [lapQuotientLowerEigvec_def, hi_lt, hi_eq, hi_mid]
        let S := Finset.univ.filter
          (fun j : Fin (c - 1) ↦ c - (i.1 + 1) ≤ j.1 + 1 ∧ j.1 + 1 ≤ c - 1 - k)
        have hsum_S : ∑ j ∈ S, (stratumSize p c j : ℝ) = (p : ℝ) ^ (i.1 + 1) - (p : ℝ) ^ k := by
          rw [sum_stratumSize_Icc hc (by omega) (by omega) (by omega),
            show c - (c - (i.1 + 1)) = i.1 + 1 by omega, show c - 1 - (c - 1 - k) = k by omega]
        have hsub_S : S.erase i ⊆ Finset.univ.erase i :=
          Finset.erase_subset_erase i (Finset.subset_univ _)
        have hoff : ∑ j ∈ Finset.univ.erase i,
            lapQuotientMatrix p c i j * lapQuotientLowerEigvec p c k j =
              -(∑ j ∈ S.erase i, (stratumSize p c j : ℝ)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hsub_S]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hne : i ≠ j := hj.1.symm
            have hle : c ≤ (i.1 + 1) + (j.1 + 1) := by omega
            have hvj : lapQuotientLowerEigvec p c k j = 1 := by
              rw [lapQuotientLowerEigvec_def]; split_ifs <;> first | rfl | omega
            simp [hne, hle, hvj]
          · intro j hj hnot
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            have hnotS : j ∉ S := fun hm ↦ hnot (Finset.mem_erase.mpr ⟨hne.symm, hm⟩)
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS
            by_cases hsum : c ≤ (i.1 + 1) + (j.1 + 1)
            · have hvj : lapQuotientLowerEigvec p c k j = 0 := by
                rw [lapQuotientLowerEigvec_def]; split_ifs <;> first | rfl | omega
              rw [hvj, mul_zero]
            · simp [hne, hsum]
        rw [hvi, mul_one, mul_one, hoff]
        by_cases h2i : 2 * (i.1 + 1) < c
        · have hi_notS : i ∉ S := by simp [S]; omega
          rw [lapQuotientMatrix_apply_cases]; simp only [↓reduceIte, h2i,
            Finset.erase_eq_of_notMem hi_notS, hsum_S]; ring
        · have hi_memS : i ∈ S := by simp [S]; omega
          have hsplit : (stratumSize p c i : ℝ) + ∑ j ∈ S.erase i, (stratumSize p c j : ℝ) =
              (p : ℝ) ^ (i.1 + 1) - (p : ℝ) ^ k := by
            rwa [← Finset.add_sum_erase _ _ hi_memS] at hsum_S
          rw [lapQuotientMatrix_apply_cases]; simp only [↓reduceIte, h2i]; linarith
      · have hvi : lapQuotientLowerEigvec p c k i = 0 := by
          simp [lapQuotientLowerEigvec_def, hi_lt, hi_eq, hi_mid]
        let kFin : Fin (c - 1) := ⟨k - 1, by omega⟩
        let M := Finset.univ.filter
          (fun j : Fin (c - 1) ↦ k + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ c - 1 - k)
        have hsum_M : ∑ j ∈ M, (stratumSize p c j : ℝ) =
            (p : ℝ) ^ (c - 1 - k) - (p : ℝ) ^ k := by
          rw [sum_stratumSize_Icc hc (by omega) (by omega) (by omega),
            show c - (k + 1) = c - 1 - k by omega, show c - 1 - (c - 1 - k) = k by omega]
        have hkFin_notM : kFin ∉ M := by simp [M, kFin]; omega
        have hkFin_ne_i : kFin ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp [kFin] at this; omega
        have hM_sub : insert kFin M ⊆ Finset.univ.erase i := fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hjM
          · exact Finset.mem_erase.mpr ⟨hkFin_ne_i, Finset.mem_univ _⟩
          · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hjM
            exact Finset.mem_erase.mpr ⟨fun hji ↦ by subst hji; omega, Finset.mem_univ _⟩
        have hoff : ∑ j ∈ Finset.univ.erase i,
            lapQuotientMatrix p c i j * lapQuotientLowerEigvec p c k j = 0 := by
          rw [← Finset.sum_subset hM_sub, Finset.sum_insert hkFin_notM]
          · have hvk : lapQuotientLowerEigvec p c k kFin = -lapQuotientLowerGamma p c k := by
              rw [lapQuotientLowerEigvec_def]; dsimp [kFin]; split_ifs <;> first | rfl | omega
            have hle_k : c ≤ (i.1 + 1) + (kFin.1 + 1) := by dsimp [kFin]; omega
            have hterm_k : lapQuotientMatrix p c i kFin * lapQuotientLowerEigvec p c k kFin =
                (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) * lapQuotientLowerGamma p c k := by
              rw [lapQuotientMatrix_apply_cases]; simp only [hkFin_ne_i.symm, ↓reduceIte, hle_k,
                hvk, stratumSize_def, show c - 2 - kFin.1 = c - 1 - k by dsimp [kFin]; omega]; ring
            have hterm_M : ∑ j ∈ M,
                lapQuotientMatrix p c i j * lapQuotientLowerEigvec p c k j =
                  -(∑ j ∈ M, (stratumSize p c j : ℝ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hji : i ≠ j := fun h ↦ by subst h; omega
              have hvj : lapQuotientLowerEigvec p c k j = 1 := by
                rw [lapQuotientLowerEigvec_def]; split_ifs <;> first | rfl | omega
              simp [hji, show c ≤ (i.1 + 1) + (j.1 + 1) by omega, hvj]
            rw [hterm_k, mul_lapQuotientLowerGamma, hterm_M, hsum_M, add_neg_cancel]
          · intro j _ hnot
            simp only [Finset.mem_insert, M, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, Fin.ext_iff, kFin] at hnot
            have hvj : lapQuotientLowerEigvec p c k j = 0 := by
              rw [lapQuotientLowerEigvec_def]; split_ifs <;> first | rfl | omega
            rw [hvj, mul_zero]
        rw [hvi, mul_zero, zero_add, hoff, mul_zero]

/-- Scalar $\delta_k = n_k / (\sum_{c - k \le j + 1 < k} n_{j+1})$ appearing in the upper Laplacian
quotient eigenvector $w^{(k)}$ (`c / 2 < k ≤ c - 1`). -/
noncomputable def lapQuotientUpperDelta (p c k : ℕ) : ℝ :=
  (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) / ((p : ℝ) ^ k - (p : ℝ) ^ (c - k))

/-- Upper Laplacian quotient eigenvector $w^{(k)} \in \mathbb{R}^{c - 1}$ (`c / 2 < k ≤ c - 1`)
corresponding to eigenvalue $p^k - 1$. -/
noncomputable def lapQuotientUpperEigvec (p c k : ℕ) (j : Fin (c - 1)) : ℝ :=
  if j.1 + 1 < c - k then 0
  else if j.1 + 1 < k then -lapQuotientUpperDelta p c k
  else if j.1 + 1 = k then 1
  else 0

/-- Definitional unfolding of `TruncatedPoly.lapQuotientUpperEigvec`. -/
theorem lapQuotientUpperEigvec_def (p c k : ℕ) (j : Fin (c - 1)) :
    lapQuotientUpperEigvec p c k j =
      if j.1 + 1 < c - k then 0
      else if j.1 + 1 < k then -lapQuotientUpperDelta p c k
      else if j.1 + 1 = k then 1
      else 0 := by rfl

/-- For `c / 2 < k` and `k ≤ c - 1`, `lapQuotientUpperEigvec p c k` is nonzero (its `(k - 1)`-th
coordinate index, representing stratum `k`, equals `1`). -/
theorem lapQuotientUpperEigvec_ne_zero {p c k : ℕ} (hk1 : c / 2 < k) (hk2 : k ≤ c - 1) :
    lapQuotientUpperEigvec p c k ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨k - 1, by omega⟩
  simp only [lapQuotientUpperEigvec_def, Pi.zero_apply] at hval
  split_ifs at hval <;> first | exact one_ne_zero hval | omega

private lemma mul_lapQuotientUpperDelta {p c k : ℕ} [Fact p.Prime] (hk1 : c / 2 < k) :
    ((p : ℝ) ^ k - (p : ℝ) ^ (c - k)) * lapQuotientUpperDelta p c k =
      (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow_lt : (p : ℝ) ^ (c - k) < (p : ℝ) ^ k := pow_lt_pow_right₀ hp_gt1 (by omega)
  have hden_ne : (p : ℝ) ^ k - (p : ℝ) ^ (c - k) ≠ 0 := sub_ne_zero.mpr hpow_lt.ne'
  rw [lapQuotientUpperDelta, mul_div_cancel₀ _ hden_ne]

/-- Eigenvalue equation $\overline{L} w^{(k)} = (p^k - 1) w^{(k)}$ for `c / 2 < k ≤ c - 1`. -/
theorem lapQuotientMatrix_mulVec_upperEigvec {p c k : ℕ} [Fact p.Prime]
    (hk1 : c / 2 < k) (hk2 : k ≤ c - 1) :
    lapQuotientMatrix p c *ᵥ lapQuotientUpperEigvec p c k =
      ((p : ℝ) ^ k - 1) • lapQuotientUpperEigvec p c k := by
  have hc : 2 ≤ c := by omega
  let kFin : Fin (c - 1) := ⟨k - 1, by omega⟩
  have hkFin_val : kFin.1 + 1 = k := by dsimp [kFin]; omega
  have hkFin_size : (stratumSize p c kFin : ℝ) = (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) := by
    rw [stratumSize_def, show c - 2 - kFin.1 = c - 1 - k by dsimp [kFin]; omega]
  have hdelta_eq := mul_lapQuotientUpperDelta (p := p) hk1
  have hwk : lapQuotientUpperEigvec p c k kFin = 1 := by
    rw [lapQuotientUpperEigvec_def, hkFin_val]; split_ifs <;> first | rfl | omega
  let M := Finset.univ.filter (fun j : Fin (c - 1) ↦ c - k ≤ j.1 + 1 ∧ j.1 + 1 ≤ k - 1)
  have hsum_M : ∑ j ∈ M, (stratumSize p c j : ℝ) = (p : ℝ) ^ k - (p : ℝ) ^ (c - k) := by
    rw [sum_stratumSize_Icc hc (by omega) (by omega) (by omega),
      show c - (c - k) = k by omega, show c - 1 - (k - 1) = c - k by omega]
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  by_cases hi_lt : i.1 + 1 < c - k
  · have hwi : lapQuotientUpperEigvec p c k i = 0 := by simp [lapQuotientUpperEigvec_def, hi_lt]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        lapQuotientMatrix p c i j * lapQuotientUpperEigvec p c k j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases hj_supp : c - k ≤ j.1 + 1 ∧ j.1 + 1 ≤ k
        · have hlt' : ¬ (c ≤ (i.1 + 1) + (j.1 + 1)) := by omega
          simp [hne, hlt']
        · have hwj : lapQuotientUpperEigvec p c k j = 0 := by
            rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
          rw [hwj, mul_zero]
    rw [hwi, mul_zero, zero_add, hoff, mul_zero]
  · by_cases hi_mid : i.1 + 1 < k
    · have hwi : lapQuotientUpperEigvec p c k i = -lapQuotientUpperDelta p c k := by
        simp [lapQuotientUpperEigvec_def, hi_lt, hi_mid]
      have hkFin_ne_i : kFin ≠ i := fun h ↦ by rw [← h] at hi_mid; omega
      let S := Finset.univ.filter
        (fun j : Fin (c - 1) ↦ c - (i.1 + 1) ≤ j.1 + 1 ∧ j.1 + 1 ≤ k - 1)
      have hi_lt_c : i.1 + 1 < c := by have := i.2; omega
      have hsum_S : ∑ j ∈ S, (stratumSize p c j : ℝ) =
          (p : ℝ) ^ (i.1 + 1) - (p : ℝ) ^ (c - k) := by
        by_cases hck_eq : i.1 + 1 = c - k
        · have hS_emp : S = ∅ := by ext j; simp [S]; omega
          rw [hS_emp, Finset.sum_empty, hck_eq, sub_self]
        · rw [sum_stratumSize_Icc hc (by omega) (by omega) (by omega),
            show c - (c - (i.1 + 1)) = i.1 + 1 by omega, show c - 1 - (k - 1) = c - k by omega]
      have hkFin_notSe : kFin ∉ S.erase i := fun hm ↦ by
        have hkS := (Finset.mem_erase.mp hm).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hkFin_val] at hkS; omega
      have hins_sub : insert kFin (S.erase i) ⊆ Finset.univ.erase i := fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact Finset.mem_erase.mpr ⟨hkFin_ne_i, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjS).1, Finset.mem_univ _⟩
      have hoff : ∑ j ∈ Finset.univ.erase i,
          lapQuotientMatrix p c i j * lapQuotientUpperEigvec p c k j =
            -(stratumSize p c kFin : ℝ) +
              lapQuotientUpperDelta p c k * ∑ j ∈ S.erase i, (stratumSize p c j : ℝ) := by
        rw [← Finset.sum_subset hins_sub, Finset.sum_insert hkFin_notSe]
        · have hle_k : c ≤ (i.1 + 1) + (kFin.1 + 1) := by omega
          have hterm_k : lapQuotientMatrix p c i kFin * lapQuotientUpperEigvec p c k kFin =
              -(stratumSize p c kFin : ℝ) := by simp [hkFin_ne_i.symm, hle_k, hwk]
          have hterm_S : ∑ j ∈ S.erase i,
              lapQuotientMatrix p c i j * lapQuotientUpperEigvec p c k j =
                lapQuotientUpperDelta p c k * ∑ j ∈ S.erase i, (stratumSize p c j : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hne : i ≠ j := hj.1.symm
            have hle_j : c ≤ (i.1 + 1) + (j.1 + 1) := by omega
            have hwj : lapQuotientUpperEigvec p c k j = -lapQuotientUpperDelta p c k := by
              rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
            rw [lapQuotientMatrix_apply_cases]; simp only [hne, ↓reduceIte, hle_j, hwj]; ring
          rw [hterm_k, hterm_S]
        · intro j hj hnot
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hnotK : j ≠ kFin := fun hjk ↦ hnot (Finset.mem_insert.mpr (Or.inl hjk))
          have hnotS : j ∉ S := fun hm ↦
            hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne.symm, hm⟩)))
          have hjk_val : j.1 + 1 ≠ k := fun h ↦ hnotK (Fin.ext (by dsimp [kFin]; omega))
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS
          by_cases hsum : c ≤ (i.1 + 1) + (j.1 + 1)
          · have hwj : lapQuotientUpperEigvec p c k j = 0 := by
              rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
            rw [hwj, mul_zero]
          · simp [hne, hsum]
      rw [hwi, hoff, hkFin_size]
      by_cases h2i : 2 * (i.1 + 1) < c
      · have hi_notS : i ∉ S := by simp [S]; omega
        rw [lapQuotientMatrix_apply_cases]
        simp only [↓reduceIte, h2i, Finset.erase_eq_of_notMem hi_notS, hsum_S]; linarith
      · have hi_memS : i ∈ S := by simp [S]; omega
        have hsplit : (stratumSize p c i : ℝ) + ∑ j ∈ S.erase i, (stratumSize p c j : ℝ) =
            (p : ℝ) ^ (i.1 + 1) - (p : ℝ) ^ (c - k) := by
          rwa [← Finset.add_sum_erase _ _ hi_memS] at hsum_S
        rw [lapQuotientMatrix_apply_cases]; simp only [↓reduceIte, h2i]
        have hexp :
            ((p : ℝ) ^ (i.1 + 1) - 1 - (stratumSize p c i : ℝ)) * (-lapQuotientUpperDelta p c k) +
              (-(((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) +
                lapQuotientUpperDelta p c k * ∑ x ∈ S.erase i, (stratumSize p c x : ℝ)) =
            -lapQuotientUpperDelta p c k * ((p : ℝ) ^ (i.1 + 1) - 1 -
              ((stratumSize p c i : ℝ) + ∑ x ∈ S.erase i, (stratumSize p c x : ℝ))) -
              (((p - 1) * p ^ (c - 1 - k) : ℕ) : ℝ) := by ring
        rw [hexp, hsplit]; linarith
    · by_cases hi_eq : i.1 + 1 = k
      · have hi_kFin : i = kFin := Fin.ext (by dsimp [kFin]; omega)
        subst hi_kFin
        have hM_sub : M ⊆ Finset.univ.erase kFin := fun j hj ↦ by
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hj; omega, Finset.mem_univ j⟩
        have hoff : ∑ j ∈ Finset.univ.erase kFin,
            lapQuotientMatrix p c kFin j * lapQuotientUpperEigvec p c k j =
              lapQuotientUpperDelta p c k * ∑ j ∈ M, (stratumSize p c j : ℝ) := by
          rw [← Finset.sum_subset hM_sub, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : kFin ≠ j := (Finset.mem_erase.mp (hM_sub hj)).1.symm
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hle_j : c ≤ (kFin.1 + 1) + (j.1 + 1) := by omega
            have hwj : lapQuotientUpperEigvec p c k j = -lapQuotientUpperDelta p c k := by
              rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
            rw [lapQuotientMatrix_apply_cases]; simp only [hne, ↓reduceIte, hle_j, hwj]; ring
          · intro j hj hnot
            have hne : j ≠ kFin := (Finset.mem_erase.mp hj).1
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hjk : j.1 + 1 ≠ k := fun h ↦ hne (Fin.ext (by dsimp [kFin]; omega))
            have hwj : lapQuotientUpperEigvec p c k j = 0 := by
              rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
            rw [hwj, mul_zero]
        have h2k : ¬ (2 * k < c) := by omega
        have hdiag : lapQuotientMatrix p c kFin kFin =
            (p : ℝ) ^ k - 1 - (stratumSize p c kFin : ℝ) := by
          rw [lapQuotientMatrix_apply_cases]; simp [hkFin_val, h2k]
        rw [hwk, mul_one, mul_one, hdiag, hoff, hsum_M, hkFin_size]; linarith
      · have hwi : lapQuotientUpperEigvec p c k i = 0 := by
          simp [lapQuotientUpperEigvec_def, hi_lt, hi_mid, hi_eq]
        have hkFin_ne_i : kFin ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp [kFin] at this; omega
        have hkFin_notM : kFin ∉ M := fun hm ↦ by
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, hkFin_val] at hm; omega
        have hins_sub : insert kFin M ⊆ Finset.univ.erase i := fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hjM
          · exact Finset.mem_erase.mpr ⟨hkFin_ne_i, Finset.mem_univ _⟩
          · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hjM
            exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, Finset.mem_univ _⟩
        have hoff : ∑ j ∈ Finset.univ.erase i,
            lapQuotientMatrix p c i j * lapQuotientUpperEigvec p c k j = 0 := by
          rw [← Finset.sum_subset hins_sub, Finset.sum_insert hkFin_notM]
          · have hle_k : c ≤ (i.1 + 1) + (kFin.1 + 1) := by omega
            have hterm_k : lapQuotientMatrix p c i kFin * lapQuotientUpperEigvec p c k kFin =
                -(stratumSize p c kFin : ℝ) := by simp [hkFin_ne_i.symm, hle_k, hwk]
            have hterm_M : ∑ j ∈ M,
                lapQuotientMatrix p c i j * lapQuotientUpperEigvec p c k j =
                  lapQuotientUpperDelta p c k * ∑ j ∈ M, (stratumSize p c j : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hji : i ≠ j := fun h ↦ by subst h; omega
              have hle_j : c ≤ (i.1 + 1) + (j.1 + 1) := by omega
              have hwj : lapQuotientUpperEigvec p c k j = -lapQuotientUpperDelta p c k := by
                rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
              rw [lapQuotientMatrix_apply_cases]; simp only [hji, ↓reduceIte, hle_j, hwj]; ring
            rw [hterm_k, hterm_M, hsum_M, hkFin_size]; linarith
          · intro j _ hnot
            simp only [Finset.mem_insert, M, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
              Fin.ext_iff, kFin] at hnot
            have hwj : lapQuotientUpperEigvec p c k j = 0 := by
              rw [lapQuotientUpperEigvec_def]; split_ifs <;> first | rfl | omega
            rw [hwj, mul_zero]
        rw [hwi, mul_zero, zero_add, hoff, mul_zero]

private lemma X_sub_C_dvd_charpoly_of_eigvec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) :
    (Polynomial.X - Polynomial.C μ) ∣ M.charpoly := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  ext i
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, heig]

/-- Closed-form characteristic polynomial of `lapQuotientMatrix p c` (`2 ≤ c`, `p` prime):
$\chi_{\overline{L}}(X) = X \prod_{1 \le i + 1 \le c - 1,\ i + 1 \neq \lfloor c / 2 \rfloor}
(X - (p^{i + 1} - 1))$. -/
theorem charpoly_lapQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (lapQuotientMatrix p c).charpoly =
      Polynomial.X *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2),
          (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) := by
  let mid : Fin (c - 1) := ⟨c / 2 - 1, by omega⟩
  have hmid_val : mid.1 + 1 = c / 2 := by dsimp [mid]; omega
  let eig : Fin (c - 1) → ℝ := fun i ↦ if i = mid then 0 else (p : ℝ) ^ (i.1 + 1) - 1
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have heig_pos : ∀ i : Fin (c - 1), 0 < (p : ℝ) ^ (i.1 + 1) - 1 := fun i ↦
    sub_pos.mpr (one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero i.1))
  have hinj : Function.Injective eig := fun i j hij ↦ by
    by_cases hi : i = mid <;> by_cases hj : j = mid
    · exact hi.trans hj.symm
    · exfalso; simp only [eig, hi, hj, ↓reduceIte] at hij; linarith [heig_pos j]
    · exfalso; simp only [eig, hi, hj, ↓reduceIte] at hij; linarith [heig_pos i]
    · simp only [eig, hi, hj, ↓reduceIte, sub_left_inj] at hij
      exact Fin.ext (Nat.succ.inj (StrictMono.injective (pow_right_strictMono₀ hp_gt1) hij))
  have hdvd_each : ∀ i : Fin (c - 1),
      (Polynomial.X - Polynomial.C (eig i)) ∣ (lapQuotientMatrix p c).charpoly := fun i ↦ by
    by_cases hi : i = mid
    · subst hi
      have h1_ne : (1 : Fin (c - 1) → ℝ) ≠ 0 := fun h10 ↦ one_ne_zero (congrFun h10 mid)
      have h1_eig : lapQuotientMatrix p c *ᵥ (1 : Fin (c - 1) → ℝ) =
          (0 : ℝ) • (1 : Fin (c - 1) → ℝ) := by
        rw [zero_smul]; exact lapQuotientMatrix_mulVec_one hc
      simpa [eig] using X_sub_C_dvd_charpoly_of_eigvec (lapQuotientMatrix p c) h1_ne h1_eig
    · have hne_mid : i.1 + 1 ≠ c / 2 := fun h ↦ hi (Fin.ext (by dsimp [mid]; omega))
      simp only [eig, hi, ↓reduceIte]
      rcases lt_or_gt_of_ne hne_mid with hlt | hgt
      · exact X_sub_C_dvd_charpoly_of_eigvec (lapQuotientMatrix p c)
          (lapQuotientLowerEigvec_ne_zero (Nat.le_add_left 1 i.1) hlt)
          (lapQuotientMatrix_mulVec_lowerEigvec (Nat.le_add_left 1 i.1) hlt)
      · exact X_sub_C_dvd_charpoly_of_eigvec (lapQuotientMatrix p c)
          (lapQuotientUpperEigvec_ne_zero hgt (by have := i.2; omega))
          (lapQuotientMatrix_mulVec_upperEigvec hgt (by have := i.2; omega))
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin (c - 1))) : Set (Fin (c - 1)))
      fun i j ↦ IsCoprime (Polynomial.X - Polynomial.C (eig i))
        (Polynomial.X - Polynomial.C (eig j)) :=
    fun _ _ _ _ hij ↦ (Polynomial.pairwise_coprime_X_sub_C hinj) hij
  have hprod_dvd : (∏ i : Fin (c - 1), (Polynomial.X - Polynomial.C (eig i))) ∣
      (lapQuotientMatrix p c).charpoly := Finset.prod_dvd_of_coprime hcop fun i _ ↦ hdvd_each i
  have hprod_monic : (∏ i : Fin (c - 1), (Polynomial.X - Polynomial.C (eig i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg :
      (∏ i : Fin (c - 1), (Polynomial.X - Polynomial.C (eig i))).natDegree = c - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
  have hchar_eq : (lapQuotientMatrix p c).charpoly =
      ∏ i : Fin (c - 1), (Polynomial.X - Polynomial.C (eig i)) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic (Matrix.charpoly_monic _) hprod_dvd
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hprod_deg])
  rw [hchar_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ mid)]
  have hmid_fac : Polynomial.X - Polynomial.C (eig mid) = Polynomial.X := by simp [eig]
  have herase_eq : Finset.univ.erase mid =
      Finset.univ.filter (fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun hne hval ↦ hne (Fin.ext (by omega)), fun hne h ↦ hne (h ▸ hmid_val)⟩
  rw [hmid_fac, herase_eq]
  refine congrArg (Polynomial.X * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
  have hne : i ≠ mid := by rw [← herase_eq] at hi; exact (Finset.mem_erase.mp hi).1
  simp [eig, hne]

/-- Multiset of roots of `(lapQuotientMatrix p c).charpoly` (`2 ≤ c`, `p` prime): `{0}` together
with `p ^ (i.1 + 1) - 1` for all `i : Fin (c - 1)` with `i.1 + 1 ≠ c / 2`. -/
theorem roots_charpoly_lapQuotientMatrix {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (lapQuotientMatrix p c).charpoly.roots =
      0 ::ₘ ((Finset.univ.filter fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2).val.map
        fun i ↦ (p : ℝ) ^ (i.1 + 1) - 1) := by
  let S := Finset.univ.filter fun i : Fin (c - 1) ↦ i.1 + 1 ≠ c / 2
  have hP_monic :
      (∏ i ∈ S, (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmul_ne :
      Polynomial.X * ∏ i ∈ S, (Polynomial.X - Polynomial.C ((p : ℝ) ^ (i.1 + 1) - 1)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero hP_monic.ne_zero
  rw [charpoly_lapQuotientMatrix hc, Polynomial.roots_mul hmul_ne, Polynomial.roots_X,
    Polynomial.roots_prod _ _ hP_monic.ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]; rfl

/-! ### 3. Concrete Worked Quotient Matrix Examples (`(2, 6)` and `(2, 5)`) -/

/-- Explicit `5 × 5` adjacency quotient matrix `adjQuotientMatrix 2 6` for
$\Gamma(\mathbb{Z}_2[X] / \langle X^6 \rangle)$. -/
theorem adjQuotientMatrix_two_six :
    adjQuotientMatrix 2 6 =
      Matrix.of ![![0, 0, 0, 0, 1], ![0, 0, 0, 2, 1], ![0, 0, 3, 2, 1],
        ![0, 8, 4, 1, 1], ![16, 8, 4, 2, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjQuotientMatrix, stratumSize] <;> norm_num

/-- Explicit `5 × 5` convex $A_\alpha$ quotient matrix `convexAdjQuotientMatrix 2 6 α` for
$\Gamma(\mathbb{Z}_2[X] / \langle X^6 \rangle)$. -/
theorem convexAdjQuotientMatrix_two_six (α : ℝ) :
    convexAdjQuotientMatrix 2 6 α =
      Matrix.of ![![α, 0, 0, 0, 1 - α], ![0, 3 * α, 0, 2 * (1 - α), 1 - α],
        ![0, 0, 3 * α + 3, 2 * (1 - α), 1 - α],
        ![0, 8 * (1 - α), 4 * (1 - α), 13 * α + 1, 1 - α],
        ![16 * (1 - α), 8 * (1 - α), 4 * (1 - α), 2 * (1 - α), 30 * α]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [convexAdjQuotientMatrix, degQuotientMatrix, adjQuotientMatrix, stratumDeg,
      stratumSize] <;> ring

/-- Explicit `4 × 4` adjacency quotient matrix `adjQuotientMatrix 2 5` for
$\Gamma(\mathbb{Z}_2[X] / \langle X^5 \rangle)$. -/
theorem adjQuotientMatrix_two_five :
    adjQuotientMatrix 2 5 =
      Matrix.of ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 4, 1, 1], ![8, 4, 2, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjQuotientMatrix, stratumSize] <;> norm_num

/-- Explicit `4 × 4` convex $A_\alpha$ quotient matrix `convexAdjQuotientMatrix 2 5 α` for
$\Gamma(\mathbb{Z}_2[X] / \langle X^5 \rangle)$. -/
theorem convexAdjQuotientMatrix_two_five (α : ℝ) :
    convexAdjQuotientMatrix 2 5 α =
      Matrix.of ![![α, 0, 0, 1 - α], ![0, 3 * α, 2 * (1 - α), 1 - α],
        ![0, 4 * (1 - α), 5 * α + 1, 1 - α],
        ![8 * (1 - α), 4 * (1 - α), 2 * (1 - α), 14 * α]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [convexAdjQuotientMatrix, degQuotientMatrix, adjQuotientMatrix, stratumDeg,
      stratumSize] <;> ring

end TruncatedPoly

end Papers.arxiv_2604_03101
