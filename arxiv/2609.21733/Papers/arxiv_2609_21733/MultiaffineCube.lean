module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Vybiral, "An explicit counterexample to
   the Hinrichs--Vybiral conjecture", arXiv:2609.21733, https://arxiv.org/abs/2609.21733.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2609_21733.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Multiaffine Interpolation on the Hypercube and Vertex Values

Multiaffine interpolation on $[-1, 1]^d$, orthogonality of square-free monomials on
$\{-1, 1\}^d$, generating function and Newton's identities for elementary symmetric polynomials
at hypercube vertices, and exact vertex evaluations proving $0 \le P(y) \le 1$ on $[-1, 1]^7$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_21733.squareFreeMonomial`, `cubeVertex`, and `cubeWeight`: square-free
  monomials $p_S(y) = \prod_{j \in S} y_j$, hypercube vertices $\varepsilon \in \{-1, 1\}^d$,
  and multiaffine interpolation weights $\prod_{j=1}^d \frac{1 + \varepsilon_j y_j}{2}$.
- `Papers.arxiv_2609_21733.squareFreeMonomial_eq_sum_cubeWeight`, `elemSymm_eq_sum_cubeWeight`,
  and `counterexamplePoly_eq_sum_cubeWeight`: multiaffine interpolation on $[-1, 1]^d$
  (`\eqref{eq:interpolation}`).
- `Papers.arxiv_2609_21733.sum_cubeVertex_monomial_mul`: orthogonality of square-free monomials
  on $\{-1, 1\}^d$.
- `Papers.arxiv_2609_21733.cubeVertex_esymm_generating_poly` and `cubeVertex_newton_identity`:
  generating polynomial $\sum_{k=0}^d E_k(\varepsilon) t^k = (1 + t)^{d - r}(1 - t)^r$ and
  Newton's recurrence for $E_k(\varepsilon)$.
- `Papers.arxiv_2609_21733.counterexamplePoly_cubeVertex_eq`,
  `counterexamplePoly_nonneg_of_mem_cube`, and `counterexamplePoly_le_one_of_mem_cube`: the exact
  vertex formula $P(\varepsilon) = (r - 2)(r - 3)(r - 7)(r - 10) / 420$
  (`\eqref{eq:vertex-formula}`) and cube bounds $0 \le P(y) \le 1$.

## Source correspondence

- `HV_Conjecure.tex`, Section 2 and Section 4 (Items 3 and 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21733

open Finset Polynomial
open scoped BigOperators

section SquareFreeMonomialAndVertices

/-- The square-free monomial $p_S(y) = \prod_{j \in S} y_j$ attached to a subset
$S \subseteq \{1, \dots, d\}$. -/
def squareFreeMonomial {d : ℕ} (S : Finset (Fin d)) (y : Fin d → ℝ) : ℝ :=
  ∏ j ∈ S, y j

/-- Unfolding lemma for `squareFreeMonomial`. -/
theorem squareFreeMonomial_def {d : ℕ} (S : Finset (Fin d)) (y : Fin d → ℝ) :
    squareFreeMonomial S y = ∏ j ∈ S, y j := by
  simp [squareFreeMonomial]

@[simp]
theorem squareFreeMonomial_empty {d : ℕ} (y : Fin d → ℝ) :
    squareFreeMonomial ∅ y = 1 := by
  simp [squareFreeMonomial]

@[simp]
theorem squareFreeMonomial_singleton {d : ℕ} (j : Fin d) (y : Fin d → ℝ) :
    squareFreeMonomial {j} y = y j := by
  simp [squareFreeMonomial]

theorem squareFreeMonomial_insert {d : ℕ} {j : Fin d} {S : Finset (Fin d)} (hj : j ∉ S)
    (y : Fin d → ℝ) :
    squareFreeMonomial (insert j S) y = y j * squareFreeMonomial S y := by
  simp [squareFreeMonomial, Finset.prod_insert hj]

/-- Elementary symmetric polynomials as sums of square-free monomials. -/
theorem elemSymm_eq_sum_squareFreeMonomial {d : ℕ} (r : ℕ) (y : Fin d → ℝ) :
    elemSymm r y = ∑ S ∈ univ.powersetCard r, squareFreeMonomial S y := by
  rw [elemSymm_eq_sum_powersetCard]
  simp only [squareFreeMonomial_def]

/-- Embedding a Boolean sign vector $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}^d$ as a
vertex of $\{-1, 1\}^d$. -/
def cubeVertex {d : ℕ} (ε : Fin d → Bool) (j : Fin d) : ℝ :=
  if ε j then 1 else -1

@[simp]
theorem cubeVertex_true {d : ℕ} {ε : Fin d → Bool} {j : Fin d} (h : ε j = true) :
    cubeVertex ε j = 1 := by
  simp [cubeVertex, h]

@[simp]
theorem cubeVertex_false {d : ℕ} {ε : Fin d → Bool} {j : Fin d} (h : ε j = false) :
    cubeVertex ε j = -1 := by
  simp [cubeVertex, h]

@[simp]
theorem cubeVertex_sq {d : ℕ} (ε : Fin d → Bool) (j : Fin d) :
    cubeVertex ε j ^ 2 = 1 := by
  cases h : ε j <;> simp [h]

@[simp]
theorem cubeVertex_mul_self {d : ℕ} (ε : Fin d → Bool) (j : Fin d) :
    cubeVertex ε j * cubeVertex ε j = 1 := by
  cases h : ε j <;> simp [h]

@[simp]
theorem cubeVertex_abs {d : ℕ} (ε : Fin d → Bool) (j : Fin d) :
    |cubeVertex ε j| = 1 := by
  cases h : ε j <;> simp [h]

theorem cubeVertex_mem_Icc {d : ℕ} (ε : Fin d → Bool) (j : Fin d) :
    -1 ≤ cubeVertex ε j ∧ cubeVertex ε j ≤ 1 := by
  cases h : ε j <;> simp [h]

/-- The multiaffine interpolation weight $\prod_{j=1}^d \frac{1 + \varepsilon_j y_j}{2}$
associated to a vertex $\varepsilon \in \{-1, 1\}^d$ at $y \in \mathbb{R}^d$
(`\eqref{eq:interpolation}`). -/
noncomputable def cubeWeight {d : ℕ} (ε : Fin d → Bool) (y : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, (1 + cubeVertex ε j * y j) / 2

/-- Unfolding lemma for `cubeWeight`. -/
theorem cubeWeight_def {d : ℕ} (ε : Fin d → Bool) (y : Fin d → ℝ) :
    cubeWeight ε y = ∏ j : Fin d, (1 + cubeVertex ε j * y j) / 2 := by
  simp [cubeWeight]

end SquareFreeMonomialAndVertices

section MultiaffineInterpolation

/-- Each interpolation weight is nonnegative for every $y \in [-1, 1]^d$. -/
theorem cubeWeight_nonneg {d : ℕ} (ε : Fin d → Bool) {y : Fin d → ℝ}
    (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) :
    0 ≤ cubeWeight ε y := by
  rw [cubeWeight_def]
  refine Finset.prod_nonneg fun j _ => ?_
  obtain ⟨hlo, hhi⟩ := hy j
  cases hε : ε j
  · rw [cubeVertex_false hε]
    linarith
  · rw [cubeVertex_true hε]
    linarith

/-- The multiaffine interpolation weights on $\{-1, 1\}^d$ sum to $1$ for every
$y \in \mathbb{R}^d$. -/
theorem sum_cubeWeight_eq_one {d : ℕ} (y : Fin d → ℝ) :
    ∑ ε : Fin d → Bool, cubeWeight ε y = 1 := by
  simp only [cubeWeight_def, cubeVertex]
  rw [← Fintype.prod_sum fun j (b : Bool) => (1 + (if b then (1 : ℝ) else -1) * y j) / 2]
  refine Finset.prod_eq_one fun j _ => ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Multiaffine interpolation formula for any square-free monomial $p_S(y)$ on $\mathbb{R}^d$. -/
theorem squareFreeMonomial_eq_sum_cubeWeight {d : ℕ} (S : Finset (Fin d)) (y : Fin d → ℝ) :
    squareFreeMonomial S y =
      ∑ ε : Fin d → Bool, squareFreeMonomial S (cubeVertex ε) * cubeWeight ε y := by
  have hterm : ∀ ε : Fin d → Bool,
      squareFreeMonomial S (cubeVertex ε) * cubeWeight ε y =
        ∏ j : Fin d,
          (if j ∈ S then (if ε j then (1 : ℝ) else -1) else 1) *
            ((1 + (if ε j then (1 : ℝ) else -1) * y j) / 2) := by
    intro ε
    rw [squareFreeMonomial_def, cubeWeight_def, ← Finset.univ_inter S,
      ← Finset.prod_ite_mem univ S, ← Finset.prod_mul_distrib]
    simp only [cubeVertex, Finset.univ_inter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun j (b : Bool) =>
    (if j ∈ S then (if b then (1 : ℝ) else -1) else 1) *
      ((1 + (if b then (1 : ℝ) else -1) * y j) / 2)]
  rw [squareFreeMonomial_def, ← Finset.univ_inter S, ← Finset.prod_ite_mem univ S]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.univ_inter]
  by_cases hj : j ∈ S <;> simp [hj] <;> ring

/-- Multiaffine interpolation formula for the $r$-th elementary symmetric polynomial $E_r(y)$. -/
theorem elemSymm_eq_sum_cubeWeight {d : ℕ} (r : ℕ) (y : Fin d → ℝ) :
    elemSymm r y =
      ∑ ε : Fin d → Bool, elemSymm r (cubeVertex ε) * cubeWeight ε y := by
  simp only [elemSymm_eq_sum_squareFreeMonomial]
  calc
    ∑ S ∈ univ.powersetCard r, squareFreeMonomial S y
        = ∑ S ∈ univ.powersetCard r,
            ∑ ε : Fin d → Bool, squareFreeMonomial S (cubeVertex ε) * cubeWeight ε y := by
          refine Finset.sum_congr rfl fun S _ => squareFreeMonomial_eq_sum_cubeWeight S y
    _ = ∑ ε : Fin d → Bool,
          (∑ S ∈ univ.powersetCard r, squareFreeMonomial S (cubeVertex ε)) * cubeWeight ε y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.sum_mul]

/-- Multiaffine interpolation formula for $P(y)$ on $\mathbb{R}^7$ (`\eqref{eq:interpolation}`). -/
theorem counterexamplePoly_eq_sum_cubeWeight (y : Fin 7 → ℝ) :
    counterexamplePoly y =
      ∑ ε : Fin 7 → Bool, counterexamplePoly (cubeVertex ε) * cubeWeight ε y := by
  have h21 : (21 : ℝ) = ∑ ε : Fin 7 → Bool, 21 * cubeWeight ε y := by
    rw [← Finset.mul_sum, sum_cubeWeight_eq_one, mul_one]
  calc
    counterexamplePoly y
        = ((21 : ℝ) + 4 * elemSymm 2 y + 4 * elemSymm 3 y + elemSymm 4 y) / 280 :=
          counterexamplePoly_def y
    _ = ((∑ ε : Fin 7 → Bool, 21 * cubeWeight ε y) +
          4 * (∑ ε : Fin 7 → Bool, elemSymm 2 (cubeVertex ε) * cubeWeight ε y) +
          4 * (∑ ε : Fin 7 → Bool, elemSymm 3 (cubeVertex ε) * cubeWeight ε y) +
          (∑ ε : Fin 7 → Bool, elemSymm 4 (cubeVertex ε) * cubeWeight ε y)) / 280 := by
          rw [← h21, ← elemSymm_eq_sum_cubeWeight 2 y, ← elemSymm_eq_sum_cubeWeight 3 y,
            ← elemSymm_eq_sum_cubeWeight 4 y]
    _ = ∑ ε : Fin 7 → Bool, counterexamplePoly (cubeVertex ε) * cubeWeight ε y := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
            counterexamplePoly_def]
          refine Finset.sum_congr rfl fun ε _ => ?_
          ring

end MultiaffineInterpolation

section HypercubeOrthogonality

/-- Orthogonality of square-free monomials on $\{-1, 1\}^d$:
$\sum_{\varepsilon \in \{-1, 1\}^d} p_A(\varepsilon) p_B(\varepsilon) = 2^d \delta_{A, B}$
(Section 4, Item 3). -/
theorem sum_cubeVertex_monomial_mul {d : ℕ} (A B : Finset (Fin d)) :
    ∑ ε : Fin d → Bool,
      squareFreeMonomial A (cubeVertex ε) * squareFreeMonomial B (cubeVertex ε) =
        if A = B then (2 : ℝ) ^ d else 0 := by
  have hterm : ∀ ε : Fin d → Bool,
      squareFreeMonomial A (cubeVertex ε) * squareFreeMonomial B (cubeVertex ε) =
        ∏ j : Fin d,
          (if j ∈ A then (if ε j then (1 : ℝ) else -1) else 1) *
            (if j ∈ B then (if ε j then (1 : ℝ) else -1) else 1) := by
    intro ε
    rw [squareFreeMonomial_def, squareFreeMonomial_def, ← Finset.univ_inter A,
      ← Finset.univ_inter B, ← Finset.prod_ite_mem univ A, ← Finset.prod_ite_mem univ B,
      ← Finset.prod_mul_distrib]
    simp only [cubeVertex, Finset.univ_inter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun j (b : Bool) =>
    (if j ∈ A then (if b then (1 : ℝ) else -1) else 1) *
      (if j ∈ B then (if b then (1 : ℝ) else -1) else 1)]
  by_cases hAB : A = B
  · subst hAB
    simp only [↓reduceIte]
    have hprod :
        ∏ j : Fin d,
          ∑ b : Bool,
            (if j ∈ A then (if b then (1 : ℝ) else -1) else 1) *
              (if j ∈ A then (if b then (1 : ℝ) else -1) else 1) =
          ∏ _j : Fin d, (2 : ℝ) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      by_cases hj : j ∈ A <;> simp [hj] <;> ring
    simpa using hprod
  · simp only [hAB, ↓reduceIte]
    have hex : ∃ j : Fin d, ¬(j ∈ A ↔ j ∈ B) := by
      by_contra hall
      push Not at hall
      exact hAB (Finset.ext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    by_cases hA : j₀ ∈ A <;> by_cases hB : j₀ ∈ B
    · exact absurd ⟨fun _ => hB, fun _ => hA⟩ hj₀
    · simp [hA, hB]
    · simp [hA, hB]
    · exact absurd ⟨fun h => absurd h hA, fun h => absurd h hB⟩ hj₀

/-- Expansion of the interpolation kernel $\prod_{j=1}^d (1 + \varepsilon_j y_j)$ over all
square-free monomials (Section 4, Item 3). -/
theorem sum_squareFreeMonomial_mul_cubeVertex_eq {d : ℕ} (ε : Fin d → Bool) (y : Fin d → ℝ) :
    ∑ B : Finset (Fin d), squareFreeMonomial B y * squareFreeMonomial B (cubeVertex ε) =
      (2 : ℝ) ^ d * cubeWeight ε y := by
  have hpow : (univ : Finset (Finset (Fin d))) = (univ : Finset (Fin d)).powerset := by
    ext B
    simp
  rw [hpow, cubeWeight_def]
  have hprod2 :
      (2 : ℝ) ^ d * ∏ j : Fin d, (1 + cubeVertex ε j * y j) / 2 =
        ∏ j ∈ (univ : Finset (Fin d)), (y j * cubeVertex ε j + 1) := by
    have h2 : (2 : ℝ) ^ d = ∏ _j ∈ (univ : Finset (Fin d)), (2 : ℝ) := by simp
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hprod2, Finset.prod_add_one]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [squareFreeMonomial_def, Finset.prod_mul_distrib]

end HypercubeOrthogonality

section GeneratingFunctionAndNewton

/-- The number $r$ of coordinates of $\varepsilon \in \{-1, 1\}^d$ equal to $-1$. -/
def negCoordCount {d : ℕ} (ε : Fin d → Bool) : ℕ :=
  (univ.filter fun j => !ε j).card

/-- Unfolding lemma for `negCoordCount`. -/
theorem negCoordCount_def {d : ℕ} (ε : Fin d → Bool) :
    negCoordCount ε = (univ.filter fun j => !ε j).card := by
  simp [negCoordCount]

theorem negCoordCount_le {d : ℕ} (ε : Fin d → Bool) :
    negCoordCount ε ≤ d := by
  simpa [negCoordCount_def] using Finset.card_filter_le (univ : Finset (Fin d)) (fun j => !ε j)

theorem posCoordCount_eq_sub {d : ℕ} (ε : Fin d → Bool) :
    (univ.filter fun j => ε j = true).card = d - negCoordCount ε := by
  have hsum := Finset.sum_filter_add_sum_filter_not
    (univ : Finset (Fin d)) (fun j => ε j = true) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
  have hneg :
      (univ.filter fun j : Fin d => ¬(ε j = true)).card = negCoordCount ε := by
    rw [negCoordCount_def]
    congr 1
  rw [hneg] at hsum
  exact Nat.eq_sub_of_add_eq hsum

/-- Generating polynomial identity for elementary symmetric polynomials at a hypercube vertex:
$\sum_{k=0}^d E_k(\varepsilon) t^k = (1 + t)^{d - r} (1 - t)^r$ (Section 2). -/
theorem cubeVertex_esymm_generating_poly {d : ℕ} (ε : Fin d → Bool) :
    ∑ k ∈ range (d + 1), monomial k (elemSymm k (cubeVertex ε)) =
      (1 + X) ^ (d - negCoordCount ε) * (1 - X) ^ negCoordCount ε := by
  have hlhs :
      ∏ j ∈ (univ : Finset (Fin d)), (C (cubeVertex ε j) * X + 1) =
        ∑ k ∈ range (d + 1), monomial k (elemSymm k (cubeVertex ε)) := by
    rw [Finset.prod_add_one]
    have hmon : ∀ S ∈ (univ : Finset (Fin d)).powerset,
        ∏ j ∈ S, (C (cubeVertex ε j) * X : ℝ[X]) =
          monomial S.card (∏ j ∈ S, cubeVertex ε j) := by
      intro S _
      simp only [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [Finset.sum_congr rfl hmon]
    have hfiber :
        ∑ S ∈ (univ : Finset (Fin d)).powerset,
          monomial S.card (∏ j ∈ S, cubeVertex ε j) =
          ∑ k ∈ range (d + 1),
            ∑ S ∈ (univ : Finset (Fin d)).powerset with S.card = k,
              monomial S.card (∏ j ∈ S, cubeVertex ε j) := by
      refine (Finset.sum_fiberwise_of_maps_to
        (g := fun S : Finset (Fin d) => S.card) (fun S _ => ?_) _).symm
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa using Finset.card_le_univ S
    rw [hfiber]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpc :
        (univ : Finset (Fin d)).powersetCard k =
          (univ : Finset (Fin d)).powerset.filter (fun S => S.card = k) :=
      Finset.powersetCard_eq_filter
    rw [elemSymm_eq_sum_powersetCard, hpc, map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = k := (Finset.mem_filter.mp hS).2
    rw [hcard]
  have hrhs :
      ∏ j ∈ (univ : Finset (Fin d)), (C (cubeVertex ε j) * X + 1) =
        (1 + X) ^ (d - negCoordCount ε) * (1 - X) ^ negCoordCount ε := by
    rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin d)) (fun j => ε j = true)]
    have hpos :
        ∏ j ∈ univ.filter (fun j : Fin d => ε j = true), (C (cubeVertex ε j) * X + 1) =
          (1 + X) ^ (d - negCoordCount ε) := by
      have h1 :
          ∏ j ∈ univ.filter (fun j : Fin d => ε j = true), (C (cubeVertex ε j) * X + 1) =
            ∏ _j ∈ univ.filter (fun j : Fin d => ε j = true), (1 + X) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hε : ε j = true := (Finset.mem_filter.mp hj).2
        rw [cubeVertex_true hε, map_one, one_mul, add_comm]
      rw [h1, Finset.prod_const, posCoordCount_eq_sub]
    have hneg :
        ∏ j ∈ univ.filter (fun j : Fin d => ¬(ε j = true)), (C (cubeVertex ε j) * X + 1) =
          (1 - X) ^ negCoordCount ε := by
      have h1 :
          ∏ j ∈ univ.filter (fun j : Fin d => ¬(ε j = true)), (C (cubeVertex ε j) * X + 1) =
            ∏ _j ∈ univ.filter (fun j : Fin d => ¬(ε j = true)), (1 - X) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hε : ε j = false := by
          have := (Finset.mem_filter.mp hj).2
          cases h : ε j <;> simp_all
        rw [cubeVertex_false hε, map_neg, map_one, neg_one_mul, add_comm, sub_eq_add_neg]
      have hcard : (univ.filter (fun j : Fin d => ¬(ε j = true))).card = negCoordCount ε := by
        rw [negCoordCount_def]
        congr 1
      rw [h1, Finset.prod_const, hcard]
    rw [hpos, hneg]
  exact hlhs.symm.trans hrhs

/-- Power sums at a hypercube vertex:
$\pi_k(\varepsilon) = \sum_{j=1}^d \varepsilon_j^k$ equals $d$ for even $k$ and $d - 2r$ for
odd $k$ (Section 4, Item 4). -/
theorem sum_cubeVertex_pow {d : ℕ} (ε : Fin d → Bool) (k : ℕ) :
    ∑ j : Fin d, cubeVertex ε j ^ k =
      if Even k then (d : ℝ) else (d : ℝ) - 2 * (negCoordCount ε : ℝ) := by
  split_ifs with hk
  · obtain ⟨m, hm⟩ := hk
    subst hm
    have hterm : ∀ j : Fin d, cubeVertex ε j ^ (m + m) = 1 := by
      intro j
      rw [← two_mul, pow_mul, cubeVertex_sq, one_pow]
    simp [hterm]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    obtain ⟨m, hm⟩ := hodd
    subst hm
    have hterm : ∀ j : Fin d, cubeVertex ε j ^ (2 * m + 1) = if ε j then 1 else -1 := by
      intro j
      rw [pow_succ, pow_mul, cubeVertex_sq, one_pow, one_mul, cubeVertex]
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin d)) (fun j => ε j = true)]
    have hpos :
        ∑ j ∈ univ.filter (fun j : Fin d => ε j = true),
          (if ε j then (1 : ℝ) else -1) = (d - negCoordCount ε : ℕ) := by
      have h1 :
          ∑ j ∈ univ.filter (fun j : Fin d => ε j = true),
            (if ε j then (1 : ℝ) else -1) =
            ∑ _j ∈ univ.filter (fun j : Fin d => ε j = true), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hε : ε j = true := (Finset.mem_filter.mp hj).2
        simp [hε]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, posCoordCount_eq_sub]
    have hneg :
        ∑ j ∈ univ.filter (fun j : Fin d => ¬(ε j = true)),
          (if ε j then (1 : ℝ) else -1) = -(negCoordCount ε : ℝ) := by
      have h1 :
          ∑ j ∈ univ.filter (fun j : Fin d => ¬(ε j = true)),
            (if ε j then (1 : ℝ) else -1) =
            ∑ _j ∈ univ.filter (fun j : Fin d => ¬(ε j = true)), (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hε : ¬(ε j = true) := (Finset.mem_filter.mp hj).2
        simp [hε]
      have hcard : (univ.filter (fun j : Fin d => ¬(ε j = true))).card = negCoordCount ε := by
        rw [negCoordCount_def]
        congr 1
      rw [h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_neg_one]
    rw [hpos, hneg, Nat.cast_sub (negCoordCount_le ε)]
    ring

/-- Newton's recurrence for elementary symmetric polynomials evaluated at $y \in \mathbb{R}^d$,
derived from `MvPolynomial.mul_esymm_eq_sum`. -/
theorem elemSymm_newton_identity {d : ℕ} (y : Fin d → ℝ) (k : ℕ) :
    (k : ℝ) * elemSymm k y =
      ∑ i ∈ Icc 1 k, (-1 : ℝ) ^ (i - 1) * elemSymm (k - i) y * (∑ j : Fin d, y j ^ i) := by
  have heval : ∀ r : ℕ,
      MvPolynomial.eval y (MvPolynomial.esymm (Fin d) ℝ r) = elemSymm r y := by
    intro r
    rw [elemSymm_eq_sum_powersetCard]
    simp [MvPolynomial.esymm, map_sum, map_prod]
  have hmv := congrArg (MvPolynomial.eval y) (MvPolynomial.mul_esymm_eq_sum (Fin d) ℝ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
    MvPolynomial.eval_X, heval] at hmv
  rw [hmv, Finset.mul_sum]
  refine Finset.sum_bij (fun a _ => k - a.1) ?_ ?_ ?_ ?_
  · intro a ha
    have hlt : a.1 < k := (Finset.mem_filter.mp ha).2
    rw [Finset.mem_Icc]
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁.1 + a₁.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₁).1
    have h2 : a₂.1 + a₂.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₂).1
    have hlt1 : a₁.1 < k := (Finset.mem_filter.mp ha₁).2
    have hlt2 : a₂.1 < k := (Finset.mem_filter.mp ha₂).2
    ext <;> omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨(k - i, i), ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨by omega, by omega⟩
  · intro a ha
    have hsum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
    have hlt : a.1 < k := (Finset.mem_filter.mp ha).2
    have hsub1 : k - (k - a.1) = a.1 := by omega
    have hsub2 : k - a.1 = a.2 := by omega
    rw [hsub1, hsub2]
    have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ a.1 = (-1 : ℝ) ^ (a.2 - 1) := by
      have hexp : (k + 1) + a.1 = (a.2 - 1) + 2 * (a.1 + 1) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    calc
      (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ a.1 * elemSymm a.1 y * ∑ j : Fin d, y j ^ a.2)
          = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ a.1) * elemSymm a.1 y *
              ∑ j : Fin d, y j ^ a.2 := by ring
      _ = (-1 : ℝ) ^ (a.2 - 1) * elemSymm a.1 y * ∑ j : Fin d, y j ^ a.2 := by rw [hsign]

/-- Newton's recurrence for elementary symmetric polynomials at a hypercube vertex
(Section 4, Item 4). -/
theorem cubeVertex_newton_identity {d : ℕ} (ε : Fin d → Bool) (k : ℕ) :
    (k : ℝ) * elemSymm k (cubeVertex ε) =
      ∑ i ∈ Icc 1 k,
        (-1 : ℝ) ^ (i - 1) * elemSymm (k - i) (cubeVertex ε) *
          (if Even i then (d : ℝ) else (d : ℝ) - 2 * (negCoordCount ε : ℝ)) := by
  rw [elemSymm_newton_identity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_cubeVertex_pow]

/-- Explicit value $E_1(\varepsilon) = d - 2r$ from Newton's identity. -/
theorem cubeVertex_elemSymm_one {d : ℕ} (ε : Fin d → Bool) :
    elemSymm 1 (cubeVertex ε) = (d : ℝ) - 2 * (negCoordCount ε : ℝ) := by
  have h := cubeVertex_newton_identity ε 1
  have hIcc : (Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  have hodd : ¬Even (1 : ℕ) := by decide
  simp only [Nat.cast_one, one_mul, tsub_self, pow_zero, elemSymm_zero, hodd, ↓reduceIte] at h
  exact h

/-- Explicit value $2 E_2(\varepsilon) = (d - 2r)^2 - d$ from Newton's identity. -/
theorem cubeVertex_two_mul_elemSymm_two {d : ℕ} (ε : Fin d → Bool) :
    2 * elemSymm 2 (cubeVertex ε) = ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 - (d : ℝ) := by
  have h := cubeVertex_newton_identity ε 2
  have hIcc : (Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  have h1 : ¬Even (1 : ℕ) := by decide
  have h2 : Even (2 : ℕ) := by decide
  simp only [Nat.cast_ofNat, h1, h2, ↓reduceIte] at h
  norm_num at h
  rw [cubeVertex_elemSymm_one] at h
  linarith

/-- Explicit value $6 E_3(\varepsilon) = (d - 2r)^3 - (3d - 2)(d - 2r)$ from Newton's identity. -/
theorem cubeVertex_six_mul_elemSymm_three {d : ℕ} (ε : Fin d → Bool) :
    6 * elemSymm 3 (cubeVertex ε) =
      ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 3 -
        (3 * (d : ℝ) - 2) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) := by
  have h := cubeVertex_newton_identity ε 3
  have hIcc : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h
  have h1 : ¬Even (1 : ℕ) := by decide
  have h2 : Even (2 : ℕ) := by decide
  have h3 : ¬Even (3 : ℕ) := by decide
  simp only [Nat.cast_ofNat, h1, h2, h3, ↓reduceIte] at h
  norm_num at h
  have he1 := cubeVertex_elemSymm_one ε
  have he2 := cubeVertex_two_mul_elemSymm_two ε
  calc
    6 * elemSymm 3 (cubeVertex ε)
        = 2 * (3 * elemSymm 3 (cubeVertex ε)) := by ring
    _ = (2 * elemSymm 2 (cubeVertex ε)) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) -
          2 * elemSymm 1 (cubeVertex ε) * (d : ℝ) +
          2 * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) := by
          rw [h]
          ring
    _ = (((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 - (d : ℝ)) *
          ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) -
          2 * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) * (d : ℝ) +
          2 * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) := by
          rw [he2, he1]
    _ = ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 3 -
          (3 * (d : ℝ) - 2) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) := by
          ring

/-- Explicit value
$24 E_4(\varepsilon) = (d - 2r)^4 - (6d - 8)(d - 2r)^2 + (3d^2 - 6d)$ from Newton's identity. -/
theorem cubeVertex_twentyFour_mul_elemSymm_four {d : ℕ} (ε : Fin d → Bool) :
    24 * elemSymm 4 (cubeVertex ε) =
      ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 4 -
        (6 * (d : ℝ) - 8) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 +
        (3 * (d : ℝ) ^ 2 - 6 * (d : ℝ)) := by
  have h := cubeVertex_newton_identity ε 4
  have hIcc : (Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at h
  have h1 : ¬Even (1 : ℕ) := by decide
  have h2 : Even (2 : ℕ) := by decide
  have h3 : ¬Even (3 : ℕ) := by decide
  have h4 : Even (4 : ℕ) := by decide
  simp only [Nat.cast_ofNat, h1, h2, h3, h4, ↓reduceIte] at h
  norm_num at h
  have he1 := cubeVertex_elemSymm_one ε
  have he2 := cubeVertex_two_mul_elemSymm_two ε
  have he3 := cubeVertex_six_mul_elemSymm_three ε
  calc
    24 * elemSymm 4 (cubeVertex ε)
        = 6 * (4 * elemSymm 4 (cubeVertex ε)) := by ring
    _ = (6 * elemSymm 3 (cubeVertex ε)) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) -
          3 * (2 * elemSymm 2 (cubeVertex ε)) * (d : ℝ) +
          6 * elemSymm 1 (cubeVertex ε) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) -
          6 * (d : ℝ) := by
          rw [h]
          ring
    _ = (((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 3 -
          (3 * (d : ℝ) - 2) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ))) *
          ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) -
          3 * (((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 - (d : ℝ)) * (d : ℝ) +
          6 * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) *
          ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) - 6 * (d : ℝ) := by
          rw [he3, he2, he1]
    _ = ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 4 -
          (6 * (d : ℝ) - 8) * ((d : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 +
          (3 * (d : ℝ) ^ 2 - 6 * (d : ℝ)) := by
          ring

end GeneratingFunctionAndNewton

section VertexFormulaAndCubeBounds

/-- Exact formula for $P(\varepsilon)$ at any hypercube vertex $\varepsilon \in \{-1, 1\}^7$
in terms of the number $r$ of $-1$ coordinates (`\eqref{eq:vertex-formula}`):
$P(\varepsilon) = \frac{(r - 2)(r - 3)(r - 7)(r - 10)}{420}$. -/
theorem counterexamplePoly_cubeVertex_eq (ε : Fin 7 → Bool) :
    counterexamplePoly (cubeVertex ε) =
      (((negCoordCount ε : ℝ) - 2) * ((negCoordCount ε : ℝ) - 3) *
        ((negCoordCount ε : ℝ) - 7) * ((negCoordCount ε : ℝ) - 10)) / 420 := by
  rw [counterexamplePoly_def]
  have he2 : 2 * elemSymm 2 (cubeVertex ε) =
      ((7 : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 - 7 := by
    simpa using cubeVertex_two_mul_elemSymm_two ε
  have he3 : 6 * elemSymm 3 (cubeVertex ε) =
      ((7 : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 3 -
        19 * ((7 : ℝ) - 2 * (negCoordCount ε : ℝ)) := by
    have h := cubeVertex_six_mul_elemSymm_three ε
    norm_num at h
    linarith
  have he4 : 24 * elemSymm 4 (cubeVertex ε) =
      ((7 : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 4 -
        34 * ((7 : ℝ) - 2 * (negCoordCount ε : ℝ)) ^ 2 + 105 := by
    have h := cubeVertex_twentyFour_mul_elemSymm_four ε
    norm_num at h
    linarith
  have h24 :
      24 * (21 + 4 * elemSymm 2 (cubeVertex ε) + 4 * elemSymm 3 (cubeVertex ε) +
        elemSymm 4 (cubeVertex ε)) =
        504 + 48 * (2 * elemSymm 2 (cubeVertex ε)) + 16 * (6 * elemSymm 3 (cubeVertex ε)) +
          24 * elemSymm 4 (cubeVertex ε) := by
    ring
  rw [he2, he3, he4] at h24
  linarith

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_zero {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 0) :
    counterexamplePoly (cubeVertex ε) = 1 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_one {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 1) :
    counterexamplePoly (cubeVertex ε) = 9 / 35 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_two {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 2) :
    counterexamplePoly (cubeVertex ε) = 0 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_three {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 3) :
    counterexamplePoly (cubeVertex ε) = 0 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_four {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 4) :
    counterexamplePoly (cubeVertex ε) = 3 / 35 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_five {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 5) :
    counterexamplePoly (cubeVertex ε) = 1 / 7 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_six {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 6) :
    counterexamplePoly (cubeVertex ε) = 4 / 35 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

theorem counterexamplePoly_cubeVertex_of_negCoordCount_eq_seven {ε : Fin 7 → Bool}
    (h : negCoordCount ε = 7) :
    counterexamplePoly (cubeVertex ε) = 0 := by
  rw [counterexamplePoly_cubeVertex_eq, h]
  norm_num

/-- Nonnegativity of $P(\varepsilon)$ at every vertex $\varepsilon \in \{-1, 1\}^7$. -/
theorem counterexamplePoly_cubeVertex_nonneg (ε : Fin 7 → Bool) :
    0 ≤ counterexamplePoly (cubeVertex ε) := by
  have hle : negCoordCount ε ≤ 7 := negCoordCount_le ε
  rw [counterexamplePoly_cubeVertex_eq]
  interval_cases h : negCoordCount ε <;> norm_num

/-- Upper bound $P(\varepsilon) \le 1$ at every vertex $\varepsilon \in \{-1, 1\}^7$. -/
theorem counterexamplePoly_cubeVertex_le_one (ε : Fin 7 → Bool) :
    counterexamplePoly (cubeVertex ε) ≤ 1 := by
  have hle : negCoordCount ε ≤ 7 := negCoordCount_le ε
  rw [counterexamplePoly_cubeVertex_eq]
  interval_cases h : negCoordCount ε <;> norm_num

/-- Pointwise nonnegativity $P(y) \ge 0$ for every $y \in [-1, 1]^7$ (Section 2). -/
theorem counterexamplePoly_nonneg_of_mem_cube {y : Fin 7 → ℝ}
    (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) :
    0 ≤ counterexamplePoly y := by
  rw [counterexamplePoly_eq_sum_cubeWeight]
  exact Finset.sum_nonneg fun ε _ =>
    mul_nonneg (counterexamplePoly_cubeVertex_nonneg ε) (cubeWeight_nonneg ε hy)

/-- Upper bound $P(y) \le 1$ for every $y \in [-1, 1]^7$. -/
theorem counterexamplePoly_le_one_of_mem_cube {y : Fin 7 → ℝ}
    (hy : ∀ j, -1 ≤ y j ∧ y j ≤ 1) :
    counterexamplePoly y ≤ 1 := by
  rw [counterexamplePoly_eq_sum_cubeWeight]
  calc
    ∑ ε : Fin 7 → Bool, counterexamplePoly (cubeVertex ε) * cubeWeight ε y
        ≤ ∑ ε : Fin 7 → Bool, 1 * cubeWeight ε y := by
          refine Finset.sum_le_sum fun ε _ => ?_
          exact mul_le_mul_of_nonneg_right (counterexamplePoly_cubeVertex_le_one ε)
            (cubeWeight_nonneg ε hy)
    _ = 1 := by
          simp only [one_mul, sum_cubeWeight_eq_one]

end VertexFormulaAndCubeBounds

end Papers.arxiv_2609_21733
