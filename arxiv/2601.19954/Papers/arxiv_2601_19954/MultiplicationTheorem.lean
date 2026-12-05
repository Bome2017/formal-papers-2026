module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Shilton, "A General Multiplication
   Theorem for Multivariate Hermite Polynomials", arXiv:2601.19954 (v1),
   https://arxiv.org/abs/2601.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19954.KroneckerMultiIndex
public import Papers.arxiv_2601_19954.MultivariateHermite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# General Multiplication Theorem for Multivariate Hermite Polynomials

This module formalizes Section 3 (`\label{eq:mainresult}`, Eq. `(2)`) of Alistair Shilton,
*A General Multiplication Theorem for Multivariate Hermite Polynomials* (`arXiv:2601.19954v1`),
expressing `H_k(\Lambda^T x; \Sigma)` as a linear combination of `H_q(x; \Upsilon)` for symmetric
positive definite covariance matrices `\Sigma \in \mathbb{R}^{n \times n}` and
`\Upsilon \in \mathbb{R}^{m \times m}` and `\Lambda \in \mathbb{R}^{m \times n}`.

In addition to the generating-function exponent splitting, Kronecker series expansions, and
grouped homogeneous tensor-power identity, this module records both the
literal coefficient `paperMultCoeff` written in Eq. `(2)` of `arXiv:2601.19954v1` and the sharp
symmetrized coefficient `multCoeff` summing over all multi-index tuples of histogram `k`, together
with explicit counterexamples to the two discrepancies in Eq. `(2)` (`\tilde{\Lambda}` matrix
order and unsymmetrized `I_n^{\mkron k \tsp}` projection) and a joint non-vacuity witness on
non-diagonal `2 \times 2` positive definite matrices.

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19954

open Matrix
open scoped BigOperators NNReal ENNReal

/-! ### 1. Tuple-Count Histogram and Multiplication Coefficients -/

/-- Histogram `tupleCount α : Fin n → ℕ` counting occurrences of each coordinate `j : Fin n` in a
multi-index tuple `α : Fin d → Fin n`. -/
def tupleCount {n d : ℕ} (α : Fin d → Fin n) (j : Fin n) : ℕ :=
  Finset.card {r ∈ (Finset.univ : Finset (Fin d)) | α r = j}

/-- Unapplied definitional equation for `tupleCount`. -/
theorem tupleCount_def {n d : ℕ} (α : Fin d → Fin n) :
    tupleCount α = fun j ↦ Finset.card {r ∈ (Finset.univ : Finset (Fin d)) | α r = j} := by
  delta tupleCount
  rfl

/-- Applied definitional equation for `tupleCount`. -/
@[simp]
theorem tupleCount_apply {n d : ℕ} (α : Fin d → Fin n) (j : Fin n) :
    tupleCount α j = Finset.card {r ∈ (Finset.univ : Finset (Fin d)) | α r = j} := by
  delta tupleCount
  rfl

/-- The total degree `|tupleCount α|` of the histogram of `α : Fin d → Fin n` equals `d`. -/
theorem multiIndexAbs_tupleCount {n d : ℕ} (α : Fin d → Fin n) :
    multiIndexAbs (tupleCount α) = d := by
  rw [multiIndexAbs_def]
  simp only [tupleCount_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Evaluating `t^{\otimes d}` at a tuple `α : Fin d → Fin n` depends only on its histogram:
`(t^{\otimes d})_\alpha = t^{\mathrm{tupleCount}(\alpha)}`. -/
theorem vecKronPow_eq_multiIndexPow_tupleCount {n d : ℕ} (t : Fin n → ℝ) (α : Fin d → Fin n) :
    vecKronPow t d α = multiIndexPow t (tupleCount α) := by
  rw [vecKronPow_apply, multiIndexPow_def]
  have hfiber :
      (∏ r : Fin d, t (α r)) =
        ∏ j : Fin n, ∏ r ∈ (Finset.univ.filter fun r : Fin d ↦ α r = j), t (α r) := by
    symm
    exact Finset.prod_fiberwise_of_maps_to (fun r _ ↦ Finset.mem_univ (α r)) (fun r ↦ t (α r))
  rw [hfiber]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hconst :
      (∏ r ∈ (Finset.univ.filter fun r : Fin d ↦ α r = j), t (α r)) =
        ∏ _r ∈ (Finset.univ.filter fun r : Fin d ↦ α r = j), t j := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hconst, Finset.prod_const, tupleCount_apply]

/-- Index arithmetic `a + 2 * ((b - a) / 2) = b` when `a ≤ b` and `b - a` is even. -/
theorem multCoeff_index_eq {a b : ℕ} (h : a ≤ b ∧ Even (b - a)) :
    a + 2 * ((b - a) / 2) = b := by
  rcases h with ⟨hle, r, hr⟩
  omega

/-- The paper's literal multiplication coefficient `T_{k,q}(\tilde{\Lambda}; \Sigma, \Upsilon)`
written in Eq. `(2)` (`paper.tex:188–204, 884–900`), projecting onto the single canonical tuple
`canonicalMultiIndexTuple k` via `I_n^{\mkron k \tsp}`. -/
noncomputable def paperMultCoeff {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q) then
    let i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
    ((multiIndexFactorial k : ℝ) /
      ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
      ∑ α : Fin (multiIndexAbs k) → Fin n,
        colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k α *
          kronVecProd (colKronPow Ltilde q) (vecMatKronPow (Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹) i)
            (α ∘ finCongr (multCoeff_index_eq h))
  else 0

/-- Definitional equation for `paperMultCoeff`. -/
theorem paperMultCoeff_def {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) :
    paperMultCoeff k q Ltilde S U =
      if h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q) then
        let i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
        ((multiIndexFactorial k : ℝ) /
          ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          ∑ α : Fin (multiIndexAbs k) → Fin n,
            colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k α *
              kronVecProd (colKronPow Ltilde q) (vecMatKronPow (Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹) i)
                (α ∘ finCongr (multCoeff_index_eq h))
      else 0 := by
  delta paperMultCoeff
  rfl

/-- `paperMultCoeff` vanishes outside `|q| ≤ |k|` with `|k| - |q|` even. -/
@[simp]
theorem paperMultCoeff_of_not {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ)
    (h : ¬ (multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q))) :
    paperMultCoeff k q Ltilde S U = 0 := by
  rw [paperMultCoeff_def, dite_eq_right_iff]
  exact fun h' ↦ False.elim (h h')

/-- Evaluation of `paperMultCoeff` when `|q| ≤ |k|` and `|k| - |q|` is even. -/
theorem paperMultCoeff_of_even {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ)
    (h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q)) :
    paperMultCoeff k q Ltilde S U =
      ((multiIndexFactorial k : ℝ) /
        ((2 : ℝ) ^ ((multiIndexAbs k - multiIndexAbs q) / 2) *
          (multiIndexFactorial q : ℝ) *
          (((multiIndexAbs k - multiIndexAbs q) / 2).factorial : ℝ))) *
        ∑ α : Fin (multiIndexAbs k) → Fin n,
          colKronPow (1 : Matrix (Fin n) (Fin n) ℝ) k α *
            kronVecProd (colKronPow Ltilde q)
              (vecMatKronPow (Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹)
                ((multiIndexAbs k - multiIndexAbs q) / 2))
              (α ∘ finCongr (multCoeff_index_eq h)) := by
  rw [paperMultCoeff_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Sharp repaired multiplication coefficient `T_{k,q}(\tilde{\Lambda}; \Sigma, \Upsilon)`,
summing over all multi-index tuples `α : Fin |k| → Fin n` whose histogram `tupleCount α` equals
`k`. -/
noncomputable def multCoeff {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q) then
    let i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
    ((multiIndexFactorial k : ℝ) /
      ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
      ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
        tupleCount α = k},
        kronVecProd (colKronPow Ltilde q) (vecMatKronPow (Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹) i)
          (α ∘ finCongr (multCoeff_index_eq h))
  else 0

/-- Definitional equation for `multCoeff`. -/
theorem multCoeff_def {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) :
    multCoeff k q Ltilde S U =
      if h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q) then
        let i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
        ((multiIndexFactorial k : ℝ) /
          ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
            tupleCount α = k},
            kronVecProd (colKronPow Ltilde q) (vecMatKronPow (Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹) i)
              (α ∘ finCongr (multCoeff_index_eq h))
      else 0 := by
  delta multCoeff
  rfl

/-- `multCoeff` vanishes outside `|q| ≤ |k|` with `|k| - |q|` even. -/
@[simp]
theorem multCoeff_of_not {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ)
    (h : ¬ (multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q))) :
    multCoeff k q Ltilde S U = 0 := by
  rw [multCoeff_def, dite_eq_right_iff]
  exact fun h' ↦ False.elim (h h')

/-- Evaluation of `multCoeff` when `|q| ≤ |k|` and `|k| - |q|` is even. -/
theorem multCoeff_of_even {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ)
    (h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q)) :
    multCoeff k q Ltilde S U =
      ((multiIndexFactorial k : ℝ) /
        ((2 : ℝ) ^ ((multiIndexAbs k - multiIndexAbs q) / 2) *
          (multiIndexFactorial q : ℝ) *
          (((multiIndexAbs k - multiIndexAbs q) / 2).factorial : ℝ))) *
        ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
          tupleCount α = k},
          kronVecProd (colKronPow Ltilde q)
            (vecMatKronPow (Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹)
              ((multiIndexAbs k - multiIndexAbs q) / 2))
            (α ∘ finCongr (multCoeff_index_eq h)) := by
  rw [multCoeff_def, dite_eq_left_of_eq_true (eq_true h)]

/-- In dimension `n = 1`, there is a unique tuple in `Fin |k| → Fin 1`, so `multCoeff` and
`paperMultCoeff` agree identically. -/
theorem multCoeff_eq_paperMultCoeff_of_finOne {m : ℕ} (k : Fin 1 → ℕ) (q : Fin m → ℕ)
    (Ltilde : Matrix (Fin 1) (Fin m) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) :
    multCoeff k q Ltilde S U = paperMultCoeff k q Ltilde S U := by
  by_cases h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q)
  · rw [multCoeff_of_even k q Ltilde S U h, paperMultCoeff_of_even k q Ltilde S U h]
    congr 1
    have hfilter :
        ({α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin 1)) |
          tupleCount α = k}) = Finset.univ := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 : multiIndexAbs (tupleCount α) = tupleCount α 0 := by
        rw [multiIndexAbs_def (tupleCount α), Fin.sum_univ_one]
      have h2 : multiIndexAbs k = k 0 := by
        rw [multiIndexAbs_def k, Fin.sum_univ_one]
      have h0 : tupleCount α 0 = k 0 := by
        calc
          tupleCount α 0 = multiIndexAbs (tupleCount α) := h1.symm
          _ = multiIndexAbs k := multiIndexAbs_tupleCount α
          _ = k 0 := h2
      ext j
      fin_cases j
      exact h0
    rw [hfilter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hα : α = canonicalMultiIndexTuple k := Subsingleton.elim _ _
    rw [colKronPow_one_apply, ite_eq_left hα, one_mul]
  · rw [multCoeff_of_not k q Ltilde S U h, paperMultCoeff_of_not k q Ltilde S U h]

/-! ### 2. Generating-Function Exponent Splitting and Kronecker Expansions -/

private theorem add_two_mul_div_two_of_le_even {a b : ℕ} (hle : a ≤ b) (heven : Even (b - a)) :
    a + 2 * ((b - a) / 2) = b := by
  obtain ⟨r, hr⟩ := heven
  omega

private theorem posDef_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hM.isHermitian

private theorem posDef_inv_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (M⁻¹).IsSymm :=
  (posDef_isSymm hM).inv

private theorem posDef_inv_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private theorem dotProduct_transpose_mulVec {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private theorem ltilde_transpose_mulVec {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (t : Fin n → ℝ) :
    (S⁻¹ * Lᵀ * U)ᵀ *ᵥ t = U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t)) := by
  have htr : (S⁻¹ * Lᵀ * U)ᵀ = U * (L * S⁻¹) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (posDef_isSymm hU).eq, (posDef_inv_isSymm hS).eq]
  rw [htr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Exponential generating-function quadratic splitting (`paper.tex:409–455`):
`tᵀ \Sigma^{-1} \Lambda^T x - \frac{1}{2} tᵀ \Sigma^{-1} t` splits into the `\tilde{t}` Hermite
generating exponent plus `\frac{1}{2} tᵀ (\tilde{\Lambda} \Upsilon^{-1} \tilde{\Lambda}^T -
\Sigma^{-1}) t`, where `\tilde{\Lambda} = \Sigma^{-1} \Lambda^T \Upsilon` and
`\tilde{t} = \Upsilon \Lambda \Sigma^{-1} t`. -/
theorem generating_exponent_split {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (t : Fin n → ℝ) :
    let Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
    let tTilde : Fin m → ℝ := U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t))
    let C : Matrix (Fin n) (Fin n) ℝ := Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹
    t ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) - (1 / 2 : ℝ) * (t ⬝ᵥ (S⁻¹ *ᵥ t)) =
      (tTilde ⬝ᵥ (U⁻¹ *ᵥ x) - (1 / 2 : ℝ) * (tTilde ⬝ᵥ (U⁻¹ *ᵥ tTilde))) +
        (1 / 2 : ℝ) * (t ⬝ᵥ (C *ᵥ t)) := by
  dsimp only
  set Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
  set tTilde : Fin m → ℝ := U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t))
  have hLtr : Ltildeᵀ *ᵥ t = tTilde := ltilde_transpose_mulVec hS hU L t
  have hlin : tTilde ⬝ᵥ (U⁻¹ *ᵥ x) = t ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) := by
    calc
      tTilde ⬝ᵥ (U⁻¹ *ᵥ x) = ((U⁻¹)ᵀ *ᵥ tTilde) ⬝ᵥ x :=
        dotProduct_transpose_mulVec U⁻¹ tTilde x
      _ = (U⁻¹ *ᵥ (U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t)))) ⬝ᵥ x := by
        rw [(posDef_inv_isSymm hU).eq]
      _ = ((U⁻¹ * U) *ᵥ (L *ᵥ (S⁻¹ *ᵥ t))) ⬝ᵥ x := by
        rw [Matrix.mulVec_mulVec]
      _ = (L *ᵥ (S⁻¹ *ᵥ t)) ⬝ᵥ x := by
        rw [posDef_inv_mul hU, Matrix.one_mulVec]
      _ = x ⬝ᵥ (L *ᵥ (S⁻¹ *ᵥ t)) := dotProduct_comm _ _
      _ = (Lᵀ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ t) := dotProduct_transpose_mulVec L x (S⁻¹ *ᵥ t)
      _ = (S⁻¹ *ᵥ t) ⬝ᵥ (Lᵀ *ᵥ x) := dotProduct_comm _ _
      _ = t ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) := by
        rw [dotProduct_comm, dotProduct_transpose_mulVec S⁻¹ (Lᵀ *ᵥ x) t,
          (posDef_inv_isSymm hS).eq, dotProduct_comm]
  have hquad : t ⬝ᵥ ((Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹) *ᵥ t) =
      tTilde ⬝ᵥ (U⁻¹ *ᵥ tTilde) - t ⬝ᵥ (S⁻¹ *ᵥ t) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    calc
      t ⬝ᵥ ((Ltilde * U⁻¹ * Ltildeᵀ) *ᵥ t)
        = t ⬝ᵥ (Ltilde *ᵥ (U⁻¹ *ᵥ (Ltildeᵀ *ᵥ t))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = t ⬝ᵥ (Ltilde *ᵥ (U⁻¹ *ᵥ tTilde)) := by rw [hLtr]
      _ = (Ltildeᵀ *ᵥ t) ⬝ᵥ (U⁻¹ *ᵥ tTilde) :=
          dotProduct_transpose_mulVec Ltilde t (U⁻¹ *ᵥ tTilde)
      _ = tTilde ⬝ᵥ (U⁻¹ *ᵥ tTilde) := by rw [hLtr]
  rw [hlin, hquad]
  ring

/-- First generating-function factor expanded in columnwise Kronecker powers
(`paper.tex:459–471, 504–507`), `HasSum` form. -/
theorem hasSum_first_factor_kron {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (t : Fin n → ℝ) :
    let Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
    let tTilde : Fin m → ℝ := U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t))
    HasSum
      (fun q : Fin m → ℕ ↦
        ((∑ α : Fin (multiIndexAbs q) → Fin n,
          colKronPow Ltilde q α * vecKronPow t (multiIndexAbs q) α) /
          (multiIndexFactorial q : ℝ)) *
        mvHermite U q x)
      (Real.exp (tTilde ⬝ᵥ (U⁻¹ *ᵥ x) - (1 / 2 : ℝ) * (tTilde ⬝ᵥ (U⁻¹ *ᵥ tTilde)))) := by
  dsimp only
  set Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
  set tTilde : Fin m → ℝ := U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t))
  have hgen := hasSum_mvHermite_generating_function hU x tTilde
  convert hgen using 1
  ext q
  rw [colKronPow_dotProduct_vecKronPow, ltilde_transpose_mulVec hS hU L t, multiIndexPow_def,
    multiIndexFactorial_def, Nat.cast_prod]

/-- First generating-function factor expanded in columnwise Kronecker powers
(`paper.tex:459–471, 504–507`), `tsum` form. -/
theorem tsum_first_factor_kron {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (t : Fin n → ℝ) :
    let Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
    let tTilde : Fin m → ℝ := U *ᵥ (L *ᵥ (S⁻¹ *ᵥ t))
    (∑' q : Fin m → ℕ,
      ((∑ α : Fin (multiIndexAbs q) → Fin n,
        colKronPow Ltilde q α * vecKronPow t (multiIndexAbs q) α) /
        (multiIndexFactorial q : ℝ)) *
      mvHermite U q x) =
      Real.exp (tTilde ⬝ᵥ (U⁻¹ *ᵥ x) - (1 / 2 : ℝ) * (tTilde ⬝ᵥ (U⁻¹ *ᵥ tTilde))) :=
  (hasSum_first_factor_kron hS hU L x t).tsum_eq

/-- Second generating-function factor expanded in vectorized matrix Kronecker powers
(`paper.tex:472–491, 510–534`), `HasSum` form. -/
theorem hasSum_second_factor_kron {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) :
    HasSum
      (fun i : ℕ ↦
        (∑ α : Fin (2 * i) → Fin n, vecMatKronPow C i α * vecKronPow t (2 * i) α) /
          ((2 : ℝ) ^ i * (i.factorial : ℝ)))
      (Real.exp ((1 / 2 : ℝ) * (t ⬝ᵥ (C *ᵥ t)))) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((1 / 2 : ℝ) * (t ⬝ᵥ (C *ᵥ t)))
  rw [← Real.exp_eq_exp_ℝ] at hexp
  convert hexp using 1
  ext i
  rw [vecMatKronPow_dotProduct_vecKronPow]
  have hhalf : ((1 / 2 : ℝ) * (t ⬝ᵥ (C *ᵥ t))) ^ i = (t ⬝ᵥ (C *ᵥ t)) ^ i / (2 : ℝ) ^ i := by
    rw [mul_pow, one_div, inv_pow, div_eq_inv_mul]
  rw [hhalf, div_div]

/-- Second generating-function factor expanded in vectorized matrix Kronecker powers
(`paper.tex:472–491, 510–534`), `tsum` form. -/
theorem tsum_second_factor_kron {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) :
    (∑' i : ℕ,
      (∑ α : Fin (2 * i) → Fin n, vecMatKronPow C i α * vecKronPow t (2 * i) α) /
        ((2 : ℝ) ^ i * (i.factorial : ℝ))) =
      Real.exp ((1 / 2 : ℝ) * (t ⬝ᵥ (C *ᵥ t))) :=
  (hasSum_second_factor_kron C t).tsum_eq

/-! ### 3. Homogeneous Tensor-Power Identity and Multiplication Theorem -/

private theorem multiIndexPow_smul {n : ℕ} (z : ℝ) (t : Fin n → ℝ) (k : Fin n → ℕ) :
    multiIndexPow (z • t) k = z ^ (multiIndexAbs k) * multiIndexPow t k := by
  simp only [multiIndexPow_def, multiIndexAbs_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem vecKronPow_smul {n : ℕ} (z : ℝ) (t : Fin n → ℝ) (d : ℕ) (α : Fin d → Fin n) :
    vecKronPow (z • t) d α = z ^ d * vecKronPow t d α := by
  simp only [vecKronPow_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]

private noncomputable def degreeFiberEquiv (n : ℕ) :
    (Σ d : ℕ, {k : Fin n → ℕ // k ∈ multiIndexFinset n d}) ≃ (Fin n → ℕ) where
  toFun p := p.2.1
  invFun k := ⟨multiIndexAbs k, ⟨k, mem_multiIndexFinset.mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨d, ⟨k, hk⟩⟩
    have hd : multiIndexAbs k = d := mem_multiIndexFinset.mp hk
    subst hd
    rfl
  right_inv _ := rfl

private noncomputable def sumDegreeFiberEquiv (m : ℕ) :
    (Σ d : ℕ, {q : Fin m → ℕ // q ∈ multSumIndexFinset m d}) ≃ (Fin m → ℕ) × ℕ where
  toFun p := (p.2.1, (p.1 - multiIndexAbs p.2.1) / 2)
  invFun qi :=
    ⟨multiIndexAbs qi.1 + 2 * qi.2,
      ⟨qi.1, mem_multSumIndexFinset.mpr ⟨Nat.le_add_right _ _, ⟨qi.2, by omega⟩⟩⟩⟩
  left_inv p := by
    rcases p with ⟨d, ⟨q, hq⟩⟩
    obtain ⟨hle, heven⟩ := mem_multSumIndexFinset.mp hq
    have hd : multiIndexAbs q + 2 * ((d - multiIndexAbs q) / 2) = d :=
      add_two_mul_div_two_of_le_even hle heven
    dsimp only
    revert hq
    rw [← hd]
    intro _
    ext
    · dsimp only
      omega
    · rfl
  right_inv qi := by
    rcases qi with ⟨q, i⟩
    ext
    · rfl
    · dsimp only
      omega

private theorem hasSum_lhs_degree_grouped {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    HasSum
      (fun d : ℕ ↦
        ∑ k ∈ multiIndexFinset n d,
          (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow u k)
      (Real.exp (u ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) - (1 / 2 : ℝ) * (u ⬝ᵥ (S⁻¹ *ᵥ u)))) := by
  have hgen := hasSum_mvHermite_generating_function hS (Lᵀ *ᵥ x) u
  have hgen' :
      HasSum
        (fun k : Fin n → ℕ ↦
          (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow u k)
        (Real.exp (u ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) - (1 / 2 : ℝ) * (u ⬝ᵥ (S⁻¹ *ᵥ u)))) := by
    convert hgen using 1
    ext k
    rw [multiIndexPow_def, multiIndexFactorial_def, Nat.cast_prod]
    ring
  have hsig := ((degreeFiberEquiv n).hasSum_iff.mpr hgen').sigma
    (fun d ↦ hasSum_fintype (fun b : {k : Fin n → ℕ // k ∈ multiIndexFinset n d} ↦
      (mvHermite S b.1 (Lᵀ *ᵥ x) / (multiIndexFactorial b.1 : ℝ)) * multiIndexPow u b.1))
  convert hsig using 1
  ext d
  exact (Finset.sum_coe_sort (multiIndexFinset n d) fun k ↦
    (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow u k).symm

private theorem hasSum_rhs_degree_grouped {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    HasSum
      (fun d : ℕ ↦
        ∑ q ∈ multSumIndexFinset m d,
          let i : ℕ := (d - multiIndexAbs q) / 2
          ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
            (∑ α : Fin (multiIndexAbs q + 2 * i) → Fin n,
              kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q)
                (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i) α *
              vecKronPow u (multiIndexAbs q + 2 * i) α) *
            mvHermite U q x)
      (Real.exp (u ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) - (1 / 2 : ℝ) * (u ⬝ᵥ (S⁻¹ *ᵥ u)))) := by
  set Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
  set C : Matrix (Fin n) (Fin n) ℝ := Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹
  have hf1 := hasSum_first_factor_kron hS hU L x u
  have hf2 := hasSum_second_factor_kron C u
  have hf1_norm : Summable (fun q : Fin m → ℕ ↦
      ‖((∑ β : Fin (multiIndexAbs q) → Fin n,
          colKronPow Ltilde q β * vecKronPow u (multiIndexAbs q) β) /
        (multiIndexFactorial q : ℝ)) * mvHermite U q x‖) :=
    hf1.summable.abs
  have hf2_norm : Summable (fun i : ℕ ↦
      ‖(∑ γ : Fin (2 * i) → Fin n, vecMatKronPow C i γ * vecKronPow u (2 * i) γ) /
        ((2 : ℝ) ^ i * (i.factorial : ℝ))‖) :=
    hf2.summable.abs
  have hprod_summ := summable_mul_of_summable_norm hf1_norm hf2_norm
  have hprod := HasSum.mul hf1 hf2 hprod_summ
  have hexp_eq :
      Real.exp ((U *ᵥ (L *ᵥ (S⁻¹ *ᵥ u))) ⬝ᵥ (U⁻¹ *ᵥ x) -
          (1 / 2 : ℝ) * ((U *ᵥ (L *ᵥ (S⁻¹ *ᵥ u))) ⬝ᵥ (U⁻¹ *ᵥ (U *ᵥ (L *ᵥ (S⁻¹ *ᵥ u)))))) *
        Real.exp ((1 / 2 : ℝ) * (u ⬝ᵥ (C *ᵥ u))) =
      Real.exp (u ⬝ᵥ (S⁻¹ *ᵥ (Lᵀ *ᵥ x)) - (1 / 2 : ℝ) * (u ⬝ᵥ (S⁻¹ *ᵥ u))) := by
    rw [← Real.exp_add, ← generating_exponent_split hS hU L x u]
  rw [hexp_eq] at hprod
  have hsig := ((sumDegreeFiberEquiv m).hasSum_iff.mpr hprod).sigma
    (fun d ↦ hasSum_fintype _)
  convert hsig using 1
  ext d
  rw [← Finset.sum_coe_sort (multSumIndexFinset m d)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [sumDegreeFiberEquiv, Equiv.coe_fn_mk, Function.comp_def]
  rw [kronVecProd_dotProduct_vecKronPow]
  change (1 / ((2 : ℝ) ^ ((d - multiIndexAbs b.1) / 2) * (multiIndexFactorial b.1 : ℝ) *
      (((d - multiIndexAbs b.1) / 2).factorial : ℝ)) *
      ((∑ β, colKronPow Ltilde b.1 β * vecKronPow u (multiIndexAbs b.1) β) *
        (∑ γ, vecMatKronPow C ((d - multiIndexAbs b.1) / 2) γ *
          vecKronPow u (2 * ((d - multiIndexAbs b.1) / 2)) γ))) *
      mvHermite U b.1 x =
    ((∑ β, colKronPow Ltilde b.1 β * vecKronPow u (multiIndexAbs b.1) β) /
      (multiIndexFactorial b.1 : ℝ) * mvHermite U b.1 x) *
      ((∑ γ, vecMatKronPow C ((d - multiIndexAbs b.1) / 2) γ *
        vecKronPow u (2 * ((d - multiIndexAbs b.1) / 2)) γ) /
        ((2 : ℝ) ^ ((d - multiIndexAbs b.1) / 2) *
          (((d - multiIndexAbs b.1) / 2).factorial : ℝ)))
  ring

private theorem homogeneous_degree_identity_aux {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (d : ℕ) (t : Fin n → ℝ) :
    ∑ k ∈ multiIndexFinset n d,
      (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow t k =
    ∑ q ∈ multSumIndexFinset m d,
      let i : ℕ := (d - multiIndexAbs q) / 2
      ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
        (∑ α : Fin (multiIndexAbs q + 2 * i) → Fin n,
          kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q)
            (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i) α *
          vecKronPow t (multiIndexAbs q + 2 * i) α) *
        mvHermite U q x := by
  let P : ℕ → ℝ := fun r ↦
    ∑ k ∈ multiIndexFinset n r,
      (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow t k
  let Q : ℕ → ℝ := fun r ↦
    ∑ q ∈ multSumIndexFinset m r,
      let i : ℕ := (r - multiIndexAbs q) / 2
      ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
        (∑ α : Fin (multiIndexAbs q + 2 * i) → Fin n,
          kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q)
            (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i) α *
          vecKronPow t (multiIndexAbs q + 2 * i) α) *
        mvHermite U q x
  let c : ℕ → ℝ := fun r ↦ P r - Q r
  have hzero_sum : ∀ z : ℝ, HasSum (fun r : ℕ ↦ c r • z ^ r) 0 := by
    intro z
    have hP := hasSum_lhs_degree_grouped hS L x (z • t)
    have hQ := hasSum_rhs_degree_grouped hS hU L x (z • t)
    have hP_hom : (fun r : ℕ ↦
        ∑ k ∈ multiIndexFinset n r,
          (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow (z • t) k) =
        fun r : ℕ ↦ P r * z ^ r := by
      ext r
      dsimp only [P]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [multiIndexPow_smul, mem_multiIndexFinset.mp hk]
      ring
    have hQ_hom : (fun r : ℕ ↦
        ∑ q ∈ multSumIndexFinset m r,
          let i : ℕ := (r - multiIndexAbs q) / 2
          ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
            (∑ α : Fin (multiIndexAbs q + 2 * i) → Fin n,
              kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q)
                (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i) α *
              vecKronPow (z • t) (multiIndexAbs q + 2 * i) α) *
            mvHermite U q x) =
        fun r : ℕ ↦ Q r * z ^ r := by
      ext r
      dsimp only [Q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hle, heven⟩ := mem_multSumIndexFinset.mp hq
      have hdeg : multiIndexAbs q + 2 * ((r - multiIndexAbs q) / 2) = r :=
        add_two_mul_div_two_of_le_even hle heven
      have hpow : z ^ (multiIndexAbs q + 2 * ((r - multiIndexAbs q) / 2)) = z ^ r :=
        congrArg (fun a ↦ z ^ a) hdeg
      have hinner :
          (∑ α : Fin (multiIndexAbs q + 2 * ((r - multiIndexAbs q) / 2)) → Fin n,
            kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q)
              (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹)
                ((r - multiIndexAbs q) / 2)) α *
            vecKronPow (z • t) (multiIndexAbs q + 2 * ((r - multiIndexAbs q) / 2)) α) =
          z ^ r *
            (∑ α : Fin (multiIndexAbs q + 2 * ((r - multiIndexAbs q) / 2)) → Fin n,
              kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q)
                (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹)
                  ((r - multiIndexAbs q) / 2)) α *
              vecKronPow t (multiIndexAbs q + 2 * ((r - multiIndexAbs q) / 2)) α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [vecKronPow_smul, hpow]
        ring
      change ((1 : ℝ) /
          ((2 : ℝ) ^ ((r - multiIndexAbs q) / 2) * (multiIndexFactorial q : ℝ) *
            (((r - multiIndexAbs q) / 2).factorial : ℝ))) * _ * mvHermite U q x = _
      rw [hinner]
      ring
    rw [hP_hom] at hP
    rw [hQ_hom] at hQ
    have hsub := hP.sub hQ
    rw [sub_self] at hsub
    convert hsub using 1
    ext r
    dsimp only [c, smul_eq_mul]
    ring
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hsumm_two : Summable (fun r : ℕ ↦ ‖p r‖ * ((2 : ℝ≥0) : ℝ) ^ r) := by
    have h2 : Summable (fun r : ℕ ↦ ‖c r • (2 : ℝ) ^ r‖) := (hzero_sum 2).summable.abs
    convert h2 using 1
    ext r
    rw [FormalMultilinearSeries.ofScalars_norm, smul_eq_mul, norm_mul, norm_pow,
      Real.norm_ofNat]
    rfl
  have hrad_pos : (0 : ℝ≥0∞) < p.radius := by
    have hle : ((2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius :=
      FormalMultilinearSeries.le_radius_of_summable_norm p hsumm_two
    exact lt_of_lt_of_le (by simp) hle
  have hball : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall hrad_pos
  have hsum_zero : p.sum = 0 := by
    ext z
    rw [FormalMultilinearSeries.sum, Pi.zero_apply]
    have heq : (fun r : ℕ ↦ p r fun _ ↦ z) = fun r : ℕ ↦ c r • z ^ r := by
      ext r
      exact FormalMultilinearSeries.ofScalars_apply_eq c z r
    rw [heq]
    exact (hzero_sum z).tsum_eq
  rw [hsum_zero] at hball
  have hp_zero : p = 0 := hball.hasFPowerSeriesAt.eq_zero
  have hc_zero : c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℝ)).mp hp_zero
  exact sub_eq_zero.mp (congrFun hc_zero d)

/-- Grouped homogeneous degree-`d` tensor-power identity (`\label{eq:stepaaa}`,
`paper.tex:538–569, 750–784`): for every degree `d : ℕ` and vector `t : Fin n → ℝ`, the degree-`d`
homogeneous components of the generating-function expansion coincide identically. -/
theorem homogeneous_degree_identity {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (d : ℕ) (t : Fin n → ℝ) :
    ∑ k ∈ multiIndexFinset n d,
      (mvHermite S k (Lᵀ *ᵥ x) / (multiIndexFactorial k : ℝ)) * multiIndexPow t k =
    Finset.sum (multSumIndexFinset m d).attach fun q ↦
      let i : ℕ := (d - multiIndexAbs q.1) / 2
      let hk : multiIndexAbs q.1 + 2 * i = d := by
        obtain ⟨hle, r, hr⟩ := mem_multSumIndexFinset.mp q.2
        omega
      ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q.1 : ℝ) * (i.factorial : ℝ))) *
        (∑ α : Fin d → Fin n,
          kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q.1)
            (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i)
            (α ∘ finCongr hk) *
          vecKronPow t d α) *
        mvHermite U q.1 x := by
  rw [homogeneous_degree_identity_aux hS hU L x d t,
    ← Finset.sum_attach (multSumIndexFinset m d)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let i : ℕ := (d - multiIndexAbs q.1) / 2
  have hk : multiIndexAbs q.1 + 2 * i = d := by
    obtain ⟨hle, r, hr⟩ := mem_multSumIndexFinset.mp q.2
    omega
  let e : (Fin d → Fin n) ≃ (Fin (multiIndexAbs q.1 + 2 * i) → Fin n) :=
    Equiv.arrowCongr (finCongr hk).symm (Equiv.refl (Fin n))
  have hsum :
      (∑ β : Fin (multiIndexAbs q.1 + 2 * i) → Fin n,
        kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q.1)
          (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i) β *
        vecKronPow t (multiIndexAbs q.1 + 2 * i) β) =
      ∑ α : Fin d → Fin n,
        kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q.1)
          (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹) i)
          (α ∘ finCongr hk) *
        vecKronPow t d α := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have heα : e α = α ∘ finCongr hk := rfl
    have hvec : vecKronPow t (multiIndexAbs q.1 + 2 * i) (α ∘ finCongr hk) =
        vecKronPow t d α := by
      simp only [vecKronPow_apply, Function.comp_def]
      exact Fin.prod_congr' (fun r ↦ t (α r)) hk
    rw [heα, hvec]
  dsimp only
  rw [hsum]

/-- **General Multiplication Theorem for Multivariate Hermite Polynomials** (repaired Eq. `(2)` /
`\label{eq:mainresult}`, `paper.tex:176–204, 870–900`): for symmetric positive definite
`\Sigma \in \mathbb{R}^{n \times n}` and `\Upsilon \in \mathbb{R}^{m \times m}`, any
`\Lambda \in \mathbb{R}^{m \times n}`, `x \in \mathbb{R}^m`, and `k \in \mathbb{N}^n`,
`H_k(\Lambda^T x; \Sigma)` expands in `H_q(x; \Upsilon)` with coefficients
`multCoeff k q (\Sigma^{-1} \Lambda^T \Upsilon) \Sigma \Upsilon`. -/
theorem mvHermite_mul_transpose {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hU : U.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (k : Fin n → ℕ) :
    mvHermite S k (Lᵀ *ᵥ x) =
      ∑ q ∈ multSumIndexFinset m (multiIndexAbs k),
        multCoeff k q (S⁻¹ * Lᵀ * U) S U * mvHermite U q x := by
  let d : ℕ := multiIndexAbs k
  set Ltilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * Lᵀ * U
  set C : Matrix (Fin n) (Fin n) ℝ := Ltilde * U⁻¹ * Ltildeᵀ - S⁻¹
  let lhsCoeff : (Fin n → ℕ) → ℝ := fun k' ↦
    mvHermite S k' (Lᵀ *ᵥ x) / (multiIndexFactorial k' : ℝ)
  let rhsCoeff : (Fin n → ℕ) → ℝ := fun k' ↦
    ∑ q ∈ multSumIndexFinset m d,
      let i : ℕ := (d - multiIndexAbs q) / 2
      ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
        (∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs q + 2 * i) → Fin n)) |
          tupleCount α = k'},
          kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) α) *
        mvHermite U q x
  have heval : ∀ t : Fin n → ℝ,
      MvPolynomial.eval t
        (∑ k' ∈ multiIndexFinset n d,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k') (lhsCoeff k')) =
      MvPolynomial.eval t
        (∑ k' ∈ multiIndexFinset n d,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k') (rhsCoeff k')) := by
    intro t
    simp only [map_sum, MvPolynomial.eval_monomial]
    have hmon (k' : Fin n → ℕ) (c : ℝ) :
        c * ((Finsupp.equivFunOnFinite.symm k').prod fun j e ↦ t j ^ e) =
          c * multiIndexPow t k' := by
      rw [multiIndexPow_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    simp_rw [hmon]
    rw [homogeneous_degree_identity_aux hS hU L x d t]
    dsimp only [rhsCoeff]
    have hpart :
        (∑ q ∈ multSumIndexFinset m d,
          let i : ℕ := (d - multiIndexAbs q) / 2
          ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
            (∑ α : Fin (multiIndexAbs q + 2 * i) → Fin n,
              kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) α *
                vecKronPow t (multiIndexAbs q + 2 * i) α) *
            mvHermite U q x) =
        ∑ q ∈ multSumIndexFinset m d,
          ∑ k' ∈ multiIndexFinset n d,
            let i : ℕ := (d - multiIndexAbs q) / 2
            ((1 : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
              (∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs q + 2 * i) → Fin n)) |
                tupleCount α = k'},
                kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) α) *
              mvHermite U q x * multiIndexPow t k' := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hle, heven⟩ := mem_multSumIndexFinset.mp hq
      let i : ℕ := (d - multiIndexAbs q) / 2
      have hk : multiIndexAbs q + 2 * i = d := add_two_mul_div_two_of_le_even hle heven
      have hfib :
          (∑ α : Fin (multiIndexAbs q + 2 * i) → Fin n,
            kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) α *
              vecKronPow t (multiIndexAbs q + 2 * i) α) =
          ∑ k' ∈ multiIndexFinset n d,
            (∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs q + 2 * i) → Fin n)) |
              tupleCount α = k'},
              kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) α) *
              multiIndexPow t k' := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := tupleCount)
          (t := multiIndexFinset n d)
          (fun α _ ↦ mem_multiIndexFinset.mpr ((multiIndexAbs_tupleCount α).trans hk))]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [vecKronPow_eq_multiIndexPow_tupleCount, (Finset.mem_filter.mp hα).2]
      dsimp only
      rw [hfib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      ring
    rw [hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_mul]
  have hpoly := MvPolynomial.funext heval
  have hcoeff :=
    congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (Finsupp.equivFunOnFinite.symm k)) hpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
  have hk_mem : k ∈ multiIndexFinset n d := mem_multiIndexFinset.mpr rfl
  have hsum_single (f : (Fin n → ℕ) → ℝ) :
      (∑ k' ∈ multiIndexFinset n d,
        if Finsupp.equivFunOnFinite.symm k' = Finsupp.equivFunOnFinite.symm k then f k' else 0) =
      f k := by
    have hinj : ∀ k' : Fin n → ℕ,
        (Finsupp.equivFunOnFinite.symm k' = Finsupp.equivFunOnFinite.symm k) ↔ k' = k :=
      fun _ ↦ Finsupp.equivFunOnFinite.symm.injective.eq_iff
    simp_rw [hinj]
    rw [Finset.sum_ite_eq' (multiIndexFinset n d) k f, ite_eq_left hk_mem]
  rw [hsum_single lhsCoeff, hsum_single rhsCoeff] at hcoeff
  have hfac_ne : (multiIndexFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFactorial_pos k).ne'
  have hmul := congrArg (fun r ↦ (multiIndexFactorial k : ℝ) * r) hcoeff
  dsimp only [lhsCoeff, rhsCoeff] at hmul
  rw [mul_div_cancel₀ _ hfac_ne, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := mem_multSumIndexFinset.mp hq
  rw [multCoeff_of_even k q Ltilde S U hq']
  let i : ℕ := (d - multiIndexAbs q) / 2
  have hk : multiIndexAbs q + 2 * i = d := add_two_mul_div_two_of_le_even hq'.1 hq'.2
  have hsum_equiv :
      (∑ α ∈ {α ∈ (Finset.univ : Finset (Fin d → Fin n)) | tupleCount α = k},
        kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) (α ∘ finCongr hk)) =
      ∑ β ∈ {β ∈ (Finset.univ : Finset (Fin (multiIndexAbs q + 2 * i) → Fin n)) |
        tupleCount β = k},
        kronVecProd (colKronPow Ltilde q) (vecMatKronPow C i) β := by
    refine Finset.sum_bij (fun α _ ↦ α ∘ finCongr hk) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      rw [← hα]
      ext j
      simp only [tupleCount_apply]
      refine Finset.card_bij (fun r _ ↦ finCongr hk r) ?_ ?_ ?_
      · intro r hr
        simpa using hr
      · intro r₁ _ r₂ _ heq
        exact (finCongr hk).injective heq
      · intro s hs
        refine ⟨(finCongr hk).symm s, ?_, by simp⟩
        simpa using hs
    · intro α₁ _ α₂ _ heq
      funext s
      have hs := congrFun heq ((finCongr hk).symm s)
      simpa using hs
    · intro β hβ
      refine ⟨β ∘ (finCongr hk).symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
        rw [← hβ]
        ext j
        simp only [tupleCount_apply]
        refine Finset.card_bij (fun s _ ↦ (finCongr hk).symm s) ?_ ?_ ?_
        · intro s hs
          simpa using hs
        · intro s₁ _ s₂ _ heq
          exact (finCongr hk).symm.injective heq
        · intro r hr
          refine ⟨finCongr hk r, ?_, by simp⟩
          simpa using hr
      · funext r
        simp
    · intro _ _
      rfl
  dsimp only [d] at hsum_equiv ⊢
  rw [hsum_equiv]
  ring

/-! ### 4. Counterexamples to the Paper's Eq. `(2)` Discrepancies and Non-Vacuity Witness -/

private theorem posDef_one_fin (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀,
    mul_self_pos.mpr hi₀⟩

private theorem posDef_smul_one_finOne {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    simp only [star_trivial, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Fin.sum_univ_one,
      Pi.smul_apply, smul_eq_mul]
    have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
    nlinarith

private theorem tilde_erratum_lhs :
    mvHermite ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 1)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ fun _ ↦ 1) = (1 / 2 : ℝ) := by
  have hLx : ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    simp
  have hS_sq : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (Real.sqrt 2) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Real.sq_sqrt zero_le_two]
  rw [hLx, hS_sq, mvHermite_finOne_eq_hermite (Real.sqrt_pos.mpr zero_lt_two) 1 1]
  simp only [Polynomial.hermite_one, Polynomial.aeval_X, one_div]
  rw [show (-(1 : ℕ) : ℤ) = -1 from rfl, _root_.zpow_neg_one, ← sq, inv_pow,
    Real.sq_sqrt zero_le_two]

private theorem tilde_erratum_rhs :
    (∑ q ∈ multSumIndexFinset 1 (multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ))),
      paperMultCoeff (fun _ ↦ 1) q
        (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      mvHermite (1 : Matrix (Fin 1) (Fin 1) ℝ) q (fun _ ↦ 1)) = 2 := by
  have habs1 : multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ)) = 1 := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
  have hfac1 : multiIndexFactorial (fun _ : Fin 1 ↦ (1 : ℕ)) = 1 := by
    rw [multiIndexFactorial_def, Fin.prod_univ_one]
    rfl
  have hqset : multSumIndexFinset 1 (multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ))) = {fun _ ↦ 1} := by
    ext q
    simp only [mem_multSumIndexFinset, multiIndexAbs_def, Fin.sum_univ_one, Finset.mem_singleton]
    constructor
    · rintro ⟨hqle, r, hr⟩
      have hq0 : q 0 = 1 := by omega
      ext j
      fin_cases j
      exact hq0
    · rintro rfl
      exact ⟨le_rfl, ⟨0, by simp⟩⟩
  rw [hqset, Finset.sum_singleton]
  have heven :
      multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ)) ≤ multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ)) ∧
        Even (multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ)) -
          multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ))) := by
    rw [habs1]
    exact ⟨le_rfl, ⟨0, rfl⟩⟩
  rw [paperMultCoeff_of_even _ _ _ _ _ heven]
  have hU1 : mvHermite (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
    have h1 := mvHermite_finOne_eq_hermite zero_lt_one 1 1
    simpa [Polynomial.hermite_one] using h1
  rw [hU1, mul_one, colKronPow_one_dotProduct, kronVecProd_apply, colKronPow_finOne,
    vecMatKronPow_apply, vecKronPow_apply, vecKronPow_apply]
  have hi0 :
      (multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ)) -
        multiIndexAbs (fun _ : Fin 1 ↦ (1 : ℕ))) / 2 = 0 := by
    rw [habs1]
  rw [Finset.prod_eq_one (fun r _ ↦ Fin.elim0 (finCongr hi0 r)), mul_one, Fin.prod_univ_one]
  have hidx0 :
      ((fun r ↦
        (canonicalMultiIndexTuple (fun _ : Fin 1 ↦ (1 : ℕ)) ∘
          finCongr (multCoeff_index_eq heven))
          (Fin.castAdd _ r)) ∘
        finCongr (by rw [multiIndexAbs_def, Fin.sum_univ_one])) 0 = 0 :=
    Subsingleton.elim _ _
  rw [hidx0, habs1, hfac1]
  simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]

/-- **Disproof of literal Eq. `(2)` (`\tilde{\Lambda} = \Sigma \Lambda^T \Upsilon^{-1}`):**
at `n = m = 1`, `\Sigma = 2`, `\Upsilon = 1`, `\Lambda = 1`, `x = 1`, `k = 1`, the left-hand side
`H_1(1; 2) = 1/2`, whereas the paper's literal Eq. `(2)` right-hand side evaluates to `2`. -/
theorem eq_mainresult_erratum_tilde_counterexample :
    let S : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let k : Fin 1 → ℕ := fun _ ↦ 1
    S.PosDef ∧ U.PosDef ∧
      mvHermite S k (Lᵀ *ᵥ x) = (1 / 2 : ℝ) ∧
      (∑ q ∈ multSumIndexFinset 1 (multiIndexAbs k),
        paperMultCoeff k q (S * Lᵀ * U⁻¹) S U * mvHermite U q x) = 2 ∧
      mvHermite S k (Lᵀ *ᵥ x) ≠
        ∑ q ∈ multSumIndexFinset 1 (multiIndexAbs k),
          paperMultCoeff k q (S * Lᵀ * U⁻¹) S U * mvHermite U q x := by
  intro S U L x k
  refine ⟨posDef_smul_one_finOne zero_lt_two, posDef_one_fin 1,
    tilde_erratum_lhs, tilde_erratum_rhs, ?_⟩
  rw [tilde_erratum_lhs, tilde_erratum_rhs]
  norm_num

private theorem unsymm_erratum_lhs :
    mvHermite (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)
      ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))ᵀ *ᵥ fun _ ↦ 1) = 1 := by
  have hLx :
      ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))ᵀ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) =
        fun _ : Fin 2 ↦ 1 := by
    ext r
    simp [Matrix.mulVec, dotProduct]
  rw [hLx, ← mvProbHermite_apply, mvProbHermite_eq_prod_hermite]
  simp

private theorem canonicalMultiIndexTuple_one_one_of_val_zero
    (idx : Fin (multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)))) (hidx : idx.1 = 0) :
    canonicalMultiIndexTuple (fun _ : Fin 2 ↦ (1 : ℕ)) idx = 0 := by
  rw [canonicalMultiIndexTuple_def, multiIndexTupleEquiv_succ_apply]
  have h1 : multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) = 1 := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
    rfl
  have h0 :
      multiIndexAbs (((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) ∘ Fin.castSucc) = 0 := by
    rw [multiIndexAbs_def, Finset.univ_eq_empty, Finset.sum_empty]
  have hcast :
      finCongr
        (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
          multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) =
            multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) + 1) idx =
        Fin.castAdd 1 (finCongr h1.symm 0) := by
    apply Fin.ext
    simpa [h1] using hidx
  rw [hcast, Fin.append_left, multiIndexTupleEquiv_succ_apply]
  have hcast2 :
      finCongr
        (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
          multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) =
            multiIndexAbs (((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) ∘ Fin.castSucc) + 1)
        (finCongr h1.symm 0) =
        Fin.natAdd
          (multiIndexAbs (((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) ∘ Fin.castSucc)) 0 := by
    apply Fin.ext
    change (finCongr h1.symm 0).1 =
      multiIndexAbs (((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) ∘ Fin.castSucc) + 0
    rw [h0]
    simp
  rw [hcast2, Fin.append_right]
  rfl

private theorem canonicalMultiIndexTuple_one_one_of_val_one
    (idx : Fin (multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)))) (hidx : idx.1 = 1) :
    canonicalMultiIndexTuple (fun _ : Fin 2 ↦ (1 : ℕ)) idx = 1 := by
  rw [canonicalMultiIndexTuple_def, multiIndexTupleEquiv_succ_apply]
  have h1 : multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) = 1 := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
    rfl
  have hcast :
      finCongr
        (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
          multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) =
            multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) + 1) idx =
        Fin.natAdd (multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc)) 0 := by
    apply Fin.ext
    change idx.1 = multiIndexAbs ((fun _ : Fin 2 ↦ (1 : ℕ)) ∘ Fin.castSucc) + 0
    rw [hidx, h1]
  rw [hcast, Fin.append_right]
  rfl

private theorem canonicalMultiIndexTuple_one_one_apply (r : Fin 2) :
    canonicalMultiIndexTuple (fun _ : Fin 2 ↦ (1 : ℕ))
      (finCongr (by rw [multiIndexAbs_def, Fin.sum_univ_two] :
        2 = multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ))) r) = r := by
  fin_cases r
  · exact canonicalMultiIndexTuple_one_one_of_val_zero _ rfl
  · exact canonicalMultiIndexTuple_one_one_of_val_one _ rfl

private theorem unsymm_erratum_rhs :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℕ := fun _ ↦ 1
    (∑ q ∈ multSumIndexFinset 1 (multiIndexAbs k),
      paperMultCoeff k q (S⁻¹ * Lᵀ * U) S U * mvHermite U q x) = (1 / 2 : ℝ) := by
  intro S U L x k
  let q0 : Fin 1 → ℕ := fun _ ↦ 0
  let q2 : Fin 1 → ℕ := fun _ ↦ 2
  have hq02 : q0 ≠ q2 := by
    intro h
    have := congrFun h 0
    simp [q0, q2] at this
  have habs_k : multiIndexAbs k = 2 := by
    rw [multiIndexAbs_def, Fin.sum_univ_two]
    rfl
  have habs_q0 : multiIndexAbs q0 = 0 := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
  have hfac_k : multiIndexFactorial k = 1 := by
    rw [multiIndexFactorial_def, Fin.prod_univ_two]
    rfl
  have hfac_q0 : multiIndexFactorial q0 = 1 := by
    rw [multiIndexFactorial_def, Fin.prod_univ_one]
    rfl
  have hqset : multSumIndexFinset 1 (multiIndexAbs k) = {q0, q2} := by
    ext q
    rw [habs_k]
    simp only [mem_multSumIndexFinset, multiIndexAbs_def, Fin.sum_univ_one, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hqle, r, hr⟩
      have hval : q 0 = 0 ∨ q 0 = 2 := by omega
      rcases hval with h0 | h2
      · left
        ext j
        fin_cases j
        exact h0
      · right
        ext j
        fin_cases j
        exact h2
    · rintro (rfl | rfl)
      · exact ⟨by norm_num [q0], ⟨1, by norm_num [q0]⟩⟩
      · exact ⟨by norm_num [q2], ⟨0, by norm_num [q2]⟩⟩
  rw [hqset, Finset.sum_pair hq02]
  have hHq2 : mvHermite (1 : Matrix (Fin 1) (Fin 1) ℝ) q2 (fun _ ↦ 1) = 0 := by
    have h2 := mvHermite_finOne_eq_hermite zero_lt_one 2 1
    have hh2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]
      ring
    rw [hh2] at h2
    simpa [q2] using h2
  have hHq0 : mvHermite (1 : Matrix (Fin 1) (Fin 1) ℝ) q0 (fun _ ↦ 1) = 1 := by
    have h0 := mvHermite_finOne_eq_hermite zero_lt_one 0 1
    simpa [q0, Polynomial.hermite_zero] using h0
  rw [hHq2, mul_zero, add_zero, hHq0, mul_one]
  have heven0 :
      multiIndexAbs q0 ≤ multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) ∧
        Even (multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) - multiIndexAbs q0) := by
    rw [habs_q0, habs_k]
    exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
  rw [paperMultCoeff_of_even _ _ _ _ _ heven0]
  have hi1 : (multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) - multiIndexAbs q0) / 2 = 1 := by
    rw [habs_k, habs_q0]
  have hk0 :
      multiIndexAbs q0 + 2 * ((multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) - multiIndexAbs q0) / 2) =
        multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) :=
    add_two_mul_div_two_of_le_even heven0.1 heven0.2
  have hsum0 :
      (∑ α : Fin (multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ))) → Fin 2,
        colKronPow (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) α *
          kronVecProd (colKronPow (S⁻¹ * Lᵀ * U) q0)
            (vecMatKronPow ((S⁻¹ * Lᵀ * U) * U⁻¹ * (S⁻¹ * Lᵀ * U)ᵀ - S⁻¹)
              ((multiIndexAbs (fun _ : Fin 2 ↦ (1 : ℕ)) - multiIndexAbs q0) / 2))
            (α ∘ finCongr hk0)) = 1 := by
    rw [colKronPow_one_dotProduct, kronVecProd_apply, colKronPow_apply, vecMatKronPow_apply,
      vecKronPow_apply, Fin.prod_univ_one, vecKronPow_zero, one_mul,
      ← Equiv.prod_comp (finCongr hi1.symm), Fin.prod_univ_one]
    rw [pairTupleEquiv_symm_apply, Matrix.vec_eq_uncurry]
    simp only [Function.uncurry, finTwoArrowEquiv_apply, Function.comp_apply]
    dsimp only [piFinTwoEquiv]
    have hcan_0 :
        canonicalMultiIndexTuple (fun _ : Fin 2 ↦ (1 : ℕ))
          (finCongr hk0
            (Fin.natAdd (multiIndexAbs q0)
              (finCongr (Nat.mul_comm _ 2) (finProdFinEquiv (finCongr hi1.symm 0, 0))))) = 0 :=
      canonicalMultiIndexTuple_one_one_of_val_zero _ (by simp [habs_q0, finProdFinEquiv])
    have hcan_1 :
        canonicalMultiIndexTuple (fun _ : Fin 2 ↦ (1 : ℕ))
          (finCongr hk0
            (Fin.natAdd (multiIndexAbs q0)
              (finCongr (Nat.mul_comm _ 2) (finProdFinEquiv (finCongr hi1.symm 0, 1))))) = 1 :=
      canonicalMultiIndexTuple_one_one_of_val_one _ (by simp [habs_q0, finProdFinEquiv])
    rw [hcan_1, hcan_0]
    have hLtilde : S⁻¹ * Lᵀ * U = Lᵀ := by
      dsimp only [S, U]
      rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    rw [hLtilde]
    have hC : Lᵀ * U⁻¹ * (Lᵀ)ᵀ - S⁻¹ = Lᵀ * L - 1 := by
      dsimp only [S, U]
      rw [inv_one, inv_one, Matrix.mul_one, Matrix.transpose_transpose]
    rw [hC, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
    simp [L]
  rw [hsum0, habs_k, habs_q0, hfac_k, hfac_q0]
  norm_num

/-- **Disproof of unsymmetrized Kronecker projection in Eq. `(2)`:**
at `n = 2`, `m = 1`, `\Sigma = I_2`, `\Upsilon = 1`,
`\Lambda = \begin{pmatrix} 1 & 1 \end{pmatrix}`, `x = 1`, `k = (1, 1)`, the left-hand side
`H_{(1,1)}((1, 1)^T; I_2) = 1`, whereas replacing the symmetrized multi-index sum
`\sum_{\alpha \sim k}` in `multCoeff` by the single canonical tuple `I_2^{\mkron k \tsp}`
(`paperMultCoeff`) yields `1/2`. -/
theorem eq_mainresult_erratum_unsymmetrized_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℕ := fun _ ↦ 1
    S.PosDef ∧ U.PosDef ∧
      mvHermite S k (Lᵀ *ᵥ x) = 1 ∧
      (∑ q ∈ multSumIndexFinset 1 (multiIndexAbs k),
        paperMultCoeff k q (S⁻¹ * Lᵀ * U) S U * mvHermite U q x) = (1 / 2 : ℝ) ∧
      mvHermite S k (Lᵀ *ᵥ x) ≠
        ∑ q ∈ multSumIndexFinset 1 (multiIndexAbs k),
          paperMultCoeff k q (S⁻¹ * Lᵀ * U) S U * mvHermite U q x := by
  intro S U L x k
  refine ⟨posDef_one_fin 2, posDef_one_fin 1,
    unsymm_erratum_lhs, unsymm_erratum_rhs, ?_⟩
  rw [unsymm_erratum_lhs, unsymm_erratum_rhs]
  norm_num

private theorem witnessS_posDef :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext i
      fin_cases i <;> simp [hall]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
    rcases hne with h0 | h1
    · have hp : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have hp : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

private theorem witnessU_posDef :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (3 : ℝ) else -1)
      else (if j = 0 then -1 else 2)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext i
      fin_cases i <;> simp [hall]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
    rcases hne with h0 | h1
    · have hp : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
    · have hp : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]

/-- **Joint non-vacuity witness for `mvHermite_mul_transpose`:**
explicit non-diagonal `2 \times 2` symmetric positive definite matrices
`S = [[2, 1], [1, 2]]` and `U = [[3, -1], [-1, 2]]` together with nonzero `\Lambda = I_2` and
`x = (1, 1)` satisfy all hypotheses of `mvHermite_mul_transpose` and yield a nonzero value `1`. -/
theorem mvHermite_mul_transpose_nonvacuous_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 3 else -1) else (if j = 0 then -1 else 2)
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := fun _ ↦ 1
    let k : Fin 2 → ℕ := 0
    S.PosDef ∧ U.PosDef ∧ L ≠ 0 ∧ x ≠ 0 ∧
      mvHermite S k (Lᵀ *ᵥ x) = 1 ∧
      (∑ q ∈ multSumIndexFinset 2 (multiIndexAbs k),
        multCoeff k q (S⁻¹ * Lᵀ * U) S U * mvHermite U q x) ≠ 0 := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 3 else -1) else (if j = 0 then -1 else 2)
  have hS : S.PosDef := witnessS_posDef
  have hU : U.PosDef := witnessU_posDef
  have hL : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := one_ne_zero
  have hx : (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hlhs :
      mvHermite S (0 : Fin 2 → ℕ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ ↦ 1) = 1 := by
    rw [mvHermite_apply]
    have hsum0 : (∑ i : Fin 2, (0 : Fin 2 → ℕ) i) = 0 := by simp
    have hmpd :
        multiPartialDeriv (0 : Fin 2 → ℕ)
          (fun y ↦ Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (S⁻¹ *ᵥ y))))
          ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ ↦ 1) =
        Real.exp (-(1 / 2 : ℝ) *
          (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ
            (S⁻¹ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ ↦ 1)))) := by
      simp [multiPartialDeriv_apply, List.finRange_succ]
    rw [hsum0, pow_zero, one_mul, hmpd, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hrhs :
      (∑ q ∈ multSumIndexFinset 2 (multiIndexAbs (0 : Fin 2 → ℕ)),
        multCoeff 0 q (S⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * U) S U *
        mvHermite U q (fun _ ↦ 1)) ≠ 0 := by
    rw [← mvHermite_mul_transpose hS hU (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) 0, hlhs]
    exact one_ne_zero
  exact ⟨hS, hU, hL, hx, hlhs, hrhs⟩

end Papers.arxiv_2601_19954
