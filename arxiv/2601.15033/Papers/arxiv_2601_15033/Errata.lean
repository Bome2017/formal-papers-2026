module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando De Terán, Froilán M. Dopico,
   "Generic real Jordan canonical forms", arXiv:2601.15033, https://arxiv.org/abs/2601.15033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15033.Defs

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Topology.Instances.Matrix

/-!
# Errata Disproofs for the Literal Positivity Condition in Section 2

In Section 2 ( and ) of De Terán and Dopico,
*Generic real Jordan canonical forms* (`arXiv:2601.15033v1`), the definitions of the grouped real
Jordan canonical form and real similarity bundle literally write $\tilde a_i, \tilde b_i > 0$ and
$a_i, b_i > 0$, whereas $\tilde a_i, a_i \in \mathbb{R}$ and $\tilde b_i, b_i > 0$ are required
elsewhere in the paper (and in Theorem `\ref{main.th}`).

Working purely under standard Lean axioms, this file defines `literalRealBundle` using the
literal conditions $0 < \tilde a_i \land 0 < \tilde b_i$ and $0 < a_i \land 0 < b_i$, and proves:
1. `errata_literal_bundle_empty_counterexample`: the literal bundle of
   `Matrix.realModalBlock (-1) 1` is empty.
2. `errata_literal_mainid_false_fin_two`: for `n = 2`, `Matrix.realModalBlock (-1) 1` does not
   belong to the union of closures of the generic literal bundles `\eqref{mainid}` for any seed
   parameters `(a, b, c)` satisfying `0 < b t i`.
3. `errata_literal_hypotheses_inhabited`: joint non-vacuity witness showing all seed hypotheses of
   Theorem `\ref{main.th}` are simultaneously satisfiable at `n = 2`.
4. `errata_literal_mainid_not_univ_fin_two`: refutation of the universal `n = 2` identity
   `\eqref{mainid}` under the literal positivity condition and all Theorem `\ref{main.th}` seed
   hypotheses.

## Main declarations

* `Papers.arxiv_2601_15033.literalRealBundle`
* `Papers.arxiv_2601_15033.errata_literal_bundle_empty_counterexample`
* `Papers.arxiv_2601_15033.errata_literal_mainid_false_fin_two`
* `Papers.arxiv_2601_15033.errata_literal_hypotheses_inhabited`
* `Papers.arxiv_2601_15033.errata_literal_mainid_not_univ_fin_two`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_15033

open Finset Polynomial

/-- The literal real similarity bundle `\mathcal{B}_{\mathbb{R}}(A)` obtained by taking
`\tilde a_i, \tilde b_i > 0` and `a_i, b_i > 0` verbatim as written in `\eqref{rjcf}` and
`\eqref{bundle}`. -/
def literalRealBundle {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M : Matrix (Fin n) (Fin n) ℝ |
    ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
      (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
      (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
      (a_tilde b_tilde : Fin r → ℝ) (c_tilde : Fin s → ℝ)
      (a b : Fin r → ℝ) (c : Fin s → ℝ),
      (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧
      (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
      (∀ i, 0 < a_tilde i ∧ 0 < b_tilde i) ∧
      Function.Injective (fun i ↦ (a_tilde i, b_tilde i)) ∧
      Function.Injective c_tilde ∧
      A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum) ∧
      (∀ i, 0 < a i ∧ 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
      Function.Injective c ∧
      M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum)}

/-- Definitional expansion of `literalRealBundle`. -/
theorem literalRealBundle_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    literalRealBundle A =
      {M : Matrix (Fin n) (Fin n) ℝ |
        ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
          (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
          (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
          (a_tilde b_tilde : Fin r → ℝ) (c_tilde : Fin s → ℝ)
          (a b : Fin r → ℝ) (c : Fin s → ℝ),
          (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧
          (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
          (∀ i, 0 < a_tilde i ∧ 0 < b_tilde i) ∧
          Function.Injective (fun i ↦ (a_tilde i, b_tilde i)) ∧
          Function.Injective c_tilde ∧
          A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum) ∧
          (∀ i, 0 < a i ∧ 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
          Function.Injective c ∧
          M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum)} := by
  rfl

/-- Membership characterization for `literalRealBundle A`. -/
theorem mem_literalRealBundle_iff {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ literalRealBundle A ↔
      ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
        (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
        (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
        (a_tilde b_tilde : Fin r → ℝ) (c_tilde : Fin s → ℝ)
        (a b : Fin r → ℝ) (c : Fin s → ℝ),
        (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧
        (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
        (∀ i, 0 < a_tilde i ∧ 0 < b_tilde i) ∧
        Function.Injective (fun i ↦ (a_tilde i, b_tilde i)) ∧
        Function.Injective c_tilde ∧
        A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum) ∧
        (∀ i, 0 < a i ∧ 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
        Function.Injective c ∧
        M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum) := by
  rfl

private lemma charpoly_realModalBlock_neg_one_one :
    (Matrix.realModalBlock (-1 : ℝ) 1).charpoly = (X + 1) ^ 2 + 1 := by
  rw [Matrix.charpoly_realModalBlock]
  simp [sub_neg_eq_add]

private lemma coeff_one_charpoly_realModalBlock_neg_one_one :
    (Matrix.realModalBlock (-1 : ℝ) 1).charpoly.coeff 1 = 2 := by
  rw [charpoly_realModalBlock_neg_one_one]
  have h : (X + 1 : ℝ[X]) ^ 2 + 1 = X ^ 2 + C 2 * X + C 2 := by
    simp only [map_ofNat]
    ring
  rw [h]
  simp

private lemma coeff_zero_charpoly_realModalBlock_neg_one_one :
    (Matrix.realModalBlock (-1 : ℝ) 1).charpoly.coeff 0 = 2 := by
  rw [charpoly_realModalBlock_neg_one_one]
  have h : (X + 1 : ℝ[X]) ^ 2 + 1 = X ^ 2 + C 2 * X + C 2 := by
    simp only [map_ofNat]
    ring
  rw [h]
  simp

private lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 + C (M.charpoly.coeff 1) * X + C (M.charpoly.coeff 0) := by
  have hdeg : M.charpoly.natDegree = 2 := by
    simp [Fintype.card_fin]
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  ext m
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · have hlead : M.charpoly.coeff M.charpoly.natDegree = 1 := hmonic.leadingCoeff
    rw [hdeg] at hlead
    simp [hlead]
  · have hlt : M.charpoly.natDegree < m + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp [Polynomial.coeff_X_pow]

/-- Counterexample showing that under the literal condition `\tilde a_i, \tilde b_i > 0` in
`\eqref{rjcf}` and `\eqref{bundle}`, the bundle of `Matrix.realModalBlock (-1) 1` is empty. -/
theorem errata_literal_bundle_empty_counterexample :
    literalRealBundle (Matrix.realModalBlock (-1 : ℝ) 1) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_literalRealBundle_iff] at hM
  rcases hM with ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, a, b, c,
    _, _, _, _, hab_t, _, _, hA, _, _, _, _⟩
  have hchar : (Matrix.realModalBlock (-1 : ℝ) 1).charpoly =
      (groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum).charpoly :=
    mem_realOrbit_charpoly_eq hA
  have hmap : ((Matrix.realModalBlock (-1 : ℝ) 1).map (algebraMap ℝ ℂ)).charpoly =
      ((groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum).map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hchar]
  let z : ℂ := (-1 : ℂ) + Complex.I
  have hlhs :
      (((Matrix.realModalBlock (-1 : ℝ) 1).map (algebraMap ℝ ℂ)).charpoly).eval z = 0 := by
    rw [Matrix.charpoly_map, charpoly_realModalBlock_neg_one_one]
    simp [z]
  have hrhs :
      (((groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum).map (algebraMap ℝ ℂ)).charpoly).eval z = 0 :=
    by rw [← hmap, hlhs]
  rw [charpoly_groupedRJCFMatrix_map_complex] at hrhs
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hrhs
  rcases hrhs with hC | hR
  · rw [Finset.prod_eq_zero_iff] at hC
    rcases hC with ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨j, _, hj⟩
    have hmul := eq_zero_of_pow_eq_zero hj
    rcases mul_eq_zero.mp hmul with hplus | hminus
    · have hz : z = (a_t i : ℂ) + (b_t i : ℂ) * Complex.I := sub_eq_zero.mp hplus
      have hre := congrArg Complex.re hz
      simp only [z, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_im,
        mul_zero, add_zero] at hre
      linarith [(hab_t i).1]
    · have hz : z = (a_t i : ℂ) - (b_t i : ℂ) * Complex.I := sub_eq_zero.mp hminus
      have hre := congrArg Complex.re hz
      simp only [z, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
        Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_im,
        mul_zero, add_zero] at hre
      linarith [(hab_t i).1]
  · rw [Finset.prod_eq_zero_iff] at hR
    rcases hR with ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨j, _, hj⟩
    have hz : z = (c_t i : ℂ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hj)
    have him := congrArg Complex.im hz
    simp [z] at him

private lemma discr_nonneg_of_mem_literalRealBundle_t0
    (a₀ b₀ : Fin 0 → ℝ) (c₀ : Fin (2 - 2 * 0) → ℝ)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ literalRealBundle (genericRJCFMatrix (by omega : 2 * 0 ≤ 2) a₀ b₀ c₀)) :
    0 ≤ (M.charpoly.coeff 1) ^ 2 - 4 * M.charpoly.coeff 0 := by
  rw [mem_literalRealBundle_iff] at hM
  rcases hM with ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, a', b', c',
    hd, hℓ, he, hk, hab_t, _, _, hG₀, _, _, _, hM⟩
  have hr : r = 0 := by
    by_contra hr_ne
    let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr_ne⟩
    let j₀ : Fin (d i₀) := ⟨0, hd i₀⟩
    let z : ℂ := (a_t i₀ : ℂ) + (b_t i₀ : ℂ) * Complex.I
    have hcharG := mem_realOrbit_charpoly_eq hG₀
    have hmap :
        ((genericRJCFMatrix (by omega : 2 * 0 ≤ 2) a₀ b₀ c₀).map (algebraMap ℝ ℂ)).charpoly =
          ((groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum).map (algebraMap ℝ ℂ)).charpoly := by
      rw [Matrix.charpoly_map, Matrix.charpoly_map, hcharG]
    have hzero_rhs :
        (((groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum).map (algebraMap ℝ ℂ)).charpoly).eval z =
          0 := by
      rw [charpoly_groupedRJCFMatrix_map_complex]
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
      left
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hℓ_pos : 0 < ℓ i₀ j₀ := hℓ i₀ j₀
      simp [z, Nat.ne_of_gt hℓ_pos]
    have hzero_lhs :
        (((genericRJCFMatrix (by omega : 2 * 0 ≤ 2) a₀ b₀ c₀).map
          (algebraMap ℝ ℂ)).charpoly).eval z = 0 := by
      rw [hmap, hzero_rhs]
    rw [charpoly_genericRJCFMatrix_map_complex] at hzero_lhs
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hzero_lhs
    rw [Finset.prod_eq_zero_iff] at hzero_lhs
    rcases hzero_lhs with ⟨j, _, hj⟩
    have hz : z = (c₀ j : ℂ) := sub_eq_zero.mp hj
    have him := congrArg Complex.im hz
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    linarith [(hab_t i₀).2]
  have : IsEmpty (Fin r) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  have hsum_s : ∑ i : Fin s, ∑ j : Fin (e i), k i j = 2 := by
    simpa [Fintype.sum_empty] using hsum
  have hs : s ≠ 0 := by
    intro hs0
    have : IsEmpty (Fin s) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    simp at hsum_s
  let i₁ : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
  let j₁ : Fin (e i₁) := ⟨0, he i₁⟩
  have heval_zero : M.charpoly.eval (c' i₁) = 0 := by
    rw [mem_realOrbit_charpoly_eq hM, charpoly_groupedRJCFMatrix]
    simp only [Fintype.prod_empty, one_mul, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
    have hk_pos : 0 < k i₁ j₁ := hk i₁ j₁
    simp [Nat.ne_of_gt hk_pos]
  rw [charpoly_fin_two_eq M] at heval_zero
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] at heval_zero
  have hsq : (M.charpoly.coeff 1) ^ 2 - 4 * M.charpoly.coeff 0 =
      (M.charpoly.coeff 1 + 2 * c' i₁) ^ 2 := by
    nlinarith
  rw [hsq]
  exact sq_nonneg _

private lemma coeff_one_nonpos_of_mem_literalRealBundle_t1
    (a₁ b₁ : Fin 1 → ℝ) (c₁ : Fin (2 - 2 * 1) → ℝ) (hb₁ : 0 < b₁ 0)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ literalRealBundle (genericRJCFMatrix (by omega : 2 * 1 ≤ 2) a₁ b₁ c₁)) :
    M.charpoly.coeff 1 ≤ 0 := by
  rw [mem_literalRealBundle_iff] at hM
  rcases hM with ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, a', b', c',
    hd, hℓ, he, hk, _, _, _, hG₁, hab', _, _, hM⟩
  have hs : s = 0 := by
    by_contra hs_ne
    let i₁ : Fin s := ⟨0, Nat.pos_of_ne_zero hs_ne⟩
    let j₁ : Fin (e i₁) := ⟨0, he i₁⟩
    have hzero_rhs :
        (groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum).charpoly.eval (c_t i₁) = 0 := by
      rw [charpoly_groupedRJCFMatrix]
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
      right
      refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
      have hk_pos : 0 < k i₁ j₁ := hk i₁ j₁
      simp [Nat.ne_of_gt hk_pos]
    have hzero_lhs :
        (genericRJCFMatrix (by omega : 2 * 1 ≤ 2) a₁ b₁ c₁).charpoly.eval (c_t i₁) = 0 := by
      rw [mem_realOrbit_charpoly_eq hG₁, hzero_rhs]
    rw [charpoly_genericRJCFMatrix] at hzero_lhs
    have : IsEmpty (Fin (2 - 2 * 1)) := ⟨fun j ↦ absurd j.isLt (by omega)⟩
    simp only [Fin.prod_univ_one, Fintype.prod_empty, mul_one, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hzero_lhs
    nlinarith [sq_nonneg (c_t i₁ - a₁ 0), sq_pos_of_pos hb₁]
  have : IsEmpty (Fin s) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  have hsum_c : ∑ i : Fin r, ∑ j : Fin (d i), 2 * ℓ i j = 2 := by
    simpa [Fintype.sum_empty] using hsum
  have hi_ge : ∀ i : Fin r, 2 ≤ ∑ j : Fin (d i), 2 * ℓ i j := by
    intro i
    let j₀ : Fin (d i) := ⟨0, hd i⟩
    have hle : 2 * ℓ i j₀ ≤ ∑ j : Fin (d i), 2 * ℓ i j :=
      Finset.single_le_sum (f := fun j ↦ 2 * ℓ i j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    have hℓ_pos : 0 < ℓ i j₀ := hℓ i j₀
    omega
  have hr_le : 2 * r ≤ 2 := by
    calc 2 * r = ∑ _ : Fin r, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin r, ∑ j : Fin (d i), 2 * ℓ i j :=
        Finset.sum_le_sum (fun i _ ↦ hi_ge i)
      _ = 2 := hsum_c
  have hr : r = 1 := by
    by_contra hr_ne
    have hr0 : r = 0 := by omega
    have : IsEmpty (Fin r) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    simp at hsum_c
  let i₀ : Fin r := ⟨0, by omega⟩
  have hsum_d : ∑ j : Fin (d i₀), 2 * ℓ i₀ j = 2 := by
    have huniq : ∀ i : Fin r, i = i₀ := fun i ↦ Fin.ext (by omega)
    have hsingle : (∑ i : Fin r, ∑ j : Fin (d i), 2 * ℓ i j) = ∑ j : Fin (d i₀), 2 * ℓ i₀ j :=
      Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
    rw [← hsingle, hsum_c]
  have hd_le : 2 * d i₀ ≤ 2 := by
    have hj_ge : ∀ j : Fin (d i₀), 2 ≤ 2 * ℓ i₀ j := fun j ↦ by
      have hℓ_pos : 0 < ℓ i₀ j := hℓ i₀ j
      omega
    calc 2 * d i₀ = ∑ _ : Fin (d i₀), 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin (d i₀), 2 * ℓ i₀ j := Finset.sum_le_sum (fun j _ ↦ hj_ge j)
      _ = 2 := hsum_d
  have hd₀ : d i₀ = 1 := by
    have hpos := hd i₀
    omega
  let j₀ : Fin (d i₀) := ⟨0, by omega⟩
  have hℓ₀ : ℓ i₀ j₀ = 1 := by
    have huniq : ∀ j : Fin (d i₀), j = j₀ := fun j ↦ Fin.ext (by omega)
    have hprod : ∑ j : Fin (d i₀), 2 * ℓ i₀ j = 2 * ℓ i₀ j₀ :=
      Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hj ↦ absurd (Finset.mem_univ j₀) hj)
    omega
  have hcharM : M.charpoly = (X - C (a' i₀)) ^ 2 + C (b' i₀ ^ 2) := by
    rw [mem_realOrbit_charpoly_eq hM, charpoly_groupedRJCFMatrix]
    simp only [Fintype.prod_empty, mul_one]
    have huniq_i : ∀ i : Fin r, i = i₀ := fun i ↦ Fin.ext (by omega)
    have huniq_j : ∀ j : Fin (d i₀), j = j₀ := fun j ↦ Fin.ext (by omega)
    rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ absurd (huniq_i i) hi)
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ absurd (huniq_j j) hj)
      (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
    rw [hℓ₀, pow_one]
  rw [hcharM]
  have hexp : (X - C (a' i₀)) ^ 2 + C (b' i₀ ^ 2) =
      X ^ 2 + C (-2 * a' i₀) * X + C (a' i₀ ^ 2 + b' i₀ ^ 2) := by
    simp only [map_add, map_mul, map_neg, map_ofNat, map_pow]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.one_ne_zero, zero_add]
  linarith [(hab' i₀).1]

/-- Disproof of the literal `n = 2` identity `\eqref{mainid}` when `0 < a_i` is required in
`\eqref{rjcf}` and `\eqref{bundle}`: for any seed parameters `(a, b, c)` satisfying the Theorem
`\ref{main.th}` condition `0 < b_i`, `Matrix.realModalBlock (-1) 1` lies outside the union of
closures of the literal generic bundles. -/
theorem errata_literal_mainid_false_fin_two
    (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (2 - 2 * t) → ℝ)
    (hb : ∀ t, 2 * t ≤ 2 → ∀ i, 0 < b t i) :
    Matrix.realModalBlock (-1 : ℝ) 1 ∉
      ⋃ (t : ℕ) (_ : t ≤ 2 / 2),
        closure (literalRealBundle
          (genericRJCFMatrix (by omega : 2 * t ≤ 2) (a t) (b t) (c t))) := by
  intro hmem
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨t, ht_div, ht_mem⟩
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases ht01 with rfl | rfl
  · let F : Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun M ↦ (M.charpoly.coeff 1) ^ 2 - 4 * M.charpoly.coeff 0
    have hcont : Continuous F :=
      ((Matrix.continuous_charpoly_coeff (n := Fin 2) (R := ℝ) 1).pow 2).sub
        (continuous_const.mul (Matrix.continuous_charpoly_coeff (n := Fin 2) (R := ℝ) 0))
    have hclosed : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | 0 ≤ F M} :=
      isClosed_Ici.preimage hcont
    have hsub :
        literalRealBundle (genericRJCFMatrix (by omega : 2 * 0 ≤ 2) (a 0) (b 0) (c 0)) ⊆
          {M : Matrix (Fin 2) (Fin 2) ℝ | 0 ≤ F M} :=
      fun M hM ↦ discr_nonneg_of_mem_literalRealBundle_t0 (a 0) (b 0) (c 0) hM
    have hnonneg : 0 ≤ F (Matrix.realModalBlock (-1 : ℝ) 1) :=
      closure_minimal hsub hclosed ht_mem
    dsimp [F] at hnonneg
    rw [coeff_one_charpoly_realModalBlock_neg_one_one,
      coeff_zero_charpoly_realModalBlock_neg_one_one] at hnonneg
    norm_num at hnonneg
  · have hb1 : 0 < b 1 0 := hb 1 (by omega) 0
    let G : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ M.charpoly.coeff 1
    have hcont : Continuous G := Matrix.continuous_charpoly_coeff (n := Fin 2) (R := ℝ) 1
    have hclosed : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | G M ≤ 0} :=
      isClosed_Iic.preimage hcont
    have hsub :
        literalRealBundle (genericRJCFMatrix (by omega : 2 * 1 ≤ 2) (a 1) (b 1) (c 1)) ⊆
          {M : Matrix (Fin 2) (Fin 2) ℝ | G M ≤ 0} :=
      fun M hM ↦ coeff_one_nonpos_of_mem_literalRealBundle_t1 (a 1) (b 1) (c 1) hb1 hM
    have hnonpos : G (Matrix.realModalBlock (-1 : ℝ) 1) ≤ 0 :=
      closure_minimal hsub hclosed ht_mem
    dsimp [G] at hnonpos
    rw [coeff_one_charpoly_realModalBlock_neg_one_one] at hnonpos
    norm_num at hnonpos

/-- Joint non-vacuity witness showing that all Theorem `\ref{main.th}` seed hypotheses (`0 < b_i`
and pairwise distinctness) are simultaneously satisfiable for `n = 2`. -/
theorem errata_literal_hypotheses_inhabited :
    ∃ (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (2 - 2 * t) → ℝ),
      (∀ t, 2 * t ≤ 2 → ∀ i, 0 < b t i) ∧
      (∀ t, 2 * t ≤ 2 → Function.Injective (fun i ↦ (a t i, b t i))) ∧
      (∀ t, 2 * t ≤ 2 → Function.Injective (c t)) := by
  refine ⟨fun _ _ ↦ 1, fun _ i ↦ (i : ℝ) + 1, fun _ j ↦ (j : ℝ), ?_, ?_, ?_⟩
  · intro _ _ _
    positivity
  · intro _ _ i j h
    have hb := congrArg Prod.snd h
    exact Fin.ext (Nat.cast_injective (add_right_cancel hb))
  · intro _ _ i j h
    exact Fin.ext (Nat.cast_injective h)

/-- Refutation of the universal `n = 2` identity `\eqref{mainid}` under the literal
`\eqref{rjcf}`/`\eqref{bundle}` positivity condition and all parameter hypotheses of Theorem
`\ref{main.th}`. -/
theorem errata_literal_mainid_not_univ_fin_two :
    ¬ ∀ (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (2 - 2 * t) → ℝ),
      (∀ t, 2 * t ≤ 2 → ∀ i, 0 < b t i) →
      (∀ t, 2 * t ≤ 2 → Function.Injective (fun i ↦ (a t i, b t i))) →
      (∀ t, 2 * t ≤ 2 → Function.Injective (c t)) →
      (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
        ⋃ (t : ℕ) (_ : t ≤ 2 / 2),
          closure (literalRealBundle
            (genericRJCFMatrix (by omega : 2 * t ≤ 2) (a t) (b t) (c t))) := by
  intro h
  rcases errata_literal_hypotheses_inhabited with ⟨a, b, c, hb, hab_inj, hc_inj⟩
  have huniv := h a b c hb hab_inj hc_inj
  have hmem :
      Matrix.realModalBlock (-1 : ℝ) 1 ∈ (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    Set.mem_univ _
  rw [huniv] at hmem
  exact errata_literal_mainid_false_fin_two a b c hb hmem

end Papers.arxiv_2601_15033
