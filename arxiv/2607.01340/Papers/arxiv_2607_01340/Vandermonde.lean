module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2607_01340.Defs

import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# Vandermonde Matrices, Elementary Symmetric Identities, and Sample Distortion

Formalization of the linear-algebraic and symmetric-polynomial results in Appendix A.1
(`main.tex:973-1404`) of Blanco-Chacón, Martín Sánchez-Ledesma, and Durán Díaz,
*Extensions of root-based attacks against PLWE via isomorphisms of rings* (`arXiv:2607.01340`).

## Main results

* `Papers.arxiv_2607_01340.vandermonde_inv_row_sum` and
  `Papers.arxiv_2607_01340.vandermonde_inv_mul_vandermonde_col_zero`: Proposition `p.2`
  (`main.tex:973-1021`), showing that $V_a^{-1} V_b$ has the first standard basis vector as its
  first column.
* `Papers.arxiv_2607_01340.sum_elemSymm_eq_prod_sub`: Lemma `l.2` (`main.tex:1035-1048`),
  Vieta expansion of $\prod_{i=1}^n (\lambda - X_i)$ in terms of elementary symmetric polynomials.
* `Papers.arxiv_2607_01340.sum_elemSymmErase_eq_deletedProd`: Lemma `l.3` (`main.tex:1059-1071`),
  expansion of the deleted product $G_k(\lambda; X_1, \dotsc, X_n)$.
* `Papers.arxiv_2607_01340.vandermondeDenom_eq_sign_mul_deletedProd`: Lemma `l.4`
  (`main.tex:1248-1259`), relating $Q_j$ and $G_j(\beta_j)$.
* `Papers.arxiv_2607_01340.vandermonde_inv_apply`: Proposition `p.3` (`main.tex:1073-1100`),
  explicit entrywise formula for the inverse of a Vandermonde matrix.
* `Papers.arxiv_2607_01340.vandermonde_iso_apply`,
  `Papers.arxiv_2607_01340.vandermonde_iso_mulVec_zero_of_root_zero`,
  `Papers.arxiv_2607_01340.colSum_vandermonde_iso_of_root_one`,
  `Papers.arxiv_2607_01340.weightedColSum_vandermonde_iso_eq_pow`, and
  `Papers.arxiv_2607_01340.eval_transformed_at_root`: explicit analysis of the isomorphism
  matrix $M = V_g^{-1} V_f$ for evaluating roots $\beta = 0$, $\beta = 1$, and arbitrary
  $\beta_\ell$ (`main.tex:1134-1404`).
-/

open scoped Polynomial

public section

namespace Papers.arxiv_2607_01340

/-! ### Proposition `p.2`: First Column of $V_a^{-1} V_b$ -/

/-- The sum of the entries in row `i` of the inverse of an invertible Vandermonde matrix is `1`
for `i = 0` and `0` for `i ≠ 0` (`main.tex:1017-1018`). -/
public theorem vandermonde_inv_row_sum {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {a : Fin n → R} (ha : IsUnit (Matrix.vandermonde a).det) (i : Fin n) :
    ∑ j : Fin n, (Matrix.vandermonde a)⁻¹ i j = if i = 0 then 1 else 0 := by
  have hmul : Matrix.mulVec (Matrix.vandermonde a) (Pi.single (0 : Fin n) (1 : R)) = fun _ ↦ 1 := by
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.single_apply]
  have hinv := congrFun (congrArg (Matrix.mulVec (Matrix.vandermonde a)⁻¹) hmul) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec] at hinv
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hinv.symm

/-- Proposition `p.2` (`main.tex:973-1021`): for invertible Vandermonde matrices $V_a$ and $V_b$,
the first column of $V_a^{-1} V_b$ is the first standard basis vector $(1, 0, \dotsc, 0)^T$. -/
public theorem vandermonde_inv_mul_vandermonde_col_zero {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] {a : Fin n → R} (ha : IsUnit (Matrix.vandermonde a).det) (b : Fin n → R)
    (i : Fin n) :
    ((Matrix.vandermonde a)⁻¹ * Matrix.vandermonde b) i 0 = if i = 0 then 1 else 0 := by
  rw [Matrix.mul_apply]
  simpa [Matrix.vandermonde_apply] using vandermonde_inv_row_sum ha i

/-! ### Lemmas `l.2`, `l.3`, and `l.4`: Elementary Symmetric Polynomial Identities -/

private theorem sum_esymm_multiset_eq_prod_sub {R : Type*} [CommRing R]
    (s : Multiset R) (lam : R) :
    ∑ i ∈ Finset.range (s.card + 1), (-1 : R) ^ (s.card - i) * lam ^ i * s.esymm (s.card - i) =
      (s.map fun r ↦ lam - r).prod := by
  have hpoly := Multiset.prod_X_sub_X_eq_sum_esymm s
  have heval := congrArg (Polynomial.evalRingHom lam) hpoly
  simp only [Polynomial.coe_evalRingHom] at heval
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at heval
  have hlhs : (Multiset.map (Polynomial.eval lam ∘ fun t ↦ Polynomial.X - Polynomial.C t) s).prod =
      (s.map fun r ↦ lam - r).prod := by
    congr 1
    exact Multiset.map_congr rfl fun r _ ↦ by simp
  rw [hlhs] at heval
  have hrhs : Polynomial.eval lam
      (∑ j ∈ Finset.range (s.card + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (s.esymm j) * Polynomial.X ^ (s.card - j))) =
      ∑ j ∈ Finset.range (s.card + 1),
        Polynomial.eval lam
          ((-1 : R[X]) ^ j * (Polynomial.C (s.esymm j) * Polynomial.X ^ (s.card - j))) :=
    map_sum (Polynomial.evalRingHom lam) _ _
  rw [hrhs] at heval
  rw [heval]
  rw [← Finset.sum_range_reflect (fun j ↦
    Polynomial.eval lam ((-1 : R[X]) ^ j *
      (Polynomial.C (s.esymm j) * Polynomial.X ^ (s.card - j)))) (s.card + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : s.card + 1 - 1 - i = s.card - i := by omega
  have hsub2 : s.card - (s.card - i) = i := Nat.sub_sub_self hi'
  rw [hsub, hsub2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Lemma `l.2` (`main.tex:1035-1048`): the alternating sum of elementary symmetric polynomials
weighted by powers of $\lambda$ equals $\prod_{i=1}^n (\lambda - X_i)$. -/
public theorem sum_elemSymm_eq_prod_sub {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (lam : R) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * lam ^ i * elemSymm x (n - i) =
      ∏ i : Fin n, (lam - x i) := by
  have h := sum_esymm_multiset_eq_prod_sub (Finset.univ.val.map x) lam
  have hcard : (Finset.univ.val.map x).card = n := by simp
  rw [hcard] at h
  calc
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * lam ^ i * elemSymm x (n - i)
        = ∑ i ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - i) * lam ^ i * (Finset.univ.val.map x).esymm (n - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [elemSymm_eq_esymm]
    _ = (Multiset.map (fun r ↦ lam - r) (Finset.univ.val.map x)).prod := h
    _ = ∏ i : Fin n, (lam - x i) := by
        rw [Multiset.map_map]
        rfl

/-- Lemma `l.3` (`main.tex:1059-1071`): expansion of the deleted product
$G_k(\lambda; X_1, \dotsc, X_n) = \prod_{i \neq k} (\lambda - X_i)$ in terms of $E_{n-1-i, k}$. -/
public theorem sum_elemSymmErase_eq_deletedProd {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (lam : R) (k : Fin n) :
    ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.1) * lam ^ i.1 * elemSymmErase x (n - 1 - i.1) k =
      deletedProd lam x k := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.isLt)
  have h := sum_esymm_multiset_eq_prod_sub ((Finset.univ.erase k).val.map x) lam
  have hcard : ((Finset.univ.erase k).val.map x).card = n - 1 := by simp
  rw [hcard, Nat.sub_add_cancel hn] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  calc
    ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.1) * lam ^ i.1 * elemSymmErase x (n - 1 - i.1) k
        = ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.1) * lam ^ i.1 *
            ((Finset.univ.erase k).val.map x).esymm (n - 1 - i.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [elemSymmErase_eq_esymm]
    _ = (Multiset.map (fun r ↦ lam - r) ((Finset.univ.erase k).val.map x)).prod := h
    _ = deletedProd lam x k := by
        rw [deletedProd_eq_prod, Multiset.map_map]
        rfl

private theorem neg_one_pow_eq_of_even_add {R : Type*} [Ring R] {a b : ℕ}
    (h : Even (a + b)) : (-1 : R) ^ a = (-1 : R) ^ b := by
  rcases h with ⟨k, hk⟩
  have h1 : (-1 : R) ^ (a + b) = 1 := by
    rw [hk, ← two_mul, pow_mul]
    simp
  calc
    (-1 : R) ^ a = (-1 : R) ^ a * 1 := (mul_one _).symm
    _ = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := (mul_assoc _ _ _).symm
    _ = (-1 : R) ^ (a + b) * (-1 : R) ^ b := by rw [← pow_add]
    _ = (-1 : R) ^ b := by rw [h1, one_mul]

/-- Lemma `l.4` (`main.tex:1248-1259`):
$Q_j(\beta_1, \dotsc, \beta_N) = (-1)^{N + j} G_j(\beta_j; \beta_1, \dotsc, \beta_N)$
(written in 0-indexed `Fin n`, where the 1-based index is `j.1 + 1`). -/
public theorem vandermondeDenom_eq_sign_mul_deletedProd {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) :
    vandermondeDenom x j = (-1 : R) ^ (n + (j.1 + 1)) * deletedProd (x j) x j := by
  have hunion : Finset.univ.erase j =
      Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact lt_asymm h1 h2
  have hG : deletedProd (x j) x j =
      (∏ l ∈ Finset.univ.filter (· < j), (x j - x l)) *
        (∏ l ∈ Finset.univ.filter (j < ·), (x j - x l)) := by
    rw [deletedProd_eq_prod, hunion, Finset.prod_union hdisj]
  have hflip : ∏ l ∈ Finset.univ.filter (j < ·), (x l - x j) =
      (-1 : R) ^ (Finset.univ.filter (j < ·)).card *
        ∏ l ∈ Finset.univ.filter (j < ·), (x j - x l) := by
    calc
      ∏ l ∈ Finset.univ.filter (j < ·), (x l - x j)
          = ∏ l ∈ Finset.univ.filter (j < ·), (-1 : R) * (x j - x l) := by
              refine Finset.prod_congr rfl fun l _ ↦ by ring
      _ = (-1 : R) ^ (Finset.univ.filter (j < ·)).card *
            ∏ l ∈ Finset.univ.filter (j < ·), (x j - x l) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.univ.filter (j < ·)).card = n - 1 - j.1 := by
    have hcard_lt : (Finset.univ.filter (· < j)).card = j.1 := by
      have hbi : (Finset.univ.filter (· < j)).card = (Finset.Iio j).card := by
        congr 1; ext l; simp
      rw [hbi, Fin.card_Iio]
    have hsum : (Finset.univ.filter (· < j)).card + (Finset.univ.filter (j < ·)).card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hunion,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hsign : (-1 : R) ^ (Finset.univ.filter (j < ·)).card = (-1 : R) ^ (n + (j.1 + 1)) := by
    rw [hcard]
    refine neg_one_pow_eq_of_even_add ?_
    refine ⟨n, ?_⟩
    have hj : j.1 < n := j.isLt
    omega
  rw [vandermondeDenom_eq_prod_mul_prod, hG, hflip, hsign]
  ring

/-- The Vandermonde denominator $Q_j(\xi_1, \dotsc, \xi_n)$ is nonzero whenever the nodes
$\xi$ are pairwise distinct over an integral domain. -/
public theorem vandermondeDenom_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : Fin n → R} (hx : Function.Injective x) (j : Fin n) :
    vandermondeDenom x j ≠ 0 := by
  rw [vandermondeDenom_eq_sign_mul_deletedProd]
  refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
  rw [deletedProd_eq_prod, Finset.prod_ne_zero_iff]
  intro i hi
  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
  exact sub_ne_zero.mpr fun h ↦ hne (hx h.symm)

/-! ### Proposition `p.3`: Explicit Inverse of a Vandermonde Matrix -/

/-- Proposition `p.3` (`main.tex:1073-1100`): for pairwise distinct nodes
$\xi_1, \dotsc, \xi_n$ over a field `F`, the `(i, j)` entry of the inverse Vandermonde matrix is
$$V^{-1}_{i,j} = (-1)^{i+j} \frac{E_{n-1-i, j}(\xi_1, \dotsc, \xi_n)}{Q_j(\xi_1, \dotsc, \xi_n)}$$
(written in 0-indexed `Fin n`, where $(-1)^{(i+1)+(j+1)} = (-1)^{i+j}$). -/
public theorem vandermonde_inv_apply {F : Type*} [Field F] {n : ℕ}
    {ξ : Fin n → F} (hξ : Function.Injective ξ) (i j : Fin n) :
    (Matrix.vandermonde ξ)⁻¹ i j =
      (-1 : F) ^ (i.1 + j.1) * elemSymmErase ξ (n - 1 - i.1) j / vandermondeDenom ξ j := by
  let W : Matrix (Fin n) (Fin n) F := Matrix.of fun a b ↦
    (-1 : F) ^ (a.1 + b.1) * elemSymmErase ξ (n - 1 - a.1) b / vandermondeDenom ξ b
  have hVW : Matrix.vandermonde ξ * W = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hQne : vandermondeDenom ξ c ≠ 0 := vandermondeDenom_ne_zero hξ c
    have hsign_eq : ∀ k : Fin n,
        (-1 : F) ^ (k.1 + c.1) = (-1 : F) ^ (n + (c.1 + 1)) * (-1 : F) ^ (n - 1 - k.1) := by
      intro k
      rw [← pow_add]
      refine neg_one_pow_eq_of_even_add ?_
      have hk : k.1 < n := k.isLt
      refine ⟨n + c.1, ?_⟩
      omega
    have hsum :
        ∑ k : Fin n, Matrix.vandermonde ξ r k * W k c =
          (-1 : F) ^ (n + (c.1 + 1)) * deletedProd (ξ r) ξ c / vandermondeDenom ξ c := by
      calc
        ∑ k : Fin n, Matrix.vandermonde ξ r k * W k c
            = ∑ k : Fin n,
                ((-1 : F) ^ (n + (c.1 + 1)) / vandermondeDenom ξ c) *
                  ((-1 : F) ^ (n - 1 - k.1) * (ξ r) ^ k.1 *
                    elemSymmErase ξ (n - 1 - k.1) c) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.vandermonde_apply, W, Matrix.of_apply, hsign_eq k]
              ring
        _ = ((-1 : F) ^ (n + (c.1 + 1)) / vandermondeDenom ξ c) *
              ∑ k : Fin n, (-1 : F) ^ (n - 1 - k.1) * (ξ r) ^ k.1 *
                elemSymmErase ξ (n - 1 - k.1) c := by
              rw [← Finset.mul_sum]
        _ = ((-1 : F) ^ (n + (c.1 + 1)) / vandermondeDenom ξ c) * deletedProd (ξ r) ξ c := by
              rw [sum_elemSymmErase_eq_deletedProd]
        _ = (-1 : F) ^ (n + (c.1 + 1)) * deletedProd (ξ r) ξ c / vandermondeDenom ξ c := by
              ring
    rw [hsum]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, ← vandermondeDenom_eq_sign_mul_deletedProd ξ r, div_self hQne]
    · simp only [hrc, ↓reduceIte]
      have hzero : deletedProd (ξ r) ξ c = 0 := by
        rw [deletedProd_eq_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ r⟩) (sub_self _)
      rw [hzero, mul_zero, zero_div]
  have hinv : (Matrix.vandermonde ξ)⁻¹ = W := Matrix.inv_eq_right_inv hVW
  rw [hinv]
  rfl

/-! ### Appendix A.1: Explicit Matrix Entries and Evaluation Reductions -/

/-- Weighted column sum $S_{j, \xi}(M) := \sum_{i=1}^N \xi^{i-1} M_{i,j}$ (`main.tex:1370`). -/
@[nolint defsWithUnderscore]
public def weightedColSum {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (xi : R) (j : Fin n) : R :=
  ∑ i : Fin n, xi ^ i.1 * M i j

/-- Unweighted column sum $S_j(M) := \sum_{i=1}^N M_{i,j}$ (`main.tex:1228`). -/
@[nolint defsWithUnderscore]
public def colSum {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) : R :=
  ∑ i : Fin n, M i j

/-- `colSum` is the specialization of `weightedColSum` to `ξ = 1`. -/
@[simp]
public theorem weightedColSum_one {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    weightedColSum M 1 j = colSum M j := by
  simp [weightedColSum, colSum]

/-- Equation `eq.4` (`main.tex:1266-1270`): entrywise expansion of the isomorphism matrix
$M = V_g^{-1} V_f$ in terms of the roots $\alpha_k, \beta_k$, denominators $Q_k$, and deleted
elementary symmetric polynomials $E_{N-1-i, k}$. -/
public theorem vandermonde_iso_apply {F : Type*} [Field F] {n : ℕ}
    {α β : Fin n → F} (hβ : Function.Injective β) (i j : Fin n) :
    ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) i j =
      ∑ k : Fin n,
        (-1 : F) ^ (i.1 + k.1) * (α k ^ j.1 / vandermondeDenom β k) *
          elemSymmErase β (n - 1 - i.1) k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vandermonde_inv_apply hβ, Matrix.vandermonde_apply]
  ring

/-- Appendix A.1.1 (`main.tex:1139-1141`): if $\beta_i = 0$ among pairwise distinct nodes
$\beta_1, \dotsc, \beta_N$, then the first row of $V_g^{-1}$ is `1` at column `i` and `0`
elsewhere. -/
public theorem vandermonde_inv_row_zero_of_root_zero {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {β : Fin n → F} (hβ : Function.Injective β) {i : Fin n} (hβi : β i = 0) (j : Fin n) :
    (Matrix.vandermonde β)⁻¹ 0 j = if j = i then 1 else 0 := by
  rw [vandermonde_inv_apply hβ]
  simp only [Fin.val_zero, zero_add, Nat.sub_zero]
  have hE : elemSymmErase β (n - 1) j = ∏ l ∈ Finset.univ.erase j, β l := by
    rw [elemSymmErase_eq_sum_powersetCard]
    have hcard : (Finset.univ.erase j).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
  rw [hE]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    have hQ : vandermondeDenom β j = (-1 : F) ^ j.1 * ∏ l ∈ Finset.univ.erase j, β l := by
      rw [vandermondeDenom_eq_sign_mul_deletedProd, hβi, deletedProd_eq_prod]
      have hprod : ∏ l ∈ Finset.univ.erase j, (0 - β l) =
          (-1 : F) ^ (n - 1) * ∏ l ∈ Finset.univ.erase j, β l := by
        calc
          ∏ l ∈ Finset.univ.erase j, (0 - β l)
              = ∏ l ∈ Finset.univ.erase j, (-1 : F) * β l := by
                  refine Finset.prod_congr rfl fun l _ ↦ by ring
          _ = (-1 : F) ^ (Finset.univ.erase j).card * ∏ l ∈ Finset.univ.erase j, β l := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = (-1 : F) ^ (n - 1) * ∏ l ∈ Finset.univ.erase j, β l := by
                  simp [Finset.card_erase_of_mem]
      rw [hprod, ← mul_assoc, ← pow_add]
      congr 1
      refine neg_one_pow_eq_of_even_add ?_
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      refine ⟨n + j.1, ?_⟩
      omega
    have hQne : vandermondeDenom β j ≠ 0 := vandermondeDenom_ne_zero hβ j
    rw [← hQ, div_self hQne]
  · simp only [hji, ↓reduceIte]
    have hzero : ∏ l ∈ Finset.univ.erase j, β l = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩) hβi
    rw [hzero, mul_zero, zero_div]

/-- Appendix A.1.1 (`main.tex:1141-1163`): if $\beta_i = 0$, the first row of $V_g^{-1} V_f$
consists of the powers $(1, \alpha_i, \dotsc, \alpha_i^{N-1})$. -/
public theorem vandermonde_iso_row_zero_of_root_zero {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α β : Fin n → F} (hβ : Function.Injective β) {i : Fin n} (hβi : β i = 0) (j : Fin n) :
    ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) 0 j = α i ^ j.1 := by
  rw [Matrix.mul_apply]
  simp [vandermonde_inv_row_zero_of_root_zero hβ hβi, Matrix.vandermonde_apply]

/-- Appendix A.1.1 (`main.tex:1170-1186`): evaluating the transformed sample
$\mathbf{b} = (V_g^{-1} V_f) \mathbf{a}$ at the root $\beta_i = 0$ yields
$b_0 = \sum_{j=0}^{N-1} a_j \alpha_i^j$. -/
public theorem vandermonde_iso_mulVec_zero_of_root_zero {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α β : Fin n → F} (hβ : Function.Injective β) {i : Fin n} (hβi : β i = 0) (a : Fin n → F) :
    (((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α).mulVec a) 0 =
      ∑ j : Fin n, a j * α i ^ j.1 := by
  simp only [Matrix.mulVec, dotProduct, vandermonde_iso_row_zero_of_root_zero hβ hβi]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Appendix A.1.3 (`main.tex:1370-1389`): for any root $\beta_\ell$ of $g$, the weighted column
sum $S_{j, \beta_\ell}(V_g^{-1} V_f)$ collapses to $\alpha_\ell^{j-1}$
(0-indexed: $\alpha_\ell^j$). -/
public theorem weightedColSum_vandermonde_iso_eq_pow {F : Type*} [Field F] {n : ℕ}
    {α β : Fin n → F} (hβ : Function.Injective β) (l j : Fin n) :
    weightedColSum ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) (β l) j = α l ^ j.1 := by
  have hdet : IsUnit (Matrix.vandermonde β).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hβ).isUnit
  have hmul : Matrix.vandermonde β * ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) =
      Matrix.vandermonde α := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hentry := congrFun (congrFun hmul l) j
  rw [Matrix.mul_apply, Matrix.vandermonde_apply] at hentry
  simpa [weightedColSum, Matrix.vandermonde_apply] using hentry

/-- Appendix A.1.2 (`main.tex:1327-1338`): when $\beta_i = 1$, the $j$-th column sum of
$M = V_g^{-1} V_f$ equals $\alpha_i^{j-1}$ (0-indexed: $\alpha_i^j$). -/
public theorem colSum_vandermonde_iso_of_root_one {F : Type*} [Field F] {n : ℕ}
    {α β : Fin n → F} (hβ : Function.Injective β) {i : Fin n} (hβi : β i = 1) (j : Fin n) :
    colSum ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) j = α i ^ j.1 := by
  rw [← weightedColSum_one, ← hβi]
  exact weightedColSum_vandermonde_iso_eq_pow hβ i j

/-- Appendix A.1.2 & A.1.3 (`main.tex:1344`, `1394`): evaluating the transformed polynomial
$\mathbf{b} = (V_g^{-1} V_f) \mathbf{a}$ at any root $\beta_\ell$ of $g$ yields exactly the
evaluation of the original sample $\mathbf{a}$ at the corresponding root $\alpha_\ell$ of $f$. -/
public theorem eval_transformed_at_root {F : Type*} [Field F] {n : ℕ}
    {α β : Fin n → F} (hβ : Function.Injective β) (l : Fin n) (a : Fin n → F) :
    ∑ i : Fin n,
        (((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α).mulVec a) i * (β l) ^ i.1 =
      ∑ j : Fin n, a j * (α l) ^ j.1 := by
  calc
    ∑ i : Fin n,
        (((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α).mulVec a) i * (β l) ^ i.1
        = ∑ i : Fin n, ∑ j : Fin n,
            (β l) ^ i.1 * ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) i j * a j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n,
          weightedColSum ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α) (β l) j * a j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [weightedColSum, Finset.sum_mul]
    _ = ∑ j : Fin n, a j * (α l) ^ j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [weightedColSum_vandermonde_iso_eq_pow hβ l j, mul_comm]

end Papers.arxiv_2607_01340
