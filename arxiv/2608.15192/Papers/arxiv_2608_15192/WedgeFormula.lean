module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inayat R. Bhat, "A Note on Frobenius
   Character Formula", arXiv:2608.15192, https://arxiv.org/abs/2608.15192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_15192.Complexity
public import Papers.arxiv_2608_15192.Preliminaries

/-!
# Wedge-Product Derivation of Frobenius's Character Formula and Subgroup Reduction

Formalizes Section 2 (*Methedology*, lines 152–246, `\label{eq:17}`–`\label{eq:28}`) of Inayat R.
Bhat, *"A Note on Frobenius Character Formula"* (`arXiv:2608.15192`):

1. **Single-row power-sum derivative (`\label{eq:17}`–`\label{eq:18}`)**: differentiating the
   multinomial expansion of `p_r^{ν_r}` with respect to `X_j` and cancelling `ν_r` expresses
   `p_r^{ν_r - 1} · (r X_j^{r - 1})` as a sum over weak compositions summing to `ν_r`.
2. **Two-block row permutation and sign (`\label{eq:21}`, lines 186 & 188)**: `blockRowPerm K`
   reorders the rows of `Fin n` so that active cycle indices `K` appear first in
   increasing order, followed by `Kᶜ` in increasing order, producing the permutation sign
   `Equiv.Perm.sign σ`.
3. **Subgroup reduction formula**: taking the wedge/determinant across `r ∈ K`
   and `r ∈ Kᶜ` without multiplying by `p_{(λ)} = ∏_{r ∈ K} p_r` expresses
   `(∏_{r ∈ K} p_r^{ν_r - 1}) V(x)` as a sum of two-block determinants over weak compositions.
4. **Main Frobenius wedge character formula**: multiplying by
   `p_{(λ)} = ∏_{r ∈ K} p_r` yields `p_{(l)} V(x)` as `p_{(λ)}` times the signed sum of
   two-block determinants over `compFamily n ν K`.

## Main declarations

- `Papers.arxiv_2608_15192.rowComposeCoeff`: integer multinomial-derivative coefficient
  `((ν_r - 1)! / ∏_{j'} k_{r, j'}!) * k_{r, j}`.
- `Papers.arxiv_2608_15192.pderiv_psum_pow`,
  `Papers.arxiv_2608_15192.psum_pow_sub_one_mul_monomial_eq_sum`: single-row derivative expansion.
- `Papers.arxiv_2608_15192.blockRowPerm`: two-block row ordering permutation for `K ⊆ Fin n`.
- `Papers.arxiv_2608_15192.wedgeBlockMatrix`: the `n × n` polynomial two-block determinant
  matrix.
- `Papers.arxiv_2608_15192.prod_psum_pow_sub_one_mul_vandermondePoly_eq_sum_det`: subgroup
  reduction formula.
- `Papers.arxiv_2608_15192.psumPart_mul_vandermondePoly_eq_sum_det`: main wedge character
  formula.

## Source correspondence

`file.tex`:
- `\label{eq:17}`–`\label{eq:18}`: `rowComposeCoeff`, `pderiv_psum_pow`,
  `psum_pow_sub_one_mul_monomial_eq_sum`.
- `\label{eq:19}`, `\label{eq:21}`: `blockRowPerm`, `wedgeBlockMatrix`,
  `det_jacobianMatrix_eq`, `psumPart_mul_vandermondePoly_eq_sum_det`,
  `wedgeBlockMatrix_eval_eq_scaled_rational`.
- `\label{eq:28}`: `prod_psum_pow_sub_one_mul_vandermondePoly_eq_sum_det`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15192

open Finset MvPolynomial TauCeti

/-! ### Single-row multinomial derivative -/

/-- The integer multinomial-derivative coefficient `((m - 1)! / ∏_{j'} k_{j'}!) * k_j` for a weak
composition `k : Fin n → ℕ` of `m`, equal to `0` if `k j = 0` and
`Nat.multinomial Finset.univ (Function.update k j (k j - 1))` otherwise. -/
def rowComposeCoeff {n : ℕ} (_m : ℕ) (k : Fin n → ℕ) (j : Fin n) : ℕ :=
  if k j = 0 then 0
  else Nat.multinomial Finset.univ (Function.update k j (k j - 1))

@[simp]
theorem rowComposeCoeff_of_eq_zero {n : ℕ} (m : ℕ) {k : Fin n → ℕ} {j : Fin n} (hk : k j = 0) :
    rowComposeCoeff m k j = 0 := by
  simp [rowComposeCoeff, hk]

theorem rowComposeCoeff_of_ne_zero {n : ℕ} (m : ℕ) {k : Fin n → ℕ} {j : Fin n} (hk : k j ≠ 0) :
    rowComposeCoeff m k j = Nat.multinomial Finset.univ (Function.update k j (k j - 1)) := by
  simp [rowComposeCoeff, hk]

/-- Identity `m * (((m - 1)! / ∏ k_{j'}!) * k_j) = (m! / ∏ k_{j'}!) * k_j` in `ℕ`. -/
theorem mul_rowComposeCoeff_eq {n : ℕ} (m : ℕ) (k : Fin n → ℕ) (hk : ∑ j : Fin n, k j = m)
    (j : Fin n) :
    m * rowComposeCoeff m k j = Nat.multinomial Finset.univ k * k j := by
  by_cases hkj : k j = 0
  · simp [rowComposeCoeff, hkj]
  rw [rowComposeCoeff_of_ne_zero m hkj]
  set k' : Fin n → ℕ := Function.update k j (k j - 1)
  have hkj_pos : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr hkj
  have hsum_k' : ∑ j' : Fin n, k' j' = m - 1 := by
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ j) (f := k) (b := k j - 1)
    simp only [Finset.sdiff_singleton_eq_erase] at h1
    have h2 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)
    change ∑ x : Fin n, k' x = m - 1
    rw [h1]
    omega
  have hm_pos : 1 ≤ m := by
    have hle : k j ≤ ∑ j' : Fin n, k j' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hprod_fac : ∏ j' : Fin n, (k j').factorial = k j * ∏ j' : Fin n, (k' j').factorial := by
    have h1 := Finset.prod_update_of_mem (Finset.mem_univ j)
      (f := fun j' => (k j').factorial) (b := (k j - 1).factorial)
    simp only [Finset.sdiff_singleton_eq_erase] at h1
    have h2 := Finset.mul_prod_erase Finset.univ (fun j' => (k j').factorial) (Finset.mem_univ j)
    have hcomp : (fun j' : Fin n => (k' j').factorial) =
        Function.update (fun j' => (k j').factorial) j (k j - 1).factorial := by
      ext j'
      by_cases hjj : j' = j <;> simp [k', hjj]
    have hfac_kj : (k j - 1).factorial * k j = (k j).factorial := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hkj
      rw [hc]
      simp [Nat.factorial_succ, mul_comm]
    rw [hcomp, h1, ← h2, ← mul_assoc]
    congr 1
    rw [mul_comm, hfac_kj]
  have hpos_prod : 0 < ∏ j' : Fin n, (k' j').factorial :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hspec_k' : Nat.multinomial Finset.univ k' * ∏ j' : Fin n, (k' j').factorial =
      (m - 1).factorial := by
    have h0 := Nat.multinomial_spec Finset.univ k'
    rw [hsum_k', mul_comm] at h0
    exact h0
  have hspec_k : Nat.multinomial Finset.univ k * ∏ j' : Fin n, (k j').factorial =
      m.factorial := by
    have h0 := Nat.multinomial_spec Finset.univ k
    rw [hk, mul_comm] at h0
    exact h0
  have hm_fac : m * (m - 1).factorial = m.factorial := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.factorial_succ]
  refine Nat.eq_of_mul_eq_mul_right hpos_prod ?_
  calc
    m * Nat.multinomial Finset.univ k' * ∏ j' : Fin n, (k' j').factorial
        = m * (Nat.multinomial Finset.univ k' * ∏ j' : Fin n, (k' j').factorial) := by ring
    _ = m * (m - 1).factorial := by rw [hspec_k']
    _ = m.factorial := hm_fac
    _ = Nat.multinomial Finset.univ k * ∏ j' : Fin n, (k j').factorial := hspec_k.symm
    _ = Nat.multinomial Finset.univ k * (k j * ∏ j' : Fin n, (k' j').factorial) := by
      rw [hprod_fac]
    _ = Nat.multinomial Finset.univ k * k j * ∏ j' : Fin n, (k' j').factorial := by ring

/-- Partial derivative of a power sum: `∂(p_r)/∂X_j = r X_j^{r - 1}`. -/
@[simp]
theorem pderiv_psum {n : ℕ} (R : Type*) [CommRing R] (r : ℕ) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.psum (Fin n) R r) =
      (r : MvPolynomial (Fin n) R) * X j ^ (r - 1) := by
  rw [MvPolynomial.psum, map_sum, Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [MvPolynomial.pderiv_X_of_ne hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Partial derivative of a power of a power sum: `∂(p_r^m)/∂X_j = m p_r^{m - 1} r X_j^{r - 1}`. -/
theorem pderiv_psum_pow {n : ℕ} (R : Type*) [CommRing R] (r m : ℕ) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.psum (Fin n) R r ^ m) =
      (m : MvPolynomial (Fin n) R) * MvPolynomial.psum (Fin n) R r ^ (m - 1) *
        ((r : MvPolynomial (Fin n) R) * X j ^ (r - 1)) := by
  rw [MvPolynomial.pderiv_pow, pderiv_psum]

private lemma pderiv_prod_erase {n : ℕ} (R : Type*) [CommRing R] (e : Fin n → ℕ) (j : Fin n) :
    MvPolynomial.pderiv j (∏ j' ∈ Finset.univ.erase j, (X j' : MvPolynomial (Fin n) R) ^ e j') =
      0 := by
  have hgen : ∀ s : Finset (Fin n), j ∉ s →
      MvPolynomial.pderiv j (∏ j' ∈ s, (X j' : MvPolynomial (Fin n) R) ^ e j') = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hmem
      have hne : a ≠ j := fun h => hmem (h ▸ Finset.mem_insert_self a s)
      have hnot : j ∉ s := fun h => hmem (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih hnot, mul_zero, add_zero]
      simp [MvPolynomial.pderiv_X_of_ne hne]
  exact hgen _ (Finset.notMem_erase j Finset.univ)

private lemma psum_pow_sub_one_mul_monomial_int {n : ℕ} {r m : ℕ} (hm : 1 ≤ m) (j : Fin n) :
    MvPolynomial.psum (Fin n) ℤ r ^ (m - 1) *
        ((r : MvPolynomial (Fin n) ℤ) * X j ^ (r - 1)) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
        (r : MvPolynomial (Fin n) ℤ) * (rowComposeCoeff m k j : MvPolynomial (Fin n) ℤ) *
          (X j ^ (r * k j - 1) * ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j')) := by
  have hm_ne : (m : MvPolynomial (Fin n) ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mul_left_cancel₀ hm_ne ?_
  calc
    (m : MvPolynomial (Fin n) ℤ) *
        (MvPolynomial.psum (Fin n) ℤ r ^ (m - 1) *
          ((r : MvPolynomial (Fin n) ℤ) * X j ^ (r - 1)))
        = MvPolynomial.pderiv j (MvPolynomial.psum (Fin n) ℤ r ^ m) := by
          rw [pderiv_psum_pow, mul_assoc]
    _ = MvPolynomial.pderiv j
          (∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
            (Nat.multinomial Finset.univ k : MvPolynomial (Fin n) ℤ) *
              ∏ j' : Fin n, X j' ^ (r * k j')) := by
          rw [psum_pow_eq_sum_piAntidiag]
    _ = ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
          (Nat.multinomial Finset.univ k : MvPolynomial (Fin n) ℤ) *
            MvPolynomial.pderiv j (∏ j' : Fin n, X j' ^ (r * k j')) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C_mul, MvPolynomial.C_eq_natCast]
    _ = ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
          (Nat.multinomial Finset.univ k : MvPolynomial (Fin n) ℤ) *
            (((r * k j : ℕ) : MvPolynomial (Fin n) ℤ) * X j ^ (r * k j - 1) *
              ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j')) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            MvPolynomial.pderiv_mul, pderiv_prod_erase, mul_zero, add_zero,
            MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
    _ = (m : MvPolynomial (Fin n) ℤ) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
            (r : MvPolynomial (Fin n) ℤ) * (rowComposeCoeff m k j : MvPolynomial (Fin n) ℤ) *
              (X j ^ (r * k j - 1) * ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j')) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_piAntidiag] at hk
          have hcoeff : (Nat.multinomial Finset.univ k : MvPolynomial (Fin n) ℤ) *
              ((r * k j : ℕ) : MvPolynomial (Fin n) ℤ) =
              (m : MvPolynomial (Fin n) ℤ) *
                ((r : MvPolynomial (Fin n) ℤ) *
                  (rowComposeCoeff m k j : MvPolynomial (Fin n) ℤ)) := by
            have hnat := mul_rowComposeCoeff_eq m k hk.1 j
            have hnat' : Nat.multinomial Finset.univ k * (r * k j) =
                m * (r * rowComposeCoeff m k j) := by
              calc
                Nat.multinomial Finset.univ k * (r * k j)
                    = r * (Nat.multinomial Finset.univ k * k j) := by ring
                _ = r * (m * rowComposeCoeff m k j) := by rw [hnat]
                _ = m * (r * rowComposeCoeff m k j) := by ring
            exact_mod_cast hnat'
          calc
            (Nat.multinomial Finset.univ k : MvPolynomial (Fin n) ℤ) *
                (((r * k j : ℕ) : MvPolynomial (Fin n) ℤ) * X j ^ (r * k j - 1) *
                  ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j'))
                = ((Nat.multinomial Finset.univ k : MvPolynomial (Fin n) ℤ) *
                    ((r * k j : ℕ) : MvPolynomial (Fin n) ℤ)) *
                    (X j ^ (r * k j - 1) *
                      ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j')) := by ring
            _ = (m : MvPolynomial (Fin n) ℤ) *
                  ((r : MvPolynomial (Fin n) ℤ) *
                    (rowComposeCoeff m k j : MvPolynomial (Fin n) ℤ) *
                    (X j ^ (r * k j - 1) *
                      ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j'))) := by
                  rw [hcoeff]
                  ring

/-- **Single-row multinomial-derivative identity**:
for `1 ≤ m`, `p_r^{m - 1} (r X_j^{r - 1})` equals
`∑_{k ∈ piAntidiag m} r ((m - 1)! / ∏ k_{j'}!) k_j X_j^{r k_j - 1} ∏_{j' ≠ j} X_{j'}^{r k_{j'}}`. -/
theorem psum_pow_sub_one_mul_monomial_eq_sum {n : ℕ} (R : Type*) [CommRing R]
    {r m : ℕ} (hm : 1 ≤ m) (j : Fin n) :
    MvPolynomial.psum (Fin n) R r ^ (m - 1) *
        ((r : MvPolynomial (Fin n) R) * X j ^ (r - 1)) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
        (r : MvPolynomial (Fin n) R) * (rowComposeCoeff m k j : MvPolynomial (Fin n) R) *
          (X j ^ (r * k j - 1) * ∏ j' ∈ Finset.univ.erase j, X j' ^ (r * k j')) := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (psum_pow_sub_one_mul_monomial_int (r := r) hm j)
  simpa [MvPolynomial.psum, MvPolynomial.map_X] using h

private lemma prod_fin_succ_eq_factorial (n : ℕ) :
    (∏ i : Fin n, (i.1 + 1)) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp [Nat.factorial_succ, mul_comm]

/-! ### Jacobian determinant -/

/-- The Jacobian determinant `det (∂p_{i+1}/∂X_j)_{i, j} = n! V(x)`. -/
theorem det_jacobianMatrix_eq (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.det (Matrix.of fun i j : Fin n =>
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R) * X j ^ i.1) =
      (Nat.factorial n : MvPolynomial (Fin n) R) * vandermondePoly n R := by
  have hcol : Matrix.det (Matrix.of fun i j : Fin n =>
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R) * X j ^ i.1) =
      (∏ i : Fin n, ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R)) *
        Matrix.det (Matrix.of fun i j : Fin n => (X j : MvPolynomial (Fin n) R) ^ i.1) :=
    Matrix.det_mul_column (fun i : Fin n => ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R))
      (Matrix.of fun i j : Fin n => (X j : MvPolynomial (Fin n) R) ^ i.1)
  have hprod : (∏ i : Fin n, ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R)) =
      (Nat.factorial n : MvPolynomial (Fin n) R) := by
    rw [← Nat.cast_prod, prod_fin_succ_eq_factorial]
  have hvand : Matrix.det (Matrix.of fun i j : Fin n => (X j : MvPolynomial (Fin n) R) ^ i.1) =
      vandermondePoly n R := by
    rw [← Matrix.det_transpose]
    exact (TauCeti.alternant_def (σ := Fin n) (R := R) (fun j : Fin n => (j : ℕ))).symm.trans
      (TauCeti.alternant_fin_val_eq_vandermonde (R := R) n)
  rw [hcol, hprod, hvand]

/-! ### Two-block row ordering permutation (`\label{eq:21}`, line 188) -/

private lemma card_add_card_compl_fin {n : ℕ} (K : Finset (Fin n)) :
    K.card + Kᶜ.card = n :=
  (Finset.card_add_card_compl K).trans (Fintype.card_fin n)

/-- The permutation of `Fin n` that places the active cycle indices `K` first in increasing order,
followed by `Kᶜ` in increasing order (Section 2, lines 186 & 188). -/
def blockRowPerm {n : ℕ} (K : Finset (Fin n)) : Equiv.Perm (Fin n) where
  toFun idx :=
    if h : idx.1 < K.card then
      (K.orderIsoOfFin rfl ⟨idx.1, h⟩).1
    else
      (Kᶜ.orderIsoOfFin rfl ⟨idx.1 - K.card, by
        have := card_add_card_compl_fin K
        omega⟩).1
  invFun i :=
    if h : i ∈ K then
      ⟨((K.orderIsoOfFin rfl).symm ⟨i, h⟩).1,
        Nat.lt_of_lt_of_le ((K.orderIsoOfFin rfl).symm ⟨i, h⟩).isLt
          ((Finset.card_le_univ K).trans_eq (Fintype.card_fin n))⟩
    else
      ⟨K.card + ((Kᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr h⟩).1, by
        have := card_add_card_compl_fin K
        have := ((Kᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr h⟩).isLt
        omega⟩
  left_inv idx := by
    by_cases h : idx.1 < K.card
    · simp only [h, ↓reduceDIte]
      have hmem : (K.orderIsoOfFin rfl ⟨idx.1, h⟩).1 ∈ K := (K.orderIsoOfFin rfl ⟨idx.1, h⟩).2
      simp only [hmem, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
      have hmemc : (Kᶜ.orderIsoOfFin rfl ⟨idx.1 - K.card, by
          have := card_add_card_compl_fin K; omega⟩).1 ∈ Kᶜ :=
        (Kᶜ.orderIsoOfFin rfl _).2
      have hnot : (Kᶜ.orderIsoOfFin rfl ⟨idx.1 - K.card, by
          have := card_add_card_compl_fin K; omega⟩).1 ∉ K :=
        Finset.mem_compl.mp hmemc
      simp only [hnot, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
      ext
      dsimp
      omega
  right_inv i := by
    by_cases h : i ∈ K
    · simp only [h, ↓reduceDIte, Fin.is_lt]
      exact Subtype.ext_iff.mp ((K.orderIsoOfFin rfl).apply_symm_apply ⟨i, h⟩)
    · simp only [h, ↓reduceDIte]
      have hnotlt : ¬ (K.card + ((Kᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr h⟩).1 <
          K.card) := by omega
      simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact Subtype.ext_iff.mp
        ((Kᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr h⟩)

theorem blockRowPerm_apply_lt {n : ℕ} (K : Finset (Fin n)) {idx : Fin n} (h : idx.1 < K.card) :
    blockRowPerm K idx = (K.orderIsoOfFin rfl ⟨idx.1, h⟩).1 := by
  change (if h' : idx.1 < K.card then (K.orderIsoOfFin rfl ⟨idx.1, h'⟩).1 else _) = _
  simp [h]

theorem blockRowPerm_apply_ge {n : ℕ} (K : Finset (Fin n)) {idx : Fin n} (h : K.card ≤ idx.1) :
    blockRowPerm K idx =
      (Kᶜ.orderIsoOfFin rfl ⟨idx.1 - K.card, by
        have := card_add_card_compl_fin K; omega⟩).1 := by
  have hnot : ¬ idx.1 < K.card := by omega
  change (if h' : idx.1 < K.card then _ else
    (Kᶜ.orderIsoOfFin rfl ⟨idx.1 - K.card, by
      have := card_add_card_compl_fin K; omega⟩).1) = _
  simp [hnot]

/-! ### Two-block wedge determinant matrix and main theorems -/

/-- The `n × n` polynomial two-block matrix associated with active cycle set `K` and weak
composition family `k : K → Fin n → ℕ`:
- for `hi : i ∈ K`, entry `(i, j)` is
  `rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j` times
  `∏ i' : K, X_j^{(i' + 1) k_{i', j} - δ_{i', i}}`,
- for `i ∉ K`, entry `(i, j)` is `X_j^{i + ∑_{i' : K} (i' + 1) k_{i', j}}`.

Row-permuting by `blockRowPerm K` places the `K`-rows in the upper block and the `Kᶜ`-rows in the
lower block. -/
noncomputable def wedgeBlockMatrix {n : ℕ} (R : Type*) [CommRing R]
    (K : Finset (Fin n)) (k : K → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j =>
    if hi : i ∈ K then
      (rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j : MvPolynomial (Fin n) R) *
        ∏ i' : K, X j ^ ((i'.1.1 + 1) * k i' j - if i' = ⟨i, hi⟩ then 1 else 0)
    else
      X j ^ (i.1 + ∑ i' : K, (i'.1.1 + 1) * k i' j)

theorem wedgeBlockMatrix_def {n : ℕ} (R : Type*) [CommRing R]
    (K : Finset (Fin n)) (k : K → Fin n → ℕ) :
    wedgeBlockMatrix R K k =
      Matrix.of fun i j =>
        if hi : i ∈ K then
          (rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j : MvPolynomial (Fin n) R) *
            ∏ i' : K, X j ^ ((i'.1.1 + 1) * k i' j - if i' = ⟨i, hi⟩ then 1 else 0)
        else
          X j ^ (i.1 + ∑ i' : K, (i'.1.1 + 1) * k i' j) := rfl

private noncomputable def preWedgeMatrix {n : ℕ} (R : Type*) [CommRing R]
    (K : Finset (Fin n)) (k : K → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j =>
    if hi : i ∈ K then
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R) *
        (rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j : MvPolynomial (Fin n) R) *
        (X j ^ ((i.1 + 1) * k ⟨i, hi⟩ j - 1) *
          ∏ j' ∈ Finset.univ.erase j, X j' ^ ((i.1 + 1) * k ⟨i, hi⟩ j'))
    else
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) R) * X j ^ i.1

private lemma det_preWedgeMatrix_int {n : ℕ} (K : Finset (Fin n)) (k : K → Fin n → ℕ) :
    Matrix.det (preWedgeMatrix ℤ K k) =
      (Nat.factorial n : MvPolynomial (Fin n) ℤ) * Matrix.det (wedgeBlockMatrix ℤ K k) := by
  let u : Fin n → MvPolynomial (Fin n) ℤ := fun j =>
    ∏ i' : K, X j ^ ((i'.1.1 + 1) * k i' j)
  let v : Fin n → MvPolynomial (Fin n) ℤ := fun i =>
    if hi : i ∈ K then
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ) *
        ∏ j' : Fin n, X j' ^ ((i.1 + 1) * k ⟨i, hi⟩ j')
    else
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ)
  have hu_ne : (∏ j : Fin n, u j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun i' _ => ?_
    exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  have hprod_uv : (∏ j : Fin n, u j) * (Nat.factorial n : MvPolynomial (Fin n) ℤ) =
      ∏ i : Fin n, v i := by
    have h1 : (∏ i : Fin n, v i) =
        (∏ i : Fin n, ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ)) *
          ∏ i : Fin n, if hi : i ∈ K then
            ∏ j' : Fin n, X j' ^ ((i.1 + 1) * k ⟨i, hi⟩ j') else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ K <;> simp [v, hi]
    have h2 : (∏ i : Fin n, ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ)) =
        (Nat.factorial n : MvPolynomial (Fin n) ℤ) := by
      norm_cast
      exact prod_fin_succ_eq_factorial n
    have h3 : (∏ i : Fin n, if hi : i ∈ K then
        ∏ j' : Fin n, (X j' : MvPolynomial (Fin n) ℤ) ^ ((i.1 + 1) * k ⟨i, hi⟩ j') else 1) =
        ∏ j : Fin n, u j := by
      let f : Fin n → MvPolynomial (Fin n) ℤ := fun i =>
        if hi : i ∈ K then
          ∏ j' : Fin n, (X j' : MvPolynomial (Fin n) ℤ) ^ ((i.1 + 1) * k ⟨i, hi⟩ j')
        else 1
      have hfin : (∏ i : Fin n, f i) =
          ∏ i : K, ∏ j' : Fin n, (X j' : MvPolynomial (Fin n) ℤ) ^ ((i.1.1 + 1) * k i j') := by
        rw [← Finset.prod_subset (Finset.subset_univ K) (fun i _ hi => by simp [f, hi])]
        refine Finset.prod_bij
          (fun (i : Fin n) (hi : i ∈ K) => (⟨i, hi⟩ : K))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i' _ => ⟨i'.1, i'.2, rfl⟩)
          (fun i hi => by simp [f, hi])
      rw [hfin, Finset.prod_comm]
    rw [h1, h2, h3, mul_comm]
  have hmat : (Matrix.of fun i j : Fin n => u j * preWedgeMatrix ℤ K k i j) =
      (Matrix.of fun i j : Fin n => v i * wedgeBlockMatrix ℤ K k i j) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, preWedgeMatrix, wedgeBlockMatrix, u, v]
    by_cases hi : i ∈ K
    · simp only [hi, ↓reduceDIte]
      by_cases hkj : k ⟨i, hi⟩ j = 0
      · simp [hkj]
      have hsplit_u : (∏ i' : K, (X j : MvPolynomial (Fin n) ℤ) ^ ((i'.1.1 + 1) * k i' j)) =
          X j ^ ((i.1 + 1) * k ⟨i, hi⟩ j) *
            ∏ i' ∈ Finset.univ.erase (⟨i, hi⟩ : K),
              X j ^ ((i'.1.1 + 1) * k i' j) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : K))).symm
      have hsplit_b : (∏ i' : K, (X j : MvPolynomial (Fin n) ℤ) ^
          ((i'.1.1 + 1) * k i' j - if i' = ⟨i, hi⟩ then 1 else 0)) =
          X j ^ ((i.1 + 1) * k ⟨i, hi⟩ j - 1) *
            ∏ i' ∈ Finset.univ.erase (⟨i, hi⟩ : K),
              X j ^ ((i'.1.1 + 1) * k i' j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : K))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i' hi' => ?_
        have hne : i' ≠ ⟨i, hi⟩ := (Finset.mem_erase.mp hi').1
        simp [hne]
      have hsplit_v : (∏ j' : Fin n, (X j' : MvPolynomial (Fin n) ℤ) ^ ((i.1 + 1) * k ⟨i, hi⟩ j')) =
          X j ^ ((i.1 + 1) * k ⟨i, hi⟩ j) *
            ∏ j' ∈ Finset.univ.erase j, X j' ^ ((i.1 + 1) * k ⟨i, hi⟩ j') :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hsplit_u, hsplit_b, hsplit_v]
      ring
    · simp only [hi, ↓reduceDIte]
      have hsum_prod : (∏ i' : K, (X j : MvPolynomial (Fin n) ℤ) ^ ((i'.1.1 + 1) * k i' j)) =
          X j ^ (∑ i' : K, (i'.1.1 + 1) * k i' j) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      rw [hsum_prod, mul_comm (X j ^ _), mul_assoc, ← pow_add]
  have hdet_eq : (∏ j : Fin n, u j) * Matrix.det (preWedgeMatrix ℤ K k) =
      (∏ j : Fin n, u j) * ((Nat.factorial n : MvPolynomial (Fin n) ℤ) *
        Matrix.det (wedgeBlockMatrix ℤ K k)) := by
    calc
      (∏ j : Fin n, u j) * Matrix.det (preWedgeMatrix ℤ K k)
          = Matrix.det (Matrix.of fun i j : Fin n => u j * preWedgeMatrix ℤ K k i j) :=
            (Matrix.det_mul_row u (preWedgeMatrix ℤ K k)).symm
      _ = Matrix.det (Matrix.of fun i j : Fin n => v i * wedgeBlockMatrix ℤ K k i j) := by
            rw [hmat]
      _ = (∏ i : Fin n, v i) * Matrix.det (wedgeBlockMatrix ℤ K k) :=
            Matrix.det_mul_column v (wedgeBlockMatrix ℤ K k)
      _ = (∏ j : Fin n, u j) * ((Nat.factorial n : MvPolynomial (Fin n) ℤ) *
            Matrix.det (wedgeBlockMatrix ℤ K k)) := by
            rw [← hprod_uv, mul_assoc]
  exact mul_left_cancel₀ hu_ne hdet_eq

private lemma det_preWedgeMatrix {n : ℕ} (R : Type*) [CommRing R]
    (K : Finset (Fin n)) (k : K → Fin n → ℕ) :
    Matrix.det (preWedgeMatrix R K k) =
      (Nat.factorial n : MvPolynomial (Fin n) R) * Matrix.det (wedgeBlockMatrix R K k) := by
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    MvPolynomial.map (Int.castRingHom R)
  have h1 : preWedgeMatrix R K k = φ.mapMatrix (preWedgeMatrix ℤ K k) := by
    refine Matrix.ext fun i j => ?_
    simp only [preWedgeMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, φ]
    by_cases hi : i ∈ K <;> simp [hi, MvPolynomial.map_X]
  have h2 : wedgeBlockMatrix R K k = φ.mapMatrix (wedgeBlockMatrix ℤ K k) := by
    refine Matrix.ext fun i j => ?_
    simp only [wedgeBlockMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, φ]
    by_cases hi : i ∈ K <;> simp [hi, MvPolynomial.map_X]
  rw [h1, h2, ← RingHom.map_det, ← RingHom.map_det, det_preWedgeMatrix_int, map_mul, map_natCast]

private lemma det_row_sum_piFinset {n : ℕ} (R : Type*) [CommRing R] {α : Type*}
    (c : Fin n → Finset α) (row : Fin n → α → Fin n → MvPolynomial (Fin n) R) :
    Matrix.det (Matrix.of fun i j : Fin n => ∑ ki ∈ c i, row i ki j) =
      ∑ k ∈ Fintype.piFinset c, Matrix.det (Matrix.of fun i j : Fin n => row i (k i) j) := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (Matrix.of fun i j : Fin n => ∑ ki ∈ c i, row i ki j) (σ i) i) =
        ∑ k ∈ Fintype.piFinset c, ∏ i : Fin n, row (σ i) (k (σ i)) i := by
    intro σ
    simp only [Matrix.of_apply]
    rw [Finset.prod_univ_sum (t := fun i : Fin n => c (σ i)) (f := fun i ki => row (σ i) ki i)]
    refine Finset.sum_nbij'
      (fun k' : ∀ i : Fin n, α => fun i : Fin n => k' (σ.symm i))
      (fun k : ∀ i : Fin n, α => fun i : Fin n => k (σ i))
      ?_ ?_ ?_ ?_ ?_
    · intro k' hk'
      rw [Fintype.mem_piFinset] at hk' ⊢
      intro i
      simpa using hk' (σ.symm i)
    · intro k hk
      rw [Fintype.mem_piFinset] at hk ⊢
      intro i
      exact hk (σ i)
    · intro k' _
      ext i
      simp
    · intro k _
      ext i
      simp
    · intro k' _
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply]

private theorem prod_psum_pow_sub_one_mul_vandermonde_int {n : ℕ} (ν : Fin n → ℕ)
    (K : Finset (Fin n)) (hν : ∀ i ∈ K, 1 ≤ ν i) :
    (∏ i ∈ K, MvPolynomial.psum (Fin n) ℤ (i.1 + 1) ^ (ν i - 1)) * vandermondePoly n ℤ =
      ∑ k ∈ compFamily n ν K,
        Equiv.Perm.sign (blockRowPerm K) •
          Matrix.det ((wedgeBlockMatrix ℤ K k).submatrix (blockRowPerm K) id) := by
  have hfac_ne : (Nat.factorial n : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine mul_left_cancel₀ hfac_ne ?_
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    Matrix.of fun i j =>
      if i ∈ K then
        MvPolynomial.psum (Fin n) ℤ (i.1 + 1) ^ (ν i - 1) *
          (((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ) * X j ^ i.1)
      else
        ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ) * X j ^ i.1
  have hdet_lhs : Matrix.det M =
      (Nat.factorial n : MvPolynomial (Fin n) ℤ) *
        ((∏ i ∈ K, MvPolynomial.psum (Fin n) ℤ (i.1 + 1) ^ (ν i - 1)) * vandermondePoly n ℤ) := by
    let w : Fin n → MvPolynomial (Fin n) ℤ := fun i =>
      if i ∈ K then MvPolynomial.psum (Fin n) ℤ (i.1 + 1) ^ (ν i - 1) else 1
    let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
      Matrix.of fun i j : Fin n => ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ) * X j ^ i.1
    have hM : M = Matrix.of fun i j : Fin n => w i * J i j := by
      refine Matrix.ext fun i j => ?_
      by_cases hi : i ∈ K <;> simp [M, w, J, hi]
    have hw_prod : (∏ i : Fin n, w i) =
        ∏ i ∈ K, MvPolynomial.psum (Fin n) ℤ (i.1 + 1) ^ (ν i - 1) := by
      simp [w]
    rw [hM, Matrix.det_mul_column w J, hw_prod]
    dsimp [J]
    rw [det_jacobianMatrix_eq]
    ring
  let c : Fin n → Finset (Fin n → ℕ) := fun i =>
    if i ∈ K then (Finset.univ : Finset (Fin n)).piAntidiag (ν i) else {0}
  let row : Fin n → (Fin n → ℕ) → Fin n → MvPolynomial (Fin n) ℤ := fun i ki j =>
    if i ∈ K then
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ) *
        (rowComposeCoeff (ν i) ki j : MvPolynomial (Fin n) ℤ) *
        (X j ^ ((i.1 + 1) * ki j - 1) *
          ∏ j' ∈ Finset.univ.erase j, X j' ^ ((i.1 + 1) * ki j'))
    else
      ((i.1 + 1 : ℕ) : MvPolynomial (Fin n) ℤ) * X j ^ i.1
  have hM_row : M = Matrix.of fun i j : Fin n => ∑ ki ∈ c i, row i ki j := by
    refine Matrix.ext fun i j => ?_
    simp only [M, Matrix.of_apply, c, row]
    by_cases hi : i ∈ K
    · simp only [hi, ↓reduceIte]
      exact psum_pow_sub_one_mul_monomial_eq_sum ℤ (hν i hi) j
    · simp [hi]
  have hdet_rhs : Matrix.det M =
      (Nat.factorial n : MvPolynomial (Fin n) ℤ) *
        ∑ k ∈ compFamily n ν K,
          Equiv.Perm.sign (blockRowPerm K) •
            Matrix.det ((wedgeBlockMatrix ℤ K k).submatrix (blockRowPerm K) id) := by
    rw [hM_row, det_row_sum_piFinset]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun k' : Fin n → Fin n → ℕ => fun i : K => k' i.1)
      (fun k : K → Fin n → ℕ => fun i : Fin n => if hi : i ∈ K then k ⟨i, hi⟩ else 0)
      ?_ ?_ ?_ ?_ ?_
    · intro k' hk'
      rw [Fintype.mem_piFinset] at hk'
      rw [mem_compFamily]
      intro i
      have hi := hk' i.1
      simp only [c, i.2, ↓reduceIte, Finset.mem_piAntidiag] at hi
      exact hi.1
    · intro k hk
      rw [mem_compFamily] at hk
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ K
      · simp only [c, hi, ↓reduceDIte, ↓reduceIte, Finset.mem_piAntidiag]
        exact ⟨hk ⟨i, hi⟩, fun _ _ => Finset.mem_univ _⟩
      · simp [c, hi]
    · intro k' hk'
      rw [Fintype.mem_piFinset] at hk'
      ext i j
      by_cases hi : i ∈ K
      · simp [hi]
      · have hk0 := hk' i
        simp only [c, hi, ↓reduceIte, Finset.mem_singleton] at hk0
        simp [hi, hk0]
    · intro k _
      ext i j
      simp [i.2]
    · intro k hk
      rw [Fintype.mem_piFinset] at hk
      have hpre : (Matrix.of fun i j : Fin n => row i (k i) j) =
          preWedgeMatrix ℤ K (fun i : K => k i.1) := by
        refine Matrix.ext fun i j => ?_
        simp only [row, preWedgeMatrix, Matrix.of_apply]
        by_cases hi : i ∈ K
        · have hki : ∑ j' : Fin n, k i j' = ν i := by
            have h1 := hk i
            simp only [c, hi, ↓reduceIte, Finset.mem_piAntidiag] at h1
            exact h1.1
          simp only [hi, ↓reduceIte, ↓reduceDIte, hki]
        · simp [hi]
      rw [hpre, det_preWedgeMatrix, Matrix.det_permute (blockRowPerm K),
        Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← mul_assoc]
      congr 2
      have hsign : ((Equiv.Perm.sign (blockRowPerm K) : ℤ) : MvPolynomial (Fin n) ℤ) *
          ((Equiv.Perm.sign (blockRowPerm K) : ℤ) : MvPolynomial (Fin n) ℤ) = 1 := by
        norm_cast
        exact congrArg Units.val (Int.units_mul_self _)
      calc
        (Nat.factorial n : MvPolynomial (Fin n) ℤ)
            = 1 * (Nat.factorial n : MvPolynomial (Fin n) ℤ) := (one_mul _).symm
        _ = ((Equiv.Perm.sign (blockRowPerm K) : ℤ) : MvPolynomial (Fin n) ℤ) *
              ((Equiv.Perm.sign (blockRowPerm K) : ℤ) : MvPolynomial (Fin n) ℤ) *
              (Nat.factorial n : MvPolynomial (Fin n) ℤ) := by rw [hsign]
        _ = (Nat.factorial n : MvPolynomial (Fin n) ℤ) *
              ((Equiv.Perm.sign (blockRowPerm K) : ℤ) : MvPolynomial (Fin n) ℤ) *
              ((Equiv.Perm.sign (blockRowPerm K) : ℤ) : MvPolynomial (Fin n) ℤ) := by ring
  rw [← hdet_lhs, hdet_rhs]

/-- **Subgroup reduction wedge formula**:
for any cycle-multiplicity profile `ν : Fin n → ℕ` and active index set `K` with `1 ≤ ν i` for all
`i ∈ K`,
`(∏_{i ∈ K} p_{i+1}^{ν_i - 1}) V(x) = ∑_{k ∈ compFamily n ν K} sgn(σ) det(W_K(k)_σ)`. -/
theorem prod_psum_pow_sub_one_mul_vandermondePoly_eq_sum_det {n : ℕ} (R : Type*) [CommRing R]
    (ν : Fin n → ℕ) (K : Finset (Fin n)) (hν : ∀ i ∈ K, 1 ≤ ν i) :
    (∏ i ∈ K, MvPolynomial.psum (Fin n) R (i.1 + 1) ^ (ν i - 1)) * vandermondePoly n R =
      ∑ k ∈ compFamily n ν K,
        Equiv.Perm.sign (blockRowPerm K) •
          Matrix.det ((wedgeBlockMatrix R K k).submatrix (blockRowPerm K) id) := by
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    MvPolynomial.map (Int.castRingHom R)
  have h := congrArg φ (prod_psum_pow_sub_one_mul_vandermonde_int ν K hν)
  have hvand : φ (vandermondePoly n ℤ) = vandermondePoly n R := by
    rw [vandermondePoly_def, vandermondePoly_def]
    simp [φ, MvPolynomial.map_X]
  have hpsum : ∀ d : ℕ, φ (MvPolynomial.psum (Fin n) ℤ d) = MvPolynomial.psum (Fin n) R d := by
    intro d
    rw [MvPolynomial.psum, MvPolynomial.psum, map_sum]
    simp [φ, MvPolynomial.map_X]
  have hmat : ∀ k : K → Fin n → ℕ,
      φ (Matrix.det ((wedgeBlockMatrix ℤ K k).submatrix (blockRowPerm K) id)) =
        Matrix.det ((wedgeBlockMatrix R K k).submatrix (blockRowPerm K) id) := by
    intro k
    have hmap : φ.mapMatrix ((wedgeBlockMatrix ℤ K k).submatrix (blockRowPerm K) id) =
        (wedgeBlockMatrix R K k).submatrix (blockRowPerm K) id := by
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        wedgeBlockMatrix, Matrix.of_apply, φ]
      by_cases hi : blockRowPerm K i ∈ K <;> simp [hi, MvPolynomial.map_X]
    rw [← hmap, RingHom.map_det]
  simpa [hpsum, hvand, hmat] using h

/-- **Main wedge-product Frobenius character formula**:
for `K` with `1 ≤ ν i` for all `i ∈ K`,
`(∏_{i ∈ K} p_{i+1}^{ν_i}) V(x)` equals
`(∏_{i ∈ K} p_{i+1}) ∑_{k ∈ compFamily n ν K} sgn(σ) det(W_K(k)_σ)`. -/
theorem prod_psum_pow_mul_vandermondePoly_eq_sum_det {n : ℕ} (R : Type*) [CommRing R]
    (ν : Fin n → ℕ) (K : Finset (Fin n)) (hν : ∀ i ∈ K, 1 ≤ ν i) :
    (∏ i ∈ K, MvPolynomial.psum (Fin n) R (i.1 + 1) ^ ν i) * vandermondePoly n R =
      (∏ i ∈ K, MvPolynomial.psum (Fin n) R (i.1 + 1)) *
        ∑ k ∈ compFamily n ν K,
          Equiv.Perm.sign (blockRowPerm K) •
            Matrix.det ((wedgeBlockMatrix R K k).submatrix (blockRowPerm K) id) := by
  have hsplit : (∏ i ∈ K, MvPolynomial.psum (Fin n) R (i.1 + 1) ^ ν i) =
      (∏ i ∈ K, MvPolynomial.psum (Fin n) R (i.1 + 1)) *
        ∏ i ∈ K, MvPolynomial.psum (Fin n) R (i.1 + 1) ^ (ν i - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : 1 ≤ ν i := hν i hi
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_add, pow_one, mul_comm]
  rw [hsplit, mul_assoc, prod_psum_pow_sub_one_mul_vandermondePoly_eq_sum_det R ν K hν]

/-- The power-sum product `p_{(l)}` for `ν : CycleFreq n` equals the product over `activeCycles ν`
of `p_{i+1}^{ν_{i+1}}`. -/
theorem psumPart_partitionOfCycleFreq_eq_prod_activeCycles {n : ℕ} (R : Type*) [CommRing R]
    (ν : CycleFreq n) :
    MvPolynomial.psumPart (Fin n) R (partitionOfCycleFreq ν) =
      ∏ i ∈ activeCycles ν, MvPolynomial.psum (Fin n) R (i.1 + 1) ^ ν.freq i := by
  have hmap_sum : ∀ s : Finset (Fin n),
      (Multiset.map (MvPolynomial.psum (Fin n) R)
        (∑ i ∈ s, Multiset.replicate (ν.freq i) (i.1 + 1))).prod =
      ∏ i ∈ s, MvPolynomial.psum (Fin n) R (i.1 + 1) ^ ν.freq i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]
      simp
  rw [MvPolynomial.psumPart, partitionOfCycleFreq_parts, cycleFreqParts_def, hmap_sum]
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  have h0 : ν.freq i = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
  simp [h0]

/-- **Main wedge character formula specialized to `ν : CycleFreq n`**:
expresses `p_{(l)} V(x)` in terms of `p_{(λ)} = ∏_{r ∈ K} p_r` and the two-block wedge
determinants over `compFamily n ν.freq (activeCycles ν)`. -/
theorem psumPart_mul_vandermondePoly_eq_sum_det {n : ℕ} (R : Type*) [CommRing R]
    (ν : CycleFreq n) :
    MvPolynomial.psumPart (Fin n) R (partitionOfCycleFreq ν) * vandermondePoly n R =
      (∏ i ∈ activeCycles ν, MvPolynomial.psum (Fin n) R (i.1 + 1)) *
        ∑ k ∈ compFamily n ν.freq (activeCycles ν),
          Equiv.Perm.sign (blockRowPerm (activeCycles ν)) •
            Matrix.det ((wedgeBlockMatrix R (activeCycles ν) k).submatrix
              (blockRowPerm (activeCycles ν)) id) := by
  rw [psumPart_partitionOfCycleFreq_eq_prod_activeCycles,
    prod_psum_pow_mul_vandermondePoly_eq_sum_det R ν.freq (activeCycles ν)]
  intro i hi
  exact (mem_activeCycles ν i).mp hi

/-- **Rational-entry equivalence (`\label{eq:21}`, column scaling)**: over any field `F` and nonzero
evaluation point `x : Fin n → F`, evaluating `wedgeBlockMatrix` equals
`(∏ j, x j ^ (∑ i' : K, (i'.1.1 + 1) * k i' j)) * det M_rat`, where `M_rat` has entries
`rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j / x j` for `i ∈ K` and `x j ^ i.1` for
`i ∉ K`. -/
theorem wedgeBlockMatrix_eval_eq_scaled_rational {n : ℕ} {F : Type*} [Field F]
    (K : Finset (Fin n)) (k : K → Fin n → ℕ) (x : Fin n → F) (hx : ∀ j : Fin n, x j ≠ 0) :
    Matrix.det ((wedgeBlockMatrix F K k).map (MvPolynomial.eval x)) =
      (∏ j : Fin n, x j ^ (∑ i' : K, (i'.1.1 + 1) * k i' j)) *
        Matrix.det (Matrix.of fun i j : Fin n =>
          if hi : i ∈ K then
            (rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j : F) / x j
          else
            x j ^ i.1) := by
  let u : Fin n → F := fun j => x j ^ (∑ i' : K, (i'.1.1 + 1) * k i' j)
  let M_rat : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j : Fin n =>
      if hi : i ∈ K then
        (rowComposeCoeff (∑ j', k ⟨i, hi⟩ j') (k ⟨i, hi⟩) j : F) / x j
      else
        x j ^ i.1
  have hmat : ((wedgeBlockMatrix F K k).map (MvPolynomial.eval x)) =
      Matrix.of fun i j : Fin n => u j * M_rat i j := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, wedgeBlockMatrix, M_rat, u]
    by_cases hi : i ∈ K
    · simp only [hi, ↓reduceDIte, map_mul, map_natCast, map_prod, map_pow, MvPolynomial.eval_X]
      by_cases hkj : k ⟨i, hi⟩ j = 0
      · simp [hkj]
      have hk1 : 1 ≤ k ⟨i, hi⟩ j := Nat.one_le_iff_ne_zero.mpr hkj
      have hpos : 1 ≤ (i.1 + 1) * k ⟨i, hi⟩ j := Nat.mul_pos (Nat.succ_pos _) hk1
      have hsum : (∑ i' : K, ((i'.1.1 + 1) * k i' j - if i' = ⟨i, hi⟩ then 1 else 0)) + 1 =
          ∑ i' : K, (i'.1.1 + 1) * k i' j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : K)),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : K))]
        simp only [↓reduceIte]
        have hrest : (∑ i' ∈ Finset.univ.erase (⟨i, hi⟩ : K),
            ((i'.1.1 + 1) * k i' j - if i' = ⟨i, hi⟩ then 1 else 0)) =
            ∑ i' ∈ Finset.univ.erase (⟨i, hi⟩ : K), (i'.1.1 + 1) * k i' j := by
          refine Finset.sum_congr rfl fun i' hi' => ?_
          have hne : i' ≠ ⟨i, hi⟩ := (Finset.mem_erase.mp hi').1
          simp [hne]
        rw [hrest]
        omega
      rw [Finset.prod_pow_eq_pow_sum, mul_div_assoc', eq_div_iff (hx j), mul_assoc, ← pow_succ,
        hsum, mul_comm]
    · simp only [hi, ↓reduceDIte, map_mul, map_pow, MvPolynomial.eval_X, pow_add, mul_comm]
  rw [hmat, Matrix.det_mul_row u M_rat]

end Papers.arxiv_2608_15192
