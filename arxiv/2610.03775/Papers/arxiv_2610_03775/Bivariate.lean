module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Santos-Pérez, "Multi-Index Recovery
   for Total-Degree Multivariate Vandermonde Matrices", arXiv:2610.03775 (v1),
   https://arxiv.org/abs/2610.03775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03775.BlockCounting

/-!
# The Bivariate Indexing and Factorization Formula

This module formalizes Section 4 of
*Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices* (`arXiv:2610.03775v1`):

1. **Closed-form bivariate block count**: for $q \le n + 1$,
   $2 f(n, 2, q) = q(2n + 3 - q)$ and $f(n, 2, q) = q(n + 1) - \lfloor q(q - 1)/2 \rfloor$.
2. **Bivariate index maps and Theorem **: for $1 \le j \le \binom{n + 2}{2}$,
   defining $q(j) = \mathrm{findBlock}(n, 2, j)$, $\ell(j) = q(j) + 1$, and
   $m(j) = j - f(n, 2, q(j))$, we prove $1 \le m(j), \ell(j) \le n + 1$, identify the $j$-th
   monomial in inverse lexicographic total-degree order as $x^{m(j) - 1} y^{\ell(j) - 1}$, and
   establish the bivariate Vandermonde entry factorization
   $(V^{(2)})_{i, j} = (V_x)_{i, m(j)} (V_y)_{i, \ell(j)}$.
3. **Worked bivariate table**: verification of $(m(j), \ell(j))$ for $n = 3$
   across all ten columns $j = 1, \dots, 10$.

## Main declarations

- `Papers.arxiv_2610_03775.two_mul_blockCount_two`,
  `Papers.arxiv_2610_03775.blockCount_two_eq`: closed-form identities for $f(n, 2, q)$.
- `Papers.arxiv_2610_03775.bivQ`, `Papers.arxiv_2610_03775.bivL`,
  `Papers.arxiv_2610_03775.bivM`: bivariate block index $q(j)$ and univariate column indices
  $m(j), \ell(j)$.
- `Papers.arxiv_2610_03775.bivariate_univ_index_bounds`,
  `Papers.arxiv_2610_03775.bivariate_invLexMultiIndex`,
  `Papers.arxiv_2610_03775.bivariate_monomial_eq`,
  `Papers.arxiv_2610_03775.bivariate_vandermonde_factorization`: bounds, monomial exponent
  identification, and bivariate Vandermonde factorization.
- `Papers.arxiv_2610_03775.bivariate_example_three_table`: concrete verification for $n = 3$,
  $1 \le j \le 10$.

## Source correspondence

- `vandermonde_article.tex` (`arXiv:2610.03775v1`):
  - Section 4 prose (line 319): `two_mul_blockCount_two`, `blockCount_two_eq`.
  - , , ,  (lines 324–413):
    `bivQ`, `bivL`, `bivM`, `bivQ_spec`, `bivariate_univ_index_bounds`,
    `bivariate_invLexMultiIndex`, `bivariate_monomial_eq`, `bivariate_vandermonde_factorization`.
  -  (lines 415–431): `bivariate_example_three_table`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03775

section BivariateFormula

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have heven : Even ((m + 1) * m) := by
      rw [mul_comm]
      exact Nat.even_mul_succ_self m
    exact Nat.two_mul_div_two_of_even heven

/-- Closed-form identity for $2 f(n, 2, q)$: for $q \le n + 1$,
$2 f(n, 2, q) = q (2n + 3 - q)$. -/
theorem two_mul_blockCount_two (n q : ℕ) (hq : q ≤ n + 1) :
    2 * blockCount n 2 q = q * (2 * n + 3 - q) := by
  have hle : Nat.choose (n + 2 - q) 2 ≤ Nat.choose (n + 2) 2 :=
    Nat.choose_le_choose 2 (by omega)
  rw [blockCount_def, Nat.mul_sub, two_mul_choose_two (n + 2), two_mul_choose_two (n + 2 - q)]
  have h1 : (n + 2) * (n + 2 - 1) = (n + 2) * (n + 1) := by
    congr 1
  have h2 : (n + 2 - q) * (n + 2 - q - 1) = (n + 2 - q) * (n + 1 - q) := by
    congr 1
    omega
  have hsub_le : (n + 2 - q) * (n + 1 - q) ≤ (n + 2) * (n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [h1, h2]
  zify [hsub_le, hq, (by omega : q ≤ n + 2), (by omega : q ≤ 2 * n + 3)]
  ring

/-- Closed-form formula for $f(n, 2, q)$: for $q \le n + 1$,
$f(n, 2, q) = q(n + 1) - q(q - 1)/2$. -/
theorem blockCount_two_eq (n q : ℕ) (hq : q ≤ n + 1) :
    blockCount n 2 q = q * (n + 1) - q * (q - 1) / 2 := by
  have heven : Even (q * (q - 1)) := by
    cases q with
    | zero => simp
    | succ q =>
      rw [Nat.add_sub_cancel, mul_comm]
      exact Nat.even_mul_succ_self q
  have hdiv : 2 * (q * (q - 1) / 2) = q * (q - 1) := Nat.two_mul_div_two_of_even heven
  have h2 := two_mul_blockCount_two n q hq
  have hle : q * (q - 1) / 2 ≤ q * (n + 1) := by
    have : q * (q - 1) ≤ q * (n + 1) := Nat.mul_le_mul_left q (by omega)
    omega
  have hlin : 2 * (q * (n + 1) - q * (q - 1) / 2) = q * (2 * n + 3 - q) := by
    rw [Nat.mul_sub, hdiv]
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.add_sub_cancel]
      have hq' : q + 1 ≤ 2 * n + 3 := by omega
      have hsub_le : (q + 1) * q ≤ (q + 1) * (n + 1) := Nat.mul_le_mul_left (q + 1) (by omega)
      have hsub_le2 : (q + 1) * q ≤ 2 * ((q + 1) * (n + 1)) := by omega
      zify [hsub_le2, hq']
      ring
  omega

/-- The unique block index $q(j) \in \{0, \dots, n\}$ satisfying
$f(n, 2, q(j)) < j \le f(n, 2, q(j) + 1)$. -/
@[expose] def bivQ (n j : ℕ) : ℕ :=
  findBlock n 2 j

/-- Defining formula for `bivQ`. -/
theorem bivQ_def (n j : ℕ) : bivQ n j = findBlock n 2 j := rfl

/-- The univariate column index $\ell(j) := q(j) + 1$ for the second variable $y$. -/
@[expose] def bivL (n j : ℕ) : ℕ :=
  bivQ n j + 1

/-- Defining formula for `bivL`. -/
theorem bivL_def (n j : ℕ) : bivL n j = bivQ n j + 1 := rfl

/-- The univariate column index $m(j) := j - f(n, 2, q(j))$ for the first variable $x$. -/
@[expose] def bivM (n j : ℕ) : ℕ :=
  j - blockCount n 2 (bivQ n j)

/-- Defining formula for `bivM`. -/
theorem bivM_def (n j : ℕ) : bivM n j = j - blockCount n 2 (bivQ n j) := rfl

/-- Block-interval specification for $q(j) = \mathrm{bivQ}(n, j)$. -/
theorem bivQ_spec (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.choose (n + 2) 2) :
    bivQ n j ≤ n ∧ blockCount n 2 (bivQ n j) < j ∧ j ≤ blockCount n 2 (bivQ n j + 1) :=
  findBlock_spec n 2 j (by omega) hj1 hj2

/-- Theorem (, part 1): for $1 \le j \le \binom{n + 2}{2}$, both univariate
column indices satisfy $1 \le m(j), \ell(j) \le n + 1$. -/
theorem bivariate_univ_index_bounds (n j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (n + 2) 2) :
    1 ≤ bivM n j ∧ bivM n j ≤ n + 1 ∧ 1 ≤ bivL n j ∧ bivL n j ≤ n + 1 := by
  obtain ⟨hqn, _, _⟩ := bivQ_spec n j hj1 hj2
  have hloc := localIndex_bounds n 2 j (by omega) hj1 hj2
  dsimp only at hloc
  rw [bivM_def, bivL_def, bivQ_def] at *
  have hchoose1 : Nat.choose (n - findBlock n 2 j + 2 - 1) (2 - 1) = n - findBlock n 2 j + 1 := by
    have hsub : n - findBlock n 2 j + 2 - 1 = n - findBlock n 2 j + 1 := by omega
    rw [hsub]
    simp
  rw [hchoose1] at hloc
  omega

private lemma invLexMultiIndex_one_eq (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ N + 1) :
    invLexMultiIndex 1 N j = fun _ : Fin 1 ↦ j - 1 := by
  have hchoose : Nat.choose (N + 1) 1 = N + 1 := Nat.choose_one_right (N + 1)
  let α : MultiIndex 1 := fun _ : Fin 1 ↦ j - 1
  have hmem : α ∈ MultiIndex.degreeLeFinset 1 N := by
    rw [MultiIndex.mem_degreeLeFinset_iff, MultiIndex.degree_def, Fin.sum_univ_one]
    dsimp only [α]
    omega
  let idx : MultiIndex.DegreeLeIndex 1 N := ⟨α, hmem⟩
  have hrank : (MultiIndex.colexRank idx).val = j - 1 := by
    rw [MultiIndex.val_colexRank_eq_card_filter]
    have hfilt : ((MultiIndex.degreeLeFinset 1 N).filter
          fun β ↦ MultiIndex.colexLtBool β α = true) =
        (Finset.range (j - 1)).image (fun t : ℕ ↦ (fun _ : Fin 1 ↦ t)) := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range,
        MultiIndex.mem_degreeLeFinset_iff, MultiIndex.degree_def, Fin.sum_univ_one,
        MultiIndex.colexLtBool_eq_true_iff, MultiIndex.toColex_lt_toColex_iff, Fin.exists_fin_one]
      constructor
      · rintro ⟨hβ, _, hlt⟩
        refine ⟨β 0, hlt, funext fun i ↦ by fin_cases i; rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by dsimp only; omega, ⟨fun _ h0 ↦ absurd h0 (by simp), ht⟩⟩
    rw [hfilt, Finset.card_image_of_injective, Finset.card_range]
    intro t₁ t₂ h
    exact congr_fun h 0
  have hfin : (⟨j - 1, by omega⟩ : Fin (Nat.choose (N + 1) 1)) = MultiIndex.colexRank idx :=
    Fin.ext hrank.symm
  rw [invLexMultiIndex_of_mem hj1 (hj2.trans_eq hchoose.symm), hfin,
    MultiIndex.colexUnrank_colexRank]

/-- Theorem (, part 2): for $1 \le j \le \binom{n + 2}{2}$, the $j$-th
multi-index in the bivariate inverse lexicographic total-degree ordering is
$(m(j) - 1, \ell(j) - 1)$. -/
theorem bivariate_invLexMultiIndex (n j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (n + 2) 2) :
    invLexMultiIndex 2 n j = ![bivM n j - 1, bivL n j - 1] := by
  have hdecomp := invLexMultiIndex_succ_decompose 1 n j hj1 hj2
  dsimp only at hdecomp
  have hloc := localIndex_bounds n 2 j (by omega) hj1 hj2
  dsimp only at hloc
  have hchoose1 : Nat.choose (n - findBlock n 2 j + 2 - 1) (2 - 1) = n - findBlock n 2 j + 1 := by
    have hsub : n - findBlock n 2 j + 2 - 1 = n - findBlock n 2 j + 1 := by omega
    rw [hsub]
    simp
  rw [hchoose1] at hloc
  rw [hdecomp, invLexMultiIndex_one_eq (n - findBlock n 2 j)
    (j - blockCount n 2 (findBlock n 2 j)) hloc.1 hloc.2]
  ext i
  fin_cases i
  · simp [bivM_def, bivQ_def]
  · simp only [bivL_def, bivQ_def, Nat.add_sub_cancel]
    exact Fin.snoc_last _ _

/-- Monomial form of Theorem: the $j$-th monomial of $\mathcal{M}_{n, 2}$ is
$x^{m(j) - 1} y^{\ell(j) - 1}$. -/
theorem bivariate_monomial_eq {R : Type*} [CommRing R] (n j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (n + 2) 2) :
    MvPolynomial.monomial (MultiIndex.equivFinsupp (invLexMultiIndex 2 n j)) (1 : R) =
      MvPolynomial.X 0 ^ (bivM n j - 1) * MvPolynomial.X 1 ^ (bivL n j - 1) := by
  rw [bivariate_invLexMultiIndex n j hj1 hj2, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype]
  · simp [Fin.prod_univ_two]
  · intro _
    simp

/-- Theorem (, , part 3): for $1 \le j \le \binom{n + 2}{2}$,
the bivariate Vandermonde matrix factors entrywise into the univariate Vandermonde matrices:
$(V^{(2)})_{i, j} = (V_x)_{i, m(j)} (V_y)_{i, \ell(j)}$. -/
theorem bivariate_vandermonde_factorization {r : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (X : Fin r → Fin 2 → R) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (n + 2) 2) :
    have hb := bivariate_univ_index_bounds n j hj1 hj2
    mvVandermonde n X i ⟨j - 1, by omega⟩ =
      univVandermonde n (fun r' ↦ X r' 0) i ⟨bivM n j - 1, by omega⟩ *
        univVandermonde n (fun r' ↦ X r' 1) i ⟨bivL n j - 1, by omega⟩ := by
  intro hb
  rw [mvVandermonde_apply_oneBased n X i hj1 hj2, bivariate_invLexMultiIndex n j hj1 hj2,
    Fin.prod_univ_two, univVandermonde_apply_oneBased n (fun r' ↦ X r' 0) i hb.1 hb.2.1,
    univVandermonde_apply_oneBased n (fun r' ↦ X r' 1) i hb.2.2.1 hb.2.2.2]
  simp

private lemma bivML_three_eq (j q : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 10) (hq : q ≤ 3)
    (hlo : blockCount 3 2 q < j) (hhi : j ≤ blockCount 3 2 (q + 1)) :
    (bivM 3 j, bivL 3 j) = (j - blockCount 3 2 q, q + 1) := by
  have hchoose : Nat.choose (3 + 2) 2 = 10 := by decide
  have hq_eq : bivQ 3 j = q :=
    findBlock_unique (by omega) hj1 (hj2.trans_eq hchoose.symm) hq hlo hhi
  simp [bivM_def, bivL_def, hq_eq]

/-- Example: for $n = 3$, the univariate index pairs $(m(j), \ell(j))$ for
$j = 1, \dots, 10$ match the table $(1,1), (2,1), (3,1), (4,1), (1,2), (2,2), (3,2), (1,3), (2,3),
(1,4)$. -/
theorem bivariate_example_three_table :
    (List.range 10).map (fun idx ↦ (bivM 3 (idx + 1), bivL 3 (idx + 1))) =
      [(1, 1), (2, 1), (3, 1), (4, 1), (1, 2), (2, 2), (3, 2), (1, 3), (2, 3), (1, 4)] := by
  have e1 := bivML_three_eq 1 0 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e2 := bivML_three_eq 2 0 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e3 := bivML_three_eq 3 0 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e4 := bivML_three_eq 4 0 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e5 := bivML_three_eq 5 1 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e6 := bivML_three_eq 6 1 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e7 := bivML_three_eq 7 1 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e8 := bivML_three_eq 8 2 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e9 := bivML_three_eq 9 2 (by omega) (by omega) (by omega) (by decide) (by decide)
  have e10 := bivML_three_eq 10 3 (by omega) (by omega) (by omega) (by decide) (by decide)
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append, Nat.zero_add, Nat.reduceAdd,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  decide

end BivariateFormula

end Papers.arxiv_2610_03775
