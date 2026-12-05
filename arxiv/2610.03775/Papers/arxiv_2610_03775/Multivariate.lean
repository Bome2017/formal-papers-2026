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
# Arbitrary-Dimension Recursive Recovery and Direct Iterative Algorithm

This module formalizes Section 5 of
*Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices* (`arXiv:2610.03775v1`):

1. **Recursive multi-index recovery map $\Phi_s(N, j)$**: base case $\Phi_1(N, j) = (j - 1)$ and
recursive step
   $\Phi_s(N, j) = (\Phi_{s-1}(N - a_s, j - f(N, s, a_s)), a_s)$ for $s \ge 2$, together with the
   univariate column index map $m_k(j) = a_k(j) + 1$.
2. **General dimension correctness and Vandermonde factorization**: proof by induction on $s \ge
1$ universally in $N \ge 0$ that
   $\Phi_s(N, j) = \boldsymbol{a}_{s, N}(j)$ for all $1 \le j \le \binom{N + s}{s}$, that
   $1 \le m_k(j) \le n + 1$, and that
   $(V^{(d)})_{i, j} = \prod_{k=1}^d (V_{x_k})_{i, m_k(j)}$.
3. **Iterative top-down recovery algorithm**: `recoverMultiIndexIter` and
   `recoverUnivIndicesIter` executing the loop $k = d, d - 1, \dots, 1$, proved equal to
   $\Phi_d(N, j)$ and $m_k(j)$ respectively.
4. **Worked higher-dimensional examples**: concrete verification for $(d, n, j) \in
   \{(2, 2, 4), (3, 2, 8), (4, 3, 25)\}$.

## Main declarations

- `Papers.arxiv_2610_03775.phiRecover`, `Papers.arxiv_2610_03775.univColIndex`: recursive
  multi-index recovery map $\Phi_s(N, j)$ and univariate column indices $m_k(j) = a_k(j) + 1$.
- `Papers.arxiv_2610_03775.phiRecover_eq_invLexMultiIndex`,
  `Papers.arxiv_2610_03775.phiRecover_degree_le`,
  `Papers.arxiv_2610_03775.univColIndex_bounds`,
  `Papers.arxiv_2610_03775.multivariate_vandermonde_factorization`: correctness of $\Phi_s$,
  degree/column bounds, and $d$-dimensional Vandermonde factorization.
- `Papers.arxiv_2610_03775.recoverMultiIndexIter`,
  `Papers.arxiv_2610_03775.recoverUnivIndicesIter`,
  `Papers.arxiv_2610_03775.recoverMultiIndexIter_eq_phiRecover`: iterative loop algorithm and
  equivalence with $\Phi_d$.
- `Papers.arxiv_2610_03775.phiRecover_example_two_two_four`,
  `Papers.arxiv_2610_03775.phiRecover_example_three_two_eight`,
  `Papers.arxiv_2610_03775.phiRecover_example_four_three_twentyfive`: worked examples from
  Section 5.

## Source correspondence

- `vandermonde_article.tex` (`arXiv:2610.03775v1`):
  - , ,  (lines 435–446): `phiRecover`,
    `phiRecover_one`, `phiRecover_succ_succ`, `univColIndex`.
  - ,  (lines 448–521):
    `phiRecover_eq_invLexMultiIndex`, `phiRecover_degree_le`, `univColIndex_bounds`,
    `multivariate_vandermonde_factorization`.
  -  (lines 529–540): `recoverMultiIndexIter`, `recoverUnivIndicesIter`,
    `recoverMultiIndexIter_eq_phiRecover`.
  - Section 5 examples (lines 542–640): `phiRecover_example_two_two_four`,
    `phiRecover_example_three_two_eight`, `phiRecover_example_four_three_twentyfive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03775

section RecursiveRecovery

/-- Recursive multi-index recovery map $\Phi_s(N, j) = (a_1, \dots, a_s)$:
- $\Phi_1(N, j) = (j - 1)$,
- $\Phi_s(N, j) = (\Phi_{s-1}(N - a_s, j - f(N, s, a_s)), a_s)$ for $s \ge 2$, where
  $a_s = \mathrm{findBlock}(N, s, j)$. -/
@[expose] def phiRecover : (s : ℕ) → ℕ → ℕ → MultiIndex s
  | 0, _, _ => Fin.elim0
  | 1, _, j => fun _ ↦ j - 1
  | s + 2, N, j =>
    let a := findBlock N (s + 2) j
    Fin.snoc (phiRecover (s + 1) (N - a) (j - blockCount N (s + 2) a)) a

/-- Base-case evaluation for $s = 1$: $\Phi_1(N, j) = (j - 1)$. -/
@[simp]
theorem phiRecover_one (N j : ℕ) :
    phiRecover 1 N j = fun _ : Fin 1 ↦ j - 1 := rfl

/-- Recursive step evaluation for $s + 2 \ge 2$. -/
theorem phiRecover_succ_succ (s N j : ℕ) :
    phiRecover (s + 2) N j =
      let a := findBlock N (s + 2) j
      Fin.snoc (phiRecover (s + 1) (N - a) (j - blockCount N (s + 2) a)) a := rfl

/-- Univariate column index $m_k(j) := a_k(j) + 1$ associated with coordinate
$k \in \mathrm{Fin}\,s$ of $\Phi_s(N, j)$. -/
@[expose]
def univColIndex (s N j : ℕ) (k : Fin s) : ℕ :=
  phiRecover s N j k + 1

/-- Defining formula for `univColIndex`. -/
theorem univColIndex_def (s N j : ℕ) (k : Fin s) :
    univColIndex s N j k = phiRecover s N j k + 1 := rfl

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

/-- Theorem (, part 1): for every $s \ge 1$, $N \ge 0$, and
$1 \le j \le \binom{N + s}{s}$, $\Phi_s(N, j)$ equals the exponent vector $\boldsymbol{a}_{s, N}(j)$
of the $j$-th monomial of $\mathcal{M}_{N, s}$ in the inverse lexicographic ordering. -/
theorem phiRecover_eq_invLexMultiIndex (s N j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) :
    phiRecover s N j = invLexMultiIndex s N j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  induction m generalizing N j with
  | zero =>
    have hchoose : Nat.choose (N + 1) 1 = N + 1 := Nat.choose_one_right (N + 1)
    rw [phiRecover_one, invLexMultiIndex_one_eq N j hj1 (hj2.trans_eq hchoose)]
  | succ m ih =>
    have hdecomp := invLexMultiIndex_succ_decompose (m + 1) N j hj1 hj2
    dsimp only at hdecomp
    have hloc := localIndex_bounds N (m + 2) j (by omega) hj1 hj2
    dsimp only at hloc
    have hsub1 : N - findBlock N (m + 2) j + (m + 2) - 1 =
        N - findBlock N (m + 2) j + (m + 1) := by omega
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1, hsub2] at hloc
    rw [phiRecover_succ_succ]
    dsimp only
    rw [ih (N - findBlock N (m + 2) j) (j - blockCount N (m + 2) (findBlock N (m + 2) j))
      hloc.1 (by omega) hloc.2, ← hdecomp]

/-- For every $s \ge 1$, $N \ge 0$, and $1 \le j \le \binom{N + s}{s}$, the recovered multi-index
$\Phi_s(N, j)$ has total degree at most $N$. -/
theorem phiRecover_degree_le (s N j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) :
    (phiRecover s N j).degree ≤ N := by
  rw [phiRecover_eq_invLexMultiIndex s N j hs hj1 hj2]
  exact degree_invLexMultiIndex_le hj1 hj2

/-- Univariate column bounds in arbitrary dimension: for $s \ge 1$, $N \ge 0$,
$1 \le j \le \binom{N + s}{s}$, and $k \in \mathrm{Fin}\,s$, $1 \le m_k(j) \le N + 1$. -/
theorem univColIndex_bounds (s N j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) (k : Fin s) :
    1 ≤ univColIndex s N j k ∧ univColIndex s N j k ≤ N + 1 := by
  have hdeg := phiRecover_degree_le s N j hs hj1 hj2
  have hle : phiRecover s N j k ≤ (phiRecover s N j).degree :=
    MultiIndex.apply_le_degree (phiRecover s N j) k
  rw [univColIndex_def]
  omega

/-- Theorem (, , part 2): for $d \ge 1$, $n \ge 0$,
and $1 \le j \le \binom{n + d}{d}$, with $m_k(j) = \Phi_d(n, j)_k + 1$, the multivariate
Vandermonde matrix factors entrywise into the univariate Vandermonde matrices:
$(V^{(d)})_{i, j} = \prod_{k=1}^d (V_{x_k})_{i, m_k(j)}$. -/
theorem multivariate_vandermonde_factorization {r d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    (n : ℕ) (X : Fin r → Fin d → R) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (n + d) d) :
    mvVandermonde n X i ⟨j - 1, by omega⟩ =
      ∏ k : Fin d,
        univVandermonde n (fun r' ↦ X r' k) i
          ⟨univColIndex d n j k - 1,
            by have hb := univColIndex_bounds d n j hd hj1 hj2 k; omega⟩ := by
  rw [mvVandermonde_apply_oneBased n X i hj1 hj2,
    ← phiRecover_eq_invLexMultiIndex d n j hd hj1 hj2]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hb := univColIndex_bounds d n j hd hj1 hj2 k
  rw [univVandermonde_apply_oneBased n (fun r' ↦ X r' k) i hb.1 hb.2, univColIndex_def]
  simp

end RecursiveRecovery

section IterativeAlgorithm

/-- Iterative top-down recovery loop (, lines 529–540) stepping from
$k = d$ down to $1$ and updating $j \leftarrow j - f(N, k, a_k)$ and $N \leftarrow N - a_k$. -/
def recoverMultiIndexIter : (d : ℕ) → ℕ → ℕ → MultiIndex d
  | 0, _, _ => Fin.elim0
  | k + 1, N, j =>
    let a := findBlock N (k + 1) j
    Fin.snoc (recoverMultiIndexIter k (N - a) (j - blockCount N (k + 1) a)) a

/-- Iterative univariate column index vector $(a_1 + 1, \dots, a_d + 1)$ returned by
Algorithm . -/
def recoverUnivIndicesIter (d N j : ℕ) (k : Fin d) : ℕ :=
  recoverMultiIndexIter d N j k + 1

private lemma findBlock_one_eq (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ N + 1) :
    findBlock N 1 j = j - 1 := by
  have hchoose : Nat.choose (N + 1) 1 = N + 1 := Nat.choose_one_right (N + 1)
  have hlo : blockCount N 1 (j - 1) < j := by
    rw [blockCount_def, hchoose, Nat.choose_one_right]
    omega
  have hhi : j ≤ blockCount N 1 ((j - 1) + 1) := by
    rw [blockCount_def, hchoose, Nat.choose_one_right]
    omega
  exact findBlock_unique (by omega) hj1 (hj2.trans_eq hchoose.symm) (by omega) hlo hhi

/-- Equivalence between the iterative loop `recoverMultiIndexIter` (Algorithm )
and the recursive map $\Phi_d(N, j)$ for all $d \ge 1$ and $1 \le j \le \binom{N + d}{d}$. -/
theorem recoverMultiIndexIter_eq_phiRecover (d N j : ℕ) (hd : 1 ≤ d) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + d) d) :
    recoverMultiIndexIter d N j = phiRecover d N j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  induction m generalizing N j with
  | zero =>
    have hchoose : Nat.choose (N + 1) 1 = N + 1 := Nat.choose_one_right (N + 1)
    have hfb : findBlock N 1 j = j - 1 := findBlock_one_eq N j hj1 (hj2.trans_eq hchoose)
    ext i
    fin_cases i
    simp only [recoverMultiIndexIter, phiRecover_one, hfb]
    exact Fin.snoc_last _ _
  | succ m ih =>
    have hloc := localIndex_bounds N (m + 2) j (by omega) hj1 hj2
    dsimp only at hloc
    have hsub1 : N - findBlock N (m + 2) j + (m + 2) - 1 =
        N - findBlock N (m + 2) j + (m + 1) := by omega
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1, hsub2] at hloc
    rw [recoverMultiIndexIter, phiRecover_succ_succ]
    dsimp only
    rw [ih (N - findBlock N (m + 2) j) (j - blockCount N (m + 2) (findBlock N (m + 2) j))
      hloc.1 (by omega) hloc.2]

end IterativeAlgorithm

section WorkedExamples

private lemma findBlock_eval {N s j q : ℕ} (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) (hq : q ≤ N)
    (hlo : blockCount N s q < j) (hhi : j ≤ blockCount N s (q + 1)) :
    findBlock N s j = q :=
  findBlock_unique hs hj1 hj2 hq hlo hhi

/-- Section 5 Example ($d = 2$, $n = 2$, $j = 4$): $\Phi_2(2, 4) = (0, 1)$ and
$(m_1, m_2) = (1, 2)$. -/
theorem phiRecover_example_two_two_four :
    phiRecover 2 2 4 = ![0, 1] ∧ univColIndex 2 2 4 = ![1, 2] := by
  have hfb2 : findBlock 2 2 4 = 1 :=
    findBlock_eval (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
  have hphi : phiRecover 2 2 4 = ![0, 1] := by
    rw [phiRecover_succ_succ]
    dsimp only
    rw [hfb2]
    ext i
    fin_cases i <;> decide
  refine ⟨hphi, ?_⟩
  ext i
  simp only [univColIndex_def, hphi]
  fin_cases i <;> decide

/-- Section 5 Example ($d = 3$, $n = 2$, $j = 8$): $\Phi_3(2, 8) = (1, 0, 1)$ and
$(m_1, m_2, m_3) = (2, 1, 2)$. -/
theorem phiRecover_example_three_two_eight :
    phiRecover 3 2 8 = ![1, 0, 1] ∧ univColIndex 3 2 8 = ![2, 1, 2] := by
  have hfb3 : findBlock 2 3 8 = 1 :=
    findBlock_eval (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
  have hfb2 : findBlock 1 2 2 = 0 :=
    findBlock_eval (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
  have hphi : phiRecover 3 2 8 = ![1, 0, 1] := by
    rw [phiRecover_succ_succ]
    dsimp only
    rw [hfb3]
    have hbc3 : blockCount 2 3 1 = 6 := by decide
    rw [hbc3, phiRecover_succ_succ]
    dsimp only
    rw [hfb2]
    ext i
    fin_cases i <;> decide
  refine ⟨hphi, ?_⟩
  ext i
  simp only [univColIndex_def, hphi]
  fin_cases i <;> decide

/-- Section 5 Example ($d = 4$, $n = 3$, $j = 25$): $\Phi_4(3, 25) = (1, 1, 0, 1)$ and
$(m_1, m_2, m_3, m_4) = (2, 2, 1, 2)$. -/
theorem phiRecover_example_four_three_twentyfive :
    phiRecover 4 3 25 = ![1, 1, 0, 1] ∧ univColIndex 4 3 25 = ![2, 2, 1, 2] := by
  have hfb4 : findBlock 3 4 25 = 1 :=
    findBlock_eval (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
  have hfb3 : findBlock 2 3 5 = 0 :=
    findBlock_eval (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
  have hfb2 : findBlock 2 2 5 = 1 :=
    findBlock_eval (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
  have hphi : phiRecover 4 3 25 = ![1, 1, 0, 1] := by
    rw [phiRecover_succ_succ]
    dsimp only
    rw [hfb4]
    have hbc4 : blockCount 3 4 1 = 20 := by decide
    rw [hbc4, phiRecover_succ_succ]
    dsimp only
    rw [hfb3]
    have hbc3 : blockCount 2 3 0 = 0 := by decide
    rw [hbc3, phiRecover_succ_succ]
    dsimp only
    rw [hfb2]
    ext i
    fin_cases i <;> decide
  refine ⟨hphi, ?_⟩
  ext i
  simp only [univColIndex_def, hphi]
  fin_cases i <;> decide

end WorkedExamples

end Papers.arxiv_2610_03775
