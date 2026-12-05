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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2610_03775.Multivariate

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Complexity Bounds, Binary Search, Well-Posedness, and Basis Extensions

This module formalizes Sections 6, 7, and 8 of
*Multi-Index Recovery for Total-Degree Multivariate Vandermonde Matrices* (`arXiv:2610.03775v1`):

1. **Combinatorial number system bracket and verified binary search (Section 6)**:
   - Equivalence of the block interval $f(N, k, a) < j \le f(N, k, a + 1)$ with the combinatorial
     number system bracket $\binom{M}{k} < K \le \binom{M + 1}{k}$ where $M = N + k - a - 1$ and
     $K = \binom{N + k}{k} - j + 1$.
   - Computable binary search `findBlockBinarySearch N k j` proved equal to `findBlock N k j` with
     exact logarithmic probe count $\le \lceil \log_2(N + 1) \rceil$ (`Nat.clog 2 (N + 1)`).
   - Column-count inequalities $n + 1 \le \binom{n + d}{d} \le (n + 1)^d$ comparing total-degree
     bases against full Khatri–Rao tensor products.
2. **Well-posedness and data geometry (Section 7, )**:
   - Polynomial-to-coefficient isomorphism between $\{P \in K[x_1, \dots, x_d] \mid \deg P \le n\}$
     and $K^{\binom{n + d}{d}}$ intertwining `mvVandermonde n X` with point evaluation.
   - Kernel lower bound $\dim \ker V^{(d)} \ge \binom{n - k + d}{d}$ and rank upper bound
     $\mathrm{rank}(V^{(d)}) \le \binom{n + d}{d} - \binom{n - k + d}{d}$ whenever a nonzero
     polynomial $L$ of total degree $k \le n$ vanishes on all data points.
   - Exact rank formula $\mathrm{rank}(V^{(d)}) = \binom{n + d}{d} - \binom{n - k + d}{d}$ when
     every vanishing polynomial of degree $\le n$ is a multiple of $L$.
   - Hyperplane specialization ($d = 3$, $k = 1$) giving
     $\mathrm{rank}(V^{(3)}) \le \binom{n + 2}{2}$, and full column rank
     $\mathrm{rank}(V^{(d)}) = \binom{n + d}{d}$ when no nonzero polynomial of degree $\le n$
     vanishes on the data.
3. **Basis independence and Chebyshev extension (Section 8)**:
   - General polynomial basis Vandermonde matrices `univBasisVandermonde` and `mvBasisVandermonde`
     for any sequence $p : \mathbb{N} \to R[X]$, proving entrywise factorization through the
     exact same multi-index recovery map $\Phi_d(n, j)$.
   - Specialization to Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T R s`
     (with $\deg T_s = s$).

## Main declarations

- `Papers.arxiv_2610_03775.blockCount_interval_iff_choose_bracket`,
  `Papers.arxiv_2610_03775.findBlockBinarySearch`,
  `Papers.arxiv_2610_03775.findBlockBinarySearch_eq_findBlock`,
  `Papers.arxiv_2610_03775.findBlockBinarySteps_le_clog`,
  `Papers.arxiv_2610_03775.add_one_le_choose_add`,
  `Papers.arxiv_2610_03775.choose_add_le_pow`: Section 6 combinatorial bracket, binary search
  correctness and logarithmic bound, and column-count inequalities.
- `Papers.arxiv_2610_03775.coeffVecToPoly`, `Papers.arxiv_2610_03775.polyToCoeffVec`,
  `Papers.arxiv_2610_03775.mvVandermonde_mulVec_eq_eval`,
  `Papers.arxiv_2610_03775.vanishing_poly_kernel_lower_bound`,
  `Papers.arxiv_2610_03775.vanishing_poly_rank_upper_bound`,
  `Papers.arxiv_2610_03775.principal_vanishing_exact_rank`,
  `Papers.arxiv_2610_03775.hyperplane_data_rank_bound`,
  `Papers.arxiv_2610_03775.no_low_degree_vanishing_full_rank`: Section 7 kernel and rank bounds.
- `Papers.arxiv_2610_03775.univBasisVandermonde`,
  `Papers.arxiv_2610_03775.mvBasisVandermonde`,
  `Papers.arxiv_2610_03775.mvBasisVandermonde_factorization`,
  `Papers.arxiv_2610_03775.chebyshevMvVandermonde_factorization`: Section 8 basis-independent
  and Chebyshev–Vandermonde factorizations.

## Source correspondence

- `vandermonde_article.tex` (`arXiv:2610.03775v1`):
  - Section 6 (lines 642–860): `blockCount_interval_iff_choose_bracket`,
    `findBlockBinarySearch`, `findBlockBinarySearch_eq_findBlock`,
    `findBlockBinarySteps_le_clog`, `add_one_le_choose_add`, `choose_add_le_pow`,
    `column_count_example_three_four`.
  -  (lines 862–943): `coeffVecToPoly`, `polyToCoeffVec`,
    `mvVandermonde_mulVec_eq_eval`, `vanishing_poly_kernel_lower_bound`,
    `vanishing_poly_rank_upper_bound`, `principal_vanishing_exact_rank`,
    `hyperplane_data_rank_bound`, `no_low_degree_vanishing_full_rank`.
  - Section 8 (lines 944–968): `univBasisVandermonde`, `mvBasisVandermonde`,
    `mvBasisVandermonde_factorization`, `chebyshevMvVandermonde_factorization`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2610_03775

section ComplexityAndBinarySearch

/-- Combinatorial number system equivalence (Section 6, lines 644–646): for
$1 \le j \le \binom{N + k}{k}$ and $a \le N$, setting $M = N + k - a - 1$ and
$K = \binom{N + k}{k} - j + 1$, the block interval $f(N, k, a) < j \le f(N, k, a + 1)$ holds if
and only if $\binom{M}{k} < K \le \binom{M + 1}{k}$. -/
theorem blockCount_interval_iff_choose_bracket (N k j a : ℕ)
    (hj2 : j ≤ Nat.choose (N + k) k) (ha : a ≤ N) :
    blockCount N k a < j ∧ j ≤ blockCount N k (a + 1) ↔
      Nat.choose (N + k - a - 1) k < Nat.choose (N + k) k - j + 1 ∧
        Nat.choose (N + k) k - j + 1 ≤ Nat.choose (N + k - a) k := by
  have hle1 : Nat.choose (N + k - a) k ≤ Nat.choose (N + k) k :=
    Nat.choose_le_choose k (by omega)
  have hle2 : Nat.choose (N + k - (a + 1)) k ≤ Nat.choose (N + k) k :=
    Nat.choose_le_choose k (by omega)
  have hsub : N + k - (a + 1) = N + k - a - 1 := by omega
  rw [blockCount_def, blockCount_def, hsub]
  omega

private def findBlockBinaryAux (N s j lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if blockCount N s (mid + 1) < j then
      findBlockBinaryAux N s j (mid + 1) hi
    else
      findBlockBinaryAux N s j lo mid
  else
    lo
  termination_by hi - lo

private def findBlockBinaryStepsAux (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    1 + max (findBlockBinaryStepsAux (mid + 1) hi) (findBlockBinaryStepsAux lo mid)
  else
    0
  termination_by hi - lo

/-- Binary search recovery of the unique block index $q \in \{0, \dots, N\}$ satisfying
$f(N, s, q) < j \le f(N, s, q + 1)$. -/
def findBlockBinarySearch (N s j : ℕ) : ℕ :=
  findBlockBinaryAux N s j 0 N

/-- Worst-case probe count of binary search over $\{0, \dots, N\}$. -/
def findBlockBinarySteps (N : ℕ) : ℕ :=
  findBlockBinaryStepsAux 0 N

private lemma findBlockBinaryAux_eq (N s j lo hi : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) (hlo : lo ≤ findBlock N s j)
    (hhi : findBlock N s j ≤ hi) :
    findBlockBinaryAux N s j lo hi = findBlock N s j := by
  rw [findBlockBinaryAux]
  split_ifs with hlt
  · dsimp only
    have hspec := findBlock_spec N s j hs hj1 hj2
    have hlo_f := hspec.2.1
    have hhi_f := hspec.2.2
    split_ifs with hcmp
    · have hmid_lt : (lo + hi) / 2 < findBlock N s j := by
        by_contra hle
        have hmono : blockCount N s (findBlock N s j + 1) ≤ blockCount N s ((lo + hi) / 2 + 1) :=
          blockCount_mono (by omega)
        omega
      exact findBlockBinaryAux_eq N s j ((lo + hi) / 2 + 1) hi hs hj1 hj2 (by omega) hhi
    · have hle_mid : findBlock N s j ≤ (lo + hi) / 2 := by
        by_contra hgt
        have hmono : blockCount N s ((lo + hi) / 2 + 1) ≤ blockCount N s (findBlock N s j) :=
          blockCount_mono (by omega)
        omega
      exact findBlockBinaryAux_eq N s j lo ((lo + hi) / 2) hs hj1 hj2 hlo hle_mid
  · omega
  termination_by hi - lo

/-- Correctness of binary search (Section 6, lines 650–652): for $s \ge 1$ and
$1 \le j \le \binom{N + s}{s}$, `findBlockBinarySearch N s j` returns `findBlock N s j`. -/
theorem findBlockBinarySearch_eq_findBlock (N s j : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Nat.choose (N + s) s) :
    findBlockBinarySearch N s j = findBlock N s j :=
  findBlockBinaryAux_eq N s j 0 N hs hj1 hj2 (Nat.zero_le _)
    (findBlock_spec N s j hs hj1 hj2).1

private lemma findBlockBinaryStepsAux_le_of_le_pow (k lo hi : ℕ) (hlen : hi - lo + 1 ≤ 2 ^ k) :
    findBlockBinaryStepsAux lo hi ≤ k := by
  induction k generalizing lo hi with
  | zero =>
    rw [findBlockBinaryStepsAux]
    split_ifs with hlt
    · simp at hlen
      omega
    · exact Nat.zero_le 0
  | succ k ih =>
    rw [findBlockBinaryStepsAux]
    split_ifs with hlt
    · dsimp only
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hlen1 : hi - ((lo + hi) / 2 + 1) + 1 ≤ 2 ^ k := by omega
      have hlen2 : (lo + hi) / 2 - lo + 1 ≤ 2 ^ k := by omega
      have h1 := ih ((lo + hi) / 2 + 1) hi hlen1
      have h2 := ih lo ((lo + hi) / 2) hlen2
      omega
    · exact Nat.zero_le (k + 1)

/-- Logarithmic probe bound (Section 6, line 652): binary search over $\{0, \dots, N\}$ performs at
most $\lceil \log_2(N + 1) \rceil$ evaluations of $f(N, s, \cdot)$. -/
theorem findBlockBinarySteps_le_clog (N : ℕ) :
    findBlockBinarySteps N ≤ Nat.clog 2 (N + 1) := by
  have hpow : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) :=
    (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  exact findBlockBinaryStepsAux_le_of_le_pow (Nat.clog 2 (N + 1)) 0 N (by simpa using hpow)

/-- Lower bound on total-degree column count (Section 6, line 775): for every $d \ge 1$,
$n + 1 \le \binom{n + d}{d}$. -/
theorem add_one_le_choose_add (n d : ℕ) (hd : 1 ≤ d) :
    n + 1 ≤ Nat.choose (n + d) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  change n + 1 ≤ Nat.choose (n + (m + 1)) (m + 1)
  have h1 : n + 1 = Nat.choose (1 + n) 1 := by
    rw [Nat.add_comm 1 n, Nat.choose_one_right]
  have h2 : Nat.choose (1 + n) 1 ≤ Nat.choose (m + 1 + n) (m + 1) := by
    calc
      Nat.choose (1 + n) 1 = Nat.choose (1 + n) n := Nat.choose_symm_add
      _ ≤ Nat.choose (m + 1 + n) n := Nat.choose_le_choose n (by omega)
      _ = Nat.choose (m + 1 + n) (m + 1) := Nat.choose_symm_add.symm
  rw [Nat.add_comm (m + 1) n] at h2
  omega

/-- Upper bound on total-degree column count vs. full Kronecker tensor product (Section 6,
lines 688–691, 792–798): $\binom{n + d}{d} \le (n + 1)^d$. -/
theorem choose_add_le_pow (n d : ℕ) :
    Nat.choose (n + d) d ≤ (n + 1) ^ d := by
  rw [← card_monomialExponentFinset]
  have hsub : monomialExponentFinset d n ⊆ MultiIndex.iicFinset fun _ : Fin d ↦ n := by
    intro a ha
    rw [MultiIndex.mem_iicFinset_iff]
    intro i
    exact (MultiIndex.apply_le_degree a i).trans (mem_monomialExponentFinset_iff.mp ha)
  calc
    (monomialExponentFinset d n).card ≤ (MultiIndex.iicFinset fun _ : Fin d ↦ n).card :=
      Finset.card_le_card hsub
    _ = ∏ _ : Fin d, (n + 1) := MultiIndex.card_iicFinset _
    _ = (n + 1) ^ d := by simp

/-- Concrete column-count comparison (Section 6, lines 690–691): for $n = 3$ and $d = 4$, the
total-degree space has $\binom{7}{4} = 35$ columns while the tensor product has $4^4 = 256$. -/
theorem column_count_example_three_four :
    Nat.choose (3 + 4) 4 = 35 ∧ (3 + 1) ^ 4 = 256 := by
  constructor <;> decide

end ComplexityAndBinarySearch

section WellPosednessAndDataGeometry

/-- Reconstruct a multivariate polynomial of total degree at most $n$ from its coordinate vector
$c \in R^{\binom{n + d}{d}}$ in the inverse lexicographic basis. -/
noncomputable def coeffVecToPoly (d n : ℕ) (R : Type*) [CommRing R]
    (c : Fin (Nat.choose (n + d) d) → R) : MvPolynomial (Fin d) R :=
  ∑ col : Fin (Nat.choose (n + d) d),
    MvPolynomial.monomial (MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col).1) (c col)

/-- Extract the coordinate vector in $R^{\binom{n + d}{d}}$ of a multivariate polynomial in the
inverse lexicographic basis. -/
noncomputable def polyToCoeffVec (d n : ℕ) (R : Type*) [CommRing R]
    (P : MvPolynomial (Fin d) R) : Fin (Nat.choose (n + d) d) → R :=
  fun col ↦ P.coeff (MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col).1)

private lemma totalDegree_sum_monomial_le {d n : ℕ} {R : Type*} [CommRing R]
    (s : Finset (Fin (Nat.choose (n + d) d))) (c : Fin (Nat.choose (n + d) d) → R) :
    (∑ col ∈ s,
      MvPolynomial.monomial
        (MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col).1) (c col)).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert col s hnotmem ih =>
    rw [Finset.sum_insert hnotmem]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hdeg := MultiIndex.mem_degreeLeFinset_iff.mp (MultiIndex.colexUnrank d n col).2
    simpa [MultiIndex.degree_def] using hdeg

/-- Every polynomial synthesized by `coeffVecToPoly d n R c` has total degree at most $n$. -/
theorem totalDegree_coeffVecToPoly_le (d n : ℕ) (R : Type*) [CommRing R]
    (c : Fin (Nat.choose (n + d) d) → R) :
    (coeffVecToPoly d n R c).totalDegree ≤ n :=
  totalDegree_sum_monomial_le Finset.univ c

/-- Extracting coefficients after `coeffVecToPoly` recovers the exact coefficient vector $c$. -/
theorem polyToCoeffVec_coeffVecToPoly (d n : ℕ) (R : Type*) [CommRing R]
    (c : Fin (Nat.choose (n + d) d) → R) :
    polyToCoeffVec d n R (coeffVecToPoly d n R c) = c := by
  ext col
  simp only [polyToCoeffVec, coeffVecToPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single col]
  · simp
  · intro col' _ hne
    have hinj : MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col').1 ≠
        MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col).1 := by
      intro heq
      apply hne
      exact (MultiIndex.colexRankEquiv d n).symm.injective
        (Subtype.ext (MultiIndex.equivFinsupp.injective heq))
    simp [hinj]
  · intro hmem
    exact absurd (Finset.mem_univ col) hmem

/-- Every polynomial $P$ of total degree at most $n$ is recovered from its coefficient vector
`polyToCoeffVec d n R P`. -/
theorem coeffVecToPoly_polyToCoeffVec (d n : ℕ) (R : Type*) [CommRing R]
    (P : MvPolynomial (Fin d) R) (hP : P.totalDegree ≤ n) :
    coeffVecToPoly d n R (polyToCoeffVec d n R P) = P := by
  ext s
  simp only [coeffVecToPoly, polyToCoeffVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ P.support
  · have hs_deg : (MultiIndex.equivFinsupp.symm s).degree ≤ n := by
      have hle : s.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
      have hdeg_eq : (MultiIndex.equivFinsupp.symm s).degree = ∑ i : Fin d, s i := by
        simp [MultiIndex.degree_def]
      omega
    let idx : MultiIndex.DegreeLeIndex d n :=
      ⟨MultiIndex.equivFinsupp.symm s, MultiIndex.mem_degreeLeFinset_iff.mpr hs_deg⟩
    let col₀ : Fin (Nat.choose (n + d) d) := MultiIndex.colexRank idx
    have hcol₀ : MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col₀).1 = s := by
      simp [col₀, idx]
    rw [Finset.sum_eq_single col₀]
    · simp [hcol₀]
    · intro col' _ hne
      have hne_s : MultiIndex.equivFinsupp (MultiIndex.colexUnrank d n col').1 ≠ s := by
        intro heq
        apply hne
        have hinj : MultiIndex.colexRank (MultiIndex.colexUnrank d n col') = col₀ := by
          simp only [col₀, idx]
          congr 1
          ext i
          have := DFunLike.congr_fun heq i
          simpa using this
        simpa using hinj
      simp [hne_s]
    · intro hmem
      exact absurd (Finset.mem_univ col₀) hmem
  · have hzero : P.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
    rw [hzero]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    split_ifs with heq
    · rw [heq, hzero]
    · rfl

/-- Matrix-vector action of $V^{(d)}$ on a coefficient vector $c$ equals polynomial evaluation at
each data point $\boldsymbol{x}_i$:
$(V^{(d)} c)_i = (\mathrm{coeffVecToPoly}(c))(\boldsymbol{x}_i)$. -/
theorem mvVandermonde_mulVec_eq_eval {r d : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (X : Fin r → Fin d → R) (c : Fin (Nat.choose (n + d) d) → R) (i : Fin r) :
    (mvVandermonde n X).mulVec c i = MvPolynomial.eval (X i) (coeffVecToPoly d n R c) := by
  rw [Matrix.mulVec, dotProduct, coeffVecToPoly, map_sum]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  rw [mvVandermonde_apply, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [mul_comm]

private noncomputable def multByVanishingLinear (d n k : ℕ) (K : Type*) [Field K]
    (L : MvPolynomial (Fin d) K) :
    (Fin (Nat.choose (n - k + d) d) → K) →ₗ[K] (Fin (Nat.choose (n + d) d) → K) where
  toFun u := polyToCoeffVec d n K (L * coeffVecToPoly d (n - k) K u)
  map_add' u v := by
    ext col
    simp [coeffVecToPoly, polyToCoeffVec, Finset.sum_add_distrib, mul_add,
      AddMonoidAlgebra.coeff_add]
  map_smul' a u := by
    ext col
    simp only [coeffVecToPoly, polyToCoeffVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsmul : (∑ c : Fin (Nat.choose (n - k + d) d),
          MvPolynomial.monomial (MultiIndex.equivFinsupp (MultiIndex.colexUnrank d (n - k) c).1)
            (a * u c)) =
        MvPolynomial.C a * ∑ c : Fin (Nat.choose (n - k + d) d),
          MvPolynomial.monomial (MultiIndex.equivFinsupp (MultiIndex.colexUnrank d (n - k) c).1)
            (u c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [MvPolynomial.monomial_eq, map_mul, mul_assoc]
    rw [hsmul, ← mul_assoc, mul_comm L (MvPolynomial.C a), mul_assoc, ← MvPolynomial.smul_eq_C_mul,
      MvPolynomial.coeff_smul, smul_eq_mul]

private lemma multByVanishingLinear_injective {d n k : ℕ} {K : Type*} [Field K]
    {L : MvPolynomial (Fin d) K} (hL : L ≠ 0) (hLk : L.totalDegree = k) (hkn : k ≤ n) :
    Function.Injective (multByVanishingLinear d n k K L) := by
  intro u v huv
  have hdeg_u : (L * coeffVecToPoly d (n - k) K u).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_mul L _).trans ?_
    have hu := totalDegree_coeffVecToPoly_le d (n - k) K u
    omega
  have hdeg_v : (L * coeffVecToPoly d (n - k) K v).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_mul L _).trans ?_
    have hv := totalDegree_coeffVecToPoly_le d (n - k) K v
    omega
  have hpoly : L * coeffVecToPoly d (n - k) K u = L * coeffVecToPoly d (n - k) K v := by
    rw [← coeffVecToPoly_polyToCoeffVec d n K _ hdeg_u,
      ← coeffVecToPoly_polyToCoeffVec d n K _ hdeg_v]
    exact congrArg (coeffVecToPoly d n K) huv
  have hq := mul_left_cancel₀ hL hpoly
  have hu_eq := congrArg (polyToCoeffVec d (n - k) K) hq
  simpa [polyToCoeffVec_coeffVecToPoly] using hu_eq

private lemma range_multByVanishingLinear_le_ker {r d n k : ℕ} {K : Type*} [Field K]
    {X : Fin r → Fin d → K} {L : MvPolynomial (Fin d) K} (hLk : L.totalDegree = k) (hkn : k ≤ n)
    (hvan : ∀ i : Fin r, MvPolynomial.eval (X i) L = 0) :
    LinearMap.range (multByVanishingLinear d n k K L) ≤
      LinearMap.ker (Matrix.mulVecLin (mvVandermonde n X)) := by
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext i
  rw [Pi.zero_apply, mvVandermonde_mulVec_eq_eval]
  have hdeg : (L * coeffVecToPoly d (n - k) K u).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_mul L _).trans ?_
    have hu := totalDegree_coeffVecToPoly_le d (n - k) K u
    omega
  rw [multByVanishingLinear, LinearMap.coe_mk, AddHom.coe_mk,
    coeffVecToPoly_polyToCoeffVec d n K _ hdeg, map_mul, hvan i, zero_mul]

/-- Section 7 Kernel Lower Bound (, lines 884–910): if $k \le n$ and a
nonzero polynomial $L$ of total degree $k$ vanishes at every data point $\boldsymbol{x}_i$, then
$\dim \ker V^{(d)} \ge \binom{n - k + d}{d}$. -/
theorem vanishing_poly_kernel_lower_bound {r d n k : ℕ} {K : Type*} [Field K]
    (X : Fin r → Fin d → K) {L : MvPolynomial (Fin d) K} (hL : L ≠ 0) (hLk : L.totalDegree = k)
    (hkn : k ≤ n) (hvan : ∀ i : Fin r, MvPolynomial.eval (X i) L = 0) :
    Nat.choose (n - k + d) d ≤
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin (mvVandermonde n X))) := by
  have hinj := multByVanishingLinear_injective hL hLk hkn
  have hle := range_multByVanishingLinear_le_ker (X := X) hLk hkn hvan
  have hfin := LinearMap.finrank_range_of_inj hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hfin
  rw [← hfin]
  exact Submodule.finrank_mono hle

/-- Section 7 Rank Upper Bound (, lines 911–914): under the hypotheses
of `vanishing_poly_kernel_lower_bound`,
$\mathrm{rank}(V^{(d)}) \le \binom{n + d}{d} - \binom{n - k + d}{d}$. -/
theorem vanishing_poly_rank_upper_bound {r d n k : ℕ} {K : Type*} [Field K]
    (X : Fin r → Fin d → K) {L : MvPolynomial (Fin d) K} (hL : L ≠ 0) (hLk : L.totalDegree = k)
    (hkn : k ≤ n) (hvan : ∀ i : Fin r, MvPolynomial.eval (X i) L = 0) :
    (mvVandermonde n X).rank ≤ Nat.choose (n + d) d - Nat.choose (n - k + d) d := by
  have hker := vanishing_poly_kernel_lower_bound X hL hLk hkn hvan
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (mvVandermonde n X))
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrank_eq : (mvVandermonde n X).rank =
      Module.finrank K (LinearMap.range (Matrix.mulVecLin (mvVandermonde n X))) := by
    rw [Matrix.rank_eq_finrank_range_toLin (mvVandermonde n X) (Pi.basisFun K _) (Pi.basisFun K _)]
    rfl
  omega

/-- Section 7 Exact Rank Formula (, lines 916–930): when every
polynomial $P$ of total degree $\le n$ vanishing on all data points factors as $P = L q$ with
$\deg q \le n - k$, the kernel dimension and matrix rank are given exactly by
$\dim \ker V^{(d)} = \binom{n - k + d}{d}$ and
$\mathrm{rank}(V^{(d)}) = \binom{n + d}{d} - \binom{n - k + d}{d}$. -/
theorem principal_vanishing_exact_rank {r d n k : ℕ} {K : Type*} [Field K]
    (X : Fin r → Fin d → K) {L : MvPolynomial (Fin d) K} (hL : L ≠ 0) (hLk : L.totalDegree = k)
    (hkn : k ≤ n) (hvan : ∀ i : Fin r, MvPolynomial.eval (X i) L = 0)
    (hgen : ∀ P : MvPolynomial (Fin d) K, P.totalDegree ≤ n →
      (∀ i : Fin r, MvPolynomial.eval (X i) P = 0) →
      ∃ q : MvPolynomial (Fin d) K, q.totalDegree ≤ n - k ∧ P = L * q) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin (mvVandermonde n X))) =
        Nat.choose (n - k + d) d ∧
      (mvVandermonde n X).rank = Nat.choose (n + d) d - Nat.choose (n - k + d) d := by
  have heq : LinearMap.range (multByVanishingLinear d n k K L) =
      LinearMap.ker (Matrix.mulVecLin (mvVandermonde n X)) := by
    refine le_antisymm (range_multByVanishingLinear_le_ker hLk hkn hvan) ?_
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    let P := coeffVecToPoly d n K c
    have hP_deg : P.totalDegree ≤ n := totalDegree_coeffVecToPoly_le d n K c
    have hP_van : ∀ i : Fin r, MvPolynomial.eval (X i) P = 0 := fun i ↦ by
      rw [← mvVandermonde_mulVec_eq_eval]
      exact congr_fun hc i
    rcases hgen P hP_deg hP_van with ⟨q, hq_deg, hPq⟩
    refine ⟨polyToCoeffVec d (n - k) K q, ?_⟩
    change polyToCoeffVec d n K (L * coeffVecToPoly d (n - k) K (polyToCoeffVec d (n - k) K q)) = c
    rw [coeffVecToPoly_polyToCoeffVec d (n - k) K q hq_deg, ← hPq]
    exact polyToCoeffVec_coeffVecToPoly d n K c
  have hfin := LinearMap.finrank_range_of_inj (multByVanishingLinear_injective hL hLk hkn)
  simp only [Module.finrank_pi, Fintype.card_fin] at hfin
  rw [heq] at hfin
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (mvVandermonde n X))
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrank_eq : (mvVandermonde n X).rank =
      Module.finrank K (LinearMap.range (Matrix.mulVecLin (mvVandermonde n X))) := by
    rw [Matrix.rank_eq_finrank_range_toLin (mvVandermonde n X) (Pi.basisFun K _) (Pi.basisFun K _)]
    rfl
  exact ⟨hfin, by omega⟩

/-- Section 7 Hyperplane Specialization (, lines 871–876): for $d = 3$
and $n \ge 1$, if all data points lie on a plane (a nonzero linear polynomial vanishes at every
data point), then $\mathrm{rank}(V^{(3)}) \le \binom{n + 2}{2}$. -/
theorem hyperplane_data_rank_bound {r n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    (X : Fin r → Fin 3 → K) {L : MvPolynomial (Fin 3) K} (hL : L ≠ 0) (hL1 : L.totalDegree = 1)
    (hvan : ∀ i : Fin r, MvPolynomial.eval (X i) L = 0) :
    (mvVandermonde n X).rank ≤ Nat.choose (n + 2) 2 := by
  have hub := vanishing_poly_rank_upper_bound X hL hL1 hn hvan
  have hsub : Nat.choose (n + 3) 3 - Nat.choose (n - 1 + 3) 3 = Nat.choose (n + 2) 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change Nat.choose (m + 1 + 3) 3 - Nat.choose (m + 1 - 1 + 3) 3 = Nat.choose (m + 1 + 2) 2
    have h1 : m + 1 + 3 = (m + 3) + 1 := by omega
    have h2 : m + 1 - 1 + 3 = m + 3 := by omega
    have h3 : m + 1 + 2 = m + 3 := by omega
    have hpascal : Nat.choose (m + 1 + 3) 3 = Nat.choose (m + 3) 2 + Nat.choose (m + 3) 3 := by
      rw [h1]
      exact Nat.choose_succ_succ (m + 3) 2
    rw [h2, h3]
    omega
  omega

/-- Section 7 Well-Posedness Criterion (, lines 878–882): if no
nonzero polynomial of total degree at most $n$ vanishes at every data point, then $V^{(d)}$ has
trivial kernel and full column rank $\binom{n + d}{d}$. -/
theorem no_low_degree_vanishing_full_rank {r d n : ℕ} {K : Type*} [Field K]
    (X : Fin r → Fin d → K)
    (hno : ∀ P : MvPolynomial (Fin d) K, P.totalDegree ≤ n →
      (∀ i : Fin r, MvPolynomial.eval (X i) P = 0) → P = 0) :
    LinearMap.ker (Matrix.mulVecLin (mvVandermonde n X)) = ⊥ ∧
      (mvVandermonde n X).rank = Nat.choose (n + d) d := by
  have hker : LinearMap.ker (Matrix.mulVecLin (mvVandermonde n X)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hP0 : coeffVecToPoly d n K c = 0 :=
      hno _ (totalDegree_coeffVecToPoly_le d n K c) fun i ↦ by
        rw [← mvVandermonde_mulVec_eq_eval]
        exact congr_fun hc i
    have h1 := congrArg (polyToCoeffVec d n K) hP0
    rw [polyToCoeffVec_coeffVecToPoly] at h1
    ext col
    simpa [polyToCoeffVec] using congr_fun h1 col
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (mvVandermonde n X))
  rw [hker, finrank_bot, add_zero] at hrn
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrank_eq : (mvVandermonde n X).rank =
      Module.finrank K (LinearMap.range (Matrix.mulVecLin (mvVandermonde n X))) := by
    rw [Matrix.rank_eq_finrank_range_toLin (mvVandermonde n X) (Pi.basisFun K _) (Pi.basisFun K _)]
    rfl
  exact ⟨hker, hrank_eq.trans hrn⟩

end WellPosednessAndDataGeometry

section BasisIndependenceAndChebyshev

/-- Univariate basis Vandermonde matrix $W_v \in R^{r \times (n + 1)}$ with entries
$(W_v)_{i, t} = p_t(v_i)$ for a univariate polynomial family $p : \mathbb{N} \to R[X]$. -/
@[expose]
def univBasisVandermonde {r : ℕ} {R : Type*} [CommRing R] (n : ℕ) (p : ℕ → Polynomial R)
    (v : Fin r → R) : Matrix (Fin r) (Fin (n + 1)) R :=
  Matrix.of fun i t ↦ (p (t : ℕ)).eval (v i)

/-- Entry evaluation of `univBasisVandermonde` at $1$-based column $1 \le j \le n + 1$. -/
theorem univBasisVandermonde_apply_oneBased {r : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (p : ℕ → Polynomial R) (v : Fin r → R) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ n + 1) :
    univBasisVandermonde n p v i ⟨j - 1, by omega⟩ = (p (j - 1)).eval (v i) := rfl

/-- Multivariate basis Vandermonde matrix $W^{(d)} \in R^{r \times \binom{n + d}{d}}$ in the
tensor-product basis $\{p_{a_1}(x_1) \cdots p_{a_d}(x_d)\}$ ordered inverse lexicographically. -/
noncomputable def mvBasisVandermonde {r d : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (p : ℕ → Polynomial R) (X : Fin r → Fin d → R) :
    Matrix (Fin r) (Fin (Nat.choose (n + d) d)) R :=
  Matrix.of fun i col ↦
    ∏ k : Fin d, (p ((MultiIndex.colexUnrank d n col).1 k)).eval (X i k)

/-- Section 8 Basis-Independent Factorization (lines 958–962): for any univariate polynomial
family $p : \mathbb{N} \to R[X]$, $d \ge 1$, and $1 \le j \le \binom{n + d}{d}$, with
$m_k(j) = \Phi_d(n, j)_k + 1$,
$(W^{(d)})_{i, j} = \prod_{k=1}^d (W_{x_k})_{i, m_k(j)}$. -/
theorem mvBasisVandermonde_factorization {r d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    (n : ℕ) (p : ℕ → Polynomial R) (X : Fin r → Fin d → R) (i : Fin r) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.choose (n + d) d) :
    mvBasisVandermonde n p X i ⟨j - 1, by omega⟩ =
      ∏ k : Fin d,
        univBasisVandermonde n p (fun r' ↦ X r' k) i
          ⟨univColIndex d n j k - 1,
            by have hb := univColIndex_bounds d n j hd hj1 hj2 k; omega⟩ := by
  simp only [mvBasisVandermonde, Matrix.of_apply, ← invLexMultiIndex_of_mem hj1 hj2,
    ← phiRecover_eq_invLexMultiIndex d n j hd hj1 hj2]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hb := univColIndex_bounds d n j hd hj1 hj2 k
  rw [univBasisVandermonde_apply_oneBased n p (fun r' ↦ X r' k) i hb.1 hb.2, univColIndex_def]
  simp

/-- Section 8 Chebyshev–Vandermonde Specialization (lines 963–965): choosing $p_s = T_s$ (the
Chebyshev polynomial of the first kind `Polynomial.Chebyshev.T R s`, satisfying $\deg T_s = s$
over an integral domain with $2 \ne 0$) yields the Chebyshev–Vandermonde factorization with the
unchanged multi-index recovery map $\Phi_d(n, j)$. -/
theorem chebyshevMvVandermonde_factorization {r d : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] [NeZero (2 : R)] (hd : 1 ≤ d) (n : ℕ) (X : Fin r → Fin d → R) (i : Fin r)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.choose (n + d) d) :
    (∀ s : ℕ, (Polynomial.Chebyshev.T R s).natDegree = s) ∧
      mvBasisVandermonde n (fun s ↦ Polynomial.Chebyshev.T R s) X i ⟨j - 1, by omega⟩ =
        ∏ k : Fin d,
          univBasisVandermonde n (fun s ↦ Polynomial.Chebyshev.T R s) (fun r' ↦ X r' k) i
            ⟨univColIndex d n j k - 1,
              by have hb := univColIndex_bounds d n j hd hj1 hj2 k; omega⟩ :=
  ⟨fun s ↦ Polynomial.Chebyshev.natDegree_T R s,
    mvBasisVandermonde_factorization hd n (fun s ↦ Polynomial.Chebyshev.T R s) X i hj1 hj2⟩

end BasisIndependenceAndChebyshev

end Papers.arxiv_2610_03775
