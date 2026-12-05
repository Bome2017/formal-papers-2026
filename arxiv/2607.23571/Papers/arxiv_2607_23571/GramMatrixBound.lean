module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, "Optimal Polynomial
   Tractability Exponents for the Inverse Star Discrepancy", arXiv:2607.23571v3,
   https://arxiv.org/abs/2607.23571. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2607_23571.TensorStepFunctions

import PaperLib.NumberTheory.BracketingCover.InverseBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Empirical Gram-Matrix Estimate and Polynomial-Strip Inverse Star Discrepancy Lower Bound

Spectral trace--rank inequality for real positive semidefinite matrices, the empirical Gram matrix
$G = (G_{S, T})_{S, T \in \mathcal{F}_m}$ of $m$-fold tensor step functions evaluated on an
$N$-point configuration in $[0, 1)^d$, quantitative diagonal and off-diagonal entrywise bounds,
unsimplified trace and rank bounds together with fixed-$(d, m)$ full-rank recovery for small star
discrepancy, the Gram-matrix cardinality lower bound for point sets and minimal star discrepancy,
and the polynomial-strip lower bound
$n^*_\infty(\varepsilon, d) \ge \frac{1}{8 B \cdot 64^m} d \varepsilon^{-(2 - \alpha)}$ on regimes
$A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$.

## Main declarations

* `Papers.arxiv_2607_23571.trace_sq_le_rank_mul_trace_mul_self`:
  spectral trace--rank inequality $(\mathrm{tr}\,G)^2 \le \mathrm{rank}(G)\,\mathrm{tr}(G^2)$ for
  real positive semidefinite matrices.
* `Papers.arxiv_2607_23571.CoordSubset`,
  `Papers.arxiv_2607_23571.card_coordSubset`,
  `Papers.arxiv_2607_23571.card_val_coordSubset`,
  `Papers.arxiv_2607_23571.empiricalStepDataMatrix`,
  `Papers.arxiv_2607_23571.empiricalStepGramMatrix`,
  `Papers.arxiv_2607_23571.empiricalStepGramMatrix_apply_of_pos`,
  `Papers.arxiv_2607_23571.isSymm_empiricalStepGramMatrix`,
  `Papers.arxiv_2607_23571.posSemidef_empiricalStepGramMatrix`,
  `Papers.arxiv_2607_23571.rank_empiricalStepGramMatrix_le`:
  coordinate-subset index type $\mathcal{F}_m$, empirical step data matrix, and symmetric positive
  semidefinite empirical Gram matrix of rank at most $N$.
* `Papers.arxiv_2607_23571.abs_empiricalStepGramMatrix_diag_sub_one_le`,
  `Papers.arxiv_2607_23571.abs_empiricalStepGramMatrix_offDiag_le`,
  `Papers.arxiv_2607_23571.trace_empiricalStepGramMatrix_ge`,
  `Papers.arxiv_2607_23571.trace_sq_empiricalStepGramMatrix_le_unsimplified`,
  `Papers.arxiv_2607_23571.rank_empiricalStepGramMatrix_ge_unsimplified`,
  `Papers.arxiv_2607_23571.exists_delta_rank_empiricalStepGramMatrix_eq_choose`:
  entrywise diagonal and off-diagonal Gram error bounds, unsimplified trace and rank bounds, and
  full-rank recovery $\mathrm{rank}(G) = \binom{d}{m} \le N$ for sufficiently small discrepancy.
* `Papers.arxiv_2607_23571.gram_matrix_card_lower_bound`,
  `Papers.arxiv_2607_23571.gram_matrix_card_lower_bound_of_minStarDiscrepancy_le`:
  point-set and minimal-discrepancy Gram-matrix cardinality lower bounds.
* `Papers.arxiv_2607_23571.polyStripConst`,
  `Papers.arxiv_2607_23571.polyStripThreshold`,
  `Papers.arxiv_2607_23571.choose_polyStrip_lower_bound`,
  `Papers.arxiv_2607_23571.invStarDiscrepancy_polyStrip_lower_bound`,
  `Papers.arxiv_2607_23571.invStarDiscrepancy_polyStrip_ceil_lower_bound`,
  `Papers.arxiv_2607_23571.exists_invStarDiscrepancy_polyStrip_lower_bound`,
  `Papers.arxiv_2607_23571.exists_concrete_polyStrip_witness`:
  explicit polynomial-strip constants, binomial lower bound, inverse star discrepancy lower bounds
  along $A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$, and concrete non-vacuity
  witness at $(\alpha, A, B, m) = (1 / 2, 1, 2, 5)$.

## Source correspondence

* `Inverse_Star_Disc.tex` (Section 1, Section 2):
  * Eq. (11): `trace_sq_le_rank_mul_trace_mul_self`.
  * Eqs. (8)–(10): `CoordSubset`, `empiricalStepDataMatrix`, `empiricalStepGramMatrix`,
    `rank_empiricalStepGramMatrix_le`, `abs_empiricalStepGramMatrix_diag_sub_one_le`,
    `abs_empiricalStepGramMatrix_offDiag_le`.
  * Remark 2.3: `trace_empiricalStepGramMatrix_ge`,
    `trace_sq_empiricalStepGramMatrix_le_unsimplified`,
    `rank_empiricalStepGramMatrix_ge_unsimplified`,
    `exists_delta_rank_empiricalStepGramMatrix_eq_choose`.
  * Lemma 2.2: `gram_matrix_card_lower_bound`,
    `gram_matrix_card_lower_bound_of_minStarDiscrepancy_le`.
  * Theorem 1.1, Eqs. (3)–(5), Eq. (12): `polyStripConst`, `polyStripThreshold`,
    `choose_polyStrip_lower_bound`, `invStarDiscrepancy_polyStrip_lower_bound`,
    `invStarDiscrepancy_polyStrip_ceil_lower_bound`,
    `exists_invStarDiscrepancy_polyStrip_lower_bound`, `exists_concrete_polyStrip_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2607_23571

open Matrix MeasureTheory NumberTheory.BracketingCover PaperLib.MeasureTheory Set Unitary
open scoped BigOperators ENNReal

/-! ### 1. Spectral Trace–Rank Inequality -/

section TraceRank

/-- Spectral trace--rank inequality for real positive semidefinite matrices:
$(\mathrm{tr}\,G)^2 \le \mathrm{rank}(G)\,\mathrm{tr}(G^2)$. -/
theorem trace_sq_le_rank_mul_trace_mul_self {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℝ) (hG : G.PosSemidef) :
    G.trace ^ 2 ≤ (G.rank : ℝ) * (G * G).trace := by
  classical
  have hH : G.IsHermitian := hG.isHermitian
  let lam : ι → ℝ := hH.eigenvalues
  let S : Finset ι := Finset.univ.filter fun i ↦ lam i ≠ 0
  have htr : G.trace = ∑ i ∈ S, lam i := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      simpa [S] using hi).symm
  have htr_sq : (G * G).trace = ∑ i ∈ S, (lam i) ^ 2 := by
    have hGG : G * G =
        conjStarAlgAut ℝ (Matrix ι ι ℝ) hH.eigenvectorUnitary
          (diagonal lam * diagonal lam) := by
      have hspec : G = conjStarAlgAut ℝ (Matrix ι ι ℝ) hH.eigenvectorUnitary (diagonal lam) := by
        simpa [lam] using hH.spectral_theorem
      conv_lhs => rw [hspec]
      exact (map_mul (conjStarAlgAut ℝ (Matrix ι ι ℝ) hH.eigenvectorUnitary) _ _).symm
    rw [hGG, diagonal_mul_diagonal, conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, trace_diagonal]
    simp_rw [← sq]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      have h0 : lam i = 0 := by simpa [S] using hi
      simp [h0]).symm
  have hrank : (G.rank : ℝ) = (S.card : ℝ) := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr, htr_sq, hrank]
  exact sq_sum_le_card_mul_sum_sq

end TraceRank

/-! ### 2. Empirical Gram Matrix on $m$-Element Coordinate Subsets -/

section EmpiricalGramMatrix

/-- Subtype $\mathcal{F}_m = \{S \subseteq \mathrm{Fin}\,d : |S| = m\}$ of $m$-element coordinate
subsets of $\{0, \dots, d - 1\}$. -/
abbrev CoordSubset (d m : ℕ) : Type :=
  {S : Finset (Fin d) // S ∈ (Finset.univ : Finset (Fin d)).powersetCard m}

/-- The cardinality of `CoordSubset d m` equals $\binom{d}{m}$. -/
theorem card_coordSubset (d m : ℕ) : Fintype.card (CoordSubset d m) = d.choose m := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Every coordinate subset $S \in \mathcal{F}_m$ has cardinality $m$. -/
@[simp]
theorem card_val_coordSubset {d m : ℕ} (S : CoordSubset d m) : S.1.card = m :=
  (Finset.mem_powersetCard.mp S.2).2

/-- Empirical step data matrix $V \in \mathbb{R}^{N \times \mathcal{F}_m}$ with entries
$V_{n, S} = \phi_S(P_n) / \sqrt{N}$. -/
noncomputable def empiricalStepDataMatrix {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    Matrix (Fin N) (CoordSubset d m) ℝ :=
  fun n S ↦ tensorThirdStep S.1 (P n) / Real.sqrt (N : ℝ)

/-- Definitional equality for `empiricalStepDataMatrix`. -/
theorem empiricalStepDataMatrix_def {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    empiricalStepDataMatrix m P =
      fun n S ↦ tensorThirdStep S.1 (P n) / Real.sqrt (N : ℝ) := rfl

/-- Pointwise entry formula for `empiricalStepDataMatrix`. -/
@[simp, grind =]
theorem empiricalStepDataMatrix_apply {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ)
    (n : Fin N) (S : CoordSubset d m) :
    empiricalStepDataMatrix m P n S = tensorThirdStep S.1 (P n) / Real.sqrt (N : ℝ) := rfl

/-- Empirical Gram matrix $G = V^\top V \in \mathbb{R}^{\mathcal{F}_m \times \mathcal{F}_m}$ of the
scaled tensor step evaluations on $P$. -/
noncomputable def empiricalStepGramMatrix {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    Matrix (CoordSubset d m) (CoordSubset d m) ℝ :=
  (empiricalStepDataMatrix m P)ᵀ * empiricalStepDataMatrix m P

/-- Definitional equality for `empiricalStepGramMatrix`. -/
theorem empiricalStepGramMatrix_def {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    empiricalStepGramMatrix m P =
      (empiricalStepDataMatrix m P)ᵀ * empiricalStepDataMatrix m P := rfl

/-- Entrywise empirical inner-product formula
$G_{S, T} = \frac{1}{N} \sum_{n=1}^N \phi_S(P_n) \phi_T(P_n)$ for $N \ge 1$. -/
theorem empiricalStepGramMatrix_apply_of_pos {N d : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (P : Fin N → Fin d → ℝ) (S T : CoordSubset d m) :
    empiricalStepGramMatrix m P S T =
      (1 / (N : ℝ)) * ∑ n : Fin N, tensorThirdStep S.1 (P n) * tensorThirdStep T.1 (P n) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [empiricalStepGramMatrix_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.transpose_apply, empiricalStepDataMatrix_apply]
  rw [div_mul_div_comm, Real.mul_self_sqrt hN_pos.le, one_div_mul_eq_div]

/-- The empirical Gram matrix `empiricalStepGramMatrix m P` is symmetric. -/
theorem isSymm_empiricalStepGramMatrix {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    (empiricalStepGramMatrix m P).IsSymm := by
  rw [empiricalStepGramMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The empirical Gram matrix `empiricalStepGramMatrix m P` is positive semidefinite. -/
theorem posSemidef_empiricalStepGramMatrix {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    (empiricalStepGramMatrix m P).PosSemidef := by
  let V := empiricalStepDataMatrix m P
  have hHerm : (empiricalStepGramMatrix m P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_empiricalStepGramMatrix m P
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial, empiricalStepGramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _

/-- Rank upper bound $\mathrm{rank}(G) \le N$ for the empirical Gram matrix of an $N$-point set. -/
theorem rank_empiricalStepGramMatrix_le {N d : ℕ} (m : ℕ) (P : Fin N → Fin d → ℝ) :
    (empiricalStepGramMatrix m P).rank ≤ N := by
  rw [empiricalStepGramMatrix_def]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin N))

end EmpiricalGramMatrix

/-! ### 3. Entrywise Bounds, Unsimplified Trace/Rank Bounds, and Fixed-$(d, m)$ Full Rank -/

section UnsimplifiedGramBounds

/-- Diagonal entrywise error bound $|G_{S, S} - 1| \le 2^m D_N^*(P)$ for every $S \in \mathcal{F}_m$
and every nonempty configuration $P$ in $[0, 1)^d$. -/
theorem abs_empiricalStepGramMatrix_diag_sub_one_le {N d m : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d) (S : CoordSubset d m) :
    |empiricalStepGramMatrix m P S S - 1| ≤ (2 : ℝ) ^ m * starDiscrepancy P := by
  rw [empiricalStepGramMatrix_apply_of_pos hN]
  simp_rw [← sq]
  simpa [card_val_coordSubset S] using abs_empiricalMean_tensorThirdStep_sq_sub_one_le hN hP S.1

/-- Off-diagonal entrywise error bound $|G_{S, T}| \le 8^m D_N^*(P)$ for distinct
$S, T \in \mathcal{F}_m$ and every nonempty configuration $P$ in $[0, 1)^d$. -/
theorem abs_empiricalStepGramMatrix_offDiag_le {N d m : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d)
    {S T : CoordSubset d m} (hST : S ≠ T) :
    |empiricalStepGramMatrix m P S T| ≤ (8 : ℝ) ^ m * starDiscrepancy P := by
  rw [empiricalStepGramMatrix_apply_of_pos hN]
  exact abs_empiricalMean_tensorThirdStep_mul_le hN hP (card_val_coordSubset S)
    (card_val_coordSubset T) (Subtype.coe_ne_coe.mpr hST)

/-- Unsimplified trace lower bound
$\binom{d}{m} (1 - 2^m D_N^*(P)) \le \mathrm{tr}\,G$ for $N \ge 1$ and $P \subset [0, 1)^d$. -/
theorem trace_empiricalStepGramMatrix_ge {N d m : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d) :
    (d.choose m : ℝ) * (1 - (2 : ℝ) ^ m * starDiscrepancy P) ≤
      (empiricalStepGramMatrix m P).trace := by
  rw [Matrix.trace]
  have hdiag : ∀ S : CoordSubset d m,
      1 - (2 : ℝ) ^ m * starDiscrepancy P ≤ empiricalStepGramMatrix m P S S := fun S ↦ by
    have habs := abs_empiricalStepGramMatrix_diag_sub_one_le hN hP S
    linarith [(abs_le.mp habs).1]
  calc (d.choose m : ℝ) * (1 - (2 : ℝ) ^ m * starDiscrepancy P)
      = ∑ _ : CoordSubset d m, (1 - (2 : ℝ) ^ m * starDiscrepancy P) := by
        rw [Finset.sum_const, Finset.card_univ, card_coordSubset, nsmul_eq_mul]
    _ ≤ ∑ S : CoordSubset d m, empiricalStepGramMatrix m P S S :=
        Finset.sum_le_sum fun S _ ↦ hdiag S

/-- Unsimplified squared-Frobenius trace upper bound
$\mathrm{tr}(G^2) \le \binom{d}{m} (1 + 2^m D_N^*(P))^2 +
\binom{d}{m} (\binom{d}{m} - 1) 64^m D_N^*(P)^2$. -/
theorem trace_sq_empiricalStepGramMatrix_le_unsimplified {N d m : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d) :
    (empiricalStepGramMatrix m P * empiricalStepGramMatrix m P).trace ≤
      (d.choose m : ℝ) * (1 + (2 : ℝ) ^ m * starDiscrepancy P) ^ 2 +
        (d.choose m : ℝ) * ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * (starDiscrepancy P) ^ 2 := by
  classical
  set G := empiricalStepGramMatrix m P
  set D := starDiscrepancy P
  have hD_nn : 0 ≤ D := starDiscrepancy_nonneg P
  have hsymm : G.IsSymm := isSymm_empiricalStepGramMatrix m P
  have htr_eq : (G * G).trace = ∑ S : CoordSubset d m, ∑ T : CoordSubset d m, (G S T) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hTS : G T S = G S T := by
      have h := congr_fun (congr_fun hsymm S) T
      simpa [Matrix.transpose_apply] using h
    rw [hTS, sq]
  have hrow : ∀ S : CoordSubset d m,
      (∑ T : CoordSubset d m, (G S T) ^ 2) ≤
        (1 + (2 : ℝ) ^ m * D) ^ 2 + ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * D ^ 2 := by
    intro S
    have hM_pos : 1 ≤ d.choose m := by
      rw [← card_coordSubset]
      exact Fintype.card_pos_iff.mpr ⟨S⟩
    rw [← Finset.add_sum_erase Finset.univ (fun T ↦ (G S T) ^ 2) (Finset.mem_univ S)]
    have hdiag_sq : (G S S) ^ 2 ≤ (1 + (2 : ℝ) ^ m * D) ^ 2 := by
      have habs : |G S S - 1| ≤ (2 : ℝ) ^ m * D :=
        abs_empiricalStepGramMatrix_diag_sub_one_le hN hP S
      have h2nn : 0 ≤ (2 : ℝ) ^ m * D := by positivity
      have hbd : |G S S| ≤ 1 + (2 : ℝ) ^ m * D := by
        rw [abs_le] at habs ⊢
        exact ⟨by linarith, by linarith⟩
      exact sq_le_sq.mpr (hbd.trans_eq (abs_of_nonneg (by positivity)).symm)
    have hoff_sq : ∀ T ∈ (Finset.univ : Finset (CoordSubset d m)).erase S,
        (G S T) ^ 2 ≤ (64 : ℝ) ^ m * D ^ 2 := by
      intro T hT
      have hne : S ≠ T := (Finset.ne_of_mem_erase hT).symm
      have habs := abs_empiricalStepGramMatrix_offDiag_le hN hP hne
      have hsq : (G S T) ^ 2 ≤ ((8 : ℝ) ^ m * D) ^ 2 :=
        sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (by positivity)).symm)
      refine hsq.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have herase_sum : (∑ T ∈ (Finset.univ : Finset (CoordSubset d m)).erase S, (G S T) ^ 2) ≤
        ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * D ^ 2 := by
      calc (∑ T ∈ (Finset.univ : Finset (CoordSubset d m)).erase S, (G S T) ^ 2)
          ≤ ∑ _ ∈ (Finset.univ : Finset (CoordSubset d m)).erase S, ((64 : ℝ) ^ m * D ^ 2) :=
            Finset.sum_le_sum hoff_sq
        _ = ((Finset.univ : Finset (CoordSubset d m)).erase S).card * ((64 : ℝ) ^ m * D ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * D ^ 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ S), Finset.card_univ, card_coordSubset,
              Nat.cast_sub hM_pos, Nat.cast_one]
            ring
    linarith
  rw [htr_eq]
  calc (∑ S : CoordSubset d m, ∑ T : CoordSubset d m, (G S T) ^ 2)
      ≤ ∑ _ : CoordSubset d m,
          ((1 + (2 : ℝ) ^ m * D) ^ 2 + ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * D ^ 2) :=
        Finset.sum_le_sum fun S _ ↦ hrow S
    _ = (d.choose m : ℝ) * (1 + (2 : ℝ) ^ m * D) ^ 2 +
          (d.choose m : ℝ) * ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * D ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_coordSubset, nsmul_eq_mul]
        ring

/-- Unsimplified lower bound on $\mathrm{rank}(G)$ for $N \ge 1$, $m \le d$, $P \subset [0, 1)^d$,
and $2^m D_N^*(P) \le 1$. -/
theorem rank_empiricalStepGramMatrix_ge_unsimplified {N d m : ℕ} (hN : 1 ≤ N) (hmd : m ≤ d)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d)
    (hD : (2 : ℝ) ^ m * starDiscrepancy P ≤ 1) :
    ((d.choose m : ℝ) * (1 - (2 : ℝ) ^ m * starDiscrepancy P) ^ 2) /
      ((1 + (2 : ℝ) ^ m * starDiscrepancy P) ^ 2 +
        ((d.choose m : ℝ) - 1) * (64 : ℝ) ^ m * (starDiscrepancy P) ^ 2) ≤
      ((empiricalStepGramMatrix m P).rank : ℝ) := by
  set G := empiricalStepGramMatrix m P
  set M : ℝ := (d.choose m : ℝ)
  set D : ℝ := starDiscrepancy P
  have hM_pos_nat : 1 ≤ d.choose m := Nat.choose_pos hmd
  have hM_ge_one : 1 ≤ M := Nat.one_le_cast.mpr hM_pos_nat
  have hM_pos : 0 < M := by positivity
  have hD_nn : 0 ≤ D := starDiscrepancy_nonneg P
  have hsub_nn : 0 ≤ 1 - (2 : ℝ) ^ m * D := sub_nonneg.mpr hD
  set den : ℝ := (1 + (2 : ℝ) ^ m * D) ^ 2 + (M - 1) * (64 : ℝ) ^ m * D ^ 2
  have hden_pos : 0 < den := by
    have h1 : 1 ≤ (1 + (2 : ℝ) ^ m * D) ^ 2 := by
      nlinarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m) hD_nn]
    have h2 : 0 ≤ (M - 1) * (64 : ℝ) ^ m * D ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg D)
    dsimp only [den]
    linarith
  have htr_ge : M * (1 - (2 : ℝ) ^ m * D) ≤ G.trace := trace_empiricalStepGramMatrix_ge hN hP
  have htr_sq_ge : (M * (1 - (2 : ℝ) ^ m * D)) ^ 2 ≤ G.trace ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hM_pos.le hsub_nn) htr_ge 2
  have htr_G2_le : (G * G).trace ≤ M * den := by
    refine (trace_sq_empiricalStepGramMatrix_le_unsimplified hN hP).trans_eq ?_
    dsimp only [M, den]
    ring
  have hrank_mul : (M * (1 - (2 : ℝ) ^ m * D)) ^ 2 ≤ (G.rank : ℝ) * (M * den) := calc
    (M * (1 - (2 : ℝ) ^ m * D)) ^ 2 ≤ G.trace ^ 2 := htr_sq_ge
    _ ≤ (G.rank : ℝ) * (G * G).trace :=
      trace_sq_le_rank_mul_trace_mul_self G (posSemidef_empiricalStepGramMatrix m P)
    _ ≤ (G.rank : ℝ) * (M * den) :=
      mul_le_mul_of_nonneg_left htr_G2_le (Nat.cast_nonneg G.rank)
  rw [div_le_iff₀ hden_pos]
  have hcancel : M * ((M * (1 - (2 : ℝ) ^ m * D) ^ 2)) ≤ M * ((G.rank : ℝ) * den) := by
    calc M * (M * (1 - (2 : ℝ) ^ m * D) ^ 2)
        = (M * (1 - (2 : ℝ) ^ m * D)) ^ 2 := by ring
      _ ≤ (G.rank : ℝ) * (M * den) := hrank_mul
      _ = M * ((G.rank : ℝ) * den) := by ring
  exact le_of_mul_le_mul_left hcancel hM_pos

/-- Fixed-$(d, m)$ full-rank recovery: for every $m \le d$, there exists $\delta > 0$ such that
every nonempty configuration $P \subset [0, 1)^d$ with $D_N^*(P) < \delta$ has full empirical Gram
rank $\mathrm{rank}(G) = \binom{d}{m}$ and therefore satisfies $\binom{d}{m} \le N$. -/
theorem exists_delta_rank_empiricalStepGramMatrix_eq_choose {d m : ℕ} (hmd : m ≤ d) :
    ∃ δ > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {P : Fin N → Fin d → ℝ},
      (∀ n, P n ∈ unitCube d) → starDiscrepancy P < δ →
        (empiricalStepGramMatrix m P).rank = d.choose m ∧ d.choose m ≤ N := by
  set M : ℝ := (d.choose m : ℝ)
  have hM_ge_one : 1 ≤ M := Nat.one_le_cast.mpr (Nat.choose_pos hmd)
  set δ : ℝ := 1 / (6 * M ^ 2 * (64 : ℝ) ^ m)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {N} hN {P} hP hD_lt ↦ ?_⟩
  set D : ℝ := starDiscrepancy P
  have hD_nn : 0 ≤ D := starDiscrepancy_nonneg P
  have h64_ge_one : 1 ≤ (64 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h2_le_64 : (2 : ℝ) ^ m ≤ (64 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hkey : 6 * M ^ 2 * (64 : ℝ) ^ m * D < 1 := by
    have hpos : 0 < 6 * M ^ 2 * (64 : ℝ) ^ m := by positivity
    calc 6 * M ^ 2 * (64 : ℝ) ^ m * D
        < 6 * M ^ 2 * (64 : ℝ) ^ m * δ := mul_lt_mul_of_pos_left hD_lt hpos
      _ = 1 := by dsimp only [δ]; field_simp [hpos.ne']
  have h64D_lt : (64 : ℝ) ^ m * D < 1 / 6 := by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have h64D_nn : 0 ≤ (64 : ℝ) ^ m * D := by positivity
    nlinarith
  have h2D_nn : 0 ≤ (2 : ℝ) ^ m * D := by positivity
  have h2D_le_64D : (2 : ℝ) ^ m * D ≤ (64 : ℝ) ^ m * D :=
    mul_le_mul_of_nonneg_right h2_le_64 hD_nn
  have h2D_le_one : (2 : ℝ) ^ m * D ≤ 1 := by linarith
  have hD_lt_one : D ≤ 1 := by nlinarith
  have hD_sq_le : D ^ 2 ≤ D := by nlinarith
  have hrank_ge := rank_empiricalStepGramMatrix_ge_unsimplified hN hmd hP h2D_le_one
  set den : ℝ := (1 + (2 : ℝ) ^ m * D) ^ 2 + (M - 1) * (64 : ℝ) ^ m * D ^ 2
  have hden_pos : 0 < den := by
    have h1 : 1 ≤ (1 + (2 : ℝ) ^ m * D) ^ 2 := by nlinarith
    have h2 : 0 ≤ (M - 1) * (64 : ℝ) ^ m * D ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg D)
    dsimp only [den]; linarith
  have hnum_gt : (M - 1) * den < M * (1 - (2 : ℝ) ^ m * D) ^ 2 := by
    have h64D_nn : 0 ≤ (64 : ℝ) ^ m * D := by positivity
    have hnum_lo : M - 2 * M ^ 2 * (64 : ℝ) ^ m * D ≤ M * (1 - (2 : ℝ) ^ m * D) ^ 2 := by
      have hsq : 1 - 2 * ((2 : ℝ) ^ m * D) ≤ (1 - (2 : ℝ) ^ m * D) ^ 2 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ m * D)]
      have h1 : M * (1 - 2 * ((2 : ℝ) ^ m * D)) ≤ M * (1 - (2 : ℝ) ^ m * D) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h3 : M * ((64 : ℝ) ^ m * D) ≤ M ^ 2 * (64 : ℝ) ^ m * D := by
        calc M * ((64 : ℝ) ^ m * D) = 1 * (M * ((64 : ℝ) ^ m * D)) := (one_mul _).symm
          _ ≤ M * (M * ((64 : ℝ) ^ m * D)) := mul_le_mul_of_nonneg_right hM_ge_one (by positivity)
          _ = M ^ 2 * (64 : ℝ) ^ m * D := by ring
      nlinarith
    have hden_hi : den ≤ 1 + 4 * M * (64 : ℝ) ^ m * D := by
      have hsq1 : (1 + (2 : ℝ) ^ m * D) ^ 2 ≤ 1 + 3 * ((64 : ℝ) ^ m * D) := by
        nlinarith [mul_nonneg h2D_nn (sub_nonneg.mpr h2D_le_one)]
      have hterm2 : (M - 1) * (64 : ℝ) ^ m * D ^ 2 ≤ M * (64 : ℝ) ^ m * D := by
        have ha : (M - 1) * (64 : ℝ) ^ m * D ^ 2 ≤ (M - 1) * (64 : ℝ) ^ m * D :=
          mul_le_mul_of_nonneg_left hD_sq_le
            (mul_nonneg (by linarith) (by positivity))
        have hb : (M - 1) * (64 : ℝ) ^ m * D ≤ M * (64 : ℝ) ^ m * D := by nlinarith
        exact ha.trans hb
      dsimp only [den]
      nlinarith
    have hprod_hi : (M - 1) * den ≤ M - 1 + 4 * M ^ 2 * (64 : ℝ) ^ m * D := by
      have h1 : (M - 1) * den ≤ (M - 1) * (1 + 4 * M * (64 : ℝ) ^ m * D) :=
        mul_le_mul_of_nonneg_left hden_hi (by linarith)
      have h2 : (M - 1) * (4 * M * (64 : ℝ) ^ m * D) ≤ 4 * M ^ 2 * (64 : ℝ) ^ m * D := by
        have hM64_nn : 0 ≤ M * ((64 : ℝ) ^ m * D) := by positivity
        nlinarith
      linarith
    linarith
  have hgt_sub : M - 1 < ((empiricalStepGramMatrix m P).rank : ℝ) :=
    ((lt_div_iff₀ hden_pos).mpr hnum_gt).trans_le hrank_ge
  have hrank_lt_succ : d.choose m < (empiricalStepGramMatrix m P).rank + 1 := by
    have hr : (d.choose m : ℝ) < ((empiricalStepGramMatrix m P).rank + 1 : ℕ) := by
      push_cast; linarith
    exact_mod_cast hr
  have hrank_ge_nat : d.choose m ≤ (empiricalStepGramMatrix m P).rank := by omega
  have hrank_le_nat : (empiricalStepGramMatrix m P).rank ≤ d.choose m :=
    (Matrix.rank_le_card_width _).trans_eq (card_coordSubset d m)
  have hrank_eq : (empiricalStepGramMatrix m P).rank = d.choose m :=
    le_antisymm hrank_le_nat hrank_ge_nat
  exact ⟨hrank_eq, hrank_eq ▸ rank_empiricalStepGramMatrix_le m P⟩

end UnsimplifiedGramBounds

/-! ### 4. Gram-Matrix Cardinality Lower Bounds -/

section GramCardinalityBounds

private lemma two_pow_mul_rpow_neg_sub_one (m : ℕ) :
    (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) - 1) = 1 / 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, show (m : ℝ) + (-(m : ℝ) - 1) = -1 by ring]
  norm_num

private lemma simplified_le_unsimplified_gram_ratio {M t : ℝ} {m : ℕ}
    (hM : 1 ≤ M) (ht0 : 0 ≤ t) (ht : (2 : ℝ) ^ m * t ≤ 1 / 2) :
    M / (9 + 4 * M * (64 : ℝ) ^ m * t ^ 2) ≤
      (M * (1 - (2 : ℝ) ^ m * t) ^ 2) /
        ((1 + (2 : ℝ) ^ m * t) ^ 2 + (M - 1) * (64 : ℝ) ^ m * t ^ 2) := by
  have hM_nn : 0 ≤ M := by linarith
  have h64_nn : 0 ≤ (64 : ℝ) ^ m * t ^ 2 := by positivity
  have hden1_pos : 0 < 9 + 4 * M * (64 : ℝ) ^ m * t ^ 2 := by nlinarith
  have h2t_nn : 0 ≤ (2 : ℝ) ^ m * t := mul_nonneg (by positivity) ht0
  have hden2_pos : 0 < (1 + (2 : ℝ) ^ m * t) ^ 2 + (M - 1) * (64 : ℝ) ^ m * t ^ 2 := by
    have h1 : 1 ≤ (1 + (2 : ℝ) ^ m * t) ^ 2 := by nlinarith
    have h2 : 0 ≤ (M - 1) * ((64 : ℝ) ^ m * t ^ 2) := mul_nonneg (by linarith) h64_nn
    linarith
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  have hnum : (1 / 4 : ℝ) ≤ (1 - (2 : ℝ) ^ m * t) ^ 2 := by nlinarith
  have hden : (1 + (2 : ℝ) ^ m * t) ^ 2 + (M - 1) * (64 : ℝ) ^ m * t ^ 2 ≤
      (9 + 4 * M * (64 : ℝ) ^ m * t ^ 2) / 4 := by
    have hsq : (1 + (2 : ℝ) ^ m * t) ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith
  calc M * ((1 + (2 : ℝ) ^ m * t) ^ 2 + (M - 1) * (64 : ℝ) ^ m * t ^ 2)
      ≤ M * ((9 + 4 * M * (64 : ℝ) ^ m * t ^ 2) / 4) := mul_le_mul_of_nonneg_left hden hM_nn
    _ = (M * (1 / 4 : ℝ)) * (9 + 4 * M * (64 : ℝ) ^ m * t ^ 2) := by ring
    _ ≤ (M * (1 - (2 : ℝ) ^ m * t) ^ 2) * (9 + 4 * M * (64 : ℝ) ^ m * t ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hM_nn) hden1_pos.le

/-- Gram-matrix cardinality lower bound for a point configuration $P \subset [0, 1)^d$: if
$1 \le N$, $m \le d$, and $D_N^*(P) \le 2^{-m - 1}$, then
$\binom{d}{m} / (9 + 4 \binom{d}{m} 64^m D_N^*(P)^2) \le N$. -/
theorem gram_matrix_card_lower_bound {N d m : ℕ} (hN : 1 ≤ N) (hmd : m ≤ d)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d)
    (hD : starDiscrepancy P ≤ (2 : ℝ) ^ (-(m : ℝ) - 1)) :
    (d.choose m : ℝ) / (9 + 4 * (d.choose m : ℝ) * (64 : ℝ) ^ m * (starDiscrepancy P) ^ 2) ≤
      (N : ℝ) := by
  have hM : 1 ≤ (d.choose m : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos hmd)
  have h2D : (2 : ℝ) ^ m * starDiscrepancy P ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (two_pow_mul_rpow_neg_sub_one m)
  refine (simplified_le_unsimplified_gram_ratio hM (starDiscrepancy_nonneg P) h2D).trans ?_
  refine (rank_empiricalStepGramMatrix_ge_unsimplified hN hmd hP (by linarith)).trans ?_
  exact_mod_cast rank_empiricalStepGramMatrix_le m P

/-- Minimal-discrepancy Gram-matrix cardinality lower bound: if $1 \le N$, $m \le d$,
$\varepsilon \le 2^{-m - 1}$, and $d^*_\infty(N, d) \le \varepsilon$, then
$\binom{d}{m} / (9 + 4 \binom{d}{m} 64^m \varepsilon^2) \le N$. -/
theorem gram_matrix_card_lower_bound_of_minStarDiscrepancy_le {N d m : ℕ} (hN : 1 ≤ N)
    (hmd : m ≤ d) {ε : ℝ} (hε : ε ≤ (2 : ℝ) ^ (-(m : ℝ) - 1))
    (hmin : minStarDiscrepancy N d ≤ ε) :
    (d.choose m : ℝ) / (9 + 4 * (d.choose m : ℝ) * (64 : ℝ) ^ m * ε ^ 2) ≤ (N : ℝ) := by
  set M : ℝ := (d.choose m : ℝ)
  have hM : 1 ≤ M := Nat.one_le_cast.mpr (Nat.choose_pos hmd)
  have hε_nn : 0 ≤ ε := (minStarDiscrepancy_nonneg N d).trans hmin
  have h2ε : (2 : ℝ) ^ m * ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq (two_pow_mul_rpow_neg_sub_one m)
  let g : ℝ → ℝ := fun t ↦
    (M * (1 - (2 : ℝ) ^ m * t) ^ 2) /
      ((1 + (2 : ℝ) ^ m * t) ^ 2 + (M - 1) * (64 : ℝ) ^ m * t ^ 2)
  refine (simplified_le_unsimplified_gram_ratio hM hε_nn h2ε).trans ?_
  change g ε ≤ (N : ℝ)
  have hden_ε_ne : (1 + (2 : ℝ) ^ m * ε) ^ 2 + (M - 1) * (64 : ℝ) ^ m * ε ^ 2 ≠ 0 := by
    have h1 : 1 ≤ (1 + (2 : ℝ) ^ m * ε) ^ 2 := by
      nlinarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m) hε_nn]
    have h2 : 0 ≤ (M - 1) * (64 : ℝ) ^ m * ε ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg ε)
    linarith
  have hg_cont : ContinuousAt g ε := by
    dsimp only [g]
    refine ContinuousAt.div ?_ ?_ hden_ε_ne <;> fun_prop
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont η hη
  set δ : ℝ := min (r / 2) ((2 : ℝ) ^ (-(m : ℝ) - 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (Real.rpow_pos_of_pos two_pos _)
  have hδ_le_2m : δ ≤ (2 : ℝ) ^ (-(m : ℝ) - 1) := min_le_right _ _
  have hdist : dist (ε + δ) ε < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    linarith [min_le_left (r / 2) ((2 : ℝ) ^ (-(m : ℝ) - 1))]
  have hg_close : g ε < g (ε + δ) + η := by
    have hd := hr hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hmin_lt : minStarDiscrepancy N d < ε + δ := by linarith
  obtain ⟨P, hP, hP_lt⟩ := exists_unitCube_starDiscrepancy_lt_of_minStarDiscrepancy_lt hmin_lt
  set D : ℝ := starDiscrepancy P
  have hD_nn : 0 ≤ D := starDiscrepancy_nonneg P
  have h2_εδ : (2 : ℝ) ^ m * (ε + δ) ≤ 1 := by
    have h2δ : (2 : ℝ) ^ m * δ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hδ_le_2m (by positivity)).trans_eq (two_pow_mul_rpow_neg_sub_one m)
    linarith
  have h2D : (2 : ℝ) ^ m * D ≤ 1 := by
    have hle : (2 : ℝ) ^ m * D ≤ (2 : ℝ) ^ m * (ε + δ) :=
      mul_le_mul_of_nonneg_left hP_lt.le (by positivity)
    linarith
  have hg_mono : g (ε + δ) ≤ g D := by
    dsimp only [g]
    have hnum_le : M * (1 - (2 : ℝ) ^ m * (ε + δ)) ^ 2 ≤ M * (1 - (2 : ℝ) ^ m * D) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hsub1 : 0 ≤ 1 - (2 : ℝ) ^ m * (ε + δ) := by linarith
      have hsub2 : 1 - (2 : ℝ) ^ m * (ε + δ) ≤ 1 - (2 : ℝ) ^ m * D := by
        have hmul := mul_le_mul_of_nonneg_left hP_lt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        linarith
      exact pow_le_pow_left₀ hsub1 hsub2 2
    have hden_D_pos : 0 < (1 + (2 : ℝ) ^ m * D) ^ 2 + (M - 1) * (64 : ℝ) ^ m * D ^ 2 := by
      have h1 : 1 ≤ (1 + (2 : ℝ) ^ m * D) ^ 2 := by
        nlinarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m) hD_nn]
      have h2 : 0 ≤ (M - 1) * (64 : ℝ) ^ m * D ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg D)
      linarith
    have hden_le : (1 + (2 : ℝ) ^ m * D) ^ 2 + (M - 1) * (64 : ℝ) ^ m * D ^ 2 ≤
        (1 + (2 : ℝ) ^ m * (ε + δ)) ^ 2 + (M - 1) * (64 : ℝ) ^ m * (ε + δ) ^ 2 := by
      have h1 : (1 + (2 : ℝ) ^ m * D) ^ 2 ≤ (1 + (2 : ℝ) ^ m * (ε + δ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        linarith [mul_le_mul_of_nonneg_left hP_lt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
      have h2 : (M - 1) * (64 : ℝ) ^ m * D ^ 2 ≤ (M - 1) * (64 : ℝ) ^ m * (ε + δ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_nn hP_lt.le 2)
          (mul_nonneg (by linarith) (by positivity))
      linarith
    exact (div_le_div_of_nonneg_left (by positivity) hden_D_pos hden_le).trans
      (div_le_div_of_nonneg_right hnum_le hden_D_pos.le)
  have hgD_le_N : g D ≤ (N : ℝ) := by
    refine (rank_empiricalStepGramMatrix_ge_unsimplified hN hmd hP h2D).trans ?_
    exact_mod_cast rank_empiricalStepGramMatrix_le m P
  linarith

end GramCardinalityBounds

/-! ### 5. Polynomial-Strip Inverse Star Discrepancy Lower Bound and Non-Vacuity Witness -/

section PolynomialStripLowerBound

private lemma pow_le_choose_mul_pow : ∀ {m d : ℕ}, m ≤ d → d ^ m ≤ d.choose m * m ^ m
  | 0, d, _ => by simp
  | k + 1, 0, h => absurd h (Nat.not_succ_le_zero k)
  | 1, n + 1, _ => by simp
  | k + 2, n + 1, h => by
    have hkn : k + 1 ≤ n := Nat.le_of_succ_le_succ h
    have ih := pow_le_choose_mul_pow hkn
    have hpos : 0 < (k + 1) ^ (k + 1) := Nat.pow_pos (Nat.succ_pos k)
    have hcross : (n + 1) * (k + 1) ≤ n * (k + 2) := by
      calc (n + 1) * (k + 1) = n * k + n + (k + 1) := by ring
        _ ≤ n * k + n + n := Nat.add_le_add_left hkn _
        _ = n * (k + 2) := by ring
    have hpow_cross : ((n + 1) * (k + 1)) ^ (k + 1) ≤ (n * (k + 2)) ^ (k + 1) :=
      Nat.pow_le_pow_left hcross (k + 1)
    have hmul : (k + 1) ^ (k + 1) * (n + 1) ^ (k + 2) ≤
        (k + 1) ^ (k + 1) * ((n + 1).choose (k + 2) * (k + 2) ^ (k + 2)) := by
      calc (k + 1) ^ (k + 1) * (n + 1) ^ (k + 2)
          = (n + 1) * ((n + 1) * (k + 1)) ^ (k + 1) := by
            rw [pow_succ (n + 1) (k + 1), Nat.mul_pow]; ring
        _ ≤ (n + 1) * (n * (k + 2)) ^ (k + 1) := Nat.mul_le_mul_left (n + 1) hpow_cross
        _ = (n + 1) * n ^ (k + 1) * (k + 2) ^ (k + 1) := by rw [Nat.mul_pow]; ring
        _ ≤ (n + 1) * (n.choose (k + 1) * (k + 1) ^ (k + 1)) * (k + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (n + 1) ih)
        _ = (k + 1) ^ (k + 1) * (((n + 1) * n.choose (k + 1)) * (k + 2) ^ (k + 1)) := by ring
        _ = (k + 1) ^ (k + 1) * ((n + 1).choose (k + 2) * (k + 2) ^ (k + 2)) := by
            rw [Nat.add_one_mul_choose_eq n (k + 1), pow_succ (k + 2) (k + 1)]
            ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma div_pow_le_choose {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    ((d : ℝ) / (m : ℝ)) ^ m ≤ (d.choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_pow, div_le_iff₀ (pow_pos hm_pos m)]
  exact_mod_cast pow_le_choose_mul_pow hmd

/-- Auxiliary constant $C_m = \frac{m}{64} (9 / 4)^{1 / m}$ in the polynomial-strip inverse star
discrepancy lower bound. -/
noncomputable def polyStripConst (m : ℕ) : ℝ :=
  ((m : ℝ) / 64) * (9 / 4 : ℝ) ^ (1 / (m : ℝ))

/-- Definitional equality for `polyStripConst`. -/
theorem polyStripConst_def (m : ℕ) :
    polyStripConst m = ((m : ℝ) / 64) * (9 / 4 : ℝ) ^ (1 / (m : ℝ)) := rfl

/-- Positivity of `polyStripConst m` for $m \ge 1$. -/
theorem polyStripConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < polyStripConst m := by
  rw [polyStripConst_def]
  exact mul_pos (div_pos (Nat.cast_pos.mpr hm) (by norm_num))
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- Exact $m$-th power identity $(C_m / m)^m = (9 / 4) / 64^m$ for $m \ge 1$. -/
theorem div_pow_polyStripConst {m : ℕ} (hm : 1 ≤ m) :
    (polyStripConst m / (m : ℝ)) ^ m = (9 / 4 : ℝ) / (64 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : polyStripConst m / (m : ℝ) = ((9 / 4 : ℝ) ^ (1 / (m : ℝ))) / 64 := by
    rw [polyStripConst_def]
    field_simp [hm_pos.ne']
  rw [hdiv, div_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hm_pos.ne',
    Real.rpow_one]

/-- Accuracy threshold
$\varepsilon_{\alpha, A, m} = \min\{2^{-m-1},\, (A / C_m)^{1 / (\alpha - 2 / m)},\,
(A / m)^{1 / \alpha}\}$ for the polynomial-strip lower bound. -/
noncomputable def polyStripThreshold (α A : ℝ) (m : ℕ) : ℝ :=
  min ((2 : ℝ) ^ (-(m : ℝ) - 1))
    (min ((A / polyStripConst m) ^ (1 / (α - 2 / (m : ℝ))))
      ((A / (m : ℝ)) ^ (1 / α)))

/-- Definitional equality for `polyStripThreshold`. -/
theorem polyStripThreshold_def (α A : ℝ) (m : ℕ) :
    polyStripThreshold α A m =
      min ((2 : ℝ) ^ (-(m : ℝ) - 1))
        (min ((A / polyStripConst m) ^ (1 / (α - 2 / (m : ℝ))))
          ((A / (m : ℝ)) ^ (1 / α))) := rfl

/-- Positivity of `polyStripThreshold α A m` whenever $\alpha > 0$, $A > 0$, and
$m > 2 / \alpha$. -/
theorem polyStripThreshold_pos {α A : ℝ} {m : ℕ}
    (hα : 0 < α) (hA : 0 < A) (hm : 2 / α < (m : ℝ)) :
    0 < polyStripThreshold α A m := by
  have hm_pos : 0 < (m : ℝ) := (div_pos two_pos hα).trans hm
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  rw [polyStripThreshold_def]
  exact lt_min (Real.rpow_pos_of_pos two_pos _)
    (lt_min (Real.rpow_pos_of_pos (div_pos hA (polyStripConst_pos hm1)) _)
      (Real.rpow_pos_of_pos (div_pos hA hm_pos) _))

private lemma le_dim_of_le_polyStripThreshold {d m : ℕ} {α A ε : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hm : 2 / α < (m : ℝ))
    (hε0 : 0 < ε) (hε : ε ≤ polyStripThreshold α A m)
    (hd_lo : A * ε ^ (-α) ≤ (d : ℝ)) : 1 ≤ m ∧ m ≤ d := by
  have hm_pos : 0 < (m : ℝ) := (div_pos two_pos hα).trans hm
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hε_m : ε ≤ (A / (m : ℝ)) ^ (1 / α) :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_pow : ε ^ α ≤ A / (m : ℝ) := by
    calc ε ^ α ≤ ((A / (m : ℝ)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hε0.le hε_m hα.le
      _ = A / (m : ℝ) := by
        rw [← Real.rpow_mul (div_nonneg hA.le hm_pos.le), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hm_le_A : (m : ℝ) ≤ A * ε ^ (-α) := by
    have hmul : (m : ℝ) * ε ^ α ≤ A := by
      rw [mul_comm]
      exact (le_div_iff₀ hm_pos).mp hε_pow
    calc (m : ℝ) = (m : ℝ) * (ε ^ α * ε ^ (-α)) := by
          rw [← Real.rpow_add hε0, add_neg_cancel, Real.rpow_zero, mul_one]
      _ = ((m : ℝ) * ε ^ α) * ε ^ (-α) := by ring
      _ ≤ A * ε ^ (-α) := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hε0.le _)
  exact ⟨hm1, Nat.cast_le.mp (hm_le_A.trans hd_lo)⟩

/-- Binomial lower bound $\frac{9}{4 \cdot 64^m \varepsilon^2} \le \binom{d}{m}$ in the polynomial
strip $d \ge A \varepsilon^{-\alpha}$ for $0 < \varepsilon \le \varepsilon_{\alpha, A, m}$. -/
theorem choose_polyStrip_lower_bound {d m : ℕ} {α A ε : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hm : 2 / α < (m : ℝ))
    (hε0 : 0 < ε) (hε : ε ≤ polyStripThreshold α A m)
    (hd_lo : A * ε ^ (-α) ≤ (d : ℝ)) :
    (9 / 4 : ℝ) / ((64 : ℝ) ^ m * ε ^ 2) ≤ (d.choose m : ℝ) := by
  obtain ⟨hm1, hmd⟩ := le_dim_of_le_polyStripThreshold hα hA hm hε0 hε hd_lo
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hCm_pos : 0 < polyStripConst m := polyStripConst_pos hm1
  have hβ_pos : 0 < α - 2 / (m : ℝ) := by
    have h2 : 2 < α * (m : ℝ) := by
      have := (div_lt_iff₀ hα).mp hm
      linarith
    have hdiv : 2 / (m : ℝ) < α := (div_lt_iff₀ hm_pos).mpr h2
    linarith
  have hε_Cm : ε ≤ (A / polyStripConst m) ^ (1 / (α - 2 / (m : ℝ))) :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_β : ε ^ (α - 2 / (m : ℝ)) ≤ A / polyStripConst m := by
    calc ε ^ (α - 2 / (m : ℝ))
        ≤ ((A / polyStripConst m) ^ (1 / (α - 2 / (m : ℝ)))) ^ (α - 2 / (m : ℝ)) :=
          Real.rpow_le_rpow hε0.le hε_Cm hβ_pos.le
      _ = A / polyStripConst m := by
          rw [← Real.rpow_mul (div_nonneg hA.le hCm_pos.le), one_div_mul_cancel hβ_pos.ne',
            Real.rpow_one]
  have hd_ge_Cm : polyStripConst m * ε ^ (-(2 / (m : ℝ))) ≤ (d : ℝ) := by
    have hmul : polyStripConst m * ε ^ (α - 2 / (m : ℝ)) ≤ A := by
      rw [mul_comm]
      exact (le_div_iff₀ hCm_pos).mp hε_β
    have hstep : polyStripConst m * ε ^ (-(2 / (m : ℝ))) ≤ A * ε ^ (-α) := by
      calc polyStripConst m * ε ^ (-(2 / (m : ℝ)))
          = (polyStripConst m * ε ^ (α - 2 / (m : ℝ))) * ε ^ (-α) := by
            rw [mul_assoc, ← Real.rpow_add hε0]
            congr 2; ring
        _ ≤ A * ε ^ (-α) := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hε0.le _)
    exact hstep.trans hd_lo
  have hdiv_le : (polyStripConst m / (m : ℝ)) * ε ^ (-(2 / (m : ℝ))) ≤ (d : ℝ) / (m : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hd_ge_Cm hm_pos.le
  have hpow_le : ((polyStripConst m / (m : ℝ)) * ε ^ (-(2 / (m : ℝ)))) ^ m ≤
      ((d : ℝ) / (m : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) hdiv_le m
  have hlhs : ((polyStripConst m / (m : ℝ)) * ε ^ (-(2 / (m : ℝ)))) ^ m =
      (9 / 4 : ℝ) / ((64 : ℝ) ^ m * ε ^ 2) := by
    have hrpow_m : (ε ^ (-(2 / (m : ℝ)))) ^ m = (ε ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le,
        show -(2 / (m : ℝ)) * (m : ℝ) = -(2 : ℝ) by field_simp [hm_pos.ne'],
        Real.rpow_neg hε0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, div_pow_polyStripConst hm1, hrpow_m]
    field_simp [hε0.ne']
  exact (hlhs ▸ hpow_le).trans (div_pow_le_choose hm1 hmd)

/-- Polynomial-strip lower bound on the inverse star discrepancy: for $\alpha > 0$,
$0 < A \le B$, any integer $m > 2 / \alpha$, any $0 < \varepsilon \le \varepsilon_{\alpha, A, m}$,
and any dimension $d$ satisfying $A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$,
one has $\frac{1}{8 B \cdot 64^m} d \varepsilon^{-(2 - \alpha)} \le n^*_\infty(\varepsilon, d)$. -/
theorem invStarDiscrepancy_polyStrip_lower_bound {d m : ℕ} {α A B ε : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hAB : A ≤ B) (hm : 2 / α < (m : ℝ))
    (hε0 : 0 < ε) (hε : ε ≤ polyStripThreshold α A m)
    (hd_lo : A * ε ^ (-α) ≤ (d : ℝ)) (hd_hi : (d : ℝ) ≤ B * ε ^ (-α)) :
    (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α)) ≤
      ((invStarDiscrepancy ε d).toNat : ℝ) := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  obtain ⟨hN_pos, hmin_le⟩ :=
    exists_minStarDiscrepancy_le_of_ne_top (invStarDiscrepancy_ne_top_of_pos d hε0)
  set N : ℕ := (invStarDiscrepancy ε d).toNat
  obtain ⟨_, hmd⟩ := le_dim_of_le_polyStripThreshold hα hA hm hε0 hε hd_lo
  have hε_2m : ε ≤ (2 : ℝ) ^ (-(m : ℝ) - 1) := hε.trans (min_le_left _ _)
  have hgram := gram_matrix_card_lower_bound_of_minStarDiscrepancy_le hN_pos hmd hε_2m hmin_le
  have hchoose := choose_polyStrip_lower_bound hα hA hm hε0 hε hd_lo
  set M : ℝ := (d.choose m : ℝ)
  set t : ℝ := M * (64 : ℝ) ^ m * ε ^ 2
  have ht_ge : 9 / 4 ≤ t := by
    have hpos : 0 < (64 : ℝ) ^ m * ε ^ 2 := by positivity
    have hmul := (div_le_iff₀ hpos).mp hchoose
    dsimp only [t]; linarith
  have hinv_sq_le : 1 / (8 * (64 : ℝ) ^ m * ε ^ 2) ≤ (N : ℝ) := by
    refine (?_ : 1 / (8 * (64 : ℝ) ^ m * ε ^ 2) ≤
      M / (9 + 4 * M * (64 : ℝ) ^ m * ε ^ 2)).trans hgram
    have hden1 : 0 < 8 * (64 : ℝ) ^ m * ε ^ 2 := by positivity
    have hden2 : 0 < 9 + 4 * M * (64 : ℝ) ^ m * ε ^ 2 := by
      have : 0 ≤ t := by linarith
      dsimp only [t] at this; linarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hlin : 9 + 4 * t ≤ 8 * t := by linarith
    calc 1 * (9 + 4 * M * (64 : ℝ) ^ m * ε ^ 2) = 9 + 4 * t := by dsimp only [t]; ring
      _ ≤ 8 * t := hlin
      _ = M * (8 * (64 : ℝ) ^ m * ε ^ 2) := by dsimp only [t]; ring
  have hstrip_le : (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α)) ≤
      1 / (8 * (64 : ℝ) ^ m * ε ^ 2) := by
    calc (1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α))
        ≤ (1 / (8 * B * (64 : ℝ) ^ m)) * (B * ε ^ (-α)) * ε ^ (-(2 - α)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_hi (by positivity))
            (Real.rpow_nonneg hε0.le _)
      _ = (1 / (8 * (64 : ℝ) ^ m)) * (ε ^ (-α) * ε ^ (-(2 - α))) := by
          field_simp [hB.ne']
      _ = (1 / (8 * (64 : ℝ) ^ m)) * ε ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hε0, show -α + -(2 - α) = -(2 : ℝ) by ring]
      _ = 1 / (8 * (64 : ℝ) ^ m * ε ^ 2) := by
          rw [Real.rpow_neg hε0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hε0.ne']
  exact hstrip_le.trans hinv_sq_le

/-- `ℕ∞`-valued ceiling form of the polynomial-strip lower bound on `invStarDiscrepancy`. -/
theorem invStarDiscrepancy_polyStrip_ceil_lower_bound {d m : ℕ} {α A B ε : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hAB : A ≤ B) (hm : 2 / α < (m : ℝ))
    (hε0 : 0 < ε) (hε : ε ≤ polyStripThreshold α A m)
    (hd_lo : A * ε ^ (-α) ≤ (d : ℝ)) (hd_hi : (d : ℝ) ≤ B * ε ^ (-α)) :
    (⌈(1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α))⌉₊ : ℕ∞) ≤
      invStarDiscrepancy ε d := by
  have hceil : ⌈(1 / (8 * B * (64 : ℝ) ^ m)) * (d : ℝ) * ε ^ (-(2 - α))⌉₊ ≤
      (invStarDiscrepancy ε d).toNat :=
    Nat.ceil_le.mpr (invStarDiscrepancy_polyStrip_lower_bound hα hA hAB hm hε0 hε hd_lo hd_hi)
  rw [← ENat.natCast_toNat (invStarDiscrepancy_ne_top_of_pos d hε0)]
  exact Nat.cast_le.mpr hceil

/-- Existential polynomial-strip lower bound: for every $\alpha > 0$ and $0 < A \le B$, there exist
constants $c > 0$ and $\varepsilon_0 > 0$ such that
$c d \varepsilon^{-(2 - \alpha)} \le n^*_\infty(\varepsilon, d)$ whenever $0 < \varepsilon \le
\varepsilon_0$ and $A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$. -/
theorem exists_invStarDiscrepancy_polyStrip_lower_bound {α A B : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hAB : A ≤ B) :
    ∃ c > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ d : ℕ,
      A * ε ^ (-α) ≤ (d : ℝ) → (d : ℝ) ≤ B * ε ^ (-α) →
        c * (d : ℝ) * ε ^ (-(2 - α)) ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  let m : ℕ := ⌊2 / α⌋₊ + 1
  have hm : 2 / α < (m : ℝ) := by
    dsimp only [m]
    exact_mod_cast Nat.lt_floor_add_one (2 / α)
  refine ⟨1 / (8 * B * (64 : ℝ) ^ m), by positivity,
    polyStripThreshold α A m, polyStripThreshold_pos hα hA hm,
    fun ε hε0 hε d hd_lo hd_hi ↦
      invStarDiscrepancy_polyStrip_lower_bound hα hA hAB hm hε0 hε hd_lo hd_hi⟩

/-- Concrete intended-domain non-vacuity witness at $(\alpha, A, B, m) = (1 / 2, 1, 2, 5)$: there
exist $\varepsilon > 0$ and $d \ge 5$ satisfying all polynomial-strip hypotheses simultaneously
together with the quantitative lower bound on `invStarDiscrepancy ε d`. -/
theorem exists_concrete_polyStrip_witness :
    ∃ ε : ℝ, ∃ d : ℕ, 5 ≤ d ∧ 0 < ε ∧ ε ≤ polyStripThreshold (1 / 2) 1 5 ∧
      1 * ε ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * ε ^ (-(1 / 2 : ℝ)) ∧
      (1 / (8 * 2 * (64 : ℝ) ^ 5)) * (d : ℝ) * ε ^ (-(2 - (1 / 2 : ℝ))) ≤
        ((invStarDiscrepancy ε d).toNat : ℝ) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hA : (0 : ℝ) < 1 := one_pos
  have hAB : (1 : ℝ) ≤ 2 := by norm_num
  have hm : 2 / (1 / 2 : ℝ) < ((5 : ℕ) : ℝ) := by norm_num
  set ε : ℝ := polyStripThreshold (1 / 2) 1 5
  have hε0 : 0 < ε := polyStripThreshold_pos hα hA hm
  set x : ℝ := ε ^ (-(1 / 2 : ℝ))
  set d : ℕ := ⌈x⌉₊
  have hx_le_d : x ≤ (d : ℝ) := Nat.le_ceil x
  have hd_lo : 1 * ε ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) := by simpa [x] using hx_le_d
  obtain ⟨_, h5d⟩ := le_dim_of_le_polyStripThreshold hα hA hm hε0 le_rfl hd_lo
  have hx_ge_5 : 5 ≤ x := by
    have hε_5 : ε ≤ (1 / ((5 : ℕ) : ℝ)) ^ (1 / (1 / 2 : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpow : ε ^ (1 / 2 : ℝ) ≤ 1 / 5 := by
      calc ε ^ (1 / 2 : ℝ)
          ≤ ((1 / ((5 : ℕ) : ℝ)) ^ (1 / (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hε0.le hε_5 (by norm_num)
        _ = 1 / 5 := by
            rw [← Real.rpow_mul (by norm_num)]
            norm_num
    have hpos : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε0 _
    have h5 : 5 ≤ (ε ^ (1 / 2 : ℝ))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith
    rwa [← Real.rpow_neg hε0.le] at h5
  have hd_hi : (d : ℝ) ≤ 2 * ε ^ (-(1 / 2 : ℝ)) := by
    have hlt : (d : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    change (d : ℝ) ≤ 2 * x
    linarith
  refine ⟨ε, d, h5d, hε0, le_rfl, hd_lo, hd_hi,
    invStarDiscrepancy_polyStrip_lower_bound hα hA hAB hm hε0 le_rfl hd_lo hd_hi⟩

end PolynomialStripLowerBound

end Papers.arxiv_2607_23571
