module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Goldar, Zhen Qin, Zhihui Zhu,
   Zhe-Xuan Gong, Michael B. Wakin, "An Exponential Advantage for Adaptive Tomography of
   Structured States under Pauli Basis Measurements", arXiv:2604.26043,
   https://arxiv.org/abs/2604.26043. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26043.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix/Tree Family Physicality, Geometry, and Expectation Pattern (`arXiv:2604.26043`, Section 3)

This module proves the structural properties of the prefix/tree family
$\mathcal{F}_n(\alpha, \beta)$ from Section 3 (`sec:prefix_family`) of `arXiv:2604.26043`:

## Main results

* `lem_prefix_family_physicality` (Lemma 1, `lem:prefix_family_physicality`):
  if $|\alpha| + \sum_{k=1}^{n-1} |\beta_k| \le 1$, then every $\rho_{b^\star}$ is a valid density
  matrix.
* `lem_prefix_family_trace_geometry` (Lemma 2, `lem:prefix_family_trace_geometry`):
  exact difference formula, upper bound, and lower bound on the trace distance between $\rho_b$
  and $\rho_{\widetilde b}$ whose first mismatch occurs at coordinate $r$.
* `expect_prefixStat_eq_trace` (Section 3.2, `eq:Skb`): the Born-rule expectation of the prefix
  statistic $S_{k, b}(O)$ equals $\mathrm{Re}\,\mathrm{Tr}(P_b^{(k)} \rho)$.
* `lem_prefix_selective_expectation` (Lemma 3, `lem:prefix_selective_expectation`):
  the prefix-selective expectation pattern of $\mathrm{Tr}(P_b^{(k)} \rho_{b^\star})$.
* `abs_alpha_le_one_of_physical`, `abs_beta_le_one_of_physical`: physicality automatically implies
  $|\alpha| \le 1$ and $|\beta_k| \le 1$.
* `traceDistance_prefixState_maxMixed_bounds`: trace-distance bounds between $\rho_b$ and the
  maximally mixed state $\frac{1}{2^n} I$.
-/

public section

namespace Papers.arxiv_2604_26043

open Matrix Finset Cslib.Quantum
open scoped BigOperators MatrixOrder ComplexOrder

/-! ### Simultaneous unitary diagonalization of prefix Pauli operators -/

/-- Product unitary $U_b = \bigotimes_{i=1}^n U_{b_i}$ simultaneously diagonalizing all prefix
Pauli operators $P_b^{(k)}$ for a fixed basis string `b`. -/
noncomputable def diagUnitary {n : ℕ} (b : BasisString n) : QubitMatrix n :=
  tensorProd (fun i => pauliDiagUnitary (b i))

/-- `diagUnitary b` is unitary. -/
theorem diagUnitary_mem_unitaryGroup {n : ℕ} (b : BasisString n) :
    diagUnitary b ∈ unitaryGroup (Outcome n) ℂ :=
  tensorProd_mem_unitaryGroup (fun i => pauliDiagUnitary_mem_unitaryGroup (b i))

/-- Conjugating `prefixPauli b k` by `diagUnitary b` yields the diagonal matrix of `prefixStat k`.
-/
theorem diagUnitary_conj_prefixPauli {n : ℕ} (b : BasisString n) (k : ℕ) :
    (diagUnitary b)ᴴ * prefixPauli b k * diagUnitary b =
      Matrix.diagonal (fun o : Outcome n => (prefixStat k o : ℂ)) := by
  unfold diagUnitary
  rw [prefixPauli_eq_tensorProd, tensorProd_conjTranspose, tensorProd_mul, tensorProd_mul]
  have hfac : ∀ i : Fin n,
      (pauliDiagUnitary (b i))ᴴ * (if i.1 < k then pauliMatrix (b i) else 1) *
        pauliDiagUnitary (b i) = if i.1 < k then pauliZ else 1 := by
    intro i
    split_ifs with hik
    · exact pauliDiagUnitary_conj_pauliMatrix (b i)
    · rw [Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (pauliDiagUnitary_mem_unitaryGroup (b i))
  have hfun : (fun i : Fin n =>
      (pauliDiagUnitary (b i))ᴴ * (if i.1 < k then pauliMatrix (b i) else 1) *
        pauliDiagUnitary (b i)) = fun i : Fin n => if i.1 < k then pauliZ else 1 :=
    funext hfac
  rw [hfun]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [tensorProd_apply, Matrix.diagonal_apply_eq, prefixStat_eq_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hik
    · cases x i <;> simp [pauliZ_apply]
    · simp
  · simp only [tensorProd_apply, Matrix.diagonal_apply_ne _ hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs with hik
    · simp [pauliZ_apply, hi]
    · simp [hi]

/-- Conjugating `prefixState α β b` by `diagUnitary b` yields an explicit diagonal matrix. -/
theorem diagUnitary_conj_prefixState {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    (b : BasisString n) :
    (diagUnitary b)ᴴ * prefixState α β b * diagUnitary b =
      Matrix.diagonal (fun o : Outcome n =>
        ((((2 ^ n : ℕ) : ℝ)⁻¹ *
          (1 + (∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) +
            α * prefixStat n o) : ℝ) : ℂ)) := by
  have hU : (diagUnitary b)ᴴ * diagUnitary b = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (diagUnitary_mem_unitaryGroup b)
  rw [prefixState_eq_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    diagUnitary_conj_prefixPauli]
  have hsum : (∑ k : Fin (n - 1),
      (diagUnitary b)ᴴ * ((β k : ℂ) • prefixPauli b (k.1 + 1)) * diagUnitary b) =
      ∑ k : Fin (n - 1), (β k : ℂ) •
        Matrix.diagonal (fun o : Outcome n => (prefixStat (k.1 + 1) o : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, diagUnitary_conj_prefixPauli]
  rw [hsum]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.sum_apply, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum]
  · simp [Matrix.sum_apply, hxy]

/-! ### Lemma 1: Sufficient physicality condition (`lem:prefix_family_physicality`) -/

/-- **Lemma 1** (`lem:prefix_family_physicality`, `main.tex:307-315`): if
$|\alpha| + \sum_{k=1}^{n-1} |\beta_k| \le 1$ (with $n \ge 1$), then every $\rho_{b^\star}$ in
the prefix/tree family is positive semidefinite with unit trace. -/
theorem lem_prefix_family_physicality {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ}
    (hsum : |α| + ∑ k : Fin (n - 1), |β k| ≤ 1) :
    IsPhysicalFamily α β := by
  rw [isPhysicalFamily_iff]
  intro b
  constructor
  · have hU := diagUnitary_mem_unitaryGroup b
    have hUU : diagUnitary b * (diagUnitary b)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    let d : Outcome n → ℝ := fun o =>
      ((2 ^ n : ℕ) : ℝ)⁻¹ *
        (1 + (∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) + α * prefixStat n o)
    have hd_nonneg : ∀ o : Outcome n, 0 ≤ d o := by
      intro o
      have htri :
          |(∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) + α * prefixStat n o| ≤ 1 := by
        calc
          |(∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) + α * prefixStat n o|
              ≤ |∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o| + |α * prefixStat n o| :=
                abs_add_le _ _
          _ ≤ (∑ k : Fin (n - 1), |β k * prefixStat (k.1 + 1) o|) + |α * prefixStat n o| := by
                gcongr
                exact Finset.abs_sum_le_sum_abs _ _
          _ = (∑ k : Fin (n - 1), |β k|) + |α| := by
                simp only [abs_mul, abs_prefixStat, mul_one]
          _ = |α| + ∑ k : Fin (n - 1), |β k| := add_comm _ _
          _ ≤ 1 := hsum
      have hlow : -1 ≤ (∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) + α * prefixStat n o :=
        (abs_le.mp htri).1
      have h1 : 0 ≤ 1 + (∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) + α * prefixStat n o := by
        linarith
      exact mul_nonneg (by positivity) h1
    have hEq : prefixState α β b =
        (Matrix.diagonal (fun o : Outcome n => (Real.sqrt (d o) : ℂ)) * (diagUnitary b)ᴴ)ᴴ *
          (Matrix.diagonal (fun o : Outcome n => (Real.sqrt (d o) : ℂ)) * (diagUnitary b)ᴴ) := by
      have hdiag :
          (Matrix.diagonal (fun o : Outcome n => (Real.sqrt (d o) : ℂ)))ᴴ *
            Matrix.diagonal (fun o : Outcome n => (Real.sqrt (d o) : ℂ)) =
          Matrix.diagonal (fun o : Outcome n => (d o : ℂ)) := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1
        funext o
        rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hd_nonneg o)]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.diagonal _)ᴴ, hdiag, ← Matrix.mul_assoc,
        ← diagUnitary_conj_prefixState α β b]
      calc
        prefixState α β b
            = 1 * prefixState α β b * 1 := by simp
        _ = (diagUnitary b * (diagUnitary b)ᴴ) * prefixState α β b *
              (diagUnitary b * (diagUnitary b)ᴴ) := by rw [hUU]
        _ = diagUnitary b * ((diagUnitary b)ᴴ * prefixState α β b * diagUnitary b) *
              (diagUnitary b)ᴴ := by simp [Matrix.mul_assoc]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · rw [prefixState_eq_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, Matrix.trace_sum, Matrix.trace_smul, trace_prefixPauli hn b hn]
    have hsum0 : (∑ k : Fin (n - 1), ((β k : ℂ) • prefixPauli b (k.1 + 1)).trace) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.trace_smul, trace_prefixPauli hn b (Nat.succ_pos k.1), smul_zero]
    rw [hsum0, smul_zero, add_zero, add_zero]
    have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ hne]

/-! ### Trace-norm and unitary duality helpers -/

/-- Every prefix Pauli operator has trace norm equal to $D = 2^n$. -/
theorem traceNorm_prefixPauli {n : ℕ} (b : BasisString n) (k : ℕ) :
    (prefixPauli b k).traceNorm = (2 ^ n : ℝ) := by
  unfold Matrix.traceNorm
  have hgram : (prefixPauli b k)ᴴ * prefixPauli b k = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (prefixPauli_mem_unitaryGroup b k)
  rw [hgram, CFC.sqrt_one, Matrix.trace_one]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Unitary trace-norm duality: $|\mathrm{Re}\,\mathrm{Tr}(U^\dagger A)| \le \|A\|_1$ for every
unitary `U`. -/
theorem abs_re_trace_conjTranspose_mul_le_traceNorm {n : ℕ}
    {U : QubitMatrix n} (hU : U ∈ unitaryGroup (Outcome n) ℂ) (A : QubitMatrix n) :
    |(Uᴴ * A).trace.re| ≤ A.traceNorm := by
  rw [abs_le]
  refine ⟨?_, Matrix.re_trace_conjTranspose_mul_le_traceNorm A U hU⟩
  have hnegU : -U ∈ unitaryGroup (Outcome n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
    simp [hU]
  have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm A (-U) hnegU
  simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  linarith

/-- Triangle inequality for `traceNorm` over a finite sum. -/
theorem traceNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QubitMatrix n) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Prefix Pauli operators at depth `k` agree whenever two basis strings agree on coordinates
`< k`. -/
theorem prefixPauli_eq_of_agree {n : ℕ} {b b' : BasisString n} {k : ℕ}
    (hagree : ∀ i : Fin n, i.1 < k → b i = b' i) :
    prefixPauli b k = prefixPauli b' k := by
  rw [prefixPauli_eq_tensorProd, prefixPauli_eq_tensorProd]
  congr 1
  funext i
  split_ifs with hik
  · rw [hagree i hik]
  · rfl

/-! ### Lemma 2: Trace-distance geometry (`lem:prefix_family_trace_geometry`) -/

/-- Existence of the first coordinate where two distinct basis strings differ. -/
theorem exists_first_mismatch {n : ℕ} {b b' : BasisString n} (hne : b ≠ b') :
    ∃ r : Fin n, b r ≠ b' r ∧ ∀ i : Fin n, i < r → b i = b' i := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => b i ≠ b' i)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  · intro i hi
    by_contra hneq
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneq⟩
    exact not_le_of_gt hi (Finset.min'_le S i hmem)

/-- **Lemma 2, part 1** (`eq:family_difference_first_mismatch`, `main.tex:394-403`):
if `r` is the first coordinate where `b` and `b'` differ, all prefix terms strictly before `r`
cancel in $\rho_b - \rho_{b'}$. -/
theorem prefixState_sub_of_firstMismatch {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    {b b' : BasisString n} {r : Fin n} (hmin : ∀ i : Fin n, i < r → b i = b' i) :
    prefixState α β b - prefixState α β b' =
      (((2 ^ n : ℕ) : ℂ)⁻¹) •
        ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
            (β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))) +
          (α : ℂ) • (prefixPauli b n - prefixPauli b' n)) := by
  rw [prefixState_eq_smul, prefixState_eq_smul, ← smul_sub]
  congr 1
  have hdiff :
      ((1 : QubitMatrix n) + (∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)) +
        (α : ℂ) • prefixPauli b n) -
      ((1 : QubitMatrix n) + (∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b' (k.1 + 1)) +
        (α : ℂ) • prefixPauli b' n) =
      (∑ k : Fin (n - 1), (β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))) +
        (α : ℂ) • (prefixPauli b n - prefixPauli b' n) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hdiff]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro k _ hnot
  have hlt : k.1 < r.1 := Nat.lt_of_not_ge (by simpa using hnot)
  have hEq : prefixPauli b (k.1 + 1) = prefixPauli b' (k.1 + 1) :=
    prefixPauli_eq_of_agree (fun i hi => hmin i (Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le hi hlt)))
  rw [hEq, sub_self, smul_zero]

/-- **Lemma 2, part 2** (`eq:family_trace_upper`, `main.tex:405-410`):
upper bound on the trace distance between $\rho_b$ and $\rho_{b'}$ whose first mismatch occurs at
coordinate `r`. -/
theorem traceDistance_prefixState_le_of_firstMismatch {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    {b b' : BasisString n} {r : Fin n} (hmin : ∀ i : Fin n, i < r → b i = b' i) :
    traceDistance (prefixState α β b) (prefixState α β b') ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1), |β k|) + |α| := by
  unfold traceDistance
  rw [prefixState_sub_of_firstMismatch α β hmin, Matrix.traceNorm_smul]
  have hDpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hnorm_inv : ‖(((2 ^ n : ℕ) : ℂ)⁻¹)‖ = (2 ^ n : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
    norm_cast
  rw [hnorm_inv]
  have hpair : ∀ k : ℕ, (prefixPauli b k - prefixPauli b' k).traceNorm ≤ 2 * (2 ^ n : ℝ) := by
    intro k
    calc
      (prefixPauli b k - prefixPauli b' k).traceNorm
          = (prefixPauli b k + (-prefixPauli b' k)).traceNorm := by rw [sub_eq_add_neg]
      _ ≤ (prefixPauli b k).traceNorm + (-prefixPauli b' k).traceNorm :=
            Matrix.traceNorm_add_le _ _
      _ = (2 ^ n : ℝ) + (2 ^ n : ℝ) := by
            rw [Matrix.traceNorm_neg, traceNorm_prefixPauli, traceNorm_prefixPauli]
      _ = 2 * (2 ^ n : ℝ) := by ring
  have hsum_bd :
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
          (β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))) +
        (α : ℂ) • (prefixPauli b n - prefixPauli b' n)).traceNorm ≤
      2 * (2 ^ n : ℝ) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1), |β k|) + |α|) := by
    calc
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
          (β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))) +
        (α : ℂ) • (prefixPauli b n - prefixPauli b' n)).traceNorm
          ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
              (β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))).traceNorm +
            ((α : ℂ) • (prefixPauli b n - prefixPauli b' n)).traceNorm :=
              Matrix.traceNorm_add_le _ _
      _ ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
              ((β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))).traceNorm) +
            ((α : ℂ) • (prefixPauli b n - prefixPauli b' n)).traceNorm := by
              gcongr
              exact traceNorm_sum_le _ _
      _ ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
              |β k| * (2 * (2 ^ n : ℝ))) + |α| * (2 * (2 ^ n : ℝ)) := by
              gcongr with k _
              · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hpair (k.1 + 1)) (abs_nonneg _)
              · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hpair n) (abs_nonneg _)
      _ = 2 * (2 ^ n : ℝ) *
            ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1), |β k|) + |α|) := by
              rw [← Finset.sum_mul]
              ring
  have h1 := mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hDpos.le)
  have h2 : (2 ^ n : ℝ)⁻¹ * (2 * (2 ^ n : ℝ) *
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1), |β k|) + |α|)) =
      2 * ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1), |β k|) + |α|) := by
    field_simp [hDpos.ne']
  linarith

/-- **Lemma 2, part 3** (`eq:family_trace_lower`, `main.tex:411-424`):
lower bound on the trace distance between $\rho_b$ and $\rho_{b'}$ whose first mismatch occurs at
coordinate `r`. -/
theorem traceDistance_prefixState_ge_of_firstMismatch {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    {b b' : BasisString n} {r : Fin n} (hne : b r ≠ b' r)
    (hmin : ∀ i : Fin n, i < r → b i = b' i) :
    |(if h : r.1 < n - 1 then β ⟨r.1, h⟩ else α)| / 2 ≤
      traceDistance (prefixState α β b) (prefixState α β b') := by
  let Q : QubitMatrix n := prefixPauli b (r.1 + 1)
  have hQU : Q ∈ unitaryGroup (Outcome n) ℂ := prefixPauli_mem_unitaryGroup b (r.1 + 1)
  have hQH : Qᴴ = Q := (prefixPauli_isHermitian b (r.1 + 1)).eq
  have htr : (Q * (prefixState α β b - prefixState α β b')).trace =
      ((if h : r.1 < n - 1 then β ⟨r.1, h⟩ else α : ℝ) : ℂ) := by
    rw [prefixState_sub_of_firstMismatch α β hmin, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.mul_smul, Matrix.trace_smul]
    have hDne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hne_agree : ¬ ∀ i : Fin n, i.1 < r.1 + 1 → b i = b' i := fun hall =>
      hne (hall r (Nat.lt_succ_self r.1))
    by_cases hr : r.1 < n - 1
    · rw [dite_eq_left hr]
      have hα0 : (Q * (prefixPauli b n - prefixPauli b' n)).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub,
          trace_prefixPauli_mul b b r.2 le_rfl, trace_prefixPauli_mul b b' r.2 le_rfl]
        have hlt : r.1 + 1 ≠ n := by omega
        simp [hlt]
      have hsum_single :
          (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
            (Q * ((β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1)))).trace) =
          (β ⟨r.1, hr⟩ : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
        rw [Finset.sum_eq_single (⟨r.1, hr⟩ : Fin (n - 1))]
        · rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
            trace_prefixPauli_mul b b (by omega) (by omega),
            trace_prefixPauli_mul b b' (by omega) (by omega)]
          have h1 : (r.1 + 1 = r.1 + 1 ∧ ∀ i : Fin n, i.1 < r.1 + 1 → b i = b i) :=
            ⟨rfl, fun _ _ => rfl⟩
          have h2 : ¬ (r.1 + 1 = r.1 + 1 ∧ ∀ i : Fin n, i.1 < r.1 + 1 → b i = b' i) :=
            fun h => hne_agree h.2
          rw [ite_eq_left h1, ite_eq_right h2, sub_zero, smul_eq_mul]
        · intro k _ hkne
          rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
            trace_prefixPauli_mul b b (by omega) (by omega),
            trace_prefixPauli_mul b b' (by omega) (by omega)]
          have hval : r.1 + 1 ≠ k.1 + 1 := fun heq =>
            hkne (Fin.ext (Nat.succ.inj heq).symm)
          simp only [hval, false_and, ↓reduceIte, sub_self, smul_zero]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      rw [hα0, smul_zero, add_zero, hsum_single, smul_eq_mul]
      field_simp [hDne]
    · rw [dite_eq_right hr]
      have hrn : r.1 + 1 = n := by omega
      have hsum0 :
          (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
            (Q * ((β k : ℂ) •
              (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1)))).trace) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hge : r.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
        omega
      have hα_term : (Q * (prefixPauli b n - prefixPauli b' n)).trace = ((2 ^ n : ℕ) : ℂ) := by
        rw [Matrix.mul_sub, Matrix.trace_sub,
          trace_prefixPauli_mul b b (by omega) le_rfl,
          trace_prefixPauli_mul b b' (by omega) le_rfl]
        have h1 : (r.1 + 1 = n ∧ ∀ i : Fin n, i.1 < r.1 + 1 → b i = b i) :=
          ⟨hrn, fun _ _ => rfl⟩
        have h2 : ¬ (r.1 + 1 = n ∧ ∀ i : Fin n, i.1 < r.1 + 1 → b i = b' i) :=
          fun h => hne_agree h.2
        rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
      rw [hsum0, zero_add, hα_term, smul_eq_mul, smul_eq_mul]
      field_simp [hDne]
  have hdual := abs_re_trace_conjTranspose_mul_le_traceNorm hQU
    (prefixState α β b - prefixState α β b')
  rw [hQH, htr, Complex.ofReal_re] at hdual
  unfold traceDistance
  linarith

/-- **Lemma 2 (combined)** (`lem:prefix_family_trace_geometry`, `main.tex:386-424`):
exact difference formula, upper bound, and lower bound on the trace distance for any two distinct
hidden strings `b ≠ b'`. -/
theorem lem_prefix_family_trace_geometry {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    {b b' : BasisString n} {r : Fin n} (hne : b r ≠ b' r)
    (hmin : ∀ i : Fin n, i < r → b i = b' i) :
    prefixState α β b - prefixState α β b' =
      (((2 ^ n : ℕ) : ℂ)⁻¹) •
        ((∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1),
            (β k : ℂ) • (prefixPauli b (k.1 + 1) - prefixPauli b' (k.1 + 1))) +
          (α : ℂ) • (prefixPauli b n - prefixPauli b' n)) ∧
    traceDistance (prefixState α β b) (prefixState α β b') ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => r.1 ≤ k.1), |β k|) + |α| ∧
    |(if h : r.1 < n - 1 then β ⟨r.1, h⟩ else α)| / 2 ≤
      traceDistance (prefixState α β b) (prefixState α β b') :=
  ⟨prefixState_sub_of_firstMismatch α β hmin,
   traceDistance_prefixState_le_of_firstMismatch α β hmin,
   traceDistance_prefixState_ge_of_firstMismatch α β hne hmin⟩

/-! ### Lemma 3: Prefix-selective expectation pattern (`lem:prefix_selective_expectation`) -/

/-- Born-rule expectation identity from Section 3.2 (`main.tex:558-574`):
$$\mathbb{E}_{\rho}[S_{k, b}(O)] = \sum_{o \in \{0,1\}^n} S_{k, b}(o)\,p(o \mid b, \rho)
  = \mathrm{Re}\,\mathrm{Tr}(P_b^{(k)} \rho).$$ -/
theorem expect_prefixStat_eq_trace {n : ℕ} (b : BasisString n) (k : ℕ) (ρ : QubitMatrix n) :
    ∑ o : Outcome n, prefixStat k o * bornProb b ρ o = (prefixPauli b k * ρ).trace.re := by
  have hterm : ∀ o : Outcome n,
      prefixStat k o * bornProb b ρ o =
        (prefixPauli b k * productProj b o * ρ).trace.re := by
    intro o
    rw [prefixPauli_mul_productProj, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      bornProb_eq_re_trace]
  simp_rw [hterm, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_productProj b, Matrix.mul_one]

/-- **Lemma 3** (`lem:prefix_selective_expectation`, `main.tex:577-597`):
prefix-selective expectation pattern for $\mathrm{Tr}(P_b^{(k)} \rho_{b^\star})$ at both
intermediate depths $k \in \{1, \dots, n - 1\}$ and full depth $k = n$. -/
theorem lem_prefix_selective_expectation {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (bstar b : BasisString n) :
    (∀ k : Fin (n - 1),
      (prefixPauli b (k.1 + 1) * prefixState α β bstar).trace =
        if ∀ i : Fin n, i.1 < k.1 + 1 → b i = bstar i then (β k : ℂ) else 0) ∧
    ((prefixPauli b n * prefixState α β bstar).trace =
      if b = bstar then (α : ℂ) else 0) := by
  have hDne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  constructor
  · intro k
    rw [prefixState_eq_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.mul_one,
      trace_prefixPauli hn b (Nat.succ_pos k.1), zero_add,
      Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
    have hα0 : (prefixPauli b (k.1 + 1) * prefixPauli bstar n).trace = 0 := by
      rw [trace_prefixPauli_mul b bstar (by omega) le_rfl]
      have hne : k.1 + 1 ≠ n := by omega
      simp [hne]
    rw [hα0, smul_zero, add_zero]
    have hsum :
        (∑ j : Fin (n - 1),
          (prefixPauli b (k.1 + 1) * ((β j : ℂ) • prefixPauli bstar (j.1 + 1))).trace) =
        (β k : ℂ) *
          (if ∀ i : Fin n, i.1 < k.1 + 1 → b i = bstar i then ((2 ^ n : ℕ) : ℂ) else 0) := by
      rw [Finset.sum_eq_single k]
      · rw [Matrix.mul_smul, Matrix.trace_smul,
          trace_prefixPauli_mul b bstar (by omega) (by omega)]
        simp
      · intro j _ hjk
        rw [Matrix.mul_smul, Matrix.trace_smul,
          trace_prefixPauli_mul b bstar (by omega) (by omega)]
        have hne : k.1 + 1 ≠ j.1 + 1 := fun h => hjk (Fin.ext (Nat.succ.inj h).symm)
        simp only [hne, false_and, ↓reduceIte, smul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ k) hnot
    rw [hsum, smul_eq_mul]
    split_ifs
    · field_simp [hDne]
    · simp
  · rw [prefixState_eq_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.mul_one,
      trace_prefixPauli hn b hn, zero_add,
      Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
    have hsum0 :
        (∑ j : Fin (n - 1),
          (prefixPauli b n * ((β j : ℂ) • prefixPauli bstar (j.1 + 1))).trace) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_prefixPauli_mul b bstar le_rfl (by omega)]
      have hne : n ≠ j.1 + 1 := by omega
      simp [hne]
    rw [hsum0, zero_add, trace_prefixPauli_mul b bstar le_rfl le_rfl, smul_eq_mul, smul_eq_mul]
    have hiff : (∀ i : Fin n, i.1 < n → b i = bstar i) ↔ b = bstar :=
      ⟨fun h => funext fun i => h i i.2, fun h i _ => congrFun h i⟩
    simp only [true_and, hiff]
    split_ifs
    · field_simp [hDne]
    · simp

/-- Born-rule expectation of `prefixStat` on a prefix/tree state at depth `k < n`. -/
theorem expect_prefixStat_prefixState_lt {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (bstar b : BasisString n) (k : Fin (n - 1)) :
    ∑ o : Outcome n, prefixStat (k.1 + 1) o * bornProb b (prefixState α β bstar) o =
      if ∀ i : Fin n, i.1 < k.1 + 1 → b i = bstar i then β k else 0 := by
  rw [expect_prefixStat_eq_trace, (lem_prefix_selective_expectation hn α β bstar b).1 k]
  split_ifs <;> simp

/-- Born-rule expectation of `prefixStat` on a prefix/tree state at full depth `n`. -/
theorem expect_prefixStat_prefixState_full {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (bstar b : BasisString n) :
    ∑ o : Outcome n, prefixStat n o * bornProb b (prefixState α β bstar) o =
      if b = bstar then α else 0 := by
  rw [expect_prefixStat_eq_trace, (lem_prefix_selective_expectation hn α β bstar b).2]
  split_ifs <;> simp

/-- Physicality of $\mathcal{F}_n(\alpha, \beta)$ automatically implies $|\alpha| \le 1$. -/
theorem abs_alpha_le_one_of_physical {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hphys : IsPhysicalFamily α β) :
    |α| ≤ 1 := by
  let b0 : BasisString n := fun _ => .X
  have hexp := expect_prefixStat_prefixState_full hn α β b0 b0
  simp only [↓reduceIte] at hexp
  rw [← hexp]
  calc
    |∑ o : Outcome n, prefixStat n o * bornProb b0 (prefixState α β b0) o|
        ≤ ∑ o : Outcome n, |prefixStat n o * bornProb b0 (prefixState α β b0) o| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ o : Outcome n, bornProb b0 (prefixState α β b0) o := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [abs_mul, abs_prefixStat, one_mul,
            abs_of_nonneg (bornProb_nonneg b0 (hphys.isDensityMatrix b0).posSemidef o)]
    _ = 1 := sum_bornProb b0 (hphys.isDensityMatrix b0)

/-- Physicality of $\mathcal{F}_n(\alpha, \beta)$ automatically implies $|\beta_k| \le 1$ for
every intermediate depth `k`. -/
theorem abs_beta_le_one_of_physical {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hphys : IsPhysicalFamily α β) (k : Fin (n - 1)) :
    |β k| ≤ 1 := by
  let b0 : BasisString n := fun _ => .X
  have hexp := expect_prefixStat_prefixState_lt hn α β b0 b0 k
  simp only [implies_true, ↓reduceIte] at hexp
  rw [← hexp]
  calc
    |∑ o : Outcome n, prefixStat (k.1 + 1) o * bornProb b0 (prefixState α β b0) o|
        ≤ ∑ o : Outcome n, |prefixStat (k.1 + 1) o * bornProb b0 (prefixState α β b0) o| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ o : Outcome n, bornProb b0 (prefixState α β b0) o := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [abs_mul, abs_prefixStat, one_mul,
            abs_of_nonneg (bornProb_nonneg b0 (hphys.isDensityMatrix b0).posSemidef o)]
    _ = 1 := sum_bornProb b0 (hphys.isDensityMatrix b0)

/-! ### Trace distance to the maximally mixed state -/

/-- Exact two-sided trace-distance bounds between any member
$\rho_b \in \mathcal{F}_n(\alpha, \beta)$ and the maximally mixed state $\frac{1}{2^n} I$:
$$\frac{|\alpha|}{2} \le \frac{1}{2}\|\rho_b - 2^{-n} I\|_1
  \le \frac{1}{2}\left(|\alpha| + \sum_{k=1}^{n-1} |\beta_k|\right).$$ -/
theorem traceDistance_prefixState_maxMixed_bounds {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (b : BasisString n) :
    |α| / 2 ≤ traceDistance (prefixState α β b) (maxMixedState n) ∧
    traceDistance (prefixState α β b) (maxMixedState n) ≤
      (|α| + ∑ k : Fin (n - 1), |β k|) / 2 := by
  have hsub : prefixState α β b - maxMixedState n =
      (((2 ^ n : ℕ) : ℂ)⁻¹) •
        ((∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)) +
          (α : ℂ) • prefixPauli b n) := by
    rw [prefixState_eq_smul, maxMixedState_eq_smul, ← smul_sub]
    congr 1
    abel
  constructor
  · let Q : QubitMatrix n := prefixPauli b n
    have hQU : Q ∈ unitaryGroup (Outcome n) ℂ := prefixPauli_mem_unitaryGroup b n
    have hQH : Qᴴ = Q := (prefixPauli_isHermitian b n).eq
    have htr : (Q * (prefixState α β b - maxMixedState n)).trace = (α : ℂ) := by
      rw [Matrix.mul_sub, Matrix.trace_sub,
        (lem_prefix_selective_expectation hn α β b b).2]
      simp only [↓reduceIte]
      rw [maxMixedState_eq_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
        trace_prefixPauli hn b hn, smul_zero, sub_zero]
    have hdual := abs_re_trace_conjTranspose_mul_le_traceNorm hQU
      (prefixState α β b - maxMixedState n)
    rw [hQH, htr, Complex.ofReal_re] at hdual
    unfold traceDistance
    linarith
  · unfold traceDistance
    rw [hsub, Matrix.traceNorm_smul]
    have hDpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hnorm_inv : ‖(((2 ^ n : ℕ) : ℂ)⁻¹)‖ = (2 ^ n : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
      norm_cast
    rw [hnorm_inv]
    have hbd :
        ((∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)) +
          (α : ℂ) • prefixPauli b n).traceNorm ≤
        (2 ^ n : ℝ) * (|α| + ∑ k : Fin (n - 1), |β k|) := by
      calc
        ((∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)) +
          (α : ℂ) • prefixPauli b n).traceNorm
            ≤ (∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)).traceNorm +
              ((α : ℂ) • prefixPauli b n).traceNorm := Matrix.traceNorm_add_le _ _
        _ ≤ (∑ k : Fin (n - 1), ((β k : ℂ) • prefixPauli b (k.1 + 1)).traceNorm) +
              ((α : ℂ) • prefixPauli b n).traceNorm := by
                gcongr
                exact traceNorm_sum_le _ _
        _ = (∑ k : Fin (n - 1), |β k| * (2 ^ n : ℝ)) + |α| * (2 ^ n : ℝ) := by
                have hterm : ∀ k : Fin (n - 1),
                    ((β k : ℂ) • prefixPauli b (k.1 + 1)).traceNorm = |β k| * (2 ^ n : ℝ) := by
                  intro k
                  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
                    traceNorm_prefixPauli]
                simp_rw [hterm]
                rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
                  traceNorm_prefixPauli]
        _ = (2 ^ n : ℝ) * (|α| + ∑ k : Fin (n - 1), |β k|) := by
                rw [← Finset.sum_mul]
                ring
    have h1 := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hDpos.le)
    have h2 : (2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * (|α| + ∑ k : Fin (n - 1), |β k|)) =
        |α| + ∑ k : Fin (n - 1), |β k| := by
      field_simp [hDpos.ne']
    linarith

end Papers.arxiv_2604_26043
