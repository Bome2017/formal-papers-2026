module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.FourthMoment

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Hilbert--Schmidt Defect Bounds, Slice Selection, and Polar Approximation

This module formalizes the quantitative stability estimates for unimodular trilinear forms of
near-minimal norm: Hilbert--Schmidt bounds on total, diagonal, and off-diagonal slice Gram defects
from the fourth-moment inequality, the sharper operator-norm spectral bound for individual square
slices, averaging extraction of a $q$-element subset of slices with controlled average pairwise
defect, orthogonal polar approximation in Hilbert--Schmidt norm via the singular value
decomposition, and the resulting average anticommutator bound for orthogonalized slices, all proved
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2608_08246.sliceDefect_le_of_norm_le`,
  `Papers.arxiv_2608_08246.matrixHSNorm_diagDefect_le_of_norm_le`,
  `Papers.arxiv_2608_08246.matrixHSNorm_pairDefect_le_of_norm_le`,
  `Papers.arxiv_2608_08246.analytic_defect_bounds`: Hilbert--Schmidt upper bounds on the total
  defect $\mathcal{D}(M_1, \dots, M_r)$, individual diagonal defects $\|M_i M_i^T - n I_m\|$, and
  off-diagonal anticommutator defects $\|M_i M_j^T + M_j M_i^T\|$ when
  $\|A\| \le (1 + \varepsilon) \sqrt{n}$.
* `Papers.arxiv_2608_08246.spectral_slice_bound`: improved square-slice diagonal defect estimate
  $\|M_i M_i^T - n I_n\|_{\mathrm{HS}}^2 / n^3 \le (1 + \varepsilon)^2 - 1$.
* `Papers.arxiv_2608_08246.exists_slice_subset_average_pairDefect_le`: averaging extraction of a
  $q$-element subset $S \subseteq \{1, \dots, r\}$ whose average pairwise defect is bounded by
  $\frac{2(r + 2)}{r - 1} ((1 + \varepsilon)^4 - 1)$ while every selected slice satisfies the
  square-slice diagonal defect bound.
* `Papers.arxiv_2608_08246.exists_orthogonal_matrixHSNorm_sub_le`: orthogonal polar approximation
  $\|B - Q\|_{\mathrm{HS}} \le \|B B^T - I_n\|_{\mathrm{HS}}$ for $B \in M_n(\mathbb{R})$.
* `Papers.arxiv_2608_08246.exists_orthogonal_average_anticommutator_le_of_subset`,
  `Papers.arxiv_2608_08246.exists_orthogonal_fin_average_anticommutator_le`: orthogonal slice
  approximations with controlled normalized Hilbert--Schmidt error and average anticommutator
  squared norm at most $80 ((1 + \varepsilon)^4 - 1)$ for $r \ge 6$ and $\varepsilon \le 1$.

## Source correspondence

* Section 4.1: fourth-moment Hilbert--Schmidt defect bounds from
  $\|A\| \le (1 + \varepsilon)\sqrt{n}$ and the operator-norm bound for square slices.
* Section 4.2: uniform $q$-subset averaging extraction, singular-value polar approximation in
  $O(n)$, and the average anticommutator estimate for orthogonalized slices.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08246

/-! ### 1. Hilbert--Schmidt defect bounds and the square-slice spectral estimate -/

section AnalyticDefectBounds

private theorem eps_nonneg_of_norm_le {r m n : ℕ} (hr : 0 < r) (hm : 0 < m) (hn : 0 < n)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A) {ε : ℝ}
    (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) : 0 ≤ ε := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hle : 1 * √(n : ℝ) ≤ (1 + ε) * √(n : ℝ) := by
    rw [one_mul]
    exact (sqrt_le_norm_of_isUnimodularTrilinearForm hr hm hA).trans hε
  linarith [le_of_mul_le_mul_right hle hsqrt_pos]

private theorem pow_two_sub_one_nonneg_of_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) :
    0 ≤ (1 + ε) ^ 2 - 1 := by
  nlinarith

private theorem pow_four_sub_one_nonneg_of_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) :
    0 ≤ (1 + ε) ^ 4 - 1 := by
  have h1 : 1 ≤ (1 + ε) ^ 2 := by nlinarith
  nlinarith

/-- Upper bound on the total fourth-moment slice defect $\mathcal{D}(M_1, \dots, M_r)$ of a
unimodular trilinear form $A$ satisfying $\|A\| \le (1 + \varepsilon) \sqrt{n}$. -/
theorem sliceDefect_le_of_norm_le {r m n : ℕ} (hr : 0 < r) (hm : 0 < m)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) :
    sliceDefect (sliceMatrix A) ≤
      (m : ℝ) * (r : ℝ) * ((r : ℝ) + 2) * (n : ℝ) ^ 2 * ((1 + ε) ^ 4 - 1) := by
  have h4 : ‖A‖ ^ 4 ≤ (1 + ε) ^ 4 * (n : ℝ) ^ 2 := calc
    ‖A‖ ^ 4 ≤ ((1 + ε) * √(n : ℝ)) ^ 4 := pow_le_pow_left₀ (norm_nonneg A) hε 4
    _ = (1 + ε) ^ 4 * (√(n : ℝ) ^ 2) ^ 2 := by ring
    _ = (1 + ε) ^ 4 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hlow := fourth_moment_defect_le hr hm hA
  have hdenom_pos : 0 < (m : ℝ) * (r : ℝ) * ((r : ℝ) + 2) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    positivity
  have hdiv : sliceDefect (sliceMatrix A) / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) ≤
      (n : ℝ) ^ 2 * ((1 + ε) ^ 4 - 1) := by linarith
  exact (div_le_iff₀ hdenom_pos).mp hdiv |>.trans_eq (by ring)

/-- Stability bound on each individual diagonal Gram defect $\|M_i M_i^T - n I_m\|_{\mathrm{HS}}$
of a unimodular trilinear form $A$ satisfying $\|A\| \le (1 + \varepsilon) \sqrt{n}$. -/
theorem matrixHSNorm_diagDefect_le_of_norm_le {r m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) (i : Fin r) :
    matrixHSNorm (diagDefect n (sliceMatrix A i)) ≤
      (n : ℝ) * √(((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) / 2) * √((1 + ε) ^ 4 - 1) := by
  have hr : 0 < r := i.pos
  have hθ : 0 ≤ (1 + ε) ^ 4 - 1 :=
    pow_four_sub_one_nonneg_of_nonneg (eps_nonneg_of_norm_le hr hm hn hA hε)
  have hdef := sliceDefect_le_of_norm_le hr hm hA hε
  have hterm : 2 * matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 ≤
      sliceDefect (sliceMatrix A) := by
    rw [sliceDefect_def]
    have hi : matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 ≤
        ∑ k : Fin r, matrixHSNorm (diagDefect n (sliceMatrix A k)) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ matrixHSNorm (diagDefect n (sliceMatrix A k)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hmid : 0 ≤ matrixHSNorm (∑ k : Fin r, diagDefect n (sliceMatrix A k)) ^ 2 := sq_nonneg _
    have hpair : 0 ≤ ∑ k : Fin r, ∑ l ∈ Finset.univ.filter (k < ·),
        matrixHSNorm (pairDefect (sliceMatrix A k) (sliceMatrix A l)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hc_nonneg : 0 ≤ ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) / 2 := by positivity
  have hrhs_nonneg :
      0 ≤ (n : ℝ) * √(((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) / 2) * √((1 + ε) ^ 4 - 1) := by
    positivity
  have hsq : matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 ≤
      ((n : ℝ) * √(((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) / 2) * √((1 + ε) ^ 4 - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc_nonneg, Real.sq_sqrt hθ]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq hrhs_nonneg (by simpa [sq] using hsq)

/-- Stability bound on each off-diagonal anticommutator defect
$\|M_i M_j^T + M_j M_i^T\|_{\mathrm{HS}}$ ($i \ne j$) of a unimodular trilinear form $A$ satisfying
$\|A\| \le (1 + \varepsilon) \sqrt{n}$. -/
theorem matrixHSNorm_pairDefect_le_of_norm_le {r m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) {i j : Fin r} (hij : i ≠ j) :
    matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ≤
      (n : ℝ) * √((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) * √((1 + ε) ^ 4 - 1) := by
  have hr : 0 < r := i.pos
  have hθ : 0 ≤ (1 + ε) ^ 4 - 1 :=
    pow_four_sub_one_nonneg_of_nonneg (eps_nonneg_of_norm_le hr hm hn hA hε)
  have hdef := sliceDefect_le_of_norm_le hr hm hA hε
  have hlt_le : ∀ {u v : Fin r}, u < v →
      matrixHSNorm (pairDefect (sliceMatrix A u) (sliceMatrix A v)) ^ 2 ≤
        sliceDefect (sliceMatrix A) := by
    intro u v huv
    rw [sliceDefect_def]
    have h1 : 0 ≤ 2 * ∑ k : Fin r, matrixHSNorm (diagDefect n (sliceMatrix A k)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ matrixHSNorm (∑ k : Fin r, diagDefect n (sliceMatrix A k)) ^ 2 := sq_nonneg _
    have huv_in : matrixHSNorm (pairDefect (sliceMatrix A u) (sliceMatrix A v)) ^ 2 ≤
        ∑ l ∈ Finset.univ.filter (u < ·),
          matrixHSNorm (pairDefect (sliceMatrix A u) (sliceMatrix A l)) ^ 2 :=
      Finset.single_le_sum
        (f := fun l ↦ matrixHSNorm (pairDefect (sliceMatrix A u) (sliceMatrix A l)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)
    have hu_in : (∑ l ∈ Finset.univ.filter (u < ·),
          matrixHSNorm (pairDefect (sliceMatrix A u) (sliceMatrix A l)) ^ 2) ≤
        ∑ k : Fin r, ∑ l ∈ Finset.univ.filter (k < ·),
          matrixHSNorm (pairDefect (sliceMatrix A k) (sliceMatrix A l)) ^ 2 :=
      Finset.single_le_sum
        (f := fun k ↦ ∑ l ∈ Finset.univ.filter (k < ·),
          matrixHSNorm (pairDefect (sliceMatrix A k) (sliceMatrix A l)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
    linarith
  have hterm : matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 ≤
      sliceDefect (sliceMatrix A) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_le hlt
    · rw [pairDefect_comm]
      exact hlt_le hgt
  have hc_nonneg : 0 ≤ (m : ℝ) * (r : ℝ) * ((r : ℝ) + 2) := by positivity
  have hrhs_nonneg :
      0 ≤ (n : ℝ) * √((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) * √((1 + ε) ^ 4 - 1) := by
    positivity
  have hsq : matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 ≤
      ((n : ℝ) * √((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) * √((1 + ε) ^ 4 - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc_nonneg, Real.sq_sqrt hθ]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq hrhs_nonneg (by simpa [sq] using hsq)

/-- Combined Hilbert--Schmidt bounds on the total fourth-moment defect, diagonal slice Gram
defects, and off-diagonal slice anticommutator defects under
$\|A\| \le (1 + \varepsilon)\sqrt{n}$. -/
theorem analytic_defect_bounds {r m n : ℕ} (hr : 0 < r) (hm : 0 < m) (hn : 0 < n)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) :
    sliceDefect (sliceMatrix A) ≤
        (m : ℝ) * (r : ℝ) * ((r : ℝ) + 2) * (n : ℝ) ^ 2 * ((1 + ε) ^ 4 - 1) ∧
      (∀ i : Fin r,
        matrixHSNorm (diagDefect n (sliceMatrix A i)) ≤
          (n : ℝ) * √(((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) / 2) * √((1 + ε) ^ 4 - 1)) ∧
      ∀ ⦃i j : Fin r⦄, i ≠ j →
        matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ≤
          (n : ℝ) * √((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) * √((1 + ε) ^ 4 - 1) :=
  ⟨sliceDefect_le_of_norm_le hr hm hA hε,
    matrixHSNorm_diagDefect_le_of_norm_le hm hn hA hε,
    fun _ _ hij ↦ matrixHSNorm_pairDefect_le_of_norm_le hm hn hA hε hij⟩

/-- Operator-norm diagonal defect bound for square slices: if $A$ is unimodular on
$\ell_2^r \times \ell_2^n \times \ell_2^n$ with $n > 0$ and $\|A\| \le (1 + \varepsilon) \sqrt{n}$,
then every slice $M_i$ satisfies
$\|M_i M_i^T - n I_n\|_{\mathrm{HS}}^2 / n^3 \le (1 + \varepsilon)^2 - 1$. -/
theorem spectral_slice_bound {r n : ℕ} (hn : 0 < n)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) (i : Fin r) :
    matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 / (n : ℝ) ^ 3 ≤ (1 + ε) ^ 2 - 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := sliceMatrix A i
  let T : Matrix (Fin n) (Fin n) ℝ := M * Mᵀ
  have hsign : IsSignMatrix M :=
    isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA i
  have hM_hs : matrixHSNorm M ^ 2 = (n : ℝ) ^ 2 := by
    rw [hsign.matrixHSNorm_sq, Fintype.card_fin, sq]
  have hM_op : matrixOpNorm M ≤ (1 + ε) * √(n : ℝ) :=
    (matrixOpNorm_sliceMatrix_le_norm A i).trans hε
  have hM_op_sq : matrixOpNorm M ^ 2 ≤ (1 + ε) ^ 2 * (n : ℝ) := calc
    matrixOpNorm M ^ 2 ≤ ((1 + ε) * √(n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (matrixOpNorm_nonneg M) hM_op 2
    _ = (1 + ε) ^ 2 * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hT_hs_le : matrixHSNorm T ≤ matrixOpNorm M * matrixHSNorm M := by
    simpa [T, matrixHSNorm_transpose] using matrixHSNorm_mul_le_opNorm_mul_hsNorm M Mᵀ
  have hT_hs_sq : matrixHSNorm T ^ 2 ≤ (1 + ε) ^ 2 * (n : ℝ) ^ 3 := calc
    matrixHSNorm T ^ 2 ≤ (matrixOpNorm M * matrixHSNorm M) ^ 2 :=
      pow_le_pow_left₀ (matrixHSNorm_nonneg T) hT_hs_le 2
    _ = matrixOpNorm M ^ 2 * matrixHSNorm M ^ 2 := mul_pow _ _ 2
    _ ≤ ((1 + ε) ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2 := by
      rw [hM_hs]
      exact mul_le_mul_of_nonneg_right hM_op_sq (sq_nonneg _)
    _ = (1 + ε) ^ 2 * (n : ℝ) ^ 3 := by ring
  have hT_symm : Tᵀ = T := by simp [T, Matrix.transpose_mul]
  have hT_tr : T.trace = (n : ℝ) ^ 2 := by
    rw [← matrixHSNorm_sq_eq_trace_mul_transpose, hM_hs]
  have hTT_tr : (T * T).trace = matrixHSNorm T ^ 2 := by
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, hT_symm]
  have hexp : diagDefect n M * diagDefect n M =
      T * T - (2 * (n : ℝ)) • T + ((n : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [diagDefect_def]
    change (T - (n : ℝ) • 1) * (T - (n : ℝ) • 1) = _
    rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      Matrix.one_mul, Matrix.mul_one]
    ext a b
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hC_sq : matrixHSNorm (diagDefect n M) ^ 2 = matrixHSNorm T ^ 2 - (n : ℝ) ^ 3 := by
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, (isSymm_diagDefect n M).eq, hexp,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, hTT_tr, hT_tr, smul_eq_mul, smul_eq_mul]
    ring
  have hn3_pos : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  rw [div_le_iff₀ hn3_pos]
  change matrixHSNorm (diagDefect n M) ^ 2 ≤ ((1 + ε) ^ 2 - 1) * (n : ℝ) ^ 3
  linarith

end AnalyticDefectBounds

/-! ### 2. Averaging extraction of a subset of slices -/

section SliceSubsetExtraction

private theorem sum_filter_lt_eq_sum_univ_ite {r : ℕ} (S : Finset (Fin r))
    (b : Fin r → Fin r → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (i < ·), b i j) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), if i ∈ S ∧ j ∈ S then b i j else 0 := by
  have hinner : ∀ i : Fin r,
      (∑ j ∈ Finset.univ.filter (i < ·), if i ∈ S ∧ j ∈ S then b i j else 0) =
        if i ∈ S then ∑ j ∈ S.filter (i < ·), b i j else 0 := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [hi, true_and]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [Finset.mem_filter, and_comm]
    · simp [hi]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

private theorem card_powersetCard_containing_pair {r q : ℕ} (hq2 : 2 ≤ q)
    {i j : Fin r} (hij : i < j) :
    (((Finset.univ : Finset (Fin r)).powersetCard q).filter (fun S ↦ i ∈ S ∧ j ∈ S)).card =
      Nat.choose (r - 2) (q - 2) := by
  let U : Finset (Fin r) := (Finset.univ.erase i).erase j
  have hij_ne : i ≠ j := hij.ne
  have hj_mem_erase : j ∈ (Finset.univ : Finset (Fin r)).erase i :=
    Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
  have hU_card : U.card = r - 2 := by
    rw [Finset.card_erase_of_mem hj_mem_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hi_not_U : i ∉ U := by simp [U, hij_ne]
  have hj_not_U : j ∉ U := by simp [U]
  have hbij : (((Finset.univ : Finset (Fin r)).powersetCard q).filter
      (fun S ↦ i ∈ S ∧ j ∈ S)).card = (U.powersetCard (q - 2)).card := by
    symm
    refine Finset.card_bij (fun T _ ↦ insert i (insert j T)) ?_ ?_ ?_
    · intro T hT
      have hTU : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
      have hTcard : T.card = q - 2 := (Finset.mem_powersetCard.mp hT).2
      have hiT : i ∉ T := fun hi ↦ hi_not_U (hTU hi)
      have hjT : j ∉ T := fun hj ↦ hj_not_U (hTU hj)
      have hi_ins : i ∉ insert j T := by
        simp [hij_ne, hiT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjT, hTcard]
        omega
      · simp
    · intro T₁ hT₁ T₂ hT₂ heq
      have hT₁U : T₁ ⊆ U := (Finset.mem_powersetCard.mp hT₁).1
      have hT₂U : T₂ ⊆ U := (Finset.mem_powersetCard.mp hT₂).1
      ext x
      constructor
      · intro hx
        have hxi : x ≠ i := fun h ↦ hi_not_U (h ▸ hT₁U hx)
        have hxj : x ≠ j := fun h ↦ hj_not_U (h ▸ hT₁U hx)
        have hx_ins : x ∈ insert i (insert j T₂) := heq ▸ by simp [hx]
        simpa [hxi, hxj] using hx_ins
      · intro hx
        have hxi : x ≠ i := fun h ↦ hi_not_U (h ▸ hT₂U hx)
        have hxj : x ≠ j := fun h ↦ hj_not_U (h ▸ hT₂U hx)
        have hx_ins : x ∈ insert i (insert j T₁) := heq.symm ▸ by simp [hx]
        simpa [hxi, hxj] using hx_ins
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSq, hiS, hjS⟩
      have hScard : S.card = q := (Finset.mem_powersetCard.mp hSq).2
      let T : Finset (Fin r) := (S.erase i).erase j
      have hj_Se : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, hjS⟩
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxj, hxSe⟩
        rcases Finset.mem_erase.mp hxSe with ⟨hxi, _⟩
        exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hj_Se, Finset.card_erase_of_mem hiS, hScard]
        omega
      · ext x
        by_cases hxi : x = i
        · subst hxi; simp [hiS]
        · by_cases hxj : x = j
          · subst hxj; simp [hjS]
          · simp [T, hxi, hxj]
  rw [hbij, Finset.card_powersetCard, hU_card]

private theorem sum_powersetCard_pair {r q : ℕ} (hq2 : 2 ≤ q) (b : Fin r → Fin r → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard q,
      ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), b i j) =
      (Nat.choose (r - 2) (q - 2) : ℝ) *
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), b i j := by
  rw [Finset.sum_congr rfl fun S _ ↦ sum_filter_lt_eq_sum_univ_ite S b, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_containing_pair hq2 hij]

private theorem two_mul_choose_two_nat (k : ℕ) :
    2 * Nat.choose k 2 = k * (k - 1) := by
  have hd : 2 * Nat.choose k 2 = (k - 1) * k := by
    simpa [Nat.descFactorial_succ, Nat.descFactorial_zero] using
      (Nat.descFactorial_eq_factorial_mul_choose k 2).symm
  rw [hd, Nat.mul_comm]

private theorem two_mul_choose_two_cast {k : ℕ} (hk : 2 ≤ k) :
    2 * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  have hcast : ((2 * Nat.choose k 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) :=
    congrArg Nat.cast (two_mul_choose_two_nat k)
  have hk1 : 1 ≤ k := by omega
  simpa [Nat.cast_mul, Nat.cast_sub hk1] using hcast

private theorem exists_le_of_sum_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {B : ℝ} (hsum : ∑ x ∈ s, f x ≤ (s.card : ℝ) * B) :
    ∃ x ∈ s, f x ≤ B := by
  by_contra! hgt
  have hlt := Finset.sum_lt_sum_of_nonempty hs hgt
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

/-- Averaging slice extraction: for any square-slice unimodular trilinear form $A$ on
$\ell_2^r \times \ell_2^n \times \ell_2^n$ with $n > 0$, $\|A\| \le (1 + \varepsilon) \sqrt{n}$,
and $2 \le q \le r$, there exists a $q$-element subset $S \subseteq \mathrm{Fin}\,r$ whose average
off-diagonal defect satisfies
$\frac{1}{\binom{q}{2}} \sum_{i < j \in S} \|D_{ij}\|_{\mathrm{HS}}^2 / n^3 \le
\frac{2(r + 2)}{r - 1} ((1 + \varepsilon)^4 - 1)$, and every $i \in S$ also satisfies the
square-slice diagonal bound $\|C_i\|_{\mathrm{HS}}^2 / n^3 \le (1 + \varepsilon)^2 - 1$. -/
theorem exists_slice_subset_average_pairDefect_le {r n q : ℕ}
    (hn : 0 < n) (hq2 : 2 ≤ q) (hqr : q ≤ r)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) :
    ∃ S : Finset (Fin r), S.card = q ∧
      (1 / (Nat.choose q 2 : ℝ)) *
        (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
          matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) ≤
        (2 * ((r : ℝ) + 2) / ((r : ℝ) - 1)) * ((1 + ε) ^ 4 - 1) ∧
      ∀ i ∈ S, matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 / (n : ℝ) ^ 3 ≤
        (1 + ε) ^ 2 - 1 := by
  have hr2 : 2 ≤ r := hq2.trans hqr
  have hr : 0 < r := by omega
  let b : Fin r → Fin r → ℝ := fun i j ↦
    matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3
  let Θ : ℝ := (1 + ε) ^ 4 - 1
  have hn3_pos : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  have htotal_pair : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), b i j) ≤
      (r : ℝ) * ((r : ℝ) + 2) * Θ := by
    have hsum_div : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), b i j) =
        (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2) / (n : ℝ) ^ 3 := by
      simp_rw [b, ← Finset.sum_div]
    have hpair_le_def : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2) ≤
        sliceDefect (sliceMatrix A) := by
      rw [sliceDefect_def]
      have h1 : 0 ≤ 2 * ∑ i : Fin r, matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 : 0 ≤ matrixHSNorm (∑ i : Fin r, diagDefect n (sliceMatrix A i)) ^ 2 := sq_nonneg _
      linarith
    have hdef_le := sliceDefect_le_of_norm_le hr hn hA hε
    rw [hsum_div, div_le_iff₀ hn3_pos]
    calc
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2)
        ≤ sliceDefect (sliceMatrix A) := hpair_le_def
      _ ≤ (n : ℝ) * (r : ℝ) * ((r : ℝ) + 2) * (n : ℝ) ^ 2 * Θ := hdef_le
      _ = (r : ℝ) * ((r : ℝ) + 2) * Θ * (n : ℝ) ^ 3 := by ring
  have hℱ_card : ((Finset.univ : Finset (Fin r)).powersetCard q).card = Nat.choose r q := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hℱ_ne : ((Finset.univ : Finset (Fin r)).powersetCard q).Nonempty :=
    Finset.card_pos.mp (hℱ_card ▸ Nat.choose_pos hqr)
  have hchoose_id : (Nat.choose r q : ℝ) * (Nat.choose q 2 : ℝ) =
      (Nat.choose r 2 : ℝ) * (Nat.choose (r - 2) (q - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul hq2
  have hq2_pos : 0 < (Nat.choose q 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq2)
  have hr2_pos : 0 < (Nat.choose r 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr2)
  have hr_sub_pos : 0 < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr2
    linarith
  have havg_sum :
      (∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard q,
        (1 / (Nat.choose q 2 : ℝ)) * ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), b i j) ≤
      (((Finset.univ : Finset (Fin r)).powersetCard q).card : ℝ) *
        ((2 * ((r : ℝ) + 2) / ((r : ℝ) - 1)) * Θ) := by
    have hlhs :
        (∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard q,
          (1 / (Nat.choose q 2 : ℝ)) * ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), b i j) =
        ((Nat.choose r q : ℝ) / (Nat.choose r 2 : ℝ)) *
          ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), b i j := by
      rw [← Finset.mul_sum, sum_powersetCard_pair hq2 b, ← mul_assoc]
      congr 1
      rw [one_div_mul_eq_div, div_eq_div_iff hq2_pos.ne' hr2_pos.ne']
      linarith [hchoose_id]
    have hcr2 : (Nat.choose r 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      linarith [two_mul_choose_two_cast hr2]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [hlhs, hℱ_card]
    calc
      ((Nat.choose r q : ℝ) / (Nat.choose r 2 : ℝ)) *
          (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), b i j)
        ≤ ((Nat.choose r q : ℝ) / (Nat.choose r 2 : ℝ)) *
            ((r : ℝ) * ((r : ℝ) + 2) * Θ) :=
          mul_le_mul_of_nonneg_left htotal_pair (div_nonneg (Nat.cast_nonneg _) hr2_pos.le)
      _ = (Nat.choose r q : ℝ) * ((2 * ((r : ℝ) + 2) / ((r : ℝ) - 1)) * Θ) := by
          rw [hcr2]
          field_simp [hr_pos.ne', hr_sub_pos.ne']
  rcases exists_le_of_sum_le hℱ_ne _ havg_sum with ⟨S, hSℱ, hSB⟩
  exact ⟨S, (Finset.mem_powersetCard.mp hSℱ).2, hSB,
    fun i _ ↦ spectral_slice_bound hn hA hε i⟩

end SliceSubsetExtraction

/-! ### 3. Orthogonal polar approximation and average anticommutator bound -/

section PolarAndAnticommutator

private theorem matrixHSNorm_diagonal_sq {n : ℕ} (d : Fin n → ℝ) :
    matrixHSNorm (Matrix.diagonal d) ^ 2 = ∑ i : Fin n, d i ^ 2 := by
  rw [matrixHSNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Real.norm_eq_abs, sq_abs]
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

private theorem mem_unitaryGroup_iff_mem_orthogonalGroup_real {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.unitaryGroup (Fin n) ℝ ↔ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simp only [Matrix.mem_unitaryGroup_iff]

/-- Orthogonal polar approximation in Hilbert--Schmidt norm: for every real $n \times n$ matrix
$B$, there exists an orthogonal matrix $Q \in O(n)$ satisfying
$\|B - Q\|_{\mathrm{HS}} \le \|B B^T - I_n\|_{\mathrm{HS}}$. -/
theorem exists_orthogonal_matrixHSNorm_sub_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      matrixHSNorm (B - Q) ≤ matrixHSNorm (B * Bᵀ - 1) := by
  obtain ⟨U, V, hB⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary B
  let s : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin B).singularValues i
  have hs_nonneg : ∀ i : Fin n, 0 ≤ s i := fun i ↦
    (Matrix.toEuclideanLin B).singularValues_nonneg i
  let Um : Matrix (Fin n) (Fin n) ℝ := U
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  let Q : Matrix (Fin n) (Fin n) ℝ := Um * Vm
  have hUV_unit : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := (U * V).2
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_unitaryGroup_iff_mem_orthogonalGroup_real.mp hUV_unit
  have hU_mul_tr : Um * Umᵀ = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hV_mul_tr : Vm * Vmᵀ = 1 := by
    simpa [Vm, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hUt_unit : Umᵀ ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr U.2
  have hB_eq : B = Um * Matrix.diagonal s * Vm := hB
  have hsub : B - Q = Um * Matrix.diagonal (fun i ↦ s i - 1) * Vm := by
    rw [hB_eq]
    have hdiag : Matrix.diagonal (fun i ↦ s i - 1) =
        Matrix.diagonal s - (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rw [hdiag, mul_sub, sub_mul, Matrix.mul_one]
  have hgram : B * Bᵀ - 1 = Um * Matrix.diagonal (fun i ↦ s i ^ 2 - 1) * Umᵀ := by
    have hBBt : B * Bᵀ = Um * Matrix.diagonal (fun i ↦ s i ^ 2) * Umᵀ := by
      rw [hB_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc
        Um * Matrix.diagonal s * Vm * (Vmᵀ * (Matrix.diagonal s * Umᵀ))
          = Um * Matrix.diagonal s * (Vm * Vmᵀ) * Matrix.diagonal s * Umᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Um * (Matrix.diagonal s * Matrix.diagonal s) * Umᵀ := by
              rw [hV_mul_tr, Matrix.mul_one, Matrix.mul_assoc Um]
        _ = Um * Matrix.diagonal (fun i ↦ s i ^ 2) * Umᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [sq]
    have hdiag : Matrix.diagonal (fun i ↦ s i ^ 2 - 1) =
        Matrix.diagonal (fun i ↦ s i ^ 2) - (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rw [hBBt, hdiag, mul_sub, sub_mul, Matrix.mul_one, hU_mul_tr]
  have hhs_sub : matrixHSNorm (B - Q) ^ 2 = ∑ i : Fin n, (s i - 1) ^ 2 := by
    rw [hsub, matrixHSNorm_mul_unitary _ V.2, matrixHSNorm_unitary_mul U.2,
      matrixHSNorm_diagonal_sq]
  have hhs_gram : matrixHSNorm (B * Bᵀ - 1) ^ 2 = ∑ i : Fin n, (s i ^ 2 - 1) ^ 2 := by
    rw [hgram, matrixHSNorm_mul_unitary _ hUt_unit, matrixHSNorm_unitary_mul U.2,
      matrixHSNorm_diagonal_sq]
  have hsq_le : matrixHSNorm (B - Q) ^ 2 ≤ matrixHSNorm (B * Bᵀ - 1) ^ 2 := by
    rw [hhs_sub, hhs_gram]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff : (s i ^ 2 - 1) ^ 2 - (s i - 1) ^ 2 =
        (s i * (s i - 1)) ^ 2 + 2 * s i * (s i - 1) ^ 2 := by ring
    linarith [sq_nonneg (s i * (s i - 1)), mul_nonneg (hs_nonneg i) (sq_nonneg (s i - 1))]
  exact ⟨Q, hQ_orth, nonneg_le_nonneg_of_sq_le_sq (matrixHSNorm_nonneg _)
    (by simpa [sq] using hsq_le)⟩

private theorem sum_filter_lt_reindexed {r q : ℕ} {S : Finset (Fin r)} (hScard : S.card = q)
    (g : Fin r → Fin r → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S.filter (x < ·), g x y) =
      ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (i < ·),
        g (S.orderEmbOfFin hScard i) (S.orderEmbOfFin hScard j) := by
  let e : Fin q ↪o Fin r := S.orderEmbOfFin hScard
  have hS_eq : S = Finset.univ.map e.toEmbedding := (S.map_orderEmbOfFin_univ hScard).symm
  have hfilt : ∀ i : Fin q, S.filter (e.toEmbedding i < ·) =
      (Finset.univ.filter (i < ·)).map e.toEmbedding := fun i ↦ by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hyS, hlt⟩
      rw [hS_eq, Finset.mem_map] at hyS
      rcases hyS with ⟨j, _, rfl⟩
      exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hij, rfl⟩
      exact ⟨S.orderEmbOfFin_mem hScard j, e.lt_iff_lt.mpr hij⟩
  have houter : (∑ x ∈ S, ∑ y ∈ S.filter (x < ·), g x y) =
      ∑ x ∈ Finset.univ.map e.toEmbedding, ∑ y ∈ S.filter (x < ·), g x y := by
    rw [← hS_eq]
  rw [houter, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfilt i, Finset.sum_map]
  rfl

private theorem sum_card_filter_lt_eq_choose_two {r q : ℕ} {S : Finset (Fin r)}
    (hScard : S.card = q) :
    (∑ x ∈ S, ∑ _y ∈ S.filter (x < ·), (1 : ℝ)) = (Nat.choose q 2 : ℝ) := by
  rw [sum_filter_lt_reindexed hScard (fun _ _ ↦ (1 : ℝ))]
  have hnat : (∑ i : Fin q, (Finset.univ.filter (i < ·)).card) = Nat.choose q 2 := by
    have hrev : (∑ i : Fin q, (Finset.univ.filter (· < i)).card) =
        ∑ i : Fin q, (Finset.univ.filter (i < ·)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hrow : ∀ i : Fin q,
        (Finset.univ.filter (i < ·)).card + (Finset.univ.filter (· < i)).card = q - 1 := by
      intro i
      have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
        Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
          lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      have hunion : (Finset.univ : Finset (Fin q)).erase i =
          Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt.trans or_comm
      rw [← Finset.card_union_of_disjoint hdisj, ← hunion,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h2 : 2 * (∑ i : Fin q, (Finset.univ.filter (i < ·)).card) =
        2 * Nat.choose q 2 := by
      have hsum_add : (∑ i : Fin q, (Finset.univ.filter (i < ·)).card) +
          (∑ i : Fin q, (Finset.univ.filter (· < i)).card) = q * (q - 1) := by
        rw [← Finset.sum_add_distrib]
        simp [hrow]
      have hdesc := two_mul_choose_two_nat q
      omega
    omega
  have hcast : ((∑ i : Fin q, (Finset.univ.filter (i < ·)).card : ℕ) : ℝ) =
      (Nat.choose q 2 : ℝ) := congrArg Nat.cast hnat
  simpa using hcast

/-- Average anticommutator bound for polar-approximated slices on a given $q$-element subset $S$:
for $n > 0$, $q \ge 2$, $r \ge 6$, $\varepsilon \le 1$, and $\|A\| \le (1 + \varepsilon) \sqrt{n}$,
if $S \subseteq \mathrm{Fin}\,r$ has $|S| = q$ and satisfies the average pairwise defect bound,
there exist matrices $Q_i \in O(n)$ ($i \in S$) with
$\|n^{-1/2} M_i - Q_i\|_{2,n} \le \sqrt{(1 + \varepsilon)^2 - 1}$ whose average normalized
anticommutator squared norm is at most $80 ((1 + \varepsilon)^4 - 1)$. -/
theorem exists_orthogonal_average_anticommutator_le_of_subset {r n q : ℕ}
    (hn : 0 < n) (hq2 : 2 ≤ q) (hr6 : 6 ≤ r)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε1 : ε ≤ 1) (hAε : ‖A‖ ≤ (1 + ε) * √(n : ℝ))
    {S : Finset (Fin r)} (hScard : S.card = q)
    (hSavg : (1 / (Nat.choose q 2 : ℝ)) *
      (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
        matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) ≤
      (2 * ((r : ℝ) + 2) / ((r : ℝ) - 1)) * ((1 + ε) ^ 4 - 1)) :
    ∃ Q : Fin r → Matrix (Fin n) (Fin n) ℝ,
      (∀ i ∈ S, Q i ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ i ∈ S, matrixNorm2 ((1 / √(n : ℝ)) • sliceMatrix A i - Q i) ≤ √((1 + ε) ^ 2 - 1)) ∧
      (1 / (Nat.choose q 2 : ℝ)) *
        (∑ i ∈ S, ∑ j ∈ S.filter (i < ·), matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2) ≤
        80 * ((1 + ε) ^ 4 - 1) := by
  have hr : 0 < r := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hε0 : 0 ≤ ε := eps_nonneg_of_norm_le hr hn hn hA hAε
  have hθ2_nonneg : 0 ≤ (1 + ε) ^ 2 - 1 := pow_two_sub_one_nonneg_of_nonneg hε0
  let Θ : ℝ := (1 + ε) ^ 4 - 1
  have hΘ_nonneg : 0 ≤ Θ := pow_four_sub_one_nonneg_of_nonneg hε0
  have hθ2_le_Θ : (1 + ε) ^ 2 - 1 ≤ Θ := by
    dsimp only [Θ]
    have h1 : 1 ≤ (1 + ε) ^ 2 := by nlinarith
    nlinarith
  let B : Fin r → Matrix (Fin n) (Fin n) ℝ := fun i ↦ (1 / √(n : ℝ)) • sliceMatrix A i
  let Q : Fin r → Matrix (Fin n) (Fin n) ℝ := fun i ↦
    (exists_orthogonal_matrixHSNorm_sub_le (B i)).choose
  have hQ_orth : ∀ i : Fin r, Q i ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun i ↦
    (exists_orthogonal_matrixHSNorm_sub_le (B i)).choose_spec.1
  have hQ_polar : ∀ i : Fin r, matrixHSNorm (B i - Q i) ≤ matrixHSNorm (B i * (B i)ᵀ - 1) :=
    fun i ↦ (exists_orthogonal_matrixHSNorm_sub_le (B i)).choose_spec.2
  have hB_gram : ∀ i : Fin r, B i * (B i)ᵀ - 1 =
      (1 / (n : ℝ)) • diagDefect n (sliceMatrix A i) := fun i ↦ by
    have hsq_inv : (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = 1 / (n : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
    dsimp only [B]
    rw [diagDefect_def, Matrix.transpose_smul, smul_mul_smul_comm, hsq_inv, smul_sub,
      smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]
  have hQ_err : ∀ i : Fin r, matrixNorm2 (B i - Q i) ≤ √((1 + ε) ^ 2 - 1) := fun i ↦ by
    have hle_n2 : matrixNorm2 (B i - Q i) ≤ matrixNorm2 (B i * (B i)ᵀ - 1) := by
      rw [matrixNorm2_def, matrixNorm2_def]
      exact div_le_div_of_nonneg_right (hQ_polar i) (Real.sqrt_nonneg _)
    have hgram_sq : matrixNorm2 (B i * (B i)ᵀ - 1) ^ 2 =
        matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 / (n : ℝ) ^ 3 := by
      rw [hB_gram i, matrixNorm2_smul, mul_pow, matrixNorm2_sq, Fintype.card_fin, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hn_pos)]
      field_simp [hn_pos.ne']
    have hsq_le : matrixNorm2 (B i * (B i)ᵀ - 1) ^ 2 ≤ √((1 + ε) ^ 2 - 1) ^ 2 := by
      rw [hgram_sq, Real.sq_sqrt hθ2_nonneg]
      exact spectral_slice_bound hn hA hAε i
    exact hle_n2.trans (nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
      (by simpa [sq] using hsq_le))
  have hQ_err_Θ : ∀ i : Fin r, matrixNorm2 (B i - Q i) ≤ √Θ := fun i ↦
    (hQ_err i).trans (Real.sqrt_le_sqrt hθ2_le_Θ)
  have hB_op : ∀ i : Fin r, matrixOpNorm (B i) ≤ 2 := fun i ↦ by
    dsimp only [B]
    rw [matrixOpNorm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsqrt_n_pos)]
    calc
      (1 / √(n : ℝ)) * matrixOpNorm (sliceMatrix A i)
        ≤ (1 / √(n : ℝ)) * ‖A‖ :=
          mul_le_mul_of_nonneg_left (matrixOpNorm_sliceMatrix_le_norm A i) (by positivity)
      _ ≤ (1 / √(n : ℝ)) * ((1 + ε) * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left hAε (by positivity)
      _ = 1 + ε := by field_simp [hsqrt_n_pos.ne']
      _ ≤ 2 := by linarith
  have hQt_op : ∀ j : Fin r, matrixOpNorm (Q j)ᵀ = 1 := fun j ↦ by
    have hQu : Q j ∈ Matrix.unitaryGroup (Fin n) ℝ :=
      mem_unitaryGroup_iff_mem_orthogonalGroup_real.mpr (hQ_orth j)
    rw [matrixOpNorm_transpose]
    exact matrixOpNorm_of_mem_unitaryGroup hQu
  have hprod_err : ∀ i j : Fin r,
      matrixNorm2 (Q i * (Q j)ᵀ - B i * (B j)ᵀ) ≤
        matrixNorm2 (B i - Q i) + 2 * matrixNorm2 (B j - Q j) := fun i j ↦ by
    have hsplit : Q i * (Q j)ᵀ - B i * (B j)ᵀ =
        (Q i - B i) * (Q j)ᵀ + B i * (Q j - B j)ᵀ := by
      rw [Matrix.transpose_sub, sub_mul, mul_sub]
      abel
    have h1 : matrixNorm2 ((Q i - B i) * (Q j)ᵀ) ≤ matrixNorm2 (B i - Q i) := calc
      matrixNorm2 ((Q i - B i) * (Q j)ᵀ) ≤ matrixNorm2 (Q i - B i) * matrixOpNorm (Q j)ᵀ :=
        matrixNorm2_mul_le_norm2_mul_opNorm _ _
      _ = matrixNorm2 (B i - Q i) := by rw [hQt_op j, mul_one, matrixNorm2_sub_comm]
    have h2 : matrixNorm2 (B i * (Q j - B j)ᵀ) ≤ 2 * matrixNorm2 (B j - Q j) := calc
      matrixNorm2 (B i * (Q j - B j)ᵀ) ≤ matrixOpNorm (B i) * matrixNorm2 (Q j - B j)ᵀ :=
        matrixNorm2_mul_le_opNorm_mul_norm2 _ _
      _ = matrixOpNorm (B i) * matrixNorm2 (B j - Q j) := by
        rw [matrixNorm2_transpose, matrixNorm2_sub_comm]
      _ ≤ 2 * matrixNorm2 (B j - Q j) :=
        mul_le_mul_of_nonneg_right (hB_op i) (matrixNorm2_nonneg _)
    rw [hsplit]
    exact (matrixNorm2_add_le _ _).trans (add_le_add h1 h2)
  have hpair_polar : ∀ i j : Fin r,
      matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2 ≤
        2 * (matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) +
          72 * Θ := fun i j ↦ by
    let Uij := B i * (B j)ᵀ + B j * (B i)ᵀ
    let Vij := Q i * (Q j)ᵀ + Q j * (Q i)ᵀ
    have hdiff_eq : Vij - Uij =
        (Q i * (Q j)ᵀ - B i * (B j)ᵀ) + (Q j * (Q i)ᵀ - B j * (B i)ᵀ) := by
      dsimp only [Uij, Vij]
      abel
    have hdiff_le : matrixNorm2 (Vij - Uij) ≤ 6 * √Θ := calc
      matrixNorm2 (Vij - Uij)
        ≤ matrixNorm2 (Q i * (Q j)ᵀ - B i * (B j)ᵀ) +
            matrixNorm2 (Q j * (Q i)ᵀ - B j * (B i)ᵀ) := by
          rw [hdiff_eq]
          exact matrixNorm2_add_le _ _
      _ ≤ (matrixNorm2 (B i - Q i) + 2 * matrixNorm2 (B j - Q j)) +
            (matrixNorm2 (B j - Q j) + 2 * matrixNorm2 (B i - Q i)) :=
          add_le_add (hprod_err i j) (hprod_err j i)
      _ = 3 * (matrixNorm2 (B i - Q i) + matrixNorm2 (B j - Q j)) := by ring
      _ ≤ 3 * (√Θ + √Θ) := by linarith [hQ_err_Θ i, hQ_err_Θ j]
      _ = 6 * √Θ := by ring
    have hv_le : matrixNorm2 Vij ≤ matrixNorm2 Uij + 6 * √Θ := by
      have heq : Vij = Uij + (Vij - Uij) := (add_sub_cancel Uij Vij).symm
      have htri : matrixNorm2 Vij ≤ matrixNorm2 Uij + matrixNorm2 (Vij - Uij) := by
        conv_lhs => rw [heq]
        exact matrixNorm2_add_le _ _
      linarith
    have hv_sq : matrixNorm2 Vij ^ 2 ≤ 2 * matrixNorm2 Uij ^ 2 + 72 * Θ := by
      have h1 : matrixNorm2 Vij ^ 2 ≤ (matrixNorm2 Uij + 6 * √Θ) ^ 2 :=
        pow_le_pow_left₀ (matrixNorm2_nonneg Vij) hv_le 2
      have h2 : (matrixNorm2 Uij + 6 * √Θ) ^ 2 ≤ 2 * matrixNorm2 Uij ^ 2 + 2 * (6 * √Θ) ^ 2 := by
        linarith [sq_nonneg (matrixNorm2 Uij - 6 * √Θ)]
      have h3 : 2 * (6 * √Θ) ^ 2 = 72 * Θ := by
        rw [mul_pow, Real.sq_sqrt hΘ_nonneg]
        ring
      linarith
    have hu_sq : matrixNorm2 Uij ^ 2 =
        matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3 := by
      have hsq_inv : (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = 1 / (n : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      have hU_eq : Uij = (1 / (n : ℝ)) • pairDefect (sliceMatrix A i) (sliceMatrix A j) := by
        dsimp only [Uij, B]
        rw [pairDefect_def, Matrix.transpose_smul, Matrix.transpose_smul, smul_mul_smul_comm,
          smul_mul_smul_comm, hsq_inv, smul_add]
      rw [hU_eq, matrixNorm2_smul, mul_pow, matrixNorm2_sq, Fintype.card_fin, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hn_pos)]
      field_simp [hn_pos.ne']
    rwa [hu_sq] at hv_sq
  refine ⟨Q, fun i _ ↦ hQ_orth i, fun i _ ↦ hQ_err i, ?_⟩
  have hq2_pos : 0 < (Nat.choose q 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq2)
  have hsum_le : (∑ i ∈ S, ∑ j ∈ S.filter (i < ·), matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2) ≤
      2 * (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
        matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) +
      (Nat.choose q 2 : ℝ) * (72 * Θ) := by
    calc
      (∑ i ∈ S, ∑ j ∈ S.filter (i < ·), matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2)
        ≤ ∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
            (2 * (matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 /
              (n : ℝ) ^ 3) + 72 * Θ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_polar i j
      _ = 2 * (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
            matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) +
          ∑ i ∈ S, ∑ _j ∈ S.filter (i < ·), (72 * Θ) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
            matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) +
          (Nat.choose q 2 : ℝ) * (72 * Θ) := by
          have hconst : (∑ i ∈ S, ∑ _j ∈ S.filter (i < ·), (72 * Θ)) =
              (∑ i ∈ S, ∑ _j ∈ S.filter (i < ·), (1 : ℝ)) * (72 * Θ) := by
            simp_rw [Finset.sum_mul, one_mul]
          rw [hconst, sum_card_filter_lt_eq_choose_two hScard]
  have hr_ge6 : (6 : ℝ) ≤ r := Nat.cast_le.mpr hr6
  have hr_sub_pos : 0 < (r : ℝ) - 1 := by linarith
  have hfrac_le : 4 * ((r : ℝ) + 2) / ((r : ℝ) - 1) ≤ 8 := by
    rw [div_le_iff₀ hr_sub_pos]
    linarith
  calc
    (1 / (Nat.choose q 2 : ℝ)) *
        (∑ i ∈ S, ∑ j ∈ S.filter (i < ·), matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2)
      ≤ (1 / (Nat.choose q 2 : ℝ)) *
          (2 * (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
            matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3) +
          (Nat.choose q 2 : ℝ) * (72 * Θ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * ((1 / (Nat.choose q 2 : ℝ)) *
          (∑ i ∈ S, ∑ j ∈ S.filter (i < ·),
            matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 / (n : ℝ) ^ 3)) +
        72 * Θ := by
        field_simp [hq2_pos.ne']
    _ ≤ 2 * ((2 * ((r : ℝ) + 2) / ((r : ℝ) - 1)) * Θ) + 72 * Θ := by
        linarith
    _ = (4 * ((r : ℝ) + 2) / ((r : ℝ) - 1) + 72) * Θ := by ring
    _ ≤ 80 * Θ := by
        have h80 : 4 * ((r : ℝ) + 2) / ((r : ℝ) - 1) + 72 ≤ 80 := by linarith
        exact mul_le_mul_of_nonneg_right h80 hΘ_nonneg

/-- `Fin q`-indexed orthogonal polar extraction: for $n > 0$, $2 \le q \le r$, $r \ge 6$,
$\varepsilon \le 1$, and any unimodular trilinear form $A$ on
$\ell_2^r \times \ell_2^n \times \ell_2^n$ satisfying $\|A\| \le (1 + \varepsilon) \sqrt{n}$,
there exist $q$ orthogonal matrices $Q_1, \dots, Q_q \in O(n)$ approximating normalized slices of
$A$ within $\sqrt{(1 + \varepsilon)^2 - 1}$ in $\|\cdot\|_{2,n}$ whose average normalized
anticommutator squared norm is at most $80 ((1 + \varepsilon)^4 - 1)$. -/
theorem exists_orthogonal_fin_average_anticommutator_le {r n q : ℕ}
    (hn : 0 < n) (hq2 : 2 ≤ q) (hqr : q ≤ r) (hr6 : 6 ≤ r)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A)
    {ε : ℝ} (hε1 : ε ≤ 1) (hAε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) :
    ∃ Q : Fin q → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, Q i ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ i, ∃ k : Fin r,
        matrixNorm2 ((1 / √(n : ℝ)) • sliceMatrix A k - Q i) ≤ √((1 + ε) ^ 2 - 1)) ∧
      (1 / (Nat.choose q 2 : ℝ)) *
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (i < ·),
          matrixNorm2 (Q i * (Q j)ᵀ + Q j * (Q i)ᵀ) ^ 2) ≤
        80 * ((1 + ε) ^ 4 - 1) := by
  obtain ⟨S, hScard, hSavg, -⟩ :=
    exists_slice_subset_average_pairDefect_le hn hq2 hqr hA hAε
  obtain ⟨Q₀, hQ₀_orth, hQ₀_err, hQ₀_anti⟩ :=
    exists_orthogonal_average_anticommutator_le_of_subset hn hq2 hr6 hA hε1 hAε hScard hSavg
  let e : Fin q ↪o Fin r := S.orderEmbOfFin hScard
  refine ⟨fun i ↦ Q₀ (e i), fun i ↦ hQ₀_orth (e i) (S.orderEmbOfFin_mem hScard i),
    fun i ↦ ⟨e i, hQ₀_err (e i) (S.orderEmbOfFin_mem hScard i)⟩, ?_⟩
  rwa [← sum_filter_lt_reindexed hScard
    (fun x y ↦ matrixNorm2 (Q₀ x * (Q₀ y)ᵀ + Q₀ y * (Q₀ x)ᵀ) ^ 2)]

end PolarAndAnticommutator

end Papers.arxiv_2608_08246
