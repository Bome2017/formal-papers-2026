module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.VectorSpencer
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice

/-!
# Core Discrepancy Definitions and Hadamard/Sylvester Bounds

Foundational definitions, analytic/topological APIs, and introductory Hadamard and Sylvester
bounds for Victor Reis and Zhao Song, *Three Standard Deviations Suffice While One Does Not*
(`arXiv:2609.34471v1`, Section 1), proved under standard Lean axioms.

## Main declarations

- **Discrepancy & cube matrices**: `matrixDisc`, `matrixDisc_le_iff`, `lt_matrixDisc_iff`,
  `continuous_matrixDisc`, `IsCubeMatrix`, `isCompact_isCubeMatrix`.
- **Extremal ratios & geometry**: `maxSignDiscRatio` ($D_n^\pm$), `maxCubeDiscRatio` ($D_n$),
  `maxCubeDiscRatio_le_six`, `delta` ($2^{-22}$), `replaceCols`, `euclidNorm`, `euclidDistSet`,
  `convexOn_euclidDistSet`.
- **Hadamard & Sylvester bounds**: `hadamard_norm_mulVec_ge_sqrt`, `sylvester_even_pow_eigenvector`,
  `matrixDisc_sylvesterMatrix_two_mul`, `matrixDisc_sylvesterMatrix_one`, `modifiedSylvesterEight`,
  `matrixDisc_modifiedSylvesterEight`.

## Source correspondence

Section 1 (lines 72–113) of `zhao_victor_spencer_single.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34471

/-! ### 1. Matrix Discrepancy and Cube Matrices -/

section MatrixDisc

/-- The $\ell_\infty$ discrepancy $\mathrm{disc}(A) := \min_{x \in \{-1, 1\}^n} \|Ax\|_\infty$. -/
noncomputable def matrixDisc {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  sInf ((fun x : Discrepancy.SignVec (Fin n) ↦ ‖A.mulVec (x : Fin n → ℝ)‖) '' Set.univ)

/-- Explicit definitional formula for `matrixDisc`. -/
lemma matrixDisc_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : matrixDisc A =
    sInf ((fun x : Discrepancy.SignVec (Fin n) ↦ ‖A.mulVec (x : Fin n → ℝ)‖) '' Set.univ) := rfl

private lemma matrixDisc_eq_inf' {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    matrixDisc A = Finset.univ.inf' Finset.univ_nonempty
      (fun b : Fin n → Bool ↦ ‖A.mulVec (Discrepancy.signVecOfBool b)‖) := by
  rw [matrixDisc_def, Finset.inf'_eq_csInf_image]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_univ]
  exact ⟨fun ⟨x, hx⟩ ↦ let ⟨b, hb⟩ := Discrepancy.exists_bool_eq_signVecOfBool x.2; ⟨b, hb ▸ hx⟩,
    fun ⟨b, hb⟩ ↦ ⟨Discrepancy.signVecEquiv b, hb⟩⟩

/-- Matrix discrepancy is always nonnegative. -/
lemma matrixDisc_nonneg {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ matrixDisc A :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- Attainment of the minimum in `matrixDisc` by a sign vector in `Discrepancy.SignVec`. -/
theorem exists_signVec_norm_mulVec_eq_matrixDisc {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    ∃ x : Discrepancy.SignVec (Fin n), ‖A.mulVec (x : Fin n → ℝ)‖ = matrixDisc A := by
  rw [matrixDisc_eq_inf']
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun b : Fin n → Bool ↦ ‖A.mulVec (Discrepancy.signVecOfBool b)‖)
  exact ⟨Discrepancy.signVecEquiv b, hb.symm⟩

/-- Every sign vector `x` upper-bounds `matrixDisc A` by `‖A.mulVec x‖`. -/
lemma matrixDisc_le_norm_mulVec {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) : matrixDisc A ≤ ‖A.mulVec x‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _⟩ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩

/-- For `0 ≤ c`, `matrixDisc A ≤ c` iff some sign vector `x` has `|A.mulVec x i| ≤ c`. -/
lemma matrixDisc_le_iff {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    matrixDisc A ≤ c ↔
      ∃ x : Fin n → ℝ, Discrepancy.IsSignVector x ∧ ∀ i : Fin d, |A.mulVec x i| ≤ c := by
  refine ⟨fun hle ↦ ?_, fun ⟨x, hx, hbound⟩ ↦ (matrixDisc_le_norm_mulVec A hx).trans <| by
      simpa only [pi_norm_le_iff_of_nonneg hc, Real.norm_eq_abs] using hbound⟩
  obtain ⟨x, hx⟩ := exists_signVec_norm_mulVec_eq_matrixDisc A
  exact ⟨x.1, x.2, by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hc).mp (hx.le.trans hle)⟩

/-- For `0 ≤ c`, `c < matrixDisc A` iff every sign vector `x` gives `c < |A.mulVec x i|`. -/
lemma lt_matrixDisc_iff {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    c < matrixDisc A ↔
      ∀ x : Fin n → ℝ, Discrepancy.IsSignVector x → ∃ i : Fin d, c < |A.mulVec x i| := by
  rw [← not_le, matrixDisc_le_iff hc]; push Not; rfl

/-- `matrixDisc` is continuous in the matrix `A`. -/
@[continuity, fun_prop] lemma continuous_matrixDisc {d n : ℕ} : Continuous (@matrixDisc d n) := by
  rw [show (@matrixDisc d n) = fun A ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun b : Fin n → Bool ↦ ‖A.mulVec (Discrepancy.signVecOfBool b)‖) from
    funext matrixDisc_eq_inf']
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun b _ ↦
    (Continuous.matrix_mulVec continuous_id continuous_const).norm

end MatrixDisc

section CubeMatrix

/-- A real matrix belongs to $[-1, 1]^{d \times n}$ iff every entry lies in `Set.Icc (-1) 1`. -/
def IsCubeMatrix {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1

/-- Explicit definitional formula for `IsCubeMatrix`. -/
lemma isCubeMatrix_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    IsCubeMatrix A = (∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1) := rfl

@[simp, grind =] lemma isCubeMatrix_iff {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} :
    IsCubeMatrix A ↔ ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Entrywise absolute-value characterization of `IsCubeMatrix`. -/
lemma isCubeMatrix_iff_abs_le_one {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} :
    IsCubeMatrix A ↔ ∀ i j, |A i j| ≤ 1 := by simp only [isCubeMatrix_iff, Set.mem_Icc, abs_le]

/-- Every `±1`-matrix is a cube matrix. -/
lemma IsCubeMatrix.of_isPmOne {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} (hA : A.IsPmOne) :
    IsCubeMatrix A := fun i j ↦ by rcases hA i j with h | h <;> simp [h]

/-- The set of `d × n` cube matrices `[-1, 1]^{d × n}` is compact. -/
lemma isCompact_isCubeMatrix (d n : ℕ) :
    IsCompact {A : Matrix (Fin d) (Fin n) ℝ | IsCubeMatrix A} :=
  isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc

/-- The set of `d × n` cube matrices is nonempty (witnessed by `0`). -/
lemma nonempty_isCubeMatrix (d n : ℕ) : {A : Matrix (Fin d) (Fin n) ℝ | IsCubeMatrix A}.Nonempty :=
  ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

end CubeMatrix

/-! ### 2. Extremal Discrepancy Ratios `D_n^±` and `D_n` -/

section ExtremalRatios

/-- Extremal sign-matrix discrepancy ratio $D_n^\pm := \max_{A \in \{-1, 1\}^{n \times n}}
\mathrm{disc}(A) / \sqrt{n}$. -/
noncomputable def maxSignDiscRatio (n : ℕ) : ℝ :=
  sSup ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixDisc A / Real.sqrt n) '' {A | A.IsPmOne})

/-- Extremal cube-matrix discrepancy ratio $D_n := \max_{A \in [-1, 1]^{n \times n}}
\mathrm{disc}(A) / \sqrt{n}$. -/
noncomputable def maxCubeDiscRatio (n : ℕ) : ℝ :=
  sSup ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixDisc A / Real.sqrt n) '' {A | IsCubeMatrix A})

/-- Explicit definitional formula for `maxSignDiscRatio`. -/
lemma maxSignDiscRatio_def (n : ℕ) : maxSignDiscRatio n =
    sSup ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixDisc A / Real.sqrt n) '' {A | A.IsPmOne}) :=
  rfl

/-- Explicit definitional formula for `maxCubeDiscRatio`. -/
lemma maxCubeDiscRatio_def (n : ℕ) : maxCubeDiscRatio n = sSup
    ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixDisc A / Real.sqrt n) '' {A | IsCubeMatrix A}) :=
  rfl

private def pmOneOfBool {n : ℕ} (B : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if B i j then 1 else -1
private lemma isPmOne_pmOneOfBool {n : ℕ} (B : Fin n → Fin n → Bool) : (pmOneOfBool B).IsPmOne :=
  fun i j ↦ by dsimp only [pmOneOfBool, Matrix.of_apply]; split_ifs <;> simp
private lemma set_isPmOne_eq_range (n : ℕ) :
    {A : Matrix (Fin n) (Fin n) ℝ | A.IsPmOne} = Set.range (pmOneOfBool (n := n)) := by
  classical
  ext A; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun hA ↦ ⟨fun i j ↦ decide (A i j = 1), Matrix.ext fun i j ↦ by
      rcases hA i j with h | h <;> norm_num [pmOneOfBool, h]⟩,
    fun ⟨B, hB⟩ ↦ hB ▸ isPmOne_pmOneOfBool B⟩
private lemma bddAbove_signDiscRatio_image (n : ℕ) : BddAbove
    ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixDisc A / Real.sqrt n) '' {A | A.IsPmOne}) := by
  rw [set_isPmOne_eq_range n, ← Set.range_comp]; exact (Set.finite_range _).bddAbove
private lemma bddAbove_cubeDiscRatio_image (n : ℕ) : BddAbove
    ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixDisc A / Real.sqrt n) '' {A | IsCubeMatrix A}) :=
  ((isCompact_isCubeMatrix n n).image (continuous_matrixDisc.div_const _)).bddAbove

/-- `maxSignDiscRatio n` is nonnegative. -/
lemma maxSignDiscRatio_nonneg (n : ℕ) : 0 ≤ maxSignDiscRatio n :=
  Real.sSup_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ div_nonneg (matrixDisc_nonneg A) (Real.sqrt_nonneg n)

/-- `maxCubeDiscRatio n` is nonnegative. -/
lemma maxCubeDiscRatio_nonneg (n : ℕ) : 0 ≤ maxCubeDiscRatio n :=
  Real.sSup_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ div_nonneg (matrixDisc_nonneg A) (Real.sqrt_nonneg n)

/-- Every `±1`-matrix has discrepancy ratio at most `maxSignDiscRatio n`. -/
lemma div_sqrt_le_maxSignDiscRatio {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsPmOne) :
    matrixDisc A / Real.sqrt n ≤ maxSignDiscRatio n :=
  le_csSup (bddAbove_signDiscRatio_image n) ⟨A, hA, rfl⟩

/-- Every cube matrix has discrepancy ratio at most `maxCubeDiscRatio n`. -/
lemma div_sqrt_le_maxCubeDiscRatio {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCubeMatrix A) :
    matrixDisc A / Real.sqrt n ≤ maxCubeDiscRatio n :=
  le_csSup (bddAbove_cubeDiscRatio_image n) ⟨A, hA, rfl⟩

/-- Extremal sign discrepancy ratio is bounded above by cube ratio: $D_n^\pm \le D_n$. -/
lemma maxSignDiscRatio_le_maxCubeDiscRatio (n : ℕ) : maxSignDiscRatio n ≤ maxCubeDiscRatio n :=
  csSup_le_csSup (bddAbove_cubeDiscRatio_image n)
    ⟨_, ⟨pmOneOfBool (fun _ _ ↦ true), isPmOne_pmOneOfBool _, rfl⟩⟩
    (Set.image_mono fun _ hA ↦ IsCubeMatrix.of_isPmOne hA)

/-- Attainment of `maxSignDiscRatio n` by a `±1`-matrix. -/
theorem exists_isPmOne_div_sqrt_eq_maxSignDiscRatio (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsPmOne ∧ matrixDisc A / Real.sqrt n = maxSignDiscRatio n := by
  obtain ⟨B, hB⟩ : maxSignDiscRatio n ∈ Set.range (fun B : Fin n → Fin n → Bool ↦
      matrixDisc (pmOneOfBool B) / Real.sqrt n) := by
    rw [maxSignDiscRatio_def, set_isPmOne_eq_range n, ← Set.range_comp]
    exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)
  exact ⟨pmOneOfBool B, isPmOne_pmOneOfBool B, hB⟩

/-- Attainment of `maxCubeDiscRatio n` by a cube matrix. -/
theorem exists_isCubeMatrix_div_sqrt_eq_maxCubeDiscRatio (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsCubeMatrix A ∧ matrixDisc A / Real.sqrt n = maxCubeDiscRatio n :=
  ((isCompact_isCubeMatrix n n).image (continuous_matrixDisc.div_const _)).isClosed.csSup_mem
    ((nonempty_isCubeMatrix n n).image _) (bddAbove_cubeDiscRatio_image n)

/-- Spencer's six standard deviations upper bound: $D_n \le 6$ for all $n \in \mathbb{N}$. -/
theorem maxCubeDiscRatio_le_six (n : ℕ) : maxCubeDiscRatio n ≤ 6 := by
  rw [maxCubeDiscRatio_def]; refine csSup_le ((nonempty_isCubeMatrix n n).image _) ?_
  rintro _ ⟨A, hA, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨x, hx, hbound⟩ :=
      Discrepancy.spencer_six_standard_deviations hn A (isCubeMatrix_iff_abs_le_one.mp hA)
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr
      ((matrixDisc_le_iff (by positivity)).mpr ⟨x, hx, fun i ↦ by
        simpa only [Matrix.mulVec, dotProduct, mul_comm (A i _)] using hbound i⟩)

/-- Spencer's six standard deviations upper bound for sign matrices: $D_n^\pm \le 6$. -/
theorem maxSignDiscRatio_le_six (n : ℕ) : maxSignDiscRatio n ≤ 6 :=
  (maxSignDiscRatio_le_maxCubeDiscRatio n).trans (maxCubeDiscRatio_le_six n)

end ExtremalRatios

/-! ### 3. Constants, Column Replacement, and Euclidean Distance -/

section ConstantsAndReplaceCols

/-- Fixed column replacement fraction $\delta := 2^{-22}$. -/
noncomputable def delta : ℝ := (2 : ℝ) ^ (-22 : ℤ)

/-- Explicit definitional formula for `delta`. -/
lemma delta_def : delta = (2 : ℝ) ^ (-22 : ℤ) := rfl

/-- `delta` is strictly positive. -/
lemma delta_pos : 0 < delta := by rw [delta_def]; positivity

/-- Inverse-power expression `delta = ((2 : ℝ) ^ 22)⁻¹`. -/
lemma delta_eq_inv_pow : delta = ((2 : ℝ) ^ 22)⁻¹ := by rw [delta_def]; norm_num

/-- Replaces the columns of `H₀` indexed by `S` with the corresponding columns from `R`. -/
def replaceCols {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (R : Fin n × S → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hj : j ∈ S then R (i, ⟨j, hj⟩) else H₀ i j

/-- Explicit definitional formula for `replaceCols`. -/
lemma replaceCols_def {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (R : Fin n × S → ℝ) :
    replaceCols H₀ S R = Matrix.of fun i j ↦ if hj : j ∈ S then R (i, ⟨j, hj⟩) else H₀ i j := rfl

@[simp] lemma replaceCols_apply_of_mem {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin n)} (R : Fin n × S → ℝ) (i : Fin n) {j : Fin n} (hj : j ∈ S) :
    replaceCols H₀ S R i j = R (i, ⟨j, hj⟩) := by simp [replaceCols_def, hj]

@[simp] lemma replaceCols_apply_of_notMem {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin n)} (R : Fin n × S → ℝ) (i : Fin n) {j : Fin n} (hj : j ∉ S) :
    replaceCols H₀ S R i j = H₀ i j := by simp [replaceCols_def, hj]

/-- Replacing columns of a `±1`-matrix with a `±1`-valued array produces a `±1`-matrix. -/
lemma isPmOne_replaceCols {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℝ} {S : Finset (Fin n)}
    {R : Fin n × S → ℝ} (hH₀ : H₀.IsPmOne) (hR : Discrepancy.IsSignVector R) :
    (replaceCols H₀ S R).IsPmOne := fun i j ↦ by
  by_cases hj : j ∈ S
  · simpa [hj] using hR (i, ⟨j, hj⟩)
  · simpa [hj] using hH₀ i j

end ConstantsAndReplaceCols

section EuclidDist

/-- Euclidean ($\ell_2$) norm on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

/-- Explicit definitional formula for `euclidNorm`. -/
lemma euclidNorm_def {d : ℕ} (x : Fin d → ℝ) : euclidNorm x = ‖WithLp.toLp 2 x‖ := rfl

/-- Squared Euclidean norm equals the sum of squared coordinates. -/
lemma euclidNorm_sq {d : ℕ} (x : Fin d → ℝ) : euclidNorm x ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [euclidNorm_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]

/-- `euclidNorm` is always nonnegative. -/
lemma euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x := norm_nonneg _

/-- Euclidean distance from a point `x : Fin d → ℝ` to a subset `K ⊆ Fin d → ℝ`. -/
noncomputable def euclidDistSet {d : ℕ} (x : Fin d → ℝ) (K : Set (Fin d → ℝ)) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' K)

/-- Explicit definitional formula for `euclidDistSet`. -/
lemma euclidDistSet_def {d : ℕ} (x : Fin d → ℝ) (K : Set (Fin d → ℝ)) :
    euclidDistSet x K = Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' K) := rfl

/-- `euclidDistSet` is always nonnegative. -/
lemma euclidDistSet_nonneg {d : ℕ} (x : Fin d → ℝ) (K : Set (Fin d → ℝ)) : 0 ≤ euclidDistSet x K :=
  Metric.infDist_nonneg

private noncomputable abbrev toLp2 (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm

/-- `euclidDistSet · K` is continuous on `Fin d → ℝ`. -/
@[continuity, fun_prop] lemma continuous_euclidDistSet {d : ℕ} (K : Set (Fin d → ℝ)) :
    Continuous (fun x : Fin d → ℝ ↦ euclidDistSet x K) :=
  (Metric.continuous_infDist_pt (WithLp.toLp 2 '' K)).comp (toLp2 d).continuous

/-- For a nonempty closed set `K`, `euclidDistSet x K = 0` iff `x ∈ K`. -/
lemma euclidDistSet_eq_zero_iff_mem {d : ℕ} {x : Fin d → ℝ} {K : Set (Fin d → ℝ)}
    (hK : IsClosed K) (hne : K.Nonempty) : euclidDistSet x K = 0 ↔ x ∈ K := by
  have hclosed : IsClosed (WithLp.toLp 2 '' K) := (show WithLp.toLp 2 '' K = (toLp2 d).symm ⁻¹' K
    from Set.ext fun _ ↦ ⟨fun ⟨_, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦ ⟨(toLp2 d).symm _, hz, rfl⟩⟩) ▸
      hK.preimage (toLp2 d).symm.continuous
  rw [euclidDistSet_def, ← hclosed.mem_iff_infDist_zero (hne.image _)]
  exact (toLp2 d).injective.mem_set_image

/-- Distance to a set is bounded above by the Euclidean distance to any member `y ∈ K`. -/
lemma euclidDistSet_le_euclidNorm_sub {d : ℕ} {x y : Fin d → ℝ} {K : Set (Fin d → ℝ)}
    (hy : y ∈ K) : euclidDistSet x K ≤ euclidNorm (x - y) := by
  rw [euclidDistSet_def, euclidNorm_def]
  exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)).trans_eq (by
    change dist (toLp2 d x) (toLp2 d y) = ‖toLp2 d (x - y)‖; rw [dist_eq_norm, ← (toLp2 d).map_sub])

/-- Euclidean set-distance is 1-Lipschitz with respect to `euclidNorm`. -/
lemma abs_euclidDistSet_sub_le {d : ℕ} (x y : Fin d → ℝ) (K : Set (Fin d → ℝ)) :
    |euclidDistSet x K - euclidDistSet y K| ≤ euclidNorm (x - y) := by
  have hd : dist (toLp2 d x) (toLp2 d y) = euclidNorm (x - y) := by
    change dist (toLp2 d x) (toLp2 d y) = ‖toLp2 d (x - y)‖; rw [dist_eq_norm, ← (toLp2 d).map_sub]
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (hd ▸ Metric.infDist_le_infDist_add_dist),
     sub_le_iff_le_add'.mpr (by rw [← hd, dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩

/-- For any nonempty convex set `K`, `x ↦ euclidDistSet x K` is convex on `Set.univ`. -/
theorem convexOn_euclidDistSet {d : ℕ} {K : Set (Fin d → ℝ)} (hK : Convex ℝ K)
    (hne : K.Nonempty) : ConvexOn ℝ Set.univ (fun x : Fin d → ℝ ↦ euclidDistSet x K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show a = 1 by linarith]; simp
  have hpair : ∀ z₁ ∈ K, ∀ z₂ ∈ K, euclidDistSet (a • x + b • y) K ≤
      a * dist (WithLp.toLp 2 x) (WithLp.toLp 2 z₁) +
        b * dist (WithLp.toLp 2 y) (WithLp.toLp 2 z₂) := fun z₁ hz₁ z₂ hz₂ ↦ by
    refine (euclidDistSet_le_euclidNorm_sub (hK hz₁ hz₂ ha hb hab)).trans ?_
    rw [euclidNorm_def, show WithLp.toLp 2 ((a • x + b • y) - (a • z₁ + b • z₂)) =
        a • (toLp2 d x - toLp2 d z₁) + b • (toLp2 d y - toLp2 d z₂) from by
      change toLp2 d _ = _; simp only [map_sub, map_add, map_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      dist_eq_norm, dist_eq_norm]; rfl
  have hfix : ∀ z₂ ∈ K, euclidDistSet (a • x + b • y) K -
      b * dist (WithLp.toLp 2 y) (WithLp.toLp 2 z₂) ≤ a * euclidDistSet x K := fun z₂ hz₂ ↦
    ((div_le_iff₀ ha_pos).mp <| (Metric.le_infDist (hne.image _)).mpr fun _ ⟨z₁, hz₁, hz⟩ ↦ by
      rw [← hz, div_le_iff₀ ha_pos]; linarith [hpair z₁ hz₁ z₂ hz₂]).trans_eq (mul_comm _ _)
  have hsub : euclidDistSet (a • x + b • y) K - a * euclidDistSet x K ≤ b * euclidDistSet y K :=
    ((div_le_iff₀ hb_pos).mp <| (Metric.le_infDist (hne.image (WithLp.toLp 2))).mpr
      fun _ ⟨z₂, hz₂, hz⟩ ↦ by rw [← hz, div_le_iff₀ hb_pos]; linarith [hfix z₂ hz₂]).trans_eq
      (mul_comm _ _)
  change euclidDistSet (a • x + b • y) K ≤ a * euclidDistSet x K + b * euclidDistSet y K; linarith

end EuclidDist

/-! ### 4. Introduction Hadamard and Sylvester Results -/

section HadamardAndSylvester

/-- Olson–Spencer Parseval lower bound: for `1 ≤ n`, any real Hadamard matrix `H` and sign
vector `x` satisfy `Real.sqrt n ≤ ‖H.mulVec x‖`. -/
theorem hadamard_norm_mulVec_ge_sqrt {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHadamard) {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    Real.sqrt n ≤ ‖H.mulVec x‖ := by
  obtain ⟨i, hi⟩ := Discrepancy.hadamard_discrepancy_ge_sqrt hn hH hx
  have hmul : H.mulVec x i = ∑ j : Fin n, x j * H i j := by
    simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact hi.trans ((by rw [hmul, Real.norm_eq_abs] : |∑ j, x j * H i j| = ‖H.mulVec x i‖) ▸
    norm_le_pi_norm (H.mulVec x) i)

/-- Every real Hadamard matrix of order `n ≥ 1` has discrepancy at least `Real.sqrt n`. -/
theorem sqrt_le_matrixDisc_of_isHadamard {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHadamard) : Real.sqrt n ≤ matrixDisc H := by
  obtain ⟨x, hx⟩ := exists_signVec_norm_mulVec_eq_matrixDisc H
  exact hx ▸ hadamard_norm_mulVec_ge_sqrt hn hH x.2

/-- Existence of a real Hadamard matrix of order `n ≥ 1` implies `1 ≤ maxSignDiscRatio n`. -/
theorem one_le_maxSignDiscRatio_of_isHadamard {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHadamard) : 1 ≤ maxSignDiscRatio n :=
  ((one_le_div (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr
    (sqrt_le_matrixDisc_of_isHadamard hn hH)).trans
    (div_sqrt_le_maxSignDiscRatio (Matrix.isHadamard_real_iff_isPmOne.mp hH).1)

private lemma sum_fin_two_pow_one (f : Fin (2 ^ 1) → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
private lemma sum_fin_two_pow_two (f : Fin (2 ^ 2) → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
private lemma sylvesterMatrix_succ_apply' (j : ℕ) (i k : Fin (2 ^ (j + 1))) :
    Matrix.sylvesterMatrix (j + 1) i k = Matrix.sylvesterMatrix j
      ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.2)⟩
      ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using k.2)⟩ *
      if i.1 % 2 = 1 ∧ k.1 % 2 = 1 then (-1 : ℝ) else 1 := by
  rw [Matrix.sylvesterMatrix_succ_apply]; simp only [Fin.ext_iff, Fin.val_one]; rfl
private lemma sylvesterMatrix_two_eigenvector :
    Discrepancy.IsSignVector (![1, 1, 1, -1] : Fin (2 ^ 2) → ℝ) ∧
      (Matrix.sylvesterMatrix 2).mulVec ![1, 1, 1, -1] = (2 : ℝ) • ![1, 1, 1, -1] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, funext fun i ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, sum_fin_two_pow_two,
    sylvesterMatrix_succ_apply']
  fin_cases i <;> norm_num [Matrix.sylvesterMatrix_one_apply, Fin.ext_iff]
private def finFourMulEquiv (m : ℕ) : Fin (2 ^ m) × Fin (2 ^ 2) ≃ Fin (2 ^ (m + 2)) :=
  finProdFinEquiv.trans (finCongr (by ring : 2 ^ m * 2 ^ 2 = 2 ^ (m + 2)))
private lemma sylvesterMatrix_add_two_apply (m : ℕ) (i₀ j₀ : Fin (2 ^ m)) (p q : Fin (2 ^ 2)) :
    Matrix.sylvesterMatrix (m + 2) (finFourMulEquiv m (i₀, p)) (finFourMulEquiv m (j₀, q)) =
      Matrix.sylvesterMatrix m i₀ j₀ * Matrix.sylvesterMatrix 2 p q := by
  have he : ∀ (a : Fin (2 ^ m)) (b : Fin (2 ^ 2)), (finFourMulEquiv m (a, b)).1 = b.1 + 4 * a.1 :=
    fun a b ↦ by simp [finFourMulEquiv, finProdFinEquiv]
  have hp : p.1 < 4 := p.2; have hq : q.1 < 4 := q.2
  rw [sylvesterMatrix_succ_apply', sylvesterMatrix_succ_apply',
    sylvesterMatrix_succ_apply' 1 p q, Matrix.sylvesterMatrix_one_apply]
  simp only [he, Fin.ext_iff, Fin.val_one]
  rw [show (⟨(p.1 + 4 * i₀.1) / 2 / 2, by omega⟩ : Fin (2 ^ m)) = i₀ from
      Fin.ext (show (p.1 + 4 * i₀.1) / 2 / 2 = i₀.1 by omega),
    show (⟨(q.1 + 4 * j₀.1) / 2 / 2, by omega⟩ : Fin (2 ^ m)) = j₀ from
      Fin.ext (show (q.1 + 4 * j₀.1) / 2 / 2 = j₀.1 by omega),
    show (p.1 + 4 * i₀.1) / 2 % 2 = p.1 / 2 by omega,
    show (q.1 + 4 * j₀.1) / 2 % 2 = q.1 / 2 by omega,
    show (p.1 + 4 * i₀.1) % 2 = p.1 % 2 by omega,
    show (q.1 + 4 * j₀.1) % 2 = q.1 % 2 by omega]; ring

/-- For every `1 ≤ k`, $H_{2^{2k}}$ has a sign-vector eigenvector with eigenvalue $2^k$. -/
theorem sylvester_even_pow_eigenvector {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : Fin (2 ^ (2 * k)) → ℝ,
      Discrepancy.IsSignVector x ∧ (Matrix.sylvesterMatrix (2 * k)).mulVec x = (2 : ℝ) ^ k • x := by
  induction k, hk using Nat.le_induction with
  | base => simpa only [mul_one, pow_one] using ⟨![1, 1, 1, -1], sylvesterMatrix_two_eigenvector⟩
  | succ k _ ih =>
    obtain ⟨u, hu_sign, hu_eig⟩ := ih; obtain ⟨hy_sign, hy_eig⟩ := sylvesterMatrix_two_eigenvector
    let e := finFourMulEquiv (2 * k); let v2 : Fin (2 ^ 2) → ℝ := ![1, 1, 1, -1]
    let x : Fin (2 ^ (2 * (k + 1))) → ℝ := fun idx ↦ u (e.symm idx).1 * v2 (e.symm idx).2
    refine ⟨x, fun idx ↦ ?_, funext fun idx ↦ ?_⟩
    · rcases hu_sign (e.symm idx).1 with h1 | h1 <;>
        rcases hy_sign (e.symm idx).2 with h2 | h2 <;> simp [x, v2, h1, h2]
    · obtain ⟨⟨i₀, p⟩, rfl⟩ := e.surjective idx
      have hmul : (Matrix.sylvesterMatrix (2 * (k + 1))).mulVec x (e (i₀, p)) =
          (∑ j₀ : Fin (2 ^ (2 * k)), Matrix.sylvesterMatrix (2 * k) i₀ j₀ * u j₀) *
            (∑ q : Fin (2 ^ 2), Matrix.sylvesterMatrix 2 p q * v2 q) := by
        rw [Matrix.mulVec, dotProduct]
        refine (Fintype.sum_equiv e.symm _ (fun jq ↦ (Matrix.sylvesterMatrix (2 * k) i₀ jq.1 *
            Matrix.sylvesterMatrix 2 p jq.2) * (u jq.1 * v2 jq.2)) fun j ↦ ?_).trans ?_
        · have heq := sylvesterMatrix_add_two_apply (2 * k) i₀ (e.symm j).1 p (e.symm j).2
          rw [e.apply_symm_apply j] at heq
          exact congrArg (· * x j) heq
        · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hu_i := congr_fun hu_eig i₀; have hy_p := congr_fun hy_eig p
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu_i hy_p
      rw [hmul, hu_i, hy_p]; simp only [Pi.smul_apply, smul_eq_mul, x, Equiv.symm_apply_apply,
        pow_succ]; ring

/-- For every `1 ≤ k`, `matrixDisc (Matrix.sylvesterMatrix (2 * k)) = (2 : ℝ) ^ k`. -/
theorem matrixDisc_sylvesterMatrix_two_mul {k : ℕ} (hk : 1 ≤ k) :
    matrixDisc (Matrix.sylvesterMatrix (2 * k)) = (2 : ℝ) ^ k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, heig⟩ := sylvester_even_pow_eigenvector hk
    have : Nonempty (Fin (2 ^ (2 * k))) := Fin.pos_iff_nonempty.mp (pow_pos (by decide) _)
    refine (matrixDisc_le_norm_mulVec _ hx).trans ?_
    rw [heig, norm_smul, Real.norm_of_nonneg (by positivity), hx.norm_eq_one, mul_one]
  · have hge := sqrt_le_matrixDisc_of_isHadamard (Nat.one_le_pow _ _ (by decide))
      (Matrix.isHadamard_sylvesterMatrix (2 * k))
    exact (show Real.sqrt (2 ^ (2 * k) : ℕ) = (2 : ℝ) ^ k by
      push_cast; rw [mul_comm 2 k, pow_mul, Real.sqrt_sq (by positivity)]) ▸ hge

/-- `matrixDisc (Matrix.sylvesterMatrix 1) = 2`. -/
theorem matrixDisc_sylvesterMatrix_one : matrixDisc (Matrix.sylvesterMatrix 1) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (matrixDisc_le_iff (by norm_num)).mpr ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one _,
      fun i ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, sum_fin_two_pow_one]
    fin_cases i <;> norm_num [Matrix.sylvesterMatrix_one_apply]
  · obtain ⟨x, hx⟩ := exists_signVec_norm_mulVec_eq_matrixDisc (Matrix.sylvesterMatrix 1)
    have hrow : |(Matrix.sylvesterMatrix 1).mulVec x.1 0| = 2 ∨
        |(Matrix.sylvesterMatrix 1).mulVec x.1 1| = 2 := by
      simp only [Matrix.mulVec, dotProduct, sum_fin_two_pow_one]
      rcases x.2 0 with h0 | h0 <;> rcases x.2 1 with h1 | h1 <;>
        [left; right; right; left] <;> norm_num [Matrix.sylvesterMatrix_one_apply, h0, h1]
    rcases hrow with h | h <;> exact hx ▸ h ▸ (Real.norm_eq_abs _).symm ▸
      norm_le_pi_norm ((Matrix.sylvesterMatrix 1).mulVec x.1) _

/-- Lower bound $\sqrt{2} \le D_2^\pm$ from the $2 \times 2$ Sylvester matrix. -/
theorem sqrt_two_le_maxSignDiscRatio_two : Real.sqrt 2 ≤ maxSignDiscRatio 2 := by
  have hle := div_sqrt_le_maxSignDiscRatio (Matrix.sylvesterMatrix_entry_eq_one_or_neg_one 1)
  rw [matrixDisc_sylvesterMatrix_one] at hle
  exact (eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))).mpr
    (Real.mul_self_sqrt (by norm_num)) |>.trans_le (by simpa using hle)

/-- Modified $8 \times 8$ Sylvester matrix $\widetilde{H}_{2^3}$ with last column zeroed. -/
def modifiedSylvesterEight : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if j = 7 then 0 else Matrix.sylvesterMatrix 3 i j

/-- `modifiedSylvesterEight` has entries in `[-1, 1]`. -/
lemma isCubeMatrix_modifiedSylvesterEight : IsCubeMatrix modifiedSylvesterEight := fun i j ↦ by
  dsimp only [modifiedSylvesterEight, Matrix.of_apply]; split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · rcases Matrix.sylvesterMatrix_entry_eq_one_or_neg_one 3 i j with h | h <;> simp [h]

private lemma sum_sq_hadamard_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHadamard) (u : ι → ℝ) :
    ∑ i : ι, (H.mulVec u i) ^ 2 = (Fintype.card ι : ℝ) * ∑ j : ι, (u j) ^ 2 := by
  simpa only [dotProduct, sq] using show dotProduct (H.mulVec u) (H.mulVec u) =
      (Fintype.card ι : ℝ) * dotProduct u u by
    rw [← Matrix.dotProduct_transpose_mulVec, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_mulVec, hH.conjTranspose_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
private lemma sylvesterMatrix_zero_row (m : ℕ) (j : Fin (2 ^ m)) :
    Matrix.sylvesterMatrix m 0 j = 1 := by
  induction m with | zero => rfl | succ m ih => rw [sylvesterMatrix_succ_apply']; simp [ih]
private lemma eight_sign_mod_four_impossible (vZ wZ eZ : Fin 8 → ℤ) (S : ℤ)
    (he : ∀ i, eZ i = 1 ∨ eZ i = -1) (hw_eq : ∀ i, wZ i = vZ i + eZ i)
    (hv_odd : ∀ i, vZ i % 2 = 1) (hv_bnd : ∀ i, -3 ≤ vZ i ∧ vZ i ≤ 3)
    (hw_mod : ∀ i, wZ i % 4 = S % 4)
    (hw_sq : ∑ i : Fin 8, wZ i ^ 2 = 64) (hv_sq : ∑ i : Fin 8, vZ i ^ 2 = 56) : False := by
  have hS_even : S % 2 = 0 := by
    have := hv_odd 0; have := hw_eq 0; have := hw_mod 0; rcases he 0 with h | h <;> omega
  rcases (show S % 4 = 0 ∨ S % 4 = 2 by omega) with hS0 | hS2
  · have hsum : ∑ i : Fin 8, 2 * vZ i ^ 2 = ∑ i : Fin 8, (2 + wZ i ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hw0 : wZ i % 4 = 0 := (hw_mod i).trans hS0; have := hw_eq i; have := hv_bnd i
        rcases (show (wZ i = 0 ∧ (vZ i = 1 ∨ vZ i = -1)) ∨ (wZ i = 4 ∧ vZ i = 3) ∨
            (wZ i = -4 ∧ vZ i = -3) by rcases he i with h | h <;> omega) with
          ⟨hw, hv | hv⟩ | ⟨hw, hv⟩ | ⟨hw, hv⟩ <;> simp [hw, hv]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hv_sq, hw_sq] at hsum; norm_num at hsum
  · have hsq4 : ∀ i : Fin 8, wZ i ^ 2 = 4 := fun i ↦ by
      have hw2 : wZ i % 4 = 2 := (hw_mod i).trans hS2; have := hw_eq i; have := hv_bnd i
      rcases (show wZ i = 2 ∨ wZ i = -2 by rcases he i with h | h <;> omega) with hw | hw <;>
        simp [hw]
    simp [hsq4] at hw_sq

/-- The modified $8 \times 8$ Sylvester matrix has discrepancy $5$. -/
theorem matrixDisc_modifiedSylvesterEight : matrixDisc modifiedSylvesterEight = 5 := by
  refine le_antisymm ?_ ?_
  · refine (matrixDisc_le_iff (by norm_num)).mpr ⟨![1, 1, 1, -1, 1, -1, -1, 1],
      fun j ↦ by fin_cases j <;> simp, fun i ↦ ?_⟩
    fin_cases i <;> simp only [modifiedSylvesterEight, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight] <;>
      norm_num [sylvesterMatrix_succ_apply', Matrix.sylvesterMatrix_one_apply, Fin.ext_iff]
  · by_contra! hlt
    obtain ⟨x, hx_eq⟩ := exists_signVec_norm_mulVec_eq_matrixDisc modifiedSylvesterEight
    have hnorm_lt : ‖modifiedSylvesterEight.mulVec x.1‖ < 5 := hx_eq ▸ hlt
    let H : Matrix (Fin 8) (Fin 8) ℝ := Matrix.sylvesterMatrix 3
    have hH : H.IsHadamard := Matrix.isHadamard_sylvesterMatrix 3
    let hZ : Fin 8 → Fin 8 → ℤ := fun i j ↦ if H i j = 1 then 1 else -1
    let xZ : Fin 8 → ℤ := fun j ↦ if x.1 j = 1 then 1 else -1
    let yZ : Fin 8 → ℤ := fun j ↦ if j = 7 then 1 else xZ j
    let vZ : Fin 8 → ℤ := fun i ↦ ∑ j : Fin 8, if j = 7 then 0 else hZ i j * xZ j
    let wZ : Fin 8 → ℤ := fun i ↦ ∑ j : Fin 8, hZ i j * yZ j
    have hhZ : ∀ i j, (hZ i j : ℝ) = H i j := fun i j ↦ by
      rcases Matrix.sylvesterMatrix_entry_eq_one_or_neg_one 3 i j with h | h <;> norm_num [hZ, H, h]
    have hxZ : ∀ j, (xZ j : ℝ) = x.1 j := fun j ↦ by rcases x.2 j with h | h <;> norm_num [xZ, h]
    have hvZ_cast : ∀ i, (vZ i : ℝ) = modifiedSylvesterEight.mulVec x.1 i := fun i ↦ by
      simp only [vZ, Int.cast_sum, Matrix.mulVec, dotProduct, modifiedSylvesterEight,
        Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = 7 <;> simp [hj, hhZ, hxZ, H]
    have hwZ_cast : ∀ i, (wZ i : ℝ) = H.mulVec (fun j ↦ (yZ j : ℝ)) i := fun i ↦ by
      simp only [wZ, Int.cast_sum, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_mul, hhZ]
    have hwZ_eq : ∀ i, wZ i = vZ i + hZ i 7 := fun i ↦ by
      simp [wZ, vZ, show ∀ j : Fin 8, hZ i j * yZ j = (if j = 7 then 0 else hZ i j * xZ j) +
        (if j = 7 then hZ i 7 else 0) from fun j ↦ by by_cases hj : j = 7 <;> simp [yZ, hj],
        Finset.sum_add_distrib]
    have hy1 : ∀ j, yZ j = 1 ∨ yZ j = -1 := fun j ↦ by dsimp only [yZ, xZ]; split_ifs <;> simp
    have hh1 : ∀ i j, hZ i j = 1 ∨ hZ i j = -1 := fun i j ↦ by
      rcases Matrix.sylvesterMatrix_entry_eq_one_or_neg_one 3 i j with h | h <;> norm_num [hZ, H, h]
    have hvZ_odd : ∀ i, vZ i % 2 = 1 := fun i ↦ by
      have hdvd : (2 : ℤ) ∣ vZ i - 7 := by
        rw [show (7 : ℤ) = ∑ j : Fin 8, if j = 7 then (0 : ℤ) else 1 from by decide]
        dsimp only [vZ]; rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun j _ ↦ ?_
        by_cases hj : j = 7
        · simp [hj]
        · have hx1 : xZ j = 1 ∨ xZ j = -1 := by rcases x.2 j with h | h <;> norm_num [xZ, h]
          rcases hh1 i j with h1 | h1 <;> rcases hx1 with h2 | h2 <;> simp [hj, h1, h2]
      omega
    have hvZ_bound : ∀ i, -3 ≤ vZ i ∧ vZ i ≤ 3 := fun i ↦ by
      have hlt_int : |vZ i| < 5 := by
        exact_mod_cast (hvZ_cast i).symm ▸
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (modifiedSylvesterEight.mulVec x.1) i).trans_lt
            hnorm_lt
      rcases abs_lt.mp hlt_int with ⟨_, _⟩; have := hvZ_odd i; omega
    have hwZ_mod4 : ∀ i, wZ i % 4 = (∑ j : Fin 8, yZ j) % 4 := fun i ↦ by
      have hprod_dvd : (4 : ℤ) ∣ ∑ j : Fin 8, (1 - hZ i j) * (1 - yZ j) := Finset.dvd_sum fun j _ ↦
        by rcases hh1 i j with h1 | h1 <;> rcases hy1 j with h2 | h2 <;> simp [h1, h2]
      have hrow_sum : (∑ j : Fin 8, hZ i j) = if i = 0 then 8 else 0 :=
        Int.cast_injective (α := ℝ) <| by
          have heq : ∑ j : Fin 8, (hZ i j : ℝ) = (H * H.conjTranspose) i 0 := by
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hhZ, Matrix.conjTranspose_apply, star_trivial,
              show H 0 j = 1 from sylvesterMatrix_zero_row 3 j, mul_one]
          rw [Int.cast_sum, heq, hH.mul_conjTranspose, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Fintype.card_fin]; by_cases hi : i = 0 <;> simp [hi]
      have hrow_dvd : (4 : ℤ) ∣ ∑ j : Fin 8, hZ i j := by rw [hrow_sum]; split_ifs <;> norm_num
      have hsum_id : ∑ j : Fin 8, (1 - hZ i j) * (1 - yZ j) =
          8 - (∑ j : Fin 8, hZ i j) - (∑ j : Fin 8, yZ j) + wZ i := by
        simp_rw [show ∀ j : Fin 8, (1 - hZ i j) * (1 - yZ j) =
            1 - hZ i j - yZ j + hZ i j * yZ j from fun j ↦ by ring, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
      rw [hsum_id] at hprod_dvd
      obtain ⟨k, hk⟩ := hprod_dvd; obtain ⟨m, hm⟩ := hrow_dvd; omega
    have hwZ_sum_sq : ∑ i : Fin 8, wZ i ^ 2 = 64 := Int.cast_injective (α := ℝ) <| by
      have h := sum_sq_hadamard_mulVec hH (fun j ↦ (yZ j : ℝ))
      rw [show ∑ j : Fin 8, ((yZ j : ℝ)) ^ 2 = 8 from by
        simp [show ∀ j, ((yZ j : ℝ)) ^ 2 = 1 from fun j ↦ by rcases hy1 j with h | h <;> simp [h]],
        Fintype.card_fin] at h
      simpa only [Int.cast_sum, Int.cast_pow, hwZ_cast] using h.trans (by norm_num)
    have hvZ_sum_sq : ∑ i : Fin 8, vZ i ^ 2 = 56 := Int.cast_injective (α := ℝ) <| by
      let u : Fin 8 → ℝ := fun j ↦ if j = 7 then 0 else x.1 j
      have hmul : ∀ i, modifiedSylvesterEight.mulVec x.1 i = H.mulVec u i := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = 7 <;> simp [modifiedSylvesterEight, H, u, hj]
      have h := sum_sq_hadamard_mulVec hH u
      rw [show ∑ j : Fin 8, u j ^ 2 = 7 from by
        rw [show ∑ j : Fin 8, u j ^ 2 = ∑ j : Fin 8, if j = 7 then (0 : ℝ) else 1 from
          Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = 7 <;> simp [u, hj, x.2.sq_eq_one j],
          Fin.sum_univ_eight]; norm_num, Fintype.card_fin] at h
      simp only [Int.cast_sum, Int.cast_pow, hvZ_cast, hmul]; rw [h]; norm_num
    exact eight_sign_mod_four_impossible vZ wZ (fun i ↦ hZ i 7) (∑ j : Fin 8, yZ j)
      (fun i ↦ hh1 i 7) hwZ_eq hvZ_odd hvZ_bound hwZ_mod4 hwZ_sum_sq hvZ_sum_sq

/-- Lower bound $5 / \sqrt{8} \le D_8$ from `modifiedSylvesterEight`. -/
lemma five_div_sqrt_eight_le_maxCubeDiscRatio : 5 / Real.sqrt 8 ≤ maxCubeDiscRatio 8 := by
  have h := div_sqrt_le_maxCubeDiscRatio isCubeMatrix_modifiedSylvesterEight
  rwa [matrixDisc_modifiedSylvesterEight] at h

/-- Strict numerical lower bound $1.76 < D_8$ from $5 / \sqrt{8} > 1.76$. -/
lemma one_point_seven_six_lt_maxCubeDiscRatio_eight : (176 / 100 : ℝ) < maxCubeDiscRatio 8 :=
  ((lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num :
      ((176 / 100 : ℝ) * Real.sqrt 8) ^ 2 < 5 ^ 2))).trans_le
    five_div_sqrt_eight_le_maxCubeDiscRatio

end HadamardAndSylvester

end Papers.arxiv_2609_34471
