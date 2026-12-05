module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Loewner Perturbation Analysis, Perturbed Polytopes, and Integer Ellipsoid Definitions

Foundational matrix-order perturbation bounds, finite-precision central-cut ellipsoid contraction,
concrete pure-integer ellipsoid state transitions, and perturbed-polytope equivalence via
`CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution`, supporting the unconditional
polynomial-time LP decider in `Papers.arxiv_2601_13410.EllipsoidAnalysis`.

## Main definitions

* `Papers.arxiv_2601_13410.EllipParams`, `Papers.arxiv_2601_13410.ellipParamsOf`:
  input-derived unary bit-length, iteration count, and fixed-point precision parameters.
* `Papers.arxiv_2601_13410.EllipState`, `Papers.arxiv_2601_13410.ellipInit`,
  `Papers.arxiv_2601_13410.ellipStep`, `Papers.arxiv_2601_13410.lpFeasible`: integer-scaled
  fixed-point ellipsoid decider for `Cslib.Complexity.LPFeasibility`.
* `Papers.arxiv_2601_13410.perturbedSet`: full-dimensional perturbed polytope equisatisfiable
  with `C ∈ LPFeasibility`.

## Main results

* `Papers.arxiv_2601_13410.perturbedStep_properties`: containment, volume contraction by
  `exp (-1 / (3 * (n + 1)))`, and eigenvalue propagation for a rounded central-cut ellipsoid step.
* `Papers.arxiv_2601_13410.perturbedSet_eq_empty_of_notMem`,
  `Papers.arxiv_2601_13410.perturbedSet_ball_sandwich`: exact equisatisfiability and full
  inner/outer ball sandwich of `perturbedSet C`.
-/

public section

namespace Papers.arxiv_2601_13410

open Matrix MeasureTheory Finset Cslib.Complexity Mathlib.Tactic.Matrix
open scoped MatrixOrder

/-! ### Part 1: Loewner Order, Matrix Perturbation, and Central-Cut Eigenvalue Bounds -/

section LoewnerLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Monotonicity of `PosDef` under the Loewner order: if `A` is positive definite and
`B - A` is positive semidefinite, then `B` is positive definite. -/
theorem posDef_of_sub_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) : B.PosDef := by
  have hB_eq : B = A + (B - A) := by abel
  rw [hB_eq]
  exact hA.add_posSemidef hAB

/-- Determinant monotonicity in the Loewner order: if `0 ≺ A ⪯ B`, then `det A ≤ det B`. -/
theorem det_le_det_of_sub_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : A.det ≤ B.det := by
  set S : Matrix ι ι ℝ := CFC.sqrt B
  have hSn : 0 ≤ S := CFC.sqrt_nonneg B
  have hSherm : S.IsHermitian := (nonneg_iff_posSemidef.mp hSn).isHermitian
  have hST : Sᵀ = S := hSherm.isSymm.eq
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSdet : S.det = √B.det := by simpa using hB.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hB.det_pos).ne'
  have hSinv_T : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  set M : Matrix ι ι ℝ := S⁻¹ * A * S⁻¹
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [M, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        hSinv_T, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · have hSv_ne : S⁻¹ *ᵥ v ≠ 0 := by
        intro h0; apply hv
        have hmul : S *ᵥ (S⁻¹ *ᵥ v) = 0 := by rw [h0, mulVec_zero]
        rwa [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0), one_mulVec] at hmul
      have hpos : 0 < (S⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ (S⁻¹ *ᵥ v)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hSv_ne
      have heq : v ⬝ᵥ (M *ᵥ v) = (S⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ (S⁻¹ *ᵥ v)) := by
        simp only [M]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hSinv_T,
          dotProduct_comm]
      simpa only [star_trivial, heq] using hpos
  have hIM_psd : (1 - M).PosSemidef := by
    have h1 : 1 - M = S⁻¹ * (B - A) * S⁻¹ᴴ := by
      have hSinv_B : S⁻¹ * B * S⁻¹ = 1 := by
        rw [← hSS, ← Matrix.mul_assoc S⁻¹ S S,
          nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet0), Matrix.one_mul,
          mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0)]
      simp only [M, conjTranspose_eq_transpose_of_trivial, hSinv_T, mul_sub, sub_mul, hSinv_B]
    rw [h1]
    exact hAB.mul_mul_conjTranspose_same S⁻¹
  have hM_det_le : M.det ≤ 1 := by
    rw [hM_pd.isHermitian.det_eq_prod_eigenvalues]
    have hprod_le : ∀ (s : Finset ι),
        (∀ i ∈ s, 0 ≤ hM_pd.isHermitian.eigenvalues i) →
        (∀ i ∈ s, hM_pd.isHermitian.eigenvalues i ≤ 1) →
        ∏ i ∈ s, hM_pd.isHermitian.eigenvalues i ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intros; simp
      | insert a s ha ih =>
        intro h0 h1
        rw [Finset.prod_insert ha]
        have ha0 := h0 a (Finset.mem_insert_self a s)
        have ha1 := h1 a (Finset.mem_insert_self a s)
        have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        have hs0 : 0 ≤ ∏ i ∈ s, hM_pd.isHermitian.eigenvalues i :=
          Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
        nlinarith
    refine hprod_le Finset.univ (fun i _ => (hM_pd.eigenvalues_pos i).le) fun i _ => ?_
    let v := hM_pd.isHermitian.eigenvectorBasis i
    have hv_norm : ‖(v : EuclideanSpace ℝ ι)‖ = 1 :=
      hM_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hvv : (v : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (v : EuclideanSpace ℝ ι).ofLp = 1 := by
      have := EuclideanSpace.norm_sq_eq (v : EuclideanSpace ℝ ι)
      rw [hv_norm, one_pow] at this
      simp only [Real.norm_eq_abs, sq_abs] at this
      have hsq : ∑ x : ι, (v : EuclideanSpace ℝ ι).ofLp x ^ 2 =
          (v : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (v : EuclideanSpace ℝ ι).ofLp := by
        simp only [dotProduct, sq]
      rw [hsq] at this
      exact this.symm
    have hMv : M *ᵥ (v : EuclideanSpace ℝ ι).ofLp =
        (hM_pd.isHermitian.eigenvalues i) • (v : EuclideanSpace ℝ ι).ofLp :=
      hM_pd.isHermitian.mulVec_eigenvectorBasis i
    have hnn := hIM_psd.dotProduct_mulVec_nonneg (v : EuclideanSpace ℝ ι).ofLp
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hMv, dotProduct_smul, smul_eq_mul,
      hvv, mul_one, sub_nonneg] at hnn
    exact hnn
  have hM_det : M.det = A.det / B.det := by
    have hBdet : S.det * S.det = B.det := by rw [← det_mul, hSS]
    simp only [M, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    rw [← hBdet]
    field_simp [hSdet0]
  rw [hM_det, div_le_one hB.det_pos] at hM_det_le
  exact hM_det_le

/-- Antitonicity of matrix inverse in the Loewner order: if `0 ≺ A ⪯ B`, then `B⁻¹ ⪯ A⁻¹`. -/
theorem inv_sub_inv_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  set S : Matrix ι ι ℝ := CFC.sqrt B
  have hSn : 0 ≤ S := CFC.sqrt_nonneg B
  have hSherm : S.IsHermitian := (nonneg_iff_posSemidef.mp hSn).isHermitian
  have hST : Sᵀ = S := hSherm.isSymm.eq
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSdet : S.det = √B.det := by simpa using hB.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hB.det_pos).ne'
  have hSinv_T : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  set M : Matrix ι ι ℝ := S⁻¹ * A * S⁻¹
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [M, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        hSinv_T, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · have hSv_ne : S⁻¹ *ᵥ v ≠ 0 := by
        intro h0; apply hv
        have hmul : S *ᵥ (S⁻¹ *ᵥ v) = 0 := by rw [h0, mulVec_zero]
        rwa [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0), one_mulVec] at hmul
      have hpos : 0 < (S⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ (S⁻¹ *ᵥ v)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hSv_ne
      have heq : v ⬝ᵥ (M *ᵥ v) = (S⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ (S⁻¹ *ᵥ v)) := by
        simp only [M]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hSinv_T,
          dotProduct_comm]
      simpa only [star_trivial, heq] using hpos
  have hIM_psd : (1 - M).PosSemidef := by
    have h1 : 1 - M = S⁻¹ * (B - A) * S⁻¹ᴴ := by
      have hSinv_B : S⁻¹ * B * S⁻¹ = 1 := by
        rw [← hSS, ← Matrix.mul_assoc S⁻¹ S S,
          nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet0), Matrix.one_mul,
          mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0)]
      simp only [M, conjTranspose_eq_transpose_of_trivial, hSinv_T, mul_sub, sub_mul, hSinv_B]
    rw [h1]
    exact hAB.mul_mul_conjTranspose_same S⁻¹
  have hMinv_sub : (M⁻¹ - 1).PosSemidef := by
    have hMdet0 : M.det ≠ 0 := hM_pd.det_pos.ne'
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_pd.inv.isHermitian.sub isHermitian_one, fun x => ?_⟩
    set u : ι → ℝ := CFC.sqrt M⁻¹ *ᵥ x
    have hsqrt_nn : 0 ≤ CFC.sqrt M⁻¹ := CFC.sqrt_nonneg M⁻¹
    have hsqrt_T : (CFC.sqrt M⁻¹)ᵀ = CFC.sqrt M⁻¹ :=
      (nonneg_iff_posSemidef.mp hsqrt_nn).isHermitian.isSymm.eq
    have hsqrt_sq : CFC.sqrt M⁻¹ * CFC.sqrt M⁻¹ = M⁻¹ :=
      CFC.sqrt_mul_sqrt_self M⁻¹ hM_pd.inv.posSemidef.nonneg
    have hcomm : M * CFC.sqrt M⁻¹ = CFC.sqrt M⁻¹ * M := by
      have hinv : M⁻¹ * CFC.sqrt M⁻¹ = CFC.sqrt M⁻¹ * M⁻¹ := by
        calc M⁻¹ * CFC.sqrt M⁻¹
            = (CFC.sqrt M⁻¹ * CFC.sqrt M⁻¹) * CFC.sqrt M⁻¹ := by rw [hsqrt_sq]
          _ = CFC.sqrt M⁻¹ * (CFC.sqrt M⁻¹ * CFC.sqrt M⁻¹) := Matrix.mul_assoc _ _ _
          _ = CFC.sqrt M⁻¹ * M⁻¹ := by rw [hsqrt_sq]
      calc M * CFC.sqrt M⁻¹ = M * (CFC.sqrt M⁻¹ * (M⁻¹ * M)) := by
            rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet0), Matrix.mul_one]
        _ = M * ((CFC.sqrt M⁻¹ * M⁻¹) * M) := by rw [← Matrix.mul_assoc (CFC.sqrt M⁻¹)]
        _ = M * ((M⁻¹ * CFC.sqrt M⁻¹) * M) := by rw [hinv]
        _ = (M * M⁻¹) * (CFC.sqrt M⁻¹ * M) := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt M⁻¹ * M := by
            rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet0), Matrix.one_mul]
    have hquad : star x ⬝ᵥ ((M⁻¹ - 1) *ᵥ x) = star u ⬝ᵥ ((1 - M) *ᵥ u) := by
      simp only [star_trivial, u, sub_mulVec, one_mulVec, dotProduct_sub]
      have h1 : (CFC.sqrt M⁻¹ *ᵥ x) ⬝ᵥ (CFC.sqrt M⁻¹ *ᵥ x) = x ⬝ᵥ (M⁻¹ *ᵥ x) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hsqrt_T, mulVec_mulVec, hsqrt_sq,
          dotProduct_comm]
      have h2 : (CFC.sqrt M⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ (CFC.sqrt M⁻¹ *ᵥ x)) = x ⬝ᵥ x := by
        have hMT' : Mᵀ = M := hM_pd.isHermitian.isSymm.eq
        rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
          hsqrt_T, mulVec_mulVec, hsqrt_sq, dotProduct_mulVec, ← mulVec_transpose, hMT',
          mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet0), one_mulVec]
      rw [h1, h2]
    rw [hquad]
    exact hIM_psd.dotProduct_mulVec_nonneg u
  have hinv_eq : A⁻¹ - B⁻¹ = S⁻¹ * (M⁻¹ - 1) * S⁻¹ᴴ := by
    have hM_inv : M⁻¹ = S * A⁻¹ * S := by
      refine inv_eq_left_inv ?_
      simp only [M]
      have hA0 : A.det ≠ 0 := hA.det_pos.ne'
      calc (S * A⁻¹ * S) * (S⁻¹ * A * S⁻¹)
          = S * A⁻¹ * (S * S⁻¹) * A * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = S * (A⁻¹ * A) * S⁻¹ := by
            rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = S * S⁻¹ := by
            rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA0), Matrix.mul_one]
        _ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0)
    have hB_inv : S⁻¹ * 1 * S⁻¹ = B⁻¹ := by
      rw [Matrix.mul_one]
      refine (inv_eq_left_inv ?_).symm
      rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet0), Matrix.one_mul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet0)]
    simp only [conjTranspose_eq_transpose_of_trivial, hSinv_T, mul_sub, sub_mul, hM_inv, hB_inv]
    have hleft : S⁻¹ * (S * A⁻¹ * S) * S⁻¹ = A⁻¹ := by
      calc S⁻¹ * (S * A⁻¹ * S) * S⁻¹
          = (S⁻¹ * S) * A⁻¹ * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ := by
            rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet0),
              mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet0), Matrix.one_mul, Matrix.mul_one]
    rw [hleft]
  rw [hinv_eq]
  exact hMinv_sub.mul_mul_conjTranspose_same S⁻¹

omit [DecidableEq ι] in
/-- Entrywise bound on a symmetric perturbation matrix `H`: if `|H i j| ≤ ε` for all `i, j`,
then `|v ⬝ᵥ (H *ᵥ v)| ≤ n * ε * (v ⬝ᵥ v)` for every vector `v`. -/
theorem abs_dotProduct_mulVec_le_of_entry_le {H : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hH : ∀ i j, |H i j| ≤ ε) (v : ι → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ (Fintype.card ι : ℝ) * ε * (v ⬝ᵥ v) := by
  have h1 : |v ⬝ᵥ (H *ᵥ v)| ≤ ε * (∑ i : ι, |v i|) ^ 2 := by
    calc |v ⬝ᵥ (H *ᵥ v)|
        = |∑ i : ι, ∑ j : ι, v i * (H i j * v j)| := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : ι, |∑ j : ι, v i * (H i j * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |v i * (H i j * v j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, ε * (|v i| * |v j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_right (hH i j)
            (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
          linarith
      _ = ε * (∑ i : ι, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hcs : (∑ i : ι, |v i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ => (1 : ℝ)) (fun i => |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at h2
    have hv : ∑ x : ι, v x ^ 2 = v ⬝ᵥ v := by simp only [dotProduct, sq]
    rwa [hv] at h2
  calc |v ⬝ᵥ (H *ᵥ v)| ≤ ε * (∑ i : ι, |v i|) ^ 2 := h1
    _ ≤ ε * ((Fintype.card ι : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hε
    _ = (Fintype.card ι : ℝ) * ε * (v ⬝ᵥ v) := by ring

omit [DecidableEq ι] in
/-- Exact central-cut shape matrix `A_ex = centralCutShape A a` satisfies
`(1 / 4) • A ⪯ A_ex ⪯ (4 / 3) • A` whenever `n = card ι ≥ 2`. -/
theorem centralCutShape_loewner_bounds {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {a : ι → ℝ} (ha : a ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    (centralCutShape A a - (1 / 4 : ℝ) • A).PosSemidef ∧
      ((4 / 3 : ℝ) • A - centralCutShape A a).PosSemidef := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  set b := centralCutDir A a
  set B := vecMulVec b b
  have hq_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos ha
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; simp [B, vecMulVec_apply, mul_comm]
    · simp only [star_trivial, B, dotProduct, mulVec, vecMulVec_apply]
      have heq : ∑ i, v i * ∑ j, b i * b j * v j = (∑ i, v i * b i) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]; positivity
  have hAB_psd : (A - B).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian.sub hB_psd.isHermitian, fun v => ?_⟩
    simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    have hvb : v ⬝ᵥ (B *ᵥ v) = (v ⬝ᵥ b) ^ 2 := by
      simp only [B, dotProduct, mulVec, vecMulVec_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hvb_val : v ⬝ᵥ b = (v ⬝ᵥ (A *ᵥ a)) / √(a ⬝ᵥ (A *ᵥ a)) := by
      simp only [b, centralCutDir, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
    rw [hvb, hvb_val, div_pow, Real.sq_sqrt hq_pos.le, div_le_iff₀ hq_pos]
    set t : ℝ := (v ⬝ᵥ (A *ᵥ a)) / (a ⬝ᵥ (A *ᵥ a))
    have hnn : 0 ≤ (v - t • a) ⬝ᵥ (A *ᵥ (v - t • a)) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (v - t • a)
    have hsym : a ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ a) := hA.isHermitian.isSymm.dotProduct_mulVec_comm
    have hexp : (v - t • a) ⬝ᵥ (A *ᵥ (v - t • a)) =
        v ⬝ᵥ (A *ᵥ v) - (v ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hsym, t]
      field_simp [hq_pos.ne']
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hq_pos] at hnn
    linarith
  have hc1_ge : (1 / 4 : ℝ) ≤ n ^ 2 / (n ^ 2 - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith
  have hc1_le : n ^ 2 / (n ^ 2 - 1) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  have hc2_ge : (1 / 4 : ℝ) ≤ (n / (n + 1)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hc2_le : (n / (n + 1)) ^ 2 ≤ 4 / 3 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hshape_eq : centralCutShape A a =
      (n ^ 2 / (n ^ 2 - 1)) • (A - B) + (n / (n + 1)) ^ 2 • B := by
    rw [centralCutShape_of_two_le_card A a hn]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, n, B, b]
    have hnn : ((Fintype.card ι : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    have hn1 : ((Fintype.card ι : ℝ) + 1) ≠ 0 := by linarith
    field_simp [hnn, hn1]
    ring
  have hA_split : A = (A - B) + B := by abel
  constructor
  · have hdiff : centralCutShape A a - (1 / 4 : ℝ) • A =
        (n ^ 2 / (n ^ 2 - 1) - 1 / 4) • (A - B) + ((n / (n + 1)) ^ 2 - 1 / 4) • B := by
      rw [hshape_eq, hA_split, smul_add, sub_smul, sub_smul]; abel_nf
    rw [hdiff]
    exact (hAB_psd.smul (by linarith)).add (hB_psd.smul (by linarith))
  · have hdiff : (4 / 3 : ℝ) • A - centralCutShape A a =
        (4 / 3 - n ^ 2 / (n ^ 2 - 1)) • (A - B) + (4 / 3 - (n / (n + 1)) ^ 2) • B := by
      rw [hshape_eq, hA_split, smul_add, sub_smul, sub_smul]; abel_nf
    rw [hdiff]
    exact (hAB_psd.smul (by linarith)).add (hB_psd.smul (by linarith))

/-- Euclidean norm-squared of the central-cut direction `b = A a / √(aᵀ A a)` is bounded by any
spectral upper bound `lam` on `A`. -/
theorem norm_centralCutDir_sq_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {lam : ℝ}
    (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef) {a : ι → ℝ} (ha : a ≠ 0) :
    centralCutDir A a ⬝ᵥ centralCutDir A a ≤ lam := by
  have hq_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos ha
  set S : Matrix ι ι ℝ := CFC.sqrt A
  have hST : Sᵀ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  set u : ι → ℝ := S *ᵥ a
  have huu : u ⬝ᵥ u = a ⬝ᵥ (A *ᵥ a) := by
    simp only [u]
    rw [dotProduct_mulVec, ← mulVec_transpose, hST, mulVec_mulVec, hSS, dotProduct_comm]
  have hAA : (A *ᵥ a) ⬝ᵥ (A *ᵥ a) = u ⬝ᵥ (A *ᵥ u) := by
    simp only [u]
    rw [← hSS, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hST, mulVec_mulVec,
      hSS, dotProduct_comm]
  have hbd : u ⬝ᵥ (A *ᵥ u) ≤ lam * (u ⬝ᵥ u) := by
    have hnn := hlam.dotProduct_mulVec_nonneg u
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at hnn
    exact hnn
  simp only [centralCutDir, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hq_pos.le, inv_mul_le_iff₀ hq_pos, hAA, ← huu]
  linarith

/-! ### Part 2: Perturbed Central-Cut Ellipsoid Step (Containment, Volume, Eigenvalues) -/

/-- **One perturbed ellipsoid step**: if `A'` is sandwiched between `(1 + α) A_ex` and
`(1 + 2 α) A_ex` (with `α = 1 / (8 n (n + 1))`), and the rounded center `c'` satisfies
`(c_ex - c')ᵀ A_ex⁻¹ (c_ex - c') ≤ (α / 3)²`, then `A'` is positive definite,
`E(A, c) ∩ {aᵀ x ≤ aᵀ c} ⊆ E(A', c')`, and `vol E(A', c') ≤ exp (-1 / (3 (n + 1))) vol E(A, c)`. -/
theorem perturbedStep_properties {A A' : Matrix ι ι ℝ} (hA : A.PosDef)
    {c c' a : ι → ℝ} (ha : a ≠ 0) (hn : 2 ≤ Fintype.card ι)
    (hlo : (A' - (1 + (1 : ℝ) / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) •
      centralCutShape A a).PosSemidef)
    (hhi : ((1 + 2 * ((1 : ℝ) / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))) •
      centralCutShape A a - A').PosSemidef)
    (hc_err : (centralCutCenter A c a - c') ⬝ᵥ
      ((centralCutShape A a)⁻¹ *ᵥ (centralCutCenter A c a - c')) ≤
      (((1 : ℝ) / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) / 3) ^ 2) :
    A'.PosDef ∧
      ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' ∧
      volume (ellipsoid A' c') ≤
        ENNReal.ofReal (Real.exp (-1 / (3 * ((Fintype.card ι : ℝ) + 1)))) *
          volume (ellipsoid A c) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  set α : ℝ := 1 / (8 * n * (n + 1))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 48 := by
    simp only [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set A_ex := centralCutShape A a
  set c_ex := centralCutCenter A c a
  have hA_ex : A_ex.PosDef := hA.centralCutShape ha
  have h1α_pos : 0 < 1 + α := by linarith
  have hA_lo_pd : ((1 + α) • A_ex).PosDef := hA_ex.smul h1α_pos
  have hA'_pd : A'.PosDef := posDef_of_sub_posSemidef hA_lo_pd hlo
  -- 1. Containment: `E(A, c) ∩ {aᵀ x ≤ aᵀ c} ⊆ E(A', c')`.
  have hcontain : ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' := by
    intro x hx
    have hx_ex : x ∈ ellipsoid A_ex c_ex := ellipsoid_inter_halfspace_subset hA ha c hx
    rw [mem_ellipsoid] at hx_ex ⊢
    have hinv_le := inv_sub_inv_posSemidef hA_lo_pd hA'_pd hlo
    have hinv_smul : ((1 + α) • A_ex)⁻¹ = (1 + α)⁻¹ • A_ex⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ h1α_pos.ne', one_smul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_ex.det_pos.ne')]
    have hq1 : (x - c') ⬝ᵥ (A'⁻¹ *ᵥ (x - c')) ≤
        (1 + α)⁻¹ * ((x - c') ⬝ᵥ (A_ex⁻¹ *ᵥ (x - c'))) := by
      have hnn := hinv_le.dotProduct_mulVec_nonneg (x - c')
      rw [sub_mulVec, hinv_smul, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at hnn
      exact hnn
    set u := x - c_ex
    set v := c_ex - c'
    have huv : x - c' = u + v := by simp [u, v]
    have hM := hA_ex.inv
    have huu : u ⬝ᵥ (A_ex⁻¹ *ᵥ u) ≤ 1 := hx_ex
    have hvv : v ⬝ᵥ (A_ex⁻¹ *ᵥ v) ≤ (α / 3) ^ 2 := hc_err
    -- Cauchy-Schwarz for `A_ex⁻¹`: `(u ⬝ᵥ M v)² ≤ (u ⬝ᵥ M u)(v ⬝ᵥ M v) ≤ (α / 3)²`.
    have hcs_uv : u ⬝ᵥ (A_ex⁻¹ *ᵥ v) ≤ α / 3 := by
      have hsym : v ⬝ᵥ (A_ex⁻¹ *ᵥ u) = u ⬝ᵥ (A_ex⁻¹ *ᵥ v) :=
        hM.isHermitian.isSymm.dotProduct_mulVec_comm
      by_cases hvv0 : v ⬝ᵥ (A_ex⁻¹ *ᵥ v) = 0
      · have hv0 : v = 0 := by
          by_contra hne
          have hpos : 0 < v ⬝ᵥ (A_ex⁻¹ *ᵥ v) := by
            simpa only [star_trivial] using hM.dotProduct_mulVec_pos hne
          linarith
        rw [hv0, mulVec_zero, dotProduct_zero]; linarith
      · have hvv_pos : 0 < v ⬝ᵥ (A_ex⁻¹ *ᵥ v) :=
          (hM.posSemidef.dotProduct_mulVec_nonneg v).lt_of_ne' hvv0
        set t := (u ⬝ᵥ (A_ex⁻¹ *ᵥ v)) / (v ⬝ᵥ (A_ex⁻¹ *ᵥ v))
        have hnn : 0 ≤ (u - t • v) ⬝ᵥ (A_ex⁻¹ *ᵥ (u - t • v)) := by
          simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (u - t • v)
        have hexp : (u - t • v) ⬝ᵥ (A_ex⁻¹ *ᵥ (u - t • v)) =
            u ⬝ᵥ (A_ex⁻¹ *ᵥ u) - (u ⬝ᵥ (A_ex⁻¹ *ᵥ v)) ^ 2 / (v ⬝ᵥ (A_ex⁻¹ *ᵥ v)) := by
          simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
            smul_dotProduct, smul_eq_mul, hsym, t]
          field_simp [hvv_pos.ne']
          ring
        rw [hexp, sub_nonneg, div_le_iff₀ hvv_pos] at hnn
        have hsq : (u ⬝ᵥ (A_ex⁻¹ *ᵥ v)) ^ 2 ≤ (α / 3) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (u ⬝ᵥ (A_ex⁻¹ *ᵥ v) - α / 3)]
    have hsym : v ⬝ᵥ (A_ex⁻¹ *ᵥ u) = u ⬝ᵥ (A_ex⁻¹ *ᵥ v) :=
      hM.isHermitian.isSymm.dotProduct_mulVec_comm
    have hsum : (u + v) ⬝ᵥ (A_ex⁻¹ *ᵥ (u + v)) ≤ 1 + α := by
      have hexp : (u + v) ⬝ᵥ (A_ex⁻¹ *ᵥ (u + v)) =
          u ⬝ᵥ (A_ex⁻¹ *ᵥ u) + 2 * (u ⬝ᵥ (A_ex⁻¹ *ᵥ v)) + v ⬝ᵥ (A_ex⁻¹ *ᵥ v) := by
        simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]; ring
      rw [hexp]
      nlinarith
    calc (x - c') ⬝ᵥ (A'⁻¹ *ᵥ (x - c'))
        ≤ (1 + α)⁻¹ * ((x - c') ⬝ᵥ (A_ex⁻¹ *ᵥ (x - c'))) := hq1
      _ = (1 + α)⁻¹ * ((u + v) ⬝ᵥ (A_ex⁻¹ *ᵥ (u + v))) := by rw [huv]
      _ ≤ (1 + α)⁻¹ * (1 + α) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h1α_pos.le)
      _ = 1 := inv_mul_cancel₀ h1α_pos.ne'
  -- 2. Volume contraction.
  have hvol : volume (ellipsoid A' c') ≤
      ENNReal.ofReal (Real.exp (-1 / (3 * (n + 1)))) * volume (ellipsoid A c) := by
    have hA_hi_pd : ((1 + 2 * α) • A_ex).PosDef := hA_ex.smul (by linarith)
    have hdet_le : A'.det ≤ (1 + 2 * α) ^ Fintype.card ι * A_ex.det := by
      have h1 := det_le_det_of_sub_posSemidef hA'_pd hA_hi_pd hhi
      rwa [det_smul] at h1
    have hpow_le : (1 + 2 * α) ^ Fintype.card ι ≤ Real.exp (2 * n * α) := by
      have h1 : 1 + 2 * α ≤ Real.exp (2 * α) := by linarith [Real.add_one_le_exp (2 * α)]
      calc (1 + 2 * α) ^ Fintype.card ι ≤ (Real.exp (2 * α)) ^ Fintype.card ι :=
            pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (2 * n * α) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hsqrt_le : √A'.det ≤ Real.exp (n * α) * √A_ex.det := by
      have h1 : A'.det ≤ (Real.exp (n * α)) ^ 2 * A_ex.det := by
        calc A'.det ≤ (1 + 2 * α) ^ Fintype.card ι * A_ex.det := hdet_le
          _ ≤ Real.exp (2 * n * α) * A_ex.det :=
              mul_le_mul_of_nonneg_right hpow_le hA_ex.det_pos.le
          _ = (Real.exp (n * α)) ^ 2 * A_ex.det := by
              rw [sq, ← Real.exp_add]; congr 2; ring
      calc √A'.det ≤ √((Real.exp (n * α)) ^ 2 * A_ex.det) := Real.sqrt_le_sqrt h1
        _ = Real.exp (n * α) * √A_ex.det := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    have hvol_ex := (volume_ellipsoid_centralCut_lt hA ha c).le
    have hvol_A' : volume (ellipsoid A' c') ≤
        ENNReal.ofReal (Real.exp (n * α)) * volume (ellipsoid A_ex c_ex) := by
      rw [volume_ellipsoid hA'_pd, volume_ellipsoid hA_ex, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      gcongr
    have hvol_step : ENNReal.ofReal (Real.exp (n * α)) * volume (ellipsoid A_ex c_ex) ≤
        ENNReal.ofReal (Real.exp (n * α)) *
          (ENNReal.ofReal (Real.exp (-(1 : ℝ) / (2 * (n + 1)))) * volume (ellipsoid A c)) := by
      gcongr
    refine (hvol_A'.trans hvol_step).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hna : n * α = 1 / (8 * (n + 1)) := by
      simp only [α]; field_simp [(by linarith : n ≠ 0), (by linarith : n + 1 ≠ 0)]
    have hexp_le : n * α + -(1 : ℝ) / (2 * (n + 1)) ≤ -1 / (3 * (n + 1)) := by
      rw [hna]
      have hpos : (0 : ℝ) < n + 1 := by linarith
      have hcalc : (1 : ℝ) / (8 * (n + 1)) + -(1 : ℝ) / (2 * (n + 1)) = -3 / (8 * (n + 1)) := by
        field_simp [hpos.ne']; ring
      rw [hcalc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    gcongr
  exact ⟨hA'_pd, hcontain, hvol⟩

end LoewnerLemmas

/-! ### Part 3: Concrete Integer Fixed-Point Ellipsoid Algorithm (`lpFeasible`) -/

/-- Unary size and fixed-point precision parameters derived from a system `C` of integer linear
inequalities. Every field is a natural number bounded by a polynomial in `(encSystem C).length`. -/
@[ext]
structure EllipParams where
  /-- Padded number of variables `n ≥ 2`. -/
  numVars : ℕ
  /-- Size scale `L₀ = m + n + bBits`. -/
  sizeScale : ℕ
  /-- Basic-solution and Farkas certificate bit exponent `E = 20 * (L₀ + 2)^2`. -/
  solExp : ℕ
  /-- Ball-radius and perturbation exponent `rExp = E + L₀ + 2`. -/
  radExp : ℕ
  /-- Number of ellipsoid iterations `N`. -/
  numIters : ℕ
  /-- Fixed-point fractional bit precision `p`. -/
  precBits : ℕ
  /-- Extra square-root precision bits `rSqrt`. -/
  sqrtBits : ℕ
  deriving DecidableEq

/-- Compute the maximum number of variables referenced in `C`, padded to at least `2`. -/
@[expose] def lpNumVars (C : List LinearInequality) : ℕ :=
  max (C.foldl (fun acc c => max acc c.coeffs.length) 0) 2

/-- Maximum bit-size of any integer coefficient or right-hand side in `C` (at least `1`). -/
@[expose] def lpCoeffBits (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c =>
    max acc (max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 1

/-- Construct all ellipsoid precision and iteration parameters from `C`. -/
@[expose] def ellipParamsOf (C : List LinearInequality) : EllipParams :=
  let n := lpNumVars C
  let bBits := lpCoeffBits C
  let L0 := C.length + n + bBits
  let E := 20 * (L0 + 2) ^ 2
  let rExp := E + L0 + 2
  let N := 3 * n * (n + 1) * (2 * E + 4 * L0 + 6) + 1
  let p := 2 * N + 5 * n + 14
  let rSqrt := p + N + 2 * rExp + L0 + n + 12
  ⟨n, L0, E, rExp, N, p, rSqrt⟩

/-- Unit signed vector `±e_j` of length `n`. -/
@[expose] def unitIntVec (n j : ℕ) (s : ℤ) : List ℤ :=
  (List.range n).map fun k => if k = j then s else 0

/-- Integer separation oracle for the perturbed bounded polytope
`P_δ = {x ∈ ℝ^n | A x ≤ b + 2^(-rExp) 1, |x_j| ≤ 2^E + 1}` queried at fixed-point center
`c = 2^(-p) • u`. Returns `none` iff `c ∈ P_δ`, otherwise a violated normal `a ∈ ℤ^n`. -/
@[expose] def ellipSepOracle (C : List LinearInequality) (P : EllipParams) (u : List ℤ) :
    Option (List ℤ) :=
  let powP : ℤ := (2 ^ P.precBits : ℕ)
  let boxLim : ℤ := (((2 ^ P.solExp : ℕ) : ℤ) + 1) * powP
  match (List.range P.numVars).find? (fun j => decide (boxLim < u.getD j 0)) with
  | some j => some (unitIntVec P.numVars j 1)
  | none =>
    match (List.range P.numVars).find? (fun j => decide (boxLim < -(u.getD j 0))) with
    | some j => some (unitIntVec P.numVars j (-1))
    | none =>
      let powR : ℤ := (2 ^ P.radExp : ℕ)
      match C.find? (fun c =>
          decide ((powR * c.bound + 1) * powP <
            powR * ListMatrix.dotProduct P.numVars c.coeffs u)) with
      | some c => some ((List.range P.numVars).map fun j => c.coeffs.getD j 0)
      | none => none

/-- Fixed-point ellipsoid state: `(found, u, S)` where `u` encodes center `2^(-p) • u` and
`S` encodes symmetric `n × n` shape matrix `2^(-p) • S`. -/
abbrev EllipState := Bool × List ℤ × List (List ℤ)

/-- Initial state `E(R² I, 0)` with `R = 2^radExp`. -/
@[expose] def ellipInit (P : EllipParams) : EllipState :=
  let diag : ℤ := (2 ^ (P.precBits + 2 * P.radExp) : ℕ)
  (false, List.replicate P.numVars 0,
    (List.range P.numVars).map fun i =>
      (List.range P.numVars).map fun j => if i = j then diag else 0)

/-- One integer fixed-point central-cut ellipsoid step. -/
@[expose] def ellipStep (C : List LinearInequality) (P : EllipParams) (st : EllipState) :
    EllipState :=
  if st.1 then st
  else
    let u := st.2.1
    let S := st.2.2
    match ellipSepOracle C P u with
    | none => (true, u, S)
    | some a =>
      let n := P.numVars
      let v : List ℤ := (List.range n).map fun i => ListMatrix.dotProduct n (S.getD i []) a
      let q : ℤ := ListMatrix.dotProduct n a v
      if q ≤ 0 then st
      else
        let s : ℕ := Nat.sqrt (q.toNat * 2 ^ (P.precBits + 2 * P.sqrtBits))
        if s = 0 then st
        else
          let powShift : ℤ := (2 ^ (P.precBits + P.sqrtBits) : ℕ)
          let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (s : ℤ)
          let u' : List ℤ := (List.range n).map fun i =>
            u.getD i 0 - (v.getD i 0 * powShift) / cDen
          let nZ : ℤ := (n : ℤ)
          let numM : ℤ := (16 * nZ * (nZ + 1) + 3) * (nZ * nZ)
          let denM : ℤ := 16 * nZ * (nZ + 1) * (nZ * nZ - 1)
          let sDen : ℤ := denM * (nZ + 1) * q
          let S' : List (List ℤ) := (List.range n).map fun i =>
            let row := S.getD i []
            let vi := v.getD i 0
            (List.range n).map fun j =>
              (numM * ((nZ + 1) * q * row.getD j 0 - 2 * vi * v.getD j 0)) / sDen
          (false, u', S')

/-- Run `P.numIters` iterations of the fixed-point ellipsoid method. -/
@[expose] def ellipRun (C : List LinearInequality) : EllipState :=
  let P := ellipParamsOf C
  (ellipStep C P)^[P.numIters] (ellipInit P)

/-- Computable fixed-point Khachiyan ellipsoid decider for rational LP feasibility. -/
@[expose] def lpFeasible (C : List LinearInequality) : Bool :=
  if C.isEmpty then true else (ellipRun C).1

/-! #### Semantic API lemmas for ellipsoid definitions -/

theorem ellipParamsOf_numVars (C : List LinearInequality) :
    (ellipParamsOf C).numVars = lpNumVars C := rfl

theorem ellipParamsOf_sizeScale (C : List LinearInequality) :
    (ellipParamsOf C).sizeScale = C.length + lpNumVars C + lpCoeffBits C := rfl

theorem ellipParamsOf_solExp (C : List LinearInequality) :
    (ellipParamsOf C).solExp = 20 * ((ellipParamsOf C).sizeScale + 2) ^ 2 := rfl

theorem ellipParamsOf_radExp (C : List LinearInequality) :
    (ellipParamsOf C).radExp = (ellipParamsOf C).solExp + (ellipParamsOf C).sizeScale + 2 := rfl

theorem ellipParamsOf_numIters (C : List LinearInequality) :
    (ellipParamsOf C).numIters =
      3 * (ellipParamsOf C).numVars * ((ellipParamsOf C).numVars + 1) *
        (2 * (ellipParamsOf C).solExp + 4 * (ellipParamsOf C).sizeScale + 6) + 1 := rfl

theorem ellipParamsOf_precBits (C : List LinearInequality) :
    (ellipParamsOf C).precBits =
      2 * (ellipParamsOf C).numIters + 5 * (ellipParamsOf C).numVars + 14 := rfl

theorem ellipParamsOf_sqrtBits (C : List LinearInequality) :
    (ellipParamsOf C).sqrtBits =
      (ellipParamsOf C).precBits + (ellipParamsOf C).numIters + 2 * (ellipParamsOf C).radExp +
        (ellipParamsOf C).sizeScale + (ellipParamsOf C).numVars + 12 := rfl

theorem ellipParamsOf_eq_mk (C : List LinearInequality) :
    ellipParamsOf C =
      let n := lpNumVars C
      let L0 := C.length + n + lpCoeffBits C
      let E := 20 * (L0 + 2) ^ 2
      let rExp := E + L0 + 2
      let N := 3 * n * (n + 1) * (2 * E + 4 * L0 + 6) + 1
      let p := 2 * N + 5 * n + 14
      let rSqrt := p + N + 2 * rExp + L0 + n + 12
      ⟨n, L0, E, rExp, N, p, rSqrt⟩ := rfl

theorem unitIntVec_length (n j : ℕ) (s : ℤ) : (unitIntVec n j s).length = n := by
  simp [unitIntVec]

theorem unitIntVec_getD (n j : ℕ) (s : ℤ) (k : ℕ) :
    (unitIntVec n j s).getD k 0 = if k < n ∧ k = j then s else 0 := by
  by_cases hk : k < n
  · rw [unitIntVec, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
    simp [hk]
  · rw [List.getD_eq_default _ _ (by rw [unitIntVec_length]; omega)]
    simp [hk]

theorem unitIntVec_eq_map_beq (n j : ℕ) (s : ℤ) :
    unitIntVec n j s = (List.range n).map fun k => if (k == j) then s else 0 := by
  simp only [unitIntVec, beq_iff_eq]

theorem ellipSepOracle_eq_find (C : List LinearInequality) (P : EllipParams) (u : List ℤ) :
    ellipSepOracle C P u =
      let powP : ℤ := (2 ^ P.precBits : ℕ)
      let boxLim : ℤ := (((2 ^ P.solExp : ℕ) : ℤ) + 1) * powP
      match (List.range P.numVars).find? (fun j => decide (boxLim < u.getD j 0)) with
      | some j => some (unitIntVec P.numVars j 1)
      | none =>
        match (List.range P.numVars).find? (fun j => decide (boxLim < -(u.getD j 0))) with
        | some j => some (unitIntVec P.numVars j (-1))
        | none =>
          let powR : ℤ := (2 ^ P.radExp : ℕ)
          match C.find? (fun c =>
              decide ((powR * c.bound + 1) * powP <
                powR * ListMatrix.dotProduct P.numVars c.coeffs u)) with
          | some c => some ((List.range P.numVars).map fun j => c.coeffs.getD j 0)
          | none => none := rfl

theorem ellipInit_found (P : EllipParams) : (ellipInit P).1 = false := rfl

theorem ellipInit_center (P : EllipParams) : (ellipInit P).2.1 = List.replicate P.numVars 0 := rfl

theorem ellipInit_shape (P : EllipParams) :
    (ellipInit P).2.2 =
      (List.range P.numVars).map fun i =>
        (List.range P.numVars).map fun j =>
          if i = j then ((2 ^ (P.precBits + 2 * P.radExp) : ℕ) : ℤ) else 0 := rfl

theorem ellipInit_eq_triple (P : EllipParams) :
    ellipInit P =
      (false, (List.range P.numVars).map (fun _ => (0 : ℤ)),
        (List.range P.numVars).map fun i =>
          (List.range P.numVars).map fun j =>
            if (i == j) then ((2 ^ (P.precBits + 2 * P.radExp) : ℕ) : ℤ) else 0) := by
  simp only [ellipInit, beq_iff_eq, List.map_const', List.length_range]

theorem ellipStep_of_found (C : List LinearInequality) (P : EllipParams) {st : EllipState}
    (h : st.1 = true) : ellipStep C P st = st := by
  simp [ellipStep, h]

theorem ellipStep_of_not_found (C : List LinearInequality) (P : EllipParams) {st : EllipState}
    (h : st.1 = false) :
    ellipStep C P st =
      let u := st.2.1
      let S := st.2.2
      match ellipSepOracle C P u with
      | none => (true, u, S)
      | some a =>
        let n := P.numVars
        let v : List ℤ := (List.range n).map fun i => ListMatrix.dotProduct n (S.getD i []) a
        let q : ℤ := ListMatrix.dotProduct n a v
        if q ≤ 0 then st
        else
          let s : ℕ := Nat.sqrt (q.toNat * 2 ^ (P.precBits + 2 * P.sqrtBits))
          if s = 0 then st
          else
            let powShift : ℤ := (2 ^ (P.precBits + P.sqrtBits) : ℕ)
            let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (s : ℤ)
            let u' : List ℤ := (List.range n).map fun i =>
              u.getD i 0 - (v.getD i 0 * powShift) / cDen
            let nZ : ℤ := (n : ℤ)
            let numM : ℤ := (16 * nZ * (nZ + 1) + 3) * (nZ * nZ)
            let denM : ℤ := 16 * nZ * (nZ + 1) * (nZ * nZ - 1)
            let sDen : ℤ := denM * (nZ + 1) * q
            let S' : List (List ℤ) := (List.range n).map fun i =>
              let row := S.getD i []
              let vi := v.getD i 0
              (List.range n).map fun j =>
                (numM * ((nZ + 1) * q * row.getD j 0 - 2 * vi * v.getD j 0)) / sDen
            (false, u', S') := by
  simp only [ellipStep, h, Bool.false_eq_true, ↓reduceIte]

theorem ellipRun_eq_iterate (C : List LinearInequality) :
    ellipRun C = (ellipStep C (ellipParamsOf C))^[(ellipParamsOf C).numIters]
      (ellipInit (ellipParamsOf C)) := rfl

theorem lpFeasible_eq_ite (C : List LinearInequality) :
    lpFeasible C = if C.isEmpty then true else (ellipRun C).1 := rfl

/-! ### Part 4: Parameter Bounds, Perturbed Polytope, and Correctness of `lpFeasible` -/

/-- Helper: `lpNumVars` dominates every row length and is at least `2`. -/
theorem length_le_lpNumVars {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ lpNumVars C := by
  have hfold : ∀ (l : List LinearInequality) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc x.coeffs.length) init ∧
      ∀ x ∈ l, x.coeffs.length ≤ l.foldl (fun acc y => max acc y.coeffs.length) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.coeffs.length)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx
  exact ((hfold C 0).2 c hc).trans (le_max_left _ _)

theorem two_le_lpNumVars (C : List LinearInequality) : 2 ≤ lpNumVars C :=
  le_max_right _ _

/-- Every coefficient and bound of `C` has absolute value at most `2 ^ (lpCoeffBits C)`. -/
theorem abs_le_two_pow_lpCoeffBits {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ lpCoeffBits C : ℕ) : ℤ) := by
  have hfold_z : ∀ (l : List ℤ) (init : ℕ),
      init ≤ l.foldl (fun a x => max a x.natAbs.size) init ∧
      ∀ x ∈ l, x.natAbs.size ≤ l.foldl (fun a y => max a y.natAbs.size) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.natAbs.size)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx
  have hfold_c : ∀ (l : List LinearInequality) (init : ℕ),
      init ≤ l.foldl (fun acc x =>
        max acc (max x.bound.natAbs.size
          (x.coeffs.foldl (fun a y => max a y.natAbs.size) 0))) init ∧
      ∀ x ∈ l, max x.bound.natAbs.size (x.coeffs.foldl (fun a y => max a y.natAbs.size) 0) ≤
        l.foldl (fun acc y =>
          max acc (max y.bound.natAbs.size (y.coeffs.foldl (fun a w => max a w.natAbs.size) 0)))
          init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih _
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx
  have hsize : z.natAbs.size ≤ lpCoeffBits C := by
    have h1 := (hfold_c C 1).2 c hc
    rcases hz with hz | rfl
    · exact ((hfold_z c.coeffs 0).2 z hz).trans ((le_max_right _ _).trans h1)
    · exact (le_max_left _ _).trans h1
  rw [Int.abs_eq_natAbs]
  have hlt : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have hpow : 2 ^ z.natAbs.size ≤ 2 ^ lpCoeffBits C := Nat.pow_le_pow_right (by norm_num) hsize
  exact_mod_cast (hlt.trans_le hpow).le

/-- Helper bounding `k! * (l * (B + 1)^2 + 1)^k ≤ 2 ^ (20 * (L₀ + 2)^2)`. -/
private theorem basic_bound_le_two_pow_solExp {k l L0 B : ℕ} (hk : k ≤ 3 * L0)
    (hl : l ≤ L0 + 1) (hB : B ≤ 2 ^ L0) :
    Nat.factorial k * (l * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ (20 * (L0 + 2) ^ 2) := by
  set T := 2 ^ (3 * L0 + 4) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * L0 + 4).trans Nat.lt_two_pow_self.le
  have hB1 : B + 1 ≤ 2 ^ (L0 + 1) := by
    have : 1 ≤ 2 ^ L0 := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hbase : l * (B + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (L0 + 2) := (by omega : l + 1 ≤ L0 + 2).trans Nat.lt_two_pow_self.le
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * L0 + 2) :=
      (Nat.pow_le_pow_left hB1 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (L0 + 2) * 2 ^ (2 * L0 + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  have hexp : (3 * L0 + 4) * (6 * L0) ≤ 20 * (L0 + 2) ^ 2 := by nlinarith
  calc Nat.factorial k * (l * (B + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * L0) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ ((3 * L0 + 4) * (6 * L0)) := by rw [hT, ← pow_mul]
    _ ≤ 2 ^ (20 * (L0 + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The perturbed bounded polytope `P_δ(C)` in `ℝ^n`. -/
@[expose] def perturbedSet (C : List LinearInequality) :
    Set (Fin (ellipParamsOf C).numVars → ℝ) :=
  let P := ellipParamsOf C
  {x | (∀ j : Fin P.numVars, |x j| ≤ ((2 ^ P.solExp : ℕ) : ℝ) + 1) ∧
    (∀ i : Fin C.length,
      ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
        (LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ P.radExp)⁻¹)}

/-- If `C ∉ LPFeasibility`, then `perturbedSet C` is empty (by `exists_int_farkas_certificate`). -/
theorem perturbedSet_eq_empty_of_notMem {C : List LinearInequality} (hC : C ∉ LPFeasibility) :
    perturbedSet C = ∅ := by
  set P := ellipParamsOf C
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ P.numVars := fun c hc => length_le_lpNumVars hc
  have hno : ¬∃ x : Fin P.numVars → ℚ,
      (LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℚ) :=
    fun h => hC ((LPFeasibility.mem_iff_exists_mulVec_le hrow).mpr h)
  have hA_bd : ∀ i j, |LPFeasibility.matrix C P.numVars i j| ≤ 2 ^ lpCoeffBits C := by
    intro i j
    simp only [LPFeasibility.matrix, of_apply]
    by_cases hj : (j : ℕ) < C[i.1].coeffs.length
    · exact abs_le_two_pow_lpCoeffBits (List.getElem_mem i.2)
        (Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ 2 ^ lpCoeffBits C := fun i =>
    abs_le_two_pow_lpCoeffBits (List.getElem_mem i.2) (Or.inr rfl)
  obtain ⟨y, hy, hyA, hyb, hyN⟩ := exists_int_farkas_certificate hA_bd hb_bd hno
  simp only [Fintype.card_fin] at hyN
  have hy_le_M : ∀ i, (y i : ℝ) ≤ ((2 ^ P.solExp : ℕ) : ℝ) := by
    intro i
    have h1 : (Nat.factorial C.length *
        ((P.numVars + 1) * (2 ^ lpCoeffBits C + 1) ^ 2 + 1) ^ C.length : ℕ) ≤
        2 ^ P.solExp :=
      basic_bound_le_two_pow_solExp (L0 := P.sizeScale)
        (by dsimp [P, ellipParamsOf]; omega)
        (by dsimp [P, ellipParamsOf]; omega)
        (Nat.pow_le_pow_right (by norm_num) (by dsimp [P, ellipParamsOf]; omega))
    exact_mod_cast (hyN i).trans (by exact_mod_cast h1)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hdot_le : (fun i => (y i : ℝ)) ⬝ᵥ
      ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
      (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ P.radExp)⁻¹) :=
    dotProduct_le_dotProduct_of_nonneg_left hx.2 fun i => by
      have hi : 0 ≤ y i := hy i
      simp only [Pi.zero_apply]
      exact_mod_cast hi
  have hzero : (fun i => (y i : ℝ)) ⬝ᵥ
      ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    have hyAR : (fun i => (y i : ℝ)) ᵥ*
        (LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have hj := congrFun hyA j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply] at hj ⊢
      exact_mod_cast hj
    rw [hyAR, zero_dotProduct]
  have hyb_le : (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (LPFeasibility.rhs C i : ℝ)) ≤ -1 := by
    have hlt : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
    have hcast : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hlt
    simpa only [dotProduct, Int.cast_sum, Int.cast_mul] using hcast
  have herr_lt : (fun i => (y i : ℝ)) ⬝ᵥ (fun _ => ((2 : ℝ) ^ P.radExp)⁻¹) < 1 := by
    simp only [dotProduct]
    have hsum : ∑ i : Fin C.length, (y i : ℝ) * ((2 : ℝ) ^ P.radExp)⁻¹ ≤
        (C.length : ℝ) * ((2 ^ P.solExp : ℕ) : ℝ) * ((2 : ℝ) ^ P.radExp)⁻¹ := by
      calc ∑ i : Fin C.length, (y i : ℝ) * ((2 : ℝ) ^ P.radExp)⁻¹
          ≤ ∑ _i : Fin C.length, ((2 ^ P.solExp : ℕ) : ℝ) * ((2 : ℝ) ^ P.radExp)⁻¹ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy_le_M i) (by positivity)
        _ = (C.length : ℝ) * ((2 ^ P.solExp : ℕ) : ℝ) * ((2 : ℝ) ^ P.radExp)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_assoc]
    have hlt : (C.length : ℝ) * ((2 ^ P.solExp : ℕ) : ℝ) < (2 : ℝ) ^ P.radExp := by
      have hC_lt : C.length < 2 ^ (P.sizeScale + 2) :=
        (by dsimp [P, ellipParamsOf]; omega : C.length < P.sizeScale + 2).trans Nat.lt_two_pow_self
      have hmul : C.length * 2 ^ P.solExp < 2 ^ P.radExp := by
        calc C.length * 2 ^ P.solExp < 2 ^ (P.sizeScale + 2) * 2 ^ P.solExp :=
              Nat.mul_lt_mul_of_pos_right hC_lt (Nat.two_pow_pos P.solExp)
          _ = 2 ^ P.radExp := by rw [← pow_add]; congr 1; dsimp [P, ellipParamsOf]; omega
      exact_mod_cast hmul
    have h1 : (C.length : ℝ) * ((2 ^ P.solExp : ℕ) : ℝ) * ((2 : ℝ) ^ P.radExp)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact hlt
    exact hsum.trans_lt h1
  have hrhs : (fun i => (y i : ℝ)) ⬝ᵥ
      (fun i => (LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ P.radExp)⁻¹) =
      (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (LPFeasibility.rhs C i : ℝ)) +
      (fun i => (y i : ℝ)) ⬝ᵥ (fun _ => ((2 : ℝ) ^ P.radExp)⁻¹) := dotProduct_add _ _ _
  linarith

/-- If `C ∈ LPFeasibility`, then `perturbedSet C` contains a Euclidean ball of radius
`ρ = 2^(-(E + 3 L₀ + 4))` and is contained in the Euclidean ball around `0` of radius
`R = 2^(E + L₀ + 2)`. -/
theorem perturbedSet_ball_sandwich {C : List LinearInequality} (hC : C ∈ LPFeasibility) :
    let P := ellipParamsOf C
    (∃ z : Fin P.numVars → ℝ,
      {x | (x - z) ⬝ᵥ (x - z) ≤ (((2 : ℝ) ^ (P.solExp + 3 * P.sizeScale + 4))⁻¹) ^ 2} ⊆
        perturbedSet C) ∧
    perturbedSet C ⊆ {x | x ⬝ᵥ x ≤ (((2 : ℝ) ^ P.radExp)) ^ 2} := by
  set P := ellipParamsOf C
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ P.numVars := fun c hc => length_le_lpNumVars hc
  obtain ⟨xq, hxq⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrow).mp hC
  have hA_bd : ∀ i j, |LPFeasibility.matrix C P.numVars i j| ≤ 2 ^ lpCoeffBits C := by
    intro i j
    simp only [LPFeasibility.matrix, of_apply]
    by_cases hj : (j : ℕ) < C[i.1].coeffs.length
    · exact abs_le_two_pow_lpCoeffBits (List.getElem_mem i.2)
        (Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ 2 ^ lpCoeffBits C := fun i =>
    abs_le_two_pow_lpCoeffBits (List.getElem_mem i.2) (Or.inr rfl)
  obtain ⟨d, p, hd, hAp, _, hpN⟩ := exists_int_mulVec_le hA_bd hb_bd hxq
  simp only [Fintype.card_fin] at hpN
  have hp_le_M : ∀ j, |(p j : ℝ)| ≤ ((2 ^ P.solExp : ℕ) : ℝ) := by
    intro j
    have h1 : (Nat.factorial (2 * P.numVars + C.length) *
        (C.length * (2 ^ lpCoeffBits C + 1) ^ 2 + 1) ^ (2 * P.numVars + C.length) : ℕ) ≤
        2 ^ P.solExp :=
      basic_bound_le_two_pow_solExp (L0 := P.sizeScale)
        (by dsimp [P, ellipParamsOf]; omega)
        (by dsimp [P, ellipParamsOf]; omega)
        (Nat.pow_le_pow_right (by norm_num) (by dsimp [P, ellipParamsOf]; omega))
    exact_mod_cast (hpN j).trans (by exact_mod_cast h1)
  let z : Fin P.numVars → ℝ := fun j => (p j : ℝ) / (d : ℝ)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hd)
  have hz_abs (j : Fin P.numVars) : |z j| ≤ ((2 ^ P.solExp : ℕ) : ℝ) := by
    simp only [z, abs_div, abs_of_pos (by linarith : (0 : ℝ) < d)]
    exact (div_le_self (abs_nonneg _) hdR).trans (hp_le_M j)
  have hz_feas (i : Fin C.length) :
      ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤
        (LPFeasibility.rhs C i : ℝ) := by
    have hi := hAp i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    have hiR : ∑ j : Fin P.numVars, ((LPFeasibility.matrix C P.numVars i j : ℤ) : ℝ) * (p j : ℝ) ≤
        (d : ℝ) * (LPFeasibility.rhs C i : ℝ) := by exact_mod_cast hi
    have hd0 : (0 : ℝ) < d := by linarith
    simp only [mulVec, dotProduct, map_apply, z]
    rw [← mul_le_mul_iff_right₀ hd0, Finset.mul_sum]
    calc ∑ j : Fin P.numVars,
          (d : ℝ) * ((LPFeasibility.matrix C P.numVars i j : ℝ) * ((p j : ℝ) / d))
        = ∑ j : Fin P.numVars, (LPFeasibility.matrix C P.numVars i j : ℝ) * (p j : ℝ) :=
          Finset.sum_congr rfl fun j _ => by field_simp [hd0.ne']
      _ ≤ (d : ℝ) * (LPFeasibility.rhs C i : ℝ) := hiR
  refine ⟨⟨z, fun x hx => ?_⟩, fun x hx => ?_⟩
  · set ρ : ℝ := ((2 : ℝ) ^ (P.solExp + 3 * P.sizeScale + 4))⁻¹
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hcoord (j : Fin P.numVars) : |x j - z j| ≤ ρ := by
      have hsq : (x j - z j) ^ 2 ≤ ρ ^ 2 := by
        have h1 : (x j - z j) ^ 2 = (x - z) j * (x - z) j := by simp [sq]
        rw [h1]
        exact (Finset.single_le_sum (fun k _ => mul_self_nonneg ((x - z) k))
          (Finset.mem_univ j)).trans hx
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hρ_pos.le] at h2
    refine ⟨fun j => ?_, fun i => ?_⟩
    · calc |x j| = |(x j - z j) + z j| := by ring_nf
        _ ≤ |x j - z j| + |z j| := abs_add_le _ _
        _ ≤ ρ + ((2 ^ P.solExp : ℕ) : ℝ) := add_le_add (hcoord j) (hz_abs j)
        _ ≤ ((2 ^ P.solExp : ℕ) : ℝ) + 1 := by linarith
    · have hdiff : ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
          ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤
          ((2 : ℝ) ^ P.radExp)⁻¹ := by
        have heq : ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
            ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ z) i =
            ∑ j : Fin P.numVars, (LPFeasibility.matrix C P.numVars i j : ℝ) * (x j - z j) := by
          simp only [mulVec, dotProduct, map_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        have hsum : ∑ j : Fin P.numVars, (LPFeasibility.matrix C P.numVars i j : ℝ) * (x j - z j) ≤
            (P.numVars : ℝ) * ((2 ^ lpCoeffBits C : ℕ) : ℝ) * ρ := by
          calc _ ≤ ∑ j : Fin P.numVars,
                |(LPFeasibility.matrix C P.numVars i j : ℝ) * (x j - z j)| :=
                Finset.sum_le_sum fun j _ => le_abs_self _
            _ ≤ ∑ _j : Fin P.numVars, ((2 ^ lpCoeffBits C : ℕ) : ℝ) * ρ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul (by exact_mod_cast hA_bd i j) (hcoord j) (abs_nonneg _)
                  (Nat.cast_nonneg _)
            _ = (P.numVars : ℝ) * ((2 ^ lpCoeffBits C : ℕ) : ℝ) * ρ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_assoc]
        have hle_delta : (P.numVars : ℝ) * ((2 ^ lpCoeffBits C : ℕ) : ℝ) * ρ ≤
            ((2 : ℝ) ^ P.radExp)⁻¹ := by
          simp only [ρ]
          rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have h1 : P.numVars * 2 ^ lpCoeffBits C * 2 ^ P.radExp ≤
              2 ^ (P.solExp + 3 * P.sizeScale + 4) := by
            have hn_le : P.numVars ≤ 2 ^ P.sizeScale :=
              (by dsimp [P, ellipParamsOf]; omega : P.numVars ≤ P.sizeScale).trans
                Nat.lt_two_pow_self.le
            have hb_le : 2 ^ lpCoeffBits C ≤ 2 ^ P.sizeScale :=
              Nat.pow_le_pow_right (by norm_num) (by dsimp [P, ellipParamsOf]; omega)
            calc P.numVars * 2 ^ lpCoeffBits C * 2 ^ P.radExp
                ≤ 2 ^ P.sizeScale * 2 ^ P.sizeScale * 2 ^ P.radExp :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hn_le hb_le)
              _ = 2 ^ (P.sizeScale + P.sizeScale + P.radExp) := by rw [← pow_add, ← pow_add]
              _ ≤ 2 ^ (P.solExp + 3 * P.sizeScale + 4) :=
                  Nat.pow_le_pow_right (by norm_num) (by dsimp [P, ellipParamsOf]; omega)
          have h1R : (P.numVars : ℝ) * ((2 ^ lpCoeffBits C : ℕ) : ℝ) * (2 : ℝ) ^ P.radExp ≤
              (2 : ℝ) ^ (P.solExp + 3 * P.sizeScale + 4) := by exact_mod_cast h1
          linarith
        exact hsum.trans hle_delta
      linarith [hz_feas i]
  · -- Outer ball containment: `x ⬝ᵥ x ≤ R²`.
    calc x ⬝ᵥ x = ∑ j : Fin P.numVars, (x j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => (sq (x j)).symm
      _ ≤ ∑ _j : Fin P.numVars, (((2 ^ P.solExp : ℕ) : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            sq_le_sq' (by linarith [abs_le.mp (hx.1 j)]) (abs_le.mp (hx.1 j)).2
      _ = (P.numVars : ℝ) * (((2 ^ P.solExp : ℕ) : ℝ) + 1) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ P.radExp) ^ 2 := by
          have hn_le : P.numVars ≤ 2 ^ (2 * P.sizeScale + 2) :=
            (by dsimp [P, ellipParamsOf]; omega : P.numVars ≤ 2 * P.sizeScale + 2).trans
              Nat.lt_two_pow_self.le
          have hM1 : 2 ^ P.solExp + 1 ≤ 2 ^ (P.solExp + 1) := by
            have : 1 ≤ 2 ^ P.solExp := Nat.one_le_two_pow; rw [pow_succ]; omega
          have hnat : P.numVars * (2 ^ P.solExp + 1) ^ 2 ≤ (2 ^ P.radExp) ^ 2 := by
            calc P.numVars * (2 ^ P.solExp + 1) ^ 2
                ≤ 2 ^ (2 * P.sizeScale + 2) * (2 ^ (P.solExp + 1)) ^ 2 :=
                  Nat.mul_le_mul hn_le (Nat.pow_le_pow_left hM1 2)
              _ = 2 ^ (2 * P.sizeScale + 2 + 2 * (P.solExp + 1)) := by
                  rw [← pow_mul, ← pow_add]; congr 1; ring
              _ = (2 ^ (P.solExp + P.sizeScale + 2)) ^ 2 := by
                  rw [← pow_mul]; congr 1; ring
              _ = (2 ^ P.radExp) ^ 2 := rfl
          exact_mod_cast hnat

end Papers.arxiv_2601_13410
