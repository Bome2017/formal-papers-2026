module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNilpotent
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimStrong
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Properties of (Strong) Numerical Radius Orthogonality (`arXiv:2610.33422`, Section 2)

This module formalizes Section 2 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`), establishing scaling and angle-sequence characterizations of numerical
radius orthogonality, sequential and normaloid characterizations of strong numerical radius
orthogonality, `2 × 2` nilpotent and non-nilpotent kernel characterizations, rank-one
matrix characterizations in dimensions `2` and `n ≥ 3`, right-invertibility and self-adjoint
invertibility characterizations, and comparison with strong Birkhoff--James orthogonality.

## Main declarations

- `Papers.arxiv_2610_33422.prop_1_1_iff_smul`,
  `Papers.arxiv_2610_33422.prop_1_1_iff_angle_seq`, `Papers.arxiv_2610_33422.prop_1_1`:
  three-way equivalence between `numRadiusOrth T A`, nonzero scalar rescaling, and `[0, 2π)`
  angle-sequence limits.
- `Papers.arxiv_2610_33422.prop_2_0`, `Papers.arxiv_2610_33422.prop_2_1`: sequential
  sufficient condition for `strongNumRadiusOrth A B` and full equivalence when `A ≠ 0` is
  normaloid.
- `Papers.arxiv_2610_33422.matNumRadiusMaxSet`,
  `Papers.arxiv_2610_33422.matTwo_sq_eq_zero_rankOne_decomp`,
  `Papers.arxiv_2610_33422.prop_2_01_i`, `Papers.arxiv_2610_33422.prop_2_01_ii`,
  `Papers.arxiv_2610_33422.prop_2_01_iii`: `2 × 2` nilpotent rank-one decomposition and
  three-case strong numerical radius orthogonality characterization.
- `Papers.arxiv_2610_33422.toEuclideanCLM_adjoint_apply`,
  `Papers.arxiv_2610_33422.matStrongNumRadiusOrth_rankOne_iff`,
  `Papers.arxiv_2610_33422.matStrongNumRadiusOrth_rankOne_iff_mulVec`,
  `Papers.arxiv_2610_33422.cor_2_011`, `Papers.arxiv_2610_33422.prop_4_1`: rank-one
  matrix characterizations in dimensions `2` and `n ≥ 3`.
- `Papers.arxiv_2610_33422.prop_2_3`, `Papers.arxiv_2610_33422.prop_2_4`: right-invertibility
  and self-adjoint invertibility characterizations via trivial left orthogonal complements.
- `Papers.arxiv_2610_33422.prop_3_1_of_normaloid`,
  `Papers.arxiv_2610_33422.prop_3_1_selfAdjoint_separation`: normaloid implication
  `⊥_w^s ⇒ ⊥_B^s` and self-adjoint separation witness when `Module.rank ℂ H ≥ 2`.

## Source correspondence

- `orthograph-SQH.tex`, Section 2 (lines 109–280):
  - `\label{1.1}` (lines 118–127): `prop_1_1_iff_smul`, `prop_1_1_iff_angle_seq`, `prop_1_1`.
  - `\label{prop2.0}` (lines 135–136): `prop_2_0`.
  - `\label{prop2.1}` (lines 140–147): `prop_2_1`.
  - `\label{prop2.01}` (lines 154–164): `matNumRadiusMaxSet`,
    `matTwo_sq_eq_zero_rankOne_decomp`, `prop_2_01_i`, `prop_2_01_ii`, `prop_2_01_iii`.
  - `\label{prop2.011}` (lines 168–174): `cor_2_011`.
  - `\label{prop4.1}` (lines 182–188): `prop_4_1`.
  - `\label{prop2.3}` (lines 234–240): `prop_2_3`.
  - `\label{prop2.4}` (lines 243–252): `prop_2_4`.
  - `\label{prop3.1}` (lines 261–266): `prop_3_1_of_normaloid`,
    `prop_3_1_selfAdjoint_separation`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexConjugate
open Filter

namespace Papers.arxiv_2610_33422

/-! ### Angle-Sequence and Scaling Characterizations -/

section AngleAndNormaloid

private lemma complex_exp_neg_mul_I_eq_fract_two_pi (θ : ℝ) :
    ∃ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
  let twoPi : ℝ := 2 * Real.pi
  have htwoPi : 0 < twoPi := by positivity
  let k : ℤ := ⌊θ / twoPi⌋
  let θ₀ : ℝ := Int.fract (θ / twoPi) * twoPi
  have hθ₀_nonneg : 0 ≤ θ₀ := mul_nonneg (Int.fract_nonneg _) htwoPi.le
  have hθ₀_lt : θ₀ < twoPi := by
    calc θ₀ = Int.fract (θ / twoPi) * twoPi := rfl
      _ < 1 * twoPi := mul_lt_mul_of_pos_right (Int.fract_lt_one _) htwoPi
      _ = twoPi := one_mul _
  refine ⟨θ₀, ⟨hθ₀_nonneg, hθ₀_lt⟩, ?_⟩
  have hθ_eq : θ = θ₀ + (k : ℝ) * twoPi := by
    have hf : Int.fract (θ / twoPi) = θ / twoPi - (k : ℝ) := rfl
    dsimp only [θ₀]
    rw [hf, sub_mul, div_mul_cancel₀ _ htwoPi.ne']
    ring
  have hexp_shift :
      -(θ : ℂ) * Complex.I =
        -(θ₀ : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hθ_eq]
    push_cast [twoPi]
    ring
  rw [hexp_shift]
  exact Complex.exp_periodic.int_mul (-k) (-(θ₀ : ℂ) * Complex.I)

/-- Nonzero scalar rescaling invariance of numerical radius orthogonality on `ℬ(H)`. -/
theorem prop_1_1_iff_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T A : BoundedOp H) :
    numRadiusOrth T A ↔
      ∀ α β : ℂ, α ≠ 0 → β ≠ 0 → numRadiusOrth (α • T) (β • A) := by
  refine ⟨fun h α β hα hβ ↦ ?_, fun h ↦ ?_⟩
  · simpa only [numRadiusOrth_iff,
      ContinuousLinearMap.isNumericalRadiusOrthogonal_smul_left_iff hα,
      ContinuousLinearMap.isNumericalRadiusOrthogonal_smul_right_iff hβ] using h
  · simpa only [one_smul] using h 1 1 one_ne_zero one_ne_zero

/-- Equivalence between `numRadiusOrth T A` and the `[0, 2π)` angle-sequence condition. -/
theorem prop_1_1_iff_angle_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (T A : BoundedOp H) :
    numRadiusOrth T A ↔
      ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
          Tendsto (fun n ↦ ‖⟪x n, T (x n)⟫_ℂ‖) atTop (nhds T.numericalRadius) ∧
          ∃ L : ℝ, 0 ≤ L ∧
            Tendsto
              (fun n ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x n, T (x n)⟫_ℂ *
                star ⟪x n, A (x n)⟫_ℂ).re)
              atTop (nhds L) := by
  rw [numRadiusOrth_iff, ContinuousLinearMap.isNumericalRadiusOrthogonal_iff_exists_seq]
  refine ⟨fun h θ _ ↦ h θ, fun h θ ↦ ?_⟩
  obtain ⟨θ₀, hθ₀_mem, hexp⟩ := complex_exp_neg_mul_I_eq_fract_two_pi θ
  obtain ⟨x, hx, hT, L, hL_nonneg, hL⟩ := h θ₀ hθ₀_mem
  refine ⟨x, hx, hT, L, hL_nonneg, ?_⟩
  simpa only [hexp] using hL

/-- Three-way equivalence characterizing numerical radius orthogonality via nonzero rescaling
and `[0, 2π)` angle-sequence limits. -/
theorem prop_1_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (T A : BoundedOp H) :
    [ numRadiusOrth T A,
      ∀ α β : ℂ, α ≠ 0 → β ≠ 0 → numRadiusOrth (α • T) (β • A),
      ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
          Tendsto (fun n ↦ ‖⟪x n, T (x n)⟫_ℂ‖) atTop (nhds T.numericalRadius) ∧
          ∃ L : ℝ, 0 ≤ L ∧
            Tendsto
              (fun n ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x n, T (x n)⟫_ℂ *
                star ⟪x n, A (x n)⟫_ℂ).re)
              atTop (nhds L) ].TFAE := by
  tfae_have 1 ↔ 2 := prop_1_1_iff_smul T A
  tfae_have 1 ↔ 3 := prop_1_1_iff_angle_seq T A
  tfae_finish

/-- Sequential sufficient condition for strong numerical radius orthogonality on a complex
Hilbert space. -/
theorem prop_2_0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : BoundedOp H} {x : ℕ → H} (hx : ∀ n, ‖x n‖ = 1)
    (hA : Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖) atTop (nhds A.numericalRadius))
    (hB : Tendsto (fun n ↦ ‖B.adjoint (x n)‖) atTop (nhds 0)) :
    strongNumRadiusOrth A B := by
  rw [strongNumRadiusOrth_iff]
  exact ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint
    hx hA hB

/-- Sequential characterization of strong numerical radius orthogonality for nonzero normaloid
operators (`A.numericalRadius = ‖A‖`). -/
theorem prop_2_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : BoundedOp H} (hA : A ≠ 0) (hnorm : A.numericalRadius = ‖A‖) (B : BoundedOp H) :
    strongNumRadiusOrth A B ↔
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖) atTop (nhds A.numericalRadius) ∧
        Tendsto (fun n ↦ ‖B.adjoint (x n)‖) atTop (nhds 0) := by
  rw [strongNumRadiusOrth_iff]
  exact ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_iff_of_normaloid hA hnorm B

end AngleAndNormaloid

/-! ### Two-Dimensional and Rank-One Matrix Characterizations -/

section MatrixProps

/-- The set `M_T = {x ∈ sphere ℂ^n : |⟪x, T x⟫| = w(T)}` of unit vectors attaining the numerical
radius of a complex square matrix `T`. -/
def matNumRadiusMaxSet {n : ℕ} (T : ComplexMat n) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x : EuclideanSpace ℂ (Fin n) | ‖x‖ = 1 ∧ ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius}

/-- Definitional expansion of `matNumRadiusMaxSet`. -/
theorem matNumRadiusMaxSet_def {n : ℕ} (T : ComplexMat n) :
    matNumRadiusMaxSet T =
      {x : EuclideanSpace ℂ (Fin n) |
        ‖x‖ = 1 ∧ ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius} := by
  rfl

@[simp]
theorem mem_matNumRadiusMaxSet_iff {n : ℕ} {T : ComplexMat n} {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ matNumRadiusMaxSet T ↔ ‖x‖ = 1 ∧ ‖⟪x, T.toEuclideanLin x⟫_ℂ‖ = T.numericalRadius := by
  rfl

private lemma norm_inv_norm_smul_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) : ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

/-- Every nonzero square-zero `2 × 2` complex matrix factors as `c • Matrix.rankOne ℂ e₁ e₂`
for some `c ≠ 0` and orthonormal pair `e₁, e₂ : EuclideanSpace ℂ (Fin 2)`. -/
theorem matTwo_sq_eq_zero_rankOne_decomp {T : ComplexMat 2} (hT : T ≠ 0) (hT2 : T ^ 2 = 0) :
    ∃ (c : ℂ) (e₁ e₂ : EuclideanSpace ℂ (Fin 2)),
      c ≠ 0 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℂ = 0 ∧ T = c • Matrix.rankOne ℂ e₁ e₂ := by
  have hex : ∃ i₀ j₀ : Fin 2, T i₀ j₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hT (Matrix.ext fun i j ↦ h0 i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single j₀ 1)
  let v : EuclideanSpace ℂ (Fin 2) := T.toEuclideanLin w
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hij
    have hi : v i₀ = 0 := by simp [hv0]
    simpa [v, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single] using hi
  have hTv : T.toEuclideanLin v = 0 := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) T) ((Matrix.toEuclideanCLM (𝕜 := ℂ) T) w) = 0
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← sq, hT2,
      map_zero, zero_apply]
  let e₁ : EuclideanSpace ℂ (Fin 2) := ((‖v‖ : ℂ)⁻¹) • v
  have he₁ : ‖e₁‖ = 1 := norm_inv_norm_smul_vec hv_ne
  have hTe₁ : T.toEuclideanLin e₁ = 0 := by
    simp only [e₁, map_smul, hTv, smul_zero]
  let e₂ : EuclideanSpace ℂ (Fin 2) := Matrix.orthComplementFinTwo e₁
  have he₂ : ‖e₂‖ = 1 := Matrix.norm_orthComplementFinTwo he₁
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo e₁
  let U := Matrix.unitaryOfOrthonormalFinTwo he₁ he₂ he₁₂
  have hU := Matrix.unitaryOfOrthonormalFinTwo_mem_unitaryGroup he₁ he₂ he₁₂
  have hUU' : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  let T' : ComplexMat 2 := Uᴴ * T * U
  have hTU_col0 : ∀ i : Fin 2, (T * U) i 0 = 0 := by
    intro i
    have hlin : (T * U) i 0 = (T.toEuclideanLin e₁) i := by
      simp [U, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    rw [hlin, hTe₁, PiLp.zero_apply]
  have hT'00 : T' 0 0 = 0 := by
    simp [T', Matrix.mul_assoc, Matrix.mul_apply, hTU_col0]
  have hT'10 : T' 1 0 = 0 := by
    simp [T', Matrix.mul_assoc, Matrix.mul_apply, hTU_col0]
  have hT'2 : T' ^ 2 = 0 := by
    calc T' ^ 2 = (Uᴴ * T * U) * (Uᴴ * T * U) := sq T'
      _ = Uᴴ * T * (U * Uᴴ) * T * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (T * T) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (T ^ 2) * U := by rw [sq]
      _ = 0 := by rw [hT2, Matrix.mul_zero, Matrix.zero_mul]
  have hT'11 : T' 1 1 = 0 := by
    have h11 := congrFun (congrFun hT'2 1) 1
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two, hT'10, zero_mul, zero_add, Matrix.zero_apply]
      at h11
    exact mul_self_eq_zero.mp h11
  let c : ℂ := T' 0 1
  have hT'_eq : T' = c • Matrix.of ![![0, 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c, hT'00, hT'10, hT'11]
  have hconj_rankOne :
      U * (c • Matrix.of ![![0, 1], ![0, 0]]) * Uᴴ = c • Matrix.rankOne ℂ e₁ e₂ := by
    ext i j
    simp [U, Matrix.rankOne_def, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    ring
  have hT_eq : T = c • Matrix.rankOne ℂ e₁ e₂ := by
    calc T = (U * Uᴴ) * T * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * T' * Uᴴ := by simp only [T', Matrix.mul_assoc]
      _ = U * (c • Matrix.of ![![0, 1], ![0, 0]]) * Uᴴ := by rw [hT'_eq]
      _ = c • Matrix.rankOne ℂ e₁ e₂ := hconj_rankOne
  have hc : c ≠ 0 := by
    intro hc0
    apply hT
    rw [hT_eq, hc0, zero_smul]
  exact ⟨c, e₁, e₂, hc, he₁, he₂, he₁₂, hT_eq⟩

/-- Dichotomy for `2 × 2` nilpotent rank-one `T = c • e₁ ⊗ e₂*` and rank-one `A = u ⊗ v*`,
case `‖⟪u, e₁⟫_ℂ‖ < ‖⟪u, e₂⟫_ℂ‖`. -/
theorem prop_2_01_i {T A : ComplexMat 2} {c : ℂ} (hc : c ≠ 0)
    {e₁ e₂ u v : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hT : T = c • Matrix.rankOne ℂ e₁ e₂) (hA : A = Matrix.rankOne ℂ u v)
    (hlt : ‖⟪u, e₁⟫_ℂ‖ < ‖⟪u, e₂⟫_ℂ‖) :
    matStrongNumRadiusOrth T A ∧ ∀ x ∈ matNumRadiusMaxSet T, Aᴴ *ᵥ x.ofLp ≠ 0 := by
  subst hT hA
  simpa only [matStrongNumRadiusOrth_iff, mem_matNumRadiusMaxSet_iff, and_imp] using
    (Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne
      hc he₁ he₂ he₁₂ hu hv).1 hlt

/-- Dichotomy for `2 × 2` nilpotent rank-one `T = c • e₁ ⊗ e₂*` and rank-one `A = u ⊗ v*`,
case `‖⟪u, e₂⟫_ℂ‖ ≤ ‖⟪u, e₁⟫_ℂ‖`. -/
theorem prop_2_01_ii {T A : ComplexMat 2} {c : ℂ} (hc : c ≠ 0)
    {e₁ e₂ u v : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hT : T = c • Matrix.rankOne ℂ e₁ e₂) (hA : A = Matrix.rankOne ℂ u v)
    (hle : ‖⟪u, e₂⟫_ℂ‖ ≤ ‖⟪u, e₁⟫_ℂ‖) :
    matStrongNumRadiusOrth T A ↔ ∃ x ∈ matNumRadiusMaxSet T, Aᴴ *ᵥ x.ofLp = 0 := by
  subst hT hA
  simpa only [matStrongNumRadiusOrth_iff, mem_matNumRadiusMaxSet_iff, and_assoc] using
    (Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne
      hc he₁ he₂ he₁₂ hu hv).2 hle

/-- Kernel characterization of `matStrongNumRadiusOrth T A` in `M_2(ℂ)` when `T ^ 2 ≠ 0`. -/
theorem prop_2_01_iii (T A : ComplexMat 2) (hT2 : T ^ 2 ≠ 0) :
    matStrongNumRadiusOrth T A ↔ ∃ x ∈ matNumRadiusMaxSet T, Aᴴ *ᵥ x.ofLp = 0 := by
  simpa only [matStrongNumRadiusOrth_iff, mem_matNumRadiusMaxSet_iff, and_assoc] using
    Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_ne_zero hT2

/-- Action of `(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint` as `WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp)`. -/
theorem toEuclideanCLM_adjoint_apply {n : ℕ} (A : ComplexMat n)
    (x : EuclideanSpace ℂ (Fin n)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x = WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp) := by
  rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
  rfl

/-- General rank-one characterization of `matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A` for
any orthonormal pair `x, y : EuclideanSpace ℂ (Fin n)`. -/
theorem matStrongNumRadiusOrth_rankOne_iff {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) (A : ComplexMat n) :
    matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A ↔
      ¬ LinearIndependent ℂ
          ![(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x,
            (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint y] ∧
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x‖ ≤
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint y‖ := by
  rw [matStrongNumRadiusOrth_iff, ← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    Matrix.toEuclideanCLM_rankOne]
  exact ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_rankOne_iff_norm_le hx hy hxy
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A)

/-- Rank-one characterization of `matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A` expressed via
Euclidean `l²`-normed vectors `WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp)` and `WithLp.toLp 2 (Aᴴ *ᵥ y.ofLp)`. -/
theorem matStrongNumRadiusOrth_rankOne_iff_mulVec {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) (A : ComplexMat n) :
    matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A ↔
      ¬ LinearIndependent ℂ
          ![WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp), WithLp.toLp 2 (Aᴴ *ᵥ y.ofLp)] ∧
        ‖WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp)‖ ≤ ‖WithLp.toLp 2 (Aᴴ *ᵥ y.ofLp)‖ := by
  simpa only [toEuclideanCLM_adjoint_apply] using matStrongNumRadiusOrth_rankOne_iff hx hy hxy A

/-- Characterization of `matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) B` for `2 × 2`
matrices `B` and orthonormal vectors `x, y` (valid for arbitrary `B`, generalizing `B ≠ 0`). -/
theorem cor_2_011 {B : ComplexMat 2} {x y : EuclideanSpace ℂ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) B ↔
      ¬ LinearIndependent ℂ
          ![(Matrix.toEuclideanCLM (𝕜 := ℂ) B).adjoint x,
            (Matrix.toEuclideanCLM (𝕜 := ℂ) B).adjoint y] ∧
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B).adjoint x‖ ≤
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B).adjoint y‖ :=
  matStrongNumRadiusOrth_rankOne_iff hx hy hxy B

/-- Characterization of `matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A` for `n × n`
matrices `A` and orthonormal vectors `x, y` (valid for arbitrary `n` and `A`, generalizing
`3 ≤ n` and `A ≠ 0`). -/
theorem prop_4_1 {n : ℕ} {A : ComplexMat n}
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A ↔
      ¬ LinearIndependent ℂ
          ![(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x,
            (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint y] ∧
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x‖ ≤
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint y‖ :=
  matStrongNumRadiusOrth_rankOne_iff hx hy hxy A

end MatrixProps

/-! ### Invertibility and Strong Birkhoff--James Comparison -/

section InvertibilityAndBirkhoff

open ContinuousLinearMap in
/-- Triviality of the left strong numerical radius orthogonal complement on `ℬ(H)` characterizes
right-invertibility. -/
theorem prop_2_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : BoundedOp H) :
    (∀ A : BoundedOp H, strongNumRadiusOrth A B → A = 0) ↔ ∃ R : BoundedOp H, B * R = 1 := by
  simp only [strongNumRadiusOrth_iff]
  exact forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_exists_rightInverse B

/-- Triviality of the left strong numerical radius orthogonal complement on `ℬ_s(H)` characterizes
invertibility of a self-adjoint operator. -/
theorem prop_2_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : SelfAdjointOp H) :
    (∀ A : SelfAdjointOp H, strongNumRadiusOrth A.1 B.1 → A = 0) ↔ IsUnit (B : BoundedOp H) := by
  simp only [strongNumRadiusOrth_iff]
  rw [← IsSelfAdjoint.forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_isUnit
    (selfAdjoint.mem_iff.mp B.2)]
  refine ⟨fun h A hA horth ↦ ?_, fun h A horth ↦ ?_⟩
  · exact congrArg Subtype.val (h ⟨A, selfAdjoint.mem_iff.mpr hA⟩ horth)
  · exact Subtype.ext (h A.1 (selfAdjoint.mem_iff.mp A.2) horth)

/-- For normaloid operators (`A.numericalRadius = ‖A‖`), strong numerical radius orthogonality
implies strong Birkhoff--James orthogonality. -/
theorem prop_3_1_of_normaloid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : BoundedOp H} (hnorm : A.numericalRadius = ‖A‖)
    (h : strongNumRadiusOrth A B) :
    CStarAlgebra.IsStrongBirkhoffOrthogonal A B :=
  ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal.isStrongBirkhoffOrthogonal_of_normaloid
    hnorm (strongNumRadiusOrth_iff.mp h)

/-- On every complex Hilbert space of dimension at least `2`, there exist self-adjoint operators
that are strong Birkhoff--James orthogonal but not strong numerical radius orthogonal. -/
theorem prop_3_1_selfAdjoint_separation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hdim : (2 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ A B : SelfAdjointOp H,
      CStarAlgebra.IsStrongBirkhoffOrthogonal A.1 B.1 ∧
        ¬ strongNumRadiusOrth A.1 B.1 := by
  simp only [strongNumRadiusOrth_iff]
  obtain ⟨A, B, hA, hB, hsb, hnot⟩ :=
    ContinuousLinearMap.exists_isStrongBirkhoffOrthogonal_not_isStrongNumericalRadiusOrthogonal
      hdim
  exact ⟨⟨A, selfAdjoint.mem_iff.mpr hA⟩, ⟨B, selfAdjoint.mem_iff.mpr hB⟩, hsb, hnot⟩

end InvertibilityAndBirkhoff

end Papers.arxiv_2610_33422
