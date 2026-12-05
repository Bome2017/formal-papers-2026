module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2608_25145.FiniteBridge

import TauCeti.Analysis.Convex.Strong

/-!
# Outer Saddle Operator, Monotonicity, and Spectral Lipschitz Continuity

This module develops the outer product Frobenius geometry, Hilbert projection block decomposition,
Danskin saddle operator $G(A, B) = (\nabla_A F_\varepsilon, -\nabla_B F_\varepsilon)$, strong
convexity/concavity curvature moduli, strong monotonicity, and $2 \times 2$ spectral Lipschitz
continuity for Subsection 11.2 (`\label{thm:convergence}`) of `arXiv:2608.25145`
(*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».MatrixProd`, `Papers.«arxiv-2608.25145».outerBallSet`,
  `Papers.«arxiv-2608.25145».isComplete_outerBallSet`,
  `Papers.«arxiv-2608.25145».projOuterBallSet`,
  `Papers.«arxiv-2608.25145».hilbertProjection_outerBallSet_eq`: product Frobenius space
  $\mathbb{R}^{d_x \times d_y} \times \mathbb{R}^{d_y \times d_y}$, outer domain
  $\mathcal{Z} = \mathcal{A}_2(\mu, \nu) \times \mathcal{B}_2(\nu)$, completeness, and
  identification of its Hilbert projection with `(projBallA, projBallB)`.
- `Papers.«arxiv-2608.25145».finiteSaddleOp`, `Papers.«arxiv-2608.25145».finiteSaddleOp_eq_grad`,
  `Papers.«arxiv-2608.25145».finiteLipMatrix`, `Papers.«arxiv-2608.25145».finiteLipConst`,
  `Papers.«arxiv-2608.25145».finiteMonotoneModulus`,
  `Papers.«arxiv-2608.25145».four_le_finiteLipConst`,
  `Papers.«arxiv-2608.25145».finiteLipConst_le`: outer saddle gradient operator, $2 \times 2$
  spectral Lipschitz matrix $K$, and monotonicity/Lipschitz bounds.
- `Papers.«arxiv-2608.25145».strongConvexOn_finiteRidgeEnvelope_fst`,
  `Papers.«arxiv-2608.25145».strongConcaveOn_finiteRidgeEnvelope_snd`,
  `Papers.«arxiv-2608.25145».stronglyMonotone_finiteSaddleOp`,
  `Papers.«arxiv-2608.25145».lipschitzOn_finiteSaddleOp`: strong convexity of
  $F_\varepsilon(\cdot, B)$, strong concavity of $F_\varepsilon(A, \cdot)$, strong monotonicity,
  and global $L$-Lipschitz continuity of $G$ on $\mathcal{Z}$.

## Source correspondence

- `main.tex`: Subsection 11.2 (`\label{thm:convergence}`, lines
  2773–2942).
- `proofs_appendix_v_4.tex`: Appendix D.1 (`\label{proof:11.3}`,
  lines 1211–1330).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Product Frobenius Space and Outer Ball Projection -/

/-- Product Frobenius Hilbert space $\mathbb{R}^{d_x \times d_y} \times \mathbb{R}^{d_y \times d_y}$
carrying the $\ell^2$-product inner product $\langle (A, B), (A', B') \rangle =
\langle A, A' \rangle_F + \langle B, B' \rangle_F$. -/
abbrev MatrixProd (dx dy : ℕ) : Type :=
  WithLp 2 (Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ)

/-- Joint outer matrix constraint set $\mathcal{Z} = \mathcal{A}_2(\mu, \nu) \times
\mathcal{B}_2(\nu) \subseteq \mathbb{R}^{d_x \times d_y} \times \mathbb{R}^{d_y \times d_y}$. -/
def outerBallSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    Set (MatrixProd dx dy) :=
  { z : MatrixProd dx dy | z.fst ∈ outerBallA μ ν ∧ z.snd ∈ outerBallB ν }

/-- Definitional characterization of `outerBallSet`. -/
@[simp]
lemma mem_outerBallSet_iff {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    {z : MatrixProd dx dy} :
    z ∈ outerBallSet μ ν ↔ z.fst ∈ outerBallA μ ν ∧ z.snd ∈ outerBallB ν := by rfl

/-- Zero belongs to `outerBallSet μ ν`. -/
lemma zero_mem_outerBallSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    (0 : MatrixProd dx dy) ∈ outerBallSet μ ν :=
  ⟨zero_mem_outerBallA μ ν, zero_mem_outerBallB ν⟩

/-- Nonemptiness of `outerBallSet μ ν`. -/
lemma nonempty_outerBallSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    (outerBallSet μ ν).Nonempty :=
  ⟨0, zero_mem_outerBallSet μ ν⟩

/-- Convexity of `outerBallSet μ ν`. -/
lemma convex_outerBallSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    Convex ℝ (outerBallSet μ ν) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa only [WithLp.add_fst, WithLp.smul_fst] using
      convex_outerBallA μ ν hz₁.1 hz₂.1 ha hb hab
  · simpa only [WithLp.add_snd, WithLp.smul_snd] using
      convex_outerBallB ν hz₁.2 hz₂.2 ha hb hab

private lemma matrix_inner_smul_eq {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
      (@instHSMul _ _
        (@InnerProductSpace.toNormedSpace ℝ _ _ _
          (Matrix.frobeniusInnerProductSpace :
            InnerProductSpace ℝ
              (Matrix (Fin m) (Fin n) ℝ))).toModule.toDistribMulAction.toDistribSMul.toSMul)
      r A = r • A := by
  let instI : InnerProductSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace
  let instN : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := instI.toNormedSpace
  let s : Matrix (Fin m) (Fin n) ℝ :=
    @HSMul.hSMul ℝ _ _ (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul)
      r A
  have h1 : ∀ B : Matrix (Fin m) (Fin n) ℝ, ⟪s, B⟫ = r * ⟪A, B⟫ := fun B ↦ by
    simpa only [s, instN, starRingEnd_apply, star_trivial] using
      (@real_inner_smul_left (Matrix (Fin m) (Fin n) ℝ) _ instI A B r)
  have h2 : ∀ B : Matrix (Fin m) (Fin n) ℝ, ⟪r • A, B⟫ = r * ⟪A, B⟫ := fun B ↦ by
    simpa only [starRingEnd_apply, star_trivial] using Matrix.frobenius_inner_smul_left r A B
  have hnorm : ‖s - r • A‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h1, h2, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma matrixProd_inner_smul_eq {dx dy : ℕ} (r : ℝ) (z : MatrixProd dx dy) :
    @HSMul.hSMul ℝ (MatrixProd dx dy) _
      (@instHSMul _ _
        (@InnerProductSpace.toNormedSpace ℝ (MatrixProd dx dy) _ _
          inferInstance).toModule.toDistribMulAction.toDistribSMul.toSMul)
      r z = r • z := by
  let instI : InnerProductSpace ℝ (MatrixProd dx dy) := inferInstance
  let instN : NormedSpace ℝ (MatrixProd dx dy) := instI.toNormedSpace
  let s : MatrixProd dx dy :=
    @HSMul.hSMul ℝ _ _ (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul)
      r z
  have h1 : ∀ w : MatrixProd dx dy, ⟪s, w⟫ = r * ⟪z, w⟫ := fun w ↦ by
    simpa only [s, instN, starRingEnd_apply, star_trivial] using
      (@real_inner_smul_left (MatrixProd dx dy) _ instI z w r)
  have h2 : ∀ w : MatrixProd dx dy, ⟪r • z, w⟫ = r * ⟪z, w⟫ := fun w ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(r • z).fst, w.fst⟫ + ⟪(r • z).snd, w.snd⟫ = r * (⟪z.fst, w.fst⟫ + ⟪z.snd, w.snd⟫)
    rw [WithLp.smul_fst, WithLp.smul_snd]
    simp only [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hnorm : ‖s - r • z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h1, h2, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Convexity of `outerBallSet μ ν` with respect to the `InnerProductSpace` scalar action. -/
lemma convex_outerBallSet_hilbert {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    @Convex ℝ (MatrixProd dx dy) Real.semiring Real.partialOrder
      (inferInstance : NormedAddCommGroup (MatrixProd dx dy)).toAddCommMonoid
      (@InnerProductSpace.toNormedSpace ℝ (MatrixProd dx dy) _ _
        inferInstance).toModule.toDistribMulAction.toDistribSMul.toSMul
      (outerBallSet μ ν) := by
  let instI : InnerProductSpace ℝ (MatrixProd dx dy) := inferInstance
  let instN : NormedSpace ℝ (MatrixProd dx dy) := instI.toNormedSpace
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have ha_eq : @HSMul.hSMul ℝ (MatrixProd dx dy) _
      (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) a z₁ = a • z₁ :=
    matrixProd_inner_smul_eq a z₁
  have hb_eq : @HSMul.hSMul ℝ (MatrixProd dx dy) _
      (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) b z₂ = b • z₂ :=
    matrixProd_inner_smul_eq b z₂
  have hmem := convex_outerBallSet μ ν hz₁ hz₂ ha hb hab
  rw [ha_eq, hb_eq]
  exact hmem

/-- Compactness of `outerBallSet μ ν`. -/
lemma isCompact_outerBallSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    IsCompact (outerBallSet μ ν) := by
  have himg : outerBallSet μ ν =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Matrix (Fin dx) (Fin dy) ℝ)
        (Matrix (Fin dy) (Fin dy) ℝ)).symm '' (outerBallA μ ν ×ˢ outerBallB ν) := by
    ext z; constructor
    · intro hz
      refine ⟨(z.fst, z.snd), ⟨hz.1, hz.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.1, hp.2⟩
  rw [himg]
  exact ((isCompact_outerBallA μ ν).prod (isCompact_outerBallB ν)).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Matrix (Fin dx) (Fin dy) ℝ)
      (Matrix (Fin dy) (Fin dy) ℝ)).symm.continuous

private inductive OuterBallIdx (dy : ℕ) : Type
  | normA
  | normB
  | symUp (i j : Fin dy)
  | symDown (i j : Fin dy)
  | quad (v : Fin dy → ℝ)

private lemma isComplete_of_lip_constraints {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ι → E → ℝ) (c : ι → ℝ)
    (hlip : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, |f i x - f i y| ≤ C * ‖x - y‖) :
    IsComplete { x : E | ∀ i, f i x ≤ c i } := by
  refine IsClosed.isComplete ?_
  have heq : { x : E | ∀ i, f i x ≤ c i } = ⋂ i : ι, { x : E | f i x ≤ c i } := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  obtain ⟨C, hC, h⟩ := hlip i
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (C + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  calc |f i y - f i x| ≤ C * ‖y - x‖ := h y x
    _ < (C + 1) * (ε / (C + 1)) := by
        nlinarith [norm_nonneg (y - x), div_pos hε (by positivity : 0 < C + 1)]
    _ = ε := by field_simp

/-- Completeness of `outerBallSet μ ν` in the product Frobenius metric uniformity. -/
theorem isComplete_outerBallSet {dx dy : ℕ} (μ : Measure (Eucl dx))
    (ν : Measure (Eucl dy)) :
    @IsComplete (MatrixProd dx dy)
      (inferInstance : NormedAddCommGroup (MatrixProd dx dy)).toUniformSpace
      (outerBallSet μ ν) := by
  let _ : FiniteDimensional ℝ (MatrixProd dx dy) :=
    (WithLp.linearEquiv 2 ℝ
      (Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ)).symm.finiteDimensional
  let f : OuterBallIdx dy → MatrixProd dx dy → ℝ
    | .normA, z => ‖z.fst‖
    | .normB, z => ‖z.snd‖
    | .symUp i j, z => z.snd j i - z.snd i j
    | .symDown i j, z => z.snd i j - z.snd j i
    | .quad v, z => -(v ⬝ᵥ z.snd *ᵥ v)
  let c : OuterBallIdx dy → ℝ
    | .normA => Real.sqrt (secondMoment μ * secondMoment ν)
    | .normB => secondMoment ν
    | .symUp _ _ => 0
    | .symDown _ _ => 0
    | .quad _ => 0
  have hset : outerBallSet μ ν = { z : MatrixProd dx dy | ∀ idx, f idx z ≤ c idx } := by
    ext z
    simp only [mem_outerBallSet_iff, mem_outerBallA_iff, mem_outerBallB_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, ⟨hH, hpsd⟩, hB⟩ idx
      cases idx with
      | normA => exact hA
      | normB => exact hB
      | symUp i j =>
          have hij := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) hH
          simp only [Matrix.conjTranspose_apply, star_trivial] at hij
          linarith
      | symDown i j =>
          have hij := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) hH
          simp only [Matrix.conjTranspose_apply, star_trivial] at hij
          linarith
      | quad v => exact neg_nonpos.mpr (hpsd v)
    · intro h
      refine ⟨h .normA, ⟨⟨?_, fun v ↦ ?_⟩, h .normB⟩⟩
      · ext i j
        have h1 := h (.symUp i j)
        have h2 := h (.symDown i j)
        dsimp only [f, c] at h1 h2
        simp only [Matrix.conjTranspose_apply, star_trivial]
        linarith
      · have hq := h (.quad v)
        dsimp only [f, c] at hq
        linarith
  have hlip : ∀ idx : OuterBallIdx dy, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z₁ z₂ : MatrixProd dx dy, |f idx z₁ - f idx z₂| ≤ C * ‖z₁ - z₂‖ := by
    intro idx
    cases idx with
    | normA =>
        refine ⟨1, zero_le_one, fun z₁ z₂ ↦ ?_⟩
        rw [one_mul]
        exact (abs_norm_sub_norm_le z₁.fst z₂.fst).trans
          ((WithLp.sub_fst z₁ z₂).symm ▸ WithLp.norm_fst_le _ (z₁ - z₂))
    | normB =>
        refine ⟨1, zero_le_one, fun z₁ z₂ ↦ ?_⟩
        rw [one_mul]
        exact (abs_norm_sub_norm_le z₁.snd z₂.snd).trans
          ((WithLp.sub_snd z₁ z₂).symm ▸ WithLp.norm_snd_le _ (z₁ - z₂))
    | symUp i j =>
        refine ⟨2, by norm_num, fun z₁ z₂ ↦ ?_⟩
        have hdiff : (z₁.snd j i - z₁.snd i j) - (z₂.snd j i - z₂.snd i j) =
            (z₁ - z₂).snd j i - (z₁ - z₂).snd i j := by
          simp only [WithLp.sub_snd, Matrix.sub_apply]; ring
        dsimp only [f]
        rw [hdiff]
        have h1 : |(z₁ - z₂).snd j i| ≤ ‖(z₁ - z₂).snd‖ := by
          simpa only [Real.norm_eq_abs] using
            Matrix.norm_apply_le_frobenius_norm (z₁ - z₂).snd j i
        have h2 : |(z₁ - z₂).snd i j| ≤ ‖(z₁ - z₂).snd‖ := by
          simpa only [Real.norm_eq_abs] using
            Matrix.norm_apply_le_frobenius_norm (z₁ - z₂).snd i j
        exact (abs_sub _ _).trans (by linarith [WithLp.norm_snd_le _ (z₁ - z₂)])
    | symDown i j =>
        refine ⟨2, by norm_num, fun z₁ z₂ ↦ ?_⟩
        have hdiff : (z₁.snd i j - z₁.snd j i) - (z₂.snd i j - z₂.snd j i) =
            (z₁ - z₂).snd i j - (z₁ - z₂).snd j i := by
          simp only [WithLp.sub_snd, Matrix.sub_apply]; ring
        dsimp only [f]
        rw [hdiff]
        have h1 : |(z₁ - z₂).snd i j| ≤ ‖(z₁ - z₂).snd‖ := by
          simpa only [Real.norm_eq_abs] using
            Matrix.norm_apply_le_frobenius_norm (z₁ - z₂).snd i j
        have h2 : |(z₁ - z₂).snd j i| ≤ ‖(z₁ - z₂).snd‖ := by
          simpa only [Real.norm_eq_abs] using
            Matrix.norm_apply_le_frobenius_norm (z₁ - z₂).snd j i
        exact (abs_sub _ _).trans (by linarith [WithLp.norm_snd_le _ (z₁ - z₂)])
    | quad v =>
        refine ⟨∑ i : Fin dy, ∑ j : Fin dy, |v i * v j|,
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun z₁ z₂ ↦ ?_⟩
        have hdiff : -(v ⬝ᵥ z₁.snd *ᵥ v) - -(v ⬝ᵥ z₂.snd *ᵥ v) =
            -(∑ i : Fin dy, ∑ j : Fin dy, v i * v j * (z₁ - z₂).snd i j) := by
          simp only [dotProduct, Matrix.mulVec, WithLp.sub_snd, Matrix.sub_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        dsimp only [f]
        rw [hdiff, abs_neg]
        have hmn : ∀ i j, |(z₁ - z₂).snd i j| ≤ ‖(z₁ - z₂).snd‖ := fun i j ↦ by
          simpa only [Real.norm_eq_abs] using
            Matrix.norm_apply_le_frobenius_norm (z₁ - z₂).snd i j
        have hterm : ∀ i j, |v i * v j * (z₁ - z₂).snd i j| ≤ |v i * v j| * ‖z₁ - z₂‖ :=
          fun i j ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((hmn i j).trans (WithLp.norm_snd_le _ (z₁ - z₂))) (abs_nonneg _)
        calc |∑ i : Fin dy, ∑ j : Fin dy, v i * v j * (z₁ - z₂).snd i j|
            ≤ ∑ i : Fin dy, |∑ j : Fin dy, v i * v j * (z₁ - z₂).snd i j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin dy, ∑ j : Fin dy, |v i * v j * (z₁ - z₂).snd i j| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin dy, ∑ j : Fin dy, |v i * v j| * ‖z₁ - z₂‖ :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = (∑ i : Fin dy, ∑ j : Fin dy, |v i * v j|) * ‖z₁ - z₂‖ := by
              simp_rw [← Finset.sum_mul]
  rw [hset]
  exact @isComplete_of_lip_constraints (MatrixProd dx dy) (OuterBallIdx dy) _ _ _ f c hlip

/-- Euclidean Hilbert projection onto `outerBallSet μ ν` in the product Frobenius geometry. -/
def projOuterBallSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (z : MatrixProd dx dy) : MatrixProd dx dy :=
  GameTheory.hilbertProjection (outerBallSet μ ν) (nonempty_outerBallSet μ ν)
    (isComplete_outerBallSet μ ν) (convex_outerBallSet_hilbert μ ν) z

/-- Definitional identification of `projOuterBallSet` with `GameTheory.hilbertProjection`. -/
lemma projOuterBallSet_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (z : MatrixProd dx dy) :
    projOuterBallSet μ ν z =
      GameTheory.hilbertProjection (outerBallSet μ ν) (nonempty_outerBallSet μ ν)
        (isComplete_outerBallSet μ ν) (convex_outerBallSet_hilbert μ ν) z := by rfl

/-- Exact blockwise characterization of `projOuterBallSet` via `(projBallA, projBallB)`. -/
theorem hilbertProjection_outerBallSet_eq {dx dy : ℕ} (μ : Measure (Eucl dx))
    (ν : Measure (Eucl dy)) (z : MatrixProd dx dy) :
    projOuterBallSet μ ν z =
      WithLp.toLp 2 (projBallA (Real.sqrt (secondMoment μ * secondMoment ν)) z.fst,
        projBallB (secondMoment ν) z.snd) := by
  symm
  rw [projOuterBallSet_def, GameTheory.eq_hilbertProjection_iff]
  refine ⟨⟨projBallA_mem_outerBallA μ ν z.fst, projBallB_mem_outerBallB ν z.snd⟩, fun w hw ↦ ?_⟩
  rw [WithLp.prod_inner_apply]
  change ⟪(z - WithLp.toLp 2 (projBallA (Real.sqrt (secondMoment μ * secondMoment ν)) z.fst,
      projBallB (secondMoment ν) z.snd)).fst,
      (w - WithLp.toLp 2 (projBallA (Real.sqrt (secondMoment μ * secondMoment ν)) z.fst,
      projBallB (secondMoment ν) z.snd)).fst⟫ +
    ⟪(z - WithLp.toLp 2 (projBallA (Real.sqrt (secondMoment μ * secondMoment ν)) z.fst,
      projBallB (secondMoment ν) z.snd)).snd,
      (w - WithLp.toLp 2 (projBallA (Real.sqrt (secondMoment μ * secondMoment ν)) z.fst,
      projBallB (secondMoment ν) z.snd)).snd⟫ ≤ 0
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  have hA := (projBallA_mem_and_optimal (Real.sqrt_nonneg (secondMoment μ * secondMoment ν))
    z.fst).2 w.fst (mem_outerBallA_iff.mp hw.1)
  have hB_mem := mem_outerBallB_iff.mp hw.2
  have hB := (projBallB_mem_and_optimal (secondMoment_nonneg ν) z.snd).2.2 w.snd hB_mem.1 hB_mem.2
  exact add_nonpos hA.1 hB.1

/-- Hilbert projection onto `outerBallSet μ ν` belongs to `outerBallSet μ ν`. -/
lemma projOuterBallSet_mem {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (z : MatrixProd dx dy) :
    projOuterBallSet μ ν z ∈ outerBallSet μ ν :=
  GameTheory.hilbertProjection_mem (outerBallSet μ ν) (nonempty_outerBallSet μ ν)
    (isComplete_outerBallSet μ ν) (convex_outerBallSet_hilbert μ ν) z

/-- `projOuterBallSet` is $1$-Lipschitz in the product Frobenius norm. -/
lemma lipschitzWith_one_projOuterBallSet {dx dy : ℕ} (μ : Measure (Eucl dx))
    (ν : Measure (Eucl dy)) :
    LipschitzWith 1 (projOuterBallSet μ ν) :=
  GameTheory.lipschitzWith_one_hilbertProjection (outerBallSet μ ν) (nonempty_outerBallSet μ ν)
    (isComplete_outerBallSet μ ν) (convex_outerBallSet_hilbert μ ν)

/-- Variational-inequality characterization via fixed point of `projOuterBallSet`. -/
lemma isVariationalInequalitySol_iff_projOuterBallSet_eq {dx dy : ℕ}
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) {G : MatrixProd dx dy → MatrixProd dx dy}
    {γ : ℝ} (hγ : 0 < γ) {z : MatrixProd dx dy} :
    GameTheory.IsVariationalInequalitySol (outerBallSet μ ν) G z ↔
      projOuterBallSet μ ν (z - γ • G z) = z := by
  rw [projOuterBallSet_def, ← matrixProd_inner_smul_eq γ (G z)]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq (nonempty_outerBallSet μ ν)
    (isComplete_outerBallSet μ ν) (convex_outerBallSet_hilbert μ ν) hγ

/-! ### 2. Saddle Operator, Monotone Modulus, and Spectral Lipschitz Matrix -/

/-- Exact outer saddle operator $G(A, B) = (4(A - M_{A, B}), 2(B - S_{A, B}))$. -/
def finiteSaddleOp {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) (z : MatrixProd dx dy) : MatrixProd dx dy :=
  WithLp.toLp 2
    ((4 : ℝ) • (z.fst - finiteOptCrossMoment ε x a y b z.fst z.snd),
      (2 : ℝ) • (z.snd - finiteOptSecondMoment ε x a y b z.fst z.snd))

/-- Definitional formula for `finiteSaddleOp`. -/
lemma finiteSaddleOp_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) (z : MatrixProd dx dy) :
    finiteSaddleOp ε x a y b z =
      WithLp.toLp 2
        ((4 : ℝ) • (z.fst - finiteOptCrossMoment ε x a y b z.fst z.snd),
          (2 : ℝ) • (z.snd - finiteOptSecondMoment ε x a y b z.fst z.snd)) := by rfl

/-- First block of `finiteSaddleOp`. -/
@[simp]
lemma finiteSaddleOp_fst {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) (z : MatrixProd dx dy) :
    (finiteSaddleOp ε x a y b z).fst =
      (4 : ℝ) • (z.fst - finiteOptCrossMoment ε x a y b z.fst z.snd) := by rfl

/-- Second block of `finiteSaddleOp`. -/
@[simp]
lemma finiteSaddleOp_snd {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) (z : MatrixProd dx dy) :
    (finiteSaddleOp ε x a y b z).snd =
      (2 : ℝ) • (z.snd - finiteOptSecondMoment ε x a y b z.fst z.snd) := by rfl

/-- Danskin saddle-gradient identity $G(A, B) = (\nabla_A F_\varepsilon(A, B),
-\nabla_B F_\varepsilon(A, B))$. -/
theorem finiteSaddleOp_eq_grad {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin n → Eucl dx)
    {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a)
    (hb : IsWeightVec b) (y : Fin p → Eucl dy) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    HasGradientAt (fun A' ↦ finiteRidgeEnvelope ε x a y b A' B)
      (finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).fst A ∧
    HasGradientAt (fun B' ↦ finiteRidgeEnvelope ε x a y b A B')
      (-(finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).snd) B := by
  refine ⟨?_, ?_⟩
  · have h1 := hasGradientAt_finiteRidgeEnvelope_fst hε x ha_pos ha hb y A hB
    have hfst : (finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).fst =
        (4 : ℝ) • (A - finiteOptCrossMoment ε x a y b A B) := rfl
    rwa [hfst]
  · have h2 := hasGradientAt_finiteRidgeEnvelope_snd hε x ha_pos ha hb y A hB
    have hneg : -(finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).snd =
        (2 : ℝ) • (finiteOptSecondMoment ε x a y b A B - B) := by
      have hsnd : (finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).snd =
          (2 : ℝ) • (B - finiteOptSecondMoment ε x a y b A B) := rfl
      rw [hsnd]
      ext r s
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rwa [hneg]

/-- $2 \times 2$ spectral Lipschitz matrix $K = \mathrm{diag}(4, 2) +
\frac{8}{\varepsilon} u u^\top$ with $u = (\sqrt{\lambda_X}, \sqrt{M_2(\nu)})^\top$. -/
def finiteLipMatrix {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let sX := Real.sqrt (maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)))
  let sY := Real.sqrt (secondMoment (finiteProbMeasure y b))
  let u : Eucl 2 := WithLp.toLp 2 ![sX, sY]
  Matrix.diagonal ![4, 2] + (8 / ε) • vecOuter u u

/-- Exact spectral Lipschitz constant $L = \lVert K \rVert_{\mathrm{op}}$. -/
def finiteLipConst {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (finiteLipMatrix ε x a y b)‖

/-- Definitional formula for `finiteLipConst`. -/
lemma finiteLipConst_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) :
    finiteLipConst ε x a y b =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (finiteLipMatrix ε x a y b)‖ := by rfl

/-- Strong monotonicity modulus $\alpha = \min\{4 - 8 \lambda_X / \varepsilon, 2\}$. -/
def finiteMonotoneModulus {n dx : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ) : ℝ :=
  min (4 - 8 * maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) / ε) 2

/-- Definitional formula for `finiteMonotoneModulus`. -/
lemma finiteMonotoneModulus_def {n dx : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ) :
    finiteMonotoneModulus ε x a =
      min (4 - 8 * maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) / ε) 2 := by rfl

/-- Positivity of `finiteMonotoneModulus` under $\varepsilon > 2 \lambda_X$. -/
lemma finiteMonotoneModulus_pos {n dx : ℕ} {ε : ℝ} (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (hε_gt : 2 * maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) < ε) :
    0 < finiteMonotoneModulus ε x a := by
  have hε : 0 < ε := lt_of_le_of_lt (mul_nonneg zero_le_two (maxEigenvalue_nonneg _)) hε_gt
  rw [finiteMonotoneModulus_def, lt_min_iff]
  refine ⟨?_, zero_lt_two⟩
  have hdiv : 8 * maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) / ε < 4 := by
    rw [div_lt_iff₀ hε]
    linarith
  linarith

private lemma toEuclideanCLM_two_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Eucl 2)
    (r : Fin 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) r = M r 0 * v 0 + M r 1 * v 1 := by
  rw [toEuclideanCLM_apply_eq_toEuclideanLin]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Lower bound $4 \le L$ for `finiteLipConst`. -/
lemma four_le_finiteLipConst {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin n → Eucl dx)
    (a : Fin n → ℝ) (y : Fin p → Eucl dy) (b : Fin p → ℝ) :
    4 ≤ finiteLipConst ε x a y b := by
  let K := finiteLipMatrix ε x a y b
  let e₀ : Eucl 2 := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), eucl_norm_sq_eq_sum, Fin.sum_univ_two]
    simp [e₀]
  have hK00 : 4 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀) 0 := by
    have hval : (Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀) 0 =
        4 + (8 / ε) *
          (Real.sqrt (maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)))) ^ 2 := by
      rw [toEuclideanCLM_two_apply]
      simp [K, finiteLipMatrix, e₀, sq]
    rw [hval]
    have hnn : 0 ≤ (8 / ε) *
        (Real.sqrt (maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)))) ^ 2 :=
      by positivity
    linarith
  have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀) 0 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀‖ := by
    have hsq : |(Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀) 0| ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀‖ ^ 2 := by
      rw [sq_abs, eucl_norm_sq_eq_sum, Fin.sum_univ_two]
      linarith [sq_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) K e₀) 1)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact (le_abs_self _).trans hsqrt
  have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) K).le_opNorm e₀
  rw [he₀_norm, mul_one] at hop
  exact hK00.trans (hcoord.trans hop)

/-- Upper bound $L \le 4 + 8(\lambda_X + M_2(\nu)) / \varepsilon$. -/
lemma finiteLipConst_le {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin n → Eucl dx)
    (a : Fin n → ℝ) (y : Fin p → Eucl dy) (b : Fin p → ℝ) :
    finiteLipConst ε x a y b ≤
      4 + 8 * (maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
        secondMoment (finiteProbMeasure y b)) / ε := by
  let lamX := maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a))
  let M2 := secondMoment (finiteProbMeasure y b)
  let sX := Real.sqrt lamX
  let sY := Real.sqrt M2
  let u : Eucl 2 := WithLp.toLp 2 ![sX, sY]
  have hlamX_nn : 0 ≤ lamX := maxEigenvalue_nonneg _
  have hM2_nn : 0 ≤ M2 := secondMoment_nonneg _
  have hu_sq : ‖u‖ ^ 2 = lamX + M2 := by
    rw [eucl_norm_sq_eq_sum, Fin.sum_univ_two]
    simp [u, sX, sY, Real.sq_sqrt hlamX_nn, Real.sq_sqrt hM2_nn]
  have hM_nn : 0 ≤ 4 + 8 * (lamX + M2) / ε := by positivity
  rw [finiteLipConst_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ ?_
  let D : Eucl 2 := WithLp.toLp 2 ![4 * v 0, 2 * v 1]
  have hsplit : Matrix.toEuclideanCLM (𝕜 := ℝ) (finiteLipMatrix ε x a y b) v =
      D + ((8 / ε) * ⟪u, v⟫) • u := by
    ext r; fin_cases r
    · rw [toEuclideanCLM_two_apply]
      simp [finiteLipMatrix, D, u, eucl_inner_eq_sum, Fin.sum_univ_two]; ring
    · rw [toEuclideanCLM_two_apply]
      simp [finiteLipMatrix, D, u, eucl_inner_eq_sum, Fin.sum_univ_two]; ring
  have hD_le : ‖D‖ ≤ 4 * ‖v‖ := by
    have hsq : ‖D‖ ^ 2 ≤ (4 * ‖v‖) ^ 2 := by
      rw [eucl_norm_sq_eq_sum, Fin.sum_univ_two, mul_pow, eucl_norm_sq_eq_sum, Fin.sum_univ_two]
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg D), Real.sqrt_sq (by positivity)] at hsqrt
  have hR_le : ‖((8 / ε) * ⟪u, v⟫) • u‖ ≤ (8 * (lamX + M2) / ε) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 / ε)]
    calc (8 / ε) * |⟪u, v⟫| * ‖u‖
        ≤ (8 / ε) * (‖u‖ * ‖v‖) * ‖u‖ := by
          gcongr; exact abs_real_inner_le_norm u v
      _ = (8 * ‖u‖ ^ 2 / ε) * ‖v‖ := by ring
      _ = (8 * (lamX + M2) / ε) * ‖v‖ := by rw [hu_sq]
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hD_le hR_le).trans_eq (by ring))

/-! ### 3. Curvature, Strong Monotonicity, and Lipschitz Continuity of `finiteSaddleOp` -/

private lemma finite_lpCrossMoment_combo {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (a b : ℝ) (m₁ m₂ : Lp (Eucl dy) 2 μ) :
    lpCrossMoment (a • m₁ + b • m₂) = a • lpCrossMoment m₁ + b • lpCrossMoment m₂ := by
  ext i j
  simp only [lpCrossMoment_def, mapCrossMoment_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : Integrable (fun x : Eucl dx ↦ x i * m₁ x j) μ :=
    integrable_coord_mul_of_memLp_two hμ (Lp.memLp m₁) i j
  have h2 : Integrable (fun x : Eucl dx ↦ x i * m₂ x j) μ :=
    integrable_coord_mul_of_memLp_two hμ (Lp.memLp m₂) i j
  have hae : (fun x ↦ x i * (a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x j) =ᵐ[μ]
      fun x ↦ a * (x i * m₁ x j) + b * (x i * m₂ x j) := by
    filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂]
      with x hadd hs1 hs2
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hs1 hs2 ⊢
    rw [hadd]
    simp only [PiLp.add_apply]
    rw [hs1, hs2]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_add (h1.const_mul a) (h2.const_mul b),
    integral_const_mul, integral_const_mul]

private lemma finite_lpCrossMoment_sub {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (m₁ m₂ : Lp (Eucl dy) 2 μ) :
    lpCrossMoment (m₁ - m₂) = lpCrossMoment m₁ - lpCrossMoment m₂ := by
  have h := finite_lpCrossMoment_combo hμ 1 (-1) m₁ m₂
  simpa [sub_eq_add_neg] using h

private lemma finite_matrix_norm_sq_combo_excess {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a * ‖M₁‖ ^ 2 + b * ‖M₂‖ ^ 2 - ‖a • M₁ + b • M₂‖ ^ 2 = a * b * ‖M₁ - M₂‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (a + b) * (a * M₁ i j ^ 2 + b * M₂ i j ^ 2) -
      (a * M₁ i j + b * M₂ i j) ^ 2 = a * b * (M₁ i j - M₂ i j) ^ 2 := by ring
  rwa [hab, one_mul] at h

/-- Strong convexity of $A \mapsto F_\varepsilon(A, B)$ with modulus
$4 - 8 \lambda_{\max}(S_\mu) / \varepsilon$. -/
theorem strongConvexOn_finiteRidgeEnvelope_fst {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    StrongConvexOn Set.univ
      (4 - 8 * maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) / ε)
      (fun A ↦ finiteRidgeEnvelope ε x a y b A B) := by
  let μ := finiteProbMeasure x a
  let ν := finiteProbMeasure y b
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  let _ := isProbabilityMeasure_finiteProbMeasure y hb
  let hμ := memLp_id_two_finiteProbMeasure x ha
  let hν := memLp_id_two_finiteProbMeasure y hb
  let lamX := maxEigenvalue (secondMomentMatrix μ)
  have heq : (fun A ↦ finiteRidgeEnvelope ε x a y b A B) =
      fun A ↦ ridgeEnvelope ε μ ν A B :=
    funext fun A ↦ finiteRidgeEnvelope_eq_ridgeEnvelope hε.le x ha_pos ha hb y A hB
  rw [heq]
  refine ⟨convex_univ, fun A₁ _ A₂ _ u v hu hv huv ↦ ?_⟩
  let m₁ := ridgeOptMap hμ hν hε A₁ hB
  let m₂ := ridgeOptMap hμ hν hε A₂ hB
  let mt := u • m₁ + v • m₂
  let At := u • A₁ + v • A₂
  let dm := m₁ - m₂
  let dA := A₁ - A₂
  obtain ⟨hm₁_mem, _, hm₁_val, _⟩ := ridgeOptMap_spec hμ hν hε A₁ hB
  obtain ⟨hm₂_mem, _, hm₂_val, _⟩ := ridgeOptMap_spec hμ hν hε A₂ hB
  obtain ⟨_, hmin_t, hval_t, _⟩ := ridgeOptMap_spec hμ hν hε At hB
  have hmt_mem : mt ∈ admissibleMapSet μ ν := convex_admissibleMapSet hm₁_mem hm₂_mem hu hv huv
  have hle_t : ridgeEnvelope ε μ ν At B ≤ ridgeMapMatrixFunc ε μ mt At B := by
    rw [ridgeEnvelope_def, ridgeMapMatrixFunc_def, ← hval_t]
    linarith [isMinOn_iff.mp hmin_t mt hmt_mem]
  have hsplit : ∀ A m, ridgeMapMatrixFunc ε μ m A B =
      2 * ‖A - lpCrossMoment m‖ ^ 2 + (ε * ‖m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) - ‖B‖ ^ 2 +
        ∫ z, ridgeCost 0 0 B z (m z) ∂μ := fun A m ↦ by
    rw [ridgeMapMatrixFunc_eq_moment_inner hμ ε m A B,
      integral_ridgeCost_eq_inner_moments hμ 0 m 0 B]
    have hsq := two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)
    simp only [inner_zero_left, mul_zero, zero_add]
    linarith
  have he1 : ridgeEnvelope ε μ ν A₁ B = ridgeMapMatrixFunc ε μ m₁ A₁ B := by
    rw [ridgeEnvelope_def, ridgeMapMatrixFunc_def, hm₁_val]
  have he2 : ridgeEnvelope ε μ ν A₂ B = ridgeMapMatrixFunc ε μ m₂ A₂ B := by
    rw [ridgeEnvelope_def, ridgeMapMatrixFunc_def, hm₂_val]
  have hlin_M := finite_lpCrossMoment_combo hμ u v m₁ m₂
  have hsub_M : lpCrossMoment dm = lpCrossMoment m₁ - lpCrossMoment m₂ :=
    finite_lpCrossMoment_sub hμ m₁ m₂
  have hdiff_AM : At - lpCrossMoment mt =
      u • (A₁ - lpCrossMoment m₁) + v • (A₂ - lpCrossMoment m₂) := by
    rw [hlin_M, smul_sub, smul_sub]; dsimp only [At]; abel
  have hex1 := finite_matrix_norm_sq_combo_excess (A₁ - lpCrossMoment m₁)
    (A₂ - lpCrossMoment m₂) huv
  have hex_m := norm_sq_combo_excess m₁ m₂ huv
  have hex_M : u * ‖lpCrossMoment m₁‖ ^ 2 + v * ‖lpCrossMoment m₂‖ ^ 2 -
      ‖lpCrossMoment mt‖ ^ 2 = u * v * ‖lpCrossMoment dm‖ ^ 2 := by
    rw [hlin_M, hsub_M]
    exact finite_matrix_norm_sq_combo_excess (lpCrossMoment m₁) (lpCrossMoment m₂) huv
  have hB_conv : (∫ z, ridgeCost 0 0 B z (mt z) ∂μ) ≤
      u * (∫ z, ridgeCost 0 0 B z (m₁ z) ∂μ) + v * (∫ z, ridgeCost 0 0 B z (m₂ z) ∂μ) := by
    have hint_c := integrable_ridgeCost_lp hμ 0 0 B mt
    have hint₁ := integrable_ridgeCost_lp hμ 0 0 B m₁
    have hint₂ := integrable_ridgeCost_lp hμ 0 0 B m₂
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint₁.const_mul u) (hint₂.const_mul v)]
    refine integral_mono_ae hint_c ((hint₁.const_mul u).fun_add (hint₂.const_mul v)) ?_
    filter_upwards [Lp.coeFn_add (u • m₁) (v • m₂), Lp.coeFn_smul u m₁,
      Lp.coeFn_smul v m₂] with z hadd hs1 hs2
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hs1 hs2
    rw [hadd, hs1, hs2]
    simp only [ridgeCost_def, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
      inner_zero_right]
    have hex := quad_bilinear_excess (ridgeMatrix B 0) (m₁ z) (m₂ z) huv
    have hcurv : 0 ≤ ⟪m₁ z - m₂ z, (ridgeMatrix B 0).toEuclideanLin (m₁ z - m₂ z)⟫ := by
      simp only [ridgeMatrix_def, zero_smul, add_zero, map_smul, LinearMap.smul_apply,
        real_inner_smul_right]
      linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB (m₁ z - m₂ z)]
    linarith [mul_nonneg (mul_nonneg hu hv) hcurv]
  have hspec_dm : ‖lpCrossMoment dm‖ ≤ Real.sqrt lamX * ‖dm‖ := by
    have h1 := norm_lpCrossMoment_sq_le_maxEigenvalue hμ dm
    have hsqrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (maxEigenvalue_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hcs_dm : ⟪dA, lpCrossMoment dm⟫ ≤ Real.sqrt lamX * ‖dA‖ * ‖dm‖ :=
    (real_inner_le_norm dA _).trans
      ((mul_le_mul_of_nonneg_left hspec_dm (norm_nonneg dA)).trans_eq (by ring))
  have hyoung : 4 * (Real.sqrt lamX * ‖dA‖ * ‖dm‖) ≤
      (4 * lamX / ε) * ‖dA‖ ^ 2 + ε * ‖dm‖ ^ 2 := by
    have hsq_nonneg : 0 ≤ (2 * Real.sqrt lamX * ‖dA‖ / Real.sqrt ε - Real.sqrt ε * ‖dm‖) ^ 2 :=
      sq_nonneg _
    have hε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hid : (2 * Real.sqrt lamX * ‖dA‖ / Real.sqrt ε - Real.sqrt ε * ‖dm‖) ^ 2 =
        (4 * lamX / ε) * ‖dA‖ ^ 2 + ε * ‖dm‖ ^ 2 - 4 * (Real.sqrt lamX * ‖dA‖ * ‖dm‖) := by
      field_simp [hε_ne]
      rw [Real.sq_sqrt hε.le]
      ring_nf
      rw [Real.sq_sqrt (maxEigenvalue_nonneg _)]
      ring
    linarith
  have hquad_curv : ((4 - 8 * lamX / ε) / 2) * ‖dA‖ ^ 2 ≤
      2 * ‖dA - lpCrossMoment dm‖ ^ 2 + (ε * ‖dm‖ ^ 2 - 2 * ‖lpCrossMoment dm‖ ^ 2) := by
    have heq_lhs : ((4 - 8 * lamX / ε) / 2) * ‖dA‖ ^ 2 =
        2 * ‖dA‖ ^ 2 - (4 * lamX / ε) * ‖dA‖ ^ 2 := by ring
    rw [heq_lhs, norm_sub_sq_real dA (lpCrossMoment dm)]
    linarith
  have ha_B : u * ‖B‖ ^ 2 + v * ‖B‖ ^ 2 = ‖B‖ ^ 2 := by rw [← add_mul, huv, one_mul]
  have hdiff_dA : (A₁ - lpCrossMoment m₁) - (A₂ - lpCrossMoment m₂) = dA - lpCrossMoment dm := by
    rw [hsub_M]; dsimp only [dA]; abel
  have hmain_diff :
      u * ridgeMapMatrixFunc ε μ m₁ A₁ B + v * ridgeMapMatrixFunc ε μ m₂ A₂ B -
          ridgeMapMatrixFunc ε μ mt At B ≥
        u * v * ((4 - 8 * lamX / ε) / 2 * ‖dA‖ ^ 2) := by
    rw [hsplit A₁ m₁, hsplit A₂ m₂, hsplit At mt, hdiff_AM]
    have h1 : 2 * (u * ‖A₁ - lpCrossMoment m₁‖ ^ 2 + v * ‖A₂ - lpCrossMoment m₂‖ ^ 2 -
        ‖u • (A₁ - lpCrossMoment m₁) + v • (A₂ - lpCrossMoment m₂)‖ ^ 2) =
        2 * (u * v * ‖dA - lpCrossMoment dm‖ ^ 2) := by
      rw [hex1, hdiff_dA]
    have h2 : ε * (u * ‖m₁‖ ^ 2 + v * ‖m₂‖ ^ 2 - ‖mt‖ ^ 2) -
        2 * (u * ‖lpCrossMoment m₁‖ ^ 2 + v * ‖lpCrossMoment m₂‖ ^ 2 -
          ‖lpCrossMoment mt‖ ^ 2) =
        u * v * (ε * ‖dm‖ ^ 2 - 2 * ‖lpCrossMoment dm‖ ^ 2) := by
      rw [hex_m, hex_M]; ring
    have hB_diff : 0 ≤ u * (∫ z, ridgeCost 0 0 B z (m₁ z) ∂μ) +
        v * (∫ z, ridgeCost 0 0 B z (m₂ z) ∂μ) -
        ∫ z, ridgeCost 0 0 B z (mt z) ∂μ := by
      simpa only [smul_eq_mul] using sub_nonneg.mpr hB_conv
    have huv_curv : u * v * (((4 - 8 * lamX / ε) / 2) * ‖dA‖ ^ 2) ≤
        u * v * (2 * ‖dA - lpCrossMoment dm‖ ^ 2 +
          (ε * ‖dm‖ ^ 2 - 2 * ‖lpCrossMoment dm‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hquad_curv (mul_nonneg hu hv)
    linarith
  dsimp only
  simp only [smul_eq_mul]
  calc ridgeEnvelope ε μ ν At B
      ≤ ridgeMapMatrixFunc ε μ mt At B := hle_t
    _ ≤ u * ridgeMapMatrixFunc ε μ m₁ A₁ B + v * ridgeMapMatrixFunc ε μ m₂ A₂ B -
          u * v * ((4 - 8 * lamX / ε) / 2 * ‖dA‖ ^ 2) := by linarith
    _ = u * ridgeEnvelope ε μ ν A₁ B + v * ridgeEnvelope ε μ ν A₂ B -
          u * v * ((4 - 8 * lamX / ε) / 2 * ‖dA‖ ^ 2) := by rw [he1, he2]

/-- Strong concavity of $B \mapsto F_\varepsilon(A, B)$ on $\mathcal{B}_2(\nu)$ with modulus $2$. -/
theorem strongConcaveOn_finiteRidgeEnvelope_snd {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A : Matrix (Fin dx) (Fin dy) ℝ) :
    StrongConcaveOn (outerBallB (finiteProbMeasure y b)) 2
      (fun B ↦ finiteRidgeEnvelope ε x a y b A B) := by
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  let _ := isProbabilityMeasure_finiteProbMeasure y hb
  have hsc := (strongConcaveOn_ridgeEnvelope_snd (memLp_id_two_finiteProbMeasure x ha)
    (memLp_id_two_finiteProbMeasure y hb) hε A).1
  refine ⟨hsc.1, fun B₁ hB₁ B₂ hB₂ u v hu hv huv ↦ ?_⟩
  have hBt := hsc.1 hB₁ hB₂ hu hv huv
  dsimp only
  rw [finiteRidgeEnvelope_eq_ridgeEnvelope hε.le x ha_pos ha hb y A (mem_outerBallB_iff.mp hB₁).1,
    finiteRidgeEnvelope_eq_ridgeEnvelope hε.le x ha_pos ha hb y A (mem_outerBallB_iff.mp hB₂).1,
    finiteRidgeEnvelope_eq_ridgeEnvelope hε.le x ha_pos ha hb y A (mem_outerBallB_iff.mp hBt).1]
  exact hsc.2 hB₁ hB₂ hu hv huv

private lemma matrix_strongConvexOn_inner {m n : ℕ} {s : Set (Matrix (Fin m) (Fin n) ℝ)}
    {c : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (h : StrongConvexOn s c f) :
    @StrongConvexOn (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace s c f := by
  let instN : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) :=
    Matrix.frobeniusInnerProductSpace.toNormedSpace
  change @UniformConvexOn (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup instN
    s (fun r ↦ c / 2 * r ^ 2) f
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have ha_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) a x =
        a • x :=
      matrix_inner_smul_eq a x
    have hb_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) b y =
        b • y :=
      matrix_inner_smul_eq b y
    have hmem := h.1 hx hy ha hb hab
    rw [ha_eq, hb_eq]
    exact hmem
  · intro x hx y hy a b ha hb hab
    have ha_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) a x =
        a • x :=
      matrix_inner_smul_eq a x
    have hb_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) b y =
        b • y :=
      matrix_inner_smul_eq b y
    have hineq := h.2 hx hy ha hb hab
    rw [ha_eq, hb_eq]
    exact hineq

private lemma matrix_strongConcaveOn_inner {m n : ℕ} {s : Set (Matrix (Fin m) (Fin n) ℝ)}
    {c : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (h : StrongConcaveOn s c f) :
    @StrongConcaveOn (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace s c f := by
  let instN : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) :=
    Matrix.frobeniusInnerProductSpace.toNormedSpace
  change @UniformConcaveOn (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup instN
    s (fun r ↦ c / 2 * r ^ 2) f
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have ha_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) a x =
        a • x :=
      matrix_inner_smul_eq a x
    have hb_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) b y =
        b • y :=
      matrix_inner_smul_eq b y
    have hmem := h.1 hx hy ha hb hab
    rw [ha_eq, hb_eq]
    exact hmem
  · intro x hx y hy a b ha hb hab
    have ha_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) a x =
        a • x :=
      matrix_inner_smul_eq a x
    have hb_eq : @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@instHSMul _ _ instN.toModule.toDistribMulAction.toDistribSMul.toSMul) b y =
        b • y :=
      matrix_inner_smul_eq b y
    have hineq := h.2 hx hy ha hb hab
    rw [ha_eq, hb_eq]
    exact hineq

private lemma saddle_monotone_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : Set F} {f : E → F → ℝ} {gA : E → F → E} {gB : E → F → F}
    {β μ α : ℝ} (hαβ : α ≤ β) (hαμ : α ≤ μ)
    {A₁ A₂ : E} {B₁ B₂ : F} (hB₁ : B₁ ∈ K) (hB₂ : B₂ ∈ K)
    (hconv₁ : StrongConvexOn Set.univ β (fun A ↦ f A B₁))
    (hconv₂ : StrongConvexOn Set.univ β (fun A ↦ f A B₂))
    (hconc₁ : StrongConcaveOn K μ (fun B ↦ f A₁ B))
    (hconc₂ : StrongConcaveOn K μ (fun B ↦ f A₂ B))
    (hgA₁ : HasGradientAt (fun A ↦ f A B₁) (gA A₁ B₁) A₁)
    (hgA₂ : HasGradientAt (fun A ↦ f A B₂) (gA A₂ B₂) A₂)
    (hgB₁ : HasGradientAt (fun B ↦ f A₁ B) (gB A₁ B₁) B₁)
    (hgB₂ : HasGradientAt (fun B ↦ f A₂ B) (gB A₂ B₂) B₂) :
    α * (‖A₁ - A₂‖ ^ 2 + ‖B₁ - B₂‖ ^ 2) ≤
      ⟪gA A₁ B₁ - gA A₂ B₂, A₁ - A₂⟫ + ⟪(-gB A₁ B₁) - (-gB A₂ B₂), B₁ - B₂⟫ := by
  have hfA₁ : HasFDerivWithinAt (fun A ↦ f A B₁) (innerSL ℝ (gA A₁ B₁)) Set.univ A₁ :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgA₁).hasFDerivWithinAt
  have hfA₂ : HasFDerivWithinAt (fun A ↦ f A B₂) (innerSL ℝ (gA A₂ B₂)) Set.univ A₂ :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgA₂).hasFDerivWithinAt
  have hfB₁ : HasFDerivAt (fun B ↦ f A₁ B) (innerSL ℝ (gB A₁ B₁)) B₁ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgB₁
  have hfB₂ : HasFDerivAt (fun B ↦ f A₂ B) (innerSL ℝ (gB A₂ B₂)) B₂ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgB₂
  have hA12 := hconv₁.add_add_le_of_hasFDerivWithinAt (mem_univ A₁) (mem_univ A₂) hfA₁
  have hA21 := hconv₂.add_add_le_of_hasFDerivWithinAt (mem_univ A₂) (mem_univ A₁) hfA₂
  have hB12 := Optimization.le_add_inner_sub_half_of_strongConcaveOn hconc₁ hB₁ hB₂ hfB₁
  have hB21 := Optimization.le_add_inner_sub_half_of_strongConcaveOn hconc₂ hB₂ hB₁ hfB₂
  simp only [innerSL_apply_apply] at hA12 hA21
  have hA_flip : ⟪gA A₁ B₁, A₂ - A₁⟫ = -⟪gA A₁ B₁, A₁ - A₂⟫ := by
    rw [show A₂ - A₁ = -(A₁ - A₂) by abel, inner_neg_right]
  have hB_flip : ⟪gB A₁ B₁, B₂ - B₁⟫ = -⟪gB A₁ B₁, B₁ - B₂⟫ := by
    rw [show B₂ - B₁ = -(B₁ - B₂) by abel, inner_neg_right]
  have hnorm_A : ‖A₁ - A₂‖ ^ 2 = ‖A₂ - A₁‖ ^ 2 := norm_sub_rev A₁ A₂ ▸ rfl
  have hnorm_B : ‖B₁ - B₂‖ ^ 2 = ‖B₂ - B₁‖ ^ 2 := norm_sub_rev B₁ B₂ ▸ rfl
  rw [hA_flip, ← hnorm_A] at hA12
  rw [hB_flip, ← hnorm_B] at hB12
  have hcomb : β * ‖A₁ - A₂‖ ^ 2 + μ * ‖B₁ - B₂‖ ^ 2 ≤
      ⟪gA A₁ B₁ - gA A₂ B₂, A₁ - A₂⟫ + ⟪(-gB A₁ B₁) - (-gB A₂ B₂), B₁ - B₂⟫ := by
    rw [inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left]
    linarith
  have hlow : α * (‖A₁ - A₂‖ ^ 2 + ‖B₁ - B₂‖ ^ 2) ≤ β * ‖A₁ - A₂‖ ^ 2 + μ * ‖B₁ - B₂‖ ^ 2 := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hαβ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hαμ (sq_nonneg _))
  exact hlow.trans hcomb

/-- Strong monotonicity of `finiteSaddleOp` on `outerBallSet μ ν` with modulus
`finiteMonotoneModulus ε x a`. -/
theorem stronglyMonotone_finiteSaddleOp {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy) :
    GameTheory.IsStronglyMonotoneOperatorOn
      (outerBallSet (finiteProbMeasure x a) (finiteProbMeasure y b))
      (finiteMonotoneModulus ε x a) (finiteSaddleOp ε x a y b) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro z₁ hz₁ z₂ hz₂
  let A₁ := z₁.fst; let B₁ := z₁.snd
  let A₂ := z₂.fst; let B₂ := z₂.snd
  have hB₁ : B₁.PosSemidef := (mem_outerBallB_iff.mp hz₁.2).1
  have hB₂ : B₂.PosSemidef := (mem_outerBallB_iff.mp hz₂.2).1
  let gA : Matrix (Fin dx) (Fin dy) ℝ → Matrix (Fin dy) (Fin dy) ℝ →
      Matrix (Fin dx) (Fin dy) ℝ :=
    fun A B ↦ (finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).fst
  let gB : Matrix (Fin dx) (Fin dy) ℝ → Matrix (Fin dy) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ :=
    fun A B ↦ -(finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B))).snd
  have hg₁ := finiteSaddleOp_eq_grad hε x ha_pos ha hb y A₁ hB₁
  have hg₂ := finiteSaddleOp_eq_grad hε x ha_pos ha hb y A₂ hB₂
  have haux := saddle_monotone_aux
    (f := fun A B ↦ finiteRidgeEnvelope ε x a y b A B) (gA := gA) (gB := gB)
    (min_le_left _ _) (min_le_right _ _) hz₁.2 hz₂.2
    (matrix_strongConvexOn_inner (strongConvexOn_finiteRidgeEnvelope_fst hε x ha_pos ha hb y hB₁))
    (matrix_strongConvexOn_inner (strongConvexOn_finiteRidgeEnvelope_fst hε x ha_pos ha hb y hB₂))
    (matrix_strongConcaveOn_inner (strongConcaveOn_finiteRidgeEnvelope_snd hε x ha_pos ha hb y A₁))
    (matrix_strongConcaveOn_inner (strongConcaveOn_finiteRidgeEnvelope_snd hε x ha_pos ha hb y A₂))
    hg₁.1 hg₂.1 hg₁.2 hg₂.2
  have hnorm_eq : ‖z₁ - z₂‖ ^ 2 = ‖A₁ - A₂‖ ^ 2 + ‖B₁ - B₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  have hinner_eq : ⟪finiteSaddleOp ε x a y b z₁ - finiteSaddleOp ε x a y b z₂, z₁ - z₂⟫ =
      ⟪gA A₁ B₁ - gA A₂ B₂, A₁ - A₂⟫ + ⟪(-gB A₁ B₁) - (-gB A₂ B₂), B₁ - B₂⟫ := by
    rw [WithLp.prod_inner_apply]
    simp [gA, gB, A₁, B₁, A₂, B₂]
  rw [hnorm_eq, hinner_eq]
  exact haux

/-- Global $L$-Lipschitz continuity of `finiteSaddleOp` on `outerBallSet μ ν` with
$L = \lVert K \rVert_{\mathrm{op}}$. -/
theorem lipschitzOn_finiteSaddleOp {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i)
    (hb_pos : ∀ j, 0 < b j) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy) :
    ∀ z₁ ∈ outerBallSet (finiteProbMeasure x a) (finiteProbMeasure y b),
      ∀ z₂ ∈ outerBallSet (finiteProbMeasure x a) (finiteProbMeasure y b),
        ‖finiteSaddleOp ε x a y b z₁ - finiteSaddleOp ε x a y b z₂‖ ≤
          finiteLipConst ε x a y b * ‖z₁ - z₂‖ := by
  intro z₁ hz₁ z₂ hz₂
  let μ := finiteProbMeasure x a
  let ν := finiteProbMeasure y b
  let A₁ := z₁.fst; let B₁ := z₁.snd
  let A₂ := z₂.fst; let B₂ := z₂.snd
  have hB₁ : B₁.PosSemidef := (mem_outerBallB_iff.mp hz₁.2).1
  have hB₂ : B₂.PosSemidef := (mem_outerBallB_iff.mp hz₂.2).1
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  let lamX := maxEigenvalue (secondMomentMatrix μ)
  let M2 := secondMoment ν
  let sX := Real.sqrt lamX
  let sY := Real.sqrt M2
  let dm := Real.sqrt (∑ i : Fin n, a i *
    ‖finiteOptMean ε x a y b A₁ B₁ i - finiteOptMean ε x a y b A₂ B₂ i‖ ^ 2)
  have hlamX_nn : 0 ≤ lamX := maxEigenvalue_nonneg _
  have hM2_nn : 0 ≤ M2 := secondMoment_nonneg _
  have hdm_nn : 0 ≤ dm := Real.sqrt_nonneg _
  have hdm_bd : dm ≤ (2 / ε) * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖) :=
    norm_finiteOptMean_sub_le hε x ha_pos ha hb y A₁ A₂ hB₁ hB₂
  have hM_bd : ‖finiteOptCrossMoment ε x a y b A₁ B₁ - finiteOptCrossMoment ε x a y b A₂ B₂‖ ≤
      sX * dm := by
    have h := norm_finiteCrossMoment_sub_le x ha_nn y (finiteOptPlan ε x a y b A₁ B₁)
      (finiteOptPlan ε x a y b A₂ B₂)
    rwa [← finiteOptCrossMoment_def, ← finiteOptCrossMoment_def, ← finiteOptMean_def,
      ← finiteOptMean_def, Real.sqrt_mul hlamX_nn] at h
  have hS_bd : ‖finiteOptSecondMoment ε x a y b A₁ B₁ - finiteOptSecondMoment ε x a y b A₂ B₂‖ ≤
      2 * sY * dm := by
    have h := norm_finiteSecondMoment_sub_le ha_pos hb_pos y
      (finiteOptPlan_spec ε x ha hb y A₁ B₁).1 (finiteOptPlan_spec ε x ha hb y A₂ B₂).1
    rwa [← finiteOptSecondMoment_def, ← finiteOptSecondMoment_def, ← finiteOptMean_def,
      ← finiteOptMean_def] at h
  let v : Eucl 2 := WithLp.toLp 2 ![‖A₁ - A₂‖, ‖B₁ - B₂‖]
  let Kv := Matrix.toEuclideanCLM (𝕜 := ℝ) (finiteLipMatrix ε x a y b) v
  have hKv₀ : Kv 0 = 4 * ‖A₁ - A₂‖ + (8 / ε) * (sX * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖)) := by
    dsimp only [Kv]
    rw [toEuclideanCLM_two_apply]
    simp [finiteLipMatrix, v]
    ring
  have hKv₁ : Kv 1 = 2 * ‖B₁ - B₂‖ + (8 / ε) * (sY * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖)) := by
    dsimp only [Kv]
    rw [toEuclideanCLM_two_apply]
    simp [finiteLipMatrix, v]
    ring
  have hG₁ : ‖(finiteSaddleOp ε x a y b z₁).fst - (finiteSaddleOp ε x a y b z₂).fst‖ ≤ Kv 0 := by
    have hdiff : (finiteSaddleOp ε x a y b z₁).fst - (finiteSaddleOp ε x a y b z₂).fst =
        (4 : ℝ) • ((A₁ - A₂) -
          (finiteOptCrossMoment ε x a y b A₁ B₁ - finiteOptCrossMoment ε x a y b A₂ B₂)) := by
      ext r s
      simp only [finiteSaddleOp_fst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
    have h1 := norm_sub_le (A₁ - A₂)
      (finiteOptCrossMoment ε x a y b A₁ B₁ - finiteOptCrossMoment ε x a y b A₂ B₂)
    have h1_4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4)
    have h2 : sX * dm ≤ sX * ((2 / ε) * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖)) :=
      mul_le_mul_of_nonneg_left hdm_bd (Real.sqrt_nonneg _)
    have h4_bound : 4 * (‖A₁ - A₂‖ +
        ‖finiteOptCrossMoment ε x a y b A₁ B₁ - finiteOptCrossMoment ε x a y b A₂ B₂‖) ≤
        Kv 0 := by
      rw [hKv₀]
      calc 4 * (‖A₁ - A₂‖ +
            ‖finiteOptCrossMoment ε x a y b A₁ B₁ - finiteOptCrossMoment ε x a y b A₂ B₂‖)
          ≤ 4 * (‖A₁ - A₂‖ + sX * dm) := by linarith
        _ ≤ 4 * (‖A₁ - A₂‖ + sX * ((2 / ε) * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖))) := by linarith
        _ = 4 * ‖A₁ - A₂‖ + (8 / ε) * (sX * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖)) := by ring
    exact h1_4.trans h4_bound
  have hG₂ : ‖(finiteSaddleOp ε x a y b z₁).snd - (finiteSaddleOp ε x a y b z₂).snd‖ ≤ Kv 1 := by
    have hdiff : (finiteSaddleOp ε x a y b z₁).snd - (finiteSaddleOp ε x a y b z₂).snd =
        (2 : ℝ) • ((B₁ - B₂) -
          (finiteOptSecondMoment ε x a y b A₁ B₁ - finiteOptSecondMoment ε x a y b A₂ B₂)) := by
      ext r s
      simp only [finiteSaddleOp_snd, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have h1 := norm_sub_le (B₁ - B₂)
      (finiteOptSecondMoment ε x a y b A₁ B₁ - finiteOptSecondMoment ε x a y b A₂ B₂)
    have h1_2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2)
    have h2 : 2 * sY * dm ≤ 2 * sY * ((2 / ε) * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖)) :=
      mul_le_mul_of_nonneg_left hdm_bd (by positivity)
    have h2_bound : 2 * (‖B₁ - B₂‖ +
        ‖finiteOptSecondMoment ε x a y b A₁ B₁ - finiteOptSecondMoment ε x a y b A₂ B₂‖) ≤
        Kv 1 := by
      rw [hKv₁]
      calc 2 * (‖B₁ - B₂‖ +
            ‖finiteOptSecondMoment ε x a y b A₁ B₁ - finiteOptSecondMoment ε x a y b A₂ B₂‖)
          ≤ 2 * (‖B₁ - B₂‖ + 2 * sY * dm) := by linarith
        _ ≤ 2 * (‖B₁ - B₂‖ + 2 * sY * ((2 / ε) * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖))) := by linarith
        _ = 2 * ‖B₁ - B₂‖ + (8 / ε) * (sY * (sX * ‖A₁ - A₂‖ + sY * ‖B₁ - B₂‖)) := by ring
    exact h1_2.trans h2_bound
  have hv_norm : ‖v‖ = ‖z₁ - z₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)),
      eucl_norm_sq_eq_sum, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    simp [v, A₁, B₁, A₂, B₂]
  have hsq : ‖finiteSaddleOp ε x a y b z₁ - finiteSaddleOp ε x a y b z₂‖ ^ 2 ≤
      (finiteLipConst ε x a y b * ‖z₁ - z₂‖) ^ 2 := by
    have hsq₁ : ‖(finiteSaddleOp ε x a y b z₁).fst - (finiteSaddleOp ε x a y b z₂).fst‖ ^ 2 ≤
        (Kv 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hG₁ 2
    have hsq₂ : ‖(finiteSaddleOp ε x a y b z₁).snd - (finiteSaddleOp ε x a y b z₂).snd‖ ^ 2 ≤
        (Kv 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hG₂ 2
    have hKv_sq : ‖Kv‖ ^ 2 ≤ (finiteLipConst ε x a y b * ‖z₁ - z₂‖) ^ 2 := by
      rw [← hv_norm, finiteLipConst_def]
      exact pow_le_pow_left₀ (norm_nonneg Kv)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (finiteLipMatrix ε x a y b)).le_opNorm v) 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
    have hKv_sum : (Kv 0) ^ 2 + (Kv 1) ^ 2 = ‖Kv‖ ^ 2 := by
      rw [eucl_norm_sq_eq_sum, Fin.sum_univ_two]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hL_nn : 0 ≤ finiteLipConst ε x a y b :=
    (by norm_num : (0 : ℝ) ≤ 4).trans (four_le_finiteLipConst hε x a y b)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hL_nn (norm_nonneg _))] at hsqrt

end Papers.arxiv_2608_25145

end
