module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_26065.MatrixSchattenNCK
import Papers.arxiv_2606_26065.SchattenFlattenings
import Papers.arxiv_2606_26065.WickDecoupling

/-!
# Finite-Rank Four-Flattening Second-Chaos Inequality

Formalizes the finite-rank four-flattening second-chaos inequality (`\label{thm:four-abstract}`,
`\eqref{eq:abstract-bound}`) of `arXiv:2606.26065` ("Localized Centered Second-Chaos Operators"),
building on Banach-valued Wick decoupling in `Papers.arxiv_2606_26065.WickDecoupling` and the
real-Gaussian matrix noncommutative Khintchine bound in
`Papers.arxiv_2606_26065.MatrixSchattenNCK`.

## Main declarations

* `Papers.arxiv_2606_26065.memLp_finiteRankDecoupledChaos`: `L^r` membership of a finite-rank
  decoupled second-chaos operator for `0 < r < ∞`.
* `Papers.arxiv_2606_26065.eLpNorm_opNorm_finiteRankDecoupledChaos_le`: finite-rank
  four-flattening second-chaos inequality (`\label{thm:four-abstract}`,
  `\eqref{eq:abstract-bound}`): for `2 ≤ p ≤ r`,
  `‖Z_H‖_{L^p(Ω; ℒ(𝒞, ℰ))} ≤ 8 r (‖F₁‖_{𝔖_r} + ‖F₂‖_{𝔖_r} + ‖F₃‖_{𝔖_r} + ‖F₄‖_{𝔖_r})`.

## Source correspondence

Formalizes the finite-rank bound in Theorem `\label{thm:four-abstract}`
(`\eqref{eq:abstract-bound}`) of Section 2.1 in `zgq123456.tex`
(`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_26065

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

section FiniteRankFourFlattening

private def orthoSynth {U ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [Fintype ι] (u : ι → U) : EuclideanSpace ℝ ι →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : ι, x i • u i
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }

private lemma orthoSynth_apply {U ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [Fintype ι] (u : ι → U) (x : EuclideanSpace ℝ ι) :
    orthoSynth u x = ∑ i : ι, x i • u i := rfl

private lemma norm_orthoSynth_le {U ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [Fintype ι] {u : ι → U} (hu : Orthonormal ℝ u) :
    ‖orthoSynth u‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [orthoSynth_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, sq_abs, orthonormal_iff_ite.mp hu, mul_ite, mul_one,
    mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]
  exact le_rfl

private lemma adjoint_orthoSynth_apply {U ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [Fintype ι] (u : ι → U) (y : U) (i : ι) :
    (ContinuousLinearMap.adjoint (orthoSynth u) y) i = ⟪u i, y⟫ := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (orthoSynth u) (EuclideanSpace.single i 1) y
  simpa [orthoSynth_apply, EuclideanSpace.inner_single_left, PiLp.inner_apply] using h

private lemma orthonormal_pureHilbertTensor {U V ι κ : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : ι → U} {v : κ → V} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (fun p : ι × κ ↦ pureHilbertTensor (u p.1) (v p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [pureHilbertTensor_def, UniformSpace.Completion.inner_coe,
    TensorProduct.inner_tmul, orthonormal_iff_ite.mp hu i₁ i₂,
    orthonormal_iff_ite.mp hv j₁ j₂]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private def mat1 {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    Matrix (Fin m₄) ((Fin m₁ × Fin m₂) × Fin m₃) ℝ := fun l p ↦ hCore p.1.1 p.1.2 p.2 l

private def mat2 {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    Matrix (Fin m₃) ((Fin m₁ × Fin m₂) × Fin m₄) ℝ := fun k p ↦ hCore p.1.1 p.1.2 k p.2

private def mat3 {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    Matrix (Fin m₂ × Fin m₄) (Fin m₁ × Fin m₃) ℝ := fun p q ↦ hCore q.1 p.1 q.2 p.2

private def mat4 {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    Matrix (Fin m₁ × Fin m₄) (Fin m₂ × Fin m₃) ℝ := fun p q ↦ hCore p.1 q.1 q.2 p.2

private def matT {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (i : Fin m₁) : Matrix (Fin m₄) (Fin m₂ × Fin m₃) ℝ := fun l q ↦ hCore i q.1 q.2 l

private def matU {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (i : Fin m₁) : Matrix (Fin m₂ × Fin m₄) (Fin m₃) ℝ := fun p k ↦ hCore i p.1 k p.2

private def matS {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (g : Fin m₁ → ℝ) (j : Fin m₂) : Matrix (Fin m₄) (Fin m₃) ℝ :=
  fun l k ↦ ∑ i : Fin m₁, g i * hCore i j k l

private def rowBlock {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (g : Fin m₁ → ℝ) : Matrix (Fin m₄) (Fin m₂ × Fin m₃) ℝ := fun l q ↦ matS hCore g q.1 l q.2

private def colBlock {m₁ m₂ m₃ m₄ : ℕ} (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (g : Fin m₁ → ℝ) : Matrix (Fin m₂ × Fin m₄) (Fin m₃) ℝ := fun p k ↦ matS hCore g p.1 p.2 k

private lemma rowBlock_eq_sum {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) (g : Fin m₁ → ℝ) :
    rowBlock hCore g = ∑ i : Fin m₁, g i • matT hCore i := by
  ext l ⟨j, k⟩; simp [rowBlock, matS, matT, Matrix.sum_apply]

private lemma colBlock_eq_sum {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) (g : Fin m₁ → ℝ) :
    colBlock hCore g = ∑ i : Fin m₁, g i • matU hCore i := by
  ext ⟨j, l⟩ k; simp [colBlock, matS, matU, Matrix.sum_apply]

private lemma sum_matS_mul_conjTranspose {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) (g : Fin m₁ → ℝ) :
    ∑ j : Fin m₂, matS hCore g j * Matrix.conjTranspose (matS hCore g j) =
      rowBlock hCore g * Matrix.conjTranspose (rowBlock hCore g) := by
  ext l₁ l₂; simp [Matrix.sum_apply, Matrix.mul_apply, rowBlock, Fintype.sum_prod_type]

private lemma sum_matS_conjTranspose_mul {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) (g : Fin m₁ → ℝ) :
    ∑ j : Fin m₂, Matrix.conjTranspose (matS hCore g j) * matS hCore g j =
      Matrix.conjTranspose (colBlock hCore g) * colBlock hCore g := by
  ext k₁ k₂; simp [Matrix.sum_apply, Matrix.mul_apply, colBlock, Fintype.sum_prod_type]

private lemma sum_matT_mul_conjTranspose {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    ∑ i : Fin m₁, matT hCore i * Matrix.conjTranspose (matT hCore i) =
      mat1 hCore * Matrix.conjTranspose (mat1 hCore) := by
  ext l₁ l₂; simp [Matrix.sum_apply, Matrix.mul_apply, matT, mat1, Fintype.sum_prod_type]

private lemma sum_matT_conjTranspose_mul {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    ∑ i : Fin m₁, Matrix.conjTranspose (matT hCore i) * matT hCore i =
      Matrix.conjTranspose (mat4 hCore) * mat4 hCore := by
  ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, matT, mat4, Fintype.sum_prod_type]

private lemma sum_matU_mul_conjTranspose {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    ∑ i : Fin m₁, matU hCore i * Matrix.conjTranspose (matU hCore i) =
      mat3 hCore * Matrix.conjTranspose (mat3 hCore) := by
  ext ⟨j₁, l₁⟩ ⟨j₂, l₂⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, matU, mat3, Fintype.sum_prod_type]

private lemma sum_matU_conjTranspose_mul {m₁ m₂ m₃ m₄ : ℕ}
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ) :
    ∑ i : Fin m₁, Matrix.conjTranspose (matU hCore i) * matU hCore i =
      mat2 hCore * Matrix.conjTranspose (mat2 hCore) := by
  ext k₁ k₂; simp [Matrix.sum_apply, Matrix.mul_apply, matU, mat2, Fintype.sum_prod_type]

private lemma schattenNorm_le_gauge_of_ortho {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq q] {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr1 : 1 ≤ r) (T : U →L[ℝ] V) (hT : TauCeti.IsSchatten r hr1 T)
    {u : q → U} {v : p → V} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (M : Matrix p q ℝ) (hM : ∀ i j, M i j = ⟪T (u j), v i⟫) :
    Matrix.schattenNorm r M ≤
      ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge T).toReal := by
  classical
  have hT_lt : (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge T < ⊤ := by
    simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
      TauCeti.OperatorGauge.mem_finiteSubmodule.1 hT
  have hop : M.toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.adjoint (orthoSynth v) ∘L T ∘L orthoSynth u := by
    refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [adjoint_orthoSynth_apply]
    simp [orthoSynth_apply, map_sum, map_smul, inner_sum, real_inner_smul_right,
      real_inner_comm, hM, mul_comm]
  have hL : ‖ContinuousLinearMap.adjoint (orthoSynth v)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ContinuousLinearMap.adjoint.norm_map]
    exact ENNReal.ofReal_le_one.mpr (norm_orthoSynth_le hv)
  have hR : ‖orthoSynth u‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (norm_orthoSynth_le hu)
  have hg : (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge
      (ContinuousLinearMap.adjoint (orthoSynth v) ∘L T ∘L orthoSynth u) ≤
      (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge T := by
    calc (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge
          (ContinuousLinearMap.adjoint (orthoSynth v) ∘L T ∘L orthoSynth u)
        ≤ ‖ContinuousLinearMap.adjoint (orthoSynth v)‖ₑ *
            (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge T * ‖orthoSynth u‖ₑ :=
          gauge_schatten_comp_comp_le hr1 _ T _
      _ ≤ 1 * (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge T * 1 := by gcongr
      _ = (TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge T := by simp
  rw [← hop, TauCeti.schatten_gauge_toEuclideanLin] at hg
  have htr := ENNReal.toReal_mono hT_lt.ne hg
  rwa [ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg r M)] at htr

private lemma mat_schattenNorm_bounds {𝒜 ℬ 𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    {r : ℝ} (hr1 : 1 ≤ r) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hf1 : TauCeti.IsSchatten r hr1 F.f1) (hf2 : TauCeti.IsSchatten r hr1 F.f2)
    (hf3 : TauCeti.IsSchatten r hr1 F.f3) (hf4 : TauCeti.IsSchatten r hr1 F.f4)
    {m₁ m₂ m₃ m₄ : ℕ} {a : Fin m₁ → 𝒜} {b : Fin m₂ → ℬ} {c : Fin m₃ → 𝒞} {e : Fin m₄ → ℰ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (he : Orthonormal ℝ e)
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (hH : ∀ x y z w, H x y z w =
      ∑ i, ∑ j, ∑ k, ∑ l, hCore i j k l * ⟪x, a i⟫ * ⟪y, b j⟫ * ⟪z, c k⟫ * ⟪w, e l⟫) :
    Matrix.schattenNorm r (mat1 hCore) ≤
        ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f1).toReal ∧
      Matrix.schattenNorm r (mat2 hCore) ≤
        ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f2).toReal ∧
      Matrix.schattenNorm r (mat3 hCore) ≤
        ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f3).toReal ∧
      Matrix.schattenNorm r (mat4 hCore) ≤
        ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f4).toReal := by
  classical
  have hb123 := orthonormal_pureHilbertTensor (orthonormal_pureHilbertTensor ha hb) hc
  have hb124 := orthonormal_pureHilbertTensor (orthonormal_pureHilbertTensor ha hb) he
  have hb13 := orthonormal_pureHilbertTensor ha hc
  have hb24 := orthonormal_pureHilbertTensor hb he
  have hb23 := orthonormal_pureHilbertTensor hb hc
  have hb14 := orthonormal_pureHilbertTensor ha he
  refine ⟨schattenNorm_le_gauge_of_ortho hr1 F.f1 hf1 hb123 he (mat1 hCore) ?_,
    schattenNorm_le_gauge_of_ortho hr1 F.f2 hf2 hb124 hc (mat2 hCore) ?_,
    schattenNorm_le_gauge_of_ortho hr1 F.f3 hf3 hb13 hb24 (mat3 hCore) ?_,
    schattenNorm_le_gauge_of_ortho hr1 F.f4 hf4 hb23 hb14 (mat4 hCore) ?_⟩
  · intro l ⟨⟨i, j⟩, k⟩
    simp [mat1, F.inner_f1, hH, orthonormal_iff_ite.mp ha, orthonormal_iff_ite.mp hb,
      orthonormal_iff_ite.mp hc, orthonormal_iff_ite.mp he]
  · intro k ⟨⟨i, j⟩, l⟩
    simp [mat2, F.inner_f2, hH, orthonormal_iff_ite.mp ha, orthonormal_iff_ite.mp hb,
      orthonormal_iff_ite.mp hc, orthonormal_iff_ite.mp he]
  · intro ⟨j, l⟩ ⟨i, k⟩
    simp [mat3, F.inner_f3, hH, orthonormal_iff_ite.mp ha, orthonormal_iff_ite.mp hb,
      orthonormal_iff_ite.mp hc, orthonormal_iff_ite.mp he]
  · intro ⟨i, l⟩ ⟨j, k⟩
    simp [mat4, F.inner_f4, hH, orthonormal_iff_ite.mp ha, orthonormal_iff_ite.mp hb,
      orthonormal_iff_ite.mp hc, orthonormal_iff_ite.mp he]

private lemma opNorm_finiteRankDecoupled_le {𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    {r : ℝ} (hr_pos : 0 < r) {m₁ m₂ m₃ m₄ : ℕ}
    {c : Fin m₃ → 𝒞} {e : Fin m₄ → ℰ} (hc : Orthonormal ℝ c) (he : Orthonormal ℝ e)
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (H_op : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ))
    (hHop : ∀ i j z, H_op i j z = ∑ k, ∑ l, (hCore i j k l * ⟪z, c k⟫) • e l)
    (g : Fin m₁ → ℝ) (h : Fin m₂ → ℝ) :
    ‖∑ i : Fin m₁, ∑ j : Fin m₂, (g i * h j) • H_op i j‖ ≤
      Matrix.schattenNorm r (∑ j : Fin m₂, h j • matS hCore g j) := by
  open scoped Matrix.Norms.L2Operator in
  let S : Matrix (Fin m₄) (Fin m₃) ℝ := ∑ j : Fin m₂, h j • matS hCore g j
  have hop : (∑ i : Fin m₁, ∑ j : Fin m₂, (g i * h j) • H_op i j) =
      orthoSynth e ∘L S.toEuclideanLin.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (orthoSynth c) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, hHop, orthoSynth_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, S, matS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      adjoint_orthoSynth_apply, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_smul,
      real_inner_comm (c _) z]
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, l, 2, i]; rw [Finset.sum_comm]
    conv_lhs => enter [2, l]; rw [Finset.sum_comm]
    conv_lhs => enter [2, l, 2, k]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [← Finset.sum_smul]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by ring
  have hcomp : ‖orthoSynth e ∘L S.toEuclideanLin.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (orthoSynth c)‖ ≤
      ‖orthoSynth e‖ * (‖S.toEuclideanLin.toContinuousLinearMap‖ *
        ‖ContinuousLinearMap.adjoint (orthoSynth c)‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  calc ‖∑ i : Fin m₁, ∑ j : Fin m₂, (g i * h j) • H_op i j‖
      ≤ ‖orthoSynth e‖ * (‖S.toEuclideanLin.toContinuousLinearMap‖ *
          ‖ContinuousLinearMap.adjoint (orthoSynth c)‖) := hop ▸ hcomp
    _ ≤ 1 * (‖S.toEuclideanLin.toContinuousLinearMap‖ * 1) := by
        have hc1 : ‖ContinuousLinearMap.adjoint (orthoSynth c)‖ ≤ 1 := by
          simpa [ContinuousLinearMap.adjoint.norm_map] using norm_orthoSynth_le hc
        exact mul_le_mul (norm_orthoSynth_le he) (mul_le_mul_of_nonneg_left hc1 (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖S‖ := by simp [Matrix.l2_opNorm_def]
    _ ≤ Matrix.schattenNorm r S := Matrix.l2_opNorm_le_schattenNorm hr_pos S

private lemma finiteRankDecoupledChaos_eq_sum {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ))
    {m₁ m₂ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂)
    (H : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ)) (ω : Ω) :
    finiteRankDecoupledChaos W1 W2 a b H ω =
      ∑ i : Fin m₁, ∑ j : Fin m₂, (W1 (a i) ω * W2 (b j) ω) • H i j := by
  ext c; simp [finiteRankDecoupledChaos_apply]

/-- `L^r` membership of a finite-rank decoupled second-chaos operator for `0 < r < ∞`. -/
lemma memLp_finiteRankDecoupledChaos {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    {m₁ m₂ : ℕ} (u : Fin m₁ → ℋ₁) (v : Fin m₂ → ℋ₂)
    (H_op : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ)) {r : ℝ} (hr_pos : 0 < r) :
    MemLp (fun ω ↦ finiteRankDecoupledChaos W1 W2 u v H_op ω) (ENNReal.ofReal r) P := by
  have _ : ENNReal.HolderTriple (ENNReal.ofReal (2 * r)) (ENNReal.ofReal (2 * r))
      (ENNReal.ofReal r) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring⟩
  simp_rw [finiteRankDecoupledChaos_eq_sum]
  refine memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ ?_
  let L_ij : ℝ →L[ℝ] (𝒞 →L[ℝ] ℰ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (H_op i j)
  have hmul : MemLp (fun ω ↦ W1 (u i) ω * W2 (v j) ω) (ENNReal.ofReal r) P := by
    simpa [mul_comm] using
      (hW2.memLp (v j) ENNReal.ofReal_ne_top).fun_mul
        (p := ENNReal.ofReal (2 * r)) (q := ENNReal.ofReal (2 * r))
        (hW1.memLp (u i) ENNReal.ofReal_ne_top)
  have heq : (fun ω ↦ (W1 (u i) ω * W2 (v j) ω) • H_op i j) =
      L_ij ∘ fun ω ↦ W1 (u i) ω * W2 (v j) ω := rfl
  rw [heq]; exact L_ij.comp_memLp' hmul

private lemma integrable_rpow_norm_pi_gaussianReal_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (v : ι → E) :
    Integrable (fun g : ι → ℝ ↦ ‖∑ i : ι, g i • v i‖ ^ r) γ[ι] := by
  classical
  have hmem : MemLp (fun g : ι → ℝ ↦ ∑ i : ι, g i • v i) (ENNReal.ofReal r) γ[ι] :=
    memLp_finsetSum Finset.univ fun i _ ↦ by
      let L_i : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (v i)
      have hgi : MemLp (fun g : ι → ℝ ↦ g i) (ENNReal.ofReal r) γ[ι] :=
        ((isIsonormalProcess_pi_gaussianReal ι).memLp (EuclideanSpace.single i 1)
          ENNReal.ofReal_ne_top).ae_eq (Filter.Eventually.of_forall fun g ↦ by simp)
      have heq : (fun g : ι → ℝ ↦ g i • v i) = L_i ∘ fun g ↦ g i := rfl
      rw [heq]; exact L_i.comp_memLp' hgi
  simpa [ENNReal.toReal_ofReal hr.le] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top

private lemma add_rpow_le_two_rpow_mul {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv := (convexOn_rpow hr).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg zero_le_two r)
  have hlhs : (2 : ℝ) ^ r * ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ^ r = (a + b) ^ r := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; simp; ring
  have hrhs : (2 : ℝ) ^ r * ((1 / 2 : ℝ) • a ^ r + (1 / 2 : ℝ) • b ^ r) =
      2 ^ (r - 1) * (a ^ r + b ^ r) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; simp; ring
  linarith

private lemma sum_four_rpow_le {r a b c d : ℝ} (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ^ r + b ^ r + c ^ r + d ^ r ≤ (a + b + c + d) ^ r := by
  have h1 := Real.add_rpow_le_rpow_add ha hb hr
  have h2 := Real.add_rpow_le_rpow_add (add_nonneg ha hb) hc hr
  have h3 := Real.add_rpow_le_rpow_add (add_nonneg (add_nonneg ha hb) hc) hd hr
  linarith

private lemma fourFlattening_const_le {r : ℝ} (hr : 2 ≤ r) :
    let K := √2 * √((Nat.floor (r / 2) : ℝ) + 1)
    (K ^ r * 2 ^ (r - 1)) * (K ^ r * 2 ^ (r - 1)) ≤ (8 * r) ^ r := by
  intro K
  have hK_nonneg : 0 ≤ K := by positivity
  have hr_pos : 0 < r := by linarith
  have hK_sq : K ^ 2 = 2 * ((Nat.floor (r / 2) : ℝ) + 1) := by
    dsimp only [K]; rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
  have h1 : (K ^ r * 2 ^ (r - 1)) * (K ^ r * 2 ^ (r - 1)) =
      (K ^ 2) ^ r * (2 ^ (r - 1) * 2 ^ (r - 1)) := by
    calc (K ^ r * 2 ^ (r - 1)) * (K ^ r * 2 ^ (r - 1))
        = (K ^ r * K ^ r) * (2 ^ (r - 1) * 2 ^ (r - 1)) := by ring
      _ = K ^ (r + r) * (2 ^ (r - 1) * 2 ^ (r - 1)) := by rw [← Real.rpow_add (by positivity)]
      _ = (K ^ 2) ^ r * (2 ^ (r - 1) * 2 ^ (r - 1)) := by
          rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK_nonneg]; ring_nf
  have h2 : (2 : ℝ) ^ (r - 1) * 2 ^ (r - 1) ≤ (4 : ℝ) ^ r := by
    rw [← Real.rpow_add zero_lt_two,
      show (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h3 : (K ^ 2) ^ r * (4 : ℝ) ^ r ≤ (8 * r) ^ r := by
    rw [← Real.mul_rpow (sq_nonneg K) (by norm_num)]
    refine Real.rpow_le_rpow (by positivity) ?_ hr_pos.le
    rw [hK_sq]
    have hfl : (Nat.floor (r / 2) : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
    linarith
  exact h1.le.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (sq_nonneg K) r)).trans h3)

/-- **Four-flattening second-chaos inequality, finite-rank case** (`\eqref{eq:abstract-bound}`,
Theorem `thm:four-abstract`): for `2 ≤ p ≤ r`, the `L^p(Ω; ℒ(𝒞, ℰ))` norm of a finite-rank
decoupled second-chaos operator `Z_H = ∑_{i,j} W₁(u_i) W₂(v_j) H_{ij}` is bounded by
`8 * r * (‖F₁‖_{𝔖_r} + ‖F₂‖_{𝔖_r} + ‖F₃‖_{𝔖_r} + ‖F₄‖_{𝔖_r})`. -/
theorem eLpNorm_opNorm_finiteRankDecoupledChaos_le
    {ℋ₁ ℋ₂ 𝒜 ℬ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    {m₁ m₂ m₃ m₄ : ℕ}
    {u : Fin m₁ → ℋ₁} {v : Fin m₂ → ℋ₂} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hindep : IndepFun (fun ω i ↦ W1 (u i) ω) (fun ω j ↦ W2 (v j) ω) P)
    {a : Fin m₁ → 𝒜} {b : Fin m₂ → ℬ} {c : Fin m₃ → 𝒞} {e : Fin m₄ → ℰ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (he : Orthonormal ℝ e)
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hr1 : 1 ≤ r := by linarith)
    (hf1 : TauCeti.IsSchatten r hr1 F.f1) (hf2 : TauCeti.IsSchatten r hr1 F.f2)
    (hf3 : TauCeti.IsSchatten r hr1 F.f3) (hf4 : TauCeti.IsSchatten r hr1 F.f4)
    (hCore : Fin m₁ → Fin m₂ → Fin m₃ → Fin m₄ → ℝ)
    (hH : ∀ x y z w, H x y z w =
      ∑ i, ∑ j, ∑ k, ∑ l, hCore i j k l * ⟪x, a i⟫ * ⟪y, b j⟫ * ⟪z, c k⟫ * ⟪w, e l⟫)
    (H_op : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ))
    (hHop : ∀ i j z, H_op i j z = ∑ k, ∑ l, (hCore i j k l * ⟪z, c k⟫) • e l) :
    (eLpNorm (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖)
        (ENNReal.ofReal p) P).toReal ≤
      8 * r *
        (((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f1).toReal +
          ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f2).toReal +
          ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f3).toReal +
          ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f4).toReal) := by
  have hr : 2 ≤ r := hp.trans hpr
  have hr_pos : 0 < r := by linarith
  have hlaw1 := isIsonormalProcess_hasLaw_pi_of_orthonormal hW1 hu
  have hlaw2 := isIsonormalProcess_hasLaw_pi_of_orthonormal hW2 hv
  have hlaw_prod : HasLaw (fun ω ↦ (fun i ↦ W1 (u i) ω, fun j ↦ W2 (v j) ω))
      (γ[Fin m₁].prod γ[Fin m₂]) P := by
    refine ⟨hlaw1.aemeasurable.prodMk hlaw2.aemeasurable, ?_⟩
    have hind := (indepFun_iff_map_prod_eq_prod_map_map' hlaw1.aemeasurable
      hlaw2.aemeasurable (hlaw1.map_eq ▸ inferInstance) (hlaw2.map_eq ▸ inferInstance)).mp hindep
    rw [hind, hlaw1.map_eq, hlaw2.map_eq]
  let Φ : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) → ℝ := fun q ↦
    ‖∑ i : Fin m₁, ∑ j : Fin m₂, (q.1 i * q.2 j) • H_op i j‖ ^ r
  have hΦ_cont : Continuous Φ := by fun_prop (disch := positivity)
  let K : ℝ := √2 * √((Nat.floor (r / 2) : ℝ) + 1)
  have hK_nonneg : 0 ≤ K := by positivity
  have hsq_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hrpow_step {ι' p' q' : Type} [Fintype ι'] [Fintype p'] [Fintype q']
      [DecidableEq p'] [DecidableEq q'] (A : ι' → Matrix p' q' ℝ)
      {M1 : Type} [Fintype M1] [DecidableEq M1]
      {N2 : Type} [Fintype N2] [DecidableEq N2]
      (B : Matrix M1 q' ℝ) (C : Matrix p' N2 ℝ)
      (hB : ∑ i : ι', Matrix.conjTranspose (A i) * A i = Matrix.conjTranspose B * B)
      (hC : ∑ i : ι', A i * Matrix.conjTranspose (A i) = C * Matrix.conjTranspose C) :
      ∫ g : ι' → ℝ, Matrix.schattenNorm r (∑ i : ι', g i • A i) ^ r ∂γ[ι'] ≤
        K ^ r * 2 ^ (r - 1) * (Matrix.schattenNorm r B ^ r + Matrix.schattenNorm r C ^ r) := by
    have h1 := rpow_integral_realMatrixGauss_sum_le hr A
    have h2 : (∫ g : ι' → ℝ,
          Matrix.schattenNorm r (∑ i : ι', g i • A i) ^ r ∂γ[ι']) ^ (1 / r) ≤
        K * (Matrix.schattenNorm r B + Matrix.schattenNorm r C) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK_nonneg)
      rw [hB, hC, schattenNorm_half_conjTranspose_mul_self hr,
        schattenNorm_half_mul_conjTranspose_self hr, hsq_half (Matrix.schattenNorm_nonneg _ _),
        hsq_half (Matrix.schattenNorm_nonneg _ _)]
    have hnn : 0 ≤ ∫ g : ι' → ℝ, Matrix.schattenNorm r (∑ i : ι', g i • A i) ^ r ∂γ[ι'] :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h2 hr_pos.le
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
      Real.mul_rpow hK_nonneg (add_nonneg (Matrix.schattenNorm_nonneg _ _)
        (Matrix.schattenNorm_nonneg _ _))] at hpow
    calc ∫ g : ι' → ℝ, Matrix.schattenNorm r (∑ i : ι', g i • A i) ^ r ∂γ[ι']
        ≤ K ^ r * (Matrix.schattenNorm r B + Matrix.schattenNorm r C) ^ r := hpow
      _ ≤ K ^ r * (2 ^ (r - 1) * (Matrix.schattenNorm r B ^ r + Matrix.schattenNorm r C ^ r)) :=
          mul_le_mul_of_nonneg_left
            (add_rpow_le_two_rpow_mul hr1 (Matrix.schattenNorm_nonneg _ _)
              (Matrix.schattenNorm_nonneg _ _))
            (Real.rpow_nonneg hK_nonneg r)
      _ = _ := by ring
  have h_inner (g : Fin m₁ → ℝ) :
      ∫ h : Fin m₂ → ℝ, Φ (g, h) ∂γ[Fin m₂] ≤
        K ^ r * 2 ^ (r - 1) *
          (Matrix.schattenNorm r (colBlock hCore g) ^ r +
            Matrix.schattenNorm r (rowBlock hCore g) ^ r) := by
    have h_int_le : ∫ h : Fin m₂ → ℝ, Φ (g, h) ∂γ[Fin m₂] ≤
        ∫ h : Fin m₂ → ℝ, Matrix.schattenNorm r
          (∑ j : Fin m₂, h j • matS hCore g j) ^ r ∂γ[Fin m₂] := by
      refine integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
        (Filter.Eventually.of_forall fun h ↦ Real.rpow_le_rpow (norm_nonneg _)
          (opNorm_finiteRankDecoupled_le hr_pos hc he hCore H_op hHop g h) hr_pos.le)
      have heq : (fun h : Fin m₂ → ℝ ↦
            Matrix.schattenNorm r (∑ j : Fin m₂, h j • matS hCore g j) ^ r) =
          fun h ↦ ‖∑ j : Fin m₂, h j • TauCeti.schattenSpaceOfMatrix r hr1 (matS hCore g j)‖ ^
            r := by
        ext h; simp only [← map_smul, ← map_sum, TauCeti.norm_schattenSpaceOfMatrix]
      rw [heq]; exact integrable_rpow_norm_pi_gaussianReal_sum hr_pos _
    exact h_int_le.trans (hrpow_step (matS hCore g) (colBlock hCore g) (rowBlock hCore g)
      (sum_matS_conjTranspose_mul hCore g) (sum_matS_mul_conjTranspose hCore g))
  have hcol_int : Integrable (fun g : Fin m₁ → ℝ ↦
      Matrix.schattenNorm r (colBlock hCore g) ^ r) γ[Fin m₁] := by
    have heq : (fun g : Fin m₁ → ℝ ↦ Matrix.schattenNorm r (colBlock hCore g) ^ r) =
        fun g ↦ ‖∑ i : Fin m₁, g i • TauCeti.schattenSpaceOfMatrix r hr1 (matU hCore i)‖ ^
          r := by
      ext g
      simp only [← map_smul, ← map_sum, ← colBlock_eq_sum, TauCeti.norm_schattenSpaceOfMatrix]
    rw [heq]; exact integrable_rpow_norm_pi_gaussianReal_sum hr_pos _
  have hrow_int : Integrable (fun g : Fin m₁ → ℝ ↦
      Matrix.schattenNorm r (rowBlock hCore g) ^ r) γ[Fin m₁] := by
    have heq : (fun g : Fin m₁ → ℝ ↦ Matrix.schattenNorm r (rowBlock hCore g) ^ r) =
        fun g ↦ ‖∑ i : Fin m₁, g i • TauCeti.schattenSpaceOfMatrix r hr1 (matT hCore i)‖ ^
          r := by
      ext g
      simp only [← map_smul, ← map_sum, ← rowBlock_eq_sum, TauCeti.norm_schattenSpaceOfMatrix]
    rw [heq]; exact integrable_rpow_norm_pi_gaussianReal_sum hr_pos _
  have hcol_bound : ∫ g : Fin m₁ → ℝ, Matrix.schattenNorm r (colBlock hCore g) ^ r ∂γ[Fin m₁] ≤
      K ^ r * 2 ^ (r - 1) *
        (Matrix.schattenNorm r (mat2 hCore) ^ r + Matrix.schattenNorm r (mat3 hCore) ^ r) := by
    simp_rw [colBlock_eq_sum]
    have hstep := hrpow_step (matU hCore) (Matrix.conjTranspose (mat2 hCore)) (mat3 hCore)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact sum_matU_conjTranspose_mul hCore)
      (sum_matU_mul_conjTranspose hCore)
    rwa [Matrix.schattenNorm_conjTranspose hr_pos] at hstep
  have hrow_bound : ∫ g : Fin m₁ → ℝ, Matrix.schattenNorm r (rowBlock hCore g) ^ r ∂γ[Fin m₁] ≤
      K ^ r * 2 ^ (r - 1) *
        (Matrix.schattenNorm r (mat4 hCore) ^ r + Matrix.schattenNorm r (mat1 hCore) ^ r) := by
    simp_rw [rowBlock_eq_sum]
    exact hrpow_step (matT hCore) (mat4 hCore) (mat1 hCore)
      (sum_matT_conjTranspose_mul hCore) (sum_matT_mul_conjTranspose hCore)
  have hΦ_int_prod : Integrable Φ (γ[Fin m₁].prod γ[Fin m₂]) := by
    rw [integrable_prod_iff (hΦ_cont.aestronglyMeasurable (μ := γ[Fin m₁].prod γ[Fin m₂]))]
    refine ⟨Filter.Eventually.of_forall fun g ↦ ?_, ?_⟩
    · refine Integrable.mono' ((integrable_rpow_norm_pi_gaussianReal_sum hr_pos
          (fun j ↦ TauCeti.schattenSpaceOfMatrix r hr1 (matS hCore g j))))
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      simp only [← map_smul, ← map_sum, TauCeti.norm_schattenSpaceOfMatrix]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (opNorm_finiteRankDecoupled_le hr_pos hc he hCore H_op hHop g h) hr_pos.le
    · refine Integrable.mono' ((hcol_int.add hrow_int).const_mul (K ^ r * 2 ^ (r - 1)))
        ((hΦ_cont.norm.aestronglyMeasurable
          (μ := γ[Fin m₁].prod γ[Fin m₂])).integral_prod_right')
        (Filter.Eventually.of_forall fun g ↦ ?_)
      have hnn : ∀ y, ‖Φ (g, y)‖ = Φ (g, y) := fun _ ↦ Real.norm_of_nonneg (by positivity)
      simp_rw [hnn]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact h_inner g
  have hZ_memLp : MemLp (fun ω ↦ finiteRankDecoupledChaos W1 W2 u v H_op ω)
      (ENNReal.ofReal r) P :=
    memLp_finiteRankDecoupledChaos hW1 hW2 u v H_op hr_pos
  have hZ_r_int : Integrable (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖ ^ r) P := by
    simpa [ENNReal.toReal_ofReal hr_pos.le] using
      hZ_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
  let Msum : ℝ := Matrix.schattenNorm r (mat1 hCore) + Matrix.schattenNorm r (mat2 hCore) +
    Matrix.schattenNorm r (mat3 hCore) + Matrix.schattenNorm r (mat4 hCore)
  have hMsum_nonneg : 0 ≤ Msum := by
    dsimp only [Msum]
    linarith [Matrix.schattenNorm_nonneg r (mat1 hCore), Matrix.schattenNorm_nonneg r (mat2 hCore),
      Matrix.schattenNorm_nonneg r (mat3 hCore), Matrix.schattenNorm_nonneg r (mat4 hCore)]
  have h_tot_int : ∫ ω, ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖ ^ r ∂P ≤
      (8 * r * Msum) ^ r := by
    have hcomp_eq : (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖ ^ r) =
        Φ ∘ fun ω ↦ (fun i ↦ W1 (u i) ω, fun j ↦ W2 (v j) ω) := by
      ext ω; simp only [Function.comp_apply, Φ, finiteRankDecoupledChaos_eq_sum]
    calc ∫ ω, ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖ ^ r ∂P
        = ∫ q : (Fin m₁ → ℝ) × (Fin m₂ → ℝ), Φ q ∂(γ[Fin m₁].prod γ[Fin m₂]) := by
          rw [hcomp_eq, ← hlaw_prod.integral_comp hΦ_cont.aestronglyMeasurable]
      _ = ∫ g : Fin m₁ → ℝ, ∫ h : Fin m₂ → ℝ, Φ (g, h) ∂γ[Fin m₂] ∂γ[Fin m₁] :=
          MeasureTheory.integral_prod Φ hΦ_int_prod
      _ ≤ ∫ g : Fin m₁ → ℝ, K ^ r * 2 ^ (r - 1) *
            (Matrix.schattenNorm r (colBlock hCore g) ^ r +
              Matrix.schattenNorm r (rowBlock hCore g) ^ r) ∂γ[Fin m₁] :=
          integral_mono (hΦ_int_prod.integral_prod_left)
            ((hcol_int.add hrow_int).const_mul _) h_inner
      _ = K ^ r * 2 ^ (r - 1) *
            ((∫ g : Fin m₁ → ℝ, Matrix.schattenNorm r (colBlock hCore g) ^ r ∂γ[Fin m₁]) +
              (∫ g : Fin m₁ → ℝ, Matrix.schattenNorm r (rowBlock hCore g) ^ r ∂γ[Fin m₁])) := by
          rw [integral_const_mul, integral_add hcol_int hrow_int]
      _ ≤ K ^ r * 2 ^ (r - 1) *
            (K ^ r * 2 ^ (r - 1) *
                (Matrix.schattenNorm r (mat2 hCore) ^ r + Matrix.schattenNorm r (mat3 hCore) ^ r) +
              K ^ r * 2 ^ (r - 1) *
                (Matrix.schattenNorm r (mat4 hCore) ^ r +
                  Matrix.schattenNorm r (mat1 hCore) ^ r)) := by gcongr
      _ = (K ^ r * 2 ^ (r - 1)) * (K ^ r * 2 ^ (r - 1)) *
            (Matrix.schattenNorm r (mat1 hCore) ^ r + Matrix.schattenNorm r (mat2 hCore) ^ r +
              Matrix.schattenNorm r (mat3 hCore) ^ r +
              Matrix.schattenNorm r (mat4 hCore) ^ r) := by ring
      _ ≤ (8 * r) ^ r * Msum ^ r :=
          mul_le_mul (fourFlattening_const_le hr)
            (sum_four_rpow_le hr1 (Matrix.schattenNorm_nonneg _ _)
              (Matrix.schattenNorm_nonneg _ _) (Matrix.schattenNorm_nonneg _ _)
              (Matrix.schattenNorm_nonneg _ _))
            (add_nonneg (add_nonneg
              (add_nonneg (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
                (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _))
              (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _))
              (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _))
            (by positivity)
      _ = (8 * r * Msum) ^ r := (Real.mul_rpow (by positivity) hMsum_nonneg).symm
  have h_eLp_r : (eLpNorm (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖)
      (ENNReal.ofReal r) P).toReal ≤ 8 * r * Msum := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
      hZ_memLp.norm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofReal hr_pos.le, one_div]
    have hlint : ∫⁻ ω, ‖‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖‖ₑ ^ r ∂P =
        ENNReal.ofReal (∫ ω, ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖ ^ r ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hZ_r_int
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
    rw [hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      h_tot_int (inv_nonneg.2 hr_pos.le)
    rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hr_pos.ne', Real.rpow_one] at hpow
  have h_eLp_p : (eLpNorm (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖)
      (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖)
        (ENNReal.ofReal r) P).toReal :=
    ENNReal.toReal_mono hZ_memLp.norm.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpr))
  obtain ⟨hm1, hm2, hm3, hm4⟩ :=
    mat_schattenNorm_bounds hr1 F hf1 hf2 hf3 hf4 ha hb hc he hCore hH
  calc (eLpNorm (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖)
          (ENNReal.ofReal p) P).toReal
      ≤ (eLpNorm (fun ω ↦ ‖finiteRankDecoupledChaos W1 W2 u v H_op ω‖)
          (ENNReal.ofReal r) P).toReal := h_eLp_p
    _ ≤ 8 * r * Msum := h_eLp_r
    _ ≤ 8 * r *
          (((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f1).toReal +
            ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f2).toReal +
            ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f3).toReal +
            ((TauCeti.OperatorIdealFamily.schatten ℝ r hr1).gauge F.f4).toReal) := by
        dsimp only [Msum]; gcongr

end FiniteRankFourFlattening

end Papers.arxiv_2606_26065
