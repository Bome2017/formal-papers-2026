module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.Concentration
public import Papers.arxiv_2607_19549.Examples
public import Papers.arxiv_2607_19549.SparseDegreeConcentration
public import Papers.arxiv_2607_19549.SpectralTools

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Leading Eigenvalue Convergence, Spectral Gap Witness, and Ratio Convergence

This module formalizes the intermediate spectral convergence results and standing spectral
assumptions of *The Generalized Friendship Paradox for Eigenvectors* (`arXiv:2607.19549v1`,
Sections 2–3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Remark after Lemma 3.2 (`EFP_Arxiv1.tex:605-613`)**:
   deterministic matrix Weyl perturbation bound
   `|G.adjSpectralRadius - (meanAdjMatrix p).maxEigenvalue| ≤ ‖G.adjMatrix ℝ - meanAdjMatrix p‖`
   and convergence in probability after scaling by `n` (Model A) and `n * ε_n` (Model B).
2. **Lemma 3.3**:
   convergence in probability of `G.adjSpectralRadius / n` (Model A) and
   `G.adjSpectralRadius / (n * ε_n)` (Model B) to `topEigVal (graphonOp W)`.
3. **Assumptions A1–A3 (`EFP_Arxiv1.tex:321-323`) and joint non-vacuity witness**:
   `IsGraphonSpectralSpec` capturing minimum degree `K(x) ≥ k_min > 0`, simple isolated top
   eigenvalue `ρ = topEigVal (graphonOp W)` with gap `γ > 0`, and strictly positive normalized
   eigenfunction `φ`, instantiated on `concreteQuadraticRankOneGraphon` with `k_min = 1 / 3` and
   `ρ = γ = 7 / 15`.
4. **Lemma 3.4**:
   $L^2[0, 1]$ convergence in probability of `λ_1 / d_{⌈nx⌉}` to `ρ / K(x)` in both Models A
   and B.

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Sections 2–3:
  - Remark after Lemma 3.2: `abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le`,
    `adjSpectralRadius_sub_meanAdjMatrix_tendsto_modelA`,
    `adjSpectralRadius_sub_meanAdjMatrix_tendsto_modelB`.
  - Lemma 3.3: `largestEigenvalueConvergence_modelA`,
    `largestEigenvalueConvergence_modelB`.
  - Assumptions A1–A3: `IsGraphonSpectralSpec`,
    `concreteQuadraticRankOneGraphon_isGraphonSpectralSpec`.
  - Lemma 3.4: `part1_modelA`, `part1_modelB`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology unitInterval

namespace Papers.arxiv_2607_19549

private lemma tendsto_zero_of_le_add₂ {p p₁ p₂ : ℕ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (ht₁ : Tendsto p₁ atTop (𝓝 0)) (ht₂ : Tendsto p₂ atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, p n ≤ p₁ n + p₂ n) :
    Tendsto p atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ht₁.add ht₂) (Eventually.of_forall hp0) hle

private lemma tendsto_zero_of_le_add₃ {p p₁ p₂ p₃ : ℕ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (ht₁ : Tendsto p₁ atTop (𝓝 0)) (ht₂ : Tendsto p₂ atTop (𝓝 0))
    (ht₃ : Tendsto p₃ atTop (𝓝 0)) (hle : ∀ᶠ n in atTop, p n ≤ p₁ n + p₂ n + p₃ n) :
    Tendsto p atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (ht₁.add ht₂).add ht₃) (Eventually.of_forall hp0) hle

private lemma measureReal_union₃_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E₁ E₂ E₃ : Set α) :
    μ.real (E₁ ∪ E₂ ∪ E₃) ≤ μ.real E₁ + μ.real E₂ + μ.real E₃ :=
  (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

/-! ### 1. Matrix Weyl Perturbation and Remark after Lemma 3.2 -/

section MatrixWeylRemark

/-- The expected adjacency matrix `meanAdjMatrix p` is symmetric. -/
theorem isSymm_meanAdjMatrix {n : ℕ} (p : NonDiagPair n → I) :
    (meanAdjMatrix p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, meanAdjMatrix_def]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceDIte, Subtype.coe_inj]
    exact congrArg p (Subtype.ext Sym2.eq_swap)

/-- Operator norm bound `‖kernelOp (matrixKernel n M hM)‖ ≤ ‖M‖ / n` from
`S_n^1 ∘ M ∘ S_n^2 = n • T_{M_n}`. -/
theorem norm_kernelOp_matrixKernel_le {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ‖kernelOp (matrixKernel n M hM)‖ ≤ ‖M‖ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hproj_norm : ‖stepProj n‖ ≤ 1 := by
    refine (stepProj n).opNorm_le_bound zero_le_one fun g ↦ ?_
    rw [one_mul]
    by_cases hp : stepProj n g = 0
    · simp [hp]
    · have hpos : 0 < ‖stepProj n g‖ := norm_pos_iff.mpr hp
      have hsq : ‖stepProj n g‖ ^ 2 ≤ ‖stepProj n g‖ * ‖g‖ := by
        calc ‖stepProj n g‖ ^ 2
            = inner ℝ (stepProj n g) (stepProj n g) := (real_inner_self_eq_norm_sq _).symm
          _ = inner ℝ (stepEmbed n (stepProj n g)) g := (inner_stepEmbed_left n _ g).symm
          _ ≤ ‖stepEmbed n (stepProj n g)‖ * ‖g‖ := real_inner_le_norm _ _
          _ = ‖stepProj n g‖ * ‖g‖ := by rw [norm_stepEmbed]
      nlinarith
  have hembed_norm : ‖stepEmbed n‖ ≤ 1 :=
    (stepEmbed n).opNorm_le_bound zero_le_one fun v ↦ by rw [one_mul, norm_stepEmbed]
  have hlin_norm : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ = ‖M‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]; congr 1
  have hfact := stepEmbed_comp_toEuclideanLin_comp_stepProj n M hM
  have hnorm_smul : (n : ℝ) * ‖kernelOp (matrixKernel n M hM)‖ ≤ ‖M‖ := by
    calc (n : ℝ) * ‖kernelOp (matrixKernel n M hM)‖
        = ‖(n : ℝ) • kernelOp (matrixKernel n M hM)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
      _ = ‖stepEmbed n ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L stepProj n‖ := by
          rw [← hfact]
      _ ≤ ‖stepEmbed n‖ * ‖(Matrix.toEuclideanLin M).toContinuousLinearMap ∘L stepProj n‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * ‖stepProj n‖) :=
          mul_le_mul hembed_norm (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖M‖ * 1) := by rw [hlin_norm]; gcongr
      _ = ‖M‖ := by ring
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- Matrix Weyl perturbation inequality: for symmetric `n × n` real matrices `A` and `B`
(`NeZero n`), `|hA.maxEigenvalue - hB.maxEigenvalue| ≤ ‖A - B‖`. -/
theorem abs_maxEigenvalue_sub_le {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    |hA.maxEigenvalue - hB.maxEigenvalue| ≤ ‖A - B‖ := by
  have hone : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hY : Y.IsSymm),
      hX.maxEigenvalue - hY.maxEigenvalue ≤ ‖X - Y‖ := by
    intro X Y hX hY
    obtain ⟨v, hv_dot, hv_eig⟩ := hX.exists_unit_eigenvector_maxEigenvalue
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa only [u, WithLp.ofLp_toLp, dotProduct, sq] using hv_dot
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
    have hvX : dotProduct v (X *ᵥ v) = hX.maxEigenvalue := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have hvY : dotProduct v (Y *ᵥ v) ≤ hY.maxEigenvalue := by
      simpa only [hv_dot, mul_one] using hY.dotProduct_mulVec_le_maxEigenvalue_mul v
    have hv_diff : dotProduct v ((X - Y) *ᵥ v) ≤ ‖X - Y‖ := by
      have hinner : dotProduct v ((X - Y) *ᵥ v) =
          inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (X - Y) u) := by
        simpa only [u, WithLp.ofLp_toLp] using
          (Matrix.inner_toEuclideanCLM (X - Y) u u).symm
      rw [hinner]
      calc inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (X - Y) u)
          ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X - Y) u‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X - Y)‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) (X - Y)).le_opNorm u) (norm_nonneg u)
        _ = ‖X - Y‖ := by rw [hu_norm, Matrix.l2_opNorm_toEuclideanCLM]; ring
    have hsplit : dotProduct v (X *ᵥ v) =
        dotProduct v (Y *ᵥ v) + dotProduct v ((X - Y) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hone hA hB, ?_⟩
  simpa only [norm_sub_rev] using hone hB hA

/-- **Remark after Lemma 3.2 (`EFP_Arxiv1.tex:605-613`), deterministic Weyl bound**:
`|G.adjSpectralRadius - (meanAdjMatrix p).maxEigenvalue| ≤ ‖G.adjMatrix ℝ - meanAdjMatrix p‖`. -/
theorem abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : NonDiagPair n → I) :
    |G.adjSpectralRadius - (isSymm_meanAdjMatrix p).maxEigenvalue| ≤
      ‖G.adjMatrix ℝ - meanAdjMatrix p‖ := by
  rw [G.adjSpectralRadius_eq_maxEigenvalue]
  exact abs_maxEigenvalue_sub_le (G.isSymm_adjMatrix (α := ℝ)) (isSymm_meanAdjMatrix p)

/-- **Remark after Lemma 3.2 (`EFP_Arxiv1.tex:605-613`), Model A**:
`|λ_1(A_n) - λ_1(P_n)| / n → 0` in probability as `n → ∞`. -/
theorem adjSpectralRadius_sub_meanAdjMatrix_tendsto_modelA
    {W : Graphon I (volume : Measure I)} {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ |G.adjSpectralRadius -
              (isSymm_meanAdjMatrix (modelAProb W n)).maxEigenvalue| / (n : ℝ)})
      atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (concentrationAroundMean_modelA (W := W) hη)
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    refine measureReal_mono fun G hG ↦ ?_
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact hG.trans (div_le_div_of_nonneg_right
      (abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le G (modelAProb W n)) hn_pos.le)

/-- **Remark after Lemma 3.2 (`EFP_Arxiv1.tex:605-613`), Model B**:
`|λ_1(A_n) - λ_1(P_n)| / (n ε_n) → 0` in probability as `n → ∞` when `IsSparseSequence ε ξ`
(`4 < ξ`). -/
theorem adjSpectralRadius_sub_meanAdjMatrix_tendsto_modelB
    {W : Graphon I (volume : Measure I)} {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ |p.2.adjSpectralRadius -
              (isSymm_meanAdjMatrix (modelBProb W n (ε n) p.1)).maxEigenvalue| /
                ((n : ℝ) * (ε n : ℝ))})
      atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (concentrationAroundMean_modelB (W := W) hε hη)
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    refine measureReal_mono fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact hp.trans (div_le_div_of_nonneg_right
      (abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le p.2 (modelBProb W n (ε n) p.1))
      (mul_nonneg hn_pos.le (ε n).2.1))

end MatrixWeylRemark

/-! ### 2. Grid-Sampled Kernel Convergence and Lemma 3.3 -/

section LargestEigenvalueSection

/-- `n × n` matrix of graphon values `W(i / n, j / n)` at uniform grid points. -/
def gridSampleMatrix (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n] :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ W (gridPoint n i) (gridPoint n j)

/-- Symmetry of `gridSampleMatrix W n`. -/
theorem isSymm_gridSampleMatrix (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n] :
    (gridSampleMatrix W n).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ W.symm (gridPoint n j) (gridPoint n i)

/-- `n × n` matrix of graphon values `W(x_{(i)}, x_{(j)})` at order statistics of `x`. -/
def orderStatSampleMatrix (W : Graphon I (volume : Measure I)) (n : ℕ) (x : Fin n → I) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ W (orderStat x i) (orderStat x j)

/-- Symmetry of `orderStatSampleMatrix W n x`. -/
theorem isSymm_orderStatSampleMatrix (W : Graphon I (volume : Measure I)) (n : ℕ)
    (x : Fin n → I) : (orderStatSampleMatrix W n x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ W.symm (orderStat x j) (orderStat x i)

private def symmPartMat (n : ℕ) (M : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ (1 / 2 : ℝ) * (M i j + M j i)

private lemma isSymm_symmPartMat (n : ℕ) (M : Fin n → Fin n → ℝ) :
    (Matrix.of (symmPartMat n M)).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.of_apply, symmPartMat]; ring

private lemma symmPartMat_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    Matrix.of (symmPartMat n M) = M := by
  ext i j; simp only [Matrix.of_apply, symmPartMat, hM.apply i j]; ring

private lemma matrixKernel_congr {n : ℕ} [NeZero n]
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (h : M₁ = M₂) :
    matrixKernel n M₁ h₁ = matrixKernel n M₂ h₂ := by
  subst h; rfl

/-- Measurability of the tail event `δ ≤ ‖T_{W_{n,x}} - T_W‖` in Model B. -/
theorem measurableSet_orderStatKernelOp_ge
    (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n] (δ : ℝ) :
    MeasurableSet {x : Fin n → I | δ ≤
      ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
        (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖} := by
  let orderStatSampleFn : (Fin n → I) → (Fin n → Fin n → ℝ) :=
    fun x i j ↦ W (orderStat x i) (orderStat x j)
  have heq : {x : Fin n → I | δ ≤
      ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
        (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖} =
      orderStatSampleFn ⁻¹' ((fun M : Fin n → Fin n → ℝ ↦
        ‖kernelOp (matrixKernel n (Matrix.of (symmPartMat n M))
          (isSymm_symmPartMat n M)) - graphonOp W‖) ⁻¹' Set.Ici δ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    change δ ≤ ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
        (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖ ↔
      δ ≤ ‖kernelOp (matrixKernel n (Matrix.of (symmPartMat n (orderStatSampleMatrix W n x)))
        (isSymm_symmPartMat n (orderStatSampleMatrix W n x))) - graphonOp W‖
    rw [matrixKernel_congr (isSymm_symmPartMat n (orderStatSampleMatrix W n x))
      (isSymm_orderStatSampleMatrix W n x)
      (symmPartMat_of_isSymm (isSymm_orderStatSampleMatrix W n x))]
  rw [heq]
  have hm1 : Measurable orderStatSampleFn :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      W.measurable.comp ((measurable_orderStat i).prodMk (measurable_orderStat j))
  let hlin : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := symmPartMat n
      map_add' := fun A B ↦ by ext i j; simp only [symmPartMat, Pi.add_apply]; ring
      map_smul' := fun c A ↦ by
        ext i j; simp only [symmPartMat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hc2 : Continuous (fun M : Fin n → Fin n → ℝ ↦
      ‖kernelOp (matrixKernel n (Matrix.of (symmPartMat n M))
        (isSymm_symmPartMat n M)) - graphonOp W‖) := by
    refine continuous_norm.comp (Metric.continuous_iff.mpr fun M₀ r hr ↦ ?_)
    obtain ⟨ε, hε_pos, hε⟩ :=
      Metric.continuous_iff.mp hlin.continuous_of_finiteDimensional M₀ r hr
    refine ⟨ε, hε_pos, fun M hM ↦ ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_right]
    have hsub_norm :
        ‖kernelOp (matrixKernel n (Matrix.of (symmPartMat n M)) (isSymm_symmPartMat n M)) -
          kernelOp (matrixKernel n (Matrix.of (symmPartMat n M₀)) (isSymm_symmPartMat n M₀))‖ ≤
        dist (hlin M) (hlin M₀) := by
      have hlin_eq : ‖hlin M - hlin M₀‖ = ‖symmPartMat n M - symmPartMat n M₀‖ := rfl
      rw [dist_eq_norm, hlin_eq]
      refine norm_kernelOp_sub_le_of_abs_le (norm_nonneg _) fun x y ↦ ?_
      rw [← Real.norm_eq_abs]
      simp only [matrixKernel_apply, Matrix.of_apply]
      rw [← Pi.sub_apply, ← Pi.sub_apply]
      exact (norm_le_pi_norm ((symmPartMat n M - symmPartMat n M₀) (gridIdx n x))
        (gridIdx n y)).trans (norm_le_pi_norm (symmPartMat n M - symmPartMat n M₀) (gridIdx n x))
    exact lt_of_le_of_lt hsub_norm (hε M hM)
  exact (isClosed_Ici.preimage hc2).measurableSet.preimage hm1

/-- Diagonal difference bound `‖P_n - W_n‖ ≤ 1` in Model A. -/
theorem norm_meanAdjMatrix_sub_gridSampleMatrix_le
    (W : Graphon I (volume : Measure I)) (n : ℕ) [NeZero n] :
    ‖meanAdjMatrix (modelAProb W n) - gridSampleMatrix W n‖ ≤ 1 := by
  have heq : meanAdjMatrix (modelAProb W n) - gridSampleMatrix W n =
      Matrix.diagonal (fun i : Fin n ↦ -W (gridPoint n i) (gridPoint n i)) := by
    ext i j
    simp only [Matrix.sub_apply, meanAdjMatrix_def, gridSampleMatrix, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hpair : pairOfNe hij = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ :=
        Subtype.ext (pairOfNe_val hij)
      simp [hij, hpair, coe_modelAProb_mk]
  rw [heq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (W.nonneg _ _)]; exact W.le_one _ _

/-- Diagonal difference bound `‖P_n(x) - ε W_{n,x}‖ ≤ ε` in Model B. -/
theorem norm_meanAdjMatrix_sub_smul_orderStatSampleMatrix_le
    (W : Graphon I (volume : Measure I)) (n : ℕ) (ε : I) (x : Fin n → I) :
    ‖meanAdjMatrix (modelBProb W n ε x) - (ε : ℝ) • orderStatSampleMatrix W n x‖ ≤ (ε : ℝ) := by
  have heq : meanAdjMatrix (modelBProb W n ε x) - (ε : ℝ) • orderStatSampleMatrix W n x =
      Matrix.diagonal (fun i : Fin n ↦ -((ε : ℝ) * W (orderStat x i) (orderStat x i))) := by
    ext i j
    simp only [Matrix.sub_apply, meanAdjMatrix_def, Matrix.smul_apply, orderStatSampleMatrix,
      smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hpair : pairOfNe hij = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ :=
        Subtype.ext (pairOfNe_val hij)
      simp [hij, hpair, coe_modelBProb_mk W n ε x hij]
  rw [heq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ε.2.1]
  intro i
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg ε.2.1 (W.nonneg _ _))]
  exact mul_le_of_le_one_right ε.2.1 (W.le_one _ _)

/-- Operator-norm convergence `‖T_{W_n} - T_W‖ → 0` for continuous graphons `W`. -/
theorem norm_gridKernelOp_sub_graphonOp_tendsto
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then (0 : ℝ) else
        have : NeZero n := ⟨hn⟩
        ‖kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n)) -
          graphonOp W‖)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hW)
      (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun n hn_ge ↦ ?_⟩
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte, Real.dist_eq, sub_zero, abs_norm]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_lt : (n : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hn_pos hδ_pos]
    simpa only [one_div] using hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn_ge))
  refine lt_of_le_of_lt
    (norm_kernelOp_sub_le_of_abs_le (half_pos hε).le fun x y ↦ ?_) (half_lt_self hε)
  have hx_dist : dist (gridPoint n (gridIdx n x)) x < δ := by
    obtain ⟨h0, hle⟩ := sub_le_inv_of_gridIdx (n := n) x
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg h0]; exact lt_of_le_of_lt hle hinv_lt
  have hy_dist : dist (gridPoint n (gridIdx n y)) y < δ := by
    obtain ⟨h0, hle⟩ := sub_le_inv_of_gridIdx (n := n) y
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg h0]; exact lt_of_le_of_lt hle hinv_lt
  have hp_dist : dist (gridPoint n (gridIdx n x), gridPoint n (gridIdx n y)) (x, y) < δ := by
    rw [Prod.dist_eq]; exact max_lt hx_dist hy_dist
  have hw := hδ hp_dist
  simp only [matrixKernel_apply, gridSampleMatrix, Function.uncurry_apply_pair,
    Real.dist_eq] at hw ⊢
  exact hw.le

/-- Operator-norm convergence in probability `‖T_{W_{n,x}} - T_W‖ → 0` for continuous `W`. -/
theorem norm_orderStatKernelOp_sub_graphonOp_tendsto
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then (0 : ℝ) else
        have : NeZero n := ⟨hn⟩
        (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))).real
          {x : Fin n → I | η ≤
            ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
              (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hW)
      (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (glivenkoCantelli_orderStat_tendsto (half_pos hδ_pos))
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_lt : (n : ℝ)⁻¹ < δ / 2 := by
    have hlt : 2 / δ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn_ge))
    have hmul := (div_lt_iff₀ hδ_pos).mp hlt
    rw [inv_lt_iff_one_lt_mul₀ hn_pos]; linarith
  refine measureReal_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra! hall
  have hle_op : ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
      (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖ ≤ η / 2 := by
    refine norm_kernelOp_sub_le_of_abs_le (half_pos hη).le fun u v ↦ ?_
    have hu_dist : dist (orderStat x (gridIdx n u)) u < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 := hall (gridIdx n u)
      obtain ⟨h0, h2⟩ := sub_le_inv_of_gridIdx (n := n) u
      have htri := abs_sub_le (orderStat (α := I) x (gridIdx n u) : ℝ)
        (gridPoint n (gridIdx n u) : ℝ) (u : ℝ)
      rw [abs_of_nonneg h0] at htri; linarith
    have hv_dist : dist (orderStat x (gridIdx n v)) v < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 := hall (gridIdx n v)
      obtain ⟨h0, h2⟩ := sub_le_inv_of_gridIdx (n := n) v
      have htri := abs_sub_le (orderStat (α := I) x (gridIdx n v) : ℝ)
        (gridPoint n (gridIdx n v) : ℝ) (v : ℝ)
      rw [abs_of_nonneg h0] at htri; linarith
    have hp_dist : dist (orderStat x (gridIdx n u), orderStat x (gridIdx n v)) (u, v) < δ := by
      rw [Prod.dist_eq]; exact max_lt hu_dist hv_dist
    have hw := hδ hp_dist
    simp only [matrixKernel_apply, orderStatSampleMatrix, Function.uncurry_apply_pair,
      Real.dist_eq] at hw ⊢
    exact hw.le
  linarith [half_lt_self hη]

/-- **Lemma 3.3, Model A**:
`λ_1(A_n) / n → topEigVal (graphonOp W)` in probability as `n → ∞`. -/
theorem largestEigenvalueConvergence_modelA
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ |G.adjSpectralRadius / (n : ℝ) - topEigVal (graphonOp W)|})
      atTop (𝓝 0) := by
  classical
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (norm_gridKernelOp_sub_graphonOp_tendsto hW) (η / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / η)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (concentrationAroundMean_modelA (W := W) (by positivity : 0 < η / 3))
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) ?_
  filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1n : (n : ℝ)⁻¹ < η / 3 := by
    have hlt : 3 / η < (n : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn_ge)))
    have hmul := (div_lt_iff₀ hη).mp hlt
    rw [inv_lt_iff_one_lt_mul₀ hn_pos]; linarith
  have hker_n : ‖kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n)) -
      graphonOp W‖ < η / 3 := by
    simpa [hn, Real.dist_eq] using
      hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn_ge))
  refine measureReal_mono fun G hG ↦ ?_
  simp only [Set.mem_ofPred_eq] at hG ⊢
  by_contra! hconc_lt
  let hP := isSymm_meanAdjMatrix (modelAProb W n)
  let hM := isSymm_gridSampleMatrix W n
  have hker_n' :
      ‖kernelOp (matrixKernel n (gridSampleMatrix W n) hM) - graphonOp W‖ < η / 3 := hker_n
  have h1 : |G.adjSpectralRadius / (n : ℝ) - hP.maxEigenvalue / (n : ℝ)| < η / 3 := by
    refine lt_of_le_of_lt ?_ hconc_lt
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right
      (abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le G (modelAProb W n)) hn_pos.le
  have h2 : |hP.maxEigenvalue / (n : ℝ) - hM.maxEigenvalue / (n : ℝ)| ≤ (n : ℝ)⁻¹ := by
    rw [← sub_div, abs_div, abs_of_pos hn_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right
      ((abs_maxEigenvalue_sub_le hP hM).trans (norm_meanAdjMatrix_sub_gridSampleMatrix_le W n))
      hn_pos.le
  have h3 : hM.maxEigenvalue / (n : ℝ) =
      topEigVal (kernelOp (matrixKernel n (gridSampleMatrix W n) hM)) :=
    (topEigVal_kernelOp_matrixKernel_of_nonneg hM fun i j ↦ W.nonneg _ _).symm
  have h4 : |topEigVal (kernelOp (matrixKernel n (gridSampleMatrix W n) hM)) -
      topEigVal (graphonOp W)| ≤
      ‖kernelOp (matrixKernel n (gridSampleMatrix W n) hM) - graphonOp W‖ :=
    abs_topEigVal_sub_le (isSymmetric_kernelOp _) (isSymmetric_graphonOp W)
  have htri1 := abs_sub_le (G.adjSpectralRadius / (n : ℝ)) (hP.maxEigenvalue / (n : ℝ))
    (topEigVal (graphonOp W))
  have htri2 := abs_sub_le (hP.maxEigenvalue / (n : ℝ)) (hM.maxEigenvalue / (n : ℝ))
    (topEigVal (graphonOp W))
  rw [h3] at h2 htri2
  linarith [hG, h1, h2, h4, hker_n', h1n, htri1, htri2]

/-- **Lemma 3.3, Model B**:
`λ_1(A_n) / (n ε_n) → topEigVal (graphonOp W)` in probability as `n → ∞` when
`IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem largestEigenvalueConvergence_modelB
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ |p.2.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) -
              topEigVal (graphonOp W)|})
      atTop (𝓝 0) := by
  classical
  obtain ⟨N_pos, hN_pos⟩ := eventually_atTop.mp hε.2.1
  obtain ⟨N_n, hN_n⟩ := exists_nat_gt (3 / η)
  refine tendsto_zero_of_le_add₂
    (fun n ↦ by split_ifs <;> positivity)
    (concentrationAroundMean_modelB (W := W) hε (by positivity : 0 < η / 3))
    (norm_orderStatKernelOp_sub_graphonOp_tendsto hW (by positivity : 0 < η / 3)) ?_
  filter_upwards [eventually_ge_atTop (max (max N_pos N_n) 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < (ε n : ℝ) :=
    hN_pos n ((le_max_left N_pos N_n).trans ((le_max_left _ 1).trans hn_ge))
  have hscale_pos : 0 < (n : ℝ) * (ε n : ℝ) := mul_pos hn_pos hε_pos
  have h1n : (n : ℝ)⁻¹ < η / 3 := by
    have hlt : 3 / η < (n : ℝ) := hN_n.trans_le
      (Nat.cast_le.mpr ((le_max_right N_pos N_n).trans ((le_max_left _ 1).trans hn_ge)))
    have hmul := (div_lt_iff₀ hη).mp hlt
    rw [inv_lt_iff_one_lt_mul₀ hn_pos]; linarith
  let μX := Measure.pi (fun _ : Fin n ↦ (volume : Measure I))
  let κ := modelBEdgeKernel W n (ε n)
  let E1 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | η / 3 ≤ ‖p.2.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) p.1)‖ /
      ((n : ℝ) * (ε n : ℝ))}
  let A2 : Set (Fin n → I) :=
    {x | η / 3 ≤ ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
      (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖}
  have hsub : {p : (Fin n → I) × SimpleGraph (Fin n) |
      η ≤ |p.2.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) - topEigVal (graphonOp W)|} ⊆
      E1 ∪ (A2 ×ˢ Set.univ) := by
    rintro ⟨x, G⟩ hp
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
      E1, A2] at hp ⊢
    by_cases h1 : η / 3 ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) x)‖ /
        ((n : ℝ) * (ε n : ℝ))
    · exact Or.inl h1
    · right; push Not at h1; by_contra! h2
      let hP := isSymm_meanAdjMatrix (modelBProb W n (ε n) x)
      let hM := isSymm_orderStatSampleMatrix W n x
      have h2' :
          ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x) hM) - graphonOp W‖ < η / 3 := h2
      have hstep1 : |G.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) -
          hP.maxEigenvalue / ((n : ℝ) * (ε n : ℝ))| < η / 3 := by
        refine lt_of_le_of_lt ?_ h1
        rw [← sub_div, abs_div, abs_of_pos hscale_pos]
        exact div_le_div_of_nonneg_right
          (abs_adjSpectralRadius_sub_meanAdjMatrix_maxEigenvalue_le G (modelBProb W n (ε n) x))
          hscale_pos.le
      have hstep2 : |hP.maxEigenvalue / ((n : ℝ) * (ε n : ℝ)) -
          (hM.smul (ε n : ℝ)).maxEigenvalue / ((n : ℝ) * (ε n : ℝ))| ≤ (n : ℝ)⁻¹ := by
        rw [← sub_div, abs_div, abs_of_pos hscale_pos]
        calc |hP.maxEigenvalue - (hM.smul (ε n : ℝ)).maxEigenvalue| / ((n : ℝ) * (ε n : ℝ))
            ≤ (ε n : ℝ) / ((n : ℝ) * (ε n : ℝ)) :=
              div_le_div_of_nonneg_right
                ((abs_maxEigenvalue_sub_le hP (hM.smul (ε n : ℝ))).trans
                  (norm_meanAdjMatrix_sub_smul_orderStatSampleMatrix_le W n (ε n) x))
                hscale_pos.le
          _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hε_pos.ne']
      have hstep3 : (hM.smul (ε n : ℝ)).maxEigenvalue / ((n : ℝ) * (ε n : ℝ)) =
          topEigVal (kernelOp (matrixKernel n (orderStatSampleMatrix W n x) hM)) := by
        rw [hM.maxEigenvalue_smul hε_pos.le,
          topEigVal_kernelOp_matrixKernel_of_nonneg hM fun i j ↦ W.nonneg _ _]
        field_simp [hn_pos.ne', hε_pos.ne']
      have hstep4 : |topEigVal (kernelOp (matrixKernel n (orderStatSampleMatrix W n x) hM)) -
          topEigVal (graphonOp W)| ≤
          ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x) hM) - graphonOp W‖ :=
        abs_topEigVal_sub_le (isSymmetric_kernelOp _) (isSymmetric_graphonOp W)
      have htri1 := abs_sub_le (G.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)))
        (hP.maxEigenvalue / ((n : ℝ) * (ε n : ℝ))) (topEigVal (graphonOp W))
      have htri2 := abs_sub_le (hP.maxEigenvalue / ((n : ℝ) * (ε n : ℝ)))
        ((hM.smul (ε n : ℝ)).maxEigenvalue / ((n : ℝ) * (ε n : ℝ))) (topEigVal (graphonOp W))
      rw [hstep3] at hstep2 htri2
      linarith [hp, hstep1, hstep2, hstep4, h2', h1n, htri1, htri2]
  have hA2_eq : (μX ⊗ₘ κ).real (A2 ×ˢ Set.univ) = μX.real A2 := by
    rw [Measure.real_def, Measure.compProd_apply_prod
      (measurableSet_orderStatKernelOp_ge W n (η / 3)) MeasurableSet.univ]
    simp only [Measure.real_def, measure_univ, setLIntegral_const, one_mul]
    rfl
  calc (μX ⊗ₘ κ).real {p | η ≤ |p.2.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) -
          topEigVal (graphonOp W)|}
      ≤ (μX ⊗ₘ κ).real (E1 ∪ (A2 ×ˢ Set.univ)) := measureReal_mono hsub
    _ ≤ (μX ⊗ₘ κ).real E1 + (μX ⊗ₘ κ).real (A2 ×ˢ Set.univ) := measureReal_union_le _ _
    _ = (μX ⊗ₘ κ).real E1 + μX.real A2 := by rw [hA2_eq]

end LargestEigenvalueSection

/-! ### 3. Spectral Assumptions A1–A3 and Joint Non-Vacuity Witness -/

section SpectralAssumptions

/-- **Assumptions A1–A3 (`EFP_Arxiv1.tex:321-323`)**:
- **A1**: `0 < k_min` and `k_min ≤ degreeFun W x` for all `x ∈ I`.
- **A2**: `topEigVal (graphonOp W) = ρ` is a simple isolated eigenvalue with spectral gap `0 < γ`
  (`μ ≤ ρ - γ` for every real eigenvalue `μ ≠ ρ` of `graphonOp W`).
- **A3**: `φ : I → ℝ` is measurable, strictly positive everywhere on `I`, normalized by
  `∫ x : I, (φ x) ^ 2 = 1`, and satisfies `graphonOp W φLp = ρ • φLp`. -/
def IsGraphonSpectralSpec (W : Graphon I (volume : Measure I))
    (k_min ρ γ : ℝ) (φ : I → ℝ) : Prop :=
  (0 < k_min ∧ ∀ x : I, k_min ≤ degreeFun W x) ∧
  Measurable φ ∧
  ∃ hφ_mem : MemLp φ 2 (volume : Measure I),
    let φLp : Lp ℝ 2 (volume : Measure I) := hφ_mem.toLp φ
    topEigVal (graphonOp W) = ρ ∧
    0 < γ ∧
    (∀ ψ : Lp ℝ 2 (volume : Measure I), graphonOp W ψ = ρ • ψ → ψ ∈ Submodule.span ℝ {φLp}) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue
      (graphonOp W : Module.End ℝ (Lp ℝ 2 (volume : Measure I))) μ → μ ≠ ρ → μ ≤ ρ - γ) ∧
    (∀ x : I, 0 < φ x) ∧
    (∫ x : I, (φ x) ^ 2 = 1) ∧
    graphonOp W φLp = ρ • φLp

theorem isGraphonSpectralSpec_def (W : Graphon I (volume : Measure I))
    (k_min ρ γ : ℝ) (φ : I → ℝ) :
    IsGraphonSpectralSpec W k_min ρ γ φ ↔
      (0 < k_min ∧ ∀ x : I, k_min ≤ degreeFun W x) ∧
      Measurable φ ∧
      ∃ hφ_mem : MemLp φ 2 (volume : Measure I),
        let φLp : Lp ℝ 2 (volume : Measure I) := hφ_mem.toLp φ
        topEigVal (graphonOp W) = ρ ∧
        0 < γ ∧
        (∀ ψ : Lp ℝ 2 (volume : Measure I), graphonOp W ψ = ρ • ψ → ψ ∈ Submodule.span ℝ {φLp}) ∧
        (∀ μ : ℝ, Module.End.HasEigenvalue
          (graphonOp W : Module.End ℝ (Lp ℝ 2 (volume : Measure I))) μ → μ ≠ ρ → μ ≤ ρ - γ) ∧
        (∀ x : I, 0 < φ x) ∧
        (∫ x : I, (φ x) ^ 2 = 1) ∧
        graphonOp W φLp = ρ • φLp :=
  Iff.rfl

theorem IsGraphonSpectralSpec.measurable_phi {W : Graphon I (volume : Measure I)}
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) :
    Measurable φ :=
  hspec.2.1

/-- Integrability of `y ↦ W x y * f y` for any integrable `f : I → ℝ`. -/
theorem integrable_graphon_mul (W : Graphon I (volume : Measure I))
    {f : I → ℝ} (hf : Integrable f volume) (x : I) :
    Integrable (fun y : I ↦ W x y * f y) volume := by
  refine hf.norm.mono'
    (((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg x y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)

/-- Continuity of the graphon integral transform `x ↦ ∫ y : I, W x y * f y` when `W` is jointly
continuous and `f` is integrable on `I`. -/
theorem continuous_graphon_integral {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {f : I → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : I ↦ ∫ y : I, W x y * f y) := by
  refine continuous_of_dominated (F := fun x y : I ↦ W x y * f y) (bound := fun y : I ↦ ‖f y‖)
    (fun x ↦ (integrable_graphon_mul W hf x).aestronglyMeasurable) ?_ hf.norm
    (ae_of_all _ fun y ↦ (hW.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  refine fun x ↦ ae_of_all _ fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg x y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)

/-- Under Assumptions A1–A3, the principal eigenvalue `ρ` is strictly positive. -/
theorem IsGraphonSpectralSpec.rho_pos {W : Graphon I (volume : Measure I)}
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) :
    0 < ρ := by
  rcases hspec with ⟨⟨hk_pos, hk_le⟩, _, hφ_mem, _, _, _, _, hφ_pos, _, hφ_eig⟩
  let φLp := hφ_mem.toLp φ
  have hae : ∀ᵐ x ∂(volume : Measure I), ρ * φ x = ∫ y : I, W x y * φ y := by
    filter_upwards [coeFn_graphonOp W φLp, Lp.coeFn_smul ρ φLp, hφ_mem.coeFn_toLp] with x h1 h2 h3
    have hint_eq : ∫ y : I, W x y * φLp y = ∫ y : I, W x y * φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with y hy; rw [hy]
    rw [hφ_eig, h2, Pi.smul_apply, smul_eq_mul, h3] at h1
    rw [hint_eq] at h1
    exact h1
  obtain ⟨x₀, hx₀⟩ := hae.exists
  have hdeg_pos : 0 < degreeFun W x₀ := lt_of_lt_of_le hk_pos (hk_le x₀)
  have hint_Wφ := integrable_graphon_mul W (hφ_mem.integrable one_le_two) x₀
  have hint_pos : 0 < ∫ y : I, W x₀ y * φ y := by
    by_contra! hle
    have h0 : ∫ y : I, W x₀ y * φ y = 0 :=
      le_antisymm hle (integral_nonneg fun y ↦ mul_nonneg (W.nonneg x₀ y) (hφ_pos y).le)
    have hae0 : (fun y : I ↦ W x₀ y * φ y) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun y ↦ mul_nonneg (W.nonneg x₀ y) (hφ_pos y).le) hint_Wφ).mp h0
    have haeW0 : (fun y : I ↦ W x₀ y) =ᵐ[volume] 0 := by
      filter_upwards [hae0] with y hy
      simp only [Pi.zero_apply, mul_eq_zero] at hy
      exact hy.resolve_right (hφ_pos y).ne'
    have hdeg0 : degreeFun W x₀ = 0 := by simp [degreeFun_def, integral_congr_ae haeW0]
    linarith
  rw [← hx₀] at hint_pos
  exact pos_of_mul_pos_left hint_pos (hφ_pos x₀).le

/-- **Intended-domain non-vacuity witness**: the non-constant continuous quadratic rank-1
graphon `concreteQuadraticRankOneGraphon` (`r(x) = (1 + x^2) / 2`) jointly satisfies
Assumptions A1–A3 (`IsGraphonSpectralSpec`) with `k_min = 1 / 3` and `ρ = γ = 7 / 15`. -/
theorem concreteQuadraticRankOneGraphon_isGraphonSpectralSpec :
    ∃ φ : I → ℝ, IsGraphonSpectralSpec concreteQuadraticRankOneGraphon
      ((1 : ℝ) / 3) ((7 : ℝ) / 15) ((7 : ℝ) / 15) φ := by
  obtain ⟨hW_cont, _, hk_le, _, φ, hφ_mem, hφ_pos, hφ_norm, hφ_eig, horth0⟩ :=
    concreteQuadraticRankOneGraphon_spec
  let W := concreteQuadraticRankOneGraphon
  let φLp := hφ_mem.toLp φ
  let ρ : ℝ := (7 : ℝ) / 15
  have hρ_pos : 0 < ρ := by norm_num
  let φ₀ : I → ℝ := fun x ↦ ρ⁻¹ * ∫ y : I, W x y * φ y
  have hint_Wφ (x : I) := integrable_graphon_mul W (hφ_mem.integrable one_le_two) x
  have hφ₀_ae : φ₀ =ᵐ[volume] φ := by
    filter_upwards [coeFn_graphonOp W φLp, Lp.coeFn_smul ρ φLp, hφ_mem.coeFn_toLp] with x h1 h2 h3
    have hint_eq : ∫ y : I, W x y * φLp y = ∫ y : I, W x y * φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with y hy; rw [hy]
    rw [hφ_eig, h2, Pi.smul_apply, smul_eq_mul, h3] at h1
    dsimp only [φ₀]
    rw [← hint_eq, ← h1, inv_mul_cancel_left₀ hρ_pos.ne']
  have hφ₀_cont : Continuous φ₀ :=
    continuous_const.mul (continuous_graphon_integral hW_cont (hφ_mem.integrable one_le_two))
  have hφ₀_pos : ∀ x : I, 0 < φ₀ x := by
    intro x
    have hW_pos : ∀ y : I, 0 < W x y := fun y ↦ by
      change 0 < ((1 + (x : ℝ) ^ 2) / 2) * ((1 + (y : ℝ) ^ 2) / 2); positivity
    have hint_pos : 0 < ∫ y : I, W x y * φ y := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun y ↦ mul_nonneg (W.nonneg x y) (hφ_pos y).le) (hint_Wφ x)]
      have hsupp : Function.support (fun y : I ↦ W x y * φ y) = Set.univ :=
        Set.ext fun y ↦ by simp [(hW_pos y).ne', (hφ_pos y).ne']
      rw [hsupp]; simp
    exact mul_pos (inv_pos.mpr hρ_pos) hint_pos
  have hφ₀_mem : MemLp φ₀ 2 (volume : Measure I) := hφ_mem.ae_eq hφ₀_ae.symm
  have hLp_eq : hφ₀_mem.toLp φ₀ = φLp := MemLp.toLp_congr hφ₀_mem hφ_mem hφ₀_ae
  have hφ₀_norm : ∫ x : I, (φ₀ x) ^ 2 = 1 := by
    rw [← hφ_norm]
    refine integral_congr_ae ?_
    filter_upwards [hφ₀_ae] with x hx; rw [hx]
  have hφLp_norm : ‖φLp‖ = 1 := by
    have hsq : ‖φLp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x : I ↦ inner ℝ (φLp x) (φLp x)) =ᵐ[volume] fun x : I ↦ (φ x) ^ 2 := by
        filter_upwards [hφ_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, hφ_norm]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg φLp])
  have hφLp_ne : φLp ≠ 0 := norm_ne_zero_iff.mp (by rw [hφLp_norm]; exact one_ne_zero)
  have horth_decomp (u : Lp ℝ 2 (volume : Measure I)) :
      let c := inner ℝ u φLp
      let w := u - c • φLp
      inner ℝ w φLp = 0 ∧ w ∈ (ℝ ∙ φLp)ᗮ ∧ u = c • φLp + w ∧
        graphonOp W u = (ρ * c) • φLp := by
    dsimp only
    set c := inner ℝ u φLp
    set w := u - c • φLp
    have hw_orth : inner ℝ w φLp = 0 := by
      simp only [w, c, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hφLp_norm, one_pow, mul_one, sub_self]
    have hw_mem : w ∈ (ℝ ∙ φLp)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact hw_orth
    have hu_eq : u = c • φLp + w := by simp [w]
    have hTu : graphonOp W u = (ρ * c) • φLp := by
      calc graphonOp W u = graphonOp W (c • φLp + w) := by rw [← hu_eq]
        _ = c • graphonOp W φLp + graphonOp W w := by rw [map_add, map_smul]
        _ = (ρ * c) • φLp := by rw [hφ_eig, horth0 w hw_mem, add_zero, smul_smul, mul_comm]
    exact ⟨hw_orth, hw_mem, hu_eq, hTu⟩
  have htop_eq : topEigVal (graphonOp W) = ρ := by
    refine le_antisymm ?_ (le_topEigVal_of_apply_eq_smul hφLp_ne hφ_eig)
    refine csSup_le ⟨inner ℝ (graphonOp W φLp) φLp, φLp, hφLp_norm, rfl⟩ ?_
    rintro _ ⟨u, hu1, rfl⟩
    obtain ⟨hw_orth, _, hu_eq, hTu⟩ := horth_decomp u
    set c := inner ℝ u φLp
    set w := u - c • φLp
    have hpyth : c ^ 2 + ‖w‖ ^ 2 = 1 := by
      calc c ^ 2 + ‖w‖ ^ 2
          = inner ℝ (c • φLp + w) (c • φLp + w) := by
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, hφLp_norm, one_pow, mul_one,
              hw_orth, add_zero]
            rw [real_inner_comm w φLp, hw_orth]; ring
        _ = inner ℝ u u := by rw [← hu_eq]
        _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
        _ = 1 := by rw [hu1, one_pow]
    have hc2_le : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    have hinner_w : inner ℝ ((ρ * c) • φLp) w = 0 := by
      rw [inner_smul_left, real_inner_comm, hw_orth, mul_zero]
    calc inner ℝ (graphonOp W u) u
        = inner ℝ ((ρ * c) • φLp) (c • φLp + w) := by rw [hTu, ← hu_eq]
      _ = ρ * c ^ 2 := by
          rw [inner_add_right, hinner_w, add_zero, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, hφLp_norm]
          ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hc2_le hρ_pos.le
      _ = ρ := mul_one ρ
  have hsimple_eq : ∀ ψ : Lp ℝ 2 (volume : Measure I),
      graphonOp W ψ = ρ • ψ → ψ ∈ Submodule.span ℝ {φLp} := by
    intro ψ hψ
    obtain ⟨_, _, hψ_eq, hTψ⟩ := horth_decomp ψ
    set c := inner ℝ ψ φLp
    set w := ψ - c • φLp
    have hρw0 : ρ • w = 0 := by
      have h1 : ρ • (c • φLp + w) = (ρ * c) • φLp := by rw [← hψ_eq, ← hψ, hTψ]
      rw [smul_add, smul_smul, mul_comm ρ c] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    have hw0 : w = 0 := (smul_eq_zero.mp hρw0).resolve_left hρ_pos.ne'
    rw [sub_eq_zero.mp hw0]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hgap_eq : ∀ μ : ℝ, Module.End.HasEigenvalue
      (graphonOp W : Module.End ℝ (Lp ℝ 2 (volume : Measure I))) μ → μ ≠ ρ → μ ≤ ρ - ρ := by
    intro μ hμ hμ_ne
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨ψ, hψ_mem_eig, hψ_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
    rw [Module.End.mem_eigenspace_iff] at hψ_mem_eig
    change graphonOp W ψ = μ • ψ at hψ_mem_eig
    obtain ⟨_, hw_mem, _, hTψ⟩ := horth_decomp ψ
    set c := inner ℝ ψ φLp
    set w := ψ - c • φLp
    have hinner_eq : μ * c = ρ * c := by
      have h1 := congrArg (fun z ↦ inner ℝ z φLp) (hTψ.symm.trans hψ_mem_eig)
      simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hφLp_norm,
        one_pow, mul_one] at h1
      exact h1.symm
    have hc0 : c = 0 := by
      have hsub : (μ - ρ) * c = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ_ne)
    have hw_eq_ψ : w = ψ := by simp [w, hc0]
    have hw_ne : w ≠ 0 := by rwa [hw_eq_ψ]
    have hμw0 : μ • w = 0 := by
      calc μ • w = μ • ψ := by rw [hw_eq_ψ]
        _ = graphonOp W ψ := hψ_mem_eig.symm
        _ = graphonOp W w := by rw [hw_eq_ψ]
        _ = 0 := horth0 w hw_mem
    have hμ0 : μ = 0 := (smul_eq_zero.mp hμw0).resolve_right hw_ne
    linarith
  refine ⟨φ₀, ⟨by norm_num, hk_le⟩, hφ₀_cont.measurable, hφ₀_mem, htop_eq, by norm_num, ?_,
    hgap_eq, hφ₀_pos, hφ₀_norm, ?_⟩
  · rw [hLp_eq]; exact hsimple_eq
  · rw [hLp_eq]; exact hφ_eig

end SpectralAssumptions

/-! ### 4. Lemma 3.4: $L^2$ Convergence of $\lambda_1 / d_{\lceil nx \rceil}$ -/

section Lemma34Part1

private lemma integral_eigDivDeg_sub_rhoDivDeg_sq_le
    {W : Graphon I (volume : Measure I)} {k_min ρ : ℝ}
    (hk_pos : 0 < k_min) (hk_le : ∀ x : I, k_min ≤ degreeFun W x) (hρ_pos : 0 < ρ)
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : ℝ} (hs : 0 < s)
    (hdeg_lo : ∀ i : Fin n, k_min / 2 < (G.degree i : ℝ) / s)
    (hlam_close : |G.adjSpectralRadius / s - ρ| ≤ 1) :
    (∫ x : I, |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2) ≤
      (((ρ + 1) / (k_min / 2)) / (k_min / 2)) * |G.adjSpectralRadius / s - ρ| +
        (((ρ + 1) / (k_min / 2)) * (ρ / ((k_min / 2) * k_min))) *
          ∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x| := by
  have hk2_pos : 0 < k_min / 2 := half_pos hk_pos
  have hlam_nn : 0 ≤ G.adjSpectralRadius / s := div_nonneg G.adjSpectralRadius_nonneg hs.le
  have hlam_le : G.adjSpectralRadius / s ≤ ρ + 1 := by
    have h1 := (abs_le.mp hlam_close).2; linarith
  have hm_deg : Measurable (fun x : I ↦ (G.degree (gridIdx n x) : ℝ) / s) :=
    ((measurable_of_finite (fun i : Fin n ↦ (G.degree i : ℝ))).comp
      (measurable_gridIdx n)).div_const s
  have hint_deg : Integrable (fun x : I ↦ (G.degree (gridIdx n x) : ℝ) / s) volume :=
    Integrable.of_bound hm_deg.aestronglyMeasurable ((n : ℝ) / s)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs.le)]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using
            (G.degree_lt_card_verts (gridIdx n x)).le)) hs.le)
  have hint_K : Integrable (degreeFun W) volume :=
    Integrable.of_bound (measurable_degreeFun W).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (degreeFun_nonneg W x)]
        exact degreeFun_le_one W x)
  have hint_diff : Integrable (fun x : I ↦ |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x|)
      volume := (hint_deg.sub hint_K).abs
  let C_max : ℝ := (ρ + 1) / (k_min / 2)
  have hC_max_pos : 0 < C_max := by positivity
  let f : I → ℝ := fun x ↦
    |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x|
  have hf_meas : Measurable f :=
    Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp
      ((measurable_const.div ((measurable_of_finite (fun i : Fin n ↦ (G.degree i : ℝ))).comp
        (measurable_gridIdx n))).sub (measurable_const.div (measurable_degreeFun W)))
  have hf_bdd : ∀ x : I, f x ≤ C_max := by
    intro x
    have hu_lo : k_min / 2 < (G.degree (gridIdx n x) : ℝ) / s := hdeg_lo (gridIdx n x)
    have hu_pos : 0 < (G.degree (gridIdx n x) : ℝ) / s := lt_trans hk2_pos hu_lo
    have hv_lo : k_min ≤ degreeFun W x := hk_le x
    have hdiv_eq : G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) =
        (G.adjSpectralRadius / s) / ((G.degree (gridIdx n x) : ℝ) / s) := by
      rw [div_div_div_cancel_right₀ hs.ne']
    have h1 : 0 ≤ G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) := by
      rw [hdiv_eq]; exact div_nonneg hlam_nn hu_pos.le
    have h2 : G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) ≤ C_max := by
      rw [hdiv_eq]; exact div_le_div₀ (by positivity) hlam_le hk2_pos hu_lo.le
    have h3 : 0 ≤ ρ / degreeFun W x := div_nonneg hρ_pos.le (lt_of_lt_of_le hk_pos hv_lo).le
    have h4 : ρ / degreeFun W x ≤ C_max := by
      calc ρ / degreeFun W x ≤ ρ / k_min := div_le_div_of_nonneg_left hρ_pos.le hk_pos hv_lo
        _ ≤ (ρ + 1) / (k_min / 2) := div_le_div₀ (by positivity) (by linarith) hk2_pos (by linarith)
    dsimp only [f]; rw [abs_le]; constructor <;> linarith
  have hf_pt : ∀ x : I, f x ≤
      |G.adjSpectralRadius / s - ρ| / (k_min / 2) +
        (ρ / ((k_min / 2) * k_min)) * |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x| := by
    intro x
    set u : ℝ := (G.degree (gridIdx n x) : ℝ) / s
    set v : ℝ := degreeFun W x
    set lam : ℝ := G.adjSpectralRadius / s
    have hu_lo : k_min / 2 < u := hdeg_lo (gridIdx n x)
    have hv_lo : k_min ≤ v := hk_le x
    have hu_pos : 0 < u := lt_trans hk2_pos hu_lo
    have hv_pos : 0 < v := lt_of_lt_of_le hk_pos hv_lo
    have hdiv_eq : G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) = lam / u := by
      dsimp only [lam, u]; rw [div_div_div_cancel_right₀ hs.ne']
    have halg : lam / u - ρ / v = (lam - ρ) / u + ρ * (v - u) / (u * v) := by
      field_simp [hu_pos.ne', hv_pos.ne']; ring
    have hterm1 : |(lam - ρ) / u| ≤ |lam - ρ| / (k_min / 2) := by
      rw [abs_div, abs_of_pos hu_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hk2_pos hu_lo.le
    have hterm2 : |ρ * (v - u) / (u * v)| ≤ (ρ / ((k_min / 2) * k_min)) * |u - v| := by
      rw [abs_div, abs_mul, abs_of_pos hρ_pos, abs_of_pos (mul_pos hu_pos hv_pos), abs_sub_comm]
      have huv_ge : (k_min / 2) * k_min ≤ u * v :=
        mul_le_mul hu_lo.le hv_lo hk_pos.le hu_pos.le
      calc ρ * |u - v| / (u * v) = (ρ / (u * v)) * |u - v| := by ring
        _ ≤ (ρ / ((k_min / 2) * k_min)) * |u - v| :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hρ_pos.le (mul_pos hk2_pos hk_pos) huv_ge) (abs_nonneg _)
    dsimp only [f]; rw [hdiv_eq, halg]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hint_f2 : Integrable (fun x : I ↦ (f x) ^ 2) volume :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (C_max ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x) 2)
  let rhs : I → ℝ := fun x ↦ C_max *
    (|G.adjSpectralRadius / s - ρ| / (k_min / 2) +
      (ρ / ((k_min / 2) * k_min)) * |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x|)
  have hint_rhs : Integrable rhs volume :=
    ((integrable_const _).add (hint_diff.const_mul _)).const_mul C_max
  calc (∫ x : I, |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2)
      = ∫ x : I, (f x) ^ 2 := rfl
    _ ≤ ∫ x : I, rhs x := by
        refine integral_mono hint_f2 hint_rhs fun x ↦ ?_
        calc (f x) ^ 2 = f x * f x := sq (f x)
          _ ≤ C_max * f x := mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _)
          _ ≤ rhs x := mul_le_mul_of_nonneg_left (hf_pt x) hC_max_pos.le
    _ = (C_max / (k_min / 2)) * |G.adjSpectralRadius / s - ρ| +
          (C_max * (ρ / ((k_min / 2) * k_min))) *
            ∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x| := by
        dsimp only [rhs]
        rw [integral_const_mul,
          integral_add (integrable_const _) (hint_diff.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        ring

private lemma part1_lt_of_good_events
    {W : Graphon I (volume : Measure I)} {k_min ρ η : ℝ}
    (hk_pos : 0 < k_min) (hk_le : ∀ x : I, k_min ≤ degreeFun W x) (hρ_pos : 0 < ρ)
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : ℝ} (hs : 0 < s)
    (h1 : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ |(G.degree i : ℝ) / s - degreeFun W (gridPoint n i)|) < k_min / 2)
    (h2 : |G.adjSpectralRadius / s - ρ| <
      min 1 (η / (2 * (((ρ + 1) / (k_min / 2)) / (k_min / 2)))))
    (h3 : (∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x|) <
      η / (2 * (((ρ + 1) / (k_min / 2)) * (ρ / ((k_min / 2) * k_min))))) :
    (∫ x : I, |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) -
      ρ / degreeFun W x| ^ 2) < η := by
  have hk2_pos : 0 < k_min / 2 := half_pos hk_pos
  let C₁ : ℝ := ((ρ + 1) / (k_min / 2)) / (k_min / 2)
  let C₂ : ℝ := ((ρ + 1) / (k_min / 2)) * (ρ / ((k_min / 2) * k_min))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  rw [Finset.sup'_lt_iff] at h1
  have hdeg_lo : ∀ i : Fin n, k_min / 2 < (G.degree i : ℝ) / s := by
    intro i
    have hi := (abs_lt.mp (h1 i (Finset.mem_univ i))).1
    have hKi := hk_le (gridPoint n i)
    linarith
  have hlam1 : |G.adjSpectralRadius / s - ρ| ≤ 1 := h2.le.trans (min_le_left _ _)
  have hbound := integral_eigDivDeg_sub_rhoDivDeg_sq_le hk_pos hk_le hρ_pos G hs hdeg_lo hlam1
  have hC₁_lt : C₁ * |G.adjSpectralRadius / s - ρ| < η / 2 := by
    have hmul :=
      (lt_div_iff₀ (by positivity : 0 < 2 * C₁)).mp (lt_of_lt_of_le h2 (min_le_right _ _))
    linarith
  have hC₂_lt : C₂ * ∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x| < η / 2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * C₂)).mp h3
    linarith
  calc (∫ x : I, |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2)
      ≤ C₁ * |G.adjSpectralRadius / s - ρ| +
          C₂ * ∫ x : I, |(G.degree (gridIdx n x) : ℝ) / s - degreeFun W x| := hbound
    _ < η / 2 + η / 2 := add_lt_add hC₁_lt hC₂_lt
    _ = η := add_halves η

/-- **Lemma 3.4, Model A**:
$\int_0^1 |\lambda_1 / d_{\lceil nx \rceil} - \rho / K(x)|^2 \, dx \to 0$ in probability as
$n \to \infty$. -/
theorem part1_modelA
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I,
              |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2})
      atTop (𝓝 0) := by
  classical
  have hρ_pos : 0 < ρ := hspec.rho_pos
  rcases hspec with ⟨⟨hk_pos, hk_le⟩, _, _, htop, _, _, _, _, _, _⟩
  let C₁ : ℝ := ((ρ + 1) / (k_min / 2)) / (k_min / 2)
  let C₂ : ℝ := ((ρ + 1) / (k_min / 2)) * (ρ / ((k_min / 2) * k_min))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  let δ_lam : ℝ := min 1 (η / (2 * C₁))
  let δ_l1 : ℝ := η / (2 * C₂)
  have ht2 :=
    largestEigenvalueConvergence_modelA hW (lt_min zero_lt_one (by positivity) : 0 < δ_lam)
  rw [htop] at ht2
  refine tendsto_zero_of_le_add₃
    (fun n ↦ by split_ifs <;> positivity)
    (degMaxDev_modelA hW (half_pos hk_pos)) ht2 (degDevL1_modelA hW (by positivity : 0 < δ_l1))
    (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    let μ := modelACanonicalMeasure W n
    let E1 : Set (SimpleGraph (Fin n)) :=
      {G | k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin n ↦ |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|}
    let E2 : Set (SimpleGraph (Fin n)) :=
      {G | δ_lam ≤ |G.adjSpectralRadius / (n : ℝ) - ρ|}
    let E3 : Set (SimpleGraph (Fin n)) :=
      {G | δ_l1 ≤ ∫ x : I, |(G.degree (gridIdx n x) : ℝ) / (n : ℝ) - degreeFun W x|}
    refine (measureReal_mono fun G hG ↦ ?_).trans (measureReal_union₃_le μ E1 E2 E3)
    simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2, E3] at hG ⊢
    by_cases h1 : k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin n ↦ |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : δ_lam ≤ |G.adjSpectralRadius / (n : ℝ) - ρ|
      · exact Or.inl (Or.inr h2)
      · right; push Not at h1 h2; by_contra! h3
        exact not_le.mpr (part1_lt_of_good_events hk_pos hk_le hρ_pos G hn_pos h1 h2 h3) hG

/-- **Lemma 3.4, Model B**:
$\int_0^1 |\lambda_1 / d_{\lceil nx \rceil} - \rho / K(x)|^2 \, dx \to 0$ in probability as
$n \to \infty$ when `IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem part1_modelB
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I,
              |p.2.adjSpectralRadius / (p.2.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2})
      atTop (𝓝 0) := by
  classical
  have hρ_pos : 0 < ρ := hspec.rho_pos
  rcases hspec with ⟨⟨hk_pos, hk_le⟩, _, _, htop, _, _, _, _, _, _⟩
  let C₁ : ℝ := ((ρ + 1) / (k_min / 2)) / (k_min / 2)
  let C₂ : ℝ := ((ρ + 1) / (k_min / 2)) * (ρ / ((k_min / 2) * k_min))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  let δ_lam : ℝ := min 1 (η / (2 * C₁))
  let δ_l1 : ℝ := η / (2 * C₂)
  have ht2 := largestEigenvalueConvergence_modelB hW hε
    (lt_min zero_lt_one (by positivity) : 0 < δ_lam)
  rw [htop] at ht2
  obtain ⟨N_pos, hN_pos⟩ := eventually_atTop.mp hε.2.1
  refine tendsto_zero_of_le_add₃
    (fun n ↦ by split_ifs <;> positivity)
    (degMaxDev_modelB hW hε (half_pos hk_pos)) ht2
    (degDevL1_modelB hW hε (by positivity : 0 < δ_l1)) ?_
  filter_upwards [eventually_ge_atTop (max N_pos 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < (ε n : ℝ) := hN_pos n ((le_max_left N_pos 1).trans hn_ge)
  have hscale_pos : 0 < (n : ℝ) * (ε n : ℝ) := mul_pos hn_pos hε_pos
  let μ := (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ modelBEdgeKernel W n (ε n)
  let E1 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      |(p.2.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|}
  let E2 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | δ_lam ≤ |p.2.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) - ρ|}
  let E3 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | δ_l1 ≤ ∫ x : I,
      |(p.2.degree (gridIdx n x) : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W x|}
  refine (measureReal_mono fun p hp ↦ ?_).trans (measureReal_union₃_le μ E1 E2 E3)
  rcases p with ⟨x, G⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2, E3] at hp ⊢
  by_cases h1 : k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      |(G.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : δ_lam ≤ |G.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) - ρ|
    · exact Or.inl (Or.inr h2)
    · right; push Not at h1 h2; by_contra! h3
      exact not_le.mpr (part1_lt_of_good_events hk_pos hk_le hρ_pos G hscale_pos h1 h2 h3) hp

end Lemma34Part1

end Papers.arxiv_2607_19549
