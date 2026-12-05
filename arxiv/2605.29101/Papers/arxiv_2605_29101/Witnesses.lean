module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bethan Evans, Benjamin Etheridge, Stephen Roberts, and Jared Tanner, "Model Merging by
Output-Space Projection", arXiv:2605.29101 (v1), https://arxiv.org/abs/2605.29101. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_29101.GeneralBasisQP
public import Papers.arxiv_2605_29101.MultiLayer
public import Papers.arxiv_2605_29101.ProjectionError

/-!
# Intended-Domain Non-Vacuity and Separation Witnesses

Verifies that the hypotheses of the main theorems in `DiagonalQP`, `ProjectionError`,
`GeneralBasisQP`, and `MultiLayer` are jointly satisfied on non-degenerate multi-layer neural
networks and calibration datasets, and establishes strict quantitative separations between:

1. **Positive-definite Hessian inhabitance (`exists_intended_domain_posDef_diagHessian`)**:
   a genuine 2-layer network (`M = 2`, `K = 2`, non-diagonal layer weights `W₀`, non-diagonal task
   residuals `δ⁽⁰⁾, δ⁽¹⁾`, distinct calibration inputs `x₀ ≠ x₁`) whose diagonal QP Hessian
   `diagHessian A` is strictly positive definite (`PosDef`), guaranteeing strict convexity and
   unique global optimality.
2. **Box-QP vs Model Soup and Task Arithmetic (`exists_diagQP_strict_lt_heuristics`)**:
   on the same 2-layer calibration problem, the box-constrained diagonal QP minimizer achieves
   strictly lower calibration loss (`0`) than Model Soup (`1`) and Task Arithmetic (`1`).
3. **Basis misalignment gap (`exists_nonAxisAligned_basisGap_pos` &
   `exists_aligned_basisGap_zero`)**:
   when calibration residuals concentrate along a non-axis-aligned direction `(1, 1)ᵀ` (with
   `L = I₂`), the 1-dimensional diagonal coordinate subspaces incur a strictly positive irreducible
   error gap `J_{S_diag} - J_{S_opt} = 1 > 0` against the optimal 1-dimensional subspace, whereas
   axis-aligned residuals achieve `0` gap.
4. **Shared singular-direction instantiation (`exists_sharedSingularDirection_svdWeights`)**:
   constructs a non-degenerate `SharedSingularDirection 3 2 2` instance with active model set
   `T = {0, 1}`, inactive model `2 ∉ T`, and nonzero orthogonal remainders `R k ≠ 0`, verifying the
   SVD signal-to-total-power weight formula.

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.exists_intended_domain_posDef_diagHessian`
- `Papers.arxiv_2605_29101.ModelMerging.exists_diagQP_strict_lt_heuristics`
- `Papers.arxiv_2605_29101.ModelMerging.exists_nonAxisAligned_basisGap_pos`
- `Papers.arxiv_2605_29101.ModelMerging.exists_aligned_basisGap_zero`
- `Papers.arxiv_2605_29101.ModelMerging.exists_sharedSingularDirection_svdWeights`
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2605_29101.ModelMerging

/-- **Intended-domain non-vacuity of `PosDef` Hessian**:
constructs a non-degenerate 2-layer linear network (`M = 2`, `K = 2`, `dims = fun _ ↦ 2`) with
non-diagonal weights `W₀`, non-diagonal task residuals `δ⁽⁰⁾, δ⁽¹⁾`, and calibration inputs
`x₀ ≠ x₁` for which the diagonal QP Hessian `diagHessian A` is strictly positive definite
(`PosDef`). -/
theorem exists_intended_domain_posDef_diagHessian :
    ∃ (dims : ℕ → ℕ)
      (W : ∀ ℓ : Fin 2, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
      (δ : Fin 2 → Matrix (Fin (dims 2)) (Fin (dims 1)) ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin (dims 0))),
      W ⟨0, by decide⟩ ≠ 0 ∧
      W ⟨1, by decide⟩ ≠ 0 ∧
      δ 0 ≠ 0 ∧
      δ 1 ≠ 0 ∧
      x 0 ≠ x 1 ∧
      (diagHessian
        (fun j ↦ diagSampleMatrix (upperComp W ⟨1, by decide⟩)
          (lowerComp W ⟨1, by decide⟩) δ (x j))).PosDef := by
  let dims : ℕ → ℕ := fun _ ↦ 2
  let W : ∀ ℓ : Fin 2, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ := fun ℓ ↦
    if ℓ.val = 0 then Matrix.of ![![1, 1], ![0, 1]] else 1
  let δ : Fin 2 → Matrix (Fin (dims 2)) (Fin (dims 1)) ℝ := fun k ↦
    if k.val = 0 then Matrix.of ![![1, 0], ![1, 0]] else Matrix.of ![![0, 1], ![0, 1]]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 (1 : ℝ), WithLp.toLp 2 ![(-1 : ℝ), 1]]
  refine ⟨dims, W, δ, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [W] at h00
  · exact one_ne_zero
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [δ] at h00
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [δ] at h01
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [x] at h0
    norm_num at h0
  · let N : Fin 2 := ⟨1, by decide⟩
    let A : Fin 2 → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun j ↦ diagSampleMatrix (upperComp W N) (lowerComp W N) δ (x j)
    change (diagHessian A).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isSymm_diagHessian A, fun v hv ↦ ?_⟩
    have hquad : star v ⬝ᵥ (diagHessian A *ᵥ v) =
        2 * ∑ j : Fin 2, ∑ row : Fin 2, (∑ kp : Fin 2 × Fin 2, A j row kp * v kp) ^ 2 := by
      simp only [diagHessian_def, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have hZ0 : (lowerComp W N).toEuclideanLin (x 0) = EuclideanSpace.single 0 (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [lowerComp_def, W, N, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hZ1 : (lowerComp W N).toEuclideanLin (x 1) = EuclideanSpace.single 1 (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [lowerComp_def, W, N, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hL : upperComp W N = 1 := upperComp_last W
    have hr00 : hiddenResidual (lowerComp W N) δ 0 (x 0) = WithLp.toLp 2 ![(1 : ℝ), 1] := by
      rw [hiddenResidual_def, hZ0]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hr10 : hiddenResidual (lowerComp W N) δ 1 (x 0) = 0 := by
      rw [hiddenResidual_def, hZ0]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hr01 : hiddenResidual (lowerComp W N) δ 0 (x 1) = 0 := by
      rw [hiddenResidual_def, hZ1]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hr11 : hiddenResidual (lowerComp W N) δ 1 (x 1) = WithLp.toLp 2 ![(1 : ℝ), 1] := by
      rw [hiddenResidual_def, hZ1]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hA00 : (∑ kp : Fin 2 × Fin 2, A 0 0 kp * v kp) = v (0, 0) := by
      rw [Fintype.sum_prod_type]
      simp [A, diagSampleMatrix_apply, diagModelBlock_def, hL, hr00, hr10]
    have hA01 : (∑ kp : Fin 2 × Fin 2, A 0 1 kp * v kp) = v (0, 1) := by
      rw [Fintype.sum_prod_type]
      simp [A, diagSampleMatrix_apply, diagModelBlock_def, hL, hr00, hr10]
    have hA10 : (∑ kp : Fin 2 × Fin 2, A 1 0 kp * v kp) = v (1, 0) := by
      rw [Fintype.sum_prod_type]
      simp [A, diagSampleMatrix_apply, diagModelBlock_def, hL, hr01, hr11]
    have hA11 : (∑ kp : Fin 2 × Fin 2, A 1 1 kp * v kp) = v (1, 1) := by
      rw [Fintype.sum_prod_type]
      simp [A, diagSampleMatrix_apply, diagModelBlock_def, hL, hr01, hr11]
    rw [hquad, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hA00, hA01, hA10, hA11]
    have hne : ∃ kp : Fin 2 × Fin 2, v kp ≠ 0 := by
      by_contra! hall
      exact hv (funext hall)
    rcases hne with ⟨⟨k, i⟩, hki⟩
    have hpos_sq : 0 < v (k, i) ^ 2 := sq_pos_of_ne_zero hki
    have hk01 : k = 0 ∨ k = 1 :=
      Fin.cases (Or.inl rfl) (fun j ↦ Or.inr (congrArg Fin.succ (Subsingleton.elim j 0))) k
    have hi01 : i = 0 ∨ i = 1 :=
      Fin.cases (Or.inl rfl) (fun j ↦ Or.inr (congrArg Fin.succ (Subsingleton.elim j 0))) i
    rcases hk01 with rfl | rfl <;> rcases hi01 with rfl | rfl <;>
      nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1)),
        sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]

/-- **Strict separation between Box-QP and heuristics**:
on a concrete 2-layer, 2-task calibration problem, the box-constrained diagonal QP minimizer
achieves loss `0`, strictly improving upon uniform Model Soup (`1`) and Task Arithmetic
(`λ = ![1, 0]`, loss `1`). -/
theorem exists_diagQP_strict_lt_heuristics :
    let dims : ℕ → ℕ := fun _ ↦ 2
    ∃ (W : ∀ ℓ : Fin 2, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
      (δ : Fin 2 → Matrix (Fin (dims 2)) (Fin (dims 1)) ℝ)
      (x y : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (dStar : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      W ⟨0, by decide⟩ ≠ 0 ∧
      W ⟨1, by decide⟩ ≠ 0 ∧
      δ 0 ≠ 0 ∧
      δ 1 ≠ 0 ∧
      x 0 ≠ x 1 ∧
      dStar ∈ boxConstraintSet (Fin 2 × Fin 2) ∧
      (∑ j : Fin 2, ‖diagMergedEval W ⟨1, by decide⟩ δ dStar (x j) - y j‖ ^ 2) <
        (∑ j : Fin 2, ‖diagMergedEval W ⟨1, by decide⟩ δ (modelSoupMask 2 2) (x j) - y j‖ ^ 2) ∧
      (∑ j : Fin 2, ‖diagMergedEval W ⟨1, by decide⟩ δ dStar (x j) - y j‖ ^ 2) <
        (∑ j : Fin 2,
          ‖diagMergedEval W ⟨1, by decide⟩ δ
            (taskArithmeticMask (r := 2) ![1, 0]) (x j) - y j‖ ^ 2) := by
  intro dims
  let W : ∀ ℓ : Fin 2, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ := fun ℓ ↦
    if ℓ.val = 0 then Matrix.of ![![1, 1], ![0, 1]] else 1
  let δ : Fin 2 → Matrix (Fin (dims 2)) (Fin (dims 1)) ℝ := fun k ↦
    if k.val = 0 then Matrix.of ![![1, 0], ![1, 0]] else Matrix.of ![![0, 1], ![0, 1]]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 (1 : ℝ), WithLp.toLp 2 ![(-1 : ℝ), 1]]
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(2 : ℝ), 1], WithLp.toLp 2 ![(0 : ℝ), 2]]
  let dStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun kp ↦ if kp.1 = 0 ∨ kp.2 = 1 then (1 : ℝ) else 0
  let N : Fin 2 := ⟨1, by decide⟩
  have hdStar_mem : dStar ∈ boxConstraintSet (Fin 2 × Fin 2) := by
    rintro ⟨k, i⟩
    simp only [dStar]
    split_ifs <;> norm_num
  have hloss_formula : ∀ d : EuclideanSpace ℝ (Fin 2 × Fin 2),
      (∑ j : Fin 2, ‖diagMergedEval W N δ d (x j) - y j‖ ^ 2) =
        (d.ofLp (0, 0) - 1) ^ 2 + (d.ofLp (0, 1) - 1) ^ 2 +
          d.ofLp (1, 0) ^ 2 + (d.ofLp (1, 1) - 1) ^ 2 := by
    intro d
    have h0 : ‖diagMergedEval W N δ d (x 0) - y 0‖ ^ 2 =
        (d.ofLp (0, 0) - 1) ^ 2 + (d.ofLp (0, 1) - 1) ^ 2 := by
      have hvec : diagMergedEval W N δ d (x 0) - y 0 =
          WithLp.toLp 2 ![d.ofLp (0, 0) - 1, d.ofLp (0, 1) - 1] := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [diagMergedEval_def, perturbedEval_eq_baseEval_add, baseEval_def,
            networkMatrix_def, upperComp_def, suffixProd_self, lowerComp_def,
            diagMaskResidual_def, Matrix.mulVec_diagonal, Fin.sum_univ_two,
            W, δ, x, y, N, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          norm_num [Matrix.vecHead, Matrix.vecTail]
          ring
        · simp [diagMergedEval_def, perturbedEval_eq_baseEval_add, baseEval_def,
            networkMatrix_def, upperComp_def, suffixProd_self, lowerComp_def,
            diagMaskResidual_def, Matrix.mulVec_diagonal, Fin.sum_univ_two,
            W, δ, x, y, N, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          norm_num [Matrix.vecHead, Matrix.vecTail]
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : ‖diagMergedEval W N δ d (x 1) - y 1‖ ^ 2 =
        d.ofLp (1, 0) ^ 2 + (d.ofLp (1, 1) - 1) ^ 2 := by
      have hvec : diagMergedEval W N δ d (x 1) - y 1 =
          WithLp.toLp 2 ![d.ofLp (1, 0), d.ofLp (1, 1) - 1] := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [diagMergedEval_def, perturbedEval_eq_baseEval_add, baseEval_def,
            networkMatrix_def, upperComp_def, suffixProd_self, lowerComp_def,
            diagMaskResidual_def, Matrix.mulVec_diagonal, Fin.sum_univ_two,
            W, δ, x, y, N, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          norm_num [Function.comp_apply, Matrix.vecHead, Matrix.vecTail]
        · simp [diagMergedEval_def, perturbedEval_eq_baseEval_add, baseEval_def,
            networkMatrix_def, upperComp_def, suffixProd_self, lowerComp_def,
            diagMaskResidual_def, Matrix.mulVec_diagonal, Fin.sum_univ_two,
            W, δ, x, y, N, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          norm_num [Function.comp_apply, Matrix.vecHead, Matrix.vecTail]
          ring
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_two, h0, h1]
    ring
  refine ⟨W, δ, x, y, dStar, ?_, one_ne_zero, ?_, ?_, ?_, hdStar_mem, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [W] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [δ] at h00
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [δ] at h01
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [x] at h0
    norm_num at h0
  · rw [hloss_formula dStar, hloss_formula (modelSoupMask 2 2)]
    simp [dStar, modelSoupMask_apply]
    norm_num
  · rw [hloss_formula dStar, hloss_formula (taskArithmeticMask (r := 2) ![1, 0])]
    simp [dStar, taskArithmeticMask_apply]

/-- **Strict basis misalignment gap (Equation (11))**:
when calibration residual `b₀ = (1, 1)ᵀ` is non-axis-aligned, every 1-dimensional coordinate
subspace `coordSubspace {i}` captures only half the residual energy (`tr(S * P_{coord}) = 1 < 2 =
tr(S * P_{opt})`), yielding a strictly positive irreducible error gap
`J_{coordSubspace {i}} - J_{opt} = 1 > 0` against the optimal 1-dimensional subspace
`span {(1, 1)ᵀ}`. -/
theorem exists_nonAxisAligned_basisGap_pos :
    let b : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![(1 : ℝ), 1]]
    let S_opt : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 1]}
    Module.finrank ℝ S_opt = 1 ∧
      relaxedProjectionLoss b S_opt = 0 ∧
      ∀ i : Fin 2,
        Module.finrank ℝ (coordSubspace ({i} : Finset (Fin 2))) = 1 ∧
        relaxedProjectionLoss b (coordSubspace ({i} : Finset (Fin 2))) -
          relaxedProjectionLoss b S_opt = 1 := by
  intro b S_opt
  have hSopt_dim : Module.finrank ℝ S_opt = 1 := by
    refine finrank_span_singleton ?_
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at hc
  have hSopt_loss : relaxedProjectionLoss b S_opt = 0 := by
    have hb0 : b 0 ∈ S_opt := Submodule.subset_span (Set.mem_singleton _)
    rw [relaxedProjectionLoss_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, S_opt.starProjection_eq_self_iff.mpr hb0, sub_self]
    simp
  refine ⟨hSopt_dim, hSopt_loss, fun i ↦ ?_⟩
  have hcoord_dim : Module.finrank ℝ (coordSubspace ({i} : Finset (Fin 2))) = 1 := by
    rw [coordSubspace_def, Finset.coe_singleton, Set.image_singleton]
    refine finrank_span_singleton ?_
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) h0
    simp at hc
  have hcoord_loss : relaxedProjectionLoss b (coordSubspace ({i} : Finset (Fin 2))) = 1 := by
    let j : Fin 2 := if i = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases i <;> decide
    have hb_split :
        b 0 = EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext k
      fin_cases i <;> fin_cases k <;> simp [b, j]
    have hi_mem : EuclideanSpace.single i (1 : ℝ) ∈ coordSubspace ({i} : Finset (Fin 2)) := by
      rw [coordSubspace_def, Finset.coe_singleton, Set.image_singleton]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hj_orth :
        EuclideanSpace.single j (1 : ℝ) ∈ (coordSubspace ({i} : Finset (Fin 2)))ᗮ := by
      rw [coordSubspace_def, Finset.coe_singleton, Set.image_singleton,
        Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_single_left,
        PiLp.single_apply]
      simp [hji]
    have hproj_j :
        (coordSubspace ({i} : Finset (Fin 2))).starProjection
          (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      have hsub :
          (coordSubspace ({i} : Finset (Fin 2))).starProjection
            (EuclideanSpace.single j (1 : ℝ)) =
          EuclideanSpace.single j (1 : ℝ) -
            (EuclideanSpace.single j (1 : ℝ) -
              (coordSubspace ({i} : Finset (Fin 2))).starProjection
                (EuclideanSpace.single j (1 : ℝ))) := by abel
      have hm :
          (coordSubspace ({i} : Finset (Fin 2))).starProjection
            (EuclideanSpace.single j (1 : ℝ)) ∈
            (coordSubspace ({i} : Finset (Fin 2)))ᗮ :=
        hsub ▸ (coordSubspace ({i} : Finset (Fin 2)))ᗮ.sub_mem hj_orth
          ((coordSubspace ({i} : Finset (Fin 2))).sub_starProjection_mem_orthogonal _)
      rw [Submodule.mem_orthogonal] at hm
      exact inner_self_eq_zero.mp
        (hm _ ((coordSubspace ({i} : Finset (Fin 2))).starProjection_apply_mem _))
    have hproj_b0 :
        (coordSubspace ({i} : Finset (Fin 2))).starProjection (b 0) =
          EuclideanSpace.single i (1 : ℝ) := by
      rw [hb_split, map_add,
        (coordSubspace ({i} : Finset (Fin 2))).starProjection_eq_self_iff.mpr hi_mem,
        hproj_j, add_zero]
    rw [relaxedProjectionLoss_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hproj_b0, hb_split, add_sub_cancel_left]
    simp
  exact ⟨hcoord_dim, by rw [hcoord_loss, hSopt_loss, sub_zero]⟩

/-- **Zero basis gap under axis alignment**:
when calibration residuals are axis-aligned (`b₀ = (2, 0)ᵀ`), selecting the top coordinate
subspace `coordSubspace {0}` achieves `0` relaxed projection loss and matches the global 1-D
eigenvalue optimum. -/
theorem exists_aligned_basisGap_zero :
    let b : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single 0 (2 : ℝ)]
    relaxedProjectionLoss b (coordSubspace ({0} : Finset (Fin 2))) = 0 ∧
      relaxedProjectionLoss b (coordSubspace ({0} : Finset (Fin 2))) -
        relaxedProjectionLoss b (topEigenSubspace b (by decide : 1 ≤ 2)) = 0 := by
  intro b
  have hb0 : b 0 ∈ coordSubspace ({0} : Finset (Fin 2)) := by
    have heq : b 0 = (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [b]
    rw [heq, coordSubspace_def, Finset.coe_singleton, Set.image_singleton]
    exact Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_singleton _))
  have hloss0 : relaxedProjectionLoss b (coordSubspace ({0} : Finset (Fin 2))) = 0 := by
    rw [relaxedProjectionLoss_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      (coordSubspace ({0} : Finset (Fin 2))).starProjection_eq_self_iff.mpr hb0, sub_self]
    simp
  have hdim1 : Module.finrank ℝ (coordSubspace ({0} : Finset (Fin 2))) = 1 := by
    rw [coordSubspace_def, Finset.coe_singleton, Set.image_singleton]
    refine finrank_span_singleton ?_
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at hc
  have hge0 : 0 ≤ relaxedProjectionLoss b (coordSubspace ({0} : Finset (Fin 2))) -
      relaxedProjectionLoss b (topEigenSubspace b (by decide : 1 ≤ 2)) :=
    zero_le_relaxedProjectionLoss_sub_topEigenSubspace b (coordSubspace ({0} : Finset (Fin 2)))
      (by decide : 1 ≤ 2) hdim1.le
  have hnn : 0 ≤ relaxedProjectionLoss b (topEigenSubspace b (by decide : 1 ≤ 2)) := by
    rw [relaxedProjectionLoss_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hloss0, ?_⟩
  linarith

/-- **Intended-domain instantiation of `SharedSingularDirection` and SVD signal-to-total-power
weights**: constructs a non-degenerate `SharedSingularDirection 3 2 2` instance (`K = 3` models,
active subset `T = {0, 1}`, inactive model `2 ∉ T`, nonzero orthogonal remainders `R k ≠ 0` for
all `k`, distinct singular values `σ = ![2, 1, 5]`), together with isometric `L = I₂` and input
`x` with `⟪v, Z x⟫ ≠ 0`, verifying that `signalToTotalPowerWeight` evaluates to `(4 / 5, 2 / 5, 0)`.
-/
theorem exists_sharedSingularDirection_svdWeights :
    ∃ (S : SharedSingularDirection 3 2 2)
      (L Z : Matrix (Fin 2) (Fin 2) ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (0 : Fin 3) ∈ S.T ∧
      (1 : Fin 3) ∈ S.T ∧
      (2 : Fin 3) ∉ S.T ∧
      (∀ k : Fin 3, S.R k ≠ 0) ∧
      Lᵀ * L = 1 ∧
      ⟪S.v, Z.toEuclideanLin x⟫_ℝ ≠ 0 ∧
      (∑ ℓ ∈ S.T, (S.σ ℓ) ^ 2) ≠ 0 ∧
      signalToTotalPowerWeight S.σ S.T 0 0 = 4 / 5 ∧
      signalToTotalPowerWeight S.σ S.T 0 1 = 2 / 5 ∧
      signalToTotalPowerWeight S.σ S.T 0 2 = 0 := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let T : Finset (Fin 3) := {0, 1}
  let σ : Fin 3 → ℝ := ![2, 1, 5]
  let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.of ![![0, 0], ![1, 0]],
      Matrix.of ![![0, 0], ![0, 2]],
      Matrix.of ![![0, 0], ![3, 4]]]
  let δ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    (if k ∈ T then σ k • Matrix.vecMulVec u.ofLp v.ofLp else 0) + R k
  have hu : ‖u‖ = 1 := by simp [u]
  have hR_orth : ∀ k : Fin 3, ∀ w : EuclideanSpace ℝ (Fin 2),
      ⟪u, (R k).toEuclideanLin w⟫_ℝ = 0 := by
    intro k w
    rw [EuclideanSpace.inner_single_left]
    fin_cases k <;>
      simp [R, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  let S : SharedSingularDirection 3 2 2 :=
    { T := T
      u := u
      v := v
      hu := hu
      σ := σ
      R := R
      hR_orth := hR_orth
      δ := δ
      hδ_eq := fun _ ↦ rfl }
  refine ⟨S, 1, 1, EuclideanSpace.single 0 (1 : ℝ),
    by simp [S, T], by simp [S, T], by simp [S, T], ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h
    fin_cases k
    · have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
      simp [S, R] at h10
    · have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
      simp [S, R] at h11
    · have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
      simp [S, R] at h10
  · simp [S, v, Matrix.toEuclideanLin]
  · norm_num [S, T, σ]
  · norm_num [signalToTotalPowerWeight_def, S, T, σ]
  · norm_num [signalToTotalPowerWeight_def, S, T, σ]
  · norm_num [signalToTotalPowerWeight_def, S, T, σ]

end Papers.arxiv_2605_29101.ModelMerging
