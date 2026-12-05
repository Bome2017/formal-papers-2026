module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.Lyapunov

/-!
# Main Global Convergence Theorem for DASSP

Formalization in Lean 4 under standard Lean axioms of the main global convergence theorem for the
Damped Subspace Splitting Algorithm (DASSP), establishing existence of accumulation points and
$\mathcal{O}(\delta)$ approximate KKT bounds at every accumulation point, together with a concrete
charge-transfer example (`n = 3, p = 1, m = 1`).

## Main declarations

- **Constraint norm & cluster-point existence**: `maxConstraintNorm`,
  `maxConstraintNorm_nonneg`, `le_maxConstraintNorm`, `exists_mapClusterPt_isDASSPSequence`.
- **Main convergence theorem**: `approxKKT_bounds_of_mapClusterPt_isDASSPSequence`,
  `main_convergence_thm`, `isApproxKKTPoint_of_mapClusterPt_isDASSPSequence`,
  `constraintAffineSet_nonempty_of_hasBlanketAssumption`,
  `approxKKT_bounds_of_hasBlanketAssumption`, `main_convergence_thm_of_hasBlanketAssumption`.
- **Joint witness**: `dassp_convergence_witness_fin3_fin1`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`), Section `\label{sec:convergence
analysis}`: `\label{thm:main theorem}` and Blanket Assumption `\label{asp:LICQ}`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2608_05682

/-! ### 1. Main Convergence Theorem -/

section MainConvergence

variable {n p m : ℕ}

/-- Maximum Frobenius norm $\max_{1 \le j \le m} \|W_j\|_{\mathrm{F}}$ (returning `0` if
`m = 0`). -/
def maxConstraintNorm (W : Fin m → Matrix.SymmFrobenius (Fin n)) : ℝ :=
  if hm : 0 < m then
    (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ ‖W j‖)
  else 0

/-- Definitional expansion of `maxConstraintNorm`. -/
theorem maxConstraintNorm_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    maxConstraintNorm W = (if hm : 0 < m then
      (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ ‖W j‖)
    else 0) := rfl

/-- Nonnegativity of `maxConstraintNorm W`. -/
theorem maxConstraintNorm_nonneg (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    0 ≤ maxConstraintNorm W := by
  rw [maxConstraintNorm_def]; split_ifs with hm
  · exact (norm_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ‖W j‖) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  · exact le_rfl

/-- Each constraint matrix norm `‖W j‖` is bounded above by `maxConstraintNorm W`. -/
theorem le_maxConstraintNorm (W : Fin m → Matrix.SymmFrobenius (Fin n)) (j : Fin m) :
    ‖W j‖ ≤ maxConstraintNorm W := by
  rw [maxConstraintNorm_def]; split_ifs with hm
  · exact Finset.le_sup' (fun i ↦ ‖W i‖) (Finset.mem_univ j)
  · exact absurd ((Nat.zero_le _).trans_lt j.isLt) hm

private lemma frobenius_norm_complProj_of_stiefel {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) :
    ‖Matrix.orthonormalComplProjMat X‖ = Real.sqrt ((n : ℝ) - (p : ℝ)) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  have hpn : (p : ℝ) ≤ n := Nat.cast_le.mpr (by simpa [Fintype.card_fin] using hX.card_le)
  rw [Real.sq_sqrt (sub_nonneg.mpr hpn), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.orthonormalComplProjMat_transpose,
    Matrix.orthonormalComplProjMat_mul_self hX, Matrix.orthonormalComplProjMat_eq_one_sub,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_orthonormalProjMat hX,
    Fintype.card_fin]

private lemma frobenius_norm_stiefel {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) :
    ‖X‖ = Real.sqrt (p : ℝ) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isOrthonormalCols_iff.mp hX,
    Matrix.trace_one, Fintype.card_fin]

section ConvergenceTheorems

variable {f : Matrix.SymmFrobenius (Fin n) → ℝ} {W : Fin m → Matrix.SymmFrobenius (Fin n)}
  {b : Fin m → ℝ} {β τ δ η L γ c : ℝ} {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)}
  {X : ℕ → Matrix (Fin n) (Fin p) ℝ} {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}

/-- Existence of an accumulation point `(X_star, Y_star, Λ_star)` of a DASSP trajectory under
`HasDASSPAssumptions`. -/
theorem exists_mapClusterPt_isDASSPSequence
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    ∃ (X_star : Matrix (Fin n) (Fin p) ℝ) (Y_star : Matrix.SymmFrobenius (Fin n))
      (Λ_star : Matrix.SymmFrobenius (Fin n)),
      MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k)) := by
  obtain ⟨RY, hRY⟩ := (isBounded_range_y_of_hasDASSPAssumptions hseq hasp).subset_closedBall 0
  obtain ⟨RΛ, hRΛ⟩ := (isBounded_range_dual_of_hasDASSPAssumptions hseq hasp).subset_closedBall 0
  let K := Matrix.stiefelMatrixSet (Fin n) (Fin p) ×ˢ
    (Metric.closedBall (0 : Matrix.SymmFrobenius (Fin n)) RY ×ˢ
      Metric.closedBall (0 : Matrix.SymmFrobenius (Fin n)) RΛ)
  have hK : IsCompact K := (Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin p)).prod
    ((isCompact_closedBall 0 RY).prod (isCompact_closedBall 0 RΛ))
  have hmem : ∀ᶠ k in atTop, (X k, Y k, Λ k) ∈ K := Eventually.of_forall fun k ↦
    ⟨hseq.x_mem_stiefel k, hRY ⟨k, rfl⟩, hRΛ ⟨k, rfl⟩⟩
  obtain ⟨⟨X_star, Y_star, Λ_star⟩, _, hcl⟩ := hK.exists_clusterPt (tendsto_principal.mpr hmem)
  exact ⟨X_star, Y_star, Λ_star, hcl⟩

/-- Approximate KKT residual bounds at every accumulation point `(X_star, Y_star, Λ_star)` of a
DASSP trajectory under `HasDASSPAssumptions`. -/
theorem approxKKT_bounds_of_mapClusterPt_isDASSPSequence
    {X_star : Matrix (Fin n) (Fin p) ℝ} {Y_star Λ_star : Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ)
    (hne : (constraintAffineSet W b).Nonempty)
    (hcl : MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k))) :
    X_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
    Y_star ∈ constraintAffineSet W b ∧
    ∃ (Sigma_star : Matrix.SymmFrobenius (Fin p)) (μ_star : Fin m → ℝ),
      ‖(effectiveHamiltonian f W X_star μ_star).toMatrix * X_star -
          X_star * Sigma_star.toMatrix‖ ≤
        (L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ ∧
      feasibilityResidual W b X_star ≤ (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ := by
  have : FirstCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin p → ℝ))
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl.tendsto_subseq
  have hX_lim : Tendsto (fun j ↦ X (φ j)) atTop (𝓝 X_star) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hY_lim : Tendsto (fun j ↦ Y (φ j)) atTop (𝓝 Y_star) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hΛ_lim : Tendsto (fun j ↦ Λ (φ j)) atTop (𝓝 Λ_star) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hφ_at : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hX_star : X_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) :=
    (Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin p)).mem_of_tendsto hX_lim
      (Eventually.of_forall fun j ↦ hseq.x_mem_stiefel (φ j))
  have hY_star : Y_star ∈ constraintAffineSet W b :=
    (isClosed_constraintAffineSet W b).mem_of_tendsto hY_lim
      (Eventually.of_forall fun j ↦ hseq.y_mem_constraintAffineSet hne (φ j))
  have hP_succ : Tendsto (fun j ↦ symmProjector (X (φ j + 1))) atTop
      (𝓝 (symmProjector X_star)) := by
    have heq : (fun j ↦ symmProjector (X (φ j + 1))) = fun j ↦ symmProjector (X (φ j)) +
        (symmProjector (X (φ j + 1)) - symmProjector (X (φ j))) := funext fun j ↦ by abel
    rw [heq, ← add_zero (symmProjector X_star)]
    exact (continuous_symmProjector.continuousAt.tendsto.comp hX_lim).add
      ((tendsto_symmProjector_succ_sub hseq hasp).comp hφ_at)
  have hY_succ : Tendsto (fun j ↦ Y (φ j + 1)) atTop (𝓝 Y_star) := by
    have heq : (fun j ↦ Y (φ j + 1)) = fun j ↦ Y (φ j) + (Y (φ j + 1) - Y (φ j)) :=
      funext fun j ↦ by abel
    rw [heq, ← add_zero Y_star]
    exact hY_lim.add ((tendsto_y_succ_sub hseq hasp).comp hφ_at)
  have hR_lim₁ : Tendsto (fun j ↦ alignmentResidual (X (φ j + 1)) (Y (φ j + 1)))
      atTop (𝓝 (Y_star - symmProjector X_star)) := by
    simpa only [alignmentResidual_apply] using hY_succ.sub hP_succ
  have hR_lim₂ : Tendsto (fun j ↦ alignmentResidual (X (φ j + 1)) (Y (φ j + 1)))
      atTop (𝓝 ((δ / (τ * β)) • Λ_star)) := by
    have heq : (fun j ↦ alignmentResidual (X (φ j + 1)) (Y (φ j + 1))) =
        fun j ↦ (τ * β)⁻¹ • ((Λ (φ j + 1) - Λ (φ j)) + δ • Λ (φ j)) := funext fun j ↦ by
      rw [hseq.alignmentResidual_succ_eq hasp.tau_pos.ne' hasp.beta_pos.ne' (φ j)]
      congr 1; rw [sub_smul, one_smul]; abel
    have hsm : (τ * β)⁻¹ • ((0 : Matrix.SymmFrobenius (Fin n)) + δ • Λ_star) =
        (δ / (τ * β)) • Λ_star := by rw [zero_add, smul_smul]; congr 1; ring
    rw [heq, ← hsm]
    exact (((tendsto_dual_succ_sub hseq hasp).comp hφ_at).add (hΛ_lim.const_smul δ)).const_smul
      (τ * β)⁻¹
  have hR_star : Y_star - symmProjector X_star = (δ / (τ * β)) • Λ_star :=
    tendsto_nhds_unique hR_lim₁ hR_lim₂
  let B : ℕ → Matrix.SymmFrobenius (Fin n) := fun k ↦
    β • (Y k - symmProjector (X (k + 1))) + (1 - δ) • Λ k
  let B_star : Matrix.SymmFrobenius (Fin n) :=
    β • (Y_star - symmProjector X_star) + (1 - δ) • Λ_star
  have hB_lim : Tendsto (fun j ↦ B (φ j)) atTop (𝓝 B_star) :=
    ((hY_lim.sub hP_succ).const_smul β).add (hΛ_lim.const_smul (1 - δ))
  have hPperp_succ : Tendsto (fun j ↦ Matrix.orthonormalComplProjMat (X (φ j + 1)))
      atTop (𝓝 (Matrix.orthonormalComplProjMat X_star)) := by
    simp_rw [Matrix.orthonormalComplProjMat_def, ← toMatrix_symmProjector]
    exact tendsto_const_nhds.sub
      (Matrix.SymmFrobenius.continuous_toMatrix.continuousAt.tendsto.comp hP_succ)
  have hfo_proj : Matrix.orthonormalComplProjMat X_star * B_star.toMatrix *
      (symmProjector X_star).toMatrix = 0 := by
    have htmul : ∀ {m k q : ℕ} {A : ℕ → Matrix (Fin m) (Fin k) ℝ}
        {C : ℕ → Matrix (Fin k) (Fin q) ℝ} {A₀ : Matrix (Fin m) (Fin k) ℝ}
        {C₀ : Matrix (Fin k) (Fin q) ℝ},
        Tendsto A atTop (𝓝 A₀) → Tendsto C atTop (𝓝 C₀) →
        Tendsto (fun j ↦ A j * C j) atTop (𝓝 (A₀ * C₀)) := by
      intro m' k' q' A C A₀ C₀ hA hC
      change Tendsto (fun j i l ↦ (A j * C j) i l) atTop (𝓝 fun i l ↦ (A₀ * C₀) i l)
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro l; simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun r _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) r).mul
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC r) l)
    have hlim : Tendsto (fun j ↦ Matrix.orthonormalComplProjMat (X (φ j + 1)) * (B (φ j)).toMatrix *
        (symmProjector (X (φ j + 1))).toMatrix) atTop (𝓝 (Matrix.orthonormalComplProjMat X_star *
          B_star.toMatrix * (symmProjector X_star).toMatrix)) :=
      htmul (htmul hPperp_succ
        (Matrix.SymmFrobenius.continuous_toMatrix.continuousAt.tendsto.comp hB_lim))
        (Matrix.SymmFrobenius.continuous_toMatrix.continuousAt.tendsto.comp hP_succ)
    have hzero : ∀ j, Matrix.orthonormalComplProjMat (X (φ j + 1)) * (B (φ j)).toMatrix *
        (symmProjector (X (φ j + 1))).toMatrix = 0 := fun j ↦ by
      simpa only [B, Matrix.mul_assoc, toMatrix_symmProjector, Matrix.zero_mul] using
        congrArg (· * (X (φ j + 1))ᵀ) (hseq.x_succ_firstOrder hasp.beta_pos.ne' (φ j))
    exact tendsto_nhds_unique hlim
      ((tendsto_const_nhds (f := atTop) (x := (0 : Matrix (Fin n) (Fin n) ℝ))).congr
        fun j ↦ (hzero j).symm)
  have hfo : Matrix.orthonormalComplProjMat X_star * B_star.toMatrix * X_star = 0 := by
    simpa only [Matrix.mul_assoc, toMatrix_symmProjector, ← Matrix.orthonormalProjMat_def,
      Matrix.orthonormalProjMat_mul_stiefel hX_star, Matrix.zero_mul] using
      congrArg (· * X_star) hfo_proj
  let N : ℕ → Matrix.SymmFrobenius (Fin n) := fun k ↦
    projectedGrad f W β δ (X (k + 1)) (Y k) (Λ k) -
      augLagrangianGradY f β δ (X (k + 1)) (Y k) (Λ k)
  let N_star : Matrix.SymmFrobenius (Fin n) := -(gradient f Y_star + B_star)
  have hg_lim : Tendsto (fun j ↦ augLagrangianGradY f β δ (X (φ j + 1)) (Y (φ j)) (Λ (φ j)))
      atTop (𝓝 (gradient f Y_star + B_star)) := by
    have heq : (fun j ↦ augLagrangianGradY f β δ (X (φ j + 1)) (Y (φ j)) (Λ (φ j))) =
        fun j ↦ gradient f (Y (φ j)) + B (φ j) := funext fun j ↦ by
      simp only [augLagrangianGradY_apply, B]; abel
    rw [heq]
    exact (hasp.hasLipschitzGrad.continuous_grad.continuousAt.tendsto.comp hY_lim).add hB_lim
  have hN_lim : Tendsto (fun j ↦ N (φ j)) atTop (𝓝 N_star) := by
    have h0 : (0 : Matrix.SymmFrobenius (Fin n)) - (gradient f Y_star + B_star) = N_star := by
      simp [N_star]
    exact h0 ▸ ((tendsto_projectedGrad hseq hasp).comp hφ_at).sub hg_lim
  have hN_mem : ∀ j, N (φ j) ∈ constraintNormalSubspace W := fun j ↦ by
    rw [show N (φ j) = -(augLagrangianGradY f β δ (X (φ j + 1)) (Y (φ j)) (Λ (φ j)) -
        projConstraintTangent W (augLagrangianGradY f β δ (X (φ j + 1)) (Y (φ j)) (Λ (φ j)))) by
      simp [N, projectedGrad_apply]]
    exact (constraintNormalSubspace W).neg_mem (sub_projConstraintTangent_mem_normal W _)
  obtain ⟨μ_star, hμ_star⟩ := (mem_constraintNormalSubspace_iff_exists_coeffs W).mp
    ((Submodule.isClosed_of_finiteDimensional (constraintNormalSubspace W)).mem_of_tendsto hN_lim
      (Eventually.of_forall hN_mem))
  let H_star := effectiveHamiltonian f W X_star μ_star
  let Sigma_star := Matrix.SymmFrobenius.ofIsSymm (X_starᵀ * H_star.toMatrix * X_star)
    (show (X_starᵀ * H_star.toMatrix * X_star).IsSymm by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        H_star.transpose_toMatrix, Matrix.mul_assoc])
  have hH_eq : H_star = (gradient f (symmProjector X_star) - gradient f Y_star) - B_star := by
    rw [show H_star = gradient f (symmProjector X_star) + ∑ i, μ_star i • W i from rfl, hμ_star]
    dsimp [N_star]; abel
  have hsub_eq : H_star.toMatrix * X_star - X_star * Sigma_star.toMatrix =
      Matrix.orthonormalComplProjMat X_star *
        (gradient f (symmProjector X_star) - gradient f Y_star).toMatrix * X_star := by
    have h1 : H_star.toMatrix * X_star - X_star * Sigma_star.toMatrix =
        Matrix.orthonormalComplProjMat X_star * H_star.toMatrix * X_star := by
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.orthonormalComplProjMat_def,
        Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc X_star X_starᵀ _,
        Matrix.mul_assoc X_star (X_starᵀ * H_star.toMatrix) X_star]
    rw [h1, hH_eq, map_sub, Matrix.mul_sub, Matrix.sub_mul, hfo, sub_zero]
  have hnorm_sub : ‖H_star.toMatrix * X_star - X_star * Sigma_star.toMatrix‖ ≤
      (L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ := by
    rw [hsub_eq]
    have hmul : ‖Matrix.orthonormalComplProjMat X_star *
        (gradient f (symmProjector X_star) - gradient f Y_star).toMatrix * X_star‖ ≤
        ‖Matrix.orthonormalComplProjMat X_star‖ *
          ‖(gradient f (symmProjector X_star) - gradient f Y_star).toMatrix‖ * ‖X_star‖ :=
      (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    have hLip : ‖(gradient f (symmProjector X_star) - gradient f Y_star).toMatrix‖ ≤
        L * (δ / (τ * β) * ‖Λ_star‖) := by
      change ‖gradient f (symmProjector X_star) - gradient f Y_star‖ ≤ _
      have h1 := hasp.hasLipschitzGrad.lipschitz (symmProjector X_star) Y_star
      rw [norm_sub_rev (symmProjector X_star) Y_star, hR_star, norm_smul, Real.norm_of_nonneg (by
        have := hasp.delta_pos; have := hasp.tau_pos; have := hasp.beta_pos; positivity)] at h1
      exact h1
    rw [frobenius_norm_complProj_of_stiefel hX_star, frobenius_norm_stiefel hX_star] at hmul
    have hsq_mul : Real.sqrt ((n : ℝ) - (p : ℝ)) * Real.sqrt (p : ℝ) =
        Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) := by
      rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    have hbd_nn : 0 ≤ Real.sqrt ((n : ℝ) - (p : ℝ)) * Real.sqrt (p : ℝ) := by positivity
    calc ‖Matrix.orthonormalComplProjMat X_star *
          (gradient f (symmProjector X_star) - gradient f Y_star).toMatrix * X_star‖
        ≤ (Real.sqrt ((n : ℝ) - (p : ℝ)) * Real.sqrt (p : ℝ)) *
            ‖(gradient f (symmProjector X_star) - gradient f Y_star).toMatrix‖ := by linarith
      _ ≤ (Real.sqrt ((n : ℝ) - (p : ℝ)) * Real.sqrt (p : ℝ)) *
            (L * (δ / (τ * β) * ‖Λ_star‖)) := mul_le_mul_of_nonneg_left hLip hbd_nn
      _ = (L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ := by
            rw [hsq_mul]; ring
  have hfeas : feasibilityResidual W b X_star ≤
      (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ := by
    have hcoeff : 0 ≤ δ / (τ * β) := by
      have := hasp.delta_pos; have := hasp.tau_pos; have := hasp.beta_pos; positivity
    have hrhs_nn : 0 ≤ (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ := by
      have := hasp.tau_pos; have := hasp.beta_pos; have := hasp.delta_pos
      have := maxConstraintNorm_nonneg W; positivity
    rw [feasibilityResidual_le_iff W b X_star hrhs_nn]; intro j
    have hb : inner ℝ (W j) Y_star = b j := (mem_constraintAffineSet_iff_inner W b).mp hY_star j
    rw [← inner_symmProjector, ← hb, ← inner_sub_right]
    calc |inner ℝ (W j) (symmProjector X_star - Y_star)|
        ≤ ‖W j‖ * ‖symmProjector X_star - Y_star‖ := abs_real_inner_le_norm _ _
      _ = ‖W j‖ * (δ / (τ * β) * ‖Λ_star‖) := by
          rw [norm_sub_rev, hR_star, norm_smul, Real.norm_of_nonneg hcoeff]
      _ ≤ maxConstraintNorm W * (δ / (τ * β) * ‖Λ_star‖) :=
          mul_le_mul_of_nonneg_right (le_maxConstraintNorm W j) (by positivity)
      _ = (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ := by ring
  exact ⟨hX_star, hY_star, Sigma_star, μ_star, hnorm_sub, hfeas⟩

/-- Global convergence theorem for DASSP: existence of accumulation points and `O(δ)`
approximate KKT bounds at every accumulation point. -/
theorem main_convergence_thm
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ)
    (hne : (constraintAffineSet W b).Nonempty) :
    (∃ (X_star : Matrix (Fin n) (Fin p) ℝ) (Y_star : Matrix.SymmFrobenius (Fin n))
      (Λ_star : Matrix.SymmFrobenius (Fin n)),
      MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k))) ∧
    (∀ (X_star : Matrix (Fin n) (Fin p) ℝ) (Y_star Λ_star : Matrix.SymmFrobenius (Fin n)),
      MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k)) →
        X_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
        Y_star ∈ constraintAffineSet W b ∧
        ∃ (Sigma_star : Matrix.SymmFrobenius (Fin p)) (μ_star : Fin m → ℝ),
          ‖(effectiveHamiltonian f W X_star μ_star).toMatrix * X_star -
              X_star * Sigma_star.toMatrix‖ ≤
            (L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ ∧
          feasibilityResidual W b X_star ≤ (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ) :=
  ⟨exists_mapClusterPt_isDASSPSequence hseq hasp,
    fun _ _ _ hcl ↦ approxKKT_bounds_of_mapClusterPt_isDASSPSequence hseq hasp hne hcl⟩

/-- Approximate KKT point characterization at any DASSP accumulation point. -/
theorem isApproxKKTPoint_of_mapClusterPt_isDASSPSequence
    {X_star : Matrix (Fin n) (Fin p) ℝ} {Y_star Λ_star : Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ)
    (hne : (constraintAffineSet W b).Nonempty)
    (hcl : MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k))) :
    IsApproxKKTPoint f W b
      (max ((L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ)
        ((1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ)) X_star := by
  obtain ⟨hX_star, _, Sigma_star, μ_star, hsub, hfeas⟩ :=
    approxKKT_bounds_of_mapClusterPt_isDASSPSequence hseq hasp hne hcl
  have hε : 0 ≤ max ((L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ)
      ((1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ) := by
    have := hasp.tau_pos; have := hasp.beta_pos; have := maxConstraintNorm_nonneg W
    have := hasp.delta_pos; exact le_max_of_le_right (by positivity)
  refine ⟨Sigma_star, μ_star, hsub.trans (le_max_left _ _), ?_,
    (feasibilityResidual_le_iff W b X_star hε).mp (hfeas.trans (le_max_right _ _))⟩
  rw [Matrix.isOrthonormalCols_iff.mp hX_star, sub_self, norm_zero]
  exact hε

/-- The standing blanket assumption (`HasBlanketAssumption`) implies nonemptiness of
`constraintAffineSet W b`. -/
theorem constraintAffineSet_nonempty_of_hasBlanketAssumption
    {f : Matrix.SymmFrobenius (Fin n) → ℝ} {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : Fin m → ℝ} (hblanket : HasBlanketAssumption p f W b) :
    (constraintAffineSet W b).Nonempty := by
  obtain ⟨X, hX⟩ := hblanket.1
  exact ⟨symmProjector X,
    (mem_constraintAffineSet_iff_inner W b).mpr ((isCDFTFeasible_iff_inner W b X).mp hX).2⟩

/-- Main convergence bounds under `HasBlanketAssumption` and `HasDASSPAssumptions`. -/
theorem approxKKT_bounds_of_hasBlanketAssumption
    {X_star : Matrix (Fin n) (Fin p) ℝ} {Y_star Λ_star : Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ)
    (hblanket : HasBlanketAssumption p f W b)
    (hcl : MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k))) :
    X_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
    Y_star ∈ constraintAffineSet W b ∧
    ∃ (Sigma_star : Matrix.SymmFrobenius (Fin p)) (μ_star : Fin m → ℝ),
      ‖(effectiveHamiltonian f W X_star μ_star).toMatrix * X_star -
          X_star * Sigma_star.toMatrix‖ ≤
        (L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ ∧
      feasibilityResidual W b X_star ≤ (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ :=
  approxKKT_bounds_of_mapClusterPt_isDASSPSequence hseq hasp
    (constraintAffineSet_nonempty_of_hasBlanketAssumption hblanket) hcl

/-- Full global convergence theorem directly under `HasBlanketAssumption` and
`HasDASSPAssumptions`. -/
theorem main_convergence_thm_of_hasBlanketAssumption
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ)
    (hblanket : HasBlanketAssumption p f W b) :
    (∃ (X_star : Matrix (Fin n) (Fin p) ℝ) (Y_star : Matrix.SymmFrobenius (Fin n))
      (Λ_star : Matrix.SymmFrobenius (Fin n)),
      MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k))) ∧
    (∀ (X_star : Matrix (Fin n) (Fin p) ℝ) (Y_star Λ_star : Matrix.SymmFrobenius (Fin n)),
      MapClusterPt (X_star, Y_star, Λ_star) atTop (fun k ↦ (X k, Y k, Λ k)) →
        X_star ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
        Y_star ∈ constraintAffineSet W b ∧
        ∃ (Sigma_star : Matrix.SymmFrobenius (Fin p)) (μ_star : Fin m → ℝ),
          ‖(effectiveHamiltonian f W X_star μ_star).toMatrix * X_star -
              X_star * Sigma_star.toMatrix‖ ≤
            (L * Real.sqrt ((p : ℝ) * ((n : ℝ) - (p : ℝ))) / (τ * β)) * ‖Λ_star‖ * δ ∧
          feasibilityResidual W b X_star ≤ (1 / (τ * β)) * ‖Λ_star‖ * maxConstraintNorm W * δ) :=
  main_convergence_thm hseq hasp (constraintAffineSet_nonempty_of_hasBlanketAssumption hblanket)

end ConvergenceTheorems

end MainConvergence

/-! ### 2. Concrete Charge-Transfer Convergence Example -/

section ConvergenceWitness

/-- Concrete charge-transfer example (`n = 3, p = 1, m = 1`) simultaneously satisfying
`IsDASSPSequence`, `HasBlanketAssumption 1 f W b`, `HasDASSPAssumptions` (with eigengap `≥ 1/2`),
and nonzero `Λ_star ≠ 0` and `Y_star ≠ symmProjector X₀`. -/
theorem dassp_convergence_witness_fin3_fin1 :
    let W₀ := fragmentPopulationMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) {0}
    let W : Fin 1 → Matrix.SymmFrobenius (Fin 3) := fun _ ↦ W₀
    let b : Fin 1 → ℝ := fun _ ↦ 1 / 9
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(1 / 3 : ℝ), 2 / 3, 2 / 3] i
    let v : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(0 : ℝ), 1, -1] i
    let Z : Matrix.SymmFrobenius (Fin 3) := Matrix.SymmFrobenius.ofIsSymm (v * vᵀ)
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])
    let α : ℝ := 1 / 20
    let δ : ℝ := 1 / 2
    let c : ℝ := 4
    let β : ℝ := 10
    let η : ℝ := 1 / 10
    let τ : ℝ := 1 / 200
    let L : ℝ := 1
    let γ : ℝ := 1 / 2
    let Y_star : Matrix.SymmFrobenius (Fin 3) := symmProjector X₀ + α • Z
    let Λ_star : Matrix.SymmFrobenius (Fin 3) := (τ * β / δ) • (α • Z)
    let f : Matrix.SymmFrobenius (Fin 3) → ℝ := fun Y ↦
      (1 / 2 : ℝ) * ‖Y - Y_star + W₀ - (β + (1 - δ) * (τ * β / δ)) • (α • Z)‖ ^ 2
    IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_star Λ_star
        (fun _ ↦ X₀) (fun _ ↦ Y_star) (fun _ ↦ Λ_star) ∧
      HasBlanketAssumption 1 f W b ∧
      HasDASSPAssumptions (p := 1) f β τ δ η L γ c (fun _ ↦ Y_star) (fun _ ↦ Λ_star) ∧
      Λ_star ≠ 0 ∧ Y_star ≠ symmProjector X₀ := by
  intro W₀ W b X₀ v Z α δ c β η τ L γ Y_star Λ_star f
  have hW₀ : W₀.toMatrix = Matrix.diagonal ![(1 : ℝ), 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₀, Matrix.one_apply]
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [X₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hX₀_feas : X₀ ∈ cdftFeasibleSet W b := by
    refine ⟨hX₀, fun j ↦ ?_⟩; fin_cases j
    change (X₀ᵀ * W₀.toMatrix * X₀).trace = 1 / 9
    rw [hW₀]; simp [X₀, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hblanket : HasBlanketAssumption 1 f W b := by
    refine ⟨⟨X₀, hX₀_feas⟩, fun X _ hX ↦ ?_⟩
    rw [isRiemannianLICQAt_iff, Fintype.linearIndependent_iff]; intro coef hcoef
    have h0_ne : Matrix.orthonormalComplProjMat X * W₀.toMatrix * X ≠ 0 := by
      intro hperp
      have hmul : W₀.toMatrix * X = X * (Xᵀ * W₀.toMatrix * X) := by
        rw [Matrix.orthonormalComplProjMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
          Matrix.mul_assoc X Xᵀ W₀.toMatrix, Matrix.mul_assoc X (Xᵀ * W₀.toMatrix) X] at hperp
        exact sub_eq_zero.mp hperp
      have h11 : (Xᵀ * W₀.toMatrix * X) 0 0 = 1 / 9 := by
        have htr : (Xᵀ * W₀.toMatrix * X).trace = 1 / 9 := hX.2 0
        simpa [Matrix.trace, Fin.sum_univ_one] using htr
      have hx_col : ∀ i : Fin 3, (W₀.toMatrix * X) i 0 = (1 / 9 : ℝ) * X i 0 := fun i ↦ by
        have hi := congr_fun (congr_fun hmul i) 0
        change (W₀.toMatrix * X) i 0 = ∑ k : Fin 1, X i k * (Xᵀ * W₀.toMatrix * X) k 0 at hi
        rw [Fin.sum_univ_one, h11, mul_comm] at hi; exact hi
      have hx1 : X 1 0 = 0 := by
        have := hx_col 1; simp [Matrix.mul_apply, hW₀, Fin.sum_univ_three] at this; linarith
      have hx2 : X 2 0 = 0 := by
        have := hx_col 2; simp [Matrix.mul_apply, hW₀, Fin.sum_univ_three] at this; linarith
      have hxt : (Xᵀ * X) 0 0 = 1 := by
        simpa [Matrix.one_apply] using
          congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hX.1) 0) 0
      have hx0 : X 0 0 ^ 2 = 1 / 9 := by
        simpa [Matrix.mul_apply, hW₀, Fin.sum_univ_three, hx1, hx2, sq] using h11
      have hsum1 : X 0 0 ^ 2 + X 1 0 ^ 2 + X 2 0 ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hxt
      rw [hx1, hx2] at hsum1; linarith
    have hcoef0 : coef 0 • (Matrix.orthonormalComplProjMat X * W₀.toMatrix * X) = 0 := by
      simpa [Fin.sum_univ_one, W] using hcoef
    intro j; fin_cases j; exact (smul_eq_zero.mp hcoef0).resolve_right h0_ne
  have hZ_norm : ‖Z‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp ?_
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    simp only [Z, Matrix.SymmFrobenius.toMatrix_ofIsSymm, v, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_one]; norm_num
  have hZ_tan : Z ∈ constraintTangentSubspace W := by
    rw [mem_constraintTangentSubspace_iff]; intro j; fin_cases j
    change (W₀.toMatrix * Z.toMatrix).trace = 0
    rw [hW₀]; simp only [Z, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_one]; norm_num [v]
  have hY_star_mem : Y_star ∈ constraintAffineSet W b := by
    rw [show Y_star = symmProjector X₀ + α • Z from rfl,
      add_mem_constraintAffineSet_iff W b ((mem_constraintAffineSet_iff_inner W b).mpr
        ((isCDFTFeasible_iff_inner W b X₀).mp hX₀_feas).2)]
    exact (constraintTangentSubspace W).smul_mem α hZ_tan
  have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; norm_num at hZ_norm
  have hY_star_ne : Y_star ≠ symmProjector X₀ := fun h0 ↦
    hZ_ne ((by simpa [Y_star] using sub_eq_zero.mpr h0 : α = 0 ∨ Z = 0).resolve_left
      (by norm_num [α]))
  have hΛ_star_ne : Λ_star ≠ 0 := fun h0 ↦ hZ_ne ((smul_eq_zero.mp
    ((smul_eq_zero.mp h0).resolve_left (by norm_num [τ, β, δ]))).resolve_left (by norm_num [α]))
  let S : Matrix.SymmFrobenius (Fin 3) := Y_star - W₀ + (β + (1 - δ) * (τ * β / δ)) • (α • Z)
  have hf_eq : f = fun Y ↦ ‖Y - S‖ ^ 2 / 2 := funext fun Y ↦ by
    dsimp [f, S]; rw [show Y - Y_star + W₀ - (β + (1 - δ) * (τ * β / δ)) • (α • Z) = Y - S by
      dsimp [S]; abel]; ring
  have hfderiv : ∀ Y, HasFDerivAt f (innerSL ℝ (Y - S)) Y := fun Y ↦ by
    have h1 := TauCeti.hasLipschitzGrad_half_norm_sq (E := Matrix.SymmFrobenius (Fin 3))
    have ht : HasFDerivAt (fun U : Matrix.SymmFrobenius (Fin 3) ↦ U - S)
        (ContinuousLinearMap.id ℝ _) Y := (hasFDerivAt_id Y).sub_const S
    rw [hf_eq]; exact (h1.hasFDerivAt (Y - S)).comp Y ht
  have hgrad_f : ∀ Y, gradient f Y = Y - S := fun Y ↦ by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv Y using 1; ext D; simp
  have hLip : TauCeti.HasLipschitzGrad L f (gradient f) :=
    TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num [L], fun Y ↦ by rw [hgrad_f]; exact hfderiv Y,
      fun Y₁ Y₂ ↦ by simp only [hgrad_f, show L = 1 from rfl, one_mul]
                     rw [show (Y₁ - S) - (Y₂ - S) = Y₁ - Y₂ by abel]⟩
  have hgap : γ ≤ eigengap 1 (spectralTargetMatrix β δ Y_star Λ_star) := by
    have hge := eigengap_spectralTargetMatrix_ge (n := 3) (p := 1) one_pos (by norm_num) hX₀ β δ
      Y_star Λ_star
    have hdiff :
        spectralTargetMatrix β δ Y_star Λ_star - symmProjector X₀ = (201 / 4000 : ℝ) • Z := by
      rw [spectralTargetMatrix_apply]; dsimp [Y_star, Λ_star, α, δ, β, τ]; module
    have hnorm : ‖spectralTargetMatrix β δ Y_star Λ_star - symmProjector X₀‖ = 201 / 2000 := by
      rw [hdiff, norm_smul, hZ_norm, Real.norm_of_nonneg (by norm_num)]; norm_num
    rw [hnorm] at hge
    change 1 / 2 ≤ eigengap 1 (spectralTargetMatrix β δ Y_star Λ_star)
    linarith
  have hasp : HasDASSPAssumptions (p := 1) f β τ δ η L γ c (fun _ ↦ Y_star) (fun _ ↦ Λ_star) := by
    refine ⟨by norm_num [δ], by norm_num [δ], by norm_num [δ, c], by norm_num [L], hLip,
      by norm_num [γ], fun _ ↦ hgap, by norm_num [L, β], by norm_num [η], by norm_num [η, β, L],
      by norm_num [τ], ?_⟩
    dsimp [τ, δ, c, η, β, L, γ]; norm_num
  have hX_max :
      Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ Y_star Λ_star).toMatrix X₀ := by
    rw [Matrix.isRayleighStiefelMax_iff]; refine ⟨hX₀, fun U hU ↦ ?_⟩
    have hA : (spectralTargetMatrix β δ Y_star Λ_star).toMatrix =
        X₀ * X₀ᵀ + (201 / 4000 : ℝ) • (v * vᵀ) := by
      rw [spectralTargetMatrix_apply]; dsimp [Y_star, Λ_star, Z, α, δ, β, τ]
      simp only [map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        toMatrix_symmProjector, smul_smul]
      rw [add_assoc, ← add_smul]; norm_num
    have hquad_tr : ∀ (M w : Matrix (Fin 3) (Fin 1) ℝ),
        (Mᵀ * (w * wᵀ) * M).trace = (∑ i : Fin 3, M i 0 * w i 0) ^ 2 := fun M w ↦ by
      have heq : Mᵀ * (w * wᵀ) * M = (Mᵀ * w) * (Mᵀ * w)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [heq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one, Fin.sum_univ_three]
      ring
    have hU_sq : U 0 0 ^ 2 + U 1 0 ^ 2 + U 2 0 ^ 2 = 1 := by
      have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h
    have htr_U : (Uᵀ * (spectralTargetMatrix β δ Y_star Λ_star).toMatrix * U).trace =
        (1 / 3 * U 0 0 + 2 / 3 * U 1 0 + 2 / 3 * U 2 0) ^ 2 +
          (201 / 4000 : ℝ) * (U 1 0 - U 2 0) ^ 2 := by
      rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, hquad_tr, hquad_tr, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [X₀, v]; ring
    have htr_X₀ : (X₀ᵀ * (spectralTargetMatrix β δ Y_star Λ_star).toMatrix * X₀).trace = 1 := by
      rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, hquad_tr, hquad_tr, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [X₀, v]; norm_num
    have hparseval : (1 / 3 * U 0 0 + 2 / 3 * U 1 0 + 2 / 3 * U 2 0) ^ 2 +
        (1 / 2 : ℝ) * (U 1 0 - U 2 0) ^ 2 +
        (1 / 18 : ℝ) * (-4 * U 0 0 + U 1 0 + U 2 0) ^ 2 =
        U 0 0 ^ 2 + U 1 0 ^ 2 + U 2 0 ^ 2 := by ring
    change (Uᵀ * (spectralTargetMatrix β δ Y_star Λ_star).toMatrix * U).trace ≤
      (X₀ᵀ * (spectralTargetMatrix β δ Y_star Λ_star).toMatrix * X₀).trace
    rw [htr_U, htr_X₀]
    nlinarith [sq_nonneg (U 1 0 - U 2 0), sq_nonneg (-4 * U 0 0 + U 1 0 + U 2 0)]
  have hy_step : yStep f W β δ η X₀ Y_star Λ_star = Y_star := by
    have hgrad_y : augLagrangianGradY f β δ X₀ Y_star Λ_star = W₀ := by
      refine sub_eq_zero.mp ?_
      rw [augLagrangianGradY_apply, hgrad_f Y_star]; dsimp [S, Y_star, Λ_star]; module
    have hG_zero : projectedGrad f W β δ X₀ Y_star Λ_star = 0 := by
      rw [projectedGrad_apply, hgrad_y, projConstraintTangent_def]
      exact Submodule.eq_starProjection_of_mem_orthogonal (K := constraintTangentSubspace W)
        (u := W₀) (zero_mem _) (by
          rw [sub_zero, orthogonal_constraintTangentSubspace_eq]
          exact Submodule.subset_span ⟨0, rfl⟩)
    rw [yStep_apply, hG_zero, smul_zero, sub_zero]
  have hdual_step : dualStep τ β δ X₀ Y_star Λ_star = Λ_star := by
    rw [dualStep_apply, alignmentResidual_apply]; dsimp [Y_star, Λ_star, α, δ, β, τ]
    rw [add_sub_cancel_left]; simp only [smul_smul]; rw [← add_smul]; congr 1; norm_num
  have hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_star Λ_star
      (fun _ ↦ X₀) (fun _ ↦ Y_star) (fun _ ↦ Λ_star) :=
    ⟨hX₀, (projConstraintAffine_eq_self_of_mem W b hY_star_mem).symm, rfl,
      fun _ ↦ hX_max, fun _ ↦ hy_step.symm, fun _ ↦ hdual_step.symm⟩
  exact ⟨hseq, hblanket, hasp, hΛ_star_ne, hY_star_ne⟩

end ConvergenceWitness

end Papers.arxiv_2608_05682
