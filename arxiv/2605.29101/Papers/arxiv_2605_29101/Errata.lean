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

/-!
# Relaxed vs. Shared-Coefficient Projection: Counterexample and Amended Theorems

Formalizes a compiling counterexample and sharp amended theorems comparing relaxed per-sample
output-space projection and shared-coefficient merging for Theorem 4.1 (Equation (9)) of Evans,
Etheridge, Roberts, and Tanner (*Model Merging by Output-Space Projection*, `arXiv:2605.29101v1`,
`general_basis.tex`, lines 31–40). See `README.md` (`## Formalization Notes`) for detailed
correspondence notes.

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.erratum_projection_shared_coeff_counterexample`: explicit
  compiling counterexample on a non-degenerate single-layer network ($M = 1$, $K = 1$, $c = 2$,
  $n = 2$, distinct inputs $x_0 \neq x_1$, nonzero base weight $W_0 \neq 0$, nonzero residual
  $\delta_0^{(0)} \neq 0$, and subspace $\mathcal{S} = \mathrm{span}\{e_0\}$ matching the exact
  output range of the parameterization) showing
  $$\sum_{j=0}^1 \|b_j\|^2 - \mathrm{tr}(S P_{\mathcal{S}}) = 0 < \frac{1}{5} \le
    \sum_{j=0}^1 \|h_{\mathrm{merge}}(x_j; \mathbf{d}) - y_j\|^2$$
  for every shared coefficient vector $\mathbf{d}$ (both under diagonal masking and under general
  1-D basis masking along $q_0 = e_0$).
- `Papers.arxiv_2605_29101.ModelMerging.erratum_projection_repaired_relaxed` &
  `Papers.arxiv_2605_29101.ModelMerging.erratum_projection_repaired_shared`: sharp repaired theorems
  for relaxed per-sample projection (`IsLeast`) and the shared-coefficient lower bound with exact
  attainment characterization.

## Source correspondence

- `general_basis.tex`, lines 31–40 (Section 4, Theorem 4.1, Equation (9)).
- `proofs.tex`, lines 10–39 (Appendix B.1).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2605_29101.ModelMerging

/-- **Compiling Counterexample to Literal Shared-Coefficient Reading of Theorem 4.1**:
Consider a non-degenerate single-layer network (`M = 1`, `K = 1`, `dims = fun _ ↦ 2`) with base
weight `W 0 = 1` (`≠ 0`), fine-tuned residual `δ 0 = 1` (`≠ 0`), calibration inputs
`x 0 = (1, 0)ᵀ` and `x 1 = (2, 0)ᵀ` (`x 0 ≠ x 1`), targets `y 0 = (0, 0)ᵀ` and `y 1 = (-1, 0)ᵀ`,
and output subspace `S_sub = span {e_0}` (which coincides with the exact set of output corrections
producible by the parameterization). Then:
1. All standing assumptions (`W 0 ≠ 0`, `δ 0 ≠ 0`, `x 0 ≠ x 1`, and every induced output correction
   lies in `S_sub`) hold;
2. The trace formula `∑ j, ‖b_j‖² - tr(S * P_{S_sub})` equals `0`;
3. For every shared coefficient vector `d` (under diagonal masking or general-basis masking along
   `q_0 = e_0`), the shared-coefficient loss is at least `1 / 5 > 0`. -/
theorem erratum_projection_shared_coeff_counterexample :
    let dims : ℕ → ℕ := fun _ ↦ 2
    let W : ∀ ℓ : Fin 1, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ := fun _ ↦ 1
    let δ : Fin 1 → Matrix (Fin (dims 1)) (Fin (dims 0)) ℝ := fun _ ↦ 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (2 : ℝ)]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![0, EuclideanSpace.single 0 (-1 : ℝ)]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ baseEval W (x j) - y j
    let S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    W ⟨0, Nat.zero_lt_one⟩ ≠ 0 ∧
      δ 0 ≠ 0 ∧
      x 0 ≠ x 1 ∧
      (∀ d : EuclideanSpace ℝ (Fin 1 × Fin 2), ∀ j : Fin 2,
        diagMergedEval W ⟨0, Nat.zero_lt_one⟩ δ d (x j) - baseEval W (x j) ∈ S_sub) ∧
      (∑ j : Fin 2, ‖b j‖ ^ 2) -
        (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace = 0 ∧
      (∀ d : EuclideanSpace ℝ (Fin 1 × Fin 2),
        (1 / 5 : ℝ) ≤ ∑ j : Fin 2, ‖diagMergedEval W ⟨0, Nat.zero_lt_one⟩ δ d (x j) - y j‖ ^ 2) ∧
      (∀ d : EuclideanSpace ℝ (Fin 1 × Fin 1),
        (1 / 5 : ℝ) ≤ ∑ j : Fin 2,
          ‖generalBasisMergedEval W ⟨0, Nat.zero_lt_one⟩
            (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) δ d (x j) - y j‖ ^ 2) := by
  intro dims W δ x y b S_sub
  let N : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hW : W N ≠ 0 := one_ne_zero
  have hδ : δ 0 ≠ 0 := one_ne_zero
  have hx : x 0 ≠ x 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [x] at h0
  have hbase0 : baseEval W (x 0) = EuclideanSpace.single 0 (1 : ℝ) := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [baseEval_def, networkMatrix_def, W, x, Matrix.toEuclideanLin]
  have hbase1 : baseEval W (x 1) = EuclideanSpace.single 0 (2 : ℝ) := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [baseEval_def, networkMatrix_def, W, x, Matrix.toEuclideanLin]
  have hb0 : b 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    simp [b, hbase0, y]
  have hb1 : b 1 = EuclideanSpace.single 0 (3 : ℝ) := by
    apply WithLp.ofLp_injective 2
    ext i
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hbase1
    fin_cases i <;> simp [b, y] at h1 ⊢ <;> linarith
  have hb0_mem : b 0 ∈ S_sub := by
    rw [hb0]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hb1_mem : b 1 ∈ S_sub := by
    have heq : b 1 = (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext i
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hb1
      fin_cases i <;> simp at h1 ⊢ <;> linarith
    rw [heq]
    exact S_sub.smul_mem 3 (Submodule.subset_span (Set.mem_singleton _))
  have hL : upperComp W N = 1 := by
    rw [upperComp_def]
    simp [N]
  have hZ : lowerComp W N = 1 := by
    rw [lowerComp_def]
    simp [N]
  have hin_sub : ∀ d : EuclideanSpace ℝ (Fin 1 × Fin 2), ∀ j : Fin 2,
      diagMergedEval W N δ d (x j) - baseEval W (x j) ∈ S_sub := by
    intro d j
    have hdiff : diagMergedEval W N δ d (x j) - baseEval W (x j) =
        ((x j).ofLp 0 * d.ofLp (0, 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [diagMergedEval_def, perturbedEval_eq_baseEval_add, add_sub_cancel_left, hL, hZ]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · simp [diagMaskResidual_def, δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
        ring
      · fin_cases j <;>
          simp [diagMaskResidual_def, δ, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hdiff]
    exact S_sub.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
  have htrace0 : (∑ j : Fin 2, ‖b j‖ ^ 2) -
      (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace = 0 := by
    rw [← relaxedProjectionLoss_eq_sum_norm_sq_sub_trace, relaxedProjectionLoss_def,
      Fin.sum_univ_two, S_sub.starProjection_eq_self_iff.mpr hb0_mem,
      S_sub.starProjection_eq_self_iff.mpr hb1_mem, sub_self, sub_self]
    simp
  have hdiag_lb : ∀ d : EuclideanSpace ℝ (Fin 1 × Fin 2),
      (1 / 5 : ℝ) ≤ ∑ j : Fin 2, ‖diagMergedEval W N δ d (x j) - y j‖ ^ 2 := by
    intro d
    set c0 := d.ofLp (0, 0)
    have h0 : ‖diagMergedEval W N δ d (x 0) - y 0‖ ^ 2 = (1 + c0) ^ 2 := by
      have hvec : diagMergedEval W N δ d (x 0) - y 0 =
          EuclideanSpace.single (0 : Fin 2) (1 + c0) := by
        rw [diagMergedEval_def, perturbedEval_eq_baseEval_add, hbase0, hL, hZ]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [diagMaskResidual_def, δ, y, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, c0]
        · simp [diagMaskResidual_def, δ, y, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : ‖diagMergedEval W N δ d (x 1) - y 1‖ ^ 2 = (3 + 2 * c0) ^ 2 := by
      have hvec : diagMergedEval W N δ d (x 1) - y 1 =
          EuclideanSpace.single (0 : Fin 2) (3 + 2 * c0) := by
        rw [diagMergedEval_def, perturbedEval_eq_baseEval_add, hbase1, hL, hZ]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [diagMaskResidual_def, δ, y, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, c0]
          ring
        · simp [diagMaskResidual_def, δ, y, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_two, h0, h1]
    nlinarith [sq_nonneg (5 * c0 + 7)]
  have hgen_lb : ∀ d : EuclideanSpace ℝ (Fin 1 × Fin 1),
      (1 / 5 : ℝ) ≤ ∑ j : Fin 2,
        ‖generalBasisMergedEval W N
          (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) δ d (x j) - y j‖ ^ 2 := by
    intro d
    set c0 := d.ofLp (0, 0)
    have h0 : ‖generalBasisMergedEval W N
        (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) δ d (x 0) - y 0‖ ^ 2 =
        (1 + c0) ^ 2 := by
      have hvec : generalBasisMergedEval W N
          (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) δ d (x 0) - y 0 =
          EuclideanSpace.single (0 : Fin 2) (1 + c0) := by
        rw [generalBasisMergedEval_def, perturbedEval_eq_baseEval_add, hbase0, hL, hZ]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          simp [generalBasisResidual_def, δ, y, x, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.vecMulVec_apply, c0]
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : ‖generalBasisMergedEval W N
        (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) δ d (x 1) - y 1‖ ^ 2 =
        (3 + 2 * c0) ^ 2 := by
      have hvec : generalBasisMergedEval W N
          (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) δ d (x 1) - y 1 =
          EuclideanSpace.single (0 : Fin 2) (3 + 2 * c0) := by
        rw [generalBasisMergedEval_def, perturbedEval_eq_baseEval_add, hbase1, hL, hZ]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [generalBasisResidual_def, δ, y, x, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.vecMulVec_apply, c0]
          ring
        · simp [generalBasisResidual_def, δ, y, x, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.vecMulVec_apply]
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_two, h0, h1]
    nlinarith [sq_nonneg (5 * c0 + 7)]
  exact ⟨hW, hδ, hx, hin_sub, htrace0, hdiag_lb, hgen_lb⟩

/-- **Repaired Theorem 4.1, Part 1 (Relaxed Projection)**:
`∑ j, ‖b_j‖² - tr(S * P_S)` is the exact global minimum of `∑ j, ‖b_j + u_j‖²` over independent
per-sample corrections `u : Fin n → S_sub`. -/
theorem erratum_projection_repaired_relaxed {n c : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    IsLeast
      {val : ℝ | ∃ u : Fin n → EuclideanSpace ℝ (Fin c),
        (∀ j, u j ∈ S_sub) ∧ val = ∑ j : Fin n, ‖b j + u j‖ ^ 2}
      ((∑ j : Fin n, ‖b j‖ ^ 2) - (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace) := by
  rw [← relaxedProjectionLoss_eq_sum_norm_sq_sub_trace]
  exact isLeast_relaxedProjectionLoss b S_sub

/-- **Repaired Theorem 4.1, Part 2 (Shared-Coefficient Lower Bound & Attainment)**:
For any shared coefficient vector `d` whose induced corrections `(A j) d` lie in `S_sub`,
`∑ j, ‖b_j‖² - tr(S * P_S) ≤ diagLoss A b d`, with equality iff `(A j) d = -P_S b_j`
simultaneously for all `j`. -/
theorem erratum_projection_repaired_shared {K n c : ℕ}
    (A : Fin n → Matrix (Fin c) (Fin K) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (d : EuclideanSpace ℝ (Fin K))
    (hd : ∀ j, (A j).toEuclideanLin d ∈ S_sub) :
    ((∑ j : Fin n, ‖b j‖ ^ 2) - (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace ≤
        diagLoss A b d) ∧
      ((∑ j : Fin n, ‖b j‖ ^ 2) - (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace =
        diagLoss A b d ↔ ∀ j, (A j).toEuclideanLin d = -S_sub.starProjection (b j)) := by
  rw [← relaxedProjectionLoss_eq_sum_norm_sq_sub_trace]
  exact ⟨relaxedProjectionLoss_le_diagLoss A b S_sub d hd,
    eq_comm.trans (diagLoss_eq_relaxedProjectionLoss_iff A b S_sub d hd)⟩

end Papers.arxiv_2605_29101.ModelMerging
