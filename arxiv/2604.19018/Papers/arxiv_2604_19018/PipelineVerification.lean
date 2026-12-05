module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_19018.JacobianAlignment
public import Papers.arxiv_2604_19018.LyapunovStability

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End Intended-Domain Pipeline Verification (`arXiv:2604.19018v1`)

End-to-end joint intended-domain verification of the full A-LQR + LFS mathematical pipeline on a
genuinely coupled, non-diagonal, nonlinear 2-layer pre-norm `transformerBlock` system over
`EuclideanSpace ℝ (Fin 2)`:

1. **Non-axis-aligned contrastive datasets & Linear Feature Setpoint (Theorem 4.1 / A.1)**:
   distinct positive and negative prompt activations yield contrastive vector $e = (3, 4)$,
   magnitude $\mu = 5$, unit feature direction $v = (3/5, 4/5)$, setpoint $\beta^* = \lambda\mu =
   5/2$, and unique minimum-norm perturbation $\alpha v$ (`unique_min_norm_perturbation`).
2. **Non-diagonal, coupled, nonlinear pre-norm `transformerBlock` dynamics**:
   a pre-norm block with off-diagonal attention coupling `!![0, 1/2; 0, 0]` and quadratic coupled
   MLP `(1/2 * x₀ * x₁) • e₁` yields non-diagonal Jacobian $A_0 = \begin{pmatrix} 1 & 1/2 \\ 0 & 1
   \end{pmatrix}$ via `hasFDerivAt_transformerBlock` and genuinely nonzero Taylor remainder
   `layerRemainder` satisfying global quadratic bounds with $L = 1$ in both Euclidean norm and the
   non-identity Lyapunov $P$-norm ($P = \mathrm{diag}(1, 2)$).
3. **2-layer Riccati synthesis & global LTV LQR optimality**:
   explicit computation of `alqrRiccatiMatrix` ($S_2 = I$, $S_1 = \frac{1}{2} A_0^\top A_0 + I$) and
   non-diagonal feedback gains `alqrRiccatiGain` ($K_1, K_0$), plus `alqrLtvTrackingCost_le`.
4. **Non-identity Stein contractivity & Lyapunov $P$-norm Theorem 4.2 / Corollary 4.3**:
   with $P = \mathrm{diag}(1, 2) \neq I$, both closed-loop matrices $A_k - K_k$ satisfy Stein's
   equation $P - A_{\mathrm{cl},k}^\top P A_{\mathrm{cl},k} = Q_{\mathrm{stein},k} \succ 0$, proving
   `IsSchurStable`, strict $P$-contraction `lyapunovOpNorm < 1` and
   `lyapunovOpNorm_steinSeries_lt_one_of_isSchurStable`, Theorem 4.2 in Euclidean and Lyapunov
   $P$-norms, Corollary 4.3 with active nonzero `controlResidual`, and Figure 3's
   `normalizedLyapunovTrackingError_le`.
5. **Subspace similarity, `Dist-n` diversity, and all-token `A-LQR+` reduction**:
   explicit `subspaceSimilarityFromFactors = 3/5 ∈ (0, 1)`, `subspaceSimilarity ∈ [0, 1]`,
   `distNGramScore 2 [0, 1, 0, 1, 0] = 1/2 ∈ (0, 1)`, and causal
   `lastTokenEmbedding_alqrPlusRollout`.

## Main declarations

- `Papers.arxiv_2604_19018.witnessPosData`, `Papers.arxiv_2604_19018.witnessNegData`,
  `Papers.arxiv_2604_19018.witnessBlock`, `Papers.arxiv_2604_19018.witnessZBar`,
  `Papers.arxiv_2604_19018.witnessP`, `Papers.arxiv_2604_19018.witnessPosDefP`,
  `Papers.arxiv_2604_19018.witness_lfs_min_perturbation`,
  `Papers.arxiv_2604_19018.witness_block_nonlinear_and_riccati`,
  `Papers.arxiv_2604_19018.witness_stein_lyapunov_tracking`,
  `Papers.arxiv_2604_19018.witness_similarity_diversity_and_alqr_plus`,
  `Papers.arxiv_2604_19018.intended_domain_alqr_pipeline_verified`.

## Source correspondence

- Integrates Sections 3, 4.1–4.3, 5.1–5.2, 8, and Appendices A and E of
  `arxiv_version.tex`.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2604_19018

/-! ### 1. Non-axis-aligned datasets, nonlinear block, and Riccati matrices -/

section WitnessComponents

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma vec2_zero (a b : ℝ) : (vec2 a b) 0 = a := rfl

private lemma vec2_one (a b : ℝ) : (vec2 a b) 1 = b := rfl

/-- Representative positive prompt activation pair $\{(5, 3), (3, 5)\} \subset \mathbb{R}^2$
with empirical mean $(4, 4)$. -/
noncomputable def witnessPosData : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![5, 3], WithLp.toLp 2 ![3, 5]]

theorem witnessPosData_def :
    witnessPosData = ![WithLp.toLp 2 ![5, 3], WithLp.toLp 2 ![3, 5]] := by rfl

/-- Contrastive negative prompt activation pair $\{(2, 0), (0, 0)\} \subset \mathbb{R}^2$ with
empirical mean $(1, 0)$. -/
noncomputable def witnessNegData : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 0]]

theorem witnessNegData_def :
    witnessNegData = ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 0]] := by rfl

private noncomputable def witnessE : EuclideanSpace ℝ (Fin 2) :=
  datasetContrastiveVector Finset.univ witnessPosData Finset.univ witnessNegData

private lemma witnessE_eq : witnessE = vec2 3 4 := by
  rw [witnessE, datasetContrastiveVector_def, datasetMeanActivation_def, datasetMeanActivation_def]
  ext i
  fin_cases i <;>
    · simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
        PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, witnessPosData,
        witnessNegData, Matrix.cons_val_zero, Matrix.cons_val_one, vec2]
      norm_num

private lemma witnessE_ne_zero : witnessE ≠ 0 := by
  intro h
  have h0 : witnessE 0 = 0 := by simp [h]
  rw [witnessE_eq, vec2_zero] at h0
  norm_num at h0

private lemma norm_witnessE : ‖witnessE‖ = 5 := by
  rw [witnessE_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
  norm_num
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma witnessV_eq : unitFeatureVector witnessE = vec2 (3 / 5) (4 / 5) := by
  rw [unitFeatureVector_def, norm_witnessE, witnessE_eq]
  ext i
  fin_cases i <;>
    · simp only [PiLp.smul_apply, smul_eq_mul, vec2]
      norm_num

private noncomputable def witnessAttnMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, (1 / 2 : ℝ); 0, 0]

private noncomputable def witnessA0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (1 / 2 : ℝ); 0, 1]

private noncomputable def witnessMlp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) 1

/-- Coupled, non-diagonal, nonlinear pre-norm transformer block on `EuclideanSpace ℝ (Fin 2)`:
`attn` introduces off-diagonal coupling `!![0, 1/2; 0, 0]` and `mlp` introduces the quadratic
interaction `(1/2) * x₀ * x₁ • e₁`. -/
noncomputable def witnessBlock (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  transformerBlock id
    (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (!![0, (1 / 2 : ℝ); 0, 0]) x)
    (fun x ↦ ((1 / 2 : ℝ) * x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) 1) z

theorem witnessBlock_def (z : EuclideanSpace ℝ (Fin 2)) :
    witnessBlock z =
      transformerBlock id
        (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (!![0, (1 / 2 : ℝ); 0, 0]) x)
        (fun x ↦ ((1 / 2 : ℝ) * x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) 1) z := by rfl

private lemma witnessBlock_eq_internal (z : EuclideanSpace ℝ (Fin 2)) :
    witnessBlock z =
      transformerBlock id (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix x)
        witnessMlp z := rfl

private lemma witnessAttn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix x = vec2 ((1 / 2 : ℝ) * x 1) 0 := by
  ext i
  change (witnessAttnMatrix *ᵥ x.ofLp) i = (vec2 ((1 / 2 : ℝ) * x 1) 0).ofLp i
  rw [Matrix.mulVec_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> simp [witnessAttnMatrix, vec2]
  ring

private lemma witnessBlock_eval (z : EuclideanSpace ℝ (Fin 2)) :
    witnessBlock z =
      vec2 (z 0 + (1 / 2 : ℝ) * z 1) (z 1 + (1 / 2 : ℝ) * (z 0 + (1 / 2 : ℝ) * z 1) * z 1) := by
  rw [witnessBlock_eq_internal, transformerBlock_def, attnResidual_def, id_eq, witnessAttn_apply]
  ext i
  fin_cases i <;>
    simp [witnessMlp, EuclideanSpace.single, vec2]

private lemma witnessBlock_zero : witnessBlock 0 = 0 := by
  rw [witnessBlock_eval]
  ext i
  fin_cases i <;> simp [vec2]

private lemma contDiff_witnessBlock : ContDiff ℝ 2 witnessBlock := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have heq : witnessBlock = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (π₀ z + (1 / 2 : ℝ) * π₁ z) • e₀ +
        (π₁ z + (1 / 2 : ℝ) * (π₀ z + (1 / 2 : ℝ) * π₁ z) * π₁ z) • e₁ := by
    ext z i
    rw [witnessBlock_eval]
    fin_cases i <;> simp [π₀, π₁, e₀, e₁, vec2]
  rw [heq]
  have hlin : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ π₀ z + (1 / 2 : ℝ) * π₁ z) :=
    π₀.contDiff.add (contDiff_const.mul π₁.contDiff)
  exact (hlin.smul contDiff_const).add
    ((π₁.contDiff.add ((contDiff_const.mul hlin).mul π₁.contDiff)).smul contDiff_const)

private lemma hasFDerivAt_witnessMlp_zero :
    HasFDerivAt witnessMlp (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hprod0 :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * π₀ x * π₁ x)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have hprod :=
      ((π₀.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).const_smul (1 / 2 : ℝ)).mul
        (π₁.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2))))
    have hfun : (1 / 2 : ℝ) • ⇑π₀ * ⇑π₁ =
        fun x ↦ (1 / 2 : ℝ) * π₀ x * π₁ x := by
      ext x
      simp
    rw [hfun] at hprod
    simpa [π₀, π₁] using hprod
  have hsmul : HasFDerivAt witnessMlp
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight e₁) 0 :=
    hprod0.smul_const e₁
  simpa using hsmul

private lemma hasFDerivAt_witnessBlock_zero :
    HasFDerivAt witnessBlock (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA0) 0 := by
  have hres0 : attnResidual id (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix) 0 = 0 := by
    rw [attnResidual_def, id_eq, map_zero, add_zero]
  have hmlp0 :
      HasFDerivAt witnessMlp (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (id (attnResidual id (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix) 0)) := by
    rw [id_eq, hres0]
    exact hasFDerivAt_witnessMlp_zero
  have hraw := hasFDerivAt_transformerBlock
    (norm := id) (attn := fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix x)
    (mlp := witnessMlp) (z := 0) (hasFDerivAt_id 0)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix).hasFDerivAt
    (hasFDerivAt_id _) hmlp0
  have hdriv :
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) +
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
            (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix).comp
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA0 := by
    ext x i
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, ContinuousLinearMap.id_apply, add_zero]
    change (x + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessAttnMatrix x).ofLp i =
      (witnessA0 *ᵥ x.ofLp) i
    rw [PiLp.add_apply, witnessAttn_apply, Matrix.mulVec_eq_sum, Fin.sum_univ_two]
    fin_cases i
    · simp [vec2, witnessA0]
      ring
    · simp [vec2, witnessA0]
  exact hdriv ▸ hraw

/-- Nominal 2-layer state sequence $\bar{z}_0 = \bar{z}_1 = 0$, $\bar{z}_2 = (3/2, 2)$ satisfying
$\varepsilon_0 = 0$, $\varepsilon_1 = \bar{z}_2 \neq 0$, and $v^\top \bar{z}_2 = \beta^* = 5/2$. -/
noncomputable def witnessZBar (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k = 2 then WithLp.toLp 2 ![3 / 2, 2] else 0

theorem witnessZBar_def (k : ℕ) :
    witnessZBar k = if k = 2 then WithLp.toLp 2 ![3 / 2, 2] else 0 := by rfl

private lemma witnessZBar_zero : witnessZBar 0 = 0 := by simp [witnessZBar_def]

private lemma witnessZBar_one : witnessZBar 1 = 0 := by simp [witnessZBar_def]

private lemma witnessZBar_two : witnessZBar 2 = vec2 (3 / 2) 2 := by simp [witnessZBar_def, vec2]

private lemma linearizedLayerMatrix_witness_zero :
    linearizedLayerMatrix (fun _ ↦ witnessBlock) witnessZBar 0 = witnessA0 := by
  rw [linearizedLayerMatrix_def, witnessZBar_zero, hasFDerivAt_witnessBlock_zero.fderiv]
  apply Matrix.toEuclideanLin.symm_apply_eq.mpr
  ext z i
  simp [Matrix.toEuclideanCLM_apply]

private lemma linearizedLayerMatrix_witness_one :
    linearizedLayerMatrix (fun _ ↦ witnessBlock) witnessZBar 1 = witnessA0 := by
  rw [linearizedLayerMatrix_def, witnessZBar_one, hasFDerivAt_witnessBlock_zero.fderiv]
  apply Matrix.toEuclideanLin.symm_apply_eq.mpr
  ext z i
  simp [Matrix.toEuclideanCLM_apply]

private lemma layerRemainder_witnessBlock_zero (δz : EuclideanSpace ℝ (Fin 2)) :
    layerRemainder witnessBlock 0 δz =
      vec2 0 ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1) := by
  rw [layerRemainder_eq_of_hasFDerivAt hasFDerivAt_witnessBlock_zero, zero_add,
    witnessBlock_zero, sub_zero]
  ext i
  change (witnessBlock δz).ofLp i - (witnessA0 *ᵥ δz.ofLp) i =
    (vec2 0 ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1)).ofLp i
  rw [witnessBlock_eval, Matrix.mulVec_eq_sum, Fin.sum_univ_two]
  fin_cases i
  · simp [vec2, witnessA0]
    ring
  · simp [vec2, witnessA0]

private lemma norm_layerRemainder_witnessBlock_le (δz : EuclideanSpace ℝ (Fin 2)) :
    ‖layerRemainder witnessBlock 0 δz‖ ≤ (1 / 2 : ℝ) * ‖δz‖ ^ 2 := by
  rw [layerRemainder_witnessBlock_zero]
  have hr :
      ‖vec2 0 ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1)‖ ^ 2 =
        ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, vec2]
  have hδ : ‖δz‖ ^ 2 = δz 0 ^ 2 + δz 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hsq :
      ‖vec2 0 ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖δz‖ ^ 2) ^ 2 := by
    rw [hr, hδ]
    nlinarith [sq_nonneg (δz 0 - (1 / 2 : ℝ) * δz 1),
      sq_nonneg (δz 0 + (1 / 2 : ℝ) * δz 1), sq_nonneg (δz 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).mp hsq

/-- Non-identity positive-definite Lyapunov metric $P = \mathrm{diag}(1, 2) \neq I$ used to prove
Schur stability and Lyapunov $P$-norm tracking contractivity of the coupled 2-layer system. -/
noncomputable def witnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

theorem witnessP_def : witnessP = Matrix.diagonal ![1, 2] := by rfl

private lemma posDef_fin2_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : M.IsHermitian)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ ?_⟩
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hsym.eq 0) 1
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  rw [hquad]
  have hmul :
      M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by
    ring
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1]
    nlinarith [sq_pos_of_ne_zero hx0]
  · have hx1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
    have hpos : 0 < M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
      rw [hmul]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet hx1_sq)
    nlinarith

/-- Positive-definiteness proof for `witnessP = Matrix.diagonal ![1, 2]`. -/
theorem witnessPosDefP : witnessP.PosDef :=
  Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)

private lemma witnessP_ne_one : witnessP ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [witnessP] at h11

private lemma lyapunovNorm_witnessP_sq (x : EuclideanSpace ℝ (Fin 2)) :
    lyapunovNorm witnessP x ^ 2 = x 0 ^ 2 + 2 * x 1 ^ 2 := by
  rw [lyapunovNorm_sq_of_posSemidef witnessPosDefP.posSemidef,
    ← Matrix.toEuclideanCLM_apply witnessP, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessP, Matrix.diagonal_apply]
  norm_num
  ring

private lemma lyapunovNorm_layerRemainder_witnessBlock_le (δz : EuclideanSpace ℝ (Fin 2)) :
    lyapunovNorm witnessP (layerRemainder witnessBlock 0 δz) ≤
      (1 / 2 : ℝ) * lyapunovNorm witnessP δz ^ 2 := by
  rw [layerRemainder_witnessBlock_zero]
  have hr :
      lyapunovNorm witnessP (vec2 0 ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1)) ^ 2 =
        2 * ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1) ^ 2 := by
    rw [lyapunovNorm_witnessP_sq]
    simp [vec2]
  have hsq :
      lyapunovNorm witnessP (vec2 0 ((1 / 2 : ℝ) * (δz 0 + (1 / 2 : ℝ) * δz 1) * δz 1)) ^ 2 ≤
        ((1 / 2 : ℝ) * lyapunovNorm witnessP δz ^ 2) ^ 2 := by
    rw [hr, lyapunovNorm_witnessP_sq]
    nlinarith [sq_nonneg (δz 0 - δz 1), sq_nonneg (δz 0 + δz 1),
      sq_nonneg (δz 0 ^ 2 + 2 * δz 1 ^ 2), sq_nonneg (δz 1)]
  exact (sq_le_sq₀ (lyapunovNorm_nonneg _ _)
    (mul_nonneg (by norm_num) (sq_nonneg _))).mp hsq

private noncomputable def witnessS1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 2 : ℝ), 1 / 4; 1 / 4, 13 / 8]

private noncomputable def witnessGamma0Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 52 : ℝ) • !![(21 : ℝ), -2; -2, 20]

private noncomputable def witnessK1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2]

private noncomputable def witnessK0Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 104 : ℝ) • !![(62 : ℝ), 35; 4, 66]

private noncomputable def witnessAcl1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2]

private noncomputable def witnessAcl0Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 104 : ℝ) • !![(42 : ℝ), 17; -4, 38]

private lemma witnessGamma1_eq :
    ltvGamma (linearizedLayerMatrix (fun _ ↦ witnessBlock) witnessZBar) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 1) 2 1 =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [ltvGamma_def, ltvRiccatiMatrix_self, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.one_apply]
      norm_num

private lemma witnessK1_eq :
    alqrRiccatiGain (fun _ ↦ witnessBlock) witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 1 =
      witnessK1Mat := by
  rw [alqrRiccatiGain_def, ltvGain_def, witnessGamma1_eq, ltvRiccatiMatrix_self,
    Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, linearizedLayerMatrix_witness_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
        witnessA0, witnessK1Mat]
      norm_num

private lemma witnessS1_eq :
    alqrRiccatiMatrix (fun _ ↦ witnessBlock) witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 1 =
      witnessS1Mat := by
  rw [alqrRiccatiMatrix_def, ltvRiccatiMatrix_eq_paper_riccati _ _ _ _ (by norm_num : 1 < 2),
    ltvRiccatiMatrix_self, witnessGamma1_eq, linearizedLayerMatrix_witness_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply, witnessA0,
        witnessS1Mat]
      norm_num

private lemma witnessGamma0_eq :
    ltvGamma (linearizedLayerMatrix (fun _ ↦ witnessBlock) witnessZBar) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 1) 2 0 =
      witnessGamma0Mat := by
  rw [ltvGamma_def, ← alqrRiccatiMatrix_def, witnessS1_eq, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.one_apply, witnessS1Mat, witnessGamma0Mat]
      norm_num

private lemma witnessK0_eq :
    alqrRiccatiGain (fun _ ↦ witnessBlock) witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 0 =
      witnessK0Mat := by
  rw [alqrRiccatiGain_def, ltvGain_def, witnessGamma0_eq, ← alqrRiccatiMatrix_def, witnessS1_eq,
    Matrix.transpose_one, Matrix.one_mul, linearizedLayerMatrix_witness_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        witnessGamma0Mat, witnessS1Mat, witnessA0, witnessK0Mat]
      norm_num

private lemma witnessAcl1_eq :
    alqrClosedLoopMatrix
        (linearizedLayerMatrix (fun _ ↦ witnessBlock) witnessZBar 1)
        (alqrRiccatiGain (fun _ ↦ witnessBlock) witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 1) =
      witnessAcl1Mat := by
  rw [alqrClosedLoopMatrix_def, linearizedLayerMatrix_witness_one, witnessK1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.sub_apply, witnessA0, witnessK1Mat, witnessAcl1Mat]
      norm_num

private lemma witnessAcl0_eq :
    alqrClosedLoopMatrix
        (linearizedLayerMatrix (fun _ ↦ witnessBlock) witnessZBar 0)
        (alqrRiccatiGain (fun _ ↦ witnessBlock) witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 0) =
      witnessAcl0Mat := by
  rw [alqrClosedLoopMatrix_def, linearizedLayerMatrix_witness_zero, witnessK0_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, witnessA0, witnessK0Mat,
        witnessAcl0Mat]
      norm_num

private lemma posDef_stein_witnessAcl1 :
    (Matrix.steinLinearMap witnessAcl1Mat witnessP).PosDef := by
  refine posDef_fin2_of_pos ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.steinLinearMap_apply,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        witnessP, Matrix.diagonal_apply, witnessAcl1Mat] <;>
      norm_num
  · simp only [Matrix.steinLinearMap_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, witnessP, Matrix.diagonal_apply, witnessAcl1Mat]
    norm_num
  · simp only [Matrix.steinLinearMap_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, witnessP, Matrix.diagonal_apply, witnessAcl1Mat]
    norm_num

private lemma posDef_stein_witnessAcl0 :
    (Matrix.steinLinearMap witnessAcl0Mat witnessP).PosDef := by
  refine posDef_fin2_of_pos ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.steinLinearMap_apply,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, witnessP, Matrix.diagonal_apply, witnessAcl0Mat] <;>
      norm_num
  · simp only [Matrix.steinLinearMap_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, witnessP,
      Matrix.diagonal_apply, witnessAcl0Mat]
    norm_num
  · simp only [Matrix.steinLinearMap_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, witnessP,
      Matrix.diagonal_apply, witnessAcl0Mat]
    norm_num

end WitnessComponents

/-! ### 2. Modular end-to-end verification theorems -/

section VerificationTheorems

/-- **Part 1 (Contrastive dataset & Theorem 4.1 / A.1 uniqueness)**: non-axis-aligned datasets
yield contrastive vector $e = (3, 4)$, magnitude $\mu = 5$, unit feature direction $v = (3/5,
4/5)$, LFS setpoint $\beta^* = 5/2$, and unique minimum-norm perturbation $\alpha v$ for $z_0 =
(1, 1)$. -/
theorem witness_lfs_min_perturbation :
    let e := datasetContrastiveVector Finset.univ witnessPosData Finset.univ witnessNegData
    let v := unitFeatureVector e
    let βStar := lfsSetpointFromVec (1 / 2) e
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    witnessPosData 0 ≠ witnessPosData 1 ∧
      witnessNegData 0 ≠ witnessNegData 1 ∧
      e ≠ 0 ∧
      featureMagnitude e = 5 ∧
      ‖v‖ = 1 ∧
      βStar = 5 / 2 ∧
      featureDeviation v βStar z₀ ≠ 0 ∧
      featureStrength v (targetActivation v βStar z₀) = βStar ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        (x ∈ feasiblePerturbations v βStar z₀ ∧
            ∀ y ∈ feasiblePerturbations v βStar z₀, ‖x‖ ≤ ‖y‖) ↔
          x = minPerturbation v βStar z₀ := by
  intro e v βStar z₀
  have hpos : witnessPosData 0 ≠ witnessPosData 1 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [witnessPosData] at h0
  have hneg : witnessNegData 0 ≠ witnessNegData 1 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [witnessNegData] at h0
  have he_eq : e = witnessE := rfl
  have he : e ≠ 0 := he_eq ▸ witnessE_ne_zero
  have hnorm : featureMagnitude e = 5 := by
    rw [featureMagnitude_def, he_eq]
    exact norm_witnessE
  have hv : ‖v‖ = 1 := norm_unitFeatureVector he
  have hβ : βStar = 5 / 2 := by
    change lfsSetpointFromVec (1 / 2) witnessE = 5 / 2
    rw [lfsSetpointFromVec_def, norm_witnessE]
    norm_num
  have hdev : featureDeviation v βStar z₀ ≠ 0 := by
    rw [featureDeviation_def]
    change (lfsSetpointFromVec (1 / 2) witnessE) - ⟪unitFeatureVector witnessE, z₀⟫ ≠ 0
    rw [lfsSetpointFromVec_def, norm_witnessE, witnessV_eq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_two, vec2, z₀]
    norm_num
  refine ⟨hpos, hneg, he, hnorm, hv, hβ, hdev, featureStrength_targetActivation hv βStar z₀,
    fun x ↦ unique_min_norm_perturbation hv βStar z₀ x⟩

/-- **Part 2 (Coupled nonlinear transformer block, Riccati synthesis, and LTV LQR optimality)**:
`witnessBlock` is $C^2$ with non-diagonal Jacobian $A_0 = \begin{pmatrix} 1 & 1/2 \\ 0 & 1
\end{pmatrix}$, nonzero nonlinear Taylor remainder on $(1, 1)$, explicit non-diagonal Riccati
matrices $S_1, K_1, K_0$, and globally optimal LTV controllers both in tracking coordinates
(`alqrLtvTrackingCost_le`) and directly in deviation coordinates along nonlinear `witnessZBar`
(`alqrLtvDeviationCost_le`). -/
theorem witness_block_nonlinear_and_riccati :
    let ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessBlock
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∀ k, ContDiff ℝ 2 (ϕ k)) ∧
      linearizedLayerMatrix ϕ witnessZBar 0 = !![1, (1 / 2 : ℝ); 0, 1] ∧
      linearizedLayerMatrix ϕ witnessZBar 0 0 1 ≠ 0 ∧
      layerRemainder (ϕ 0) (witnessZBar 0) (z₀ - witnessZBar 0) ≠ 0 ∧
      alqrRiccatiMatrix ϕ witnessZBar Q R 2 1 = !![(3 / 2 : ℝ), 1 / 4; 1 / 4, 13 / 8] ∧
      alqrRiccatiGain ϕ witnessZBar Q R 2 1 = !![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2] ∧
      alqrRiccatiGain ϕ witnessZBar Q R 2 0 = (1 / 104 : ℝ) • !![(62 : ℝ), 35; 4, 66] ∧
      (∀ u : ℕ → Fin 2 → ℝ,
        ltvTrackingCost (linearizedLayerMatrix ϕ (fun _ ↦ 0)) (fun _ ↦ 1) Q R
            (fun _ ↦ 0) (fun _ ↦ 0) 1 2 z₀.ofLp
            (ltvTrackingControl (linearizedLayerMatrix ϕ (fun _ ↦ 0)) (fun _ ↦ 1) Q R
              (fun _ ↦ 0) (fun _ ↦ 0) 1 2 z₀.ofLp) ≤
          ltvTrackingCost (linearizedLayerMatrix ϕ (fun _ ↦ 0)) (fun _ ↦ 1) Q R
            (fun _ ↦ 0) (fun _ ↦ 0) 1 2 z₀.ofLp u) ∧
      ∀ δu : ℕ → Fin 2 → ℝ,
        ltvLqrCost (linearizedLayerMatrix ϕ witnessZBar) (fun _ ↦ 1) Q R 1 2 z₀.ofLp
            (ltvOptimalControl (linearizedLayerMatrix ϕ witnessZBar) (fun _ ↦ 1) Q R 1 2
              z₀.ofLp) ≤
          ltvLqrCost (linearizedLayerMatrix ϕ witnessZBar) (fun _ ↦ 1) Q R 1 2 z₀.ofLp δu := by
  intro ϕ Q R z₀
  have hA01 : linearizedLayerMatrix ϕ witnessZBar 0 0 1 ≠ 0 := by
    rw [linearizedLayerMatrix_witness_zero]
    simp only [witnessA0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hrem0 : layerRemainder (ϕ 0) (witnessZBar 0) (z₀ - witnessZBar 0) ≠ 0 := by
    rw [witnessZBar_zero, sub_zero]
    change layerRemainder witnessBlock 0 z₀ ≠ 0
    rw [layerRemainder_witnessBlock_zero]
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp only [vec2, z₀, PiLp.zero_apply] at h1
    norm_num at h1
  refine ⟨fun _ ↦ contDiff_witnessBlock, linearizedLayerMatrix_witness_zero, hA01, hrem0,
    witnessS1_eq, witnessK1_eq, witnessK0_eq, fun u ↦ ?_, fun δu ↦ ?_⟩
  · exact alqrLtvTrackingCost_le ϕ (fun _ ↦ 0) (Q := Q) (R := R) (T := 2) (by norm_num)
      (fun _ _ _ ↦ Matrix.PosSemidef.one) (fun _ _ _ ↦ Matrix.PosDef.one)
      (fun _ _ _ ↦ by simp [Matrix.mulVec_zero]) z₀ u
  · exact alqrLtvDeviationCost_le ϕ witnessZBar (Q := Q) (R := R) (T := 2) (by norm_num)
      (fun _ _ _ ↦ Matrix.PosSemidef.one) (fun _ _ _ ↦ Matrix.PosDef.one) z₀ δu

/-- **Part 3 (Non-identity Stein stability, Lyapunov $P$-contraction, Theorem 4.2, Corollary 4.3,
and Figure 3)**: with $P = \mathrm{diag}(1, 2) \neq I$, both $A_k - K_k$ are Schur stable and strict
$P$-contractions, the Stein series contracts, and Euclidean/Lyapunov Theorem 4.2,
Corollary 4.3 (with nonzero `controlResidual 1`), and Figure 3's normalized bound hold jointly. -/
theorem witness_stein_lyapunov_tracking :
    let e := datasetContrastiveVector Finset.univ witnessPosData Finset.univ witnessNegData
    let v := unitFeatureVector e
    let βStar := lfsSetpointFromVec (1 / 2) e
    let ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessBlock
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let K : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (alqrRiccatiGain ϕ witnessZBar Q R 2 k)
    let Ahat := fun k ↦ closedLoopOperator (fderiv ℝ (ϕ k) (witnessZBar k)) (K k)
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let δz := stateDeviation ϕ witnessZBar K z₀
    let acts : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ![z₀, WithLp.toLp 2 ![3 / 2, 2]]
    let normFactor := fun k ↦ meanActivationLyapunovNorm Finset.univ witnessP (acts k)
    let samples : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
    let Lhat := fun s : Fin 2 ↦
      lyapunovEmpiricalQuadraticConst witnessP (layerRemainder witnessBlock 0 (samples s))
        (samples s)
    let Acl0 := alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar 0)
      (alqrRiccatiGain ϕ witnessZBar Q R 2 0)
    witnessP ≠ 1 ∧
      (∀ k < 2, (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
        (alqrRiccatiGain ϕ witnessZBar Q R 2 k)).IsSchurStable) ∧
      (∀ k < 2, lyapunovOpNorm witnessP witnessPosDefP
        (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
          (alqrRiccatiGain ϕ witnessZBar Q R 2 k)) < 1) ∧
      lyapunovClmNorm witnessP witnessPosDefP (closedLoopTransition Ahat 2 0) < 1 ∧
      (∃ hS : Acl0.IsSchurStable,
        lyapunovOpNorm (steinLyapunovMatrix Acl0 1)
          (posDef_steinLyapunovMatrix hS Matrix.PosDef.one) Acl0 < 1) ∧
      controlResidual ϕ witnessZBar 1 ≠ 0 ∧
      featureStrength v (witnessZBar 2) = βStar ∧
      maxEmpiricalQuadraticConst Finset.univ Lhat ≤ 1 ∧
      0 < normFactor 2 ∧
      ‖δz 2‖ ≤ trackingErrorBound ϕ witnessZBar K (fun _ ↦ 1) z₀ 2 ∧
      lyapunovNorm witnessP (δz 2) ≤
        lyapunovTrackingErrorBound witnessP witnessPosDefP ϕ witnessZBar K (fun _ ↦ 1) z₀ 2 ∧
      |featureTrackingError v βStar (closedLoopTrackingRollout ϕ witnessZBar K z₀ 2)| ≤
        |featureTransitionFunctional v Ahat 2 0 (δz 0)| +
          ∑ i ∈ Finset.range 2,
            ‖featureTransitionFunctional v Ahat 2 (i + 1)‖ *
              (‖controlResidual ϕ witnessZBar i‖ + (1 : ℝ) / 2 * ‖δz i‖ ^ 2) ∧
      normalizedLyapunovTrackingError witnessP ϕ witnessZBar K z₀ normFactor 2 ≤
        normalizedLyapunovTrackingErrorBound witnessP witnessPosDefP ϕ witnessZBar K
          (fun _ ↦ 1) z₀ normFactor 2 := by
  intro e v βStar ϕ Q R K Ahat z₀ δz acts normFactor samples Lhat Acl0
  have hSchur0 : witnessAcl0Mat.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨witnessP, Matrix.steinLinearMap witnessAcl0Mat witnessP, witnessPosDefP,
        posDef_stein_witnessAcl0, rfl⟩
  have hSchur1 : witnessAcl1Mat.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨witnessP, Matrix.steinLinearMap witnessAcl1Mat witnessP, witnessPosDefP,
        posDef_stein_witnessAcl1, rfl⟩
  have hSchur_all : ∀ k < 2,
      (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
        (alqrRiccatiGain ϕ witnessZBar Q R 2 k)).IsSchurStable := by
    intro k hk
    interval_cases k
    · rwa [witnessAcl0_eq]
    · rwa [witnessAcl1_eq]
  have hcontr0 : lyapunovOpNorm witnessP witnessPosDefP witnessAcl0Mat < 1 :=
    (lyapunovOpNorm_lt_one_of_steinLinearMap_eq witnessPosDefP posDef_stein_witnessAcl0 rfl).1
  have hcontr1 : lyapunovOpNorm witnessP witnessPosDefP witnessAcl1Mat < 1 :=
    (lyapunovOpNorm_lt_one_of_steinLinearMap_eq witnessPosDefP posDef_stein_witnessAcl1 rfl).1
  have hcontr_all : ∀ k < 2,
      lyapunovOpNorm witnessP witnessPosDefP
        (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
          (alqrRiccatiGain ϕ witnessZBar Q R 2 k)) < 1 := by
    intro k hk
    interval_cases k
    · rwa [witnessAcl0_eq]
    · rwa [witnessAcl1_eq]
  have hAhat_eq : ∀ k < 2,
      lyapunovClmNorm witnessP witnessPosDefP (Ahat k) =
        lyapunovOpNorm witnessP witnessPosDefP
          (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
            (alqrRiccatiGain ϕ witnessZBar Q R 2 k)) := by
    intro k hk
    have hzk : witnessZBar k = 0 := by interval_cases k <;> simp [witnessZBar_def]
    have hfk : fderiv ℝ (ϕ k) (witnessZBar k) = Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA0 := by
      change fderiv ℝ witnessBlock (witnessZBar k) = _
      rw [hzk]
      exact hasFDerivAt_witnessBlock_zero.fderiv
    have hAk : linearizedLayerMatrix ϕ witnessZBar k = witnessA0 := by
      interval_cases k
      · exact linearizedLayerMatrix_witness_zero
      · exact linearizedLayerMatrix_witness_one
    have hsub : Ahat k =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
            (alqrRiccatiGain ϕ witnessZBar Q R 2 k)) := by
      rw [show Ahat k = closedLoopOperator (fderiv ℝ (ϕ k) (witnessZBar k)) (K k) from rfl,
        closedLoopOperator_def, hfk, alqrClosedLoopMatrix_def, hAk]
      ext x i
      simp [K, Matrix.toEuclideanCLM_apply]
    rw [hsub, lyapunovClmNorm_toEuclideanCLM]
  have hΦ20_lt :
      lyapunovClmNorm witnessP witnessPosDefP (closedLoopTransition Ahat 2 0) < 1 := by
    have hcomp : closedLoopTransition Ahat 2 0 = (Ahat 1).comp (Ahat 0) := by
      rw [closedLoopTransition_succ_of_le Ahat (by norm_num : 0 ≤ 1),
        closedLoopTransition_succ_self Ahat 0]
    rw [hcomp]
    have hle := lyapunovClmNorm_comp_le witnessP witnessPosDefP (Ahat 1) (Ahat 0)
    have h1lt : lyapunovClmNorm witnessP witnessPosDefP (Ahat 1) < 1 := by
      rw [hAhat_eq 1 (by norm_num)]
      exact hcontr_all 1 (by norm_num)
    have h0lt : lyapunovClmNorm witnessP witnessPosDefP (Ahat 0) < 1 := by
      rw [hAhat_eq 0 (by norm_num)]
      exact hcontr_all 0 (by norm_num)
    have h0nn : 0 ≤ lyapunovClmNorm witnessP witnessPosDefP (Ahat 0) :=
      lyapunovClmNorm_nonneg _ _ _
    have h1nn : 0 ≤ lyapunovClmNorm witnessP witnessPosDefP (Ahat 1) :=
      lyapunovClmNorm_nonneg _ _ _
    have hprod : lyapunovClmNorm witnessP witnessPosDefP (Ahat 1) *
        lyapunovClmNorm witnessP witnessPosDefP (Ahat 0) < 1 := by
      nlinarith
    exact hle.trans_lt hprod
  have hstein_series : ∃ hS : Acl0.IsSchurStable,
      lyapunovOpNorm (steinLyapunovMatrix Acl0 1)
        (posDef_steinLyapunovMatrix hS Matrix.PosDef.one) Acl0 < 1 := by
    have hAcl0_eq : Acl0 = witnessAcl0Mat := witnessAcl0_eq
    refine ⟨hSchur_all 0 (by norm_num), ?_⟩
    simp_rw [hAcl0_eq]
    exact (lyapunovOpNorm_steinSeries_lt_one_of_isSchurStable hSchur0 Matrix.PosDef.one).1
  have hres1_ne : controlResidual ϕ witnessZBar 1 ≠ 0 := by
    rw [controlResidual_def, witnessZBar_two, witnessZBar_one]
    change vec2 (3 / 2) 2 - witnessBlock 0 ≠ 0
    rw [witnessBlock_zero, sub_zero]
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [vec2] at h0
  have hnom2 : featureStrength v (witnessZBar 2) = βStar := by
    rw [featureStrength_def, witnessZBar_two]
    change ⟪unitFeatureVector witnessE, vec2 (3 / 2) 2⟫ = lfsSetpointFromVec (1 / 2) witnessE
    rw [witnessV_eq, lfsSetpointFromVec_def, norm_witnessE,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_two, vec2]
    norm_num
  have hLhat : maxEmpiricalQuadraticConst Finset.univ Lhat ≤ 1 := by
    rw [maxEmpiricalQuadraticConst_def]
    split_ifs with hne
    · refine (Finset.sup'_le_iff hne Lhat).mpr fun s _ ↦ ?_
      have hnz : samples s ≠ 0 := by
        fin_cases s <;> intro h
        · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
          simp [samples] at h0
        · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
          simp [samples] at h1
      have hpos : 0 < lyapunovNorm witnessP (samples s) ^ 2 :=
        sq_pos_of_ne_zero (fun h ↦ hnz ((lyapunovNorm_eq_zero_iff_of_posDef witnessPosDefP).mp h))
      have hLdef : Lhat s =
          2 * lyapunovNorm witnessP (layerRemainder witnessBlock 0 (samples s)) /
            lyapunovNorm witnessP (samples s) ^ 2 :=
        lyapunovEmpiricalQuadraticConst_def witnessP _ (samples s)
      rw [hLdef, div_le_one hpos]
      linarith [lyapunovNorm_layerRemainder_witnessBlock_le (samples s)]
    · norm_num
  have hnf2 : 0 < normFactor 2 := by
    have hz0 : acts 2 (0 : Fin 2) ≠ 0 := by
      intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [acts, z₀] at h0
    exact meanActivationLyapunovNorm_pos witnessPosDefP (acts 2) (Finset.mem_univ 0) hz0
  have hrem_euclid : ∀ i < 2,
      ‖layerRemainder (ϕ i) (witnessZBar i) (δz i)‖ ≤ (1 : ℝ) / 2 * ‖δz i‖ ^ 2 := by
    intro i hi
    have hzi : witnessZBar i = 0 := by interval_cases i <;> simp [witnessZBar_def]
    change ‖layerRemainder witnessBlock (witnessZBar i) (δz i)‖ ≤ _
    rw [hzi]
    exact norm_layerRemainder_witnessBlock_le (δz i)
  have hrem_lyap : ∀ i < 2,
      lyapunovNorm witnessP (layerRemainder (ϕ i) (witnessZBar i) (δz i)) ≤
        (1 : ℝ) / 2 * lyapunovNorm witnessP (δz i) ^ 2 := by
    intro i hi
    have hzi : witnessZBar i = 0 := by interval_cases i <;> simp [witnessZBar_def]
    change lyapunovNorm witnessP (layerRemainder witnessBlock (witnessZBar i) (δz i)) ≤ _
    rw [hzi]
    exact lyapunovNorm_layerRemainder_witnessBlock_le (δz i)
  exact ⟨witnessP_ne_one, hSchur_all, hcontr_all, hΦ20_lt, hstein_series, hres1_ne, hnom2,
    hLhat, hnf2,
    norm_stateDeviation_le_trackingErrorBound ϕ witnessZBar K (fun _ ↦ 1) z₀ hrem_euclid,
    lyapunovNorm_stateDeviation_le_trackingErrorBound witnessP witnessPosDefP ϕ witnessZBar K
      (fun _ ↦ 1) z₀ hrem_lyap,
    abs_featureTrackingError_le_quadratic_bound ϕ witnessZBar K (fun _ ↦ 1) z₀ hnom2 hrem_euclid,
    normalizedLyapunovTrackingError_le witnessP witnessPosDefP ϕ witnessZBar K (fun _ ↦ 1) z₀
      normFactor hnf2 hrem_lyap⟩

section
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_one_fin1 :
    ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_one,
    Matrix.one_mul, one_pow]
  simp [Matrix.trace]

end

/-- **Part 4 (Subspace similarity, `Dist-n` diversity, and all-token `A-LQR+` reduction)**:
non-trivial `subspaceSimilarityFromFactors = 3/5 ∈ (0, 1)`, `subspaceSimilarity ∈ [0, 1]`,
`distNGramScore 2 [0, 1, 0, 1, 0] = 1/2 ∈ (0, 1)`, and causal `lastTokenEmbedding_alqrPlusRollout`
on distinct multi-token states. -/
theorem witness_similarity_diversity_and_alqr_plus :
    let e := datasetContrastiveVector Finset.univ witnessPosData Finset.univ witnessNegData
    let UW : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let UX : Matrix (Fin 2) (Fin 1) ℝ := !![(3 / 5 : ℝ); 4 / 5]
    let ΦPlus : ℕ → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ Z p ↦ witnessBlock (Z p)
    let ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessBlock
    let K_lin : ℕ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Matrix.toEuclideanLin
        (alqrRiccatiGain ϕ witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 k)
    let v_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ unitFeatureVector e
    let β_seq : ℕ → ℝ := fun _ ↦ lfsSetpointFromVec (1 / 2) e
    let Z₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
    let A0 := linearizedLayerMatrix ϕ witnessZBar 0
    let Acl0 := alqrClosedLoopMatrix A0
      (alqrRiccatiGain ϕ witnessZBar (fun _ ↦ 1) (fun _ ↦ 1) 2 0)
    subspaceSimilarityFromFactors UW 1 UX 1 = 3 / 5 ∧
      subspaceSimilarityFromFactors UW 1 UX 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      subspaceSimilarity A0 Acl0 2 le_rfl ∈ Set.Icc (0 : ℝ) 1 ∧
      distNGramScore 2 ([0, 1, 0, 1, 0] : List (Fin 2)) = 1 / 2 ∧
      distNGramScore 2 ([0, 1, 0, 1, 0] : List (Fin 2)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      Z₀ 0 ≠ Z₀ 1 ∧
      lastTokenEmbedding (alqrPlusRollout ΦPlus K_lin v_seq β_seq Z₀ 2) =
        steeredRollout ϕ (fun j z ↦ alqrControl (K_lin j) (v_seq j) (β_seq j) z)
          (lastTokenEmbedding Z₀) 2 := by
  intro e UW UX ΦPlus ϕ K_lin v_seq β_seq Z₀ A0 Acl0
  have hcouple :
      subspaceCouplingMatrix UW (1 : Matrix (Fin 1) (Fin 1) ℝ) UX 1 =
        (3 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [subspaceCouplingMatrix_def, Matrix.mul_one, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, UW, UX]
    norm_num
  have hnuc1 : Matrix.nuclearNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [Matrix.nuclearNorm_of_posSemidef Matrix.PosSemidef.one]
    simp [Matrix.trace]
  have hsim : subspaceSimilarityFromFactors UW 1 UX 1 = 3 / 5 := by
    rw [subspaceSimilarityFromFactors_def, hcouple, Matrix.nuclearNorm_smul, hnuc1,
      frobenius_norm_one_fin1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    norm_num
  have hdist : distNGramScore 2 ([0, 1, 0, 1, 0] : List (Fin 2)) = 1 / 2 := by
    rw [distNGramScore_def]
    have hng : ngrams 2 ([0, 1, 0, 1, 0] : List (Fin 2)) =
        [[0, 1], [1, 0], [0, 1], [1, 0]] := by
      rw [ngrams_def]
      decide
    rw [hng]
    have hdedup : ([[0, 1], [1, 0], [0, 1], [1, 0]] : List (List (Fin 2))).dedup.length = 2 := by
      decide
    have hlen : ([[0, 1], [1, 0], [0, 1], [1, 0]] : List (List (Fin 2))).length = 4 := rfl
    rw [hdedup, hlen]
    norm_num
  have hZ0 : Z₀ 0 ≠ Z₀ 1 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [Z₀] at h0
  refine ⟨hsim, ?_, subspaceSimilarity_mem_Icc A0 Acl0 2 le_rfl, hdist, ?_, hZ0, ?_⟩
  · rw [hsim]
    constructor <;> norm_num
  · rw [hdist]
    constructor <;> norm_num
  · exact lastTokenEmbedding_alqrPlusRollout ΦPlus ϕ
      (fun _ Z ↦ by rw [lastTokenEmbedding_def, lastTokenEmbedding_def])
      K_lin v_seq β_seq Z₀ 2

/-- **Unified intended-domain non-vacuity and pipeline verification**: joins all components of
`arXiv:2604.19018v1`—LFS Theorem 4.1 uniqueness, coupled non-diagonal $C^2$ `transformerBlock`
Jacobians and nonzero quadratic Taylor remainders, 2-layer Riccati synthesis and LTV tracking
optimality, non-identity Stein Lyapunov $P$-contraction, Theorem 4.2, Corollary 4.3, Figure 3's
normalized empirical bound, top-$m$ SVD subspace similarity, `Dist-n` diversity, and all-token
`A-LQR+` causal rollout reduction—on a single concrete 2-layer `EuclideanSpace ℝ (Fin 2)` model. -/
theorem intended_domain_alqr_pipeline_verified :
    (let e := datasetContrastiveVector Finset.univ witnessPosData Finset.univ witnessNegData
     let v := unitFeatureVector e
     let βStar := lfsSetpointFromVec (1 / 2) e
     let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
     e ≠ 0 ∧ ‖v‖ = 1 ∧ βStar = 5 / 2 ∧ featureDeviation v βStar z₀ ≠ 0 ∧
       ∀ x : EuclideanSpace ℝ (Fin 2),
         (x ∈ feasiblePerturbations v βStar z₀ ∧
             ∀ y ∈ feasiblePerturbations v βStar z₀, ‖x‖ ≤ ‖y‖) ↔
           x = minPerturbation v βStar z₀) ∧
      (let ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessBlock
       let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
       let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
       let K : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
         fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (alqrRiccatiGain ϕ witnessZBar Q R 2 k)
       let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
       linearizedLayerMatrix ϕ witnessZBar 0 0 1 ≠ 0 ∧
         layerRemainder (ϕ 0) (witnessZBar 0) (z₀ - witnessZBar 0) ≠ 0 ∧
         witnessP ≠ 1 ∧
         (∀ k < 2, lyapunovOpNorm witnessP witnessPosDefP
           (alqrClosedLoopMatrix (linearizedLayerMatrix ϕ witnessZBar k)
             (alqrRiccatiGain ϕ witnessZBar Q R 2 k)) < 1) ∧
         controlResidual ϕ witnessZBar 1 ≠ 0 ∧
         lyapunovNorm witnessP (stateDeviation ϕ witnessZBar K z₀ 2) ≤
           lyapunovTrackingErrorBound witnessP witnessPosDefP ϕ witnessZBar K
             (fun _ ↦ 1) z₀ 2) ∧
      subspaceSimilarityFromFactors !![1; 0] 1 !![(3 / 5 : ℝ); 4 / 5] 1 = 3 / 5 ∧
      distNGramScore 2 ([0, 1, 0, 1, 0] : List (Fin 2)) = 1 / 2 := by
  obtain ⟨_, _, he, _, hv, hβ, hdev, _, huniq⟩ := witness_lfs_min_perturbation
  obtain ⟨_, _, hA01, hrem0, _, _, _, _, _⟩ := witness_block_nonlinear_and_riccati
  obtain ⟨hPne, _, hcontr, _, _, hres1, _, _, _, _, hlyap, _, _⟩ := witness_stein_lyapunov_tracking
  obtain ⟨hsim, _, _, hdist, _, _, _⟩ := witness_similarity_diversity_and_alqr_plus
  exact ⟨⟨he, hv, hβ, hdev, huniq⟩, ⟨hA01, hrem0, hPne, hcontr, hres1, hlyap⟩, hsim, hdist⟩

end VerificationTheorems

end Papers.arxiv_2604_19018
