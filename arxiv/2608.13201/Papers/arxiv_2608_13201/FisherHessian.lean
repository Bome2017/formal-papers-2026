module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.SinkhornJacobian
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Population Cross-Entropy Fisher Hessian and Curvature Lower Bound (Section 7)

Second-order Hessian bilinear form, coordinate Hessian matrix, row-wise vanishing of the
second derivative of `paramCondOp`, exact Fisher Hessian identity at `θStar`, global optimality
and first-order stationarity, and spectral curvature lower bound (`μ`) for `arXiv:2608.13201v1`
under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2608_13201

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace MatrixOrder Matrix.Norms.Elementwise

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {L F K : ℕ} {a b : Fin K → ℝ} {ε : ℝ} {Φ : Fin F → Mat K}

/-! ### 1. Second-Order Hessian Form, Fisher Identity, and Population Optimality -/

section HessianAndFisher

/-- Second-order Hessian bilinear form `D²f(x)(u, v)` of a scalar function `f : E → ℝ`. -/
noncomputable def hessQuad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x u v

theorem hessQuad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u v : E) :
    hessQuad f x u v = fderiv ℝ (fderiv ℝ f) x u v := by rfl

@[simp, grind =] theorem hessQuad_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u v : E) :
    hessQuad f x u v = fderiv ℝ (fderiv ℝ f) x u v := by rfl

/-- Coordinate Hessian matrix `∇²f(θ)` on `ParamSpace F` in the standard orthonormal basis. -/
noncomputable def hessianMat (f : ParamSpace F → ℝ) (θ : ParamSpace F) :
    Matrix (Fin F) (Fin F) ℝ :=
  Matrix.of fun k k' ↦ hessQuad f θ (EuclideanSpace.single k 1) (EuclideanSpace.single k' 1)

theorem hessianMat_def (f : ParamSpace F → ℝ) (θ : ParamSpace F) :
    hessianMat f θ = Matrix.of fun k k' ↦
      hessQuad f θ (EuclideanSpace.single k 1) (EuclideanSpace.single k' 1) := by rfl

@[simp, grind =] theorem hessianMat_apply (f : ParamSpace F → ℝ) (θ : ParamSpace F)
    (k k' : Fin F) :
    hessianMat f θ k k' =
      hessQuad f θ (EuclideanSpace.single k 1) (EuclideanSpace.single k' 1) := by rfl

theorem hessianMat_isSymm {f : ParamSpace F → ℝ} {θ : ParamSpace F} (hf : ContDiffAt ℝ 2 f θ) :
    (hessianMat f θ).IsSymm := by
  ext k k'
  exact (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single k' 1) (EuclideanSpace.single k 1)

private theorem paramSpace_sum_single (u : ParamSpace F) :
    ∑ k : Fin F, u k • EuclideanSpace.single k (1 : ℝ) = u := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

theorem inner_hessianMat_toEuclideanLin (f : ParamSpace F → ℝ) (θ u v : ParamSpace F) :
    ⟪u, (hessianMat f θ).toEuclideanLin v⟫_ℝ = hessQuad f θ u v := by
  have hbil : hessQuad f θ u v = ∑ k : Fin F, ∑ k' : Fin F,
      u k * v k' * hessQuad f θ (EuclideanSpace.single k 1) (EuclideanSpace.single k' 1) := by
    let B : ParamSpace F →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) θ)
    have h1 : hessQuad f θ u v =
        ∑ k : Fin F, u k * (fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single k 1) v) := by
      change B u = ∑ k : Fin F, u k * B (EuclideanSpace.single k 1)
      conv_lhs => rw [← paramSpace_sum_single u, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have h2 : ∀ k : Fin F,
        fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single k 1) v =
          ∑ k' : Fin F, v k' * hessQuad f θ (EuclideanSpace.single k 1)
            (EuclideanSpace.single k' 1) := fun k ↦ by
      conv_lhs => rw [← paramSpace_sum_single v, map_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [map_smul, smul_eq_mul, hessQuad_apply]
    rw [h1]
    simp_rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
  rw [hbil, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Finset.sum_mul, hessianMat_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring

theorem le_lambdaMin_hessianMat_of_quad_ge [NeZero F] {f : ParamSpace F → ℝ} {θ : ParamSpace F}
    (hf : ContDiffAt ℝ 2 f θ) {μ : ℝ} (hμ : ∀ u, μ * ‖u‖ ^ 2 ≤ hessQuad f θ u u) :
    μ ≤ (hessianMat f θ).lambdaMin := by
  rw [(hessianMat_isSymm hf).le_lambdaMin_iff_smul_one_le]
  refine posSemidef_of_inner_nonneg ((hessianMat_isSymm hf).sub (isSymm_one.smul μ)) fun u ↦ ?_
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_hessianMat_toEuclideanLin, sub_nonneg]
  exact hμ u

theorem posDef_of_lambdaMin_pos [NeZero F] {A : Matrix (Fin F) (Fin F) ℝ}
    (hAs : A.IsSymm) {μ : ℝ} (hμ : 0 < μ) (hlam : μ ≤ A.lambdaMin) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr hAs, fun x hx ↦ ?_⟩
  have hle : μ • (1 : Matrix (Fin F) (Fin F) ℝ) ≤ A :=
    (hAs.le_lambdaMin_iff_smul_one_le μ).mp hlam
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg x
  simp only [RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  have hxpos : 0 < star x ⬝ᵥ x := by
    have h := dotProduct_mulVec_eq_inner (1 : Matrix (Fin F) (Fin F) ℝ) x
    have h1 : ((1 : Matrix (Fin F) (Fin F) ℝ).toEuclideanLin (WithLp.toLp 2 x)) =
        WithLp.toLp 2 x := by
      rw [← one_smul ℝ (1 : Matrix (Fin F) (Fin F) ℝ), toEuclideanLin_smul_one, one_smul]
    rw [one_mulVec, h1, real_inner_self_eq_norm_sq] at h
    rw [h]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congr_arg WithLp.ofLp h0))
  nlinarith

/-- Population weighted multi-marginal cross-entropy objective `ℓ(θ)`
(`sections/t4_convergence.tex`). -/
noncomputable def popCrossEntropyObj (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θStar : ParamSpace F) (ε : ℝ) (w : Fin L → ℝ) (ρ : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) : ℝ :=
  ∑ l : Fin L, w l * weightedCrossEntropy (ρ l)
    (paramCondOp Φ (a l) (b l) θStar ε) (paramCondOp Φ (a l) (b l) θ ε)

theorem popCrossEntropyObj_def (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θStar : ParamSpace F) (ε : ℝ) (w : Fin L → ℝ) (ρ : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) :
    popCrossEntropyObj Φ a b θStar ε w ρ θ =
      ∑ l : Fin L, w l * weightedCrossEntropy (ρ l)
        (paramCondOp Φ (a l) (b l) θStar ε) (paramCondOp Φ (a l) (b l) θ ε) := by rfl

@[simp, grind =] theorem popCrossEntropyObj_apply (Φ : Fin F → Mat K)
    (a b : Fin L → Fin K → ℝ) (θStar : ParamSpace F) (ε : ℝ) (w : Fin L → ℝ)
    (ρ : Fin L → Fin K → ℝ) (θ : ParamSpace F) :
    popCrossEntropyObj Φ a b θStar ε w ρ θ =
      ∑ l : Fin L, w l * weightedCrossEntropy (ρ l)
        (paramCondOp Φ (a l) (b l) θStar ε) (paramCondOp Φ (a l) (b l) θ ε) := by rfl

private theorem pair_left_pos (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).1 i

private theorem pair_left_le_one (hab : IsPositiveMarginalPair a b) (i : Fin K) : a i ≤ 1 := by
  rw [← (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).2]
  exact Finset.single_le_sum (fun j _ ↦ (pair_left_pos hab j).le) (Finset.mem_univ i)

private theorem pair_left_vecMin_pos (hab : IsPositiveMarginalPair a b) : 0 < vecMin a := by
  have := hab.neZero_K
  simp [vecMin_def, Finset.univ_nonempty, Finset.lt_inf'_iff, pair_left_pos hab]

private theorem paramCondOp_pos (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (i j : Fin K) :
    0 < paramCondOp Φ a b θ ε i j := by
  rw [paramCondOp_apply]
  exact div_pos (sinkhornPlan_pos (paramCost Φ θ) hab hε i j) (pair_left_pos hab i)

private theorem paramCondOp_le_one (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (θ : ParamSpace F) (i j : Fin K) :
    paramCondOp Φ a b θ ε i j ≤ 1 := by
  rw [paramCondOp_apply]
  exact div_le_one_of_le₀
    (entry_le_left (sinkhornPlan_mem_transportPolytope (paramCost Φ θ) hab ε) i j)
    (pair_left_pos hab i).le

private noncomputable def vecEntryCLM (K : ℕ) (i j : Fin K) : VecMat K →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ)

theorem contDiff_paramCondOp_entry (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (i j : Fin K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun θ : ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) := by
    have hc : paramCost Φ = ⇑(paramCostCLM Φ) :=
      funext fun θ ↦ (paramCostCLM_apply Φ θ).symm
    have h1a : ContDiff ℝ (⊤ : ℕ∞)
        (fun θ : ParamSpace F ↦ sinkhornPlan (paramCost Φ θ) a b ε) :=
      hc ▸ (contDiff_sinkhornPlan_cost hab hε).comp (paramCostCLM Φ).contDiff
    have hfn : (fun θ : ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) =
        ⇑(LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap) ∘
          fun θ : ParamSpace F ↦ sinkhornPlan (paramCost Φ θ) a b ε := by
      ext θ p; rfl
    exact hfn ▸ (LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap).contDiff.comp h1a
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun θ : ParamSpace F ↦ rowScaleCLM a (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε))) :=
    (rowScaleCLM a).contDiff.comp h1
  have hfn2 : (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε i j) =
      ⇑(vecEntryCLM K i j) ∘ fun θ : ParamSpace F ↦
        rowScaleCLM a (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) := by
    ext θ; simp [vecEntryCLM, paramCondOp_apply]
  exact hfn2 ▸ (vecEntryCLM K i j).contDiff.comp h2

private theorem fderiv_paramCondOp_entry_apply (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ u : ParamSpace F) (i j : Fin K) :
    fderiv ℝ (fun θ' : ParamSpace F ↦ paramCondOp Φ a b θ' ε i j) θ u =
      condJacobianCLM Φ a b θ ε u (i, j) := by
  have h0 : HasFDerivAt
      (fun θ' : ParamSpace F ↦ (vecEquiv K (paramCondOp Φ a b θ' ε)) (i, j))
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).comp
        (condJacobianCLM Φ a b θ ε)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).hasFDerivAt.comp θ
      (hasFDerivAt_vecParamCondOp Φ hab hε θ)
  have h : HasFDerivAt (fun θ' : ParamSpace F ↦ paramCondOp Φ a b θ' ε i j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).comp
        (condJacobianCLM Φ a b θ ε)) θ := by
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ' ↦ ?_)
    exact (vecEquiv_apply K (paramCondOp Φ a b θ' ε) (i, j)).symm
  rw [h.fderiv]
  rfl

theorem contDiff_popCrossEntropyObj (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) (w : Fin L → ℝ) (ρ : Fin L → Fin K → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (popCrossEntropyObj Φ a b θStar ε w ρ) := by
  have hrew : popCrossEntropyObj Φ a b θStar ε w ρ = fun θ ↦ ∑ l : Fin L, w l *
      (-∑ i : Fin K, ρ l i * ∑ j : Fin K,
        paramCondOp Φ (a l) (b l) θStar ε i j *
          Real.log (paramCondOp Φ (a l) (b l) θ ε i j)) := by
    ext θ; simp [weightedCrossEntropy_def]
  rw [hrew]
  refine ContDiff.sum fun l _ ↦ contDiff_const.mul (ContDiff.neg (ContDiff.sum fun i _ ↦
    contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul ?_)))
  exact (contDiff_paramCondOp_entry Φ (hab l) hε i j).log
    fun θ ↦ (paramCondOp_pos Φ (hab l) hε θ i j).ne'

/-- Row-wise vanishing of the second directional derivative of `paramCondOp`: since
`∑ j, Q_θ(i, j) = 1` identically in `θ`, double differentiation gives
`∑ j, D²Q(θ)(u, v)_{ij} = 0`. -/
theorem sum_secondDeriv_paramCondOp_eq_zero (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ u v : ParamSpace F) (i : Fin K) :
    ∑ j : Fin K, hessQuad (fun θ' : ParamSpace F ↦ paramCondOp Φ a b θ' ε i j) θ u v = 0 := by
  let q : Fin K → ParamSpace F → ℝ := fun j θ' ↦ paramCondOp Φ a b θ' ε i j
  have hcd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (q j) := fun j ↦ contDiff_paramCondOp_entry Φ hab hε i j
  have hsum1 : fderiv ℝ (fun θ' ↦ ∑ j : Fin K, q j θ') =
      fun θ' ↦ ∑ j : Fin K, fderiv ℝ (q j) θ' := funext fun θ' ↦
    fderiv_fun_sum fun j _ ↦ (hcd j).differentiable (by simp) θ'
  have hsum2 : fderiv ℝ (fun θ' ↦ ∑ j : Fin K, fderiv ℝ (q j) θ') θ =
      ∑ j : Fin K, fderiv ℝ (fderiv ℝ (q j)) θ :=
    fderiv_fun_sum fun j _ ↦ ((hcd j).contDiffAt.hasFDerivAt_fderiv (by simp)).differentiableAt
  have hconst : (fun θ' : ParamSpace F ↦ ∑ j : Fin K, q j θ') = fun _ ↦ (1 : ℝ) :=
    funext fun θ' ↦ by
    simp_rw [q, paramCondOp_def]
    exact condOp_rowSum_eq_one (pair_left_pos hab)
      (sinkhornPlan_hasMarginals (paramCost Φ θ') hab ε) i
  have h0 : fderiv ℝ (fderiv ℝ (fun θ' : ParamSpace F ↦ ∑ j : Fin K, q j θ')) θ = 0 := by
    rw [show fderiv ℝ (fun θ' : ParamSpace F ↦ ∑ j : Fin K, q j θ') = fun _ ↦ 0 from by
      rw [hconst]; ext; simp]
    simp
  rw [hsum1, hsum2] at h0
  have h0uv := congr_arg (fun B : ParamSpace F →L[ℝ] ParamSpace F →L[ℝ] ℝ ↦ B u v) h0
  simpa [q, hessQuad_apply] using h0uv

private theorem hessQuad_log_comp {f : ParamSpace F → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_pos : ∀ θ, 0 < f θ) (θ u v : ParamSpace F) :
    hessQuad (fun θ' ↦ Real.log (f θ')) θ u v =
      (f θ)⁻¹ * hessQuad f θ u v - (f θ)⁻¹ ^ 2 * (fderiv ℝ f θ u * fderiv ℝ f θ v) := by
  have hd1 : fderiv ℝ (fun θ' ↦ Real.log (f θ')) = fun θ' ↦ (f θ')⁻¹ • fderiv ℝ f θ' :=
    funext fun θ' ↦ ((hf.differentiable (by simp) θ').hasFDerivAt.log (hf_pos θ').ne').fderiv
  have hinv : HasFDerivAt (fun θ' ↦ (f θ')⁻¹)
      ((-(f θ ^ 2)⁻¹) • fderiv ℝ f θ) θ := by
    have h0 := (hasFDerivAt_inv (hf_pos θ).ne').comp θ (hf.differentiable (by simp) θ).hasFDerivAt
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hfd2 := (hf.contDiffAt (x := θ)).hasFDerivAt_fderiv (by simp)
  have hsm : (fun θ' ↦ (f θ')⁻¹ • fderiv ℝ f θ') = (fun θ' ↦ (f θ')⁻¹) • fderiv ℝ f := rfl
  rw [hessQuad_apply, hd1, hsm, (hinv.smul hfd2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hessQuad_apply]
  have hf0 : f θ ≠ 0 := (hf_pos θ).ne'
  field_simp; ring

/-- Exact Fisher-type second derivative identity at `θStar` (`sections/t4_convergence.tex:48`):
the second-order residual vanishes row-by-row, leaving only the Fisher outer-product sum. -/
theorem hessQuad_popCrossEntropyObj (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) (w : Fin L → ℝ) (ρ : Fin L → Fin K → ℝ) (u v : ParamSpace F) :
    hessQuad (popCrossEntropyObj Φ a b θStar ε w ρ) θStar u v =
      ∑ l : Fin L, w l * ∑ i : Fin K, ∑ j : Fin K,
        (ρ l i / paramCondOp Φ (a l) (b l) θStar ε i j) *
          fderiv ℝ (fun θ' ↦ paramCondOp Φ (a l) (b l) θ' ε i j) θStar u *
          fderiv ℝ (fun θ' ↦ paramCondOp Φ (a l) (b l) θ' ε i j) θStar v := by
  let q : Fin L → Fin K → Fin K → ParamSpace F → ℝ :=
    fun l i j θ ↦ paramCondOp Φ (a l) (b l) θ ε i j
  let g : Fin L → Fin K → Fin K → ParamSpace F → ℝ :=
    fun l i j θ ↦ -(w l * ρ l i * q l i j θStar) * Real.log (q l i j θ)
  have hcd_q : ∀ l i j, ContDiff ℝ (⊤ : ℕ∞) (q l i j) :=
    fun l i j ↦ contDiff_paramCondOp_entry Φ (hab l) hε i j
  have hcd_g : ∀ l i j, ContDiff ℝ (⊤ : ℕ∞) (g l i j) := fun l i j ↦
    contDiff_const.mul ((hcd_q l i j).log fun θ ↦ (paramCondOp_pos Φ (hab l) hε θ i j).ne')
  have hrew : popCrossEntropyObj Φ a b θStar ε w ρ =
      fun θ ↦ ∑ l : Fin L, ∑ i : Fin K, ∑ j : Fin K, g l i j θ := by
    ext θ
    simp only [popCrossEntropyObj_apply, weightedCrossEntropy_def, g, q,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum1 : ∀ θ, fderiv ℝ (popCrossEntropyObj Φ a b θStar ε w ρ) θ =
      ∑ l : Fin L, ∑ i : Fin K, ∑ j : Fin K, fderiv ℝ (g l i j) θ := fun θ ↦ by
    have hd_l : ∀ l ∈ Finset.univ, DifferentiableAt ℝ
        (fun θ' ↦ ∑ i : Fin K, ∑ j : Fin K, g l i j θ') θ := fun l _ ↦
      DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (hcd_g l i j).differentiable (by simp) θ
    rw [hrew, fderiv_fun_sum hd_l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hcd_g l i j).differentiable (by simp) θ]
    exact Finset.sum_congr rfl fun i _ ↦
      fderiv_fun_sum fun j _ ↦ (hcd_g l i j).differentiable (by simp) θ
  have hd_g : ∀ l i j, DifferentiableAt ℝ (fderiv ℝ (g l i j)) θStar := fun l i j ↦
    ((hcd_g l i j).contDiffAt.hasFDerivAt_fderiv (by simp)).differentiableAt
  have hsum2 : fderiv ℝ (fderiv ℝ (popCrossEntropyObj Φ a b θStar ε w ρ)) θStar =
      ∑ l : Fin L, ∑ i : Fin K, ∑ j : Fin K, fderiv ℝ (fderiv ℝ (g l i j)) θStar := by
    rw [funext hsum1]
    have hd_l : ∀ l ∈ Finset.univ, DifferentiableAt ℝ
        (fun θ' ↦ ∑ i : Fin K, ∑ j : Fin K, fderiv ℝ (g l i j) θ') θStar := fun l _ ↦
      DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hd_g l i j
    rw [fderiv_fun_sum hd_l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hd_g l i j]
    exact Finset.sum_congr rfl fun i _ ↦ fderiv_fun_sum fun j _ ↦ hd_g l i j
  have hterm : ∀ l i j, hessQuad (g l i j) θStar u v =
      -(w l * ρ l i) * hessQuad (q l i j) θStar u v +
        w l * ((ρ l i / q l i j θStar) *
          fderiv ℝ (q l i j) θStar u * fderiv ℝ (q l i j) θStar v) := fun l i j ↦ by
    have hcm := TauCeti.fderiv_fderiv_const_smul (-(w l * ρ l i * q l i j θStar))
      (fun θ ↦ Real.log (q l i j θ)) θStar
    have hlog := hessQuad_log_comp (hcd_q l i j) (fun θ ↦ paramCondOp_pos Φ (hab l) hε θ i j)
      θStar u v
    have hq0 : q l i j θStar ≠ 0 := (paramCondOp_pos Φ (hab l) hε θStar i j).ne'
    have hfn : g l i j = -(w l * ρ l i * q l i j θStar) • fun θ ↦ Real.log (q l i j θ) := rfl
    rw [hessQuad_apply, hfn, hcm]
    simp only [smul_apply, smul_eq_mul]
    change -(w l * ρ l i * q l i j θStar) * hessQuad (fun θ ↦ Real.log (q l i j θ)) θStar u v = _
    rw [hlog]; field_simp; ring
  rw [hessQuad_apply, hsum2]
  simp only [sum_apply]
  change ∑ l : Fin L, ∑ i : Fin K, ∑ j : Fin K, hessQuad (g l i j) θStar u v = _
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero_sum : ∑ x : Fin L, ∑ x_1 : Fin K,
      -(w x * ρ x x_1) * ∑ i : Fin K, hessQuad (q x x_1 i) θStar u v = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sum_secondDeriv_paramCondOp_eq_zero Φ (hab l) hε θStar u v i, mul_zero]
  rw [hzero_sum, zero_add]

/-- Jacobian-operator form of the exact Fisher Hessian identity at `θStar`. -/
theorem hessQuad_popCrossEntropyObj_eq_condJacobian (Φ : Fin F → Mat K)
    {a b : Fin L → Fin K → ℝ} (hab : ∀ l, IsPositiveMarginalPair (a l) (b l))
    (θStar : ParamSpace F) {ε : ℝ} (hε : 0 < ε) (w : Fin L → ℝ) (ρ : Fin L → Fin K → ℝ)
    (u v : ParamSpace F) :
    hessQuad (popCrossEntropyObj Φ a b θStar ε w ρ) θStar u v =
      ∑ l : Fin L, w l * ∑ i : Fin K, ∑ j : Fin K,
        (ρ l i / paramCondOp Φ (a l) (b l) θStar ε i j) *
          condJacobianCLM Φ (a l) (b l) θStar ε u (i, j) *
          condJacobianCLM Φ (a l) (b l) θStar ε v (i, j) := by
  rw [hessQuad_popCrossEntropyObj Φ hab θStar hε w ρ u v]
  refine Finset.sum_congr rfl fun l _ ↦ congr_arg _ (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [fderiv_paramCondOp_entry_apply Φ (hab l) hε θStar u i j,
    fderiv_paramCondOp_entry_apply Φ (hab l) hε θStar v i j]

private theorem row_crossEntropy_self_le {QStar Q : Fin K → ℝ}
    (hQs : ∀ j, 0 < QStar j) (hQ : ∀ j, 0 < Q j)
    (hs1 : ∑ j, QStar j = 1) (hs2 : ∑ j, Q j = 1) :
    -∑ j, QStar j * Real.log (QStar j) ≤ -∑ j, QStar j * Real.log (Q j) := by
  have hle : ∑ j, (QStar j * Real.log (Q j) - Q j) ≤
      ∑ j, (QStar j * Real.log (QStar j) - QStar j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hQ j) (hQs j))
    rw [Real.log_div (hQ j).ne' (hQs j).ne', sub_le_iff_le_add] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hQs j).le
    have hne : QStar j ≠ 0 := (hQs j).ne'
    have h1 : QStar j * (Real.log (QStar j) + (Q j / QStar j - 1)) =
        QStar j * Real.log (QStar j) + Q j - QStar j := by field_simp; ring
    linarith
  simp only [Finset.sum_sub_distrib, hs1, hs2] at hle
  linarith

/-- Global optimality of `θStar` for `popCrossEntropyObj` via row-wise Gibbs' inequality. -/
theorem popCrossEntropyObj_self_le (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) {w : Fin L → ℝ} (hw : ∀ l, 0 ≤ w l)
    {ρ : Fin L → Fin K → ℝ} (hρ : ∀ l i, 0 ≤ ρ l i) (θ : ParamSpace F) :
    popCrossEntropyObj Φ a b θStar ε w ρ θStar ≤
      popCrossEntropyObj Φ a b θStar ε w ρ θ := by
  simp only [popCrossEntropyObj_apply, weightedCrossEntropy_def]
  refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hw l)
  rw [neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hρ l i)
  have hs1 : ∑ j, paramCondOp Φ (a l) (b l) θStar ε i j = 1 := by
    simp_rw [paramCondOp_def]
    exact condOp_rowSum_eq_one (pair_left_pos (hab l))
      (sinkhornPlan_hasMarginals (paramCost Φ θStar) (hab l) ε) i
  have hs2 : ∑ j, paramCondOp Φ (a l) (b l) θ ε i j = 1 := by
    simp_rw [paramCondOp_def]
    exact condOp_rowSum_eq_one (pair_left_pos (hab l))
      (sinkhornPlan_hasMarginals (paramCost Φ θ) (hab l) ε) i
  have hrow := row_crossEntropy_self_le
    (fun j ↦ paramCondOp_pos Φ (hab l) hε θStar i j)
    (fun j ↦ paramCondOp_pos Φ (hab l) hε θ i j) hs1 hs2
  linarith

/-- First-order stationarity `gradient ℓ θStar = 0` at the true parameter `θStar`. -/
theorem gradient_popCrossEntropyObj_self (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) {w : Fin L → ℝ} (hw : ∀ l, 0 ≤ w l)
    {ρ : Fin L → Fin K → ℝ} (hρ : ∀ l i, 0 ≤ ρ l i) :
    gradient (popCrossEntropyObj Φ a b θStar ε w ρ) θStar = 0 := by
  have hmin : IsLocalMin (popCrossEntropyObj Φ a b θStar ε w ρ) θStar :=
    Filter.Eventually.of_forall fun θ ↦ popCrossEntropyObj_self_le Φ hab θStar hε hw hρ θ
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

end HessianAndFisher

/-! ### 2. Curvature Lower Bound and Monotone Gradient-Descent Convergence (Theorem 7.1) -/

section TheoremT4

/-- Minimum row weight `min_{l, i} ρ_{l, i}`, guarded to `0` when empty. -/
def weightMin (ρ : Fin L → Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin L × Fin K)).Nonempty then
    Finset.univ.inf' h (fun p ↦ ρ p.1 p.2)
  else 0

theorem weightMin_def (ρ : Fin L → Fin K → ℝ) :
    weightMin ρ = if h : (Finset.univ : Finset (Fin L × Fin K)).Nonempty then
      Finset.univ.inf' h (fun p ↦ ρ p.1 p.2) else 0 := by rfl

theorem weightMin_le (ρ : Fin L → Fin K → ℝ) (l : Fin L) (i : Fin K) :
    weightMin ρ ≤ ρ l i := by
  have hne : (Finset.univ : Finset (Fin L × Fin K)).Nonempty := ⟨(l, i), Finset.mem_univ _⟩
  rw [weightMin_def, dite_eq_left hne]
  exact Finset.inf'_le (fun p : Fin L × Fin K ↦ ρ p.1 p.2) (Finset.mem_univ (l, i))

theorem weightMin_nonneg {ρ : Fin L → Fin K → ℝ} (hρ : ∀ l i, 0 ≤ ρ l i) :
    0 ≤ weightMin ρ := by
  rw [weightMin_def]
  split_ifs with hne
  · exact (Finset.le_inf'_iff _ _).mpr fun p _ ↦ hρ p.1 p.2
  · exact le_rfl

/-- Minimum plan entry across `L` marginals `π_{min,*} = min_l planMin(π_l)`, guarded to `0`. -/
def multiPlanMin (π : Fin L → Mat K) : ℝ :=
  if h : (Finset.univ : Finset (Fin L)).Nonempty then
    Finset.univ.inf' h (fun l ↦ planMin (π l))
  else 0

theorem multiPlanMin_def (π : Fin L → Mat K) :
    multiPlanMin π = if h : (Finset.univ : Finset (Fin L)).Nonempty then
      Finset.univ.inf' h (fun l ↦ planMin (π l)) else 0 := by rfl

theorem multiPlanMin_le (π : Fin L → Mat K) (l : Fin L) :
    multiPlanMin π ≤ planMin (π l) := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨l, Finset.mem_univ _⟩
  rw [multiPlanMin_def, dite_eq_left hne]
  exact Finset.inf'_le (fun l' : Fin L ↦ planMin (π l')) (Finset.mem_univ l)

theorem multiPlanMin_pos [NeZero L] {π : Fin L → Mat K} (hπ : ∀ l, 0 < planMin (π l)) :
    0 < multiPlanMin π := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := Finset.univ_nonempty
  rw [multiPlanMin_def, dite_eq_left hne]
  exact (Finset.lt_inf'_iff hne).mpr fun l _ ↦ hπ l

/-- Weighted multi-marginal curvature lower bound for `∇²ℓ(θ*)` (`sections/t4_convergence.tex:56`).
-/
theorem hessQuad_popCrossEntropyObj_weighted_lower_bound [NeZero F]
    (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) {w : Fin L → ℝ} (hw : ∀ l, 0 ≤ w l)
    {ρ : Fin L → Fin K → ℝ} (hρ : ∀ l i, 0 ≤ ρ l i) (u : ParamSpace F) :
    ∑ l : Fin L, w l * weightMin ρ *
        ((planMin (sinkhornPlan (paramCost Φ θStar) (a l) (b l) ε) / (vecMax (a l) * ε)) ^ 2 *
          (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2 ≤
      hessQuad (popCrossEntropyObj Φ a b θStar ε w ρ) θStar u u := by
  rw [hessQuad_popCrossEntropyObj_eq_condJacobian Φ hab θStar hε w ρ u u]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  let π_l := sinkhornPlan (paramCost Φ θStar) (a l) (b l) ε
  have h_entry : ∑ i : Fin K, ∑ j : Fin K,
      weightMin ρ * (condJacobianCLM Φ (a l) (b l) θStar ε u (i, j)) ^ 2 ≤
      ∑ i : Fin K, ∑ j : Fin K,
        (ρ l i / paramCondOp Φ (a l) (b l) θStar ε i j) *
          condJacobianCLM Φ (a l) (b l) θStar ε u (i, j) *
          condJacobianCLM Φ (a l) (b l) θStar ε u (i, j) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hweight : weightMin ρ ≤ ρ l i / paramCondOp Φ (a l) (b l) θStar ε i j :=
      (weightMin_le ρ l i).trans ((le_div_iff₀ (paramCondOp_pos Φ (hab l) hε θStar i j)).mpr
        (mul_le_of_le_one_right (hρ l i) (paramCondOp_le_one Φ (hab l) θStar i j)))
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
  have hnorm_sq : ∑ i : Fin K, ∑ j : Fin K,
      (condJacobianCLM Φ (a l) (b l) θStar ε u (i, j)) ^ 2 =
      ‖condJacobianCLM Φ (a l) (b l) θStar ε u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hpi_nn : 0 ≤ planMin π_l := (planMin_sinkhornPlan_pos (paramCost Φ θStar) (hab l) hε).le
  have hamax_pos : 0 < vecMax (a l) := by
    have := (hab l).neZero_K
    exact lt_of_lt_of_le (pair_left_vecMin_pos (hab l))
      ((vecMin_le (a l) ⟨0, (hab l).pos_K⟩).trans (le_vecMax (a l) ⟨0, (hab l).pos_K⟩))
  have hnorm_ge : (planMin π_l / (vecMax (a l) * ε)) *
      Real.sqrt (cleanedGram Φ).lambdaMin * ‖u‖ ≤
      ‖condJacobianCLM Φ (a l) (b l) θStar ε u‖ :=
    (mul_le_mul_of_nonneg_right (minSingularValue_condJacobianCLM_ge Φ (hab l) hε θStar)
      (norm_nonneg u)).trans (minSingularValue_mul_norm_le _ u)
  have hsq_ge : ((planMin π_l / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2 ≤
      ‖condJacobianCLM Φ (a l) (b l) θStar ε u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (cleanedGram_posSemidef Φ).lambdaMin_nonneg] at hsq
  have hinner_ge : weightMin ρ *
      ((planMin π_l / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2 ≤
      ∑ i : Fin K, ∑ j : Fin K,
        (ρ l i / paramCondOp Φ (a l) (b l) θStar ε i j) *
          condJacobianCLM Φ (a l) (b l) θStar ε u (i, j) *
          condJacobianCLM Φ (a l) (b l) θStar ε u (i, j) := by
    calc weightMin ρ *
          ((planMin π_l / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2
        = weightMin ρ * (((planMin π_l / (vecMax (a l) * ε)) ^ 2 *
            (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2) := by ring
      _ ≤ weightMin ρ * ‖condJacobianCLM Φ (a l) (b l) θStar ε u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (weightMin_nonneg hρ)
      _ = ∑ i : Fin K, ∑ j : Fin K,
            weightMin ρ * (condJacobianCLM Φ (a l) (b l) θStar ε u (i, j)) ^ 2 := by
          rw [← hnorm_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ _ := h_entry
  calc w l * weightMin ρ *
        ((planMin π_l / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2
      = w l * (weightMin ρ *
          ((planMin π_l / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hinner_ge (hw l)

private theorem cleanedGram_lambdaMin_pos [NeZero F] [NeZero K]
    (hfull : IsFullRankOffGauge Φ) : 0 < (cleanedGram Φ).lambdaMin := by
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  have hpd := (cleanedGram_posDef_iff (Φ := Φ)).mpr hfull
  obtain ⟨i, hi⟩ := hpd.isHermitian.exists_eigenvalues_eq_lambdaMin
  exact hi ▸ hpd.eigenvalues_pos i

/-- Operator-level equal-row-weight curvature lower bound (`sections/t4_convergence.tex:62`):
`λ_min(∇²ℓ(θ*)) ≥ (π_{min,*}^2 / ε^2) * λ_min(Σ) =: μ > 0`. -/
theorem hessQuad_popCrossEntropyObj_lower_bound [NeZero F] [NeZero L]
    (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) {w : Fin L → ℝ} (hw : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1)
    (hfull : IsFullRankOffGauge Φ) :
    let πStar := fun l ↦ sinkhornPlan (paramCost Φ θStar) (a l) (b l) ε
    let μ := (multiPlanMin πStar ^ 2 / ε ^ 2) * (cleanedGram Φ).lambdaMin
    0 < μ ∧ ∀ u : ParamSpace F,
      μ * ‖u‖ ^ 2 ≤ hessQuad (popCrossEntropyObj Φ a b θStar ε w (fun _ _ ↦ 1)) θStar u u := by
  intro πStar μ
  let l0 : Fin L := ⟨0, Nat.pos_of_neZero L⟩
  have : NeZero K := (hab l0).neZero_K
  have hpi_pos : 0 < multiPlanMin πStar :=
    multiPlanMin_pos fun l ↦ planMin_sinkhornPlan_pos (paramCost Φ θStar) (hab l) hε
  have hgram_pos : 0 < (cleanedGram Φ).lambdaMin := cleanedGram_lambdaMin_pos hfull
  refine ⟨mul_pos (div_pos (sq_pos_of_pos hpi_pos) (sq_pos_of_pos hε)) hgram_pos, fun u ↦ ?_⟩
  have hw_ge := hessQuad_popCrossEntropyObj_weighted_lower_bound Φ hab θStar hε hw
    (ρ := fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) u
  have hwmin : (1 : ℝ) ≤ weightMin (fun (_ : Fin L) (_ : Fin K) ↦ (1 : ℝ)) := by
    have hne : (Finset.univ : Finset (Fin L × Fin K)).Nonempty :=
      ⟨(l0, ⟨0, (hab l0).pos_K⟩), Finset.mem_univ _⟩
    rw [weightMin_def, dite_eq_left hne]
    exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ le_rfl
  have hsum_eq : μ * ‖u‖ ^ 2 = ∑ l : Fin L, w l * (μ * ‖u‖ ^ 2) := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  rw [hsum_eq]
  have hterm_le : ∀ l : Fin L, w l * (μ * ‖u‖ ^ 2) ≤ w l * weightMin (fun _ _ ↦ (1 : ℝ)) *
      ((planMin (sinkhornPlan (paramCost Φ θStar) (a l) (b l) ε) / (vecMax (a l) * ε)) ^ 2 *
        (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2 := fun l ↦ by
    have hamax_le : vecMax (a l) ≤ 1 := vecMax_le_iff.mpr (pair_left_le_one (hab l))
    have hamax_pos : 0 < vecMax (a l) := lt_of_lt_of_le (pair_left_vecMin_pos (hab l))
      ((vecMin_le (a l) ⟨0, (hab l).pos_K⟩).trans (le_vecMax (a l) ⟨0, (hab l).pos_K⟩))
    have hdiv : multiPlanMin πStar / ε ≤ planMin (πStar l) / (vecMax (a l) * ε) :=
      (div_le_div_of_nonneg_right (multiPlanMin_le πStar l) hε.le).trans
        (div_le_div_of_nonneg_left (planMin_sinkhornPlan_pos _ (hab l) hε).le
          (mul_pos hamax_pos hε) (mul_le_of_le_one_left hε.le hamax_le))
    have hsq : multiPlanMin πStar ^ 2 / ε ^ 2 ≤ (planMin (πStar l) / (vecMax (a l) * ε)) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg hpi_pos.le hε.le) hdiv 2
    have hmid : μ ≤ weightMin (fun (_ : Fin L) (_ : Fin K) ↦ (1 : ℝ)) *
        ((planMin (πStar l) / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) := by
      calc multiPlanMin πStar ^ 2 / ε ^ 2 * (cleanedGram Φ).lambdaMin
          = 1 * ((multiPlanMin πStar ^ 2 / ε ^ 2) * (cleanedGram Φ).lambdaMin) := by ring
        _ ≤ weightMin (fun (_ : Fin L) (_ : Fin K) ↦ (1 : ℝ)) *
              ((planMin (πStar l) / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) :=
            mul_le_mul hwmin (mul_le_mul_of_nonneg_right hsq hgram_pos.le)
              (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hgram_pos.le)
              (weightMin_nonneg fun _ _ ↦ zero_le_one)
    calc w l * (μ * ‖u‖ ^ 2)
        = w l * (μ * ‖u‖ ^ 2) := rfl
      _ ≤ w l * (weightMin (fun (_ : Fin L) (_ : Fin K) ↦ (1 : ℝ)) *
            ((planMin (πStar l) / (vecMax (a l) * ε)) ^ 2 * (cleanedGram Φ).lambdaMin) *
            ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid (sq_nonneg ‖u‖)) (hw l)
      _ = w l * weightMin (fun (_ : Fin L) (_ : Fin K) ↦ (1 : ℝ)) *
            ((planMin (sinkhornPlan (paramCost Φ θStar) (a l) (b l) ε) / (vecMax (a l) * ε)) ^ 2 *
              (cleanedGram Φ).lambdaMin) * ‖u‖ ^ 2 := by ring
  exact (Finset.sum_le_sum fun l _ ↦ hterm_le l).trans hw_ge

end TheoremT4

end Papers.arxiv_2608_13201

