module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Oliver R. A. Dunbar,
   "Likelihood-informed dimension reduction across tempered Bayesian posteriors",
   arXiv:2605.21717 (v1), https://arxiv.org/abs/2605.21717. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2605_21717.Defs

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Output-Space Manifold Optimization, Incremental Bases, and NEPv Formulation

Formalizes Appendix B (`sec:opt`) of Arne Bouillon and Oliver R. A. Dunbar,
*Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`), under standard Lean axioms:

1. **Manifold derivatives and gradients (`sec:opt:manifold`)**: `dGammaOrthProj`,
   `hasFDerivAt_gammaOrthProj`, `trace_mul_dGammaOrthProj`, `outputDiagA`, `outputEuclidGrad`,
   `outputGrassmannGrad`, `hasFDerivAt_outputObjectiveJ`, and equality with
   `Matrix.stiefelCanonicalGrad`.
2. **Incremental optimization (`sec:opt:incr`)**: `appendColVec`, `incrBasis`,
   `isHalfOrthogonal_incr`, `isHalfOrthogonal_empty_compl`, and `hasFDerivAt_outputObjectiveJ_incr`.
3. **NEPv and SCF formulation (`sec:opt:nepv`)**: `outputStationary_iff_nepv_general`,
   `outputObjectiveJ_one_eq_trace`, `nepv_one_iff`, `nepv_one_diagonalizable`, `nepv_compl_equiv`,
   `incr_nepv_equiv`, `outputDiagA_one_eq_add`, `outputDiagABar_fromCols`, `outputDiagA_incr_mulVec`
   (with 1D counterexample `not_outputDiagA_incr_mulVec_without_vec` to the omitted $\widetilde v_s$
   on $\bar A_0$), `outputDiagABarVec_mulVec_eq_outputDiagBBar_mulVec`, `incr_nepv_step3_eq`, and
   adaptive SCF smoothing bounds (`scfEtaMaxUpdate_mem_Icc`, `scfEtaUpdate_pos_and_le_one`,
   `scfEtaUpdate_bounds_of_no_trigger`).
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace Matrix Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### Private Bochner-sum and matrix-calculus helpers -/

section Helpers

private lemma integral_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih =>
    have ha_int := hf a (Finset.mem_cons_self _ _)
    have hs_ih := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_cons]
      exact ha_int.add hs_ih.1
    · simp only [Finset.sum_cons]
      rw [integral_add ha_int hs_ih.1, hs_ih.2]

private lemma integrable_C_mul_M {ι κ : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {M : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {J : EuclideanSpace ℝ ι → Matrix κ ι ℝ}
    (hInt : ∀ i a b c d, Integrable (fun x ↦ J x a i * M x b c * J x d i) μ) (a b c d : κ) :
    Integrable (fun x ↦ (J x * (J x)ᵀ) d a * M x b c) μ := by
  have heq : (fun x ↦ (J x * (J x)ᵀ) d a * M x b c) =
      fun x ↦ ∑ i : ι, J x a i * M x b c * J x d i := by
    funext x; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]; exact (integral_finset_sum_real Finset.univ fun i _ ↦ hInt i a b c d).1

private lemma integrable_and_integral_CQM {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {M : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {J : EuclideanSpace ℝ ι → Matrix κ ι ℝ}
    (hInt : ∀ i a b c d, Integrable (fun x ↦ J x a i * M x b c * J x d i) μ)
    (Q : Matrix κ κ ℝ) (d c : κ) :
    Integrable (fun x ↦ (J x * (J x)ᵀ * Q * M x) d c) μ ∧
      ∫ x, (J x * (J x)ᵀ * Q * M x) d c ∂μ =
        ∑ b : κ, ∑ a : κ, (∫ x, (J x * (J x)ᵀ) d a * M x b c ∂μ) * Q a b := by
  have hEntry : (fun x ↦ (J x * (J x)ᵀ * Q * M x) d c) =
      fun x ↦ ∑ p : κ × κ, Q p.2 p.1 * ((J x * (J x)ᵀ) d p.2 * M x p.1 c) := by
    funext x
    simp only [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hSum := integral_finset_sum_real Finset.univ fun (p : κ × κ) _ ↦
    (integrable_C_mul_M hInt p.2 p.1 c d).const_mul (Q p.2 p.1)
  rw [hEntry]
  refine ⟨hSum.1, hSum.2.trans ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_const_mul, mul_comm]

private lemma matMul_isBoundedBilinearMap {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] :
    IsBoundedBilinearMap ℝ (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) where
  add_left := Matrix.add_mul
  smul_left := fun r A B ↦ Matrix.smul_mul r A B
  add_right := Matrix.mul_add
  smul_right := fun r A B ↦ Matrix.mul_smul A r B
  bound := ⟨1, zero_lt_one, fun A B ↦ (Matrix.linfty_opNorm_mul A B).trans (by simp)⟩

private lemma hasFDerivAt_matMul {E m n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ}
    {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (((matMul_isBoundedBilinearMap (m := m) (n := n) (p := p)).deriv (f x, g x)).comp
        (f'.prod g')) x := by
  exact (matMul_isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp
    (f := fun y ↦ (f y, g y)) x (hf.prodMk hg)

private def transposeCLM {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add, map_smul' := fun _ _ ↦ by simp }

private def entryEvalCLM {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma entryEvalCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (M : Matrix m n ℝ) : entryEvalCLM i j M = M i j := rfl

end Helpers

/-! ### 1. Manifold derivatives and gradients (`sec:opt:manifold`) -/

section ManifoldCalculus

variable {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]

/-- Directional derivative $D_{V_s} P_s[H]$ of `gammaOrthProj Γ` at `V_s` in direction `H`. -/
def dGammaOrthProj (Γ : Matrix κ κ ℝ) (V_s H : Matrix κ κ₁ ℝ) : Matrix κ κ ℝ :=
  -(H * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) - V_s * (V_sᵀ * Γ * V_s)⁻¹ * Hᵀ +
    V_s * ((V_sᵀ * Γ * V_s)⁻¹ * (Hᵀ * Γ * V_s + V_sᵀ * Γ * H) * (V_sᵀ * Γ * V_s)⁻¹) * V_sᵀ

omit [DecidableEq κ] in
theorem dGammaOrthProj_def (Γ : Matrix κ κ ℝ) (V_s H : Matrix κ κ₁ ℝ) :
    dGammaOrthProj Γ V_s H =
      -(H * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) - V_s * (V_sᵀ * Γ * V_s)⁻¹ * Hᵀ +
        V_s * ((V_sᵀ * Γ * V_s)⁻¹ * (Hᵀ * Γ * V_s + V_sᵀ * Γ * H) *
          (V_sᵀ * Γ * V_s)⁻¹) * V_sᵀ := by rfl

/-- Continuous linear map $H \mapsto D_{V_s} P_s[H]$ under `Matrix.Norms.Operator`. -/
def dGammaOrthProjCLM (Γ : Matrix κ κ ℝ) (V_s : Matrix κ κ₁ ℝ) :
    Matrix κ κ₁ ℝ →L[ℝ] Matrix κ κ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dGammaOrthProj Γ V_s
      map_add' := fun H₁ H₂ ↦ by
        simp only [dGammaOrthProj_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun r H ↦ by
        simp only [dGammaOrthProj_def, RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.mul_smul, ← smul_add, ← smul_sub, ← smul_neg] }

omit [DecidableEq κ] in
@[simp]
theorem dGammaOrthProjCLM_apply (Γ : Matrix κ κ ℝ) (V_s H : Matrix κ κ₁ ℝ) :
    dGammaOrthProjCLM Γ V_s H = dGammaOrthProj Γ V_s H := by rfl

omit [DecidableEq κ] in
private lemma isSymm_dGammaOrthProj {Γ : Matrix κ κ ℝ} (hΓs : Γ.IsSymm)
    (V_s H : Matrix κ κ₁ ℝ) : (dGammaOrthProj Γ V_s H).IsSymm := by
  set A := V_sᵀ * Γ * V_s
  have hAs : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hΓs.eq, ← Matrix.mul_assoc]
  have hAis : A⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hAs.eq]
  rw [Matrix.IsSymm, dGammaOrthProj_def, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_neg]
  have h1 : (H * A⁻¹ * V_sᵀ)ᵀ = V_s * A⁻¹ * Hᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAis.eq,
      Matrix.mul_assoc]
  have h2 : (V_s * A⁻¹ * Hᵀ)ᵀ = H * A⁻¹ * V_sᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAis.eq,
      Matrix.mul_assoc]
  have h3 : (V_s * (A⁻¹ * (Hᵀ * Γ * V_s + V_sᵀ * Γ * H) * A⁻¹) * V_sᵀ)ᵀ =
      V_s * (A⁻¹ * (Hᵀ * Γ * V_s + V_sᵀ * Γ * H) * A⁻¹) * V_sᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, hAis.eq,
      hΓs.eq, Matrix.mul_assoc]
    rw [add_comm (V_sᵀ * (Γ * H))]
  rw [h1, h2, h3, sub_eq_add_neg, sub_eq_add_neg, add_comm (-(V_s * A⁻¹ * Hᵀ))]

/-- Fréchet derivative of $V \mapsto P_s(V)$ at any $V_s$ with invertible $V_s^\top \Gamma V_s$. -/
theorem hasFDerivAt_gammaOrthProj (Γ : Matrix κ κ ℝ) {V_s : Matrix κ κ₁ ℝ}
    (hA : IsUnit (V_sᵀ * Γ * V_s)) :
    HasFDerivAt (gammaOrthProj Γ) (dGammaOrthProjCLM Γ V_s) V_s := by
  have hId := (LinearMap.id : Matrix κ κ₁ ℝ →ₗ[ℝ] Matrix κ κ₁ ℝ).toContinuousLinearMap.hasFDerivAt
    (x := V_s)
  have hTr : HasFDerivAt (fun V : Matrix κ κ₁ ℝ ↦ Vᵀ) transposeCLM V_s := transposeCLM.hasFDerivAt
  let trMulΓCLM : Matrix κ κ₁ ℝ →L[ℝ] Matrix κ₁ κ ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun V ↦ Vᵀ * Γ
        map_add' := fun V₁ V₂ ↦ by simp [Matrix.transpose_add, Matrix.add_mul]
        map_smul' := fun r V ↦ by simp [Matrix.transpose_smul, Matrix.smul_mul] }
  have h1 : HasFDerivAt (fun V : Matrix κ κ₁ ℝ ↦ Vᵀ * Γ) trMulΓCLM V_s :=
    trMulΓCLM.hasFDerivAt
  have hAmap := hasFDerivAt_matMul h1 hId
  have hInv := (Matrix.hasFDerivAt_inv_of_isUnit hA).comp
    (f := fun V : Matrix κ κ₁ ℝ ↦ Vᵀ * Γ * V) V_s hAmap
  have h2 := hasFDerivAt_matMul hId hInv
  have hProd := hasFDerivAt_matMul h2 hTr
  have hSub := hProd.const_sub Γ⁻¹
  refine (hSub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ by simp [gammaOrthProj_def])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun H ↦ ?_
  change -((V_s * (V_sᵀ * Γ * V_s)⁻¹) * Hᵀ +
      (V_s * (-((V_sᵀ * Γ * V_s)⁻¹ * ((V_sᵀ * Γ) * H + (Hᵀ * Γ) * V_s) *
        (V_sᵀ * Γ * V_s)⁻¹)) + H * (V_sᵀ * Γ * V_s)⁻¹) * V_sᵀ) =
    dGammaOrthProj Γ V_s H
  rw [dGammaOrthProj_def]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Trace pairing identity $\mathrm{Tr}[C D_{V_s} P_s[H]] =
-2 \mathrm{Tr}[(\Gamma P_s C V_s (V_s^\top \Gamma V_s)^{-1})^\top H]$ for symmetric $C, \Gamma$.
-/
theorem trace_mul_dGammaOrthProj {Γ C : Matrix κ κ ℝ} (hΓs : Γ.IsSymm) (hΓu : IsUnit Γ)
    (hC : C.IsSymm) (V_s H : Matrix κ κ₁ ℝ) :
    (C * dGammaOrthProj Γ V_s H).trace =
      -2 * ((Γ * gammaOrthProj Γ V_s * C * V_s * (V_sᵀ * Γ * V_s)⁻¹)ᵀ * H).trace := by
  set A := V_sᵀ * Γ * V_s
  have hAs : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hΓs.eq, ← Matrix.mul_assoc]
  have hAis : A⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hAs.eq]
  have hΓmul : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓu)
  have hT1 : (C * V_s * A⁻¹)ᵀ = A⁻¹ * V_sᵀ * C := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAis.eq, hC.eq, ← Matrix.mul_assoc]
  have hT3 : (Γ * V_s * A⁻¹ * V_sᵀ * C * V_s * A⁻¹)ᵀ =
      A⁻¹ * V_sᵀ * C * V_s * A⁻¹ * V_sᵀ * Γ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAis.eq, hC.eq, hΓs.eq,
      Matrix.mul_assoc]
  have h1 : (C * (H * A⁻¹ * V_sᵀ)).trace = ((C * V_s * A⁻¹)ᵀ * H).trace := by
    calc (C * (H * A⁻¹ * V_sᵀ)).trace
        = ((C * H) * (A⁻¹ * V_sᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A⁻¹ * V_sᵀ) * (C * H)).trace := Matrix.trace_mul_comm _ _
      _ = ((C * V_s * A⁻¹)ᵀ * H).trace := by rw [hT1]; simp only [Matrix.mul_assoc]
  have h2 : (C * (V_s * A⁻¹ * Hᵀ)).trace = ((C * V_s * A⁻¹)ᵀ * H).trace := by
    calc (C * (V_s * A⁻¹ * Hᵀ)).trace
        = ((C * (V_s * A⁻¹ * Hᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (H * (A⁻¹ * V_sᵀ * C)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAis.eq, hC.eq,
              Matrix.mul_assoc]
      _ = ((C * V_s * A⁻¹)ᵀ * H).trace := by rw [Matrix.trace_mul_comm, hT1]
  have h3a : (C * (V_s * (A⁻¹ * (Hᵀ * Γ * V_s) * A⁻¹) * V_sᵀ)).trace =
      ((Γ * V_s * A⁻¹ * V_sᵀ * C * V_s * A⁻¹)ᵀ * H).trace := by
    calc (C * (V_s * (A⁻¹ * (Hᵀ * Γ * V_s) * A⁻¹) * V_sᵀ)).trace
        = ((C * (V_s * (A⁻¹ * (Hᵀ * Γ * V_s) * A⁻¹) * V_sᵀ))ᵀ).trace :=
            (Matrix.trace_transpose _).symm
      _ = ((V_s * A⁻¹ * V_sᵀ * Γ * H) * (A⁻¹ * V_sᵀ * C)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAis.eq, hC.eq, hΓs.eq,
              Matrix.mul_assoc]
      _ = ((Γ * V_s * A⁻¹ * V_sᵀ * C * V_s * A⁻¹)ᵀ * H).trace := by
            rw [Matrix.trace_mul_comm, hT3]; simp only [Matrix.mul_assoc]
  have h3b : (C * (V_s * (A⁻¹ * (V_sᵀ * Γ * H) * A⁻¹) * V_sᵀ)).trace =
      ((Γ * V_s * A⁻¹ * V_sᵀ * C * V_s * A⁻¹)ᵀ * H).trace := by
    calc (C * (V_s * (A⁻¹ * (V_sᵀ * Γ * H) * A⁻¹) * V_sᵀ)).trace
        = ((C * V_s * A⁻¹ * V_sᵀ * Γ * H) * (A⁻¹ * V_sᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Γ * V_s * A⁻¹ * V_sᵀ * C * V_s * A⁻¹)ᵀ * H).trace := by
            rw [Matrix.trace_mul_comm, hT3]; simp only [Matrix.mul_assoc]
  have hFactor : Γ * gammaOrthProj Γ V_s * C * V_s * A⁻¹ =
      C * V_s * A⁻¹ - Γ * V_s * A⁻¹ * V_sᵀ * C * V_s * A⁻¹ := by
    rw [gammaOrthProj_def, Matrix.mul_sub, hΓmul, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.one_mul]
    simp only [A, Matrix.mul_assoc]
  have hsplit : C * (V_s * (A⁻¹ * (Hᵀ * Γ * V_s + V_sᵀ * Γ * H) * A⁻¹) * V_sᵀ) =
      C * (V_s * (A⁻¹ * (Hᵀ * Γ * V_s) * A⁻¹) * V_sᵀ) +
        C * (V_s * (A⁻¹ * (V_sᵀ * Γ * H) * A⁻¹) * V_sᵀ) := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hFactor, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, dGammaOrthProj_def,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, hsplit, Matrix.trace_add, h1, h2, h3a, h3b]
  ring

/-- Trace pairing functional $H \mapsto \mathrm{Tr}[G^\top H]$ under `Matrix.Norms.Operator`. -/
def traceInnerCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (Gᵀ * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r H ↦ by simp [Matrix.mul_smul, Matrix.trace_smul] }

@[simp]
theorem traceInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G H : Matrix m n ℝ) : traceInnerCLM G H = (Gᵀ * H).trace := by rfl

/-- Left-annihilation $V_s^\top \Gamma P_s(V_s) = 0$ whenever $\Gamma$ and $V_s^\top \Gamma V_s$
are invertible. -/
theorem transpose_mul_gamma_mul_gammaOrthProj {Γ : Matrix κ κ ℝ} {V_s : Matrix κ κ₁ ℝ}
    (hΓu : IsUnit Γ) (hA : IsUnit (V_sᵀ * Γ * V_s)) :
    V_sᵀ * Γ * gammaOrthProj Γ V_s = 0 := by
  have hΓmul : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓu)
  have hAmul : (V_sᵀ * Γ * V_s) * (V_sᵀ * Γ * V_s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  rw [gammaOrthProj_def, Matrix.mul_sub, Matrix.mul_assoc V_sᵀ Γ Γ⁻¹, hΓmul, Matrix.mul_one]
  have h2 : V_sᵀ * Γ * (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) = V_sᵀ := by
    calc V_sᵀ * Γ * (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ)
        = ((V_sᵀ * Γ * V_s) * (V_sᵀ * Γ * V_s)⁻¹) * V_sᵀ := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix κ₁ κ₁ ℝ) * V_sᵀ := by rw [hAmul]
      _ = V_sᵀ := Matrix.one_mul _
  rw [h2, sub_self]

section Gradients

variable (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
  (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
  (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ)

/-- Symmetrized integrated operator $A(V_s) = \int \mathrm{Sym}(W_s(x))\,\mathrm{d}\pi^{(\alpha)}$
(`eq:sec:opt:nepv:A`). -/
def outputDiagA (V_s : Matrix κ κ₁ ℝ) : Matrix κ κ ℝ :=
  matrixIntegral (temperedPosterior π₀ Γ G y_dag α) fun x ↦
    symmPart (alphaOutputIntegrandW Γ G y_dag J α V_s x)

theorem outputDiagA_def (V_s : Matrix κ κ₁ ℝ) :
    outputDiagA π₀ Γ G y_dag J α V_s =
      matrixIntegral (temperedPosterior π₀ Γ G y_dag α) fun x ↦
        symmPart (alphaOutputIntegrandW Γ G y_dag J α V_s x) := by rfl

theorem isSymm_outputDiagA (V_s : Matrix κ κ₁ ℝ) :
    (outputDiagA π₀ Γ G y_dag J α V_s).IsSymm :=
  isSymm_matrixIntegral _ fun _ ↦ isSymm_symmPart _

/-- Ambient Euclidean gradient $\nabla_{V_s} J(V_s) =
-4 \Gamma P_s A(V_s) V_s (V_s^\top \Gamma V_s)^{-1}$ (`eq:diag:nabla`). -/
def outputEuclidGrad (V_s : Matrix κ κ₁ ℝ) : Matrix κ κ₁ ℝ :=
  (-4 : ℝ) • (Γ * gammaOrthProj Γ V_s * outputDiagA π₀ Γ G y_dag J α V_s * V_s *
    (V_sᵀ * Γ * V_s)⁻¹)

theorem outputEuclidGrad_def (V_s : Matrix κ κ₁ ℝ) :
    outputEuclidGrad π₀ Γ G y_dag J α V_s =
      (-4 : ℝ) • (Γ * gammaOrthProj Γ V_s * outputDiagA π₀ Γ G y_dag J α V_s * V_s *
        (V_sᵀ * Γ * V_s)⁻¹) := by rfl

/-- Grassmann Riemannian gradient $\mathrm{grad}_{\mathrm{Gr}} J(V_s) =
(I - V_s V_s^\top) \nabla_{V_s} J(V_s)$ (`eq:diag:gradGr`). -/
def outputGrassmannGrad (V_s : Matrix κ κ₁ ℝ) : Matrix κ κ₁ ℝ :=
  ((1 : Matrix κ κ ℝ) - V_s * V_sᵀ) * outputEuclidGrad π₀ Γ G y_dag J α V_s

theorem outputGrassmannGrad_def (V_s : Matrix κ κ₁ ℝ) :
    outputGrassmannGrad π₀ Γ G y_dag J α V_s =
      ((1 : Matrix κ κ ℝ) - V_s * V_sᵀ) * outputEuclidGrad π₀ Γ G y_dag J α V_s := by rfl

private lemma outputObjectiveJ_eq_quad (V_s : Matrix κ κ₁ ℝ)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix Γ y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ Γ G y_dag α)) :
    outputObjectiveJ π₀ Γ G y_dag J α V_s =
      ∑ p : κ × κ × κ × κ,
        (∫ x, (J x * (J x)ᵀ) p.1 p.2.2.2 *
          temperedKernelMatrix Γ y_dag (G x) α p.2.2.1 p.2.1
          ∂temperedPosterior π₀ Γ G y_dag α) *
          gammaOrthProj Γ V_s p.2.2.2 p.2.2.1 * gammaOrthProj Γ V_s p.2.1 p.1 := by
  set μ := temperedPosterior π₀ Γ G y_dag α
  set P := gammaOrthProj Γ V_s
  set M := fun x ↦ temperedKernelMatrix Γ y_dag (G x) α
  have hEntry : ∀ i : ι, (fun x ↦ ((J x)ᵀ * P * M x * P * J x) i i) =
      fun x ↦ ∑ p : κ × κ × κ × κ,
        (P p.2.2.2 p.2.2.1 * P p.2.1 p.1) * (J x p.2.2.2 i * M x p.2.2.1 p.2.1 * J x p.1 i) := by
    intro i; funext x
    simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have h1 : ∀ i : ι, ∫ x, ((J x)ᵀ * P * M x * P * J x) i i ∂μ =
      ∑ p : κ × κ × κ × κ, (P p.2.2.2 p.2.2.1 * P p.2.1 p.1) *
        ∫ x, J x p.2.2.2 i * M x p.2.2.1 p.2.1 * J x p.1 i ∂μ := fun i ↦ by
    rw [hEntry i]
    have hS := integral_finset_sum_real Finset.univ fun (p : κ × κ × κ × κ) _ ↦
      (hInt i p.2.2.2 p.2.2.1 p.2.1 p.1).const_mul (P p.2.2.2 p.2.2.1 * P p.2.1 p.1)
    exact hS.2.trans (Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _)
  rw [outputObjectiveJ_def, Matrix.trace]
  simp only [Matrix.diag, matrixIntegral_apply]
  change ∑ i : ι, ∫ x, ((J x)ᵀ * P * M x * P * J x) i i ∂μ = _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_sum,
    ← (integral_finset_sum_real Finset.univ fun i _ ↦ hInt i p.2.2.2 p.2.2.1 p.2.1 p.1).2]
  have hsum : (fun x ↦ ∑ i : ι, J x p.2.2.2 i * M x p.2.2.1 p.2.1 * J x p.1 i) =
      fun x ↦ (J x * (J x)ᵀ) p.1 p.2.2.2 * M x p.2.2.1 p.2.1 := by
    funext x; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- Directional derivative identity $2 \mathrm{Tr}[A(V_s) D_{V_s} P_s[H]] =
\mathrm{Tr}[(\nabla_{V_s} J(V_s))^\top H]$. -/
theorem traceInnerCLM_outputEuclidGrad_eq_two_mul_trace {Γ : Matrix κ κ ℝ} (hΓs : Γ.IsSymm)
    (hΓu : IsUnit Γ) (V_s H : Matrix κ κ₁ ℝ) :
    traceInnerCLM (outputEuclidGrad π₀ Γ G y_dag J α V_s) H =
      2 * (outputDiagA π₀ Γ G y_dag J α V_s * dGammaOrthProj Γ V_s H).trace := by
  rw [traceInnerCLM_apply, outputEuclidGrad_def, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul,
    trace_mul_dGammaOrthProj hΓs hΓu (isSymm_outputDiagA π₀ Γ G y_dag J α V_s) V_s H]
  ring

/-- Fréchet derivative of `outputObjectiveJ` verifying `eq:diag:nabla`. -/
theorem hasFDerivAt_outputObjectiveJ {Γ : Matrix κ κ ℝ} (hΓs : Γ.IsSymm) (hΓu : IsUnit Γ)
    {V_s : Matrix κ κ₁ ℝ} (hA : IsUnit (V_sᵀ * Γ * V_s))
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix Γ y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ Γ G y_dag α)) :
    HasFDerivAt (outputObjectiveJ π₀ Γ G y_dag J α)
      (traceInnerCLM (outputEuclidGrad π₀ Γ G y_dag J α V_s)) V_s := by
  set μ := temperedPosterior π₀ Γ G y_dag α
  set M := fun x ↦ temperedKernelMatrix Γ y_dag (G x) α
  set T : κ × κ × κ × κ → ℝ :=
    fun p ↦ ∫ x, (J x * (J x)ᵀ) p.1 p.2.2.2 * M x p.2.2.1 p.2.1 ∂μ
  rw [show outputObjectiveJ π₀ Γ G y_dag J α = fun V : Matrix κ κ₁ ℝ ↦
      ∑ p : κ × κ × κ × κ, T p * gammaOrthProj Γ V p.2.2.2 p.2.2.1 * gammaOrthProj Γ V p.2.1 p.1
    from funext fun V ↦ outputObjectiveJ_eq_quad π₀ Γ G y_dag J α V hInt]
  have hEntry : ∀ a b : κ, HasFDerivAt (fun V : Matrix κ κ₁ ℝ ↦ gammaOrthProj Γ V a b)
      ((entryEvalCLM (m := κ) (n := κ) a b).comp (dGammaOrthProjCLM Γ V_s)) V_s := fun a b ↦
    (entryEvalCLM (m := κ) (n := κ) a b).hasFDerivAt.comp V_s (hasFDerivAt_gammaOrthProj Γ hA)
  have hSum : HasFDerivAt (fun V : Matrix κ κ₁ ℝ ↦ ∑ p : κ × κ × κ × κ,
        T p * gammaOrthProj Γ V p.2.2.2 p.2.2.1 * gammaOrthProj Γ V p.2.1 p.1)
      (∑ p : κ × κ × κ × κ,
        ((T p * gammaOrthProj Γ V_s p.2.2.2 p.2.2.1) •
            ((entryEvalCLM (m := κ) (n := κ) p.2.1 p.1).comp (dGammaOrthProjCLM Γ V_s)) +
          gammaOrthProj Γ V_s p.2.1 p.1 • (T p •
            ((entryEvalCLM (m := κ) (n := κ) p.2.2.2 p.2.2.1).comp (dGammaOrthProjCLM Γ V_s)))))
      V_s :=
    HasFDerivAt.fun_sum fun p _ ↦
      ((hEntry p.2.2.2 p.2.2.1).const_mul (T p)).fun_mul (hEntry p.2.1 p.1)
  refine hSum.congr_fderiv ?_
  ext H
  rw [traceInnerCLM_outputEuclidGrad_eq_two_mul_trace π₀ G y_dag J α hΓs hΓu V_s H]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    dGammaOrthProjCLM_apply, entryEvalCLM_apply, smul_eq_mul, Finset.sum_add_distrib]
  set D := dGammaOrthProj Γ V_s H
  set P := gammaOrthProj Γ V_s
  have hWint := fun d c ↦ integrable_and_integral_CQM hInt P d c
  let invP : (κ × κ × κ × κ) ≃ (κ × κ × κ × κ) :=
    { toFun := fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1)
      invFun := fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hT_symm : ∀ p : κ × κ × κ × κ, T (invP p) = T p := fun p ↦
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [invP, Equiv.coe_fn_mk]
      have hC : (J x * (J x)ᵀ) p.2.2.2 p.1 = (J x * (J x)ᵀ) p.1 p.2.2.2 := by
        have hs : (J x * (J x)ᵀ).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
        exact congr_fun (congr_fun hs.eq p.1) p.2.2.2
      have hM : M x p.2.1 p.2.2.1 = M x p.2.2.1 p.2.1 :=
        congr_fun (congr_fun (isSymm_temperedKernelMatrix hΓs y_dag (G x) α).eq p.2.2.1) p.2.1
      rw [hC, hM])
  have hPs : ∀ a b, P a b = P b a := fun a b ↦
    (congr_fun (congr_fun (isSymm_gammaOrthProj hΓs V_s).eq a) b).symm
  have hS1 : (∑ p : κ × κ × κ × κ, T p * P p.2.2.2 p.2.2.1 * D p.2.1 p.1) =
      ∑ d : κ, ∑ c : κ, (∫ x, (J x * (J x)ᵀ * P * M x) d c ∂μ) * D c d := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [(hWint d c).2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
  have hS2 : (∑ p : κ × κ × κ × κ, P p.2.1 p.1 * (T p * D p.2.2.2 p.2.2.1)) =
      ∑ d : κ, ∑ c : κ, (∫ x, (J x * (J x)ᵀ * P * M x) c d ∂μ) * D c d := by
    refine (Fintype.sum_equiv invP (fun p ↦ P p.2.1 p.1 * (T p * D p.2.2.2 p.2.2.1))
      (fun p ↦ T p * P p.2.2.2 p.2.2.1 * D p.1 p.2.1) fun p ↦ by
        rw [hT_symm p]
        simp only [invP, Equiv.coe_fn_mk]
        rw [hPs p.2.1 p.1]; ring).trans ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [(hWint c d).2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
  rw [hS1, hS2, Matrix.trace, outputDiagA_def]
  simp only [Matrix.diag]
  conv_rhs => arg 2; arg 2; ext d; rw [Matrix.mul_apply]
  simp only [matrixIntegral_apply, symmPart_apply, alphaOutputIntegrandW_def]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change _ = 2 * ((∫ x, 2⁻¹ * ((J x * (J x)ᵀ * P * M x) d c +
    (J x * (J x)ᵀ * P * M x) c d) ∂μ) * D c d)
  rw [integral_const_mul, integral_add (hWint d c).1 (hWint c d).1]
  ring

/-- The Euclidean gradient is horizontal: $V_s^\top \nabla_{V_s} J(V_s) = 0$. -/
theorem transpose_mul_outputEuclidGrad_eq_zero {Γ : Matrix κ κ ℝ} (hΓu : IsUnit Γ)
    {V_s : Matrix κ κ₁ ℝ} (hA : IsUnit (V_sᵀ * Γ * V_s)) :
    V_sᵀ * outputEuclidGrad π₀ Γ G y_dag J α V_s = 0 := by
  rw [outputEuclidGrad_def, Matrix.mul_smul]
  calc (-4 : ℝ) • (V_sᵀ * (Γ * gammaOrthProj Γ V_s * outputDiagA π₀ Γ G y_dag J α V_s *
        V_s * (V_sᵀ * Γ * V_s)⁻¹))
      = (-4 : ℝ) • ((V_sᵀ * Γ * gammaOrthProj Γ V_s) * (outputDiagA π₀ Γ G y_dag J α V_s *
          V_s * (V_sᵀ * Γ * V_s)⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [transpose_mul_gamma_mul_gammaOrthProj hΓu hA, Matrix.zero_mul, smul_zero]

/-- Since $V_s^\top \nabla_{V_s} J(V_s) = 0$, the Grassmann gradient equals the Euclidean gradient.
-/
theorem outputGrassmannGrad_eq_outputEuclidGrad {Γ : Matrix κ κ ℝ} (hΓu : IsUnit Γ)
    {V_s : Matrix κ κ₁ ℝ} (hA : IsUnit (V_sᵀ * Γ * V_s)) :
    outputGrassmannGrad π₀ Γ G y_dag J α V_s = outputEuclidGrad π₀ Γ G y_dag J α V_s := by
  rw [outputGrassmannGrad_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    transpose_mul_outputEuclidGrad_eq_zero π₀ G y_dag J α hΓu hA, Matrix.mul_zero, sub_zero]

/-- Comparison with the canonical Stiefel Riemannian gradient: since $V_s^\top \nabla_{V_s} J = 0$,
`outputGrassmannGrad` equals `Matrix.stiefelCanonicalGrad V_s (outputEuclidGrad ...)`. -/
theorem outputGrassmannGrad_eq_stiefelCanonicalGrad {Γ : Matrix κ κ ℝ} (hΓu : IsUnit Γ)
    {V_s : Matrix κ κ₁ ℝ} (hA : IsUnit (V_sᵀ * Γ * V_s)) :
    outputGrassmannGrad π₀ Γ G y_dag J α V_s =
      Matrix.stiefelCanonicalGrad V_s (outputEuclidGrad π₀ Γ G y_dag J α V_s) := by
  have hHorizT : (outputEuclidGrad π₀ Γ G y_dag J α V_s)ᵀ * V_s = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose (transpose_mul_outputEuclidGrad_eq_zero π₀ G y_dag J α hΓu hA)
  rw [outputGrassmannGrad_eq_outputEuclidGrad π₀ G y_dag J α hΓu hA,
    Matrix.stiefelCanonicalGrad_def, Matrix.mul_assoc, hHorizT, Matrix.mul_zero, sub_zero]

end Gradients

end ManifoldCalculus

/-! ### 2. Incremental optimization (`sec:opt:incr`) -/

section IncrementalOpt

/-- Column-appended matrix $[V_{\mathrm{prev}}\; v] \in \mathbb{R}^{\kappa \times (\kappa_1 \oplus
\mathrm{Unit})}$. -/
def appendColVec {κ κ₁ : Type*} (V_prev : Matrix κ κ₁ ℝ) (v : EuclideanSpace ℝ κ) :
    Matrix κ (κ₁ ⊕ Unit) ℝ :=
  Matrix.fromCols V_prev (Matrix.of fun i (_ : Unit) ↦ v i)

theorem appendColVec_def {κ κ₁ : Type*} (V_prev : Matrix κ κ₁ ℝ) (v : EuclideanSpace ℝ κ) :
    appendColVec V_prev v = Matrix.fromCols V_prev (Matrix.of fun i (_ : Unit) ↦ v i) := by rfl

@[simp]
theorem appendColVec_apply_inl {κ κ₁ : Type*} (V_prev : Matrix κ κ₁ ℝ) (v : EuclideanSpace ℝ κ)
    (i : κ) (j : κ₁) : appendColVec V_prev v i (Sum.inl j) = V_prev i j := by rfl

@[simp]
theorem appendColVec_apply_inr {κ κ₁ : Type*} (V_prev : Matrix κ κ₁ ℝ) (v : EuclideanSpace ℝ κ)
    (i : κ) (u : Unit) : appendColVec V_prev v i (Sum.inr u) = v i := by rfl

/-- Incremental reduced basis $[\widetilde V_{s-1}\; \widetilde V_\perp u_s]$ (`sec:opt:incr`). -/
def incrBasis {κ κ₁ κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ) (u : EuclideanSpace ℝ κ₂) :
    Matrix κ (κ₁ ⊕ Unit) ℝ :=
  appendColVec V_prev (V_perp.toEuclideanLin u)

theorem incrBasis_def {κ κ₁ κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ) (u : EuclideanSpace ℝ κ₂) :
    incrBasis V_prev V_perp u = appendColVec V_prev (V_perp.toEuclideanLin u) := by rfl

/-- Appending $\widetilde V_\perp u$ with $\|u\| = 1$ preserves column orthonormality
(`eq:sec:opt:incr:argmin-u`). -/
theorem isHalfOrthogonal_incr {κ κ₁ κ₂ : Type*} [Fintype κ] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] {V_prev : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    {u : EuclideanSpace ℝ κ₂} (hPrev : IsHalfOrthogonal V_prev) (hPerp : IsHalfOrthogonal V_perp)
    (hOrth : V_prevᵀ * V_perp = 0) (hu : ‖u‖ = 1) :
    IsHalfOrthogonal (incrBasis V_prev V_perp u) := by
  rw [isHalfOrthogonal_iff]
  have hPrev' : V_prevᵀ * V_prev = 1 := (isHalfOrthogonal_iff V_prev).mp hPrev
  have hPerp' : V_perpᵀ * V_perp = 1 := (isHalfOrthogonal_iff V_perp).mp hPerp
  have hu2 : ∑ k : κ₂, u k * u k = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct] at hsq
  have hVu : ∀ i : κ, (V_perp.toEuclideanLin u) i = ∑ k : κ₂, V_perp i k * u k := fun i ↦ by
    change (V_perp *ᵥ u.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  ext j₁ j₂
  rcases j₁ with a | ⟨⟩ <;> rcases j₂ with b | ⟨⟩
  · simpa [incrBasis_def, Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hPrev' a) b
  · simp only [incrBasis_def, Matrix.mul_apply, Matrix.transpose_apply, appendColVec_apply_inl,
      appendColVec_apply_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte, hVu]
    calc ∑ i : κ, V_prev i a * ∑ k : κ₂, V_perp i k * u k
        = ∑ k : κ₂, (V_prevᵀ * V_perp) a k * u k := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [hOrth]
  · simp only [incrBasis_def, Matrix.mul_apply, Matrix.transpose_apply, appendColVec_apply_inl,
      appendColVec_apply_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte, hVu]
    calc ∑ i : κ, (∑ k : κ₂, V_perp i k * u k) * V_prev i b
        = ∑ k : κ₂, (V_prevᵀ * V_perp) b k * u k := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [hOrth]
  · simp only [incrBasis_def, Matrix.mul_apply, Matrix.transpose_apply, appendColVec_apply_inr,
      Matrix.one_apply, ↓reduceIte, hVu]
    calc ∑ i : κ, (∑ k : κ₂, V_perp i k * u k) * ∑ l : κ₂, V_perp i l * u l
        = ∑ k : κ₂, ∑ l : κ₂, ((V_perpᵀ * V_perp) k l) * (u k * u l) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ k : κ₂, u k * u k := by
            rw [hPerp']; exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.one_apply]
      _ = 1 := hu2

/-- Base case $s - 1 = 0$: for an empty prefix $V_{\mathrm{prev}} \in \mathbb{R}^{\kappa \times 0}$,
$\widetilde V_\perp = I$ satisfies all incremental orthogonality hypotheses. -/
theorem isHalfOrthogonal_empty_compl {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V_prev : Matrix κ (Fin 0) ℝ) :
    IsHalfOrthogonal V_prev ∧ IsHalfOrthogonal (1 : Matrix κ κ ℝ) ∧
      V_prevᵀ * (1 : Matrix κ κ ℝ) = 0 :=
  ⟨by rw [isHalfOrthogonal_iff]; ext i; exact Fin.elim0 i,
   by rw [isHalfOrthogonal_iff, Matrix.transpose_one, Matrix.one_mul],
   by ext i; exact Fin.elim0 i⟩

private def incrLinCLM {κ κ₁ κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂] (V_perp : Matrix κ κ₂ ℝ) :
    EuclideanSpace ℝ κ₂ →L[ℝ] Matrix κ (κ₁ ⊕ Unit) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ appendColVec (0 : Matrix κ κ₁ ℝ) (V_perp.toEuclideanLin h)
      map_add' := fun _ _ ↦ by ext i j; cases j <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext i j; cases j <;> simp [map_smul] }

section IncrGradients

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
  [Fintype κ₂] [DecidableEq κ₂] (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
  (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
  (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ)

/-- Incremental Euclidean gradient $\nabla_{u_s} J([\widetilde V_{s-1}\; \widetilde V_\perp u_s]) =
\widetilde V_\perp^\top (\nabla_V J) e_s$ (`eq:sec:opt:incr:nabla`). -/
def incrEuclidGrad (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ) (u : EuclideanSpace ℝ κ₂) :
    EuclideanSpace ℝ κ₂ :=
  V_perpᵀ.toEuclideanLin
    (WithLp.toLp 2 (outputEuclidGrad π₀ Γ G y_dag J α (incrBasis V_prev V_perp u) *ᵥ
      Pi.single (Sum.inr ()) (1 : ℝ)))

theorem incrEuclidGrad_def (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ)
    (u : EuclideanSpace ℝ κ₂) :
    incrEuclidGrad π₀ Γ G y_dag J α V_prev V_perp u =
      V_perpᵀ.toEuclideanLin
        (WithLp.toLp 2 (outputEuclidGrad π₀ Γ G y_dag J α (incrBasis V_prev V_perp u) *ᵥ
          Pi.single (Sum.inr ()) (1 : ℝ))) := by rfl

/-- Incremental Grassmann gradient $\mathrm{grad}_{\mathrm{Gr}} J = (I - u_s u_s^\top)
\nabla_{u_s} J$ (`eq:sec:opt:incr:grad`). -/
def incrGrassmannGrad (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ) (u : EuclideanSpace ℝ κ₂) :
    EuclideanSpace ℝ κ₂ :=
  ((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u).toEuclideanLin
    (incrEuclidGrad π₀ Γ G y_dag J α V_prev V_perp u)

theorem incrGrassmannGrad_def (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ)
    (u : EuclideanSpace ℝ κ₂) :
    incrGrassmannGrad π₀ Γ G y_dag J α V_prev V_perp u =
      ((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u).toEuclideanLin
        (incrEuclidGrad π₀ Γ G y_dag J α V_prev V_perp u) := by rfl

/-- Incremental chain rule verifying `eq:sec:opt:incr:nabla`. -/
theorem hasFDerivAt_outputObjectiveJ_incr {Γ : Matrix κ κ ℝ} (hΓs : Γ.IsSymm) (hΓu : IsUnit Γ)
    (V_prev : Matrix κ κ₁ ℝ) (V_perp : Matrix κ κ₂ ℝ) {u : EuclideanSpace ℝ κ₂}
    (hA : IsUnit ((incrBasis V_prev V_perp u)ᵀ * Γ * incrBasis V_prev V_perp u))
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix Γ y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ Γ G y_dag α)) :
    HasFDerivAt (fun w ↦ outputObjectiveJ π₀ Γ G y_dag J α (incrBasis V_prev V_perp w))
      (innerSL ℝ (incrEuclidGrad π₀ Γ G y_dag J α V_prev V_perp u)) u := by
  have hAff : incrBasis V_prev V_perp =
      fun w ↦ appendColVec V_prev 0 + incrLinCLM (κ₁ := κ₁) V_perp w := by
    funext w; ext i j; cases j <;> simp [incrBasis_def, incrLinCLM]
  have hIncr : HasFDerivAt (incrBasis V_prev V_perp) (incrLinCLM (κ₁ := κ₁) V_perp) u := by
    rw [hAff]
    exact ((hasFDerivAt_const (appendColVec V_prev (0 : EuclideanSpace ℝ κ)) u).fun_add
      (incrLinCLM (κ₁ := κ₁) V_perp).hasFDerivAt).congr_fderiv (zero_add _)
  refine ((hasFDerivAt_outputObjectiveJ π₀ G y_dag J α hΓs hΓu hA hInt).comp u hIncr).congr_fderiv
    ?_
  ext h
  set M := outputEuclidGrad π₀ Γ G y_dag J α (incrBasis V_prev V_perp u)
  change (Mᵀ * appendColVec (0 : Matrix κ κ₁ ℝ) (V_perp.toEuclideanLin h)).trace =
    ⟪V_perpᵀ.toEuclideanLin (WithLp.toLp 2 (M *ᵥ Pi.single (Sum.inr ()) (1 : ℝ))), h⟫_ℝ
  rw [Matrix.trace, Fintype.sum_sum_type]
  have hLeft : (∑ k : κ₁, (Mᵀ * appendColVec (0 : Matrix κ κ₁ ℝ) (V_perp.toEuclideanLin h)).diag
      (Sum.inl k)) = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.diag, Matrix.mul_apply]
  rw [hLeft, zero_add, Finset.univ_unique, Finset.sum_singleton]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, appendColVec_apply_inr,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hVh : ∀ i : κ, (V_perp.toEuclideanLin h) i = ∑ k : κ₂, V_perp i k * h k := fun i ↦ by
    change (V_perp *ᵥ h.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  have hCol : ∀ i : κ, (M *ᵥ Pi.single (Sum.inr ()) (1 : ℝ)) i = M i (Sum.inr ()) := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hVg : ∀ k : κ₂,
      (V_perpᵀ.toEuclideanLin (WithLp.toLp 2 (M *ᵥ Pi.single (Sum.inr ()) (1 : ℝ)))) k =
        ∑ i : κ, V_perp i k * M i (Sum.inr ()) := fun k ↦ by
    change ∑ i : κ, V_perpᵀ k i * (M *ᵥ Pi.single (Sum.inr ()) (1 : ℝ)) i = _
    simp_rw [Matrix.transpose_apply, hCol]
  simp_rw [hVg, hVh, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end IncrGradients

end IncrementalOpt

/-! ### 3. NEPv and SCF formulation (`sec:opt:nepv`) -/

section NEPvAndSCF

private lemma appendColVec_mul_transpose {κ κ₁ : Type*} [Fintype κ₁]
    (V_prev : Matrix κ κ₁ ℝ) (v : EuclideanSpace ℝ κ) :
    appendColVec V_prev v * (appendColVec V_prev v)ᵀ = V_prev * V_prevᵀ + vecOuter v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, vecOuter_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, appendColVec_apply_inl,
    appendColVec_apply_inr]

/-- Projection pull-back $\widetilde V_\perp^\top P_s = (I - u_s u_s^\top) \widetilde V_\perp^\top$
(`main.tex:1391`). -/
theorem transpose_mul_gammaOrthProj_incr {κ κ₁ κ₂ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {V_prev : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} {u : EuclideanSpace ℝ κ₂}
    (hPrev : IsHalfOrthogonal V_prev) (hPerp : IsHalfOrthogonal V_perp)
    (hOrth : V_prevᵀ * V_perp = 0) (hu : ‖u‖ = 1) :
    V_perpᵀ * gammaOrthProj 1 (incrBasis V_prev V_perp u) =
      ((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u) * V_perpᵀ := by
  have hIncr := isHalfOrthogonal_incr hPrev hPerp hOrth hu
  have hOrthT : V_perpᵀ * V_prev = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hOrth
  have hOuter : vecOuter (V_perp.toEuclideanLin u) (V_perp.toEuclideanLin u) =
      V_perp * vecOuter u u * V_perpᵀ := by
    rw [mul_vecOuter, vecOuter_mul, Matrix.transpose_transpose]
  rw [gammaOrthProj_one hIncr, incrBasis_def, appendColVec_mul_transpose, hOuter,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc V_perpᵀ V_prev V_prevᵀ,
    hOrthT, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V_perpᵀ, ← Matrix.mul_assoc V_perpᵀ,
    (isHalfOrthogonal_iff V_perp).mp hPerp, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]

section NEPvGeneral

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
  [Fintype κ₂] [DecidableEq κ₂] (π₀ : Measure (EuclideanSpace ℝ ι))
  (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
  (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ)

/-- General stationarity condition (`eq:sec:opt:nepv:stationary`). -/
theorem outputStationary_iff_nepv_general (Γ : Matrix κ κ ℝ) {V_s : Matrix κ κ₁ ℝ}
    (hV : IsHalfOrthogonal V_s) :
    outputGrassmannGrad π₀ Γ G y_dag J α V_s = 0 ↔
      ∃ Λ_hat : Matrix κ₁ κ₁ ℝ,
        Γ * gammaOrthProj Γ V_s * outputDiagA π₀ Γ G y_dag J α V_s * V_s *
          (V_sᵀ * Γ * V_s)⁻¹ = V_s * Λ_hat := by
  rw [outputGrassmannGrad_def, outputEuclidGrad_def, Matrix.mul_smul, smul_eq_zero]
  set M := Γ * gammaOrthProj Γ V_s * outputDiagA π₀ Γ G y_dag J α V_s * V_s *
    (V_sᵀ * Γ * V_s)⁻¹
  have h4 : (-4 : ℝ) ≠ 0 := by norm_num
  simp only [h4, false_or]
  constructor
  · intro h0
    refine ⟨V_sᵀ * M, ?_⟩
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_zero] at h0; exact h0
  · rintro ⟨Λ_hat, hM⟩
    rw [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V_sᵀ V_s Λ_hat,
      (isHalfOrthogonal_iff V_s).mp hV, Matrix.one_mul, sub_self]

/-- General trace identity $J(V_s) = \mathrm{Tr}[P_s A(V_s)]$ for symmetric $\Gamma$. -/
theorem outputObjectiveJ_eq_trace_gammaOrthProj_mul_outputDiagA {Γ : Matrix κ κ ℝ}
    (hΓs : Γ.IsSymm) (V_s : Matrix κ κ₁ ℝ)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix Γ y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ Γ G y_dag α)) :
    outputObjectiveJ π₀ Γ G y_dag J α V_s =
      (gammaOrthProj Γ V_s * outputDiagA π₀ Γ G y_dag J α V_s).trace := by
  set μ := temperedPosterior π₀ Γ G y_dag α
  set P := gammaOrthProj Γ V_s
  have hWint := fun d c ↦ integrable_and_integral_CQM hInt P d c
  have hSymmEq : outputDiagA π₀ Γ G y_dag J α V_s =
      symmPart (matrixIntegral μ (alphaOutputIntegrandW Γ G y_dag J α V_s)) := by
    ext d c
    rw [outputDiagA_def, matrixIntegral_apply, symmPart_apply, matrixIntegral_apply,
      matrixIntegral_apply]
    simp_rw [symmPart_apply, alphaOutputIntegrandW_def]
    rw [integral_const_mul, integral_add (hWint d c).1 (hWint c d).1]
  rw [hSymmEq, trace_symmPart_mul _ _ (isSymm_gammaOrthProj hΓs V_s),
    outputObjectiveJ_eq_quad π₀ Γ G y_dag J α V_s hInt, Matrix.trace_mul_comm, Matrix.trace]
  simp only [Fintype.sum_prod_type, Matrix.diag]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [matrixIntegral_apply, alphaOutputIntegrandW_def]
  change _ = (∫ x, (J x * (J x)ᵀ * P * temperedKernelMatrix Γ y_dag (G x) α) d c ∂μ) * P c d
  rw [(hWint d c).2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]

/-- Whitened objective identity (`eq:sec:opt:nepv:J`): for $\Gamma = I$ and $V_s^\top V_s = I$,
$J(V_s) = \mathrm{Tr}[P_s A(V_s)] = \mathrm{Tr}[A(V_s)] - \mathrm{Tr}[V_s^\top A(V_s) V_s]$. -/
theorem outputObjectiveJ_one_eq_trace {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    outputObjectiveJ π₀ 1 G y_dag J α V_s =
        (gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s).trace ∧
      outputObjectiveJ π₀ 1 G y_dag J α V_s =
        (outputDiagA π₀ 1 G y_dag J α V_s).trace -
          (V_sᵀ * outputDiagA π₀ 1 G y_dag J α V_s * V_s).trace := by
  have h1 := outputObjectiveJ_eq_trace_gammaOrthProj_mul_outputDiagA π₀ G y_dag J α
    Matrix.isSymm_one V_s hInt
  refine ⟨h1, ?_⟩
  rw [h1, gammaOrthProj_one hV, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  congr 1; rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Objective evaluation at an NEPv solution $A(V_s) V_s = V_s \Lambda$
(`eq:sec:opt:nepv:opt-nepv`). -/
theorem outputObjectiveJ_one_eq_of_nepv {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    {Λ : Matrix κ₁ κ₁ ℝ} (hΛ : outputDiagA π₀ 1 G y_dag J α V_s * V_s = V_s * Λ)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    outputObjectiveJ π₀ 1 G y_dag J α V_s =
      (outputDiagA π₀ 1 G y_dag J α V_s).trace - Λ.trace := by
  rw [(outputObjectiveJ_one_eq_trace π₀ G y_dag J α hV hInt).2, Matrix.mul_assoc, hΛ,
    ← Matrix.mul_assoc, (isHalfOrthogonal_iff V_s).mp hV, Matrix.one_mul]

/-- Equivalence of Grassmann stationarity and the NEPv condition for $\Gamma = I$
(`eq:sec:opt:nepv:nepv`). -/
theorem nepv_one_iff {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    List.TFAE [
      outputGrassmannGrad π₀ 1 G y_dag J α V_s = 0,
      ∃ Λ_hat : Matrix κ₁ κ₁ ℝ,
        gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s * V_s = V_s * Λ_hat,
      gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s * V_s = 0,
      ∃ Λ : Matrix κ₁ κ₁ ℝ, outputDiagA π₀ 1 G y_dag J α V_s * V_s = V_s * Λ
    ] := by
  have hVtV : V_sᵀ * V_s = 1 := (isHalfOrthogonal_iff V_s).mp hV
  have hP : gammaOrthProj (1 : Matrix κ κ ℝ) V_s = 1 - V_s * V_sᵀ := gammaOrthProj_one hV
  tfae_have 1 ↔ 2 := by
    rw [outputStationary_iff_nepv_general π₀ G y_dag J α 1 hV]
    simp only [Matrix.one_mul, Matrix.mul_one, hVtV, inv_one]
  tfae_have 2 → 3 := by
    rintro ⟨Λ_hat, hEq⟩
    have hL : V_sᵀ * (gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s * V_s) = 0 := by
      rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, hVtV, Matrix.one_mul, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    have hR : V_sᵀ * (V_s * Λ_hat) = Λ_hat := by rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
    have hΛ0 : Λ_hat = 0 := by rw [← hR, ← hEq, hL]
    rw [hEq, hΛ0, Matrix.mul_zero]
  tfae_have 3 → 4 := fun h0 ↦ ⟨V_sᵀ * outputDiagA π₀ 1 G y_dag J α V_s * V_s, by
    rw [hP, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    simpa [Matrix.mul_assoc] using h0⟩
  tfae_have 4 → 2 := fun ⟨Λ, hΛ⟩ ↦ ⟨0, by
    rw [Matrix.mul_zero, hP, Matrix.mul_assoc, hΛ, ← Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, hVtV, Matrix.mul_one, sub_self, Matrix.zero_mul]⟩
  tfae_finish

/-- Right-orthogonal diagonalization of an NEPv solution (`main.tex:1370`). -/
theorem nepv_one_diagonalizable {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    {Λ : Matrix κ₁ κ₁ ℝ} (hΛ : outputDiagA π₀ 1 G y_dag J α V_s * V_s = V_s * Λ) :
    ∃ (Q : Matrix κ₁ κ₁ ℝ) (lam : κ₁ → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ IsHalfOrthogonal (V_s * Q) ∧
      gammaOrthProj 1 (V_s * Q) = gammaOrthProj 1 V_s ∧
      outputDiagA π₀ 1 G y_dag J α (V_s * Q) = outputDiagA π₀ 1 G y_dag J α V_s ∧
      outputDiagA π₀ 1 G y_dag J α (V_s * Q) * (V_s * Q) = (V_s * Q) * Matrix.diagonal lam := by
  have hVtV : V_sᵀ * V_s = 1 := (isHalfOrthogonal_iff V_s).mp hV
  have hΛeq : Λ = V_sᵀ * outputDiagA π₀ 1 G y_dag J α V_s * V_s := by
    calc Λ = 1 * Λ := (Matrix.one_mul _).symm
      _ = V_sᵀ * (V_s * Λ) := by rw [← Matrix.mul_assoc, hVtV]
      _ = V_sᵀ * outputDiagA π₀ 1 G y_dag J α V_s * V_s := by rw [← hΛ, Matrix.mul_assoc]
  have hΛherm : Λ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hΛeq,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_outputDiagA π₀ 1 G y_dag J α V_s).eq, ← Matrix.mul_assoc]
  let Q : Matrix κ₁ κ₁ ℝ := (hΛherm.eigenvectorUnitary : Matrix κ₁ κ₁ ℝ)
  let lam : κ₁ → ℝ := hΛherm.eigenvalues
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hΛherm.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hQQt : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hΛherm.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hVQ : IsHalfOrthogonal (V_s * Q) := by
    rw [isHalfOrthogonal_iff, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V_sᵀ V_s Q,
      hVtV, Matrix.one_mul, hQtQ]
  have hPeq : gammaOrthProj 1 (V_s * Q) = gammaOrthProj 1 V_s := by
    rw [gammaOrthProj_one hVQ, gammaOrthProj_one hV, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Qᵀ V_sᵀ, hQQt, Matrix.one_mul]
  have hAeq : outputDiagA π₀ 1 G y_dag J α (V_s * Q) = outputDiagA π₀ 1 G y_dag J α V_s := by
    rw [outputDiagA_def, outputDiagA_def]; congr 1; funext x
    rw [alphaOutputIntegrandW_def, alphaOutputIntegrandW_def, hPeq]
  have hSpec : Λ = Q * Matrix.diagonal lam * Qᵀ := by
    simpa [Q, lam, Matrix.conjTranspose_eq_transpose_of_trivial, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hΛherm.spectral_theorem
  have hΛQ : Λ * Q = Q * Matrix.diagonal lam := by
    rw [hSpec, Matrix.mul_assoc, Matrix.mul_assoc, hQtQ, Matrix.mul_one]
  refine ⟨Q, lam, hQtQ, hQQt, hVQ, hPeq, hAeq, ?_⟩
  rw [hAeq, ← Matrix.mul_assoc, hΛ, Matrix.mul_assoc, hΛQ, Matrix.mul_assoc]

/-- Complementary-basis NEPv equivalence (`eq:sec:opt:nepv:opt-nepv-compl`). -/
theorem nepv_compl_equiv {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    (hSplit : IsOrthogonalSplit V_s V_perp) :
    (∃ Λ_s : Matrix κ₁ κ₁ ℝ, outputDiagA π₀ 1 G y_dag J α V_s * V_s = V_s * Λ_s) ↔
      (∃ Λ_perp : Matrix κ₂ κ₂ ℝ, outputDiagA π₀ 1 G y_dag J α V_s * V_perp = V_perp * Λ_perp) := by
  set A := outputDiagA π₀ 1 G y_dag J α V_s
  have hAs : A.IsSymm := isSymm_outputDiagA π₀ 1 G y_dag J α V_s
  have h12 : V_sᵀ * V_perp = 0 := (isOrthogonalSplit_iff V_s V_perp).mp hSplit |>.2.2.1
  have h21 : V_perpᵀ * V_s = 0 := hSplit.transpose_mul_symm
  have hSum : V_s * V_sᵀ + V_perp * V_perpᵀ = 1 := hSplit.mul_transpose_add
  constructor
  · rintro ⟨Λ_s, hΛ⟩
    refine ⟨V_perpᵀ * A * V_perp, ?_⟩
    have hCross : V_sᵀ * (A * V_perp) = 0 := by
      calc V_sᵀ * (A * V_perp) = (A * V_s)ᵀ * V_perp := by
              rw [Matrix.transpose_mul, hAs.eq, Matrix.mul_assoc]
        _ = Λ_sᵀ * (V_sᵀ * V_perp) := by rw [hΛ, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h12, Matrix.mul_zero]
    calc A * V_perp = (V_s * V_sᵀ + V_perp * V_perpᵀ) * (A * V_perp) := by
            rw [hSum, Matrix.one_mul]
      _ = V_s * (V_sᵀ * (A * V_perp)) + V_perp * (V_perpᵀ * A * V_perp) := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = V_perp * (V_perpᵀ * A * V_perp) := by rw [hCross, Matrix.mul_zero, zero_add]
  · rintro ⟨Λ_p, hΛ⟩
    refine ⟨V_sᵀ * A * V_s, ?_⟩
    have hCross : V_perpᵀ * (A * V_s) = 0 := by
      calc V_perpᵀ * (A * V_s) = (A * V_perp)ᵀ * V_s := by
              rw [Matrix.transpose_mul, hAs.eq, Matrix.mul_assoc]
        _ = Λ_pᵀ * (V_perpᵀ * V_s) := by rw [hΛ, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h21, Matrix.mul_zero]
    calc A * V_s = (V_s * V_sᵀ + V_perp * V_perpᵀ) * (A * V_s) := by rw [hSum, Matrix.one_mul]
      _ = V_s * (V_sᵀ * A * V_s) + V_perp * (V_perpᵀ * (A * V_s)) := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = V_s * (V_sᵀ * A * V_s) := by rw [hCross, Matrix.mul_zero, add_zero]

/-- Complementary trace objective formula (`eq:sec:opt:nepv:opt-nepv-compl`). -/
theorem outputObjectiveJ_one_eq_compl_trace {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    (hSplit : IsOrthogonalSplit V_s V_perp)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    outputObjectiveJ π₀ 1 G y_dag J α V_s =
        (V_perpᵀ * outputDiagA π₀ 1 G y_dag J α V_s * V_perp).trace ∧
      ∀ Λ_perp : Matrix κ₂ κ₂ ℝ,
        outputDiagA π₀ 1 G y_dag J α V_s * V_perp = V_perp * Λ_perp →
          outputObjectiveJ π₀ 1 G y_dag J α V_s = Λ_perp.trace := by
  have hP : gammaOrthProj 1 V_s = V_perp * V_perpᵀ := by
    rw [gammaOrthProj_one hSplit.halfOrthogonal_left, ← hSplit.mul_transpose_add]; abel
  have h1 : outputObjectiveJ π₀ 1 G y_dag J α V_s =
      (V_perpᵀ * outputDiagA π₀ 1 G y_dag J α V_s * V_perp).trace := by
    rw [(outputObjectiveJ_one_eq_trace π₀ G y_dag J α hSplit.halfOrthogonal_left hInt).1, hP,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  refine ⟨h1, fun Λ_perp hΛ ↦ ?_⟩
  rw [h1, Matrix.mul_assoc, hΛ, ← Matrix.mul_assoc,
    (isHalfOrthogonal_iff V_perp).mp hSplit.halfOrthogonal_right, Matrix.one_mul]

/-- Closed form for the incremental Grassmann gradient when $\Gamma = I$ (`main.tex:1385`). -/
theorem incrGrassmannGrad_one_eq {V_prev : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    {u : EuclideanSpace ℝ κ₂} (hPrev : IsHalfOrthogonal V_prev) (hPerp : IsHalfOrthogonal V_perp)
    (hOrth : V_prevᵀ * V_perp = 0) (hu : ‖u‖ = 1) :
    incrGrassmannGrad π₀ 1 G y_dag J α V_prev V_perp u =
      (-4 : ℝ) • (((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u) * V_perpᵀ *
        gammaOrthProj 1 (incrBasis V_prev V_perp u) *
        outputDiagA π₀ 1 G y_dag J α (incrBasis V_prev V_perp u) * V_perp).toEuclideanLin u := by
  set V_s := incrBasis V_prev V_perp u
  have hIncr := isHalfOrthogonal_incr hPrev hPerp hOrth hu
  have hG : outputEuclidGrad π₀ 1 G y_dag J α V_s =
      (-4 : ℝ) • (gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s * V_s) := by
    rw [outputEuclidGrad_def, Matrix.one_mul, Matrix.mul_one, (isHalfOrthogonal_iff V_s).mp hIncr,
      inv_one, Matrix.mul_one]
  have hCol : V_s *ᵥ Pi.single (Sum.inr ()) (1 : ℝ) = (V_perp.toEuclideanLin u).ofLp := by
    ext i; simp [V_s, incrBasis_def, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [incrGrassmannGrad_def, incrEuclidGrad_def, hG]
  apply WithLp.ofLp_injective 2
  change (((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u) *ᵥ
      (V_perpᵀ *ᵥ (((-4 : ℝ) • (gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s * V_s)) *ᵥ
        Pi.single (Sum.inr ()) (1 : ℝ)))) =
    ((-4 : ℝ) • ((((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u) * V_perpᵀ * gammaOrthProj 1 V_s *
      outputDiagA π₀ 1 G y_dag J α V_s * V_perp) *ᵥ u.ofLp))
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hCol]
  change (-4 : ℝ) • (((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u) *ᵥ
      (V_perpᵀ *ᵥ ((gammaOrthProj 1 V_s * outputDiagA π₀ 1 G y_dag J α V_s) *ᵥ
        (V_perp *ᵥ u.ofLp)))) = _
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Incremental NEPv equivalence (`eq:sec:opt:nepv:incr-step1`, `eq:sec:opt:nepv:incr-step2`). -/
theorem incr_nepv_equiv {V_prev : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    {u : EuclideanSpace ℝ κ₂} (hPrev : IsHalfOrthogonal V_prev) (hPerp : IsHalfOrthogonal V_perp)
    (hOrth : V_prevᵀ * V_perp = 0) (hu : ‖u‖ = 1) :
    (∀ lam_hat : ℝ,
      (V_perpᵀ * gammaOrthProj 1 (incrBasis V_prev V_perp u) *
        outputDiagA π₀ 1 G y_dag J α (incrBasis V_prev V_perp u) * V_perp).toEuclideanLin u =
        lam_hat • u → lam_hat = 0) ∧
    List.TFAE [
      incrGrassmannGrad π₀ 1 G y_dag J α V_prev V_perp u = 0,
      ∃ lam_hat : ℝ,
        (V_perpᵀ * gammaOrthProj 1 (incrBasis V_prev V_perp u) *
          outputDiagA π₀ 1 G y_dag J α (incrBasis V_prev V_perp u) * V_perp).toEuclideanLin u =
          lam_hat • u,
      (V_perpᵀ * gammaOrthProj 1 (incrBasis V_prev V_perp u) *
        outputDiagA π₀ 1 G y_dag J α (incrBasis V_prev V_perp u) * V_perp).toEuclideanLin u = 0,
      ∃ lam : ℝ,
        (V_perpᵀ * outputDiagA π₀ 1 G y_dag J α (incrBasis V_prev V_perp u) *
          V_perp).toEuclideanLin u = lam • u
    ] := by
  set V_s := incrBasis V_prev V_perp u
  set P := gammaOrthProj (1 : Matrix κ κ ℝ) V_s
  set A := outputDiagA π₀ 1 G y_dag J α V_s
  set Q : Matrix κ₂ κ₂ ℝ := 1 - vecOuter u u
  have hInnerU : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hOuterApply : ∀ w : EuclideanSpace ℝ κ₂,
      (vecOuter u u).toEuclideanLin w = ⟪u, w⟫_ℝ • u := fun w ↦ by
    apply WithLp.ofLp_injective 2; ext k
    change (vecOuter u u *ᵥ w.ofLp) k = ⟪u, w⟫_ℝ * u k
    simp only [Matrix.mulVec, dotProduct, vecOuter_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hQapply : ∀ w : EuclideanSpace ℝ κ₂, Q.toEuclideanLin w = w - ⟪u, w⟫_ℝ • u := fun w ↦ by
    change ((1 : Matrix κ₂ κ₂ ℝ) - vecOuter u u).toEuclideanLin w = _
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, hOuterApply]
  have hQidem : Q * Q = Q := by
    have hO2 : vecOuter u u * vecOuter u u = vecOuter u u := by
      rw [vecOuter_mul, vecOuter_transpose, hOuterApply, hInnerU, one_smul]
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hO2]; abel
  have hPull : V_perpᵀ * P = Q * V_perpᵀ := transpose_mul_gammaOrthProj_incr hPrev hPerp hOrth hu
  have hEqQ : (V_perpᵀ * P * A * V_perp).toEuclideanLin u =
      Q.toEuclideanLin ((V_perpᵀ * A * V_perp).toEuclideanLin u) := by
    have hMat : V_perpᵀ * P * A * V_perp = Q * (V_perpᵀ * A * V_perp) := by
      rw [hPull]; simp only [Matrix.mul_assoc]
    rw [hMat, Matrix.toLpLin_mul_same]; rfl
  have hLamZero : ∀ lam_hat : ℝ,
      (V_perpᵀ * P * A * V_perp).toEuclideanLin u = lam_hat • u → lam_hat = 0 :=
    fun lam_hat hEq ↦ by
    have hOrthU : ⟪u, (V_perpᵀ * P * A * V_perp).toEuclideanLin u⟫_ℝ = 0 := by
      rw [hEqQ, hQapply, inner_sub_right, inner_smul_right, hInnerU, mul_one, sub_self]
    rwa [hEq, inner_smul_right, hInnerU, mul_one] at hOrthU
  refine ⟨hLamZero, ?_⟩
  have hGrad : incrGrassmannGrad π₀ 1 G y_dag J α V_prev V_perp u =
      (-4 : ℝ) • (V_perpᵀ * P * A * V_perp).toEuclideanLin u := by
    rw [incrGrassmannGrad_one_eq π₀ G y_dag J α hPrev hPerp hOrth hu]
    congr 1
    have hMat : Q * V_perpᵀ * P * A * V_perp = V_perpᵀ * P * A * V_perp := by
      calc Q * V_perpᵀ * P * A * V_perp
          = Q * (V_perpᵀ * P) * A * V_perp := by simp only [Matrix.mul_assoc]
        _ = (Q * Q) * V_perpᵀ * A * V_perp := by rw [hPull]; simp only [Matrix.mul_assoc]
        _ = V_perpᵀ * P * A * V_perp := by rw [hQidem, ← hPull]
    rw [hMat]
  tfae_have 1 ↔ 3 := by
    rw [hGrad, smul_eq_zero]
    have h4 : (-4 : ℝ) ≠ 0 := by norm_num
    simp [h4]
  tfae_have 2 → 3 := fun ⟨lam_hat, hEq⟩ ↦ by rw [hEq, hLamZero lam_hat hEq, zero_smul]
  tfae_have 3 → 2 := fun h0 ↦ ⟨0, by rw [h0, zero_smul]⟩
  tfae_have 3 ↔ 4 := by
    rw [hEqQ, hQapply, sub_eq_zero]
    exact ⟨fun hEq ↦ ⟨⟪u, (V_perpᵀ * A * V_perp).toEuclideanLin u⟫_ℝ, hEq⟩,
      fun ⟨lam, hEq⟩ ↦ by rw [hEq, inner_smul_right, hInnerU, mul_one]⟩
  tfae_finish

end NEPvGeneral

private lemma symmPart_C_vecOuter_M_mulVec {κ : Type*} [Fintype κ] {C M : Matrix κ κ ℝ}
    (hCs : C.IsSymm) (hMs : M.IsSymm) (v : EuclideanSpace ℝ κ) (d : κ) :
    (symmPart (C * vecOuter v v * M) *ᵥ v.ofLp) d =
      2⁻¹ * (((v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) • C + (v.ofLp ⬝ᵥ (C *ᵥ v.ofLp)) • M) *ᵥ v.ofLp) d := by
  have hOne : ∀ (A B : Matrix κ κ ℝ),
      ((A * vecOuter v v * B) *ᵥ v.ofLp) d = (v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) * (A *ᵥ v.ofLp) d := by
    intro A B
    have hV : vecOuter v v *ᵥ (B *ᵥ v.ofLp) = (v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) • v.ofLp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, vecOuter_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    calc ((A * vecOuter v v * B) *ᵥ v.ofLp) d
        = (A *ᵥ (vecOuter v v *ᵥ (B *ᵥ v.ofLp))) d := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) * (A *ᵥ v.ofLp) d := by
            rw [hV, Matrix.mulVec_smul]; rfl
  have hTr : (C * vecOuter v v * M)ᵀ = M * vecOuter v v * C := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hMs.eq, vecOuter_transpose, hCs.eq,
      Matrix.mul_assoc]
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, hTr]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hOne C M, hOne M C]

section NEPvDecomposition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (π₀ : Measure (EuclideanSpace ℝ ι)) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
  (y_dag : EuclideanSpace ℝ κ) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ)

/-- Base term $\bar A_0 = \int \mathrm{Sym}(C(x) M(x))\,\mathrm{d}\pi^{(\alpha)}$
(`main.tex:1399`, $\Gamma = I$). -/
def outputDiagA0 : Matrix κ κ ℝ :=
  matrixIntegral (temperedPosterior π₀ 1 G y_dag α) fun x ↦
    symmPart (J x * (J x)ᵀ * temperedKernelMatrix 1 y_dag (G x) α)

theorem outputDiagA0_def :
    outputDiagA0 π₀ G y_dag J α =
      matrixIntegral (temperedPosterior π₀ 1 G y_dag α) fun x ↦
        symmPart (J x * (J x)ᵀ * temperedKernelMatrix 1 y_dag (G x) α) := by rfl

/-- Single-vector contribution $\bar A(v) = -\int \mathrm{Sym}(C(x) v v^\top M(x))\,
\mathrm{d}\pi^{(\alpha)}$ (`main.tex:1408`). -/
def outputDiagABarVec (v : EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  -(matrixIntegral (temperedPosterior π₀ 1 G y_dag α) fun x ↦
    symmPart (J x * (J x)ᵀ * vecOuter v v * temperedKernelMatrix 1 y_dag (G x) α))

theorem outputDiagABarVec_def (v : EuclideanSpace ℝ κ) :
    outputDiagABarVec π₀ G y_dag J α v =
      -(matrixIntegral (temperedPosterior π₀ 1 G y_dag α) fun x ↦
        symmPart (J x * (J x)ᵀ * vecOuter v v * temperedKernelMatrix 1 y_dag (G x) α)) := by rfl

/-- Matrix-column contribution $\bar A(V) = \sum_j \bar A(v_j)$ (`main.tex:1399`). -/
def outputDiagABar {κ₁ : Type*} [Fintype κ₁] (V : Matrix κ κ₁ ℝ) : Matrix κ κ ℝ :=
  ∑ j : κ₁, outputDiagABarVec π₀ G y_dag J α (WithLp.toLp 2 fun i ↦ V i j)

theorem outputDiagABar_def {κ₁ : Type*} [Fintype κ₁] (V : Matrix κ κ₁ ℝ) :
    outputDiagABar π₀ G y_dag J α V =
      ∑ j : κ₁, outputDiagABarVec π₀ G y_dag J α (WithLp.toLp 2 fun i ↦ V i j) := by rfl

/-- Linearized SCF operator $\bar B(v) = -\frac{1}{2} \int \bigl((v^\top M(x) v) C(x) +
(v^\top C(x) v) M(x)\bigr)\,\mathrm{d}\pi^{(\alpha)}$ (`main.tex:1409`). -/
def outputDiagBBar (v : EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  (-2⁻¹ : ℝ) • matrixIntegral (temperedPosterior π₀ 1 G y_dag α) fun x ↦
    (v.ofLp ⬝ᵥ (temperedKernelMatrix 1 y_dag (G x) α *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
      (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • temperedKernelMatrix 1 y_dag (G x) α

theorem outputDiagBBar_def (v : EuclideanSpace ℝ κ) :
    outputDiagBBar π₀ G y_dag J α v =
      (-2⁻¹ : ℝ) • matrixIntegral (temperedPosterior π₀ 1 G y_dag α) fun x ↦
        (v.ofLp ⬝ᵥ (temperedKernelMatrix 1 y_dag (G x) α *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
          (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • temperedKernelMatrix 1 y_dag (G x) α := by rfl

/-- Additivity of $\bar A$ over column concatenation: $\bar A([V_1\; V_2]) =
\bar A(V_1) + \bar A(V_2)$ (`main.tex:1401`). -/
theorem outputDiagABar_fromCols {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (V₁ : Matrix κ κ₁ ℝ) (V₂ : Matrix κ κ₂ ℝ) :
    outputDiagABar π₀ G y_dag J α (Matrix.fromCols V₁ V₂) =
      outputDiagABar π₀ G y_dag J α V₁ + outputDiagABar π₀ G y_dag J α V₂ := by
  rw [outputDiagABar_def, outputDiagABar_def, outputDiagABar_def, Fintype.sum_sum_type]
  congr 1

section WithDims

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- Additive decomposition $A(V) = \bar A_0 + \bar A(V)$ when $\Gamma = I$ and
$V^\top V = I$ (`main.tex:1399`). -/
theorem outputDiagA_one_eq_add {V : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    outputDiagA π₀ 1 G y_dag J α V =
      outputDiagA0 π₀ G y_dag J α + outputDiagABar π₀ G y_dag J α V := by
  set μ := temperedPosterior π₀ 1 G y_dag α
  set M := fun x ↦ temperedKernelMatrix 1 y_dag (G x) α
  let colV : κ₁ → EuclideanSpace ℝ κ := fun j ↦ WithLp.toLp 2 fun i ↦ V i j
  have hVV : V * Vᵀ = ∑ j : κ₁, vecOuter (colV j) (colV j) := by
    ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, vecOuter_apply, colV]
  have hInt0 : ∀ d c, Integrable (fun x ↦ symmPart (J x * (J x)ᵀ * M x) d c) μ := fun d c ↦ by
    have h1 := (integrable_and_integral_CQM hInt (1 : Matrix κ κ ℝ) d c).1
    have h2 := (integrable_and_integral_CQM hInt (1 : Matrix κ κ ℝ) c d).1
    simp only [Matrix.mul_one] at h1 h2
    simp only [symmPart_apply]; exact (h1.add h2).const_mul _
  have hIntCol : ∀ (j : κ₁) (d c : κ),
      Integrable (fun x ↦ symmPart (J x * (J x)ᵀ * vecOuter (colV j) (colV j) * M x) d c) μ :=
    fun j d c ↦ by
      simp only [symmPart_apply]
      exact (((integrable_and_integral_CQM hInt (vecOuter (colV j) (colV j)) d c).1).add
        ((integrable_and_integral_CQM hInt (vecOuter (colV j) (colV j)) c d).1)).const_mul _
  ext d c
  rw [outputDiagA_def, outputDiagA0_def, outputDiagABar_def, Matrix.add_apply, Matrix.sum_apply]
  simp only [outputDiagABarVec_def, Matrix.neg_apply, matrixIntegral_apply]
  have hPt : ∀ x, symmPart (alphaOutputIntegrandW 1 G y_dag J α V x) d c =
      symmPart (J x * (J x)ᵀ * M x) d c -
        ∑ j : κ₁, symmPart (J x * (J x)ᵀ * vecOuter (colV j) (colV j) * M x) d c := fun x ↦ by
    have hW : alphaOutputIntegrandW 1 G y_dag J α V x =
        J x * (J x)ᵀ * M x - ∑ j : κ₁, J x * (J x)ᵀ * vecOuter (colV j) (colV j) * M x := by
      rw [alphaOutputIntegrandW_def, gammaOrthProj_one hV, hVV, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul]
    rw [hW]
    simp only [symmPart_apply, Matrix.sub_apply, Matrix.sum_apply, mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  simp_rw [hPt]
  have hSum := integral_finset_sum_real Finset.univ fun j _ ↦ hIntCol j d c
  rw [integral_sub (hInt0 d c) hSum.1, hSum.2, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Repaired incremental column-action identity (`main.tex:1403` with $\widetilde v_s$ restored on
$\bar A_0$). -/
theorem outputDiagA_incr_mulVec {V_prev : Matrix κ κ₁ ℝ} {v : EuclideanSpace ℝ κ}
    (hV : IsHalfOrthogonal (appendColVec V_prev v))
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    outputDiagA π₀ 1 G y_dag J α (appendColVec V_prev v) *ᵥ v.ofLp =
      outputDiagA0 π₀ G y_dag J α *ᵥ v.ofLp +
        outputDiagABar π₀ G y_dag J α V_prev *ᵥ v.ofLp +
        outputDiagABarVec π₀ G y_dag J α v *ᵥ v.ofLp := by
  have hCol : outputDiagABar π₀ G y_dag J α (Matrix.of fun i (_ : Unit) ↦ v i) =
      outputDiagABarVec π₀ G y_dag J α v := by
    rw [outputDiagABar_def, Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [outputDiagA_one_eq_add π₀ G y_dag J α hV hInt, appendColVec_def, outputDiagABar_fromCols,
    hCol, Matrix.add_mulVec, Matrix.add_mulVec, add_assoc]

/-- Vector-action linearization identity $\bar A(v) v = \bar B(v) v$ (`main.tex:1408-1409`). -/
theorem outputDiagABarVec_mulVec_eq_outputDiagBBar_mulVec (v : EuclideanSpace ℝ κ)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    outputDiagABarVec π₀ G y_dag J α v *ᵥ v.ofLp =
      outputDiagBBar π₀ G y_dag J α v *ᵥ v.ofLp := by
  set μ := temperedPosterior π₀ 1 G y_dag α
  set M := fun x ↦ temperedKernelMatrix 1 y_dag (G x) α
  have hIntW : ∀ d c, Integrable (fun x ↦ symmPart (J x * (J x)ᵀ * vecOuter v v * M x) d c) μ :=
    fun d c ↦ by
      simp only [symmPart_apply]
      exact (((integrable_and_integral_CQM hInt (vecOuter v v) d c).1).add
        ((integrable_and_integral_CQM hInt (vecOuter v v) c d).1)).const_mul _
  have hIntB : ∀ d c,
      Integrable (fun x ↦
        ((v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
          (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • M x) d c) μ := fun d c ↦ by
    have hEq : (fun x ↦
        ((v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
          (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • M x) d c) =
        fun x ↦
          (∑ p : κ × κ, (v p.1 * v p.2) * ((J x * (J x)ᵀ) d c * M x p.1 p.2)) +
          (∑ p : κ × κ, (v p.1 * v p.2) * ((J x * (J x)ᵀ) p.1 p.2 * M x d c)) := by
      funext x
      simp only [Fintype.sum_prod_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hEq]
    exact (integral_finset_sum_real Finset.univ fun (p : κ × κ) _ ↦
        (integrable_C_mul_M hInt c p.1 p.2 d).const_mul (v p.1 * v p.2)).1.add
      (integral_finset_sum_real Finset.univ fun (p : κ × κ) _ ↦
        (integrable_C_mul_M hInt p.2 d c p.1).const_mul (v p.1 * v p.2)).1
  ext d
  rw [outputDiagABarVec_def, outputDiagBBar_def, Matrix.neg_mulVec, Matrix.smul_mulVec]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    matrixIntegral_apply]
  have hL : ∑ c : κ, (∫ x, symmPart (J x * (J x)ᵀ * vecOuter v v * M x) d c ∂μ) * v c =
      ∫ x, (symmPart (J x * (J x)ᵀ * vecOuter v v * M x) *ᵥ v.ofLp) d ∂μ := by
    have h1 := (integral_finset_sum_real Finset.univ fun c _ ↦ (hIntW d c).mul_const (v c)).2
    simp_rw [integral_mul_const] at h1; exact h1.symm
  have hR : ∑ c : κ, (∫ x, ((v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
        (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • M x) d c ∂μ) * v c =
      ∫ x, (((v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
        (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • M x) *ᵥ v.ofLp) d ∂μ := by
    have h1 := (integral_finset_sum_real Finset.univ fun c _ ↦ (hIntB d c).mul_const (v c)).2
    simp_rw [integral_mul_const] at h1; exact h1.symm
  change -(∑ c : κ, (∫ x, symmPart (J x * (J x)ᵀ * vecOuter v v * M x) d c ∂μ) * v c) =
    -2⁻¹ * ∑ c : κ, (∫ x, ((v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
      (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • M x) d c ∂μ) * v c
  rw [hL, hR]
  have hPt : ∀ x, (symmPart (J x * (J x)ᵀ * vecOuter v v * M x) *ᵥ v.ofLp) d =
      2⁻¹ * (((v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp)) • (J x * (J x)ᵀ) +
        (v.ofLp ⬝ᵥ ((J x * (J x)ᵀ) *ᵥ v.ofLp)) • M x) *ᵥ v.ofLp) d := fun x ↦
    symmPart_C_vecOuter_M_mulVec
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])
      (isSymm_temperedKernelMatrix Matrix.isSymm_one y_dag (G x) α) v d
  simp_rw [hPt]; rw [integral_const_mul]; ring

/-- SCF incremental NEPv rewrite (`eq:sec:opt:nepv:incr-step3`). -/
theorem incr_nepv_step3_eq {V_prev : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ}
    {u : EuclideanSpace ℝ κ₂} (hPrev : IsHalfOrthogonal V_prev) (hPerp : IsHalfOrthogonal V_perp)
    (hOrth : V_prevᵀ * V_perp = 0) (hu : ‖u‖ = 1)
    (hInt : ∀ i a b c d,
      Integrable (fun x ↦ J x a i * temperedKernelMatrix 1 y_dag (G x) α b c * J x d i)
        (temperedPosterior π₀ 1 G y_dag α)) :
    (V_perpᵀ * outputDiagA π₀ 1 G y_dag J α (incrBasis V_prev V_perp u) *
        V_perp).toEuclideanLin u =
      (V_perpᵀ * (outputDiagA0 π₀ G y_dag J α + outputDiagABar π₀ G y_dag J α V_prev +
        outputDiagBBar π₀ G y_dag J α (V_perp.toEuclideanLin u)) * V_perp).toEuclideanLin u := by
  have hIncr := isHalfOrthogonal_incr hPrev hPerp hOrth hu
  set v := V_perp.toEuclideanLin u
  apply WithLp.ofLp_injective 2
  change (V_perpᵀ * outputDiagA π₀ 1 G y_dag J α (appendColVec V_prev v) * V_perp) *ᵥ u.ofLp =
    (V_perpᵀ * (outputDiagA0 π₀ G y_dag J α + outputDiagABar π₀ G y_dag J α V_prev +
      outputDiagBBar π₀ G y_dag J α v) * V_perp) *ᵥ u.ofLp
  have hVu : V_perp *ᵥ u.ofLp = v.ofLp := rfl
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVu,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVu]
  congr 1
  rw [outputDiagA_incr_mulVec π₀ G y_dag J α hIncr hInt,
    outputDiagABarVec_mulVec_eq_outputDiagBBar_mulVec π₀ G y_dag J α v hInt,
    Matrix.add_mulVec, Matrix.add_mulVec]

end WithDims

end NEPvDecomposition

/-- Counterexample in dimension $1$ showing that omitting $\widetilde v_s$ on $\bar A_0$ in
`main.tex:1403` fails even for a unit vector $v_s = -1$ and orthonormal $[V_{\mathrm{prev}}\; v_s]$.
-/
theorem not_outputDiagA_incr_mulVec_without_vec :
    let π₀ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let y_dag : EuclideanSpace ℝ (Fin 1) := 0
    let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let V_prev : Matrix (Fin 1) (Fin 0) ℝ := 0
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    IsHalfOrthogonal (appendColVec V_prev v) ∧
      (outputDiagA π₀ 1 G y_dag J 0 (appendColVec V_prev v) *ᵥ v.ofLp) 0 ≠
        outputDiagA0 π₀ G y_dag J 0 0 0 +
          (outputDiagABar π₀ G y_dag J 0 V_prev *ᵥ v.ofLp) 0 +
          (outputDiagABarVec π₀ G y_dag J 0 v *ᵥ v.ofLp) 0 := by
  intro π₀ G y_dag J V_prev v
  have hPost : temperedPosterior π₀ 1 G y_dag 0 = Measure.dirac 0 :=
    temperedPosterior_zero π₀ 1 G y_dag
  have hV : IsHalfOrthogonal (appendColVec V_prev v) := by
    rw [isHalfOrthogonal_iff]; ext j₁ j₂
    rcases j₁ with a | ⟨⟩; · exact Fin.elim0 a
    rcases j₂ with b | ⟨⟩; · exact Fin.elim0 b
    simp [Matrix.mul_apply, v]
  refine ⟨hV, ?_⟩
  have hP0 : gammaOrthProj 1 (appendColVec V_prev v) = 0 := by
    rw [gammaOrthProj_one hV]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, v]
  have hLHS : (outputDiagA π₀ 1 G y_dag J 0 (appendColVec V_prev v) *ᵥ v.ofLp) 0 = 0 := by
    have hA0 : outputDiagA π₀ 1 G y_dag J 0 (appendColVec V_prev v) = 0 := by
      ext i j; rw [outputDiagA_def, matrixIntegral_apply]
      simp [alphaOutputIntegrandW_def, hP0, symmPart_apply]
    simp [hA0]
  have hA0_val : outputDiagA0 π₀ G y_dag J 0 0 0 = 1 := by
    rw [outputDiagA0_def, hPost, matrixIntegral_apply]; simp [symmPart_apply, J]; norm_num
  have hPrev_val : (outputDiagABar π₀ G y_dag J 0 V_prev *ᵥ v.ofLp) 0 = 0 := by
    have : outputDiagABar π₀ G y_dag J 0 V_prev = 0 := by rw [outputDiagABar_def]; simp
    simp [this]
  have hVec_val : (outputDiagABarVec π₀ G y_dag J 0 v *ᵥ v.ofLp) 0 = 1 := by
    have hMat : outputDiagABarVec π₀ G y_dag J 0 v 0 0 = -1 := by
      rw [outputDiagABarVec_def, hPost, Matrix.neg_apply, matrixIntegral_apply]
      simp [symmPart_apply, J, v]; norm_num
    simp [Matrix.mulVec, dotProduct, hMat, v]
  rw [hLHS, hA0_val, hPrev_val, hVec_val]; norm_num

/-- SCF relaxation update $B^{(k)} = (1 - \eta^{(k)}) B^{(k-1)} +
\eta^{(k)} \bar B(\widetilde V_\perp u_s^{(k)})$ (`eq:sec:opt:nepv:iter`). -/
def scfBUpdate {κ : Type*} (η : ℝ) (B_prev B_curr : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (1 - η) • B_prev + η • B_curr

theorem scfBUpdate_def {κ : Type*} (η : ℝ) (B_prev B_curr : Matrix κ κ ℝ) :
    scfBUpdate η B_prev B_curr = (1 - η) • B_prev + η • B_curr := by rfl

/-- Adaptive upper-bound update $\eta_{\max}^{(k)}$ for SCF damping (`main.tex:1439-1442`). -/
def scfEtaMaxUpdate (reset : Bool) (ηMax : ℝ) : ℝ :=
  if reset then max (0.01 : ℝ) (0.8 * ηMax) else ηMax

theorem scfEtaMaxUpdate_def (reset : Bool) (ηMax : ℝ) :
    scfEtaMaxUpdate reset ηMax = if reset then max (0.01 : ℝ) (0.8 * ηMax) else ηMax := by rfl

/-- Adaptive SCF smoothing parameter update $\eta^{(k)}$ (`eq:sec:opt:nepv:eta`). -/
def scfEtaUpdate (reset perturb : Bool) (ηMax ηPrev epsPrev epsCurr : ℝ) : ℝ :=
  if reset then 1
  else if perturb then 1
  else if epsCurr / epsPrev ≤ 1.01 then min ηMax (1.1 * ηPrev)
  else 0.5 * ηPrev

theorem scfEtaUpdate_def (reset perturb : Bool) (ηMax ηPrev epsPrev epsCurr : ℝ) :
    scfEtaUpdate reset perturb ηMax ηPrev epsPrev epsCurr =
      if reset then 1 else if perturb then 1
      else if epsCurr / epsPrev ≤ 1.01 then min ηMax (1.1 * ηPrev) else 0.5 * ηPrev := by rfl

/-- The upper bound $\eta_{\max}^{(k)}$ remains in $[0.01, 0.8]$ and is non-increasing. -/
theorem scfEtaMaxUpdate_mem_Icc (reset : Bool) {ηMax : ℝ} (hlo : 0.01 ≤ ηMax) (hhi : ηMax ≤ 0.8) :
    0.01 ≤ scfEtaMaxUpdate reset ηMax ∧ scfEtaMaxUpdate reset ηMax ≤ ηMax ∧
      scfEtaMaxUpdate reset ηMax ≤ 0.8 := by
  rw [scfEtaMaxUpdate_def]
  cases reset with
  | false => exact ⟨hlo, le_rfl, hhi⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨le_max_left _ _, max_le hlo (by linarith), max_le (by norm_num) (by linarith)⟩

/-- Across all branches (including reset/perturbation), $0 < \eta^{(k)} \le 1$. -/
theorem scfEtaUpdate_pos_and_le_one (reset perturb : Bool) {ηMax ηPrev : ℝ}
    (hMax_pos : 0 < ηMax) (hMax_le : ηMax ≤ 0.8) (hPrev_pos : 0 < ηPrev) (hPrev_le : ηPrev ≤ 1)
    (epsPrev epsCurr : ℝ) :
    0 < scfEtaUpdate reset perturb ηMax ηPrev epsPrev epsCurr ∧
      scfEtaUpdate reset perturb ηMax ηPrev epsPrev epsCurr ≤ 1 := by
  rw [scfEtaUpdate_def]
  cases reset with
  | true => simp
  | false =>
    cases perturb with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ⟨lt_min hMax_pos (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
      · exact ⟨by linarith, by linarith⟩

/-- In non-reset, non-perturbation iterations, $0 < \eta^{(k)} \le \eta_{\max}^{(k)} \le 0.8$. -/
theorem scfEtaUpdate_bounds_of_no_trigger {ηMax ηPrev : ℝ}
    (hMax_pos : 0 < ηMax) (hMax_le : ηMax ≤ 0.8) (hPrev_pos : 0 < ηPrev) (hPrev_le : ηPrev ≤ ηMax)
    (epsPrev epsCurr : ℝ) :
    0 < scfEtaUpdate false false ηMax ηPrev epsPrev epsCurr ∧
      scfEtaUpdate false false ηMax ηPrev epsPrev epsCurr ≤ ηMax ∧
      scfEtaUpdate false false ηMax ηPrev epsPrev epsCurr ≤ 0.8 := by
  rw [scfEtaUpdate_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact ⟨lt_min hMax_pos (by linarith), min_le_left _ _, le_trans (min_le_left _ _) hMax_le⟩
  · exact ⟨by linarith, by linarith, by linarith⟩

end NEPvAndSCF

end Papers.arxiv_2605_21717
