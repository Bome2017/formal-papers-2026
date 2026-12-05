module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.NonVacuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ConditionalExpectation

/-!
# Concrete Genuine-Carrier Counterexamples to Verified Errata in `arXiv:2602.20646v1`

This module constructs concrete `OperatorChain` instances satisfying all standing assumptions of
`arXiv:2602.20646v1` (`HasSmoothLoss`, `HasPLCondition`, `HasStochasticOracle`,
`HasOperatorSmoothness`, `HasSgdProcess`, and `HasPassFiltrations`) together with an analytic
refutation of the Corollary 1 geometric-sum claim, all under standard Lean axioms.

## Main results

* `Papers.arxiv_2602_20646.erratum1_lemma_biased_term_frobenius_disproof`: refutes the
  Frobenius-norm `C_{∇²f}` bound in Lemma 2 (`lemma:biased term estimation`, `main.tex:630`).
* `Papers.arxiv_2602_20646.erratum2a_thm_utilde_u_eqwna1_disproof`: refutes Theorem 2
  (`thm-utilde-u`, `main.tex:773`, Eq. `eqwna-1`, where `L_{∇²f}²` replaces `C_{∇²f}²`).
* `Papers.arxiv_2602_20646.erratum2b_backward_recursion_pureHessian_disproof`: refutes the
  backward-pass recursion step (`main.tex:714`) using `C_{∇²f}` instead of `L_{∇f}`.
* `Papers.arxiv_2602_20646.erratum2b_reversed_tower_monotonicity_disproof`: refutes the reversed
  tower-monotonicity step (`main.tex:711`) on `witnessNet` with a concrete `HasPassFiltrations`.
* `Papers.arxiv_2602_20646.erratum3_corollary1_geom_sum_disproof`: refutes the Corollary 1
  asymptotic geometric-sum claim (`main.tex:1008`).
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Shared symmetric-distribution, odd-chain, and smooth-layer infrastructure -/

private noncomputable def symDataDistOf {n : ℕ} (x₀ : Euc n) : Measure (Euc n) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-x₀)

private theorem symDataDistOf_isProb {n : ℕ} (x₀ : Euc n) :
    IsProbabilityMeasure (symDataDistOf x₀) :=
  ⟨by simp only [symDataDistOf, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩

private theorem symDataDistOf_integrable {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x₀ : Euc n) (f : Euc n → E) : Integrable f (symDataDistOf x₀) :=
  ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private theorem integral_symDataDistOf {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x₀ : Euc n) (f : Euc n → E) :
    ∫ x, f x ∂(symDataDistOf x₀) = (1 / 2 : ℝ) • f x₀ + (1 / 2 : ℝ) • f (-x₀) := by
  rw [symDataDistOf, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private theorem odd_forwardPass_neg {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (hodd : ∀ i y w, net.op i (-y) w = -net.op i y w)
    (x : Euc (d_y 0)) (w : WeightSpace N d_w) (k : Fin (N + 1)) :
    forwardPass net (-x) w k = -forwardPass net x w k :=
  Fin.induction (by simp) (fun i ih ↦ by rw [forwardPass_succ, forwardPass_succ, ih, hodd]) k

private theorem odd_weightGrad_neg {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (hodd : ∀ i y w, net.op i (-y) w = -net.op i y w)
    (hdiff : ∀ i, Differentiable ℝ (uncurryOp net i))
    (x : Euc (d_y 0)) (w : WeightSpace N d_w) :
    weightGrad net (-x) w = -weightGrad net x w := by
  have hp1 : ∀ i y w, partialFDeriv₁ net i (-y) w = partialFDeriv₁ net i y w := fun i y w ↦ by
    have hd : ∀ z, DifferentiableAt ℝ (fun y' ↦ net.op i y' w) z := fun z ↦ by
      have hmk : DifferentiableAt ℝ (fun y' ↦ mkJoint y' w) z := by
        rw [show (fun y' ↦ mkJoint y' w) = fun y' ↦
            jointInlCLM (d_y i.castSucc) (d_w i) y' + jointInrCLM (d_y i.castSucc) (d_w i) w from
          funext fun y' ↦ by
            rw [jointInlCLM_apply, jointInrCLM_apply, ← mkJoint_add, add_zero, zero_add]]
        exact (jointInlCLM _ _).differentiableAt.add (differentiableAt_const _)
      rw [show (fun y' ↦ net.op i y' w) = uncurryOp net i ∘ fun y' ↦ mkJoint y' w from
        funext fun y' ↦ (uncurryOp_apply net i y' w).symm]
      exact (hdiff i (mkJoint z w)).comp z hmk
    have hcomp := (hd (-y)).hasFDerivAt.comp y (hasFDerivAt_id y).neg
    change HasFDerivAt (fun z ↦ net.op i (-z) w) _ y at hcomp
    rw [show (fun z ↦ net.op i (-z) w) = fun z ↦ -net.op i z w from funext fun z ↦ hodd i z w]
      at hcomp
    have hu := hcomp.unique (hd y).hasFDerivAt.neg
    rw [partialFDeriv₁_def, partialFDeriv₁_def]; ext v j
    simpa using congr_arg (fun u : Euc (d_y i.succ) ↦ u.ofLp j)
      (ContinuousLinearMap.ext_iff.mp hu (-v))
  have hp2 : ∀ i y w, partialFDeriv₂ net i (-y) w = -partialFDeriv₂ net i y w := fun i y w ↦ by
    rw [partialFDeriv₂_def, partialFDeriv₂_def,
      show (fun w' ↦ net.op i (-y) w') = fun w' ↦ -net.op i y w' from funext fun w' ↦ hodd i y w',
      fderiv_fun_neg]
  have hbwd : ∀ k, backwardPass net (-x) w k = backwardPass net x w k :=
    Fin.reverseInduction (by simp) fun i ih ↦ by
      rw [backwardPass_castSucc, backwardPass_castSucc, odd_forwardPass_neg net hodd, hp1, ih]
  ext i j
  simp only [PiLp.neg_apply, weightGrad_apply, odd_forwardPass_neg net hodd, hp2, hbwd, map_neg,
    neg_apply]

private theorem oddOpChain_standing {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (hreg : ∀ w, net.reg w = ‖w‖ ^ 2 / 2)
    (hodd : ∀ i y w, net.op i (-y) w = -net.op i y w)
    {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x₀ : Euc (d_y 0)) :
    HasSmoothLoss net (symDataDistOf x₀) 1 ∧ HasPLCondition net (symDataDistOf x₀) 1 0 ∧
      HasStochasticOracle net (symDataDistOf x₀) (Real.sqrt N * C_df * constCv N C_df + 1) := by
  have hpop : populationLoss net (symDataDistOf x₀) = fun w ↦ ‖w‖ ^ 2 / 2 := by
    ext w
    rw [populationLoss_def, show (fun x ↦ sampleLoss net x w) =
        fun x ↦ compositeEval net x w + ‖w‖ ^ 2 / 2 from
      funext fun x ↦ by rw [sampleLoss_def, hreg], integral_symDataDistOf,
      show compositeEval net (-x₀) w = -compositeEval net x₀ w from by
        rw [compositeEval_def, compositeEval_def, odd_forwardPass_neg net hodd, inner_neg_left]]
    simp only [smul_eq_mul]; ring
  have hgrad : ∀ w, gradient (populationLoss net (symDataDistOf x₀)) w = w := fun w ↦ by
    rw [hpop]; exact (hasGradientAt_iff_hasFDerivAt.mpr
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt w)).gradient
  have hrgrad : ∀ w, regGrad net w = w := fun w ↦ by
    rw [regGrad_def, show net.reg = fun w' ↦ ‖w'‖ ^ 2 / 2 from funext hreg, ← hpop]; exact hgrad w
  have hs : HasSmoothLoss net (symDataDistOf x₀) 1 := ⟨one_pos, by
    rw [show gradient (populationLoss net (symDataDistOf x₀)) = id from funext hgrad, hpop]
    exact TauCeti.hasLipschitzGrad_half_norm_sq⟩
  have hpl : HasPLCondition net (symDataDistOf x₀) 1 0 :=
    ⟨TauCeti.isPolyakLojasiewicz_iff.mpr ⟨one_pos, fun w ↦ by
      rw [congr_fun hpop w, hgrad w, sub_zero]; exact ⟨by positivity, by ring_nf; rfl⟩⟩⟩
  have hσ_pos : 0 < Real.sqrt N * C_df * constCv N C_df + 1 := by
    have := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hop.c_df_pos.le)
      (constCv_pos N C_df).le
    linarith
  refine ⟨hs, hpl, hσ_pos, fun _ ↦ symDataDistOf_integrable x₀ _,
    fun _ ↦ symDataDistOf_integrable x₀ _, fun w ↦ ?_, fun w ↦ ?_⟩
  · have : IsProbabilityMeasure (symDataDistOf x₀) := symDataDistOf_isProb x₀
    rw [integral_add (symDataDistOf_integrable x₀ _) (symDataDistOf_integrable x₀ _),
      integral_symDataDistOf, odd_weightGrad_neg net hodd hop.differentiable, smul_neg,
      add_neg_cancel, zero_add, integral_const, probReal_univ, one_smul, hrgrad, hgrad]
  · simp_rw [show ∀ x, (weightGrad net x w + regGrad net w) -
        gradient (populationLoss net (symDataDistOf x₀)) w = weightGrad net x w from
      fun x ↦ by rw [hrgrad, hgrad]; abel]
    rw [integral_symDataDistOf, odd_weightGrad_neg net hodd hop.differentiable, norm_neg]
    simp only [smul_eq_mul]
    have hsq := (sq_le_sq₀ (norm_nonneg _) hσ_pos.le).mpr
      (show ‖weightGrad net x₀ w‖ ≤ Real.sqrt N * C_df * constCv N C_df + 1 by
        linarith [hop.norm_weightGrad_le hdN x₀ w])
    linarith

private noncomputable def constFiltrationG (N t : ℕ) :
    Filtration (Fin (N + 1)) (inferInstance : MeasurableSpace witnessOmega) :=
  ⟨fun _ ↦ witnessFiltrationG t 0, fun _ _ _ ↦ le_rfl, fun _ ↦ (witnessFiltrationG t).le 0⟩

private noncomputable def constFiltrationH (N t : ℕ) :
    Filtration (Fin (N + 1))ᵒᵈ (inferInstance : MeasurableSpace witnessOmega) :=
  ⟨fun _ ↦ witnessFiltrationG t 0, fun _ _ _ ↦ le_rfl, fun _ ↦ (witnessFiltrationG t).le 0⟩

private noncomputable def scaledX {n : ℕ} (x₀ : Euc n) (t : ℕ) (ω : witnessOmega) : Euc n :=
  ((witnessX t ω).ofLp 0) • x₀

private theorem constPert_hasSgdProcess {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    (x₀ : Euc (d_y 0)) (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y) :
    HasSgdProcess (symDataDistOf x₀) witnessP witnessFiltrationF
      (constFiltrationG N) (constFiltrationH N) (scaledX x₀) (fun _ _ ↦ δ₀) (fun _ _ ↦ ε₀) := by
  let L : Euc 1 →L[ℝ] Euc (d_y 0) := (innerSL ℝ (oneVec 1)).smulRight x₀
  have hL : ∀ v : Euc 1, L v = (v.ofLp 0) • x₀ := fun v ↦ by
    simp [L, innerSL_apply_apply, PiLp.inner_apply]
  have hx_eq : ∀ t, scaledX x₀ t = L ∘ witnessX t := fun t ↦ funext fun ω ↦ by simp [scaledX, hL]
  refine
    { le_𝒢₀ := fun t ↦ witness_hasSgdProcess.le_𝒢₀ t, 𝒢_last_le_ℋ := fun _ ↦ le_rfl
      ℋ_zero_le_ℱ := fun t ↦ ((witnessFiltrationG t).mono (Fin.zero_le _)).trans
        ((witness_hasSgdProcess.𝒢_last_le_ℋ t).trans
          (((witnessFiltrationH t).mono (OrderDual.toDual_le_toDual.mpr (Fin.zero_le _))).trans
            (witness_hasSgdProcess.ℋ_zero_le_ℱ t)))
      x_meas := fun t ↦ by
        rw [hx_eq t]; exact L.continuous.measurable.comp (witness_hasSgdProcess.x_meas t)
      δ_meas := fun _ _ ↦ measurable_const, ε_meas := fun _ _ ↦ measurable_const
      x_law := fun t ↦ ?_, x_indep := fun t ↦ ?_ }
  · have hmw : Measurable (witnessX t) :=
      (witness_hasSgdProcess.x_meas t).mono ((witnessFiltrationG t).le 0) le_rfl
    rw [hx_eq t, ← Measure.map_map L.continuous.measurable hmw, witness_hasSgdProcess.x_law t,
      witnessDataDist_def, Measure.map_add _ _ L.continuous.measurable,
      Measure.map_smul _ L.continuous.measurable.aemeasurable,
      Measure.map_smul _ L.continuous.measurable.aemeasurable,
      Measure.map_dirac, Measure.map_dirac, hL, hL, oneVec_apply, PiLp.neg_apply, oneVec_apply,
      one_smul, neg_one_smul, symDataDistOf]
  · have hle : MeasurableSpace.comap (scaledX x₀ t) inferInstance ≤
        MeasurableSpace.comap (witnessX t) inferInstance := by
      rw [hx_eq t, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono L.continuous.measurable.comap_le
    exact ProbabilityTheory.indep_of_indep_of_le (witness_hasSgdProcess.x_indep t) hle le_rfl

private structure LayerBounds {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (C_df C_d2f L_f L_df L_d2f : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (uncurryOp net i)
  p1 : ∀ y w, ‖partialFDeriv₁ net i y w‖ ≤ C_df
  p2 : ∀ y w, ‖partialFDeriv₂ net i y w‖ ≤ C_df
  m21 : ∀ y w, tensorOpNorm (mixedHessian₂₁ net i y w) ≤ C_d2f
  lipOp : ∀ y₁ y₂ w, ‖net.op i y₁ w - net.op i y₂ w‖ ≤ L_f * ‖y₁ - y₂‖
  lipJ : ∀ z₁ z₂, ‖fullJacobian net i z₁ - fullJacobian net i z₂‖ ≤ L_df * ‖z₁ - z₂‖
  lipH : ∀ z₁ z₂, tensorFrobeniusNorm (fullHessian net i z₁ - fullHessian net i z₂) ≤
    L_d2f * ‖z₁ - z₂‖

private theorem LayerBounds.mono {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {i : Fin N} {C_df C_d2f L_f L_df L_d2f
    C_df' C_d2f' L_f' L_df' L_d2f' : ℝ}
    (h : LayerBounds net i C_df C_d2f L_f L_df L_d2f)
    (h1 : C_df ≤ C_df') (h2 : C_d2f ≤ C_d2f') (h3 : L_f ≤ L_f')
    (h4 : L_df ≤ L_df') (h5 : L_d2f ≤ L_d2f') :
    LayerBounds net i C_df' C_d2f' L_f' L_df' L_d2f' :=
  ⟨h.contDiff, fun y w ↦ (h.p1 y w).trans h1, fun y w ↦ (h.p2 y w).trans h1,
    fun y w ↦ (h.m21 y w).trans h2,
    fun y₁ y₂ w ↦ (h.lipOp y₁ y₂ w).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)),
    fun z₁ z₂ ↦ (h.lipJ z₁ z₂).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)),
    fun z₁ z₂ ↦ (h.lipH z₁ z₂).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))⟩

private theorem hasOperatorSmoothness_of_layerBounds {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    {d_w : Fin N → ℕ} {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (h1 : 0 < C_df) (h2 : 0 < C_d2f) (h3 : 0 < L_f) (h4 : 0 < L_df) (h5 : 0 < L_d2f)
    (hb : ∀ i, LayerBounds net i C_df C_d2f L_f L_df L_d2f) :
    HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f :=
  ⟨h1, h2, h3, h4, h5, fun i ↦ (hb i).contDiff, fun i ↦ (hb i).p1, fun i ↦ (hb i).p2,
    fun i ↦ (hb i).m21, fun i ↦ (hb i).lipOp, fun i ↦ (hb i).lipJ, fun i ↦ (hb i).lipH⟩

private theorem LayerBounds.of_linear {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (L : JointInput (d_y i.castSucc) (d_w i) →L[ℝ] Euc (d_y i.succ))
    (hL : uncurryOp net i = L) (hnorm : ‖L‖ ≤ 1) :
    LayerBounds net i 1 0 1 0 0 := by
  have hcd : ContDiff ℝ 2 (uncurryOp net i) := by rw [hL]; exact L.contDiff
  have hdiff := hcd.differentiable (by norm_num)
  have hJ : ∀ z, fullJacobian net i z = Matrix.of fun j k ↦ (L (jointBasisVec k)).ofLp j :=
    fun z ↦ by ext j k; rw [fullJacobian_apply, hL, L.fderiv]; rfl
  have hH : ∀ z, fullHessian net i z = 0 := fun z ↦ by
    ext j α β; rw [fullHessian_apply, show fullJacobian net i = fun _ ↦ _ from funext hJ,
      fderiv_fun_const]; rfl
  have hinl : ‖jointInlCLM (d_y i.castSucc) (d_w i)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), jointInlCLM_apply, norm_mkJoint_sq]
      simp
  have hinr : ‖jointInrCLM (d_y i.castSucc) (d_w i)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), jointInrCLM_apply, norm_mkJoint_sq]
      simp
  refine ⟨hcd, fun y w ↦ ?_, fun y w ↦ ?_, fun y w ↦ ?_, fun y₁ y₂ w ↦ ?_,
    fun _ _ ↦ by rw [hJ, hJ, sub_self, norm_zero, zero_mul],
    fun _ _ ↦ by rw [hH, hH, sub_self, tensorFrobeniusNorm_def]; simp⟩
  · rw [partialFDeriv₁_eq_comp net i hdiff y w, hL, L.fderiv]
    exact (L.opNorm_comp_le _).trans
      ((mul_le_mul hnorm hinl (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · rw [partialFDeriv₂_eq_comp net i hdiff y w, hL, L.fderiv]
    exact (L.opNorm_comp_le _).trans
      ((mul_le_mul hnorm hinr (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · refine (tensorOpNorm_le_frobeniusNorm _).trans ?_
    rw [tensorFrobeniusNorm_def]; simp_rw [mixedHessian₂₁_eq_fullHessian net i hcd, hH]; simp
  · rw [← uncurryOp_apply, ← uncurryOp_apply, hL, ← map_sub]
    refine (L.le_opNorm _).trans ?_
    have hsub : ‖mkJoint y₁ w - mkJoint y₂ w‖ = ‖y₁ - y₂‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← mkJoint_sub, sub_self, norm_mkJoint_sq]
      simp
    rw [hsub]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

private noncomputable def toEuc1 (t : ℝ) : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
private theorem toEuc1_apply (t : ℝ) (j : Fin 1) : (toEuc1 t).ofLp j = t := rfl

private theorem mul_sq_le_one_of_abs {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (x * y) ^ 2 ≤ 1 := by
  rw [← sq_abs, abs_mul]
  have h1 := (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]

private noncomputable def coordY0 (n : ℕ) : JointInput 1 n →L[ℝ] ℝ :=
  (innerSL ℝ (oneVec 1)).comp ((ContinuousLinearMap.fst ℝ (Euc 1) (Euc n)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc 1) (Euc n)).toContinuousLinearMap)

private noncomputable def coordW {n : ℕ} (β : Fin n) : JointInput 1 n →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single β 1)).comp ((ContinuousLinearMap.snd ℝ (Euc 1) (Euc n)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc 1) (Euc n)).toContinuousLinearMap)

private theorem coordY0_apply {n : ℕ} (z : JointInput 1 n) : coordY0 n z = z.fst.ofLp 0 := by
  change (innerSL ℝ (oneVec 1)) z.fst = z.fst.ofLp 0
  simp [innerSL_apply_apply, PiLp.inner_apply]

private theorem coordW_apply {n : ℕ} (β : Fin n) (z : JointInput 1 n) :
    coordW β z = z.snd.ofLp β := by
  change (innerSL ℝ (EuclideanSpace.single β 1)) z.snd = z.snd.ofLp β
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]

private noncomputable def diagTrigOp (n : ℕ) (a : ℝ) (y : Euc 1) (w : Euc n) : Euc n :=
  WithLp.toLp 2 fun j : Fin n ↦ Real.sin (a * y.ofLp 0) * Real.sin (a * w.ofLp j)

private theorem diagTrigOp_neg (n : ℕ) (a : ℝ) (y : Euc 1) (w : Euc n) :
    diagTrigOp n a (-y) w = -diagTrigOp n a y w := by ext j; simp [diagTrigOp, Real.sin_neg]

private theorem hasFDerivAt_scaled_trig_prod {n : ℕ} (a : ℝ) (β : Fin n) (f g df dg : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t) (z : JointInput 1 n) :
    HasFDerivAt (fun z' : JointInput 1 n ↦ f (a * coordY0 n z') * g (a * coordW β z'))
      ((a * df (a * coordY0 n z) * g (a * coordW β z)) • coordY0 n +
        (a * f (a * coordY0 n z) * dg (a * coordW β z)) • coordW β) z := by
  have h1 : HasFDerivAt (fun z' : JointInput 1 n ↦ f (a * coordY0 n z'))
      ((a * df (a * coordY0 n z)) • coordY0 n) z := by
    have h := (hf (a * coordY0 n z)).comp_hasFDerivAt z ((coordY0 n).hasFDerivAt.const_mul a)
    rw [smul_smul, mul_comm] at h; exact h
  have h2 : HasFDerivAt (fun z' : JointInput 1 n ↦ g (a * coordW β z'))
      ((a * dg (a * coordW β z)) • coordW β) z := by
    have h := (hg (a * coordW β z)).comp_hasFDerivAt z ((coordW β).hasFDerivAt.const_mul a)
    rw [smul_smul, mul_comm] at h; exact h
  have hm := h1.mul h2
  have hl : f (a * coordY0 n z) • ((a * dg (a * coordW β z)) • coordW β) +
      g (a * coordW β z) • ((a * df (a * coordY0 n z)) • coordY0 n) =
      (a * df (a * coordY0 n z) * g (a * coordW β z)) • coordY0 n +
        (a * f (a * coordY0 n z) * dg (a * coordW β z)) • coordW β := by
    ext v; simp [smul_eq_mul]; ring
  rw [hl] at hm; exact hm

private theorem scaled_trig_diff_sq_le {φ ψ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hφ1 : ∀ t, |φ t| ≤ 1) (hψ1 : ∀ t, |ψ t| ≤ 1)
    (hφL : ∀ s t, |φ s - φ t| ≤ |s - t|) (hψL : ∀ s t, |ψ s - ψ t| ≤ |s - t|) (s₁ s₂ t₁ t₂ : ℝ) :
    (φ (a * s₁) * ψ (a * t₁) - φ (a * s₂) * ψ (a * t₂)) ^ 2 ≤
      2 * a ^ 2 * ((s₁ - s₂) ^ 2 + (t₁ - t₂) ^ 2) := by
  have habs : |φ (a * s₁) * ψ (a * t₁) - φ (a * s₂) * ψ (a * t₂)| ≤
      a * (|s₁ - s₂| + |t₁ - t₂|) := by
    rw [show φ (a * s₁) * ψ (a * t₁) - φ (a * s₂) * ψ (a * t₂) =
        (φ (a * s₁) - φ (a * s₂)) * ψ (a * t₁) + φ (a * s₂) * (ψ (a * t₁) - ψ (a * t₂)) by ring,
      mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; refine ((mul_le_mul (hφL _ _) (hψ1 _) (abs_nonneg _) (abs_nonneg _)).trans_eq
        (mul_one _)).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg ha])
    · rw [abs_mul]; refine ((mul_le_mul (hφ1 _) (hψL _ _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg ha])
  rw [← sq_abs]
  have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
  nlinarith [sq_nonneg a, sq_nonneg (|s₁ - s₂| - |t₁ - t₂|), sq_abs (s₁ - s₂), sq_abs (t₁ - t₂)]

private abbrev singleDiagDimY (n : ℕ) : Fin 2 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => n
private abbrev singleDiagDimW (n : ℕ) : Fin 1 → ℕ := fun _ ↦ n

private noncomputable def singleDiagNet (n : ℕ) (a : ℝ) :
    OperatorChain 1 (singleDiagDimY n) (singleDiagDimW n) where
  op i y w := match i, y, w with | ⟨0, _⟩, y, w => diagTrigOp n a y w
  reg _ := 0

private theorem singleDiag_contDiff (n : ℕ) (a : ℝ) :
    ContDiff ℝ 2 (uncurryOp (singleDiagNet n a) 0) := by
  have hpi : ContDiff ℝ 2 (fun z : JointInput 1 n ↦ fun j : Fin n ↦
      Real.sin (a * coordY0 n z) * Real.sin (a * coordW j z)) :=
    contDiff_pi.mpr fun j ↦ (Real.contDiff_sin.comp (contDiff_const.mul (coordY0 n).contDiff)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (coordW j).contDiff))
  rw [show uncurryOp (singleDiagNet n a) 0 =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv ∘
        fun z : JointInput 1 n ↦ fun j : Fin n ↦
          Real.sin (a * coordY0 n z) * Real.sin (a * coordW j z) by
    ext z j; simp [uncurryOp_def, singleDiagNet, diagTrigOp, coordY0_apply, coordW_apply]]
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv).contDiff.comp hpi

private theorem singleDiag_fderiv_apply (n : ℕ) (a : ℝ) (z v : JointInput 1 n) (j : Fin n) :
    (fderiv ℝ (uncurryOp (singleDiagNet n a) 0) z v).ofLp j =
      a * Real.cos (a * z.fst.ofLp 0) * Real.sin (a * z.snd.ofLp j) * v.fst.ofLp 0 +
      a * Real.sin (a * z.fst.ofLp 0) * Real.cos (a * z.snd.ofLp j) * v.snd.ofLp j := by
  let proj : Euc n →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single j 1)
  have hproj : ∀ u : Euc n, proj u = u.ofLp j := fun u ↦ by
    simp [proj, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have h1 := proj.hasFDerivAt.comp z
    ((singleDiag_contDiff n a).differentiable (by norm_num) z).hasFDerivAt
  have h2 := hasFDerivAt_scaled_trig_prod a j Real.sin Real.sin Real.cos Real.cos
    Real.hasDerivAt_sin Real.hasDerivAt_sin z
  change HasFDerivAt (proj ∘ uncurryOp (singleDiagNet n a) 0) _ z at h1
  rw [show proj ∘ uncurryOp (singleDiagNet n a) 0 =
      fun z' : JointInput 1 n ↦ Real.sin (a * coordY0 n z') * Real.sin (a * coordW j z') by
    ext z'; simp [hproj, uncurryOp_def, singleDiagNet, diagTrigOp, coordY0_apply, coordW_apply]]
    at h1
  simpa [hproj, coordY0_apply, coordW_apply] using ContinuousLinearMap.ext_iff.mp (h1.unique h2) v

private theorem singleDiag_layerBounds (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    LayerBounds (singleDiagNet n a) 0 (Real.sqrt n * a) (a ^ 2) (Real.sqrt n * a)
      (2 * Real.sqrt n * a ^ 2) (Real.sqrt (8 * n) * a ^ 3) := by
  have hcd := singleDiag_contDiff n a
  have hdiff := hcd.differentiable (by norm_num)
  have hfJ : ∀ (z : JointInput 1 n) (j : Fin n) (k : Fin (1 + n)),
      fullJacobian (singleDiagNet n a) 0 z j k =
      match finSumFinEquiv.symm k with
      | Sum.inl _ => a * Real.cos (a * z.fst.ofLp 0) * Real.sin (a * z.snd.ofLp j)
      | Sum.inr α => if α = j then a * Real.sin (a * z.fst.ofLp 0) * Real.cos (a * z.snd.ofLp j)
          else 0 := fun z j k ↦ by
    rw [fullJacobian_apply, singleDiag_fderiv_apply, jointBasisVec_def]
    cases finSumFinEquiv.symm k with
    | inl β => rw [Fin.eq_zero β]; simp [EuclideanSpace.single]
    | inr α =>
      simp only [mkJoint_fst, mkJoint_snd, PiLp.zero_apply, mul_zero, zero_add,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      by_cases hα : α = j
      · subst hα; simp
      · simp [hα, Ne.symm hα]
  have hfH : ∀ (z : JointInput 1 n) (j : Fin n) (α β : Fin (1 + n)),
      fullHessian (singleDiagNet n a) 0 z j α β =
      match finSumFinEquiv.symm α, finSumFinEquiv.symm β with
      | Sum.inl _, Sum.inl _ => -(a ^ 2 * Real.sin (a * z.fst.ofLp 0) * Real.sin (a * z.snd.ofLp j))
      | Sum.inl _, Sum.inr α₂ => if α₂ = j then
          a ^ 2 * Real.cos (a * z.fst.ofLp 0) * Real.cos (a * z.snd.ofLp j) else 0
      | Sum.inr α₁, Sum.inl _ => if α₁ = j then
          a ^ 2 * Real.cos (a * z.fst.ofLp 0) * Real.cos (a * z.snd.ofLp j) else 0
      | Sum.inr α₁, Sum.inr α₂ => if α₁ = j ∧ α₂ = j then
          -(a ^ 2 * Real.sin (a * z.fst.ofLp 0) * Real.sin (a * z.snd.ofLp j)) else 0 := by
    intro z j α β
    let toMat : (Fin n → Fin (1 + n) → ℝ) →L[ℝ] Matrix (Fin n) (Fin (1 + n)) ℝ :=
      ({ toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (Fin n → Fin (1 + n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin (1 + n)) ℝ).toContinuousLinearMap
    have hdiffJ : DifferentiableAt ℝ (fullJacobian (singleDiagNet n a) 0) z := by
      have hcd1 : ContDiff ℝ 1 (fullJacobian (singleDiagNet n a) 0) :=
        toMat.contDiff.comp <| contDiff_pi.mpr fun j' ↦ contDiff_pi.mpr fun k' ↦ by
          have hcomp : (fun z' ↦ fullJacobian (singleDiagNet n a) 0 z' j' k') =
              (innerSL ℝ (EuclideanSpace.single j' 1)) ∘
                ((ContinuousLinearMap.apply ℝ (Euc n) (jointBasisVec k')) ∘
                  fderiv ℝ (uncurryOp (singleDiagNet n a) 0)) := by
            ext z'; simp [fullJacobian_apply, EuclideanSpace.inner_single_left]
          rw [hcomp]
          exact (innerSL ℝ (EuclideanSpace.single j' 1)).contDiff.comp
            ((ContinuousLinearMap.apply ℝ (Euc n) (jointBasisVec k')).contDiff.comp
              (hcd.fderiv_right (m := 1) (by norm_num)))
      exact hcd1.differentiable one_ne_zero z
    let ev : Matrix (Fin n) (Fin (1 + n)) ℝ →L[ℝ] ℝ :=
      ({ toFun := fun M ↦ M j α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin n) (Fin (1 + n)) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hval : fullHessian (singleDiagNet n a) 0 z j α β =
        fderiv ℝ (fun z' ↦ fullJacobian (singleDiagNet n a) 0 z' j α) z (jointBasisVec β) := by
      have h := congr_arg (fun L ↦ L (jointBasisVec β))
        (ev.hasFDerivAt.comp z hdiffJ.hasFDerivAt).fderiv
      rw [fullHessian_apply]; exact h.symm
    rw [hval]
    cases hα : finSumFinEquiv.symm α with
    | inl _ =>
      have hfun : (fun z' ↦ fullJacobian (singleDiagNet n a) 0 z' j α) = fun z' ↦
          a * (Real.cos (a * coordY0 n z') * Real.sin (a * coordW j z')) := by
        ext z'; rw [hfJ, hα, coordY0_apply, coordW_apply, mul_assoc]
      rw [hfun, ((hasFDerivAt_scaled_trig_prod a j Real.cos Real.sin (fun t ↦ -Real.sin t) Real.cos
        Real.hasDerivAt_cos Real.hasDerivAt_sin z).const_mul a).fderiv, jointBasisVec_def]
      cases finSumFinEquiv.symm β with
      | inl β₂ =>
        rw [Fin.eq_zero β₂]; simp [coordY0_apply, coordW_apply, EuclideanSpace.single]; ring
      | inr α₂ =>
        by_cases h : α₂ = j
        · subst h; simp [coordY0_apply, coordW_apply, EuclideanSpace.single]; ring
        · simp [h, Ne.symm h, coordY0_apply, coordW_apply, EuclideanSpace.single]
    | inr α₁ =>
      by_cases hα₁ : α₁ = j
      · have hfun : (fun z' ↦ fullJacobian (singleDiagNet n a) 0 z' j α) = fun z' ↦
            a * (Real.sin (a * coordY0 n z') * Real.cos (a * coordW j z')) := by
          ext z'; rw [hfJ, hα]; simp [hα₁, coordY0_apply, coordW_apply]; ring
        rw [hfun, ((hasFDerivAt_scaled_trig_prod a j Real.sin Real.cos Real.cos
          (fun t ↦ -Real.sin t) Real.hasDerivAt_sin Real.hasDerivAt_cos z).const_mul a).fderiv,
          jointBasisVec_def]
        cases finSumFinEquiv.symm β with
        | inl β₂ =>
          rw [Fin.eq_zero β₂]; simp [hα₁, coordY0_apply, coordW_apply, EuclideanSpace.single]; ring
        | inr α₂ =>
          by_cases h : α₂ = j
          · subst h; simp [hα₁, coordY0_apply, coordW_apply, EuclideanSpace.single]; ring
          · simp [hα₁, h, Ne.symm h, coordY0_apply, coordW_apply, EuclideanSpace.single]
      · have hfun : (fun z' ↦ fullJacobian (singleDiagNet n a) 0 z' j α) = fun _ ↦ 0 := by
          ext z'; rw [hfJ, hα]; simp [hα₁]
        rw [hfun, fderiv_fun_const]; cases finSumFinEquiv.symm β <;> simp [hα₁]
  have hsum_trig : ∀ (φ ψ : ℝ → ℝ), (∀ t, |φ t| ≤ 1) → (∀ t, |ψ t| ≤ 1) →
      (∀ s t, |φ s - φ t| ≤ |s - t|) → (∀ s t, |ψ s - ψ t| ≤ |s - t|) →
      ∀ z₁ z₂ : JointInput 1 n, ∑ j : Fin n, (φ (a * z₁.fst.ofLp 0) * ψ (a * z₁.snd.ofLp j) -
          φ (a * z₂.fst.ofLp 0) * ψ (a * z₂.snd.ofLp j)) ^ 2 ≤
        2 * (n : ℝ) * a ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
    intro φ ψ hφ1 hψ1 hφL hψL z₁ z₂
    have hyn : (z₁.fst.ofLp 0 - z₂.fst.ofLp 0) ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hwn : ∑ j : Fin n, (z₁.snd.ofLp j - z₂.snd.ofLp j) ^ 2 = ‖z₁.snd - z₂.snd‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hz : ‖z₁ - z₂‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 := by
      have h := norm_mkJoint_sq (z₁.fst - z₂.fst) (z₁.snd - z₂.snd)
      rwa [mkJoint_sub, mkJoint_eta, mkJoint_eta] at h
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc ∑ j : Fin n, _ ≤ ∑ j : Fin n, 2 * a ^ 2 * ((z₁.fst.ofLp 0 - z₂.fst.ofLp 0) ^ 2 +
            (z₁.snd.ofLp j - z₂.snd.ofLp j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ scaled_trig_diff_sq_le ha.le hφ1 hψ1 hφL hψL _ _ _ _
      _ = 2 * a ^ 2 * ((n : ℝ) * ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hyn, hwn]
      _ ≤ 2 * (n : ℝ) * a ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
          have hle : (n : ℝ) * ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 ≤
              (n : ℝ) * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
            nlinarith [sq_nonneg ‖z₁.snd - z₂.snd‖]
          rw [hz]; exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  refine ⟨hcd, fun (y : Euc 1) (w : Euc n) ↦ ?_, fun (y : Euc 1) (w : Euc n) ↦ ?_,
    fun (y : Euc 1) (w : Euc n) ↦ ?_, fun (y₁ y₂ : Euc 1) (w : Euc n) ↦ ?_,
    fun (z₁ : JointInput 1 n) (z₂ : JointInput 1 n) ↦ ?_,
    fun (z₁ : JointInput 1 n) (z₂ : JointInput 1 n) ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun (v : Euc 1) ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      partialFDeriv₁_eq_comp _ 0 hdiff y w]
    calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, a ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [ContinuousLinearMap.comp_apply, singleDiag_fderiv_apply, jointInlCLM_apply]
          simp only [mkJoint_fst, mkJoint_snd, PiLp.zero_apply, mul_zero, add_zero,
            Real.norm_eq_abs, sq_abs]
          have hv : (v.ofLp 0) ^ 2 ≤ ‖v‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using
              (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le v 0)
          have hc := mul_sq_le_one_of_abs (Real.abs_cos_le_one (a * y.ofLp 0))
            (Real.abs_sin_le_one (a * w.ofLp j))
          rw [show (a * Real.cos (a * y.ofLp 0) * Real.sin (a * w.ofLp j) * v.ofLp 0) ^ 2 =
              a ^ 2 * ((Real.cos (a * y.ofLp 0) * Real.sin (a * w.ofLp j)) ^ 2 *
                (v.ofLp 0) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v.ofLp 0)]) (sq_nonneg a)
      _ = (Real.sqrt n * a * ‖v‖) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  · refine (ContinuousLinearMap.opNorm_le_bound _ ha.le fun (u : Euc n) ↦ ?_).trans
        (le_mul_of_one_le_left ha.le (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
      EuclideanSpace.norm_sq_eq, partialFDeriv₂_eq_comp _ 0 hdiff y w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, singleDiag_fderiv_apply, jointInrCLM_apply]
    simp only [mkJoint_fst, mkJoint_snd, PiLp.zero_apply, mul_zero, zero_add,
      Real.norm_eq_abs, sq_abs]
    have hc := mul_sq_le_one_of_abs (Real.abs_sin_le_one (a * y.ofLp 0))
      (Real.abs_cos_le_one (a * w.ofLp j))
    rw [show (a * Real.sin (a * y.ofLp 0) * Real.cos (a * w.ofLp j) * u.ofLp j) ^ 2 =
        a ^ 2 * ((Real.sin (a * y.ofLp 0) * Real.cos (a * w.ofLp j)) ^ 2 * (u.ofLp j) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u.ofLp j)]) (sq_nonneg a)
  · refine tensorOpNorm_le_of_bound _ (sq_nonneg a) fun (A : Matrix (Fin n) (Fin 1) ℝ) ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
      frobenius_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun (j : Fin n) _ ↦ ?_
    rw [tensorMatrixProd_apply, Real.norm_eq_abs, sq_abs]
    have hm_eq : ∀ α : Fin n, mixedHessian₂₁ (singleDiagNet n a) 0 y w j α (0 : Fin 1) =
        if α = j then a ^ 2 * Real.cos (a * y.ofLp 0) * Real.cos (a * w.ofLp j) else 0 :=
      fun α ↦ by rw [mixedHessian₂₁_eq_fullHessian _ 0 hcd, hfH]; simp
    change (∑ α : Fin n, ∑ β : Fin 1,
        mixedHessian₂₁ (singleDiagNet n a) 0 y w j α β * A α β) ^ 2 ≤
      (a ^ 2) ^ 2 * ∑ β : Fin 1, (A j β) ^ 2
    simp_rw [Fin.sum_univ_one, hm_eq, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ j]; simp only [Finset.mem_univ, ↓reduceIte]
    have hc := mul_sq_le_one_of_abs (Real.abs_cos_le_one (a * y.ofLp 0))
      (Real.abs_cos_le_one (a * w.ofLp j))
    rw [show (a ^ 2 * Real.cos (a * y.ofLp 0) * Real.cos (a * w.ofLp j) * A j 0) ^ 2 =
        (a ^ 2) ^ 2 * ((Real.cos (a * y.ofLp 0) * Real.cos (a * w.ofLp j)) ^ 2 *
          (A j 0) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A j 0)]) (sq_nonneg (a ^ 2))
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, a ^ 2 * ‖y₁ - y₂‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simp only [singleDiagNet, diagTrigOp, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hmul : |Real.sin (a * y₁.ofLp 0) * Real.sin (a * w.ofLp j) -
              Real.sin (a * y₂.ofLp 0) * Real.sin (a * w.ofLp j)| ≤ a * ‖y₁ - y₂‖ := by
            rw [← sub_mul, abs_mul]
            have hs : |Real.sin (a * y₁.ofLp 0) - Real.sin (a * y₂.ofLp 0)| ≤
                a * |y₁.ofLp 0 - y₂.ofLp 0| :=
              (Real.abs_sin_sub_sin_le _ _).trans_eq
                (by rw [← mul_sub, abs_mul, abs_of_nonneg ha.le])
            refine ((mul_le_mul hs (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
              (mul_one _)).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
            simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 0
          simpa [mul_pow, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hmul
      _ = (Real.sqrt n * a * ‖y₁ - y₂‖) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), frobenius_norm_sq]
    have hsp : ∀ j : Fin n, ∑ k : Fin (1 + n),
        (fullJacobian (singleDiagNet n a) 0 z₁ j k -
          fullJacobian (singleDiagNet n a) 0 z₂ j k) ^ 2 =
        a ^ 2 * (Real.cos (a * z₁.fst.ofLp 0) * Real.sin (a * z₁.snd.ofLp j) -
          Real.cos (a * z₂.fst.ofLp 0) * Real.sin (a * z₂.snd.ofLp j)) ^ 2 +
        a ^ 2 * (Real.sin (a * z₁.fst.ofLp 0) * Real.cos (a * z₁.snd.ofLp j) -
          Real.sin (a * z₂.fst.ofLp 0) * Real.cos (a * z₂.snd.ofLp j)) ^ 2 := fun j ↦ by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp_rw [hfJ, Equiv.symm_apply_apply, Fin.sum_univ_one]
      rw [Finset.sum_eq_single j (fun α _ hα ↦ by simp [hα]) (by simp)]; simp; ring
    change ∑ j : Fin n, ∑ k : Fin (1 + n),
      (fullJacobian (singleDiagNet n a) 0 z₁ j k -
        fullJacobian (singleDiagNet n a) 0 z₂ j k) ^ 2 ≤ _
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hb1 := hsum_trig Real.cos Real.sin Real.abs_cos_le_one Real.abs_sin_le_one
      Real.abs_cos_sub_cos_le Real.abs_sin_sub_sin_le z₁ z₂
    have hb2 := hsum_trig Real.sin Real.cos Real.abs_sin_le_one Real.abs_cos_le_one
      Real.abs_sin_sub_sin_le Real.abs_cos_sub_cos_le z₁ z₂
    rw [show (2 * Real.sqrt n * a ^ 2 * ‖z₁ - z₂‖) ^ 2 = 4 * (n : ℝ) * a ^ 4 * ‖z₁ - z₂‖ ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring]
    nlinarith [sq_nonneg a]
  · rw [← sq_le_sq₀ (tensorFrobeniusNorm_nonneg _) (by positivity), tensorFrobeniusNorm_sq]
    have hsp : ∀ j : Fin n, ∑ α : Fin (1 + n), ∑ β : Fin (1 + n),
        (fullHessian (singleDiagNet n a) 0 z₁ j α β -
          fullHessian (singleDiagNet n a) 0 z₂ j α β) ^ 2 =
        2 * a ^ 4 * (Real.sin (a * z₁.fst.ofLp 0) * Real.sin (a * z₁.snd.ofLp j) -
          Real.sin (a * z₂.fst.ofLp 0) * Real.sin (a * z₂.snd.ofLp j)) ^ 2 +
        2 * a ^ 4 * (Real.cos (a * z₁.fst.ofLp 0) * Real.cos (a * z₁.snd.ofLp j) -
          Real.cos (a * z₂.fst.ofLp 0) * Real.cos (a * z₂.snd.ofLp j)) ^ 2 := fun j ↦ by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp_rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, hfH, Equiv.symm_apply_apply,
        Fin.sum_univ_one]
      rw [Finset.sum_eq_single j (fun α₂ _ hα₂ ↦ by simp [hα₂]) (by simp),
        Finset.sum_eq_single j (fun α₁ _ hα₁ ↦ by simp [hα₁]) (by simp),
        Finset.sum_eq_single j (fun α₂ _ hα₂ ↦ by simp [hα₂]) (by simp)]; simp; ring
    change ∑ j : Fin n, ∑ α : Fin (1 + n), ∑ β : Fin (1 + n),
      (fullHessian (singleDiagNet n a) 0 z₁ j α β -
        fullHessian (singleDiagNet n a) 0 z₂ j α β) ^ 2 ≤ _
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hb1 := hsum_trig Real.sin Real.sin Real.abs_sin_le_one Real.abs_sin_le_one
      Real.abs_sin_sub_sin_le Real.abs_sin_sub_sin_le z₁ z₂
    have hb2 := hsum_trig Real.cos Real.cos Real.abs_cos_le_one Real.abs_cos_le_one
      Real.abs_cos_sub_cos_le Real.abs_cos_sub_cos_le z₁ z₂
    rw [show (Real.sqrt (8 * n) * a ^ 3 * ‖z₁ - z₂‖) ^ 2 = 8 * (n : ℝ) * a ^ 6 * ‖z₁ - z₂‖ ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
    nlinarith [sq_nonneg (a ^ 2)]

/-! ### Erratum 1: Frobenius-norm counterexample to Lemma 2 (`main.tex:630`) -/

private abbrev err1DimY (k : Fin 4) : ℕ := if k.1 = 2 then 3 else 1
private abbrev err1DimW (k : Fin 3) : ℕ := if k.1 = 1 then 3 else 1

private noncomputable def err1Net : OperatorChain 3 err1DimY err1DimW where
  op i y w := match i, y, w with
    | ⟨0, _⟩, y, w => diagTrigOp 1 (1 / 10) y w
    | ⟨1, _⟩, y, w => diagTrigOp 3 (1 / 10) y w
    | ⟨2, _⟩, y, _ => toEuc1 (y.ofLp 0)
  reg w := ‖w‖ ^ 2 / 2

private theorem err1_hasOperatorSmoothness :
    HasOperatorSmoothness err1Net 1 (1 / 100) 1 (1 / 25) (1 / 200) := by
  refine hasOperatorSmoothness_of_layerBounds one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) fun i ↦ ?_
  fin_cases i
  · change LayerBounds err1Net 0 _ _ _ _ _
    have hb := singleDiag_layerBounds 1 (by omega) (a := 1 / 10) (by norm_num)
    have hu : uncurryOp err1Net 0 = uncurryOp (singleDiagNet 1 (1 / 10)) 0 := by
      ext z j; simp [uncurryOp_def, err1Net, singleDiagNet]
    have hcd : ContDiff ℝ 2 (uncurryOp err1Net 0) := hu ▸ hb.contDiff
    have hJ : fullJacobian err1Net 0 = fullJacobian (singleDiagNet 1 (1 / 10)) 0 := by
      ext z j k; simp [fullJacobian_apply, hu]
    have hH : fullHessian err1Net 0 = fullHessian (singleDiagNet 1 (1 / 10)) 0 := by
      ext z j α β; simp [fullHessian_apply, hJ]
    have hsq8 : Real.sqrt (8 * (1 : ℕ)) ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine (LayerBounds.mono (⟨hcd, fun y w ↦ by
      have h := hb.p1 y w; rw [partialFDeriv₁_eq_comp _ 0 (hb.contDiff.differentiable (by simp))]
        at h; rw [partialFDeriv₁_eq_comp _ 0 (hcd.differentiable (by simp)), hu]; exact h,
      fun y w ↦ by
        have h := hb.p2 y w
        rw [partialFDeriv₂_eq_comp _ 0 (hb.contDiff.differentiable (by simp))] at h
        rw [partialFDeriv₂_eq_comp _ 0 (hcd.differentiable (by simp)), hu]; exact h,
      fun y w ↦ by
        rw [show mixedHessian₂₁ err1Net 0 y w = mixedHessian₂₁ (singleDiagNet 1 (1 / 10)) 0 y w by
          ext j α β; rw [mixedHessian₂₁_eq_fullHessian _ 0 hcd, hH,
            ← mixedHessian₂₁_eq_fullHessian _ 0 hb.contDiff]]; exact hb.m21 y w,
      fun y₁ y₂ w ↦ hb.lipOp y₁ y₂ w, fun z₁ z₂ ↦ by rw [hJ]; exact hb.lipJ z₁ z₂,
      fun z₁ z₂ ↦ by rw [hH]; exact hb.lipH z₁ z₂⟩ : LayerBounds err1Net 0 _ _ _ _ _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((mul_le_mul_of_nonneg_right hsq8 (by positivity)).trans (by norm_num)))
  · change LayerBounds err1Net 1 _ _ _ _ _
    have hb := singleDiag_layerBounds 3 (by omega) (a := 1 / 10) (by norm_num)
    have hu : uncurryOp err1Net 1 = uncurryOp (singleDiagNet 3 (1 / 10)) 0 := by
      ext z j; simp [uncurryOp_def, err1Net, singleDiagNet]
    have hcd : ContDiff ℝ 2 (uncurryOp err1Net 1) := hu ▸ hb.contDiff
    have hJ : fullJacobian err1Net 1 = fullJacobian (singleDiagNet 3 (1 / 10)) 0 := by
      ext z j k; simp [fullJacobian_apply, hu]
    have hH : fullHessian err1Net 1 = fullHessian (singleDiagNet 3 (1 / 10)) 0 := by
      ext z j α β; simp [fullHessian_apply, hJ]
    have hsq3 : Real.sqrt (3 : ℕ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq24 : Real.sqrt (8 * (3 : ℕ)) ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine (LayerBounds.mono (⟨hcd, fun y w ↦ by
      have h := hb.p1 y w; rw [partialFDeriv₁_eq_comp _ 0 (hb.contDiff.differentiable (by simp))]
        at h; rw [partialFDeriv₁_eq_comp _ 1 (hcd.differentiable (by simp)), hu]; exact h,
      fun y w ↦ by
        have h := hb.p2 y w
        rw [partialFDeriv₂_eq_comp _ 0 (hb.contDiff.differentiable (by norm_num))] at h
        rw [partialFDeriv₂_eq_comp _ 1 (hcd.differentiable (by norm_num)), hu]; exact h,
      fun y w ↦ by
        rw [show mixedHessian₂₁ err1Net 1 y w = mixedHessian₂₁ (singleDiagNet 3 (1 / 10)) 0 y w by
          ext j α β; rw [mixedHessian₂₁_eq_fullHessian _ 1 hcd, hH,
            ← mixedHessian₂₁_eq_fullHessian _ 0 hb.contDiff]]; exact hb.m21 y w,
      fun y₁ y₂ w ↦ hb.lipOp y₁ y₂ w, fun z₁ z₂ ↦ by rw [hJ]; exact hb.lipJ z₁ z₂,
      fun z₁ z₂ ↦ by rw [hH]; exact hb.lipH z₁ z₂⟩ : LayerBounds err1Net 1 _ _ _ _ _)
      ((mul_le_mul_of_nonneg_right hsq3 (by norm_num)).trans (by norm_num)) (by norm_num)
      ((mul_le_mul_of_nonneg_right hsq3 (by norm_num)).trans (by norm_num))
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq3 (by norm_num))
        (by positivity)).trans (by norm_num))
      ((mul_le_mul_of_nonneg_right hsq24 (by positivity)).trans (by norm_num)))
  · change LayerBounds err1Net 2 _ _ _ _ _
    let L : JointInput 3 1 →L[ℝ] Euc 1 :=
      ((innerSL ℝ (EuclideanSpace.single (0 : Fin 3) 1)).comp
        ((ContinuousLinearMap.fst ℝ (Euc 3) (Euc 1)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc 3) (Euc 1)).toContinuousLinearMap)).smulRight
        (oneVec 1)
    have hL : uncurryOp err1Net 2 = L := by
      ext z j; rw [Fin.eq_zero j]
      simp [uncurryOp_def, err1Net, toEuc1_apply, L, EuclideanSpace.inner_single_left]
    have hnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      have hLz : (L z).ofLp 0 = z.fst.ofLp 0 := by
        simp [L, EuclideanSpace.inner_single_left]
      rw [hLz, Real.norm_eq_abs, sq_abs]
      have h1 : (z.fst.ofLp 0) ^ 2 ≤ ‖z.fst‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le z.fst 0)
      have h2 : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
        have h := norm_mkJoint_sq z.fst z.snd; rwa [mkJoint_eta] at h
      linarith [sq_nonneg ‖z.snd‖]
    exact (LayerBounds.of_linear err1Net 2 L hL hnorm).mono le_rfl (by norm_num) le_rfl
      (by norm_num) (by norm_num)

/-- Erratum 1 (`lemma:biased term estimation`, `main.tex:630`): under all standing assumptions,
the Frobenius-norm squared conditional Jacobian bias strictly exceeds
`2 C_{∇²f}² ‖P[ỹ - y | 𝒢_{i-1}]‖² + L_{∇²f}² P[‖ỹ - y‖⁴ | 𝒢_{i-1}]` almost surely on the perturbed
forward pass. -/
theorem erratum1_lemma_biased_term_frobenius_disproof (γ : ℝ) :
    ∃ (N : ℕ) (d_y : Fin (N + 1) → ℕ) (d_w : Fin N → ℕ) (net : OperatorChain N d_y d_w)
      (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
      (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
      (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
      (L_dl μ ℓStar σ C_df C_d2f L_f L_df L_d2f : ℝ) (i : Fin N),
      d_y (Fin.last N) = 1 ∧ IsProbabilityMeasure dataDist ∧ IsProbabilityMeasure P ∧
      HasSmoothLoss net dataDist L_dl ∧ HasPLCondition net dataDist μ ℓStar ∧
      HasStochasticOracle net dataDist σ ∧
      HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f ∧
      HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε ∧
      HasPassFiltrations P ℱ 𝒢 ℋ x (pertSgdIter net γ x δ ε 0) δ ε ∧
      (∀ᵐ ω ∂P,
        let w₀ := pertSgdIter net γ x δ ε 0 0
        2 * C_d2f ^ 2 * ‖P[fun ω' ↦
            pertForwardPass net (x 0 ω') (w₀ ω') (δ 0 ω') i.castSucc -
              forwardPass net (x 0 ω') (w₀ ω') i.castSucc | 𝒢 0 i.castSucc] ω‖ ^ 2 +
          L_d2f ^ 2 * P[fun ω' ↦ ‖
            pertForwardPass net (x 0 ω') (w₀ ω') (δ 0 ω') i.castSucc -
              forwardPass net (x 0 ω') (w₀ ω') i.castSucc‖ ^ 4 | 𝒢 0 i.castSucc] ω <
        ‖P[fun ω' ↦
            jacobian₂ net i (pertForwardPass net (x 0 ω') (w₀ ω') (δ 0 ω') i.castSucc)
              ((w₀ ω').ofLp i) -
            jacobian₂ net i (forwardPass net (x 0 ω') (w₀ ω') i.castSucc)
              ((w₀ ω').ofLp i) | 𝒢 0 i.castSucc] ω‖ ^ 2) := by
  let δ₀ : ForwardPert 3 err1DimY := fun j ↦ match j with
    | ⟨0, _⟩ => oneVec 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  have hodd : ∀ i y w, err1Net.op i (-y) w = -err1Net.op i y w := fun i y w ↦ by
    fin_cases i
    · exact diagTrigOp_neg 1 (1 / 10) y w
    · exact diagTrigOp_neg 3 (1 / 10) y w
    · ext j; simp [err1Net, toEuc1_apply]
  have hstand := oddOpChain_standing err1Net (fun _ ↦ rfl) hodd err1_hasOperatorSmoothness rfl
    (oneVec 1)
  have hsgd := constPert_hasSgdProcess (oneVec 1) δ₀ (fun _ ↦ 0)
  have : IsProbabilityMeasure (symDataDistOf (oneVec 1)) := symDataDistOf_isProb _
  have : IsProbabilityMeasure witnessP := witnessP_isProbabilityMeasure
  have hpass := hsgd.toHasPassFiltrations err1_hasOperatorSmoothness.contDiff_one
    (continuous_regGrad_of_oracle hstand.1 err1_hasOperatorSmoothness rfl hstand.2.2) γ 0
  refine ⟨3, err1DimY, err1DimW, err1Net, symDataDistOf (oneVec 1), witnessOmega, inferInstance,
    witnessP, witnessFiltrationF, constFiltrationG 3, constFiltrationH 3, scaledX (oneVec 1),
    fun _ _ ↦ δ₀, fun _ _ ↦ 0, 1, 1, 0, Real.sqrt 3 * 1 * constCv 3 1 + 1, 1, 1 / 100, 1, 1 / 25,
    1 / 200, 1, rfl, inferInstance, inferInstance, hstand.1, hstand.2.1, hstand.2.2,
    err1_hasOperatorSmoothness, hsgd, hpass, ?_⟩
  have hy_ex : ∀ ω, forwardPass err1Net (scaledX (oneVec 1) 0 ω) 0 (1 : Fin 3).castSucc = 0 :=
    fun ω ↦ by
      change forwardPass err1Net (scaledX (oneVec 1) 0 ω) 0 (0 : Fin 3).succ = 0
      rw [forwardPass_succ]; ext j; simp [err1Net, diagTrigOp]
  have hy_pt : ∀ ω, pertForwardPass err1Net (scaledX (oneVec 1) 0 ω) 0 δ₀ (1 : Fin 3).castSucc =
      oneVec 1 := fun ω ↦ by
    change pertForwardPass err1Net (scaledX (oneVec 1) 0 ω) 0 δ₀ (0 : Fin 3).succ = oneVec 1
    rw [pertForwardPass_succ]; ext j; simp [err1Net, diagTrigOp, δ₀]
  have hu1 : uncurryOp err1Net 1 = uncurryOp (singleDiagNet 3 (1 / 10)) 0 := by
    ext z j; simp [uncurryOp_def, err1Net, singleDiagNet]
  have hjac : ∀ (y : Euc 1) (j α : Fin 3), jacobian₂ err1Net 1 y 0 j α =
      if α = j then (1 / 10 : ℝ) * Real.sin ((1 / 10 : ℝ) * y.ofLp 0) else 0 := fun y j α ↦ by
    rw [jacobian₂_def, clmToMatrix_apply,
      partialFDeriv₂_eq_comp err1Net 1 (err1_hasOperatorSmoothness.differentiable 1) y 0,
      ContinuousLinearMap.comp_apply, hu1, singleDiag_fderiv_apply]
    simp [jointInrCLM_apply, EuclideanSpace.single, eq_comm]
  let M : Matrix (Fin 3) (Fin 3) ℝ := jacobian₂ err1Net 1 (oneVec 1) 0 - jacobian₂ err1Net 1 0 0
  have hM_norm : ‖M‖ ^ 2 = 3 * ((1 / 10 : ℝ) * Real.sin (1 / 10)) ^ 2 := by
    rw [frobenius_norm_sq]
    have hrow : ∀ j : Fin 3, ∑ α : Fin 3, (M j α) ^ 2 =
        ((1 / 10 : ℝ) * Real.sin (1 / 10)) ^ 2 := fun j ↦ by
      rw [Finset.sum_eq_single j (fun α _ hα ↦ by simp [M, hjac, hα]) (by simp)]; simp [M, hjac]
    simp_rw [hrow]; simp
  have hsin : (399 / 4000 : ℝ) < Real.sin (1 / 10) := by
    linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 10 by norm_num)]
  filter_upwards with ω
  simp only [pertSgdIter_zero, hy_pt, hy_ex, sub_zero, PiLp.zero_apply]
  rw [condExp_const (hpass.𝒢_le 0 (1 : Fin 3).castSucc),
    condExp_const (hpass.𝒢_le 0 (1 : Fin 3).castSucc),
    condExp_const (hpass.𝒢_le 0 (1 : Fin 3).castSucc), norm_oneVec_eq_one rfl]
  change _ < ‖M‖ ^ 2; rw [hM_norm]; nlinarith

/-! ### Erratum 2a: Counterexample to Theorem 2 (`main.tex:773`, Eq. `eqwna-1`) -/

/-- Auxiliary geometric sum `∑_{k=0}^{j} (3 C_{∇f}²)^k` from `main.tex:760, 773`. -/
def paperGeomSum3 (C_df : ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range (j + 1), (3 * C_df ^ 2) ^ k

/-- Paper's intermediate coefficient `C_{y_i}²` (`main.tex:760`). -/
def paperCySq (N : ℕ) (C_df C_d2f L_df L_d2f : ℝ) (i : ℕ) : ℝ :=
  8 * C_d2f ^ 2 * L_df ^ 2 * constCv N C_df ^ 2 *
      ∑ j ∈ Finset.Ico (i + 1) N, paperGeomSum3 C_df j * (4 * C_df ^ 2) ^ (j - i - 1) +
    2 * L_d2f ^ 2 * constCv N C_df ^ 2 * paperGeomSum3 C_df i

/-- Paper's printed bias coefficient `C^b_{δ_i}` in Eq. `eqwna-1` (`main.tex:773`). -/
def paperCbDelta (N : ℕ) (C_df L_d2f : ℝ) (i : ℕ) : ℝ :=
  8 * L_d2f ^ 2 * constCv N C_df ^ 2 *
    ∑ j ∈ Finset.Ico i N, paperGeomSum3 C_df j * (4 * C_df ^ 2) ^ (j - i)

/-- Paper's printed fourth-moment bias coefficient `C̃^b_{δ_i}` (`main.tex:774`). -/
def paperCbDeltaTilde (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ) (i : ℕ) : ℝ :=
  8 * ∑ j ∈ Finset.Ico i N, paperCySq N C_df C_d2f L_df L_d2f j * (8 * L_f ^ 4) ^ (j - i)

/-- Paper's printed backward bias coefficient `C^b_{ε_{i+1}}` (`main.tex:774`). -/
def paperCbEps (C_df : ℝ) (i : ℕ) : ℝ := 2 * ∑ j ∈ Finset.Ico 1 (i + 1), (3 * C_df ^ 2) ^ j

private noncomputable def err2aNet : OperatorChain 2 witnessDimY witnessDimW where
  op _ y w := diagTrigOp 1 (1 / 100) y w
  reg w := ‖w‖ ^ 2 / 2

private theorem err2a_hasOperatorSmoothness :
    HasOperatorSmoothness err2aNet (1 / 100) (1 / 10000) (1 / 100) (2 / 10000) (3 / 1000000) := by
  have hb := singleDiag_layerBounds 1 (by omega) (a := 1 / 100) (by norm_num)
  have hsq8 : Real.sqrt (8 * (1 : ℕ)) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine hasOperatorSmoothness_of_layerBounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fun i ↦ ?_
  have hu : uncurryOp err2aNet i = uncurryOp (singleDiagNet 1 (1 / 100)) 0 := by
    ext z j; simp [uncurryOp_def, err2aNet, singleDiagNet]
  have hcd : ContDiff ℝ 2 (uncurryOp err2aNet i) := hu ▸ hb.contDiff
  have hJ : fullJacobian err2aNet i = fullJacobian (singleDiagNet 1 (1 / 100)) 0 := by
    ext z j k; simp [fullJacobian_apply, hu]
  have hH : fullHessian err2aNet i = fullHessian (singleDiagNet 1 (1 / 100)) 0 := by
    ext z j α β; simp [fullHessian_apply, hJ]
  exact (LayerBounds.mono (⟨hcd, fun y w ↦ by
    have h := hb.p1 y w; rw [partialFDeriv₁_eq_comp _ 0 (hb.contDiff.differentiable (by norm_num))]
      at h; rw [partialFDeriv₁_eq_comp _ i (hcd.differentiable (by norm_num)), hu]; exact h,
    fun y w ↦ by
      have h := hb.p2 y w
      rw [partialFDeriv₂_eq_comp _ 0 (hb.contDiff.differentiable (by norm_num))] at h
      rw [partialFDeriv₂_eq_comp _ i (hcd.differentiable (by norm_num)), hu]; exact h,
    fun y w ↦ by
      rw [show mixedHessian₂₁ err2aNet i y w = mixedHessian₂₁ (singleDiagNet 1 (1 / 100)) 0 y w by
        ext j α β; rw [mixedHessian₂₁_eq_fullHessian _ i hcd, hH,
          ← mixedHessian₂₁_eq_fullHessian _ 0 hb.contDiff]]; exact hb.m21 y w,
    fun y₁ y₂ w ↦ hb.lipOp y₁ y₂ w, fun z₁ z₂ ↦ by rw [hJ]; exact hb.lipJ z₁ z₂,
    fun z₁ z₂ ↦ by rw [hH]; exact hb.lipH z₁ z₂⟩ : LayerBounds err2aNet i _ _ _ _ _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((mul_le_mul_of_nonneg_right hsq8 (by positivity)).trans (by norm_num)))

/-- Erratum 2a (`thm-utilde-u`, `main.tex:773`, Eq. `eqwna-1`): under all standing assumptions,
`E[‖E_t[ũ - u]‖²]` strictly exceeds the bound given by `paperCbDelta`, `paperCbDeltaTilde`, and
`paperCbEps`. -/
theorem erratum2a_thm_utilde_u_eqwna1_disproof (γ : ℝ) :
    ∃ (N : ℕ) (d_y : Fin (N + 1) → ℕ) (d_w : Fin N → ℕ) (net : OperatorChain N d_y d_w)
      (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
      (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
      (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
      (L_dl μ ℓStar σ C_df C_d2f L_f L_df L_d2f : ℝ),
      d_y (Fin.last N) = 1 ∧ IsProbabilityMeasure dataDist ∧ IsProbabilityMeasure P ∧
      HasSmoothLoss net dataDist L_dl ∧ HasPLCondition net dataDist μ ℓStar ∧
      HasStochasticOracle net dataDist σ ∧
      HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f ∧
      HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε ∧
      HasPassFiltrations P ℱ 𝒢 ℋ x (pertSgdIter net γ x δ ε 0) δ ε ∧
      (∑ k : Fin (N - 1), paperCbDelta N C_df L_d2f (k.1 + 1) *
          ∫ ω, ‖P[fun ω' ↦ δ 0 ω' (fwdIdx k) | 𝒢 0 (fwdIdx k).castSucc] ω‖ ^ 2 ∂P) +
        (∑ k : Fin (N - 1), paperCbDeltaTilde N C_df C_d2f L_f L_df L_d2f (k.1 + 1) *
          ∫ ω, ‖δ 0 ω (fwdIdx k)‖ ^ 4 ∂P) +
        (∑ k : Fin (N - 1), paperCbEps C_df (k.1 + 1) *
          ∫ ω, ‖P[fun ω' ↦ ε 0 ω' (bwdIdx k) |
            ℋ 0 (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P) <
      ∫ ω, ‖P[fun ω' ↦
        pertWeightGrad net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') (δ 0 ω') (ε 0 ω') -
          weightGrad net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') | ℱ 0] ω‖ ^ 2 ∂P := by
  let δ₀ : ForwardPert 2 witnessDimY := fun i ↦ if i = 0 then oneVec 1 else 0
  have hodd : ∀ i y w, err2aNet.op i (-y) w = -err2aNet.op i y w := fun _ y w ↦
    diagTrigOp_neg 1 (1 / 100) y w
  have hstand := oddOpChain_standing err2aNet (fun _ ↦ rfl) hodd err2a_hasOperatorSmoothness rfl
    (oneVec 1)
  have hsgd := constPert_hasSgdProcess (oneVec 1) δ₀ (fun _ ↦ 0)
  have : IsProbabilityMeasure (symDataDistOf (oneVec 1)) := symDataDistOf_isProb _
  have : IsProbabilityMeasure witnessP := witnessP_isProbabilityMeasure
  have hpass := hsgd.toHasPassFiltrations err2a_hasOperatorSmoothness.contDiff_one
    (continuous_regGrad_of_oracle hstand.1 err2a_hasOperatorSmoothness rfl hstand.2.2) γ 0
  refine ⟨2, witnessDimY, witnessDimW, err2aNet, symDataDistOf (oneVec 1), witnessOmega,
    inferInstance, witnessP, witnessFiltrationF, constFiltrationG 2, constFiltrationH 2,
    scaledX (oneVec 1), fun _ _ ↦ δ₀, fun _ _ ↦ 0, 1, 1, 0,
    Real.sqrt 2 * (1 / 100) * constCv 2 (1 / 100) + 1, 1 / 100, 1 / 10000, 1 / 100, 2 / 10000,
    3 / 1000000, rfl, inferInstance, inferInstance, hstand.1, hstand.2.1, hstand.2.2,
    err2a_hasOperatorSmoothness, hsgd, hpass, ?_⟩
  have hu1 : uncurryOp err2aNet 1 = uncurryOp (singleDiagNet 1 (1 / 100)) 0 := by
    ext z j; simp [uncurryOp_def, err2aNet, singleDiagNet]
  have hp1_zero : ∀ y : Euc 1, partialFDeriv₁ err2aNet 1 y 0 = 0 := fun y ↦ by
    rw [partialFDeriv₁_eq_comp err2aNet 1 (err2a_hasOperatorSmoothness.differentiable 1) y 0]
    ext v j; rw [Fin.eq_zero j, ContinuousLinearMap.comp_apply, hu1, singleDiag_fderiv_apply]
    simp [jointInlCLM_apply]
  have hp2_zero : ∀ y : Euc 1, partialFDeriv₂ err2aNet 1 y 0 =
      ((1 / 100 : ℝ) * Real.sin ((1 / 100 : ℝ) * y.ofLp 0)) • ContinuousLinearMap.id ℝ (Euc 1) :=
    fun y ↦ by
      rw [partialFDeriv₂_eq_comp err2aNet 1 (err2a_hasOperatorSmoothness.differentiable 1) y 0]
      ext u j; rw [Fin.eq_zero j, ContinuousLinearMap.comp_apply, hu1, singleDiag_fderiv_apply]
      simp [jointInrCLM_apply]
  let g₀ : WeightSpace 2 witnessDimW :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else toEuc1 ((1 / 100 : ℝ) * Real.sin (1 / 100))
  have hdiff_eq : ∀ ω, pertWeightGrad err2aNet (scaledX (oneVec 1) 0 ω) 0 δ₀ 0 -
      weightGrad err2aNet (scaledX (oneVec 1) 0 ω) 0 = g₀ := fun ω ↦ by
    have hy1_ex : forwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 1 = 0 := by
      change forwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 (0 : Fin 2).succ = 0
      rw [forwardPass_succ]; ext j; simp [err2aNet, diagTrigOp]
    have hy1_pt : pertForwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 δ₀ 1 = oneVec 1 := by
      change pertForwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 δ₀ (0 : Fin 2).succ = oneVec 1
      rw [pertForwardPass_succ]; ext j; simp [err2aNet, diagTrigOp, δ₀]
    have hv1_ex : backwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 1 = 0 := by
      change backwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 (1 : Fin 2).castSucc = 0
      rw [backwardPass_castSucc, show (0 : WeightSpace 2 witnessDimW).ofLp 1 = 0 from rfl,
        hp1_zero, map_zero, zero_apply]
    have hv1_pt : pertBackwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 δ₀ 0 1 = 0 := by
      change pertBackwardPass err2aNet (scaledX (oneVec 1) 0 ω) 0 δ₀ 0 (1 : Fin 2).castSucc = 0
      rw [pertBackwardPass_castSucc, show (0 : WeightSpace 2 witnessDimW).ofLp 1 = 0 from rfl,
        hp1_zero, map_zero, zero_apply]; simp
    ext i j; rw [Fin.eq_zero j]; fin_cases i
    · change ((pertWeightGrad err2aNet _ 0 δ₀ 0 - weightGrad err2aNet _ 0).ofLp 0).ofLp 0 = _
      rw [PiLp.sub_apply, weightGrad_apply, pertWeightGrad_apply, show (0 : Fin 2).succ = 1 by rfl,
        hv1_ex, hv1_pt, map_zero, map_zero, sub_self]; simp [g₀]
    · change ((pertWeightGrad err2aNet _ 0 δ₀ 0 - weightGrad err2aNet _ 0).ofLp 1).ofLp 0 = _
      rw [PiLp.sub_apply, weightGrad_apply, pertWeightGrad_apply,
        show (1 : Fin 2).castSucc = 1 by rfl, show (1 : Fin 2).succ = Fin.last 2 by rfl,
        backwardPass_last, pertBackwardPass_last, hy1_ex, hy1_pt,
        show (0 : WeightSpace 2 witnessDimW).ofLp 1 = 0 from rfl, hp2_zero, hp2_zero,
        LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, ContinuousLinearMap.adjoint_id]
      simp [g₀, toEuc1_apply]
  have hg₀_norm : ‖g₀‖ ^ 2 = ((1 / 100 : ℝ) * Real.sin (1 / 100)) ^ 2 := by
    rw [norm_weightSpace_sq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [g₀, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, PiLp.zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, toEuc1_apply,
      Real.norm_eq_abs, sq_abs]
  have hcv : constCv 2 (1 / 100) = 1 := by rw [constCv_def, max_eq_left]; norm_num
  have hcb : paperCbDelta 2 (1 / 100) (3 / 1000000) 1 =
      8 * (3 / 1000000 : ℝ) ^ 2 * (1 + 3 * (1 / 100 : ℝ) ^ 2) := by
    rw [paperCbDelta, hcv]; simp [paperGeomSum3, Finset.sum_range_succ]
  have hcbt : paperCbDeltaTilde 2 (1 / 100) (1 / 10000) (1 / 100) (2 / 10000) (3 / 1000000) 1 =
      16 * (3 / 1000000 : ℝ) ^ 2 * (1 + 3 * (1 / 100 : ℝ) ^ 2) := by
    rw [paperCbDeltaTilde, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.sub_self, pow_zero,
      mul_one, paperCySq, hcv]
    simp [paperGeomSum3, Finset.sum_range_succ]; ring
  have hfwd0 : fwdIdx (0 : Fin (2 - 1)) = 0 := Fin.ext (by simp)
  have hbwd0 : bwdIdx (0 : Fin (2 - 1)) = 1 := Fin.ext (by simp)
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pertSgdIter_zero, hdiff_eq, hfwd0, hbwd0]
  rw [condExp_const (hpass.𝒢_le 0 (Fin.castSucc 0)),
    condExp_const (hpass.ℋ_le 0 (OrderDual.toDual (1 : Fin 2).succ)),
    condExp_const (hpass.ℱ_le 0), integral_const, integral_const, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, one_smul, one_smul,
    show δ₀ (fwdIdx 0) = oneVec 1 by rw [hfwd0]; rfl, norm_oneVec_eq_one rfl, Pi.zero_apply,
    norm_zero, hg₀_norm, hcb, hcbt]
  have hsin : (99 / 10000 : ℝ) < Real.sin (1 / 100) := by
    linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 100 by norm_num)]
  nlinarith

/-! ### Erratum 2b (part 1): Pure-Hessian counterexample to `main.tex:714` -/

private abbrev dimOne4 : Fin 4 → ℕ := fun _ ↦ 1
private abbrev dimOne3 : Fin 3 → ℕ := fun _ ↦ 1

private noncomputable def err2bNet : OperatorChain 3 dimOne4 dimOne3 where
  op i y _ := match i with
    | ⟨0, _⟩ => y
    | ⟨1, _⟩ => toEuc1 (100 * Real.sin (y.ofLp 0 / 100))
    | ⟨2, _⟩ => y
  reg w := ‖w‖ ^ 2 / 2

private theorem err2b_hasOperatorSmoothness :
    HasOperatorSmoothness err2bNet 1 (1 / 10000) 1 (1 / 100) (1 / 10000) := by
  let fstCLM : JointInput 1 1 →L[ℝ] Euc 1 :=
    (ContinuousLinearMap.fst ℝ (Euc 1) (Euc 1)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc 1) (Euc 1)).toContinuousLinearMap
  have hfst_norm : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    have h := norm_left_le_norm_mkJoint z.fst z.snd; rw [mkJoint_eta] at h
    rw [one_mul]; exact h
  refine hasOperatorSmoothness_of_layerBounds one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) fun i ↦ ?_
  fin_cases i
  · exact (LayerBounds.of_linear err2bNet 0 fstCLM
      (by ext z j; simp [uncurryOp_def, err2bNet, fstCLM]) hfst_norm).mono
      le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
  · change LayerBounds err2bNet 1 _ _ _ _ _
    let toEuc1CLM : ℝ →L[ℝ] Euc 1 :=
      ({ toFun := toEuc1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        ℝ →ₗ[ℝ] Euc 1).toContinuousLinearMap
    have htoEuc1 : ∀ t, toEuc1CLM t = toEuc1 t := fun _ ↦ rfl
    have hcd1 : ContDiff ℝ 2 (uncurryOp err2bNet 1) := by
      rw [show uncurryOp err2bNet 1 = fun z ↦
          toEuc1CLM (100 * Real.sin ((1 / 100 : ℝ) * coordY0 1 z)) by
        ext z j; rw [Fin.eq_zero j]
        simp [uncurryOp_def, err2bNet, htoEuc1, toEuc1_apply, coordY0_apply, div_eq_inv_mul]]
      exact toEuc1CLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul (coordY0 1).contDiff)))
    have hdiv : ∀ z, HasFDerivAt (fun z' : JointInput 1 1 ↦ coordY0 1 z' / 100)
        ((1 / 100 : ℝ) • coordY0 1) z := fun z ↦ by
      rw [show (fun z' : JointInput 1 1 ↦ coordY0 1 z' / 100) =
          fun z' ↦ (1 / 100 : ℝ) * coordY0 1 z' by ext z'; ring]
      exact (coordY0 1).hasFDerivAt.const_mul (1 / 100 : ℝ)
    have hf1 : ∀ z, HasFDerivAt (uncurryOp err2bNet 1)
        (toEuc1CLM.comp (Real.cos (coordY0 1 z / 100) • coordY0 1)) z := fun z ↦ by
      rw [show uncurryOp err2bNet 1 = fun z' ↦ toEuc1CLM (100 * Real.sin (coordY0 1 z' / 100)) by
        ext z' j; rw [Fin.eq_zero j]
        simp [uncurryOp_def, err2bNet, htoEuc1, toEuc1_apply, coordY0_apply]]
      have h :=
        ((Real.hasDerivAt_sin (coordY0 1 z / 100)).comp_hasFDerivAt z (hdiv z)).const_mul 100
      rw [smul_smul, smul_smul, show (100 : ℝ) * Real.cos (coordY0 1 z / 100) * (1 / 100) =
        Real.cos (coordY0 1 z / 100) by ring] at h
      exact toEuc1CLM.hasFDerivAt.comp z h
    have hfin0 : (@finSumFinEquiv 1 1).symm (0 : Fin 2) = Sum.inl 0 := by decide
    have hfin1 : (@finSumFinEquiv 1 1).symm (1 : Fin 2) = Sum.inr 0 := by decide
    have hJ1 : ∀ z, fullJacobian err2bNet 1 z = Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦
        if k = 0 then Real.cos (coordY0 1 z / 100) else 0 := fun z ↦ by
      ext j k; rw [Fin.eq_zero j, fullJacobian_apply, (hf1 z).fderiv, jointBasisVec_def]
      fin_cases k
      · simp [hfin0, htoEuc1, toEuc1_apply, coordY0_apply, EuclideanSpace.single]
      · simp [hfin1, htoEuc1, toEuc1_apply, coordY0_apply, EuclideanSpace.single]
    have hH1 : ∀ z j α β, fullHessian err2bNet 1 z j α β =
        if α = 0 ∧ β = 0 then -((1 / 100 : ℝ) * Real.sin (coordY0 1 z / 100)) else 0 := by
      intro z j α β; rw [Fin.eq_zero j, fullHessian_apply]
      let m0 : ℝ →L[ℝ] Matrix (Fin 1) (Fin 2) ℝ :=
        ({ toFun := fun t ↦ Matrix.of fun _ k ↦ if k = 0 then t else 0
           map_add' := fun _ _ ↦ by ext _ k; fin_cases k <;> simp
           map_smul' := fun _ _ ↦ by ext _ k; fin_cases k <;> simp } :
          ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 2) ℝ).toContinuousLinearMap
      have hm0 : ∀ t, m0 t = Matrix.of fun _ k ↦ if k = 0 then t else 0 := fun _ ↦ rfl
      have hdJ : HasFDerivAt (fun z' : JointInput 1 1 ↦ m0 (Real.cos (coordY0 1 z' / 100)))
          (m0.comp ((-Real.sin (coordY0 1 z / 100)) • ((1 / 100 : ℝ) • coordY0 1))) z :=
        m0.hasFDerivAt.comp z ((Real.hasDerivAt_cos _).comp_hasFDerivAt z (hdiv z))
      rw [show fullJacobian err2bNet 1 =
          fun z' ↦ m0 (Real.cos (coordY0 1 z' / 100)) from funext hJ1,
        hdJ.fderiv, jointBasisVec_def]
      fin_cases α <;> fin_cases β <;>
        simp [hfin0, hfin1, hm0, coordY0_apply, EuclideanSpace.single]; ring
    have hy_lip : ∀ z₁ z₂ : JointInput 1 1, |coordY0 1 z₁ - coordY0 1 z₂| ≤ ‖z₁ - z₂‖ :=
      fun z₁ z₂ ↦ by
        rw [coordY0_apply, coordY0_apply]
        have h1 : |z₁.fst.ofLp 0 - z₂.fst.ofLp 0| ≤ ‖z₁.fst - z₂.fst‖ := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z₁.fst - z₂.fst) 0
        have h2 := norm_left_le_norm_mkJoint (z₁.fst - z₂.fst) (z₁.snd - z₂.snd)
        rw [mkJoint_sub, mkJoint_eta, mkJoint_eta] at h2
        exact h1.trans h2
    refine ⟨hcd1, fun y w ↦ ?_, fun y w ↦ ?_, fun y w ↦ ?_, fun y₁ y₂ w ↦ ?_,
      fun (z₁ z₂ : JointInput 1 1) ↦ ?_, fun (z₁ z₂ : JointInput 1 1) ↦ ?_⟩
    · rw [partialFDeriv₁_eq_comp err2bNet 1 (hcd1.differentiable (by norm_num)) y w,
        (hf1 (mkJoint y w)).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, jointInlCLM_apply, coordY0_apply,
        mkJoint_fst, htoEuc1, toEuc1_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      nlinarith [Real.cos_sq_le_one (y.ofLp 0 / 100), sq_nonneg (v.ofLp 0)]
    · rw [partialFDeriv₂_def, show (fun w' : Euc 1 ↦ err2bNet.op 1 y w') =
        fun _ ↦ toEuc1 (100 * Real.sin (y.ofLp 0 / 100)) from rfl, fderiv_fun_const]; simp
    · refine (tensorOpNorm_le_frobeniusNorm _).trans ?_
      rw [tensorFrobeniusNorm_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
        mixedHessian₂₁_eq_fullHessian err2bNet 1 hcd1, hH1]
      simp
    · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [err2bNet, PiLp.sub_apply, toEuc1_apply, Real.norm_eq_abs, sq_abs]
      have hmul : |100 * Real.sin (y₁.ofLp 0 / 100) - 100 * Real.sin (y₂.ofLp 0 / 100)| ≤
          |y₁.ofLp 0 - y₂.ofLp 0| := by
        rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 100 by norm_num)]
        have h := Real.abs_sin_sub_sin_le (y₁.ofLp 0 / 100) (y₂.ofLp 0 / 100)
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 100 by norm_num)] at h; linarith
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmul
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), frobenius_norm_sq]
      change ∑ j : Fin 1, ∑ k : Fin 2,
        (fullJacobian err2bNet 1 z₁ j k - fullJacobian err2bNet 1 z₂ j k) ^ 2 ≤ _
      rw [Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [hJ1, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_self,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have h := Real.abs_cos_sub_cos_le (coordY0 1 z₁ / 100) (coordY0 1 z₂ / 100)
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 100 by norm_num)] at h; rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (by linarith [hy_lip z₁ z₂])
    · rw [← sq_le_sq₀ (tensorFrobeniusNorm_nonneg _) (by positivity), tensorFrobeniusNorm_sq]
      change ∑ j : Fin 1, ∑ α : Fin 2, ∑ β : Fin 2,
        (fullHessian err2bNet 1 z₁ j α β - fullHessian err2bNet 1 z₂ j α β) ^ 2 ≤ _
      rw [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hH1, Fin.isValue, and_self, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        and_false, false_and, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      have h := Real.abs_sin_sub_sin_le (coordY0 1 z₁ / 100) (coordY0 1 z₂ / 100)
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 100 by norm_num)] at h
      have habs : |-((1 / 100 : ℝ) * Real.sin (coordY0 1 z₁ / 100)) -
          -((1 / 100 : ℝ) * Real.sin (coordY0 1 z₂ / 100))| ≤ (1 / 10000 : ℝ) * ‖z₁ - z₂‖ := by
        rw [show -((1 / 100 : ℝ) * Real.sin (coordY0 1 z₁ / 100)) -
            -((1 / 100 : ℝ) * Real.sin (coordY0 1 z₂ / 100)) =
            -(1 / 100 : ℝ) * (Real.sin (coordY0 1 z₁ / 100) - Real.sin (coordY0 1 z₂ / 100))
            by ring, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 1 / 100 by norm_num)]
        linarith [hy_lip z₁ z₂]
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
  · exact (LayerBounds.of_linear err2bNet 2 fstCLM
      (by ext z j; simp [uncurryOp_def, err2bNet, fstCLM]) hfst_norm).mono
      le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- Erratum 2b (part 1, `main.tex:714`): on a three-layer `OperatorChain` satisfying all standing
assumptions, the backward recursion inequality using `C_{∇²f}²` in place of `L_{∇f}²` fails
strictly (even after correcting the `main.tex:715` index typo `ỹ_{i-1} - y_{i-1}` to `ỹ_i - y_i`).
-/
theorem erratum2b_backward_recursion_pureHessian_disproof (γ : ℝ) :
    ∃ (N : ℕ) (d_y : Fin (N + 1) → ℕ) (d_w : Fin N → ℕ) (net : OperatorChain N d_y d_w)
      (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
      (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
      (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
      (L_dl μ ℓStar σ C_df C_d2f L_f L_df L_d2f : ℝ) (i : Fin N),
      d_y (Fin.last N) = 1 ∧ IsProbabilityMeasure dataDist ∧ IsProbabilityMeasure P ∧
      HasSmoothLoss net dataDist L_dl ∧ HasPLCondition net dataDist μ ℓStar ∧
      HasStochasticOracle net dataDist σ ∧
      HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f ∧
      HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε ∧
      HasPassFiltrations P ℱ 𝒢 ℋ x (pertSgdIter net γ x δ ε 0) δ ε ∧
      3 * C_df ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertBackwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') (δ 0 ω') (ε 0 ω') i.succ -
            backwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') i.succ |
          ℋ 0 (OrderDual.toDual i.succ)] ω‖ ^ 2 ∂P +
        6 * constCv N C_df ^ 2 * C_d2f ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertForwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') (δ 0 ω') i.castSucc -
            forwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') i.castSucc |
          𝒢 0 i.castSucc] ω‖ ^ 2 ∂P +
        3 * constCv N C_df ^ 2 * L_d2f ^ 2 * ∫ ω, ‖
          pertForwardPass net (x 0 ω) (pertSgdIter net γ x δ ε 0 0 ω) (δ 0 ω) i.castSucc -
            forwardPass net (x 0 ω) (pertSgdIter net γ x δ ε 0 0 ω) i.castSucc‖ ^ 4 ∂P +
        3 * ∫ ω, ‖P[fun ω' ↦ ε 0 ω' i | ℋ 0 (OrderDual.toDual i.succ)] ω‖ ^ 2 ∂P <
      ∫ ω, ‖P[fun ω' ↦
        pertBackwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') (δ 0 ω') (ε 0 ω')
          i.castSucc - backwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') i.castSucc |
        ℋ 0 (OrderDual.toDual i.castSucc)] ω‖ ^ 2 ∂P := by
  let x₀ : Euc 1 := toEuc1 (Real.pi / 2 * 100)
  let δ₀ : ForwardPert 3 dimOne4 := fun j ↦ if j = 0 then oneVec 1 else 0
  have hodd : ∀ i y w, err2bNet.op i (-y) w = -err2bNet.op i y w := fun i y w ↦ by
    fin_cases i
    · rfl
    · ext j; simp [err2bNet, toEuc1_apply, neg_div, Real.sin_neg]
    · rfl
  have hstand := oddOpChain_standing err2bNet (fun _ ↦ rfl) hodd err2b_hasOperatorSmoothness rfl x₀
  have hsgd := constPert_hasSgdProcess x₀ δ₀ (fun _ ↦ 0)
  have : IsProbabilityMeasure (symDataDistOf x₀) := symDataDistOf_isProb x₀
  have : IsProbabilityMeasure witnessP := witnessP_isProbabilityMeasure
  have hpass := hsgd.toHasPassFiltrations err2b_hasOperatorSmoothness.contDiff_one
    (continuous_regGrad_of_oracle hstand.1 err2b_hasOperatorSmoothness rfl hstand.2.2) γ 0
  refine ⟨3, dimOne4, dimOne3, err2bNet, symDataDistOf x₀, witnessOmega, inferInstance, witnessP,
    witnessFiltrationF, constFiltrationG 3, constFiltrationH 3, scaledX x₀, fun _ _ ↦ δ₀,
    fun _ _ ↦ 0, 1, 1, 0, Real.sqrt 3 * 1 * constCv 3 1 + 1, 1, 1 / 10000, 1, 1 / 100, 1 / 10000,
    1, rfl, inferInstance, inferInstance, hstand.1, hstand.2.1, hstand.2.2,
    err2b_hasOperatorSmoothness, hsgd, hpass, ?_⟩
  have hp1_2 : ∀ y : Euc 1, partialFDeriv₁ err2bNet 2 y 0 = ContinuousLinearMap.id ℝ (Euc 1) :=
    fun y ↦ by rw [partialFDeriv₁_def, show (fun y' : Euc 1 ↦ err2bNet.op 2 y' 0) = fun y' ↦ y'
      from rfl, fderiv_fun_id]
  have hp1_1 : ∀ y : Euc 1, partialFDeriv₁ err2bNet 1 y 0 =
      Real.cos (y.ofLp 0 / 100) • ContinuousLinearMap.id ℝ (Euc 1) := fun y ↦ by
    have hc : HasFDerivAt (fun y' : Euc 1 ↦ y'.ofLp 0 / 100)
        ((1 / 100 : ℝ) • innerSL ℝ (oneVec 1)) y := by
      rw [show (fun y' : Euc 1 ↦ y'.ofLp 0 / 100) = fun y' ↦ (1 / 100 : ℝ) *
          (innerSL ℝ (oneVec 1)) y' by
        ext y'; simp [innerSL_apply_apply, PiLp.inner_apply, div_eq_inv_mul]]
      exact (innerSL ℝ (oneVec 1)).hasFDerivAt.const_mul (1 / 100 : ℝ)
    have hs := (((Real.hasDerivAt_sin (y.ofLp 0 / 100)).comp_hasFDerivAt y hc).const_mul
      100).smul_const (oneVec 1)
    have hfd : HasFDerivAt (fun y' : Euc 1 ↦ err2bNet.op 1 y' 0)
        (Real.cos (y.ofLp 0 / 100) • ContinuousLinearMap.id ℝ (Euc 1)) y := by
      rw [show (fun y' : Euc 1 ↦ err2bNet.op 1 y' 0) =
          fun y' ↦ (100 * Real.sin (y'.ofLp 0 / 100)) • oneVec 1 by
        ext y' k; rw [Fin.eq_zero k]; simp [err2bNet, toEuc1_apply]]
      have hl : ((100 : ℝ) • Real.cos (y.ofLp 0 / 100) • (1 / 100 : ℝ) •
          innerSL ℝ (oneVec 1)).smulRight (oneVec 1) =
          Real.cos (y.ofLp 0 / 100) • ContinuousLinearMap.id ℝ (Euc 1) := by
        ext v k; rw [Fin.eq_zero k]; simp [innerSL_apply_apply, PiLp.inner_apply]; ring
      rw [hl] at hs; exact hs
    rw [partialFDeriv₁_def, hfd.fderiv]
  have hy1_ex : ∀ x : Euc 1, forwardPass err2bNet x 0 (1 : Fin 3).castSucc = x := fun x ↦ by
    change forwardPass err2bNet x 0 (0 : Fin 3).succ = x
    rw [forwardPass_succ, Fin.castSucc_zero, forwardPass_zero]; rfl
  have hy1_pt : ∀ x : Euc 1, pertForwardPass err2bNet x 0 δ₀ (1 : Fin 3).castSucc = x + oneVec 1 :=
    fun x ↦ by
      change pertForwardPass err2bNet x 0 δ₀ (0 : Fin 3).succ = _
      rw [pertForwardPass_succ, Fin.castSucc_zero, pertForwardPass_zero]; simp [err2bNet, δ₀]
  have hv2_eq : ∀ x : Euc 1, pertBackwardPass err2bNet x 0 δ₀ 0 (1 : Fin 3).succ = oneVec 1 ∧
      backwardPass err2bNet x 0 (1 : Fin 3).succ = oneVec 1 := fun x ↦ by
    change pertBackwardPass err2bNet x 0 δ₀ 0 (2 : Fin 3).castSucc = _ ∧
      backwardPass err2bNet x 0 (2 : Fin 3).castSucc = _
    rw [pertBackwardPass_castSucc, backwardPass_castSucc, show (2 : Fin 3).succ = Fin.last 3 by rfl,
      pertBackwardPass_last, backwardPass_last,
      show (0 : WeightSpace 3 dimOne3).ofLp 2 = 0 from rfl, hp1_2, hp1_2,
      ContinuousLinearMap.adjoint_id]
    simp
  have hdv1_eq : ∀ x : Euc 1, pertBackwardPass err2bNet x 0 δ₀ 0 (1 : Fin 3).castSucc -
      backwardPass err2bNet x 0 (1 : Fin 3).castSucc =
      (Real.cos ((x.ofLp 0 + 1) / 100) - Real.cos (x.ofLp 0 / 100)) • oneVec 1 := fun x ↦ by
    rw [pertBackwardPass_castSucc, backwardPass_castSucc, (hv2_eq x).1, (hv2_eq x).2,
      hy1_pt x, hy1_ex x, show (0 : WeightSpace 3 dimOne3).ofLp 1 = 0 from rfl, hp1_1, hp1_1,
      LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, ContinuousLinearMap.adjoint_id]
    simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.zero_apply, add_zero, ← sub_smul,
      PiLp.add_apply, oneVec_apply]
  have hdv1_sm : StronglyMeasurable[constFiltrationH 3 0 (OrderDual.toDual (1 : Fin 3).castSucc)]
      (fun ω ↦ pertBackwardPass err2bNet (scaledX x₀ 0 ω) 0 δ₀ 0 (1 : Fin 3).castSucc -
        backwardPass err2bNet (scaledX x₀ 0 ω) 0 (1 : Fin 3).castSucc) := by
    have h1 := (hpass.measurable_pertBackwardPass err2b_hasOperatorSmoothness.contDiff_one 0
      (1 : Fin 3).castSucc).stronglyMeasurable
    have h2 := ((hpass.measurable_backwardPass err2b_hasOperatorSmoothness.contDiff_one 0
      (1 : Fin 3).castSucc).stronglyMeasurable).mono
      (hpass.𝒢_le_ℋ 0 0 (OrderDual.toDual (1 : Fin 3).castSucc))
    have hsub := h1.sub h2
    convert hsub using 1; ext ω; simp only [Pi.sub_apply, pertSgdIter_zero]; rfl
  have hdv1_int : Integrable (fun ω ↦
      pertBackwardPass err2bNet (scaledX x₀ 0 ω) 0 δ₀ 0 (1 : Fin 3).castSucc -
        backwardPass err2bNet (scaledX x₀ 0 ω) 0 (1 : Fin 3).castSucc) witnessP := by
    refine (integrable_const (2 : ℝ)).mono'
      (hdv1_sm.mono (hpass.ℋ_le 0 _)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hdv1_eq, norm_smul, norm_oneVec_eq_one rfl, mul_one, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (((scaledX x₀ 0 ω).ofLp 0 + 1) / 100)
    have h2 := Real.abs_cos_le_one ((scaledX x₀ 0 ω).ofLp 0 / 100)
    linarith [abs_sub (Real.cos (((scaledX x₀ 0 ω).ofLp 0 + 1) / 100))
      (Real.cos ((scaledX x₀ 0 ω).ofLp 0 / 100))]
  have hcond_dv1 := condExp_of_stronglyMeasurable
    (hpass.ℋ_le 0 (OrderDual.toDual (1 : Fin 3).castSucc)) hdv1_sm hdv1_int
  have hI_lhs : ∫ ω, ‖pertBackwardPass err2bNet (scaledX x₀ 0 ω) 0 δ₀ 0 (1 : Fin 3).castSucc -
      backwardPass err2bNet (scaledX x₀ 0 ω) 0 (1 : Fin 3).castSucc‖ ^ 2 ∂witnessP =
      Real.sin (1 / 100) ^ 2 := by
    let g : Euc 1 → ℝ := fun x ↦ (Real.cos ((x.ofLp 0 + 1) / 100) - Real.cos (x.ofLp 0 / 100)) ^ 2
    have hg_cont : Continuous g := by
      have hc : Continuous (fun x : Euc 1 ↦ x.ofLp 0) :=
        (innerSL ℝ (oneVec 1)).continuous.congr fun x ↦ by
          simp [innerSL_apply_apply, PiLp.inner_apply]
      exact ((Real.continuous_cos.comp ((hc.add continuous_const).div_const 100)).sub
        (Real.continuous_cos.comp (hc.div_const 100))).pow 2
    simp_rw [show ∀ ω, ‖pertBackwardPass err2bNet (scaledX x₀ 0 ω) 0 δ₀ 0 (1 : Fin 3).castSucc -
        backwardPass err2bNet (scaledX x₀ 0 ω) 0 (1 : Fin 3).castSucc‖ ^ 2 = g (scaledX x₀ 0 ω)
      from fun ω ↦ by
        rw [hdv1_eq, norm_smul, norm_oneVec_eq_one rfl, mul_one, Real.norm_eq_abs, sq_abs]]
    rw [← integral_map ((hsgd.x_meas 0).mono (hpass.𝒢_le 0 0) le_rfl).aemeasurable
      hg_cont.aestronglyMeasurable, hsgd.x_law 0, integral_symDataDistOf]
    have hg1 : g x₀ = Real.sin (1 / 100) ^ 2 := by
      simp only [g, x₀, toEuc1_apply, add_div,
        mul_div_cancel_right₀ _ (by norm_num : (100 : ℝ) ≠ 0),
        add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.cos_pi_div_two]; ring
    have hg2 : g (-x₀) = Real.sin (1 / 100) ^ 2 := by
      simp only [g, x₀, PiLp.neg_apply, toEuc1_apply, add_div, neg_div,
        mul_div_cancel_right₀ _ (by norm_num : (100 : ℝ) ≠ 0),
        show -(Real.pi / 2) + 1 / 100 = -(Real.pi / 2 - 1 / 100) by ring, Real.cos_neg,
        Real.cos_pi_div_two_sub, Real.cos_pi_div_two]; ring
    rw [hg1, hg2]; simp only [smul_eq_mul]; ring
  have hcv : constCv 3 1 = 1 := by rw [constCv_def]; norm_num
  simp only [pertSgdIter_zero, (hv2_eq _).1, (hv2_eq _).2, sub_self, hy1_pt, hy1_ex,
    add_sub_cancel_left, hcv]
  rw [hcond_dv1, hI_lhs, condExp_const (hpass.ℋ_le 0 (OrderDual.toDual (1 : Fin 3).succ)),
    condExp_const (hpass.𝒢_le 0 (1 : Fin 3).castSucc),
    condExp_const (hpass.ℋ_le 0 (OrderDual.toDual (1 : Fin 3).succ))]
  simp only [Pi.zero_apply, norm_zero, norm_oneVec_eq_one rfl, integral_const, probReal_univ,
    one_smul]
  have hsin : (99 / 10000 : ℝ) < Real.sin (1 / 100) := by
    linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 100 by norm_num)]
  nlinarith

/-! ### Erratum 2b (part 2): Reversed tower-monotonicity counterexample (`main.tex:711`) -/

private abbrev revOmega : Type := (ℕ × Fin 2) → Bool
private noncomputable def revBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance instIsProbRevBool : IsProbabilityMeasure revBool :=
  ⟨by simp only [revBool, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩

private noncomputable def revP : Measure revOmega := Measure.infinitePi fun _ ↦ revBool
private instance instIsProbRevP : IsProbabilityMeasure revP := by dsimp only [revP]; infer_instance
private noncomputable def revRadVec (b : Bool) : Euc 1 := if b then oneVec 1 else -oneVec 1

@[instance_reducible]
private def revSigmaOf (S : Set (ℕ × Fin 2)) : MeasurableSpace revOmega :=
  MeasurableSpace.comap (S.domRestrict ·) inferInstance

private theorem revSigmaOf_mono {S T : Set (ℕ × Fin 2)} (hST : S ⊆ T) :
    revSigmaOf S ≤ revSigmaOf T := by
  have hproj : Measurable (fun (f : T → Bool) (p : S) ↦ f ⟨p.1, hST p.2⟩) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [revSigmaOf, revSigmaOf, show (fun ω : revOmega ↦ S.domRestrict ω) =
      (fun (f : T → Bool) (p : S) ↦ f ⟨p.1, hST p.2⟩) ∘ (fun ω : revOmega ↦ T.domRestrict ω) from
    rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

private theorem rev_meas_eval {S : Set (ℕ × Fin 2)} {p : ℕ × Fin 2} (hp : p ∈ S) :
    Measurable[revSigmaOf S] (fun ω : revOmega ↦ ω p) := by
  rw [show (fun ω : revOmega ↦ ω p) =
      (fun f : S → Bool ↦ f ⟨p, hp⟩) ∘ (fun ω ↦ S.domRestrict ω) from rfl]
  exact (measurable_pi_apply (⟨p, hp⟩ : S)).comp (Measurable.of_comap_le le_rfl)

/-- Erratum 2b (part 2, `main.tex:711`): on `witnessNet` with a concrete `HasSgdProcess` /
`HasPassFiltrations` instance (all standing assumptions satisfied), `ℋ_{i+1} ≤ ℋ_i` reverses the
tower inequality: `E[‖E^{ℋ_2}[Z]‖²] = 0 < 1 = E[‖E^{ℋ_1}[Z]‖²]` for both `Z = ε₂` and
`Z = ṽ₁ - v₁`. -/
theorem erratum2b_reversed_tower_monotonicity_disproof (γ : ℝ) :
    ∃ (N : ℕ) (d_y : Fin (N + 1) → ℕ) (d_w : Fin N → ℕ) (net : OperatorChain N d_y d_w)
      (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
      (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
      (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
      (L_dl μ ℓStar σ C_df C_d2f L_f L_df L_d2f : ℝ) (i : Fin N),
      d_y (Fin.last N) = 1 ∧ IsProbabilityMeasure dataDist ∧ IsProbabilityMeasure P ∧
      HasSmoothLoss net dataDist L_dl ∧ HasPLCondition net dataDist μ ℓStar ∧
      HasStochasticOracle net dataDist σ ∧
      HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f ∧
      HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε ∧
      HasPassFiltrations P ℱ 𝒢 ℋ x (pertSgdIter net γ x δ ε 0) δ ε ∧
      ℋ 0 (OrderDual.toDual i.succ) ≤ ℋ 0 (OrderDual.toDual i.castSucc) ∧
      ∫ ω, ‖P[fun ω' ↦ ε 0 ω' i | ℋ 0 (OrderDual.toDual i.succ)] ω‖ ^ 2 ∂P <
        ∫ ω, ‖P[fun ω' ↦ ε 0 ω' i | ℋ 0 (OrderDual.toDual i.castSucc)] ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖P[fun ω' ↦
          pertBackwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') (δ 0 ω') (ε 0 ω')
            i.castSucc - backwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') i.castSucc |
          ℋ 0 (OrderDual.toDual i.succ)] ω‖ ^ 2 ∂P <
        ∫ ω, ‖P[fun ω' ↦
          pertBackwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') (δ 0 ω') (ε 0 ω')
            i.castSucc - backwardPass net (x 0 ω') (pertSgdIter net γ x δ ε 0 0 ω') i.castSucc |
          ℋ 0 (OrderDual.toDual i.castSucc)] ω‖ ^ 2 ∂P := by
  let sF : ℕ → Set (ℕ × Fin 2) := fun t ↦ {p | p.1 < t}
  let sG : ℕ → Set (ℕ × Fin 2) := fun t ↦ {p | p.1 < t ∨ (p.1 = t ∧ p.2 = 0)}
  let sH : ℕ → (Fin 3)ᵒᵈ → Set (ℕ × Fin 2) := fun t k ↦
    {p | p.1 < t ∨ (p.1 = t ∧ (p.2 = 0 ∨ (p.2 = 1 ∧ ((OrderDual.ofDual k : Fin 3) : ℕ) ≤ 1)))}
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace revOmega) :=
    ⟨fun t ↦ revSigmaOf (sF t), fun _ _ h ↦ revSigmaOf_mono fun _ hp ↦ Nat.lt_of_lt_of_le hp h,
      fun t ↦ (Set.measurable_restrict (sF t)).comap_le⟩
  let 𝒢 : ℕ → Filtration (Fin 3) (inferInstance : MeasurableSpace revOmega) := fun t ↦
    ⟨fun _ ↦ revSigmaOf (sG t), fun _ _ _ ↦ le_rfl,
      fun _ ↦ (Set.measurable_restrict (sG t)).comap_le⟩
  let ℋ : ℕ → Filtration (Fin 3)ᵒᵈ (inferInstance : MeasurableSpace revOmega) := fun t ↦
    ⟨fun k ↦ revSigmaOf (sH t k), fun _ _ h ↦ revSigmaOf_mono fun _ hp ↦ by
      have hk : ((OrderDual.ofDual _ : Fin 3) : ℕ) ≤ ((OrderDual.ofDual _ : Fin 3) : ℕ) :=
        OrderDual.toDual_le_toDual.mp h
      rcases hp with hlt | ⟨heq, h0 | ⟨h1, hk1⟩⟩
      exacts [Or.inl hlt, Or.inr ⟨heq, Or.inl h0⟩, Or.inr ⟨heq, Or.inr ⟨h1, hk.trans hk1⟩⟩],
      fun k ↦ (Set.measurable_restrict (sH t k)).comap_le⟩
  let x : ℕ → revOmega → Euc 1 := fun t ω ↦ revRadVec (ω (t, 0))
  let δ : ℕ → revOmega → ForwardPert 2 witnessDimY := fun _ _ _ ↦ 0
  let ε : ℕ → revOmega → BackwardPert 2 witnessDimY := fun t ω i ↦
    if i = 1 then revRadVec (ω (t, 1)) else 0
  have hsgd : HasSgdProcess witnessDataDist revP ℱ 𝒢 ℋ x δ ε := by
    refine ⟨fun t ↦ revSigmaOf_mono fun _ hp ↦ Or.inl hp,
      fun t ↦ revSigmaOf_mono fun _ hp ↦ by
        rcases hp with hlt | ⟨heq, h0⟩; exacts [Or.inl hlt, Or.inr ⟨heq, Or.inl h0⟩],
      fun t ↦ revSigmaOf_mono fun _ hp ↦ by
        rcases hp with hlt | ⟨heq, _⟩; exacts [Nat.lt_succ_of_lt hlt, Nat.lt_succ_of_le heq.le],
      fun t ↦ (measurable_of_countable revRadVec).comp (rev_meas_eval (by simp [sG])),
      fun _ _ ↦ measurable_const,
      fun t (i : Fin 2) ↦ by
        fin_cases i
        · simp [ε]
        · exact (measurable_of_countable revRadVec).comp (rev_meas_eval (by simp [sH])),
      fun t ↦ ?_, fun t ↦ ?_⟩
    · have hm : Measurable revRadVec := measurable_of_countable revRadVec
      rw [show x t = revRadVec ∘ fun ω : revOmega ↦ ω (t, 0) from rfl,
        ← Measure.map_map hm (measurable_pi_apply (t, 0)), revP, Measure.infinitePi_map_eval,
        revBool, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
        Measure.map_smul _ hm.aemeasurable, Measure.map_dirac, Measure.map_dirac]
      simp only [revRadVec, ite_true, witnessDataDist_def]; exact add_comm _ _
    · let S₀ : Set (ℕ × Fin 2) := {(t, 0)}
      have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ revBool)
        (show Disjoint S₀ (sF t) by rw [Set.disjoint_singleton_left]; simp [sF])
      exact ProbabilityTheory.indep_of_indep_of_le hind
        (Measurable.comap_le ((measurable_of_countable revRadVec).comp
          (rev_meas_eval (by simp [S₀])))) le_rfl
  have : IsProbabilityMeasure witnessDataDist := witnessDataDist_isProbabilityMeasure
  have hpass := hsgd.toHasPassFiltrations witness_hasOperatorSmoothness.contDiff_one
    (continuous_regGrad_of_oracle witness_hasSmoothLoss witness_hasOperatorSmoothness rfl
      witness_hasStochasticOracle) γ 0
  refine ⟨2, witnessDimY, witnessDimW, witnessNet, witnessDataDist, revOmega, inferInstance, revP,
    ℱ, 𝒢, ℋ, x, δ, ε, 1, 1, 0, 2, 1, 1, 1, 2, 3, 1, rfl, inferInstance, instIsProbRevP,
    witness_hasSmoothLoss, witness_hasPLCondition, witness_hasStochasticOracle,
    witness_hasOperatorSmoothness, hsgd, hpass,
    (ℋ 0).mono (OrderDual.toDual_le_toDual.mpr (by decide)), ?_⟩
  have hε_eq : ∀ ω, pertBackwardPass witnessNet (x 0 ω) 0 (δ 0 ω) (ε 0 ω) (1 : Fin 2).castSucc -
      backwardPass witnessNet (x 0 ω) 0 (1 : Fin 2).castSucc = ε 0 ω 1 := fun ω ↦ by
    have hy : pertForwardPass witnessNet (x 0 ω) 0 (δ 0 ω) (1 : Fin 2).castSucc =
        forwardPass witnessNet (x 0 ω) 0 (1 : Fin 2).castSucc := by
      change pertForwardPass witnessNet (x 0 ω) 0 (δ 0 ω) (0 : Fin 2).succ =
        forwardPass witnessNet (x 0 ω) 0 (0 : Fin 2).succ
      rw [pertForwardPass_succ, forwardPass_succ, Fin.castSucc_zero, pertForwardPass_zero,
        forwardPass_zero]; simp [δ]
    rw [pertBackwardPass_castSucc, backwardPass_castSucc, show (1 : Fin 2).succ = Fin.last 2 by rfl,
      pertBackwardPass_last, backwardPass_last, hy, add_sub_cancel_left]
  have hε_sm1 : StronglyMeasurable[ℋ 0 (OrderDual.toDual (1 : Fin 2).castSucc)]
      (fun ω ↦ ε 0 ω 1) := (hpass.ε_meas 0 1).stronglyMeasurable
  have hε_int : Integrable (fun ω ↦ ε 0 ω 1) revP :=
    (integrable_const (1 : ℝ)).mono' (hε_sm1.mono (hpass.ℋ_le 0 _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [ε, ↓reduceIte, revRadVec]; split <;> simp [norm_oneVec_eq_one rfl])
  have hI1 : ∫ ω, ‖revP[fun ω' ↦ ε 0 ω' 1 |
      ℋ 0 (OrderDual.toDual (1 : Fin 2).castSucc)] ω‖ ^ 2 ∂revP = 1 := by
    rw [condExp_of_stronglyMeasurable (hpass.ℋ_le 0 _) hε_sm1 hε_int]
    simp_rw [show ∀ ω, ‖ε 0 ω 1‖ ^ 2 = (1 : ℝ) from fun ω ↦ by
      simp only [ε, ↓reduceIte, revRadVec]; split <;> simp [norm_oneVec_eq_one rfl]]
    simp
  let S₁ : Set (ℕ × Fin 2) := {(0, 1)}
  have hind1 : Indep (revSigmaOf S₁) (ℋ 0 (OrderDual.toDual (1 : Fin 2).succ)) revP :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ revBool)
      (by rw [Set.disjoint_singleton_left]; simp [sH])
  have hcond2 : revP[fun ω' ↦ ε 0 ω' 1 | ℋ 0 (OrderDual.toDual (1 : Fin 2).succ)] =ᵐ[revP]
      fun _ ↦ ∫ ω', ε 0 ω' 1 ∂revP :=
    condExp_indep_eq ((Set.measurable_restrict S₁).comap_le) (hpass.ℋ_le 0 _)
      (by simp only [ε, ↓reduceIte]; exact ((measurable_of_countable revRadVec).comp
        (rev_meas_eval (by simp [S₁]))).stronglyMeasurable) hind1
  have hmean : ∫ ω', ε 0 ω' 1 ∂revP = 0 := by
    have hm : Measurable revRadVec := measurable_of_countable revRadVec
    simp_rw [show ∀ ω' : revOmega, ε 0 ω' 1 = revRadVec (ω' (0, 1)) from fun _ ↦ by simp [ε]]
    rw [← integral_map (measurable_pi_apply (0, 1)).aemeasurable hm.aestronglyMeasurable, revP,
      Measure.infinitePi_map_eval, revBool,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [revRadVec]
  have hI2 : ∫ ω, ‖revP[fun ω' ↦ ε 0 ω' 1 |
      ℋ 0 (OrderDual.toDual (1 : Fin 2).succ)] ω‖ ^ 2 ∂revP = 0 := by
    rw [integral_congr_ae (hcond2.mono fun ω hω ↦ by
      rw [hω, hmean, norm_zero, zero_pow two_ne_zero]), integral_zero]
  refine ⟨by rw [hI1, hI2]; exact zero_lt_one, ?_⟩
  simp only [pertSgdIter_zero, hε_eq]; rw [hI1, hI2]; exact zero_lt_one

/-! ### Erratum 3: Analytic refutation of the Corollary 1 geometric sum (`main.tex:1008`) -/

/-- Erratum 3 (Corollary 1 proof step, `main.tex:1008`): for every `C : ℝ`, there exists `T ≥ 2`
such that `C * (Real.log T / T) < ∑ t ∈ Finset.range T, (1 - Real.log T / T) ^ (T - t)`. -/
theorem erratum3_corollary1_geom_sum_disproof :
    ∀ C : ℝ, ∃ T : ℕ, 2 ≤ T ∧
      C * (Real.log T / T) < ∑ t ∈ Finset.range T, (1 - Real.log T / T) ^ (T - t) := by
  intro C
  let T : ℕ := max 16 (Nat.ceil (16 * max C 0) + 1)
  have hT16 : 16 ≤ T := le_max_left _ _
  have hT2 : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  let a : ℝ := Real.log T / T
  have ha_pos : 0 < a := div_pos (Real.log_pos (by exact_mod_cast (show 1 < T by omega))) hT_pos
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have ha_lt : a < 2 / Real.sqrt T := by
    have hlog : Real.log T < 2 * Real.sqrt T := by
      have h := Real.log_le_sub_one_of_pos hsqrt_pos; rw [Real.log_sqrt hT_pos.le] at h; linarith
    dsimp only [a]; rw [div_lt_div_iff₀ hT_pos hsqrt_pos]
    exact (mul_lt_mul_of_pos_right hlog hsqrt_pos).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt hT_pos.le])
  have ha_half : a ≤ 1 / 2 := by
    have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by norm_num) hT_pos.le]; norm_num; exact_mod_cast hT16
    exact ha_lt.le.trans (by rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith)
  have hpow_le : (1 - a) ^ T ≤ 1 / 2 := by
    have h2 : (1 - a) ^ T ≤ (Real.exp (-a)) ^ T :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) T
    rw [← Real.exp_nat_mul, show (T : ℝ) * (-a) = -Real.log T by
      dsimp only [a]; field_simp [hT_pos.ne'], Real.exp_neg, Real.exp_log hT_pos] at h2
    exact h2.trans (by rw [one_div, inv_le_inv₀ hT_pos (by norm_num)]; exact_mod_cast hT2)
  have hsum_ge : 1 / 4 ≤ a * ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) := by
    have hsum_eq : ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) =
        (1 - a) * ∑ k ∈ Finset.range T, (1 - a) ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k ↦ (1 - a) * (1 - a) ^ k) T]
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [← pow_succ', show T - 1 - t + 1 = T - t by have := Finset.mem_range.mp ht; omega]
    have hgeom : a * ∑ k ∈ Finset.range T, (1 - a) ^ k = 1 - (1 - a) ^ T := by
      have h := geom_sum_mul (1 - a) T; rw [show 1 - a - 1 = -a by ring] at h; linarith
    rw [hsum_eq, show a * ((1 - a) * ∑ k ∈ Finset.range T, (1 - a) ^ k) =
      (1 - a) * (a * ∑ k ∈ Finset.range T, (1 - a) ^ k) by ring, hgeom]; nlinarith
  have hC_lt : C * a ^ 2 < 1 / 4 := by
    have ha2 : a ^ 2 < 4 / (T : ℝ) := by
      have hsq := (sq_lt_sq₀ ha_pos.le (by positivity)).mpr ha_lt
      rwa [show (2 / Real.sqrt T) ^ 2 = 4 / (T : ℝ) by
        rw [div_pow, Real.sq_sqrt hT_pos.le]; norm_num] at hsq
    have hCT : 16 * max C 0 < (T : ℝ) := by
      have h1 : ((Nat.ceil (16 * max C 0) : ℝ) + 1) ≤ (T : ℝ) := by
        exact_mod_cast (le_max_right 16 (Nat.ceil (16 * max C 0) + 1))
      linarith [Nat.le_ceil (16 * max C 0)]
    refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg a)).trans_lt ?_
    rcases eq_or_lt_of_le (le_max_right C 0) with h0 | hpos
    · rw [← h0, zero_mul]; norm_num
    · calc max C 0 * a ^ 2 < max C 0 * (4 / (T : ℝ)) := mul_lt_mul_of_pos_left ha2 hpos
        _ = (16 * max C 0) / (4 * (T : ℝ)) := by ring
        _ < (T : ℝ) / (4 * (T : ℝ)) := div_lt_div_of_pos_right hCT (by positivity)
        _ = 1 / 4 := by field_simp [hT_pos.ne']
  exact ⟨T, hT2, lt_of_mul_lt_mul_left (by linarith) ha_pos.le⟩

end Papers.arxiv_2602_20646
