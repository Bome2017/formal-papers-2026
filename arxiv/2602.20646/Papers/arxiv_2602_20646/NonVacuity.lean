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

public import Papers.arxiv_2602_20646.SgdProcess
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Intended-Domain Non-Vacuity Witness for Perturbed SGD

Concrete two-layer `OperatorChain` (`witnessNet`), symmetric `±1` Rademacher sample law
(`witnessDataDist`), and infinite-product probability space (`witnessP`) jointly satisfying
`HasSmoothLoss`, `HasPLCondition`, `HasStochasticOracle`, `HasOperatorSmoothness`,
`HasSgdProcess`, `HasPassFiltrations`, and `HasIterGradOracle` with explicit non-degeneracy
witnesses under standard Lean axioms (`exists_joint_nondegenerate_witness`).
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Dimensions, concrete two-layer chain, and symmetric data distribution -/

/-- Layer activation dimensions `(d₀, d₁, d₂) = (1, 1, 1)` for the two-layer witness. -/
abbrev witnessDimY : Fin 3 → ℕ := fun _ ↦ 1

/-- Layer parameter dimensions `(d_{w₁}, d_{w₂}) = (1, 1)` for the two-layer witness. -/
abbrev witnessDimW : Fin 2 → ℕ := fun _ ↦ 1

/-- Sample space `(ℕ × Fin 3) → Bool` carrying i.i.d. Rademacher bits for `x`, `δ`, `ε`. -/
abbrev witnessOmega : Type := (ℕ × Fin 3) → Bool

private noncomputable def toEuc1 : ℝ →L[ℝ] Euc 1 :=
  LinearMap.mkContinuous
    ({ toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : ℝ →ₗ[ℝ] Euc 1)
    1 fun t ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      exact le_of_eq (by simp [Real.norm_eq_abs, sq_abs]; rfl)

private theorem toEuc1_apply (t : ℝ) : toEuc1 t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private noncomputable def jointCoord₁ : JointInput 1 1 →L[ℝ] ℝ :=
  (innerSL ℝ (oneVec 1)).comp ((ContinuousLinearMap.fst ℝ (Euc 1) (Euc 1)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc 1) (Euc 1)).toContinuousLinearMap)

private noncomputable def jointCoord₂ : JointInput 1 1 →L[ℝ] ℝ :=
  (innerSL ℝ (oneVec 1)).comp ((ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc 1) (Euc 1)).toContinuousLinearMap)

private theorem jointCoord₁_apply (z : JointInput 1 1) : jointCoord₁ z = z.fst.ofLp 0 := by
  change (innerSL ℝ (oneVec 1)) z.fst = z.fst.ofLp 0
  simp [innerSL_apply_apply, PiLp.inner_apply]

private theorem jointCoord₂_apply (z : JointInput 1 1) : jointCoord₂ z = z.snd.ofLp 0 := by
  change (innerSL ℝ (oneVec 1)) z.snd = z.snd.ofLp 0
  simp [innerSL_apply_apply, PiLp.inner_apply]

private noncomputable def mat12CLM : (ℝ × ℝ) →L[ℝ] Matrix (Fin 1) (Fin 2) ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun p ↦ Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = 0 then p.1 else p.2
       map_add' := fun _ _ ↦ by ext i k; fin_cases k <;> simp
       map_smul' := fun _ _ ↦ by ext i k; fin_cases k <;> simp } :
      (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 1) (Fin 2) ℝ)
    2 fun p ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)),
        frobenius_norm_sq, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      have h1 := (sq_le_sq₀ (norm_nonneg p.1) (norm_nonneg p)).mpr (norm_fst_le p)
      have h2 := (sq_le_sq₀ (norm_nonneg p.2) (norm_nonneg p)).mpr (norm_snd_le p)
      simp only [Real.norm_eq_abs, sq_abs] at h1 h2
      nlinarith [sq_nonneg ‖p‖]

private theorem mat12CLM_apply (p : ℝ × ℝ) (j : Fin 1) (k : Fin 2) :
    mat12CLM p j k = if k = 0 then p.1 else p.2 := rfl

private noncomputable def mkWitnessWeight (a b : ℝ) : WeightSpace 2 witnessDimW :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then toEuc1 a else toEuc1 b

private theorem mkWitnessWeight_zero (a b : ℝ) : (mkWitnessWeight a b).ofLp 0 = toEuc1 a := rfl
private theorem mkWitnessWeight_one (a b : ℝ) : (mkWitnessWeight a b).ofLp 1 = toEuc1 b := rfl

private theorem adjoint_smul_id (c : ℝ) :
    ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℝ (Euc 1)) =
      c • ContinuousLinearMap.id ℝ (Euc 1) := by
  rw [LinearIsometryEquiv.map_smul, ContinuousLinearMap.adjoint_id]

private theorem smul_id_apply (c : ℝ) (v : Euc 1) :
    (c • ContinuousLinearMap.id ℝ (Euc 1)) v = c • v := rfl

/-- Concrete two-layer nonlinear chain `f_i(y, w) = sin(y₀) cos(w₀)`, `R(w) = ‖w‖² / 2`. -/
noncomputable def witnessNet : OperatorChain 2 witnessDimY witnessDimW where
  op := fun _ y w ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (y.ofLp 0) * Real.cos (w.ofLp 0))
  reg := fun w ↦ ‖w‖ ^ 2 / 2

/-- Coordinate formula for `witnessNet.op`. -/
@[simp] theorem witnessNet_op_apply (i : Fin 2)
    (y : EuclideanSpace ℝ (Fin (witnessDimY i.castSucc)))
    (w : EuclideanSpace ℝ (Fin (witnessDimW i))) :
    witnessNet.op i y w =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (y.ofLp 0) * Real.cos (w.ofLp 0)) := by rfl

/-- Regularizer formula for `witnessNet.reg`. -/
@[simp] theorem witnessNet_reg_apply (w : WeightSpace 2 witnessDimW) :
    witnessNet.reg w = ‖w‖ ^ 2 / 2 := by rfl

/-- Symmetric `±1` Rademacher data distribution on `ℝ¹`. -/
noncomputable def witnessDataDist : Measure (EuclideanSpace ℝ (Fin (witnessDimY 0))) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (oneVec 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-oneVec 1)

/-- Defining formula for `witnessDataDist`. -/
theorem witnessDataDist_def :
    witnessDataDist = (1 / 2 : ℝ≥0∞) • Measure.dirac (oneVec 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-oneVec 1) := by rfl

/-- `witnessDataDist` is a probability measure. -/
theorem witnessDataDist_isProbabilityMeasure : IsProbabilityMeasure witnessDataDist := by
  refine ⟨?_⟩
  simp only [witnessDataDist_def, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-! ### Exact objective, smoothness, PL condition, and stochastic oracle -/

private theorem witnessDataDist_integrable {E : Type*} [NormedAddCommGroup E]
    (f : Euc 1 → E) : Integrable f witnessDataDist := by
  rw [witnessDataDist_def]
  exact ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private theorem integral_witnessDataDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Euc 1 → E) :
    ∫ x, f x ∂witnessDataDist = (1 / 2 : ℝ) • f (oneVec 1) + (1 / 2 : ℝ) • f (-oneVec 1) := by
  rw [witnessDataDist_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private theorem witness_forwardPass_neg (x : Euc 1) (w : WeightSpace 2 witnessDimW) (k : Fin 3) :
    forwardPass witnessNet (-x) w k = - forwardPass witnessNet x w k := by
  refine Fin.induction (by simp) (fun i ih ↦ ?_) k
  ext j
  simp only [forwardPass_succ, witnessNet_op_apply, ih, PiLp.neg_apply, Real.sin_neg, neg_mul]

/-- Exact population loss equals the quadratic potential `‖w‖² / 2`. -/
theorem witness_populationLoss_apply (w : WeightSpace 2 witnessDimW) :
    populationLoss witnessNet witnessDataDist w = ‖w‖ ^ 2 / 2 := by
  rw [populationLoss_def, show (fun x ↦ sampleLoss witnessNet x w) =
      fun x ↦ compositeEval witnessNet x w + ‖w‖ ^ 2 / 2 from
    funext fun x ↦ by rw [sampleLoss_def, witnessNet_reg_apply], integral_witnessDataDist,
    show compositeEval witnessNet (-oneVec 1) w = - compositeEval witnessNet (oneVec 1) w from by
      rw [compositeEval_def, compositeEval_def, witness_forwardPass_neg, inner_neg_left]]
  simp only [smul_eq_mul]; ring

/-- Functional form of `witness_populationLoss_apply`. -/
theorem witness_populationLoss_eq :
    populationLoss witnessNet witnessDataDist = fun w ↦ ‖w‖ ^ 2 / 2 :=
  funext witness_populationLoss_apply

/-- Exact gradient of the population loss equals the identity `w`. -/
theorem witness_gradient_populationLoss (w : WeightSpace 2 witnessDimW) :
    gradient (populationLoss witnessNet witnessDataDist) w = w := by
  rw [witness_populationLoss_eq]
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt w)).gradient

/-- `witnessNet` satisfies Assumption 1 (`HasSmoothLoss`) with `L_{∇ℓ} = 1`. -/
theorem witness_hasSmoothLoss : HasSmoothLoss witnessNet witnessDataDist 1 := by
  refine ⟨one_pos, ?_⟩
  rw [show gradient (populationLoss witnessNet witnessDataDist) = id from
    funext witness_gradient_populationLoss, witness_populationLoss_eq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- `witnessNet` satisfies Assumption 4 (`HasPLCondition`) with `μ = 1` and `ℓ* = 0`. -/
theorem witness_hasPLCondition : HasPLCondition witnessNet witnessDataDist 1 0 := by
  refine ⟨TauCeti.isPolyakLojasiewicz_iff.mpr ⟨one_pos, fun w ↦ ?_⟩⟩
  rw [witness_populationLoss_apply, witness_gradient_populationLoss, sub_zero]
  exact ⟨by positivity, by ring_nf; rfl⟩

private theorem hasFDerivAt_trig_prod (f g df dg : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (z : JointInput 1 1) :
    HasFDerivAt (fun z' : JointInput 1 1 ↦ f (jointCoord₁ z') * g (jointCoord₂ z'))
      ((df (jointCoord₁ z) * g (jointCoord₂ z)) • jointCoord₁ +
        (f (jointCoord₁ z) * dg (jointCoord₂ z)) • jointCoord₂) z := by
  have h1 : HasFDerivAt (fun z' : JointInput 1 1 ↦ f (jointCoord₁ z'))
      (df (jointCoord₁ z) • jointCoord₁) z :=
    (hf (jointCoord₁ z)).comp_hasFDerivAt z jointCoord₁.hasFDerivAt
  have h2 : HasFDerivAt (fun z' : JointInput 1 1 ↦ g (jointCoord₂ z'))
      (dg (jointCoord₂ z) • jointCoord₂) z :=
    (hg (jointCoord₂ z)).comp_hasFDerivAt z jointCoord₂.hasFDerivAt
  have hm := h1.mul h2
  have hlin : f (jointCoord₁ z) • (dg (jointCoord₂ z) • jointCoord₂) +
      g (jointCoord₂ z) • (df (jointCoord₁ z) • jointCoord₁) =
      (df (jointCoord₁ z) * g (jointCoord₂ z)) • jointCoord₁ +
        (f (jointCoord₁ z) * dg (jointCoord₂ z)) • jointCoord₂ := by
    ext v; simp [smul_eq_mul]; ring
  rw [hlin] at hm; exact hm

private theorem witness_uncurryOp_eq (i : Fin 2) :
    uncurryOp witnessNet i = fun z' ↦
      toEuc1 (Real.sin (jointCoord₁ z') * Real.cos (jointCoord₂ z')) := by
  ext z' j; rw [Fin.eq_zero j]
  simp only [uncurryOp_def, witnessNet_op_apply, toEuc1_apply, jointCoord₁_apply,
    jointCoord₂_apply]

private theorem witness_hasFDerivAt_uncurryOp (i : Fin 2) (z : JointInput 1 1) :
    HasFDerivAt (uncurryOp witnessNet i)
      (toEuc1.comp ((Real.cos (jointCoord₁ z) * Real.cos (jointCoord₂ z)) • jointCoord₁ +
        (-(Real.sin (jointCoord₁ z) * Real.sin (jointCoord₂ z))) • jointCoord₂)) z := by
  rw [witness_uncurryOp_eq]
  have hp := hasFDerivAt_trig_prod Real.sin Real.cos Real.cos (fun t ↦ -Real.sin t)
    Real.hasDerivAt_sin Real.hasDerivAt_cos z
  simp only [mul_neg] at hp; exact toEuc1.hasFDerivAt.comp z hp

private theorem witness_contDiff (i : Fin 2) : ContDiff ℝ 2 (uncurryOp witnessNet i) := by
  rw [witness_uncurryOp_eq]
  exact toEuc1.contDiff.comp ((Real.contDiff_sin.comp jointCoord₁.contDiff).mul
    (Real.contDiff_cos.comp jointCoord₂.contDiff))

private theorem witness_partialFDeriv₁ (i : Fin 2) (y w : Euc 1) :
    partialFDeriv₁ witnessNet i y w =
      (Real.cos (y.ofLp 0) * Real.cos (w.ofLp 0)) • ContinuousLinearMap.id ℝ (Euc 1) := by
  rw [partialFDeriv₁_eq_comp witnessNet i ((witness_contDiff i).differentiable (by norm_num)) y w,
    (witness_hasFDerivAt_uncurryOp i (mkJoint y w)).fderiv]
  ext v j; rw [Fin.eq_zero j]
  simp [ContinuousLinearMap.comp_apply, jointInlCLM_apply, jointCoord₁_apply, jointCoord₂_apply,
    toEuc1_apply]

private theorem witness_partialFDeriv₂ (i : Fin 2) (y w : Euc 1) :
    partialFDeriv₂ witnessNet i y w =
      (-(Real.sin (y.ofLp 0) * Real.sin (w.ofLp 0))) • ContinuousLinearMap.id ℝ (Euc 1) := by
  rw [partialFDeriv₂_eq_comp witnessNet i ((witness_contDiff i).differentiable (by norm_num)) y w,
    (witness_hasFDerivAt_uncurryOp i (mkJoint y w)).fderiv]
  ext v j; rw [Fin.eq_zero j]
  simp [ContinuousLinearMap.comp_apply, jointInrCLM_apply, jointCoord₁_apply, jointCoord₂_apply,
    toEuc1_apply]

private theorem witness_forwardPass_one (x : Euc 1) (w : WeightSpace 2 witnessDimW) :
    (forwardPass witnessNet x w 1).ofLp 0 =
      Real.sin (x.ofLp 0) * Real.cos ((w.ofLp 0).ofLp 0) := by
  change (forwardPass witnessNet x w (0 : Fin 2).succ).ofLp 0 = _
  rw [forwardPass_succ, Fin.castSucc_zero, forwardPass_zero, witnessNet_op_apply]

private theorem witness_backwardPass_one (x : Euc 1) (w : WeightSpace 2 witnessDimW) :
    backwardPass witnessNet x w 1 =
      (Real.cos ((forwardPass witnessNet x w 1).ofLp 0) * Real.cos ((w.ofLp 1).ofLp 0)) •
        oneVec 1 := by
  change backwardPass witnessNet x w (1 : Fin 2).castSucc = _
  rw [backwardPass_castSucc, show (1 : Fin 2).succ = Fin.last 2 by rfl, backwardPass_last,
    witness_partialFDeriv₁, adjoint_smul_id, smul_id_apply]
  rfl

private theorem witness_weightGrad_coord0 (x : Euc 1) (w : WeightSpace 2 witnessDimW) :
    ((weightGrad witnessNet x w).ofLp 0).ofLp 0 =
      -(Real.sin (x.ofLp 0) * Real.sin ((w.ofLp 0).ofLp 0)) *
        (Real.cos ((forwardPass witnessNet x w 1).ofLp 0) * Real.cos ((w.ofLp 1).ofLp 0)) := by
  rw [weightGrad_apply, show (0 : Fin 2).castSucc = 0 by rfl, show (0 : Fin 2).succ = 1 by rfl,
    forwardPass_zero, witness_partialFDeriv₂, witness_backwardPass_one, adjoint_smul_id,
    smul_id_apply, smul_smul, PiLp.smul_apply, smul_eq_mul, oneVec_apply, mul_one]

private theorem witness_weightGrad_coord1 (x : Euc 1) (w : WeightSpace 2 witnessDimW) :
    ((weightGrad witnessNet x w).ofLp 1).ofLp 0 =
      -(Real.sin ((forwardPass witnessNet x w 1).ofLp 0) * Real.sin ((w.ofLp 1).ofLp 0)) := by
  rw [weightGrad_apply, show (1 : Fin 2).castSucc = 1 by rfl,
    show (1 : Fin 2).succ = Fin.last 2 by rfl, backwardPass_last, witness_partialFDeriv₂,
    adjoint_smul_id, smul_id_apply, PiLp.smul_apply, smul_eq_mul, oneVec_apply, mul_one]

private theorem witness_weightGrad_neg (x : Euc 1) (w : WeightSpace 2 witnessDimW) :
    weightGrad witnessNet (-x) w = - weightGrad witnessNet x w := by
  ext i j; rw [Fin.eq_zero j]; fin_cases i
  · change ((weightGrad witnessNet (-x) w).ofLp 0).ofLp 0 =
      -(((weightGrad witnessNet x w).ofLp 0).ofLp 0)
    rw [witness_weightGrad_coord0, witness_weightGrad_coord0, witness_forwardPass_neg]
    simp [Real.sin_neg, Real.cos_neg]
  · change ((weightGrad witnessNet (-x) w).ofLp 1).ofLp 0 =
      -(((weightGrad witnessNet x w).ofLp 1).ofLp 0)
    rw [witness_weightGrad_coord1, witness_weightGrad_coord1, witness_forwardPass_neg]
    simp [Real.sin_neg]

private theorem witness_norm_weightGrad_sq_le (x : Euc 1) (w : WeightSpace 2 witnessDimW) :
    ‖weightGrad witnessNet x w‖ ^ 2 ≤ 2 := by
  have hsq : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 ≤ 1 := fun t ht ↦ by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  rw [norm_weightSpace_sq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_one, Fin.sum_univ_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    witness_weightGrad_coord0, witness_weightGrad_coord1]
  refine (add_le_add (hsq _ ?_) (hsq _ ?_)).trans_eq (by norm_num)
  · rw [abs_mul, abs_neg, abs_mul, abs_mul]
    exact (mul_le_mul
      ((mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (by positivity) zero_le_one).trans_eq (one_mul 1)
  · rw [abs_neg, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem witness_regGrad (w : WeightSpace 2 witnessDimW) : regGrad witnessNet w = w := by
  rw [regGrad_def, show witnessNet.reg = fun w' : WeightSpace 2 witnessDimW ↦ ‖w'‖ ^ 2 / 2 from
    funext witnessNet_reg_apply, ← witness_populationLoss_eq]
  exact witness_gradient_populationLoss w

/-- `witnessNet` satisfies Assumption 2 (`HasStochasticOracle`) with `σ = 2`. -/
theorem witness_hasStochasticOracle : HasStochasticOracle witnessNet witnessDataDist 2 := by
  refine ⟨by norm_num, fun _ ↦ witnessDataDist_integrable _,
    fun _ ↦ witnessDataDist_integrable _, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hwg : ∫ x, weightGrad witnessNet x w ∂witnessDataDist = 0 := by
      rw [integral_witnessDataDist, witness_weightGrad_neg, smul_neg, add_neg_cancel]
    have hconst : ∫ _x, regGrad witnessNet w ∂witnessDataDist = regGrad witnessNet w := by
      have : IsProbabilityMeasure witnessDataDist := witnessDataDist_isProbabilityMeasure
      simp
    rw [integral_add (witnessDataDist_integrable _) (witnessDataDist_integrable _), hwg, zero_add,
      hconst, witness_regGrad, witness_gradient_populationLoss]
  · simp_rw [show ∀ x, (weightGrad witnessNet x w + regGrad witnessNet w) -
      gradient (populationLoss witnessNet witnessDataDist) w = weightGrad witnessNet x w from
      fun x ↦ by rw [witness_regGrad, witness_gradient_populationLoss]; abel]
    rw [integral_witnessDataDist, witness_weightGrad_neg, norm_neg]
    simp only [smul_eq_mul]
    nlinarith [witness_norm_weightGrad_sq_le (oneVec 1) w]

/-! ### Assumption 3: `HasOperatorSmoothness` for `witnessNet` -/

private theorem trig_prod_diff_sq_le {φ ψ : ℝ → ℝ}
    (hφ1 : ∀ t, |φ t| ≤ 1) (hψ1 : ∀ t, |ψ t| ≤ 1)
    (hφL : ∀ s t, |φ s - φ t| ≤ |s - t|) (hψL : ∀ s t, |ψ s - ψ t| ≤ |s - t|)
    (z₁ z₂ : JointInput 1 1) :
    (φ (jointCoord₁ z₁) * ψ (jointCoord₂ z₁) -
      φ (jointCoord₁ z₂) * ψ (jointCoord₂ z₂)) ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
  have habs : |φ (jointCoord₁ z₁) * ψ (jointCoord₂ z₁) -
      φ (jointCoord₁ z₂) * ψ (jointCoord₂ z₂)| ≤
      |jointCoord₁ z₁ - jointCoord₁ z₂| + |jointCoord₂ z₁ - jointCoord₂ z₂| := by
    rw [show φ (jointCoord₁ z₁) * ψ (jointCoord₂ z₁) - φ (jointCoord₁ z₂) * ψ (jointCoord₂ z₂) =
        (φ (jointCoord₁ z₁) - φ (jointCoord₁ z₂)) * ψ (jointCoord₂ z₁) +
          φ (jointCoord₁ z₂) * (ψ (jointCoord₂ z₁) - ψ (jointCoord₂ z₂)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hφL _ _) (hψ1 _) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
    · rw [abs_mul]
      exact (mul_le_mul (hφ1 _) (hψL _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnorm : ‖z₁ - z₂‖ ^ 2 =
      |jointCoord₁ z₁ - jointCoord₁ z₂| ^ 2 + |jointCoord₂ z₁ - jointCoord₂ z₂| ^ 2 := by
    rw [show z₁ - z₂ = mkJoint (z₁.fst - z₂.fst) (z₁.snd - z₂.snd) by
        rw [mkJoint_sub, mkJoint_eta, mkJoint_eta],
      norm_mkJoint_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_one, jointCoord₁_apply, jointCoord₁_apply, jointCoord₂_apply,
      jointCoord₂_apply]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← sq_abs]
  have hsq : (|jointCoord₁ z₁ - jointCoord₁ z₂| + |jointCoord₂ z₁ - jointCoord₂ z₂|) ^ 2 ≤
      2 * ‖z₁ - z₂‖ ^ 2 := by
    nlinarith [sq_nonneg (|jointCoord₁ z₁ - jointCoord₁ z₂| - |jointCoord₂ z₁ - jointCoord₂ z₂|)]
  exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs).trans hsq

private theorem trig_neg_prod_diff_sq_le {φ ψ : ℝ → ℝ}
    (hφ1 : ∀ t, |φ t| ≤ 1) (hψ1 : ∀ t, |ψ t| ≤ 1)
    (hφL : ∀ s t, |φ s - φ t| ≤ |s - t|) (hψL : ∀ s t, |ψ s - ψ t| ≤ |s - t|)
    (z₁ z₂ : JointInput 1 1) :
    (-(φ (jointCoord₁ z₁) * ψ (jointCoord₂ z₁)) -
      -(φ (jointCoord₁ z₂) * ψ (jointCoord₂ z₂))) ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
  rw [show (-(φ (jointCoord₁ z₁) * ψ (jointCoord₂ z₁)) -
      -(φ (jointCoord₁ z₂) * ψ (jointCoord₂ z₂))) ^ 2 =
      (φ (jointCoord₁ z₁) * ψ (jointCoord₂ z₁) -
        φ (jointCoord₁ z₂) * ψ (jointCoord₂ z₂)) ^ 2 by ring]
  exact trig_prod_diff_sq_le hφ1 hψ1 hφL hψL z₁ z₂

private theorem jointBasisVec_zero :
    jointBasisVec (0 : Fin (1 + 1)) = mkJoint (EuclideanSpace.single 0 1) 0 := by
  rw [jointBasisVec_def, show (finSumFinEquiv.symm (0 : Fin (1 + 1))) = Sum.inl 0 by decide]

private theorem jointBasisVec_one :
    jointBasisVec (1 : Fin (1 + 1)) = mkJoint 0 (EuclideanSpace.single 0 1) := by
  rw [jointBasisVec_def, show (finSumFinEquiv.symm (1 : Fin (1 + 1))) = Sum.inr 0 by decide]

private theorem witness_fullJacobian_eq (i : Fin 2) (z : JointInput 1 1) :
    fullJacobian witnessNet i z =
      mat12CLM (Real.cos (jointCoord₁ z) * Real.cos (jointCoord₂ z),
        -(Real.sin (jointCoord₁ z) * Real.sin (jointCoord₂ z))) := by
  dsimp only [witnessDimY, witnessDimW]; ext j k
  rw [Fin.eq_zero j, fullJacobian_apply, (witness_hasFDerivAt_uncurryOp i z).fderiv]
  rcases k with ⟨k, hk⟩; dsimp only [witnessDimY, witnessDimW] at hk
  interval_cases k <;>
    (first
      | (change ((toEuc1.comp _) (jointBasisVec (0 : Fin (1 + 1)))).ofLp 0 = mat12CLM _ 0 0
         rw [jointBasisVec_zero])
      | (change ((toEuc1.comp _) (jointBasisVec (1 : Fin (1 + 1)))).ofLp 0 = mat12CLM _ 0 1
         rw [jointBasisVec_one])) <;>
    simp [mat12CLM_apply, toEuc1_apply, jointCoord₁_apply, jointCoord₂_apply]

private theorem witness_hasFDerivAt_fullJacobian (i : Fin 2) (z : JointInput 1 1) :
    HasFDerivAt (fullJacobian witnessNet i)
      (mat12CLM.comp
        ((((-(Real.sin (jointCoord₁ z) * Real.cos (jointCoord₂ z))) • jointCoord₁ +
          (-(Real.cos (jointCoord₁ z) * Real.sin (jointCoord₂ z))) • jointCoord₂)).prod
         (((-(Real.cos (jointCoord₁ z) * Real.sin (jointCoord₂ z))) • jointCoord₁ +
          (-(Real.sin (jointCoord₁ z) * Real.cos (jointCoord₂ z))) • jointCoord₂)))) z := by
  rw [show fullJacobian witnessNet i = fun z' ↦
      mat12CLM (Real.cos (jointCoord₁ z') * Real.cos (jointCoord₂ z'),
        -(Real.sin (jointCoord₁ z') * Real.sin (jointCoord₂ z'))) from
    funext (witness_fullJacobian_eq i)]
  have hfst : HasFDerivAt
      (fun z' : JointInput 1 1 ↦ Real.cos (jointCoord₁ z') * Real.cos (jointCoord₂ z'))
      ((-(Real.sin (jointCoord₁ z) * Real.cos (jointCoord₂ z))) • jointCoord₁ +
        (-(Real.cos (jointCoord₁ z) * Real.sin (jointCoord₂ z))) • jointCoord₂) z := by
    have h := hasFDerivAt_trig_prod Real.cos Real.cos (fun t ↦ -Real.sin t)
      (fun t ↦ -Real.sin t) Real.hasDerivAt_cos Real.hasDerivAt_cos z
    simp only [neg_mul, mul_neg] at h; exact h
  have hsnd : HasFDerivAt
      (fun z' : JointInput 1 1 ↦ -(Real.sin (jointCoord₁ z') * Real.sin (jointCoord₂ z')))
      ((-(Real.cos (jointCoord₁ z) * Real.sin (jointCoord₂ z))) • jointCoord₁ +
        (-(Real.sin (jointCoord₁ z) * Real.cos (jointCoord₂ z))) • jointCoord₂) z := by
    have h := (hasFDerivAt_trig_prod Real.sin Real.sin Real.cos Real.cos
      Real.hasDerivAt_sin Real.hasDerivAt_sin z).neg
    convert h using 1; ext v; simp [smul_eq_mul]; ring
  exact mat12CLM.hasFDerivAt.comp z (hfst.prodMk hsnd)

private theorem witness_fullHessian_eq (i : Fin 2) (z : JointInput 1 1)
    (j : Fin 1) (α β : Fin 2) :
    fullHessian witnessNet i z j α β =
      if α = β then -(Real.sin (jointCoord₁ z) * Real.cos (jointCoord₂ z))
      else -(Real.cos (jointCoord₁ z) * Real.sin (jointCoord₂ z)) := by
  rw [Fin.eq_zero j, fullHessian_apply, (witness_hasFDerivAt_fullJacobian i z).fderiv]
  rcases α with ⟨α, hα⟩; rcases β with ⟨β, hβ⟩
  interval_cases α <;> interval_cases β <;>
    (first
      | (change (mat12CLM.comp _ (jointBasisVec (0 : Fin (1 + 1)))) 0 _ = _
         rw [jointBasisVec_zero])
      | (change (mat12CLM.comp _ (jointBasisVec (1 : Fin (1 + 1)))) 0 _ = _
         rw [jointBasisVec_one])) <;>
    simp [mat12CLM_apply, jointCoord₁_apply, jointCoord₂_apply]

/-- `witnessNet` satisfies Assumption 3 (`HasOperatorSmoothness`) with `(1, 1, 1, 2, 3)`. -/
theorem witness_hasOperatorSmoothness :
    HasOperatorSmoothness witnessNet 1 1 1 2 3 := by
  refine
    { c_df_pos := one_pos, c_d2f_pos := one_pos, l_f_pos := one_pos,
      l_df_pos := by norm_num, l_d2f_pos := by norm_num, contDiff := witness_contDiff
      opNorm_partialFDeriv₁_le := fun i y w ↦ ?_
      opNorm_partialFDeriv₂_le := fun i y w ↦ ?_
      opNorm_mixedHessian₂₁_le := fun i y w ↦ ?_
      lip_op := fun i y₁ y₂ w ↦ ?_
      lip_fullJacobian := fun i z₁ z₂ ↦ ?_
      lip_fullHessian := fun i z₁ z₂ ↦ ?_ }
  · rw [witness_partialFDeriv₁, norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul
      ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [witness_partialFDeriv₂, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul]
    exact (mul_le_mul
      ((mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · refine (tensorOpNorm_le_frobeniusNorm _).trans ?_
    rw [tensorFrobeniusNorm_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs, mixedHessian₂₁_eq_fullHessian witnessNet i (witness_contDiff i)]
    dsimp only [witnessDimY, witnessDimW]
    rw [show (@finSumFinEquiv 1 1 (Sum.inr 0) : Fin 2) = 1 by decide,
      show (@finSumFinEquiv 1 1 (Sum.inl 0) : Fin 2) = 0 by decide, witness_fullHessian_eq]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, abs_neg, abs_mul,
      jointCoord₁_apply, jointCoord₂_apply, mkJoint_fst, mkJoint_snd]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _)), one_mul,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [witnessNet_op_apply, PiLp.sub_apply]
    have hmul : |Real.sin (y₁.ofLp 0) * Real.cos (w.ofLp 0) -
        Real.sin (y₂.ofLp 0) * Real.cos (w.ofLp 0)| ≤ |y₁.ofLp 0 - y₂.ofLp 0| := by
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul (Real.abs_sin_sub_sin_le _ _) (Real.abs_cos_le_one _)
        (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
    simpa [Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmul
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)), mul_pow,
      frobenius_norm_sq, Fin.sum_univ_one]
    dsimp only [witnessDimY, witnessDimW]; rw [Fin.sum_univ_two]
    simp only [Matrix.sub_apply, witness_fullJacobian_eq, mat12CLM_apply, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    linarith [trig_prod_diff_sq_le Real.abs_cos_le_one Real.abs_cos_le_one
      Real.abs_cos_sub_cos_le Real.abs_cos_sub_cos_le z₁ z₂,
      trig_neg_prod_diff_sq_le Real.abs_sin_le_one Real.abs_sin_le_one
        Real.abs_sin_sub_sin_le Real.abs_sin_sub_sin_le z₁ z₂]
  · rw [← sq_le_sq₀ (tensorFrobeniusNorm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
      mul_pow, tensorFrobeniusNorm_sq, Fin.sum_univ_one]
    dsimp only [witnessDimY, witnessDimW]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.sub_apply, witness_fullHessian_eq, Fin.isValue, ↓reduceIte,
      eq_false (by decide : (0 : Fin 2) ≠ 1), eq_false (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith [sq_nonneg ‖z₁ - z₂‖,
      trig_neg_prod_diff_sq_le Real.abs_sin_le_one Real.abs_cos_le_one
        Real.abs_sin_sub_sin_le Real.abs_cos_sub_cos_le z₁ z₂,
      trig_neg_prod_diff_sq_le Real.abs_cos_le_one Real.abs_sin_le_one
        Real.abs_cos_sub_cos_le Real.abs_sin_sub_sin_le z₁ z₂]

/-! ### Infinite-product probability space, causal filtrations, and stochastic process -/

private noncomputable def rademacherBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance instIsProbRademacherBool : IsProbabilityMeasure rademacherBool := by
  refine ⟨?_⟩
  simp only [rademacherBool, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Infinite-product probability measure on `witnessOmega = (ℕ × Fin 3) → Bool`. -/
noncomputable def witnessP : Measure witnessOmega := Measure.infinitePi fun _ ↦ rademacherBool

/-- `witnessP` is a probability measure. -/
theorem witnessP_isProbabilityMeasure : IsProbabilityMeasure witnessP := by
  dsimp only [witnessP]; infer_instance

private noncomputable def rademacherVec (b : Bool) : Euc 1 :=
  if b then oneVec 1 else -oneVec 1

/-- I.i.d. data sample sequence `x^(t) ∈ {±1}` on `witnessOmega`. -/
noncomputable def witnessX (t : ℕ) (ω : witnessOmega) :
    EuclideanSpace ℝ (Fin (witnessDimY 0)) := rademacherVec (ω (t, 0))

/-- Forward perturbation sequence `(δ₁^(t), 0)` on `witnessOmega`. -/
noncomputable def witnessDelta (t : ℕ) (ω : witnessOmega) : ForwardPert 2 witnessDimY :=
  fun i ↦ if i = 0 then rademacherVec (ω (t, 1)) else 0

/-- Backward perturbation sequence `(0, ε₂^(t))` on `witnessOmega`. -/
noncomputable def witnessEps (t : ℕ) (ω : witnessOmega) : BackwardPert 2 witnessDimY :=
  fun i ↦ if i = 1 then rademacherVec (ω (t, 2)) else 0

@[instance_reducible]
private def sigmaOf (S : Set (ℕ × Fin 3)) : MeasurableSpace witnessOmega :=
  MeasurableSpace.comap (S.domRestrict ·) inferInstance

private theorem sigmaOf_le (S : Set (ℕ × Fin 3)) :
    sigmaOf S ≤ (inferInstance : MeasurableSpace witnessOmega) :=
  (Set.measurable_restrict S).comap_le

private theorem sigmaOf_mono {S T : Set (ℕ × Fin 3)} (hST : S ⊆ T) :
    sigmaOf S ≤ sigmaOf T := by
  have hproj : Measurable (fun (f : T → Bool) (p : S) ↦ f ⟨p.1, hST p.2⟩) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [sigmaOf, sigmaOf,
    show (fun ω : witnessOmega ↦ S.domRestrict ω) =
      (fun (f : T → Bool) (p : S) ↦ f ⟨p.1, hST p.2⟩) ∘
        (fun ω : witnessOmega ↦ T.domRestrict ω) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

private theorem measurable_eval_sigmaOf {S : Set (ℕ × Fin 3)} {p : ℕ × Fin 3} (hp : p ∈ S) :
    Measurable[sigmaOf S] (fun ω : witnessOmega ↦ ω p) := by
  rw [show (fun ω : witnessOmega ↦ ω p) =
    (fun f : S → Bool ↦ f ⟨p, hp⟩) ∘ (fun ω ↦ S.domRestrict ω) from rfl]
  exact (measurable_pi_apply (⟨p, hp⟩ : S)).comp (Measurable.of_comap_le le_rfl)

private def setF (t : ℕ) : Set (ℕ × Fin 3) := {p | p.1 < t}

private def setG (t : ℕ) (k : Fin 3) : Set (ℕ × Fin 3) :=
  {p | p.1 < t ∨ (p.1 = t ∧ (p.2 = 0 ∨ (p.2 = 1 ∧ 1 ≤ (k : ℕ))))}

private def setH (t : ℕ) (k : (Fin 3)ᵒᵈ) : Set (ℕ × Fin 3) :=
  {p | p.1 < t ∨
    (p.1 = t ∧ ((p.2 : ℕ) ≤ 1 ∨ (p.2 = 2 ∧ ((OrderDual.ofDual k : Fin 3) : ℕ) ≤ 1)))}

/-- History filtration `ℱ^(t)` revealing all bits before iteration `t`. -/
noncomputable def witnessFiltrationF :
    Filtration ℕ (inferInstance : MeasurableSpace witnessOmega) where
  seq t := sigmaOf (setF t)
  mono' _ _ h := sigmaOf_mono fun _ hp ↦ Nat.lt_of_lt_of_le hp h
  le' t := sigmaOf_le (setF t)

/-- Forward-pass filtration `𝒢^(t)_k` revealing `x^(t)` at `k = 0` and `δ₁^(t)` at `k = 1`. -/
noncomputable def witnessFiltrationG (t : ℕ) :
    Filtration (Fin 3) (inferInstance : MeasurableSpace witnessOmega) where
  seq k := sigmaOf (setG t k)
  mono' _ _ h := sigmaOf_mono fun _ hp ↦ by
    rcases hp with hlt | ⟨heq, h0 | ⟨h1, hk⟩⟩
    exacts [Or.inl hlt, Or.inr ⟨heq, Or.inl h0⟩, Or.inr ⟨heq, Or.inr ⟨h1, hk.trans h⟩⟩]
  le' k := sigmaOf_le (setG t k)

/-- Backward-pass filtration `ℋ^(t)_k` revealing `ε₂^(t)` at `toDual 1`. -/
noncomputable def witnessFiltrationH (t : ℕ) :
    Filtration (Fin 3)ᵒᵈ (inferInstance : MeasurableSpace witnessOmega) where
  seq k := sigmaOf (setH t k)
  mono' k₁ k₂ h := sigmaOf_mono fun _ hp ↦ by
    have hk : ((OrderDual.ofDual k₂ : Fin 3) : ℕ) ≤ ((OrderDual.ofDual k₁ : Fin 3) : ℕ) :=
      OrderDual.toDual_le_toDual.mp h
    rcases hp with hlt | ⟨heq, h1 | ⟨h2, hk1⟩⟩
    exacts [Or.inl hlt, Or.inr ⟨heq, Or.inl h1⟩, Or.inr ⟨heq, Or.inr ⟨h2, hk.trans hk1⟩⟩]
  le' k := sigmaOf_le (setH t k)

/-- The concrete infinite-product setup satisfies `HasSgdProcess`. -/
theorem witness_hasSgdProcess :
    HasSgdProcess witnessDataDist witnessP witnessFiltrationF witnessFiltrationG
      witnessFiltrationH witnessX witnessDelta witnessEps := by
  refine
    { le_𝒢₀ := fun t ↦ sigmaOf_mono fun _ hp ↦ Or.inl hp
      𝒢_last_le_ℋ := fun t ↦ sigmaOf_mono fun p hp ↦ by
        rcases hp with hlt | ⟨heq, h0 | ⟨h1, _⟩⟩
        exacts [Or.inl hlt, Or.inr ⟨heq, Or.inl (by simp [h0])⟩,
          Or.inr ⟨heq, Or.inl (by simp [h1])⟩]
      ℋ_zero_le_ℱ := fun t ↦ sigmaOf_mono fun p hp ↦ by
        rcases hp with hlt | ⟨heq, _⟩
        exacts [Nat.lt_succ_of_lt hlt, Nat.lt_succ_of_le heq.le]
      x_meas := fun t ↦
        (measurable_of_countable rademacherVec).comp (measurable_eval_sigmaOf (by simp [setG]))
      δ_meas := fun t i ↦ by
        fin_cases i
        · exact (measurable_of_countable rademacherVec).comp
            (measurable_eval_sigmaOf (by simp [setG]))
        · simp [witnessDelta]
      ε_meas := fun t i ↦ by
        fin_cases i
        · simp [witnessEps]
        · exact (measurable_of_countable rademacherVec).comp
            (measurable_eval_sigmaOf (by simp [setH]))
      x_law := fun t ↦ ?_
      x_indep := fun t ↦ ?_ }
  · have hm_rad : Measurable rademacherVec := measurable_of_countable rademacherVec
    rw [show witnessX t = rademacherVec ∘ fun ω : witnessOmega ↦ ω (t, 0) from rfl,
      ← Measure.map_map hm_rad (measurable_pi_apply (t, 0)), witnessP,
      Measure.infinitePi_map_eval, rademacherBool, Measure.map_add _ _ hm_rad,
      Measure.map_smul _ hm_rad.aemeasurable, Measure.map_smul _ hm_rad.aemeasurable,
      Measure.map_dirac, Measure.map_dirac]
    simp only [rademacherVec, ite_true, witnessDataDist_def]
    exact add_comm _ _
  · let S₀ : Set (ℕ × Fin 3) := {(t, (0 : Fin 3))}
    have hdisj : Disjoint S₀ (setF t) := by rw [Set.disjoint_singleton_left]; simp [setF]
    have hind : ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun ω : witnessOmega ↦ S₀.domRestrict ω) inferInstance)
        (witnessFiltrationF t) witnessP :=
      TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ rademacherBool) hdisj
    have hle : MeasurableSpace.comap (witnessX t) inferInstance ≤
        MeasurableSpace.comap (fun ω : witnessOmega ↦ S₀.domRestrict ω) inferInstance := by
      refine Measurable.comap_le ?_
      rw [show witnessX t = (fun f : S₀ → Bool ↦
          rademacherVec (f ⟨(t, 0), Set.mem_singleton _⟩)) ∘
          (fun ω : witnessOmega ↦ S₀.domRestrict ω) from rfl]
      exact ((measurable_of_countable rademacherVec).comp
        (measurable_pi_apply (⟨(t, 0), Set.mem_singleton _⟩ : S₀))).comp
        (Measurable.of_comap_le le_rfl)
    exact ProbabilityTheory.indep_of_indep_of_le hind hle le_rfl

/-- `witness_hasPassFiltrations`: causal pass filtration structure along `pertSgdIter`. -/
theorem witness_hasPassFiltrations (γ : ℝ) (w₀ : WeightSpace 2 witnessDimW) :
    HasPassFiltrations witnessP witnessFiltrationF witnessFiltrationG witnessFiltrationH
      witnessX (pertSgdIter witnessNet γ witnessX witnessDelta witnessEps w₀)
      witnessDelta witnessEps :=
  witness_hasSgdProcess.toHasPassFiltrations (fun i ↦ (witness_contDiff i).of_le one_le_two)
    (by rw [show regGrad witnessNet = id from funext witness_regGrad]; exact continuous_id) γ w₀

private theorem rademacherVec_norm_sq (b : Bool) : ‖rademacherVec b‖ ^ 2 = 1 := by
  cases b <;> simp [rademacherVec, norm_oneVec_eq_one rfl]

/-- Uniform `L²` integrability of the forward perturbation `δ₁^(t)`. -/
theorem witness_delta_integrable_sq (t : ℕ) (k : Fin (2 - 1)) :
    Integrable (fun ω ↦ ‖witnessDelta t ω (fwdIdx k)‖ ^ 2) witnessP := by
  have : IsProbabilityMeasure witnessP := witnessP_isProbabilityMeasure
  have hk0 : fwdIdx k = 0 := Fin.ext (by rw [val_fwdIdx]; have := k.isLt; omega)
  simp only [hk0, witnessDelta, ↓reduceIte, rademacherVec_norm_sq]
  exact integrable_const 1

/-- Uniform `L²` integrability of the backward perturbation `ε₂^(t)`. -/
theorem witness_eps_integrable_sq (t : ℕ) (k : Fin (2 - 1)) :
    Integrable (fun ω ↦ ‖witnessEps t ω (bwdIdx k)‖ ^ 2) witnessP := by
  have : IsProbabilityMeasure witnessP := witnessP_isProbabilityMeasure
  have hk1 : bwdIdx k = 1 := Fin.ext (by rw [val_bwdIdx]; have := k.isLt; omega)
  simp only [hk1, witnessEps, ↓reduceIte, rademacherVec_norm_sq]
  exact integrable_const 1

/-- `witness_hasIterGradOracle`: conditional gradient unbiasedness and variance along iterates. -/
theorem witness_hasIterGradOracle (γ : ℝ) (w₀ : WeightSpace 2 witnessDimW) :
    HasIterGradOracle witnessNet witnessDataDist witnessP witnessFiltrationF witnessX
      (pertSgdIter witnessNet γ witnessX witnessDelta witnessEps w₀) 2 := by
  have : IsProbabilityMeasure witnessP := witnessP_isProbabilityMeasure
  have : IsProbabilityMeasure witnessDataDist := witnessDataDist_isProbabilityMeasure
  exact witness_hasSgdProcess.toHasIterGradOracle witness_hasSmoothLoss
    witness_hasOperatorSmoothness rfl witness_hasStochasticOracle γ w₀
    witness_delta_integrable_sq witness_eps_integrable_sq

/-! ### Explicit non-degeneracy witnesses and bundled joint theorem -/

private theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])

private theorem sin_sin_one_pos : 0 < Real.sin (Real.sin 1) :=
  Real.sin_pos_of_pos_of_lt_pi sin_one_pos
    ((Real.sin_le_one 1).trans_lt (by linarith [Real.two_le_pi]))

private theorem witness_weightGrad_nondeg_coord :
    ((weightGrad witnessNet (oneVec 1) (mkWitnessWeight 0 (Real.pi / 2))).ofLp 1).ofLp 0 =
      -Real.sin (Real.sin 1) := by
  rw [witness_weightGrad_coord1, witness_forwardPass_one]
  simp [mkWitnessWeight_zero, mkWitnessWeight_one, toEuc1_apply]

/-- The population objective is nonzero (and non-constant). -/
theorem witness_populationLoss_ne_zero :
    ∃ w : WeightSpace 2 witnessDimW, populationLoss witnessNet witnessDataDist w ≠ 0 := by
  refine ⟨mkWitnessWeight 1 0, ?_⟩
  rw [witness_populationLoss_apply, norm_weightSpace_sq, Fin.sum_univ_two,
    mkWitnessWeight_zero, mkWitnessWeight_one]
  simp [show toEuc1 1 = oneVec 1 by ext j; simp [toEuc1_apply],
    show toEuc1 0 = (0 : Euc 1) by ext j; simp [toEuc1_apply], norm_oneVec_eq_one rfl]

/-- The exact sample weight gradient is non-identically zero. -/
theorem witness_weightGrad_ne_zero :
    ∃ (x : EuclideanSpace ℝ (Fin (witnessDimY 0))) (w : WeightSpace 2 witnessDimW),
      weightGrad witnessNet x w ≠ 0 := by
  refine ⟨oneVec 1, mkWitnessWeight 0 (Real.pi / 2), fun h0 ↦ ?_⟩
  have hcoord :
      ((weightGrad witnessNet (oneVec 1)
        (mkWitnessWeight 0 (Real.pi / 2))).ofLp 1).ofLp 0 = 0 := by
    simp [h0]
  rw [witness_weightGrad_nondeg_coord, neg_eq_zero] at hcoord
  exact sin_sin_one_pos.ne' hcoord

/-- Perturbed weight gradients differ nontrivially from exact weight gradients on the process. -/
theorem witness_pertWeightGrad_ne_weightGrad :
    ∃ (w : WeightSpace 2 witnessDimW) (ω : witnessOmega),
      pertWeightGrad witnessNet (witnessX 0 ω) w (witnessDelta 0 ω) (witnessEps 0 ω) ≠
        weightGrad witnessNet (witnessX 0 ω) w := by
  let w := mkWitnessWeight (Real.pi / 2) 0
  let ω₀ : witnessOmega := fun _ ↦ true
  refine ⟨w, ω₀, fun heq ↦ ?_⟩
  have hcoord : ((pertWeightGrad witnessNet (witnessX 0 ω₀) w (witnessDelta 0 ω₀)
      (witnessEps 0 ω₀)).ofLp 0).ofLp 0 =
      ((weightGrad witnessNet (witnessX 0 ω₀) w).ofLp 0).ofLp 0 := by rw [heq]
  have hy1_exact : (forwardPass witnessNet (oneVec 1) w 1).ofLp 0 = 0 := by
    rw [witness_forwardPass_one]; simp [w, mkWitnessWeight_zero, toEuc1_apply]
  have hy1_pert : (pertForwardPass witnessNet (oneVec 1) w (witnessDelta 0 ω₀) 1).ofLp 0 = 1 := by
    change (pertForwardPass witnessNet (oneVec 1) w (witnessDelta 0 ω₀)
      (0 : Fin 2).succ).ofLp 0 = 1
    rw [pertForwardPass_succ, Fin.castSucc_zero, pertForwardPass_zero, witnessNet_op_apply]
    simp [w, witnessDelta, rademacherVec, ω₀, mkWitnessWeight_zero, toEuc1_apply]
  have hv1_exact : backwardPass witnessNet (oneVec 1) w 1 = oneVec 1 := by
    rw [witness_backwardPass_one, hy1_exact, Real.cos_zero]
    simp [w, mkWitnessWeight_one, toEuc1_apply]
  have hv1_pert : pertBackwardPass witnessNet (oneVec 1) w (witnessDelta 0 ω₀)
      (witnessEps 0 ω₀) 1 = (Real.cos 1 + 1) • oneVec 1 := by
    change pertBackwardPass witnessNet (oneVec 1) w (witnessDelta 0 ω₀)
      (witnessEps 0 ω₀) (1 : Fin 2).castSucc = _
    rw [pertBackwardPass_castSucc, show (1 : Fin 2).succ = Fin.last 2 by rfl,
      pertBackwardPass_last, witness_partialFDeriv₁, adjoint_smul_id, smul_id_apply]
    dsimp only [witnessDimY]
    rw [show (1 : Fin 2).castSucc = 1 by rfl, hy1_pert,
      show witnessEps 0 ω₀ 1 = oneVec 1 by simp [witnessEps, rademacherVec, ω₀],
      show (w.ofLp 1).ofLp 0 = 0 by simp [w, mkWitnessWeight_one, toEuc1_apply],
      Real.cos_zero, mul_one]
    module
  rw [show witnessX 0 ω₀ = oneVec 1 by simp [witnessX, rademacherVec, ω₀],
    pertWeightGrad_apply, weightGrad_apply, show (0 : Fin 2).castSucc = 0 by rfl,
    show (0 : Fin 2).succ = 1 by rfl, pertForwardPass_zero, forwardPass_zero,
    hv1_pert, hv1_exact] at hcoord
  simp only [witness_partialFDeriv₂, adjoint_smul_id, smul_id_apply,
    show (w.ofLp 0).ofLp 0 = Real.pi / 2 by simp [w, mkWitnessWeight_zero, toEuc1_apply],
    oneVec_apply, Real.sin_pi_div_two, mul_one, PiLp.smul_apply, smul_eq_mul] at hcoord
  have hcos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.pi_gt_d2]⟩
  nlinarith [sin_one_pos]

/-- The stochastic gradient oracle has strictly positive variance. -/
theorem witness_stochastic_variance_pos :
    ∃ w : WeightSpace 2 witnessDimW,
      0 < ∫ x, ‖(weightGrad witnessNet x w + regGrad witnessNet w) -
        gradient (populationLoss witnessNet witnessDataDist) w‖ ^ 2 ∂witnessDataDist := by
  let w := mkWitnessWeight 0 (Real.pi / 2)
  refine ⟨w, ?_⟩
  simp_rw [show ∀ x, (weightGrad witnessNet x w + regGrad witnessNet w) -
      gradient (populationLoss witnessNet witnessDataDist) w = weightGrad witnessNet x w from
    fun x ↦ by rw [witness_regGrad, witness_gradient_populationLoss]; abel]
  rw [integral_witnessDataDist, witness_weightGrad_neg, norm_neg]
  simp only [smul_eq_mul]
  have hc : |((weightGrad witnessNet (oneVec 1) w).ofLp 1).ofLp 0| ≤
      ‖(weightGrad witnessNet (oneVec 1) w).ofLp 1‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le ((weightGrad witnessNet (oneVec 1) w).ofLp 1) 0
  have hle := hc.trans (PiLp.norm_apply_le (weightGrad witnessNet (oneVec 1) w) 1)
  rw [witness_weightGrad_nondeg_coord, abs_neg, abs_of_pos sin_sin_one_pos] at hle
  have hsq : Real.sin (Real.sin 1) ^ 2 ≤ ‖weightGrad witnessNet (oneVec 1) w‖ ^ 2 :=
    (sq_le_sq₀ sin_sin_one_pos.le (norm_nonneg _)).mpr hle
  linarith [sq_pos_of_pos sin_sin_one_pos]

/-- The mixed second-derivative tensor `∇²_{21} f_i` is strictly nonzero. -/
theorem witness_mixedHessian₂₁_ne_zero :
    ∃ (i : Fin 2) (y : EuclideanSpace ℝ (Fin (witnessDimY i.castSucc)))
      (w : EuclideanSpace ℝ (Fin (witnessDimW i))),
      0 < tensorOpNorm (mixedHessian₂₁ witnessNet i y w) := by
  refine ⟨0, 0, toEuc1 (Real.pi / 2), ?_⟩
  have hval : mixedHessian₂₁ witnessNet 0 0 (toEuc1 (Real.pi / 2)) 0 0 0 = -1 := by
    rw [mixedHessian₂₁_eq_fullHessian witnessNet 0 (witness_contDiff 0)]
    dsimp only [witnessDimY, witnessDimW]
    rw [show (@finSumFinEquiv 1 1 (Sum.inr 0) : Fin 2) = 1 by decide,
      show (@finSumFinEquiv 1 1 (Sum.inl 0) : Fin 2) = 0 by decide, witness_fullHessian_eq]
    simp [show (1 : Fin 2) ≠ 0 by decide, jointCoord₁_apply, jointCoord₂_apply, toEuc1_apply]
  have hprod : ‖tensorMatrixProd (mixedHessian₂₁ witnessNet 0 0 (toEuc1 (Real.pi / 2)))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    dsimp only [witnessDimY, witnessDimW]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      tensorMatrixProd_apply, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, hval]
    norm_num
  have hmat : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, frobenius_norm_sq]; simp
  have hle := norm_tensorMatrixProd_le_opNorm
    (mixedHessian₂₁ witnessNet 0 0 (toEuc1 (Real.pi / 2))) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rw [hprod, hmat, mul_one] at hle
  linarith

/-- Joint intended-domain non-vacuity and non-degeneracy theorem: all standing assumptions
(`HasSmoothLoss`, `HasPLCondition`, `HasStochasticOracle`, `HasOperatorSmoothness`,
`HasSgdProcess`, `HasPassFiltrations`, `HasIterGradOracle`) hold simultaneously with strictly
positive constants and non-degenerate objective, weight gradient, perturbed weight gradient,
variance, and mixed Hessian. -/
theorem exists_joint_nondegenerate_witness (γ : ℝ) :
    ∃ (N : ℕ) (d_y : Fin (N + 1) → ℕ) (d_w : Fin N → ℕ) (net : OperatorChain N d_y d_w)
      (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
      (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
      (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
      (L_dl μ ℓStar σ C_df C_d2f L_f L_df L_d2f : ℝ),
      d_y (Fin.last N) = 1 ∧ 0 < L_dl ∧ 0 < μ ∧ 0 < σ ∧
      0 < C_df ∧ 0 < C_d2f ∧ 0 < L_f ∧ 0 < L_df ∧ 0 < L_d2f ∧
      IsProbabilityMeasure dataDist ∧ IsProbabilityMeasure P ∧
      HasSmoothLoss net dataDist L_dl ∧
      HasPLCondition net dataDist μ ℓStar ∧
      HasStochasticOracle net dataDist σ ∧
      HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f ∧
      HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε ∧
      (∀ (w₀ : WeightSpace N d_w),
        HasPassFiltrations P ℱ 𝒢 ℋ x (pertSgdIter net γ x δ ε w₀) δ ε ∧
        HasIterGradOracle net dataDist P ℱ x (pertSgdIter net γ x δ ε w₀) σ) ∧
      (∃ w : WeightSpace N d_w, populationLoss net dataDist w ≠ 0) ∧
      (∃ (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w),
        weightGrad net x₀ w ≠ 0) ∧
      (∃ (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w)
        (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y),
        pertWeightGrad net x₀ w δ₀ ε₀ ≠ weightGrad net x₀ w) ∧
      (∃ w : WeightSpace N d_w,
        0 < ∫ x₀, ‖(weightGrad net x₀ w + regGrad net w) -
          gradient (populationLoss net dataDist) w‖ ^ 2 ∂dataDist) ∧
      (∃ (i : Fin N) (y : EuclideanSpace ℝ (Fin (d_y i.castSucc)))
        (w : EuclideanSpace ℝ (Fin (d_w i))),
        0 < tensorOpNorm (mixedHessian₂₁ net i y w)) := by
  refine ⟨2, witnessDimY, witnessDimW, witnessNet, witnessDataDist, witnessOmega, inferInstance,
    witnessP, witnessFiltrationF, witnessFiltrationG, witnessFiltrationH, witnessX, witnessDelta,
    witnessEps, 1, 1, 0, 2, 1, 1, 1, 2, 3, rfl, one_pos, one_pos, by norm_num, one_pos, one_pos,
    one_pos, by norm_num, by norm_num, witnessDataDist_isProbabilityMeasure,
    witnessP_isProbabilityMeasure, witness_hasSmoothLoss, witness_hasPLCondition,
    witness_hasStochasticOracle, witness_hasOperatorSmoothness, witness_hasSgdProcess,
    fun w₀ ↦ ⟨witness_hasPassFiltrations γ w₀, witness_hasIterGradOracle γ w₀⟩,
    witness_populationLoss_ne_zero, witness_weightGrad_ne_zero, ?_,
    witness_stochastic_variance_pos, witness_mixedHessian₂₁_ne_zero⟩
  obtain ⟨w, ω, hne⟩ := witness_pertWeightGrad_ne_weightGrad
  exact ⟨witnessX 0 ω, w, witnessDelta 0 ω, witnessEps 0 ω, hne⟩

end Papers.arxiv_2602_20646
