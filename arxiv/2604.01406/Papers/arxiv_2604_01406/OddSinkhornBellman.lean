module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01406.OddSinkhornStep

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Odd Sinkhorn Bellman Value Function and Martingale Identity

This module formalizes the dynamic programming Bellman value function, square-integrability bounds,
one-step backward Bellman recursion, and causal martingale identity for the odd Sinkhorn projection
from Section 3 of Daran Xu and Amirhossein Taghvaei, *"Causal Optimal Coupling for Gaussian
Input-Output Distributional Data"* (`arXiv:2604.01406v1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

private lemma futurePastEquiv_def {T k : ℕ} (hk : k ≤ T) :
    futurePastEquiv hk =
      { toFun := fun
          | Sum.inl (Sum.inl i) => Sum.inl ⟨k + i.val, by omega⟩
          | Sum.inl (Sum.inr i) => Sum.inr ⟨k + i.val, by omega⟩
          | Sum.inr (Sum.inl j) => Sum.inl (Fin.castLE hk j)
          | Sum.inr (Sum.inr j) => Sum.inr (Fin.castLE hk j)
        invFun := fun
          | Sum.inl t => if ht : t.val < k then Sum.inr (Sum.inl ⟨t.val, ht⟩)
              else Sum.inl (Sum.inl ⟨t.val - k, by omega⟩)
          | Sum.inr t => if ht : t.val < k then Sum.inr (Sum.inr ⟨t.val, ht⟩)
              else Sum.inl (Sum.inr ⟨t.val - k, by omega⟩)
        left_inv := (futurePastEquiv hk).left_inv
        right_inv := (futurePastEquiv hk).right_inv } := rfl

lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h

lemma memLp_two_of_klDiv_jointGaussian_ne_top {T : ℕ}
    {P₀ : Measure (JointPathSpace T)} [IsProbabilityMeasure P₀]
    {m₀ : EuclideanSpace ℝ (Fin T ⊕ Fin T)} {S₀ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hfin : klDiv P₀ (jointGaussianMeasure m₀ S₀) ≠ ∞) :
    MemLp id 2 P₀ := by
  let e : JointPathSpace T ≃ᵐ EuclideanSpace ℝ (Fin T ⊕ Fin T) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  let P := P₀.map e
  have hklP : klDiv P (multivariateGaussian m₀ S₀) ≠ ∞ := by
    have hmap_N : (jointGaussianMeasure m₀ S₀).map e = multivariateGaussian m₀ S₀ := by
      have he_id : (⇑e ∘ ⇑EuclideanSpace.sumEquivProd) = id := by
        funext x; ext (i | i) <;> rfl
      rw [jointGaussianMeasure_def,
        Measure.map_map e.measurable EuclideanSpace.sumEquivProd.continuous.measurable,
        he_id, Measure.map_id]
    change klDiv (P₀.map e) (multivariateGaussian m₀ S₀) ≠ ∞
    rw [← hmap_N, klDiv_map_measurableEquiv e P₀ (jointGaussianMeasure m₀ S₀)]
    exact hfin
  obtain ⟨hac, hint_llr⟩ := klDiv_ne_top_iff.mp hklP
  obtain ⟨C, hC_pos, hC_int⟩ :=
    IsGaussian.exists_integrable_exp_sq (μ := multivariateGaussian m₀ S₀)
  have hklFun_int := (integrable_klFun_rnDeriv_iff hac).mpr hint_llr
  have hdom := hklFun_int.add (hC_int.sub (integrable_const 1))
  have hint_rn : Integrable (fun x ↦ (P.rnDeriv (multivariateGaussian m₀ S₀) x).toReal *
      (C * ‖x‖ ^ 2)) (multivariateGaussian m₀ S₀) :=
    hdom.mono'
      (((Measure.measurable_rnDeriv P _).ennreal_toReal.mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity))]
        have h := TauCeti.mul_sub_exp_sub_one_le_klFun
          (x := (P.rnDeriv (multivariateGaussian m₀ S₀) x).toReal)
          ENNReal.toReal_nonneg (C * ‖x‖ ^ 2)
        simp only [Pi.add_apply, Pi.sub_apply]
        linarith)
  have hint_sqP : Integrable (fun x ↦ ‖x‖ ^ 2) P := by
    simpa [hC_pos.ne'] using ((integrable_toReal_rnDeriv_mul_iff hac).mp hint_rn).const_mul C⁻¹
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hint_e : Integrable (fun z ↦ ‖e z‖ ^ 2) P₀ :=
    (integrable_map_measure (by fun_prop) e.measurable.aemeasurable).mp hint_sqP
  let L := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin T) (κ := Fin T) |>.toContinuousLinearMap
  change Integrable (fun z : JointPathSpace T ↦ ‖z‖ ^ 2) P₀
  refine (hint_e.const_mul (‖L‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖z‖ ≤ ‖L‖ * ‖e z‖ := by
    have hz : L (e z) = z := by ext (i | i) <;> rfl
    calc ‖z‖ = ‖L (e z)‖ := by rw [hz]
      _ ≤ ‖L‖ * ‖e z‖ := L.le_opNorm (e z)
  nlinarith [norm_nonneg z, norm_nonneg L, norm_nonneg (e z)]

/-- Step-$t$ input conditional log-density ratio
$\log(p_1(u_t \mid z_{1:t-1}) / p_2(u_t \mid z_{1:t-1}))$. -/
@[expose] noncomputable def stepLogRatioU {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T)
    (z : JointPathSpace T) : ℝ :=
  Real.log (stepUPDF p₁ t z.1 z.2 / stepUPDF p₂ t z.1 z.2)

/-- Definitional unfolding of `stepLogRatioU`. -/
theorem stepLogRatioU_def {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T)
    (z : JointPathSpace T) :
    stepLogRatioU p₁ p₂ t z = Real.log (stepUPDF p₁ t z.1 z.2 / stepUPDF p₂ t z.1 z.2) := rfl

/-- Step-$t$ output conditional log-density ratio
$\log(p_1(y_t \mid z_{1:t-1}, u_t) / p_2(y_t \mid z_{1:t-1}, u_t))$. -/
@[expose] noncomputable def stepLogRatioY {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T)
    (z : JointPathSpace T) : ℝ :=
  Real.log (stepYPDF p₁ t z.1 z.2 / stepYPDF p₂ t z.1 z.2)

/-- Definitional unfolding of `stepLogRatioY`. -/
theorem stepLogRatioY_def {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T)
    (z : JointPathSpace T) :
    stepLogRatioY p₁ p₂ t z = Real.log (stepYPDF p₁ t z.1 z.2 / stepYPDF p₂ t z.1 z.2) := rfl

/-- Bellman value function $V_k(z_{1:k}) = \mathrm{KL}(\gamma^\star_{z_{k+1:T}\mid z_{1:k}} \,\|\,
\gamma_{z_{k+1:T}\mid z_{1:k}})$ along the odd Sinkhorn backward recursion. -/
@[expose] noncomputable def oddBellmanVal {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) (hk : k ≤ T) (z : JointPathSpace T) : ℝ :=
  let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
  let fcStar := futureCondOfGaussian gStar.1 gStar.2.2 k hk
  let fcγ := futureCondOfGaussian mγ hSγ k hk
  let zPast := splitPastVec hk (EuclideanSpace.sumEquivProd.symm z)
  let dμ := fcγ.condMean zPast - fcStar.condMean zPast
  2⁻¹ * (Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T k) : ℝ) +
    (fcγ.cov⁻¹ * fcStar.cov).trace + ⟪dμ, fcγ.cov⁻¹.toEuclideanLin dμ⟫)

/-- Definitional unfolding of `oddBellmanVal`. -/
theorem oddBellmanVal_def {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) (hk : k ≤ T) (z : JointPathSpace T) :
    oddBellmanVal mμ hSμ mγ hSγ k hk z =
      let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
      let fcStar := futureCondOfGaussian gStar.1 gStar.2.2 k hk
      let fcγ := futureCondOfGaussian mγ hSγ k hk
      let zPast := splitPastVec hk (EuclideanSpace.sumEquivProd.symm z)
      let dμ := fcγ.condMean zPast - fcStar.condMean zPast
      2⁻¹ * (Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T k) : ℝ) +
        (fcγ.cov⁻¹ * fcStar.cov).trace + ⟪dμ, fcγ.cov⁻¹.toEuclideanLin dμ⟫) := rfl

lemma oddBellmanVal_top {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (z : JointPathSpace T) :
    oddBellmanVal mμ hSμ mγ hSγ T le_rfl z = 0 := by
  simp only [oddBellmanVal]
  have hemp : IsEmpty (FutureIdx T T) := by rw [FutureIdx_def, Nat.sub_self]; infer_instance
  have hcard : Fintype.card (FutureIdx T T) = 0 := Fintype.card_eq_zero
  rw [Matrix.det_eq_one_of_card_eq_zero hcard, Matrix.det_eq_one_of_card_eq_zero hcard,
    div_one, Real.log_one, hcard, Nat.cast_zero, sub_self]
  have htr : ((futureCondOfGaussian mγ hSγ T le_rfl).cov⁻¹ *
      (futureCondOfGaussian
        (gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)).1
        (gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)).2.2
        T le_rfl).cov).trace = 0 := by simp [Matrix.trace]
  rw [htr, add_zero, zero_add]
  have hd : (futureCondOfGaussian mγ hSγ T le_rfl).condMean
        (splitPastVec le_rfl (EuclideanSpace.sumEquivProd.symm z)) -
      (futureCondOfGaussian
        (gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)).1
        (gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)).2.2 T le_rfl).condMean
        (splitPastVec le_rfl (EuclideanSpace.sumEquivProd.symm z)) = 0 := Subsingleton.elim _ _
  rw [hd]; simp

lemma oddBellmanVal_zero_const {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (z : JointPathSpace T) :
    oddBellmanVal mμ hSμ mγ hSγ 0 (Nat.zero_le T) z =
      oddBellmanVal mμ hSμ mγ hSγ 0 (Nat.zero_le T) 0 := by
  have hemp : IsEmpty (PastIdx 0) := by rw [PastIdx_def]; infer_instance
  have hp : splitPastVec (Nat.zero_le T) (EuclideanSpace.sumEquivProd.symm z) =
      splitPastVec (Nat.zero_le T) (EuclideanSpace.sumEquivProd.symm 0) := Subsingleton.elim _ _
  simp only [oddBellmanVal, hp]

/-- Coordinate update replacing entry `t` of a `PathSpace T` vector `u` with `val`. -/
noncomputable def updatePath {T : ℕ} (u : PathSpace T) (t : Fin T) (val : ℝ) :
    PathSpace T :=
  WithLp.toLp 2 (Function.update u.ofLp t val)

/-- Definitional unfolding of `updatePath`. -/
theorem updatePath_def {T : ℕ} (u : PathSpace T) (t : Fin T) (val : ℝ) :
    updatePath u t val = WithLp.toLp 2 (Function.update u.ofLp t val) := by rfl

@[simp] lemma updatePath_self {T : ℕ} (u : PathSpace T) (t : Fin T) (val : ℝ) :
    updatePath u t val t = val := by
  change Function.update u.ofLp t val t = val
  exact Function.update_self t val u.ofLp

@[simp] lemma updatePath_of_ne {T : ℕ} (u : PathSpace T) {s t : Fin T} (hne : s ≠ t)
    (val : ℝ) : updatePath u t val s = u s := by
  change Function.update u.ofLp t val s = u.ofLp s
  exact Function.update_of_ne hne val u.ofLp

@[simp] lemma updatePath_self_val {T : ℕ} (u : PathSpace T) (t : Fin T) :
    updatePath u t (u t) = u := by
  ext s; by_cases h : s = t <;> simp [h]

@[simp] lemma updatePath_updatePath {T : ℕ} (u : PathSpace T) (t : Fin T) (a b : ℝ) :
    updatePath (updatePath u t a) t b = updatePath u t b := by
  ext s; by_cases h : s = t <;> simp [h]

lemma stepLogRatioY_add_bellmanVal_indep_y {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (t : Fin T) (z : JointPathSpace T) :
    let pStar := oddSinkhornParams mμ hSμ mγ hSγ
    let pγ := temporalJointOfGaussian mγ hSγ
    stepLogRatioY pStar pγ t z + oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z =
      stepLogRatioY pStar pγ t (z.1, updatePath z.2 t 0) +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (z.1, updatePath z.2 t 0) := by
  intro pStar pγ
  let gStar := gaussianOfTemporalJoint pStar
  let fcπ := futureCondOfGaussian gStar.1 gStar.2.2 (t.val + 1) t.isLt
  let fcγ := futureCondOfGaussian mγ hSγ (t.val + 1) t.isLt
  obtain ⟨hgYU, hgYY, hoffY, hvarY⟩ := oddSinkhornParams_step_eq mμ hSμ mγ hSγ t
  have hden_ne : 1 + pγ.varY t * oddPrecIncrement fcγ fcπ ≠ 0 :=
    (inv_pos.mp (oddShrinkage_pos pγ fcγ fcπ)).ne'
  let y₀ : PathSpace T := updatePath z.2 t 0
  have hy_past : ∀ j : Fin t.val, y₀ (Fin.castLE t.isLt.le j) = z.2 (Fin.castLE t.isLt.le j) :=
    fun j ↦ updatePath_of_ne z.2 (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 0
  let δ := fcπ.gainYLast - fcγ.gainYLast
  let b := fcγ.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀))) -
      fcπ.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀)))
  have hdμ_split : ∀ yVal : ℝ,
      fcγ.condMean (splitPastVec t.isLt
          (EuclideanSpace.sumEquivProd.symm (z.1, updatePath z.2 t yVal))) -
        fcπ.condMean (splitPastVec t.isLt
          (EuclideanSpace.sumEquivProd.symm (z.1, updatePath z.2 t yVal))) =
      b - δ.toEuclideanLin (WithLp.toLp 2 fun _ : Unit ↦ yVal) := by
    intro yVal; ext r
    have hne : ∀ j : Fin t.val, (Fin.castLE t.isLt j.castSucc : Fin T) ≠ t := fun j h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hlast : (Fin.castLE t.isLt (Fin.last t.val) : Fin T) = t := Fin.ext rfl
    have hpast_u : ∀ (y : PathSpace T) (i : Fin (t.val + 1)),
        (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y))).ofLp (Sum.inl i) =
          z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := fun _ _ ↦ rfl
    have hpast_y : ∀ (y : PathSpace T) (j : Fin (t.val + 1)),
        (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y))).ofLp (Sum.inr j) =
          y.ofLp (Fin.castLE t.isLt j) := fun _ _ ↦ rfl
    have hlast_γ : fcγ.fullGain r (Sum.inr (Fin.last t.val)) = fcγ.gainYLast r () := by
      simp [FutureCondGaussian.fullGain_def]
    have hlast_π : fcπ.fullGain r (Sum.inr (Fin.last t.val)) = fcπ.gainYLast r () := by
      simp [FutureCondGaussian.fullGain_def]
    change (fcγ.fullGain.toEuclideanLin _ + fcγ.offset).ofLp r -
        (fcπ.fullGain.toEuclideanLin _ + fcπ.offset).ofLp r =
      ((fcγ.fullGain.toEuclideanLin _ + fcγ.offset).ofLp r -
        (fcπ.fullGain.toEuclideanLin _ + fcπ.offset).ofLp r) -
      (δ.toEuclideanLin _).ofLp r
    simp only [PiLp.add_apply, toEuclideanLin_ofLp_apply, Fintype.sum_sum_type,
      Fin.sum_univ_castSucc, Fintype.sum_unique, hpast_u, hpast_y, hlast_γ, hlast_π,
      y₀, δ, updatePath, hlast, Function.update_self, Function.update_of_ne (hne _),
      Matrix.sub_apply]
    ring
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr fcγ.cov_posDef.inv.isHermitian
  let vδ : EuclideanSpace ℝ (FutureIdx T (t.val + 1)) := WithLp.toLp 2 fun r ↦ δ r ()
  have hvδ_eq : ∀ yVal : ℝ,
      δ.toEuclideanLin (WithLp.toLp 2 fun _ : Unit ↦ yVal) = yVal • vδ := fun yVal ↦ by
    ext r; change (δ.toEuclideanLin _).ofLp r = yVal * δ r ()
    rw [toEuclideanLin_ofLp_apply, Fintype.sum_unique]; dsimp; ring
  have hlam_inner : ⟪vδ, fcγ.cov⁻¹.toEuclideanLin vδ⟫ = oddPrecIncrement fcγ fcπ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    change ∑ r, (fcγ.cov⁻¹.toEuclideanLin vδ).ofLp r * vδ.ofLp r = (δᵀ * fcγ.cov⁻¹ * δ) () ()
    simp only [toEuclideanLin_ofLp_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, vδ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  let β : ℝ := -⟪vδ, fcγ.cov⁻¹.toEuclideanLin b⟫
  have hcomm_bv : ⟪vδ, fcγ.cov⁻¹.toEuclideanLin b⟫ = ⟪b, fcγ.cov⁻¹.toEuclideanLin vδ⟫ :=
    (real_inner_comm _ _).trans (hsym b vδ)
  have hquad_y : ∀ yVal : ℝ,
      ⟪b - δ.toEuclideanLin (WithLp.toLp 2 fun _ : Unit ↦ yVal),
        fcγ.cov⁻¹.toEuclideanLin
          (b - δ.toEuclideanLin (WithLp.toLp 2 fun _ : Unit ↦ yVal))⟫ =
      ⟪b, fcγ.cov⁻¹.toEuclideanLin b⟫ + 2 * β * yVal + oddPrecIncrement fcγ fcπ * yVal ^ 2 := by
    intro yVal
    rw [hvδ_eq, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, hlam_inner]
    dsimp [β]; rw [← hcomm_bv]; clear_value b vδ; ring
  let μγ : ℝ :=
    (∑ i : Fin (t.val + 1), pγ.gainYU t i * z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
      (∑ j : Fin t.val, pγ.gainYY t j * z.2 (Fin.castLE t.isLt.le j)) + pγ.offsetY t
  let μStar : ℝ := oddShrinkage pγ fcγ fcπ * μγ - oddStepVarY pγ fcγ fcπ * β
  have hμStar_eq :
      (∑ i : Fin (t.val + 1), pStar.gainYU t i * z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
        (∑ j : Fin t.val, pStar.gainYY t j * z.2 (Fin.castLE t.isLt.le j)) + pStar.offsetY t =
        μStar := by
    rw [hgYU, hgYY, hoffY, oddStepGainYU_def, oddStepGainYY_def, oddStepOffsetY_def]
    dsimp only [μStar, μγ, β, b, vδ, δ]
    have hb_coord : ∀ c : FutureIdx T (t.val + 1),
        (fcγ.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀))) -
          fcπ.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀)))).ofLp c =
        (∑ i : Fin (t.val + 1),
          (fcγ.gainU c i - fcπ.gainU c i) * z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
        (∑ j : Fin ((t.val + 1) - 1),
          (fcγ.gainYPrev c j - fcπ.gainYPrev c j) * z.2.ofLp (Fin.castLE (by omega) j)) +
        (fcγ.offset.ofLp c - fcπ.offset.ofLp c) := fun c ↦ by
      have hne : ∀ j : Fin t.val,
          (Fin.castLE t.isLt j.castSucc : Fin T) ≠ t := fun j h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hlt : ∀ j : Fin t.val, (j : ℕ) + 1 < t.val + 1 :=
        fun j ↦ Nat.add_lt_add_right j.isLt 1
      have hlast : (Fin.castLE t.isLt (Fin.last t.val) : Fin T) = t := Fin.ext rfl
      have hpast_u : ∀ i : Fin (t.val + 1),
          (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀))).ofLp (Sum.inl i) =
            z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := fun _ ↦ rfl
      have hpast_y : ∀ j : Fin (t.val + 1),
          (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀))).ofLp (Sum.inr j) =
            y₀.ofLp (Fin.castLE t.isLt j) := fun _ ↦ rfl
      change (fcγ.fullGain.toEuclideanLin _ + fcγ.offset).ofLp c -
        (fcπ.fullGain.toEuclideanLin _ + fcπ.offset).ofLp c = _
      simp only [PiLp.add_apply, toEuclideanLin_ofLp_apply, Fintype.sum_sum_type,
        Fin.sum_univ_castSucc, hpast_u, hpast_y, FutureCondGaussian.fullGain_def,
        Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
      simp only [y₀, updatePath, hlast, Function.update_self,
        Function.update_of_ne (hne _), mul_zero, add_zero, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun x _ ↦
            congrArg₂ (· * ·) (dite_eq_left (hlt x)) rfl,
          Finset.sum_congr rfl fun x _ ↦
            congrArg₂ (· * ·) (dite_eq_left (hlt x)) rfl]
      have hcast_sum : ∀ g : Fin ((t.val + 1) - 1) → ℝ,
          (∑ j : Fin ((t.val + 1) - 1), g j) =
            ∑ j : Fin t.val, g ((finCongr (Nat.add_sub_cancel t.val 1)).symm j) :=
        fun g ↦ ((finCongr (Nat.add_sub_cancel t.val 1)).symm.sum_comp g).symm
      rw [hcast_sum, hcast_sum]
      dsimp only [finCongr, Equiv.symm, Equiv.coe_fn_mk, Fin.cast]
      simp only [Fin.eta, Fin.castLE_castSucc]
      ring
    have hinner_b : ⟪WithLp.toLp 2 fun r ↦ (fcπ.gainYLast - fcγ.gainYLast) r (),
        fcγ.cov⁻¹.toEuclideanLin
          (fcγ.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀))) -
            fcπ.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (z.1, y₀))))⟫ =
        -(((fcπ.gainYLast - fcγ.gainYLast)ᵀ * fcγ.cov⁻¹ * (fcπ.gainU - fcγ.gainU) *
            Matrix.of (fun i _ ↦ z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i))) () () +
          ((fcπ.gainYLast - fcγ.gainYLast)ᵀ * fcγ.cov⁻¹ * (fcπ.gainYPrev - fcγ.gainYPrev) *
            Matrix.of (fun (j : Fin ((t.val + 1) - 1)) (_ : Unit) ↦
              z.2 (Fin.castLE (by omega) j))) () () +
          (((fcπ.gainYLast - fcγ.gainYLast)ᵀ * fcγ.cov⁻¹).toEuclideanLin
            (fcπ.offset - fcγ.offset)) ()) := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      change ∑ r,
        (fcγ.cov⁻¹.toEuclideanLin _).ofLp r * (fcπ.gainYLast r () - fcγ.gainYLast r ()) = _
      simp only [toEuclideanLin_ofLp_apply, hb_coord, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
        Finset.sum_mul, neg_add]
      rw [Finset.sum_comm]
      have hterm1 : -(∑ j : Fin (t.val + 1), ∑ c, ∑ r,
          (fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
            (fcπ.gainU c j - fcγ.gainU c j) * z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) j)) =
          ∑ c, ∑ r, -(∑ j : Fin (t.val + 1),
            (fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
              (fcπ.gainU c j - fcγ.gainU c j) *
              z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) j)) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
      have hterm2 : -(∑ j : Fin ((t.val + 1) - 1), ∑ c, ∑ r,
          (fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
            (fcπ.gainYPrev c j - fcγ.gainYPrev c j) * z.2.ofLp (Fin.castLE (by omega) j)) =
          ∑ c, ∑ r, -(∑ j : Fin ((t.val + 1) - 1),
            (fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
              (fcπ.gainYPrev c j - fcγ.gainYPrev c j) *
              z.2.ofLp (Fin.castLE (by omega) j)) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
      have hterm3 : -(∑ c, ∑ r,
          (fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
            (fcπ.offset - fcγ.offset).ofLp c) =
          ∑ c, ∑ r, -((fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
            (fcπ.offset.ofLp c - fcγ.offset.ofLp c)) := by
        simp only [Finset.sum_neg_distrib, PiLp.sub_apply]
      rw [hterm1, hterm2, hterm3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      have hs1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (t.val + 1))) = _)
        fun (i : Fin (t.val + 1)) _ ↦ show
        fcγ.cov⁻¹ r c * ((fcγ.gainU c i - fcπ.gainU c i) *
            z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) *
          (fcπ.gainYLast r () - fcγ.gainYLast r ()) =
        -((fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
            (fcπ.gainU c i - fcγ.gainU c i) *
          z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) by ring
      have hs2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin ((t.val + 1) - 1))) = _)
        fun (j : Fin ((t.val + 1) - 1)) _ ↦ show
        fcγ.cov⁻¹ r c * ((fcγ.gainYPrev c j - fcπ.gainYPrev c j) *
            z.2.ofLp (Fin.castLE (by omega) j)) *
          (fcπ.gainYLast r () - fcγ.gainYLast r ()) =
        -((fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
            (fcπ.gainYPrev c j - fcγ.gainYPrev c j) *
          z.2.ofLp (Fin.castLE (by omega) j)) by ring
      simp only [Finset.sum_neg_distrib] at hs1 hs2
      linarith [hs1, hs2, show fcγ.cov⁻¹ r c * (fcγ.offset.ofLp c - fcπ.offset.ofLp c) *
        (fcπ.gainYLast r () - fcγ.gainYLast r ()) =
        -((fcπ.gainYLast r () - fcγ.gainYLast r ()) * fcγ.cov⁻¹ r c *
          (fcπ.offset.ofLp c - fcγ.offset.ofLp c)) by ring]
    rw [hinner_b]
    have hcast_sum : ∀ g : Fin ((t.val + 1) - 1) → ℝ,
        (∑ j : Fin ((t.val + 1) - 1), g j) =
          ∑ j : Fin t.val, g ((finCongr (Nat.add_sub_cancel t.val 1)).symm j) :=
      fun g ↦ ((finCongr (Nat.add_sub_cancel t.val 1)).symm.sum_comp g).symm
    dsimp only [pγ, fcγ, fcπ, gStar, pStar]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_add, mul_sub,
      neg_neg, mul_assoc, hcast_sum]
    dsimp only [finCongr, Equiv.symm, Equiv.coe_fn_mk, Fin.cast]
    simp only [Fin.eta]
    abel
  have hlog_step : ∀ yVal : ℝ,
      stepLogRatioY pStar pγ t (z.1, updatePath z.2 t yVal) =
        2⁻¹ * (Real.log (pγ.varY t / pStar.varY t) - (yVal - μStar) ^ 2 / pStar.varY t +
          (yVal - μγ) ^ 2 / pγ.varY t) := fun yVal ↦ by
    have hne_y : ∀ j : Fin t.val, (Fin.castLE t.isLt.le j : Fin T) ≠ t := fun j h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [stepLogRatioY, stepYPDF_def, updatePath,
      Function.update_self, Function.update_of_ne (hne_y _)]
    have h1 : (∑ i : Fin (t.val + 1),
          pStar.gainYU t i * z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
        (∑ j : Fin t.val, pStar.gainYY t j * z.2.ofLp (Fin.castLE t.isLt.le j)) +
        pStar.offsetY t = μStar := hμStar_eq
    rw [h1]
    exact log_gaussianPDFReal_ratio _ (pStar.varY_pos t) _ (pγ.varY_pos t) yVal
  conv_lhs => rw [← Prod.mk.eta (p := z), ← updatePath_self_val z.2 t]
  rw [hlog_step (z.2 t), hlog_step 0]; dsimp only [oddBellmanVal]
  rw [hdμ_split (z.2 t), hdμ_split 0, hquad_y (z.2 t), hquad_y 0]
  have hvarY' : pStar.varY t = oddStepVarY pγ fcγ fcπ := hvarY
  have hμStar_def : μStar = oddShrinkage pγ fcγ fcπ * μγ - pStar.varY t * β := by
    dsimp only [μStar]; rw [oddStepVarY_def, hvarY', oddStepVarY_def]
  rw [hμStar_def, hvarY', oddStepVarY_def, oddShrinkage_def]; dsimp only
  field_simp [(pγ.varY_pos t).ne', hden_ne]; ring

lemma gaussianReal_centered_moments {m : ℝ} {v : ℝ} (hv : 0 < v) (a b : ℝ) :
    ∫ x, (a * ((x - m) ^ 2 - v) + b * (x - m)) ∂gaussianReal m ⟨v, hv.le⟩ = 0 := by
  let vnn : ℝ≥0 := ⟨v, hv.le⟩
  change ∫ x, (a * ((x - m) ^ 2 - v) + b * (x - m)) ∂gaussianReal m vnn = 0
  have hmem := memLp_id_gaussianReal (μ := m) (v := vnn) 2
  have hsub := hmem.sub (memLp_const m)
  have hsub_int : Integrable (fun x : ℝ ↦ x - m) (gaussianReal m vnn) :=
    hsub.integrable one_le_two
  have hsq : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (gaussianReal m vnn) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hint1 : ∫ x, (x - m) ∂gaussianReal m vnn = 0 := by
    have hmem' : Integrable (fun x : ℝ ↦ x) (gaussianReal m vnn) := hmem.integrable one_le_two
    rw [integral_sub hmem' (integrable_const m),
      integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self]
  have hint2 : ∫ x, ((x - m) ^ 2 - v) ∂gaussianReal m vnn = 0 := by
    have hvar := variance_fun_id_gaussianReal (μ := m) (v := vnn)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    change (∫ x, ((x - m) ^ 2 - v) ∂gaussianReal m vnn) = 0
    rw [integral_sub hsq (integrable_const v), hvar, integral_const, probReal_univ, one_smul]
    exact sub_self v
  have ha_int : Integrable (fun x : ℝ ↦ a * ((x - m) ^ 2 - v)) (gaussianReal m vnn) :=
    (hsq.sub (integrable_const v)).const_mul a
  have hb_int : Integrable (fun x : ℝ ↦ b * (x - m)) (gaussianReal m vnn) :=
    hsub_int.const_mul b
  rw [integral_add ha_int hb_int,
    integral_const_mul, integral_const_mul, hint2, hint1, mul_zero, mul_zero, add_zero]

lemma integrable_poly_two_of_memLp_two {T : ℕ} {P : Measure (JointPathSpace T)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {f : JointPathSpace T → ℝ}
    (hf_meas : AEStronglyMeasurable f P) (C : ℝ)
    (hbound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ 2)) :
    Integrable f P := by
  have hsq : Integrable (fun z : JointPathSpace T ↦ ‖z‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP
  refine ((integrable_const 1).add hsq |>.const_mul (max C 0)).mono' hf_meas
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]; have h1 : 0 ≤ 1 + ‖z‖ ^ 2 := by positivity
  exact (hbound z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) h1)

lemma oddBellmanVal_bound {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) (hk : k ≤ T) :
    ∃ C : ℝ, ∀ z : JointPathSpace T,
      |oddBellmanVal mμ hSμ mγ hSγ k hk z| ≤ C * (1 + ‖z‖ ^ 2) := by
  let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
  let fcStar := futureCondOfGaussian gStar.1 gStar.2.2 k hk
  let fcγ := futureCondOfGaussian mγ hSγ k hk
  let KΔ := fcγ.fullGain - fcStar.fullGain; let mΔ := fcγ.offset - fcStar.offset
  let c0 := |Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T k) : ℝ) +
    (fcγ.cov⁻¹ * fcStar.cov).trace|
  let Lpast : JointPathSpace T →L[ℝ] EuclideanSpace ℝ (PastIdx k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ splitPastVec hk (EuclideanSpace.sumEquivProd.symm z)
        map_add' := fun _ _ ↦ by ext (i | j) <;> rfl
        map_smul' := fun _ _ ↦ by ext (i | j) <;> rfl }
  let Llin := KΔ.toEuclideanLin.toContinuousLinearMap.comp Lpast
  let Bop := fcγ.cov⁻¹.toEuclideanLin.toContinuousLinearMap
  refine ⟨2⁻¹ * (c0 + 2 * ‖Bop‖ * (‖Llin‖ ^ 2 + ‖mΔ‖ ^ 2)), fun z ↦ ?_⟩
  have hdμ : fcγ.condMean (Lpast z) - fcStar.condMean (Lpast z) = Llin z + mΔ := by
    change fcγ.fullGain.toEuclideanLin (Lpast z) + fcγ.offset -
        (fcStar.fullGain.toEuclideanLin (Lpast z) + fcStar.offset) =
      (fcγ.fullGain - fcStar.fullGain).toEuclideanLin (Lpast z) + (fcγ.offset - fcStar.offset)
    simp only [map_sub, LinearMap.sub_apply]; abel
  have hinner : |⟪Llin z + mΔ, Bop (Llin z + mΔ)⟫| ≤
      2 * ‖Bop‖ * (‖Llin‖ ^ 2 + ‖mΔ‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    have hcs := abs_real_inner_le_norm (Llin z + mΔ) (Bop (Llin z + mΔ))
    have hb1 := Bop.le_opNorm (Llin z + mΔ)
    have hb2 : ‖Llin z + mΔ‖ ≤ ‖Llin‖ * ‖z‖ + ‖mΔ‖ := by
      have := norm_add_le (Llin z) mΔ; linarith [Llin.le_opNorm z]
    have hsq1 : (‖Llin‖ * ‖z‖ + ‖mΔ‖) ^ 2 ≤ 2 * (‖Llin‖ ^ 2 * ‖z‖ ^ 2 + ‖mΔ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖Llin‖ * ‖z‖ - ‖mΔ‖)]
    have hsq2 : ‖Llin‖ ^ 2 * ‖z‖ ^ 2 + ‖mΔ‖ ^ 2 ≤ (‖Llin‖ ^ 2 + ‖mΔ‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
      nlinarith [sq_nonneg ‖Llin‖, sq_nonneg ‖mΔ‖, sq_nonneg ‖z‖]
    have hnorm_sq : ‖Llin z + mΔ‖ ^ 2 ≤ 2 * (‖Llin‖ ^ 2 + ‖mΔ‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
      nlinarith [norm_nonneg (Llin z + mΔ), norm_nonneg Llin, norm_nonneg z, norm_nonneg mΔ]
    nlinarith [norm_nonneg (Llin z + mΔ), norm_nonneg Bop]
  have hval : oddBellmanVal mμ hSμ mγ hSγ k hk z = 2⁻¹ *
      ((Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T k) : ℝ) +
        (fcγ.cov⁻¹ * fcStar.cov).trace) + ⟪Llin z + mΔ, Bop (Llin z + mΔ)⟫) := by
    dsimp only [oddBellmanVal]; rw [← hdμ]; rfl
  rw [hval, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have habs := abs_add_le
    (Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T k) : ℝ) +
      (fcγ.cov⁻¹ * fcStar.cov).trace)
    ⟪Llin z + mΔ, Bop (Llin z + mΔ)⟫
  dsimp only [c0]
  nlinarith [sq_nonneg ‖z‖, abs_nonneg (Real.log (fcγ.cov.det / fcStar.cov.det) -
    (Fintype.card (FutureIdx T k) : ℝ) + (fcγ.cov⁻¹ * fcStar.cov).trace)]

lemma stepLogRatio_bound {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T) :
    ∃ C : ℝ, ∀ z : JointPathSpace T,
      |stepLogRatioU p₁ p₂ t z + stepLogRatioY p₁ p₂ t z| ≤ C * (1 + ‖z‖ ^ 2) := by
  let L₁ : JointPathSpace T →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z.1 t - ((∑ i : Fin t.val, p₁.gainUU t i * z.1 (Fin.castLE t.isLt.le i)) +
          (∑ j : Fin t.val, p₁.gainUY t j * z.2 (Fin.castLE t.isLt.le j)))
        map_add' := fun _ _ ↦ by
          dsimp; simp only [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun _ _ ↦ by
          dsimp; simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm] }
  let L₂ : JointPathSpace T →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z.1 t - ((∑ i : Fin t.val, p₂.gainUU t i * z.1 (Fin.castLE t.isLt.le i)) +
          (∑ j : Fin t.val, p₂.gainUY t j * z.2 (Fin.castLE t.isLt.le j)))
        map_add' := fun _ _ ↦ by
          dsimp; simp only [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun _ _ ↦ by
          dsimp; simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm] }
  let M₁ : JointPathSpace T →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z.2 t - ((∑ i : Fin (t.val + 1), p₁.gainYU t i *
          z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
          (∑ j : Fin t.val, p₁.gainYY t j * z.2 (Fin.castLE t.isLt.le j)))
        map_add' := fun _ _ ↦ by
          dsimp; simp only [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun _ _ ↦ by
          dsimp; simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm] }
  let M₂ : JointPathSpace T →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z.2 t - ((∑ i : Fin (t.val + 1), p₂.gainYU t i *
          z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
          (∑ j : Fin t.val, p₂.gainYY t j * z.2 (Fin.castLE t.isLt.le j)))
        map_add' := fun _ _ ↦ by
          dsimp; simp only [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun _ _ ↦ by
          dsimp; simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm] }
  have hsq_lin (L : JointPathSpace T →L[ℝ] ℝ) (a : ℝ) :
      ∃ K : ℝ, ∀ z : JointPathSpace T, (L z - a) ^ 2 ≤ K * (1 + ‖z‖ ^ 2) := by
    refine ⟨2 * (‖L‖ ^ 2 + a ^ 2), fun z ↦ ?_⟩
    have h1 : |L z| ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
    have h2 : (L z - a) ^ 2 ≤ 2 * (L z ^ 2 + a ^ 2) := by nlinarith [sq_nonneg (L z + a)]
    have h3 : L z ^ 2 ≤ ‖L‖ ^ 2 * ‖z‖ ^ 2 := by nlinarith [abs_nonneg (L z), sq_abs (L z)]
    nlinarith [sq_nonneg ‖L‖, sq_nonneg a, sq_nonneg ‖z‖]
  obtain ⟨K₁, hK₁⟩ := hsq_lin L₁ (p₁.offsetU t)
  obtain ⟨K₂, hK₂⟩ := hsq_lin L₂ (p₂.offsetU t)
  obtain ⟨K₃, hK₃⟩ := hsq_lin M₁ (p₁.offsetY t)
  obtain ⟨K₄, hK₄⟩ := hsq_lin M₂ (p₂.offsetY t)
  refine ⟨2⁻¹ * (|Real.log (p₂.varU t / p₁.varU t)| + |Real.log (p₂.varY t / p₁.varY t)| +
    max K₁ 0 / p₁.varU t + max K₂ 0 / p₂.varU t +
    max K₃ 0 / p₁.varY t + max K₄ 0 / p₂.varY t), fun z ↦ ?_⟩
  have hU : stepLogRatioU p₁ p₂ t z = 2⁻¹ * (Real.log (p₂.varU t / p₁.varU t) -
      (L₁ z - p₁.offsetU t) ^ 2 / p₁.varU t + (L₂ z - p₂.offsetU t) ^ 2 / p₂.varU t) := by
    simp only [stepLogRatioU, stepUPDF_def, L₁, L₂, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [log_gaussianPDFReal_ratio _ (p₁.varU_pos t) _ (p₂.varU_pos t)]; ring
  have hY : stepLogRatioY p₁ p₂ t z = 2⁻¹ * (Real.log (p₂.varY t / p₁.varY t) -
      (M₁ z - p₁.offsetY t) ^ 2 / p₁.varY t + (M₂ z - p₂.offsetY t) ^ 2 / p₂.varY t) := by
    simp only [stepLogRatioY, stepYPDF_def, M₁, M₂, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [log_gaussianPDFReal_ratio _ (p₁.varY_pos t) _ (p₂.varY_pos t)]; ring
  rw [hU, hY]
  have hm1 : (L₁ z - p₁.offsetU t) ^ 2 / p₁.varU t ≤ max K₁ 0 / p₁.varU t * (1 + ‖z‖ ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hK₁ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (p₁.varU_pos t).le
  have hm2 : (L₂ z - p₂.offsetU t) ^ 2 / p₂.varU t ≤ max K₂ 0 / p₂.varU t * (1 + ‖z‖ ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hK₂ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (p₂.varU_pos t).le
  have hm3 : (M₁ z - p₁.offsetY t) ^ 2 / p₁.varY t ≤ max K₃ 0 / p₁.varY t * (1 + ‖z‖ ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hK₃ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (p₁.varY_pos t).le
  have hm4 : (M₂ z - p₂.offsetY t) ^ 2 / p₂.varY t ≤ max K₄ 0 / p₂.varY t * (1 + ‖z‖ ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hK₄ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (p₂.varY_pos t).le
  have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have hl1 := mul_le_mul_of_nonneg_left h1z (abs_nonneg (Real.log (p₂.varU t / p₁.varU t)))
  have hl2 := mul_le_mul_of_nonneg_left h1z (abs_nonneg (Real.log (p₂.varY t / p₁.varY t)))
  rw [abs_le]; constructor <;>
    nlinarith [le_abs_self (Real.log (p₂.varU t / p₁.varU t)),
      neg_abs_le (Real.log (p₂.varU t / p₁.varU t)),
      le_abs_self (Real.log (p₂.varY t / p₁.varY t)),
      neg_abs_le (Real.log (p₂.varY t / p₁.varY t)),
      div_nonneg (sq_nonneg (L₁ z - p₁.offsetU t)) (p₁.varU_pos t).le,
      div_nonneg (sq_nonneg (L₂ z - p₂.offsetU t)) (p₂.varU_pos t).le,
      div_nonneg (sq_nonneg (M₁ z - p₁.offsetY t)) (p₁.varY_pos t).le,
      div_nonneg (sq_nonneg (M₂ z - p₂.offsetY t)) (p₂.varY_pos t).le]

lemma measurable_stepLogRatioU {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T) :
    Measurable (stepLogRatioU p₁ p₂ t) := by
  rw [show stepLogRatioU p₁ p₂ t = fun z ↦
    Real.log (stepUPDF p₁ t z.1 z.2 / stepUPDF p₂ t z.1 z.2) from rfl]
  simp only [stepUPDF_def, gaussianPDFReal]; fun_prop

lemma measurable_stepLogRatioY {T : ℕ} (p₁ p₂ : TemporalJointGaussian T) (t : Fin T) :
    Measurable (stepLogRatioY p₁ p₂ t) := by
  rw [show stepLogRatioY p₁ p₂ t = fun z ↦
    Real.log (stepYPDF p₁ t z.1 z.2 / stepYPDF p₂ t z.1 z.2) from rfl]
  simp only [stepYPDF_def, gaussianPDFReal]; fun_prop

lemma measurable_oddBellmanVal {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) (hk : k ≤ T) :
    Measurable (oddBellmanVal mμ hSμ mγ hSγ k hk) := by
  rw [show oddBellmanVal mμ hSμ mγ hSγ k hk = fun z ↦
    let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
    let fcStar := futureCondOfGaussian gStar.1 gStar.2.2 k hk
    let fcγ := futureCondOfGaussian mγ hSγ k hk
    let zPast := splitPastVec hk (EuclideanSpace.sumEquivProd.symm z)
    let dμ := fcγ.condMean zPast - fcStar.condMean zPast
    2⁻¹ * (Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T k) : ℝ) +
      (fcγ.cov⁻¹ * fcStar.cov).trace + ⟪dμ, fcγ.cov⁻¹.toEuclideanLin dμ⟫) from rfl]
  simp only [FutureCondGaussian.condMean_def, splitPastVec_def,
    futureJointMean_def, futurePastEquiv_def]
  fun_prop

end Papers.arxiv_2604_01406

end

end
