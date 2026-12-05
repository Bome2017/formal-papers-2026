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

public import Papers.arxiv_2604_01406.OddSinkhornBellman

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# One-Step Backward Bellman Recursion and Causal Martingale Identity

This module proves the one-step backward dynamic programming Bellman recursion and causal
martingale identity (`oddBellmanVal_step_and_martingale`) for the odd Sinkhorn projection from
Section 3 of Daran Xu and Amirhossein Taghvaei, *"Causal Optimal Coupling for Gaussian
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

private def embedFuturePast {T k : ℕ} (hk : k ≤ T)
    (wp : EuclideanSpace ℝ (PastIdx k)) (zFut : EuclideanSpace ℝ (FutureIdx T k)) :
    JointPathSpace T :=
  EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun a : Fin T ⊕ Fin T ↦
    (EuclideanSpace.sumEquivProd.symm (zFut, wp)) ((futurePastEquiv hk).symm a))

private lemma splitPastVec_embedFuturePast {T k : ℕ} (hk : k ≤ T)
    (wp : EuclideanSpace ℝ (PastIdx k)) (zFut : EuclideanSpace ℝ (FutureIdx T k)) :
    splitPastVec hk (EuclideanSpace.sumEquivProd.symm (embedFuturePast hk wp zFut)) = wp := by
  ext (i | j)
  · have hidx : (futurePastEquiv hk).symm (Sum.inl (Fin.castLE hk i)) =
        Sum.inr (Sum.inl i) := (futurePastEquiv hk).symm_apply_eq.mpr rfl
    simp only [splitPastVec_def, futureJointMean_def, embedFuturePast]
    change Sum.rec zFut.ofLp wp.ofLp ((futurePastEquiv hk).symm (Sum.inl (Fin.castLE hk i))) =
      wp.ofLp (Sum.inl i)
    rw [hidx]
  · have hidx : (futurePastEquiv hk).symm (Sum.inr (Fin.castLE hk j)) =
        Sum.inr (Sum.inr j) := (futurePastEquiv hk).symm_apply_eq.mpr rfl
    simp only [splitPastVec_def, futureJointMean_def, embedFuturePast]
    change Sum.rec zFut.ofLp wp.ofLp ((futurePastEquiv hk).symm (Sum.inr (Fin.castLE hk j))) =
      wp.ofLp (Sum.inr j)
    rw [hidx]

private lemma splitFutureVec_embedFuturePast {T k : ℕ} (hk : k ≤ T)
    (wp : EuclideanSpace ℝ (PastIdx k)) (zFut : EuclideanSpace ℝ (FutureIdx T k)) :
    splitFutureVec hk (EuclideanSpace.sumEquivProd.symm (embedFuturePast hk wp zFut)) = zFut := by
  ext (i | j)
  · have hidx : (futurePastEquiv hk).symm (Sum.inl ⟨k + i.val, by omega⟩) =
        Sum.inl (Sum.inl i) := (futurePastEquiv hk).symm_apply_eq.mpr rfl
    simp only [splitFutureVec_def, futureJointMean_def, embedFuturePast]
    change Sum.rec zFut.ofLp wp.ofLp ((futurePastEquiv hk).symm (Sum.inl ⟨k + i.val, _⟩)) =
      zFut.ofLp (Sum.inl i)
    rw [hidx]
  · have hidx : (futurePastEquiv hk).symm (Sum.inr ⟨k + j.val, by omega⟩) =
        Sum.inl (Sum.inr j) := (futurePastEquiv hk).symm_apply_eq.mpr rfl
    simp only [splitFutureVec_def, futureJointMean_def, embedFuturePast]
    change Sum.rec zFut.ofLp wp.ofLp ((futurePastEquiv hk).symm (Sum.inr ⟨k + j.val, _⟩)) =
      zFut.ofLp (Sum.inr j)
    rw [hidx]

private lemma integrable_sum_stepLogRatio_embedFuturePast {T : ℕ}
    (pStar pγ : TemporalJointGaussian T) (t : Fin T)
    (wp : EuclideanSpace ℝ (PastIdx (t.val + 1)))
    (m : EuclideanSpace ℝ (FutureIdx T (t.val + 1)))
    (S : Matrix (FutureIdx T (t.val + 1)) (FutureIdx T (t.val + 1)) ℝ) :
    Integrable (fun zNext ↦ ∑ j : Fin (T - (t.val + 1)),
      (stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩ (embedFuturePast t.isLt wp zNext) +
       stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩ (embedFuturePast t.isLt wp zNext)))
      (multivariateGaussian m S) := by
  let Lemb : EuclideanSpace ℝ (FutureIdx T (t.val + 1)) →L[ℝ] JointPathSpace T :=
    LinearMap.toContinuousLinearMap
      { toFun := fun zNext ↦ embedFuturePast t.isLt 0 zNext
        map_add' := fun _ _ ↦ by
          ext a <;> simp [embedFuturePast, futurePastEquiv_def] <;> split_ifs <;> simp
        map_smul' := fun r _ ↦ by
          ext a <;> simp [embedFuturePast, futurePastEquiv_def] <;> split_ifs <;> simp }
  let baseW := embedFuturePast t.isLt wp 0
  let φ : EuclideanSpace ℝ (FutureIdx T (t.val + 1)) → JointPathSpace T := fun x ↦ Lemb x + baseW
  have hφ_meas : Measurable φ := by fun_prop
  have hmem_N : MemLp id 2 (multivariateGaussian m S) :=
    IsGaussian.memLp_two_id (μ := multivariateGaussian m S)
  have hφ_mem : MemLp id 2 ((multivariateGaussian m S).map φ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hφ_meas.aemeasurable).mpr
      ((hmem_N.continuousLinearMap_comp Lemb).add (memLp_const baseW))
  have hsum_int : ∀ s : Finset (Fin (T - (t.val + 1))),
      Integrable (fun zNext ↦ ∑ j ∈ s,
        (stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩ (embedFuturePast t.isLt wp zNext) +
         stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩ (embedFuturePast t.isLt wp zNext)))
        (multivariateGaussian m S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      refine Integrable.add ?_ ih
      obtain ⟨Cj, hCj⟩ := stepLogRatio_bound pStar pγ ⟨t.val + 1 + j.val, by omega⟩
      have hm_j : Measurable (fun z : JointPathSpace T ↦
          stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩ z +
            stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩ z) :=
        (measurable_stepLogRatioU pStar pγ _).add (measurable_stepLogRatioY pStar pγ _)
      have hint_j : Integrable (fun x ↦
          stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩ (φ x) +
            stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩ (φ x))
          (multivariateGaussian m S) :=
        (integrable_map_measure hm_j.aestronglyMeasurable hφ_meas.aemeasurable).mp
          (integrable_poly_two_of_memLp_two hφ_mem hm_j.aestronglyMeasurable Cj hCj)
      have hlin : ∀ x, embedFuturePast t.isLt wp x = φ x := fun x ↦ by
        ext a <;> simp [φ, Lemb, baseW, embedFuturePast, futurePastEquiv_def, WithLp.ofLp_zero,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] <;>
          split_ifs <;> simp
      simpa only [hlin] using hint_j
  exact hsum_int Finset.univ

private lemma integrable_sum_stepLogRatio_embedFuturePast_cur {T : ℕ}
    (pStar pγ : TemporalJointGaussian T) (t : Fin T)
    (wp : EuclideanSpace ℝ (PastIdx t.val))
    (m : EuclideanSpace ℝ (FutureIdx T t.val))
    (S : Matrix (FutureIdx T t.val) (FutureIdx T t.val) ℝ) :
    Integrable (fun zFut ↦ ∑ i : Fin (T - t.val),
      (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (embedFuturePast t.isLt.le wp zFut) +
       stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (embedFuturePast t.isLt.le wp zFut)))
      (multivariateGaussian m S) := by
  let Lemb : EuclideanSpace ℝ (FutureIdx T t.val) →L[ℝ] JointPathSpace T :=
    LinearMap.toContinuousLinearMap
      { toFun := fun zFut ↦ embedFuturePast t.isLt.le 0 zFut
        map_add' := fun _ _ ↦ by
          ext a <;> simp [embedFuturePast, futurePastEquiv_def] <;> split_ifs <;> simp
        map_smul' := fun r _ ↦ by
          ext a <;> simp [embedFuturePast, futurePastEquiv_def] <;> split_ifs <;> simp }
  let baseW := embedFuturePast t.isLt.le wp 0
  let φ : EuclideanSpace ℝ (FutureIdx T t.val) → JointPathSpace T := fun zFut ↦ Lemb zFut + baseW
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_mem : MemLp id 2 ((multivariateGaussian m S).map φ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hφ_meas.aemeasurable).mpr
      (((IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).continuousLinearMap_comp Lemb).add
        (memLp_const baseW))
  have hemb_eq : embedFuturePast t.isLt.le wp = φ := by
    funext zFut; ext a <;> simp [φ, Lemb, baseW, embedFuturePast, futurePastEquiv_def,
      WithLp.ofLp_zero, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] <;>
      split_ifs <;> simp
  have hsum_int : ∀ s : Finset (Fin (T - t.val)),
      Integrable (fun zFut ↦ ∑ i ∈ s,
        (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (embedFuturePast t.isLt.le wp zFut) +
         stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (embedFuturePast t.isLt.le wp zFut)))
        (multivariateGaussian m S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Integrable.add ?_ ih
      obtain ⟨Ci, hCi⟩ := stepLogRatio_bound pStar pγ ⟨t.val + i.val, by omega⟩
      have hm_i : Measurable (fun z : JointPathSpace T ↦
          stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ z +
            stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ z) :=
        (measurable_stepLogRatioU pStar pγ _).add (measurable_stepLogRatioY pStar pγ _)
      have hint_i : Integrable (fun zFut ↦
          stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (φ zFut) +
            stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (φ zFut))
          (multivariateGaussian m S) :=
        (integrable_map_measure hm_i.aestronglyMeasurable hφ_meas.aemeasurable).mp
          (integrable_poly_two_of_memLp_two hφ_mem hm_i.aestronglyMeasurable Ci hCi)
      rwa [hemb_eq]
  exact hsum_int Finset.univ

-- Fubini disintegration and conditional Gaussian moment identity across Finset products
private lemma oddBellmanVal_step_eq {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (t : Fin T) (c₂ : ℝ)
    (hquad : ∀ z : JointPathSpace T, ∃ c₁ c₀ : ℝ, ∀ w : ℝ,
      let pStar := oddSinkhornParams mμ hSμ mγ hSγ
      let pγ := temporalJointOfGaussian mγ hSγ
      let Q : JointPathSpace T → ℝ := fun z ↦
        stepLogRatioY pStar pγ t (z.1, updatePath z.2 t 0) +
          oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (z.1, updatePath z.2 t 0)
      (stepLogRatioU pStar pγ t + Q) (updatePath z.1 t w, updatePath z.2 t 0) =
        c₂ * w ^ 2 + c₁ * w + c₀)
    (z : JointPathSpace T) :
    let pStar := oddSinkhornParams mμ hSμ mγ hSγ
    let pγ := temporalJointOfGaussian mγ hSγ
    let uHat : PathSpace T → ℝ := fun u ↦
      (∑ i : Fin t.val, pStar.gainUU t i * u (Fin.castLE t.isLt.le i)) + pStar.offsetU t
    let Q : JointPathSpace T → ℝ := fun z ↦
      stepLogRatioY pStar pγ t (z.1, updatePath z.2 t 0) +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (z.1, updatePath z.2 t 0)
    ((stepLogRatioU pStar pγ t + Q) (updatePath z.1 t (uHat z.1), updatePath z.2 t 0) +
      c₂ * pStar.varU t) =
    oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z := by
  intro pStar pγ uHat Q
  let gStar := gaussianOfTemporalJoint pStar
  let vU : ℝ := pStar.varU t
  have hvU : 0 < vU := pStar.varU_pos t
  have hY_indep := stepLogRatioY_add_bellmanVal_indep_y mμ hSμ mγ hSγ t
  let evalAtU (z : JointPathSpace T) (uVal : ℝ) : ℝ :=
    (stepLogRatioU pStar pγ t + Q) (updatePath z.1 t uVal, updatePath z.2 t 0)
  let b₁ (z : JointPathSpace T) : ℝ :=
    2⁻¹ * (evalAtU z (uHat z.1 + 1) - evalAtU z (uHat z.1 - 1))
  let R (z : JointPathSpace T) : ℝ := evalAtU z (uHat z.1) + c₂ * vU
  have hquad_z : ∀ z : JointPathSpace T,
      ∃ c₁ c₀ : ℝ, ∀ w : ℝ, evalAtU z w = c₂ * w ^ 2 + c₁ * w + c₀ := hquad
  change R z = oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z
  let fcStar_t := futureCondOfGaussian gStar.1 gStar.2.2 t.val t.isLt.le
  let fcStar_next := futureCondOfGaussian gStar.1 gStar.2.2 (t.val + 1) t.isLt
  let fcγ_t := futureCondOfGaussian mγ hSγ t.val t.isLt.le
  let zPast := splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm z)
  let Nt := multivariateGaussian (fcStar_t.condMean zPast) fcStar_t.cov
  let Ntγ := multivariateGaussian (fcγ_t.condMean zPast) fcγ_t.cov
  let embed : EuclideanSpace ℝ (FutureIdx T t.val) → JointPathSpace T :=
    embedFuturePast t.isLt.le zPast
  have hembed_past : ∀ zFut, splitPastVec t.isLt.le
      (EuclideanSpace.sumEquivProd.symm (embed zFut)) = zPast :=
    splitPastVec_embedFuturePast t.isLt.le zPast
  have hembed_fut : ∀ zFut, splitFutureVec t.isLt.le
      (EuclideanSpace.sumEquivProd.symm (embed zFut)) = zFut :=
    splitFutureVec_embedFuturePast t.isLt.le zPast
  have hV_int_gen : ∀ (k : ℕ) (hk : k ≤ T) (w : JointPathSpace T),
      oddBellmanVal mμ hSμ mγ hSγ k hk w =
        ∫ zFut, (∑ i : Fin (T - k),
          (stepLogRatioU pStar pγ ⟨k + i.val, by omega⟩
            (embedFuturePast hk (splitPastVec hk (EuclideanSpace.sumEquivProd.symm w)) zFut) +
           stepLogRatioY pStar pγ ⟨k + i.val, by omega⟩
            (embedFuturePast hk (splitPastVec hk (EuclideanSpace.sumEquivProd.symm w)) zFut))) ∂
          multivariateGaussian
            ((futureCondOfGaussian gStar.1 gStar.2.2 k hk).condMean
              (splitPastVec hk (EuclideanSpace.sumEquivProd.symm w)))
            (futureCondOfGaussian gStar.1 gStar.2.2 k hk).cov := by
    intro k hk w
    let fc1 := futureCondOfGaussian gStar.1 gStar.2.2 k hk
    let fc2 := futureCondOfGaussian mγ hSγ k hk
    let wp := splitPastVec hk (EuclideanSpace.sumEquivProd.symm w)
    let N1 := multivariateGaussian (fc1.condMean wp) fc1.cov
    let N2 := multivariateGaussian (fc2.condMean wp) fc2.cov
    let emb : EuclideanSpace ℝ (FutureIdx T k) → JointPathSpace T :=
      embedFuturePast hk wp
    have hp1 : ∀ zFut, splitPastVec hk (EuclideanSpace.sumEquivProd.symm (emb zFut)) = wp :=
      splitPastVec_embedFuturePast hk wp
    have hf1 : ∀ zFut, splitFutureVec hk (EuclideanSpace.sumEquivProd.symm (emb zFut)) = zFut :=
      splitFutureVec_embedFuturePast hk wp
    have hac := multivariateGaussian_absolutelyContinuous_multivariateGaussian
      (fc1.condMean wp) (fc2.condMean wp) fc1.cov_posDef fc2.cov_posDef
    have hac_v1 := multivariateGaussian_absolutelyContinuous_volume
      (fc1.condMean wp) fc1.cov_posDef
    have hac_v2 := multivariateGaussian_absolutelyContinuous_volume
      (fc2.condMean wp) fc2.cov_posDef
    have hac_v2' := volume_absolutelyContinuous_multivariateGaussian
      (fc2.condMean wp) fc2.cov_posDef
    have hllr_sum : llr N1 N2 =ᵐ[N1] fun zFut ↦
        ∑ i : Fin (T - k),
          (stepLogRatioU pStar pγ ⟨k + i.val, by omega⟩ (emb zFut) +
           stepLogRatioY pStar pγ ⟨k + i.val, by omega⟩ (emb zFut)) := by
      filter_upwards [hac_v1.ae_le (hac_v2'.ae_le (Measure.rnDeriv_eq_div hac_v1 hac_v2)),
        hac_v1.ae_le (rnDeriv_multivariateGaussian fc1.cov_posDef (fc1.condMean wp)),
        hac_v1.ae_le (rnDeriv_multivariateGaussian fc2.cov_posDef (fc2.condMean wp))]
        with zFut hdiv h1 h2
      have hpos1 := multivariateGaussianPDFReal_pos fc1.cov_posDef.det_pos (fc1.condMean wp) zFut
      have hpos2 := multivariateGaussianPDFReal_pos fc2.cov_posDef.det_pos (fc2.condMean wp) zFut
      rw [llr, hdiv, h1, h2, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
        toReal_multivariateGaussianPDF, Real.log_div hpos1.ne' hpos2.ne']
      have hpr1 := multivariateGaussianPDFReal_futureCond_eq_prod gStar.1 gStar.2.2 k hk
        (EuclideanSpace.sumEquivProd.symm (emb zFut))
      have hpr2 := multivariateGaussianPDFReal_futureCond_eq_prod mγ hSγ k hk
        (EuclideanSpace.sumEquivProd.symm (emb zFut))
      have htp_g := temporalJointOfGaussian_gaussianOfTemporalJoint pStar
      rw [htp_g] at hpr1
      simp only [hp1, hf1] at hpr1 hpr2
      have hstepU_pos : ∀ (q : TemporalJointGaussian T) (i : Fin (T - k)),
          0 < stepUPDF q ⟨k + i.val, by omega⟩
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).1
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).2 :=
        fun q i ↦ by
          rw [stepUPDF_def]
          apply gaussianPDFReal_pos
          exact Subtype.ext_iff.not.mpr (q.varU_pos _).ne'
      have hstepY_pos : ∀ (q : TemporalJointGaussian T) (i : Fin (T - k)),
          0 < stepYPDF q ⟨k + i.val, by omega⟩
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).1
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).2 :=
        fun q i ↦ by
          rw [stepYPDF_def]
          apply gaussianPDFReal_pos
          exact Subtype.ext_iff.not.mpr (q.varY_pos _).ne'
      have hterm_pos : ∀ (q : TemporalJointGaussian T) (i : Fin (T - k)),
          0 < stepUPDF q ⟨k + i.val, by omega⟩
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).1
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).2 *
            stepYPDF q ⟨k + i.val, by omega⟩
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).1
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (emb zFut))).2 :=
        fun q i ↦ mul_pos (hstepU_pos q i) (hstepY_pos q i)
      let pγ := temporalJointOfGaussian mγ hSγ
      rw [hpr1, hpr2,
        ← Real.log_div (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hterm_pos pStar i).ne')
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hterm_pos pγ i).ne'),
        ← Finset.prod_div_distrib,
        Real.log_prod fun i _ ↦ div_ne_zero (hterm_pos pStar i).ne' (hterm_pos pγ i).ne']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdm : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
          Real.log ((a * b) / (c * d)) = Real.log (a / c) + Real.log (b / d) :=
        fun a b c d ha hb hc hd ↦ by
          rw [show (a * b) / (c * d) = (a / c) * (b / d) by ring,
            Real.log_mul (div_pos ha hc).ne' (div_pos hb hd).ne']
      exact hdm _ _ _ _ (hstepU_pos pStar i) (hstepY_pos pStar i)
        (hstepU_pos (temporalJointOfGaussian mγ hSγ) i)
        (hstepY_pos (temporalJointOfGaussian mγ hSγ) i)
    rw [oddBellmanVal_def]; dsimp only
    rw [← toReal_klDiv_multivariateGaussian (fc1.condMean wp) (fc2.condMean wp)
      fc1.cov_posDef fc2.cov_posDef,
      toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_sum]
  let eStep : FutureIdx T t.val ≃ (Unit ⊕ Unit) ⊕ FutureIdx T (t.val + 1) :=
    { toFun := fun
        | Sum.inl i => if hi : i.val = 0 then Sum.inl (Sum.inl ())
            else Sum.inr (Sum.inl ⟨i.val - 1, by omega⟩)
        | Sum.inr j => if hj : j.val = 0 then Sum.inl (Sum.inr ())
            else Sum.inr (Sum.inr ⟨j.val - 1, by omega⟩)
      invFun := fun
        | Sum.inl (Sum.inl ()) => Sum.inl ⟨0, by omega⟩
        | Sum.inl (Sum.inr ()) => Sum.inr ⟨0, by omega⟩
        | Sum.inr (Sum.inl i) => Sum.inl ⟨i.val + 1, by omega⟩
        | Sum.inr (Sum.inr j) => Sum.inr ⟨j.val + 1, by omega⟩
      left_inv := fun
        | Sum.inl ⟨iv, hiv⟩ => by
            dsimp only; split_ifs with h <;> exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | Sum.inr ⟨jv, hjv⟩ => by
            dsimp only; split_ifs with h <;> exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun
        | Sum.inl (Sum.inl ()) => by simp
        | Sum.inl (Sum.inr ()) => by simp
        | Sum.inr (Sum.inl i) => by simp
        | Sum.inr (Sum.inr j) => by simp }
  let Lunit : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ Unit :=
    { toFun := fun x ↦ WithLp.toLp 2 fun _ ↦ x
      invFun := fun u ↦ u ()
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by ext _; rfl
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] }
  let eUnit : ℝ ≃ᵐ EuclideanSpace ℝ Unit := Lunit.toHomeomorph.toMeasurableEquiv
  let eAll : (ℝ × ℝ) × EuclideanSpace ℝ (FutureIdx T (t.val + 1)) ≃ᵐ
      EuclideanSpace ℝ (FutureIdx T t.val) :=
    (((eUnit.prodCongr eUnit).prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (FutureIdx T (t.val + 1))))).trans
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit)
        (κ := Unit)).symm.toHomeomorph.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (FutureIdx T (t.val + 1)))))).trans
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit ⊕ Unit)
        (κ := FutureIdx T (t.val + 1))).symm.toHomeomorph.toMeasurableEquiv.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eStep).symm.toHomeomorph.toMeasurableEquiv)
  have hmp1 : MeasurePreserving
      ((eUnit.prodCongr eUnit).prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (FutureIdx T (t.val + 1)))))
      ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
    (Lunit.measurePreserving.prod Lunit.measurePreserving).prod (MeasurePreserving.id volume)
  have hmp2 : MeasurePreserving
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit)
        (κ := Unit)).symm.toHomeomorph.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (FutureIdx T (t.val + 1)))))
      ((volume.prod volume).prod volume) (volume.prod volume) := by
    have h0 : MeasurePreserving
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit)
          (κ := Unit)).symm.toHomeomorph.toMeasurableEquiv
        (volume.prod volume) volume :=
      MeasurePreserving.symm
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit)
          (κ := Unit)).toHomeomorph.toMeasurableEquiv
        (volumePreserving_sumEquivProd (ι := Unit) (κ := Unit))
    exact h0.prod (MeasurePreserving.id volume)
  have hmp3 : MeasurePreserving
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit ⊕ Unit)
        (κ := FutureIdx T (t.val + 1))).symm.toHomeomorph.toMeasurableEquiv
      (volume.prod volume) volume :=
    MeasurePreserving.symm
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit ⊕ Unit)
        (κ := FutureIdx T (t.val + 1))).toHomeomorph.toMeasurableEquiv
      (volumePreserving_sumEquivProd (ι := Unit ⊕ Unit) (κ := FutureIdx T (t.val + 1)))
  have hmp4 : MeasurePreserving
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eStep).symm.toHomeomorph.toMeasurableEquiv
      volume volume :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eStep).symm.measurePreserving
  have hmp_all : MeasurePreserving eAll ((volume.prod volume).prod volume) volume :=
    ((hmp1.trans hmp2).trans hmp3).trans hmp4
  let μYStar (uVal : ℝ) : ℝ :=
    (∑ i : Fin (t.val + 1), pStar.gainYU t i *
      (updatePath z.1 t uVal) (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
    (∑ j : Fin t.val, pStar.gainYY t j * z.2 (Fin.castLE t.isLt.le j)) + pStar.offsetY t
  have hsplit_all : ∀ (uVal yVal : ℝ) (zNext : EuclideanSpace ℝ (FutureIdx T (t.val + 1))),
      let w := embed (eAll ((uVal, yVal), zNext))
      let zNextEmb := EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun a : Fin T ⊕ Fin T ↦
        (EuclideanSpace.sumEquivProd.symm
          (zNext, splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
          ((futurePastEquiv t.isLt).symm a))
      multivariateGaussianPDFReal (fcStar_t.condMean zPast) fcStar_t.cov
          (eAll ((uVal, yVal), zNext)) =
        gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ uVal *
        gaussianPDFReal (μYStar uVal) ⟨pStar.varY t, (pStar.varY_pos t).le⟩ yVal *
        multivariateGaussianPDFReal
          (fcStar_next.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
          fcStar_next.cov zNext ∧
      (∑ i : Fin (T - t.val),
        (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ w +
         stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ w)) =
        (stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
         stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal)) +
        ∑ j : Fin (T - (t.val + 1)),
          (stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩ zNextEmb +
           stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩ zNextEmb) := by
    intro uVal yVal zNext w zNextEmb
    have hw_fut : splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w) =
        eAll ((uVal, yVal), zNext) := hembed_fut (eAll ((uVal, yVal), zNext))
    have hw_past : splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w) = zPast :=
      hembed_past (eAll ((uVal, yVal), zNext))
    have hze_fut : splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb) = zNext :=
      splitFutureVec_embedFuturePast t.isLt
        (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)) zNext
    have hze_past : splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb) =
        splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w) :=
      splitPastVec_embedFuturePast t.isLt
        (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)) zNext
    have hw1_t : w.1 t = uVal := by
      have h0 : w.1 t = (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
          (Sum.inl ⟨0, by omega⟩) := rfl
      rw [h0, hw_fut]; rfl
    have hw2_t : w.2 t = yVal := by
      have h0 : w.2 t = (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
          (Sum.inr ⟨0, by omega⟩) := rfl
      rw [h0, hw_fut]; rfl
    have hw1_lt : ∀ i : Fin t.val, w.1 (Fin.castLE t.isLt.le i) = z.1 (Fin.castLE t.isLt.le i) :=
      fun i ↦ by
        have h0 : w.1 (Fin.castLE t.isLt.le i) =
            (splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inl i) := rfl
        rw [h0, hw_past]; rfl
    have hw2_lt : ∀ j : Fin t.val, w.2 (Fin.castLE t.isLt.le j) = z.2 (Fin.castLE t.isLt.le j) :=
      fun j ↦ by
        have h0 : w.2 (Fin.castLE t.isLt.le j) =
            (splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inr j) := rfl
        rw [h0, hw_past]; rfl
    have hw_next : ∀ j : Fin (T - (t.val + 1)),
        w.1 ⟨t.val + 1 + j.val, by omega⟩ = zNextEmb.1 ⟨t.val + 1 + j.val, by omega⟩ ∧
        w.2 ⟨t.val + 1 + j.val, by omega⟩ = zNextEmb.2 ⟨t.val + 1 + j.val, by omega⟩ := by
      intro j
      refine ⟨?_, ?_⟩
      · have hL : w.1 ⟨t.val + 1 + j.val, by omega⟩ =
            (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
              (Sum.inl ⟨j.val + 1, by omega⟩) :=
          congrArg w.1.ofLp (Fin.ext (by dsimp; omega))
        have hR : zNextEmb.1 ⟨t.val + 1 + j.val, by omega⟩ =
            (splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb)).ofLp (Sum.inl j) :=
          rfl
        rw [hL, hw_fut, hR, hze_fut]; rfl
      · have hL : w.2 ⟨t.val + 1 + j.val, by omega⟩ =
            (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
              (Sum.inr ⟨j.val + 1, by omega⟩) :=
          congrArg w.2.ofLp (Fin.ext (by dsimp; omega))
        have hR : zNextEmb.2 ⟨t.val + 1 + j.val, by omega⟩ =
            (splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb)).ofLp (Sum.inr j) :=
          rfl
        rw [hL, hw_fut, hR, hze_fut]; rfl
    have hzNextEmb_past : ∀ s : Fin (t.val + 1),
        zNextEmb.1 (Fin.castLE t.isLt s) = w.1 (Fin.castLE t.isLt s) ∧
        zNextEmb.2 (Fin.castLE t.isLt s) = w.2 (Fin.castLE t.isLt s) := by
      intro s
      refine ⟨?_, ?_⟩
      · have hL : zNextEmb.1 (Fin.castLE t.isLt s) =
            (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb)).ofLp (Sum.inl s) :=
          rfl
        rw [hL, hze_past]; rfl
      · have hL : zNextEmb.2 (Fin.castLE t.isLt s) =
            (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb)).ofLp (Sum.inr s) :=
          rfl
        rw [hL, hze_past]; rfl
    have hw_eq_zNextEmb : ∀ s : Fin T, w.1 s = zNextEmb.1 s ∧ w.2 s = zNextEmb.2 s := by
      intro s
      rcases lt_or_ge s.val (t.val + 1) with hlt | hge
      · have hs' : s = Fin.castLE t.isLt ⟨s.val, hlt⟩ := Fin.ext rfl
        rw [hs']
        exact ⟨(hzNextEmb_past ⟨s.val, hlt⟩).1.symm, (hzNextEmb_past ⟨s.val, hlt⟩).2.symm⟩
      · have hs' : s = ⟨t.val + 1 + (s.val - (t.val + 1)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hs']; exact hw_next ⟨s.val - (t.val + 1), by omega⟩
    have hstep_match : ∀ j : Fin (T - (t.val + 1)),
        stepUPDF pStar ⟨t.val + 1 + j.val, by omega⟩ w.1 w.2 =
          stepUPDF pStar ⟨t.val + 1 + j.val, by omega⟩ zNextEmb.1 zNextEmb.2 ∧
        stepYPDF pStar ⟨t.val + 1 + j.val, by omega⟩ w.1 w.2 =
          stepYPDF pStar ⟨t.val + 1 + j.val, by omega⟩ zNextEmb.1 zNextEmb.2 ∧
        stepUPDF pγ ⟨t.val + 1 + j.val, by omega⟩ w.1 w.2 =
          stepUPDF pγ ⟨t.val + 1 + j.val, by omega⟩ zNextEmb.1 zNextEmb.2 ∧
        stepYPDF pγ ⟨t.val + 1 + j.val, by omega⟩ w.1 w.2 =
          stepYPDF pγ ⟨t.val + 1 + j.val, by omega⟩ zNextEmb.1 zNextEmb.2 := by
      intro j
      have hcoord : ∀ (q : TemporalJointGaussian T),
          stepUPDF q ⟨t.val + 1 + j.val, by omega⟩ w.1 w.2 =
            stepUPDF q ⟨t.val + 1 + j.val, by omega⟩ zNextEmb.1 zNextEmb.2 ∧
          stepYPDF q ⟨t.val + 1 + j.val, by omega⟩ w.1 w.2 =
            stepYPDF q ⟨t.val + 1 + j.val, by omega⟩ zNextEmb.1 zNextEmb.2 := by
        intro q
        have hu_eq : ∀ s : Fin T, w.1.ofLp s = zNextEmb.1.ofLp s :=
          fun s ↦ (hw_eq_zNextEmb s).1
        have hy_eq : ∀ s : Fin T, w.2.ofLp s = zNextEmb.2.ofLp s :=
          fun s ↦ (hw_eq_zNextEmb s).2
        refine ⟨?_, ?_⟩
        · simp only [stepUPDF_def, hu_eq, hy_eq]
        · simp only [stepYPDF_def, hu_eq, hy_eq]
      exact ⟨(hcoord pStar).1, (hcoord pStar).2, (hcoord pγ).1, (hcoord pγ).2⟩
    have he_idx : T - t.val = (T - (t.val + 1)) + 1 := by omega
    have hStepU0 : stepUPDF pStar t w.1 w.2 = gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ uVal := by
      have hgain0 : pStar.gainUY = 0 :=
        (oddSinkhornParams_U_fields mμ hSμ mγ hSγ).2.1
      simp only [stepUPDF_def, hgain0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        hw1_lt, hw2_lt, hw1_t, uHat, vU]
    have hStepY0 : stepYPDF pStar t w.1 w.2 =
        gaussianPDFReal (μYStar uVal) ⟨pStar.varY t, (pStar.varY_pos t).le⟩ yVal := by
      have hu_le : ∀ i : Fin (t.val + 1),
          w.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) =
            (updatePath z.1 t uVal) (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := by
        intro i
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
        · have hne : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) ≠ t :=
            Fin.ne_of_val_ne (by dsimp; omega)
          rw [updatePath_of_ne _ hne]; exact hw1_lt ⟨i.val, hlt⟩
        · have heq' : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) = t :=
            Fin.ext (by dsimp; omega)
          rw [heq', updatePath_self, hw1_t]
      simp only [stepYPDF_def, hu_le, hw2_lt, hw2_t, μYStar]
    constructor
    · have hprod1 := multivariateGaussianPDFReal_futureCond_eq_prod gStar.1 gStar.2.2 t.val
        t.isLt.le (EuclideanSpace.sumEquivProd.symm w)
      have hprod2 := multivariateGaussianPDFReal_futureCond_eq_prod gStar.1 gStar.2.2
        (t.val + 1) t.isLt (EuclideanSpace.sumEquivProd.symm w)
      have htp_g := temporalJointOfGaussian_gaussianOfTemporalJoint pStar
      rw [hembed_past, hembed_fut, htp_g] at hprod1
      have hfut2 : splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm w) = zNext := by
        ext (i | j)
        · have hL : (splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inl i) =
              w.1.ofLp ⟨t.val + 1 + i.val, by omega⟩ := rfl
          have hR : (splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb)).ofLp
              (Sum.inl i) = zNextEmb.1.ofLp ⟨t.val + 1 + i.val, by omega⟩ := rfl
          rw [← hze_fut, hL, hR]; exact (hw_next i).1
        · have hL : (splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inr j) =
              w.2.ofLp ⟨t.val + 1 + j.val, by omega⟩ := rfl
          have hR : (splitFutureVec t.isLt (EuclideanSpace.sumEquivProd.symm zNextEmb)).ofLp
              (Sum.inr j) = zNextEmb.2.ofLp ⟨t.val + 1 + j.val, by omega⟩ := rfl
          rw [← hze_fut, hL, hR]; exact (hw_next j).2
      rw [hfut2, htp_g] at hprod2
      let stepProd := fun (s : ℕ) (hs : s < T) ↦
        stepUPDF pStar ⟨s, hs⟩
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm w)).1
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm w)).2 *
        stepYPDF pStar ⟨s, hs⟩
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm w)).1
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm w)).2
      have hprod_eq :
          (∏ i : Fin (T - t.val), stepProd (t.val + i.val) (by omega)) =
          ∏ i : Fin (T - (t.val + 1) + 1),
            stepProd (t.val + ((finCongr he_idx).symm i).val) (by omega) :=
        (Equiv.prod_comp (finCongr he_idx).symm
          (fun i : Fin (T - t.val) ↦ stepProd (t.val + i.val) (by omega))).symm
      rw [hprod1, hprod_eq, Fin.prod_univ_succ, hprod2, ← hStepU0, ← hStepY0]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_eq : (⟨t.val + ((finCongr he_idx).symm j.succ).val, by omega⟩ : Fin T) =
          ⟨t.val + 1 + j.val, by omega⟩ := Fin.ext (by simp; omega)
      dsimp only [stepProd]; rw [hj_eq]
    · have hsum_eq :
          (∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ w +
              stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ w)) =
          ∑ i : Fin (T - (t.val + 1) + 1),
            (stepLogRatioU pStar pγ ⟨t.val + ((finCongr he_idx).symm i).val, by omega⟩ w +
              stepLogRatioY pStar pγ ⟨t.val + ((finCongr he_idx).symm i).val, by omega⟩ w) :=
        (Equiv.sum_comp (finCongr he_idx).symm (fun i : Fin (T - t.val) ↦
          stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ w +
            stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ w)).symm
      rw [hsum_eq, Fin.sum_univ_succ]
      congr 1
      · have h0 : (⟨t.val + ((finCongr he_idx).symm 0).val, by omega⟩ : Fin T) = t :=
          Fin.ext (by simp)
        rw [h0]; simp only [stepLogRatioU_def, stepLogRatioY_def, stepUPDF_def, stepYPDF_def]
        have hu_lt : ∀ i : Fin t.val,
            w.1 (Fin.castLE t.isLt.le i) =
              (updatePath z.1 t uVal) (Fin.castLE t.isLt.le i) := fun i ↦ by
          have hne : (Fin.castLE t.isLt.le i : Fin T) ≠ t :=
            Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)
          rw [updatePath_of_ne _ hne]; exact hw1_lt i
        have hy_lt : ∀ j : Fin t.val,
            w.2 (Fin.castLE t.isLt.le j) =
              (updatePath z.2 t yVal) (Fin.castLE t.isLt.le j) := fun j ↦ by
          have hne : (Fin.castLE t.isLt.le j : Fin T) ≠ t :=
            Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt)
          rw [updatePath_of_ne _ hne]; exact hw2_lt j
        have hu_le : ∀ i : Fin (t.val + 1),
            w.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) =
              (updatePath z.1 t uVal) (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := by
          intro i
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
          · have hne : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) ≠ t :=
              Fin.ne_of_val_ne (by dsimp; omega)
            rw [updatePath_of_ne _ hne]; exact hw1_lt ⟨i.val, hlt⟩
          · have heq' : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) = t :=
              Fin.ext (by dsimp; omega)
            rw [heq', updatePath_self, hw1_t]
        simp only [hu_lt, hy_lt, hu_le, hw1_t, hw2_t, updatePath_self]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_eq : (⟨t.val + ((finCongr he_idx).symm j.succ).val, by omega⟩ : Fin T) =
            ⟨t.val + 1 + j.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [hj_eq]; obtain ⟨h1, h2, h3, h4⟩ := hstep_match j
        simp only [stepLogRatioU_def, stepLogRatioY_def, h1, h2, h3, h4]
  have hV_z := hV_int_gen t.val t.isLt.le z
  rw [hV_z, multivariateGaussian_eq_withDensity fcStar_t.cov_posDef,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ ↦ multivariateGaussianPDF_lt_top _ _ _)]
  simp_rw [toReal_multivariateGaussianPDF, smul_eq_mul]
  rw [← hmp_all.integral_comp']
  have h_inner_zNext : ∀ uVal yVal : ℝ,
      (∫ zNext,
        (multivariateGaussianPDFReal (fcStar_t.condMean zPast) fcStar_t.cov
            (eAll ((uVal, yVal), zNext)) *
          ∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩
               (embed (eAll ((uVal, yVal), zNext))) +
             stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩
               (embed (eAll ((uVal, yVal), zNext)))))) =
        gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ uVal *
          (gaussianPDFReal (μYStar uVal) ⟨pStar.varY t, (pStar.varY_pos t).le⟩ yVal *
            (stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
             Q (updatePath z.1 t uVal, updatePath z.2 t 0))) := by
    intro uVal yVal
    let w := embed (eAll ((uVal, yVal), 0))
    have hw_past : ∀ zNext,
        splitPastVec t.isLt
            (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext)))) =
          splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w) := by
      intro zNext
      have hp1 := hembed_past (eAll ((uVal, yVal), zNext))
      have hp0 := hembed_past (eAll ((uVal, yVal), 0))
      have hf1 := hembed_fut (eAll ((uVal, yVal), zNext))
      have hf0 := hembed_fut (eAll ((uVal, yVal), 0))
      ext (i | j)
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
        · have hL : (splitPastVec t.isLt
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inl i) =
            (splitPastVec t.isLt.le
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inl ⟨i.val, hlt⟩) := rfl
          have hR : (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inl i) =
            (splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
              (Sum.inl ⟨i.val, hlt⟩) := rfl
          rw [hL, hp1, hR, hp0]
        · have hidx : (Fin.castLE t.isLt i : Fin T) = t := Fin.ext heq
          have hL : (splitPastVec t.isLt
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inl i) =
            (splitFutureVec t.isLt.le
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inl ⟨0, by omega⟩) :=
            congrArg (embed (eAll ((uVal, yVal), zNext))).1.ofLp hidx
          have hR : (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inl i) =
            (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
              (Sum.inl ⟨0, by omega⟩) := congrArg w.1.ofLp hidx
          rw [hL, hf1, hR, hf0]; rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
        · have hL : (splitPastVec t.isLt
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inr j) =
            (splitPastVec t.isLt.le
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inr ⟨j.val, hlt⟩) := rfl
          have hR : (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inr j) =
            (splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
              (Sum.inr ⟨j.val, hlt⟩) := rfl
          rw [hL, hp1, hR, hp0]
        · have hidx : (Fin.castLE t.isLt j : Fin T) = t := Fin.ext heq
          have hL : (splitPastVec t.isLt
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inr j) =
            (splitFutureVec t.isLt.le
              (EuclideanSpace.sumEquivProd.symm (embed (eAll ((uVal, yVal), zNext))))).ofLp
              (Sum.inr ⟨0, by omega⟩) :=
            congrArg (embed (eAll ((uVal, yVal), zNext))).2.ofLp hidx
          have hR : (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inr j) =
            (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
              (Sum.inr ⟨0, by omega⟩) := congrArg w.2.ofLp hidx
          rw [hL, hf1, hR, hf0]; rfl
    let Nnext := multivariateGaussian
      (fcStar_next.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
      fcStar_next.cov
    have hV_next := hV_int_gen (t.val + 1) t.isLt w
    have h_integrand : ∀ zNext,
        multivariateGaussianPDFReal (fcStar_t.condMean zPast) fcStar_t.cov
            (eAll ((uVal, yVal), zNext)) *
          ∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩
               (embed (eAll ((uVal, yVal), zNext))) +
             stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩
               (embed (eAll ((uVal, yVal), zNext)))) =
        gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ uVal *
          gaussianPDFReal (μYStar uVal) ⟨pStar.varY t, (pStar.varY_pos t).le⟩ yVal *
          (multivariateGaussianPDFReal
            (fcStar_next.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
            fcStar_next.cov zNext *
            ((stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
              stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal)) +
             ∑ j : Fin (T - (t.val + 1)),
               (stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩
                  (EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun a : Fin T ⊕ Fin T ↦
                    (EuclideanSpace.sumEquivProd.symm
                      (zNext, splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
                      ((futurePastEquiv t.isLt).symm a))) +
                stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩
                  (EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun a : Fin T ⊕ Fin T ↦
                    (EuclideanSpace.sumEquivProd.symm
                      (zNext, splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
                      ((futurePastEquiv t.isLt).symm a)))))) := by
      intro zNext
      obtain ⟨hd, hs⟩ := hsplit_all uVal yVal zNext
      rw [hd, hs, hw_past zNext]; ring
    simp_rw [h_integrand, integral_const_mul]
    have h_int_Nnext :
        (∫ zNext, multivariateGaussianPDFReal
          (fcStar_next.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
          fcStar_next.cov zNext *
          ((stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
            stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal)) +
           ∑ j : Fin (T - (t.val + 1)),
             (stepLogRatioU pStar pγ ⟨t.val + 1 + j.val, by omega⟩
                (EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun a : Fin T ⊕ Fin T ↦
                  (EuclideanSpace.sumEquivProd.symm
                    (zNext, splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
                    ((futurePastEquiv t.isLt).symm a))) +
              stepLogRatioY pStar pγ ⟨t.val + 1 + j.val, by omega⟩
                (EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun a : Fin T ⊕ Fin T ↦
                  (EuclideanSpace.sumEquivProd.symm
                    (zNext, splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
                    ((futurePastEquiv t.isLt).symm a)))))) =
        (stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
          stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal)) +
          oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt w := by
      have h_to_N : ∀ g : EuclideanSpace ℝ (FutureIdx T (t.val + 1)) → ℝ,
          (∫ zNext, multivariateGaussianPDFReal
            (fcStar_next.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w)))
            fcStar_next.cov zNext * g zNext) = ∫ zNext, g zNext ∂Nnext := by
        intro g
        dsimp only [Nnext]
        rw [multivariateGaussian_eq_withDensity fcStar_next.cov_posDef
            (fcStar_next.condMean (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm w))),
          integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF _ _)
            (Filter.Eventually.of_forall fun _ ↦ multivariateGaussianPDF_lt_top _ _ _)]
        simp_rw [toReal_multivariateGaussianPDF, smul_eq_mul]
      rw [h_to_N, integral_add (integrable_const _) ?_, integral_const, probReal_univ, one_smul,
        hV_next]
      · rfl
      · exact integrable_sum_stepLogRatio_embedFuturePast pStar pγ t _ _ _
    rw [h_int_Nnext, mul_assoc]
    have hw_fut0 : splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w) =
        eAll ((uVal, yVal), 0) := hembed_fut (eAll ((uVal, yVal), 0))
    have hw_past0 : splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w) = zPast :=
      hembed_past (eAll ((uVal, yVal), 0))
    have hw1_t : w.1 t = uVal := by
      have h0 : w.1 t = (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
          (Sum.inl ⟨0, by omega⟩) := rfl
      rw [h0, hw_fut0]; rfl
    have hw2_t : w.2 t = yVal := by
      have h0 : w.2 t = (splitFutureVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp
          (Sum.inr ⟨0, by omega⟩) := rfl
      rw [h0, hw_fut0]; rfl
    have hw1_lt : ∀ i : Fin t.val, w.1 (Fin.castLE t.isLt.le i) = z.1 (Fin.castLE t.isLt.le i) :=
      fun i ↦ by
        have h0 : w.1 (Fin.castLE t.isLt.le i) =
            (splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inl i) := rfl
        rw [h0, hw_past0]; rfl
    have hw2_lt : ∀ j : Fin t.val, w.2 (Fin.castLE t.isLt.le j) = z.2 (Fin.castLE t.isLt.le j) :=
      fun j ↦ by
        have h0 : w.2 (Fin.castLE t.isLt.le j) =
            (splitPastVec t.isLt.le (EuclideanSpace.sumEquivProd.symm w)).ofLp (Sum.inr j) := rfl
        rw [h0, hw_past0]; rfl
    have hw1_le : ∀ i : Fin (t.val + 1),
        w.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) =
          (updatePath z.1 t uVal) (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := by
      intro i
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
      · have hne : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) ≠ t :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [updatePath_of_ne _ hne]; exact hw1_lt ⟨i.val, hlt⟩
      · have heq' : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) = t :=
          Fin.ext (by dsimp; omega)
        rw [heq', updatePath_self, hw1_t]
    have hw2_yVal_lt : ∀ j : Fin t.val,
        w.2 (Fin.castLE t.isLt.le j) = (updatePath z.2 t yVal) (Fin.castLE t.isLt.le j) :=
      fun j ↦ by
        have hne : (Fin.castLE t.isLt.le j : Fin T) ≠ t :=
          Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt)
        rw [updatePath_of_ne _ hne]; exact hw2_lt j
    have hw2_0_le : ∀ j : Fin (t.val + 1),
        (updatePath w.2 t 0) (Fin.castLE t.isLt j) =
          (updatePath z.2 t 0) (Fin.castLE t.isLt j) := by
      intro j
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
      · have hne : (Fin.castLE t.isLt j : Fin T) ≠ t :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [updatePath_of_ne _ hne, updatePath_of_ne _ hne]; exact hw2_lt ⟨j.val, hlt⟩
      · have heq' : (Fin.castLE t.isLt j : Fin T) = t := Fin.ext (by dsimp; omega)
        rw [heq', updatePath_self, updatePath_self]
    have hstepY_w1 :
        stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) =
          stepLogRatioY pStar pγ t w := by
      simp only [stepLogRatioY_def, stepYPDF_def, hw1_le, hw2_yVal_lt, hw2_t, updatePath_self]
    have hstepY_w2 :
        stepLogRatioY pStar pγ t (w.1, updatePath w.2 t 0) =
          stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t 0) := by
      have hw2_0_lt : ∀ j : Fin t.val,
          (updatePath w.2 t 0) (Fin.castLE t.isLt.le j) =
            (updatePath z.2 t 0) (Fin.castLE t.isLt.le j) := fun j ↦ hw2_0_le j.castSucc
      simp only [stepLogRatioY_def, stepYPDF_def, hw1_le, hw2_0_lt, updatePath_self]
    have hV_w2 :
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (w.1, updatePath w.2 t 0) =
          oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt
            (updatePath z.1 t uVal, updatePath z.2 t 0) := by
      have hsp : splitPastVec t.isLt
            (EuclideanSpace.sumEquivProd.symm (w.1, updatePath w.2 t 0)) =
          splitPastVec t.isLt
            (EuclideanSpace.sumEquivProd.symm (updatePath z.1 t uVal, updatePath z.2 t 0)) := by
        ext (i | j)
        · change w.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) =
            (updatePath z.1 t uVal) (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)
          exact hw1_le i
        · change (updatePath w.2 t 0) (Fin.castLE t.isLt j) =
            (updatePath z.2 t 0) (Fin.castLE t.isLt j)
          exact hw2_0_le j
      simp only [oddBellmanVal_def, hsp]
    have hQ_eq : stepLogRatioY pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt w =
        Q (updatePath z.1 t uVal, updatePath z.2 t 0) := by
      rw [hstepY_w1]
      have hY_w := hY_indep w
      dsimp only at hY_w
      rw [hY_w, hstepY_w2, hV_w2]
      dsimp only [Q]
      rw [updatePath_updatePath]
    rw [add_assoc, hQ_eq]
  have h_int_pair : ∀ uVal : ℝ,
      (∫ yVal, gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ uVal *
        (gaussianPDFReal (μYStar uVal) ⟨pStar.varY t, (pStar.varY_pos t).le⟩ yVal *
          (stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) +
           Q (updatePath z.1 t uVal, updatePath z.2 t 0)))) =
      gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ uVal * evalAtU z uVal := by
    intro uVal
    have hU_indep : ∀ yVal : ℝ,
        stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t yVal) =
          stepLogRatioU pStar pγ t (updatePath z.1 t uVal, updatePath z.2 t 0) := by
      intro yVal
      have hgain0 : pStar.gainUY = 0 :=
        (oddSinkhornParams_U_fields mμ hSμ mγ hSγ).2.1
      simp only [stepLogRatioU_def, stepUPDF_def, hgain0, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hsum_y : (∑ j : Fin t.val,
            pγ.gainUY t j * (updatePath z.2 t yVal).ofLp (Fin.castLE t.isLt.le j)) =
          ∑ j : Fin t.val,
            pγ.gainUY t j * (updatePath z.2 t 0).ofLp (Fin.castLE t.isLt.le j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : (Fin.castLE t.isLt.le j : Fin T) ≠ t :=
          Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt)
        change pγ.gainUY t j * updatePath z.2 t yVal (Fin.castLE t.isLt.le j) =
          pγ.gainUY t j * updatePath z.2 t 0 (Fin.castLE t.isLt.le j)
        rw [updatePath_of_ne _ hne, updatePath_of_ne _ hne]
      rw [hsum_y]
    simp_rw [hU_indep, integral_const_mul, integral_mul_const,
      integral_gaussianPDFReal_eq_one (μ := μYStar uVal)
        (v := ⟨pStar.varY t, (pStar.varY_pos t).le⟩)
        (ne_of_apply_ne Subtype.val (pStar.varY_pos t).ne'), one_mul]
    rfl
  have hint_prod1 : Integrable
      (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (FutureIdx T (t.val + 1)) ↦
        multivariateGaussianPDFReal (fcStar_t.condMean zPast) fcStar_t.cov (eAll p) *
          ∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (embed (eAll p)) +
             stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (embed (eAll p))))
      ((volume.prod volume).prod volume) := by
    change Integrable ((fun zFut : EuclideanSpace ℝ (FutureIdx T t.val) ↦
        multivariateGaussianPDFReal (fcStar_t.condMean zPast) fcStar_t.cov zFut *
          ∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (embed zFut) +
             stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (embed zFut))) ∘ eAll)
      ((volume.prod volume).prod volume)
    rw [hmp_all.integrable_comp_emb eAll.measurableEmbedding]
    have h_rew : (fun zFut : EuclideanSpace ℝ (FutureIdx T t.val) ↦
        multivariateGaussianPDFReal (fcStar_t.condMean zPast) fcStar_t.cov zFut *
          ∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (embed zFut) +
             stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (embed zFut))) =
        fun zFut ↦
          (∑ i : Fin (T - t.val),
            (stepLogRatioU pStar pγ ⟨t.val + i.val, by omega⟩ (embed zFut) +
             stepLogRatioY pStar pγ ⟨t.val + i.val, by omega⟩ (embed zFut))) *
          (multivariateGaussianPDF (fcStar_t.condMean zPast) fcStar_t.cov zFut).toReal := by
      funext zFut
      rw [toReal_multivariateGaussianPDF, mul_comm]
    have hNt_eq : volume.withDensity
        (multivariateGaussianPDF (fcStar_t.condMean zPast) fcStar_t.cov) = Nt :=
      (multivariateGaussian_eq_withDensity fcStar_t.cov_posDef (fcStar_t.condMean zPast)).symm
    rw [h_rew, ← integrable_withDensity_iff (measurable_multivariateGaussianPDF _ _) (by
      filter_upwards with x; exact multivariateGaussianPDF_lt_top _ _ _), hNt_eq]
    exact integrable_sum_stepLogRatio_embedFuturePast_cur pStar pγ t zPast _ _
  have hint_prod2 : Integrable
      (fun q : ℝ × ℝ ↦ gaussianPDFReal (uHat z.1) ⟨vU, hvU.le⟩ q.1 *
        (gaussianPDFReal (μYStar q.1) ⟨pStar.varY t, (pStar.varY_pos t).le⟩ q.2 *
          (stepLogRatioU pStar pγ t (updatePath z.1 t q.1, updatePath z.2 t q.2) +
           Q (updatePath z.1 t q.1, updatePath z.2 t 0))))
      (volume.prod volume) := by
    have h := hint_prod1.integral_prod_left
    simpa only [h_inner_zNext] using h
  rw [MeasureTheory.integral_prod _ hint_prod1]
  simp_rw [h_inner_zNext]
  rw [MeasureTheory.integral_prod _ hint_prod2]
  simp_rw [h_int_pair]
  have heval_u : ∀ uVal : ℝ,
      evalAtU z uVal = c₂ * ((uVal - uHat z.1) ^ 2 - vU) + b₁ z * (uVal - uHat z.1) + R z := by
    intro uVal
    obtain ⟨c₁, c₀, hq⟩ := hquad_z z
    dsimp only [b₁, R]
    rw [hq uVal, hq (uHat z.1 + 1), hq (uHat z.1 - 1), hq (uHat z.1)]
    ring
  simp_rw [heval_u]
  let vnn : ℝ≥0 := ⟨vU, hvU.le⟩
  have hto_g : ∀ f : ℝ → ℝ,
      (∫ uVal, gaussianPDFReal (uHat z.1) vnn uVal * f uVal) =
        ∫ uVal, f uVal ∂gaussianReal (uHat z.1) vnn := by
    intro f
    rw [gaussianReal_of_var_ne_zero (uHat z.1) (v := vnn)
        (ne_of_apply_ne Subtype.val hvU.ne'),
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF (uHat z.1) vnn)
        (Filter.Eventually.of_forall fun _ ↦ by simp [gaussianPDF_def])]
    simp_rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
  rw [hto_g]
  have hmem_u := memLp_id_gaussianReal (μ := uHat z.1) (v := vnn) 2
  have hsub_u := hmem_u.sub (memLp_const (uHat z.1))
  have hsq_u : Integrable (fun uVal : ℝ ↦ (uVal - uHat z.1) ^ 2)
      (gaussianReal (uHat z.1) vnn) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub_u.aestronglyMeasurable).mp hsub_u
  have hint_m : Integrable
      (fun uVal ↦ c₂ * ((uVal - uHat z.1) ^ 2 - vU) + b₁ z * (uVal - uHat z.1))
      (gaussianReal (uHat z.1) vnn) :=
    ((hsq_u.sub (integrable_const vU)).const_mul c₂).add
      ((hsub_u.integrable one_le_two).const_mul (b₁ z))
  rw [integral_add hint_m (integrable_const (R z)), gaussianReal_centered_moments hvU c₂ (b₁ z),
    zero_add, integral_const, probReal_univ, one_smul]

lemma oddBellmanVal_step_and_martingale {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (t : Fin T)
    {P : Measure (JointPathSpace T)} (hP : P ∈ causalLeftCouplings (multivariateGaussian mμ Sμ))
    (hP_mem : MemLp id 2 P) :
    let pStar := oddSinkhornParams mμ hSμ mγ hSγ
    let pγ := temporalJointOfGaussian mγ hSγ
    (∫ z, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z) ∂P) =
      ∫ z, oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z ∂P := by
  intro pStar pγ
  have _ := hP.1.1
  let gStar := gaussianOfTemporalJoint pStar
  have hU_fields := oddSinkhornParams_U_fields mμ hSμ mγ hSγ
  let uHat : PathSpace T → ℝ := fun u ↦
    (∑ i : Fin t.val, pStar.gainUU t i * u (Fin.castLE t.isLt.le i)) + pStar.offsetU t
  let vU : ℝ := pStar.varU t; have hvU : 0 < vU := pStar.varU_pos t
  let Q : JointPathSpace T → ℝ := fun z ↦
    stepLogRatioY pStar pγ t (z.1, updatePath z.2 t 0) +
      oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (z.1, updatePath z.2 t 0)
  have hY_indep := stepLogRatioY_add_bellmanVal_indep_y mμ hSμ mγ hSγ t
  let evalAtU (z : JointPathSpace T) (uVal : ℝ) : ℝ :=
    (stepLogRatioU pStar pγ t + Q) (updatePath z.1 t uVal, updatePath z.2 t 0)
  have hquad_eval : ∃ c₂ : ℝ, ∀ z : JointPathSpace T,
      ∃ c₁ c₀ : ℝ, ∀ w : ℝ, evalAtU z w = c₂ * w ^ 2 + c₁ * w + c₀ := by
    let fcStar := futureCondOfGaussian gStar.1 gStar.2.2 (t.val + 1) t.isLt
    let fcγ := futureCondOfGaussian mγ hSγ (t.val + 1) t.isLt
    let δu : EuclideanSpace ℝ (FutureIdx T (t.val + 1)) :=
      WithLp.toLp 2 fun r ↦ fcγ.gainU r (Fin.last t.val) - fcStar.gainU r (Fin.last t.val)
    refine ⟨2⁻¹ * (-(vU)⁻¹ + (pγ.varU t)⁻¹ - (pStar.gainYU t (Fin.last t.val)) ^ 2 / pStar.varY t +
        (pγ.gainYU t (Fin.last t.val)) ^ 2 / pγ.varY t + ⟪δu, fcγ.cov⁻¹.toEuclideanLin δu⟫),
      fun z ↦ ?_⟩
    let mUγ : ℝ := (∑ i : Fin t.val, pγ.gainUU t i * z.1 (Fin.castLE t.isLt.le i)) +
      (∑ j : Fin t.val, pγ.gainUY t j * (updatePath z.2 t 0) (Fin.castLE t.isLt.le j)) +
      pγ.offsetU t
    let μYStar_0 : ℝ := (∑ i : Fin t.val, pStar.gainYU t i.castSucc *
      z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc)) +
      (∑ j : Fin t.val, pStar.gainYY t j * (updatePath z.2 t 0) (Fin.castLE t.isLt.le j)) +
      pStar.offsetY t
    let μYγ_0 : ℝ := (∑ i : Fin t.val, pγ.gainYU t i.castSucc *
      z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc)) +
      (∑ j : Fin t.val, pγ.gainYY t j * (updatePath z.2 t 0) (Fin.castLE t.isLt.le j)) +
      pγ.offsetY t
    let fcπ_0 := fcStar.condMean (splitPastVec t.isLt
      (EuclideanSpace.sumEquivProd.symm (updatePath z.1 t 0, updatePath z.2 t 0)))
    let b0 := fcγ.condMean (splitPastVec t.isLt
      (EuclideanSpace.sumEquivProd.symm (updatePath z.1 t 0, updatePath z.2 t 0))) - fcπ_0
    refine ⟨2⁻¹ * (2 * uHat z.1 / vU - 2 * mUγ / pγ.varU t -
        2 * μYStar_0 * pStar.gainYU t (Fin.last t.val) / pStar.varY t +
        2 * μYγ_0 * pγ.gainYU t (Fin.last t.val) / pγ.varY t +
        2 * ⟪δu, fcγ.cov⁻¹.toEuclideanLin b0⟫),
      2⁻¹ * (Real.log (pγ.varU t / vU) - (uHat z.1) ^ 2 / vU + mUγ ^ 2 / pγ.varU t +
        Real.log (pγ.varY t / pStar.varY t) - μYStar_0 ^ 2 / pStar.varY t +
        μYγ_0 ^ 2 / pγ.varY t +
        (Real.log (fcγ.cov.det / fcStar.cov.det) - (Fintype.card (FutureIdx T (t.val + 1)) : ℝ) +
          (fcγ.cov⁻¹ * fcStar.cov).trace + ⟪b0, fcγ.cov⁻¹.toEuclideanLin b0⟫)), fun w ↦ ?_⟩
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr fcγ.cov_posDef.inv.isHermitian
    have hsym' : ⟪b0, fcγ.cov⁻¹.toEuclideanLin δu⟫ = ⟪δu, fcγ.cov⁻¹.toEuclideanLin b0⟫ :=
      (hsym b0 δu).symm.trans (real_inner_comm δu _)
    have hlast_t : Fin.castLE (Nat.succ_le_of_lt t.isLt) (Fin.last t.val) = t := Fin.ext rfl
    have hne_lt : ∀ i : Fin t.val, (Fin.castLE t.isLt.le i : Fin T) ≠ t :=
      fun i ↦ Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)
    have hup_lt : ∀ i : Fin t.val,
        updatePath z.1 t w (Fin.castLE t.isLt.le i) = z.1 (Fin.castLE t.isLt.le i) :=
      fun i ↦ updatePath_of_ne z.1 (hne_lt i) w
    have hy_lt : ∀ j : Fin t.val,
        updatePath z.2 t 0 (Fin.castLE t.isLt.le j) = z.2 (Fin.castLE t.isLt.le j) :=
      fun j ↦ updatePath_of_ne z.2 (hne_lt j) 0
    have hdμ_w : fcγ.condMean (splitPastVec t.isLt
          (EuclideanSpace.sumEquivProd.symm (updatePath z.1 t w, updatePath z.2 t 0))) -
        fcStar.condMean (splitPastVec t.isLt
          (EuclideanSpace.sumEquivProd.symm (updatePath z.1 t w, updatePath z.2 t 0))) =
        b0 + w • δu := by
      have hpast_u : ∀ (u y : PathSpace T) (i : Fin (t.val + 1)),
          (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (u, y))).ofLp (Sum.inl i) =
            u.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := fun _ _ _ ↦ rfl
      have hpast_y : ∀ (u y : PathSpace T) (j : Fin (t.val + 1)),
          (splitPastVec t.isLt (EuclideanSpace.sumEquivProd.symm (u, y))).ofLp (Sum.inr j) =
            y.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) j) := fun _ _ _ ↦ rfl
      have hne_lt' : ∀ i : Fin t.val,
          (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc : Fin T) ≠ t :=
        fun i ↦ Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)
      have hup_cs : ∀ i : Fin t.val,
          (updatePath z.1 t w).ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc) =
            z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc) :=
        fun i ↦ updatePath_of_ne z.1 (hne_lt' i) w
      have hup_cs0 : ∀ i : Fin t.val,
          (updatePath z.1 t 0).ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc) =
            z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc) :=
        fun i ↦ updatePath_of_ne z.1 (hne_lt' i) 0
      ext r
      simp only [FutureCondGaussian.condMean_def, FutureCondGaussian.fullGain_def,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, fcπ_0, δu,
        toEuclideanLin_ofLp_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        Matrix.of_apply, hpast_u, hpast_y, hlast_t, updatePath_self, hup_cs, hup_cs0]
      ring
    have hup_lt_ofLp : ∀ i : Fin t.val,
        (updatePath z.1 t w).ofLp (Fin.castLE t.isLt.le i) = z.1.ofLp (Fin.castLE t.isLt.le i) :=
      hup_lt
    have hup_cs_ofLp : ∀ i : Fin t.val,
        (updatePath z.1 t w).ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc) =
          z.1.ofLp (Fin.castLE (Nat.succ_le_of_lt t.isLt) i.castSucc) :=
      fun i ↦ updatePath_of_ne z.1 (Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)) w
    have hy_lt_ofLp : ∀ j : Fin t.val,
        (updatePath z.2 t 0).ofLp (Fin.castLE t.isLt.le j) = z.2.ofLp (Fin.castLE t.isLt.le j) :=
      hy_lt
    have hlogU : stepLogRatioU pStar pγ t (updatePath z.1 t w, updatePath z.2 t 0) =
        2⁻¹ * (Real.log (pγ.varU t / vU) - (w - uHat z.1) ^ 2 / vU +
          (w - mUγ) ^ 2 / pγ.varU t) := by
      have hgainUY0 : pStar.gainUY = 0 := hU_fields.2.1
      dsimp only [uHat, mUγ, vU]
      simp only [stepLogRatioU_def, stepUPDF_def, hgainUY0, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, updatePath_self, hup_lt_ofLp, hy_lt_ofLp]
      exact log_gaussianPDFReal_ratio _ hvU _ (pγ.varU_pos t) w
    have hlogY : stepLogRatioY pStar pγ t (updatePath z.1 t w, updatePath z.2 t 0) =
        2⁻¹ * (Real.log (pγ.varY t / pStar.varY t) -
          (0 - (μYStar_0 + pStar.gainYU t (Fin.last t.val) * w)) ^ 2 / pStar.varY t +
          (0 - (μYγ_0 + pγ.gainYU t (Fin.last t.val) * w)) ^ 2 / pγ.varY t) := by
      dsimp only [μYStar_0, μYγ_0]
      simp only [stepLogRatioY_def, stepYPDF_def, Fin.sum_univ_castSucc, hlast_t,
        updatePath_self, hup_cs_ofLp, hy_lt_ofLp]
      rw [log_gaussianPDFReal_ratio _ (pStar.varY_pos t) _ (pγ.varY_pos t) 0]
      ring
    simp only [evalAtU, Q, Pi.add_apply, oddBellmanVal_def, updatePath_updatePath]
    rw [hlogU, hlogY, hdμ_w, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hsym']
    ring
  obtain ⟨c₂, hquad_z⟩ := hquad_eval
  let b₁ (z : JointPathSpace T) : ℝ :=
    2⁻¹ * (evalAtU z (uHat z.1 + 1) - evalAtU z (uHat z.1 - 1))
  let R (z : JointPathSpace T) : ℝ := evalAtU z (uHat z.1) + c₂ * vU
  have hdecomp : ∀ z : JointPathSpace T,
      stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z =
      c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1) + R z := by
    intro z
    have h1 : stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z = evalAtU z (z.1 t) := by
      rw [add_assoc, hY_indep z]
      simp only [evalAtU, Q, Pi.add_apply, updatePath_updatePath, updatePath_self_val]
      have hup_past : ∀ j : Fin t.val,
          updatePath z.2 t 0 (Fin.castLE t.isLt.le j) = z.2 (Fin.castLE t.isLt.le j) :=
        fun j ↦ updatePath_of_ne z.2 (Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt)) 0
      congr 1
      simp only [stepLogRatioU_def, stepUPDF_def, hup_past]
    rw [h1]; obtain ⟨c₁, c₀, hq⟩ := hquad_z z
    dsimp only [b₁, R]; rw [hq (z.1 t), hq (uHat z.1 + 1), hq (uHat z.1 - 1), hq (uHat z.1)]; ring
  let X : JointPathSpace T → PathSpace t.val × PathSpace t.val := fun z ↦
    (prefixVec t.val t.isLt.le z.1, prefixVec t.val t.isLt.le z.2)
  let Y : JointPathSpace T → ℝ := fun z ↦ z.1 t
  let uHatPre : PathSpace t.val → ℝ := fun uPre ↦
    (∑ i : Fin t.val, pStar.gainUU t i * uPre i) + pStar.offsetU t
  let zOfPre (p : PathSpace t.val × PathSpace t.val) : JointPathSpace T :=
    (WithLp.toLp 2 fun s ↦ if hs : s.val < t.val then p.1 ⟨s.val, hs⟩ else 0,
     WithLp.toLp 2 fun s ↦ if hs : s.val < t.val then p.2 ⟨s.val, hs⟩ else 0)
  have huHat_pre : ∀ z, uHat z.1 = uHatPre (X z).1 := fun z ↦ by
    dsimp only [uHat, uHatPre, X]
    simp [prefixVec_def]
  have huHat_zOfPre : ∀ p, uHat (zOfPre p).1 = uHatPre p.1 := fun p ↦ by
    dsimp only [uHat, uHatPre, zOfPre]
    simp
  have heval_pre : ∀ (z : JointPathSpace T) (w : ℝ), evalAtU z w = evalAtU (zOfPre (X z)) w := by
    intro z w
    have hu_lt : ∀ i : Fin t.val,
        updatePath z.1 t w (Fin.castLE t.isLt.le i) =
          updatePath (zOfPre (X z)).1 t w (Fin.castLE t.isLt.le i) := fun i ↦ by
      have hne : (Fin.castLE t.isLt.le i : Fin T) ≠ t :=
        Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)
      rw [updatePath_of_ne _ hne, updatePath_of_ne _ hne]
      simp [zOfPre, X, prefixVec_def, i.isLt]
    have hu_le : ∀ i : Fin (t.val + 1),
        updatePath z.1 t w (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) =
          updatePath (zOfPre (X z)).1 t w (Fin.castLE (Nat.succ_le_of_lt t.isLt) i) := by
      intro i
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
      · have hne : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) ≠ t :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [updatePath_of_ne _ hne, updatePath_of_ne _ hne]
        simp [zOfPre, X, prefixVec_def, hlt]; rfl
      · have heq' : (Fin.castLE (Nat.succ_le_of_lt t.isLt) i : Fin T) = t :=
          Fin.ext (by dsimp; omega)
        simp [heq']
    have hy_lt : ∀ j : Fin t.val,
        updatePath z.2 t 0 (Fin.castLE t.isLt.le j) =
          updatePath (zOfPre (X z)).2 t 0 (Fin.castLE t.isLt.le j) := fun j ↦ by
      have hne : (Fin.castLE t.isLt.le j : Fin T) ≠ t :=
        Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt)
      rw [updatePath_of_ne _ hne, updatePath_of_ne _ hne]
      simp [zOfPre, X, prefixVec_def, j.isLt]
    have hy_le : ∀ j : Fin (t.val + 1),
        updatePath z.2 t 0 (Fin.castLE (Nat.succ_le_of_lt t.isLt) j) =
          updatePath (zOfPre (X z)).2 t 0 (Fin.castLE (Nat.succ_le_of_lt t.isLt) j) := by
      intro j
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
      · have hne : (Fin.castLE (Nat.succ_le_of_lt t.isLt) j : Fin T) ≠ t :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [updatePath_of_ne _ hne, updatePath_of_ne _ hne]
        simp [zOfPre, X, prefixVec_def, hlt]; rfl
      · have heq' : (Fin.castLE (Nat.succ_le_of_lt t.isLt) j : Fin T) = t :=
          Fin.ext (by dsimp; omega)
        simp [heq']
    have hsplit_eq : splitPastVec t.isLt
          (EuclideanSpace.sumEquivProd.symm (updatePath z.1 t w, updatePath z.2 t 0)) =
        splitPastVec t.isLt
          (EuclideanSpace.sumEquivProd.symm
            (updatePath (zOfPre (X z)).1 t w, updatePath (zOfPre (X z)).2 t 0)) := by
      ext (i | j)
      · exact hu_le i
      · exact hy_le j
    simp only [evalAtU, Q, Pi.add_apply, stepLogRatioU_def, stepLogRatioY_def, stepUPDF_def,
      stepYPDF_def, oddBellmanVal_def, updatePath_updatePath, updatePath_self, hu_lt, hu_le,
      hy_lt, hsplit_eq]
  have hb₁_pre : ∀ z, b₁ z = b₁ (zOfPre (X z)) := fun z ↦ by
    dsimp only [b₁]
    rw [heval_pre z (uHat z.1 + 1), heval_pre z (uHat z.1 - 1), huHat_pre, huHat_zOfPre]
  have hR_pre : ∀ z, R z = R (zOfPre (X z)) := fun z ↦ by
    dsimp only [R]; rw [heval_pre z (uHat z.1), huHat_pre, huHat_zOfPre]
  obtain ⟨Cs, hCs⟩ := stepLogRatio_bound pStar pγ t
  obtain ⟨Cb1, hCb1⟩ := oddBellmanVal_bound mμ hSμ mγ hSγ (t.val + 1) t.isLt
  obtain ⟨Cb0, hCb0⟩ := oddBellmanVal_bound mμ hSμ mγ hSγ t.val t.isLt.le
  have hint_lhs : Integrable (fun z ↦ stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z +
      oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z) P := by
    refine integrable_poly_two_of_memLp_two hP_mem
      ((((measurable_stepLogRatioU pStar pγ t).add (measurable_stepLogRatioY pStar pγ t)).add
        (measurable_oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt)).aestronglyMeasurable)
      (max Cs 0 + max Cb1 0) fun z ↦ ?_
    have h1 := (hCs z).trans (mul_le_mul_of_nonneg_right (le_max_left Cs 0) (by positivity))
    have h2 := (hCb1 z).trans (mul_le_mul_of_nonneg_right (le_max_left Cb1 0) (by positivity))
    exact (abs_add_le _ _).trans (by nlinarith)
  have hint_rhs : Integrable (oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le) P :=
    integrable_poly_two_of_memLp_two hP_mem
      (measurable_oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le).aestronglyMeasurable Cb0 hCb0
  have hzOfPre_m : Measurable zOfPre := by
    refine Measurable.prod
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun s ↦ ?_))
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun s ↦ ?_))
    · by_cases hs : s.val < t.val <;> simp only [hs, ↓reduceDIte] <;> fun_prop
    · by_cases hs : s.val < t.val <;> simp only [hs, ↓reduceDIte] <;> fun_prop
  have hupd_m (c : ℝ) : Measurable fun u : PathSpace T ↦ updatePath u t c := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun s ↦ ?_)
    by_cases hs : s = t <;> simp only [updatePath_def, Function.update, hs, ↓reduceDIte] <;>
      fun_prop
  let g : (PathSpace t.val × PathSpace t.val) × ℝ → ℝ := fun ⟨p, y⟩ ↦
    c₂ * ((y - uHatPre p.1) ^ 2 - vU) + b₁ (zOfPre p) * (y - uHatPre p.1)
  have h_eq : (fun z ↦ c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1)) =
      g ∘ fun z ↦ (X z, Y z) := by
    funext z; dsimp only [Function.comp_apply, g]; rw [hb₁_pre z]; rfl
  have hg_meas : Measurable g := by
    have hupd1 : Measurable fun p : PathSpace t.val × PathSpace t.val ↦
        updatePath (zOfPre p).2 t 0 := (hupd_m 0).comp (hzOfPre_m.snd)
    have heval_m (c : ℝ) : Measurable fun p : PathSpace t.val × PathSpace t.val ↦
        evalAtU (zOfPre p) (uHatPre p.1 + c) := by
      dsimp only [evalAtU, Q, Pi.add_apply]
      simp only [updatePath_updatePath]
      have hu_arg : Measurable fun p : PathSpace t.val × PathSpace t.val ↦
          updatePath (zOfPre p).1 t (uHatPre p.1 + c) := by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun s ↦ ?_)
        by_cases hs : s = t
        · subst hs
          simp only [updatePath_self, uHatPre]
          fun_prop
        · simp only [updatePath_of_ne _ hs, zOfPre]
          split_ifs with hlt <;> fun_prop
      have hpair : Measurable fun p : PathSpace t.val × PathSpace t.val ↦
          (updatePath (zOfPre p).1 t (uHatPre p.1 + c), updatePath (zOfPre p).2 t 0) :=
        hu_arg.prodMk hupd1
      exact ((measurable_stepLogRatioU pStar pγ t).comp hpair).add
        (((measurable_stepLogRatioY pStar pγ t).comp hpair).add
          ((measurable_oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt).comp hpair))
    have hb₁_m : Measurable fun p : PathSpace t.val × PathSpace t.val ↦ b₁ (zOfPre p) := by
      have heq : (fun p : PathSpace t.val × PathSpace t.val ↦ b₁ (zOfPre p)) =
          fun p ↦ 2⁻¹ * (evalAtU (zOfPre p) (uHatPre p.1 + 1) -
            evalAtU (zOfPre p) (uHatPre p.1 + -1)) := by
        funext p
        dsimp only [b₁]
        rw [huHat_zOfPre p, sub_eq_add_neg (uHatPre p.1) 1]
      rw [heq]
      exact ((heval_m 1).sub (heval_m (-1))).const_mul 2⁻¹
    have hb₁_m' : Measurable fun x : (PathSpace t.val × PathSpace t.val) × ℝ ↦ b₁ (zOfPre x.1) :=
      hb₁_m.comp measurable_fst
    have huHat_m' : Measurable fun x : (PathSpace t.val × PathSpace t.val) × ℝ ↦ uHatPre x.1.1 := by
      dsimp [uHatPre]; fun_prop
    have hdiff : Measurable fun x : (PathSpace t.val × PathSpace t.val) × ℝ ↦ x.2 - uHatPre x.1.1 :=
      measurable_snd.sub huHat_m'
    exact (((hdiff.pow_const 2).sub measurable_const).const_mul c₂).add (hb₁_m'.mul hdiff)
  -- `R` is bounded by `C * (1 + ‖z‖ ^ 2)` because `R (zOfPre (X z))` is quadratic in `X z`:
  have hR_bound : ∃ CR : ℝ, ∀ z : JointPathSpace T, |R z| ≤ CR * (1 + ‖z‖ ^ 2) := by
    let Lupd : JointPathSpace T →L[ℝ] JointPathSpace T :=
      LinearMap.toContinuousLinearMap
        ({ toFun := fun z ↦
            (WithLp.toLp 2 fun s : Fin T ↦ if s.val < t.val then z.1 s
              else if s = t then ∑ i : Fin t.val, pStar.gainUU t i * z.1 (Fin.castLE t.isLt.le i)
              else 0,
             WithLp.toLp 2 fun s : Fin T ↦ if s.val < t.val then z.2 s else 0)
           map_add' := fun a b ↦ by
             ext s
             · change (if s.val < t.val then (a.1 + b.1) s
                 else if s = t then
                   ∑ i : Fin t.val, pStar.gainUU t i * (a.1 + b.1) (Fin.castLE t.isLt.le i)
                 else 0) = _ + _
               by_cases hlt : s < t
               · simp [hlt]
               · by_cases heq : s = t
                 · simp [heq, mul_add, Finset.sum_add_distrib]
                 · simp [hlt, heq]
             · change (if s.val < t.val then (a.2 + b.2) s else 0) = _ + _
               by_cases hlt : s < t
               · simp [hlt]
               · simp [hlt]
           map_smul' := fun r a ↦ by
             ext s
             · change (if s.val < t.val then (r • a.1) s
                 else if s = t then
                   ∑ i : Fin t.val, pStar.gainUU t i * (r • a.1) (Fin.castLE t.isLt.le i)
                 else 0) = r * _
               by_cases hlt : s < t
               · simp [hlt]
               · by_cases heq : s = t
                 · subst heq
                   simp only [lt_irrefl, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
                     Equiv.toFun_as_coe, WithLp.equiv_apply, Finset.mul_sum]
                   refine Finset.sum_congr rfl fun _ _ ↦ by ring
                 · simp [hlt, heq]
             · change (if s.val < t.val then (r • a.2) s else 0) = r * _
               by_cases hlt : s < t
               · simp [hlt]
               · simp [hlt] } :
          JointPathSpace T →ₗ[ℝ] JointPathSpace T)
    let zBase : JointPathSpace T :=
      (WithLp.toLp 2 fun s : Fin T ↦ if s = t then pStar.offsetU t else 0, 0)
    have hz_eq : ∀ z : JointPathSpace T,
        (updatePath (zOfPre (X z)).1 t (uHat z.1),
         updatePath (zOfPre (X z)).2 t 0) = Lupd z + zBase := by
      intro z; ext s
      · dsimp [Lupd, zBase, zOfPre, X, prefixVec_def, uHat, updatePath_def,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hlt : s.val < t.val <;> by_cases heq : s = t <;>
          simp [hlt, heq] <;> omega
      · dsimp [Lupd, zBase, zOfPre, X, prefixVec_def, updatePath_def]
        by_cases hlt : s.val < t.val <;> by_cases heq : s = t <;>
          simp [hlt, heq] <;> omega
    refine ⟨2 * (max Cs 0 + max Cb1 0) * (‖Lupd‖ ^ 2 + ‖zBase‖ ^ 2) +
      (max Cs 0 + max Cb1 0) + |c₂ * vU|, fun z ↦ ?_⟩
    have hRz : R z = (stepLogRatioU pStar pγ t (Lupd z + zBase) +
        stepLogRatioY pStar pγ t (Lupd z + zBase) +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (Lupd z + zBase)) + c₂ * vU := by
      rw [hR_pre z, ← hz_eq z, hdecomp]
      have hu_self : (updatePath (zOfPre (X z)).1 t (uHat z.1)).1 t =
          uHat (updatePath (zOfPre (X z)).1 t (uHat z.1)) := by
        simp only [uHat, updatePath_self]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : (Fin.castLE t.isLt.le i : Fin T) ≠ t :=
          Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)
        rw [updatePath_of_ne _ hne]
        simp [zOfPre, X, prefixVec_def, i.isLt]
      have hR_upd :
          R (updatePath (zOfPre (X z)).1 t (uHat z.1), updatePath (zOfPre (X z)).2 t 0) =
            R (zOfPre (X z)) := by
        rw [hR_pre]; congr 2
        refine Prod.ext ?_ ?_ <;> ext i
        · dsimp only [X, prefixVec_def]
          rw [updatePath_of_ne _ (Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt))]
          simp [zOfPre, i.isLt]
        · dsimp only [X, prefixVec_def]
          rw [updatePath_of_ne _ (Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt))]
          simp [zOfPre, i.isLt]
      dsimp only at hu_self hR_upd ⊢
      rw [hu_self, hR_upd]; ring
    rw [hRz]
    have h1 := (hCs (Lupd z + zBase)).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cs 0) (by positivity))
    have h2 := (hCb1 (Lupd z + zBase)).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cb1 0) (by positivity))
    have hnorm : ‖Lupd z + zBase‖ ^ 2 ≤ 2 * (‖Lupd‖ ^ 2 * ‖z‖ ^ 2 + ‖zBase‖ ^ 2) := by
      have hb : ‖Lupd z + zBase‖ ≤ ‖Lupd‖ * ‖z‖ + ‖zBase‖ := by
        linarith [norm_add_le (Lupd z) zBase, Lupd.le_opNorm z]
      nlinarith [norm_nonneg (Lupd z + zBase), norm_nonneg Lupd, norm_nonneg z,
        norm_nonneg zBase, sq_nonneg (‖Lupd‖ * ‖z‖ - ‖zBase‖)]
    have habs1 := abs_add_le
      (stepLogRatioU pStar pγ t (Lupd z + zBase) + stepLogRatioY pStar pγ t (Lupd z + zBase) +
        oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (Lupd z + zBase)) (c₂ * vU)
    have habs2 := abs_add_le
      (stepLogRatioU pStar pγ t (Lupd z + zBase) + stepLogRatioY pStar pγ t (Lupd z + zBase))
      (oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (Lupd z + zBase))
    have hM0 : 0 ≤ max Cs 0 + max Cb1 0 := by positivity
    have h12 :
        |stepLogRatioU pStar pγ t (Lupd z + zBase) + stepLogRatioY pStar pγ t (Lupd z + zBase) +
          oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt (Lupd z + zBase)| ≤
        (max Cs 0 + max Cb1 0) * (1 + 2 * (‖Lupd‖ ^ 2 * ‖z‖ ^ 2 + ‖zBase‖ ^ 2)) := by
      have : (max Cs 0 + max Cb1 0) * (1 + ‖Lupd z + zBase‖ ^ 2) ≤
          (max Cs 0 + max Cb1 0) * (1 + 2 * (‖Lupd‖ ^ 2 * ‖z‖ ^ 2 + ‖zBase‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      linarith
    have h13 : (max Cs 0 + max Cb1 0) * (1 + 2 * (‖Lupd‖ ^ 2 * ‖z‖ ^ 2 + ‖zBase‖ ^ 2)) ≤
        (2 * (max Cs 0 + max Cb1 0) * (‖Lupd‖ ^ 2 + ‖zBase‖ ^ 2) + (max Cs 0 + max Cb1 0)) *
          (1 + ‖z‖ ^ 2) := by
      have hL0 : 0 ≤ ‖Lupd‖ ^ 2 := sq_nonneg _
      have hB0 : 0 ≤ ‖zBase‖ ^ 2 := sq_nonneg _
      have hZ0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      have hLB : ‖Lupd‖ ^ 2 * ‖z‖ ^ 2 + ‖zBase‖ ^ 2 ≤
          (‖Lupd‖ ^ 2 + ‖zBase‖ ^ 2) * (1 + ‖z‖ ^ 2) := by nlinarith
      nlinarith
    have hc : |c₂ * vU| ≤ |c₂ * vU| * (1 + ‖z‖ ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖z‖])
    linarith
  obtain ⟨CR, hCR⟩ := hR_bound
  have hR_meas : Measurable R := by
    dsimp only [R, evalAtU, Q, Pi.add_apply]
    simp only [updatePath_updatePath]
    have hu_arg : Measurable fun z : JointPathSpace T ↦ updatePath z.1 t (uHat z.1) := by
      refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun s ↦ ?_)
      by_cases hs : s = t
      · subst hs
        simp only [updatePath_self, uHat]
        fun_prop
      · simp only [updatePath_of_ne _ hs]
        fun_prop
    have hpair : Measurable fun z : JointPathSpace T ↦
        (updatePath z.1 t (uHat z.1), updatePath z.2 t 0) :=
      hu_arg.prodMk ((hupd_m 0).comp measurable_snd)
    exact (((measurable_stepLogRatioU pStar pγ t).comp hpair).add
      (((measurable_stepLogRatioY pStar pγ t).comp hpair).add
        ((measurable_oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt).comp hpair))).add
      measurable_const
  have hint_R : Integrable R P :=
    integrable_poly_two_of_memLp_two hP_mem hR_meas.aestronglyMeasurable CR hCR
  have hint_mart_P : Integrable
      (fun z ↦ c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1)) P := by
    have hsub : (fun z ↦ c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1)) =
        fun z ↦ (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z +
          oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z) - R z := by
      funext z; rw [hdecomp z]; ring
    rw [hsub]; exact hint_lhs.sub hint_R
  have hint_mart : Integrable (fun z ↦ g (X z, Y z)) P := by
    change Integrable (g ∘ fun z ↦ (X z, Y z)) P
    rwa [← h_eq]
  -- Integrate the martingale term under `P`:
  have hmart_zero :
      ∫ z, (c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1)) ∂P = 0 := by
    have hint_map : Integrable g ((P.map X) ⊗ₘ condDistrib Y X P) := by
      rw [compProd_map_condDistrib (by fun_prop) (by fun_prop)]
      exact (integrable_map_measure hg_meas.aestronglyMeasurable
        ((Measurable.prodMk (by fun_prop) (by fun_prop)).aemeasurable)).mpr hint_mart
    have h_ae_cond : condDistrib Y X P =ᵐ[P.map X]
        fun p : PathSpace t.val × PathSpace t.val ↦ gaussianReal (uHatPre p.1) ⟨vU, hvU.le⟩ := by
      have hind := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight (μ := P)
        (by fun_prop) (by fun_prop) (by fun_prop)).mp ((isCausalCoupling_iff_step P).mp hP.2 t)
      have hmap_fst : P.map Prod.fst = multivariateGaussian mμ Sμ := hP.1.2
      have hcd_map := condDistrib_map (X := prefixVec t.val t.isLt.le)
        (Y := fun u : PathSpace T ↦ u t) (f := Prod.fst (α := PathSpace T) (β := PathSpace T))
        (ν := P) (measurable_prefixVec t.val t.isLt.le).aemeasurable
        (by fun_prop) measurable_fst.aemeasurable
      have hcd_gauss := condDistrib_eval_marginalCondOfGaussian mμ hSμ t
      have hcd_gauss' : condDistrib (fun u : PathSpace T ↦ u t) (prefixVec t.val t.isLt.le)
          (P.map Prod.fst) =ᵐ[(P.map Prod.fst).map (prefixVec t.val t.isLt.le)]
          fun w : PathSpace t.val ↦
            gaussianReal
              (∑ s : Fin t.val, (marginalCondOfGaussian mμ hSμ).gain t s * w s +
                (marginalCondOfGaussian mμ hSμ).offset t)
              ⟨(marginalCondOfGaussian mμ hSμ).condVar t,
                ((marginalCondOfGaussian mμ hSμ).condVar_pos t).le⟩ := by
        have hpfx : prefixVec t.val t.isLt.le =
            fun u : PathSpace T ↦ WithLp.toLp 2 fun s ↦ u.ofLp (Fin.castLE t.isLt.le s) := by
          funext u; exact prefixVec_def t.val t.isLt.le u
        rw [hpfx]; convert hcd_gauss
      have hcd_u : condDistrib Y (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1) P =ᵐ[
          P.map (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1)]
          fun uPre : PathSpace t.val ↦ gaussianReal (uHatPre uPre) ⟨vU, hvU.le⟩ := by
        have h1 :
            (fun u : PathSpace T ↦ u t) ∘ (Prod.fst : JointPathSpace T → PathSpace T) = Y := rfl
        have h2 : prefixVec t.val t.isLt.le ∘ (Prod.fst : JointPathSpace T → PathSpace T) =
            fun z ↦ prefixVec t.val t.isLt.le z.1 := rfl
        rw [h1, h2] at hcd_map
        have hmap_u : P.map (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1) =
            (P.map Prod.fst).map (prefixVec t.val t.isLt.le) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
        filter_upwards [hcd_map, hmap_u ▸ hcd_gauss'] with uPre hu1 hu2
        rw [← hu1, hu2]; congr 1
        · dsimp only [uHatPre]; rw [hU_fields.1, hU_fields.2.2.1]
        · ext; exact (congrFun hU_fields.2.2.2 t).symm
      have hk_map : P.map (fun z : JointPathSpace T ↦ prefixVec t.val t.isLt.le z.1) =
          (P.map X).map Prod.fst := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      have hae_fst := ae_of_ae_map (f := Prod.fst) (by fun_prop) (hk_map ▸ hcd_u)
      filter_upwards [hind, hae_fst] with p hp1 hp2
      rw [hp1, Kernel.prodMkRight_apply, hp2]
    change ∫ z, (fun z ↦ c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1)) z ∂P = 0
    rw [h_eq]
    change ∫ z, g (X z, Y z) ∂P = 0
    rw [← integral_map ((Measurable.prodMk (by fun_prop) (by fun_prop)).aemeasurable)
      hg_meas.aestronglyMeasurable,
      ← compProd_map_condDistrib (by fun_prop) (by fun_prop),
      Measure.integral_compProd hint_map]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h_ae_cond] with p hp
    rw [hp]; exact gaussianReal_centered_moments hvU _ _
  have hR_eq_V : ∀ z : JointPathSpace T, R z = oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z :=
    fun z ↦ oddBellmanVal_step_eq mμ hSμ mγ hSγ t c₂ hquad_z z
  calc (∫ z, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z +
          oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z) ∂P)
      = ∫ z, (c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1) + R z) ∂P := by
        refine integral_congr_ae (.of_forall fun z ↦ hdecomp z)
    _ = (∫ z, (c₂ * ((z.1 t - uHat z.1) ^ 2 - vU) + b₁ z * (z.1 t - uHat z.1)) ∂P) +
          ∫ z, R z ∂P := integral_add hint_mart_P hint_R
    _ = ∫ z, R z ∂P := by rw [hmart_zero, zero_add]
    _ = ∫ z, oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z ∂P := by
        refine integral_congr_ae (.of_forall fun z ↦ hR_eq_V z)

end Papers.arxiv_2604_01406

end

end
