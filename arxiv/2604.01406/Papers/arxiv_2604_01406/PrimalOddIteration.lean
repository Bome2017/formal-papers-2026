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

public import Papers.arxiv_2604_01406.OddSinkhornMartingale

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Theorem 1 (Primal Odd Sinkhorn Iteration) and Alternating Sinkhorn Monotonicity

This module completes the proof of Theorem 1 (`theorem: primal odd`) — establishing the
Pythagorean identity, optimality bound, equality characterization, and uniqueness of the explicit
backward-recursive odd Sinkhorn projection over $\\Pi_c(\\mu, *)$ — together with the alternating
Sinkhorn iteration sequence (`eqn: odd sinkhorn`–`eqn: even sinkhorn`) and relative-entropy
monotonicity from Section 3 of Daran Xu and Amirhossein Taghvaei, *"Causal Optimal Coupling for
Gaussian Input-Output Distributional Data"* (`arXiv:2604.01406v1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

private lemma oddSinkhornMeasure_klDiv_ne_top {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    klDiv (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ) ≠ ∞ := by
  let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
  let e : JointPathSpace T ≃ᵐ EuclideanSpace ℝ (Fin T ⊕ Fin T) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  rw [oddSinkhornMeasure_def, ← klDiv_map_measurableEquiv e]
  have hm1 : (jointGaussianMeasure gStar.1 gStar.2.1).map e =
      multivariateGaussian gStar.1 gStar.2.1 := by
    rw [jointGaussianMeasure_def]
    change ((multivariateGaussian gStar.1 gStar.2.1).map e.symm).map e = _
    rw [Measure.map_map e.measurable e.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  have hm2 : (jointGaussianMeasure mγ Sγ).map e = multivariateGaussian mγ Sγ := by
    rw [jointGaussianMeasure_def]
    change ((multivariateGaussian mγ Sγ).map e.symm).map e = _
    rw [Measure.map_map e.measurable e.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  rw [hm1, hm2]; exact klDiv_multivariateGaussian_ne_top gStar.2.2 hSγ

private lemma oddSinkhorn_llr_ae_eq {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    let pStar := oddSinkhornParams mμ hSμ mγ hSγ
    let pγ := temporalJointOfGaussian mγ hSγ
    llr (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ) =ᵐ[
      oddSinkhornMeasure mμ hSμ mγ hSγ] fun z ↦
      ∑ t : Fin T, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z) := by
  intro pStar pγ
  let gStar := gaussianOfTemporalJoint pStar
  let πStar := oddSinkhornMeasure mμ hSμ mγ hSγ
  let γ := jointGaussianMeasure mγ Sγ
  let e : JointPathSpace T ≃ᵐ EuclideanSpace ℝ (Fin T ⊕ Fin T) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  let N1 := multivariateGaussian gStar.1 gStar.2.1
  let N2 := multivariateGaussian mγ Sγ
  have hm1 : πStar.map e = N1 := by
    dsimp only [πStar]; rw [oddSinkhornMeasure_def, jointGaussianMeasure_def]
    change ((multivariateGaussian gStar.1 gStar.2.1).map e.symm).map e = _
    rw [Measure.map_map e.measurable e.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  have hm2 : γ.map e = N2 := by
    dsimp only [γ]; rw [jointGaussianMeasure_def]
    change ((multivariateGaussian mγ Sγ).map e.symm).map e = _
    rw [Measure.map_map e.measurable e.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  have hac_N : N1 ≪ N2 :=
    multivariateGaussian_absolutelyContinuous_multivariateGaussian gStar.1 mγ gStar.2.2 hSγ
  have hac_star_γ : πStar ≪ γ :=
    jointGaussianMeasure_absolutelyContinuous gStar.1 mγ gStar.2.2 hSγ
  have hrn_map : πStar.rnDeriv γ =ᵐ[πStar] fun z ↦ N1.rnDeriv N2 (e z) := by
    have hwd : γ.withDensity (fun z ↦ N1.rnDeriv N2 (e z)) = πStar := by
      have h1 : (γ.withDensity (fun z ↦ N1.rnDeriv N2 (e z))).map e = πStar.map e := by
        rw [MeasurableEquiv.map_withDensity, hm2, hm1]
        let _ : N1.HaveLebesgueDecomposition N2 :=
          Measure.haveLebesgueDecomposition_of_finiteMeasure
        simp only [MeasurableEquiv.apply_symm_apply]
        exact Measure.withDensity_rnDeriv_eq N1 N2 hac_N
      have h2 := congrArg (Measure.map e.symm) h1
      simpa only [Measure.map_map e.symm.measurable e.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id] using h2
    refine hac_star_γ.ae_le ?_
    rw [← hwd]
    exact Measure.rnDeriv_withDensity γ (Measure.measurable_rnDeriv N1 N2 |>.comp e.measurable)
  have hac_v1 := multivariateGaussian_absolutelyContinuous_volume gStar.1 gStar.2.2
  have hac_v2 := multivariateGaussian_absolutelyContinuous_volume mγ hSγ
  have hac_v2' := volume_absolutelyContinuous_multivariateGaussian mγ hSγ
  have hrn_N : N1.rnDeriv N2 =ᵐ[N1] fun x ↦
      ENNReal.ofReal (multivariateGaussianPDFReal gStar.1 gStar.2.1 x) /
        ENNReal.ofReal (multivariateGaussianPDFReal mγ Sγ x) := by
    filter_upwards [hac_v1.ae_le (hac_v2'.ae_le (Measure.rnDeriv_eq_div hac_v1 hac_v2)),
      hac_v1.ae_le (rnDeriv_multivariateGaussian gStar.2.2 gStar.1),
      hac_v1.ae_le (rnDeriv_multivariateGaussian hSγ mγ)] with x hdiv h1 h2
    rw [hdiv, h1, h2,
      ← ENNReal.ofReal_toReal (multivariateGaussianPDF_lt_top gStar.1 gStar.2.1 x).ne,
      ← ENNReal.ofReal_toReal (multivariateGaussianPDF_lt_top mγ Sγ x).ne,
      toReal_multivariateGaussianPDF, toReal_multivariateGaussianPDF]
  have hae_e : (fun z ↦ N1.rnDeriv N2 (e z)) =ᵐ[πStar] fun z ↦
      ENNReal.ofReal (multivariateGaussianPDFReal gStar.1 gStar.2.1 (e z)) /
        ENNReal.ofReal (multivariateGaussianPDFReal mγ Sγ (e z)) := by
    have hrn_N' : N1.rnDeriv N2 =ᵐ[πStar.map e] fun x ↦
        ENNReal.ofReal (multivariateGaussianPDFReal gStar.1 gStar.2.1 x) /
          ENNReal.ofReal (multivariateGaussianPDFReal mγ Sγ x) := hm1 ▸ hrn_N
    exact ae_of_ae_map e.measurable.aemeasurable hrn_N'
  filter_upwards [hrn_map, hae_e] with z hz1 hz2
  have hp1 := multivariateGaussianPDFReal_pos gStar.2.2.det_pos gStar.1 (e z)
  have hp2 := multivariateGaussianPDFReal_pos hSγ.det_pos mγ (e z)
  rw [llr, hz1, hz2, ENNReal.toReal_div, ENNReal.toReal_ofReal hp1.le,
    ENNReal.toReal_ofReal hp2.le, Real.log_div hp1.ne' hp2.ne']
  have hpr1 := multivariateGaussianPDFReal_eq_prod_temporalJoint gStar.1 gStar.2.2 (e z)
  have hpr2 := multivariateGaussianPDFReal_eq_prod_temporalJoint mγ hSγ (e z)
  have htp_g := temporalJointOfGaussian_gaussianOfTemporalJoint pStar
  have he_z : EuclideanSpace.sumEquivProd (e z) = z := by ext i <;> rfl
  simp only [he_z] at hpr1 hpr2
  have hposU : ∀ (q : TemporalJointGaussian T) (t : Fin T),
      0 < gaussianPDFReal
        ((∑ i : Fin t.val, q.gainUU t i * z.1 (Fin.castLE t.isLt.le i)) +
          (∑ j : Fin t.val, q.gainUY t j * z.2 (Fin.castLE t.isLt.le j)) + q.offsetU t)
        ⟨q.varU t, (q.varU_pos t).le⟩ (z.1 t) :=
    fun q t ↦ gaussianPDFReal_pos _ _ _ (fun h ↦ (q.varU_pos t).ne' (congrArg Subtype.val h))
  have hposY : ∀ (q : TemporalJointGaussian T) (t : Fin T),
      0 < gaussianPDFReal
        ((∑ i : Fin (t.val + 1), q.gainYU t i * z.1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
          (∑ j : Fin t.val, q.gainYY t j * z.2 (Fin.castLE t.isLt.le j)) + q.offsetY t)
        ⟨q.varY t, (q.varY_pos t).le⟩ (z.2 t) :=
    fun q t ↦ gaussianPDFReal_pos _ _ _ (fun h ↦ (q.varY_pos t).ne' (congrArg Subtype.val h))
  rw [hpr1, hpr2, htp_g,
    Real.log_prod (fun t _ ↦ (mul_pos (hposU pStar t) (hposY pStar t)).ne'),
    Real.log_prod (fun t _ ↦ (mul_pos (hposU pγ t) (hposY pγ t)).ne'),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.log_mul (hposU pStar t).ne' (hposY pStar t).ne',
    Real.log_mul (hposU pγ t).ne' (hposY pγ t).ne']
  simp only [stepLogRatioU_def, stepLogRatioY_def, stepUPDF_def, stepYPDF_def, pγ]
  rw [Real.log_div (hposU pStar t).ne' (hposU pγ t).ne',
    Real.log_div (hposY pStar t).ne' (hposY pγ t).ne']
  ring

private lemma oddSinkhorn_integral_llr_eq {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) {P : Measure (JointPathSpace T)}
    (hP : P ∈ causalLeftCouplings (multivariateGaussian mμ Sμ)) (hP_mem : MemLp id 2 P)
    (hac : P ≪ oddSinkhornMeasure mμ hSμ mγ hSγ) :
    Integrable (llr (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ)) P ∧
      (∫ z, llr (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ) z ∂P) =
        oddBellmanVal mμ hSμ mγ hSγ 0 (Nat.zero_le T) 0 := by
  have _ := hP.1.1
  let pStar := oddSinkhornParams mμ hSμ mγ hSγ
  let pγ := temporalJointOfGaussian mγ hSγ
  have hae := hac.ae_le (oddSinkhorn_llr_ae_eq mμ hSμ mγ hSγ)
  have hint_step : ∀ t : Fin T,
      Integrable (fun z ↦ stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z) P := by
    intro t; obtain ⟨Ct, hCt⟩ := stepLogRatio_bound pStar pγ t
    exact integrable_poly_two_of_memLp_two hP_mem
      ((measurable_stepLogRatioU pStar pγ t).add
        (measurable_stepLogRatioY pStar pγ t)).aestronglyMeasurable Ct hCt
  have hint_sum_and_eq : ∀ s : Finset (Fin T),
      Integrable (fun z ↦ ∑ t ∈ s, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z)) P ∧
      (∫ z, ∑ t ∈ s, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z) ∂P) =
        ∑ t ∈ s, ∫ z, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z) ∂P := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_step a).add ih.1, (integral_add (hint_step a) ih.1).trans (by rw [ih.2])⟩
  have hint_V : ∀ (k : ℕ) (hk : k ≤ T), Integrable (oddBellmanVal mμ hSμ mγ hSγ k hk) P := by
    intro k hk; obtain ⟨Ck, hCk⟩ := oddBellmanVal_bound mμ hSμ mγ hSγ k hk
    exact integrable_poly_two_of_memLp_two hP_mem
      (measurable_oddBellmanVal mμ hSμ mγ hSγ k hk).aestronglyMeasurable Ck hCk
  refine ⟨(hint_sum_and_eq Finset.univ).1.congr (Filter.EventuallyEq.symm hae), ?_⟩
  rw [integral_congr_ae hae, (hint_sum_and_eq Finset.univ).2]
  have hstep_diff : ∀ t : Fin T,
      (∫ z, (stepLogRatioU pStar pγ t z + stepLogRatioY pStar pγ t z) ∂P) =
        (∫ z, oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z ∂P) -
          ∫ z, oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z ∂P := by
    intro t
    have hmart := oddBellmanVal_step_and_martingale mμ hSμ mγ hSγ t hP hP_mem
    dsimp only at hmart
    rw [integral_add (hint_step t) (hint_V (t.val + 1) t.isLt)] at hmart
    linarith
  simp_rw [hstep_diff]
  let f : ℕ → ℝ := fun k ↦ if hk : k ≤ T then ∫ z, oddBellmanVal mμ hSμ mγ hSγ k hk z ∂P else 0
  have hsum_f : (∑ t : Fin T, ((∫ z, oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z ∂P) -
      ∫ z, oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z ∂P)) =
      ∑ k ∈ Finset.range T, (f k - f (k + 1)) := by
    have hterm : ∀ t : Fin T,
        ((∫ z, oddBellmanVal mμ hSμ mγ hSγ t.val t.isLt.le z ∂P) -
          ∫ z, oddBellmanVal mμ hSμ mγ hSγ (t.val + 1) t.isLt z ∂P) = f t.val - f (t.val + 1) := by
      intro t; dsimp only [f]; split_ifs <;> first | rfl | omega
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ f k - f (k + 1)) T
  rw [hsum_f, Finset.sum_range_sub' f T]
  dsimp only [f]; split_ifs <;> try omega
  simp_rw [oddBellmanVal_zero_const mμ hSμ mγ hSγ, oddBellmanVal_top mμ hSμ mγ hSγ]
  simp

/-- **Theorem 1 (`theorem: primal odd`) — Pythagorean identity**: for any causal coupling
$\pi' \in \Pi_c(\mu, *)$ with $\mu = \mathcal{N}(m^\mu, \Sigma^\mu)$ and
$\gamma = \mathcal{N}(m^\gamma, \Sigma^\gamma)$,
$D_{\mathrm{KL}}(\pi', \gamma) = D_{\mathrm{KL}}(\pi', \pi^*) + D_{\mathrm{KL}}(\pi^*, \gamma)$
where $\pi^* = \mathrm{oddSinkhornMeasure}$. -/
theorem primal_odd_iteration_pythagorean {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) {π' : Measure (JointPathSpace T)}
    (hπ' : π' ∈ causalLeftCouplings (multivariateGaussian mμ Sμ)) :
    klDiv π' (jointGaussianMeasure mγ Sγ) =
      klDiv π' (oddSinkhornMeasure mμ hSμ mγ hSγ) +
        klDiv (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ) := by
  have _ := hπ'.1.1
  let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
  let πStar := oddSinkhornMeasure mμ hSμ mγ hSγ
  let γ := jointGaussianMeasure mγ Sγ
  have hac_star_γ : πStar ≪ γ :=
    jointGaussianMeasure_absolutelyContinuous gStar.1 mγ gStar.2.2 hSγ
  have hac_γ_star : γ ≪ πStar :=
    jointGaussianMeasure_absolutelyContinuous mγ gStar.1 hSγ gStar.2.2
  by_cases hac : π' ≪ πStar
  · by_cases hmem : MemLp id 2 π'
    · have hmem_star : MemLp id 2 πStar :=
        memLp_two_of_klDiv_jointGaussian_ne_top
          (oddSinkhornMeasure_klDiv_ne_top mμ hSμ mγ hSγ)
      have hstar_feas := oddSinkhornMeasure_mem_causalLeftCouplings mμ hSμ mγ hSγ
      obtain ⟨hint_llr, hint_π'⟩ :=
        oddSinkhorn_integral_llr_eq mμ hSμ mγ hSγ hπ' hmem hac
      obtain ⟨hint_llr_star, hint_star⟩ :=
        oddSinkhorn_integral_llr_eq mμ hSμ mγ hSγ hstar_feas hmem_star
          Measure.AbsolutelyContinuous.rfl
      exact TauCeti.klDiv_eq_klDiv_add_klDiv hac hac_star_γ hint_llr hint_llr_star
        (hint_π'.trans hint_star.symm)
    · have h1 : klDiv π' γ = ∞ := by
        by_contra hfin; exact hmem (memLp_two_of_klDiv_jointGaussian_ne_top hfin)
      have h2 : klDiv π' πStar = ∞ := by
        by_contra hfin; exact hmem (memLp_two_of_klDiv_jointGaussian_ne_top hfin)
      rw [h1, h2, top_add]
  · have hnot_γ : ¬ π' ≪ γ := fun h ↦ hac (h.trans hac_γ_star)
    rw [klDiv_of_not_ac hnot_γ, klDiv_of_not_ac hac, top_add]

/-- **Theorem 1 (`theorem: primal odd`) — Optimality**: `oddSinkhornMeasure` minimizes relative
entropy against `jointGaussianMeasure mγ Sγ` over all causal couplings in $\Pi_c(\mu, *)$. -/
theorem primal_odd_iteration_le {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) {π' : Measure (JointPathSpace T)}
    (hπ' : π' ∈ causalLeftCouplings (multivariateGaussian mμ Sμ)) :
    klDiv (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ) ≤
      klDiv π' (jointGaussianMeasure mγ Sγ) := by
  rw [primal_odd_iteration_pythagorean mμ hSμ mγ hSγ hπ']
  exact le_add_self

/-- **Theorem 1 (`theorem: primal odd`) — Attainment characterization**: a causal coupling
$\pi' \in \Pi_c(\mu, *)$ achieves the minimum relative entropy against `jointGaussianMeasure mγ Sγ`
iff $\pi' = \mathrm{oddSinkhornMeasure}$. -/
theorem primal_odd_iteration_eq_iff {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) {π' : Measure (JointPathSpace T)}
    (hπ' : π' ∈ causalLeftCouplings (multivariateGaussian mμ Sμ)) :
    klDiv π' (jointGaussianMeasure mγ Sγ) =
        klDiv (oddSinkhornMeasure mμ hSμ mγ hSγ) (jointGaussianMeasure mγ Sγ) ↔
      π' = oddSinkhornMeasure mμ hSμ mγ hSγ := by
  have _ := hπ'.1.1
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [primal_odd_iteration_pythagorean mμ hSμ mγ hSγ hπ'] at heq
  have hzero : klDiv π' (oddSinkhornMeasure mμ hSμ mγ hSγ) = 0 := by
    have hfin := oddSinkhornMeasure_klDiv_ne_top mμ hSμ mγ hSγ
    exact (ENNReal.add_left_inj hfin).mp (heq.trans (zero_add _).symm)
  exact (klDiv_eq_zero_iff).mp hzero

/-- **Theorem 1 (`theorem: primal odd`) — Unique optimality**: `oddSinkhornMeasure` is the unique
causal coupling in $\Pi_c(\mu, *)$ minimizing relative entropy against
`jointGaussianMeasure mγ Sγ`. -/
theorem primal_odd_iteration_unique {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    ∃! πStar : Measure (JointPathSpace T),
      πStar ∈ causalLeftCouplings (multivariateGaussian mμ Sμ) ∧
        ∀ π' ∈ causalLeftCouplings (multivariateGaussian mμ Sμ),
          klDiv πStar (jointGaussianMeasure mγ Sγ) ≤
            klDiv π' (jointGaussianMeasure mγ Sγ) := by
  refine ⟨oddSinkhornMeasure mμ hSμ mγ hSγ,
    ⟨oddSinkhornMeasure_mem_causalLeftCouplings mμ hSμ mγ hSγ,
      fun π' hπ' ↦ primal_odd_iteration_le mμ hSμ mγ hSγ hπ'⟩, ?_⟩
  rintro π' ⟨hπ', hmin⟩
  have hle₁ := hmin (oddSinkhornMeasure mμ hSμ mγ hSγ)
    (oddSinkhornMeasure_mem_causalLeftCouplings mμ hSμ mγ hSγ)
  have hle₂ := primal_odd_iteration_le mμ hSμ mγ hSγ hπ'
  exact (primal_odd_iteration_eq_iff mμ hSμ mγ hSγ hπ').mp (le_antisymm hle₁ hle₂)

/-! ### 4. Alternating Sinkhorn iteration sequence (`eqn: odd sinkhorn`–`eqn: even sinkhorn`) -/

section SinkhornSequence

/-- Joint Gaussian mean and positive-definite covariance parameters at step `n` of the
alternating causal Sinkhorn algorithm, initialized at `(mγ, Sγ)` for `n = 0` and alternating odd
projections onto $\Pi_c(\mu, *)$ (`n = 2k + 1`) and even projections onto $\Pi(*, \nu)$
(`n = 2k + 2`). -/
noncomputable def sinkhornIterateParams {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    ℕ → EuclideanSpace ℝ (Fin T ⊕ Fin T) ×
      {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ // S.PosDef}
  | 0 => (mγ, ⟨Sγ, hSγ⟩)
  | n + 1 =>
    let cur := sinkhornIterateParams mμ hSμ mν hSν mγ hSγ n
    if Even n then
      gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ cur.1 cur.2.2)
    else
      gaussianOfJointUGivenY (evenSinkhornParams mν hSν cur.1 cur.2.2)

/-- Joint Gaussian probability measure at step `n` of the alternating causal Sinkhorn algorithm. -/
noncomputable def sinkhornIterate {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (n : ℕ) : Measure (JointPathSpace T) :=
  let p := sinkhornIterateParams mμ hSμ mν hSν mγ hSγ n
  jointGaussianMeasure p.1 p.2.1

/-- Every iterate of `sinkhornIterate` is a Borel probability measure. -/
instance instIsProbabilityMeasureSinkhornIterate {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (n : ℕ) :
    IsProbabilityMeasure (sinkhornIterate mμ hSμ mν hSν mγ hSγ n) := by
  dsimp only [sinkhornIterate]; infer_instance

private lemma sinkhornIterate_two_mul_add_one {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) :
    let cur := sinkhornIterateParams mμ hSμ mν hSν mγ hSγ (2 * k)
    sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 1) =
      oddSinkhornMeasure mμ hSμ cur.1 cur.2.2 := by
  have hev : Even (2 * k) := ⟨k, two_mul k⟩
  simp [sinkhornIterate, sinkhornIterateParams, oddSinkhornMeasure_def, hev]

private lemma sinkhornIterate_two_mul_add_two {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) :
    let cur := sinkhornIterateParams mμ hSμ mν hSν mγ hSγ (2 * k + 1)
    sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 2) =
      evenSinkhornMeasure mν hSν cur.1 cur.2.2 := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  simp [sinkhornIterate, sinkhornIterateParams, evenSinkhornMeasure_def, hodd]

/-- **Odd-step feasibility invariant**: every odd iterate `2 * k + 1` belongs to
$\Pi_c(\mu, *)$. -/
theorem sinkhornIterate_odd_mem_causalLeftCouplings {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) :
    sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 1) ∈
      causalLeftCouplings (multivariateGaussian mμ Sμ) := by
  rw [sinkhornIterate_two_mul_add_one]
  exact oddSinkhornMeasure_mem_causalLeftCouplings mμ hSμ _ _

/-- **Even-step marginal invariant**: every positive even iterate `2 * k + 2` belongs to
$\Pi(*, \nu)$. -/
theorem sinkhornIterate_even_mem_rightCouplings {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) :
    sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 2) ∈
      rightCouplings (multivariateGaussian mν Sν) := by
  rw [sinkhornIterate_two_mul_add_two]
  exact ⟨inferInstance, primal_even_iteration_snd mν hSν _ _⟩

/-- **Odd-to-even relative entropy decrease**: at every odd step `n = 2 * k + 3 ≥ 3`,
$D_{\mathrm{KL}}(\pi_{n+1}, \pi_n) \le D_{\mathrm{KL}}(\pi_{n-1}, \pi_n)$. -/
theorem sinkhornIterate_step_klDiv_odd_le {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) :
    klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 4))
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 3)) ≤
      klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 2))
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 3)) := by
  have h4 : sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 4) =
      evenSinkhornMeasure mν hSν
        (sinkhornIterateParams mμ hSμ mν hSν mγ hSγ (2 * k + 3)).1
        (sinkhornIterateParams mμ hSμ mν hSν mγ hSγ (2 * k + 3)).2.2 := by
    simpa [Nat.mul_add] using sinkhornIterate_two_mul_add_two mμ hSμ mν hSν mγ hSγ (k + 1)
  have hprev := sinkhornIterate_even_mem_rightCouplings mμ hSμ mν hSν mγ hSγ k
  rw [h4]
  exact primal_even_iteration_le mν hSν _ _ _ hprev.2

/-- **Even-to-odd relative entropy decrease**: at every positive even step `n = 2 * k + 2 ≥ 2`,
$D_{\mathrm{KL}}(\pi_{n+1}, \pi_n) \le D_{\mathrm{KL}}(\pi_{n-1}, \pi_n)$. -/
theorem sinkhornIterate_step_klDiv_even_le {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (k : ℕ) :
    klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 3))
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 2)) ≤
      klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 1))
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 2)) := by
  have h3 : sinkhornIterate mμ hSμ mν hSν mγ hSγ (2 * k + 3) =
      oddSinkhornMeasure mμ hSμ
        (sinkhornIterateParams mμ hSμ mν hSν mγ hSγ (2 * k + 2)).1
        (sinkhornIterateParams mμ hSμ mν hSν mγ hSγ (2 * k + 2)).2.2 := by
    simpa [Nat.mul_add] using sinkhornIterate_two_mul_add_one mμ hSμ mν hSν mγ hSγ (k + 1)
  have hprev := sinkhornIterate_odd_mem_causalLeftCouplings mμ hSμ mν hSν mγ hSγ k
  rw [h3]
  exact primal_odd_iteration_le mμ hSμ _ _ hprev

/-- **One-step relative entropy monotonicity along the Sinkhorn sequence**: for every step
`n ≥ 2`, $D_{\mathrm{KL}}(\pi_{n+1}, \pi_n) \le D_{\mathrm{KL}}(\pi_{n-1}, \pi_n)$. -/
theorem sinkhornIterate_klDiv_antitone {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) {n : ℕ} (hn : 2 ≤ n) :
    klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ (n + 1))
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ n) ≤
      klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ (n - 1))
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ n) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hn_eq : n = 2 * k' + 2 := by omega
    subst hn_eq
    exact sinkhornIterate_step_klDiv_even_le mμ hSμ mν hSν mγ hSγ k'
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hn_eq : n = 2 * k' + 3 := by omega
    subst hn_eq
    exact sinkhornIterate_step_klDiv_odd_le mμ hSμ mν hSν mγ hSγ k'

end SinkhornSequence

end Papers.arxiv_2604_01406
