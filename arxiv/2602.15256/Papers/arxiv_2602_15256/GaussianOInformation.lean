module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe S. Abril-Bermúdez, David N. Fisher,
   Jean-Baptiste Gramain, Francisco J. Pérez-Reche, "Environment-Driven Emergence of
   Higher-Order Collective Behavior", arXiv:2602.15256 (v1), https://arxiv.org/abs/2602.15256v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15256.Defs
public import TauCeti.Probability.Distributions.Gaussian.Affine
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# O-Information of Three Gaussian Random Variables and Correlation-Space Phase Diagram

Formalization of Appendix A and the correlation-space phase diagram of
Felipe S. Abril-Bermúdez, David N. Fisher, Jean-Baptiste Gramain, and Francisco J. Pérez-Reche,
*Environment-Driven Emergence of Higher-Order Collective Behavior* (`arXiv:2602.15256v1`,
`main.tex` Eqs. (6)–(7), `SM` Appendix A Eqs. (A1)–(A8)), proved under standard Lean axioms.

## Main results

* `oInformation_eq_tc_sub_dtc`, `oInformation_one_eq_zero`, `oInformation_two_eq_zero`,
  `oInformation_three_eq`: `N`-variable O-information identities (`SM` Eqs. (A1), (A4)).
* `shannonEntropyBits_multivariateGaussianPDFReal`, `measurePreserving_eval_multivariateGaussian3`,
  `map_pairIdx3_multivariateGaussian`, `oInformation_multivariateGaussian3_eq_gaussianOInfoCov`,
  `gaussianOInfoCov_eq_gaussianOInfoCorr`: Gaussian entropy in bits, 1D/2D marginals, and
  covariance/correlation O-information (`SM` Eqs. (A2)–(A6)).
* `corrMatrix_posDef_iff`, `cov_posDef_iff_corrPosDefFunctional`: Sylvester criterion (`SM` (A8)).
* `corrPosDefFunctional_sub_denom_eq_zeroOInfoFunctional`, `gaussianOInfoCorr_pos_iff`,
  `gaussianOInfoCorr_eq_zero_iff`, `gaussianOInfoCorr_neg_iff`: sign equivalence (`SM` (A7)).
* `corrPosDefFunctional_perm_signFlip`, `zeroOInfoFunctional_perm_signFlip`,
  `gaussianOInfoCorr_perm_signFlip`: `S₃ × V₄` symmetry invariance (`SM` Appendix A p. 2).
* `zeroOInfoFunctional_neg_of_prod_neg`, `prod_pos_of_zeroOInfoFunctional_pos`,
  `exists_pos_pos_pos_redundant`–`exists_neg_neg_neg_synergistic`: Harary structural balance and
  correlation-space realizability (`main.tex` p. 3).

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2602_15256

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal RealInnerProductSpace

/-! ### `N`-Variable O-Information Identities (`SM` Eqs. (A1), (A4)) -/

/-- Decomposition `Ω(z) = TC(z) - DTC(z)` (`SM` Eq. (A1)). -/
theorem oInformation_eq_tc_sub_dtc {N : ℕ} (hJoint : ℝ) (hMarg hLeaveOneOut : Fin N → ℝ) :
    oInformation hJoint hMarg hLeaveOneOut =
      totalCorrelation hJoint hMarg - dualTotalCorrelation hJoint hLeaveOneOut := by
  rw [oInformation_def, totalCorrelation_def, dualTotalCorrelation_def, Finset.sum_sub_distrib]
  ring

/-- Vanishing of O-information for `N = 1` variable (`SM` Appendix A, p. 1). -/
theorem oInformation_one_eq_zero (hMarg hLeaveOneOut : Fin 1 → ℝ) (h0 : hLeaveOneOut 0 = 0) :
    oInformation (hMarg 0) hMarg hLeaveOneOut = 0 := by
  rw [oInformation_def, Fin.sum_univ_one, h0]; norm_num

/-- Vanishing of O-information for `N = 2` variables (`SM` Appendix A, p. 1). -/
theorem oInformation_two_eq_zero (hJoint : ℝ) (hMarg hLeaveOneOut : Fin 2 → ℝ)
    (h0 : hLeaveOneOut 0 = hMarg 1) (h1 : hLeaveOneOut 1 = hMarg 0) :
    oInformation hJoint hMarg hLeaveOneOut = 0 := by
  rw [oInformation_def, Fin.sum_univ_two, h0, h1]; norm_num

/-- Three-variable O-information expansion (`SM` Eq. (A4)). -/
theorem oInformation_three_eq (hJoint : ℝ) (hMarg hLeaveOneOut : Fin 3 → ℝ) :
    oInformation hJoint hMarg hLeaveOneOut =
      hJoint + hMarg 0 + hMarg 1 + hMarg 2 - hLeaveOneOut 0 - hLeaveOneOut 1 - hLeaveOneOut 2 := by
  rw [oInformation_def, Fin.sum_univ_three]; norm_num; ring

/-! ### Multivariate Gaussian Entropy in Bits and Marginal Laws (`SM` Eqs. (A2)–(A6)) -/

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum_eq, Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- Differential Shannon entropy (in nats) of a nondegenerate `n`-variate Gaussian density. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal m S) =
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + (1 / 2 : ℝ) * Real.log S.det := by
  set f := TauCeti.Probability.multivariateGaussianPDFReal m S
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian m S
  have hdet : 0 < S.det := hS.det_pos
  have hμ_eq : μ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have hmeas_pdf : Measurable (TauCeti.Probability.multivariateGaussianPDF m S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF m S
  have hlt_top : ∀ᵐ x ∂volume, TauCeti.Probability.multivariateGaussianPDF m S x < ⊤ :=
    Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top m S)
  have hf_int : Integrable f volume := by
    have h1 : Integrable (fun _ ↦ (1 : ℝ)) μ := integrable_const 1
    rw [hμ_eq, integrable_withDensity_iff_integrable_smul' hmeas_pdf hlt_top] at h1
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by
      simp [f, TauCeti.Probability.toReal_multivariateGaussianPDF])
  have hf_mass : ∫ x, f x = 1 := by
    have h1 : ∫ x, (1 : ℝ) ∂μ = 1 := by simp
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt_top] at h1
    simpa [f, TauCeti.Probability.toReal_multivariateGaussianPDF] using h1
  have hid_mem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 μ :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hcov_pair (i j : Fin n) : Integrable (fun x ↦ (x i - m i) * (x j - m j)) μ ∧
      ∫ x, (x i - m i) * (x j - m j) ∂μ = S i j := by
    have hmem_coord (k : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2 μ :=
      hid_mem.of_le_mul (c := 1)
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k)
    refine ⟨((hmem_coord i).sub (memLp_const (m i))).integrable_mul
      ((hmem_coord j).sub (memLp_const (m j))), ?_⟩
    have hcov := covariance_eval_multivariateGaussian (μ := m) hS.posSemidef i j
    dsimp only [covariance] at hcov
    rwa [TauCeti.Probability.integral_eval_multivariateGaussian m S i,
      TauCeti.Probability.integral_eval_multivariateGaussian m S j] at hcov
  have hquad_expand (x : EuclideanSpace ℝ (Fin n)) : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ =
      ∑ i : Fin n, ∑ j : Fin n, S⁻¹ i j * ((x i - m i) * (x j - m j)) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_int_μ : Integrable (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) μ ∧
      ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂μ = (n : ℝ) := by
    simp_rw [hquad_expand]
    have hrow_step (i : Fin n) := integrable_and_integral_finset_sum Finset.univ
      (fun (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) ↦ S⁻¹ i j * ((x i - m i) * (x j - m j)))
      (fun j _ ↦ (hcov_pair i j).1.const_mul _)
    have houter := integrable_and_integral_finset_sum Finset.univ
      (fun (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) ↦
        ∑ j : Fin n, S⁻¹ i j * ((x i - m i) * (x j - m j))) (fun i _ ↦ (hrow_step i).1)
    refine ⟨houter.1, ?_⟩; rw [houter.2]
    have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
    have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet.ne')
    have hrow (i : Fin n) : ∫ x, ∑ j : Fin n, S⁻¹ i j * ((x i - m i) * (x j - m j)) ∂μ = 1 := by
      rw [(hrow_step i).2]
      have hterm (j : Fin n) : ∫ x, S⁻¹ i j * ((x i - m i) * (x j - m j)) ∂μ = S⁻¹ i j * S j i := by
        rw [integral_const_mul, (hcov_pair i j).2, hsymm.apply]
      simp_rw [hterm]
      have hdot : ∑ j : Fin n, S⁻¹ i j * S j i = (S⁻¹ * S) i i := by simp [Matrix.mul_apply]
      rw [hdot, hinv_mul, Matrix.one_apply_eq]
    simp [hrow]
  have hquad_int_vol : ∫ x, f x * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = (n : ℝ) := by
    have h := hquad_int_μ.2
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt_top] at h
    simpa [f, TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] using h
  have hlog_eq (x : EuclideanSpace ℝ (Fin n)) : f x * Real.log (f x) =
      ((-(n : ℝ) / 2) * Real.log (2 * Real.pi) + (-(1 : ℝ) / 2) * Real.log S.det) * f x -
        (1 / 2 : ℝ) * (f x * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
    have hdef : f x = (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
      simp [f, TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [hdef, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow hdet, Real.log_exp, ← hdef]; ring
  have hquad_vol_integrable :
      Integrable (fun x ↦ f x * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) volume := by
    have h := hquad_int_μ.1
    rw [hμ_eq, integrable_withDensity_iff_integrable_smul' hmeas_pdf hlt_top] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      simp [f, TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul])
  rw [InformationTheory.shannonDiffEntropy_def]; simp_rw [hlog_eq]
  rw [integral_sub (hf_int.const_mul _) (hquad_vol_integrable.const_mul _), integral_const_mul,
    integral_const_mul, hf_mass, hquad_int_vol,
    show 2 * Real.pi * Real.exp 1 = (2 * Real.pi) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring

/-- Differential Shannon entropy (in bits) of a nondegenerate `n`-variate Gaussian (`SM` (A3)). -/
theorem shannonEntropyBits_multivariateGaussianPDFReal {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    shannonEntropyBits (TauCeti.Probability.multivariateGaussianPDFReal m S) =
      (n : ℝ) / 2 * Real.logb 2 (2 * Real.pi * Real.exp 1) + (1 / 2 : ℝ) * Real.logb 2 S.det := by
  rw [shannonEntropyBits_def, shannonDiffEntropy_multivariateGaussianPDFReal m hS, Real.logb,
    Real.logb]; ring

/-- Differential Shannon entropy (in bits) of a 1D Gaussian `gaussianPDFReal μ v.toNNReal`. -/
theorem shannonEntropyBits_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    shannonEntropyBits (gaussianPDFReal μ v.toNNReal) =
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1) + (1 / 2 : ℝ) * Real.logb 2 v := by
  have hpdf : gaussianPDFReal μ v.toNNReal =
      fun t : ℝ ↦ InformationTheory.isotropicGaussianPDF v (t - μ) := by
    ext t
    rw [gaussianPDFReal_def, Real.coe_toNNReal v hv.le,
      InformationTheory.isotropicGaussianPDF_apply hv]
    simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 1; norm_num
  rw [shannonEntropyBits_def, InformationTheory.shannonDiffEntropy_def, hpdf,
    integral_sub_right_eq_self (fun t ↦ InformationTheory.isotropicGaussianPDF v t *
      Real.log (InformationTheory.isotropicGaussianPDF v t)) μ,
    ← InformationTheory.shannonDiffEntropy_def,
    InformationTheory.shannonDiffEntropy_isotropicGaussianPDF hv,
    Module.finrank_self, Nat.cast_one, Real.log_mul (by positivity) hv.ne', Real.logb, Real.logb]
  ring

/-- One-dimensional marginal law of a nondegenerate 3-variable Gaussian (`SM` Appendix A, p. 1). -/
theorem measurePreserving_eval_multivariateGaussian3 (M : EuclideanSpace ℝ (Fin 3))
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef) (k : Fin 3) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k)
      (multivariateGaussian M C) (gaussianReal (M k) (C k k).toNNReal) :=
  ProbabilityTheory.measurePreserving_eval_multivariateGaussian hC.posSemidef

/-- Subset marginal law via `EuclideanSpace.restrict₂` (`SM` Appendix A, p. 1). -/
theorem measurePreserving_restrict₂_multivariateGaussian3 {I J : Finset (Fin 3)}
    (M : EuclideanSpace ℝ I) {C : Matrix I I ℝ} (hC : C.PosDef) (hJI : J ⊆ I) :
    MeasurePreserving (EuclideanSpace.restrict₂ hJI) (multivariateGaussian M C)
      (multivariateGaussian (M.restrict₂ hJI)
        (C.submatrix (fun i : J ↦ ⟨i.1, hJI i.2⟩) (fun i : J ↦ ⟨i.1, hJI i.2⟩))) :=
  ProbabilityTheory.measurePreserving_restrict₂_multivariateGaussian hC.posSemidef hJI

/-- Pairwise index map selecting the two coordinates complementary to `k ∈ Fin 3` (`SM` p. 1). -/
def pairIdx3 (k : Fin 3) : Fin 2 → Fin 3 :=
  match k with | 0 => ![1, 2] | 1 => ![0, 2] | 2 => ![0, 1]

theorem pairIdx3_def (k : Fin 3) :
    pairIdx3 k = match k with | 0 => ![1, 2] | 1 => ![0, 2] | 2 => ![0, 1] := by
  unfold pairIdx3; rfl

@[simp] theorem pairIdx3_zero : pairIdx3 0 = ![1, 2] := by unfold pairIdx3; rfl
@[simp] theorem pairIdx3_one : pairIdx3 1 = ![0, 2] := by unfold pairIdx3; rfl
@[simp] theorem pairIdx3_two : pairIdx3 2 = ![0, 1] := by unfold pairIdx3; rfl

theorem pairIdx3_injective (k : Fin 3) : Function.Injective (pairIdx3 k) := by
  fin_cases k <;> intro a b hab <;> fin_cases a <;> fin_cases b <;> simp_all

/-- Leave-one-out 2D marginal law of a 3-variable Gaussian (`SM` Appendix A, p. 1). -/
theorem map_pairIdx3_multivariateGaussian (M : EuclideanSpace ℝ (Fin 3))
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef) (k : Fin 3) :
    (multivariateGaussian M C).map
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 fun j : Fin 2 ↦ x (pairIdx3 k j)) =
      multivariateGaussian (WithLp.toLp 2 fun j : Fin 2 ↦ M (pairIdx3 k j))
        (C.submatrix (pairIdx3 k) (pairIdx3 k)) :=
  TauCeti.Probability.map_comp_multivariateGaussian M hC.posSemidef (pairIdx3 k)

private lemma posDef_singleton_cov {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef) (k : Fin 3) :
    (Matrix.of ![![C k k]]).PosDef := by
  have hk : 0 < C k k := hC.diag_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i; fin_cases j; rfl
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hmul : (Matrix.of ![![C k k]] *ᵥ x) 0 = C k k * x 0 := by simp [Matrix.mulVec, dotProduct]
    have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, hmul]; nlinarith

private lemma det_submatrix_pairIdx3 {C : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : C.IsSymm) (k : Fin 3) :
    (C.submatrix (pairIdx3 k) (pairIdx3 k)).det = match k with
      | 0 => C 1 1 * C 2 2 - C 1 2 ^ 2 | 1 => C 0 0 * C 2 2 - C 0 2 ^ 2
      | 2 => C 0 0 * C 1 1 - C 0 1 ^ 2 := by
  fin_cases k
  · rw [Matrix.det_fin_two]; simp [hSymm.apply 1 2]; ring
  · rw [Matrix.det_fin_two]; simp [hSymm.apply 0 2]; ring
  · rw [Matrix.det_fin_two]; simp [hSymm.apply 0 1]; ring

/-- Closed-form O-information of a 3-variable Gaussian in terms of covariance `C` (`SM` (A4)). -/
theorem oInformation_multivariateGaussian3_eq_gaussianOInfoCov (M : EuclideanSpace ℝ (Fin 3))
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef) :
    oInformation (shannonEntropyBits (TauCeti.Probability.multivariateGaussianPDFReal M C))
        (fun k : Fin 3 ↦ shannonEntropyBits
          (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 ![M k])
            (Matrix.of ![![C k k]])))
        (fun k : Fin 3 ↦ shannonEntropyBits
          (TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 fun j : Fin 2 ↦ M (pairIdx3 k j))
            (C.submatrix (pairIdx3 k) (pairIdx3 k)))) =
      gaussianOInfoCov C := by
  have hSymm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  have hsub (k : Fin 3) : (C.submatrix (pairIdx3 k) (pairIdx3 k)).PosDef :=
    hC.submatrix (pairIdx3_injective k)
  have hdet0 : 0 < C 1 1 * C 2 2 - C 1 2 ^ 2 := by
    have h := (hsub 0).det_pos; rwa [det_submatrix_pairIdx3 hSymm 0] at h
  have hdet1 : 0 < C 0 0 * C 2 2 - C 0 2 ^ 2 := by
    have h := (hsub 1).det_pos; rwa [det_submatrix_pairIdx3 hSymm 1] at h
  have hdet2 : 0 < C 0 0 * C 1 1 - C 0 1 ^ 2 := by
    have h := (hsub 2).det_pos; rwa [det_submatrix_pairIdx3 hSymm 2] at h
  have hC0 : 0 < C 0 0 := hC.diag_pos
  have hC1 : 0 < C 1 1 := hC.diag_pos
  have hC2 : 0 < C 2 2 := hC.diag_pos
  have hCdet : 0 < C.det := hC.det_pos
  rw [oInformation_three_eq,
    shannonEntropyBits_multivariateGaussianPDFReal M hC]
  simp_rw [shannonEntropyBits_multivariateGaussianPDFReal _
      (posDef_singleton_cov hC _),
    shannonEntropyBits_multivariateGaussianPDFReal _ (hsub _),
    det_submatrix_pairIdx3 hSymm]
  simp only [Matrix.det_fin_one, Matrix.of_apply, Matrix.cons_val_fin_one,
    Nat.cast_ofNat, Nat.cast_one]
  rw [gaussianOInfoCov_def, Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) hC2.ne', Real.logb_mul (by positivity) hC1.ne',
    Real.logb_mul hCdet.ne' hC0.ne', Real.logb_mul (by positivity) hdet0.ne',
    Real.logb_mul hdet2.ne' hdet1.ne']; ring

private lemma corr_terms_expand {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC0 : 0 < C 0 0) (hC1 : 0 < C 1 1) (hC2 : 0 < C 2 2) :
    (corrCoeff C 0 1) ^ 2 = C 0 1 ^ 2 / (C 0 0 * C 1 1) ∧
      (corrCoeff C 0 2) ^ 2 = C 0 2 ^ 2 / (C 0 0 * C 2 2) ∧
      (corrCoeff C 1 2) ^ 2 = C 1 2 ^ 2 / (C 1 1 * C 2 2) ∧
      2 * corrCoeff C 0 1 * corrCoeff C 0 2 * corrCoeff C 1 2 =
        (2 * C 0 1 * C 0 2 * C 1 2) / (C 0 0 * C 1 1 * C 2 2) := by
  have hs_prod : Real.sqrt (C 0 0 * C 1 1) * Real.sqrt (C 0 0 * C 2 2) *
      Real.sqrt (C 1 1 * C 2 2) = C 0 0 * C 1 1 * C 2 2 := by
    rw [← Real.sqrt_mul (mul_pos hC0 hC1).le, ← Real.sqrt_mul (by positivity),
      show C 0 0 * C 1 1 * (C 0 0 * C 2 2) * (C 1 1 * C 2 2) =
        (C 0 0 * C 1 1 * C 2 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [corrCoeff_apply, corrCoeff_apply, corrCoeff_apply]
  refine ⟨by rw [div_pow, Real.sq_sqrt (mul_pos hC0 hC1).le],
    by rw [div_pow, Real.sq_sqrt (mul_pos hC0 hC2).le],
    by rw [div_pow, Real.sq_sqrt (mul_pos hC1 hC2).le], ?_⟩
  calc 2 * (C 0 1 / Real.sqrt (C 0 0 * C 1 1)) * (C 0 2 / Real.sqrt (C 0 0 * C 2 2)) *
        (C 1 2 / Real.sqrt (C 1 1 * C 2 2))
      = (2 * C 0 1 * C 0 2 * C 1 2) / (Real.sqrt (C 0 0 * C 1 1) *
          Real.sqrt (C 0 0 * C 2 2) * Real.sqrt (C 1 1 * C 2 2)) := by ring
    _ = (2 * C 0 1 * C 0 2 * C 1 2) / (C 0 0 * C 1 1 * C 2 2) := by rw [hs_prod]

/-- Equivalence between covariance and correlation formulas for Gaussian O-information (`SM`
Eqs. (A4)–(A6)). -/
theorem gaussianOInfoCov_eq_gaussianOInfoCorr {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : C.IsSymm) (hC0 : 0 < C 0 0) (hC1 : 0 < C 1 1) (hC2 : 0 < C 2 2) :
    gaussianOInfoCov C =
      gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
  obtain ⟨h01, h02, h12, htriple⟩ := corr_terms_expand hC0 hC1 hC2
  have hdet : C.det = C 0 0 * C 1 1 * C 2 2 + 2 * C 0 1 * C 0 2 * C 1 2 -
      C 2 2 * C 0 1 ^ 2 - C 1 1 * C 0 2 ^ 2 - C 0 0 * C 1 2 ^ 2 := by
    rw [Matrix.det_fin_three, hSymm.apply 0 1, hSymm.apply 0 2, hSymm.apply 1 2]; ring
  rw [gaussianOInfoCov_def, gaussianOInfoCorr_def]; congr 2
  rw [h01, h02, h12, htriple, hdet]; field_simp [hC0.ne', hC1.ne', hC2.ne']

/-- Direct combination of `SM` Eqs. (A4)–(A6) expressing the 3-variable Gaussian O-information
in terms of pairwise correlation coefficients. -/
theorem oInformation_multivariateGaussian3_eq_gaussianOInfoCorr (M : EuclideanSpace ℝ (Fin 3))
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef) :
    oInformation (shannonEntropyBits (TauCeti.Probability.multivariateGaussianPDFReal M C))
        (fun k : Fin 3 ↦ shannonEntropyBits
          (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 ![M k])
            (Matrix.of ![![C k k]])))
        (fun k : Fin 3 ↦ shannonEntropyBits
          (TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 fun j : Fin 2 ↦ M (pairIdx3 k j))
            (C.submatrix (pairIdx3 k) (pairIdx3 k)))) =
      gaussianOInfoCorr (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
  rw [oInformation_multivariateGaussian3_eq_gaussianOInfoCov M hC,
    gaussianOInfoCov_eq_gaussianOInfoCorr
      (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian) hC.diag_pos hC.diag_pos hC.diag_pos]

/-! ### Correlation Matrix Positive Definiteness & Sylvester Criterion (`SM` Eq. (A8)) -/

/-- Symmetry of the `3 × 3` correlation matrix `corrMatrix ρ₁₂ ρ₁₃ ρ₂₃`. -/
theorem corrMatrix_isSymm (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) : (corrMatrix ρ₁₂ ρ₁₃ ρ₂₃).IsSymm := by
  rw [corrMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant identity `det(corrMatrix ρ₁₂ ρ₁₃ ρ₂₃) = g*(ρ₁₂, ρ₁₃, ρ₂₃)` (`SM` Eq. (A8)). -/
theorem corrMatrix_det_eq_corrPosDefFunctional (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    (corrMatrix ρ₁₂ ρ₁₃ ρ₂₃).det = corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  rw [corrMatrix_def, corrPosDefFunctional_def, Matrix.det_fin_three]; simp; ring

/-- Completing-the-square identity `g* = (1 - ρ₁₂²)(1 - ρ₁₃²) - (ρ₂₃ - ρ₁₂ ρ₁₃)²`. -/
theorem corrPosDefFunctional_eq_sub_sq (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ = (1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) - (ρ₂₃ - ρ₁₂ * ρ₁₃) ^ 2 := by
  rw [corrPosDefFunctional_def]; ring

/-- Strict positivity of `1 - ρᵢⱼ²` whenever `(ρ₁₂, ρ₁₃, ρ₂₃) ∈ [-1, 1]³` and `g* > 0`. -/
theorem one_sub_sq_pos_of_corrPosDefFunctional_pos {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    0 < 1 - ρ₁₂ ^ 2 ∧ 0 < 1 - ρ₁₃ ^ 2 ∧ 0 < 1 - ρ₂₃ ^ 2 := by
  have h12_le : ρ₁₂ ^ 2 ≤ 1 := by nlinarith [h12.1, h12.2]
  have h13_le : ρ₁₃ ^ 2 ≤ 1 := by nlinarith [h13.1, h13.2]
  have h23_le : ρ₂₃ ^ 2 ≤ 1 := by nlinarith [h23.1, h23.2]
  have hp12 : 0 < 1 - ρ₁₂ ^ 2 := by
    by_contra hle; push Not at hle
    have hmul := mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr h13_le)
    rw [corrPosDefFunctional_eq_sub_sq] at hg; nlinarith [sq_nonneg (ρ₂₃ - ρ₁₂ * ρ₁₃)]
  have hp13 : 0 < 1 - ρ₁₃ ^ 2 := by
    by_contra hle; push Not at hle
    have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h12_le) hle
    rw [corrPosDefFunctional_eq_sub_sq] at hg; nlinarith [sq_nonneg (ρ₂₃ - ρ₁₂ * ρ₁₃)]
  have hp23 : 0 < 1 - ρ₂₃ ^ 2 := by
    have hperm : corrPosDefFunctional ρ₂₃ ρ₁₃ ρ₁₂ = corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
      simp only [corrPosDefFunctional_def]; ring
    by_contra hle; push Not at hle
    have hmul := mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr h13_le)
    rw [← hperm, corrPosDefFunctional_eq_sub_sq] at hg; nlinarith [sq_nonneg (ρ₁₂ - ρ₂₃ * ρ₁₃)]
  exact ⟨hp12, hp13, hp23⟩

/-- Sylvester positive-definiteness criterion on correlation space (`main.tex` p. 3, `SM` (A8)). -/
theorem corrMatrix_posDef_iff {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) :
    (corrMatrix ρ₁₂ ρ₁₃ ρ₂₃).PosDef ↔ 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff,
    corrMatrix_det_eq_corrPosDefFunctional]
  refine ⟨fun h ↦ h.2.2.2, fun hg ↦ ?_⟩
  obtain ⟨hp12, _, _⟩ := one_sub_sq_pos_of_corrPosDefFunctional_pos h12 h13 h23 hg
  refine ⟨corrMatrix_isSymm ρ₁₂ ρ₁₃ ρ₂₃, ?_, ?_, hg⟩
  · simp [corrMatrix_apply]
  · simp only [corrMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

/-- Determinant factorization `det(C) = C₀₀ C₁₁ C₂₂ g*(ρ₁₂, ρ₁₃, ρ₂₃)` (`SM` Eq. (A8)). -/
theorem cov_det_eq_mul_corrPosDefFunctional {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : C.IsSymm) (hC0 : 0 < C 0 0) (hC1 : 0 < C 1 1) (hC2 : 0 < C 2 2) :
    C.det = C 0 0 * C 1 1 * C 2 2 *
      corrPosDefFunctional (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
  obtain ⟨h01, h02, h12, htriple⟩ := corr_terms_expand hC0 hC1 hC2
  rw [corrPosDefFunctional_def, Matrix.det_fin_three,
    hSymm.apply 0 1, hSymm.apply 0 2, hSymm.apply 1 2, h01, h02, h12, htriple]
  field_simp [hC0.ne', hC1.ne', hC2.ne']; ring

private lemma corrCoeff_mem_Icc_of_posDef {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef)
    (i j : Fin 3) (hij : i ≠ j) : corrCoeff C i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hSymm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  have hi : 0 < C i i := hC.diag_pos
  have hj : 0 < C j j := hC.diag_pos
  let f : Fin 2 → Fin 3 := ![i, j]
  have hf : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f, hij.symm]
  have h2 : 0 < (C.submatrix f f).det := (hC.submatrix hf).det_pos
  rw [Matrix.det_fin_two] at h2
  have h2' : 0 < C i i * C j j - C i j * C j i := by simpa [Matrix.submatrix_apply, f] using h2
  rw [hSymm.apply i j] at h2'
  have hsq : (corrCoeff C i j) ^ 2 ≤ 1 := by
    rw [corrCoeff_apply, div_pow, Real.sq_sqrt (mul_pos hi hj).le, div_le_one (mul_pos hi hj)]
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Positive-definiteness criterion for a symmetric `3 × 3` covariance matrix `C` (`SM` (A8)). -/
theorem cov_posDef_iff_corrPosDefFunctional {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : C.IsSymm) (hC0 : 0 < C 0 0) (hC1 : 0 < C 1 1) (hC2 : 0 < C 2 2) :
    C.PosDef ↔
      (corrCoeff C 0 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ corrCoeff C 0 2 ∈ Set.Icc (-1 : ℝ) 1 ∧
        corrCoeff C 1 2 ∈ Set.Icc (-1 : ℝ) 1) ∧
      0 < corrPosDefFunctional (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
  constructor
  · intro hC
    have hg : 0 < corrPosDefFunctional (corrCoeff C 0 1) (corrCoeff C 0 2) (corrCoeff C 1 2) := by
      have hdet := hC.det_pos
      rw [cov_det_eq_mul_corrPosDefFunctional hSymm hC0 hC1 hC2] at hdet
      exact pos_of_mul_pos_right hdet (by positivity)
    exact ⟨⟨corrCoeff_mem_Icc_of_posDef hC 0 1 (by decide),
      corrCoeff_mem_Icc_of_posDef hC 0 2 (by decide),
      corrCoeff_mem_Icc_of_posDef hC 1 2 (by decide)⟩, hg⟩
  · rintro ⟨⟨h01, h02, h12⟩, hg⟩
    rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
    obtain ⟨hp01, _, _⟩ := one_sub_sq_pos_of_corrPosDefFunctional_pos h01 h02 h12 hg
    have hminor : 0 < C 0 0 * C 1 1 - C 0 1 * C 1 0 := by
      rw [corrCoeff_apply, div_pow, Real.sq_sqrt (mul_pos hC0 hC1).le] at hp01
      have hmul := mul_pos (mul_pos hC0 hC1) hp01
      have heq : C 0 0 * C 1 1 * (1 - C 0 1 ^ 2 / (C 0 0 * C 1 1)) =
          C 0 0 * C 1 1 - C 0 1 * C 0 1 := by field_simp [hC0.ne', hC1.ne']
      rw [hSymm.apply 0 1]; linarith
    have hdet : 0 < C.det := by
      rw [cov_det_eq_mul_corrPosDefFunctional hSymm hC0 hC1 hC2]; positivity
    exact ⟨hSymm, hC0, hminor, hdet⟩

/-! ### Zero-O-Information Manifold `g` and Sign Equivalence (`main.tex` Eqs. (6)–(7), `SM` (A7)) -/

/-- Boundary identity `g* - (1 - ρ₁₂²)(1 - ρ₁₃²)(1 - ρ₂₃²) = g` (`main.tex` Eqs. (6)–(7)). -/
theorem corrPosDefFunctional_sub_denom_eq_zeroOInfoFunctional (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ - (1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2) =
      zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  rw [corrPosDefFunctional_def, zeroOInfoFunctional_def]; ring

private lemma corr_denom_pos {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    0 < (1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2) := by
  obtain ⟨hp12, hp13, hp23⟩ := one_sub_sq_pos_of_corrPosDefFunctional_pos h12 h13 h23 hg
  positivity

private lemma gaussianOInfoCorr_eq_half_logb (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ =
      (1 / 2 : ℝ) * Real.logb 2
        (corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ / ((1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2))) ∧
      zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ =
        corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ - (1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2) :=
  ⟨by rw [gaussianOInfoCorr_def, ← corrPosDefFunctional_def],
    (corrPosDefFunctional_sub_denom_eq_zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃).symm⟩

/-- Redundancy equivalence `Ω > 0 ↔ g[ρ₁₂, ρ₁₃, ρ₂₃] > 0` (`main.tex` Eqs. (6)–(7), `SM` (A7)). -/
theorem gaussianOInfoCorr_pos_iff {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    0 < gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ ↔ 0 < zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  have hdenom := corr_denom_pos h12 h13 h23 hg
  obtain ⟨hΩ, hg0⟩ := gaussianOInfoCorr_eq_half_logb ρ₁₂ ρ₁₃ ρ₂₃
  rw [hΩ, hg0, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2),
    Real.logb_pos_iff (by norm_num) (div_pos hg hdenom), one_lt_div hdenom, sub_pos]

/-- Zero-O-information manifold equivalence `Ω = 0 ↔ g[ρ₁₂, ρ₁₃, ρ₂₃] = 0` (`SM` (A7)). -/
theorem gaussianOInfoCorr_eq_zero_iff {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ = 0 ↔ zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ = 0 := by
  have hdenom := corr_denom_pos h12 h13 h23 hg
  obtain ⟨hΩ, hg0⟩ := gaussianOInfoCorr_eq_half_logb ρ₁₂ ρ₁₃ ρ₂₃
  rw [hΩ, hg0, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (div_pos hg hdenom),
    Real.rpow_zero, eq_div_iff hdenom.ne', one_mul, eq_comm, sub_eq_zero]

/-- Synergy equivalence `Ω < 0 ↔ g[ρ₁₂, ρ₁₃, ρ₂₃] < 0` (`main.tex` Eqs. (6)–(7), `SM` (A7)). -/
theorem gaussianOInfoCorr_neg_iff {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 ↔ zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 := by
  have hdenom := corr_denom_pos h12 h13 h23 hg
  obtain ⟨hΩ, hg0⟩ := gaussianOInfoCorr_eq_half_logb ρ₁₂ ρ₁₃ ρ₂₃
  have hhalf : ¬ ((1 / 2 : ℝ) < 0) := by norm_num
  rw [hΩ, hg0, mul_neg_iff]
  simp only [hhalf, false_and, or_false, show (0 : ℝ) < 1 / 2 by norm_num, true_and]
  rw [Real.logb_neg_iff (by norm_num) (div_pos hg hdenom), div_lt_one hdenom, sub_neg]

/-! ### `S₃ × V₄` Symmetry Invariance (`SM` Appendix A p. 2, `main.tex` p. 3) -/

/-- Even-parity sign triple `(ε₁, ε₂, ε₃) ∈ {±1}³` with `ε₁ ε₂ ε₃ = 1` (`V₄`, `SM` p. 2). -/
def IsEvenParitySignTriple (ε₁ ε₂ ε₃ : ℝ) : Prop :=
  ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧ ε₃ ^ 2 = 1 ∧ ε₁ * ε₂ * ε₃ = 1

theorem isEvenParitySignTriple_def (ε₁ ε₂ ε₃ : ℝ) :
    IsEvenParitySignTriple ε₁ ε₂ ε₃ =
      (ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧ ε₃ ^ 2 = 1 ∧ ε₁ * ε₂ * ε₃ = 1) := by
  unfold IsEvenParitySignTriple; rfl

@[simp] theorem isEvenParitySignTriple_iff {ε₁ ε₂ ε₃ : ℝ} :
    IsEvenParitySignTriple ε₁ ε₂ ε₃ ↔
      ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧ ε₃ ^ 2 = 1 ∧ ε₁ * ε₂ * ε₃ = 1 := by
  unfold IsEvenParitySignTriple; exact Iff.rfl

/-- Permutation (`S₃`) invariance of `g*` (`SM` Appendix A, p. 2). -/
theorem corrPosDefFunctional_perm (σ : Equiv.Perm (Fin 3)) (ρ : Fin 3 → ℝ) :
    corrPosDefFunctional (ρ (σ 0)) (ρ (σ 1)) (ρ (σ 2)) =
      corrPosDefFunctional (ρ 0) (ρ 1) (ρ 2) := by
  have hprod : ρ (σ 0) * ρ (σ 1) * ρ (σ 2) = ρ 0 * ρ 1 * ρ 2 := by
    simpa [Fin.prod_univ_three, mul_assoc] using Equiv.prod_comp σ ρ
  have hsum : ρ (σ 0) ^ 2 + ρ (σ 1) ^ 2 + ρ (σ 2) ^ 2 = ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ (fun i ↦ ρ i ^ 2)
  rw [corrPosDefFunctional_def, corrPosDefFunctional_def]; linarith

/-- Permutation (`S₃`) invariance of `g` (`SM` Appendix A, p. 2). -/
theorem zeroOInfoFunctional_perm (σ : Equiv.Perm (Fin 3)) (ρ : Fin 3 → ℝ) :
    zeroOInfoFunctional (ρ (σ 0)) (ρ (σ 1)) (ρ (σ 2)) = zeroOInfoFunctional (ρ 0) (ρ 1) (ρ 2) := by
  have hprod : ρ (σ 0) * ρ (σ 1) * ρ (σ 2) = ρ 0 * ρ 1 * ρ 2 := by
    simpa [Fin.prod_univ_three, mul_assoc] using Equiv.prod_comp σ ρ
  have hsum2 : ρ (σ 0) ^ 2 + ρ (σ 1) ^ 2 + ρ (σ 2) ^ 2 = ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ (fun i ↦ ρ i ^ 2)
  have hsum4 : ρ (σ 0) ^ 4 + ρ (σ 1) ^ 4 + ρ (σ 2) ^ 4 = ρ 0 ^ 4 + ρ 1 ^ 4 + ρ 2 ^ 4 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ (fun i ↦ ρ i ^ 4)
  have hsym2 : ρ (σ 0) ^ 2 * ρ (σ 1) ^ 2 + ρ (σ 0) ^ 2 * ρ (σ 2) ^ 2 + ρ (σ 1) ^ 2 * ρ (σ 2) ^ 2 =
      ρ 0 ^ 2 * ρ 1 ^ 2 + ρ 0 ^ 2 * ρ 2 ^ 2 + ρ 1 ^ 2 * ρ 2 ^ 2 := by nlinarith
  have hprod2 : ρ (σ 0) ^ 2 * ρ (σ 1) ^ 2 * ρ (σ 2) ^ 2 = ρ 0 ^ 2 * ρ 1 ^ 2 * ρ 2 ^ 2 := by
    calc ρ (σ 0) ^ 2 * ρ (σ 1) ^ 2 * ρ (σ 2) ^ 2 = (ρ (σ 0) * ρ (σ 1) * ρ (σ 2)) ^ 2 := by ring
      _ = (ρ 0 * ρ 1 * ρ 2) ^ 2 := by rw [hprod]
      _ = ρ 0 ^ 2 * ρ 1 ^ 2 * ρ 2 ^ 2 := by ring
  rw [zeroOInfoFunctional_def, zeroOInfoFunctional_def]; linarith

/-- Permutation (`S₃`) invariance of `Ω` (`SM` Appendix A, p. 2). -/
theorem gaussianOInfoCorr_perm (σ : Equiv.Perm (Fin 3)) (ρ : Fin 3 → ℝ) :
    gaussianOInfoCorr (ρ (σ 0)) (ρ (σ 1)) (ρ (σ 2)) = gaussianOInfoCorr (ρ 0) (ρ 1) (ρ 2) := by
  have hden : (1 - ρ (σ 0) ^ 2) * (1 - ρ (σ 1) ^ 2) * (1 - ρ (σ 2) ^ 2) =
      (1 - ρ 0 ^ 2) * (1 - ρ 1 ^ 2) * (1 - ρ 2 ^ 2) := by
    have h := Equiv.prod_comp σ (fun i ↦ 1 - ρ i ^ 2)
    simp only [Fin.prod_univ_three] at h; linarith
  rw [gaussianOInfoCorr_def, gaussianOInfoCorr_def, ← corrPosDefFunctional_def,
    ← corrPosDefFunctional_def, corrPosDefFunctional_perm σ ρ, hden]

private lemma signFlip_monomials {ε₁ ε₂ ε₃ : ℝ}
    (hε : IsEvenParitySignTriple ε₁ ε₂ ε₃) (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    (ε₁ * ρ₁₂) ^ 2 = ρ₁₂ ^ 2 ∧ (ε₂ * ρ₁₃) ^ 2 = ρ₁₃ ^ 2 ∧ (ε₃ * ρ₂₃) ^ 2 = ρ₂₃ ^ 2 ∧
      2 * (ε₁ * ρ₁₂) * (ε₂ * ρ₁₃) * (ε₃ * ρ₂₃) = 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ := by
  rcases hε with ⟨h1, h2, h3, hprod⟩
  refine ⟨by rw [mul_pow, h1, one_mul], by rw [mul_pow, h2, one_mul],
    by rw [mul_pow, h3, one_mul], ?_⟩
  calc 2 * (ε₁ * ρ₁₂) * (ε₂ * ρ₁₃) * (ε₃ * ρ₂₃) = 2 * (ε₁ * ε₂ * ε₃) * ρ₁₂ * ρ₁₃ * ρ₂₃ := by ring
    _ = 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ := by rw [hprod]; ring

/-- Even-parity sign-flip (`V₄`) invariance of `g*` (`SM` Appendix A, p. 2). -/
theorem corrPosDefFunctional_signFlip {ε₁ ε₂ ε₃ : ℝ}
    (hε : IsEvenParitySignTriple ε₁ ε₂ ε₃) (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrPosDefFunctional (ε₁ * ρ₁₂) (ε₂ * ρ₁₃) (ε₃ * ρ₂₃) = corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  obtain ⟨h1', h2', h3', hp⟩ := signFlip_monomials hε ρ₁₂ ρ₁₃ ρ₂₃
  rw [corrPosDefFunctional_def, corrPosDefFunctional_def, h1', h2', h3', hp]

/-- Even-parity sign-flip (`V₄`) invariance of `g` (`SM` Appendix A, p. 2). -/
theorem zeroOInfoFunctional_signFlip {ε₁ ε₂ ε₃ : ℝ}
    (hε : IsEvenParitySignTriple ε₁ ε₂ ε₃) (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    zeroOInfoFunctional (ε₁ * ρ₁₂) (ε₂ * ρ₁₃) (ε₃ * ρ₂₃) = zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  obtain ⟨h1', h2', h3', hp⟩ := signFlip_monomials hε ρ₁₂ ρ₁₃ ρ₂₃
  rw [zeroOInfoFunctional_def, zeroOInfoFunctional_def, h1', h2', h3', hp]

/-- Even-parity sign-flip (`V₄`) invariance of `Ω` (`SM` Appendix A, p. 2). -/
theorem gaussianOInfoCorr_signFlip {ε₁ ε₂ ε₃ : ℝ}
    (hε : IsEvenParitySignTriple ε₁ ε₂ ε₃) (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    gaussianOInfoCorr (ε₁ * ρ₁₂) (ε₂ * ρ₁₃) (ε₃ * ρ₂₃) = gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ := by
  obtain ⟨h1', h2', h3', _⟩ := signFlip_monomials hε ρ₁₂ ρ₁₃ ρ₂₃
  rw [gaussianOInfoCorr_def, gaussianOInfoCorr_def, ← corrPosDefFunctional_def,
    ← corrPosDefFunctional_def, corrPosDefFunctional_signFlip hε, h1', h2', h3']

/-- Full `S₃ × V₄` invariance of `g*` (`SM` Appendix A, p. 2). -/
theorem corrPosDefFunctional_perm_signFlip (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : IsEvenParitySignTriple (ε 0) (ε 1) (ε 2)) (ρ : Fin 3 → ℝ) :
    corrPosDefFunctional (ε 0 * ρ (σ 0)) (ε 1 * ρ (σ 1)) (ε 2 * ρ (σ 2)) =
      corrPosDefFunctional (ρ 0) (ρ 1) (ρ 2) := by
  rw [corrPosDefFunctional_signFlip hε, corrPosDefFunctional_perm σ ρ]

/-- Full `S₃ × V₄` invariance of `g` (`SM` Appendix A, p. 2). -/
theorem zeroOInfoFunctional_perm_signFlip (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : IsEvenParitySignTriple (ε 0) (ε 1) (ε 2)) (ρ : Fin 3 → ℝ) :
    zeroOInfoFunctional (ε 0 * ρ (σ 0)) (ε 1 * ρ (σ 1)) (ε 2 * ρ (σ 2)) =
      zeroOInfoFunctional (ρ 0) (ρ 1) (ρ 2) := by
  rw [zeroOInfoFunctional_signFlip hε, zeroOInfoFunctional_perm σ ρ]

/-- Full `S₃ × V₄` invariance of `Ω` (`SM` Appendix A, p. 2). -/
theorem gaussianOInfoCorr_perm_signFlip (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : IsEvenParitySignTriple (ε 0) (ε 1) (ε 2)) (ρ : Fin 3 → ℝ) :
    gaussianOInfoCorr (ε 0 * ρ (σ 0)) (ε 1 * ρ (σ 1)) (ε 2 * ρ (σ 2)) =
      gaussianOInfoCorr (ρ 0) (ρ 1) (ρ 2) := by
  rw [gaussianOInfoCorr_signFlip hε, gaussianOInfoCorr_perm σ ρ]

/-- Explicit invariance of `g` under the non-identity elements of `V₄`. -/
theorem zeroOInfoFunctional_kleinFour (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    zeroOInfoFunctional (-ρ₁₂) (-ρ₁₃) ρ₂₃ = zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧
      zeroOInfoFunctional (-ρ₁₂) ρ₁₃ (-ρ₂₃) = zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧
      zeroOInfoFunctional ρ₁₂ (-ρ₁₃) (-ρ₂₃) = zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neg_one_mul, one_mul] using zeroOInfoFunctional_signFlip
      (ε₁ := -1) (ε₂ := -1) (ε₃ := 1) (by simp [isEvenParitySignTriple_iff]) ρ₁₂ ρ₁₃ ρ₂₃
  · simpa only [neg_one_mul, one_mul] using zeroOInfoFunctional_signFlip
      (ε₁ := -1) (ε₂ := 1) (ε₃ := -1) (by simp [isEvenParitySignTriple_iff]) ρ₁₂ ρ₁₃ ρ₂₃
  · simpa only [neg_one_mul, one_mul] using zeroOInfoFunctional_signFlip
      (ε₁ := 1) (ε₂ := -1) (ε₃ := -1) (by simp [isEvenParitySignTriple_iff]) ρ₁₂ ρ₁₃ ρ₂₃

/-! ### Harary Structural Balance, Sign-Motif Theorems & Realizability (`main.tex` p. 3) -/

/-- Upper bound `g[ρ₁₂, ρ₁₃, ρ₂₃] ≤ 2 ρ₁₂ ρ₁₃ ρ₂₃` on `[-1, 1]³`. -/
theorem zeroOInfoFunctional_le_two_mul_prod {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ} (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ ≤ 2 * (ρ₁₂ * ρ₁₃ * ρ₂₃) := by
  have h23_le : ρ₂₃ ^ 2 ≤ 1 := by nlinarith [h23.1, h23.2]
  have h1 : 0 ≤ ρ₁₂ ^ 2 * ρ₁₃ ^ 2 * (1 - ρ₂₃ ^ 2) := mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ ρ₁₂ ^ 2 * ρ₂₃ ^ 2 := by positivity
  have h3 : 0 ≤ ρ₁₃ ^ 2 * ρ₂₃ ^ 2 := by positivity
  rw [zeroOInfoFunctional_def]; linarith

/-- **Harary unbalanced sign-motif theorem (`main.tex` p. 3)**: `ρ₁₂ ρ₁₃ ρ₂₃ < 0` forces `g < 0`. -/
theorem zeroOInfoFunctional_neg_of_prod_neg {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hprod : ρ₁₂ * ρ₁₃ * ρ₂₃ < 0) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  lt_of_le_of_lt (zeroOInfoFunctional_le_two_mul_prod h23) (by linarith)

/-- **Strict synergy for unbalanced correlation motifs (`main.tex` p. 3)**: `ρ₁₂ ρ₁₃ ρ₂₃ < 0`
forces `Ω < 0` when `g* > 0`. -/
theorem gaussianOInfoCorr_neg_of_prod_neg {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃)
    (hprod : ρ₁₂ * ρ₁₃ * ρ₂₃ < 0) : gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  (gaussianOInfoCorr_neg_iff h12 h13 h23 hg).mpr (zeroOInfoFunctional_neg_of_prod_neg h23 hprod)

/-- Zero-product correlation motifs (`ρ₁₂ ρ₁₃ ρ₂₃ = 0`) force `g ≤ 0`. -/
theorem zeroOInfoFunctional_nonpos_of_prod_eq_zero {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hprod : ρ₁₂ * ρ₁₃ * ρ₂₃ = 0) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ ≤ 0 :=
  le_trans (zeroOInfoFunctional_le_two_mul_prod h23) (by linarith)

/-- **Structural balance necessary condition for redundancy (`main.tex` p. 3)**:
`g[ρ₁₂, ρ₁₃, ρ₂₃] > 0` requires `ρ₁₂ ρ₁₃ ρ₂₃ > 0`. -/
theorem prod_pos_of_zeroOInfoFunctional_pos {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    0 < ρ₁₂ * ρ₁₃ * ρ₂₃ := by
  by_contra hle; push Not at hle
  linarith [zeroOInfoFunctional_le_two_mul_prod (ρ₁₂ := ρ₁₂) (ρ₁₃ := ρ₁₃) h23]

/-- **Structural balance necessary condition for Gaussian redundancy (`main.tex` p. 3)**:
`Ω(ρ₁₂, ρ₁₃, ρ₂₃) > 0` requires `ρ₁₂ ρ₁₃ ρ₂₃ > 0`. -/
theorem prod_pos_of_gaussianOInfoCorr_pos {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃)
    (hΩ : 0 < gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃) : 0 < ρ₁₂ * ρ₁₃ * ρ₂₃ :=
  prod_pos_of_zeroOInfoFunctional_pos h23 ((gaussianOInfoCorr_pos_iff h12 h13 h23 hg).mp hΩ)

/-- Fully anti-correlated motif `(-, -, -)` forces strict synergy (`main.tex` p. 3). -/
theorem neg_neg_neg_synergistic {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃)
    (hs12 : ρ₁₂ < 0) (hs13 : ρ₁₃ < 0) (hs23 : ρ₂₃ < 0) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 ∧ gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  have hprod : ρ₁₂ * ρ₁₃ * ρ₂₃ < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hs12 hs13) hs23
  ⟨zeroOInfoFunctional_neg_of_prod_neg h23 hprod,
    gaussianOInfoCorr_neg_of_prod_neg h12 h13 h23 hg hprod⟩

/-- Unbalanced motifs `(+, +, -)`, `(+, -, +)`, and `(-, +, +)` force synergy (`main.tex`). -/
theorem two_pos_one_neg_synergistic {ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (h12 : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) (h13 : ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1)
    (h23 : ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃)
    (hmotif : (0 < ρ₁₂ ∧ 0 < ρ₁₃ ∧ ρ₂₃ < 0) ∨
      (0 < ρ₁₂ ∧ ρ₁₃ < 0 ∧ 0 < ρ₂₃) ∨ (ρ₁₂ < 0 ∧ 0 < ρ₁₃ ∧ 0 < ρ₂₃)) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 ∧ gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 := by
  have hprod : ρ₁₂ * ρ₁₃ * ρ₂₃ < 0 := by
    rcases hmotif with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact mul_neg_of_pos_of_neg (mul_pos a b) c
    · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a b) c
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a b) c
  exact ⟨zeroOInfoFunctional_neg_of_prod_neg h23 hprod,
    gaussianOInfoCorr_neg_of_prod_neg h12 h13 h23 hg hprod⟩

private lemma prove_realizable_pos (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ)
    (h12 : -1 ≤ ρ₁₂ ∧ ρ₁₂ ≤ 1) (h13 : -1 ≤ ρ₁₃ ∧ ρ₁₃ ≤ 1) (h23 : -1 ≤ ρ₂₃ ∧ ρ₂₃ ≤ 1)
    {p₁₂ p₁₃ p₂₃ : ℝ → Prop} (hp12 : p₁₂ ρ₁₂) (hp13 : p₁₃ ρ₁₃) (hp23 : p₂₃ ρ₂₃)
    (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) (hg0 : 0 < zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃) :
    ∃ r₁₂ r₁₃ r₂₃ : ℝ, r₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ r₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      r₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ p₁₂ r₁₂ ∧ p₁₃ r₁₃ ∧ p₂₃ r₂₃ ∧
      0 < corrPosDefFunctional r₁₂ r₁₃ r₂₃ ∧ 0 < zeroOInfoFunctional r₁₂ r₁₃ r₂₃ ∧
      0 < gaussianOInfoCorr r₁₂ r₁₃ r₂₃ :=
  ⟨ρ₁₂, ρ₁₃, ρ₂₃, h12, h13, h23, hp12, hp13, hp23, hg, hg0,
    (gaussianOInfoCorr_pos_iff h12 h13 h23 hg).mpr hg0⟩

private lemma prove_realizable_neg (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ)
    (h12 : -1 ≤ ρ₁₂ ∧ ρ₁₂ ≤ 1) (h13 : -1 ≤ ρ₁₃ ∧ ρ₁₃ ≤ 1) (h23 : -1 ≤ ρ₂₃ ∧ ρ₂₃ ≤ 1)
    {p₁₂ p₁₃ p₂₃ : ℝ → Prop} (hp12 : p₁₂ ρ₁₂) (hp13 : p₁₃ ρ₁₃) (hp23 : p₂₃ ρ₂₃)
    (hg : 0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃) (hg0 : zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0) :
    ∃ r₁₂ r₁₃ r₂₃ : ℝ, r₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ r₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      r₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ p₁₂ r₁₂ ∧ p₁₃ r₁₃ ∧ p₂₃ r₂₃ ∧
      0 < corrPosDefFunctional r₁₂ r₁₃ r₂₃ ∧ zeroOInfoFunctional r₁₂ r₁₃ r₂₃ < 0 ∧
      gaussianOInfoCorr r₁₂ r₁₃ r₂₃ < 0 :=
  ⟨ρ₁₂, ρ₁₃, ρ₂₃, h12, h13, h23, hp12, hp13, hp23, hg, hg0,
    (gaussianOInfoCorr_neg_iff h12 h13 h23 hg).mpr hg0⟩

/-- Concrete realizability witness in `(+, +, +)` with `g > 0` and `Ω > 0`. -/
theorem exists_pos_pos_pos_redundant :
    ∃ ρ₁₂ ρ₁₃ ρ₂₃ : ℝ, ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < ρ₁₂ ∧ 0 < ρ₁₃ ∧ 0 < ρ₂₃ ∧
      0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧ 0 < zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧
      0 < gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ :=
  prove_realizable_pos (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [corrPosDefFunctional_apply]) (by norm_num [zeroOInfoFunctional_apply])

/-- Concrete realizability witness in `(+, +, +)` with `g < 0` and `Ω < 0`. -/
theorem exists_pos_pos_pos_synergistic :
    ∃ ρ₁₂ ρ₁₃ ρ₂₃ : ℝ, ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < ρ₁₂ ∧ 0 < ρ₁₃ ∧ 0 < ρ₂₃ ∧
      0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧ zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 ∧
      gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  prove_realizable_neg (1 / 2) (1 / 2) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [corrPosDefFunctional_apply]) (by norm_num [zeroOInfoFunctional_apply])

/-- Concrete realizability witness in `(-, -, +)` with `g > 0` and `Ω > 0`. -/
theorem exists_neg_neg_pos_redundant :
    ∃ ρ₁₂ ρ₁₃ ρ₂₃ : ℝ, ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₂ < 0 ∧ ρ₁₃ < 0 ∧ 0 < ρ₂₃ ∧
      0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧ 0 < zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧
      0 < gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ :=
  prove_realizable_pos (-(1 / 2)) (-(1 / 2)) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [corrPosDefFunctional_apply]) (by norm_num [zeroOInfoFunctional_apply])

/-- Concrete realizability witness in `(-, -, +)` with `g < 0` and `Ω < 0`. -/
theorem exists_neg_neg_pos_synergistic :
    ∃ ρ₁₂ ρ₁₃ ρ₂₃ : ℝ, ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₂ < 0 ∧ ρ₁₃ < 0 ∧ 0 < ρ₂₃ ∧
      0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧ zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 ∧
      gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  prove_realizable_neg (-(1 / 2)) (-(1 / 2)) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [corrPosDefFunctional_apply]) (by norm_num [zeroOInfoFunctional_apply])

/-- Concrete realizability witness in `(+, +, -)` with `g < 0` and `Ω < 0`. -/
theorem exists_pos_pos_neg_synergistic :
    ∃ ρ₁₂ ρ₁₃ ρ₂₃ : ℝ, ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < ρ₁₂ ∧ 0 < ρ₁₃ ∧ ρ₂₃ < 0 ∧
      0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧ zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 ∧
      gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  prove_realizable_neg (1 / 2) (1 / 2) (-(1 / 4)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [corrPosDefFunctional_apply]) (by norm_num [zeroOInfoFunctional_apply])

/-- Concrete realizability witness in `(-, -, -)` with `g < 0` and `Ω < 0`. -/
theorem exists_neg_neg_neg_synergistic :
    ∃ ρ₁₂ ρ₁₃ ρ₂₃ : ℝ, ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₂₃ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₁₂ < 0 ∧ ρ₁₃ < 0 ∧ ρ₂₃ < 0 ∧
      0 < corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ ∧ zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ < 0 ∧
      gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ < 0 :=
  prove_realizable_neg (-(1 / 2)) (-(1 / 2)) (-(1 / 4)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [corrPosDefFunctional_apply]) (by norm_num [zeroOInfoFunctional_apply])

end Papers.arxiv_2602_15256
