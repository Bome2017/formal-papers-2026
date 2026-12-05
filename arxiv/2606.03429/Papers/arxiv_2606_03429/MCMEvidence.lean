module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2606_03429.MCMInference
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Model Manifold Volume, Geometric Complexity, Jeffreys' Prior, and MCM Evidence

This module formalizes Section 5.3 (`ppty:log-E:MCM`, Eqs. `eq:evidenceMCM`–`eq:c_M`),
Section 5.4 (`sec:complexity`, $\mathrm{COMP}_{\mathrm{MCM}}$), and Appendices D.7–D.9
(`app:ICC:Complexity`, `app:ICC:JeffreysPrior`, `app:ICC:Evidence`) of Aaron De Clercq,
Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`). Asymptotic large-$N$ / MDL expansions are formalized in
`MCMAsymptotics.lean`.

## Main declarations

* `iccModelVolume`, `integral_sqrt_det_iccFIM`, `iccModelVolume_eq_simplexBetaIntegral`:
  Riemannian volume $V_{\mathrm{icc}}(r) = \int \sqrt{\det\boldsymbol{I}(\boldsymbol{\eta})}
  \,d\boldsymbol{\eta} = \pi^{q^r / 2} / \Gamma(q^r / 2)$ of a rank-$r$ ICC manifold
  (Eqs. `app:eq:Vicc:def`–`app:eq:Vicc:result`).
* `iccComplexity`, `iccComplexity_eq`, `iccComplexity_q_two`, `mcmComplexity`: geometric
  complexity $c_{\mathrm{icc}}(r) = \frac{q^r}{2}\log\pi - \log\Gamma(q^r/2)$ and additive MCM
  complexity $c_{\mathcal{M}} = \sum_{C} c_{\mathrm{icc}}(r_C)$ (Eqs. `eq:MCM:Complexity`–`eq:c_M`,
  `app:eq:cm:icc`).
* `iccJeffreysPrior`, `iccJeffreysPrior_eq_dirichletChartPDFReal`,
  `integral_iccJeffreysPrior_eq_one`: normalized Jeffreys' prior on the open ICC simplex
  (`app:def:JeffreysPrior`–`app:eq:JeffreysPrior`) identified with the symmetric
  $\mathrm{Dirichlet}(1/2, \dots, 1/2)$ chart density from `TauCeti.Probability`.
* `iccEvidence`, `iccEvidence_eq_integral`, `iccEvidence_eq_prod_observed`: exact Bayesian
  marginal likelihood of an ICC via Dirichlet–Multinomial integration (Eq. `eq:evidenceICC`,
  Appendix D.9 `SM:eq:CM:LogEvidence`).
* `preferredBasisMCMEvidence`, `preferredBasisMCMEvidence_indep`, `mcmEvidence`,
  `mcmEvidence_gtModel`: proof that the factorized MCM evidence `eq:evidenceMCM` is independent of
  preferred basis choice and invariant under joint gauge transformations of data and model.
* `dataMCMComplexity`: stochastic complexity of discrete data
  $\mathrm{COMP}_{\mathrm{MCM}}(\boldsymbol{D}) = -\max_{\mathcal{M} \in \mathrm{MCM}}
  \log P(\boldsymbol{D} \mid \mathcal{M})$ (Section 5.4), with gauge invariance.

## Source correspondence

* Appendix D.7 (`app:eq:Vicc:def`, `app:eq:Vicc:result`, `app:eq:cm:icc`) & Section 5.3
  (`eq:MCM:Complexity`, `eq:c_M`): `iccModelVolume`, `integral_sqrt_det_iccFIM`,
  `iccModelVolume_eq_simplexBetaIntegral`, `iccComplexity`, `iccComplexity_q_two`, `mcmComplexity`.
* Appendix D.8 (`app:def:JeffreysPrior`, `app:eq:JeffreysPrior`): `iccJeffreysPrior`,
  `iccJeffreysPrior_eq_dirichletChartPDFReal`, `integral_iccJeffreysPrior_eq_one`.
* Section 5.3 (`ppty:log-E:MCM`, `eq:evidenceMCM`, `eq:evidenceICC`) & Appendix D.9
  (`SM:eq:CM:LogEvidence`): `iccEvidence`, `iccEvidence_eq_integral`,
  `iccEvidence_eq_prod_observed`, `preferredBasisMCMEvidence`, `preferredBasisMCMEvidence_indep`,
  `mcmEvidence`, `mcmEvidence_gtModel`.
* Section 5.4 (`sec:complexity`): `dataMCMComplexity`, `dataMCMComplexity_nonneg`,
  `dataMCMComplexity_gtDataset`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open MeasureTheory TauCeti.Probability

namespace Papers.arxiv_2606_03429

/-! ### Appendix D.7 & Section 5.3: Model manifold volume and geometric complexity -/

/-- The Riemannian volume $V_{\mathrm{icc}}(q, r) = \pi^{q^r / 2} / \Gamma(q^r / 2)$ of the
$(q^r - 1)$-dimensional model manifold of a rank-$r$ ICC (Appendix D.7, Eq. `app:eq:Vicc:result`).
-/
noncomputable def iccModelVolume (q r : ℕ) : ℝ :=
  Real.pi ^ ((q ^ r : ℝ) / 2) / Real.Gamma ((q ^ r : ℝ) / 2)

theorem iccModelVolume_def (q r : ℕ) :
    iccModelVolume q r = Real.pi ^ ((q ^ r : ℝ) / 2) / Real.Gamma ((q ^ r : ℝ) / 2) := by
  rfl

theorem iccModelVolume_pos {q : ℕ} [NeZero q] (r : ℕ) : 0 < iccModelVolume q r := by
  rw [iccModelVolume_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqr : (0 : ℝ) < (q : ℝ) ^ r / 2 := by positivity
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hqr)

private lemma sum_half_colorState (q r : ℕ) [NeZero q] :
    (∑ _ : ColorState q r, (1 / 2 : ℝ)) = (q : ℝ) ^ r / 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  ring

private lemma prod_gamma_half_colorState (q r : ℕ) [NeZero q] :
    (∏ _ : ColorState q r, Real.Gamma (1 / 2 : ℝ)) = Real.pi ^ ((q : ℝ) ^ r / 2) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  push_cast
  ring

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)).le
        (Finset.prod_pos fun i hi ↦ hf' i hi).le,
      ih hf']

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0' : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    calc f a * ∏ i ∈ s, f i
        ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_insert_self a s)) (ih h0' h1')
          (Finset.prod_nonneg h0') zero_le_one
      _ = 1 := one_mul 1

/-- Pointwise identity relating the Jeffreys volume element $\sqrt{\det \boldsymbol{I}(\eta)}$
on the open simplex `dirichletChartRegion 0` to the symmetric $\mathrm{Dirichlet}(1/2, \dots, 1/2)$
chart density. -/
theorem sqrt_det_iccFIM_eq {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) :
    Real.sqrt (iccFIM η).det =
      iccModelVolume q r * dirichletChartPDFReal (fun _ : ColorState q r ↦ (1 / 2 : ℝ)) 0 η := by
  rw [det_iccFIM hη]
  have hpos : ∀ α : ColorState q r, 0 < iccProb η α := iccProb_pos hη
  have hsqrt_prod :
      Real.sqrt (∏ α : ColorState q r, (iccProb η α)⁻¹) =
        ∏ α : ColorState q r, (iccProb η α) ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.sqrt_eq_rpow,
      finset_prod_rpow_of_pos Finset.univ (fun α _ ↦ inv_pos.mpr (hpos α)) _]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (hpos α).le]
    norm_num
  rw [hsqrt_prod, Fintype.prod_eq_mul_prod_subtype_ne _ (0 : ColorState q r),
    iccProb_apply_zero]
  have hne : ∀ ν : {ν : ColorState q r // ν ≠ 0},
      (iccProb η ν.1) ^ ((1 / 2 : ℝ) - 1) = η ν ^ ((1 / 2 : ℝ) - 1) := fun ν ↦ by
    rw [iccProb_apply_of_ne η ν.2]
  simp_rw [hne]
  rw [dirichletChartPDFReal_of_mem _ hη, sum_half_colorState, prod_gamma_half_colorState,
    iccModelVolume_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hGne : Real.Gamma ((q : ℝ) ^ r / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpne : Real.pi ^ ((q : ℝ) ^ r / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hGne, hpne]

/-- The integral of the symmetric Dirichlet chart density over the full chart space equals $1$. -/
private theorem integral_dirichletChartPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∫ x : {i // i ≠ i₀} → ℝ, dirichletChartPDFReal a i₀ x = 1 := by
  have hlint : ∫⁻ x : {i // i ≠ i₀} → ℝ, dirichletChartPDF a i₀ x = 1 :=
    lintegral_dirichletChartPDF_eq_one ha i₀
  have hint := integrable_dirichletChartPDFReal ha i₀
  have hnn : 0 ≤ᵐ[volume] dirichletChartPDFReal a i₀ :=
    ae_of_all _ (dirichletChartPDFReal_nonneg ha i₀)
  have h_eq : ∫⁻ x : {i // i ≠ i₀} → ℝ, ENNReal.ofReal (dirichletChartPDFReal a i₀ x) = 1 := by
    simpa only [← dirichletChartPDF_eq_ofReal] using hlint
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable, h_eq, ENNReal.toReal_one]

/-- Integrability of $\sqrt{\det \boldsymbol{I}(\boldsymbol{\eta})}$ on the open ICC simplex
`dirichletChartRegion 0`. -/
theorem integrableOn_sqrt_det_iccFIM (q r : ℕ) [NeZero q] :
    IntegrableOn (fun η : {ν : ColorState q r // ν ≠ 0} → ℝ ↦ Real.sqrt (iccFIM η).det)
      (dirichletChartRegion (0 : ColorState q r)) := by
  have hint : Integrable
      (fun η : {ν : ColorState q r // ν ≠ 0} → ℝ ↦
        iccModelVolume q r * dirichletChartPDFReal (fun _ : ColorState q r ↦ (1 / 2 : ℝ)) 0 η) :=
    (integrable_dirichletChartPDFReal (fun _ : ColorState q r ↦ by norm_num) 0).const_mul _
  refine hint.integrableOn.congr_fun (fun η hη ↦ (sqrt_det_iccFIM_eq hη).symm)
    (measurableSet_dirichletChartRegion 0)

/-- Exact volume formula for a rank-$r$ ICC manifold (Appendix D.7, Eqs.
`app:eq:Vicc:def`–`app:eq:Vicc:result`):
$\int_{\Delta} \sqrt{\det\boldsymbol{I}(\boldsymbol{\eta})}\,d\boldsymbol{\eta} =
\pi^{q^r / 2} / \Gamma(q^r / 2)$. -/
theorem integral_sqrt_det_iccFIM (q r : ℕ) [NeZero q] :
    ∫ η in dirichletChartRegion (0 : ColorState q r), Real.sqrt (iccFIM η).det =
      iccModelVolume q r := by
  rw [setIntegral_congr_fun (measurableSet_dirichletChartRegion 0)
    (fun η hη ↦ sqrt_det_iccFIM_eq hη)]
  have hcomp : ∀ η ∉ dirichletChartRegion (0 : ColorState q r),
      iccModelVolume q r *
        dirichletChartPDFReal (fun _ : ColorState q r ↦ (1 / 2 : ℝ)) 0 η = 0 := fun η hη ↦ by
    rw [dirichletChartPDFReal_of_notMem _ hη, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, integral_const_mul,
    integral_dirichletChartPDFReal_eq_one (fun _ : ColorState q r ↦ by norm_num) 0, mul_one]

/-- Identification of $V_{\mathrm{icc}}(q, r)$ with the multivariate Beta integral
$B(1/2, \dots, 1/2)$ from `PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic`
(Appendix D.7, Eq. `app:eq:Vicc:result`). -/
theorem iccModelVolume_eq_simplexBetaIntegral (q r : ℕ) [NeZero q] :
    iccModelVolume q r =
      Real.simplexBetaIntegral (fun _ : Fin ((q ^ r - 1) + 1) ↦ (1 / 2 : ℝ)) := by
  have hpos : 0 < q ^ r := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) r
  have hcard : q ^ r - 1 + 1 = q ^ r := Nat.sub_add_cancel hpos
  rw [Real.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum (fun _ ↦ by norm_num)]
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard,
    nsmul_eq_mul, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)), ← Real.rpow_mul Real.pi_pos.le]
  rw [iccModelVolume_def]
  congr 2 <;> push_cast <;> ring

/-- The geometric complexity $c_{\mathrm{icc}}(q, r) = \log V_{\mathrm{icc}}(q, r)$ of a rank-$r$
ICC (Section 5.3 Eq. `eq:c_M`, Appendix D.7 Eq. `app:eq:cm:icc`). -/
noncomputable def iccComplexity (q r : ℕ) : ℝ :=
  Real.log (iccModelVolume q r)

theorem iccComplexity_def (q r : ℕ) :
    iccComplexity q r = Real.log (iccModelVolume q r) := by
  rfl

/-- Closed-form expression for the geometric complexity of a rank-$r$ ICC (Eq. `eq:c_M`):
$c_{\mathrm{icc}}(r) = \frac{q^r}{2}\log\pi - \log\Gamma\bigl(\frac{q^r}{2}\bigr)$. -/
theorem iccComplexity_eq (q r : ℕ) [NeZero q] :
    iccComplexity q r =
      ((q : ℝ) ^ r / 2) * Real.log Real.pi - Real.log (Real.Gamma ((q : ℝ) ^ r / 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqr : (0 : ℝ) < (q : ℝ) ^ r / 2 := by positivity
  rw [iccComplexity_def, iccModelVolume_def,
    Real.log_div (Real.rpow_pos_of_pos Real.pi_pos _).ne' (Real.Gamma_pos_of_pos hqr).ne',
    Real.log_rpow Real.pi_pos]

/-- Integral representation of the ICC geometric complexity:
$c_{\mathrm{icc}}(r) = \log \int_{\Delta} \sqrt{\det\boldsymbol{I}(\boldsymbol{\eta})}\,
d\boldsymbol{\eta}$. -/
theorem iccComplexity_eq_log_integral (q r : ℕ) [NeZero q] :
    iccComplexity q r =
      Real.log (∫ η in dirichletChartRegion (0 : ColorState q r), Real.sqrt (iccFIM η).det) := by
  rw [iccComplexity_def, integral_sqrt_det_iccFIM]

/-- Binary specialization ($q = 2$, $r \ge 1$) recovering Beretta et al. (Appendix D.7):
$c_{\mathrm{icc}}(r) = 2^{r-1}\log\pi - \log\Gamma(2^{r-1})$. -/
theorem iccComplexity_q_two {r : ℕ} (hr : 1 ≤ r) :
    iccComplexity 2 r =
      (2 : ℝ) ^ (r - 1) * Real.log Real.pi - Real.log (Real.Gamma ((2 : ℝ) ^ (r - 1))) := by
  have hpow : (((2 : ℕ) : ℝ) ^ r) / 2 = (2 : ℝ) ^ (r - 1) := by
    rw [Nat.cast_ofNat]
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one]
    ring
  rw [iccComplexity_eq 2 r, hpow]

/-- Geometric complexity of an MCM $\mathcal{M} = \bigcup_{C \in \mathrm{parts}} C$
(Section 5.3, Eq. `eq:MCM:Complexity`): $c_{\mathcal{M}} = \sum_{C} c_{\mathrm{icc}}(r_C)$. -/
noncomputable def mcmComplexity (q : ℕ) {n : ℕ}
    (parts : Finset (Finset (InteractionVec q n))) : ℝ :=
  ∑ C ∈ parts, iccComplexity q (modelRank C)

theorem mcmComplexity_def (q : ℕ) {n : ℕ}
    (parts : Finset (Finset (InteractionVec q n))) :
    mcmComplexity q parts = ∑ C ∈ parts, iccComplexity q (modelRank C) := by
  rfl

@[simp] theorem mcmComplexity_empty (q n : ℕ) :
    mcmComplexity q (∅ : Finset (Finset (InteractionVec q n))) = 0 := by
  simp [mcmComplexity]

/-- Exponential of `mcmComplexity` equals the product-manifold volume
$\prod_C V_{\mathrm{icc}}(r_C)$ obtained by integrating $\sqrt{\det\boldsymbol{I}_{\mathcal{M}}}$
across the ICC simplices (Appendix D.7, Eq. `app:eq:MCM:detFIM`). -/
theorem exp_mcmComplexity_eq_prod_volume {q n : ℕ} [NeZero q]
    (parts : Finset (Finset (InteractionVec q n))) :
    Real.exp (mcmComplexity q parts) =
      ∏ C ∈ parts,
        ∫ η in dirichletChartRegion (0 : ColorState q (modelRank C)),
          Real.sqrt (iccFIM η).det := by
  rw [mcmComplexity_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [iccComplexity_def, Real.exp_log (iccModelVolume_pos _), integral_sqrt_det_iccFIM]

/-! ### Appendix D.8: Jeffreys' prior on an ICC simplex -/

/-- Normalized Jeffreys' prior $P_0(\boldsymbol{\eta}) = \frac{1}{V_{\mathrm{icc}}}
\sqrt{\det\boldsymbol{I}(\boldsymbol{\eta})}$ supported on the open ICC simplex
`dirichletChartRegion 0` (Appendix D.8, Eqs. `app:def:JeffreysPrior`–`app:eq:JeffreysPrior`). -/
noncomputable def iccJeffreysPrior (q r : ℕ) [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) : ℝ := by
  classical
  exact if η ∈ dirichletChartRegion (0 : ColorState q r) then
    (iccModelVolume q r)⁻¹ * Real.sqrt (iccFIM η).det
  else 0

theorem iccJeffreysPrior_apply_of_mem {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) :
    iccJeffreysPrior q r η = (iccModelVolume q r)⁻¹ * Real.sqrt (iccFIM η).det := by
  rw [iccJeffreysPrior]
  split_ifs
  rfl

theorem iccJeffreysPrior_apply_of_notMem {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∉ dirichletChartRegion (0 : ColorState q r)) :
    iccJeffreysPrior q r η = 0 := by
  rw [iccJeffreysPrior]
  split_ifs
  rfl

/-- Explicit product-form formula for Jeffreys' prior on `dirichletChartRegion 0`
(Appendix D.8, Eq. `app:eq:JeffreysPrior`):
$P_0(\boldsymbol{\eta}) = \frac{1}{V_{\mathrm{icc}}}
\prod_{\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^r} \eta_{\boldsymbol{\mu}}^{-1/2}$. -/
theorem iccJeffreysPrior_of_mem {q r : ℕ} [NeZero q]
    {η : {ν : ColorState q r // ν ≠ 0} → ℝ}
    (hη : η ∈ dirichletChartRegion (0 : ColorState q r)) :
    iccJeffreysPrior q r η =
      (iccModelVolume q r)⁻¹ * ∏ α : ColorState q r, (iccProb η α) ^ (-(1 / 2 : ℝ)) := by
  rw [iccJeffreysPrior_apply_of_mem hη, det_iccFIM hη, Real.sqrt_eq_rpow,
    finset_prod_rpow_of_pos Finset.univ (fun α _ ↦ inv_pos.mpr (iccProb_pos hη α)) _]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← Real.rpow_neg_one, ← Real.rpow_mul (iccProb_pos hη α).le]
  norm_num

/-- Identification of Jeffreys' prior with the symmetric $\mathrm{Dirichlet}(1/2, \dots, 1/2)$
chart density `TauCeti.Probability.dirichletChartPDFReal` (Appendix D.8). -/
theorem iccJeffreysPrior_eq_dirichletChartPDFReal (q r : ℕ) [NeZero q] :
    iccJeffreysPrior q r = dirichletChartPDFReal (fun _ : ColorState q r ↦ (1 / 2 : ℝ)) 0 := by
  classical
  ext η
  by_cases hη : η ∈ dirichletChartRegion (0 : ColorState q r)
  · rw [iccJeffreysPrior_apply_of_mem hη, sqrt_det_iccFIM_eq hη,
      ← mul_assoc, inv_mul_cancel₀ (iccModelVolume_pos r).ne', one_mul]
  · rw [iccJeffreysPrior_apply_of_notMem hη, dirichletChartPDFReal_of_notMem _ hη]

theorem iccJeffreysPrior_nonneg (q r : ℕ) [NeZero q]
    (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    0 ≤ iccJeffreysPrior q r η := by
  rw [iccJeffreysPrior_eq_dirichletChartPDFReal]
  exact dirichletChartPDFReal_nonneg (fun _ ↦ by norm_num) 0 η

theorem integrable_iccJeffreysPrior (q r : ℕ) [NeZero q] :
    Integrable (iccJeffreysPrior q r) := by
  rw [iccJeffreysPrior_eq_dirichletChartPDFReal]
  exact integrable_dirichletChartPDFReal (fun _ ↦ by norm_num) 0

@[simp] theorem integral_iccJeffreysPrior_eq_one (q r : ℕ) [NeZero q] :
    ∫ η : {ν : ColorState q r // ν ≠ 0} → ℝ, iccJeffreysPrior q r η = 1 := by
  rw [iccJeffreysPrior_eq_dirichletChartPDFReal]
  exact integral_dirichletChartPDFReal_eq_one (fun _ ↦ by norm_num) 0

theorem setIntegral_iccJeffreysPrior_eq_one (q r : ℕ) [NeZero q] :
    ∫ η in dirichletChartRegion (0 : ColorState q r), iccJeffreysPrior q r η = 1 := by
  have hcomp : ∀ η ∉ dirichletChartRegion (0 : ColorState q r), iccJeffreysPrior q r η = 0 :=
    fun _ hη ↦ iccJeffreysPrior_apply_of_notMem hη
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, integral_iccJeffreysPrior_eq_one]

/-! ### Section 5.3 & Appendix D.9: Exact Bayesian evidence of ICCs and MCMs -/

/-- Closed-form marginal likelihood (evidence) of a rank-$r$ ICC under Jeffreys' prior
(Section 5.3 Eq. `eq:evidenceICC`, Appendix D.9 Eq. `SM:eq:CM:LogEvidence`):
$P(\boldsymbol{D} \mid \mathcal{M}_{\mathrm{icc}}) =
\frac{\Gamma(q^r / 2)}{\Gamma(N + q^r / 2)}
\prod_{\boldsymbol{\nu} \in (\mathbb{Z}/q\mathbb{Z})^r}
\frac{\Gamma(k_{\boldsymbol{\nu}}(\boldsymbol{D}) + 1/2)}{\sqrt{\pi}}$. -/
noncomputable def iccEvidence {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) : ℝ :=
  (Real.Gamma ((q ^ r : ℝ) / 2) / Real.Gamma ((N : ℝ) + (q ^ r : ℝ) / 2)) *
    ∏ ν : ColorState q r,
      Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2) / Real.sqrt Real.pi

theorem iccEvidence_def {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    iccEvidence D =
      (Real.Gamma ((q ^ r : ℝ) / 2) / Real.Gamma ((N : ℝ) + (q ^ r : ℝ) / 2)) *
        ∏ ν : ColorState q r,
          Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
  rfl

theorem iccEvidence_pos {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    0 < iccEvidence D := by
  rw [iccEvidence_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqr : (0 : ℝ) < (q : ℝ) ^ r / 2 := by positivity
  have hN : (0 : ℝ) < (N : ℝ) + (q : ℝ) ^ r / 2 := by positivity
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos hqr) (Real.Gamma_pos_of_pos hN)) ?_
  exact Finset.prod_pos fun ν _ ↦ div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.sqrt_pos.mpr Real.pi_pos)

private lemma iccLikelihood_mul_jeffreysPrior_eq {q r N : ℕ} [NeZero q]
    (D : Fin N → ColorState q r) (η : {ν : ColorState q r // ν ≠ 0} → ℝ) :
    iccLikelihood D η * iccJeffreysPrior q r η =
      iccEvidence D *
        dirichletChartPDFReal (fun ν : ColorState q r ↦ (datasetStateCount D ν : ℝ) + 1 / 2)
          0 η := by
  classical
  let a : ColorState q r → ℝ := fun ν ↦ (datasetStateCount D ν : ℝ) + 1 / 2
  have ha : ∀ ν : ColorState q r, 0 < a ν := fun _ ↦ by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsum_a : (∑ ν : ColorState q r, a ν) = (N : ℝ) + (q ^ r : ℝ) / 2 := by
    simp_rw [a, Finset.sum_add_distrib, sum_half_colorState]
    have hcnt : (∑ ν : ColorState q r, (datasetStateCount D ν : ℝ)) = (N : ℝ) := by
      exact_mod_cast sum_datasetStateCount D
    rw [hcnt]
  by_cases hη : η ∈ dirichletChartRegion (0 : ColorState q r)
  · rw [iccLikelihood_eq_prod_counts, iccJeffreysPrior_of_mem hη,
      dirichletChartPDFReal_of_mem a hη]
    have hpos : ∀ α : ColorState q r, 0 < iccProb η α := iccProb_pos hη
    have hprod_p : (∏ α : ColorState q r, (iccProb η α) ^ datasetStateCount D α) *
        (∏ α : ColorState q r, (iccProb η α) ^ (-(1 / 2 : ℝ))) =
        (∏ ν : {ν : ColorState q r // ν ≠ 0}, η ν ^ (a ν.1 - 1)) *
          (1 - ∑ ν : {ν : ColorState q r // ν ≠ 0}, η ν) ^ (a 0 - 1) := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ α : ColorState q r,
          (iccProb η α) ^ datasetStateCount D α * (iccProb η α) ^ (-(1 / 2 : ℝ)) =
            (iccProb η α) ^ (a α - 1) := fun α ↦ by
        rw [← Real.rpow_natCast (iccProb η α) (datasetStateCount D α),
          ← Real.rpow_add (hpos α)]
        congr 1; dsimp [a]; ring
      simp_rw [hterm, Fintype.prod_eq_mul_prod_subtype_ne _ (0 : ColorState q r),
        iccProb_apply_zero, mul_comm ((1 - ∑ ν, η ν) ^ (a 0 - 1))]
      congr 1
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      rw [iccProb_apply_of_ne η ν.2]
    have hconst_eq : (iccModelVolume q r)⁻¹ =
        iccEvidence D * (Real.Gamma (∑ ν, a ν) / ∏ ν, Real.Gamma (a ν)) := by
      rw [iccEvidence_def, hsum_a, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hsqrt_pow : (Real.sqrt Real.pi) ^ (q ^ r) = Real.pi ^ ((q ^ r : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul Real.pi_pos.le]
        congr 1; push_cast; ring
      rw [hsqrt_pow, iccModelVolume_def]
      have hGprod : (∏ ν : ColorState q r, Real.Gamma (a ν)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ν _ ↦ (Real.Gamma_pos_of_pos (ha ν)).ne'
      have hGN : Real.Gamma ((N : ℝ) + (q : ℝ) ^ r / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGN2 : Real.Gamma ((2 * (N : ℝ) + (q : ℝ) ^ r) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hpi : Real.pi ^ ((q : ℝ) ^ r / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      change (Real.pi ^ ((q : ℝ) ^ r / 2) / Real.Gamma ((q : ℝ) ^ r / 2))⁻¹ =
        (Real.Gamma ((q : ℝ) ^ r / 2) / Real.Gamma ((N : ℝ) + (q : ℝ) ^ r / 2)) *
          ((∏ ν : ColorState q r, Real.Gamma (a ν)) / Real.pi ^ ((q : ℝ) ^ r / 2)) *
          (Real.Gamma ((N : ℝ) + (q : ℝ) ^ r / 2) / ∏ ν : ColorState q r, Real.Gamma (a ν))
      field_simp [hGprod, hGN, hGN2, hpi]
    calc (∏ α, iccProb η α ^ datasetStateCount D α) *
          ((iccModelVolume q r)⁻¹ * ∏ α, iccProb η α ^ (-(1 / 2 : ℝ)))
        = (iccModelVolume q r)⁻¹ *
            ((∏ α, iccProb η α ^ datasetStateCount D α) *
              ∏ α, iccProb η α ^ (-(1 / 2 : ℝ))) := by ring
      _ = (iccEvidence D * (Real.Gamma (∑ ν, a ν) / ∏ ν, Real.Gamma (a ν))) *
            ((∏ ν, η ν ^ (a ν.1 - 1)) * (1 - ∑ ν, η ν) ^ (a 0 - 1)) := by
          rw [hconst_eq, hprod_p]
      _ = iccEvidence D *
            ((Real.Gamma (∑ ν, a ν) / ∏ ν, Real.Gamma (a ν)) *
              (∏ ν, η ν ^ (a ν.1 - 1)) * (1 - ∑ ν, η ν) ^ (a 0 - 1)) := by ring
  · rw [iccJeffreysPrior_apply_of_notMem hη, dirichletChartPDFReal_of_notMem a hη,
      mul_zero, mul_zero]

/-- Derivation of `iccEvidence` by integrating `iccLikelihood D η * iccJeffreysPrior q r η` over
the open simplex `dirichletChartRegion 0` (Appendix D.9). -/
theorem iccEvidence_eq_integral {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    (∫ η in dirichletChartRegion (0 : ColorState q r),
        iccLikelihood D η * iccJeffreysPrior q r η) = iccEvidence D := by
  let a : ColorState q r → ℝ := fun ν ↦ (datasetStateCount D ν : ℝ) + 1 / 2
  have ha : ∀ ν : ColorState q r, 0 < a ν := fun _ ↦ by positivity
  have hint_eq : (fun η ↦ iccLikelihood D η * iccJeffreysPrior q r η) =
      fun η ↦ iccEvidence D * dirichletChartPDFReal a 0 η :=
    funext (iccLikelihood_mul_jeffreysPrior_eq D)
  rw [hint_eq]
  have hcomp : ∀ η ∉ dirichletChartRegion (0 : ColorState q r),
      iccEvidence D * dirichletChartPDFReal a 0 η = 0 := fun η hη ↦ by
    rw [dirichletChartPDFReal_of_notMem a hη, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, integral_const_mul,
    integral_dirichletChartPDFReal_eq_one ha 0, mul_one]

theorem iccEvidence_eq_full_integral {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    (∫ η : {ν : ColorState q r // ν ≠ 0} → ℝ,
        iccLikelihood D η * iccJeffreysPrior q r η) = iccEvidence D := by
  have hcomp : ∀ η ∉ dirichletChartRegion (0 : ColorState q r),
      iccLikelihood D η * iccJeffreysPrior q r η = 0 := fun _ hη ↦ by
    rw [iccJeffreysPrior_apply_of_notMem hη, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, iccEvidence_eq_integral]

/-- Observed-states form of the ICC evidence (`ppty:log-E:MCM` Eq. `eq:evidenceICC`,
Appendix D.9): dropping states with $k_{\boldsymbol{\nu}}(\boldsymbol{D}) = 0$ leaves the
product unchanged since $\Gamma(1/2)/\sqrt{\pi} = 1$. -/
theorem iccEvidence_eq_prod_observed {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    iccEvidence D =
      (Real.Gamma ((q ^ r : ℝ) / 2) / Real.Gamma ((N : ℝ) + (q ^ r : ℝ) / 2)) *
        ∏ ν ∈ Finset.image D Finset.univ,
          Real.Gamma ((datasetStateCount D ν : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
  classical
  rw [iccEvidence_def]
  congr 1
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun ν _ hnot ↦ ?_
  have hk0 : datasetStateCount D ν = 0 := by
    rw [datasetStateCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [hk0, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq,
    div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']

theorem iccEvidence_le_one {q r N : ℕ} [NeZero q] (D : Fin N → ColorState q r) :
    iccEvidence D ≤ 1 := by
  rw [← iccEvidence_eq_integral, ← setIntegral_iccJeffreysPrior_eq_one q r]
  refine setIntegral_mono_on ?_ (integrable_iccJeffreysPrior q r).integrableOn
    (measurableSet_dirichletChartRegion 0) fun η hη ↦ ?_
  · have hint_eq : (fun η ↦ iccLikelihood D η * iccJeffreysPrior q r η) =
        fun η ↦ iccEvidence D *
          dirichletChartPDFReal (fun ν : ColorState q r ↦ (datasetStateCount D ν : ℝ) + 1 / 2)
            0 η :=
      funext (iccLikelihood_mul_jeffreysPrior_eq D)
    rw [hint_eq]
    exact ((integrable_dirichletChartPDFReal (fun _ ↦ by positivity) 0).const_mul _).integrableOn
  · have hlik_le : iccLikelihood D η ≤ 1 := by
      rw [iccLikelihood_def]
      refine finset_prod_le_one_of_nonneg _ (fun i _ ↦ (iccProb_pos hη (D i)).le) fun i _ ↦ ?_
      have hsum := sum_iccProb η
      have hle := Finset.single_le_sum (fun α _ ↦ (iccProb_pos hη α).le) (Finset.mem_univ (D i))
      linarith
    exact mul_le_of_le_one_left (iccJeffreysPrior_nonneg q r η) hlik_le

/-! ### Basis independence and gauge invariance of MCM evidence (`ppty:log-E:MCM`) -/

theorem datasetStateCount_comp_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {N : ℕ} (e : α ≃ β) (D : Fin N → α) (y : β) :
    (Finset.univ.filter fun i : Fin N ↦ e (D i) = y).card =
      (Finset.univ.filter fun i : Fin N ↦ D i = e.symm y).card := by
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (e.eq_symm_apply).symm

/-- Invariance of `iccEvidence` under any state-space bijection
`e : ColorState q r₁ ≃ ColorState q r₂` when `r₁ = r₂`. -/
theorem iccEvidence_comp_equiv {q r₁ r₂ N : ℕ} [NeZero q] (hr : r₁ = r₂)
    (e : ColorState q r₁ ≃ ColorState q r₂) (D : Fin N → ColorState q r₁) :
    iccEvidence (fun i ↦ e (D i)) = iccEvidence D := by
  subst hr
  rw [iccEvidence_def, iccEvidence_def]
  congr 1
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  have hcnt : datasetStateCount (fun i ↦ e (D i)) (e ν) = datasetStateCount D ν := by
    simp [datasetStateCount_def, e.injective.eq_iff]
  rw [hcnt]

/-- Invariance of `datasetEntropy` under any state-space bijection. -/
theorem datasetEntropy_comp_equiv {q r₁ r₂ N : ℕ} [NeZero q]
    (e : ColorState q r₁ ≃ ColorState q r₂) (D : Fin N → ColorState q r₁) :
    datasetEntropy (fun i ↦ e (D i)) = datasetEntropy D := by
  rw [datasetEntropy_def, datasetEntropy_def, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hcnt : datasetStateCount (fun i ↦ e (D i)) (e ν) = datasetStateCount D ν := by
    simp [datasetStateCount_def, e.injective.eq_iff]
  simp only [empiricalProb_def, hcnt]

/-- Equivalence between the reduced coordinate spaces of two preferred bases mapping the same
complete component $C$ onto `completeBlock A₁` and `completeBlock A₂`. -/
theorem reducedColor_equiv_of_gtModel_completeBlock {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {C : Finset (InteractionVec q n)}
    {T₁ T₂ : GaugeTransform q n} {A₁ A₂ : Finset (Fin n)}
    (h1 : gtModel T₁ C = completeBlock A₁) (h2 : gtModel T₂ C = completeBlock A₂) :
    ∃ e : ColorState q A₁.card ≃ ColorState q A₂.card,
      ∀ α : ColorState q n,
        e (coordRestrict A₁ (gtColor T₁ α)) = coordRestrict A₂ (gtColor T₂ α) := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let mkLin : ∀ (T : GaugeTransform q n) (A : Finset (Fin n)),
      ColorState q n →ₗ[ZMod q] ColorState q A.card := fun T A ↦
    { toFun := fun α ↦ coordRestrict A (gtColor T α)
      map_add' := fun α β ↦ by ext i; simp [coordRestrict_apply, gtColor_add]
      map_smul' := fun c α ↦ by ext i; simp [coordRestrict_apply, gtColor_smul] }
  let L₁ := mkLin T₁ A₁
  let L₂ := mkLin T₂ A₂
  have hker_eq : ∀ (T : GaugeTransform q n) (A : Finset (Fin n)),
      gtModel T C = completeBlock A →
      LinearMap.ker (mkLin T A) =
        { toAddSubmonoid :=
            { carrier := {α : ColorState q n | ∀ μ ∈ C, colorDot α μ = 0}
              zero_mem' := fun μ _ ↦ colorDot_zero_left μ
              add_mem' := fun ha hb μ hμ ↦ by rw [colorDot_add_left, ha μ hμ, hb μ hμ, add_zero] }
          smul_mem' := fun c α hα μ hμ ↦ by
            have hc : colorDot (c • α) μ = c * colorDot α μ := by
              simp [colorDot_def, Finset.mul_sum, mul_assoc]
            rw [hc, hα μ hμ, mul_zero] } := by
    intro T A hTA
    ext α
    change mkLin T A α = 0 ↔ ∀ μ ∈ C, colorDot α μ = 0
    have hL_iff : mkLin T A α = 0 ↔ ∀ k ∈ A, gtColor T α k = 0 := by
      constructor
      · intro h0 k hk
        have hrg : k ∈ Set.range (A.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hk
        rcases hrg with ⟨i, rfl⟩
        have hi := congrFun h0 i
        dsimp only [mkLin, LinearMap.coe_mk, AddHom.coe_mk] at hi
        rw [coordRestrict_apply] at hi
        exact hi
      · intro hk; ext i
        dsimp only [mkLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [coordRestrict_apply]
        exact hk _ (A.orderEmbOfFin_mem rfl i)
    rw [hL_iff]
    constructor
    · intro hA μ hμ
      have hv : gtOpVec T μ ∈ completeBlock A := by
        rw [← hTA, mem_gtModel_iff, gtOpVec_inv_gtOpVec]; exact hμ
      rcases (mem_completeBlock_iff A (gtOpVec T μ)).mp hv with ⟨_, hsupp⟩
      rw [← colorDot_gtColor_gtOpVec T α μ, colorDot_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ A
      · rw [hA k hk, zero_mul]
      · have h0 : gtOpVec T μ k = 0 := by by_contra hne; exact hk (hsupp k hne)
        rw [h0, mul_zero]
    · intro hC k hk
      have hsing : (Pi.single k (1 : ZMod q) : InteractionVec q n) ∈ completeBlock A := by
        rw [mem_completeBlock_iff]
        have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
        refine ⟨fun h0 ↦ h10 (by simpa using congrFun h0 k), fun j hj ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hk
        · exfalso; exact hj (Pi.single_eq_of_ne hjk 1)
      rw [← hTA, mem_gtModel_iff] at hsing
      have h0 := hC _ hsing
      rw [← colorDot_gtColor_gtOpVec T α _, gtOpVec_gtOpVec_inv] at h0
      rw [colorDot_def] at h0
      have hsum : (∑ j : Fin n, gtColor T α j * (Pi.single k (1 : ZMod q) : InteractionVec q n) j) =
          gtColor T α k := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp
      exact hsum.symm.trans h0
  have hrange_top : ∀ (T : GaugeTransform q n) (A : Finset (Fin n)),
      LinearMap.range (mkLin T A) = ⊤ := fun T A ↦ by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨gtColor T⁻¹ (coordEmbed A y), ?_⟩
    change coordRestrict A (gtColor T (gtColor T⁻¹ (coordEmbed A y))) = y
    rw [gtColor_gtColor_inv, coordRestrict_coordEmbed]
  have hkers : LinearMap.ker L₁ = LinearMap.ker L₂ :=
    (hker_eq T₁ A₁ h1).trans (hker_eq T₂ A₂ h2).symm
  let e₁ : (ColorState q n ⧸ LinearMap.ker L₁) ≃ₗ[ZMod q] ColorState q A₁.card :=
    L₁.quotKerEquivRange.trans (LinearEquiv.ofTop (LinearMap.range L₁) (hrange_top T₁ A₁))
  let e₂ : (ColorState q n ⧸ LinearMap.ker L₂) ≃ₗ[ZMod q] ColorState q A₂.card :=
    L₂.quotKerEquivRange.trans (LinearEquiv.ofTop (LinearMap.range L₂) (hrange_top T₂ A₂))
  let e : ColorState q A₁.card ≃ₗ[ZMod q] ColorState q A₂.card :=
    e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hkers).trans e₂)
  refine ⟨e.toEquiv, fun α ↦ ?_⟩
  have h1_mk : e₁ (Submodule.Quotient.mk α) = L₁ α := rfl
  have h2_mk : e₂ (Submodule.Quotient.mk α) = L₂ α := rfl
  change e (L₁ α) = L₂ α
  dsimp only [e, LinearEquiv.trans_apply]
  rw [← h1_mk, e₁.symm_apply_apply]
  exact h2_mk

private lemma iccEvidence_reducedDataset_eq {q n N : ℕ} [NeZero q]
    {T₁ T₂ : GaugeTransform q n} {A₁ A₂ : Finset (Fin n)} (hA : A₁ = A₂)
    {D₁ D₂ : Fin N → ColorState q n} (h : ∀ i, gtColor T₁ (D₁ i) = gtColor T₂ (D₂ i)) :
    iccEvidence (reducedDataset T₁ A₁ D₁) = iccEvidence (reducedDataset T₂ A₂ D₂) := by
  subst hA
  congr 1
  ext i j
  rw [reducedDataset_def, reducedDataset_def]
  dsimp only
  rw [coordRestrict_apply, coordRestrict_apply, h i]

/-- Evidence of a rank-$r$ MCM in a given preferred basis `(T, block)` (Section 5.3, Eq.
`eq:evidenceMCM`):
$P(\boldsymbol{D} \mid \mathcal{M}) = q^{-N(n - r)} \prod_{C \in \mathrm{parts}}
P_C(\boldsymbol{D}'_C \mid \mathcal{M}'_C)$. -/
noncomputable def preferredBasisMCMEvidence {q n N : ℕ} [NeZero q]
    (parts : Finset (Finset (InteractionVec q n)))
    (T : GaugeTransform q n) (block : Finset (InteractionVec q n) → Finset (Fin n))
    (D : Fin N → ColorState q n) : ℝ :=
  (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) *
    ∏ C ∈ parts, iccEvidence (reducedDataset T (block C) D)

theorem preferredBasisMCMEvidence_def {q n N : ℕ} [NeZero q]
    (parts : Finset (Finset (InteractionVec q n)))
    (T : GaugeTransform q n) (block : Finset (InteractionVec q n) → Finset (Fin n))
    (D : Fin N → ColorState q n) :
    preferredBasisMCMEvidence parts T block D =
      (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) *
        ∏ C ∈ parts, iccEvidence (reducedDataset T (block C) D) := by
  rfl

/-- Independence of `preferredBasisMCMEvidence` from the choice of preferred basis `(T, block)`
(Section 5.3, Eq. `eq:evidenceMCM` & Section 6.1.2). -/
theorem preferredBasisMCMEvidence_indep {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))}
    {T₁ T₂ : GaugeTransform q n} {block₁ block₂ : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock₁ : ∀ C ∈ parts, (block₁ C).card = modelRank C ∧ gtModel T₁ C = completeBlock (block₁ C))
    (hblock₂ : ∀ C ∈ parts, (block₂ C).card = modelRank C ∧ gtModel T₂ C = completeBlock (block₂ C))
    (D : Fin N → ColorState q n) :
    preferredBasisMCMEvidence parts T₁ block₁ D = preferredBasisMCMEvidence parts T₂ block₂ D := by
  rw [preferredBasisMCMEvidence_def, preferredBasisMCMEvidence_def]
  congr 1
  refine Finset.prod_congr rfl fun C hC ↦ ?_
  rcases reducedColor_equiv_of_gtModel_completeBlock hq (hblock₁ C hC).2 (hblock₂ C hC).2 with
    ⟨e, he⟩
  have hred : reducedDataset T₂ (block₂ C) D = fun i ↦ e (reducedDataset T₁ (block₁ C) D i) := by
    ext i j
    rw [reducedDataset_def, reducedDataset_def]
    exact (congrFun (he (D i)) j).symm
  rw [hred]
  exact (iccEvidence_comp_equiv ((hblock₁ C hC).1.trans (hblock₂ C hC).1.symm) e
    (reducedDataset T₁ (block₁ C) D)).symm

/-- Canonical Bayesian evidence $P(\boldsymbol{D} \mid \mathcal{M})$ of a $q$-state spin model
$\mathcal{M}$ (for `IsMCM M` and $q \ge 2$, using any preferred basis of its unique ICC partition;
equal to $0$ otherwise). -/
noncomputable def mcmEvidence {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (M : Finset (InteractionVec q n)) (D : Fin N → ColorState q n) : ℝ := by
  classical
  exact if hM : IsMCM M then
    let parts := Classical.choose ((IsMCM_def M).mp hM)
    let hparts := Classical.choose_spec ((IsMCM_def M).mp hM)
    let T := Classical.choose (exists_preferredBasis_of_isMCMPartition hq hparts.1)
    let hpref := Classical.choose_spec (exists_preferredBasis_of_isMCMPartition hq hparts.1)
    let block := Classical.choose ((IsPreferredBasis_def T parts).mp hpref)
    preferredBasisMCMEvidence parts T block D
  else 0

/-- Characterization of `mcmEvidence` via any MCM partition `parts` of `M` and any preferred basis
`(T, block)` (`ppty:log-E:MCM`, Eq. `eq:evidenceMCM`), independent of all choices. -/
theorem mcmEvidence_eq_preferredBasis {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    {M : Finset (InteractionVec q n)} {parts : Finset (Finset (InteractionVec q n))}
    (hparts : IsMCMPartition parts) (hunion : parts.biUnion id = M)
    {T : GaugeTransform q n} {block : Finset (InteractionVec q n) → Finset (Fin n)}
    (hblock : ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C))
    (D : Fin N → ColorState q n) :
    mcmEvidence hq M D = preferredBasisMCMEvidence parts T block D := by
  have hM : IsMCM M := (IsMCM_def M).mpr ⟨parts, hparts, hunion⟩
  rw [mcmEvidence]
  split_ifs
  let parts₀ := Classical.choose ((IsMCM_def M).mp hM)
  have hparts₀ := Classical.choose_spec ((IsMCM_def M).mp hM)
  have huniq : parts₀ = parts :=
    IsMCMPartition.unique hq hparts₀.1 hparts (hparts₀.2.trans hunion.symm)
  let T₀ := Classical.choose (exists_preferredBasis_of_isMCMPartition hq hparts₀.1)
  have hpref₀ := Classical.choose_spec (exists_preferredBasis_of_isMCMPartition hq hparts₀.1)
  let block₀ := Classical.choose ((IsPreferredBasis_def T₀ parts₀).mp hpref₀)
  have hblock₀ := (Classical.choose_spec ((IsPreferredBasis_def T₀ parts₀).mp hpref₀)).2
  change preferredBasisMCMEvidence parts₀ T₀ block₀ D = preferredBasisMCMEvidence parts T block D
  have hblock₀' : ∀ C ∈ parts,
      (block₀ C).card = modelRank C ∧ gtModel T₀ C = completeBlock (block₀ C) := by
    intro C hC; exact hblock₀ C (huniq ▸ hC)
  have hsw : preferredBasisMCMEvidence parts₀ T₀ block₀ D =
      preferredBasisMCMEvidence parts T₀ block₀ D := by rw [huniq]
  rw [hsw]
  exact preferredBasisMCMEvidence_indep hq hblock₀' hblock D

theorem mcmEvidence_pos {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    {M : Finset (InteractionVec q n)} (hM : IsMCM M) (D : Fin N → ColorState q n) :
    0 < mcmEvidence hq M D := by
  rcases (IsMCM_def M).mp hM with ⟨parts, hparts, hunion⟩
  rcases exists_preferredBasis_of_isMCMPartition hq hparts with ⟨T, hpref⟩
  rcases (IsPreferredBasis_def T parts).mp hpref with ⟨block, _, hblock⟩
  rw [mcmEvidence_eq_preferredBasis hq hparts hunion hblock D, preferredBasisMCMEvidence_def]
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  exact mul_pos (by positivity) (Finset.prod_pos fun C _ ↦ iccEvidence_pos _)

theorem mcmEvidence_le_one {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    {M : Finset (InteractionVec q n)} (hM : IsMCM M) (D : Fin N → ColorState q n) :
    mcmEvidence hq M D ≤ 1 := by
  rcases (IsMCM_def M).mp hM with ⟨parts, hparts, hunion⟩
  rcases exists_preferredBasis_of_isMCMPartition hq hparts with ⟨T, hpref⟩
  rcases (IsPreferredBasis_def T parts).mp hpref with ⟨block, _, hblock⟩
  rw [mcmEvidence_eq_preferredBasis hq hparts hunion hblock D, preferredBasisMCMEvidence_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id))) := by
    have : 1 ≤ q := by omega
    exact_mod_cast Nat.one_le_pow _ _ this
  have hpref_le : (1 : ℝ) / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id))) ≤ 1 :=
    div_le_one_of_le₀ hq1 (by positivity)
  have hprod_le : (∏ C ∈ parts, iccEvidence (reducedDataset T (block C) D)) ≤ 1 :=
    finset_prod_le_one_of_nonneg _ (fun C _ ↦ (iccEvidence_pos _).le) fun C _ ↦
      iccEvidence_le_one _
  calc (1 / (q : ℝ) ^ (N * (n - modelRank (parts.biUnion id)))) *
        ∏ C ∈ parts, iccEvidence (reducedDataset T (block C) D)
      ≤ 1 * 1 := mul_le_mul hpref_le hprod_le (Finset.prod_nonneg fun C _ ↦ (iccEvidence_pos _).le)
        zero_le_one
    _ = 1 := one_mul 1

/-- Gauge invariance of MCM evidence: transforming both the data and the MCM by a gauge
transformation $T \in \mathcal{G}_q(n)$ leaves the model evidence strictly unchanged:
$P(\mathcal{T}[\boldsymbol{D}] \mid \mathcal{T}[\mathcal{M}]) =
P(\boldsymbol{D} \mid \mathcal{M})$. -/
theorem mcmEvidence_gtModel {q n N : ℕ} [NeZero q] (hq : 2 ≤ q) (T : GaugeTransform q n)
    {M : Finset (InteractionVec q n)} (hM : IsMCM M) (D : Fin N → ColorState q n) :
    mcmEvidence hq (gtModel T M) (gtDataset T D) = mcmEvidence hq M D := by
  classical
  rcases (IsMCM_def M).mp hM with ⟨parts, hparts, hunion⟩
  rcases exists_preferredBasis_of_isMCMPartition hq hparts with ⟨Tstar, hpref⟩
  rcases (IsPreferredBasis_def Tstar parts).mp hpref with ⟨block, _, hblock⟩
  have hgt := hparts.gtModel T
  let parts' := parts.image (gtModel T)
  let block' : Finset (InteractionVec q n) → Finset (Fin n) := fun C' ↦ block (gtModel T⁻¹ C')
  have hblock' : ∀ C' ∈ parts',
      (block' C').card = modelRank C' ∧ gtModel (T⁻¹ * Tstar) C' = completeBlock (block' C') := by
    intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    have hinv : gtModel T⁻¹ (gtModel T C) = C := gtModel_inv_gtModel T C
    refine ⟨?_, ?_⟩
    · dsimp [block']; rw [hinv, modelRank_gtModel]; exact (hblock C hC).1
    · dsimp [block']; rw [hinv, gtModel_mul, gtModel_inv_gtModel]; exact (hblock C hC).2
  have hunion' : parts'.biUnion id = gtModel T M := by rw [hgt.2.1, hunion]
  rw [mcmEvidence_eq_preferredBasis hq hparts hunion hblock D,
    mcmEvidence_eq_preferredBasis hq hgt.1 hunion' hblock' (gtDataset T D),
    preferredBasisMCMEvidence_def, preferredBasisMCMEvidence_def, hgt.2.1, modelRank_gtModel]
  congr 1
  rw [Finset.prod_image (fun C₁ _ C₂ _ h ↦ by
    have := congrArg (gtModel T⁻¹) h; simpa using this)]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  exact iccEvidence_reducedDataset_eq (by dsimp [block']; rw [gtModel_inv_gtModel]) fun i ↦ by
    rw [gtDataset_apply, gtColor_mul, gtColor_inv_gtColor]

/-! ### Section 5.4: Stochastic complexity of discrete data (`COMP_MCM`) -/

/-- The empty operator set is trivially an MCM (`parts = ∅`), representing the uniform model. -/
theorem isMCM_empty {q n : ℕ} : IsMCM (∅ : Finset (InteractionVec q n)) := by
  rw [IsMCM_def]
  refine ⟨∅, ?_, rfl⟩
  rw [IsMCMPartition_def]
  refine ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
  rw [IsIndependentComponents_def]
  refine ⟨fun _ ↦ ∅, ?_⟩
  rw [IsIndependentWithBases_def, Finset.coe_empty]
  refine ⟨Set.pairwise_empty _, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Stochastic complexity of a discrete dataset within the family of MCMs (Section 5.4,
Definition "Complexity of the data"):
$\mathrm{COMP}_{\mathrm{MCM}}(\boldsymbol{D}) =
-\max_{\mathcal{M} \in \mathrm{MCM}} \log P(\boldsymbol{D} \mid \mathcal{M})$. -/
noncomputable def dataMCMComplexity {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (D : Fin N → ColorState q n) : ℝ := by
  classical
  exact -(Finset.univ.filter fun M : Finset (InteractionVec q n) ↦ IsMCM M).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMCM_empty⟩⟩
    (fun M ↦ Real.log (mcmEvidence hq M D))

theorem neg_log_mcmEvidence_ge_dataMCMComplexity {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (D : Fin N → ColorState q n) {M : Finset (InteractionVec q n)} (hM : IsMCM M) :
    dataMCMComplexity hq D ≤ -Real.log (mcmEvidence hq M D) := by
  classical
  rw [dataMCMComplexity]
  exact neg_le_neg (Finset.le_sup' (fun M ↦ Real.log (mcmEvidence hq M D))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩))

theorem exists_mcm_attaining_dataMCMComplexity {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (D : Fin N → ColorState q n) :
    ∃ M : Finset (InteractionVec q n), IsMCM M ∧
      -Real.log (mcmEvidence hq M D) = dataMCMComplexity hq D := by
  classical
  let s := Finset.univ.filter fun M : Finset (InteractionVec q n) ↦ IsMCM M
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMCM_empty⟩⟩
  rcases Finset.exists_mem_eq_sup' hne (fun M ↦ Real.log (mcmEvidence hq M D)) with
    ⟨M, hMs, hmax⟩
  refine ⟨M, (Finset.mem_filter.mp hMs).2, ?_⟩
  rw [dataMCMComplexity, ← hmax]

theorem dataMCMComplexity_nonneg {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (D : Fin N → ColorState q n) :
    0 ≤ dataMCMComplexity hq D := by
  rcases exists_mcm_attaining_dataMCMComplexity hq D with ⟨M, hM, hEq⟩
  rw [← hEq, neg_nonneg]
  exact Real.log_nonpos (mcmEvidence_pos hq hM D).le (mcmEvidence_le_one hq hM D)

/-- Gauge invariance of data stochastic complexity:
$\mathrm{COMP}_{\mathrm{MCM}}(\mathcal{T}[\boldsymbol{D}]) =
\mathrm{COMP}_{\mathrm{MCM}}(\boldsymbol{D})$. -/
theorem dataMCMComplexity_gtDataset {q n N : ℕ} [NeZero q] (hq : 2 ≤ q)
    (T : GaugeTransform q n) (D : Fin N → ColorState q n) :
    dataMCMComplexity hq (gtDataset T D) = dataMCMComplexity hq D := by
  apply le_antisymm
  · rcases exists_mcm_attaining_dataMCMComplexity hq D with ⟨M, hM, hEq⟩
    have hgtM : IsMCM (gtModel T M) := by
      rcases (IsMCM_def M).mp hM with ⟨parts, hparts, rfl⟩
      exact (IsMCM_def _).mpr
        ⟨parts.image (gtModel T), (hparts.gtModel T).1, (hparts.gtModel T).2.1⟩
    calc dataMCMComplexity hq (gtDataset T D)
        ≤ -Real.log (mcmEvidence hq (gtModel T M) (gtDataset T D)) :=
          neg_log_mcmEvidence_ge_dataMCMComplexity hq (gtDataset T D) hgtM
      _ = -Real.log (mcmEvidence hq M D) := by rw [mcmEvidence_gtModel hq T hM D]
      _ = dataMCMComplexity hq D := hEq
  · rcases exists_mcm_attaining_dataMCMComplexity hq (gtDataset T D) with ⟨M', hM', hEq⟩
    have hgtM' : IsMCM (gtModel T⁻¹ M') := by
      rcases (IsMCM_def M').mp hM' with ⟨parts, hparts, rfl⟩
      exact (IsMCM_def _).mpr
        ⟨parts.image (gtModel T⁻¹), (hparts.gtModel T⁻¹).1, (hparts.gtModel T⁻¹).2.1⟩
    have hD : gtDataset T⁻¹ (gtDataset T D) = D := by
      ext i j; simp [gtDataset_apply]
    calc dataMCMComplexity hq D
        ≤ -Real.log (mcmEvidence hq (gtModel T⁻¹ M') D) :=
          neg_log_mcmEvidence_ge_dataMCMComplexity hq D hgtM'
      _ = -Real.log (mcmEvidence hq (gtModel T⁻¹ M') (gtDataset T⁻¹ (gtDataset T D))) := by rw [hD]
      _ = -Real.log (mcmEvidence hq M' (gtDataset T D)) := by rw [mcmEvidence_gtModel hq T⁻¹ hM']
      _ = dataMCMComplexity hq (gtDataset T D) := hEq

end Papers.arxiv_2606_03429
