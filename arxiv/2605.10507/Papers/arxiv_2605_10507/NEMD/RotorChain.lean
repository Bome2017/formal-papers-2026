module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.NEMD.ErrorAndSynthetic

import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Bulk-Driven Rotor Chain Synthetic Forcing (§4.2)

This module formalizes the bulk-driven rotor chain example of Section 4.2
(`\label{subsec:synth_for}`, lines 1088–1128) of `arXiv:2605.10507`:

1. Rotor chain potential `rotorChainPotential` and periodic reference measure `rotorRefMeasure`.
2. Bulk-driven perturbation `rotorBulkPerturbation`, exact conjugate response
   `rotorBulkConjugate` (`integral_rotorBulkPerturbation_canonicalPhase`) on
   `canonicalPhaseMeasure` (`2 / ((N - 1) T) J_n`), and Green–Kubo identity
   `rotorBulkGreenKubo_eq` (`2 T κ_n`).
3. Extra bulk thermostat `rotorExtraThermostat`
   (`integral_rotorExtraThermostat_canonicalPhase_eq_zero`), the `T = 0.3`, `N = 20` witness
   `rotorBulkGreenKubo_discrepancy_at_pointThree`, and the L1114 literal-operator witness
   `rotorExtraThermostat_literal_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2605_10507

section RotorChainSynthetic

/-- Potential energy `V(q) = ∑_{k=1}^{N-1} rotorPotential(q_{k+1} - q_k)` of the free-boundary
`N`-rotor chain (boundary ghost bonds vanish since `rotorPotential 0 = 0`). -/
noncomputable def rotorChainPotential (N : ℕ) (q : Fin N → ℝ) : ℝ :=
  ∑ k : Fin (N - 1), rotorPotential (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩)

lemma rotorChainPotential_def (N : ℕ) :
    rotorChainPotential N = fun q ↦
      ∑ k : Fin (N - 1), rotorPotential (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) := rfl

@[simp, grind =]
lemma rotorChainPotential_apply (N : ℕ) (q : Fin N → ℝ) :
    rotorChainPotential N q =
      ∑ k : Fin (N - 1), rotorPotential (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) := rfl

lemma rotorChainPotential_nonneg (N : ℕ) (q : Fin N → ℝ) :
    0 ≤ rotorChainPotential N q :=
  Finset.sum_nonneg fun _ _ ↦ rotorPotential_nonneg _

lemma continuous_rotorChainPotential (N : ℕ) :
    Continuous (rotorChainPotential N) := by
  rw [rotorChainPotential_def]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact (contDiff_rotorPotential.continuous).comp
    ((continuous_apply _).sub (continuous_apply _))

/-- Compact periodic configuration reference measure on `[0, 2π]^N` for the rotor chain. -/
noncomputable def rotorRefMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi))

lemma isFiniteMeasure_rotorRefMeasure (N : ℕ) : IsFiniteMeasure (rotorRefMeasure N) := by
  refine ⟨?_⟩
  rw [rotorRefMeasure, Measure.restrict_apply_univ]
  change (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)) < ⊤
  rw [Measure.pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

lemma rotorRefMeasure_ne_zero (N : ℕ) : rotorRefMeasure N ≠ 0 := by
  intro h0
  let s : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)
  have hpos : 0 < (volume : Measure (Fin N → ℝ)) s := by
    change 0 < (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) s
    rw [Measure.pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hs0 : rotorRefMeasure N s = 0 := by rw [h0]; simp
  rw [rotorRefMeasure, Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    Set.inter_self] at hs0
  exact hpos.ne' hs0

lemma integrable_canonicalPositionDensity_rotor (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (canonicalPositionDensity β (rotorChainPotential N)) (rotorRefMeasure N) := by
  have : IsFiniteMeasure (rotorRefMeasure N) := isFiniteMeasure_rotorRefMeasure N
  have hmeas : Measurable (canonicalPositionDensity β (rotorChainPotential N)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_rotorChainPotential N))).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
  rw [canonicalPositionDensity_apply, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [rotorChainPotential_nonneg N q]

/-- Bulk-driven perturbation generator
`L̃_bulk φ(q, p) = -(N - 1)⁻¹ ∑_{k=2}^N v'(q_k - q_{k-1}) (∂_{p_k} + ∂_{p_{k-1}}) φ(q, p)`. -/
noncomputable def rotorBulkPerturbation (N : ℕ) (v : ℝ → ℝ)
    (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (q p : Fin N → ℝ) : ℝ :=
  -(1 / ((N : ℝ) - 1)) * ∑ k : Fin (N - 1),
    deriv v (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) *
      (coordPartial ⟨k.1 + 1, by omega⟩ (fun p' ↦ φ q p') p +
        coordPartial ⟨k.1, by omega⟩ (fun p' ↦ φ q p') p)

lemma rotorBulkPerturbation_def (N : ℕ) (v : ℝ → ℝ) (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    rotorBulkPerturbation N v φ = fun q p ↦
      -(1 / ((N : ℝ) - 1)) * ∑ k : Fin (N - 1),
        deriv v (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) *
          (coordPartial ⟨k.1 + 1, by omega⟩ (fun p' ↦ φ q p') p +
            coordPartial ⟨k.1, by omega⟩ (fun p' ↦ φ q p') p) := rfl

@[simp, grind =]
lemma rotorBulkPerturbation_apply (N : ℕ) (v : ℝ → ℝ)
    (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (q p : Fin N → ℝ) :
    rotorBulkPerturbation N v φ q p =
      -(1 / ((N : ℝ) - 1)) * ∑ k : Fin (N - 1),
        deriv v (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) *
          (coordPartial ⟨k.1 + 1, by omega⟩ (fun p' ↦ φ q p') p +
            coordPartial ⟨k.1, by omega⟩ (fun p' ↦ φ q p') p) := rfl

/-- Exact conjugate response `S_bulk(q, p) = 2 / ((N - 1) T) * J_N(q, p)`. -/
noncomputable def rotorBulkConjugate (N : ℕ) (T : ℝ) (v : ℝ → ℝ) (q p : Fin N → ℝ) : ℝ :=
  (2 / (((N : ℝ) - 1) * T)) * totalChainCurrent N v q p

lemma rotorBulkConjugate_def (N : ℕ) (T : ℝ) (v : ℝ → ℝ) :
    rotorBulkConjugate N T v = fun q p ↦
      (2 / (((N : ℝ) - 1) * T)) * totalChainCurrent N v q p := rfl

@[simp, grind =]
lemma rotorBulkConjugate_apply (N : ℕ) (T : ℝ) (v : ℝ → ℝ) (q p : Fin N → ℝ) :
    rotorBulkConjugate N T v q p =
      (2 / (((N : ℝ) - 1) * T)) * totalChainCurrent N v q p := rfl

private lemma momentumGaussianMeasure_unitMass_eq_gaussianRefMeasure {N : ℕ} {T : ℝ} (hT : 0 < T) :
    momentumGaussianMeasure T⁻¹ (fun _ : Fin N ↦ 1) = gaussianRefMeasure (Fin N) T.toNNReal := by
  have hm_pos : ∀ _ : Fin N, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hT_nn : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  have hT_coe : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
  rw [momentumGaussianMeasure_eq_withDensity (inv_pos.mpr hT) hm_pos,
    gaussianRefMeasure_eq_withDensity hT_nn]
  congr 1 with p
  rw [gaussianRefDensity_apply]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, hT_coe, one_div, inv_inv, Finset.prod_mul_distrib,
    ← Real.exp_sum, kineticEnergy_apply, div_one]
  congr 2
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hTne : T ≠ 0 := hT.ne'
  field_simp

/-- **Exact `L²(μ)` conjugate response of bulk forcing**: `∫ L̃_bulk φ dμ = ∫ φ S_bulk dμ`
with `S_bulk = 2 / ((N - 1) T) * J_N`. -/
theorem integral_rotorBulkPerturbation_canonicalPhase {N : ℕ} (hN : 1 < N) {T : ℝ} (hT : 0 < T)
    (v : ℝ → ℝ) {V : (Fin N → ℝ) → ℝ} {refPos : Measure (Fin N → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity T⁻¹ V) refPos)
    {φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ}
    (hφ_adm : ∀ q, IsAdmissibleObservable (fun p ↦ φ (q, p)))
    (hφ_int : Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      rotorBulkPerturbation N v (fun q p ↦ φ (q, p)) x.1 x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos))
    (hφS_int : Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      φ x * rotorBulkConjugate N T v x.1 x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos)) :
    ∫ x, rotorBulkPerturbation N v (fun q p ↦ φ (q, p)) x.1 x.2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos) =
      ∫ x, φ x * rotorBulkConjugate N T v x.1 x.2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos) := by
  have hm_pos : ∀ _ : Fin N, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hprod := prod_canonicalPosition_momentumGaussian_eq_canonicalPhase (inv_pos.mpr hT) hm_pos
    href hV_int
  have hmom := momentumGaussianMeasure_unitMass_eq_gaussianRefMeasure (N := N) hT
  have hν_prob : IsProbabilityMeasure (canonicalPositionMeasure T⁻¹ V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure T⁻¹ href hV_int
  rw [← hprod, hmom] at hφ_int hφS_int ⊢
  rw [integral_prod _ hφ_int, integral_prod _ hφS_int]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  let μp := gaussianRefMeasure (Fin N) T.toNNReal
  have hT_nn : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  have hT_coe : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
  have hstein (j : Fin N) :
      ∫ p, coordPartial j (fun p' ↦ φ (q, p')) p ∂μp = T⁻¹ * ∫ p, p j * φ (q, p) ∂μp := by
    have hst := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure
      (ι := Fin N) j T.toNNReal
      (fun p ↦ (hφ_adm q).contDiff.differentiable (by simp) |>.comp
        (differentiable_update_coord p j))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T.toNNReal
        ((hφ_adm q).coordPartial_contDiff_and_poly j).1.continuous
        ((hφ_adm q).coordPartial_contDiff_and_poly j).2.1)
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T.toNNReal
        ((continuous_apply j).mul (hφ_adm q).contDiff.continuous)
        ((isAdmissibleObservable_eval j).hasPolynomialGrowth.mul (hφ_adm q).hasPolynomialGrowth))
    rw [hT_coe] at hst
    have hmul := congrArg (T⁻¹ * ·) hst
    rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at hmul; exact hmul.symm
  have hint_cp (j : Fin N) : Integrable (fun p ↦ coordPartial j (fun p' ↦ φ (q, p')) p) μp :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth T.toNNReal
      ((hφ_adm q).coordPartial_contDiff_and_poly j).1.continuous
      ((hφ_adm q).coordPartial_contDiff_and_poly j).2.1
  have hint_eval (j : Fin N) : Integrable (fun p ↦ p j * φ (q, p)) μp :=
    integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth T.toNNReal
      ((continuous_apply j).mul (hφ_adm q).contDiff.continuous).measurable
      ((isAdmissibleObservable_eval j).hasPolynomialGrowth.mul (hφ_adm q).hasPolynomialGrowth)
  have hL_int :
      ∫ p, rotorBulkPerturbation N v (fun q' p' ↦ φ (q', p')) q p ∂μp =
        -(1 / ((N : ℝ) - 1)) * ∑ k : Fin (N - 1),
          deriv v (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) *
            (T⁻¹ * ∫ p, (p ⟨k.1 + 1, by omega⟩ + p ⟨k.1, by omega⟩) * φ (q, p) ∂μp) := by
    simp_rw [rotorBulkPerturbation_apply]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hint_cp ⟨k.1 + 1, by omega⟩).add (hint_cp ⟨k.1, by omega⟩)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_add (hint_cp ⟨k.1 + 1, by omega⟩) (hint_cp ⟨k.1, by omega⟩),
      hstein ⟨k.1 + 1, by omega⟩, hstein ⟨k.1, by omega⟩, ← mul_add,
      ← integral_add (f := fun p ↦ p ⟨k.1 + 1, by omega⟩ * φ (q, p))
        (g := fun p ↦ p ⟨k.1, by omega⟩ * φ (q, p))
        (hint_eval ⟨k.1 + 1, by omega⟩) (hint_eval ⟨k.1, by omega⟩)]
    simp_rw [← add_mul]
  have hR_int :
      ∫ p, φ (q, p) * rotorBulkConjugate N T v q p ∂μp =
        (2 / (((N : ℝ) - 1) * T)) * ∑ k : Fin (N - 1),
          (-(1 / 2 : ℝ) * deriv v (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩)) *
            ∫ p, (p ⟨k.1 + 1, by omega⟩ + p ⟨k.1, by omega⟩) * φ (q, p) ∂μp := by
    have hfun : (fun p ↦ φ (q, p) * rotorBulkConjugate N T v q p) =
        fun p ↦ (2 / (((N : ℝ) - 1) * T)) * ∑ k : Fin (N - 1),
          (-(1 / 2 : ℝ) * deriv v (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩)) *
            ((p ⟨k.1 + 1, by omega⟩ + p ⟨k.1, by omega⟩) * φ (q, p)) := by
      ext p; rw [rotorBulkConjugate_apply, totalChainCurrent_apply, ← mul_assoc,
        mul_comm (φ (q, p)), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change φ (q, p) * chainEnergyCurrent v q p k = _
      rw [chainEnergyCurrent_apply]; ring
    rw [hfun, integral_const_mul]; congr 1
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (((hint_eval ⟨k.1 + 1, by omega⟩).add (hint_eval ⟨k.1, by omega⟩)).congr
        (.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  change (∫ p, rotorBulkPerturbation N v (fun q p ↦ φ (q, p)) q p ∂μp) =
    ∫ p, φ (q, p) * rotorBulkConjugate N T v q p ∂μp
  rw [hL_int, hR_int, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [hT.ne', hN1]

/-- **Green–Kubo formula for the bulk-driven atom chain**: `α_{N,bulk} = 2 T κ_N`. -/
theorem rotorBulkGreenKubo_eq {N : ℕ} (hN : 1 < N) {T : ℝ} (hT : 0 < T) (I_corr : ℝ) :
    let κ_N : ℝ := (((N : ℝ) - 1) * T ^ 2)⁻¹ * I_corr
    let α_bulk : ℝ := (2 / (((N : ℝ) - 1) * T)) * I_corr
    α_bulk = 2 * T * κ_N := by
  intro κ_N α_bulk
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  dsimp only [κ_N, α_bulk]; field_simp [hT.ne', hN1]

/-- **Bulk-thermostat extra synthetic forcing (`L_extra`)**:
`∑_{i=2}^{N-1} (-p_i ∂_{p_i} + T ∂_{p_i}^2)` on bulk atoms `0 < i.1` and `i.1 + 1 < N`. -/
noncomputable def rotorExtraThermostat (N : ℕ) (T : ℝ)
    (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (q p : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N,
    if 0 < i.1 ∧ i.1 + 1 < N then coordOrnsteinUhlenbeck i T (fun p' ↦ φ q p') p else 0

lemma rotorExtraThermostat_def (N : ℕ) (T : ℝ) (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    rotorExtraThermostat N T φ = fun q p ↦ ∑ i : Fin N,
      if 0 < i.1 ∧ i.1 + 1 < N then coordOrnsteinUhlenbeck i T (fun p' ↦ φ q p') p else 0 := rfl

@[simp, grind =]
lemma rotorExtraThermostat_apply (N : ℕ) (T : ℝ) (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (q p : Fin N → ℝ) :
    rotorExtraThermostat N T φ q p = ∑ i : Fin N,
      if 0 < i.1 ∧ i.1 + 1 < N then coordOrnsteinUhlenbeck i T (fun p' ↦ φ q p') p else 0 := rfl

/-- **Bulk-thermostat synthetic invariance (`L_extra* 1 = 0`)** on `canonicalPhaseMeasure`. -/
theorem integral_rotorExtraThermostat_canonicalPhase_eq_zero {N : ℕ} {T : ℝ} (hT : 0 < T)
    {V : (Fin N → ℝ) → ℝ} {refPos : Measure (Fin N → ℝ)} [SFinite refPos]
    (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity T⁻¹ V) refPos)
    {φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ}
    (hφ_adm : ∀ q, IsAdmissibleObservable (fun p ↦ φ (q, p)))
    (hφ_int : Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      rotorExtraThermostat N T (fun q p ↦ φ (q, p)) x.1 x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos)) :
    ∫ x, rotorExtraThermostat N T (fun q p ↦ φ (q, p)) x.1 x.2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos) = 0 := by
  have hm_pos : ∀ _ : Fin N, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hprod := prod_canonicalPosition_momentumGaussian_eq_canonicalPhase (inv_pos.mpr hT) hm_pos
    href hV_int
  have hmom := momentumGaussianMeasure_unitMass_eq_gaussianRefMeasure (N := N) hT
  have hν_prob : IsProbabilityMeasure (canonicalPositionMeasure T⁻¹ V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure T⁻¹ href hV_int
  rw [← hprod, hmom] at hφ_int ⊢
  rw [integral_prod _ hφ_int]
  have hzero (q : Fin N → ℝ) :
      ∫ p, rotorExtraThermostat N T (fun q' p' ↦ φ (q', p')) q p
        ∂(gaussianRefMeasure (Fin N) T.toNNReal) = 0 := by
    let μp := gaussianRefMeasure (Fin N) T.toNNReal
    have hT_coe : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
    have hou (i : Fin N) := by
      simpa only [hT_coe] using
        integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (ι := Fin N) i T.toNNReal
          (hφ_adm q)
    simp_rw [rotorExtraThermostat_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ by
      split_ifs
      · exact (hou i).1
      · exact integrable_zero _ _ _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs
    · exact (hou i).2
    · exact integral_zero _ _
  simp_rw [hzero, integral_zero]

private lemma isAdmissibleObservable_linearSum {N : ℕ} (a : Fin N → ℝ) :
    IsAdmissibleObservable (fun p : Fin N → ℝ ↦ ∑ j : Fin N, a j * p j) := by
  have hind : ∀ s : Finset (Fin N),
      IsAdmissibleObservable (fun p : Fin N → ℝ ↦ ∑ j ∈ s, a j * p j) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isAdmissibleObservable_const (E := Fin N → ℝ) 0
    | @insert j s hj ih =>
      have hfn : (fun p : Fin N → ℝ ↦ ∑ m ∈ insert j s, a m * p m) =
          fun p ↦ a j * p j + ∑ m ∈ s, a m * p m := funext fun p ↦ Finset.sum_insert hj
      rw [hfn]; exact ((isAdmissibleObservable_eval j).const_mul (a j)).add ih
  exact hind Finset.univ

private lemma integral_sq_linear_gaussianRefMeasure {N : ℕ} {T : ℝ} (hT : 0 < T)
    (a : Fin N → ℝ) :
    ∫ p : Fin N → ℝ, (∑ j : Fin N, a j * p j) ^ 2 ∂(gaussianRefMeasure (Fin N) T.toNNReal) =
      T * ∑ j : Fin N, (a j) ^ 2 := by
  let μp := gaussianRefMeasure (Fin N) T.toNNReal
  let f : (Fin N → ℝ) → ℝ := fun p ↦ ∑ j : Fin N, a j * p j
  have hT_nn : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  have hT_coe : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
  have hadm := isAdmissibleObservable_linearSum a
  have hcp (i : Fin N) (p : Fin N → ℝ) : coordPartial i f p = a i := by
    rw [coordPartial_eq_deriv_update]
    have hlin : (fun t : ℝ ↦ f (Function.update p i t)) =
        fun t ↦ a i * t + ∑ j ∈ Finset.univ.erase i, a j * p j := by
      ext t; dsimp only [f]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j * Function.update p i t j)
        (Finset.mem_univ i), Function.update_self]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hlin]
    have h1 : HasDerivAt (fun t : ℝ ↦ a i * t) (a i) (p i) := by
      simpa only [mul_one] using (hasDerivAt_id' (p i)).const_mul (a i)
    exact (h1.add_const _).deriv
  have hstein (i : Fin N) : ∫ p, p i * f p ∂μp = T * a i := by
    have hst := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure
      (ι := Fin N) i T.toNNReal
      (fun p ↦ hadm.contDiff.differentiable (by simp) |>.comp (differentiable_update_coord p i))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T.toNNReal
        (hadm.coordPartial_contDiff_and_poly i).1.continuous
        (hadm.coordPartial_contDiff_and_poly i).2.1)
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T.toNNReal
        ((continuous_apply i).mul hadm.contDiff.continuous)
        ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hadm.hasPolynomialGrowth))
    rw [hT_coe] at hst
    change ∫ p, p i * f p ∂μp = T * ∫ p, coordPartial i f p ∂μp at hst
    rw [hst, show (fun p ↦ coordPartial i f p) = fun _ ↦ a i from funext (hcp i),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_eval (i : Fin N) : Integrable (fun p ↦ a i * (p i * f p)) μp :=
    (integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth T.toNNReal
      ((continuous_apply i).mul hadm.contDiff.continuous).measurable
      ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul hadm.hasPolynomialGrowth)).const_mul
      _
  have hsq : (fun p ↦ (f p) ^ 2) = fun p ↦ ∑ i : Fin N, a i * (p i * f p) := by
    ext p; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, integral_finsetSum Finset.univ fun i _ ↦ hint_eval i]
  simp_rw [integral_const_mul, hstein, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma deriv_rotorPotential_eq (r : ℝ) : deriv rotorPotential r = Real.sin r := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (0 - (-Real.sin r)) r :=
    (hasDerivAt_const r (1 : ℝ)).fun_sub (Real.hasDerivAt_cos r)
  rw [zero_sub, neg_neg] at hd
  exact hd.deriv

private noncomputable def rotorCurrentCoeff (N : ℕ) (q : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin (N - 1),
    -((if (⟨k.1, by omega⟩ : Fin N) = j then (1 : ℝ) else 0) +
      (if (⟨k.1 + 1, by omega⟩ : Fin N) = j then (1 : ℝ) else 0)) / 2 *
      Real.sin (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩)

private lemma totalChainCurrent_rotor_eq (N : ℕ) (q p : Fin N → ℝ) :
    totalChainCurrent N rotorPotential q p = ∑ j : Fin N, rotorCurrentCoeff N q j * p j := by
  simp only [totalChainCurrent_apply, chainEnergyCurrent_apply, deriv_rotorPotential_eq,
    rotorCurrentCoeff]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit (j : Fin N) :
      -((if (⟨k.1, by omega⟩ : Fin N) = j then (1 : ℝ) else 0) +
        (if (⟨k.1 + 1, by omega⟩ : Fin N) = j then (1 : ℝ) else 0)) / 2 *
        Real.sin (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) * p j =
      (if j = ⟨k.1, by omega⟩ then
        -(1 / 2 : ℝ) * Real.sin (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) * p j else 0) +
      (if j = ⟨k.1 + 1, by omega⟩ then
        -(1 / 2 : ℝ) * Real.sin (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) * p j else 0) := by
    by_cases h1 : (⟨k.1, by omega⟩ : Fin N) = j <;>
      by_cases h2 : (⟨k.1 + 1, by omega⟩ : Fin N) = j
    · simp only [eq_true h1, eq_true h2, eq_true h1.symm, eq_true h2.symm, ite_true]; ring
    · simp only [eq_true h1, eq_false h2, eq_true h1.symm, eq_false (Ne.symm h2),
        ite_true, ite_false]; ring
    · simp only [eq_false h1, eq_true h2, eq_false (Ne.symm h1), eq_true h2.symm,
        ite_true, ite_false]; ring
    · simp only [eq_false h1, eq_false h2, eq_false (Ne.symm h1), eq_false (Ne.symm h2),
        ite_false]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma rotorPhaseMeasure_setup (N : ℕ) {T : ℝ} (hT : 0 < T) :
    IsFiniteMeasure (rotorRefMeasure N) ∧
      rotorRefMeasure N ≠ 0 ∧
      Integrable (canonicalPositionDensity T⁻¹ (rotorChainPotential N)) (rotorRefMeasure N) ∧
      IsProbabilityMeasure
        (canonicalPositionMeasure T⁻¹ (rotorChainPotential N) (rotorRefMeasure N)) ∧
      IsProbabilityMeasure
        (canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
          (rotorRefMeasure N)) ∧
      (canonicalPositionMeasure T⁻¹ (rotorChainPotential N) (rotorRefMeasure N)).prod
          (gaussianRefMeasure (Fin N) T.toNNReal) =
        canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
          (rotorRefMeasure N) := by
  have hfin : IsFiniteMeasure (rotorRefMeasure N) := isFiniteMeasure_rotorRefMeasure N
  have hβ : 0 < T⁻¹ := inv_pos.mpr hT
  have href := rotorRefMeasure_ne_zero N
  have hV_int := integrable_canonicalPositionDensity_rotor N hβ.le
  have hm_pos : ∀ _ : Fin N, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hprod_eq := prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm_pos href hV_int
  have hmom := momentumGaussianMeasure_unitMass_eq_gaussianRefMeasure (N := N) hT
  rw [hmom] at hprod_eq
  exact ⟨hfin, href, hV_int, isProbabilityMeasure_canonicalPositionMeasure T⁻¹ href hV_int,
    isProbabilityMeasure_canonicalPhaseMeasure hβ hm_pos href hV_int, hprod_eq⟩

private lemma integrable_rotorChain_current_sq (N : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      (totalChainCurrent N rotorPotential x.1 x.2) ^ 2)
      (canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) := by
  obtain ⟨_, _, _, hν_prob, _, hprod_eq⟩ := rotorPhaseMeasure_setup N hT
  have := hν_prob
  have hJ_cont : Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      totalChainCurrent N rotorPotential x.1 x.2) := by
    have heq : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
        totalChainCurrent N rotorPotential x.1 x.2) =
        fun x ↦ ∑ k : Fin (N - 1),
          -((x.2 ⟨k.1, by omega⟩ + x.2 ⟨k.1 + 1, by omega⟩) / 2) *
            Real.sin (x.1 ⟨k.1 + 1, by omega⟩ - x.1 ⟨k.1, by omega⟩) := by
      ext ⟨q, p⟩
      simp [totalChainCurrent_apply, chainEnergyCurrent_apply, deriv_rotorPotential_eq]
    rw [heq]; fun_prop
  rw [← hprod_eq]
  have hbd_q (q p : Fin N → ℝ) :
      (totalChainCurrent N rotorPotential q p) ^ 2 ≤
        4 * (N : ℝ) * ∑ j : Fin N, (p j) ^ 2 := by
    have hterm : |totalChainCurrent N rotorPotential q p| ≤
        ∑ k : Fin (N - 1), (|p ⟨k.1, by omega⟩| + |p ⟨k.1 + 1, by omega⟩|) := by
      rw [totalChainCurrent_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [chainEnergyCurrent_apply, deriv_rotorPotential_eq, abs_mul, abs_neg, abs_div,
        show |(2 : ℝ)| = 2 by norm_num]
      have h1 := mul_le_mul
        (div_le_div_of_nonneg_right
          (abs_add_le (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) zero_le_two)
        (Real.abs_sin_le_one (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩))
        (abs_nonneg _) (by positivity)
      linarith [h1, abs_nonneg (p ⟨k.1, by omega⟩), abs_nonneg (p ⟨k.1 + 1, by omega⟩)]
    have hsum_le (idx : Fin (N - 1) → Fin N) (hinj : Function.Injective idx) :
        ∑ k : Fin (N - 1), |p (idx k)| ≤ ∑ j : Fin N, |p j| :=
      Finset.sum_le_sum_of_injOn idx hinj.injOn (Finset.subset_univ _)
        (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ abs_nonneg _)
    have hle : |totalChainCurrent N rotorPotential q p| ≤ 2 * ∑ j : Fin N, |p j| := by
      refine hterm.trans ?_
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add
        (hsum_le (fun k ↦ ⟨k.1, by omega⟩) fun a b h ↦ by simpa [Fin.ext_iff] using h)
        (hsum_le (fun k ↦ ⟨k.1 + 1, by omega⟩) fun a b h ↦ by
          have : a.1 + 1 = b.1 + 1 := by simpa [Fin.ext_iff] using h
          exact Fin.ext (by omega))
    have hcs : (∑ j : Fin N, |p j|) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, (p j) ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using
        sq_finset_sum_le_card_mul_sum_sq Finset.univ fun j ↦ |p j|
    have hsq1 : (totalChainCurrent N rotorPotential q p) ^ 2 ≤
        (2 * ∑ j : Fin N, |p j|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    nlinarith
  have hmom_sq : Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      4 * (N : ℝ) * ∑ j : Fin N, (x.2 j) ^ 2)
      ((canonicalPositionMeasure T⁻¹ (rotorChainPotential N) (rotorRefMeasure N)).prod
        (gaussianRefMeasure (Fin N) T.toNNReal)) :=
    ((integrable_finsetSum Finset.univ fun j _ ↦
      integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth T.toNNReal
        ((continuous_apply j).pow 2).measurable
        (isAdmissibleObservable_eval j).hasPolynomialGrowth.sq).const_mul _).comp_snd _
  exact hmom_sq.mono' (hJ_cont.pow 2).aestronglyMeasurable (.of_forall fun ⟨q, p⟩ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_q q p)

private lemma rotorChain_current_sq_integral_pos {N : ℕ} (hN : 1 < N) {T : ℝ} (hT : 0 < T) :
    0 < ∫ x, (totalChainCurrent N rotorPotential x.1 x.2) ^ 2
      ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) := by
  obtain ⟨hfin, href, hV_int, hν_prob, _, hprod_eq⟩ := rotorPhaseMeasure_setup N hT
  have := hfin
  have := hν_prob
  have hJ_sq_int := integrable_rotorChain_current_sq N hT
  let ν := canonicalPositionMeasure T⁻¹ (rotorChainPotential N) (rotorRefMeasure N)
  let B : Set (Fin N → ℝ) := Set.univ.pi fun i ↦
    if i.1 = 0 then Set.Icc 0 (Real.pi / 6)
    else if i.1 = 1 then Set.Icc (Real.pi / 3) (Real.pi / 2)
    else Set.Icc 0 (2 * Real.pi)
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Icc
  have hB_sub : B ⊆ Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi) := by
    refine Set.pi_mono fun i _ ↦ ?_
    split_ifs
    · exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
    · exact Set.Icc_subset_Icc (by positivity) (by linarith [Real.pi_pos])
    · exact Set.Subset.rfl
  have hB_vol : 0 < (volume : Measure (Fin N → ℝ)) B := by
    change 0 < (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) B
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    split_ifs <;> rw [Real.volume_Icc] <;>
      exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hB_ref : 0 < rotorRefMeasure N B := by
    rw [rotorRefMeasure, Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub]
    exact hB_vol
  have hB_ν : 0 < ν B := by
    have hZ : 0 < positionPartitionFn T⁻¹ (rotorChainPotential N) (rotorRefMeasure N) :=
      positionPartitionFn_pos T⁻¹ href hV_int
    dsimp only [ν]
    rw [canonicalPositionMeasure_def, withDensity_apply _ hB_meas, pos_iff_ne_zero]
    intro h0
    have hm_dens : Measurable (fun q ↦ ENNReal.ofReal
        ((positionPartitionFn T⁻¹ (rotorChainPotential N) (rotorRefMeasure N))⁻¹ *
          canonicalPositionDensity T⁻¹ (rotorChainPotential N) q)) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_rotorChainPotential N)))).measurable).ennreal_ofReal
    have hae := (setLIntegral_eq_zero_iff' hB_meas hm_dens.aemeasurable).mp h0
    have hnull : rotorRefMeasure N B = 0 := by
      refine measure_mono_null (fun q (hq : q ∈ B) ↦ ?_) (ae_iff.mp hae)
      exact not_imp.mpr ⟨hq, (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ)
        (canonicalPositionDensity_pos T⁻¹ (rotorChainPotential N) q))).ne'⟩
    exact hB_ref.ne' hnull
  have h_inner_eq (q : Fin N → ℝ) :
      ∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
          ∂(gaussianRefMeasure (Fin N) T.toNNReal) =
        T * ∑ j : Fin N, (rotorCurrentCoeff N q j) ^ 2 := by
    simp_rw [totalChainCurrent_rotor_eq]; exact integral_sq_linear_gaussianRefMeasure hT _
  have ha0 (q : Fin N → ℝ) :
      rotorCurrentCoeff N q ⟨0, by omega⟩ =
        -(1 / 2 : ℝ) * Real.sin (q ⟨1, hN⟩ - q ⟨0, by omega⟩) := by
    dsimp only [rotorCurrentCoeff]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp; ring
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := by intro h; apply hk; ext; exact h
      simp [Fin.ext_iff, hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h_inner_ge (q : Fin N → ℝ) (hq : q ∈ B) :
      T / 16 ≤ ∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
        ∂(gaussianRefMeasure (Fin N) T.toNNReal) := by
    rw [h_inner_eq q]
    have h0 : q ⟨0, by omega⟩ ∈ Set.Icc 0 (Real.pi / 6) := by
      simpa using hq ⟨0, by omega⟩ (Set.mem_univ _)
    have h1 : q ⟨1, hN⟩ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) := by
      simpa using hq ⟨1, hN⟩ (Set.mem_univ _)
    have hdiff_mem : q ⟨1, hN⟩ - q ⟨0, by omega⟩ ∈ Set.Icc (Real.pi / 6) (Real.pi / 2) :=
      ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩
    have hsin_ge : 1 / 2 ≤ Real.sin (q ⟨1, hN⟩ - q ⟨0, by omega⟩) := by
      have hmono := Real.strictMonoOn_sin.monotoneOn
      have h_pi6 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h_d : q ⟨1, hN⟩ - q ⟨0, by omega⟩ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hdiff_mem.1, Real.pi_pos], hdiff_mem.2⟩
      simpa only [Real.sin_pi_div_six] using hmono h_pi6 h_d hdiff_mem.1
    have ha0_sq : (1 / 16 : ℝ) ≤ (rotorCurrentCoeff N q ⟨0, by omega⟩) ^ 2 := by
      rw [ha0 q]; nlinarith
    have hsum_ge : (rotorCurrentCoeff N q ⟨0, by omega⟩) ^ 2 ≤
        ∑ j : Fin N, (rotorCurrentCoeff N q j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (rotorCurrentCoeff N q j)) (Finset.mem_univ _)
    nlinarith
  rw [← hprod_eq] at hJ_sq_int ⊢
  rw [integral_prod _ hJ_sq_int]
  have h_out_int : Integrable (fun q ↦ ∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
      ∂(gaussianRefMeasure (Fin N) T.toNNReal)) ν := hJ_sq_int.integral_prod_left
  have hset_ge : (T / 16) * (ν B).toReal ≤
      ∫ q in B, (∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
        ∂(gaussianRefMeasure (Fin N) T.toNNReal)) ∂ν := by
    calc (T / 16) * (ν B).toReal = ∫ _ in B, (T / 16) ∂ν := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ q in B, (∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
            ∂(gaussianRefMeasure (Fin N) T.toNNReal)) ∂ν :=
          setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top ν B).ne))
            h_out_int.integrableOn hB_meas h_inner_ge
  have hmono_B : ∫ q in B, (∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
        ∂(gaussianRefMeasure (Fin N) T.toNNReal)) ∂ν ≤
      ∫ q, (∫ p, (totalChainCurrent N rotorPotential q p) ^ 2
        ∂(gaussianRefMeasure (Fin N) T.toNNReal)) ∂ν :=
    setIntegral_le_integral h_out_int (.of_forall fun q ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hpos_B : 0 < (T / 16) * (ν B).toReal :=
    mul_pos (by linarith) (ENNReal.toReal_pos hB_ν.ne' (measure_lt_top ν B).ne)
  exact lt_of_lt_of_le hpos_B (hset_ge.trans hmono_B)

private lemma integrable_rotorBulkPerturbation_current {N : ℕ} (hN : 1 < N) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      rotorBulkPerturbation N rotorPotential
        (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) := by
  obtain ⟨_, _, _, _, hprob, _⟩ := rotorPhaseMeasure_setup N hT
  have := hprob
  have hcp (q p : Fin N → ℝ) (j : Fin N) :
      coordPartial j (fun p' ↦ totalChainCurrent N rotorPotential q p') p =
        rotorCurrentCoeff N q j := by
    rw [coordPartial_eq_deriv_update]
    have hlin : (fun t : ℝ ↦ totalChainCurrent N rotorPotential q (Function.update p j t)) =
        fun t ↦ rotorCurrentCoeff N q j * t +
          ∑ i ∈ Finset.univ.erase j, rotorCurrentCoeff N q i * p i := by
      ext t; rw [totalChainCurrent_rotor_eq]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ rotorCurrentCoeff N q i * Function.update p j t i) (Finset.mem_univ j),
        Function.update_self]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hlin]; simp
  have hL_meas : Measurable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      rotorBulkPerturbation N rotorPotential
        (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2) := by
    have hrew : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
        rotorBulkPerturbation N rotorPotential
          (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2) =
        fun x ↦ -(1 / ((N : ℝ) - 1)) * ∑ k : Fin (N - 1),
          Real.sin (x.1 ⟨k.1 + 1, by omega⟩ - x.1 ⟨k.1, by omega⟩) *
            (rotorCurrentCoeff N x.1 ⟨k.1 + 1, by omega⟩ +
              rotorCurrentCoeff N x.1 ⟨k.1, by omega⟩) := by
      ext ⟨q, p⟩; rw [rotorBulkPerturbation_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [deriv_rotorPotential_eq, hcp, hcp]
    rw [hrew]
    have hcoeff_m (j : Fin N) : Measurable (fun q : Fin N → ℝ ↦ rotorCurrentCoeff N q j) := by
      dsimp only [rotorCurrentCoeff]; fun_prop
    exact Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦
      Measurable.mul (by fun_prop)
        (((hcoeff_m _).comp measurable_fst).add ((hcoeff_m _).comp measurable_fst))) _
  have hcp_bd (q p : Fin N → ℝ) (j : Fin N) :
      |coordPartial j (fun p' ↦ totalChainCurrent N rotorPotential q p') p| ≤ (N : ℝ) := by
    rw [hcp]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ (?_ : _ ≤ (1 : ℝ))).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le N 1)
    rw [abs_mul, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    have h12 : |(if (⟨k.1, by omega⟩ : Fin N) = j then (1 : ℝ) else 0) +
        (if (⟨k.1 + 1, by omega⟩ : Fin N) = j then (1 : ℝ) else 0)| ≤ 2 := by
      split_ifs <;> norm_num
    exact (mul_le_mul (div_le_one_of_le₀ h12 zero_le_two) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  refine Integrable.of_bound hL_meas.aestronglyMeasurable
    (((N : ℝ) - 1)⁻¹ * ((N : ℝ) * (2 * (N : ℝ)))) (.of_forall fun ⟨q, p⟩ ↦ ?_)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  rw [Real.norm_eq_abs, rotorBulkPerturbation_apply, abs_mul, abs_neg, one_div,
    abs_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN1_pos.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin (N - 1), |deriv rotorPotential (q ⟨k.1 + 1, by omega⟩ - q ⟨k.1, by omega⟩) *
        (coordPartial ⟨k.1 + 1, by omega⟩
            (fun p' ↦ totalChainCurrent N rotorPotential q p') p +
          coordPartial ⟨k.1, by omega⟩
            (fun p' ↦ totalChainCurrent N rotorPotential q p') p)|
      ≤ ∑ _k : Fin (N - 1), (1 * ((N : ℝ) + (N : ℝ))) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, deriv_rotorPotential_eq]
        exact mul_le_mul (Real.abs_sin_le_one _)
          ((abs_add_le _ _).trans (add_le_add (hcp_bd _ _ _) (hcp_bd _ _ _)))
          (abs_nonneg _) zero_le_one
    _ ≤ (N : ℝ) * (2 * (N : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        have h2N : 1 * ((N : ℝ) + (N : ℝ)) = 2 * (N : ℝ) := by ring
        rw [h2N]
        exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma two_div_eq_sq_imp {N : ℕ} (hN : 1 < N) {T : ℝ} (hT : 0 < T)
    (h : 2 / (((N : ℝ) - 1) * T) = 2 / (((N : ℝ) - 1) * T ^ 2)) : T = 1 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  field_simp [hN1, hT.ne'] at h
  linarith

private lemma rotorBulkGreenKubo_discrepancy {N : ℕ} (hN : 1 < N) {T : ℝ} (hT : 0 < T)
    (hT1 : T ≠ 1) :
    IsProbabilityMeasure (canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) ∧
      (0 < ∫ x, (totalChainCurrent N rotorPotential x.1 x.2) ^ 2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
          (rotorRefMeasure N))) ∧
      (∫ x, rotorBulkPerturbation N rotorPotential
          (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2
          ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
            (rotorRefMeasure N)) =
        ∫ x, totalChainCurrent N rotorPotential x.1 x.2 *
          rotorBulkConjugate N T rotorPotential x.1 x.2
          ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
            (rotorRefMeasure N))) ∧
      (∫ x, rotorBulkPerturbation N rotorPotential
          (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2
          ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
            (rotorRefMeasure N)) ≠
        ∫ x, totalChainCurrent N rotorPotential x.1 x.2 *
          ((2 / (((N : ℝ) - 1) * T ^ 2)) *
            totalChainCurrent N rotorPotential x.1 x.2)
          ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
            (rotorRefMeasure N))) ∧
      (∀ I_corr : ℝ, I_corr ≠ 0 →
        (2 / (((N : ℝ) - 1) * T)) * I_corr ≠
          2 * ((((N : ℝ) - 1) * T ^ 2)⁻¹ * I_corr)) := by
  obtain ⟨_, href, hV_int, _, hprob, _⟩ := rotorPhaseMeasure_setup N hT
  have hJ_adm (q : Fin N → ℝ) :
      IsAdmissibleObservable (fun p ↦ totalChainCurrent N rotorPotential q p) := by
    have hfn : (fun p ↦ totalChainCurrent N rotorPotential q p) =
        fun p ↦ ∑ j : Fin N, rotorCurrentCoeff N q j * p j :=
      funext (totalChainCurrent_rotor_eq N q)
    rw [hfn]; exact isAdmissibleObservable_linearSum (rotorCurrentCoeff N q)
  have hJ_sq_int := integrable_rotorChain_current_sq N hT
  have hJ_pos := rotorChain_current_sq_integral_pos hN hT
  have hL_int := integrable_rotorBulkPerturbation_current hN hT
  have hS_rew : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      totalChainCurrent N rotorPotential x.1 x.2 *
        rotorBulkConjugate N T rotorPotential x.1 x.2) =
      fun x ↦ (2 / (((N : ℝ) - 1) * T)) *
        (totalChainCurrent N rotorPotential x.1 x.2) ^ 2 := by
    ext ⟨q, p⟩; rw [rotorBulkConjugate_apply]; ring
  have hS_int : Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      totalChainCurrent N rotorPotential x.1 x.2 *
        rotorBulkConjugate N T rotorPotential x.1 x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) := by
    rw [hS_rew]; exact hJ_sq_int.const_mul _
  have hpadj := integral_rotorBulkPerturbation_canonicalPhase hN hT rotorPotential
    (φ := fun x ↦ totalChainCurrent N rotorPotential x.1 x.2)
    href hV_int hJ_adm hL_int hS_int
  have hR_eq : ∫ x, totalChainCurrent N rotorPotential x.1 x.2 *
      rotorBulkConjugate N T rotorPotential x.1 x.2
      ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) =
      (2 / (((N : ℝ) - 1) * T)) *
        ∫ x, (totalChainCurrent N rotorPotential x.1 x.2) ^ 2
          ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
            (rotorRefMeasure N)) := by
    rw [hS_rew, integral_const_mul]
  have hW_eq : ∫ x, totalChainCurrent N rotorPotential x.1 x.2 *
      ((2 / (((N : ℝ) - 1) * T ^ 2)) * totalChainCurrent N rotorPotential x.1 x.2)
      ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
        (rotorRefMeasure N)) =
      (2 / (((N : ℝ) - 1) * T ^ 2)) *
        ∫ x, (totalChainCurrent N rotorPotential x.1 x.2) ^ 2
          ∂(canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
            (rotorRefMeasure N)) := by
    have hrew : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
        totalChainCurrent N rotorPotential x.1 x.2 *
          ((2 / (((N : ℝ) - 1) * T ^ 2)) *
            totalChainCurrent N rotorPotential x.1 x.2)) =
        fun x ↦ (2 / (((N : ℝ) - 1) * T ^ 2)) *
          (totalChainCurrent N rotorPotential x.1 x.2) ^ 2 := by
      ext ⟨q, p⟩; ring
    rw [hrew, integral_const_mul]
  refine ⟨hprob, ?_, ?_, ?_, ?_⟩
  · exact hJ_pos
  · exact hpadj
  · rw [hpadj, hR_eq, hW_eq]; intro heq
    exact hT1 (two_div_eq_sq_imp hN hT (mul_right_cancel₀ hJ_pos.ne' heq))
  · intro I_corr hI heq
    have heq' : (2 / (((N : ℝ) - 1) * T)) * I_corr =
        (2 / (((N : ℝ) - 1) * T ^ 2)) * I_corr := by
      rw [heq, div_eq_mul_inv]; ring
    exact hT1 (two_div_eq_sq_imp hN hT (mul_right_cancel₀ hI heq'))

/-- **Erratum witness at `N = 20`, `T = 0.3` (L1108–1110, L1118)**: on the canonical rotor-chain
equilibrium measure `μ` with `N = 20`, `T = 3/10`, `v = rotorPotential`, and `[0, 2π]^20`,
`0 < ∫ J_20² dμ`, so `(2 / ((N - 1) T²)) J_N` fails the `L²(μ)`-adjoint identity for
`rotorBulkPerturbation`, whereas `rotorBulkConjugate` satisfies it and yields
`α_{20,bulk} = (3/5) κ_20 ≠ 2 κ_20`. -/
theorem rotorBulkGreenKubo_discrepancy_at_pointThree :
    let N : ℕ := 20
    let T : ℝ := 3 / 10
    let μ := canonicalPhaseMeasure T⁻¹ (fun _ : Fin N ↦ 1) (rotorChainPotential N)
      (rotorRefMeasure N)
    IsProbabilityMeasure μ ∧
      (0 < ∫ x, (totalChainCurrent N rotorPotential x.1 x.2) ^ 2 ∂μ) ∧
      (∫ x, rotorBulkPerturbation N rotorPotential
          (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2 ∂μ =
        ∫ x, totalChainCurrent N rotorPotential x.1 x.2 *
          rotorBulkConjugate N T rotorPotential x.1 x.2 ∂μ) ∧
      (∫ x, rotorBulkPerturbation N rotorPotential
          (fun q p ↦ totalChainCurrent N rotorPotential q p) x.1 x.2 ∂μ ≠
        ∫ x, totalChainCurrent N rotorPotential x.1 x.2 *
          ((2 / (((N : ℝ) - 1) * T ^ 2)) *
            totalChainCurrent N rotorPotential x.1 x.2) ∂μ) ∧
      (∀ I_corr : ℝ, I_corr ≠ 0 →
        (2 / (((N : ℝ) - 1) * T)) * I_corr ≠
          2 * ((((N : ℝ) - 1) * T ^ 2)⁻¹ * I_corr)) :=
  rotorBulkGreenKubo_discrepancy (by decide : 1 < 20) (by norm_num) (by norm_num)

/-- **Erratum witness on L1114**: `-p_1 ∂_{p_1} φ + T ∂_{p_1}^* φ` fails `L_extra* 1 = 0` on
`φ(p) = (p 1)^2` under `gaussianRefMeasure (Fin 3) T` (`-2 T ≠ 0`). -/
theorem rotorExtraThermostat_literal_counterexample {T : ℝ} (hT : 0 < T) :
    let μp := gaussianRefMeasure (Fin 3) T.toNNReal
    let φ : (Fin 3 → ℝ) → ℝ := fun p ↦ (p 1) ^ 2
    ∫ p, (-p 1 * coordPartial 1 φ p + T * posGibbsAdjoint T⁻¹ (fun p' ↦ (p' 1) ^ 2 / 2) 1 φ p)
        ∂μp = -(2 * T) ∧
      ∫ p, (-p 1 * coordPartial 1 φ p + T * posGibbsAdjoint T⁻¹ (fun p' ↦ (p' 1) ^ 2 / 2) 1 φ p)
        ∂μp ≠ 0 := by
  intro μp φ
  have hT_coe : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
  have hcp_sq (p : Fin 3 → ℝ) : coordPartial 1 φ p = 2 * p 1 := by
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ φ (Function.update p 1 t)) = fun t ↦ t ^ 2 := by ext t; simp [φ]
    rw [hfun]; simp
  have hcp_pot (p : Fin 3 → ℝ) : coordPartial 1 (fun p' : Fin 3 → ℝ ↦ (p' 1) ^ 2 / 2) p = p 1 := by
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ (Function.update p 1 t 1) ^ 2 / 2) = fun t ↦ t ^ 2 / 2 := by
      ext t; simp
    rw [hfun]; simp
  have hpt : (fun p : Fin 3 → ℝ ↦
      -p 1 * coordPartial 1 φ p + T * posGibbsAdjoint T⁻¹ (fun p' ↦ (p' 1) ^ 2 / 2) 1 φ p) =
      fun p ↦ -(2 * (p 1) ^ 2) - 2 * T * p 1 + (p 1) ^ 3 := by
    ext p; rw [posGibbsAdjoint_apply, hcp_sq, hcp_pot]; field_simp [hT.ne']; ring
  have h1 : Integrable (fun p : Fin 3 → ℝ ↦ p 1) μp :=
    integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth T.toNNReal
      (continuous_apply 1).measurable (isAdmissibleObservable_eval 1).hasPolynomialGrowth
  have h2 : Integrable (fun p : Fin 3 → ℝ ↦ (p 1) ^ 2) μp :=
    integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth T.toNNReal
      ((continuous_apply 1).pow 2).measurable
      (isAdmissibleObservable_eval 1).hasPolynomialGrowth.sq
  have h3 : Integrable (fun p : Fin 3 → ℝ ↦ (p 1) ^ 3) μp :=
    integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth T.toNNReal
      ((continuous_apply 1).pow 3).measurable (by
        have hsq := (isAdmissibleObservable_eval (ι := Fin 3) 1).hasPolynomialGrowth.sq
        have h := hsq.eval_mul 1
        simpa only [pow_succ, pow_two, mul_comm] using h)
  have hm3 : ∫ p : Fin 3 → ℝ, (p 1) ^ 3 ∂μp = 0 := by
    have hlaw := hasLaw_eval_gaussianRefMeasure (ι := Fin 3) T.toNNReal 1
    have hm := integral_map hlaw.aemeasurable (continuous_pow 3).aestronglyMeasurable
    rw [hlaw.map_eq] at hm
    rw [← hm]
    have hsym : Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 T.toNNReal) =
        gaussianReal 0 T.toNNReal := by simp [gaussianReal_map_neg]
    have hodd : ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 T.toNNReal) =
        -∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 T.toNNReal) := by
      conv_lhs => rw [← hsym]
      rw [integral_map (measurable_neg.aemeasurable) (by fun_prop)]
      have hneg (x : ℝ) : (-x) ^ 3 = -(x ^ 3) := by ring
      simp_rw [hneg, integral_neg]
    linarith
  have heq : ∫ p, (-p 1 * coordPartial 1 φ p +
      T * posGibbsAdjoint T⁻¹ (fun p' ↦ (p' 1) ^ 2 / 2) 1 φ p) ∂μp = -(2 * T) := by
    have h2' : Integrable (fun p : Fin 3 → ℝ ↦ -(2 * (p 1) ^ 2)) μp := (h2.const_mul 2).neg
    have h1' : Integrable (fun p : Fin 3 → ℝ ↦ 2 * T * p 1) μp := h1.const_mul (2 * T)
    rw [hpt, integral_add (f := fun p : Fin 3 → ℝ ↦ -(2 * (p 1) ^ 2) - 2 * T * p 1)
        (g := fun p : Fin 3 → ℝ ↦ (p 1) ^ 3) (h2'.sub h1') h3,
      integral_sub (f := fun p : Fin 3 → ℝ ↦ -(2 * (p 1) ^ 2))
        (g := fun p : Fin 3 → ℝ ↦ 2 * T * p 1) h2' h1',
      integral_neg, integral_const_mul, integral_const_mul,
      show ∫ p : Fin 3 → ℝ, (p 1) ^ 2 ∂μp = T from by
        simpa only [hT_coe] using integral_eval_sq_gaussianRefMeasure T.toNNReal 1,
      integral_eval_gaussianRefMeasure T.toNNReal 1, hm3]
    ring
  exact ⟨heq, by rw [heq]; linarith⟩

end RotorChainSynthetic

end Papers.arxiv_2605_10507
