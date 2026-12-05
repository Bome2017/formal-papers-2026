module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Pantazis, Michelle Chong,
   "Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
   Distribution Networks", arXiv:2608.11141, https://arxiv.org/abs/2608.11141. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11141.HeterogeneousCertificates
public import Papers.arxiv_2608_11141.ControllerSynthesis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Five-Customer European Residential Feeder Benchmark and Certificate Verification

This module formalizes the benchmark five-customer European residential low-voltage feeder case
study with full inverter placement from Pantazis and Chong, *Certificate-based Synthesis of
Coordinated Droop Control for Heterogeneous Radial Distribution Networks* (`arXiv:2608.11141`), in
standard Lean axioms, and verifies that every main certificate and linear synthesis program of
the paper is jointly satisfied and non-vacuous on this physical distribution network.

## Main declarations

* `Papers.arxiv_2608_11141.cigreActiveGen`, `Papers.arxiv_2608_11141.cigreActiveLoad`,
  `Papers.arxiv_2608_11141.cigreReactiveLoad`, `Papers.arxiv_2608_11141.cigreApparentRating`,
  `Papers.arxiv_2608_11141.cigreReactiveMax`, `Papers.arxiv_2608_11141.cigreR`,
  `Papers.arxiv_2608_11141.cigreX`, `Papers.arxiv_2608_11141.cigreR'`,
  `Papers.arxiv_2608_11141.cigreX'`:
  prosumer active generation, active and reactive load consumption, apparent-power inverter
  ratings, reactive-power capability headroom $Q_i^{\max} = \sqrt{\bar s_i^2 - \rho_{g,i}^2}$,
  sharp decimal capability enclosures, apparent-power circle feasibility, and feeder/lateral line
  impedances on `Fin 5`.
* `Papers.arxiv_2608_11141.cigreNominalVoltage`, `Papers.arxiv_2608_11141.cigreHeadVoltage`,
  `Papers.arxiv_2608_11141.cigreHeadDeviation`,
  `Papers.arxiv_2608_11141.isFeederHeadBounded_cigreHeadDeviation`,
  `Papers.arxiv_2608_11141.cigreTau`, `Papers.arxiv_2608_11141.cigreSlope`,
  `Papers.arxiv_2608_11141.cigreYMax`, `Papers.arxiv_2608_11141.cigreDroop`,
  `Papers.arxiv_2608_11141.isSectorBoundedDroop_cigreDroop`,
  `Papers.arxiv_2608_11141.cigreNetActive`, `Papers.arxiv_2608_11141.cigreRhoBar`,
  `Papers.arxiv_2608_11141.isExogenousBounded_cigre_const`:
  nominal reference $\bar v = 230\,\mathrm{V}$, sinusoidal substation voltage profile
  $\hat v_0(t) = 230 + 5 \sin(t)$, sharp squared-voltage deviation interval $[-2325, 2275]$,
  calibrated piecewise-affine droop curves ($d = 0.2325$, $y_{\max} = 14899.4\,\mathrm{V}^2$), and
  admissible prosumer disturbance envelopes.
* `Papers.arxiv_2608_11141.negDef_cigreSensitivity`,
  `Papers.arxiv_2608_11141.isUnit_cigreSensitivity`,
  `Papers.arxiv_2608_11141.cigreHetCertificate`,
  `Papers.arxiv_2608_11141.cigreHomCertificate`,
  `Papers.arxiv_2608_11141.cigre_abs_voltage_le_hetCertificate`,
  `Papers.arxiv_2608_11141.cigreHetCertificate_le_cigreHomCertificate`,
  `Papers.arxiv_2608_11141.strictMono_cigreHetCertificate`,
  `Papers.arxiv_2608_11141.cigreHetCertificate_lt_cigreHomCertificate`:
  negative definiteness and nonsingularity of the CIGRE sensitivity matrix, local droop
  heterogeneous and homogeneous voltage certificates, strict downstream certificate growth, and
  strict improvement over the homogeneous certificate at all five customers.
* `Papers.arxiv_2608_11141.cigreAlpha`,
  `Papers.arxiv_2608_11141.hasSubunitGain_cigre_inverseSensitivity`,
  `Papers.arxiv_2608_11141.cigre_inverseSensitivity_invariance`,
  `Papers.arxiv_2608_11141.cigre_abs_voltage_le_preconditionedCertificate`,
  `Papers.arxiv_2608_11141.cigre_abs_voltage_le_inverseSensitivityCertificate`:
  inverse-sensitivity reshaping at $\alpha = 0.25$ with subunit loop gain $\alpha d = 0.058125 < 1$,
  state-box forward invariance, and preconditioned diagonalized voltage certificates.
* `Papers.arxiv_2608_11141.cigreNeighborMask`, `Papers.arxiv_2608_11141.cigreSynthU`,
  `Papers.arxiv_2608_11141.cigreSynthG`, `Papers.arxiv_2608_11141.cigreSynthB`,
  `Papers.arxiv_2608_11141.isJointSynthesisLPFeasible_cigre`,
  `Papers.arxiv_2608_11141.cigre_joint_synthesis_certificates`,
  `Papers.arxiv_2608_11141.cigre_joint_synthesis_certificates_distFlow`,
  `Papers.arxiv_2608_11141.cigre_certificate_hierarchy`,
  `Papers.arxiv_2608_11141.hasSubunitGain_cigreSynthG`,
  `Papers.arxiv_2608_11141.isFeedforwardLPFeasible_cigre`,
  `Papers.arxiv_2608_11141.cigre_feedforward_lp_certificates`,
  `Papers.arxiv_2608_11141.exists_cigre_closedLoop_distFlow_witness`:
  explicit nearest-neighbor coordinated virtual controller and affine feedforward compensation on
  the unmodified five-customer CIGRE feeder satisfying both linear synthesis programs $(\mathrm{P})$
  and $(\widetilde{\mathrm{P}})$ at $\alpha = 0.25$, strict three-level certificate domination
  $b_i < b_i^{\mathrm{het}} < b^{\mathrm{hom}}$ across all five customers, and an unconditional
  closed-form Baran–Wu radial DistFlow trajectory witness.

## Source correspondence

Corresponds to `arXiv:2608.11141` (`autosam.tex`):
* Section 6.1: five-customer European residential low-voltage feeder
  parameters, substation sinusoidal voltage profile, calibrated local droop law, heterogeneous vs
  homogeneous L-DC certificates, $\alpha = 0.25$ inverse-sensitivity reshaping, and coordinated
  virtual controller (CVC) certificate synthesis and comparison.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_11141

/-! ### 1. Five-customer European CIGRE residential feeder parameters and envelopes -/

section FeederParameters

private lemma forall_fin5 {P : Fin 5 → Prop} :
    (∀ i : Fin 5, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦
    match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2
    | ⟨3, _⟩ => h3
    | ⟨4, _⟩ => h4⟩

private lemma sum_fin5 (f : Fin 5 → ℝ) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private lemma sum_Iic_fin5_0 (f : Fin 5 → ℝ) : ∑ k ∈ Finset.Iic (0 : Fin 5), f k = f 0 := by
  rw [show Finset.Iic (0 : Fin 5) = {0} by decide, Finset.sum_singleton]

private lemma sum_Iic_fin5_1 (f : Fin 5 → ℝ) : ∑ k ∈ Finset.Iic (1 : Fin 5), f k = f 0 + f 1 := by
  rw [show Finset.Iic (1 : Fin 5) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma sum_Iic_fin5_2 (f : Fin 5 → ℝ) :
    ∑ k ∈ Finset.Iic (2 : Fin 5), f k = f 0 + f 1 + f 2 := by
  rw [show Finset.Iic (2 : Fin 5) = insert 0 {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

private lemma sum_Iic_fin5_3 (f : Fin 5 → ℝ) :
    ∑ k ∈ Finset.Iic (3 : Fin 5), f k = f 0 + f 1 + f 2 + f 3 := by
  rw [show Finset.Iic (3 : Fin 5) = insert 0 (insert 1 {2, 3}) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private lemma sum_Iic_fin5_4 (f : Fin 5 → ℝ) :
    ∑ k ∈ Finset.Iic (4 : Fin 5), f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Iic (4 : Fin 5) = Finset.univ by decide, sum_fin5]

private lemma sum_Ici_fin5_0 (f : Fin 5 → ℝ) :
    ∑ k ∈ Finset.Ici (0 : Fin 5), f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Ici (0 : Fin 5) = Finset.univ by decide, sum_fin5]

private lemma sum_Ici_fin5_1 (f : Fin 5 → ℝ) :
    ∑ k ∈ Finset.Ici (1 : Fin 5), f k = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Ici (1 : Fin 5) = insert 1 (insert 2 {3, 4}) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private lemma sum_Ici_fin5_2 (f : Fin 5 → ℝ) :
    ∑ k ∈ Finset.Ici (2 : Fin 5), f k = f 2 + f 3 + f 4 := by
  rw [show Finset.Ici (2 : Fin 5) = insert 2 {3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

private lemma sum_Ici_fin5_3 (f : Fin 5 → ℝ) : ∑ k ∈ Finset.Ici (3 : Fin 5), f k = f 3 + f 4 := by
  rw [show Finset.Ici (3 : Fin 5) = {3, 4} by decide, Finset.sum_pair (by decide)]

private lemma sum_Ici_fin5_4 (f : Fin 5 → ℝ) : ∑ k ∈ Finset.Ici (4 : Fin 5), f k = f 4 := by
  rw [show Finset.Ici (4 : Fin 5) = {4} by decide, Finset.sum_singleton]

/-- Active photovoltaic power generation $\rho_{g,i}$ (in watts) of the five prosumers on the
European residential benchmark feeder. -/
noncomputable def cigreActiveGen : Fin 5 → ℝ := ![3500, 5500, 4000, 4500, 3000]
/-- Definitional unfolding of `cigreActiveGen`. -/
theorem cigreActiveGen_def : cigreActiveGen = ![3500, 5500, 4000, 4500, 3000] := rfl

/-- Active power consumption $\rho_{c,i}$ (in watts) of the five prosumers on the European
residential benchmark feeder. -/
noncomputable def cigreActiveLoad : Fin 5 → ℝ := ![2295, 5440, 5440, 2295, 2720]
/-- Definitional unfolding of `cigreActiveLoad`. -/
theorem cigreActiveLoad_def : cigreActiveLoad = ![2295, 5440, 5440, 2295, 2720] := rfl

/-- Reactive power consumption $q_{c,i}$ (in volt-amperes reactive) of the five prosumers on the
European residential benchmark feeder. -/
noncomputable def cigreReactiveLoad : Fin 5 → ℝ := ![300, 960, 480, 600, 400]
/-- Definitional unfolding of `cigreReactiveLoad`. -/
theorem cigreReactiveLoad_def : cigreReactiveLoad = ![300, 960, 480, 600, 400] := rfl

/-- Strict positivity of prosumer reactive load consumption on the CIGRE feeder. -/
theorem cigreReactiveLoad_pos (i : Fin 5) : 0 < cigreReactiveLoad i := by
  rw [cigreReactiveLoad_def]; fin_cases i <;> norm_num
/-- Nonnegativity of prosumer reactive load consumption on the CIGRE feeder. -/
theorem cigreReactiveLoad_nonneg (i : Fin 5) : 0 ≤ cigreReactiveLoad i :=
  (cigreReactiveLoad_pos i).le

/-- Inverter apparent-power rating $\bar s_i$ (in volt-amperes) for each of the five prosumers on
the European residential benchmark feeder. -/
noncomputable def cigreApparentRating : Fin 5 → ℝ := ![4200, 6500, 4700, 5300, 3600]
/-- Definitional unfolding of `cigreApparentRating`. -/
theorem cigreApparentRating_def : cigreApparentRating = ![4200, 6500, 4700, 5300, 3600] := rfl

/-- Every prosumer inverter on the CIGRE feeder is oversized strictly above peak active generation
($0 < \rho_{g,i} < \bar s_i$), guaranteeing strictly positive reactive-power headroom. -/
theorem cigreActiveGen_lt_apparentRating (i : Fin 5) :
    0 < cigreActiveGen i ∧ cigreActiveGen i < cigreApparentRating i := by
  rw [cigreActiveGen_def, cigreApparentRating_def]; fin_cases i <;> norm_num

/-- Available inverter reactive-power reserve $Q_i^{\max} = \sqrt{\bar s_i^2 - \rho_{g,i}^2}$ for
each customer $i \in \mathrm{Fin}\,5$ on the European residential feeder. -/
noncomputable def cigreReactiveMax (i : Fin 5) : ℝ :=
  reactiveHeadroom (cigreApparentRating i) (cigreActiveGen i)
/-- Definitional unfolding of `cigreReactiveMax`. -/
theorem cigreReactiveMax_def :
    cigreReactiveMax = fun i ↦ reactiveHeadroom (cigreApparentRating i) (cigreActiveGen i) := rfl
/-- Componentwise evaluation of `cigreReactiveMax`. -/
@[simp, grind =]
theorem cigreReactiveMax_apply (i : Fin 5) :
    cigreReactiveMax i = reactiveHeadroom (cigreApparentRating i) (cigreActiveGen i) := rfl

/-- Strict positivity $0 < Q_i^{\max}$ of the available reactive-power reserve at all five buses.
-/
theorem cigreReactiveMax_pos (i : Fin 5) : 0 < cigreReactiveMax i := by
  rw [cigreReactiveMax_apply, reactiveHeadroom_apply, Real.sqrt_pos, cigreApparentRating_def,
    cigreActiveGen_def]
  fin_cases i <;> norm_num
/-- Nonnegativity $0 \le Q_i^{\max}$ of the available reactive-power reserve at all five buses. -/
theorem cigreReactiveMax_nonneg (i : Fin 5) : 0 ≤ cigreReactiveMax i :=
  (cigreReactiveMax_pos i).le

/-- Exact evaluation $Q_4^{\max} = \sqrt{5300^2 - 4500^2} = 2800\,\mathrm{VAr}$ at the fourth
customer (`i = 3`). -/
theorem cigreReactiveMax_three : cigreReactiveMax 3 = 2800 := by
  rw [cigreReactiveMax_apply, reactiveHeadroom_apply, cigreApparentRating_def, cigreActiveGen_def,
    Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

/-- Sharp decimal enclosure $2321.6 < Q_1^{\max} < 2321.7$ for the first customer (`i = 0`). -/
theorem cigreReactiveMax_zero_bounds :
    (2321.6 : ℝ) < cigreReactiveMax 0 ∧ cigreReactiveMax 0 < 2321.7 := by
  rw [cigreReactiveMax_apply, reactiveHeadroom_apply, cigreApparentRating_def, cigreActiveGen_def]
  exact ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Sharp decimal enclosure $3464.1 < Q_2^{\max} < 3464.11$ for the second customer (`i = 1`). -/
theorem cigreReactiveMax_one_bounds :
    (3464.1 : ℝ) < cigreReactiveMax 1 ∧ cigreReactiveMax 1 < 3464.11 := by
  rw [cigreReactiveMax_apply, reactiveHeadroom_apply, cigreApparentRating_def, cigreActiveGen_def]
  exact ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Sharp decimal enclosure $2467.79 < Q_3^{\max} < 2467.8$ for the third customer (`i = 2`). -/
theorem cigreReactiveMax_two_bounds :
    (2467.79 : ℝ) < cigreReactiveMax 2 ∧ cigreReactiveMax 2 < 2467.8 := by
  rw [cigreReactiveMax_apply, reactiveHeadroom_apply, cigreApparentRating_def, cigreActiveGen_def]
  exact ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Sharp decimal enclosure $1989.97 < Q_5^{\max} < 1990$ for the fifth customer (`i = 4`). -/
theorem cigreReactiveMax_four_bounds :
    (1989.97 : ℝ) < cigreReactiveMax 4 ∧ cigreReactiveMax 4 < 1990 := by
  rw [cigreReactiveMax_apply, reactiveHeadroom_apply, cigreApparentRating_def, cigreActiveGen_def]
  exact ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Apparent-power capability circle feasibility $\rho_g^2 + q^2 \le \bar s_i^2$ on the CIGRE
feeder whenever $|\rho_g| \le \rho_{g,i}$ and $|q| \le Q_i^{\max}$. -/
theorem cigre_apparentPower_sq_le {i : Fin 5} {ρ_g q : ℝ}
    (hρ : |ρ_g| ≤ cigreActiveGen i) (hq : |q| ≤ cigreReactiveMax i) :
    ρ_g ^ 2 + q ^ 2 ≤ cigreApparentRating i ^ 2 :=
  sq_add_sq_le_of_abs_le_reactiveHeadroom hρ (cigreActiveGen_lt_apparentRating i).2.le
    (by rwa [← cigreReactiveMax_apply])

/-- Peak active-generation capability circle feasibility $\rho_{g,i}^2 + q^2 \le \bar s_i^2$
whenever $|q| \le Q_i^{\max}$. -/
theorem cigre_peakGen_sq_add_sq_le {i : Fin 5} {q : ℝ} (hq : |q| ≤ cigreReactiveMax i) :
    cigreActiveGen i ^ 2 + q ^ 2 ≤ cigreApparentRating i ^ 2 :=
  cigre_apparentPower_sq_le (abs_of_pos (cigreActiveGen_lt_apparentRating i).1).le hq

/-- Main-feeder segment resistances $R_i$ (in ohms) for the five-customer European residential
feeder. -/
noncomputable def cigreR : Fin 5 → ℝ := ![0.00343, 0.00172, 0.00343, 0.00515, 0.00172]
/-- Definitional unfolding of `cigreR`. -/
theorem cigreR_def : cigreR = ![0.00343, 0.00172, 0.00343, 0.00515, 0.00172] := rfl
/-- Main-feeder segment reactances $X_i$ (in ohms) for the five-customer European residential
feeder. -/
noncomputable def cigreX : Fin 5 → ℝ := ![0.04711, 0.02356, 0.04711, 0.07067, 0.02356]
/-- Definitional unfolding of `cigreX`. -/
theorem cigreX_def : cigreX = ![0.04711, 0.02356, 0.04711, 0.07067, 0.02356] := rfl
/-- Customer connection-line resistances $R'_i$ (in ohms) for the five-customer European
residential feeder. -/
noncomputable def cigreR' : Fin 5 → ℝ := ![0.00147, 0.00662, 0.00147, 0.00147, 0.00147]
/-- Definitional unfolding of `cigreR'`. -/
theorem cigreR'_def : cigreR' = ![0.00147, 0.00662, 0.00147, 0.00147, 0.00147] := rfl
/-- Customer connection-line reactances $X'_i$ (in ohms) for the five-customer European
residential feeder. -/
noncomputable def cigreX' : Fin 5 → ℝ := ![0.02157, 0.09707, 0.02157, 0.02157, 0.02157]
/-- Definitional unfolding of `cigreX'`. -/
theorem cigreX'_def : cigreX' = ![0.02157, 0.09707, 0.02157, 0.02157, 0.02157] := rfl

/-- Strict positivity $0 < R_i$ of all feeder segment resistances on the CIGRE benchmark. -/
theorem cigreR_pos (i : Fin 5) : 0 < cigreR i := by rw [cigreR_def]; fin_cases i <;> norm_num
/-- Nonnegativity $0 \le R_i$ of all feeder segment resistances on the CIGRE benchmark. -/
theorem cigreR_nonneg (i : Fin 5) : 0 ≤ cigreR i := (cigreR_pos i).le
/-- Strict positivity $0 < X_i$ of all feeder segment reactances on the CIGRE benchmark. -/
theorem cigreX_pos (i : Fin 5) : 0 < cigreX i := by rw [cigreX_def]; fin_cases i <;> norm_num
/-- Nonnegativity $0 \le X_i$ of all feeder segment reactances on the CIGRE benchmark. -/
theorem cigreX_nonneg (i : Fin 5) : 0 ≤ cigreX i := (cigreX_pos i).le
/-- Strict positivity $0 < R'_i$ of all lateral connection resistances on the CIGRE benchmark. -/
theorem cigreR'_pos (i : Fin 5) : 0 < cigreR' i := by rw [cigreR'_def]; fin_cases i <;> norm_num
/-- Nonnegativity $0 \le R'_i$ of all lateral connection resistances on the CIGRE benchmark. -/
theorem cigreR'_nonneg (i : Fin 5) : 0 ≤ cigreR' i := (cigreR'_pos i).le
/-- Strict positivity $0 < X'_i$ of all lateral connection reactances on the CIGRE benchmark. -/
theorem cigreX'_pos (i : Fin 5) : 0 < cigreX' i := by rw [cigreX'_def]; fin_cases i <;> norm_num
/-- Nonnegativity $0 \le X'_i$ of all lateral connection reactances on the CIGRE benchmark. -/
theorem cigreX'_nonneg (i : Fin 5) : 0 ≤ cigreX' i := (cigreX'_pos i).le

/-- Nominal phase-to-neutral reference voltage $\bar v = 230\,\mathrm{V}$ of the European
low-voltage residential feeder. -/
noncomputable def cigreNominalVoltage : ℝ := 230
/-- Definitional unfolding of `cigreNominalVoltage`. -/
theorem cigreNominalVoltage_def : cigreNominalVoltage = 230 := rfl

/-- Time-varying substation feeder-head voltage magnitude $\hat v_0(t) = 230 + 5 \sin(t)$ (in
volts). -/
noncomputable def cigreHeadVoltage (t : ℝ) : ℝ := 230 + 5 * Real.sin t
/-- Definitional unfolding of `cigreHeadVoltage`. -/
theorem cigreHeadVoltage_def : cigreHeadVoltage = fun t ↦ 230 + 5 * Real.sin t := rfl
/-- Evaluation of `cigreHeadVoltage` at time `t`. -/
@[simp, grind =]
theorem cigreHeadVoltage_apply (t : ℝ) : cigreHeadVoltage t = 230 + 5 * Real.sin t := rfl

/-- Squared-voltage deviation $y_0(t) = 230^2 - (230 + 5 \sin(t))^2$ at the substation head of the
CIGRE feeder. -/
noncomputable def cigreHeadDeviation (t : ℝ) : ℝ :=
  cigreNominalVoltage ^ 2 - (cigreHeadVoltage t) ^ 2

/-- Definitional unfolding of `cigreHeadDeviation`. -/
theorem cigreHeadDeviation_def :
    cigreHeadDeviation = fun t ↦ cigreNominalVoltage ^ 2 - (cigreHeadVoltage t) ^ 2 := rfl

/-- Explicit squared-voltage formula $y_0(t) = 230^2 - (230 + 5 \sin(t))^2$. -/
@[simp, grind =]
theorem cigreHeadDeviation_apply (t : ℝ) :
    cigreHeadDeviation t = 230 ^ 2 - (230 + 5 * Real.sin t) ^ 2 := by
  rw [cigreHeadDeviation_def]; dsimp only; rw [cigreNominalVoltage_def, cigreHeadVoltage_apply]

/-- Range enclosure $\hat v_0(t) \in [225, 235]$ for the sinusoidal substation voltage profile. -/
theorem cigreHeadVoltage_mem_Icc (t : ℝ) : cigreHeadVoltage t ∈ Set.Icc 225 235 := by
  rw [cigreHeadVoltage_apply]
  exact ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩

/-- All-time feeder-head squared-voltage interval bound
$y_0(t) \in [-2325, 2275]$ (`IsFeederHeadBounded cigreHeadDeviation (-2325) 2275`). -/
theorem isFeederHeadBounded_cigreHeadDeviation :
    IsFeederHeadBounded cigreHeadDeviation (-2325) 2275 := by
  rw [isFeederHeadBounded_iff]
  refine ⟨by norm_num, fun t _ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := cigreHeadVoltage_mem_Icc t
  rw [cigreHeadVoltage_apply] at hlo hhi
  rw [cigreHeadDeviation_apply]; exact ⟨by nlinarith, by nlinarith⟩

/-- Exact attainment of the lower endpoint $y_0(\pi / 2) = -2325$ at $t = \pi / 2 \ge 0$. -/
theorem cigreHeadDeviation_pi_div_two :
    0 ≤ Real.pi / 2 ∧ cigreHeadDeviation (Real.pi / 2) = -2325 := by
  refine ⟨by positivity, ?_⟩
  rw [cigreHeadDeviation_apply, Real.sin_pi_div_two]; norm_num

/-- Exact attainment of the upper endpoint $y_0(3\pi / 2) = 2275$ at $t = 3\pi / 2 \ge 0$. -/
theorem cigreHeadDeviation_three_pi_div_two :
    0 ≤ 3 * Real.pi / 2 ∧ cigreHeadDeviation (3 * Real.pi / 2) = 2275 := by
  refine ⟨by positivity, ?_⟩
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [cigreHeadDeviation_apply, hsin]; norm_num

/-- Exact evaluation $\bar\varepsilon = \max\{|-2325|, |2275|\} = 2325$ of the uniform feeder-head
deviation bound on the CIGRE feeder. -/
theorem cigre_feederHeadUniformBound : feederHeadUniformBound (-2325) 2275 = 2325 := by
  rw [feederHeadUniformBound_apply]; norm_num

/-- Inverter first-order filter time constants $\tau_i = 1\,\mathrm{s}$ on the CIGRE feeder. -/
noncomputable def cigreTau : Fin 5 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `cigreTau`. -/
theorem cigreTau_def : cigreTau = fun _ ↦ 1 := rfl

/-- Componentwise evaluation of `cigreTau`. -/
@[simp, grind =]
theorem cigreTau_apply (i : Fin 5) : cigreTau i = 1 := rfl

/-- Strict positivity $0 < \tau_i$ of all inverter time constants on the CIGRE feeder. -/
theorem cigreTau_pos (i : Fin 5) : 0 < cigreTau i := by rw [cigreTau_apply]; exact zero_lt_one

/-- Maximum local droop slope $d_i = 0.2325$ across all five inverters on the CIGRE feeder. -/
noncomputable def cigreSlope : Fin 5 → ℝ := fun _ ↦ 0.2325

/-- Definitional unfolding of `cigreSlope`. -/
theorem cigreSlope_def : cigreSlope = fun _ ↦ 0.2325 := rfl

/-- Componentwise evaluation of `cigreSlope`. -/
@[simp, grind =]
theorem cigreSlope_apply (i : Fin 5) : cigreSlope i = 0.2325 := rfl

/-- Strict positivity $0 < d_i$ of the droop slope on the CIGRE feeder. -/
theorem cigreSlope_pos (i : Fin 5) : 0 < cigreSlope i := by rw [cigreSlope_apply]; norm_num

/-- Nonnegativity $0 \le d_i$ of the droop slope on the CIGRE feeder. -/
theorem cigreSlope_nonneg (i : Fin 5) : 0 ≤ cigreSlope i := (cigreSlope_pos i).le

/-- Squared-voltage saturation breakpoint $y_{\max} = 14899.4\,\mathrm{V}^2$ for the local droop
design on the CIGRE feeder. -/
noncomputable def cigreYMax : ℝ := 14899.4

/-- Definitional unfolding of `cigreYMax`. -/
theorem cigreYMax_def : cigreYMax = 14899.4 := rfl

/-- Exact calibration check $Q_i^{\max} < d_i y_{\max} = 3464.1105\,\mathrm{VAr}$ at all five
customers, ensuring that full reactive-power saturation $\bar K_i = Q_i^{\max}$ over
$[-y_{\max}, y_{\max}]$ respects the maximum droop slope $d_i = 0.2325$. -/
theorem cigreReactiveMax_lt_slope_mul_yMax :
    ∀ i : Fin 5, cigreReactiveMax i < cigreSlope i * cigreYMax :=
  forall_fin5.mpr
    ⟨by rw [cigreSlope_apply, cigreYMax_def]; linarith [cigreReactiveMax_zero_bounds.2],
      by rw [cigreSlope_apply, cigreYMax_def]; linarith [cigreReactiveMax_one_bounds.2],
      by rw [cigreSlope_apply, cigreYMax_def]; linarith [cigreReactiveMax_two_bounds.2],
      by rw [cigreReactiveMax_three, cigreSlope_apply, cigreYMax_def]; norm_num,
      by rw [cigreSlope_apply, cigreYMax_def]; linarith [cigreReactiveMax_four_bounds.2]⟩

/-- Piecewise-affine local droop family $K_i(y) =
\mathrm{piecewiseAffineDroop}(-y_{\max}, 0, 0, y_{\max}, Q_i^{\max}, y)$ on the CIGRE feeder. -/
noncomputable def cigreDroop (i : Fin 5) (y : ℝ) : ℝ :=
  piecewiseAffineDroop (-cigreYMax) 0 0 cigreYMax (cigreReactiveMax i) y

/-- Definitional unfolding of `cigreDroop`. -/
theorem cigreDroop_def :
    cigreDroop = fun i y ↦
      piecewiseAffineDroop (-cigreYMax) 0 0 cigreYMax (cigreReactiveMax i) y := rfl

/-- Evaluation of `cigreDroop`. -/
@[simp, grind =]
theorem cigreDroop_apply (i : Fin 5) (y : ℝ) :
    cigreDroop i y = piecewiseAffineDroop (-cigreYMax) 0 0 cigreYMax (cigreReactiveMax i) y := rfl

/-- Sector-boundedness and saturation (`IsSectorBoundedDroop cigreDroop cigreSlope
cigreReactiveMax`) of the calibrated piecewise-affine droop law on the five-customer CIGRE feeder.
-/
theorem isSectorBoundedDroop_cigreDroop :
    IsSectorBoundedDroop cigreDroop cigreSlope cigreReactiveMax := by
  rw [cigreDroop_def]
  refine (isSectorBoundedDroop_piecewiseAffineDroop_iff
    (yMin := fun _ ↦ -cigreYMax) (yM := fun _ ↦ 0) (yN := fun _ ↦ 0)
    (yMax := fun _ ↦ cigreYMax) (KBar := cigreReactiveMax) (d := cigreSlope)
    (fun _ ↦ by rw [cigreYMax_def]; norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by rw [cigreYMax_def]; norm_num)).mpr fun i ↦ ?_
  have hlt := (cigreReactiveMax_lt_slope_mul_yMax i).le
  exact ⟨cigreReactiveMax_nonneg i, by simpa using hlt, by simpa using hlt⟩

/-- Nominal net active-power injection $\rho_i = \rho_{g,i} - \rho_{c,i}$ (in watts) of each
prosumer on the CIGRE feeder. -/
noncomputable def cigreNetActive : Fin 5 → ℝ := netPower cigreActiveGen cigreActiveLoad

/-- Definitional unfolding of `cigreNetActive`. -/
theorem cigreNetActive_def : cigreNetActive = netPower cigreActiveGen cigreActiveLoad := rfl

/-- Componentwise evaluation of `cigreNetActive`. -/
@[simp, grind =]
theorem cigreNetActive_apply (i : Fin 5) :
    cigreNetActive i = cigreActiveGen i - cigreActiveLoad i := by
  rw [cigreNetActive_def, netPower_apply]

/-- Explicit net active-power vector $[1205, 60, -1440, 2205, 280]^\top\,\mathrm{W}$ exhibiting
both net PV-exporting customers and a net-consuming customer (`i = 2`). -/
theorem cigreNetActive_eq : cigreNetActive = ![1205, 60, -1440, 2205, 280] := by
  ext i; rw [cigreNetActive_apply, cigreActiveGen_def, cigreActiveLoad_def]
  fin_cases i <;> norm_num

/-- Prosumer active-power disturbance magnitude bound $\bar\rho_i = |\rho_{g,i} - \rho_{c,i}|$ on
the CIGRE feeder. -/
noncomputable def cigreRhoBar (i : Fin 5) : ℝ := |cigreActiveGen i - cigreActiveLoad i|

/-- Definitional unfolding of `cigreRhoBar`. -/
theorem cigreRhoBar_def : cigreRhoBar = fun i ↦ |cigreActiveGen i - cigreActiveLoad i| := rfl

/-- Componentwise evaluation of `cigreRhoBar`. -/
@[simp, grind =]
theorem cigreRhoBar_apply (i : Fin 5) :
    cigreRhoBar i = |cigreActiveGen i - cigreActiveLoad i| := rfl

/-- Nonnegativity of `cigreRhoBar`. -/
theorem cigreRhoBar_nonneg (i : Fin 5) : 0 ≤ cigreRhoBar i := abs_nonneg _

/-- Explicit active-power bound vector $\bar\rho = [1205, 60, 1440, 2205, 280]^\top\,\mathrm{W}$.
-/
theorem cigreRhoBar_eq : cigreRhoBar = ![1205, 60, 1440, 2205, 280] := by
  ext i; rw [cigreRhoBar_apply, cigreActiveGen_def, cigreActiveLoad_def]
  fin_cases i <;> norm_num

/-- Exogenous boundedness `IsExogenousBounded` for any time-varying active and reactive profiles
bounded componentwise by `cigreRhoBar` and `cigreReactiveLoad`. -/
theorem isExogenousBounded_cigre_of_abs_le {ρ q_c : ℝ → Fin 5 → ℝ}
    (hρ : ∀ t ≥ 0, ∀ i, |ρ t i| ≤ cigreRhoBar i)
    (hqc : ∀ t ≥ 0, ∀ i, |q_c t i| ≤ cigreReactiveLoad i) :
    IsExogenousBounded ρ q_c cigreRhoBar cigreReactiveLoad :=
  isExogenousBounded_iff.mpr ⟨cigreRhoBar_nonneg, cigreReactiveLoad_nonneg,
    fun t ht i ↦ ⟨hρ t ht i, hqc t ht i⟩⟩

/-- Exogenous boundedness of the nominal CIGRE prosumer profile
$\rho(t) \equiv \rho_g - \rho_c$, $q_c(t) \equiv q_c$. -/
theorem isExogenousBounded_cigre_const :
    IsExogenousBounded (fun _ ↦ cigreNetActive) (fun _ ↦ cigreReactiveLoad)
      cigreRhoBar cigreReactiveLoad :=
  isExogenousBounded_cigre_of_abs_le
    (fun _ _ i ↦ by rw [cigreNetActive_apply, cigreRhoBar_apply])
    (fun _ _ i ↦ by rw [abs_of_nonneg (cigreReactiveLoad_nonneg i)])

end FeederParameters

/-! ### 2. Sensitivity definiteness, Baran–Wu DistFlow existence, and exact disturbance bounds -/

section SensitivityAndDistFlow

/-- Negative definiteness of the reactive-power sensitivity matrix
`sensitivityMatrix cigreX cigreX'` on the five-customer CIGRE feeder. -/
theorem negDef_cigreSensitivity : (-sensitivityMatrix cigreX cigreX').PosDef :=
  negDef_sensitivityMatrix cigreX_pos cigreX'_nonneg

/-- Invertibility (`IsUnit`) of `sensitivityMatrix cigreX cigreX'` on the five-customer CIGRE
feeder. -/
theorem isUnit_cigreSensitivity : IsUnit (sensitivityMatrix cigreX cigreX') :=
  isUnit_sensitivityMatrix cigreX_pos cigreX'_nonneg

/-- Nonzero determinant $\det H \ne 0$ of `sensitivityMatrix cigreX cigreX'`. -/
theorem det_cigreSensitivity_ne_zero : (sensitivityMatrix cigreX cigreX').det ≠ 0 :=
  det_sensitivityMatrix_ne_zero cigreX_pos cigreX'_nonneg

/-- Constructive existence and uniqueness of the lossless Baran–Wu `IsRadialDistFlow` branch-flow
and squared-voltage profile on the CIGRE feeder at time $t$ under substation voltage
`cigreHeadVoltage t`. -/
theorem existsUnique_cigre_isRadialDistFlow (ρ q_g q_c : Fin 5 → ℝ) (t : ℝ) :
    ∃! sol : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 5 → ℝ),
      sol.2.2.1 0 = (cigreHeadVoltage t) ^ 2 ∧
        IsRadialDistFlow cigreR cigreX cigreR' cigreX' ρ (netPower q_g q_c)
          sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 :=
  existsUnique_isRadialDistFlow cigreR cigreX cigreR' cigreX' ρ (netPower q_g q_c)
    ((cigreHeadVoltage t) ^ 2)

/-- Explicit rational entry table of the entrywise absolute sensitivity matrix
$\widetilde H = |H|$ on the five-customer CIGRE feeder. -/
theorem cigreAbsSensitivity_eq :
    absSensitivityMatrix cigreX cigreX' =
      ![![1717 / 12500, 4711 / 50000, 4711 / 50000, 4711 / 50000, 4711 / 50000],
        ![4711 / 50000, 8387 / 25000, 7067 / 50000, 7067 / 50000, 7067 / 50000],
        ![4711 / 50000, 7067 / 50000, 2787 / 10000, 5889 / 25000, 5889 / 25000],
        ![4711 / 50000, 7067 / 50000, 5889 / 25000, 10501 / 25000, 3769 / 10000],
        ![4711 / 50000, 7067 / 50000, 5889 / 25000, 3769 / 10000, 11679 / 25000]] := by
  ext i j
  rw [absSensitivityMatrix_apply_of_nonneg cigreX_nonneg cigreX'_nonneg i j]
  fin_cases i <;> fin_cases j <;>
    simp [sum_Iic_fin5_1, sum_Iic_fin5_2, sum_Iic_fin5_3, sum_Iic_fin5_4,
      cigreX_def, cigreX'_def] <;> norm_num

/-- Explicit rational entry table of `sensitivityMatrix cigreX cigreX'` ($H = -\widetilde H$). -/
theorem cigreSensitivity_eq :
    sensitivityMatrix cigreX cigreX' =
      ![![-1717 / 12500, -4711 / 50000, -4711 / 50000, -4711 / 50000, -4711 / 50000],
        ![-4711 / 50000, -8387 / 25000, -7067 / 50000, -7067 / 50000, -7067 / 50000],
        ![-4711 / 50000, -7067 / 50000, -2787 / 10000, -5889 / 25000, -5889 / 25000],
        ![-4711 / 50000, -7067 / 50000, -5889 / 25000, -10501 / 25000, -3769 / 10000],
        ![-4711 / 50000, -7067 / 50000, -5889 / 25000, -3769 / 10000, -11679 / 25000]] := by
  ext i j
  rw [sensitivityMatrix_eq_neg_absSensitivityMatrix cigreX_nonneg cigreX'_nonneg,
    Matrix.neg_apply, cigreAbsSensitivity_eq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact sensitivity row sums $\sum_{j=0}^4 \widetilde H_{ij}$ across the five CIGRE buses. -/
theorem sum_cigreAbsSensitivity_eq :
    (fun i : Fin 5 ↦ ∑ j : Fin 5, absSensitivityMatrix cigreX cigreX' i j) =
      ![1607 / 3125, 21343 / 25000, 49269 / 50000, 63403 / 50000, 65759 / 50000] := by
  ext i; rw [cigreAbsSensitivity_eq, sum_fin5]
  fin_cases i <;> norm_num

/-- Induced $\ell_\infty$ sensitivity norm $\|\widetilde H\|_\infty = 65759 / 50000 = 1.31518$ on
the five-customer CIGRE feeder, attained at the terminal customer (`i = 4`). -/
theorem matrixRowSumNorm_cigreAbsSensitivity :
    matrixRowSumNorm (absSensitivityMatrix cigreX cigreX') = 65759 / 50000 := by
  have hRow : ∀ r : Fin 5,
      ∑ s : Fin 5, |absSensitivityMatrix cigreX cigreX' r s| =
        (![1607 / 3125, 21343 / 25000, 49269 / 50000, 63403 / 50000, 65759 / 50000] :
          Fin 5 → ℝ) r := fun r ↦ by
    have hnn := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦
      abs_of_nonneg (absSensitivityMatrix_nonneg cigreX cigreX' r s)
    rw [hnn]; exact congrFun sum_cigreAbsSensitivity_eq r
  rw [matrixRowSumNorm_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
  · rw [hRow r]; fin_cases r <;> norm_num
  · have h4 : ∑ s : Fin 5, |absSensitivityMatrix cigreX cigreX' 4 s| = 65759 / 50000 := by
      simpa using hRow 4
    rw [← h4]
    exact Finset.le_sup' (f := fun r : Fin 5 ↦ ∑ s : Fin 5,
      |absSensitivityMatrix cigreX cigreX' r s|) (Finset.mem_univ (4 : Fin 5))

/-- Exact rational evaluation of the per-customer exogenous disturbance bound vector $\bar\phi$
on the five-customer CIGRE feeder (`[310.2509, 609.6162, 613.7593, 788.1207, 793.6444]`). -/
theorem cigreExogenousPhiBound_eq :
    exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad =
      ![3102509 / 10000, 3048081 / 5000, 6137593 / 10000, 7881207 / 10000, 1984111 / 2500] := by
  funext i; revert i; rw [forall_fin5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [exogenousPhiBound_apply, sum_Iic_fin5_0, sum_Ici_fin5_0,
      cigreR_def, cigreX_def, cigreR'_def, cigreX'_def, cigreRhoBar_eq, cigreReactiveLoad_def]
    norm_num
  · simp only [exogenousPhiBound_apply, sum_Iic_fin5_1, sum_Ici_fin5_0, sum_Ici_fin5_1,
      cigreR_def, cigreX_def, cigreR'_def, cigreX'_def, cigreRhoBar_eq, cigreReactiveLoad_def]
    norm_num
  · simp only [exogenousPhiBound_apply, sum_Iic_fin5_2, sum_Ici_fin5_0, sum_Ici_fin5_1,
      sum_Ici_fin5_2, cigreR_def, cigreX_def, cigreR'_def, cigreX'_def, cigreRhoBar_eq,
      cigreReactiveLoad_def]
    norm_num
  · simp only [exogenousPhiBound_apply, sum_Iic_fin5_3, sum_Ici_fin5_0, sum_Ici_fin5_1,
      sum_Ici_fin5_2, sum_Ici_fin5_3, cigreR_def, cigreX_def, cigreR'_def, cigreX'_def,
      cigreRhoBar_eq, cigreReactiveLoad_def]
    norm_num
  · simp only [exogenousPhiBound_apply, sum_Iic_fin5_4, sum_Ici_fin5_0, sum_Ici_fin5_1,
      sum_Ici_fin5_2, sum_Ici_fin5_3, sum_Ici_fin5_4, cigreR_def, cigreX_def, cigreR'_def,
      cigreX'_def, cigreRhoBar_eq, cigreReactiveLoad_def]
    norm_num

/-- Nonnegativity $0 \le \bar\phi_i$ of the CIGRE exogenous voltage disturbance bound. -/
theorem cigreExogenousPhiBound_nonneg (i : Fin 5) :
    0 ≤ exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad i := by
  rw [cigreExogenousPhiBound_eq]; fin_cases i <;> norm_num

/-- Worst-case exogenous voltage disturbance bound
$\Delta_\phi = \max_i \bar\phi_i = 1984111 / 2500 = 793.6444\,\mathrm{V}^2$ on the CIGRE feeder. -/
theorem homMaxPhi_cigreExogenousPhiBound :
    homMaxPhi (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad) =
      1984111 / 2500 := by
  rw [homMaxPhi_apply, cigreExogenousPhiBound_eq]
  refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ by fin_cases r <;> norm_num) ?_
  exact Finset.le_sup'
    (f := (![3102509 / 10000, 3048081 / 5000, 6137593 / 10000, 7881207 / 10000,
      1984111 / 2500] : Fin 5 → ℝ)) (Finset.mem_univ (4 : Fin 5))

end SensitivityAndDistFlow

/-! ### 3. Local droop heterogeneous vs homogeneous certificates on the CIGRE feeder -/

section LocalDroopCertificates

/-- Bus-dependent heterogeneous all-time voltage certificate $b_i^{\mathrm{het}}$ on the
five-customer CIGRE feeder with zero initial inverter state ($q_g(0) = 0$) and sinusoidal
substation voltage profile. -/
noncomputable def cigreHetCertificate (i : Fin 5) : ℝ :=
  heterogeneousCertificate (absSensitivityMatrix cigreX cigreX') cigreSlope cigreReactiveMax 0
    (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
    (feederHeadUniformBound (-2325) 2275) i

/-- Definitional unfolding of `cigreHetCertificate`. -/
theorem cigreHetCertificate_def :
    cigreHetCertificate =
      heterogeneousCertificate (absSensitivityMatrix cigreX cigreX') cigreSlope cigreReactiveMax 0
        (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
        (feederHeadUniformBound (-2325) 2275) := rfl

/-- Componentwise evaluation of `cigreHetCertificate`. -/
@[simp, grind =]
theorem cigreHetCertificate_apply (i : Fin 5) :
    cigreHetCertificate i =
      heterogeneousCertificate (absSensitivityMatrix cigreX cigreX') cigreSlope cigreReactiveMax 0
        (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
        (feederHeadUniformBound (-2325) 2275) i := rfl

/-- Scalar homogeneous worst-case voltage certificate $b^{\mathrm{hom}}$ on the five-customer
CIGRE feeder with zero initial inverter state ($q_g(0) = 0$). -/
noncomputable def cigreHomCertificate : ℝ :=
  homogeneousCertificate (absSensitivityMatrix cigreX cigreX') cigreSlope cigreTau
    cigreReactiveMax 0
    (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
    (feederHeadUniformBound (-2325) 2275)

/-- Definitional unfolding of `cigreHomCertificate`. -/
theorem cigreHomCertificate_def :
    cigreHomCertificate =
      homogeneousCertificate (absSensitivityMatrix cigreX cigreX') cigreSlope cigreTau
        cigreReactiveMax 0
        (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
        (feederHeadUniformBound (-2325) 2275) := rfl

/-- All-time heterogeneous voltage bound $|y_i(t)| \le b_i^{\mathrm{het}}$ along any local droop
trajectory on the five-customer CIGRE feeder starting from $q_g(0) = 0$. -/
theorem cigre_abs_voltage_le_hetCertificate {y q_g ρ q_c : ℝ → Fin 5 → ℝ}
    (hExo : IsExogenousBounded ρ q_c cigreRhoBar cigreReactiveLoad)
    (hTraj : IsDroopTrajectory cigreTau cigreDroop y q_g) (hq₀ : q_g 0 = 0)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix cigreX cigreX') (q_g s)
      (exogenousPhi cigreR cigreX cigreR' cigreX' (ρ s) (q_c s)) (cigreHeadDeviation s))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    |y t i| ≤ cigreHetCertificate i := by
  rw [cigreHetCertificate_apply, ← hq₀]
  exact abs_voltage_le_heterogeneousCertificate cigreTau_pos cigreR_nonneg cigreX_nonneg
    cigreR'_nonneg cigreX'_nonneg isSectorBoundedDroop_cigreDroop hExo
    isFeederHeadBounded_cigreHeadDeviation hTraj hy ht i

/-- Direct Baran–Wu radial DistFlow heterogeneous voltage bound
$|230^2 - v_i^2(t)| \le b_i^{\mathrm{het}}$ on the five-customer CIGRE feeder. -/
theorem cigre_abs_voltageDiff_le_hetCertificate {ρ q_g q_c : ℝ → Fin 5 → ℝ}
    {P Q vHatSq : ℝ → Fin 6 → ℝ} {vSq : ℝ → Fin 5 → ℝ}
    (hExo : IsExogenousBounded ρ q_c cigreRhoBar cigreReactiveLoad)
    (hvHat₀ : ∀ t ≥ 0, vHatSq t 0 = (cigreHeadVoltage t) ^ 2)
    (hFlow : ∀ t ≥ 0,
      IsRadialDistFlow cigreR cigreX cigreR' cigreX' (ρ t) (netPower (q_g t) (q_c t))
        (P t) (Q t) (vHatSq t) (vSq t))
    (hTraj : IsDroopTrajectory cigreTau cigreDroop
      (fun t i ↦ cigreNominalVoltage ^ 2 - vSq t i) q_g)
    (hq₀ : q_g 0 = 0) {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    |cigreNominalVoltage ^ 2 - vSq t i| ≤ cigreHetCertificate i := by
  have hy₀ : IsFeederHeadBounded (fun s ↦ cigreNominalVoltage ^ 2 - vHatSq s 0) (-2325) 2275 := by
    rw [isFeederHeadBounded_iff]
    refine ⟨by norm_num, fun s hs ↦ ?_⟩
    rw [hvHat₀ s hs]
    exact isFeederHeadBounded_cigreHeadDeviation.mem_Icc hs
  rw [cigreHetCertificate_apply, ← hq₀]
  exact abs_voltageDiff_le_heterogeneousCertificate cigreTau_pos cigreR_nonneg cigreX_nonneg
    cigreR'_nonneg cigreX'_nonneg isSectorBoundedDroop_cigreDroop hExo hy₀ hFlow hTraj ht i

/-- Pointwise domination $b_i^{\mathrm{het}} \le b^{\mathrm{hom}}$ on the five-customer CIGRE
feeder. -/
theorem cigreHetCertificate_le_cigreHomCertificate (i : Fin 5) :
    cigreHetCertificate i ≤ cigreHomCertificate :=
  heterogeneousCertificate_le_homogeneousCertificate cigreTau_pos cigreSlope_nonneg
    cigreReactiveMax_nonneg
    (exogenousPhiBound_nonneg cigreR_nonneg cigreX_nonneg cigreR'_nonneg cigreX'_nonneg
      cigreRhoBar_nonneg cigreReactiveLoad_nonneg)
    (feederHeadUniformBound_nonneg (-2325) 2275)
    (absSensitivityMatrix_isEntrywiseNonneg cigreX cigreX') i

private def cigreCapLo : Fin 5 → ℝ := ![2321.6, 3464.1, 2467.79, 2800, 1989.97]
private def cigreCapHi : Fin 5 → ℝ := ![2321.7, 3464.11, 2467.8, 2800, 1990]

private lemma cigreCapLo_le_reactiveMax : ∀ j : Fin 5, cigreCapLo j ≤ cigreReactiveMax j :=
  forall_fin5.mpr ⟨cigreReactiveMax_zero_bounds.1.le, cigreReactiveMax_one_bounds.1.le,
    cigreReactiveMax_two_bounds.1.le, by rw [cigreReactiveMax_three]; norm_num [cigreCapLo],
    cigreReactiveMax_four_bounds.1.le⟩

private lemma cigreReactiveMax_le_capHi : ∀ j : Fin 5, cigreReactiveMax j ≤ cigreCapHi j :=
  forall_fin5.mpr ⟨cigreReactiveMax_zero_bounds.2.le, cigreReactiveMax_one_bounds.2.le,
    cigreReactiveMax_two_bounds.2.le, by rw [cigreReactiveMax_three]; norm_num [cigreCapHi],
    cigreReactiveMax_four_bounds.2.le⟩

/-- Sharp integer unit enclosures on `cigreHetCertificate` across all five CIGRE customers:
$b_1^{\mathrm{het}} \in [3277, 3278]$, $b_2^{\mathrm{het}} \in [4035, 4036]$,
$b_3^{\mathrm{het}} \in [4251, 4252]$, $b_4^{\mathrm{het}} \in [4853, 4854]$, and
$b_5^{\mathrm{het}} \in [4929, 4930]$ (in $\mathrm{V}^2$). -/
theorem cigreHetCertificate_enclosures :
    (3277 ≤ cigreHetCertificate 0 ∧ cigreHetCertificate 0 ≤ 3278) ∧
      (4035 ≤ cigreHetCertificate 1 ∧ cigreHetCertificate 1 ≤ 4036) ∧
      (4251 ≤ cigreHetCertificate 2 ∧ cigreHetCertificate 2 ≤ 4252) ∧
      (4853 ≤ cigreHetCertificate 3 ∧ cigreHetCertificate 3 ≤ 4854) ∧
      (4929 ≤ cigreHetCertificate 4 ∧ cigreHetCertificate 4 ≤ 4930) := by
  set Htilde := absSensitivityMatrix cigreX cigreX'
  set φBar := exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad
  have hHnn := absSensitivityMatrix_isEntrywiseNonneg cigreX cigreX'
  have hLo : ∀ i : Fin 5,
      heterogeneousCertificate Htilde cigreSlope cigreCapLo 0 φBar 2325 i ≤
        cigreHetCertificate i := fun i ↦ by
    rw [cigreHetCertificate_apply, cigre_feederHeadUniformBound]
    exact heterogeneousCertificate_mono_KBar hHnn cigreSlope_nonneg cigreCapLo_le_reactiveMax i
  have hHi : ∀ i : Fin 5,
      cigreHetCertificate i ≤
        heterogeneousCertificate Htilde cigreSlope cigreCapHi 0 φBar 2325 i := fun i ↦ by
    rw [cigreHetCertificate_apply, cigre_feederHeadUniformBound]
    exact heterogeneousCertificate_mono_KBar hHnn cigreSlope_nonneg cigreReactiveMax_le_capHi i
  have hCapLo : ∀ k : Fin 5, nodalInitialCapBound 0 cigreCapLo k = cigreCapLo k := fun k ↦ by
    rw [nodalInitialCapBound_apply, Pi.zero_apply, abs_zero,
      max_eq_right (by fin_cases k <;> norm_num [cigreCapLo])]
  have hCapHi : ∀ k : Fin 5, nodalInitialCapBound 0 cigreCapHi k = cigreCapHi k := fun k ↦ by
    rw [nodalInitialCapBound_apply, Pi.zero_apply, abs_zero,
      max_eq_right (by fin_cases k <;> norm_num [cigreCapHi])]
  have hEvalLo : ∀ i : Fin 5,
      (![3277, 4035, 4251, 4853, 4929] : Fin 5 → ℝ) i ≤
        heterogeneousCertificate Htilde cigreSlope cigreCapLo 0 φBar 2325 i := fun i ↦ by
    rw [heterogeneousCertificate_apply, nodalDisturbanceMargin_apply]
    simp only [nodalEffectiveDroopBound_apply, nodalVoltageEnvelope_apply,
      nodalDisturbanceMargin_apply, hCapLo, Pi.zero_apply, abs_zero, cigreSlope_apply]
    simp only [Htilde, φBar, cigreAbsSensitivity_eq, cigreExogenousPhiBound_eq, sum_fin5,
      cigreCapLo]
    fin_cases i <;> norm_num
  have hEvalHi : ∀ i : Fin 5,
      heterogeneousCertificate Htilde cigreSlope cigreCapHi 0 φBar 2325 i ≤
        (![3278, 4036, 4252, 4854, 4930] : Fin 5 → ℝ) i := fun i ↦ by
    rw [heterogeneousCertificate_apply, nodalDisturbanceMargin_apply]
    simp only [nodalEffectiveDroopBound_apply, nodalVoltageEnvelope_apply,
      nodalDisturbanceMargin_apply, hCapHi, Pi.zero_apply, abs_zero, cigreSlope_apply]
    simp only [Htilde, φBar, cigreAbsSensitivity_eq, cigreExogenousPhiBound_eq, sum_fin5,
      cigreCapHi]
    fin_cases i <;> norm_num
  exact ⟨⟨(hEvalLo 0).trans (hLo 0), (hHi 0).trans (hEvalHi 0)⟩,
    ⟨(hEvalLo 1).trans (hLo 1), (hHi 1).trans (hEvalHi 1)⟩,
    ⟨(hEvalLo 2).trans (hLo 2), (hHi 2).trans (hEvalHi 2)⟩,
    ⟨(hEvalLo 3).trans (hLo 3), (hHi 3).trans (hEvalHi 3)⟩,
    ⟨(hEvalLo 4).trans (hLo 4), (hHi 4).trans (hEvalHi 4)⟩⟩

/-- Sharp integer enclosure $5465 < b^{\mathrm{hom}} < 5466$ on the homogeneous worst-case
certificate of the five-customer CIGRE feeder. -/
theorem cigreHomCertificate_bounds :
    5465 < cigreHomCertificate ∧ cigreHomCertificate < 5466 := by
  have hCapLo : (3464.1 : ℝ) < homMaxCap cigreReactiveMax :=
    cigreReactiveMax_one_bounds.1.trans_le (le_homMaxCap cigreReactiveMax 1)
  have hCapHi : homMaxCap cigreReactiveMax ≤ 3464.11 := by
    rw [homMaxCap_apply]
    refine Finset.sup'_le _ _ fun r _ ↦ (cigreReactiveMax_le_capHi r).trans ?_
    fin_cases r <;> norm_num [cigreCapHi]
  rw [cigreHomCertificate_def, homogeneousCertificate_apply, homDisturbanceMargin_apply,
    matrixRowSumNorm_cigreAbsSensitivity, vecSupNorm_zero, cigreSlope_def, homMaxSlope_const,
    cigreTau_def, homMaxTau_const, homMinTau_const, homMaxPhi_cigreExogenousPhiBound,
    cigre_feederHeadUniformBound]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict downstream monotonicity $b_0^{\mathrm{het}} < b_1^{\mathrm{het}} < b_2^{\mathrm{het}} <
b_3^{\mathrm{het}} < b_4^{\mathrm{het}}$ of the heterogeneous voltage certificate along the
non-uniform five-customer CIGRE feeder. -/
theorem strictMono_cigreHetCertificate : StrictMono cigreHetCertificate := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cigreHetCertificate_enclosures
  refine forall_fin5.mpr ⟨forall_fin5.mpr ?_, forall_fin5.mpr ?_, forall_fin5.mpr ?_,
    forall_fin5.mpr ?_, forall_fin5.mpr ?_⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by linarith, fun _ ↦ by linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ by linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩

/-- Strict conservatism reduction $b_i^{\mathrm{het}} < b^{\mathrm{hom}}$ at every customer
$i \in \mathrm{Fin}\,5$ on the five-customer European CIGRE benchmark feeder. -/
theorem cigreHetCertificate_lt_cigreHomCertificate :
    ∀ i : Fin 5, cigreHetCertificate i < cigreHomCertificate := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cigreHetCertificate_enclosures
  have hHom := cigreHomCertificate_bounds.1
  exact forall_fin5.mpr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end LocalDroopCertificates

/-! ### 4. Inverse-sensitivity reshaping at $\alpha = 0.25$ on the CIGRE feeder -/

section InverseSensitivityReshaping

/-- Prescribed feedback shaping gain $\alpha = 0.25$ for coordinated droop control on the
five-customer CIGRE feeder. -/
noncomputable def cigreAlpha : ℝ := 0.25

/-- Definitional unfolding of `cigreAlpha`. -/
theorem cigreAlpha_def : cigreAlpha = 0.25 := rfl

/-- Strict positivity $0 < \alpha$ of `cigreAlpha`. -/
theorem cigreAlpha_pos : 0 < cigreAlpha := by rw [cigreAlpha_def]; norm_num

/-- Exact loop-gain product $\alpha d_i = 0.058125$ at every customer on the CIGRE feeder. -/
theorem cigreAlpha_mul_slope (i : Fin 5) : cigreAlpha * cigreSlope i = 0.058125 := by
  rw [cigreAlpha_def, cigreSlope_apply]; norm_num

/-- Strict subunit gain bound $\alpha d_i < 1$ at every customer on the CIGRE feeder. -/
theorem cigreAlpha_mul_slope_lt_one (i : Fin 5) : cigreAlpha * cigreSlope i < 1 := by
  rw [cigreAlpha_mul_slope]; norm_num

/-- Subunit spectral-radius guarantee `HasSubunitGain` for inverse-sensitivity preconditioning
$G = -0.25 H^{-1}$ on the five-customer CIGRE feeder. -/
theorem hasSubunitGain_cigre_inverseSensitivity :
    HasSubunitGain cigreSlope
      (sensitivityMatrix cigreX cigreX' * (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹))) :=
  hasSubunitGain_neg_smul_inv isUnit_cigreSensitivity cigreAlpha_pos cigreSlope_nonneg
    cigreAlpha_mul_slope_lt_one

/-- Virtual state-box forward invariance and Neumann admissibility on the five-customer CIGRE
feeder under inverse-sensitivity reshaping $G = -0.25 H^{-1}$. -/
theorem cigre_inverseSensitivity_invariance {y z r : ℝ → Fin 5 → ℝ} {lTilde : Fin 5 → ℝ}
    (hr : IsResidualBounded r lTilde)
    (hTraj : IsDroopTrajectory cigreTau cigreDroop y z)
    (hy : ∀ t ≥ 0,
      y t = (sensitivityMatrix cigreX cigreX' *
        (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹))) *ᵥ z t + r t) :
    let F := sensitivityMatrix cigreX cigreX' *
      (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹))
    ((∀ i, 0 ≤ neumannStateBound cigreSlope F (z 0) lTilde i) ∧
      (∀ i, |z 0 i| ≤ neumannStateBound cigreSlope F (z 0) lTilde i) ∧
      (∀ i, cigreSlope i *
          (∑ j : Fin 5, |F i j| * neumannStateBound cigreSlope F (z 0) lTilde j + lTilde i) ≤
        neumannStateBound cigreSlope F (z 0) lTilde i)) ∧
    (∀ r_z : Fin 5 → ℝ, (∀ i, 0 ≤ r_z i) → (∀ i, |z 0 i| ≤ r_z i) →
      (∀ i, cigreSlope i * (∑ j : Fin 5, |F i j| * r_z j + lTilde i) ≤ r_z i) →
      ∀ t ≥ 0, z t ∈ stateBox r_z) :=
  lem_invariance cigreTau_pos isSectorBoundedDroop_cigreDroop hr
    hasSubunitGain_cigre_inverseSensitivity hTraj hy

/-- Preconditioned heterogeneous voltage certificate on the five-customer CIGRE feeder at
$\alpha = 0.25$ for any admissible invariant box radius $r_z$. -/
theorem cigre_abs_voltage_le_preconditionedCertificate {y z r : ℝ → Fin 5 → ℝ}
    {lTilde r_z : Fin 5 → ℝ} (hr : IsResidualBounded r lTilde)
    (hTraj : IsDroopTrajectory cigreTau cigreDroop y z)
    (hy : ∀ t ≥ 0,
      y t = (sensitivityMatrix cigreX cigreX' *
        (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹))) *ᵥ z t + r t)
    (hz₀ : ∀ i, |z 0 i| ≤ r_z i)
    (hrz : ∀ i, cigreSlope i *
      (∑ j : Fin 5,
        |(sensitivityMatrix cigreX cigreX' *
          (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹))) i j| * r_z j + lTilde i) ≤
        r_z i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    |y t i| ≤ preconditionedCertificate (sensitivityMatrix cigreX cigreX')
      (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹)) r_z lTilde i :=
  abs_voltage_le_preconditionedCertificate cigreTau_pos isSectorBoundedDroop_cigreDroop hr
    hTraj hy hz₀ hrz ht i

/-- Diagonalized inverse-sensitivity voltage certificate
$|y_i(t)| \le 0.25 \max(|z_i(0)|, d_i \tilde\ell_i / (1 - 0.25 d_i)) + \tilde\ell_i$ on the
five-customer CIGRE feeder. -/
theorem cigre_abs_voltage_le_inverseSensitivityCertificate {y z r : ℝ → Fin 5 → ℝ}
    {lTilde : Fin 5 → ℝ} (hr : IsResidualBounded r lTilde)
    (hTraj : IsDroopTrajectory cigreTau cigreDroop y z)
    (hy : ∀ t ≥ 0,
      y t = (sensitivityMatrix cigreX cigreX' *
        (-(cigreAlpha • (sensitivityMatrix cigreX cigreX')⁻¹))) *ᵥ z t + r t)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    |y t i| ≤ inverseSensitivityCertificate cigreAlpha cigreSlope (z 0) lTilde i :=
  abs_voltage_le_inverseSensitivityCertificate cigreTau_pos isSectorBoundedDroop_cigreDroop hr
    isUnit_cigreSensitivity cigreAlpha_pos cigreAlpha_mul_slope_lt_one hTraj hy ht i

/-- Exact disturbance cancellation $r(t) = H (-H^{-1}\delta(t)) + \delta(t) = 0$ on the
five-customer CIGRE feeder. -/
theorem cigre_exact_disturbance_cancellation (δ : ℝ → Fin 5 → ℝ) (t : ℝ) :
    coordinatedResidual (sensitivityMatrix cigreX cigreX')
      (fun s ↦ -(sensitivityMatrix cigreX cigreX')⁻¹ *ᵥ δ s) δ t = 0 :=
  coordinatedResidual_exact_cancellation_sensitivityMatrix cigreX_pos cigreX'_nonneg δ t

end InverseSensitivityReshaping

/-! ### 5. Feedforward LP $(\mathrm{P})$ and joint CVC synthesis LP $(\widetilde{\mathrm{P}})$ -/

section CoordinatedSynthesis

/-- Nearest-neighbor feeder communication mask $\mathcal{M} = \{(i, j) : |i - j| \le 1\}$ on the
five-customer radial line, allowing local and adjacent-bus state exchange while forbidding
non-adjacent links. -/
def cigreNeighborMask : Set (Fin 5 × Fin 5) :=
  { p | (p.1.val : ℤ) - p.2.val ∈ Set.Icc (-1) 1 }

/-- Definitional unfolding of `cigreNeighborMask`. -/
theorem cigreNeighborMask_def :
    cigreNeighborMask = { p | (p.1.val : ℤ) - p.2.val ∈ Set.Icc (-1) 1 } := rfl

/-- Membership characterization for `cigreNeighborMask`. -/
@[simp, grind =]
theorem mem_cigreNeighborMask_iff {p : Fin 5 × Fin 5} :
    p ∈ cigreNeighborMask ↔ (p.1.val : ℤ) - p.2.val ∈ Set.Icc (-1) 1 := Iff.rfl

/-- `cigreNeighborMask` is genuinely coordinated (includes adjacent link $(0, 1)$) yet strictly
sparse (excludes non-adjacent link $(0, 2)$). -/
theorem cigreNeighborMask_nontrivial :
    ((0 : Fin 5), (1 : Fin 5)) ∈ cigreNeighborMask ∧
      ((0 : Fin 5), (2 : Fin 5)) ∉ cigreNeighborMask := by simp [mem_cigreNeighborMask_iff]

/-- Synthesized scaled tridiagonal coordination matrix $U$ on the five-customer CIGRE feeder,
combining nearest-neighbor off-diagonal coupling ($-20$) with exact $\alpha = 0.25$ diagonal
voltage-sensitivity shaping $(H U)_{ii} = -0.25 r_{z,i}$. -/
noncomputable def cigreSynthU : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1773555 / 1717, -20, 0, 0, 0], ![-20, 2930280 / 8387, -20, 0, 0],
    ![0, -20, 1200380 / 2787, -20, 0], ![0, 0, -20, 2806230 / 10501, -20],
    ![0, 0, 0, -20, 896150 / 3893]]

/-- Definitional unfolding of `cigreSynthU`. -/
theorem cigreSynthU_def :
    cigreSynthU = ![![1773555 / 1717, -20, 0, 0, 0], ![-20, 2930280 / 8387, -20, 0, 0],
      ![0, -20, 1200380 / 2787, -20, 0], ![0, 0, -20, 2806230 / 10501, -20],
      ![0, 0, 0, -20, 896150 / 3893]] := rfl

/-- Synthesized nonnegative voltage-sensitivity envelope matrix $A$ for $(\widetilde{\mathrm{P}})$
on the five-customer CIGRE feeder. -/
noncomputable def cigreSynthA : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![140, 29, 37, 22, 20], ![91, 113, 52, 33, 30], ![95, 42, 113, 53, 50],
    ![95, 43, 91, 100, 79], ![95, 43, 92, 87, 100]]

/-- Definitional unfolding of `cigreSynthA`. -/
theorem cigreSynthA_def :
    cigreSynthA = ![![140, 29, 37, 22, 20], ![91, 113, 52, 33, 30], ![95, 42, 113, 53, 50],
      ![95, 43, 91, 100, 79], ![95, 43, 92, 87, 100]] := rfl

/-- Synthesized nonnegative control-reserve envelope matrix $V$ for $(\widetilde{\mathrm{P}})$ on
the five-customer CIGRE feeder. -/
noncomputable def cigreSynthV : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1033, 20, 0, 0, 0], ![20, 350, 20, 0, 0], ![0, 20, 431, 20, 0],
    ![0, 0, 20, 268, 20], ![0, 0, 0, 20, 231]]

/-- Definitional unfolding of `cigreSynthV`. -/
theorem cigreSynthV_def :
    cigreSynthV = ![![1033, 20, 0, 0, 0], ![20, 350, 20, 0, 0], ![0, 20, 431, 20, 0],
      ![0, 0, 20, 268, 20], ![0, 0, 0, 20, 231]] := rfl

/-- Synthesized per-bus residual disturbance bounds $\mu$ (in $\mathrm{V}^2$) on the five-customer
CIGRE feeder. -/
noncomputable def cigreSynthMu : Fin 5 → ℝ := ![1860, 1430, 1380, 1120, 1100]
/-- Definitional unfolding of `cigreSynthMu`. -/
theorem cigreSynthMu_def : cigreSynthMu = ![1860, 1430, 1380, 1120, 1100] := rfl

/-- Synthesized virtual state-box radii $r_z$ (in $\mathrm{VAr}$) on the five-customer CIGRE
feeder. -/
noncomputable def cigreSynthRz : Fin 5 → ℝ := ![560, 450, 450, 400, 400]
/-- Definitional unfolding of `cigreSynthRz`. -/
theorem cigreSynthRz_def : cigreSynthRz = ![560, 450, 450, 400, 400] := rfl

/-- Strict positivity `IsPosRadii cigreSynthRz` of the synthesized virtual state-box radii. -/
theorem isPosRadii_cigreSynthRz : IsPosRadii cigreSynthRz := by
  rw [isPosRadii_iff, cigreSynthRz_def]; intro i; fin_cases i <;> norm_num

/-- Synthesized coordinated virtual controller voltage certificate $b$ (in $\mathrm{V}^2$) on the
five-customer CIGRE feeder. -/
noncomputable def cigreSynthB : Fin 5 → ℝ := ![2300, 1800, 1760, 1550, 1550]
/-- Definitional unfolding of `cigreSynthB`. -/
theorem cigreSynthB_def : cigreSynthB = ![2300, 1800, 1760, 1550, 1550] := rfl

/-- Synthesized feeder-head linear feedforward gain vector $q_y$ on the five-customer CIGRE feeder,
rejecting over $89\%$ of the sinusoidal substation disturbance at downstream buses $4$ and $5$. -/
noncomputable def cigreSynthQY : Fin 5 → ℝ := ![2 / 5, 1, 7 / 10, 4 / 5, 1 / 2]
/-- Definitional unfolding of `cigreSynthQY`. -/
theorem cigreSynthQY_def : cigreSynthQY = ![2 / 5, 1, 7 / 10, 4 / 5, 1 / 2] := rfl

/-- Synthesized constant feedforward offset $q_\phi = 25 q_y$ centering the asymmetric substation
squared-voltage interval $[-2325, 2275]$ around its midpoint $-25$. -/
noncomputable def cigreSynthQPhi : Fin 5 → ℝ := ![10, 25, 35 / 2, 20, 25 / 2]
/-- Definitional unfolding of `cigreSynthQPhi`. -/
theorem cigreSynthQPhi_def : cigreSynthQPhi = ![10, 25, 35 / 2, 20, 25 / 2] := rfl

/-- Recovered nearest-neighbor coordinated virtual droop matrix $G = U R_z^{-1}$ on the
five-customer CIGRE feeder. -/
noncomputable def cigreSynthG : Matrix (Fin 5) (Fin 5) ℝ :=
  recoveredCoordMatrix cigreSynthU cigreSynthRz
/-- Definitional unfolding of `cigreSynthG`. -/
theorem cigreSynthG_def : cigreSynthG = recoveredCoordMatrix cigreSynthU cigreSynthRz := rfl

/-- Entrywise evaluation of `cigreSynthG`. -/
@[simp, grind =]
theorem cigreSynthG_apply (i j : Fin 5) :
    cigreSynthG i j = cigreSynthU i j * (cigreSynthRz j)⁻¹ := by
  rw [cigreSynthG_def, recoveredCoordMatrix_apply _ isPosRadii_cigreSynthRz]

/-- `cigreSynthG` is genuinely non-diagonal ($G_{0,1} = -2 / 45 \ne 0$) while respecting the
nearest-neighbor communication mask ($G_{0,2} = 0$). -/
theorem cigreSynthG_nonDiag_and_sparse :
    cigreSynthG 0 1 ≠ 0 ∧ cigreSynthG 0 2 = 0 := by
  rw [cigreSynthG_apply, cigreSynthG_apply, cigreSynthU_def, cigreSynthRz_def]; norm_num

private lemma cigre_HU_bounds (i j : Fin 5) :
    0 ≤ cigreSynthA i j ∧
      -cigreSynthA i j ≤ (sensitivityMatrix cigreX cigreX' * cigreSynthU) i j ∧
      (sensitivityMatrix cigreX cigreX' * cigreSynthU) i j ≤ cigreSynthA i j := by
  rw [Matrix.mul_apply, sum_fin5, cigreSensitivity_eq, cigreSynthU_def, cigreSynthA_def]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma cigre_U_bounds (i j : Fin 5) :
    0 ≤ cigreSynthV i j ∧
      -cigreSynthV i j ≤ cigreSynthU i j ∧ cigreSynthU i j ≤ cigreSynthV i j := by
  rw [cigreSynthU_def, cigreSynthV_def]; fin_cases i <;> fin_cases j <;> norm_num

private lemma cigre_HU_diag_eq (i : Fin 5) :
    (sensitivityMatrix cigreX cigreX' * cigreSynthU) i i = -cigreAlpha * cigreSynthRz i := by
  rw [Matrix.mul_apply, sum_fin5, cigreSensitivity_eq, cigreSynthU_def, cigreAlpha_def,
    cigreSynthRz_def]
  fin_cases i <;> norm_num

private lemma cigre_residual_vertices {y₀' : ℝ} (hy₀' : y₀' ∈ ({(-2325 : ℝ), 2275} : Set ℝ))
    (i : Fin 5) :
    -cigreSynthMu i +
        exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad i ≤
      y₀' + (sensitivityMatrix cigreX cigreX' *ᵥ (cigreSynthQPhi + y₀' • cigreSynthQY)) i ∧
    y₀' + (sensitivityMatrix cigreX cigreX' *ᵥ (cigreSynthQPhi + y₀' • cigreSynthQY)) i ≤
      cigreSynthMu i -
        exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad i := by
  simp only [Matrix.mulVec, dotProduct, sum_fin5, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cigreSensitivity_eq, cigreExogenousPhiBound_eq, cigreSynthMu_def, cigreSynthQPhi_def,
    cigreSynthQY_def]
  rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
  · fin_cases i <;> norm_num
  · rw [Set.mem_singleton_iff.mp hs]; fin_cases i <;> norm_num

/-- Feasibility of the joint controller and certificate synthesis linear program
$(\widetilde{\mathrm{P}})$ on the unmodified five-customer European CIGRE feeder under the
nearest-neighbor communication mask `cigreNeighborMask` and exact $\alpha = 0.25$ diagonal
shaping, for any initial virtual state satisfying $|z_0(i)| \le r_{z,i}$. -/
theorem isJointSynthesisLPFeasible_cigre_of_init {z₀ : Fin 5 → ℝ}
    (hz₀ : ∀ i : Fin 5, |z₀ i| ≤ cigreSynthRz i) :
    IsJointSynthesisLPFeasible cigreNeighborMask (sensitivityMatrix cigreX cigreX') cigreSlope z₀
      (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
      (-2325) 2275 (fun _ ↦ 1) cigreReactiveMax (fun _ ↦ cigreAlpha) (fun _ ↦ cigreAlpha)
      cigreSynthU cigreSynthA cigreSynthV cigreSynthMu cigreSynthRz cigreSynthB
      cigreSynthQPhi cigreSynthQY := by
  rw [isJointSynthesisLPFeasible_iff]
  refine ⟨fun i j hij ↦ ?_, cigre_HU_bounds, cigre_U_bounds, fun _ hy₀' i ↦
    cigre_residual_vertices hy₀' i, fun i ↦ ?_, fun i ↦ ⟨hz₀ i, ?_, ?_⟩,
    fun y₀' hy₀' i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_cigreNeighborMask_iff] at hij; rw [cigreSynthU_def]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [sum_fin5, cigreSynthA_def, cigreSynthMu_def, cigreSynthB_def]; fin_cases i <;> norm_num
  · rw [cigreSlope_apply, cigreSynthB_def, cigreSynthRz_def]; fin_cases i <;> norm_num
  · rw [cigreSynthRz_def]; fin_cases i <;> norm_num
  · have hQ : cigreCapLo i ≤ cigreReactiveMax i := cigreCapLo_le_reactiveMax i
    have hV : -cigreCapLo i + (∑ j : Fin 5, cigreSynthV i j) ≤
        cigreSynthQPhi i + y₀' * cigreSynthQY i ∧
      cigreSynthQPhi i + y₀' * cigreSynthQY i ≤
        cigreCapLo i - (∑ j : Fin 5, cigreSynthV i j) := by
      rw [sum_fin5, cigreSynthV_def, cigreSynthQPhi_def, cigreSynthQY_def]
      rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
      · fin_cases i <;> norm_num [cigreCapLo]
      · rw [Set.mem_singleton_iff.mp hs]; fin_cases i <;> norm_num [cigreCapLo]
    exact ⟨by linarith [hV.1], by linarith [hV.2]⟩
  · rw [cigre_HU_diag_eq i]; exact ⟨le_rfl, le_rfl⟩
  · rw [cigreSynthMu_def, cigreSynthB_def, cigreSynthRz_def]; fin_cases i <;> norm_num

/-- Feasibility of $(\widetilde{\mathrm{P}})$ on the unmodified five-customer European CIGRE
feeder with zero initial virtual state ($z_0 = 0$). -/
theorem isJointSynthesisLPFeasible_cigre :
    IsJointSynthesisLPFeasible cigreNeighborMask (sensitivityMatrix cigreX cigreX') cigreSlope 0
      (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
      (-2325) 2275 (fun _ ↦ 1) cigreReactiveMax (fun _ ↦ cigreAlpha) (fun _ ↦ cigreAlpha)
      cigreSynthU cigreSynthA cigreSynthV cigreSynthMu cigreSynthRz cigreSynthB
      cigreSynthQPhi cigreSynthQY :=
  isJointSynthesisLPFeasible_cigre_of_init fun i ↦ by simpa using (isPosRadii_cigreSynthRz i).le

/-- All-time closed-loop sparsity, virtual state-box invariance, reactive-power reserve,
apparent-power capability circle feasibility, and bus voltage certificates for the synthesized
nearest-neighbor coordinated virtual controller on the five-customer CIGRE feeder. -/
theorem cigre_joint_synthesis_certificates {ρ q_c y z q_g : ℝ → Fin 5 → ℝ}
    (hExo : IsExogenousBounded ρ q_c cigreRhoBar cigreReactiveLoad)
    (hz₀ : ∀ i : Fin 5, |z 0 i| ≤ cigreSynthRz i)
    (hqg : q_g = virtualCommand cigreSynthG z
      (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation))
    (hTraj : IsDroopTrajectory cigreTau cigreDroop y z)
    (hy : ∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix cigreX cigreX') (q_g t)
      (exogenousPhi cigreR cigreX cigreR' cigreX' (ρ t) (q_c t)) (cigreHeadDeviation t)) :
    (∀ i j : Fin 5, (i, j) ∉ cigreNeighborMask → cigreSynthG i j = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin 5, |z t i| ≤ cigreSynthRz i) ∧
      (∀ t ≥ 0, ∀ i : Fin 5, |q_g t i| ≤ cigreReactiveMax i) ∧
      (∀ t ≥ 0, ∀ i : Fin 5,
        cigreActiveGen i ^ 2 + q_g t i ^ 2 ≤ cigreApparentRating i ^ 2) ∧
      (∀ t ≥ 0, ∀ i : Fin 5, |y t i| ≤ cigreSynthB i) := by
  obtain ⟨hSp, hz, hq, hyB⟩ := joint_synthesis_certificates cigreTau_pos cigreR_nonneg
    cigreX_nonneg cigreR'_nonneg cigreX'_nonneg (fun _ ↦ zero_lt_one)
    isSectorBoundedDroop_cigreDroop hExo isFeederHeadBounded_cigreHeadDeviation
    (isJointSynthesisLPFeasible_cigre_of_init hz₀) cigreSynthG_def hqg hTraj hy
  exact ⟨hSp, hz, hq, fun t ht i ↦ cigre_peakGen_sq_add_sq_le (hq t ht i), hyB⟩

/-- Direct Baran–Wu radial DistFlow coordinated voltage certificate
$|230^2 - v_i^2(t)| \le b_i$ and apparent-power circle feasibility on the five-customer CIGRE
feeder. -/
theorem cigre_joint_synthesis_certificates_distFlow {ρ q_c z q_g : ℝ → Fin 5 → ℝ}
    {P Q vHatSq : ℝ → Fin 6 → ℝ} {vSq : ℝ → Fin 5 → ℝ}
    (hExo : IsExogenousBounded ρ q_c cigreRhoBar cigreReactiveLoad)
    (hvHat₀ : ∀ t, vHatSq t 0 = (cigreHeadVoltage t) ^ 2)
    (hFlow : ∀ t ≥ 0,
      IsRadialDistFlow cigreR cigreX cigreR' cigreX' (ρ t) (netPower (q_g t) (q_c t))
        (P t) (Q t) (vHatSq t) (vSq t))
    (hz₀ : ∀ i : Fin 5, |z 0 i| ≤ cigreSynthRz i)
    (hqg : q_g = virtualCommand cigreSynthG z
      (affineFeedforward cigreSynthQPhi cigreSynthQY
        fun t ↦ cigreNominalVoltage ^ 2 - vHatSq t 0))
    (hTraj : IsDroopTrajectory cigreTau cigreDroop
      (fun t i ↦ cigreNominalVoltage ^ 2 - vSq t i) z) :
    (∀ i j : Fin 5, (i, j) ∉ cigreNeighborMask → cigreSynthG i j = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin 5, |z t i| ≤ cigreSynthRz i) ∧
      (∀ t ≥ 0, ∀ i : Fin 5, |q_g t i| ≤ cigreReactiveMax i) ∧
      (∀ t ≥ 0, ∀ i : Fin 5,
        cigreActiveGen i ^ 2 + q_g t i ^ 2 ≤ cigreApparentRating i ^ 2) ∧
      (∀ t ≥ 0, ∀ i : Fin 5, |cigreNominalVoltage ^ 2 - vSq t i| ≤ cigreSynthB i) := by
  have hy₀_eq : (fun t ↦ cigreNominalVoltage ^ 2 - vHatSq t 0) = cigreHeadDeviation := by
    ext t; rw [hvHat₀ t, cigreHeadDeviation_def]
  have hy₀ : IsFeederHeadBounded (fun t ↦ cigreNominalVoltage ^ 2 - vHatSq t 0) (-2325) 2275 := by
    rw [hy₀_eq]; exact isFeederHeadBounded_cigreHeadDeviation
  obtain ⟨hSp, hz, hq, hyB⟩ := joint_synthesis_certificates_distFlow cigreTau_pos cigreR_nonneg
    cigreX_nonneg cigreR'_nonneg cigreX'_nonneg (fun _ ↦ zero_lt_one)
    isSectorBoundedDroop_cigreDroop hExo hy₀ hFlow (isJointSynthesisLPFeasible_cigre_of_init hz₀)
    cigreSynthG_def hqg hTraj
  exact ⟨hSp, hz, hq, fun t ht i ↦ cigre_peakGen_sq_add_sq_le (hq t ht i), hyB⟩

/-- Strict three-level voltage-certificate hierarchy
$b_i < b_i^{\mathrm{het}} < b^{\mathrm{hom}}$ across all five customers on the European CIGRE
feeder: the coordinated virtual controller certificate strictly improves upon the local droop
heterogeneous certificate by more than $970\,\mathrm{V}^2$ at Customer 1 and more than
$3300\,\mathrm{V}^2$ at Customers 4 and 5, which in turn strictly improves upon the homogeneous
certificate at every bus. -/
theorem cigre_certificate_hierarchy :
    ∀ i : Fin 5,
      cigreSynthB i < cigreHetCertificate i ∧ cigreHetCertificate i < cigreHomCertificate := by
  have hLt : ∀ i : Fin 5, cigreSynthB i < cigreHetCertificate i := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := cigreHetCertificate_enclosures
    rw [cigreSynthB_def]
    exact forall_fin5.mpr
      ⟨by change (2300 : ℝ) < cigreHetCertificate 0; linarith,
        by change (1800 : ℝ) < cigreHetCertificate 1; linarith,
        by change (1760 : ℝ) < cigreHetCertificate 2; linarith,
        by change (1550 : ℝ) < cigreHetCertificate 3; linarith,
        by change (1550 : ℝ) < cigreHetCertificate 4; linarith⟩
  exact fun i ↦ ⟨hLt i, cigreHetCertificate_lt_cigreHomCertificate i⟩

/-- Subunit spectral-radius guarantee `HasSubunitGain cigreSlope (sensitivityMatrix cigreX cigreX'
* cigreSynthG)` for the synthesized nearest-neighbor coordinated controller on the CIGRE feeder,
certified via the Collatz–Wielandt quotient with positive weight `cigreSynthRz`. -/
theorem hasSubunitGain_cigreSynthG :
    HasSubunitGain cigreSlope (sensitivityMatrix cigreX cigreX' * cigreSynthG) := by
  let F := sensitivityMatrix cigreX cigreX' * cigreSynthG
  let L := effectiveGainMatrix cigreSlope F
  have hU : cigreSynthU = scaledCoordMatrix cigreSynthG cigreSynthRz :=
    (scaledCoordMatrix_recoveredCoordMatrix cigreSynthU isPosRadii_cigreSynthRz).symm
  have hLeCollatz := Matrix.perronRoot_le_collatzQuotient
    (effectiveGainMatrix_isEntrywiseNonneg cigreSlope_nonneg F) isPosRadii_cigreSynthRz
  have hCollatzLt : Matrix.collatzQuotient L cigreSynthRz < 1 := by
    rw [Matrix.collatzQuotient_def, Finset.sup'_lt_iff Finset.univ_nonempty]
    intro i _
    rw [div_lt_one (isPosRadii_cigreSynthRz i), effectiveGainMatrix_mulVec_apply]
    have hSumLe : ∑ j : Fin 5, |F i j| * cigreSynthRz j ≤ ∑ j : Fin 5, cigreSynthA i j :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul_coord_mul_radii_eq_abs_scaledVoltageSensitivity
          (sensitivityMatrix cigreX cigreX') isPosRadii_cigreSynthRz hU i j,
          scaledVoltageSensitivity_apply]
        exact abs_le.mpr (cigre_HU_bounds i j).2
    have hMulLe := mul_le_mul_of_nonneg_left hSumLe (cigreSlope_nonneg i)
    have hStrict : cigreSlope i * (∑ j : Fin 5, cigreSynthA i j) < cigreSynthRz i := by
      rw [cigreSlope_apply, sum_fin5, cigreSynthA_def, cigreSynthRz_def]
      fin_cases i <;> norm_num
    exact hMulLe.trans_lt hStrict
  exact hasSubunitGain_iff.mpr (hLeCollatz.trans_lt hCollatzLt)

/-- Feasibility of the fixed-controller reserve-aware feedforward synthesis linear program
$(\mathrm{P})$ on the unmodified five-customer European CIGRE feeder for `cigreSynthG`,
`cigreSynthQPhi`, `cigreSynthQY`, residual bound $\mu = 1860$, and uniform state-box radius
$r_{z,i} = 580$. -/
theorem isFeedforwardLPFeasible_cigre_of_init {z₀ : Fin 5 → ℝ}
    (hz₀ : ∀ i : Fin 5, |z₀ i| ≤ 580) :
    IsFeedforwardLPFeasible (sensitivityMatrix cigreX cigreX') cigreSynthG cigreSlope z₀
      (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
      (-2325) 2275 cigreReactiveMax cigreSynthQPhi cigreSynthQY 1860 (fun _ ↦ 580) := by
  have hU : cigreSynthU = scaledCoordMatrix cigreSynthG cigreSynthRz :=
    (scaledCoordMatrix_recoveredCoordMatrix cigreSynthU isPosRadii_cigreSynthRz).symm
  rw [isFeedforwardLPFeasible_iff]
  refine ⟨fun i φ' hφ' y₀' hy₀' ↦ ?_, fun i σ hσ y₀' hy₀' ↦ ?_, hz₀, fun i ↦ ?_,
    ⟨by norm_num, fun _ ↦ by norm_num⟩⟩
  · have hRes := cigre_residual_vertices hy₀' i
    have hmv : y₀' + (sensitivityMatrix cigreX cigreX' *ᵥ (cigreSynthQPhi + y₀' • cigreSynthQY)) i =
        y₀' + ∑ j : Fin 5,
          sensitivityMatrix cigreX cigreX' i j * (cigreSynthQPhi j + y₀' * cigreSynthQY j) := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmv] at hRes
    have hMuLe : cigreSynthMu i ≤ 1860 := by rw [cigreSynthMu_def]; fin_cases i <;> norm_num
    have hφnn := cigreExogenousPhiBound_nonneg i
    rcases Set.mem_insert_iff.mp hφ' with rfl | hs
    · exact ⟨by linarith [hRes.1], by linarith [hRes.2]⟩
    · rw [Set.mem_singleton_iff.mp hs]; exact ⟨by linarith [hRes.1], by linarith [hRes.2]⟩
  · have hG_le : ∀ j : Fin 5,
        |cigreSynthG i j| * 580 ≤ cigreSynthV i j * (580 / cigreSynthRz j) := fun j ↦ by
      rw [cigreSynthG_apply, abs_mul, abs_inv, abs_of_pos (isPosRadii_cigreSynthRz j)]
      have hUle : |cigreSynthU i j| ≤ cigreSynthV i j := abs_le.mpr (cigre_U_bounds i j).2
      have hpos : 0 ≤ (cigreSynthRz j)⁻¹ * 580 :=
        mul_nonneg (inv_nonneg.mpr (isPosRadii_cigreSynthRz j).le) (by norm_num)
      calc |cigreSynthU i j| * (cigreSynthRz j)⁻¹ * 580
          = |cigreSynthU i j| * ((cigreSynthRz j)⁻¹ * 580) := by ring
        _ ≤ cigreSynthV i j * ((cigreSynthRz j)⁻¹ * 580) := mul_le_mul_of_nonneg_right hUle hpos
        _ = cigreSynthV i j * (580 / cigreSynthRz j) := by ring
    have hSumLe : ∑ j : Fin 5, |cigreSynthG i j| * 580 ≤
        ∑ j : Fin 5, cigreSynthV i j * (580 / cigreSynthRz j) :=
      Finset.sum_le_sum fun j _ ↦ hG_le j
    have hCap : cigreCapLo i ≤ cigreReactiveMax i := cigreCapLo_le_reactiveMax i
    have hNum : σ * (cigreSynthQPhi i + y₀' * cigreSynthQY i) +
        (∑ j : Fin 5, cigreSynthV i j * (580 / cigreSynthRz j)) ≤ cigreCapLo i := by
      rw [sum_fin5, cigreSynthV_def, cigreSynthRz_def, cigreSynthQPhi_def, cigreSynthQY_def]
      rcases Set.mem_insert_iff.mp hσ with rfl | hσs
      · rcases Set.mem_insert_iff.mp hy₀' with rfl | hys
        · fin_cases i <;> norm_num [cigreCapLo]
        · rw [Set.mem_singleton_iff.mp hys]; fin_cases i <;> norm_num [cigreCapLo]
      · rw [Set.mem_singleton_iff.mp hσs]
        rcases Set.mem_insert_iff.mp hy₀' with rfl | hys
        · fin_cases i <;> norm_num [cigreCapLo]
        · rw [Set.mem_singleton_iff.mp hys]; fin_cases i <;> norm_num [cigreCapLo]
    linarith
  · have hHG_le : ∀ j : Fin 5,
        |(sensitivityMatrix cigreX cigreX' * cigreSynthG) i j| * 580 ≤
          cigreSynthA i j * (580 / cigreSynthRz j) := fun j ↦ by
      have hEq := abs_mul_coord_mul_radii_eq_abs_scaledVoltageSensitivity
        (sensitivityMatrix cigreX cigreX') isPosRadii_cigreSynthRz hU i j
      rw [scaledVoltageSensitivity_apply] at hEq
      have hW : |(sensitivityMatrix cigreX cigreX' * cigreSynthU) i j| ≤ cigreSynthA i j :=
        abs_le.mpr (cigre_HU_bounds i j).2
      have hRzPos := isPosRadii_cigreSynthRz j
      calc |(sensitivityMatrix cigreX cigreX' * cigreSynthG) i j| * 580
          = (|(sensitivityMatrix cigreX cigreX' * cigreSynthG) i j| * cigreSynthRz j) *
              (580 / cigreSynthRz j) := by field_simp [hRzPos.ne']
        _ = |(sensitivityMatrix cigreX cigreX' * cigreSynthU) i j| * (580 / cigreSynthRz j) := by
              rw [hEq]
        _ ≤ cigreSynthA i j * (580 / cigreSynthRz j) :=
              mul_le_mul_of_nonneg_right hW (div_nonneg (by norm_num) hRzPos.le)
    have hSumLe : ∑ j : Fin 5, |(sensitivityMatrix cigreX cigreX' * cigreSynthG) i j| * 580 ≤
        ∑ j : Fin 5, cigreSynthA i j * (580 / cigreSynthRz j) :=
      Finset.sum_le_sum fun j _ ↦ hHG_le j
    have hNum : cigreSlope i *
        ((∑ j : Fin 5, cigreSynthA i j * (580 / cigreSynthRz j)) + 1860) ≤ 580 := by
      rw [cigreSlope_apply, sum_fin5, cigreSynthA_def, cigreSynthRz_def]
      fin_cases i <;> norm_num
    linarith [mul_le_mul_of_nonneg_left hSumLe (cigreSlope_nonneg i)]

/-- Feasibility of the reserve-aware feedforward synthesis linear program
(`IsFeedforwardLPFeasible`) on the unmodified five-customer CIGRE feeder at $z_0 = 0$. -/
theorem isFeedforwardLPFeasible_cigre :
    IsFeedforwardLPFeasible (sensitivityMatrix cigreX cigreX') cigreSynthG cigreSlope 0
      (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
      (-2325) 2275 cigreReactiveMax cigreSynthQPhi cigreSynthQY 1860 (fun _ ↦ 580) :=
  isFeedforwardLPFeasible_cigre_of_init fun _ ↦ by norm_num

/-- Closed-loop residual, virtual state, voltage, and inverter reserve certificates from the
reserve-aware feedforward synthesis linear program (`feedforward_lp_certificates`) on the
five-customer European CIGRE feeder. -/
theorem cigre_feedforward_lp_certificates {ρ q_c y z q_g r : ℝ → Fin 5 → ℝ}
    (hExo : IsExogenousBounded ρ q_c cigreRhoBar cigreReactiveLoad)
    (hz₀ : ∀ i : Fin 5, |z 0 i| ≤ 580)
    (hTraj : IsDroopTrajectory cigreTau cigreDroop y z)
    (hqg : q_g = virtualCommand cigreSynthG z
      (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation))
    (hr : r = coordinatedResidual (sensitivityMatrix cigreX cigreX')
      (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation)
      (exogenousAggregate (fun t ↦ exogenousPhi cigreR cigreX cigreR' cigreX' (ρ t) (q_c t))
        cigreHeadDeviation))
    (hy : ∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix cigreX cigreX') (q_g t)
      (exogenousPhi cigreR cigreX cigreR' cigreX' (ρ t) (q_c t)) (cigreHeadDeviation t))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    (|r t i| ≤ 1860 ∧ |z t i| ≤ 580) ∧
      |y t i| ≤
        ∑ j : Fin 5, |(sensitivityMatrix cigreX cigreX' * cigreSynthG) i j| * 580 + 1860 ∧
      |q_g t i| ≤ cigreReactiveMax i :=
  feedforward_lp_certificates cigreTau_pos cigreR_nonneg cigreX_nonneg cigreR'_nonneg
    cigreX'_nonneg isSectorBoundedDroop_cigreDroop hExo isFeederHeadBounded_cigreHeadDeviation
    (isFeedforwardLPFeasible_cigre_of_init hz₀) hTraj hqg hr hy t ht i

/-- Complete unconditional closed-loop Baran–Wu radial DistFlow and virtual-droop trajectory
witness on the five-customer European CIGRE feeder: exhibits explicit time-varying branch flows
$(P, Q)$, connection and customer squared voltages $(\hat v^2, v^2)$, sinusoidal feeder-head
voltage $\hat v_0(t) = 230 + 5 \sin(t)$, prosumer injections $(\rho, q_c)$, dead-zone
piecewise-affine droop law ($d = 0.2325$, $y_{\max} = 14899.4\,\mathrm{V}^2$, $\bar K_i \le
Q_i^{\max}$), nonzero virtual state trajectory $z(t)$, and coordinated virtual command $q_g(t)$
jointly inhabiting `IsRadialDistFlow`, `IsDroopTrajectory`, `IsSectorBoundedDroop`,
`IsExogenousBounded`, `IsFeederHeadBounded`, `HasSubunitGain`, `IsFeedforwardLPFeasible`,
`IsJointSynthesisLPFeasible`, and the apparent-power circle $\rho_{g,i}^2 + q_{g,i}^2(t) \le
\bar s_i^2$. -/
theorem exists_cigre_closedLoop_distFlow_witness :
    ∃ (K : Fin 5 → ℝ → ℝ) (KBar : Fin 5 → ℝ)
      (P Q vHatSq : ℝ → Fin 6 → ℝ) (vSq y z q_g r : ℝ → Fin 5 → ℝ),
      (∀ i, 0 < KBar i ∧ KBar i ≤ cigreReactiveMax i) ∧
      IsSectorBoundedDroop K cigreSlope KBar ∧
      z 0 ≠ 0 ∧ cigreSynthG 0 1 ≠ 0 ∧ cigreSynthG 0 2 = 0 ∧
      cigreSynthQPhi ≠ 0 ∧ cigreSynthQY ≠ 0 ∧
      HasSubunitGain cigreSlope (sensitivityMatrix cigreX cigreX' * cigreSynthG) ∧
      IsFeedforwardLPFeasible (sensitivityMatrix cigreX cigreX') cigreSynthG cigreSlope (z 0)
        (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
        (-2325) 2275 cigreReactiveMax cigreSynthQPhi cigreSynthQY 1860 (fun _ ↦ 580) ∧
      IsJointSynthesisLPFeasible cigreNeighborMask (sensitivityMatrix cigreX cigreX')
        cigreSlope (z 0)
        (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad)
        (-2325) 2275 (fun _ ↦ 1) cigreReactiveMax (fun _ ↦ cigreAlpha) (fun _ ↦ cigreAlpha)
        cigreSynthU cigreSynthA cigreSynthV cigreSynthMu cigreSynthRz cigreSynthB
        cigreSynthQPhi cigreSynthQY ∧
      (∀ t, vHatSq t 0 = (cigreHeadVoltage t) ^ 2) ∧
      (∀ t ≥ 0,
        IsRadialDistFlow cigreR cigreX cigreR' cigreX' cigreNetActive
          (netPower (q_g t) cigreReactiveLoad) (P t) (Q t) (vHatSq t) (vSq t)) ∧
      (∀ t, y t = fun i ↦ cigreNominalVoltage ^ 2 - vSq t i) ∧
      q_g = virtualCommand cigreSynthG z
        (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation) ∧
      r = coordinatedResidual (sensitivityMatrix cigreX cigreX')
        (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation)
        (exogenousAggregate
          (fun _ ↦ exogenousPhi cigreR cigreX cigreR' cigreX' cigreNetActive cigreReactiveLoad)
          cigreHeadDeviation) ∧
      IsDroopTrajectory cigreTau K y z ∧
      (∀ t ≥ 0, ∀ i : Fin 5,
        |z t i| ≤ cigreSynthRz i ∧
          |q_g t i| ≤ cigreReactiveMax i ∧
          cigreActiveGen i ^ 2 + q_g t i ^ 2 ≤ cigreApparentRating i ^ 2 ∧
          |y t i| ≤ cigreSynthB i ∧
          |r t i| ≤ 1860) := by
  let KBar : Fin 5 → ℝ := fun i ↦ min (cigreReactiveMax i) 2900
  let K : Fin 5 → ℝ → ℝ := fun i ↦
    piecewiseAffineDroop (-cigreYMax) (-2301) 2301 cigreYMax (KBar i)
  let z₀ : Fin 5 → ℝ := ![10, -10, 10, -10, 10]
  let z : ℝ → Fin 5 → ℝ := fun t i ↦ z₀ i * Real.exp (-t)
  let q_g : ℝ → Fin 5 → ℝ :=
    virtualCommand cigreSynthG z (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation)
  let r : ℝ → Fin 5 → ℝ := coordinatedResidual (sensitivityMatrix cigreX cigreX')
    (affineFeedforward cigreSynthQPhi cigreSynthQY cigreHeadDeviation)
    (exogenousAggregate
      (fun _ ↦ exogenousPhi cigreR cigreX cigreR' cigreX' cigreNetActive cigreReactiveLoad)
      cigreHeadDeviation)
  let sol := fun t ↦ Classical.choose
    (existsUnique_cigre_isRadialDistFlow cigreNetActive (q_g t) cigreReactiveLoad t)
  let P : ℝ → Fin 6 → ℝ := fun t ↦ (sol t).1
  let Q : ℝ → Fin 6 → ℝ := fun t ↦ (sol t).2.1
  let vHatSq : ℝ → Fin 6 → ℝ := fun t ↦ (sol t).2.2.1
  let vSq : ℝ → Fin 5 → ℝ := fun t ↦ (sol t).2.2.2
  let y : ℝ → Fin 5 → ℝ := fun t i ↦ cigreNominalVoltage ^ 2 - vSq t i
  have hSol : ∀ t, vHatSq t 0 = (cigreHeadVoltage t) ^ 2 ∧
      IsRadialDistFlow cigreR cigreX cigreR' cigreX' cigreNetActive
        (netPower (q_g t) cigreReactiveLoad) (P t) (Q t) (vHatSq t) (vSq t) :=
    fun t ↦ (Classical.choose_spec
      (existsUnique_cigre_isRadialDistFlow cigreNetActive (q_g t) cigreReactiveLoad t)).1
  have hKBar_bounds : ∀ i : Fin 5, 0 < KBar i ∧ KBar i ≤ cigreReactiveMax i := fun i ↦
    ⟨lt_min (cigreReactiveMax_pos i) (by norm_num), min_le_left _ _⟩
  have hK : IsSectorBoundedDroop K cigreSlope KBar := by
    refine (isSectorBoundedDroop_piecewiseAffineDroop_iff
      (yMin := fun _ ↦ -cigreYMax) (yM := fun _ ↦ -2301) (yN := fun _ ↦ 2301)
      (yMax := fun _ ↦ cigreYMax) (KBar := KBar) (d := cigreSlope)
      (fun _ ↦ by rw [cigreYMax_def]; norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by rw [cigreYMax_def]; norm_num)).mpr fun i ↦ ?_
    have h2900 : KBar i ≤ 2900 := min_le_right _ _
    rw [cigreSlope_apply, cigreYMax_def]
    exact ⟨(hKBar_bounds i).1.le, by linarith, by linarith⟩
  have hz0_eq : z 0 = z₀ := by ext i; simp [z]
  have hz0_rz : ∀ i : Fin 5, |z 0 i| ≤ cigreSynthRz i := fun i ↦ by
    rw [hz0_eq, cigreSynthRz_def]; fin_cases i <;> norm_num [z₀]
  have hz0_580 : ∀ i : Fin 5, |z 0 i| ≤ 580 := fun i ↦ by
    rw [hz0_eq]; fin_cases i <;> norm_num [z₀]
  have hz_box : ∀ t ≥ 0, z t ∈ stateBox cigreSynthRz := fun t ht ↦ by
    rw [mem_stateBox_iff]; intro i
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [z]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul : |z₀ i| * Real.exp (-t) ≤ |z₀ i| := by
      simpa using mul_le_mul_of_nonneg_left hexp (abs_nonneg (z₀ i))
    exact hmul.trans (by rw [← hz0_eq]; exact hz0_rz i)
  have hy_out : ∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix cigreX cigreX') (q_g t)
      (exogenousPhi cigreR cigreX cigreR' cigreX' cigreNetActive cigreReactiveLoad)
      (cigreHeadDeviation t) := fun t _ ↦ by
    have hDiff := (hSol t).2.voltageDiff_eq_voltageOutput cigreNominalVoltage
    rwa [show cigreNominalVoltage ^ 2 - vHatSq t 0 = cigreHeadDeviation t by
      rw [(hSol t).1, cigreHeadDeviation_def]] at hDiff
  have hFeasJoint := isJointSynthesisLPFeasible_cigre_of_init hz0_rz
  have hFeasFF := isFeedforwardLPFeasible_cigre_of_init hz0_580
  have hU : cigreSynthU = scaledCoordMatrix cigreSynthG cigreSynthRz :=
    (scaledCoordMatrix_recoveredCoordMatrix cigreSynthU isPosRadii_cigreSynthRz).symm
  have hφ_mem : ∀ (t : ℝ), t ≥ 0 → ∀ i : Fin 5,
      exogenousPhi cigreR cigreX cigreR' cigreX' cigreNetActive cigreReactiveLoad i ∈
        Set.Icc
          (-exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad i)
          (exogenousPhiBound cigreR cigreX cigreR' cigreX' cigreRhoBar cigreReactiveLoad i) :=
    fun _ _ i ↦ abs_le.mp
      (abs_exogenousPhi_le_of_abs_le cigreR_nonneg cigreX_nonneg cigreR'_nonneg cigreX'_nonneg
        (fun j ↦ by rw [cigreNetActive_apply, cigreRhoBar_apply])
        (fun j ↦ by rw [abs_of_nonneg (cigreReactiveLoad_nonneg j)]) i)
  have hy_le_B : ∀ t ≥ 0, ∀ i : Fin 5, |y t i| ≤ cigreSynthB i := fun t ht i ↦
    (abs_voltage_le_neighborhood_envelope
      (φ := fun _ ↦ exogenousPhi cigreR cigreX cigreR' cigreX' cigreNetActive cigreReactiveLoad)
      isFeederHeadBounded_cigreHeadDeviation isPosRadii_cigreSynthRz hU rfl hFeasJoint.W_bounds
      (hFeasJoint.residual_vertex_abs_le cigreExogenousPhiBound_nonneg) hz_box hφ_mem hy_out ht
      i).trans (hFeasJoint.envelope_le_b i)
  have hTraj : IsDroopTrajectory cigreTau K y z := by
    rw [isDroopTrajectory_iff]; intro t ht i
    have hy_2300 : |y t i| ≤ 2300 := (hy_le_B t ht i).trans
      (by rw [cigreSynthB_def]; fin_cases i <;> norm_num)
    obtain ⟨hylo, hyhi⟩ := abs_le.mp hy_2300
    have hK0 : K i (y t i) = 0 := by
      dsimp only [K]; rw [piecewiseAffineDroop_apply, cigreYMax_def]
      simp [show ¬(y t i ≤ -14899.4) by linarith, show ¬(y t i ≤ -2301) by linarith,
        show y t i ≤ 2301 by linarith]
    rw [hK0, cigreTau_apply, mul_zero, add_zero]
    exact (((hasDerivAt_id t).neg.exp).const_mul (z₀ i)).congr_deriv
      (by dsimp only [z, Pi.neg_apply, id_eq]; ring)
  have hJointCert := joint_synthesis_certificates cigreTau_pos cigreR_nonneg cigreX_nonneg
    cigreR'_nonneg cigreX'_nonneg (fun _ ↦ zero_lt_one) hK isExogenousBounded_cigre_const
    isFeederHeadBounded_cigreHeadDeviation hFeasJoint cigreSynthG_def rfl hTraj hy_out
  have hFFCert := fun t ht i ↦ feedforward_lp_certificates cigreTau_pos cigreR_nonneg cigreX_nonneg
    cigreR'_nonneg cigreX'_nonneg hK isExogenousBounded_cigre_const
    isFeederHeadBounded_cigreHeadDeviation hFeasFF hTraj rfl rfl hy_out t ht i
  refine ⟨K, KBar, P, Q, vHatSq, vSq, y, z, q_g, r, hKBar_bounds, hK,
    fun h ↦ by have h0 := congrFun h 0; rw [hz0_eq] at h0; norm_num [z₀] at h0,
    cigreSynthG_nonDiag_and_sparse.1, cigreSynthG_nonDiag_and_sparse.2,
    fun h ↦ by have h0 := congrFun h 0; rw [cigreSynthQPhi_def] at h0; norm_num at h0,
    fun h ↦ by have h0 := congrFun h 0; rw [cigreSynthQY_def] at h0; norm_num at h0,
    hasSubunitGain_cigreSynthG, hFeasFF, hFeasJoint,
    fun t ↦ (hSol t).1, fun t _ ↦ (hSol t).2, fun _ ↦ rfl, rfl, rfl, hTraj,
    fun t ht i ↦ ⟨hJointCert.2.1 t ht i, hJointCert.2.2.1 t ht i,
      cigre_peakGen_sq_add_sq_le (hJointCert.2.2.1 t ht i), hJointCert.2.2.2 t ht i,
      (hFFCert t ht i).1.1⟩⟩

end CoordinatedSynthesis

end Papers.arxiv_2608_11141
