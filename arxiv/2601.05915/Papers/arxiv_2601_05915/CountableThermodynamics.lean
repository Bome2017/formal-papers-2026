module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.LocalPressureDuality
public import Papers.arxiv_2601_05915.CountableBernoulli

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Countable-Alphabet Thermodynamic Formalism for the $p$-adic Schneider Map

Variational topological pressure, exact Carathéodory--Gibbs evaluation and uniqueness of
equilibrium states $\nu_t$ for $-t \log \psi$, periodic-point and Sarig subsystem pressure limits,
real-analyticity and strict convexity of $t \mapsto P(-t \log \psi)$, and identification of the
normalized $p$-adic Haar measure $\mu_p$ as the unique equilibrium state at $t = 1$ for
$(T_p, p\mathbb{Z}_p \setminus F)$ under standard Lean axioms:
1. **Variational pressure and equilibrium states**: `AdmissibleInvariantMeasure`,
   `measureVariationalFreeEnergy`, `variationalPressure`, `IsVariationalEquilibrium`, and
   `geomVariationalPressure`.
2. **Countable Carathéodory--Gibbs variational principle**: ambient Kolmogorov--Sinai entropy
   `kolmogorovSinaiEntropy_geomAmbientEquilibrium`, closed-form evaluation
   `geomVariationalPressure_of_pos`, divergence `geomVariationalPressure_of_nonpos`, and strict
   uniqueness `isVariationalEquilibrium_geomEquilibriumMeasure_iff` and
   `existsUnique_variationalEquilibrium_geomPotential`.
3. **Periodic-point pressure, Sarig subsystem convergence, and regularity**: periodic-point
   partition sums (`periodic_geomPressure_eq`, `tendsto_periodic_geomPressure`,
   `tsum_periodicPt_exp_birkhoffSum_geomPotential`), Sarig subsystem limits
   `tendsto_boundedGeomPressure_pos` and `tendsto_boundedGeomPressure_ereal`, real-analyticity
   `analyticOnNhd_geomPressureReal`, derivative `hasDerivAt_geomPressureReal`, strict antitonicity,
   strict convexity, and $0^+$ blow-up.
4. **Haar equilibrium state at $t = 1$**: `geomAmbientEquilibrium_one`, $T_p$-ergodic invariance of
   `padicHaar p`, exact Haar integral and Kolmogorov--Sinai entropy $\frac{p}{p - 1} \log p$, and
   full Hausdorff dimension `lyapunovSpectrum_padicHaar_mean`.

## Main declarations
- `Papers.arxiv_2601_05915.AdmissibleInvariantMeasure`,
  `Papers.arxiv_2601_05915.measureVariationalFreeEnergy`,
  `Papers.arxiv_2601_05915.variationalPressure`,
  `Papers.arxiv_2601_05915.IsVariationalEquilibrium`,
  `Papers.arxiv_2601_05915.geomVariationalPressure`.
- `Papers.arxiv_2601_05915.kolmogorovSinaiEntropy_geomAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.geomVariationalPressure_of_pos`,
  `Papers.arxiv_2601_05915.geomVariationalPressure_of_nonpos`,
  `Papers.arxiv_2601_05915.geomVariationalPressure_eq`,
  `Papers.arxiv_2601_05915.isVariationalEquilibrium_geomEquilibriumMeasure_iff`,
  `Papers.arxiv_2601_05915.existsUnique_variationalEquilibrium_geomPotential`.
- `Papers.arxiv_2601_05915.periodic_geomPressure_eq`,
  `Papers.arxiv_2601_05915.tendsto_periodic_geomPressure`,
  `Papers.arxiv_2601_05915.tsum_periodicPt_exp_birkhoffSum_geomPotential`,
  `Papers.arxiv_2601_05915.tendsto_boundedGeomPressure_pos`,
  `Papers.arxiv_2601_05915.tendsto_boundedGeomPressure_ereal`,
  `Papers.arxiv_2601_05915.analyticOnNhd_geomPressureReal`,
  `Papers.arxiv_2601_05915.hasDerivAt_geomPressureReal`,
  `Papers.arxiv_2601_05915.strictAntiOn_geomPressureReal`,
  `Papers.arxiv_2601_05915.strictConvexOn_geomPressureReal`,
  `Papers.arxiv_2601_05915.tendsto_geomPressureReal_nhdsGT_zero`.
- `Papers.arxiv_2601_05915.geomAmbientEquilibrium_one`,
  `Papers.arxiv_2601_05915.measurePreserving_schneiderMap_padicHaar`,
  `Papers.arxiv_2601_05915.ergodic_schneiderMap_padicHaar`,
  `Papers.arxiv_2601_05915.integral_log_geomPotential_padicHaar`,
  `Papers.arxiv_2601_05915.kolmogorovSinaiEntropy_geomEquilibriumMeasure_one`,
  `Papers.arxiv_2601_05915.kolmogorovSinaiEntropy_schneiderMap_padicHaar`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_padicHaar_mean`.

## Source correspondence
Sections 2 and 4 (`Lyapunov_scheinder.tex`, lines 610--619 and 755--810) of Matias Alvarado and
Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$*
(`arXiv:2601.05915`):
- `\label{DefPressure}` (line 614): `AdmissibleInvariantMeasure`, `measureVariationalFreeEnergy`,
  `variationalPressure`, `IsVariationalEquilibrium`.
- `\label{TopPressureSarig}` (line 759): `periodic_geomPressure_eq`,
  `tendsto_periodic_geomPressure`, `tsum_periodicPt_exp_birkhoffSum_geomPotential`.
- `\label{TopPressure}` (lines 780--788): `geomVariationalPressure_of_pos`,
  `geomVariationalPressure_of_nonpos`, `geomVariationalPressure_eq`,
  `isVariationalEquilibrium_geomEquilibriumMeasure_iff`,
  `existsUnique_variationalEquilibrium_geomPotential`.
- `\label{Remark1}` (lines 789--794): `geomPressureReal_one`, `geomVariationalPressure_one`,
  `geomAmbientEquilibrium_one`, `integral_log_geomPotential_padicHaar`,
  `kolmogorovSinaiEntropy_geomEquilibriumMeasure_one`,
  `kolmogorovSinaiEntropy_schneiderMap_padicHaar`, `lyapunovSpectrum_padicHaar_mean`.
- `\label{SarigConvergence}` (line 809): `tendsto_boundedGeomPressure_pos`,
  `tendsto_boundedGeomPressure_ereal`.

## Formalization Notes
None.
-/

public section

open Dynamics Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2601_05915

/-! ### 1. Variational Topological Pressure and Equilibrium States -/

section VariationalPressureDefs
variable (p : ℕ) [hp : Fact p.Prime]

/-- Admissible $T_p$-invariant Borel probability measures on `↥((finiteExpansionSet p)ᶜ)` for a
potential $\rho$, satisfying the one-sided integrability condition $-\int \rho \, d\mu < \infty$. -/
def AdmissibleInvariantMeasure (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (μ : Measure ↥((finiteExpansionSet p)ᶜ)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving (schneiderRestrict p) μ μ ∧
    (∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ) < ⊤
lemma admissibleInvariantMeasure_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (μ : Measure ↥((finiteExpansionSet p)ᶜ)) :
    AdmissibleInvariantMeasure p ρ μ =
      (IsProbabilityMeasure μ ∧ MeasurePreserving (schneiderRestrict p) μ μ ∧
        (∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ) < ⊤) := by
  unfold AdmissibleInvariantMeasure; rfl
@[simp, grind =] theorem admissibleInvariantMeasure_iff {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)} :
    AdmissibleInvariantMeasure p ρ μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving (schneiderRestrict p) μ μ ∧
        (∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ) < ⊤ := by
  unfold AdmissibleInvariantMeasure; rfl

/-- Extended-real variational free energy $h_\mu(T_p) + \int \rho^+ \, d\mu - \int \rho^- \, d\mu$
on `↥((finiteExpansionSet p)ᶜ)`, well-defined without indeterminate subtraction whenever
`∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ < ⊤`. -/
noncomputable def measureVariationalFreeEnergy (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (μ : Measure ↥((finiteExpansionSet p)ᶜ)) : EReal :=
  (kolmogorovSinaiEntropy (schneiderRestrict p) μ).toEReal +
    (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ).toEReal -
    (∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ).toEReal
lemma measureVariationalFreeEnergy_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (μ : Measure ↥((finiteExpansionSet p)ᶜ)) :
    measureVariationalFreeEnergy p ρ μ =
      (kolmogorovSinaiEntropy (schneiderRestrict p) μ).toEReal +
        (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ).toEReal -
        (∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ).toEReal := by
  unfold measureVariationalFreeEnergy; rfl

/-- When `kolmogorovSinaiEntropy (schneiderRestrict p) μ < ⊤` and `Integrable ρ μ`,
`measureVariationalFreeEnergy p ρ μ` coincides with the real free energy
`(kolmogorovSinaiEntropy (schneiderRestrict p) μ).toReal + ∫ x, ρ x ∂μ`. -/
theorem measureVariationalFreeEnergy_eq_coe {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)}
    (hks : kolmogorovSinaiEntropy (schneiderRestrict p) μ < ⊤) (hρ : Integrable ρ μ) :
    measureVariationalFreeEnergy p ρ μ =
      (((kolmogorovSinaiEntropy (schneiderRestrict p) μ).toReal + ∫ x, ρ x ∂μ : ℝ) : EReal) := by
  have hpos_lt : (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ) < ⊤ :=
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (ρ x)).trans_lt hρ.hasFiniteIntegral
  have hneg_lt : (∫⁻ x, ENNReal.ofReal (-ρ x) ∂μ) < ⊤ :=
    (lintegral_mono fun x ↦ (Real.ofReal_le_eNorm (-ρ x)).trans_eq
      (eNorm_neg (ρ x))).trans_lt hρ.hasFiniteIntegral
  have htoE {a : ℝ≥0∞} (ha : a < ⊤) : a.toEReal = (a.toReal : EReal) := by
    have h1 := congrArg ENNReal.toEReal (ENNReal.ofReal_toReal ha.ne).symm
    rwa [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg] at h1
  rw [measureVariationalFreeEnergy_def, htoE hks, htoE hpos_lt, htoE hneg_lt,
    ← EReal.coe_add, ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hρ,
    add_sub_assoc]

/-- Variational topological pressure
$P(\rho) = \sup \{ h_\mu(T_p) + \int \rho \, d\mu : \mu \in \mathcal{M}(p\mathbb{Z}_p \setminus F,
T_p), -\int \rho \, d\mu < \infty \}$ valued in `EReal`. -/
noncomputable def variationalPressure (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) : EReal :=
  ⨆ (μ : Measure ↥((finiteExpansionSet p)ᶜ)) (_ : AdmissibleInvariantMeasure p ρ μ),
    measureVariationalFreeEnergy p ρ μ
lemma variationalPressure_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    variationalPressure p ρ =
      ⨆ (μ : Measure ↥((finiteExpansionSet p)ᶜ)) (_ : AdmissibleInvariantMeasure p ρ μ),
        measureVariationalFreeEnergy p ρ μ := by
  unfold variationalPressure; rfl

/-- Any admissible $T_p$-invariant probability measure has free energy bounded above by
`variationalPressure p ρ`. -/
theorem le_variationalPressure {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)} (hμ : AdmissibleInvariantMeasure p ρ μ) :
    measureVariationalFreeEnergy p ρ μ ≤ variationalPressure p ρ := by
  rw [variationalPressure_def]
  exact le_iSup₂ (f := fun ν (_ : AdmissibleInvariantMeasure p ρ ν) ↦
    measureVariationalFreeEnergy p ρ ν) μ hμ

/-- Variational equilibrium state predicate for $\rho$ on `↥((finiteExpansionSet p)ᶜ)`: an
admissible $T_p$-invariant probability measure attaining finite `variationalPressure p ρ`. -/
def IsVariationalEquilibrium (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (μ : Measure ↥((finiteExpansionSet p)ᶜ)) : Prop :=
  AdmissibleInvariantMeasure p ρ μ ∧ variationalPressure p ρ ≠ ⊤ ∧
    measureVariationalFreeEnergy p ρ μ = variationalPressure p ρ
lemma isVariationalEquilibrium_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (μ : Measure ↥((finiteExpansionSet p)ᶜ)) :
    IsVariationalEquilibrium p ρ μ =
      (AdmissibleInvariantMeasure p ρ μ ∧ variationalPressure p ρ ≠ ⊤ ∧
        measureVariationalFreeEnergy p ρ μ = variationalPressure p ρ) := by
  unfold IsVariationalEquilibrium; rfl
@[simp, grind =] theorem isVariationalEquilibrium_iff {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)} :
    IsVariationalEquilibrium p ρ μ ↔
      AdmissibleInvariantMeasure p ρ μ ∧ variationalPressure p ρ ≠ ⊤ ∧
        measureVariationalFreeEnergy p ρ μ = variationalPressure p ρ := by
  unfold IsVariationalEquilibrium; rfl

/-- Variational topological pressure $P(-t \log \psi)$ of the geometric potential family
$-t \log \psi$ on `↥((finiteExpansionSet p)ᶜ)`. -/
noncomputable def geomVariationalPressure (t : ℝ) : EReal :=
  variationalPressure p (fun x ↦ -t * Real.log (geomPotential p x.1))
lemma geomVariationalPressure_def (t : ℝ) :
    geomVariationalPressure p t =
      variationalPressure p (fun x ↦ -t * Real.log (geomPotential p x.1)) := by
  unfold geomVariationalPressure; rfl

end VariationalPressureDefs

/-! ### 2. Countable Carathéodory--Gibbs Variational Principle (Theorem 4.1) -/

section CaratheodoryGibbs
variable (p : ℕ) [hp : Fact p.Prime]

private noncomputable def gibbsDefect (x y : ℝ) : ℝ :=
  (y - x) - (Real.negMulLog x + x * Real.log y)

private lemma gibbsDefect_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ gibbsDefect x y := by
  unfold gibbsDefect
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [hy.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div hy.ne' hxpos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hxpos.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hxpos.ne'] at hmul
    rw [Real.negMulLog]; linarith

private lemma gibbsDefect_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    gibbsDefect x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ by subst hxy; unfold gibbsDefect Real.negMulLog; ring⟩
  by_contra hne
  rcases hx.eq_or_lt with rfl | hxpos
  · unfold gibbsDefect at h0; simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero] at h0
    exact hy.ne' h0
  · have h := Real.log_lt_sub_one_of_pos (div_pos hy hxpos)
      (fun h1 ↦ hne ((div_eq_one_iff_eq hxpos.ne').mp h1).symm)
    rw [Real.log_div hy.ne' hxpos.ne'] at h
    have hmul := mul_lt_mul_of_pos_left h hxpos
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hxpos.ne'] at hmul
    unfold gibbsDefect Real.negMulLog at h0; linarith

private lemma gibbsDefect_eq_sub (x y : ℝ) :
    Real.negMulLog x + x * Real.log y = (y - x) - gibbsDefect x y := by
  unfold gibbsDefect; ring

/-- Exact Kolmogorov--Sinai entropy of `geomAmbientEquilibrium p t` ($t > 0$) under
`schneiderMap p`. -/
theorem kolmogorovSinaiEntropy_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    kolmogorovSinaiEntropy (schneiderMap p) (geomAmbientEquilibrium p t) =
      ENNReal.ofReal (geomPressureReal p t +
        t * Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by
  let _ := isProbabilityMeasure_geomEquilibriumMeasure p ht
  let _ := isProbabilityMeasure_geomAmbientEquilibrium p ht
  rw [← kolmogorovSinaiEntropy_geomEquilibriumMeasure p ht]
  have hle1 : kolmogorovSinaiEntropy (schneiderMap p) (geomAmbientEquilibrium p t) ≤
      kolmogorovSinaiEntropy (schneiderRestrict p) (geomEquilibriumMeasure p t) :=
    (measurePreserving_geomAmbientEquilibrium p ht).kolmogorovSinaiEntropy_le_of_semiconj
      ⟨continuous_subtype_val.measurable, (geomAmbientEquilibrium_def p t).symm⟩ (fun _ ↦ rfl)
  let s₀ : SchneiderSymbol p := (⟨1, le_rfl⟩, ⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩)
  let x₀ : ↥((finiteExpansionSet p)ᶜ) := codingHomeomorph p (fun _ ↦ s₀)
  have hx₀_fix : schneiderRestrict p x₀ = x₀ := by
    dsimp only [x₀]; rw [← codingHomeomorph_shift]; rfl
  classical
  let r : ↥(IsLocalRing.maximalIdeal ℤ_[p]) → ↥((finiteExpansionSet p)ᶜ) := fun x ↦
    if hx : x ∈ (finiteExpansionSet p)ᶜ then ⟨x, hx⟩ else x₀
  have hr_meas : Measurable r := by
    have hFc : MeasurableSet (finiteExpansionSet p)ᶜ :=
      (countable_finiteExpansionSet p).measurableSet.compl
    intro B hB
    have hpre : r ⁻¹' B =
        ((Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) '' B) ∪
          (if x₀ ∈ B then finiteExpansionSet p else ∅) := by
      ext x; by_cases hx : x ∈ (finiteExpansionSet p)ᶜ
      · have hxnot : x ∉ finiteExpansionSet p := hx
        simp only [Set.mem_preimage, r, dite_eq_left hx, Set.mem_union, Set.mem_image]
        refine ⟨fun hB' ↦ Or.inl ⟨⟨x, hx⟩, hB', rfl⟩, ?_⟩
        rintro (⟨⟨y, hy⟩, hyB, rfl⟩ | h2)
        · exact hyB
        · split_ifs at h2 with hx₀B
          · exact (hxnot h2).elim
          · exact h2.elim
      · have hxF : x ∈ finiteExpansionSet p := not_not.mp hx
        simp only [Set.mem_preimage, r, dite_eq_right hx, Set.mem_union, Set.mem_image]
        refine ⟨fun hx₀B ↦ Or.inr (by simp [hx₀B, hxF]), ?_⟩
        rintro (⟨⟨y, hy⟩, -, rfl⟩ | h2)
        · exact (hx hy).elim
        · split_ifs at h2 with hx₀B
          · exact hx₀B
          · exact h2.elim
    rw [hpre]
    refine ((MeasurableEmbedding.subtype_coe hFc).measurableSet_image.mpr hB).union ?_
    split_ifs
    · exact (countable_finiteExpansionSet p).measurableSet
    · exact MeasurableSet.empty
  have hr_conj : Function.Semiconj r (schneiderMap p) (schneiderRestrict p) := fun x ↦ by
    by_cases hx : x ∈ (finiteExpansionSet p)ᶜ
    · have hTx := schneiderMap_mem_compl_finiteExpansionSet hx
      simp only [r, dite_eq_left hx, dite_eq_left hTx]; rfl
    · have hTx : schneiderMap p x ∉ (finiteExpansionSet p)ᶜ := by
        intro hmem; apply hx; rw [mem_compl_finiteExpansionSet_iff]
        intro k; cases k with
        | zero =>
          intro h0
          exact mem_compl_finiteExpansionSet_iff.mp hmem 0
            (show (schneiderMap p)^[0] (schneiderMap p x) = 0 by
              change schneiderMap p x = 0; rw [show x = 0 from h0, schneiderMap_zero])
        | succ k =>
          simpa [Function.iterate_succ_apply] using mem_compl_finiteExpansionSet_iff.mp hmem k
      simp only [r, dite_eq_right hx, dite_eq_right hTx, hx₀_fix]
  have hr_mp : MeasurePreserving r (geomAmbientEquilibrium p t) (geomEquilibriumMeasure p t) := by
    refine ⟨hr_meas, ?_⟩
    rw [geomAmbientEquilibrium_def, Measure.map_map hr_meas continuous_subtype_val.measurable]
    have hcomp : r ∘ (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) = id :=
      funext fun ⟨x, hx⟩ ↦ by simp only [Function.comp_apply, id_eq, r, dite_eq_left hx]
    rw [hcomp, Measure.map_id]
  exact le_antisymm hle1
    ((measurePreserving_geomEquilibriumMeasure p ht).kolmogorovSinaiEntropy_le_of_semiconj
      hr_mp hr_conj)

omit hp in
private lemma measurableSet_tail_coord (N : ℕ) :
    MeasurableSet {ω : ℕ → SchneiderSymbol p | N < (ω 0).1.1} := by
  have heq : {ω : ℕ → SchneiderSymbol p | N < (ω 0).1.1} =
      (fun ω : ℕ → SchneiderSymbol p ↦ ω 0) ⁻¹' {s : SchneiderSymbol p | N < s.1.1} := rfl
  rw [heq]
  exact measurable_pi_apply 0 MeasurableSet.of_discrete

private lemma truncBlock_gibbs_bound {t : ℝ} (ht : 0 < t)
    {μ : Measure (ℕ → SchneiderSymbol p)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (TauCeti.Probability.shift (SchneiderSymbol p)) μ μ)
    (hlog : Integrable (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ) * Real.log p) μ)
    (N k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) μ
        (truncPart p N) +
      (k : ℝ) * ∫ ω, (-t * (((ω 0).1.1 : ℝ) * Real.log p)) ∂μ ≤
        (k : ℝ) * geomPressureReal p t +
          (k : ℝ) * (t * (N : ℝ) * Real.log p - geomPressureReal p t) *
            μ.real {ω | N < (ω 0).1.1} -
          ∑ w : Fin k → Option (BoundedSymbol p N),
            gibbsDefect (μ.real ((fun ω : ℕ → SchneiderSymbol p ↦
                fun i : Fin k ↦ truncSym p N (ω i.1)) ⁻¹' {w}))
              (∏ i : Fin k, truncWeight p t N (w i)) := by
  classical
  set σ := TauCeti.Probability.shift (SchneiderSymbol p)
  let g_k : (ℕ → SchneiderSymbol p) → (Fin k → Option (BoundedSymbol p N)) :=
    fun ω i ↦ truncSym p N (ω i.1)
  have hg_meas_set (S : Set (Fin k → Option (BoundedSymbol p N))) : MeasurableSet (g_k ⁻¹' S) := by
    rw [show g_k ⁻¹' S = ⋃ w ∈ (Finset.univ.filter fun w ↦ w ∈ S),
        ⋂ i : Fin k, {ω : ℕ → SchneiderSymbol p | truncSym p N (ω i.1) = w i} by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, mem_filter, Finset.mem_univ, true_and,
        exists_prop, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨g_k ω, h, fun _ ↦ rfl⟩,
        fun ⟨w, hw, hω⟩ ↦ by rwa [show g_k ω = w from funext hω]⟩]
    exact Finset.measurableSet_biUnion _ fun w _ ↦
      MeasurableSet.iInter fun i ↦ measurableSet_truncSym_coord p N i.1 (w i)
  have hsub := hμ.subadditive_partitionEntropy (truncPart_measurable p N)
  have hdyn_le : (k : ℝ) * dynamicalPartitionEntropy σ μ (truncPart p N) ≤
      partitionEntropy μ ((truncPart p N).dynamicalRefinement σ k) := by
    have hbdd : BddBelow (Set.range fun n : ℕ ↦
        partitionEntropy μ ((truncPart p N).dynamicalRefinement σ n) / (n : ℝ)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩
    have hle := hsub.lim_le_div hbdd (by omega : k ≠ 0)
    rw [Subadditive.lim, ← dynamicalPartitionEntropy_def] at hle
    have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp hle
    linarith
  rw [truncPart_dynamicalRefinement_eq, partitionEntropy_ofFibers_eq] at hdyn_le
  have hsum_w1 : ∑ w : Fin k → Option (BoundedSymbol p N),
      ∏ i : Fin k, truncWeight p t N (w i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (c : Option (BoundedSymbol p N)) ↦
      truncWeight p t N c)]
    simp [sum_truncWeight p t N]
  have hsum_μ1 : ∑ w : Fin k → Option (BoundedSymbol p N), μ.real (g_k ⁻¹' {w}) = 1 := by
    have hdisj : ((Finset.univ : Finset (Fin k → Option (BoundedSymbol p N))) :
        Set (Fin k → Option (BoundedSymbol p N))).PairwiseDisjoint fun w ↦ g_k ⁻¹' {w} :=
      fun w₁ _ w₂ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g_k
    have huniv : (⋃ w ∈ (Finset.univ : Finset (Fin k → Option (BoundedSymbol p N))),
        g_k ⁻¹' {w}) = Set.univ := by ext ω; simp
    rw [← measureReal_biUnion_finset (μ := μ) hdisj (fun w _ ↦ hg_meas_set {w}),
      huniv, probReal_univ]
  have hgibbs_id : ∑ w : Fin k → Option (BoundedSymbol p N),
        (Real.negMulLog (μ.real (g_k ⁻¹' {w})) +
          μ.real (g_k ⁻¹' {w}) * Real.log (∏ i : Fin k, truncWeight p t N (w i))) =
      -∑ w : Fin k → Option (BoundedSymbol p N),
        gibbsDefect (μ.real (g_k ⁻¹' {w})) (∏ i : Fin k, truncWeight p t N (w i)) := by
    simp_rw [gibbsDefect_eq_sub, sum_sub_distrib, hsum_w1, hsum_μ1, sub_self, zero_sub]
  have hlog_prod (w : Fin k → Option (BoundedSymbol p N)) :
       Real.log (∏ i : Fin k, truncWeight p t N (w i)) =
        ∑ i : Fin k, Real.log (truncWeight p t N (w i)) :=
    Real.log_prod fun i _ ↦ (truncWeight_pos p ht N (w i)).ne'
  have hmarg (i : Fin k) (c : Option (BoundedSymbol p N)) :
      ∑ w ∈ (Finset.univ.filter fun w : Fin k → Option (BoundedSymbol p N) ↦ w i = c),
          μ.real (g_k ⁻¹' {w}) = μ.real {ω | truncSym p N (ω 0) = c} := by
    have hdisj : ((Finset.univ.filter fun w : Fin k → Option (BoundedSymbol p N) ↦ w i = c) :
        Set (Fin k → Option (BoundedSymbol p N))).PairwiseDisjoint fun w ↦ g_k ⁻¹' {w} :=
      fun w₁ _ w₂ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g_k
    rw [← measureReal_biUnion_finset (μ := μ) hdisj (fun w _ ↦ hg_meas_set {w})]
    have hu : (⋃ w ∈ Finset.univ.filter fun w : Fin k → Option (BoundedSymbol p N) ↦ w i = c,
        g_k ⁻¹' {w}) = σ^[i.1] ⁻¹' {ω | truncSym p N (ω 0) = c} := by
      ext ω; simp only [Set.mem_iUnion, mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      have hshift_eval : (σ^[i.1] ω) 0 = ω i.1 := by simp [σ]
      rw [hshift_eval]
      exact ⟨fun ⟨w, hwi, hw⟩ ↦ by rw [← hwi, ← hw], fun hω ↦ ⟨g_k ω, hω, rfl⟩⟩
    rw [hu, Measure.real, Measure.real,
      (hμ.iterate i.1).measure_preimage (measurableSet_truncSym_coord p N 0 c).nullMeasurableSet]
  have hlog_sum : ∑ w : Fin k → Option (BoundedSymbol p N),
        μ.real (g_k ⁻¹' {w}) * Real.log (∏ i : Fin k, truncWeight p t N (w i)) =
      (k : ℝ) * ∑ c : Option (BoundedSymbol p N),
        μ.real {ω | truncSym p N (ω 0) = c} * Real.log (truncWeight p t N c) := by
    have hcoord (i : Fin k) :
        ∑ w : Fin k → Option (BoundedSymbol p N),
            μ.real (g_k ⁻¹' {w}) * Real.log (truncWeight p t N (w i)) =
          ∑ c : Option (BoundedSymbol p N),
            μ.real {ω | truncSym p N (ω 0) = c} * Real.log (truncWeight p t N c) := by
      rw [← sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun w ↦ w i)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine sum_congr rfl fun c _ ↦ ?_
      have hconst_c : ∑ w ∈ Finset.univ.filter (fun w : Fin k → Option (BoundedSymbol p N) ↦
            w i = c), μ.real (g_k ⁻¹' {w}) * Real.log (truncWeight p t N (w i)) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin k → Option (BoundedSymbol p N) ↦ w i = c),
            μ.real (g_k ⁻¹' {w}) * Real.log (truncWeight p t N c) :=
        sum_congr rfl fun w hw ↦ by rw [(mem_filter.mp hw).2]
      rw [hconst_c, ← sum_mul, hmarg i c]
    calc ∑ w : Fin k → Option (BoundedSymbol p N),
            μ.real (g_k ⁻¹' {w}) * Real.log (∏ i : Fin k, truncWeight p t N (w i))
        = ∑ w : Fin k → Option (BoundedSymbol p N),
            ∑ i : Fin k, μ.real (g_k ⁻¹' {w}) * Real.log (truncWeight p t N (w i)) := by
          refine sum_congr rfl fun w _ ↦ ?_; rw [hlog_prod w, mul_sum]
      _ = ∑ i : Fin k, ∑ w : Fin k → Option (BoundedSymbol p N),
            μ.real (g_k ⁻¹' {w}) * Real.log (truncWeight p t N (w i)) := sum_comm
      _ = ∑ _i : Fin k, ∑ c : Option (BoundedSymbol p N),
            μ.real {ω | truncSym p N (ω 0) = c} * Real.log (truncWeight p t N c) :=
          sum_congr rfl fun i _ ↦ hcoord i
      _ = (k : ℝ) * ∑ c : Option (BoundedSymbol p N),
            μ.real {ω | truncSym p N (ω 0) = c} * Real.log (truncWeight p t N c) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  let f : (ℕ → SchneiderSymbol p) → ℝ := fun ω ↦ -t * (((ω 0).1.1 : ℝ) * Real.log p)
  have hf_int : Integrable f μ := hlog.const_mul (-t)
  have hlog_c (ω : ℕ → SchneiderSymbol p) :
      Real.log (truncWeight p t N (truncSym p N (ω 0))) =
        if (ω 0).1.1 ≤ N then f ω - geomPressureReal p t
        else -t * (N : ℝ) * Real.log p := by
    by_cases hle : (ω 0).1.1 ≤ N
    · let u : BoundedSymbol p N := (⟨(ω 0).1.1, (ω 0).1.2, hle⟩, (ω 0).2)
      have hsym : truncSym p N (ω 0) = some u := by rw [truncSym_def, dite_eq_left hle]; rfl
      rw [hsym, ite_eq_left hle, truncWeight_some p t N u,
        log_geomSymbolWeight p ht (toSchneiderSymbol u)]
      have hu : ((toSchneiderSymbol u).1 : ℕ) = (ω 0).1.1 := toSchneiderSymbol_fst u
      rw [hu]; dsimp only [f]; ring
    · have hsym : truncSym p N (ω 0) = none := by rw [truncSym_def, dite_eq_right hle]; rfl
      rw [hsym, ite_eq_right hle, truncWeight_none p t N,
        Real.log_rpow (Nat.cast_pos.mpr hp.out.pos)]
  have hdecomp : (fun ω : ℕ → SchneiderSymbol p ↦
        Real.log (truncWeight p t N (truncSym p N (ω 0)))) =
      fun ω ↦ ∑ c : Option (BoundedSymbol p N),
        Real.log (truncWeight p t N c) *
          ({ω' : ℕ → SchneiderSymbol p | truncSym p N (ω' 0) = c}).indicator (fun _ ↦ 1) ω := by
    funext ω; rw [sum_eq_single (truncSym p N (ω 0))]
    · rw [Set.indicator_of_mem rfl, mul_one]
    · intro c _ hc; rw [Set.indicator_of_notMem (Ne.symm hc), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep_int : ∑ c : Option (BoundedSymbol p N),
        μ.real {ω | truncSym p N (ω 0) = c} * Real.log (truncWeight p t N c) =
      ∫ ω, Real.log (truncWeight p t N (truncSym p N (ω 0))) ∂μ := by
    rw [hdecomp, integral_finsetSum Finset.univ fun c _ ↦
      ((integrable_const (1 : ℝ)).indicator (measurableSet_truncSym_coord p N 0 c)).const_mul _]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, integral_indicator_const _ (measurableSet_truncSym_coord p N 0 c),
      smul_eq_mul, mul_one, mul_comm]
  have hcompare : ∫ ω, (f ω - geomPressureReal p t) ∂μ ≤
      ∫ ω, Real.log (truncWeight p t N (truncSym p N (ω 0))) ∂μ +
        (t * (N : ℝ) * Real.log p - geomPressureReal p t) * μ.real {ω | N < (ω 0).1.1} := by
    have htail_meas := measurableSet_tail_coord p N
    have hint_log : Integrable (fun ω : ℕ → SchneiderSymbol p ↦
        Real.log (truncWeight p t N (truncSym p N (ω 0)))) μ := by
      rw [hdecomp]
      exact integrable_finsetSum Finset.univ fun c _ ↦
        ((integrable_const (1 : ℝ)).indicator (measurableSet_truncSym_coord p N 0 c)).const_mul _
    have hpt : ∀ ω : ℕ → SchneiderSymbol p, f ω - geomPressureReal p t ≤
        Real.log (truncWeight p t N (truncSym p N (ω 0))) +
          (t * (N : ℝ) * Real.log p - geomPressureReal p t) *
            ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω; rw [hlog_c ω]
      by_cases hle : (ω 0).1.1 ≤ N
      · rw [ite_eq_left hle, Set.indicator_of_notMem (not_lt.mpr hle), mul_zero, add_zero]
      · have hlt : N < (ω 0).1.1 := lt_of_not_ge hle
        rw [ite_eq_right hle, Set.indicator_of_mem hlt, mul_one]
        have hlogp : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
        have hf_le : f ω ≤ 0 := by
          dsimp only [f]
          have : 0 ≤ t * (((ω 0).1.1 : ℝ) * Real.log p) :=
            mul_nonneg ht.le (mul_nonneg (Nat.cast_nonneg _) hlogp)
          linarith
        linarith
    have hint_ind' : Integrable (fun ω : ℕ → SchneiderSymbol p ↦
        (t * (N : ℝ) * Real.log p - geomPressureReal p t) *
          ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator htail_meas).const_mul _
    have hint_le : ∫ ω, (f ω - geomPressureReal p t) ∂μ ≤
        ∫ ω, (Real.log (truncWeight p t N (truncSym p N (ω 0))) +
          (t * (N : ℝ) * Real.log p - geomPressureReal p t) *
            ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
      integral_mono (f := fun ω ↦ f ω - geomPressureReal p t)
        (g := fun ω ↦ Real.log (truncWeight p t N (truncSym p N (ω 0))) +
          (t * (N : ℝ) * Real.log p - geomPressureReal p t) *
            ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (1 : ℝ)) ω)
        (hf_int.sub (integrable_const _)) (hint_log.add hint_ind') hpt
    rw [integral_add hint_log hint_ind', integral_const_mul,
      integral_indicator_const _ htail_meas, smul_eq_mul, mul_one] at hint_le
    exact hint_le
  rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul] at hcompare
  rw [hstep_int] at hlog_sum
  have hmul_comp := mul_le_mul_of_nonneg_left hcompare (Nat.cast_nonneg k)
  rw [sum_add_distrib] at hgibbs_id
  dsimp only [f] at hmul_comp ⊢
  linarith [hdyn_le, hgibbs_id, hlog_sum, hmul_comp]

private lemma tendsto_tail_measureReal_mul_nat {μ : Measure (ℕ → SchneiderSymbol p)}
    [IsFiniteMeasure μ]
    (hlog : Integrable (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ) * Real.log p) μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * μ.real {ω | N < (ω 0).1.1}) atTop (𝓝 0) := by
  have hlogp : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hA : Integrable (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ)) μ := by
    simpa [mul_div_cancel_right₀ _ hlogp.ne'] using hlog.div_const (Real.log p)
  have hdom : Tendsto (fun N : ℕ ↦ ∫ ω,
      ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator
        (fun ω' : ℕ → SchneiderSymbol p ↦ ((ω' 0).1.1 : ℝ)) ω ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (N : ℕ) (ω : ℕ → SchneiderSymbol p) ↦
        ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator
          (fun ω' : ℕ → SchneiderSymbol p ↦ ((ω' 0).1.1 : ℝ)) ω)
      (f := fun _ : ℕ → SchneiderSymbol p ↦ (0 : ℝ))
      (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ))
      (fun N ↦ (((Measurable.of_discrete (f := fun s : SchneiderSymbol p ↦ (s.1.1 : ℝ))).comp
          (measurable_pi_apply 0)).indicator (measurableSet_tail_coord p N)).aestronglyMeasurable)
      hA (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ Nat.cast_nonneg _) ω)
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (ω 0).1.1).mono fun N hN ↦ by
          have hnot : ω ∉ {ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1} := not_lt.mpr hN
          exact (Set.indicator_of_notMem hnot _).symm))
    rwa [integral_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun N ↦ mul_nonneg (Nat.cast_nonneg N) measureReal_nonneg) fun N ↦ ?_
  have hmeas := measurableSet_tail_coord p N
  have h1 : (N : ℝ) * μ.real {ω | N < (ω 0).1.1} =
      ∫ ω, ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (N : ℝ)) ω ∂μ := by
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]
  rw [h1]
  exact integral_mono (f := ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator
      fun _ ↦ (N : ℝ))
    (g := ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator
      fun ω' : ℕ → SchneiderSymbol p ↦ ((ω' 0).1.1 : ℝ))
    ((integrable_const (N : ℝ)).indicator hmeas) (hA.indicator hmeas) fun ω ↦ by
      by_cases hω : N < (ω 0).1.1
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact Nat.cast_le.mpr hω.le
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

omit hp in
private lemma tendsto_tail_measureReal {μ : Measure (ℕ → SchneiderSymbol p)}
    [IsFiniteMeasure μ] :
    Tendsto (fun N : ℕ ↦ μ.real {ω | N < (ω 0).1.1}) atTop (𝓝 0) := by
  have hdom : Tendsto (fun N : ℕ ↦ ∫ ω,
      ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)
      atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (N : ℕ) (ω : ℕ → SchneiderSymbol p) ↦
        ({ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1}).indicator (fun _ ↦ (1 : ℝ)) ω)
      (f := fun _ : ℕ → SchneiderSymbol p ↦ (0 : ℝ))
      (fun _ ↦ (1 : ℝ))
      (fun N ↦ (measurable_const.indicator (measurableSet_tail_coord p N)).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
      (Eventually.of_forall fun ω : ℕ → SchneiderSymbol p ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (ω 0).1.1).mono fun N hN ↦ by
          have hnot : ω ∉ {ω' : ℕ → SchneiderSymbol p | N < (ω' 0).1.1} := not_lt.mpr hN
          exact (Set.indicator_of_notMem hnot _).symm))
    rwa [integral_zero] at h0
  exact hdom.congr fun N ↦ by
    rw [integral_indicator_const _ (measurableSet_tail_coord p N), smul_eq_mul, mul_one]

/-- For $t > 0$, `geomEquilibriumMeasure p t` is admissible for `-t * log ψ`. -/
theorem admissibleInvariantMeasure_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    AdmissibleInvariantMeasure p (fun x ↦ -t * Real.log (geomPotential p x.1))
      (geomEquilibriumMeasure p t) := by
  refine ⟨isProbabilityMeasure_geomEquilibriumMeasure p ht,
    measurePreserving_geomEquilibriumMeasure p ht, ?_⟩
  have hint := (integrable_log_geomPotential_geomEquilibriumMeasure p ht).const_mul t
  refine (lintegral_mono fun x ↦ ?_).trans_lt hint.hasFiniteIntegral
  rw [show -(-t * Real.log (geomPotential p x.1)) = t * Real.log (geomPotential p x.1) by ring]
  exact Real.ofReal_le_eNorm _

/-- For $t > 0$, the variational free energy of `geomEquilibriumMeasure p t` for `-t * log ψ`
equals `geomPressureReal p t`. -/
theorem measureVariationalFreeEnergy_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    measureVariationalFreeEnergy p (fun x ↦ -t * Real.log (geomPotential p x.1))
      (geomEquilibriumMeasure p t) = (geomPressureReal p t : EReal) := by
  have hks : kolmogorovSinaiEntropy (schneiderRestrict p) (geomEquilibriumMeasure p t) < ⊤ := by
    rw [kolmogorovSinaiEntropy_geomEquilibriumMeasure p ht]; exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦
      -t * Real.log (geomPotential p x.1)) (geomEquilibriumMeasure p t) :=
    (integrable_log_geomPotential_geomEquilibriumMeasure p ht).const_mul (-t)
  rw [measureVariationalFreeEnergy_eq_coe p hks hint,
    kolmogorovSinaiEntropy_geomEquilibriumMeasure p ht, integral_const_mul,
    integral_log_geomPotential_geomEquilibriumMeasure p ht]
  have hks_nn : 0 ≤ geomPressureReal p t + t * Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := by
    have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
    have hpt1 : 1 < (p : ℝ) ^ t := Real.one_lt_rpow hp1 ht
    have hpt_pos : 0 < (p : ℝ) ^ t - 1 := sub_pos.mpr hpt1
    have hp1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
      linarith
    have hlog1 : 0 ≤ Real.log ((p : ℝ) - 1) := Real.log_nonneg hp1_ge
    have hlog2 : Real.log ((p : ℝ) ^ t - 1) ≤ t * Real.log p := by
      rw [← Real.log_rpow (zero_lt_one.trans hp1)]
      exact Real.log_le_log hpt_pos (by linarith)
    have hfrac : 1 ≤ (p : ℝ) ^ t / ((p : ℝ) ^ t - 1) := (one_le_div hpt_pos).mpr (by linarith)
    have htlog : 0 ≤ t * Real.log p := mul_nonneg ht.le (Real.log_nonneg hp1.le)
    rw [geomPressureReal_def, Real.log_div (by linarith) hpt_pos.ne']
    nlinarith
  rw [ENNReal.toReal_ofReal hks_nn]; congr 1; ring

private lemma admissible_pullback_integrable {t : ℝ} (ht : 0 < t)
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)}
    (hμ : AdmissibleInvariantMeasure p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ) :
    Integrable (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ) * Real.log p)
      (μ.map (codingHomeomorph p).toMeasurableEquiv.symm) ∧
    Integrable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ -t * Real.log (geomPotential p x.1)) μ := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlog_nn (x : ↥((finiteExpansionSet p)ᶜ)) : 0 ≤ Real.log (geomPotential p x.1) := by
    rw [log_geomPotential]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1.le)
  have hmeas_x : Measurable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦
      Real.log (geomPotential p x.1)) := by
    let g : SchneiderSymbol p → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
    have heq : (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ Real.log (geomPotential p x.1)) =
        fun x ↦ g ((codingHomeomorph p).symm x 0) := by ext x; simp [g, log_geomPotential]
    rw [heq]
    exact (Measurable.of_discrete (f := g)).comp
      ((measurable_pi_apply 0).comp (codingHomeomorph p).symm.continuous.measurable)
  have hint_pos : Integrable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦
      t * Real.log (geomPotential p x.1)) μ := by
    refine ⟨(hmeas_x.const_mul t).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_mono fun x ↦ ?_).trans_lt hμ.2.2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg ht.le (hlog_nn x)),
      show -(-t * Real.log (geomPotential p x.1)) = t * Real.log (geomPotential p x.1) by ring]
  have hint_neg : Integrable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦
      -t * Real.log (geomPotential p x.1)) μ := by simpa [neg_mul] using hint_pos.neg
  have hint_log : Integrable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦
      Real.log (geomPotential p x.1)) μ := by
    simpa [inv_mul_cancel_left₀ ht.ne'] using hint_pos.const_mul t⁻¹
  have hmeas_sym : Measurable (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ) * Real.log p) :=
    (Measurable.of_discrete (f := fun s : SchneiderSymbol p ↦ (s.1.1 : ℝ) * Real.log p)).comp
      (measurable_pi_apply 0)
  have hint_sym : Integrable (fun ω : ℕ → SchneiderSymbol p ↦ ((ω 0).1.1 : ℝ) * Real.log p)
      (μ.map (codingHomeomorph p).toMeasurableEquiv.symm) := by
    rw [integrable_map_measure hmeas_sym.aestronglyMeasurable
      (codingHomeomorph p).toMeasurableEquiv.symm.measurable.aemeasurable]
    refine hint_log.congr (Eventually.of_forall fun x ↦ ?_)
    change Real.log (geomPotential p x.1) = (((codingHomeomorph p).symm x 0).1.1 : ℝ) * Real.log p
    simp [log_geomPotential]
  exact ⟨hint_sym, hint_neg⟩

private lemma freeEnergy_le_geomPressureReal_and_defect {t : ℝ} (ht : 0 < t)
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)}
    (hμ : AdmissibleInvariantMeasure p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ) :
    kolmogorovSinaiEntropy (schneiderRestrict p) μ < ⊤ ∧
    measureVariationalFreeEnergy p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ ≤
      (geomPressureReal p t : EReal) ∧
    (measureVariationalFreeEnergy p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ =
        (geomPressureReal p t : EReal) →
      μ = geomEquilibriumMeasure p t) := by
  let _ := hμ.1
  let e := (codingHomeomorph p).toMeasurableEquiv
  let ν : Measure (ℕ → SchneiderSymbol p) := μ.map e.symm
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply e.symm.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hconj_symm : Function.Semiconj e.symm (schneiderRestrict p)
      (TauCeti.Probability.shift (SchneiderSymbol p)) := fun x ↦
    e.injective (by
      rw [e.apply_symm_apply]
      have hcod : e (TauCeti.Probability.shift (SchneiderSymbol p) (e.symm x)) =
          schneiderRestrict p (e (e.symm x)) :=
        codingHomeomorph_shift (e.symm x)
      rw [hcod, e.apply_symm_apply])
  have hν_mp : MeasurePreserving (TauCeti.Probability.shift (SchneiderSymbol p)) ν ν :=
    (⟨e.symm.measurable, rfl⟩ : MeasurePreserving e.symm μ ν).of_semiconj hμ.2.1 hconj_symm
      TauCeti.Probability.measurable_shift
  have hks_eq : kolmogorovSinaiEntropy (schneiderRestrict p) μ =
      kolmogorovSinaiEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν :=
    hμ.2.1.kolmogorovSinaiEntropy_congr_equiv hν_mp ⟨e.symm.measurable, rfl⟩ hconj_symm
  obtain ⟨hlog_ν, hint_μ⟩ := admissible_pullback_integrable p ht hμ
  have hint_eq : ∫ ω, (-t * (((ω 0).1.1 : ℝ) * Real.log p)) ∂ν =
      ∫ x, (-t * Real.log (geomPotential p x.1)) ∂μ := by
    have hmeas_sym : Measurable (fun ω : ℕ → SchneiderSymbol p ↦
        -t * (((ω 0).1.1 : ℝ) * Real.log p)) :=
      (Measurable.of_discrete (f := fun s : SchneiderSymbol p ↦
        -t * ((s.1.1 : ℝ) * Real.log p))).comp (measurable_pi_apply 0)
    rw [integral_map e.symm.measurable.aemeasurable hmeas_sym.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      change -t * ((((codingHomeomorph p).symm x 0).1.1 : ℝ) * Real.log p) = _
      simp [log_geomPotential])
  have hks_mono : Monotone fun N : ℕ ↦
      dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p))
        ν (truncPart p N) := by
    intro M N hMN
    refine le_of_tendsto_of_tendsto (hν_mp.tendsto_partitionEntropy_div (truncPart_measurable p M))
      (hν_mp.tendsto_partitionEntropy_div (truncPart_measurable p N))
      ((eventually_ge_atTop 1).mono fun n _ ↦
        div_le_div_of_nonneg_right (partitionEntropy_anti
          (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
            (truncPart_measurable p N) hν_mp.measurable n)
          (truncPart_dynamicalRefinement_mono p hMN n)) (Nat.cast_nonneg n))
  have htail_zero : Tendsto (fun N : ℕ ↦
      (t * (N : ℝ) * Real.log p - geomPressureReal p t) * ν.real {ω | N < (ω 0).1.1})
      atTop (𝓝 0) := by
    have h1 := (tendsto_tail_measureReal_mul_nat p hlog_ν).const_mul (t * Real.log p)
    have h2 := (tendsto_tail_measureReal p (μ := ν)).const_mul (geomPressureReal p t)
    simpa [mul_zero, sub_zero] using (h1.sub h2).congr fun N ↦ by ring
  have hM_bound (M : ℕ) :
      dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν (truncPart p M) +
        ∫ x, (-t * Real.log (geomPotential p x.1)) ∂μ ≤ geomPressureReal p t := by
    have hlim0 : Tendsto (fun N : ℕ ↦ geomPressureReal p t +
        (t * (N : ℝ) * Real.log p - geomPressureReal p t) * ν.real {ω | N < (ω 0).1.1})
        atTop (𝓝 (geomPressureReal p t)) := by
      simpa [add_zero] using tendsto_const_nhds.add htail_zero
    refine ge_of_tendsto hlim0 ((eventually_ge_atTop M).mono fun N hNM ↦ ?_)
    have hb := truncBlock_gibbs_bound p ht hν_mp hlog_ν N 1 le_rfl
    have hdef_nn : 0 ≤ ∑ w : Fin 1 → Option (BoundedSymbol p N),
        gibbsDefect (ν.real ((fun ω : ℕ → SchneiderSymbol p ↦
            fun i : Fin 1 ↦ truncSym p N (ω i.1)) ⁻¹' {w}))
          (∏ i : Fin 1, truncWeight p t N (w i)) :=
      sum_nonneg fun w _ ↦ gibbsDefect_nonneg measureReal_nonneg
        (prod_pos fun i _ ↦ truncWeight_pos p ht N (w i))
    have hmono : dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν
        (truncPart p M) ≤
        dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν
          (truncPart p N) := hks_mono hNM
    simp only [Nat.cast_one, one_mul] at hb
    rw [hint_eq] at hb
    linarith
  have hks_le : kolmogorovSinaiEntropy (schneiderRestrict p) μ ≤
      ENNReal.ofReal (geomPressureReal p t - ∫ x, (-t * Real.log (geomPotential p x.1)) ∂μ) := by
    rw [hks_eq, kolmogorovSinaiEntropy_eq_iSup_truncPart p hν_mp]
    refine iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (by linarith [hM_bound M])
  have hks_lt : kolmogorovSinaiEntropy (schneiderRestrict p) μ < ⊤ :=
    hks_le.trans_lt ENNReal.ofReal_lt_top
  have hfe_le : measureVariationalFreeEnergy p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ ≤
      (geomPressureReal p t : EReal) := by
    rw [measureVariationalFreeEnergy_eq_coe p hks_lt hint_μ, EReal.coe_le_coe_iff]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hks_le
    have hsub_nn : 0 ≤ geomPressureReal p t - ∫ x, (-t * Real.log (geomPotential p x.1)) ∂μ := by
      have h0 := dynamicalPartitionEntropy_nonneg
        (TauCeti.Probability.shift (SchneiderSymbol p)) (μ := ν) (truncPart p 0)
      linarith [hM_bound 0]
    rw [ENNReal.toReal_ofReal hsub_nn] at htr
    linarith
  refine ⟨hks_lt, hfe_le, fun heq ↦ ?_⟩
  rw [measureVariationalFreeEnergy_eq_coe p hks_lt hint_μ, EReal.coe_eq_coe_iff] at heq
  have hν_eq : ν = geomSymMeasure p t := by
    refine ext_of_prefix_schneiderSymbol p fun k w₀ ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · let _ := isProbabilityMeasure_geomSymMeasure p ht
      have huniv : {ω : ℕ → SchneiderSymbol p | ∀ i : Fin 0, ω i.1 = w₀ i} = Set.univ := by
        ext ω; simp
      rw [huniv, measure_univ, measure_univ]
    · let N₀ : ℕ := Finset.univ.sup fun i : Fin k ↦ (w₀ i).1.1
      have hdef_zero : gibbsDefect
          (ν.real {ω | ∀ i : Fin k, ω i.1 = w₀ i})
          (∏ i : Fin k, geomSymbolWeight p t (w₀ i)) = 0 := by
        refine le_antisymm ?_ (gibbsDefect_nonneg measureReal_nonneg
          (prod_pos fun i _ ↦ geomSymbolWeight_pos p ht (w₀ i)))
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hks_real_pos :
            (kolmogorovSinaiEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal =
              geomPressureReal p t - ∫ x, (-t * Real.log (geomPotential p x.1)) ∂μ := by
          rw [← hks_eq]; linarith
        have hsup_lt : ∃ M : ℕ,
            (kolmogorovSinaiEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal -
              ε / (2 * (k : ℝ)) <
            dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν
              (truncPart p M) := by
          by_contra hall; push Not at hall
          have hpos_div : 0 < ε / (2 * (k : ℝ)) := by positivity
          rcases le_or_gt 0 ((kolmogorovSinaiEntropy
              (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal -
              ε / (2 * (k : ℝ))) with h0 | h0
          · have hle_sup : kolmogorovSinaiEntropy
                (TauCeti.Probability.shift (SchneiderSymbol p)) ν ≤
                ENNReal.ofReal ((kolmogorovSinaiEntropy
                  (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal -
                  ε / (2 * (k : ℝ))) :=
              (kolmogorovSinaiEntropy_eq_iSup_truncPart p hν_mp).trans_le
                (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (hall M))
            have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sup
            rw [ENNReal.toReal_ofReal h0] at htr; linarith
          · have h0' := dynamicalPartitionEntropy_nonneg
              (TauCeti.Probability.shift (SchneiderSymbol p)) (μ := ν) (truncPart p 0)
            linarith [hall 0]
        obtain ⟨M, hM⟩ := hsup_lt
        have htail_k0 : Tendsto (fun N : ℕ ↦
            (k : ℝ) * ((t * (N : ℝ) * Real.log p - geomPressureReal p t) *
              ν.real {ω | N < (ω 0).1.1})) atTop (𝓝 0) := by
          simpa [mul_zero] using htail_zero.const_mul (k : ℝ)
        have htail_ev := (htail_k0.eventually (gt_mem_nhds (half_pos hε))).and
          ((eventually_ge_atTop M).and (eventually_ge_atTop N₀))
        obtain ⟨N, hN_tail, hNM, hNN₀⟩ := htail_ev.exists
        have hb := truncBlock_gibbs_bound p ht hν_mp hlog_ν N k hk
        let uOpt : Fin k → BoundedSymbol p N := fun i ↦
          (⟨(w₀ i).1.1, (w₀ i).1.2, (Finset.le_sup (Finset.mem_univ i)).trans hNN₀⟩, (w₀ i).2)
        let wOpt : Fin k → Option (BoundedSymbol p N) := fun i ↦ some (uOpt i)
        have hpre_eq : (fun ω : ℕ → SchneiderSymbol p ↦ fun i : Fin k ↦ truncSym p N (ω i.1)) ⁻¹'
            {wOpt} = {ω | ∀ i : Fin k, ω i.1 = w₀ i} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, wOpt]
          refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
          · have hi := congrFun h i; rw [truncSym_def] at hi
            split_ifs at hi with hle
            · have hinj := Option.some.inj hi
              exact Prod.ext (Subtype.ext (congrArg (fun u : BoundedSymbol p N ↦ u.1.1) hinj))
                (Subtype.ext (congrArg (fun u : BoundedSymbol p N ↦ u.2.1) hinj))
          · rw [truncSym_def, h i, dite_eq_left ((Finset.le_sup (Finset.mem_univ i)).trans hNN₀)]
            rfl
        have hwt_eq : (∏ i : Fin k, truncWeight p t N (wOpt i)) =
            ∏ i : Fin k, geomSymbolWeight p t (w₀ i) :=
          prod_congr rfl fun i _ ↦ by
            dsimp only [wOpt]; rw [truncWeight_some p t N (uOpt i)]
            congr 1
        have hsingle : gibbsDefect (ν.real {ω | ∀ i : Fin k, ω i.1 = w₀ i})
            (∏ i : Fin k, geomSymbolWeight p t (w₀ i)) ≤
            ∑ w : Fin k → Option (BoundedSymbol p N),
              gibbsDefect (ν.real ((fun ω : ℕ → SchneiderSymbol p ↦
                fun i : Fin k ↦ truncSym p N (ω i.1)) ⁻¹' {w}))
                (∏ i : Fin k, truncWeight p t N (w i)) := by
          rw [← hpre_eq, ← hwt_eq]
          exact Finset.single_le_sum (f := fun w : Fin k → Option (BoundedSymbol p N) ↦
            gibbsDefect (ν.real ((fun ω : ℕ → SchneiderSymbol p ↦
              fun i : Fin k ↦ truncSym p N (ω i.1)) ⁻¹' {w}))
              (∏ i : Fin k, truncWeight p t N (w i)))
            (fun w _ ↦ gibbsDefect_nonneg measureReal_nonneg
              (prod_pos fun i _ ↦ truncWeight_pos p ht N (w i))) (Finset.mem_univ wOpt)
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hks_gap : (k : ℝ) * ((kolmogorovSinaiEntropy
              (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal -
            dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν
              (truncPart p N)) < ε / 2 := by
          have hlt1 : (kolmogorovSinaiEntropy
                (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal -
              dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν
                (truncPart p N) < ε / (2 * (k : ℝ)) := by linarith [hks_mono hNM]
          calc (k : ℝ) * ((kolmogorovSinaiEntropy
                  (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal -
                dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν
                  (truncPart p N))
              < (k : ℝ) * (ε / (2 * (k : ℝ))) := mul_lt_mul_of_pos_left hlt1 hk_pos
            _ = ε / 2 := by field_simp [hk_pos.ne']
        rw [hint_eq] at hb
        have htail_lt : (k : ℝ) * (t * (N : ℝ) * Real.log p - geomPressureReal p t) *
            ν.real {ω | N < (ω 0).1.1} < ε / 2 := by
          have h' : (k : ℝ) * ((t * (N : ℝ) * Real.log p - geomPressureReal p t) *
              ν.real {ω | N < (ω 0).1.1}) < ε / 2 := hN_tail
          linarith
        have hk_fe : (k : ℝ) *
              (kolmogorovSinaiEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) ν).toReal +
            (k : ℝ) * ∫ x, (-t * Real.log (geomPotential p x.1)) ∂μ =
            (k : ℝ) * geomPressureReal p t := by
          rw [hks_real_pos]; ring
        rw [mul_sub] at hks_gap
        linarith
      have hreal_eq := (gibbsDefect_eq_zero_iff measureReal_nonneg
        (prod_pos fun i _ ↦ geomSymbolWeight_pos p ht (w₀ i))).mp hdef_zero
      let _ := isProbabilityMeasure_geomSymMeasure p ht
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
        ← ENNReal.ofReal_toReal (measure_ne_top (geomSymMeasure p t) _),
        ← Measure.real_def, ← Measure.real_def, hreal_eq, geomSymMeasure_real_prefix p ht]
  calc μ = ν.map e := by dsimp only [ν]; rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ = (geomSymMeasure p t).map e := by rw [hν_eq]
    _ = geomEquilibriumMeasure p t := (geomEquilibriumMeasure_def p t).symm

/-- For positive inverse temperature $t > 0$,
$P(-t \log \psi) = \log\left(\frac{p - 1}{p^t - 1}\right)$. -/
theorem geomVariationalPressure_of_pos {t : ℝ} (ht : 0 < t) :
    geomVariationalPressure p t = (geomPressureReal p t : EReal) := by
  rw [geomVariationalPressure_def, variationalPressure_def]
  refine le_antisymm
    (iSup₂_le fun μ hμ ↦ (freeEnergy_le_geomPressureReal_and_defect p ht hμ).2.1) ?_
  rw [← measureVariationalFreeEnergy_geomEquilibriumMeasure p ht]
  exact le_iSup₂ (f := fun ν (_ : AdmissibleInvariantMeasure p
      (fun x ↦ -t * Real.log (geomPotential p x.1)) ν) ↦
    measureVariationalFreeEnergy p (fun x ↦ -t * Real.log (geomPotential p x.1)) ν)
    (geomEquilibriumMeasure p t) (admissibleInvariantMeasure_geomEquilibriumMeasure p ht)

/-- For $t > 0$, a measure $\mu$ on `↥((finiteExpansionSet p)ᶜ)` is a variational equilibrium
state of $-t \log \psi$ if and only if $\mu = \nu_t$. -/
theorem isVariationalEquilibrium_geomEquilibriumMeasure_iff {t : ℝ} (ht : 0 < t)
    {μ : Measure ↥((finiteExpansionSet p)ᶜ)} :
    IsVariationalEquilibrium p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ ↔
      μ = geomEquilibriumMeasure p t := by
  have hP : variationalPressure p (fun x ↦ -t * Real.log (geomPotential p x.1)) =
      (geomPressureReal p t : EReal) := by
    rw [← geomVariationalPressure_def, geomVariationalPressure_of_pos p ht]
  rw [isVariationalEquilibrium_iff, hP]
  refine ⟨fun ⟨hμ, _, hfe⟩ ↦ (freeEnergy_le_geomPressureReal_and_defect p ht hμ).2.2 hfe,
    fun h ↦ h ▸ ⟨admissibleInvariantMeasure_geomEquilibriumMeasure p ht, EReal.coe_ne_top _,
      measureVariationalFreeEnergy_geomEquilibriumMeasure p ht⟩⟩

/-- For every $t > 0$, there exists a unique variational equilibrium state of $-t \log \psi$ on
`↥((finiteExpansionSet p)ᶜ)`. -/
theorem existsUnique_variationalEquilibrium_geomPotential {t : ℝ} (ht : 0 < t) :
    ∃! μ : Measure ↥((finiteExpansionSet p)ᶜ),
      IsVariationalEquilibrium p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ :=
  ⟨geomEquilibriumMeasure p t,
    (isVariationalEquilibrium_geomEquilibriumMeasure_iff p ht).mpr rfl,
    fun _ hμ ↦ (isVariationalEquilibrium_geomEquilibriumMeasure_iff p ht).mp hμ⟩

/-- For nonpositive inverse temperature $t \le 0$, $P(-t \log \psi) = \top$. -/
theorem geomVariationalPressure_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    geomVariationalPressure p t = ⊤ := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  rw [eq_top_iff, geomVariationalPressure_def]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  cases a using EReal.rec with
  | bot => exact bot_le
  | top => exact (lt_irrefl ⊤ ha).elim
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp r)
    let N : ℕ := n + 1; have hN1 : 1 ≤ N := Nat.le_add_left 1 n
    have : Nonempty (BoundedSymbol p N) := nonempty_boundedSymbol p hN1
    let μ_unif : Measure (ℕ → BoundedSymbol p N) :=
      Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (BoundedSymbol p N))
    let emb : (ℕ → BoundedSymbol p N) → ↥((finiteExpansionSet p)ᶜ) :=
      fun ω ↦ boundedIncl p N (boundedCodingHomeomorph p N ω)
    have hemb_meas : Measurable emb :=
      (continuous_boundedIncl N).measurable.comp (boundedCodingHomeomorph p N).continuous.measurable
    let μ : Measure ↥((finiteExpansionSet p)ᶜ) := μ_unif.map emb
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply hemb_meas .univ, Set.preimage_univ, measure_univ]⟩
    have hsem : Function.Semiconj emb (TauCeti.Probability.shift (BoundedSymbol p N))
        (schneiderRestrict p) := fun ω ↦ Subtype.ext (by
      change codingMap p (fun k ↦ toSchneiderSymbol (ω (k + 1))) =
        schneiderMap p (codingMap p (fun k ↦ toSchneiderSymbol (ω k)))
      rw [schneiderMap_codingMap]; rfl)
    have hμ_mp : MeasurePreserving (schneiderRestrict p) μ μ :=
      (⟨hemb_meas, rfl⟩ : MeasurePreserving emb μ_unif μ).of_semiconj
        (measurePreserving_shift_infinitePi _) hsem (continuous_schneiderRestrict p).measurable
    have hneg_zero (x : ↥((finiteExpansionSet p)ᶜ)) :
        ENNReal.ofReal (-(-t * Real.log (geomPotential p x.1))) = 0 := by
      rw [ENNReal.ofReal_eq_zero, log_geomPotential]
      nlinarith [mul_nonneg (Nat.cast_nonneg (digitA x.1)) hlogp]
    have hadm : AdmissibleInvariantMeasure p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ :=
      ⟨hμ_prob, hμ_mp, by simp_rw [hneg_zero, lintegral_zero]; exact ENNReal.zero_lt_top⟩
    have hks_eq : kolmogorovSinaiEntropy (schneiderRestrict p) μ =
        ENNReal.ofReal (Real.log (Fintype.card (BoundedSymbol p N))) := by
      have hle1 : kolmogorovSinaiEntropy (schneiderRestrict p) μ ≤
          ENNReal.ofReal (Real.log (Fintype.card (BoundedSymbol p N))) := by
        rw [← kolmogorovSinaiEntropy_shift_infinitePi_uniformOn (A := BoundedSymbol p N)]
        exact hμ_mp.kolmogorovSinaiEntropy_le_of_semiconj
          (⟨hemb_meas, rfl⟩ : MeasurePreserving emb μ_unif μ) hsem
      let b₀ : BoundedSymbol p N := Classical.arbitrary (BoundedSymbol p N)
      let projSym : SchneiderSymbol p → BoundedSymbol p N := fun s ↦
        match truncSym p N s with
        | some u => u
        | none => b₀
      let ret : ↥((finiteExpansionSet p)ᶜ) → (ℕ → BoundedSymbol p N) := fun x k ↦
        projSym ((codingHomeomorph p).symm x k)
      have hret_meas : Measurable ret :=
        Measurable.of_eval fun k ↦ (Measurable.of_discrete (f := projSym)).comp
          ((measurable_pi_apply k).comp (codingHomeomorph p).symm.continuous.measurable)
      have hret_left : ret ∘ emb = id := funext fun ω ↦ funext fun k ↦ by
        dsimp only [ret, projSym, emb, Function.comp_apply, id_eq]
        have hsym : (codingHomeomorph p).symm (boundedIncl p N (boundedCodingHomeomorph p N ω)) k =
            toSchneiderSymbol (ω k) :=
          congrFun ((codingHomeomorph p).left_inv (fun j ↦ toSchneiderSymbol (ω j))) k
        have hle : ((toSchneiderSymbol (ω k)).1 : ℕ) ≤ N := by
          rw [toSchneiderSymbol_fst]; exact (ω k).1.2.2
        have htr : truncSym p N (toSchneiderSymbol (ω k)) = some (ω k) := by
          rw [truncSym_def, dite_eq_left hle]
          exact congrArg some (Prod.ext (Subtype.ext (toSchneiderSymbol_fst (ω k)))
            (Subtype.ext (toSchneiderSymbol_snd (ω k))))
        rw [hsym, htr]
      have hret_conj : Function.Semiconj ret (schneiderRestrict p)
          (TauCeti.Probability.shift (BoundedSymbol p N)) := fun x ↦ funext fun k ↦ by
        dsimp only [ret, TauCeti.Probability.shift_apply]
        have hsym : (codingHomeomorph p).symm (schneiderRestrict p x) k =
            (codingHomeomorph p).symm x (k + 1) :=
          congrFun ((codingHomeomorph p).symm_apply_eq.mpr
            ((codingHomeomorph_shift ((codingHomeomorph p).symm x)).trans
              (by rw [(codingHomeomorph p).apply_symm_apply])).symm) k
        rw [hsym]
      have hret_mp : MeasurePreserving ret μ μ_unif := by
        refine ⟨hret_meas, ?_⟩
        dsimp only [μ]
        rw [Measure.map_map hret_meas hemb_meas, hret_left, Measure.map_id]
      have hle2 : ENNReal.ofReal (Real.log (Fintype.card (BoundedSymbol p N))) ≤
          kolmogorovSinaiEntropy (schneiderRestrict p) μ := by
        rw [← kolmogorovSinaiEntropy_shift_infinitePi_uniformOn (A := BoundedSymbol p N)]
        exact (measurePreserving_shift_infinitePi
          (ProbabilityTheory.uniformOn (Set.univ : Set (BoundedSymbol p N))))
            |>.kolmogorovSinaiEntropy_le_of_semiconj hret_mp hret_conj
      exact le_antisymm hle1 hle2
    have hfe_ge : ((Real.log (Fintype.card (BoundedSymbol p N)) : ℝ) : EReal) ≤
        measureVariationalFreeEnergy p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ := by
      rw [measureVariationalFreeEnergy_def, hks_eq]
      simp_rw [hneg_zero, lintegral_zero, ENNReal.toEReal_zero, sub_zero]
      have hcard1 : (1 : ℝ) ≤ Fintype.card (BoundedSymbol p N) := by
        rw [card_boundedSymbol]; have := hp.out.two_le
        have : 1 ≤ N * (p - 1) := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg hcard1)]
      exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
    have hr_lt : r < Real.log (Fintype.card (BoundedSymbol p N)) := by
      rw [card_boundedSymbol]
      have hp_sub : 1 ≤ p - 1 := by have := hp.out.two_le; omega
      have hN_le : (n : ℝ) < (N * (p - 1) : ℕ) := by
        have h1 : n < N := Nat.lt_succ_self n
        have h2 : N ≤ N * (p - 1) := Nat.le_mul_of_pos_right N (by omega)
        exact_mod_cast h1.trans_le h2
      rw [← Real.log_exp r]
      exact Real.log_lt_log (Real.exp_pos r) (hn.trans hN_le)
    exact ((EReal.coe_le_coe_iff.mpr hr_lt.le).trans hfe_ge).trans (le_variationalPressure p hadm)

/-- Piecewise closed form of $P(-t \log \psi)$ in `EReal` for all $t \in \mathbb{R}$. -/
theorem geomVariationalPressure_eq (t : ℝ) :
    geomVariationalPressure p t =
      if 0 < t then (geomPressureReal p t : EReal) else ⊤ := by
  split_ifs with ht
  · exact geomVariationalPressure_of_pos p ht
  · exact geomVariationalPressure_of_nonpos p (le_of_not_gt ht)

end CaratheodoryGibbs

/-! ### 3. Periodic-Point Pressure, Sarig Convergence, and Analyticity -/

section PeriodicSarigAndAnalyticity
variable (p : ℕ) [hp : Fact p.Prime]

/-- Product-sum factorization of the periodic geometric partition sum over
`Fin m → SchneiderSymbol p` for $t > 0$. -/
theorem tsum_prod_rpow_schneiderSymbol {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasSum (fun w : Fin m → SchneiderSymbol p ↦
        ∏ k : Fin m, ((p : ℝ) ^ (w k).1.1) ^ (-t))
      ((((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) ^ m) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hpt_pos : (0 : ℝ) < (p : ℝ) ^ t - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.out.one_lt) ht)
  have h1 : HasSum (fun s : SchneiderSymbol p ↦ ((p : ℝ) ^ s.1.1) ^ (-t))
      (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) := by
    have hmul := (hasSum_geomSymbolWeight p ht).mul_right (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1))
    rw [one_mul] at hmul
    refine hmul.congr_fun fun s ↦ ?_
    rw [geomSymbolWeight_def, ← Real.rpow_natCast (p : ℝ) s.1.1, ← Real.rpow_mul hp0.le,
      mul_comm (s.1.1 : ℝ) (-t)]
    field_simp [hp1_pos.ne', hpt_pos.ne']
  induction m with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ SchneiderSymbol p).hasSum_iff, pow_succ']
    have hprod : ((fun w : Fin (m + 1) → SchneiderSymbol p ↦
          ∏ k : Fin (m + 1), ((p : ℝ) ^ (w k).1.1) ^ (-t)) ∘
        Fin.consEquiv fun _ ↦ SchneiderSymbol p) =
        fun su : SchneiderSymbol p × (Fin m → SchneiderSymbol p) ↦
          ((p : ℝ) ^ su.1.1.1) ^ (-t) * ∏ k : Fin m, ((p : ℝ) ^ (su.2 k).1.1) ^ (-t) := by
      funext ⟨s, u⟩; simp only [Function.comp_apply]
      rw [← Fin.prod_cons]; exact prod_congr rfl fun i _ ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [hprod]
    have hnn1 : ∀ s : SchneiderSymbol p, 0 ≤ ((p : ℝ) ^ s.1.1) ^ (-t) := fun s ↦
      Real.rpow_nonneg (pow_nonneg hp0.le _) _
    have hnn2 : ∀ u : Fin m → SchneiderSymbol p, 0 ≤ ∏ k : Fin m, ((p : ℝ) ^ (u k).1.1) ^ (-t) :=
      fun u ↦ prod_nonneg fun k _ ↦ hnn1 (u k)
    have hsumm : Summable fun su : SchneiderSymbol p × (Fin m → SchneiderSymbol p) ↦
        ((p : ℝ) ^ su.1.1.1) ^ (-t) * ∏ k : Fin m, ((p : ℝ) ^ (su.2 k).1.1) ^ (-t) :=
      h1.summable.mul_of_nonneg ih.summable hnn1 hnn2
    have htsum : (∑' su : SchneiderSymbol p × (Fin m → SchneiderSymbol p),
        ((p : ℝ) ^ su.1.1.1) ^ (-t) * ∏ k : Fin m, ((p : ℝ) ^ (su.2 k).1.1) ^ (-t)) =
        (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) * (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) ^ m := by
      have hmul_eq := tsum_mul_tsum_of_summable_norm'
        (h1.summable.congr fun s ↦ (Real.norm_of_nonneg (hnn1 s)).symm) h1.summable
        (ih.summable.congr fun u ↦ (Real.norm_of_nonneg (hnn2 u)).symm) ih.summable
      rw [h1.tsum_eq, ih.tsum_eq] at hmul_eq; exact hmul_eq.symm
    exact htsum ▸ hsumm.hasSum

/-- Periodic point of period `m + 1` in `↥((finiteExpansionSet p)ᶜ)` corresponding to a finite
word `w : Fin (m + 1) → SchneiderSymbol p`. -/
noncomputable def schneiderPeriodicPt {m : ℕ} (w : Fin (m + 1) → SchneiderSymbol p) :
    ↥((finiteExpansionSet p)ᶜ) :=
  codingHomeomorph p fun k ↦ w ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩
lemma schneiderPeriodicPt_def {m : ℕ} (w : Fin (m + 1) → SchneiderSymbol p) :
    schneiderPeriodicPt p w =
      codingHomeomorph p fun k ↦ w ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩ := by
  unfold schneiderPeriodicPt; rfl

/-- `schneiderPeriodicPt p w` is a periodic point of period `m + 1` under `schneiderRestrict p`. -/
theorem isPeriodicPt_schneiderPeriodicPt {m : ℕ} (w : Fin (m + 1) → SchneiderSymbol p) :
    Function.IsPeriodicPt (schneiderRestrict p) (m + 1) (schneiderPeriodicPt p w) := by
  have hiter : ∀ k : ℕ, (schneiderRestrict p)^[k] (schneiderPeriodicPt p w) =
      codingHomeomorph p fun j ↦ w ⟨(j + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := fun k ↦ by
    induction k with
    | zero => simp [schneiderPeriodicPt_def]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← codingHomeomorph_shift]
      congr 1; funext j; simp only [TauCeti.Probability.shift_apply]
      have hmod : j + 1 + k = j + (k + 1) := by omega
      exact congrArg w (Fin.ext (by simp only; rw [hmod]))
  rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter (m + 1), schneiderPeriodicPt_def]
  congr 1; funext j; simp [Nat.add_mod_right]

/-- Periodic-point Birkhoff partition sum identity: for $t > 0$,
$\sum_{w \in E^{m+1}} \exp(-t S_{m+1}(\log \psi)(x_w)) = \left(\frac{p-1}{p^t-1}\right)^{m+1}$. -/
theorem tsum_periodicPt_exp_birkhoffSum_geomPotential {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∑' w : Fin (m + 1) → SchneiderSymbol p,
        Real.exp (birkhoffSum (schneiderRestrict p)
          (fun x ↦ -t * Real.log (geomPotential p x.1)) (m + 1) (schneiderPeriodicPt p w))) =
      (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) ^ (m + 1) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have heq : (fun w : Fin (m + 1) → SchneiderSymbol p ↦
        Real.exp (birkhoffSum (schneiderRestrict p)
          (fun x ↦ -t * Real.log (geomPotential p x.1)) (m + 1) (schneiderPeriodicPt p w))) =
      fun w ↦ ∏ k : Fin (m + 1), ((p : ℝ) ^ (w k).1.1) ^ (-t) := by
    funext w
    rw [birkhoffSum, ← Fin.sum_univ_eq_sum_range, Real.exp_sum]
    refine prod_congr rfl fun k _ ↦ ?_
    have hdig : digitA (((schneiderRestrict p)^[k.1] (schneiderPeriodicPt p w)).1) = (w k).1.1 := by
      rw [coe_iterate_schneiderRestrict, schneiderPeriodicPt_def, coe_codingHomeomorph_apply,
        ← iterDigitA_def, iterDigitA_codingMap]
      exact congrArg (fun s : SchneiderSymbol p ↦ s.1.1)
        (congrArg w (Fin.ext (Nat.mod_eq_of_lt k.2)))
    rw [log_geomPotential, hdig, Real.rpow_def_of_pos (pow_pos hp0 _), Real.log_pow]
    congr 1; ring
  rw [heq]; exact (tsum_prod_rpow_schneiderSymbol p ht (m + 1)).tsum_eq

/-- Exact periodic-point pressure identity: for $t > 0$ and $m \ge 1$,
$\frac{1}{m} \log \left(\sum_{w \in E^m} \prod_{k=1}^m (p^{a_k})^{-t}\right) = P(-t\log\psi)$. -/
theorem periodic_geomPressure_eq {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    (1 / (m : ℝ)) * Real.log (∑' w : Fin m → SchneiderSymbol p,
        ∏ k : Fin m, ((p : ℝ) ^ (w k).1.1) ^ (-t)) =
      geomPressureReal p t := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(tsum_prod_rpow_schneiderSymbol p ht m).tsum_eq, Real.log_pow, geomPressureReal_def]
  field_simp [hm_ne]

/-- Asymptotic periodic-point pressure limit: for $t > 0$,
$\lim_{m \to \infty} \frac{1}{m} \log \sum_{w \in E^m} \prod_{k=1}^m (p^{a_k})^{-t}
= \log\left(\frac{p - 1}{p^t - 1}\right)$. -/
theorem tendsto_periodic_geomPressure {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * Real.log (∑' w : Fin m → SchneiderSymbol p,
        ∏ k : Fin m, ((p : ℝ) ^ (w k).1.1) ^ (-t)))
      atTop (𝓝 (geomPressureReal p t)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hm ↦
    (periodic_geomPressure_eq p ht hm).symm)

private lemma boundedGeomPressure_eq_log_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundedGeomPressure p n t =
      Real.log (∑ u : BoundedSymbol p n, (p : ℝ) ^ (-t * (u.1.1 : ℝ))) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [boundedGeomPressure_eq_sftTopologicalPressure]
  let g : BoundedSymbol p n → ℝ := fun u ↦ -t * ((u.1.1 : ℝ) * Real.log p)
  have hfun : ((-t) • boundedLogPsi p n) =
      fun x : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) ↦ g (x.1 0) := by
    funext x; simp [g]
  rw [hfun, sftTopologicalPressure_coordZero_fullRel g]
  congr 1; refine sum_congr rfl fun u _ ↦ ?_
  dsimp only [g]; rw [Real.rpow_def_of_pos hp0]; congr 1; ring

/-- Subsystem pressure limit for $t > 0$:
$\lim_{n \to \infty} P_n(-t \log \psi) = \log\left(\frac{p - 1}{p^t - 1}\right)$. -/
theorem tendsto_boundedGeomPressure_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ boundedGeomPressure p n t) atTop (𝓝 (geomPressureReal p t)) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hpt_pos : (0 : ℝ) < (p : ℝ) ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht)
  have hsub_t : Tendsto (fun n : ℕ ↦ 1 - (p : ℝ) ^ (-t * (n : ℝ))) atTop (𝓝 1) := by
    have hr : Tendsto (fun n : ℕ ↦ ((p : ℝ) ^ (-t)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (zero_lt_one.trans hp1).le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht))
    have hpow : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ (-t * (n : ℝ))) atTop (𝓝 0) :=
      hr.congr fun n ↦ by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-t)) n, ← Real.rpow_mul (zero_lt_one.trans hp1).le]
    simpa [sub_zero] using tendsto_const_nhds.sub hpow
  have hsum_eq (n : ℕ) : (∑ u : BoundedSymbol p n, (p : ℝ) ^ (-t * (u.1.1 : ℝ))) =
      (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) * (1 - (p : ℝ) ^ (-t * (n : ℝ))) := by
    have hmul := congrArg ((((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) * ·)
      (sum_boundedSymbol_geomSymbolWeight p t n)
    rw [mul_sum] at hmul
    refine (sum_congr rfl fun u _ ↦ ?_).trans hmul
    rw [geomSymbolWeight_def, toSchneiderSymbol_fst]
    field_simp [hp1_pos.ne', hpt_pos.ne']
  have hlog_t : Tendsto (fun n : ℕ ↦
      Real.log ((((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) * (1 - (p : ℝ) ^ (-t * (n : ℝ)))))
      atTop (𝓝 (geomPressureReal p t)) := by
    have hmul_t := hsub_t.const_mul (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1))
    rw [mul_one] at hmul_t
    have hne : ((p : ℝ) - 1) / ((p : ℝ) ^ t - 1) ≠ 0 := (div_pos hp1_pos hpt_pos).ne'
    exact ((Real.continuousAt_log hne).tendsto.comp hmul_t).trans (by rw [geomPressureReal_def])
  exact hlog_t.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
    dsimp only; rw [boundedGeomPressure_eq_log_sum p hn t, hsum_eq n])

/-- Subsystem pressure limit in `EReal` for all $t \in \mathbb{R}$:
$\lim_{n \to \infty} P_n(-t \log \psi) = P(-t \log \psi)$. -/
theorem tendsto_boundedGeomPressure_ereal (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (boundedGeomPressure p n t : EReal)) atTop
      (𝓝 (geomVariationalPressure p t)) := by
  by_cases ht : 0 < t
  · rw [geomVariationalPressure_of_pos p ht, EReal.tendsto_coe]
    exact tendsto_boundedGeomPressure_pos p ht
  · have htle : t ≤ 0 := le_of_not_gt ht
    rw [geomVariationalPressure_of_nonpos p htle, EReal.tendsto_coe_nhds_top_iff]
    have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hlog_atTop
    dsimp only; rw [boundedGeomPressure_eq_log_sum p hn t]
    have h1_le (u : BoundedSymbol p n) : (1 : ℝ) ≤ (p : ℝ) ^ (-t * (u.1.1 : ℝ)) :=
      Real.one_le_rpow hp1.le (mul_nonneg (neg_nonneg.mpr htle) (Nat.cast_nonneg _))
    have hsum_ge : (n : ℝ) ≤ ∑ u : BoundedSymbol p n, (p : ℝ) ^ (-t * (u.1.1 : ℝ)) := by
      calc (n : ℝ) ≤ ((n * (p - 1) : ℕ) : ℝ) := by
            have : 1 ≤ p - 1 := by have := hp.out.two_le; omega
            exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
        _ = ∑ _u : BoundedSymbol p n, (1 : ℝ) := by
            rw [sum_const, card_univ, card_boundedSymbol, nsmul_eq_mul, mul_one]
        _ ≤ ∑ u : BoundedSymbol p n, (p : ℝ) ^ (-t * (u.1.1 : ℝ)) :=
            sum_le_sum fun u _ ↦ h1_le u
    exact Real.log_le_log (Nat.cast_pos.mpr hn) hsum_ge

/-- Real-analyticity of $t \mapsto P(-t \log \psi)$ on $(0, \infty)$. -/
theorem analyticOnNhd_geomPressureReal :
    AnalyticOnNhd ℝ (geomPressureReal p) (Set.Ioi 0) := by
  intro t (ht : 0 < t)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpt_pos : (0 : ℝ) < (p : ℝ) ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht)
  have hp_exp : AnalyticAt ℝ (fun x : ℝ ↦ (p : ℝ) ^ x) t := by
    have heq : (fun x : ℝ ↦ (p : ℝ) ^ x) = fun x ↦ Real.exp (Real.log p * x) :=
      funext fun x ↦ Real.rpow_def_of_pos hp0 x
    rw [heq]; exact (analyticAt_const.mul analyticAt_id).rexp'
  have hden : AnalyticAt ℝ (fun x : ℝ ↦ (p : ℝ) ^ x - 1) t := hp_exp.sub analyticAt_const
  have hfrac : AnalyticAt ℝ (fun x : ℝ ↦ ((p : ℝ) - 1) / ((p : ℝ) ^ x - 1)) t :=
    analyticAt_const.div hden hpt_pos.ne'
  have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ Real.log (((p : ℝ) - 1) / ((p : ℝ) ^ x - 1))) t :=
    hfrac.log (div_pos (sub_pos.mpr hp1) hpt_pos)
  have hfun : geomPressureReal p = fun x : ℝ ↦ Real.log (((p : ℝ) - 1) / ((p : ℝ) ^ x - 1)) :=
    funext fun x ↦ geomPressureReal_def p x
  rwa [hfun]

/-- Exact first derivative of `geomPressureReal p` on $(0, \infty)$:
$\frac{d}{dt} P(-t \log \psi) = -\log p \cdot \frac{p^t}{p^t - 1}$. -/
theorem hasDerivAt_geomPressureReal {t : ℝ} (ht : 0 < t) :
    HasDerivAt (geomPressureReal p) (-Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) t := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpt_pos : (0 : ℝ) < (p : ℝ) ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht)
  have hden : HasDerivAt (fun x : ℝ ↦ (p : ℝ) ^ x - 1) (Real.log p * 1 * (p : ℝ) ^ t) t := by
    simpa using ((hasDerivAt_id t).const_rpow hp0).sub_const 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((p : ℝ) - 1) - Real.log ((p : ℝ) ^ x - 1))
      (0 - Real.log p * 1 * (p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) t :=
    (hasDerivAt_const t (Real.log ((p : ℝ) - 1))).sub (hden.log hpt_pos.ne')
  have hev : (fun x : ℝ ↦ Real.log ((p : ℝ) - 1) - Real.log ((p : ℝ) ^ x - 1)) =ᶠ[𝓝 t]
      geomPressureReal p := by
    filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x)
    have hpx : 0 < (p : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 hx)
    rw [geomPressureReal_def, Real.log_div (sub_pos.mpr hp1).ne' hpx.ne']
  exact (hlog.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)

/-- Derivative formula `deriv (geomPressureReal p) t = -log p * (p^t / (p^t - 1))` for $t > 0$. -/
theorem deriv_geomPressureReal {t : ℝ} (ht : 0 < t) :
    deriv (geomPressureReal p) t = -Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) :=
  (hasDerivAt_geomPressureReal p ht).deriv

/-- `geomPressureReal p` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_geomPressureReal : StrictAntiOn (geomPressureReal p) (Set.Ioi 0) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  have h1 : 0 < (p : ℝ) ^ t₁ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₁)
  have h2 : 0 < (p : ℝ) ^ t₂ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₂)
  rw [geomPressureReal_def, geomPressureReal_def]
  exact Real.log_lt_log (div_pos (sub_pos.mpr hp1) h2)
    (div_lt_div_of_pos_left (sub_pos.mpr hp1) h1
      (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt hp1 hlt) 1))

/-- `geomPressureReal p` is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_geomPressureReal : StrictConvexOn ℝ (Set.Ioi 0) (geomPressureReal p) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (analyticOnNhd_geomPressureReal p).continuousOn ?_
  rw [interior_Ioi]
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  rw [deriv_geomPressureReal p ht₁, deriv_geomPressureReal p ht₂]
  have h1 : 0 < (p : ℝ) ^ t₁ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₁)
  have h2 : 0 < (p : ℝ) ^ t₂ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₂)
  have hpow : (p : ℝ) ^ t₁ < (p : ℝ) ^ t₂ := Real.rpow_lt_rpow_of_exponent_lt hp1 hlt
  have hfrac : (p : ℝ) ^ t₂ / ((p : ℝ) ^ t₂ - 1) < (p : ℝ) ^ t₁ / ((p : ℝ) ^ t₁ - 1) := by
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  nlinarith

/-- Divergence of `geomPressureReal p` as $t \to 0^+$. -/
theorem tendsto_geomPressureReal_nhdsGT_zero :
    Tendsto (geomPressureReal p) (𝓝[>] 0) atTop := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hden_0 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ t - 1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : ContinuousAt (fun t : ℝ ↦ (p : ℝ) ^ t - 1) 0 :=
          (Real.continuous_const_rpow (a := (p : ℝ)) hp0.ne').continuousAt.sub continuousAt_const
        simpa [Real.rpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ (ht : 0 < _) ↦ sub_pos.mpr (Real.one_lt_rpow hp1 ht))
  have hquot : Tendsto (fun t : ℝ ↦ ((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) (𝓝[>] 0) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.comp hden_0
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop (sub_pos.mpr hp1)
  exact (Real.tendsto_log_atTop.comp hquot).congr fun t ↦ (geomPressureReal_def p t).symm

end PeriodicSarigAndAnalyticity

/-! ### 4. Remark 4.2: Haar Measure as Unique Equilibrium State at $t = 1$ -/

section HaarEquilibrium
variable (p : ℕ) [hp : Fact p.Prime]

/-- At $t = 1$, `geomPressureReal p 1 = 0`. -/
@[simp] theorem geomPressureReal_one : geomPressureReal p 1 = 0 := by
  rw [geomPressureReal_def, Real.rpow_one,
    div_self (sub_pos.mpr (Nat.one_lt_cast.mpr hp.out.one_lt)).ne', Real.log_one]

/-- At $t = 1$, `geomVariationalPressure p 1 = 0` (`P(-log ψ) = 0`). -/
@[simp] theorem geomVariationalPressure_one : geomVariationalPressure p 1 = 0 := by
  rw [geomVariationalPressure_of_pos p zero_lt_one, geomPressureReal_one, EReal.coe_zero]

/-- At $t = 1$, the ambient equilibrium measure `geomAmbientEquilibrium p 1` coincides with the
normalized $p$-adic Haar measure `padicHaar p`. -/
theorem geomAmbientEquilibrium_one : geomAmbientEquilibrium p 1 = padicHaar p := by
  refine (eq_geomAmbientEquilibrium_of_wordCylinder_real p zero_lt_one
    (padicHaar_finiteExpansionSet p) fun w ↦ ?_).symm
  rw [padicHaar_real_wordCylinder, geomPressureReal_one, mul_zero, Real.exp_zero, mul_one,
    neg_one_mul, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]

/-- The pullback of `padicHaar p` to `↥((finiteExpansionSet p)ᶜ)` coincides with
`geomEquilibriumMeasure p 1`. -/
theorem comap_subtype_padicHaar_eq_geomEquilibriumMeasure_one :
    (padicHaar p).comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) =
      geomEquilibriumMeasure p 1 := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) :=
    MeasurableEmbedding.subtype_coe (countable_finiteExpansionSet p).measurableSet.compl
  rw [← geomAmbientEquilibrium_one p, geomAmbientEquilibrium_def]
  ext B hB
  rw [hemb.comap_apply, Measure.map_apply continuous_subtype_val.measurable
    (hemb.measurableSet_image.mpr hB), Set.preimage_image_eq _ Subtype.val_injective]

/-- The normalized $p$-adic Haar measure `padicHaar p` is invariant under `schneiderMap p`. -/
theorem measurePreserving_schneiderMap_padicHaar :
    MeasurePreserving (schneiderMap p) (padicHaar p) (padicHaar p) := by
  rw [← geomAmbientEquilibrium_one p]
  exact measurePreserving_geomAmbientEquilibrium p zero_lt_one

/-- `schneiderMap p` is ergodic with respect to `padicHaar p`. -/
theorem ergodic_schneiderMap_padicHaar : Ergodic (schneiderMap p) (padicHaar p) := by
  rw [← geomAmbientEquilibrium_one p]
  exact ergodic_geomAmbientEquilibrium p zero_lt_one

/-- The restriction `(padicHaar p).comap Subtype.val` is the unique variational equilibrium state
of $-\log \psi$ on `↥((finiteExpansionSet p)ᶜ)`. -/
theorem isVariationalEquilibrium_padicHaar_iff {μ : Measure ↥((finiteExpansionSet p)ᶜ)} :
    IsVariationalEquilibrium p (fun x ↦ -Real.log (geomPotential p x.1)) μ ↔
      μ = (padicHaar p).comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) := by
  have hfun : (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ -Real.log (geomPotential p x.1)) =
      fun x ↦ -(1 : ℝ) * Real.log (geomPotential p x.1) := by funext x; ring
  rw [hfun, isVariationalEquilibrium_geomEquilibriumMeasure_iff p zero_lt_one,
    comap_subtype_padicHaar_eq_geomEquilibriumMeasure_one p]

/-- Exact Haar expectation $\int \log \psi \, d\mu_p = \frac{p}{p - 1} \log p$. -/
theorem integral_log_geomPotential_padicHaar :
    (∫ x, Real.log (geomPotential p x) ∂padicHaar p) = ((p : ℝ) / ((p : ℝ) - 1)) * Real.log p := by
  rw [← geomAmbientEquilibrium_one p,
    integral_log_geomPotential_geomAmbientEquilibrium p zero_lt_one, Real.rpow_one, mul_comm]

/-- Exact Kolmogorov--Sinai entropy of `geomEquilibriumMeasure p 1` under `schneiderRestrict p`:
$h_{\nu_1}(T_p) = \frac{p}{p - 1} \log p$. -/
theorem kolmogorovSinaiEntropy_geomEquilibriumMeasure_one :
    kolmogorovSinaiEntropy (schneiderRestrict p) (geomEquilibriumMeasure p 1) =
      ENNReal.ofReal (((p : ℝ) / ((p : ℝ) - 1)) * Real.log p) := by
  rw [kolmogorovSinaiEntropy_geomEquilibriumMeasure p zero_lt_one, geomPressureReal_one,
    zero_add, one_mul, Real.rpow_one, mul_comm]

/-- Exact Kolmogorov--Sinai entropy of `padicHaar p` under `schneiderMap p`:
$h_{\mu_p}(T_p) = \frac{p}{p - 1} \log p$. -/
theorem kolmogorovSinaiEntropy_schneiderMap_padicHaar :
    kolmogorovSinaiEntropy (schneiderMap p) (padicHaar p) =
      ENNReal.ofReal (((p : ℝ) / ((p : ℝ) - 1)) * Real.log p) := by
  rw [← geomAmbientEquilibrium_one p,
    kolmogorovSinaiEntropy_geomAmbientEquilibrium p zero_lt_one, geomPressureReal_one,
    zero_add, one_mul, Real.rpow_one, mul_comm]

/-- The Lyapunov spectrum attains its maximum value `1` at the Haar-typical exponent
$\alpha = \frac{p}{p - 1} \log p$. -/
theorem lyapunovSpectrum_padicHaar_mean :
    lyapunovSpectrum p (((p : ℝ) / ((p : ℝ) - 1)) * Real.log p) = 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  set α : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) * Real.log p
  have hfull : padicHaar p (lyapunovLevelSet p α) = 1 := by
    have h1 := geomAmbientEquilibrium_lyapunovLevelSet p zero_lt_one
    rw [geomAmbientEquilibrium_one p, Real.rpow_one, mul_comm] at h1
    exact h1
  have hle1 : lyapunovSpectrum p α ≤ 1 := lyapunovSpectrum_le_one p α
  have hge1 : 1 ≤ lyapunovSpectrum p α := by
    have hball_mul : ∀ x ∈ lyapunovLevelSet p α, ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        padicHaar p (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ (1 : ℝ)) := fun x _ ↦ by
      refine ⟨p, hp0, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
      have hex : ∃ k : ℕ, (p : ℝ) ^ (-(k + 1 : ℤ)) < r :=
        let ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hr0
        ⟨m, (zpow_le_zpow_right₀ hp1.le (by omega)).trans_lt hm⟩
      let k : ℕ := Nat.find hex
      have hr_le : r ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · simpa [hk0] using hr1.le
        · have hmin := Nat.find_min hex (Nat.sub_one_lt hk0); push Not at hmin
          exact hmin.trans_eq (by rw [show (-(((k - 1 : ℕ) : ℤ) + 1)) = -(k : ℤ) by omega])
      rw [Real.rpow_one]
      refine (measure_mono (Metric.ball_subset_ball hr_le)).trans ?_
      rw [padicHaar_ball, show (-(k : ℤ)) = 1 + (-(k + 1 : ℤ)) by omega, zpow_add₀ hp0.ne',
        zpow_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Nat.find_spec hex).le hp0.le)
    have hdim := MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul
      (μ := padicHaar p) (s := 1) (by rw [hfull]; exact one_ne_zero) hball_mul
    rw [ENNReal.ofReal_one, ← ofReal_lyapunovSpectrum p α] at hdim
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdim
    simpa [ENNReal.toReal_ofReal (lyapunovSpectrum_nonneg p α), lyapunovSpectrum_def] using htr
  exact le_antisymm hle1 hge1

end HaarEquilibrium

end Papers.arxiv_2601_05915
