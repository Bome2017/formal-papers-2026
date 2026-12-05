module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raktim Bhattacharya, "Sensor Design for
   Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis", arXiv:2605.11120 (v1),
   https://arxiv.org/abs/2605.11120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2605_11120.Framework
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.Data.Matrix.Sinkhorn.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Specific Accuracy Metrics for Maximum-Entropy Likelihood Synthesis

This module formalizes Section 3 (`\label{sec:metrics}`) of Bhattacharya (2026), instantiating
maximum-entropy likelihood synthesis with concrete distributional discrepancies at both the
measure and particle levels under standard Lean axioms, and proving sublevel convexity for
general $f$-divergences.

## Main declarations

- **Wasserstein (`\label{sec:wasserstein}`)**: `convex_wasserstein_synthesisConstraintSet`,
  `unique_wasserstein_isMaxEntPosterior`, `wassersteinCostMatrix`, `IsWassersteinProgramFeasible`,
  `discreteWassersteinDist`, `isWassersteinProgramFeasible_iff_wassersteinEDist_le`,
  `isWassersteinProgramFeasible_iff_discreteWassersteinDist_le`,
  `convex_wassersteinProgramFeasibleSet`, `isCompact_wassersteinProgramFeasibleSet`,
  `convexOn_particleKL_wassersteinProgram`, `exists_isMinOn_wassersteinProgram_and_unique_weights`,
  `existsUnique_discreteWasserstein_isParticleMaxEntWeights`, `sinkhornGibbsKernel`,
  `tendsto_sinkhornPlan_iterate_gibbsKernel`, `exists_sinkhorn_scaling_gibbsKernel`.
- **MMD (`\label{sec:mmd}`)**: `mmdDist`, `mmdEDist`, `mmdDist_smul_add_smul_le`,
  `convex_mmd_synthesisConstraintSet_of_integrable`, `convex_mmd_synthesisConstraintSet`,
  `convex_mmd_synthesisConstraintSet_of_bounded`, `unique_mmd_isMaxEntPosterior`, `gramMatrix`,
  `posSemidef_gramMatrix`, `discreteMMDSq`, `discreteMMD`, `discreteMMDSq_eq_norm_sq`,
  `mmdDist_finiteProbMeasure_sq_eq_discreteMMDSq`, `convexOn_discreteMMDSq`,
  `convexOn_discreteMMD`, `existsUnique_discreteMMD_isParticleMaxEntWeights`,
  `gaussianRBFKernel`, `posSemidef_gaussianRBFKernel`.
- **$f$-divergences (`\label{sec:fdiv}`)**: `fDiv_smul_add_smul_le`,
  `convex_fDiv_synthesisConstraintSet`, `not_exists_nonconvex_fDiv_constraint`,
  `unique_fDiv_isMaxEntPosterior`, `klGenerator`, `reverseKLGenerator`, `chiSqGenerator`,
  `jensenShannonGenerator`, `fDiv_klGenerator`, `fDiv_chiSqGenerator`,
  `convex_jensenShannonDiv_synthesisConstraintSet`, `discreteFDiv`, `convexOn_discreteFDiv`,
  `existsUnique_discreteFDiv_isParticleMaxEntWeights`, `fDiv_finiteProbMeasure_id_eq_discreteFDiv`.
- **Moments & Hybrid (`\label{sec:moments}`, `\label{sec:hybrid}`)**: `momentDiscrepancy`,
  `momentEDist`, `discreteMomentDiscrepancy`, `convex_moment_synthesisConstraintSet_of_integrable`,
  `convex_moment_synthesisConstraintSet_of_bounded`,
  `convex_moment_synthesisConstraintSet_of_compact`, `momentDiscrepancy_finiteProbMeasure_eq`,
  `existsUnique_discreteMoment_isParticleMaxEntWeights`, `norm_pi_le_iff_bounds`,
  `discreteMomentDiscrepancy_pi_le_iff`, `sum_abs_le_iff_exists_bounds`,
  `discreteMomentL1_le_iff_exists_bounds`, `hybridMultiConstraintSet`,
  `hybridWeightedDiscrepancy`, `convex_hybridMultiConstraintSet`,
  `unique_hybridMulti_isMaxEntPosterior`, `convex_hybridWeighted_synthesisConstraintSet`,
  `synthesisConstraintSet_mono`, `hybridMultiConstraintSet_mono`,
  `hybridWeightedDiscrepancy_mono_weights`, `isMaxEntPosterior_klDiv_le_of_budget_le`,
  `discreteHybridWeightedDiscrepancy`,
  `existsUnique_discreteHybridWeighted_isParticleMaxEntWeights`,
  `existsUnique_discreteHybridMulti_isParticleMaxEntWeights`.

## Source correspondence

`main_v2.tex` (`arXiv:2605.11120v1`, Section 3 `\label{sec:metrics}`,
lines 160–261, and Section 2.1 line 110): `\ref{sec:wasserstein}` (`\eqref{eq:wasserstein_program}`,
Remark 2, Sinkhorn), `\ref{sec:mmd}` (`\eqref{eq:mmd_discrete}`, `\eqref{eq:mmd_program}`, RBF),
`\ref{sec:fdiv}`, `\ref{sec:moments}`, and `\ref{sec:hybrid}` (`\eqref{eq:multi_constraint}`).

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2605_11120

private lemma finset_sum_smul_sub_comb {N M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (f :
    Fin N → E) (g : Fin M → E) (w₁ w₂ : Fin N → ℝ) (v : Fin M → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (∑ i, (a • w₁ + b • w₂) i • f i) - (∑ j, v j • g j) = a • ((∑ i, w₁ i • f i) - (∑ j, v j • g
    j)) + b • ((∑ i, w₂ i • f i) - (∑ j, v j • g j)) := by
  have hsum : ∑ i, (a • w₁ + b • w₂) i • f i =
      a • (∑ i, w₁ i • f i) + b • (∑ i, w₂ i • f i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, mul_smul]
  rw [hsum, smul_sub, smul_sub]
  (conv_lhs => rw [show ∑ j, v j • g j = a • (∑ j, v j • g j) + b • (∑ j, v j • g j) by
    rw [← add_smul, hab, one_smul]])
  abel

private lemma norm_comb_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u_mix u₁ u₂
    u_star : E} {a b : ℝ≥0} (hab : a + b = 1) (hmix : u_mix = (a : ℝ) • u₁ + (b : ℝ) • u₂) :
    ‖u_mix - u_star‖ ≤ a * ‖u₁ - u_star‖ + b * ‖u₂ - u_star‖ := by
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hstar : (a : ℝ) • u_star + (b : ℝ) • u_star = u_star := by
    rw [← add_smul, hab_real, one_smul]
  have hdiff : u_mix - u_star = (a : ℝ) • (u₁ - u_star) + (b : ℝ) • (u₂ - u_star) := by
    rw [hmix]; (conv_lhs => rw [← hstar]); rw [smul_sub, smul_sub]; abel
  rw [hdiff]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg a.coe_nonneg, Real.norm_of_nonneg b.coe_nonneg])

private lemma convex_synthesisConstraintSet_ofReal {X : Type*} [MeasurableSpace X] (d : Measure X
    → Measure X → ℝ) (hd_nn : ∀ μ ν, 0 ≤ d μ ν) (π_star : Measure X) (hd_cvx : ∀ (π₁ π₂ : Measure
    X), IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ → ∀ (a b : ℝ≥0), a + b = 1 → d (a • π₁ +
    b • π₂) π_star ≤ a * d π₁ π_star + b * d π₂ π_star) (ε : ℝ≥0∞) : Convex ℝ≥0
    (synthesisConstraintSet (fun μ ν ↦ ENNReal.ofReal (d μ ν)) π_star ε) := by
  refine convex_synthesisConstraintSet_of_convex fun {π₁ π₂} h₁ h₂ {a b} hab ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul a.coe_nonneg,
    ← ENNReal.ofReal_mul b.coe_nonneg, ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (hd_nn _ _))
    (mul_nonneg b.coe_nonneg (hd_nn _ _))]
  exact ENNReal.ofReal_le_ofReal (hd_cvx π₁ π₂ h₁ h₂ a b hab)

/-! ### 3.1 Wasserstein Distance -/

section WassersteinMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma wassersteinEDist_top_smul_add_smul_le (hd : Measurable fun z : X × X ↦ edist z.1
    z.2) (π_star π₁ π₂ : Measure X) {a b : ℝ≥0} (hab : a + b = 1) : TauCeti.wassersteinEDist ⊤
    π_star (a • π₁ + b • π₂) ≤ max (TauCeti.wassersteinEDist ⊤ π_star π₁)
    (TauCeti.wassersteinEDist ⊤ π_star π₂) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨γ₁, hγ₁, hnorm₁⟩ := TauCeti.wassersteinEDist_lt_iff.mp ((le_max_left _ _).trans_lt hc)
  obtain ⟨γ₂, hγ₂, hnorm₂⟩ := TauCeti.wassersteinEDist_lt_iff.mp ((le_max_right _ _).trans_lt hc)
  have hγ : TauCeti.IsCoupling ((a : ℝ≥0∞) • γ₁ + (b : ℝ≥0∞) • γ₂) π_star (a • π₁ + b • π₂) := by
    rw [show π_star = (a : ℝ≥0∞) • π_star + (b : ℝ≥0∞) • π_star by
      rw [← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]]
    exact (hγ₁.smul (a : ℝ≥0∞)).add (hγ₂.smul (b : ℝ≥0∞))
  refine (TauCeti.wassersteinEDist_le hγ ⊤).trans ?_
  rw [eLpNorm_exponent_top hd.aestronglyMeasurable] at hnorm₁ hnorm₂ ⊢
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hle₁ : ∀ᵐ z ∂γ₁, ‖edist z.1 z.2‖ₑ ≤ c :=
    ae_le_eLpNormEssSup.mono fun z hz ↦ hz.trans hnorm₁.le
  have hle₂ : ∀ᵐ z ∂γ₂, ‖edist z.1 z.2‖ₑ ≤ c :=
    ae_le_eLpNormEssSup.mono fun z hz ↦ hz.trans hnorm₂.le
  rw [ae_iff, add_apply, _root_.smul_apply, _root_.smul_apply, ae_iff.mp hle₁, ae_iff.mp hle₂]
  simp

/-- **Convexity of measure-level Wasserstein constraint sets** for `1 ≤ p` in `ℝ≥0∞`. -/
theorem convex_wasserstein_synthesisConstraintSet (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (π_star : Measure X) (ε : ℝ≥0∞) : Convex ℝ≥0 (synthesisConstraintSet
    (TauCeti.wassersteinEDist p) π_star ε) := by
  refine convex_synthesisConstraintSet_of_max_le fun {π₁ π₂} _ _ {a b} hab ↦ ?_
  rw [TauCeti.wassersteinEDist_comm hd p (a • π₁ + b • π₂) π_star,
    TauCeti.wassersteinEDist_comm hd p π₁ π_star, TauCeti.wassersteinEDist_comm hd p π₂ π_star]
  by_cases hp_top : p = ⊤
  · subst hp_top; exact wassersteinEDist_top_smul_add_smul_le hd π_star π₁ π₂ hab
  · have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [← ENNReal.rpow_le_rpow_iff hr]
    have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by rw [← ENNReal.coe_add, hab, ENNReal.coe_one]
    set M := max (TauCeti.wassersteinEDist p π_star π₁) (TauCeti.wassersteinEDist p π_star π₂)
    calc
      TauCeti.wassersteinEDist p π_star (a • π₁ + b • π₂) ^ p.toReal
          ≤ (a : ℝ≥0∞) * TauCeti.wassersteinEDist p π_star π₁ ^ p.toReal +
              (b : ℝ≥0∞) * TauCeti.wassersteinEDist p π_star π₂ ^ p.toReal :=
            TauCeti.wassersteinEDist_smul_add_smul_rpow_le hd hab' π_star π₁ π₂
      _ ≤ (a : ℝ≥0∞) * M ^ p.toReal + (b : ℝ≥0∞) * M ^ p.toReal := by
            gcongr; exacts [le_max_left _ _, le_max_right _ _]
      _ = M ^ p.toReal := by rw [← add_mul, hab', one_mul]

/-- **Uniqueness of measure-level Wasserstein maximum-entropy synthesis** for `1 ≤ p`. -/
theorem unique_wasserstein_isMaxEntPosterior (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p :
    ℝ≥0∞} (hp : 1 ≤ p) {π_prior π_star π₁ π₂ : Measure X} {ε : ℝ≥0∞} [IsFiniteMeasure π_prior] (h₁
    : IsMaxEntPosterior (TauCeti.wassersteinEDist p) π_prior π_star ε π₁) (h₂ : IsMaxEntPosterior
    (TauCeti.wassersteinEDist p) π_prior π_star ε π₂) (h_fin : InformationTheory.klDiv π₁ π_prior
    ≠ ⊤) : π₁ = π₂ :=
  unique_isMaxEntPosterior (convex_wasserstein_synthesisConstraintSet hd hp π_star ε) h₁ h₂ h_fin

end WassersteinMeasure

section WassersteinParticle

/-- Ground cost matrix `C_{ij} = dist (x i) (z j) ^ p` for the particle Wasserstein program. -/
def wassersteinCostMatrix {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N → X) (z : Fin M → X) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ dist (x i) (z j) ^ p

/-- Entrywise evaluation of `wassersteinCostMatrix`. -/
@[simp, grind =]
theorem wassersteinCostMatrix_apply {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N → X) (z :
    Fin M → X) (i : Fin N) (j : Fin M) : wassersteinCostMatrix p x z i j = dist (x i) (z j) ^ p :=
    rfl

/-- Feasibility predicate for the joint particle-coupling Wasserstein synthesis program. -/
def IsWassersteinProgramFeasible {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N → X) (z : Fin M
    → X) (v : Fin M → ℝ) (ε : ℝ) (w : Fin N → ℝ) (Γ : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  MeasureTheory.IsWeightVec w ∧ MeasureTheory.IsDiscreteCoupling w v Γ ∧
    ∑ i, ∑ j, wassersteinCostMatrix p x z i j * Γ i j ≤ ε ^ p

/-- Characterization of `IsWassersteinProgramFeasible`. -/
@[simp, grind =]
theorem isWassersteinProgramFeasible_iff {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N → X) (z
    : Fin M → X) (v : Fin M → ℝ) (ε : ℝ) (w : Fin N → ℝ) (Γ : Matrix (Fin N) (Fin M) ℝ) :
    IsWassersteinProgramFeasible p x z v ε w Γ ↔ MeasureTheory.IsWeightVec w ∧
    MeasureTheory.IsDiscreteCoupling w v Γ ∧ ∑ i, ∑ j, wassersteinCostMatrix p x z i j * Γ i j ≤ ε
    ^ p := Iff.rfl

/-- Real-valued discrete `p`-Wasserstein distance between weighted particle clouds. -/
def discreteWassersteinDist {N M : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (p :
    ℝ) (x : Fin N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure z v)).toReal

/-- Definitional equation for `discreteWassersteinDist`. -/
theorem discreteWassersteinDist_def {N M : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace
    X] (p : ℝ) (x : Fin N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) :
    discreteWassersteinDist p x z w v = (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure z v)).toReal := rfl

private lemma sum_ofReal_mul_edist_rpow {N M : ℕ} {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp :
    0 ≤ p) (x : Fin N → X) (z : Fin M → X) {Γ : Matrix (Fin N) (Fin M) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j)
    : (∑ i, ∑ j, ENNReal.ofReal (Γ i j) * edist (x i) (z j) ^ (ENNReal.ofReal p).toReal) =
    ENNReal.ofReal (∑ i, ∑ j, wassersteinCostMatrix p x z i j * Γ i j) := by
  have hnn : ∀ i j, 0 ≤ wassersteinCostMatrix p x z i j * Γ i j :=
    fun i j ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (hΓ i j)
  rw [ENNReal.toReal_ofReal hp,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp,
    ← ENNReal.ofReal_mul (hΓ i j), wassersteinCostMatrix_apply, mul_comm]

/-- **Equivalence between the particle Wasserstein program and measure-level `W_p`**. -/
theorem isWassersteinProgramFeasible_iff_wassersteinEDist_le {N M : ℕ} {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] {p : ℝ} (hp : 1 ≤ p) (x
    : Fin N → X) (z : Fin M → X) {w : Fin N → ℝ} {v : Fin M → ℝ} (hw : MeasureTheory.IsWeightVec
    w) (hv : MeasureTheory.IsWeightVec v) {ε : ℝ} (hε : 0 ≤ ε) : (∃ Γ : Matrix (Fin N) (Fin M) ℝ,
    IsWassersteinProgramFeasible p x z v ε w Γ) ↔ TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure z v) ≤ ENNReal.ofReal ε
    := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [show (TauCeti.wassersteinEDist (ENNReal.ofReal p) (MeasureTheory.finiteProbMeasure x w)
        (MeasureTheory.finiteProbMeasure z v) ≤ ENNReal.ofReal ε) ↔
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (MeasureTheory.finiteProbMeasure x w)
        (MeasureTheory.finiteProbMeasure z v) ^ (ENNReal.ofReal p).toReal ≤
        ENNReal.ofReal (ε ^ p) by
    rw [ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_le_rpow_iff hp_pos,
      ENNReal.ofReal_rpow_of_nonneg hε hp_pos.le]]
  refine ⟨fun ⟨Γ, _, hΓ_coup, hΓ_cost⟩ ↦
      (MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling hp0 hpt x z
        hΓ_coup).trans ((sum_ofReal_mul_edist_rpow hp_pos.le x z hΓ_coup.nonneg).trans_le
        (ENNReal.ofReal_le_ofReal hΓ_cost)), fun hW ↦ ?_⟩
  obtain ⟨Γ, hΓ_coup, hΓ_eq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq hp0 hpt x z hw hv
  refine ⟨Matrix.of Γ, hw, hΓ_coup, ?_⟩
  rw [hΓ_eq, sum_ofReal_mul_edist_rpow hp_pos.le x z hΓ_coup.nonneg] at hW
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hε p)).mp hW

/-- Exact equivalence between particle Wasserstein feasibility and `discreteWassersteinDist ≤ ε`. -/
theorem isWassersteinProgramFeasible_iff_discreteWassersteinDist_le {N M : ℕ} {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] {p : ℝ} (hp : 1 ≤ p) (x
    : Fin N → X) (z : Fin M → X) {w : Fin N → ℝ} {v : Fin M → ℝ} (hw : MeasureTheory.IsWeightVec
    w) (hv : MeasureTheory.IsWeightVec v) {ε : ℝ} (hε : 0 ≤ ε) : (∃ Γ : Matrix (Fin N) (Fin M) ℝ,
    IsWassersteinProgramFeasible p x z v ε w Γ) ↔ discreteWassersteinDist p x z w v ≤ ε := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hprod := MeasureTheory.isDiscreteCoupling_mul hw hv
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top x z hprod
  rw [sum_ofReal_mul_edist_rpow hp_pos.le x z hprod.nonneg] at hle
  have hfin : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure z v) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hp_pos)]
      at hle
    exact absurd hle (not_le_of_gt ENNReal.coe_lt_top)
  rw [isWassersteinProgramFeasible_iff_wassersteinEDist_le hp x z hw hv hε,
    discreteWassersteinDist_def]
  exact ⟨fun h ↦ ENNReal.toReal_le_of_le_ofReal hε h,
    fun h ↦ (ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal h)⟩

/-- **Joint convexity of the particle Wasserstein feasible set** in `(w, Γ)`. -/
theorem convex_wassersteinProgramFeasibleSet {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N →
    X) (z : Fin M → X) (v : Fin M → ℝ) (ε : ℝ) : Convex ℝ {q : (Fin N → ℝ) × Matrix (Fin N) (Fin
    M) ℝ | IsWassersteinProgramFeasible p x z v ε q.1 q.2} := by
  rintro ⟨w₁, Γ₁⟩ ⟨hw₁, hΓ₁, hc₁⟩ ⟨w₂, Γ₂⟩ ⟨hw₂, hΓ₂, hc₂⟩ a b ha hb hab
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.nonneg i)) (mul_nonneg hb (hw₂.nonneg i)), ?_⟩,
    ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hΓ₁.nonneg i j)) (mul_nonneg hb (hΓ₂.nonneg i j)),
      fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.sum_eq_one, hw₂.sum_eq_one, mul_one, hab]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Matrix.add_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hΓ₁.sum_snd i, hΓ₂.sum_snd i]
  · simp only [Prod.snd_add, Prod.smul_snd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hΓ₁.sum_fst j, hΓ₂.sum_fst j, ← add_mul, hab,
      one_mul]
  · have hsum : ∑ i, ∑ j, wassersteinCostMatrix p x z i j * (a • Γ₁ + b • Γ₂) i j =
        a * (∑ i, ∑ j, wassersteinCostMatrix p x z i j * Γ₁ i j) +
          b * (∑ i, ∑ j, wassersteinCostMatrix p x z i j * Γ₂ i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hsum.le.trans ((add_le_add (mul_le_mul_of_nonneg_left hc₁ ha)
      (mul_le_mul_of_nonneg_left hc₂ hb)).trans_eq (by rw [← add_mul, hab, one_mul]))

/-- Joint convexity of the prior-supported particle Wasserstein feasible set. -/
theorem convex_wassersteinProgramSupportedFeasibleSet {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x :
    Fin N → X) (z : Fin M → X) (w_prior : Fin N → ℝ) (v : Fin M → ℝ) (ε : ℝ) : Convex ℝ {q : (Fin
    N → ℝ) × Matrix (Fin N) (Fin M) ℝ | IsWassersteinProgramFeasible p x z v ε q.1 q.2 ∧ ∀ i,
    w_prior i = 0 → q.1 i = 0} := by
  rintro ⟨w₁, Γ₁⟩ ⟨hf₁, hs₁⟩ ⟨w₂, Γ₂⟩ ⟨hf₂, hs₂⟩ a b ha hb hab
  dsimp only at hs₁ hs₂
  refine ⟨convex_wassersteinProgramFeasibleSet p x z v ε hf₁ hf₂ ha hb hab, fun i hi ↦ ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hs₁ i hi, hs₂ i hi, mul_zero, add_zero]

/-- **Compactness of the particle Wasserstein feasible set**. -/
theorem isCompact_wassersteinProgramFeasibleSet {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N
    → X) (z : Fin M → X) (v : Fin M → ℝ) (ε : ℝ) : IsCompact {q : (Fin N → ℝ) × Matrix (Fin N)
    (Fin M) ℝ | IsWassersteinProgramFeasible p x z v ε q.1 q.2} := by
  have hclosed : IsClosed {q : (Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ |
      IsWassersteinProgramFeasible p x z v ε q.1 q.2} := by
    rw [show {q : (Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ |
          IsWassersteinProgramFeasible p x z v ε q.1 q.2} =
        (Prod.fst ⁻¹' {w | MeasureTheory.IsWeightVec w}) ∩
          ((⋂ i, ⋂ j, {q : (Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ | 0 ≤ q.2 i j}) ∩
            ((⋂ i, {q : (Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ | ∑ j, q.2 i j = q.1 i}) ∩
              ((⋂ j, {q : (Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ | ∑ i, q.2 i j = v j}) ∩
                {q | ∑ i, ∑ j, wassersteinCostMatrix p x z i j * q.2 i j ≤ ε ^ p}))) by
      ext ⟨w, Γ⟩
      change (MeasureTheory.IsWeightVec w ∧ ((∀ i j, 0 ≤ Γ i j) ∧ (∀ i, ∑ j, Γ i j = w i) ∧
          (∀ j, ∑ i, Γ i j = v j)) ∧ ∑ i, ∑ j, wassersteinCostMatrix p x z i j * Γ i j ≤ ε ^ p) ↔ _
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, and_assoc]]
    exact ((isCompact_setOf_isWeightVec N).isClosed.preimage continuous_fst).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)).inter
          ((isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const).inter
            (isClosed_le (by fun_prop) continuous_const))))
  refine ((isCompact_setOf_isWeightVec N).prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hclosed fun q hq ↦
    ⟨hq.1, fun i _ j _ ↦ ⟨hq.2.1.nonneg i j, (hq.2.1.le_left i j).trans (hq.1.le_one i)⟩⟩

/-- Joint convexity of `(w, Γ) ↦ particleKL w w_prior` on the prior-supported Wasserstein set. -/
theorem convexOn_particleKL_wassersteinProgram {N M : ℕ} {X : Type*} [Dist X] (p : ℝ) (x : Fin N →
    X) (z : Fin M → X) {w_prior : Fin N → ℝ} (hw_prior : ∀ i, 0 ≤ w_prior i) (v : Fin M → ℝ) (ε :
    ℝ) : ConvexOn ℝ {q : (Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ | IsWassersteinProgramFeasible p x
    z v ε q.1 q.2 ∧ ∀ i, w_prior i = 0 → q.1 i = 0} (fun q ↦ particleKL q.1 w_prior) :=
  ⟨convex_wassersteinProgramSupportedFeasibleSet p x z w_prior v ε,
    fun _ h₁ _ h₂ _ _ ha hb hab ↦
      (strictConvexOn_particleKL hw_prior).convexOn.2 ⟨h₁.1.1, h₁.2⟩ ⟨h₂.1.1, h₂.2⟩ ha hb hab⟩

/-- **Existence of joint minimizers and uniqueness of optimal posterior weights** for the particle
Wasserstein program. -/
theorem exists_isMinOn_wassersteinProgram_and_unique_weights {N M : ℕ} {X : Type*} [Dist X] (p :
    ℝ) (x : Fin N → X) (z : Fin M → X) {w_prior : Fin N → ℝ} (hw_prior : ∀ i, 0 ≤ w_prior i) (v :
    Fin M → ℝ) (ε : ℝ) (h_feas : ∃ w₀ Γ₀, IsWassersteinProgramFeasible p x z v ε w₀ Γ₀ ∧ ∀ i,
    w_prior i = 0 → w₀ i = 0) : let S : Set ((Fin N → ℝ) × Matrix (Fin N) (Fin M) ℝ) :=
      {q | IsWassersteinProgramFeasible p x z v ε q.1 q.2 ∧ ∀ i, w_prior i = 0 → q.1 i = 0}
    (∃ q_opt ∈ S, IsMinOn (fun q ↦ particleKL q.1 w_prior) S q_opt) ∧
      ∀ q₁ ∈ S, ∀ q₂ ∈ S, IsMinOn (fun q ↦ particleKL q.1 w_prior) S q₁ →
        IsMinOn (fun q ↦ particleKL q.1 w_prior) S q₂ → q₁.1 = q₂.1 := by
  intro S
  have hS_compact : IsCompact S := by
    rw [show S = {q | IsWassersteinProgramFeasible p x z v ε q.1 q.2} ∩
      ⋂ i, {q | (if w_prior i = 0 then q.1 i else 0) = 0} by
        ext q
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, and_congr_right_iff]
        exact fun _ ↦ forall_congr' fun i ↦ by split_ifs with h <;> simp [h]]
    exact (isCompact_wassersteinProgramFeasibleSet p x z v ε).inter_right
      (isClosed_iInter fun i ↦ isClosed_eq (by split_ifs <;> fun_prop) continuous_const)
  obtain ⟨w₀, Γ₀, hf₀, hs₀⟩ := h_feas
  refine ⟨hS_compact.exists_isMinOn ⟨(w₀, Γ₀), hf₀, hs₀⟩
    ((continuous_particleKL w_prior).comp continuous_fst).continuousOn, ?_⟩
  rintro ⟨w₁, Γ₁⟩ h₁ ⟨w₂, Γ₂⟩ h₂ hmin₁ hmin₂
  by_contra hne
  have ha : (0 : ℝ) < 2⁻¹ := by norm_num
  have hab : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  have h_le : particleKL w₁ w_prior ≤ particleKL ((2⁻¹ : ℝ) • w₁ + (2⁻¹ : ℝ) • w₂) w_prior :=
    hmin₁ (convex_wassersteinProgramSupportedFeasibleSet p x z w_prior v ε h₁ h₂ ha.le ha.le hab)
  have h_lt := (strictConvexOn_particleKL hw_prior).2 ⟨h₁.1.1, h₁.2⟩ ⟨h₂.1.1, h₂.2⟩ hne ha ha hab
  simp only [smul_eq_mul] at h_lt
  linarith [le_antisymm (hmin₁ h₂) (hmin₂ h₁)]

/-- **Existence and uniqueness of discrete Wasserstein maximum-entropy weights**. -/
theorem existsUnique_discreteWasserstein_isParticleMaxEntWeights {N M : ℕ} {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] {p : ℝ} (hp : 1 ≤ p) (x
    : Fin N → X) (z : Fin M → X) {w_prior : Fin N → ℝ} (hw_prior : ∀ i, 0 ≤ w_prior i) {v : Fin M
    → ℝ} (hv : MeasureTheory.IsWeightVec v) {ε : ℝ} (hε : 0 ≤ ε) (h_feas : ∃ w₀ Γ₀,
    IsWassersteinProgramFeasible p x z v ε w₀ Γ₀ ∧ ∀ i, w_prior i = 0 → w₀ i = 0) : ∃! w_opt : Fin
    N → ℝ, IsParticleMaxEntWeights (discreteWassersteinDist p x z) w_prior v ε w_opt := by
  obtain ⟨⟨⟨w_opt, Γ_opt⟩, hopt_mem, hopt_min⟩, huniq⟩ :=
    exists_isMinOn_wassersteinProgram_and_unique_weights p x z hw_prior v ε h_feas
  refine ⟨w_opt, ⟨hopt_mem.1.1, hopt_mem.2,
    (isWassersteinProgramFeasible_iff_discreteWassersteinDist_le hp x z hopt_mem.1.1 hv hε).mp
      ⟨Γ_opt, hopt_mem.1⟩, fun w hw hac hD ↦ ?_⟩, fun w' hw' ↦ ?_⟩
  · obtain ⟨Γ, hΓ⟩ :=
      (isWassersteinProgramFeasible_iff_discreteWassersteinDist_le hp x z hw hv hε).mpr hD
    exact hopt_min (a := (w, Γ)) ⟨hΓ, hac⟩
  · obtain ⟨hw'_vec, hac', hD', hmin'⟩ := hw'
    obtain ⟨Γ', hΓ'⟩ :=
      (isWassersteinProgramFeasible_iff_discreteWassersteinDist_le hp x z hw'_vec hv hε).mpr hD'
    refine huniq (w', Γ') ⟨hΓ', hac'⟩ (w_opt, Γ_opt) hopt_mem (fun ⟨w, Γ⟩ ⟨hΓ, hac⟩ ↦ ?_) hopt_min
    exact hmin' w hΓ.1 hac ((isWassersteinProgramFeasible_iff_discreteWassersteinDist_le hp x z
      hΓ.1 hv hε).mp ⟨Γ, hΓ⟩)

/-- Gibbs transport kernel `K_{ij} = \exp(-\lambda C_{ij} / \gamma)`. -/
def sinkhornGibbsKernel {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ) (lam γ : ℝ) : Matrix (Fin N) (Fin
    M) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-lam * C i j / γ)

/-- Entrywise evaluation of `sinkhornGibbsKernel`. -/
@[simp, grind =]
theorem sinkhornGibbsKernel_apply {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ) (lam γ : ℝ) (i : Fin N)
    (j : Fin M) : sinkhornGibbsKernel C lam γ i j = Real.exp (-lam * C i j / γ) := rfl

/-- Every entry of `sinkhornGibbsKernel` is strictly positive. -/
theorem sinkhornGibbsKernel_pos {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ) (lam γ : ℝ)
    (i : Fin N) (j : Fin M) : 0 < sinkhornGibbsKernel C lam γ i j := Real.exp_pos _

/-- **Sinkhorn–Knopp convergence for the Gibbs transport kernel**. -/
theorem tendsto_sinkhornPlan_iterate_gibbsKernel {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ) (lam γ :
    ℝ) {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) {b : Fin M → ℝ} (hb : ∀ j, 0 < b j) {P : Matrix (Fin N)
    (Fin M) ℝ} {u : Fin N → ℝ} {v : Fin M → ℝ} (hP : Matrix.IsDiagonalScaling P
    (sinkhornGibbsKernel C lam γ) u v) (hPm : Matrix.HasMarginals P a b) (hu : ∀ i, 0 < u i) (hv :
    ∀ j, 0 < v j) {u₀ : Fin N → ℝ} (hu₀ : ∀ i, 0 < u₀ i) : Tendsto (fun n ↦ (sinkhornGibbsKernel C
    lam γ).sinkhornPlan a b (((sinkhornGibbsKernel C lam γ).sinkhornStep a b)^[n] u₀)) atTop (𝓝 P)
    :=
  let _ := hb
  let _ := hu
  Matrix.tendsto_sinkhornPlan_iterate (sinkhornGibbsKernel_pos C lam γ) ha hP hPm hv hu₀

/-- **Existence and convergence of Sinkhorn scaling on positive weight vectors**. -/
theorem exists_sinkhorn_scaling_gibbsKernel {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ) (lam γ : ℝ)
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (hw_pos : ∀ i, 0 < w i) {v : Fin M → ℝ} (hv
    : MeasureTheory.IsWeightVec v) (hv_pos : ∀ j, 0 < v j) {u₀ : Fin N → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    : ∃ (P : Matrix (Fin N) (Fin M) ℝ) (u : Fin N → ℝ) (u' : Fin M → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0
    < u' j) ∧ Matrix.IsDiagonalScaling P (sinkhornGibbsKernel C lam γ) u u' ∧
    MeasureTheory.IsDiscreteCoupling w v P ∧ Tendsto (fun n ↦ (sinkhornGibbsKernel C lam
    γ).sinkhornPlan w v (((sinkhornGibbsKernel C lam γ).sinkhornStep w v)^[n] u₀)) atTop (𝓝 P) :=
    by
  let K := sinkhornGibbsKernel C lam γ
  have hK := sinkhornGibbsKernel_pos C lam γ
  obtain ⟨u, u', hu, hu', hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling hK hw_pos hv_pos (hw.sum_eq_one.trans hv.sum_eq_one.symm)
  let P : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ u i * K i j * u' j
  have hP : Matrix.IsDiagonalScaling P K u u' :=
    (Matrix.isDiagonalScaling_def P K u u').2 fun _ _ ↦ rfl
  have hPm : Matrix.HasMarginals P w v := (Matrix.hasMarginals_def P w v).2 ⟨hrow, hcol⟩
  exact ⟨P, u, u', hu, hu', hP, ⟨fun i j ↦ (hP.pos hK hu hu' i j).le, hrow, hcol⟩,
    Matrix.tendsto_sinkhornPlan_iterate hK hw_pos hP hPm hu' hu₀⟩

end WassersteinParticle

/-! ### 3.2 Maximum Mean Discrepancy (MMD) -/

section MMDMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Maximum mean discrepancy `MMD(μ, ν) = ‖m_μ - m_ν‖_{H_κ}` for a PSD kernel `κ`. -/
def mmdDist {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (μ ν : Measure X) : ℝ :=
  ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖

/-- Definitional equation for `mmdDist`. -/
theorem mmdDist_def {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (μ ν : Measure X) : mmdDist hk μ ν
    = ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ := rfl

/-- Extended-nonnegative maximum mean discrepancy `ENNReal.ofReal (mmdDist hk μ ν)`. -/
def mmdEDist {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (μ ν : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal (mmdDist hk μ ν)

/-- Definitional equation for `mmdEDist`. -/
theorem mmdEDist_def {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (μ ν : Measure X) : mmdEDist hk μ
    ν = ENNReal.ofReal (mmdDist hk μ ν) := rfl

/-- Convexity of `mmdDist hk · π_star` on probability measures with integrable feature map. -/
theorem mmdDist_smul_add_smul_le {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) {π₁ π₂ : Measure X}
    (π_star : Measure X) (h₁ : Integrable hk.kolmogorovFeature π₁) (h₂ : Integrable
    hk.kolmogorovFeature π₂) {a b : ℝ≥0} (hab : a + b = 1) : mmdDist hk (a • π₁ + b • π₂) π_star ≤
    a * mmdDist hk π₁ π_star + b * mmdDist hk π₂ π_star := by
  refine norm_comb_sub_le hab ?_
  change hk.kernelMeanEmbedding ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) = _
  rw [hk.kernelMeanEmbedding_add_measure (h₁.smul_measure ENNReal.coe_ne_top)
    (h₂.smul_measure ENNReal.coe_ne_top), hk.kernelMeanEmbedding_smul_measure,
    hk.kernelMeanEmbedding_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Convexity of `synthesisConstraintSet (mmdEDist hk) π_star ε` under feature integrability. -/
theorem convex_mmd_synthesisConstraintSet_of_integrable {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ)
    (hint : ∀ π : Measure X, IsProbabilityMeasure π → Integrable hk.kolmogorovFeature π) (π_star :
    Measure X) (ε : ℝ≥0∞) : Convex ℝ≥0 (synthesisConstraintSet (mmdEDist hk) π_star ε) :=
  convex_synthesisConstraintSet_ofReal (mmdDist hk) (fun _ _ ↦ norm_nonneg _) π_star
    (fun _ _ h₁ h₂ _ _ hab ↦ mmdDist_smul_add_smul_le hk π_star (hint _ h₁) (hint _ h₂) hab) ε

/-- Convexity of `synthesisConstraintSet (mmdEDist hk) π_star ε` on a compact space. -/
theorem convex_mmd_synthesisConstraintSet [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (hkc : Continuous
    (Function.uncurry κ)) (π_star : Measure X) (ε : ℝ≥0∞) : Convex ℝ≥0 (synthesisConstraintSet
    (mmdEDist hk) π_star ε) :=
  convex_mmd_synthesisConstraintSet_of_integrable hk
    (fun π _ ↦ hk.integrable_kolmogorovFeature hkc π) π_star ε

/-- Convexity of `synthesisConstraintSet (mmdEDist hk) π_star ε` for a bounded continuous kernel
on a second-countable space. -/
theorem convex_mmd_synthesisConstraintSet_of_bounded [TopologicalSpace X] [SecondCountableTopology
    X] [OpensMeasurableSpace X] {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (hkc : Continuous
    (Function.uncurry κ)) {C : ℝ} (hbdd : ∀ x, κ x x ≤ C) (π_star : Measure X) (ε : ℝ≥0∞) : Convex
    ℝ≥0 (synthesisConstraintSet (mmdEDist hk) π_star ε) := by
  refine convex_mmd_synthesisConstraintSet_of_integrable hk (fun π _ ↦ ?_) π_star ε
  refine Integrable.of_bound (hk.continuous_kolmogorovFeature hkc).aestronglyMeasurable
    (Real.sqrt (max C 0)) (ae_of_all _ fun x ↦ Real.le_sqrt_of_sq_le ?_)
  rw [hk.norm_kolmogorovFeature_sq]
  simpa using (hbdd x).trans (le_max_left C 0)

/-- Uniqueness of measure-level MMD maximum-entropy synthesis on a compact space. -/
theorem unique_mmd_isMaxEntPosterior [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace
    X] {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (hkc : Continuous (Function.uncurry κ)) {π_prior
    π_star π₁ π₂ : Measure X} {ε : ℝ≥0∞} [IsFiniteMeasure π_prior] (h₁ : IsMaxEntPosterior
    (mmdEDist hk) π_prior π_star ε π₁) (h₂ : IsMaxEntPosterior (mmdEDist hk) π_prior π_star ε π₂)
    (h_fin : InformationTheory.klDiv π₁ π_prior ≠ ⊤) : π₁ = π₂ :=
  unique_isMaxEntPosterior (convex_mmd_synthesisConstraintSet hk hkc π_star ε) h₁ h₂ h_fin

end MMDMeasure

section MMDParticle

/-- Discrete kernel Gram matrix `[K_{xz}]_{ij} = κ (x i) (z j)`. -/
def gramMatrix {N M : ℕ} {X Y : Type*} (κ : X → Y → ℝ) (x : Fin N → X) (z : Fin M → Y) : Matrix
    (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ κ (x i) (z j)

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {N M : ℕ} {X Y : Type*} (κ : X → Y → ℝ) (x : Fin N → X) (z : Fin M → Y)
    (i : Fin N) (j : Fin M) : gramMatrix κ x z i j = κ (x i) (z j) := rfl

/-- Positive semidefiniteness of `gramMatrix κ x x` for a positive-semidefinite kernel `κ`. -/
theorem posSemidef_gramMatrix {N : ℕ} {X : Type*} {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (x :
    Fin N → X) : (gramMatrix κ x x).PosSemidef := by
  have heq : gramMatrix κ x x = (Matrix.of κ).submatrix x x := by ext i j; rfl
  rw [heq]; exact hk.submatrix x

/-- Discrete squared MMD `wᵀ K_{xx} w - 2 wᵀ K_{xz} v + vᵀ K_{zz} v`. -/
def discreteMMDSq {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M → X) (w : Fin N
    → ℝ) (v : Fin M → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * κ (x i) (x j) * w j -
    2 * ∑ i, ∑ j, w i * κ (x i) (z j) * v j +
    ∑ i, ∑ j, v i * κ (z i) (z j) * v j

/-- Definitional equation for `discreteMMDSq`. -/
theorem discreteMMDSq_def {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M → X) (w
    : Fin N → ℝ) (v : Fin M → ℝ) : discreteMMDSq κ x z w v = ∑ i, ∑ j, w i * κ (x i) (x j) * w j -
    2 * ∑ i, ∑ j, w i * κ (x i) (z j) * v j + ∑ i, ∑ j, v i * κ (z i) (z j) * v j := rfl

/-- Discrete MMD `√(discreteMMDSq κ x z w v)`. -/
def discreteMMD {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M → X) (w : Fin N →
    ℝ) (v : Fin M → ℝ) : ℝ :=
  Real.sqrt (discreteMMDSq κ x z w v)

/-- Definitional equation for `discreteMMD`. -/
theorem discreteMMD_def {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M → X) (w :
    Fin N → ℝ) (v : Fin M → ℝ) : discreteMMD κ x z w v = Real.sqrt (discreteMMDSq κ x z w v) :=
    rfl

/-- **RKHS norm-squared representation of `discreteMMDSq`**. -/
theorem discreteMMDSq_eq_norm_sq {N M : ℕ} {X : Type*} {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ)
    (x : Fin N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) : discreteMMDSq κ x z w v =
    ‖(∑ i, w i • hk.kolmogorovFeature (x i)) - (∑ j, v j • hk.kolmogorovFeature (z j))‖ ^ 2 := by
  have hsymm : ∀ a b, κ a b = κ b a := fun a b ↦ by
    simpa using (TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hk).1 a b
  have huu : ⟪∑ i, w i • hk.kolmogorovFeature (x i), ∑ j, w j • hk.kolmogorovFeature (x j)⟫_ℝ =
      ∑ i, ∑ j, w i * κ (x i) (x j) * w j := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hk.inner_kolmogorovFeature]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm (x j) (x i)]; ring
  have huv : ⟪∑ i, w i • hk.kolmogorovFeature (x i), ∑ j, v j • hk.kolmogorovFeature (z j)⟫_ℝ =
      ∑ i, ∑ j, w i * κ (x i) (z j) * v j := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hk.inner_kolmogorovFeature]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hvv : ⟪∑ i, v i • hk.kolmogorovFeature (z i), ∑ j, v j • hk.kolmogorovFeature (z j)⟫_ℝ =
      ∑ i, ∑ j, v i * κ (z i) (z j) * v j := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hk.inner_kolmogorovFeature]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm (z j) (z i)]; ring
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    huu, huv, hvv, discreteMMDSq_def]

private lemma integral_integral_finiteProbMeasure {N M : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M → X) {w : Fin N → ℝ}
    {v : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) : (∫ y, ∫ u, κ u y
    ∂(MeasureTheory.finiteProbMeasure x w) ∂(MeasureTheory.finiteProbMeasure z v)) = ∑ i, ∑ j, w i
    * κ (x i) (z j) * v j := by
  simp_rw [MeasureTheory.integral_finiteProbMeasure x hw,
    MeasureTheory.integral_finiteProbMeasure z hv, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact agreement between `mmdDist ^ 2` and `discreteMMDSq`** on `finiteProbMeasure`. -/
theorem mmdDist_finiteProbMeasure_sq_eq_discreteMMDSq {N M : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (x : Fin N → X) (z :
    Fin M → X) {w : Fin N → ℝ} {v : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) : mmdDist
    hk (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure z v) ^ 2 =
    discreteMMDSq κ x z w v := by
  rw [mmdDist_def, hk.norm_kernelMeanEmbedding_sub_sq (MeasureTheory.integrable_finiteProbMeasure
    x w _) (MeasureTheory.integrable_finiteProbMeasure z v _), discreteMMDSq_def,
    integral_integral_finiteProbMeasure κ x x hw hw, integral_integral_finiteProbMeasure κ x z hw
    hv, integral_integral_finiteProbMeasure κ z z hv hv]

/-- Exact agreement between `mmdDist` and `discreteMMD` on `finiteProbMeasure`. -/
theorem mmdDist_finiteProbMeasure_eq_discreteMMD {N M : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (x : Fin N → X) (z :
    Fin M → X) {w : Fin N → ℝ} {v : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) : mmdDist
    hk (MeasureTheory.finiteProbMeasure x w) (MeasureTheory.finiteProbMeasure z v) = discreteMMD κ
    x z w v := by
  rw [discreteMMD_def, ← mmdDist_finiteProbMeasure_sq_eq_discreteMMDSq hk x z hw hv,
    mmdDist_def, Real.sqrt_sq (norm_nonneg _)]

/-- **Convexity of `w ↦ discreteMMDSq κ x z w v`** on `Fin N → ℝ`. -/
theorem convexOn_discreteMMDSq {N M : ℕ} {X : Type*} {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (x
    : Fin N → X) (z : Fin M → X) (v : Fin M → ℝ) : ConvexOn ℝ Set.univ (fun w : Fin N → ℝ ↦
    discreteMMDSq κ x z w v) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [discreteMMDSq_eq_norm_sq hk, smul_eq_mul]
  rw [finset_sum_smul_sub_comb (fun i ↦ hk.kolmogorovFeature (x i))
    (fun j ↦ hk.kolmogorovFeature (z j)) w₁ w₂ v hab]
  set u₁ := (∑ i, w₁ i • hk.kolmogorovFeature (x i)) - (∑ j, v j • hk.kolmogorovFeature (z j))
  set u₂ := (∑ i, w₂ i • hk.kolmogorovFeature (x i)) - (∑ j, v j • hk.kolmogorovFeature (z j))
  have hnorm : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hident : (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
      a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by
    linear_combination -(a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) * hab
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (by linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u₁‖ - ‖u₂‖))])

/-- **Convexity of `w ↦ discreteMMD κ x z w v`** on `Fin N → ℝ`. -/
theorem convexOn_discreteMMD {N M : ℕ} {X : Type*} {κ : X → X → ℝ} (hk : Matrix.PosSemidef κ) (x :
    Fin N → X) (z : Fin M → X) (v : Fin M → ℝ) : ConvexOn ℝ Set.univ (fun w : Fin N → ℝ ↦
    discreteMMD κ x z w v) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [discreteMMD_def, discreteMMDSq_eq_norm_sq hk, Real.sqrt_sq (norm_nonneg _),
    smul_eq_mul]
  rw [finset_sum_smul_sub_comb (fun i ↦ hk.kolmogorovFeature (x i))
    (fun j ↦ hk.kolmogorovFeature (z j)) w₁ w₂ v hab]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- Continuity of `w ↦ discreteMMDSq κ x z w v` on `Fin N → ℝ`. -/
theorem continuous_discreteMMDSq {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M
    → X) (v : Fin M → ℝ) : Continuous (fun w : Fin N → ℝ ↦ discreteMMDSq κ x z w v) := by
  simp only [discreteMMDSq_def]; fun_prop

/-- Continuity of `w ↦ discreteMMD κ x z w v` on `Fin N → ℝ`. -/
theorem continuous_discreteMMD {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M →
    X) (v : Fin M → ℝ) : Continuous (fun w : Fin N → ℝ ↦ discreteMMD κ x z w v) :=
  Real.continuous_sqrt.comp (continuous_discreteMMDSq κ x z v)

/-- Rewritten quadratic inequality `wᵀ K_{xx} w - 2 wᵀ K_{xz} v ≤ ε ^ 2 - vᵀ K_{zz} v`. -/
theorem discreteMMDSq_le_sq_iff {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X) (z : Fin M →
    X) (w : Fin N → ℝ) (v : Fin M → ℝ) (ε : ℝ) : discreteMMDSq κ x z w v ≤ ε ^ 2 ↔ (∑ i, ∑ j, w i
    * κ (x i) (x j) * w j - 2 * ∑ i, ∑ j, w i * κ (x i) (z j) * v j) ≤ ε ^ 2 - ∑ i, ∑ j, v i * κ
    (z i) (z j) * v j := by
  rw [discreteMMDSq_def]; constructor <;> intro h <;> linarith

/-- Equivalence between `discreteMMD κ x z w v ≤ ε` and `discreteMMDSq κ x z w v ≤ ε ^ 2`. -/
theorem discreteMMD_le_iff_discreteMMDSq_le {N M : ℕ} {X : Type*} (κ : X → X → ℝ) (x : Fin N → X)
    (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) {ε : ℝ} (hε : 0 ≤ ε) : discreteMMD κ x z w v ≤
    ε ↔ discreteMMDSq κ x z w v ≤ ε ^ 2 := by
  rw [discreteMMD_def, Real.sqrt_le_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hε, h⟩⟩

/-- **Existence and uniqueness of discrete MMD maximum-entropy weights**. -/
theorem existsUnique_discreteMMD_isParticleMaxEntWeights {N M : ℕ} {X : Type*} {κ : X → X → ℝ} (hk
    : Matrix.PosSemidef κ) (x : Fin N → X) (z : Fin M → X) {w_prior : Fin N → ℝ} (hw_prior : ∀ i,
    0 ≤ w_prior i) (v : Fin M → ℝ) (ε : ℝ) (h_feas : ∃ w₀ : Fin N → ℝ, MeasureTheory.IsWeightVec
    w₀ ∧ (∀ i, w_prior i = 0 → w₀ i = 0) ∧ discreteMMD κ x z w₀ v ≤ ε) : ∃! w_opt : Fin N → ℝ,
    IsParticleMaxEntWeights (discreteMMD κ x z) w_prior v ε w_opt :=
  existsUnique_isParticleMaxEntWeights_of_convex_lsc hw_prior h_feas
    (convex_particleFeasibleSet_of_convexOn
      ((convexOn_discreteMMD hk x z v).subset (fun _ _ ↦ trivial)
        (convex_setOf_isWeightVec_supported w_prior)))
    ((continuous_discreteMMD κ x z v).lowerSemicontinuous.lowerSemicontinuousOn _)

/-- Gaussian radial basis function (RBF) kernel `κ(x, y) = \exp(-‖x - y‖^2 / (2 \sigma^2))`. -/
def gaussianRBFKernel {V : Type*} [SeminormedAddCommGroup V] (σ : ℝ) (x y : V) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Pointwise evaluation of `gaussianRBFKernel`. -/
@[simp, grind =]
theorem gaussianRBFKernel_apply {V : Type*} [SeminormedAddCommGroup V] (σ : ℝ) (x y : V) :
    gaussianRBFKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Joint continuity of `gaussianRBFKernel σ` on any seminormed additive commutative group. -/
theorem continuous_gaussianRBFKernel {V : Type*} [SeminormedAddCommGroup V] (σ : ℝ) : Continuous
    (Function.uncurry (gaussianRBFKernel σ : V → V → ℝ)) := by
  change Continuous fun p : V × V ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)); fun_prop

/-- **Positive definiteness of the Gaussian RBF kernel** on any real inner-product space `V`. -/
theorem posSemidef_gaussianRBFKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (σ
    : ℝ) : Matrix.PosSemidef (gaussianRBFKernel σ : V → V → ℝ) := by
  let c : ℝ := (2 * σ ^ 2)⁻¹
  have hc : 0 ≤ c := by positivity
  have hC := TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := V) hc
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
  · simp only [star_trivial, gaussianRBFKernel_apply, norm_sub_rev]
  · have hquad := (TauCeti.posSemidef_iff_finite_sum.mp hC).2 v (fun i ↦ (x i : ℂ))
    have hsum_eq :
        (∑ i, ∑ j, star (x i : ℂ) * Complex.exp (-(c * ‖v i - v j‖ ^ 2 : ℝ)) * (x j : ℂ)) =
          ((∑ i, ∑ j, star (x i) * gaussianRBFKernel σ (v i) (v j) * x j : ℝ) : ℂ) := by
      simp only [gaussianRBFKernel_apply, RCLike.star_def, star_trivial, Complex.conj_ofReal,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hreal : -(c * ‖v i - v j‖ ^ 2) = -‖v i - v j‖ ^ 2 / (2 * σ ^ 2) := by dsimp [c]; ring
      exact congrArg (fun z ↦ (x i : ℂ) * Complex.exp z * (x j : ℂ))
        (by rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, hreal])
    rw [hsum_eq] at hquad
    exact (Complex.le_def.mp hquad).1

end MMDParticle

/-! ### 3.3 $f$-Divergence Metrics -/

section FDivergenceMeasure

variable {X : Type*} [MeasurableSpace X]

private lemma fDivIntegrand_smul_add_smul_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f
    1 = 0) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {a b : ℝ≥0} (hab : a + b = 1) :
    InformationTheory.fDivIntegrand f ((a : ℝ) * t₁ + (b : ℝ) * t₂) ≤ (a : ℝ≥0∞) *
    InformationTheory.fDivIntegrand f t₁ + (b : ℝ≥0∞) * InformationTheory.fDivIntegrand f t₂ := by
  set s := InformationTheory.fDivSubgrad f
  have hs : ∀ t > 0, s * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
    InformationTheory.fDivIntegrand_def, InformationTheory.fDivShifted_eq_iSup_affine hf hf1 hs
    (add_nonneg (mul_nonneg a.coe_nonneg ht₁) (mul_nonneg b.coe_nonneg ht₂)),
    InformationTheory.fDivShifted_eq_iSup_affine hf hf1 hs ht₁,
    InformationTheory.fDivShifted_eq_iSup_affine hf hf1 hs ht₂]
  let term : {r : ℚ // (0 : ℝ) < r} → ℝ → ℝ≥0∞ := fun r t ↦
    ENNReal.ofReal (max 0 (f r - s * ((r : ℝ) - 1) +
      InformationTheory.fDivRightSlope f s r * (t - r)))
  refine iSup_le fun q ↦ ?_
  let slope := InformationTheory.fDivRightSlope f s q
  let base := f q - s * ((q : ℝ) - 1)
  have hmax : max 0 (base + slope * (((a : ℝ) * t₁ + (b : ℝ) * t₂) - q)) ≤
      (a : ℝ) * max 0 (base + slope * (t₁ - q)) + (b : ℝ) * max 0 (base + slope * (t₂ - q)) := by
    rw [show base + slope * (((a : ℝ) * t₁ + (b : ℝ) * t₂) - q) =
        (a : ℝ) * (base + slope * (t₁ - q)) + (b : ℝ) * (base + slope * (t₂ - q)) by
      linear_combination -(base - slope * q) * hab_real]
    exact max_le (add_nonneg (mul_nonneg a.coe_nonneg (le_max_left 0 _))
      (mul_nonneg b.coe_nonneg (le_max_left 0 _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) a.coe_nonneg)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) b.coe_nonneg))
  refine (ENNReal.ofReal_le_ofReal hmax).trans ?_
  dsimp [term, base, slope]
  rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (le_max_left 0 _))
    (mul_nonneg b.coe_nonneg (le_max_left 0 _)), ENNReal.ofReal_mul a.coe_nonneg,
    ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  gcongr <;> exact le_iSup (fun r ↦ term r _) q

/-- **Convexity of Csiszár $f$-divergences on probability measures**: for every generator `f`
convex on `(0, ∞)` with `f 1 = 0`, any probability measures `π₁, π₂`, any `σ`-finite reference
measure `π_star`, and `a + b = 1`,
`fDiv f (a • π₁ + b • π₂) π_star ≤ a * fDiv f π₁ π_star + b * fDiv f π₂ π_star`. -/
theorem fDiv_smul_add_smul_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {π₁ π₂ :
    Measure X} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] (π_star : Measure X)
    [SigmaFinite π_star] {a b : ℝ≥0} (hab : a + b = 1) : InformationTheory.fDiv f (a • π₁ + b •
    π₂) π_star ≤ a * InformationTheory.fDiv f π₁ π_star + b * InformationTheory.fDiv f π₂ π_star
    := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  by_cases h₁_ac : π₁ ≪ π_star; swap
  · rw [InformationTheory.fDiv_of_not_ac f h₁_ac, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha),
      top_add]; exact le_top
  by_cases h₂_ac : π₂ ≪ π_star; swap
  · rw [InformationTheory.fDiv_of_not_ac f h₂_ac, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb),
      add_top]; exact le_top
  have h_ae :
      (fun x ↦ InformationTheory.fDivIntegrand f (((a • π₁ + b • π₂).rnDeriv π_star x).toReal))
        =ᵐ[π_star] fun x ↦ InformationTheory.fDivIntegrand f
        ((a : ℝ) * (π₁.rnDeriv π_star x).toReal + (b : ℝ) * (π₂.rnDeriv π_star x).toReal) := by
    filter_upwards [Measure.rnDeriv_add' (a • π₁) (b • π₂) π_star,
      Measure.rnDeriv_smul_left' π₁ π_star a, Measure.rnDeriv_smul_left' π₂ π_star b,
      Measure.rnDeriv_lt_top π₁ π_star, Measure.rnDeriv_lt_top π₂ π_star]
      with x hadd hsmul₁ hsmul₂ hlt₁ hlt₂
    simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hsmul₁ hsmul₂
    simp only [Measure.coe_nnreal_smul] at hadd hsmul₁ hsmul₂
    rw [hadd, hsmul₁, hsmul₂, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt₁.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt₂.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  rw [InformationTheory.fDiv_of_ac f ((h₁_ac.smul_left a).add_left (h₂_ac.smul_left b)),
    InformationTheory.fDiv_of_ac f h₁_ac, InformationTheory.fDiv_of_ac f h₂_ac,
    lintegral_congr_ae h_ae]
  have hm : ∀ π : Measure X,
      Measurable (fun x ↦ InformationTheory.fDivIntegrand f (π.rnDeriv π_star x).toReal) :=
    fun π ↦ (InformationTheory.measurable_fDivIntegrand hf).comp
      (π.measurable_rnDeriv π_star).ennreal_toReal
  refine (lintegral_mono fun _ ↦ fDivIntegrand_smul_add_smul_le hf hf1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hab).trans_eq ?_
  rw [lintegral_add_left ((hm π₁).const_mul _), lintegral_const_mul _ (hm π₁),
    lintegral_const_mul _ (hm π₂)]

/-- **Convexity of every $f$-divergence constraint set** (resolving Section 2.1 line 110). -/
theorem convex_fDiv_synthesisConstraintSet {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1
    = 0) (π_star : Measure X) [SigmaFinite π_star] (ε : ℝ≥0∞) : Convex ℝ≥0 (synthesisConstraintSet
    (InformationTheory.fDiv f) π_star ε) :=
  convex_synthesisConstraintSet_of_convex fun {_ _} _ _ {_ _} hab ↦
    fDiv_smul_add_smul_le hf hf1 π_star hab

/-- **Refutation of non-convexity of $f$-divergence constraint sets**: no `σ`-finite target
measure `π_star` and tolerance `ε` yield a non-convex sublevel set for a convex generator. -/
theorem not_exists_nonconvex_fDiv_constraint {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f
    1 = 0) : ¬ ∃ (π_star : Measure X) (_ : SigmaFinite π_star) (ε : ℝ≥0∞), ¬ Convex ℝ≥0
    (synthesisConstraintSet (InformationTheory.fDiv f) π_star ε) :=
  fun ⟨π_star, _, ε, hnot⟩ ↦ hnot (convex_fDiv_synthesisConstraintSet hf hf1 π_star ε)

/-- **Uniqueness of measure-level $f$-divergence maximum-entropy synthesis**. -/
theorem unique_fDiv_isMaxEntPosterior {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {π_prior π_star π₁ π₂ : Measure X} {ε : ℝ≥0∞} [IsFiniteMeasure π_prior] [SigmaFinite π_star]
    (h₁ : IsMaxEntPosterior (InformationTheory.fDiv f) π_prior π_star ε π₁) (h₂ :
    IsMaxEntPosterior (InformationTheory.fDiv f) π_prior π_star ε π₂) (h_fin :
    InformationTheory.klDiv π₁ π_prior ≠ ⊤) : π₁ = π₂ :=
  unique_isMaxEntPosterior (convex_fDiv_synthesisConstraintSet hf hf1 π_star ε) h₁ h₂ h_fin

end FDivergenceMeasure

section FDivergenceInstances

/-- Standard Kullback–Leibler generator `f(t) = t \log t`. -/
def klGenerator (t : ℝ) : ℝ := t * Real.log t

/-- Pointwise evaluation of `klGenerator`. -/
@[simp, grind =]
theorem klGenerator_apply (t : ℝ) : klGenerator t = t * Real.log t := rfl

/-- Normalization `klGenerator 1 = 0`. -/
theorem klGenerator_one : klGenerator 1 = 0 := by simp [klGenerator_apply]

/-- Convexity of `klGenerator` on `[0, ∞)`. -/
theorem convexOn_Ici_klGenerator : ConvexOn ℝ (Set.Ici 0) klGenerator := Real.convexOn_mul_log

/-- Convexity of `klGenerator` on `(0, ∞)`. -/
theorem convexOn_klGenerator : ConvexOn ℝ (Set.Ioi 0) klGenerator :=
  convexOn_Ici_klGenerator.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)

/-- Bridge between `InformationTheory.fDiv klGenerator` and `InformationTheory.klDiv`. -/
theorem fDiv_klGenerator {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure
    μ] [IsProbabilityMeasure ν] : InformationTheory.fDiv klGenerator μ ν = InformationTheory.klDiv
    μ ν :=
  InformationTheory.fDiv_mul_log μ ν

/-- Reverse Kullback–Leibler generator `f(t) = -\log t`. -/
def reverseKLGenerator (t : ℝ) : ℝ := -Real.log t

/-- Pointwise evaluation of `reverseKLGenerator`. -/
@[simp, grind =]
theorem reverseKLGenerator_apply (t : ℝ) : reverseKLGenerator t = -Real.log t := rfl

/-- Normalization `reverseKLGenerator 1 = 0`. -/
theorem reverseKLGenerator_one : reverseKLGenerator 1 = 0 := by simp [reverseKLGenerator_apply]

/-- Convexity of `reverseKLGenerator` on `(0, ∞)`. -/
theorem convexOn_reverseKLGenerator : ConvexOn ℝ (Set.Ioi 0) reverseKLGenerator :=
  strictConcaveOn_log_Ioi.concaveOn.neg

/-- Pearson `\chi^2`-divergence generator `f(t) = (t - 1)^2`. -/
def chiSqGenerator (t : ℝ) : ℝ := (t - 1) ^ 2

/-- Pointwise evaluation of `chiSqGenerator`. -/
@[simp, grind =]
theorem chiSqGenerator_apply (t : ℝ) : chiSqGenerator t = (t - 1) ^ 2 := rfl

/-- Normalization `chiSqGenerator 1 = 0`. -/
theorem chiSqGenerator_one : chiSqGenerator 1 = 0 := by simp [chiSqGenerator_apply]

/-- Convexity of `chiSqGenerator` on `[0, ∞)`. -/
theorem convexOn_Ici_chiSqGenerator : ConvexOn ℝ (Set.Ici 0) chiSqGenerator := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) ha hb hab
  simp only [chiSqGenerator_apply, smul_eq_mul] at h ⊢
  rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linear_combination -hab] at h

/-- Convexity of `chiSqGenerator` on `(0, ∞)`. -/
theorem convexOn_chiSqGenerator : ConvexOn ℝ (Set.Ioi 0) chiSqGenerator :=
  convexOn_Ici_chiSqGenerator.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)

/-- Bridge between `InformationTheory.fDiv chiSqGenerator` and `InformationTheory.chiSqDiv`. -/
theorem fDiv_chiSqGenerator {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : InformationTheory.fDiv chiSqGenerator μ ν
    = InformationTheory.chiSqDiv μ ν :=
  InformationTheory.fDiv_sub_one_sq μ ν

/-- Jensen–Shannon divergence generator `f(t) = \frac{1}{2}(t \log t - (t + 1)\log((t + 1)/2))`. -/
def jensenShannonGenerator (t : ℝ) : ℝ :=
  2⁻¹ * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))

/-- Pointwise evaluation of `jensenShannonGenerator`. -/
@[simp, grind =]
theorem jensenShannonGenerator_apply (t : ℝ) : jensenShannonGenerator t = 2⁻¹ * (t * Real.log t -
    (t + 1) * Real.log ((t + 1) / 2)) := rfl

/-- Normalization `jensenShannonGenerator 1 = 0`. -/
theorem jensenShannonGenerator_one : jensenShannonGenerator 1 = 0 := by
  simp [jensenShannonGenerator_apply]

/-- Strict convexity of `jensenShannonGenerator` on `[0, ∞)`. -/
theorem strictConvexOn_Ici_jensenShannonGenerator : StrictConvexOn ℝ (Set.Ici 0)
    jensenShannonGenerator := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log t - (t + 1) * Real.log ((t + 1) / 2)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    Real.continuous_mul_log.continuousOn.sub ((continuousOn_id.add continuousOn_const).mul
      (Real.continuousOn_log.comp ((continuousOn_id.add continuousOn_const).div_const 2)
        fun t ht ↦ ne_of_gt (by have : 0 ≤ t := ht; linarith)))
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv g t = Real.log (2 - 2 / (t + 1)) := by
    intro t ht; rw [interior_Ici, Set.mem_Ioi] at ht
    have ht0 : t ≠ 0 := ht.ne'
    have ht1 : t + 1 ≠ 0 := by linarith
    have ht1_half : (t + 1) / 2 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
      have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      rwa [show ((id : ℝ → ℝ) * Real.log) = fun x : ℝ ↦ x * Real.log x from rfl,
        id_eq, one_mul, mul_inv_cancel₀ ht0] at h
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.log ((x + 1) / 2))
        (Real.log ((t + 1) / 2) + 1) t := by
      have hmul := ((hasDerivAt_id t).add_const (1 : ℝ)).mul (HasDerivAt.comp t
        (Real.hasDerivAt_log ht1_half) (by simpa only [id_eq, zero_add] using
          ((hasDerivAt_id t).add_const (1 : ℝ)).div_const 2))
      rwa [show ((fun x : ℝ ↦ id x + 1) * (Real.log ∘ fun x : ℝ ↦ (x + 1) / 2)) =
        fun x : ℝ ↦ (x + 1) * Real.log ((x + 1) / 2) from rfl, Function.comp_apply, id_eq,
        show 1 * Real.log ((t + 1) / 2) + (t + 1) * (((t + 1) / 2)⁻¹ * (1 / 2)) =
          Real.log ((t + 1) / 2) + 1 by field_simp [ht1]] at hmul
    rw [show g = (fun x ↦ x * Real.log x) - (fun x ↦ (x + 1) * Real.log ((x + 1) / 2)) from rfl,
      (hd1.sub hd2).deriv]
    have hlog_eq : Real.log t - Real.log ((t + 1) / 2) = Real.log (2 - 2 / (t + 1)) := by
      rw [← Real.log_div ht0 ht1_half]; congr 1; field_simp [ht1]; linarith
    linarith
  have hmono : StrictMonoOn (deriv g) (interior (Set.Ici (0 : ℝ))) := by
    intro x hx y hy hxy; rw [hderiv x hx, hderiv y hy]; rw [interior_Ici, Set.mem_Ioi] at hx hy
    have hx1 : 0 < x + 1 := by linarith
    have hpos : 0 < 2 - 2 / (x + 1) := by
      rw [show 2 - 2 / (x + 1) = 2 * x / (x + 1) by field_simp [hx1.ne']; ring]; positivity
    exact Real.log_lt_log hpos (by
      linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hx1
        (by linarith : x + 1 < y + 1)])
  have hg_sc := StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hg_cont hmono
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [jensenShannonGenerator_apply, smul_eq_mul]
  have h := hg_sc.2 hx hy hne ha hb hab; simp only [smul_eq_mul] at h; linarith

/-- Convexity of `jensenShannonGenerator` on `[0, ∞)`. -/
theorem convexOn_Ici_jensenShannonGenerator : ConvexOn ℝ (Set.Ici 0) jensenShannonGenerator :=
  strictConvexOn_Ici_jensenShannonGenerator.convexOn

/-- Convexity of `jensenShannonGenerator` on `(0, ∞)`. -/
theorem convexOn_jensenShannonGenerator : ConvexOn ℝ (Set.Ioi 0) jensenShannonGenerator :=
  convexOn_Ici_jensenShannonGenerator.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)

/-- Convexity of `synthesisConstraintSet InformationTheory.jensenShannonDiv π_star ε`. -/
theorem convex_jensenShannonDiv_synthesisConstraintSet {X : Type*} [MeasurableSpace X] (π_star :
    Measure X) [IsProbabilityMeasure π_star] (ε : ℝ≥0∞) : Convex ℝ≥0 (synthesisConstraintSet
    InformationTheory.jensenShannonDiv π_star ε) := by
  refine convex_synthesisConstraintSet_of_convex fun {π₁ π₂} _ _ {a b} hab ↦ ?_
  have hstar : a • π_star + b • π_star = π_star := by rw [← add_smul, hab, one_smul]
  simpa only [hstar] using
    InformationTheory.jensenShannonDiv_smul_add_smul_le_add (μ₁ := π₁) (μ₂ := π₂)
      (ν₁ := π_star) (ν₂ := π_star) hab

end FDivergenceInstances

section FDivergenceParticle

/-- Discrete shared-support $f$-divergence `D_f(w ‖ v) = ∑ j, v j * f (w j / v j)`. -/
def discreteFDiv {N : ℕ} (f : ℝ → ℝ) (w v : Fin N → ℝ) : ℝ :=
  ∑ j, v j * f (w j / v j)

/-- Definitional equation for `discreteFDiv`. -/
theorem discreteFDiv_def {N : ℕ} (f : ℝ → ℝ) (w v : Fin N → ℝ) : discreteFDiv f w v = ∑ j, v j * f
    (w j / v j) := rfl

private lemma discreteFDiv_comb_le {N : ℕ} {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {v : Fin
    N → ℝ} (hv : ∀ j, 0 < v j) {w₁ w₂ : Fin N → ℝ} (hw₁ : ∀ j, w₁ j / v j ∈ s) (hw₂ : ∀ j, w₂ j /
    v j ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : discreteFDiv f (a • w₁ + b •
    w₂) v ≤ a * discreteFDiv f w₁ v + b * discreteFDiv f w₂ v := by
  simp only [discreteFDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiv : (a • w₁ + b • w₂) j / v j = a * (w₁ j / v j) + b * (w₂ j / v j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hf_le := hf.2 (hw₁ j) (hw₂ j) ha hb hab
  simp only [smul_eq_mul, ← hdiv] at hf_le
  exact (mul_le_mul_of_nonneg_left hf_le (hv j).le).trans_eq (by ring)

/-- **Convexity of `w ↦ discreteFDiv f w v`** on `{w | ∀ j, 0 ≤ w j}`. -/
theorem convexOn_discreteFDiv {N : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {v : Fin N → ℝ}
    (hv : ∀ j, 0 < v j) : ConvexOn ℝ {w : Fin N → ℝ | ∀ j, 0 ≤ w j} (fun w ↦ discreteFDiv f w v)
    :=
  ⟨fun _ hw₁ _ hw₂ _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hw₁ j)) (mul_nonneg hb (hw₂ j)),
    fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ discreteFDiv_comb_le hf hv
      (fun j ↦ Set.mem_Ici.2 (div_nonneg (hw₁ j) (hv j).le))
      (fun j ↦ Set.mem_Ici.2 (div_nonneg (hw₂ j) (hv j).le)) ha hb hab⟩

/-- Convexity of `w ↦ discreteFDiv f w v` on `{w | ∀ j, 0 < w j}` for `ConvexOn ℝ (Set.Ioi 0) f`. -/
theorem convexOn_discreteFDiv_of_pos {N : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {v : Fin
    N → ℝ} (hv : ∀ j, 0 < v j) : ConvexOn ℝ {w : Fin N → ℝ | ∀ j, 0 < w j} (fun w ↦ discreteFDiv f
    w v) := by
  refine ⟨fun w₁ hw₁ w₂ hw₂ a b ha hb hab j ↦ ?_,
    fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ discreteFDiv_comb_le hf hv
      (fun j ↦ Set.mem_Ioi.2 (div_pos (hw₁ j) (hv j)))
      (fun j ↦ Set.mem_Ioi.2 (div_pos (hw₂ j) (hv j))) ha hb hab⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hw₂ j
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hw₁ j)) (mul_nonneg hb (hw₂ j).le)

/-- Lower semicontinuity of `w ↦ discreteFDiv f w v` on `{w | ∀ j, 0 ≤ w j}`. -/
theorem lowerSemicontinuousOn_discreteFDiv {N : ℕ} {f : ℝ → ℝ} (hf_lsc : LowerSemicontinuousOn f
    (Set.Ici 0)) {v : Fin N → ℝ} (hv : ∀ j, 0 < v j) : LowerSemicontinuousOn (fun w : Fin N → ℝ ↦
    discreteFDiv f w v) {w : Fin N → ℝ | ∀ j, 0 ≤ w j} := by
  simp only [discreteFDiv_def]
  refine lowerSemicontinuousOn_sum fun j _ ↦ ?_
  have hmaps : Set.MapsTo (fun w : Fin N → ℝ ↦ w j / v j)
      {w : Fin N → ℝ | ∀ k, 0 ≤ w k} (Set.Ici 0) := fun w hw ↦ div_nonneg (hw j) (hv j).le
  have hcont : ContinuousOn (fun w : Fin N → ℝ ↦ w j / v j) {w : Fin N → ℝ | ∀ k, 0 ≤ w k} :=
    ((continuous_apply j : Continuous fun w : Fin N → ℝ ↦ w j).div_const (v j)).continuousOn
  exact Continuous.comp_lowerSemicontinuousOn (continuous_const.mul continuous_id)
    (hf_lsc.comp hcont hmaps) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (hv j).le)

/-- **Existence and uniqueness of discrete $f$-divergence maximum-entropy weights**. -/
theorem existsUnique_discreteFDiv_isParticleMaxEntWeights {N : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ
    (Set.Ici 0) f) (hf_lsc : LowerSemicontinuousOn f (Set.Ici 0)) {w_prior : Fin N → ℝ} (hw_prior
    : ∀ i, 0 ≤ w_prior i) {v : Fin N → ℝ} (hv : ∀ j, 0 < v j) (ε : ℝ) (h_feas : ∃ w₀ : Fin N → ℝ,
    MeasureTheory.IsWeightVec w₀ ∧ (∀ i, w_prior i = 0 → w₀ i = 0) ∧ discreteFDiv f w₀ v ≤ ε) : ∃!
    w_opt : Fin N → ℝ, IsParticleMaxEntWeights (discreteFDiv f) w_prior v ε w_opt := by
  have hsub : {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0} ⊆
      {w : Fin N → ℝ | ∀ j, 0 ≤ w j} := fun w hw j ↦ hw.1.nonneg j
  exact existsUnique_isParticleMaxEntWeights_of_convex_lsc hw_prior h_feas
    (convex_particleFeasibleSet_of_convexOn
      ((convexOn_discreteFDiv hf hv).subset hsub (convex_setOf_isWeightVec_supported w_prior)))
    ((lowerSemicontinuousOn_discreteFDiv hf_lsc hv).mono hsub)

/-- **Exact bridge between measure-level `InformationTheory.fDiv f` and `discreteFDiv f w v`**. -/
theorem fDiv_finiteProbMeasure_id_eq_discreteFDiv {N : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0)
    f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {w v : Fin N → ℝ} (hw :
    MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) (hv_pos : ∀ j, 0 < v j) :
    InformationTheory.fDiv f (MeasureTheory.finiteProbMeasure id w)
    (MeasureTheory.finiteProbMeasure id v) = ENNReal.ofReal (discreteFDiv f w v) := by
  let μ := MeasureTheory.finiteProbMeasure id w; let ν := MeasureTheory.finiteProbMeasure id v
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hw
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hv
  have hsing : ∀ (u : Fin N → ℝ) (j : Fin N),
      MeasureTheory.finiteProbMeasure id u {j} = ENNReal.ofReal (u j) := fun u j ↦ by
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h_ac : μ ≪ ν :=
    finiteProbMeasure_absolutelyContinuous id hv.nonneg (fun j hj ↦ absurd hj (hv_pos j).ne')
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have ha0 : a * (0 - 1) ≤ f 0 := le_of_tendsto_of_tendsto
    (((by fun_prop : Continuous fun t : ℝ ↦ a * (t - 1)).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds) hcont0 (eventually_nhdsWithin_of_forall fun t ht ↦ ha t ht)
  have hshift_nonneg : ∀ t ≥ 0, 0 ≤ f t - a * (t - 1) := fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ by subst h; linarith) (fun h ↦ by linarith [ha t h])
  have hshift_eq : ∀ t ≥ 0,
      InformationTheory.fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) := by
    intro t ht; rcases ht.eq_or_lt with rfl | ht_pos
    · exact tendsto_nhds_unique
        (((InformationTheory.continuousOn_fDivShifted hf hf1 ha 0 (Set.mem_Ici.2 le_rfl)).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).congr'
          (eventually_nhdsWithin_of_forall fun s hs ↦ InformationTheory.fDivShifted_of_pos f a hs))
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hcont0.sub (((by fun_prop : Continuous fun s : ℝ ↦ a * (s - 1)).continuousAt
            (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)))
    · exact InformationTheory.fDivShifted_of_pos f a ht_pos
  have hsum_cancel : (∑ j, v j * (f (w j / v j) - a * (w j / v j - 1))) = discreteFDiv f w v := by
    rw [discreteFDiv_def, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin N, v j * (f (w j / v j) - a * (w j / v j - 1)) - v j * f (w j / v j) =
        -a * (w j - v j) := fun j ↦ by have hvj := (hv_pos j).ne'; field_simp [hvj]; ring
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.sum_eq_one, hv.sum_eq_one,
      sub_self, mul_zero]
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha h_ac,
    MeasureTheory.lintegral_finiteProbMeasure, ← hsum_cancel, ENNReal.ofReal_sum_of_nonneg
    fun j _ ↦ mul_nonneg (hv.nonneg j) (hshift_nonneg _ (div_nonneg (hw.nonneg j) (hv.nonneg j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwith := congrArg (fun m : Measure (Fin N) ↦ m {j}) (Measure.withDensity_rnDeriv_eq μ ν h_ac)
  simp only [withDensity_apply _ (measurableSet_singleton j), lintegral_singleton] at hwith
  have hmul_eq : (μ.rnDeriv ν j).toReal * v j = w j := by
    have hto := congrArg ENNReal.toReal hwith
    rwa [ENNReal.toReal_mul, hsing w j, hsing v j, ENNReal.toReal_ofReal (hw.nonneg j),
      ENNReal.toReal_ofReal (hv.nonneg j)] at hto
  rw [id_eq, eq_div_of_mul_eq (hv_pos j).ne' hmul_eq, hshift_eq (w j / v j) (div_nonneg (hw.nonneg
    j) (hv.nonneg j)), ← ENNReal.ofReal_mul (hv.nonneg j)]

end FDivergenceParticle

/-! ### 3.4 Moment and Feature Constraints -/

section Moments

/-- Measure-level moment discrepancy `‖∫ x, φ x ∂π - ∫ x, φ x ∂π_star‖`. -/
def momentDiscrepancy {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : X → E) (π π_star : Measure X) : ℝ :=
  ‖∫ x, φ x ∂π - ∫ x, φ x ∂π_star‖

/-- Definitional equation for `momentDiscrepancy`. -/
theorem momentDiscrepancy_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : X → E) (π π_star : Measure X) : momentDiscrepancy φ π π_star = ‖∫ x, φ
    x ∂π - ∫ x, φ x ∂π_star‖ := rfl

/-- Extended-nonnegative moment discrepancy `ENNReal.ofReal (momentDiscrepancy φ π π_star)`. -/
def momentEDist {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : X
    → E) (π π_star : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal (momentDiscrepancy φ π π_star)

/-- Definitional equation for `momentEDist`. -/
theorem momentEDist_def {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : X → E) (π π_star : Measure X) : momentEDist φ π π_star = ENNReal.ofReal
    (momentDiscrepancy φ π π_star) := rfl

/-- Convexity of `momentDiscrepancy φ · π_star` on probability measures for integrable `φ`. -/
theorem momentDiscrepancy_smul_add_smul_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup
    E] [NormedSpace ℝ E] (φ : X → E) {π₁ π₂ : Measure X} (π_star : Measure X)
    (h₁ : Integrable φ π₁) (h₂ : Integrable φ π₂) {a b : ℝ≥0} (hab : a + b = 1) :
    momentDiscrepancy φ (a • π₁ + b • π₂) π_star ≤ a * momentDiscrepancy φ π₁ π_star + b *
    momentDiscrepancy φ π₂ π_star := by
  refine norm_comb_sub_le hab ?_
  change ∫ x, φ x ∂((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) = _
  rw [integral_add_measure (h₁.smul_measure ENNReal.coe_ne_top)
    (h₂.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure]
  simp

/-- Convexity of `synthesisConstraintSet (momentEDist φ) π_star ε` under integrability of `φ`. -/
theorem convex_moment_synthesisConstraintSet_of_integrable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : X → E) (hint : ∀ π : Measure X,
    IsProbabilityMeasure π → Integrable φ π) (π_star : Measure X) (ε : ℝ≥0∞) : Convex ℝ≥0
    (synthesisConstraintSet (momentEDist φ) π_star ε) :=
  convex_synthesisConstraintSet_ofReal (momentDiscrepancy φ) (fun _ _ ↦ norm_nonneg _) π_star
    (fun _ _ h₁ h₂ _ _ hab ↦
      momentDiscrepancy_smul_add_smul_le φ π_star (hint _ h₁) (hint _ h₂) hab) ε

/-- Convexity of `synthesisConstraintSet (momentEDist φ) π_star ε` for bounded measurable `φ`. -/
theorem convex_moment_synthesisConstraintSet_of_bounded {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {φ : X → E} (hφ : Measurable φ) {C : ℝ} (hbdd : ∀ x, ‖φ x‖ ≤ C) (π_star :
    Measure X) (ε : ℝ≥0∞) : Convex ℝ≥0 (synthesisConstraintSet (momentEDist φ) π_star ε) :=
  convex_moment_synthesisConstraintSet_of_integrable φ
    (fun _ _ ↦ Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hbdd)) π_star ε

/-- Convexity of `synthesisConstraintSet (momentEDist φ) π_star ε` for continuous `φ` on
compact `X`. -/
theorem convex_moment_synthesisConstraintSet_of_compact {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : X → E} (hφ : Continuous φ) (π_star : Measure X) (ε : ℝ≥0∞) : Convex
    ℝ≥0 (synthesisConstraintSet (momentEDist φ) π_star ε) :=
  convex_moment_synthesisConstraintSet_of_integrable φ
    (fun π _ ↦ ContinuousMap.integrable ⟨φ, hφ⟩ π) π_star ε

/-- Uniqueness of measure-level moment-constrained maximum-entropy synthesis. -/
theorem unique_moment_isMaxEntPosterior_of_integrable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : X → E) (hint : ∀ π : Measure X,
    IsProbabilityMeasure π → Integrable φ π) {π_prior π_star π₁ π₂ : Measure X} {ε : ℝ≥0∞}
    [IsFiniteMeasure π_prior] (h₁ : IsMaxEntPosterior (momentEDist φ) π_prior π_star ε π₁) (h₂ :
    IsMaxEntPosterior (momentEDist φ) π_prior π_star ε π₂) (h_fin : InformationTheory.klDiv π₁
    π_prior ≠ ⊤) : π₁ = π₂ :=
  unique_isMaxEntPosterior
    (convex_moment_synthesisConstraintSet_of_integrable φ hint π_star ε) h₁ h₂ h_fin

/-- Discrete particle moment discrepancy `‖∑ i, w i • φ (x i) - ∑ j, v j • φ (z j)‖`. -/
def discreteMomentDiscrepancy {N M : ℕ} {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ
    : X → E) (x : Fin N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) : ℝ :=
  ‖(∑ i, w i • φ (x i)) - (∑ j, v j • φ (z j))‖

/-- Definitional equation for `discreteMomentDiscrepancy`. -/
theorem discreteMomentDiscrepancy_def {N M : ℕ} {X E : Type*} [NormedAddCommGroup E] [NormedSpace
    ℝ E] (φ : X → E) (x : Fin N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) :
    discreteMomentDiscrepancy φ x z w v = ‖(∑ i, w i • φ (x i)) - (∑ j, v j • φ (z j))‖ := rfl

/-- **Exact agreement between `momentDiscrepancy` and `discreteMomentDiscrepancy`**. -/
theorem momentDiscrepancy_finiteProbMeasure_eq {N M : ℕ} {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : X
    → E) (x : Fin N → X) (z : Fin M → X) {w : Fin N → ℝ} {v : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) (hv :
    ∀ j, 0 ≤ v j) : momentDiscrepancy φ (MeasureTheory.finiteProbMeasure x w)
    (MeasureTheory.finiteProbMeasure z v) = discreteMomentDiscrepancy φ x z w v := by
  rw [momentDiscrepancy_def, discreteMomentDiscrepancy_def,
    MeasureTheory.integral_finiteProbMeasure x hw φ,
    MeasureTheory.integral_finiteProbMeasure z hv φ]

/-- **Convexity of `w ↦ discreteMomentDiscrepancy φ x z w v`** on `Fin N → ℝ`. -/
theorem convexOn_discreteMomentDiscrepancy {N M : ℕ} {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : X → E) (x : Fin N → X) (z : Fin M → X) (v : Fin M → ℝ) : ConvexOn ℝ
    Set.univ (fun w : Fin N → ℝ ↦ discreteMomentDiscrepancy φ x z w v) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [discreteMomentDiscrepancy_def, smul_eq_mul]
  rw [finset_sum_smul_sub_comb (fun i ↦ φ (x i)) (fun j ↦ φ (z j)) w₁ w₂ v hab]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul a, norm_smul b, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- Continuity of `w ↦ discreteMomentDiscrepancy φ x z w v` on `Fin N → ℝ`. -/
theorem continuous_discreteMomentDiscrepancy {N M : ℕ} {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : X → E) (x : Fin N → X) (z : Fin M → X) (v : Fin M → ℝ) : Continuous
    (fun w : Fin N → ℝ ↦ discreteMomentDiscrepancy φ x z w v) := by
  simp only [discreteMomentDiscrepancy_def]; fun_prop

/-- **Existence and uniqueness of discrete moment-constrained maximum-entropy weights**. -/
theorem existsUnique_discreteMoment_isParticleMaxEntWeights {N M : ℕ} {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : X → E) (x : Fin N → X) (z : Fin M → X) {w_prior
    : Fin N → ℝ} (hw_prior : ∀ i, 0 ≤ w_prior i) (v : Fin M → ℝ) (ε : ℝ) (h_feas : ∃ w₀ : Fin N →
    ℝ, MeasureTheory.IsWeightVec w₀ ∧ (∀ i, w_prior i = 0 → w₀ i = 0) ∧ discreteMomentDiscrepancy
    φ x z w₀ v ≤ ε) : ∃! w_opt : Fin N → ℝ, IsParticleMaxEntWeights (discreteMomentDiscrepancy φ x
    z) w_prior v ε w_opt :=
  existsUnique_isParticleMaxEntWeights_of_convex_lsc hw_prior h_feas
    (convex_particleFeasibleSet_of_convexOn
      ((convexOn_discreteMomentDiscrepancy φ x z v).subset (fun _ _ ↦ trivial)
        (convex_setOf_isWeightVec_supported w_prior)))
    ((continuous_discreteMomentDiscrepancy φ x z v).lowerSemicontinuous.lowerSemicontinuousOn _)

/-- **Linear-programming reformulation of the `\ell_\infty` norm constraint**. -/
theorem norm_pi_le_iff_bounds {d : ℕ} (u : Fin d → ℝ) {ε : ℝ} (hε : 0 ≤ ε) : ‖u‖ ≤ ε ↔ ∀ r : Fin
    d, -ε ≤ u r ∧ u r ≤ ε := by
  rw [pi_norm_le_iff_of_nonneg hε]
  exact forall_congr' fun r ↦ by rw [Real.norm_eq_abs, abs_le]

/-- **LP reformulation of `\ell_\infty` discrete moment constraints**. -/
theorem discreteMomentDiscrepancy_pi_le_iff {N M d : ℕ} {X : Type*} (φ : X → (Fin d → ℝ)) (x : Fin
    N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    discreteMomentDiscrepancy φ x z w v ≤ ε ↔ ∀ r : Fin d, -ε ≤ (∑ i, w i * φ (x i) r - ∑ j, v j *
    φ (z j) r) ∧ (∑ i, w i * φ (x i) r - ∑ j, v j * φ (z j) r) ≤ ε := by
  rw [discreteMomentDiscrepancy_def, norm_pi_le_iff_bounds _ hε]
  exact forall_congr' fun r ↦ by simp [Finset.sum_apply, smul_eq_mul]

/-- **Linear-programming reformulation of the `\ell_1` norm constraint**. -/
theorem sum_abs_le_iff_exists_bounds {d : ℕ} (u : Fin d → ℝ) (ε : ℝ) : (∑ r : Fin d, |u r| ≤ ε) ↔
    ∃ t : Fin d → ℝ, (∀ r : Fin d, -t r ≤ u r ∧ u r ≤ t r) ∧ ∑ r : Fin d, t r ≤ ε := by
  refine ⟨fun h ↦ ⟨fun r ↦ |u r|, fun r ↦ ⟨neg_abs_le (u r), le_abs_self (u r)⟩, h⟩, ?_⟩
  rintro ⟨t, ht, hsum⟩
  exact (Finset.sum_le_sum fun r _ ↦ abs_le.mpr (ht r)).trans hsum

/-- **LP reformulation of `\ell_1` discrete moment constraints**. -/
theorem discreteMomentL1_le_iff_exists_bounds {N M d : ℕ} {X : Type*} (φ : X → (Fin d → ℝ)) (x :
    Fin N → X) (z : Fin M → X) (w : Fin N → ℝ) (v : Fin M → ℝ) (ε : ℝ) : (∑ r : Fin d, |(∑ i, w i
    * φ (x i) r - ∑ j, v j * φ (z j) r)| ≤ ε) ↔ ∃ t : Fin d → ℝ, (∀ r : Fin d, -t r ≤ (∑ i, w i *
    φ (x i) r - ∑ j, v j * φ (z j) r) ∧ (∑ i, w i * φ (x i) r - ∑ j, v j * φ (z j) r) ≤ t r) ∧ ∑ r
    : Fin d, t r ≤ ε :=
  sum_abs_le_iff_exists_bounds (fun r ↦ ∑ i, w i * φ (x i) r - ∑ j, v j * φ (z j) r) ε

end Moments

/-! ### 3.5 Hybrid Metrics -/

section Hybrid

variable {Q : ℕ} {X : Type*} [MeasurableSpace X]

/-- Simultaneous multi-constraint set `⋂ q, synthesisConstraintSet (Ds q) π_star (εs q)`. -/
def hybridMultiConstraintSet (Ds : Fin Q → Measure X → Measure X → ℝ≥0∞) (π_star : Measure X) (εs
    : Fin Q → ℝ≥0∞) : Set (Measure X) :=
  ⋂ q, synthesisConstraintSet (Ds q) π_star (εs q)

/-- Membership characterization for `hybridMultiConstraintSet`. -/
@[simp, grind =]
theorem mem_hybridMultiConstraintSet_iff (Ds : Fin Q → Measure X → Measure X → ℝ≥0∞) (π_star :
    Measure X) (εs : Fin Q → ℝ≥0∞) (π : Measure X) : π ∈ hybridMultiConstraintSet Ds π_star εs ↔ ∀
    q : Fin Q, π ∈ synthesisConstraintSet (Ds q) π_star (εs q) := Set.mem_iInter

/-- Explicit probability-measure and per-metric bound characterization when `[NeZero Q]`. -/
theorem mem_hybridMultiConstraintSet_iff_of_ne_zero [NeZero Q] (Ds : Fin Q → Measure X → Measure X
    → ℝ≥0∞) (π_star : Measure X) (εs : Fin Q → ℝ≥0∞) (π : Measure X) : π ∈
    hybridMultiConstraintSet Ds π_star εs ↔ IsProbabilityMeasure π ∧ ∀ q : Fin Q, Ds q π π_star ≤
    εs q := by
  rw [mem_hybridMultiConstraintSet_iff]
  exact ⟨fun h ↦ ⟨(h ⟨0, Nat.pos_of_ne_zero (NeZero.ne Q)⟩).1, fun q ↦ (h q).2⟩,
    fun ⟨hprob, hD⟩ q ↦ ⟨hprob, hD q⟩⟩

/-- Nonnegative weighted combination `∑ q, (α q : ℝ≥0∞) * Ds q π π_star`. -/
def hybridWeightedDiscrepancy (α : Fin Q → ℝ≥0) (Ds : Fin Q → Measure X → Measure X → ℝ≥0∞) (π
    π_star : Measure X) : ℝ≥0∞ :=
  ∑ q, (α q : ℝ≥0∞) * Ds q π π_star

/-- Definitional equation for `hybridWeightedDiscrepancy`. -/
theorem hybridWeightedDiscrepancy_def (α : Fin Q → ℝ≥0) (Ds : Fin Q → Measure X → Measure X →
    ℝ≥0∞) (π π_star : Measure X) : hybridWeightedDiscrepancy α Ds π π_star = ∑ q, (α q : ℝ≥0∞) *
    Ds q π π_star := rfl

/-- Convexity of `hybridMultiConstraintSet` whenever each individual constraint set is convex. -/
theorem convex_hybridMultiConstraintSet
    {Ds : Fin Q → Measure X → Measure X → ℝ≥0∞} {π_star : Measure X} {εs : Fin Q → ℝ≥0∞}
    (hDs : ∀ q : Fin Q, Convex ℝ≥0 (synthesisConstraintSet (Ds q) π_star (εs q))) :
    Convex ℝ≥0 (hybridMultiConstraintSet Ds π_star εs) := convex_iInter hDs

/-- Convexity of `hybridMultiConstraintSet` from convexity of each component functional. -/
theorem convex_hybridMultiConstraintSet_of_convex {Ds : Fin Q → Measure X → Measure X → ℝ≥0∞}
    {π_star : Measure X} {εs : Fin Q → ℝ≥0∞} (hDs : ∀ (q : Fin Q) {π₁ π₂ : Measure X},
    IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ → ∀ {a b : ℝ≥0}, a + b = 1 → Ds q (a • π₁ +
    b • π₂) π_star ≤ a * Ds q π₁ π_star + b * Ds q π₂ π_star) : Convex ℝ≥0
    (hybridMultiConstraintSet Ds π_star εs) :=
  convex_hybridMultiConstraintSet fun q ↦
    convex_synthesisConstraintSet_of_convex fun {_ _} h₁ h₂ {_ _} hab ↦ hDs q h₁ h₂ hab

/-- Uniqueness of measure-level maximum-entropy synthesis under `hybridMultiConstraintSet`. -/
theorem unique_hybridMulti_isMaxEntPosterior [NeZero Q] {Ds : Fin Q → Measure X → Measure X →
    ℝ≥0∞} {π_prior π_star π₁ π₂ : Measure X} {εs : Fin Q → ℝ≥0∞} [IsFiniteMeasure π_prior] (hDs :
    ∀ q : Fin Q, Convex ℝ≥0 (synthesisConstraintSet (Ds q) π_star (εs q))) (h₁ : π₁ ∈
    hybridMultiConstraintSet Ds π_star εs) (h₂ : π₂ ∈ hybridMultiConstraintSet Ds π_star εs) (hac₁
    : π₁ ≪ π_prior) (hac₂ : π₂ ≪ π_prior) (hmin₁ : ∀ π ∈ hybridMultiConstraintSet Ds π_star εs, π
    ≪ π_prior → InformationTheory.klDiv π₁ π_prior ≤ InformationTheory.klDiv π π_prior) (hmin₂ : ∀
    π ∈ hybridMultiConstraintSet Ds π_star εs, π ≪ π_prior → InformationTheory.klDiv π₂ π_prior ≤
    InformationTheory.klDiv π π_prior) (h_fin : InformationTheory.klDiv π₁ π_prior ≠ ⊤) : π₁ = π₂
    := by
  classical
  let D_multi : Measure X → Measure X → ℝ≥0∞ :=
    fun π ν ↦ if ∀ q : Fin Q, Ds q π ν ≤ εs q then 0 else ⊤
  have hset : synthesisConstraintSet D_multi π_star 0 = hybridMultiConstraintSet Ds π_star εs := by
    ext π; rw [mem_synthesisConstraintSet_iff, mem_hybridMultiConstraintSet_iff_of_ne_zero]
    simp only [D_multi, and_congr_right_iff]; intro _; split_ifs with h <;> simp [h]
  exact unique_isMaxEntPosterior (hset.symm ▸ convex_hybridMultiConstraintSet hDs)
    ⟨hset.symm ▸ h₁, hac₁, fun π hπ ↦ hmin₁ π (hset ▸ hπ)⟩
    ⟨hset.symm ▸ h₂, hac₂, fun π hπ ↦ hmin₂ π (hset ▸ hπ)⟩ h_fin

/-- Convexity of `hybridWeightedDiscrepancy α Ds · π_star`. -/
theorem hybridWeightedDiscrepancy_smul_add_smul_le (α : Fin Q → ℝ≥0) {Ds : Fin Q → Measure X →
    Measure X → ℝ≥0∞} (π₁ π₂ π_star : Measure X) (a b : ℝ≥0) (hDs : ∀ q : Fin Q, Ds q (a • π₁ + b
    • π₂) π_star ≤ a * Ds q π₁ π_star + b * Ds q π₂ π_star) : hybridWeightedDiscrepancy α Ds (a •
    π₁ + b • π₂) π_star ≤ a * hybridWeightedDiscrepancy α Ds π₁ π_star + b *
    hybridWeightedDiscrepancy α Ds π₂ π_star := by
  simp only [hybridWeightedDiscrepancy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ ↦ (mul_le_mul_right (hDs q) _).trans_eq ?_
  rw [mul_add, mul_left_comm (α q : ℝ≥0∞) a, mul_left_comm (α q : ℝ≥0∞) b]

/-- Convexity of `synthesisConstraintSet (hybridWeightedDiscrepancy α Ds) π_star ε`. -/
theorem convex_hybridWeighted_synthesisConstraintSet (α : Fin Q → ℝ≥0) {Ds : Fin Q → Measure X →
    Measure X → ℝ≥0∞} (π_star : Measure X) (ε : ℝ≥0∞) (hDs : ∀ (q : Fin Q) {π₁ π₂ : Measure X},
    IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ → ∀ {a b : ℝ≥0}, a + b = 1 → Ds q (a • π₁ +
    b • π₂) π_star ≤ a * Ds q π₁ π_star + b * Ds q π₂ π_star) : Convex ℝ≥0 (synthesisConstraintSet
    (hybridWeightedDiscrepancy α Ds) π_star ε) :=
  convex_synthesisConstraintSet_of_convex fun {π₁ π₂} h₁ h₂ {a b} hab ↦
    hybridWeightedDiscrepancy_smul_add_smul_le α π₁ π₂ π_star a b fun q ↦ hDs q h₁ h₂ hab

/-- Uniqueness of measure-level maximum-entropy synthesis under `hybridWeightedDiscrepancy`. -/
theorem unique_hybridWeighted_isMaxEntPosterior (α : Fin Q → ℝ≥0) {Ds : Fin Q → Measure X →
    Measure X → ℝ≥0∞} {π_prior π_star π₁ π₂ : Measure X} {ε : ℝ≥0∞} [IsFiniteMeasure π_prior] (hDs
    : ∀ (q : Fin Q) {π₁ π₂ : Measure X}, IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ → ∀ {a
    b : ℝ≥0}, a + b = 1 → Ds q (a • π₁ + b • π₂) π_star ≤ a * Ds q π₁ π_star + b * Ds q π₂ π_star)
    (h₁ : IsMaxEntPosterior (hybridWeightedDiscrepancy α Ds) π_prior π_star ε π₁) (h₂ :
    IsMaxEntPosterior (hybridWeightedDiscrepancy α Ds) π_prior π_star ε π₂) (h_fin :
    InformationTheory.klDiv π₁ π_prior ≠ ⊤) : π₁ = π₂ :=
  unique_isMaxEntPosterior (convex_hybridWeighted_synthesisConstraintSet α π_star ε hDs) h₁ h₂ h_fin

/-- **Budget monotonicity for single constraint sets**. -/
theorem synthesisConstraintSet_mono (D : Measure X → Measure X → ℝ≥0∞) (π_star : Measure X) {ε₁ ε₂
    : ℝ≥0∞} (hε : ε₁ ≤ ε₂) : synthesisConstraintSet D π_star ε₁ ⊆ synthesisConstraintSet D π_star
    ε₂ :=
  fun _ ⟨hprob, hD⟩ ↦ ⟨hprob, hD.trans hε⟩

/-- **Budget monotonicity for hybrid multi-constraint sets**. -/
theorem hybridMultiConstraintSet_mono (Ds : Fin Q → Measure X → Measure X → ℝ≥0∞) (π_star :
    Measure X) {εs₁ εs₂ : Fin Q → ℝ≥0∞} (hε : ∀ q, εs₁ q ≤ εs₂ q) : hybridMultiConstraintSet Ds
    π_star εs₁ ⊆ hybridMultiConstraintSet Ds π_star εs₂ := by
  intro π hπ; rw [mem_hybridMultiConstraintSet_iff] at hπ ⊢
  exact fun q ↦ synthesisConstraintSet_mono (Ds q) π_star (hε q) (hπ q)

/-- **Weight monotonicity for hybrid weighted discrepancies**. -/
theorem hybridWeightedDiscrepancy_mono_weights {α₁ α₂ : Fin Q → ℝ≥0} (hα : ∀ q, α₁ q ≤ α₂ q) (Ds :
    Fin Q → Measure X → Measure X → ℝ≥0∞) (π π_star : Measure X) : hybridWeightedDiscrepancy α₁ Ds
    π π_star ≤ hybridWeightedDiscrepancy α₂ Ds π π_star := by
  simp only [hybridWeightedDiscrepancy_def]
  exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_left (ENNReal.coe_le_coe.2 (hα q)) _

/-- **Optimal KL monotonicity under budget relaxation**: relaxing `ε₁ ≤ ε₂` decreases optimal KL. -/
theorem isMaxEntPosterior_klDiv_le_of_budget_le (D : Measure X → Measure X → ℝ≥0∞) (π_prior π_star
    π₁ π₂ : Measure X) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) (h₁ : IsMaxEntPosterior D π_prior π_star ε₁
    π₁) (h₂ : IsMaxEntPosterior D π_prior π_star ε₂ π₂) : InformationTheory.klDiv π₂ π_prior ≤
    InformationTheory.klDiv π₁ π_prior :=
  h₂.2.2 π₁ (synthesisConstraintSet_mono D π_star hε h₁.1) h₁.2.1

/-- Discrete nonnegative weighted combination `∑ q, α q * D_Ns q w v`. -/
def discreteHybridWeightedDiscrepancy {N M : ℕ} (α : Fin Q → ℝ) (D_Ns : Fin Q → (Fin N → ℝ) → (Fin
    M → ℝ) → ℝ) (w : Fin N → ℝ) (v : Fin M → ℝ) : ℝ :=
  ∑ q, α q * D_Ns q w v

/-- Definitional equation for `discreteHybridWeightedDiscrepancy`. -/
theorem discreteHybridWeightedDiscrepancy_def {N M : ℕ} (α : Fin Q → ℝ) (D_Ns : Fin Q → (Fin N →
    ℝ) → (Fin M → ℝ) → ℝ) (w : Fin N → ℝ) (v : Fin M → ℝ) : discreteHybridWeightedDiscrepancy α
    D_Ns w v = ∑ q, α q * D_Ns q w v := rfl

/-- **Existence and uniqueness of discrete weighted-hybrid maximum-entropy weights**. -/
theorem existsUnique_discreteHybridWeighted_isParticleMaxEntWeights {N M : ℕ} {α : Fin Q → ℝ} (hα
    : ∀ q, 0 ≤ α q) {D_Ns : Fin Q → (Fin N → ℝ) → (Fin M → ℝ) → ℝ} {w_prior : Fin N → ℝ} (hw_prior
    : ∀ i, 0 ≤ w_prior i) (v : Fin M → ℝ) (ε : ℝ) (hconv : ∀ q, ConvexOn ℝ {w : Fin N → ℝ |
    MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0} (fun w ↦ D_Ns q w v)) (hlsc : ∀ q,
    LowerSemicontinuousOn (fun w ↦ D_Ns q w v) {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i,
    w_prior i = 0 → w i = 0}) (h_feas : ∃ w₀ : Fin N → ℝ, MeasureTheory.IsWeightVec w₀ ∧ (∀ i,
    w_prior i = 0 → w₀ i = 0) ∧ discreteHybridWeightedDiscrepancy α D_Ns w₀ v ≤ ε) : ∃! w_opt :
    Fin N → ℝ, IsParticleMaxEntWeights (discreteHybridWeightedDiscrepancy α D_Ns) w_prior v ε
    w_opt := by
  exact existsUnique_isParticleMaxEntWeights_of_convex_lsc hw_prior h_feas
    (convex_particleFeasibleSet_of_convexOn ⟨convex_setOf_isWeightVec_supported w_prior,
      fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
        simp only [discreteHybridWeightedDiscrepancy_def, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun q _ ↦
          (mul_le_mul_of_nonneg_left ((hconv q).2 hw₁ hw₂ ha hb hab) (hα q)).trans_eq (by ring)⟩)
    (by
      simp only [discreteHybridWeightedDiscrepancy_def]
      exact lowerSemicontinuousOn_sum fun q _ ↦ Continuous.comp_lowerSemicontinuousOn
        (continuous_const.mul continuous_id) (hlsc q) fun _ _ h ↦
          mul_le_mul_of_nonneg_left h (hα q))

/-- **Existence and uniqueness of discrete multi-constraint maximum-entropy weights**. -/
theorem existsUnique_discreteHybridMulti_isParticleMaxEntWeights {N M : ℕ} {D_Ns : Fin Q → (Fin N
    → ℝ) → (Fin M → ℝ) → ℝ} {w_prior : Fin N → ℝ} (hw_prior : ∀ i, 0 ≤ w_prior i) (v : Fin M → ℝ)
    (εs : Fin Q → ℝ) (hconv : ∀ q, ConvexOn ℝ {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i,
    w_prior i = 0 → w i = 0} (fun w ↦ D_Ns q w v)) (hlsc : ∀ q, LowerSemicontinuousOn (fun w ↦
    D_Ns q w v) {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0})
    (h_feas : ∃ w₀ : Fin N → ℝ, MeasureTheory.IsWeightVec w₀ ∧ (∀ i, w_prior i = 0 → w₀ i = 0) ∧ ∀
    q : Fin Q, D_Ns q w₀ v ≤ εs q) :
    let S : Set (Fin N → ℝ) :=
      {w | MeasureTheory.IsWeightVec w ∧ (∀ i, w_prior i = 0 → w i = 0) ∧
        ∀ q : Fin Q, D_Ns q w v ≤ εs q}
    ∃! w_opt : Fin N → ℝ, w_opt ∈ S ∧ ∀ w ∈ S, particleKL w_opt w_prior ≤ particleKL w w_prior := by
  intro S
  let S₀ : Set (Fin N → ℝ) :=
    {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}
  have hS_conv : Convex ℝ S := by
    rintro w₁ ⟨hw₁, hac₁, hD₁⟩ w₂ ⟨hw₂, hac₂, hD₂⟩ a b ha hb hab
    obtain ⟨hw_mix, hac_mix⟩ :=
      convex_setOf_isWeightVec_supported w_prior ⟨hw₁, hac₁⟩ ⟨hw₂, hac₂⟩ ha hb hab
    exact ⟨hw_mix, hac_mix, fun q ↦ ((hconv q).2 ⟨hw₁, hac₁⟩ ⟨hw₂, hac₂⟩ ha hb hab).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hD₁ q) ha)
        (mul_le_mul_of_nonneg_left (hD₂ q) hb)).trans_eq (by rw [← add_mul, hab, one_mul]))⟩
  have hS_compact : IsCompact S := by
    rw [show S = S₀ ∩ ⋂ q : Fin Q, (S₀ ∩ (fun w ↦ D_Ns q w v) ⁻¹' Set.Iic (εs q)) by
      ext w; simp only [S, S₀, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun ⟨hw, hac, hD⟩ ↦ ⟨⟨hw, hac⟩, fun q ↦ ⟨⟨hw, hac⟩, hD q⟩⟩,
        fun ⟨⟨hw, hac⟩, hD⟩ ↦ ⟨hw, hac, fun q ↦ (hD q).2⟩⟩]
    exact (isCompact_setOf_isWeightVec_supported w_prior).inter_right
      (isClosed_iInter fun q ↦ (LowerSemicontinuousOn.isCompact_inter_preimage_Iic (hlsc q)
        (isCompact_setOf_isWeightVec_supported w_prior) (εs q)).isClosed)
  obtain ⟨w_opt, hw_opt_mem, hw_opt_min⟩ :=
    hS_compact.exists_isMinOn h_feas (continuous_particleKL w_prior).continuousOn
  exact ⟨w_opt, ⟨hw_opt_mem, fun w hw ↦ hw_opt_min hw⟩, fun w' ⟨hw'_mem, hmin'⟩ ↦
    ((strictConvexOn_particleKL hw_prior).subset (fun (w : Fin N → ℝ) (hw : w ∈ S) ↦ ⟨hw.1, hw.2.1⟩)
      hS_conv).eq_of_isMinOn (fun w hw ↦ hmin' w hw) hw_opt_min hw'_mem hw_opt_mem⟩

end Hybrid

end Papers.arxiv_2605_11120
