module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Foundations of Penalty-Based Wasserstein DRO and Optimal Transport Geometry

Formalization of Sections 2–3 and Appendices A–B of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, and `PaperLib` under
standard Lean axioms.

## Main declarations and source correspondence

- `\label{def:wass-defn}`: `wassDist2`, `wassDist2Sq`, `wassDist2Sq_eq_sInf_coupling`.
- `\label{def:cm_functional_map}`: `IsCyclicallyMonotonePairs`,
  `isCyclicallyMonotonePairs_iff_inner`, `isCyclicallyMonotonePairs_iff_tauCeti`,
  `IsCyclicallyMonotoneOn`, `IsCyclicallyMonotoneMap`.
- `\label{def:monge_gap}` & empirical remark: `mongeGap`, `mongeGap_nonneg`,
  `mongeGap_eq_zero_iff_isOptimalCoupling`, `mongeGap_eq_zero_of_isCyclicallyMonotoneOn`,
  `isCyclicallyMonotoneOn_support_of_mongeGap_eq_zero`, `mongeGap_empirical_eq_iSup`,
  `mongeGap_empirical_eq_zero_iff`.
- `\label{ERM Problem}`, `\label{eq:oracle_error}`: `ermObjective`, `roPointwiseLoss`,
  `roObjective`, `droDualObjective`, `adversarialRisk`, `adversarialMaximizers`,
  `adversarialError`, `adversarialErrorEReal`.
- `\label{prop:measurability_Tstar}`,
  `\label{rem:empirical_case}`: `adversarialMaximizers_nonempty_isClosed`,
  `exists_measurable_adversarialSelector`, `adversarialRisk_eq_integral_of_selector`,
  `adversarialRisk_eq_integral_iSup`, `empirical_adversarialRisk_eq`.
- `\label{prop:convex_bound_inexact}`,
  `\label{prop:optimal_map_cm}`: `pgdIter`, `pgdAvg`, `convex_bound_inexact`,
  `wasted_transport_bound`, `wasted_transport_bound_ereal`,
  `isCyclicallyMonotoneMap_of_forall_mem_adversarialMaximizers`,
  `mongeGap_eq_zero_of_forall_mem_adversarialMaximizers`, and `droFoundations_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_31363

/-! ### 1. Wasserstein-2 Distance and Second Moments -/

section Wasserstein2

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Order-2 Wasserstein distance `W₂(μ, ν) = (TauCeti.wassersteinEDist 2 μ ν).toReal`. -/
def wassDist2 (μ ν : Measure E) : ℝ := (TauCeti.wassersteinEDist 2 μ ν).toReal

/-- Definitional formula for `wassDist2`. -/
theorem wassDist2_def (μ ν : Measure E) :
    wassDist2 μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal := rfl

/-- Squared order-2 Wasserstein distance `W₂²(μ, ν)`. -/
def wassDist2Sq (μ ν : Measure E) : ℝ := (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2

/-- Definitional formula for `wassDist2Sq`. -/
theorem wassDist2Sq_def (μ ν : Measure E) :
    wassDist2Sq μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := rfl

/-- Nonnegativity of `wassDist2`. -/
theorem wassDist2_nonneg (μ ν : Measure E) : 0 ≤ wassDist2 μ ν := ENNReal.toReal_nonneg

/-- Nonnegativity of `wassDist2Sq`. -/
theorem wassDist2Sq_nonneg (μ ν : Measure E) : 0 ≤ wassDist2Sq μ ν := sq_nonneg _

/-- Symmetry of `wassDist2`. -/
theorem wassDist2_comm [OpensMeasurableSpace E] [SecondCountableTopology E] (μ ν : Measure E) :
    wassDist2 μ ν = wassDist2 ν μ := by
  simp only [wassDist2, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Symmetry of `wassDist2Sq`. -/
theorem wassDist2Sq_comm [OpensMeasurableSpace E] [SecondCountableTopology E] (μ ν : Measure E) :
    wassDist2Sq μ ν = wassDist2Sq ν μ := by
  simp only [wassDist2Sq, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Equivalence between `TauCeti.HasFiniteMoment 2 μ` and `MemLp id 2 μ` for finite measures. -/
theorem hasFiniteMoment_two_iff_memLp_id [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] : TauCeti.HasFiniteMoment 2 μ ↔ MemLp id 2 μ :=
  ⟨TauCeti.HasFiniteMoment.memLp_id, fun h ↦
    (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
      measurable_edist_right.aestronglyMeasurable).2 <|
      (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
        (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 h⟩

/-- Finite second moment implies finite first moment for probability measures. -/
theorem hasFiniteMoment_one_of_memLp_two [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.HasFiniteMoment 1 μ :=
  (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable).2 <|
    (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (hμ.mono_exponent one_le_two)

/-- Two probability measures with finite second moments have finite `W₂` distance. -/
theorem wassersteinEDist_two_ne_top [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_two_iff_memLp_id.2 hμ)).1 (hasFiniteMoment_two_iff_memLp_id.2 hν)

private lemma integrable_norm_sub_sq_of_isCoupling [OpensMeasurableSpace E]
    [SecondCountableTopology E] {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hγ : TauCeti.IsCoupling γ μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) γ := by
  let _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
  exact TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
    (hγ.fst_eq ▸ hasFiniteMoment_two_iff_memLp_id.2 hμ)
    (hγ.snd_eq ▸ hasFiniteMoment_two_iff_memLp_id.2 hν)

private lemma eLpNorm_edist_two_sq [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} {γ : Measure (E × E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hγ : TauCeti.IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    eLpNorm (fun p : E × E ↦ edist p.1 p.2) 2 γ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) := by
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
    TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aemeasurable, ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two]
  exact TauCeti.lintegral_edist_sq_eq_ofReal_integral
    (integrable_norm_sub_sq_of_isCoupling hγ hμ hν)

/-- Coupling upper bound for `wassDist2Sq`. -/
theorem wassDist2Sq_le_integral [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} {γ : Measure (E × E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hγ : TauCeti.IsCoupling γ μ ν) :
    wassDist2Sq μ ν ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ := by
  have hint := integrable_norm_sub_sq_of_isCoupling hγ hμ hν
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top hγ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
  rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hint] at hle
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hto

private lemma exists_coupling_integral_lt_add [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Measure (E × E), TauCeti.IsCoupling γ μ ν ∧
      ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ < wassDist2Sq μ ν + ε := by
  have hsq_pos : 0 < wassDist2Sq μ ν + ε := add_pos_of_nonneg_of_pos (wassDist2Sq_nonneg μ ν) hε
  have hlt : wassDist2 μ ν < Real.sqrt (wassDist2Sq μ ν + ε) :=
    Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ hε)
  have hW_lt : TauCeti.wassersteinEDist 2 μ ν <
      ENNReal.ofReal (Real.sqrt (wassDist2Sq μ ν + ε)) := by
    rw [← ENNReal.ofReal_toReal (wassersteinEDist_two_ne_top hμ hν)]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 hsq_pos)).2 hlt
  obtain ⟨γ, hγ, hγ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hW_lt
  have hpow := ENNReal.rpow_lt_rpow hγ_lt zero_lt_two
  rw [eLpNorm_edist_two_sq hγ hμ hν, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hsq_pos.le] at hpow
  exact ⟨γ, hγ, (ENNReal.ofReal_lt_ofReal_iff hsq_pos).1 hpow⟩

/-- Squared `W₂` distance equals the infimum of expected squared displacement over couplings. -/
theorem wassDist2Sq_eq_sInf_coupling [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    wassDist2Sq μ ν = sInf { c : ℝ | ∃ γ : Measure (E × E),
        TauCeti.IsCoupling γ μ ν ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ } := by
  let S : Set ℝ := { c : ℝ | ∃ γ : Measure (E × E),
    TauCeti.IsCoupling γ μ ν ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ }
  refine le_antisymm
    (le_csInf ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ wassDist2Sq_le_integral hμ hν hγ)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨γ, hγ, hlt⟩ := exists_coupling_integral_lt_add hμ hν hε
  have hmem : (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) ∈ S := ⟨γ, hγ, rfl⟩
  exact (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
    hmem).trans hlt.le

end Wasserstein2

/-! ### 2. Quadratic Cyclical Monotonicity -/

section CyclicalMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Quadratic cyclical monotonicity for a set `S ⊆ E × E`. -/
def IsCyclicallyMonotonePairs (S : Set (E × E)) : Prop :=
  ∀ (k : ℕ) (zhat z : Fin k → E), (∀ i, (zhat i, z i) ∈ S) →
    ∀ σ : Equiv.Perm (Fin k), ∑ i, ‖zhat i - z i‖ ^ 2 ≤ ∑ i, ‖zhat i - z (σ i)‖ ^ 2

private lemma sum_norm_sub_sq_diff {k : ℕ} (zhat z : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    (∑ i, ‖zhat i - z i‖ ^ 2) - (∑ i, ‖zhat i - z (σ i)‖ ^ 2) =
      2 * ∑ i, ⟪z (σ i) - z i, zhat i⟫ := by
  have h1 : ∑ i, ‖zhat i - z i‖ ^ 2 =
      ∑ i, ‖zhat i‖ ^ 2 - 2 * ∑ i, ⟪zhat i, z i⟫ + ∑ i, ‖z i‖ ^ 2 := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ i, ‖zhat i - z (σ i)‖ ^ 2 =
      ∑ i, ‖zhat i‖ ^ 2 - 2 * ∑ i, ⟪zhat i, z (σ i)⟫ + ∑ i, ‖z i‖ ^ 2 := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Equiv.sum_comp (σ : Fin k ≃ Fin k) fun j ↦ ‖z j‖ ^ 2]
  have h3 : ∑ i, ⟪z (σ i) - z i, zhat i⟫ = ∑ i, ⟪zhat i, z (σ i)⟫ - ∑ i, ⟪zhat i, z i⟫ := by
    simp only [inner_sub_left, Finset.sum_sub_distrib, real_inner_comm]
  rw [h1, h2, h3]; ring

/-- Equivalence between `IsCyclicallyMonotonePairs` and the inner-product cyclic inequality. -/
theorem isCyclicallyMonotonePairs_iff_inner (S : Set (E × E)) :
    IsCyclicallyMonotonePairs S ↔
      ∀ (k : ℕ) (zhat z : Fin k → E), (∀ i, (zhat i, z i) ∈ S) →
        ∀ σ : Equiv.Perm (Fin k), ∑ i, ⟪z (σ i) - z i, zhat i⟫ ≤ 0 := by
  refine ⟨fun h k zhat z hz σ ↦ ?_, fun h k zhat z hz σ ↦ ?_⟩ <;>
    have hd := sum_norm_sub_sq_diff zhat z σ <;> linarith [h k zhat z hz σ]

/-- Equivalence between `IsCyclicallyMonotonePairs` and `TauCeti.IsCyclicallyMonotone`. -/
theorem isCyclicallyMonotonePairs_iff_tauCeti (S : Set (E × E)) :
    IsCyclicallyMonotonePairs S ↔
      TauCeti.IsCyclicallyMonotone (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / 2) S := by
  rw [isCyclicallyMonotonePairs_iff_inner,
    TauCeti.isCyclicallyMonotone_norm_sub_sq_div_two_iff_forall_sum_inner_le]
  refine ⟨fun h k x y hxy σ ↦ ?_, fun h k x y hxy σ ↦ ?_⟩ <;> have hs := h k x y hxy σ <;>
    simp only [inner_sub_left, Finset.sum_sub_distrib, real_inner_comm] at hs ⊢ <;> linarith

omit [InnerProductSpace ℝ E] in
/-- Swapping coordinates preserves `IsCyclicallyMonotonePairs`. -/
theorem IsCyclicallyMonotonePairs.swap {S : Set (E × E)} (hS : IsCyclicallyMonotonePairs S) :
    IsCyclicallyMonotonePairs (Prod.swap '' S) := by
  intro k zhat z hz σ
  have hmem : ∀ i, (z i, zhat i) ∈ S := fun i ↦ by
    rcases hz i with ⟨⟨a, b⟩, hab, hswap⟩
    rcases Prod.ext_iff.1 hswap with ⟨rfl, rfl⟩; exact hab
  have hbase := hS k z zhat hmem σ⁻¹
  have hl : ∑ i, ‖zhat i - z i‖ ^ 2 = ∑ i, ‖z i - zhat i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  have hr : ∑ i, ‖zhat i - z (σ i)‖ ^ 2 = ∑ i, ‖z i - zhat (σ⁻¹ i)‖ ^ 2 := by
    rw [show ∑ i, ‖zhat i - z (σ i)‖ ^ 2 = ∑ i, ‖zhat (σ⁻¹ (σ i)) - z (σ i)‖ ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]]
    rw [Equiv.sum_comp (σ : Fin k ≃ Fin k) fun j ↦ ‖zhat (σ⁻¹ j) - z j‖ ^ 2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  rw [hl, hr]; exact hbase

omit [InnerProductSpace ℝ E] in
/-- Monotonicity of `IsCyclicallyMonotonePairs` under subset inclusion. -/
theorem IsCyclicallyMonotonePairs.mono {S S' : Set (E × E)}
    (hS : IsCyclicallyMonotonePairs S') (hsub : S ⊆ S') : IsCyclicallyMonotonePairs S :=
  fun k zhat z hz σ ↦ hS k zhat z (fun i ↦ hsub (hz i)) σ

omit [InnerProductSpace ℝ E] in
/-- Cyclical monotonicity of a map `T` on a set `Z ⊆ E`. -/
def IsCyclicallyMonotoneOn (T : E → E) (Z : Set E) : Prop :=
  IsCyclicallyMonotonePairs { p : E × E | p.1 ∈ Z ∧ p.2 = T p.1 }

omit [InnerProductSpace ℝ E] in
/-- Squared-norm characterization of `IsCyclicallyMonotoneOn`. -/
theorem isCyclicallyMonotoneOn_iff {T : E → E} {Z : Set E} :
    IsCyclicallyMonotoneOn T Z ↔
      ∀ (k : ℕ) (zhat : Fin k → E), (∀ i, zhat i ∈ Z) →
        ∀ σ : Equiv.Perm (Fin k),
          ∑ i, ‖zhat i - T (zhat i)‖ ^ 2 ≤ ∑ i, ‖zhat i - T (zhat (σ i))‖ ^ 2 :=
  ⟨fun h k zhat hz σ ↦ h k zhat (T ∘ zhat) (fun i ↦ ⟨hz i, rfl⟩) σ,
   fun h k zhat z hz σ ↦ by
     have hzeq : z = T ∘ zhat := funext fun i ↦ (hz i).2
     subst hzeq; exact h k zhat (fun i ↦ (hz i).1) σ⟩

/-- Inner-product characterization of `IsCyclicallyMonotoneOn`. -/
theorem isCyclicallyMonotoneOn_iff_inner {T : E → E} {Z : Set E} :
    IsCyclicallyMonotoneOn T Z ↔
      ∀ (k : ℕ) (zhat : Fin k → E), (∀ i, zhat i ∈ Z) →
        ∀ σ : Equiv.Perm (Fin k), ∑ i, ⟪T (zhat (σ i)) - T (zhat i), zhat i⟫ ≤ 0 := by
  rw [isCyclicallyMonotoneOn_iff]
  refine ⟨fun h k zhat hz σ ↦ ?_, fun h k zhat hz σ ↦ ?_⟩ <;>
    (have hd := sum_norm_sub_sq_diff zhat (T ∘ zhat) σ
     simp only [Function.comp_apply] at hd
     linarith [h k zhat hz σ])

omit [InnerProductSpace ℝ E] in
/-- Monotonicity of `IsCyclicallyMonotoneOn` under subset inclusion. -/
theorem IsCyclicallyMonotoneOn.mono {T : E → E} {Z Z' : Set E}
    (h : IsCyclicallyMonotoneOn T Z') (hsub : Z ⊆ Z') : IsCyclicallyMonotoneOn T Z :=
  IsCyclicallyMonotonePairs.mono h fun _ hp ↦ ⟨hsub hp.1, hp.2⟩

omit [InnerProductSpace ℝ E] in
/-- Global cyclical monotonicity of `T : E → E` on `Set.univ`. -/
def IsCyclicallyMonotoneMap (T : E → E) : Prop := IsCyclicallyMonotoneOn T Set.univ

omit [InnerProductSpace ℝ E] in
/-- Squared-norm characterization of `IsCyclicallyMonotoneMap`. -/
theorem isCyclicallyMonotoneMap_iff_norm_sq {T : E → E} :
    IsCyclicallyMonotoneMap T ↔
      ∀ (k : ℕ) (zhat : Fin k → E) (σ : Equiv.Perm (Fin k)),
        ∑ i, ‖zhat i - T (zhat i)‖ ^ 2 ≤ ∑ i, ‖zhat i - T (zhat (σ i))‖ ^ 2 := by
  rw [IsCyclicallyMonotoneMap, isCyclicallyMonotoneOn_iff]
  exact ⟨fun h k zhat σ ↦ h k zhat (fun _ ↦ mem_univ _) σ, fun h k zhat _ σ ↦ h k zhat σ⟩

/-- Inner-product characterization of `IsCyclicallyMonotoneMap`. -/
theorem isCyclicallyMonotoneMap_iff_inner {T : E → E} :
    IsCyclicallyMonotoneMap T ↔
      ∀ (k : ℕ) (zhat : Fin k → E) (σ : Equiv.Perm (Fin k)),
        ∑ i, ⟪T (zhat (σ i)) - T (zhat i), zhat i⟫ ≤ 0 := by
  rw [IsCyclicallyMonotoneMap, isCyclicallyMonotoneOn_iff_inner]
  exact ⟨fun h k zhat σ ↦ h k zhat (fun _ ↦ mem_univ _) σ, fun h k zhat _ σ ↦ h k zhat σ⟩

end CyclicalMonotonicity

/-! ### 3. The Monge Gap and Empirical Characterization -/

section MongeGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

omit [InnerProductSpace ℝ E] in
/-- The Monge gap `\cM_μ(T) = E_μ[‖Z - T Z‖²] - W₂²(T_# μ, μ)`. -/
def mongeGap (μ : Measure E) (T : E → E) : ℝ :=
  (∫ z, ‖z - T z‖ ^ 2 ∂μ) - wassDist2Sq (μ.map T) μ

omit [InnerProductSpace ℝ E] in
/-- Definitional formula for `mongeGap`. -/
theorem mongeGap_def (μ : Measure E) (T : E → E) :
    mongeGap μ T = (∫ z, ‖z - T z‖ ^ 2 ∂μ) - wassDist2Sq (μ.map T) μ := rfl

omit [InnerProductSpace ℝ E] in
private lemma integral_swap_graphPlan_norm_sub_sq [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} {T : E → E} (hT : AEMeasurable T μ) :
    ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂((TauCeti.graphPlan T μ).map Prod.swap) =
      ∫ z, ‖z - T z‖ ^ 2 ∂μ := by
  rw [TauCeti.map_swap_graphPlan hT,
    MeasureTheory.integral_map (hT.prodMk aemeasurable_id : AEMeasurable (fun x ↦ (T x, x)) μ)
      (by fun_prop)]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])

omit [InnerProductSpace ℝ E] in
private lemma memLp_map_of_memLp [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} {T : E → E} (hT : MemLp T 2 μ) : MemLp id 2 (μ.map T) :=
  (memLp_map_measure_iff continuous_id.aestronglyMeasurable
    hT.aestronglyMeasurable.aemeasurable).2 hT

omit [InnerProductSpace ℝ E] in
private lemma memLp_empirical [BorelSpace E] [SecondCountableTopology E] {N : ℕ} [NeZero N]
    (zhat : Fin N → E) :
    MemLp id 2 (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E) := by
  obtain ⟨_, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype zhat
  exact hasFiniteMoment_two_iff_memLp_id.1 (TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : E) hs)

omit [InnerProductSpace ℝ E] in
private lemma map_empirical_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : ℕ} [NeZero N] (x : Fin N → α) {f : α → β} (hf : Measurable f) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).map f =
      (TauCeti.Probability.empiricalMeasureOfFintype (f ∘ x) : Measure β) := by
  rw [← ProbabilityMeasure.toMeasure_map, TauCeti.Probability.map_empiricalMeasureOfFintype hf]

omit [InnerProductSpace ℝ E] in
private lemma ae_mem_range_empirical [BorelSpace E] {N : ℕ} [NeZero N] (zhat : Fin N → E) :
    ∀ᵐ z ∂(TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E), z ∈ Set.range zhat := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
  intro i _
  refine Measure.ae_smul_measure ?_ _
  exact (ae_dirac_iff (p := (· ∈ Set.range zhat)) (Set.finite_range zhat).measurableSet).2
    ⟨i, rfl⟩

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `mongeGap μ T` under finite second moments. -/
theorem mongeGap_nonneg [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) {T : E → E} (hT : MemLp T 2 μ) :
    0 ≤ mongeGap μ T := by
  have hTaem := hT.aestronglyMeasurable.aemeasurable
  let _ : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have hcoupl := (TauCeti.isCoupling_map_swap_iff).2 (TauCeti.isCoupling_graphPlan_map hTaem)
  have hle := wassDist2Sq_le_integral (memLp_map_of_memLp hT) hμ hcoupl
  rw [integral_swap_graphPlan_norm_sub_sq hTaem] at hle
  exact sub_nonneg.2 hle

omit [InnerProductSpace ℝ E] in
/-- `mongeGap μ T = 0` iff `(T, id)_# μ` is optimal for squared transport cost. -/
theorem mongeGap_eq_zero_iff_isOptimalCoupling [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : E → E}
    (hT : MemLp T 2 μ) :
    mongeGap μ T = 0 ↔
      TauCeti.IsOptimalCoupling (fun p : E × E ↦ edist p.1 p.2 ^ (2 : ℝ))
        ((TauCeti.graphPlan T μ).map Prod.swap) (μ.map T) μ := by
  have hTaem := hT.aestronglyMeasurable.aemeasurable
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hTaem).2
    inferInstance
  have hcoupl := (TauCeti.isCoupling_map_swap_iff).2 (TauCeti.isCoupling_graphPlan_map hTaem)
  have heLp_sq := eLpNorm_edist_two_sq hcoupl (memLp_map_of_memLp hT) hμ
  rw [integral_swap_graphPlan_norm_sub_sq hTaem] at heLp_sq
  have hW_ne := wassersteinEDist_two_ne_top (memLp_map_of_memLp hT) hμ
  have hopt_iff := TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top (π := (TauCeti.graphPlan T μ).map Prod.swap) (μ := μ.map T) (ν := μ)
  rw [ENNReal.toReal_ofNat] at hopt_iff
  rw [hopt_iff, mongeGap_def, sub_eq_zero, eq_comm, and_iff_right hcoupl]
  refine ⟨fun heq ↦ ENNReal.rpow_left_injective two_ne_zero ?_, fun heLp ↦ ?_⟩
  · dsimp only
    rw [heLp_sq, ← heq, wassDist2Sq_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hW_ne, ENNReal.rpow_two]
  · have hpow := congrArg (fun x : ℝ≥0∞ ↦ (x ^ (2 : ℝ)).toReal) heLp
    rw [heLp_sq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.rpow_two, ENNReal.toReal_pow] at hpow
    exact hpow.symm

/-- If `T` is cyclically monotone on a `μ`-full-measure set `Z`, then `mongeGap μ T = 0`. -/
theorem mongeGap_eq_zero_of_isCyclicallyMonotoneOn [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : E → E}
    (hT : MemLp T 2 μ) {Z : Set E} (hZ : ∀ᵐ z ∂μ, z ∈ Z)
    (hcm : IsCyclicallyMonotoneOn T Z) : mongeGap μ T = 0 := by
  have hTaem := hT.aestronglyMeasurable.aemeasurable
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hTaem).2
    inferInstance
  let π := (TauCeti.graphPlan T μ).map Prod.swap
  have hcoupl := (TauCeti.isCoupling_graphPlan_map hTaem).swap
  let N := toMeasurable μ Zᶜ; let T' := hTaem.mk T; let M := toMeasurable μ { x | T x ≠ T' x }
  let S_meas : Set (E × E) := { p | p.2 ∉ N ∪ M ∧ p.1 = T' p.2 }
  have hS_meas : MeasurableSet S_meas :=
    (measurable_snd ((measurableSet_toMeasurable μ _).union
      (measurableSet_toMeasurable μ _)).compl).inter
      (measurableSet_eq_fun measurable_fst (hTaem.measurable_mk.comp measurable_snd))
  have hπ_ae : ∀ᵐ p ∂π, p ∈ S_meas := by
    rw [show π = μ.map fun x ↦ (T x, x) from TauCeti.map_swap_graphPlan hTaem,
      ae_map_iff (p := (· ∈ S_meas))
        (hTaem.prodMk aemeasurable_id : AEMeasurable (fun x ↦ (T x, x)) μ) hS_meas]
    have hN0 : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq, N, measure_toMeasurable]
      exact mem_ae_iff.1 hZ
    have hM0 : ∀ᵐ x ∂μ, x ∉ M := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq, M, measure_toMeasurable]
      exact mem_ae_iff.1 hTaem.ae_eq_mk
    filter_upwards [hN0, hM0, hTaem.ae_eq_mk] with x hxN hxM hxT
    exact ⟨fun h ↦ h.elim hxN hxM, hxT⟩
  have hsub : S_meas ⊆ Prod.swap '' { q : E × E | q.1 ∈ Z ∧ q.2 = T q.1 } := by
    rintro ⟨a, b⟩ ⟨hbNM, ha⟩
    have hbZ : b ∈ Z := not_not.1 fun h ↦ hbNM (Or.inl (subset_toMeasurable μ Zᶜ h))
    have hTb : T b = T' b := not_not.1 fun h ↦ hbNM (Or.inr (subset_toMeasurable μ _ h))
    exact ⟨(b, T b), ⟨hbZ, rfl⟩, Prod.ext (hTb.trans ha.symm) rfl⟩
  exact (mongeGap_eq_zero_iff_isOptimalCoupling hμ hT).2
    (TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
      (hcoupl.isOptimalCoupling_of_isCyclicallyMonotone_norm_sub_sq_div_two
        (memLp_map_of_memLp hT) hμ ((isCyclicallyMonotonePairs_iff_tauCeti _).1
          (hcm.swap.mono hsub)) hπ_ae))

/-- If `T` is continuous with finite second moment and `mongeGap μ T = 0`, then `T` is cyclically
monotone on `μ.support`. -/
theorem isCyclicallyMonotoneOn_support_of_mongeGap_eq_zero [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {T : E → E} (hT_cont : Continuous T) (hT : MemLp T 2 μ) (hgap : mongeGap μ T = 0) :
    IsCyclicallyMonotoneOn T μ.support := by
  have hopt_iff := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 ((mongeGap_eq_zero_iff_isOptimalCoupling hμ hT).1 hgap)
  have hcm_supp := TauCeti.isCyclicallyMonotone_support_of_eLpNorm_eq (memLp_map_of_memLp hT) hμ
    hopt_iff.1 hopt_iff.2
  refine ((isCyclicallyMonotonePairs_iff_tauCeti _).2 hcm_supp).swap.mono ?_
  rintro ⟨z, w⟩ ⟨hz_supp, hzw⟩; dsimp only at hz_supp hzw; subst hzw
  refine ⟨(T z, z), ?_, rfl⟩
  rw [Measure.support_eq_forall_isOpen] at hz_supp ⊢
  intro U hzU hU
  rw [TauCeti.map_swap_graphPlan hT_cont.measurable.aemeasurable,
    Measure.map_apply (by fun_prop : Measurable fun x ↦ (T x, x)) hU.measurableSet]
  exact hz_supp _ hzU (hU.preimage (hT_cont.prodMk continuous_id))

/-- Empirical Monge gap formula: for
`μ = empiricalMeasureOfFintype zhat`, `mongeGap μ T` equals the maximum over permutations
`σ : Equiv.Perm (Fin N)` of `(2 / N) * ∑ i, ⟪T (zhat (σ i)) - T (zhat i), zhat i⟫`. -/
theorem mongeGap_empirical_eq_iSup [BorelSpace E] [SecondCountableTopology E] {N : ℕ} [NeZero N]
    (zhat : Fin N → E) {T : E → E} (hT : Measurable T) :
    mongeGap (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E) T =
      ⨆ σ : Equiv.Perm (Fin N),
        (2 / (N : ℝ)) * ∑ i : Fin N, ⟪T (zhat (σ i)) - T (zhat i), zhat i⟫ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let μ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E)
  have hm : StronglyMeasurable fun z : E ↦ ‖z - T z‖ ^ 2 :=
    ((measurable_id.sub hT).norm.pow_const 2).stronglyMeasurable
  have hint_eq : ∫ z, ‖z - T z‖ ^ 2 ∂μ = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖T (zhat i) - zhat i‖ ^ 2 := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hm, Fintype.card_fin, smul_eq_mul]
    exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev])
  let cost : Equiv.Perm (Fin N) → ℝ := fun σ ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖T (zhat (σ i)) - zhat i‖ ^ 2
  let gain : Equiv.Perm (Fin N) → ℝ := fun σ ↦
    (2 / (N : ℝ)) * ∑ i : Fin N, ⟪T (zhat (σ i)) - T (zhat i), zhat i⟫
  obtain ⟨σ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have hW_sq : wassDist2Sq (μ.map T) μ = cost σ₀ := by
    rw [map_empirical_toMeasure zhat hT, wassDist2Sq_def]
    have hB : TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype (T ∘ zhat) : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E) ^ 2 =
        ENNReal.ofReal (cost σ₀) := by
      rw [MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq (T ∘ zhat) zhat]
      have hconv : (⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ *
          ∑ i : Fin N, edist ((T ∘ zhat) i) (zhat (σ i)) ^ 2) =
          ⨅ σ : Equiv.Perm (Fin N), ENNReal.ofReal (cost σ) := by
        refine Equiv.iInf_congr (Equiv.inv (Equiv.Perm (Fin N))) fun σ ↦ ?_
        dsimp only [Equiv.inv_apply, cost, Function.comp_apply]
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
          ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1
        rw [show (Equiv.inv (Equiv.Perm (Fin N))) σ = σ⁻¹ from rfl]
        rw [show (∑ i : Fin N, ENNReal.ofReal (‖T (zhat (σ⁻¹ i)) - zhat i‖ ^ 2)) =
            ∑ i : Fin N, ENNReal.ofReal (‖T (zhat (σ⁻¹ i)) - zhat (σ (σ⁻¹ i))‖ ^ 2) from
          Finset.sum_congr rfl fun i _ ↦ by simp]
        rw [Equiv.sum_comp (σ⁻¹ : Fin N ≃ Fin N)
          fun j ↦ ENNReal.ofReal (‖T (zhat j) - zhat (σ j)‖ ^ 2)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hconv]
      exact le_antisymm (iInf_le _ σ₀)
        (le_iInf fun τ ↦ ENNReal.ofReal_le_ofReal (hmin τ (Finset.mem_univ _)))
    have hto := congrArg ENNReal.toReal hB
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by dsimp [cost]; positivity)] at hto
  have hdiff : ∀ σ : Equiv.Perm (Fin N), cost 1 - cost σ = gain σ := fun σ ↦ by
    have hd := sum_norm_sub_sq_diff zhat (T ∘ zhat) σ
    have hl : ∑ i : Fin N, ‖zhat i - T (zhat i)‖ ^ 2 =
        ∑ i : Fin N, ‖T (zhat i) - zhat i‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
    have hr : ∑ i : Fin N, ‖zhat i - T (zhat (σ i))‖ ^ 2 =
        ∑ i : Fin N, ‖T (zhat (σ i)) - zhat i‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
    dsimp only [cost, gain, Function.comp_apply, Equiv.Perm.one_apply] at hd ⊢
    rw [← hl, ← hr, ← mul_sub, hd]; ring
  rw [mongeGap_def, hint_eq, hW_sq]
  change cost 1 - cost σ₀ = ⨆ σ : Equiv.Perm (Fin N), gain σ
  rw [hdiff σ₀]
  refine le_antisymm (le_ciSup (Finite.bddAbove_range gain) σ₀) (ciSup_le fun σ ↦ ?_)
  rw [← hdiff σ, ← hdiff σ₀]
  exact sub_le_sub_left (hmin σ (Finset.mem_univ _)) _

/-- Empirical Monge gap vanishes iff `T` is cyclically monotone on `Set.range zhat`. -/
theorem mongeGap_empirical_eq_zero_iff [BorelSpace E] [SecondCountableTopology E] {N : ℕ}
    [NeZero N] (zhat : Fin N → E) {T : E → E} (hT : Measurable T) :
    mongeGap (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E) T = 0 ↔
      IsCyclicallyMonotoneOn T (Set.range zhat) := by
  let μ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E)
  have hμ := memLp_empirical zhat
  have hT_lp : MemLp T 2 μ := by
    have hmap : MemLp id 2 (μ.map T) := by
      rw [map_empirical_toMeasure zhat hT]; exact memLp_empirical (T ∘ zhat)
    exact hmap.comp_of_map hT.aemeasurable
  refine ⟨fun hgap ↦ ?_, fun hcm ↦
    mongeGap_eq_zero_of_isCyclicallyMonotoneOn hμ hT_lp (ae_mem_range_empirical zhat) hcm⟩
  have hopt_iff := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 ((mongeGap_eq_zero_iff_isOptimalCoupling hμ hT_lp).1 hgap)
  have hcm_supp := TauCeti.isCyclicallyMonotone_support_of_eLpNorm_eq
    (memLp_map_of_memLp hT_lp) hμ hopt_iff.1 hopt_iff.2
  refine ((isCyclicallyMonotonePairs_iff_tauCeti _).2 hcm_supp).swap.mono ?_
  rintro ⟨z, w⟩ ⟨⟨i, rfl⟩, hzw⟩; dsimp only at hzw; subst hzw
  refine ⟨(T (zhat i), zhat i), ?_, rfl⟩
  rw [Measure.support_eq_forall_isOpen]; intro U hiU hU
  rw [TauCeti.map_swap_graphPlan hT.aemeasurable,
    Measure.map_apply (by fun_prop : Measurable fun x ↦ (T x, x)) hU.measurableSet]
  have hle : ((N : ℕ) : ℝ≥0∞)⁻¹ ≤ μ ((fun x ↦ (T x, x)) ⁻¹' U) := by
    rw [show μ = ∑ j : Fin N, ((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (zhat j) from by
      simp [μ, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.single_le_sum (f := fun j ↦ (N : ℝ≥0∞)⁻¹ *
        Measure.dirac (zhat j) ((fun x ↦ (T x, x)) ⁻¹' U))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans' ?_
    have hiU' : zhat i ∈ (fun x ↦ (T x, x)) ⁻¹' U := hiU
    rw [Measure.dirac_apply' _ ((by fun_prop : Measurable fun x ↦ (T x, x)) hU.measurableSet),
      Set.indicator_of_mem hiU', Pi.one_apply, mul_one]
  exact lt_of_lt_of_le (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top N)) hle

end MongeGap

/-! ### 4. DRO Objectives, Adversarial Maximizers, and Adversarial Error -/

section DroObjectives

variable {P E : Type*}

/-- Empirical Risk Minimization (ERM) objective `E_μ[f θ Z]`. -/
def ermObjective [MeasurableSpace E] (f : P → E → ℝ) (μ : Measure E) (θ : P) : ℝ :=
  ∫ z, f θ z ∂μ

/-- Pointwise worst-case loss inside the ball of radius `r`. -/
def roPointwiseLoss [NormedAddCommGroup E] (f : P → E → ℝ) (r : ℝ) (θ : P) (zhat : E) : ℝ :=
  sSup { y : ℝ | ∃ z : E, ‖z - zhat‖ ≤ r ∧ y = f θ z }

/-- Robust Optimization (RO) objective. -/
def roObjective [NormedAddCommGroup E] [MeasurableSpace E] (f : P → E → ℝ) (μ : Measure E)
    (r : ℝ) (θ : P) : ℝ := ∫ zhat, roPointwiseLoss f r θ zhat ∂μ

/-- Penalty-based DRO inner integrand `f_loss z - lam * ‖z - zhat‖ ^ 2`. -/
def droDualObjective [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat z : E) : ℝ :=
  f_loss z - lam * ‖z - zhat‖ ^ 2

/-- Definitional formula for `droDualObjective`. -/
theorem droDualObjective_def [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat z : E) :
    droDualObjective f_loss lam zhat z = f_loss z - lam * ‖z - zhat‖ ^ 2 := rfl

/-- Adversarial risk `F(θ)`: supremum over finite-second-moment
probability measures `ν` of `E_ν[f_loss] - lam * W₂²(ν, μ)`. -/
def adversarialRisk [NormedAddCommGroup E] [MeasurableSpace E]
    (f_loss : E → ℝ) (μ : Measure E) (lam : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ν : Measure E,
    IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ v = (∫ z, f_loss z ∂ν) - lam * wassDist2Sq ν μ }

/-- Set of global maximizers `S(zhat)` of `droDualObjective f_loss lam zhat`. -/
def adversarialMaximizers [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat : E) : Set E :=
  { z : E | IsMaxOn (droDualObjective f_loss lam zhat) Set.univ z }

/-- Membership characterization for `adversarialMaximizers`. -/
@[simp]
theorem mem_adversarialMaximizers_iff [NormedAddCommGroup E] {f_loss : E → ℝ} {lam : ℝ}
    {zhat z : E} :
    z ∈ adversarialMaximizers f_loss lam zhat ↔
      ∀ w : E, droDualObjective f_loss lam zhat w ≤ droDualObjective f_loss lam zhat z := by
  simp [adversarialMaximizers, isMaxOn_univ_iff]

/-- Adversarial error `ε(θ, T)`. -/
def adversarialError [NormedAddCommGroup E] [MeasurableSpace E]
    (f_loss : E → ℝ) (μ : Measure E) (lam : ℝ) (T : E → E) : ℝ :=
  adversarialRisk f_loss μ lam - ∫ zhat, droDualObjective f_loss lam zhat (T zhat) ∂μ

/-- Extended-real adversarial error guarded to `⊤` when `¬ MemLp T 2 μ`. -/
def adversarialErrorEReal [NormedAddCommGroup E] [MeasurableSpace E]
    (f_loss : E → ℝ) (μ : Measure E) (lam : ℝ) (T : E → E) : EReal :=
  @ite EReal (MemLp T 2 μ) (Classical.propDecidable _)
    (adversarialError f_loss μ lam T : EReal) ⊤

/-- On `MemLp T 2 μ`, `adversarialErrorEReal` coerces `adversarialError`. -/
theorem adversarialErrorEReal_of_memLp [NormedAddCommGroup E] [MeasurableSpace E]
    {f_loss : E → ℝ} {μ : Measure E} {lam : ℝ} {T : E → E} (hT : MemLp T 2 μ) :
    adversarialErrorEReal f_loss μ lam T = (adversarialError f_loss μ lam T : EReal) :=
  ite_eq_left hT

/-- Outside `MemLp T 2 μ`, `adversarialErrorEReal` equals `⊤`. -/
theorem adversarialErrorEReal_of_not_memLp [NormedAddCommGroup E] [MeasurableSpace E]
    {f_loss : E → ℝ} {μ : Measure E} {lam : ℝ} {T : E → E} (hT : ¬ MemLp T 2 μ) :
    adversarialErrorEReal f_loss μ lam T = ⊤ :=
  ite_eq_right hT

/-- Coercive displacement bound: `‖z - zhat‖ ≤ L_z / lam` when `z` improves on `zhat`. -/
theorem norm_sub_le_of_le_droDualObjective [NormedAddCommGroup E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam) {zhat z : E}
    (h : droDualObjective f_loss lam zhat zhat ≤ droDualObjective f_loss lam zhat z) :
    ‖z - zhat‖ ≤ (L_z : ℝ) / lam := by
  simp only [droDualObjective, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero] at h
  have hlip : f_loss z - f_loss zhat ≤ (L_z : ℝ) * ‖z - zhat‖ := by
    have hd := hf.dist_le_mul z zhat; rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  rcases eq_or_lt_of_le (norm_nonneg (z - zhat)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hlam]; nlinarith

/-- Quadratic upper bound for `droDualObjective` under `LipschitzWith L_z f_loss`. -/
theorem droDualObjective_le_quadratic_bound [NormedAddCommGroup E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam) (zhat z : E) :
    droDualObjective f_loss lam zhat z ≤ f_loss zhat + (L_z : ℝ) ^ 2 / (4 * lam) := by
  have hlip : f_loss z - f_loss zhat ≤ (L_z : ℝ) * ‖z - zhat‖ := by
    have hd := hf.dist_le_mul z zhat; rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hsq : 0 ≤ (2 * lam * ‖z - zhat‖ - (L_z : ℝ)) ^ 2 := sq_nonneg _
  rw [droDualObjective, ← sub_le_iff_le_add']
  calc f_loss z - lam * ‖z - zhat‖ ^ 2 - f_loss zhat
      ≤ (L_z : ℝ) * ‖z - zhat‖ - lam * ‖z - zhat‖ ^ 2 := by linarith
    _ ≤ (L_z : ℝ) ^ 2 / (4 * lam) := by rw [le_div_iff₀ (by positivity)]; linarith

private lemma integrable_of_lipschitzWith_memLp_two [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) : Integrable f_loss ν :=
  (hasFiniteMoment_one_of_memLp_two hν).integrable_of_lipschitzWith hf

/-- Upper bound `E_μ[f_loss] + L_z² / (4 * lam)` showing `adversarialRisk` is `BddAbove`. -/
theorem adversarialRisk_bddAbove [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam) :
    BddAbove { v : ℝ | ∃ ν : Measure E, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      v = (∫ z, f_loss z ∂ν) - lam * wassDist2Sq ν μ } := by
  refine ⟨(∫ zhat, f_loss zhat ∂μ) + (L_z : ℝ) ^ 2 / (4 * lam), ?_⟩
  rintro _ ⟨ν, hν_prob, hν, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ, hγ, hγ_lt⟩ := exists_coupling_integral_lt_add hν hμ (div_pos hε hlam)
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hint_fst := hγ.integrable_comp_fst (integrable_of_lipschitzWith_memLp_two hf hν)
  have hint_snd := hγ.integrable_comp_snd (integrable_of_lipschitzWith_memLp_two hf hμ)
  have hint_sq := integrable_norm_sub_sq_of_isCoupling hγ hν hμ
  have hmono := integral_mono (hint_fst.sub (hint_sq.const_mul lam))
    (hint_snd.add (integrable_const ((L_z : ℝ) ^ 2 / (4 * lam))))
    (fun p ↦ droDualObjective_le_quadratic_bound hf hlam p.2 p.1)
  have hsub := integral_sub hint_fst (hint_sq.const_mul lam)
  have hadd := integral_add hint_snd (integrable_const ((L_z : ℝ) ^ 2 / (4 * lam)))
  change (∫ p, (f_loss p.1 - lam * ‖p.1 - p.2‖ ^ 2) ∂γ) ≤
    (∫ p, (f_loss p.2 + (L_z : ℝ) ^ 2 / (4 * lam)) ∂γ) at hmono
  rw [hsub, hadd, integral_const_mul,
    hγ.integral_comp_fst hf.continuous.aestronglyMeasurable,
    hγ.integral_comp_snd hf.continuous.aestronglyMeasurable,
    integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hmono
  have hmul := mul_lt_mul_of_pos_left hγ_lt hlam
  have hlam_eq : lam * (wassDist2Sq ν μ + ε / lam) = lam * wassDist2Sq ν μ + ε := by
    field_simp [hlam.ne']
  linarith

/-- Evaluating the DRO objective at a finite-second-moment probability measure bounds
`adversarialRisk` from below. -/
theorem le_adversarialRisk_of_memLp [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam) {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    (∫ z, f_loss z ∂ν) - lam * wassDist2Sq ν μ ≤ adversarialRisk f_loss μ lam :=
  le_csSup (adversarialRisk_bddAbove hf hμ hlam) ⟨ν, ‹_›, hν, rfl⟩

/-- The adversarial risk is bounded below by the expected loss under `μ` itself. -/
theorem integral_le_adversarialRisk [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ z, f_loss z ∂μ ≤ adversarialRisk f_loss μ lam := by
  have h := le_adversarialRisk_of_memLp hf hμ hlam hμ
  rw [wassDist2Sq_def, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist] at h
  simpa using h

end DroObjectives

/-! ### 5. Measurable Selection, Duality, and Empirical Case (Appendix A) -/

section AppendixA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proposition A.1 (`\label{prop:measurability_Tstar}`, pointwise): `adversarialMaximizers` is
nonempty, closed, and contained in `Metric.closedBall zhat (L_z / lam)`. -/
theorem adversarialMaximizers_nonempty_isClosed {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam) (zhat : E) :
    (adversarialMaximizers f_loss lam zhat).Nonempty ∧
      IsClosed (adversarialMaximizers f_loss lam zhat) ∧
      adversarialMaximizers f_loss lam zhat ⊆ Metric.closedBall zhat ((L_z : ℝ) / lam) := by
  let R : ℝ := (L_z : ℝ) / lam
  have hR : 0 ≤ R := by positivity
  have hcont : Continuous (droDualObjective f_loss lam zhat) :=
    hf.continuous.sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_closedBall zhat R).exists_isMaxOn
    ⟨zhat, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  have hz₀_global : z₀ ∈ adversarialMaximizers f_loss lam zhat := by
    rw [mem_adversarialMaximizers_iff]; intro w
    by_cases hw : w ∈ Metric.closedBall zhat R
    · exact hz₀_max hw
    · have hlt : droDualObjective f_loss lam zhat w < droDualObjective f_loss lam zhat zhat := by
        by_contra hle; push Not at hle
        exact hw (mem_closedBall_iff_norm.2 (norm_sub_le_of_le_droDualObjective hf hlam hle))
      exact hlt.le.trans (hz₀_max (Metric.mem_closedBall_self hR))
  have hclosed : IsClosed (adversarialMaximizers f_loss lam zhat) := by
    rw [show adversarialMaximizers f_loss lam zhat = ⋂ w : E,
      { z : E | droDualObjective f_loss lam zhat w ≤ droDualObjective f_loss lam zhat z } by
      ext z; simp [mem_adversarialMaximizers_iff]]
    exact isClosed_iInter fun w ↦ isClosed_le continuous_const hcont
  refine ⟨⟨z₀, hz₀_global⟩, hclosed, fun z hz ↦ mem_closedBall_iff_norm.2
    (norm_sub_le_of_le_droDualObjective hf hlam (mem_adversarialMaximizers_iff.1 hz zhat))⟩

/-- Proposition A.1: existence of a Borel-measurable
selector `Tstar : E → E` into `adversarialMaximizers f_loss lam`. -/
theorem exists_measurable_adversarialSelector [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Tstar : E → E, Measurable Tstar ∧
      ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat := by
  let R : ℝ := (L_z : ℝ) / lam; have hR : 0 ≤ R := by positivity
  let Γ : E → Set E := fun _ ↦ Metric.closedBall (0 : E) R
  let F : E → E → ℝ := fun zhat w ↦ droDualObjective f_loss lam zhat (zhat + w)
  have hΓ : MeasureTheory.IsContinuousCorrespondence Γ :=
    ⟨fun _ ↦ ⟨0, Metric.mem_closedBall_self hR⟩, fun _ ↦ isCompact_closedBall 0 R,
      UpperHemicontinuous.const, LowerHemicontinuous.const⟩
  have hF_cont : Continuous (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : E × E ↦ f_loss (p.1 + p.2) - lam * ‖p.2‖ ^ 2 :=
      funext fun ⟨zhat, w⟩ ↦ by simp [F, droDualObjective, add_sub_cancel_left]
    rw [heq]
    exact (hf.continuous.comp (continuous_fst.add continuous_snd)).sub
      (continuous_const.mul (continuous_snd.norm.pow 2))
  obtain ⟨σ, hσ_meas, hσ_mem, -, -⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence hΓ hF_cont
  refine ⟨fun zhat ↦ zhat + σ zhat, measurable_id.add hσ_meas, fun zhat ↦ ?_⟩
  rw [mem_adversarialMaximizers_iff]; intro w
  by_cases hw : w - zhat ∈ Metric.closedBall (0 : E) R
  · have hm := (MeasureTheory.mem_argmaxCorrespondence_iff.1 (hσ_mem zhat)).2 hw
    simpa [F, add_sub_cancel] using hm
  · have hlt : droDualObjective f_loss lam zhat w < droDualObjective f_loss lam zhat zhat := by
      by_contra hle; push Not at hle
      exact hw (mem_closedBall_zero_iff.2 (norm_sub_le_of_le_droDualObjective hf hlam hle))
    have h0 : droDualObjective f_loss lam zhat zhat ≤
        droDualObjective f_loss lam zhat (zhat + σ zhat) := by
      simpa [F] using (MeasureTheory.mem_argmaxCorrespondence_iff.1 (hσ_mem zhat)).2
        (Metric.mem_closedBall_self hR)
    exact hlt.le.trans h0

/-- Any `μ`-a.e. measurable selector into `adversarialMaximizers` lies in `L²(μ)`. -/
theorem memLp_of_forall_mem_adversarialMaximizers [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) {Tstar : E → E}
    (hT_meas : AEMeasurable Tstar μ)
    (hT : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat) : MemLp Tstar 2 μ := by
  have hsub : MemLp (fun zhat ↦ Tstar zhat - zhat) 2 μ :=
    MemLp.of_bound ((hT_meas.sub aemeasurable_id).aestronglyMeasurable) ((L_z : ℝ) / lam)
      (.of_forall fun zhat ↦ norm_sub_le_of_le_droDualObjective hf hlam
        (mem_adversarialMaximizers_iff.1 (hT zhat) zhat))
  convert hsub.add hμ using 1; ext zhat; simp

private lemma integrable_droDualObjective_parts {E' : Type*} [NormedAddCommGroup E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    {f_loss : E' → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {μ : Measure E'}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : E' → E'} (hT : MemLp T 2 μ) :
    Integrable (fun zhat ↦ f_loss (T zhat)) μ ∧
      Integrable (fun zhat ↦ ‖T zhat - zhat‖ ^ 2) μ := by
  have hTaem := hT.aestronglyMeasurable.aemeasurable
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hTaem).2
    inferInstance
  exact ⟨(integrable_of_lipschitzWith_memLp_two hf (memLp_map_of_memLp hT)).comp_aemeasurable hTaem,
    (memLp_two_iff_integrable_sq_norm (hT.aestronglyMeasurable.sub
      aestronglyMeasurable_id)).1 (hT.sub hμ)⟩

/-- Proposition A.2: measurable selector `Tstar`
gives `MemLp Tstar 2 μ`, dual integral equality, pushforward attainment, and optimal coupling
`(TauCeti.graphPlan Tstar μ).map Prod.swap`. -/
theorem adversarialRisk_eq_integral_of_selector [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {Tstar : E → E}
    (hT_meas : Measurable Tstar)
    (hT : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat) :
    MemLp Tstar 2 μ ∧
      adversarialRisk f_loss μ lam =
        ∫ zhat, droDualObjective f_loss lam zhat (Tstar zhat) ∂μ ∧
      (∫ z, f_loss z ∂(μ.map Tstar)) - lam * wassDist2Sq (μ.map Tstar) μ =
        adversarialRisk f_loss μ lam ∧
      TauCeti.IsOptimalCoupling (fun p : E × E ↦ edist p.1 p.2 ^ (2 : ℝ))
        ((TauCeti.graphPlan Tstar μ).map Prod.swap) (μ.map Tstar) μ := by
  have hTaem : AEMeasurable Tstar μ := hT_meas.aemeasurable
  have hT_lp := memLp_of_forall_mem_adversarialMaximizers hf hlam hμ hTaem hT
  have hT_map_lp := memLp_map_of_memLp hT_lp
  let _ : IsProbabilityMeasure (μ.map Tstar) :=
    (Measure.isProbabilityMeasure_map_iff hTaem).2 inferInstance
  obtain ⟨hint_f, hint_sq⟩ := integrable_droDualObjective_parts hf hμ hT_lp
  have hint_dual : Integrable (fun zhat ↦ droDualObjective f_loss lam zhat (Tstar zhat)) μ :=
    hint_f.sub (hint_sq.const_mul lam)
  have hcoupl := (TauCeti.isCoupling_graphPlan_map hTaem).swap
  have hW_le : wassDist2Sq (μ.map Tstar) μ ≤ ∫ zhat, ‖Tstar zhat - zhat‖ ^ 2 ∂μ := by
    have hle := wassDist2Sq_le_integral hT_map_lp hμ hcoupl
    rw [integral_swap_graphPlan_norm_sub_sq hTaem] at hle
    simpa only [norm_sub_rev] using hle
  have hlow : ∫ zhat, droDualObjective f_loss lam zhat (Tstar zhat) ∂μ ≤
      (∫ z, f_loss z ∂(μ.map Tstar)) - lam * wassDist2Sq (μ.map Tstar) μ := by
    rw [integral_map hTaem hf.continuous.aestronglyMeasurable]
    have hsub := integral_sub hint_f (hint_sq.const_mul lam)
    change ∫ zhat, droDualObjective f_loss lam zhat (Tstar zhat) ∂μ = _ at hsub
    rw [hsub, integral_const_mul]; linarith [mul_le_mul_of_nonneg_left hW_le hlam.le]
  have hpush_le := le_adversarialRisk_of_memLp hf hμ hlam hT_map_lp
  have hupp : adversarialRisk f_loss μ lam ≤
      ∫ zhat, droDualObjective f_loss lam zhat (Tstar zhat) ∂μ := by
    refine csSup_le ⟨_, μ, ‹_›, hμ, rfl⟩ ?_
    rintro _ ⟨ν, hν_prob, hν, rfl⟩
    obtain ⟨γ, hγ, hγ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      two_ne_zero ENNReal.ofNat_ne_top ν μ ⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩
    let _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
    have hint_γ_fst := hγ.integrable_comp_fst (integrable_of_lipschitzWith_memLp_two hf hν)
    have hint_γ_sq := integrable_norm_sub_sq_of_isCoupling hγ hν hμ
    have hint_γ_snd := hγ.integrable_comp_snd hint_dual
    have hW_eq : wassDist2Sq ν μ = ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂γ := by
      have hpow := congrArg (fun x : ℝ≥0∞ ↦ (x ^ (2 : ℝ)).toReal) hγ_eq
      rw [eLpNorm_edist_two_sq hγ hν hμ,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ENNReal.rpow_two, ENNReal.toReal_pow] at hpow
      exact hpow.symm
    have hmono := integral_mono (hint_γ_fst.sub (hint_γ_sq.const_mul lam)) hint_γ_snd
      (fun p ↦ mem_adversarialMaximizers_iff.1 (hT p.2) p.1)
    have hsub := integral_sub hint_γ_fst (hint_γ_sq.const_mul lam)
    change (∫ p : E × E, f_loss p.1 - lam * ‖p.1 - p.2‖ ^ 2 ∂γ) ≤ _ at hmono
    change (∫ p : E × E, f_loss p.1 - lam * ‖p.1 - p.2‖ ^ 2 ∂γ) = _ at hsub
    rw [hsub, integral_const_mul, hγ.integral_comp_fst hf.continuous.aestronglyMeasurable,
      hγ.integral_comp_snd hint_dual.aestronglyMeasurable, ← hW_eq] at hmono
    exact hmono
  have hF_eq : adversarialRisk f_loss μ lam =
      ∫ zhat, droDualObjective f_loss lam zhat (Tstar zhat) ∂μ :=
    le_antisymm hupp (hlow.trans hpush_le)
  have hpush_eq : (∫ z, f_loss z ∂(μ.map Tstar)) - lam * wassDist2Sq (μ.map Tstar) μ =
      adversarialRisk f_loss μ lam := le_antisymm hpush_le (hF_eq ▸ hlow)
  have hgap_eq : mongeGap μ Tstar = 0 := by
    have hsub := integral_sub hint_f (hint_sq.const_mul lam)
    change ∫ zhat, droDualObjective f_loss lam zhat (Tstar zhat) ∂μ = _ at hsub
    rw [integral_const_mul] at hsub
    have heq_mul : lam * (∫ zhat, ‖Tstar zhat - zhat‖ ^ 2 ∂μ) =
        lam * wassDist2Sq (μ.map Tstar) μ := by
      have h1 := hF_eq.symm.trans hpush_eq.symm
      rw [hsub, integral_map hT_meas.aemeasurable hf.continuous.aestronglyMeasurable] at h1
      linarith
    rw [mongeGap_def, ← mul_left_cancel₀ hlam.ne' heq_mul]
    simp only [norm_sub_rev, sub_self]
  exact ⟨hT_lp, hF_eq, hpush_eq, (mongeGap_eq_zero_iff_isOptimalCoupling hμ hT_lp).1 hgap_eq⟩

/-- Pointwise-supremum dual identity. -/
theorem adversarialRisk_eq_integral_iSup [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    adversarialRisk f_loss μ lam = ∫ zhat, ⨆ z : E, droDualObjective f_loss lam zhat z ∂μ := by
  obtain ⟨Tstar, hT_meas, hT_opt⟩ := exists_measurable_adversarialSelector hf hlam
  rw [(adversarialRisk_eq_integral_of_selector hf hlam μ hμ hT_meas hT_opt).2.1]
  refine integral_congr_ae (.of_forall fun zhat ↦ ?_); dsimp only
  exact le_antisymm
    (le_ciSup ⟨_, Set.forall_mem_range.2 (droDualObjective_le_quadratic_bound hf hlam zhat)⟩
      (Tstar zhat))
    (ciSup_le fun w ↦ mem_adversarialMaximizers_iff.1 (hT_opt zhat) w)

/-- Remark A.3: empirical dual formula and attainment without
measurable selection. -/
theorem empirical_adversarialRisk_eq [MeasurableSpace E] [BorelSpace E] {f_loss : E → ℝ}
    {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} [NeZero N]
    (zhat zstar : Fin N → E)
    (hzstar : ∀ i : Fin N, zstar i ∈ adversarialMaximizers f_loss lam (zhat i)) :
    let μ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure E)
    let νstar : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype zstar : Measure E)
    adversarialRisk f_loss μ lam =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⨆ z : E, droDualObjective f_loss lam (zhat i) z ∧
      adversarialRisk f_loss μ lam =
        (N : ℝ)⁻¹ * ∑ i : Fin N, droDualObjective f_loss lam (zhat i) (zstar i) ∧
      (∫ z, f_loss z ∂νstar) - lam * wassDist2Sq νstar μ = adversarialRisk f_loss μ lam := by
  classical
  intro μ νstar
  let _ : IsProbabilityMeasure μ := inferInstance
  have hμ := memLp_empirical zhat
  have hνstar := memLp_empirical zstar
  have hiSup_eq : ∀ i : Fin N, (⨆ z : E, droDualObjective f_loss lam (zhat i) z) =
      droDualObjective f_loss lam (zhat i) (zstar i) := fun i ↦
    le_antisymm (ciSup_le fun w ↦ mem_adversarialMaximizers_iff.1 (hzstar i) w)
      (le_ciSup ⟨_, Set.forall_mem_range.2 (droDualObjective_le_quadratic_bound hf hlam (zhat i))⟩
        (zstar i))
  let s : Finset E := Finset.univ.image zhat
  let g : E → ℝ := fun x ↦ ⨆ z : E, droDualObjective f_loss lam x z
  let ψ : E → ℝ := fun x ↦ (∑ y ∈ s, Set.indicator {y} (fun _ ↦ g y) x) +
    Set.indicator (s : Set E)ᶜ f_loss x
  have hψ_meas : Measurable ψ :=
    (Finset.measurable_sum s fun y _ ↦ measurable_const.indicator (measurableSet_singleton y)).add
      (hf.continuous.measurable.indicator s.measurableSet.compl)
  have hψ_on : ∀ x ∈ s, ψ x = g x := fun x hx ↦ by
    simp only [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), add_zero]
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy]) (fun h ↦ absurd hx h)]
    simp
  have hψ_int : Integrable ψ μ :=
    (integrable_finsetSum s fun y _ ↦
      (integrable_const (g y)).indicator (measurableSet_singleton y)).add
      ((integrable_of_lipschitzWith_memLp_two hf hμ).indicator s.measurableSet.compl)
  have hψ_μ : ∫ x, ψ x ∂μ = (N : ℝ)⁻¹ * ∑ i : Fin N, droDualObjective f_loss lam (zhat i)
      (zstar i) := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hψ_meas.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hψ_on _ (Finset.mem_image_of_mem zhat (Finset.mem_univ i))]
    exact hiSup_eq i
  have hupp : adversarialRisk f_loss μ lam ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, droDualObjective f_loss lam (zhat i) (zstar i) := by
    rw [← hψ_μ]
    refine csSup_le ⟨_, μ, inferInstance, hμ, rfl⟩ ?_
    rintro _ ⟨ν, hν_prob, hν, rfl⟩
    obtain ⟨γ, hγ, hγ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      two_ne_zero ENNReal.ofNat_ne_top ν μ ⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩
    let _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
    have hint_γ_fst := hγ.integrable_comp_fst (integrable_of_lipschitzWith_memLp_two hf hν)
    have hint_γ_sq := integrable_norm_sub_sq_of_isCoupling hγ hν hμ
    have hint_γ_snd := hγ.integrable_comp_snd hψ_int
    have h_ae_γ : ∀ᵐ p : E × E ∂γ, p.2 ∈ (s : Set E) := by
      rw [ae_iff, show {p : E × E | ¬ p.2 ∈ (s : Set E)} = Prod.snd ⁻¹' (s : Set E)ᶜ from rfl,
        ← Measure.snd_apply s.measurableSet.compl, hγ.snd_eq,
        show (s : Set E)ᶜ = {z : E | ¬ z ∈ (s : Set E)} from rfl, ← ae_iff]
      exact (ae_mem_range_empirical zhat).mono fun z hz ↦ by simpa [s] using hz
    have hmono := integral_mono_ae (hint_γ_fst.sub (hint_γ_sq.const_mul lam)) hint_γ_snd
      (h_ae_γ.mono fun p hp ↦ by
        change f_loss p.1 - lam * ‖p.1 - p.2‖ ^ 2 ≤ ψ p.2
        rw [hψ_on p.2 hp]
        exact le_ciSup ⟨_, Set.forall_mem_range.2 (droDualObjective_le_quadratic_bound hf hlam p.2)⟩
          p.1)
    have hW_eq : wassDist2Sq ν μ = ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂γ := by
      have hpow := congrArg (fun x : ℝ≥0∞ ↦ (x ^ (2 : ℝ)).toReal) hγ_eq
      rw [eLpNorm_edist_two_sq hγ hν hμ,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ENNReal.rpow_two, ENNReal.toReal_pow] at hpow
      exact hpow.symm
    have hsub := integral_sub hint_γ_fst (hint_γ_sq.const_mul lam)
    change (∫ p : E × E, f_loss p.1 - lam * ‖p.1 - p.2‖ ^ 2 ∂γ) ≤ _ at hmono
    change (∫ p : E × E, f_loss p.1 - lam * ‖p.1 - p.2‖ ^ 2 ∂γ) = _ at hsub
    rw [hsub, integral_const_mul, hγ.integral_comp_fst hf.continuous.aestronglyMeasurable,
      hγ.integral_comp_snd hψ_meas.aestronglyMeasurable, ← hW_eq] at hmono
    exact hmono
  let γ : Measure (E × E) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ (zstar i, zhat i)) :
      Measure (E × E))
  have hγ : TauCeti.IsCoupling γ νstar μ :=
    ⟨map_empirical_toMeasure (fun i : Fin N ↦ (zstar i, zhat i)) measurable_fst,
     map_empirical_toMeasure (fun i : Fin N ↦ (zstar i, zhat i)) measurable_snd⟩
  have hW_le := wassDist2Sq_le_integral hνstar hμ hγ
  have hγ_sq : ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂γ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖zstar i - zhat i‖ ^ 2 := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (by fun_prop : StronglyMeasurable fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2),
      Fintype.card_fin, smul_eq_mul]
  have hν_int : ∫ z, f_loss z ∂νstar = (N : ℝ)⁻¹ * ∑ i : Fin N, f_loss (zstar i) := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hf.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  have hlow : (N : ℝ)⁻¹ * ∑ i : Fin N, droDualObjective f_loss lam (zhat i) (zstar i) ≤
      (∫ z, f_loss z ∂νstar) - lam * wassDist2Sq νstar μ := by
    rw [hν_int]
    have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, droDualObjective f_loss lam (zhat i) (zstar i) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, f_loss (zstar i) -
          lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖zstar i - zhat i‖ ^ 2) := by
      simp only [droDualObjective, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsum, ← hγ_sq]; linarith [mul_le_mul_of_nonneg_left hW_le hlam.le]
  have hF_star : adversarialRisk f_loss μ lam =
      (N : ℝ)⁻¹ * ∑ i : Fin N, droDualObjective f_loss lam (zhat i) (zstar i) :=
    le_antisymm hupp (hlow.trans (le_adversarialRisk_of_memLp hf hμ hlam hνstar))
  have hF_avg : adversarialRisk f_loss μ lam =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ⨆ z : E, droDualObjective f_loss lam (zhat i) z := by
    rw [hF_star]; simp_rw [hiSup_eq]
  exact ⟨hF_avg, hF_star,
    le_antisymm (le_adversarialRisk_of_memLp hf hμ hlam hνstar) (hF_star ▸ hlow)⟩

end AppendixA

/-! ### 6. Section 3 Convergence, Wasteful Transport, and Cyclical Monotonicity -/

section Section3

variable {P E : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Projected gradient descent iterate `θ_{t+1} = Proj_Θ(θ_t - α g_t)` using inexact gradient
`g_t = E_μ[∇_θ f(θ_t, T_t(Z))]`. -/
def pgdIter (Θ : Set P) (gθ : P → E → P) (μ : Measure E) (T : ℕ → E → E)
    (α : ℝ) (θ₀ : P) : ℕ → P
  | 0 => θ₀
  | t + 1 => Optimization.metricProj Θ
      (pgdIter Θ gθ μ T α θ₀ t - α • ∫ zhat, gθ (pgdIter Θ gθ μ T α θ₀ t) (T t zhat) ∂μ)

/-- Average of the first `H` projected gradient descent iterates. -/
def pgdAvg (θ_seq : ℕ → P) (H : ℕ) : P := ((H : ℝ)⁻¹) • ∑ t ∈ Finset.range H, θ_seq t

omit [CompleteSpace P] [InnerProductSpace ℝ E] in
/-- Convexity of `θ ↦ adversarialRisk (f θ) μ lam` on `Θ`. -/
theorem convexOn_adversarialRisk [BorelSpace E] [SecondCountableTopology E]
    {Θ : Set P} (hΘ_conv : Convex ℝ Θ) {f : P → E → ℝ}
    (hf_conv : ∀ z : E, ConvexOn ℝ Θ (fun θ ↦ f θ z))
    (hf_lip : ∀ θ ∈ Θ, ∃ L_z : ℝ≥0, LipschitzWith L_z (f θ))
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ Θ (fun θ ↦ adversarialRisk (f θ) μ lam) := by
  refine ⟨hΘ_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨_, hL_θ⟩ := hf_lip (a • θ₁ + b • θ₂) (hΘ_conv hθ₁ hθ₂ ha hb hab)
  obtain ⟨_, hL₁⟩ := hf_lip θ₁ hθ₁
  obtain ⟨_, hL₂⟩ := hf_lip θ₂ hθ₂
  refine csSup_le ⟨_, μ, ‹_›, hμ, rfl⟩ ?_
  rintro _ ⟨ν, hν_prob, hν, rfl⟩
  have hi := integrable_of_lipschitzWith_memLp_two hL_θ hν
  have hi₁ := integrable_of_lipschitzWith_memLp_two hL₁ hν
  have hi₂ := integrable_of_lipschitzWith_memLp_two hL₂ hν
  have hmono := integral_mono hi ((hi₁.const_mul a).add (hi₂.const_mul b)) fun z ↦ by
    simpa [smul_eq_mul] using (hf_conv z).2 hθ₁ hθ₂ ha hb hab
  change ∫ z, f (a • θ₁ + b • θ₂) z ∂ν ≤ ∫ z, (a * f θ₁ z + b * f θ₂ z) ∂ν at hmono
  rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul,
    integral_const_mul] at hmono
  have h₁ := le_adversarialRisk_of_memLp hL₁ hμ hlam hν
  have h₂ := le_adversarialRisk_of_memLp hL₂ hμ hlam hν
  have hlin : a * ((∫ z, f θ₁ z ∂ν) - lam * wassDist2Sq ν μ) +
      b * ((∫ z, f θ₂ z ∂ν) - lam * wassDist2Sq ν μ) =
      a * ∫ z, f θ₁ z ∂ν + b * ∫ z, f θ₂ z ∂ν - lam * wassDist2Sq ν μ := by
    calc a * ((∫ z, f θ₁ z ∂ν) - lam * wassDist2Sq ν μ) +
          b * ((∫ z, f θ₂ z ∂ν) - lam * wassDist2Sq ν μ)
        = a * ∫ z, f θ₁ z ∂ν + b * ∫ z, f θ₂ z ∂ν - (a + b) * (lam * wassDist2Sq ν μ) := by
          ring
      _ = a * ∫ z, f θ₁ z ∂ν + b * ∫ z, f θ₂ z ∂ν - lam * wassDist2Sq ν μ := by
          rw [hab, one_mul]
  simp only [smul_eq_mul] at *; nlinarith

omit [InnerProductSpace ℝ E] in
/-- Inexact `ε`-subgradient inequality. -/
theorem eps_subgradient_adversarialRisk [BorelSpace E] [SecondCountableTopology E]
    {Θ : Set P} {f : P → E → ℝ} {gθ : P → E → P}
    (hf_conv : ∀ z : E, ConvexOn ℝ Θ (fun θ ↦ f θ z))
    (hg_diff : ∀ θ ∈ Θ, ∀ z : E, HasGradientAt (fun θ' ↦ f θ' z) (gθ θ z) θ)
    {L_θ : ℝ} (hg_bdd : ∀ θ ∈ Θ, ∀ z : E, ‖gθ θ z‖ ≤ L_θ)
    (hf_lip : ∀ θ ∈ Θ, ∃ L_z : ℝ≥0, LipschitzWith L_z (f θ))
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam)
    {θ_t θ : P} (hθ_t : θ_t ∈ Θ) (hθ : θ ∈ Θ) {T_t : E → E} (hT : MemLp T_t 2 μ)
    (hg_meas : AEStronglyMeasurable (fun zhat ↦ gθ θ_t (T_t zhat)) μ) :
    adversarialRisk (f θ_t) μ lam + ⟪∫ zhat, gθ θ_t (T_t zhat) ∂μ, θ - θ_t⟫ -
        adversarialError (f θ_t) μ lam T_t ≤ adversarialRisk (f θ) μ lam := by
  have hTaem := hT.aestronglyMeasurable.aemeasurable
  let _ : IsProbabilityMeasure (μ.map T_t) := (Measure.isProbabilityMeasure_map_iff hTaem).2
    inferInstance
  obtain ⟨_, hL_zt⟩ := hf_lip θ_t hθ_t
  obtain ⟨_, hL_z⟩ := hf_lip θ hθ
  obtain ⟨hf_t, hsq⟩ := integrable_droDualObjective_parts hL_zt hμ hT
  obtain ⟨hf_θ, _⟩ := integrable_droDualObjective_parts hL_z hμ hT
  have hint_g : Integrable (fun zhat ↦ gθ θ_t (T_t zhat)) μ :=
    Integrable.of_bound hg_meas L_θ (.of_forall fun zhat ↦ hg_bdd θ_t hθ_t (T_t zhat))
  have hint_in := hint_g.inner_const (𝕜 := ℝ) (θ - θ_t)
  have hpt : ∀ zhat : E,
      droDualObjective (f θ_t) lam zhat (T_t zhat) + ⟪gθ θ_t (T_t zhat), θ - θ_t⟫ ≤
        droDualObjective (f θ) lam zhat (T_t zhat) := fun zhat ↦ by
    have hsub := StrongConvexOn.add_add_le_of_hasFDerivWithinAt
      (strongConvexOn_zero.2 (hf_conv (T_t zhat))) hθ_t hθ
      (hg_diff θ_t hθ_t (T_t zhat)).hasFDerivAt.hasFDerivWithinAt
    simp only [droDualObjective, zero_div, zero_mul, add_zero,
      InnerProductSpace.toDual_apply_apply] at hsub ⊢; linarith
  have hmono := integral_mono ((hf_t.sub (hsq.const_mul lam)).add hint_in)
    (hf_θ.sub (hsq.const_mul lam)) hpt
  have hadd := integral_add (hf_t.sub (hsq.const_mul lam)) hint_in
  change (∫ zhat, droDualObjective (f θ_t) lam zhat (T_t zhat) +
    ⟪gθ θ_t (T_t zhat), θ - θ_t⟫ ∂μ) ≤
    (∫ zhat, droDualObjective (f θ) lam zhat (T_t zhat) ∂μ) at hmono
  change (∫ zhat, droDualObjective (f θ_t) lam zhat (T_t zhat) +
    ⟪gθ θ_t (T_t zhat), θ - θ_t⟫ ∂μ) =
    (∫ zhat, droDualObjective (f θ_t) lam zhat (T_t zhat) ∂μ) +
      ∫ zhat, ⟪gθ θ_t (T_t zhat), θ - θ_t⟫ ∂μ at hadd
  have hin_eq : ∫ zhat, ⟪gθ θ_t (T_t zhat), θ - θ_t⟫ ∂μ =
      ⟪∫ zhat, gθ θ_t (T_t zhat) ∂μ, θ - θ_t⟫ := by
    have hcomm : (fun zhat ↦ ⟪gθ θ_t (T_t zhat), θ - θ_t⟫) =
        fun zhat ↦ ⟪θ - θ_t, gθ θ_t (T_t zhat)⟫ := funext fun zhat ↦ real_inner_comm _ _
    rw [hcomm, integral_inner (𝕜 := ℝ) hint_g (θ - θ_t), real_inner_comm]
  have hupp_θ : ∫ zhat, droDualObjective (f θ) lam zhat (T_t zhat) ∂μ ≤
      adversarialRisk (f θ) μ lam := by
    have hcoupl := (TauCeti.isCoupling_graphPlan_map hTaem).swap
    have hW_le := wassDist2Sq_le_integral (memLp_map_of_memLp hT) hμ hcoupl
    rw [integral_swap_graphPlan_norm_sub_sq hTaem] at hW_le
    have hrev : ∫ z, ‖z - T_t z‖ ^ 2 ∂μ = ∫ zhat, ‖T_t zhat - zhat‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
    rw [hrev] at hW_le
    have hF_le := le_adversarialRisk_of_memLp hL_z hμ hlam (memLp_map_of_memLp hT)
    rw [integral_map hTaem hL_z.continuous.aestronglyMeasurable] at hF_le
    have hsub := integral_sub hf_θ (hsq.const_mul lam)
    change ∫ zhat, droDualObjective (f θ) lam zhat (T_t zhat) ∂μ =
      (∫ zhat, f θ (T_t zhat) ∂μ) - ∫ zhat, lam * ‖T_t zhat - zhat‖ ^ 2 ∂μ at hsub
    rw [hsub, integral_const_mul]; linarith [mul_le_mul_of_nonneg_left hW_le hlam.le]
  rw [hadd, hin_eq] at hmono; rw [adversarialError]; linarith

omit [InnerProductSpace ℝ E] in
/-- Proposition 3.2:
`lam * mongeGap μ T ≤ adversarialError f_loss μ lam T`. -/
theorem wasted_transport_bound [BorelSpace E] [SecondCountableTopology E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam)
    {T : E → E} (hT : MemLp T 2 μ) : lam * mongeGap μ T ≤ adversarialError f_loss μ lam T := by
  have hTaem := hT.aestronglyMeasurable.aemeasurable
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hTaem).2
    inferInstance
  obtain ⟨hint_f, hint_sq⟩ := integrable_droDualObjective_parts hf hμ hT
  have hF_ge := le_adversarialRisk_of_memLp hf hμ hlam (memLp_map_of_memLp hT)
  rw [integral_map hTaem hf.continuous.aestronglyMeasurable] at hF_ge
  have hsub := integral_sub hint_f (hint_sq.const_mul lam)
  change ∫ zhat, droDualObjective f_loss lam zhat (T zhat) ∂μ = _ at hsub
  rw [adversarialError, mongeGap_def, hsub, integral_const_mul]
  have hrev : ∫ z, ‖z - T z‖ ^ 2 ∂μ = ∫ zhat, ‖T zhat - zhat‖ ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  rw [hrev]; linarith

omit [InnerProductSpace ℝ E] in
/-- Extended-real form of `\label{prop:wasted_transport}` without `MemLp T 2 μ`. -/
theorem wasted_transport_bound_ereal [BorelSpace E] [SecondCountableTopology E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam) (T : E → E) :
    ((lam * mongeGap μ T : ℝ) : EReal) ≤ adversarialErrorEReal f_loss μ lam T := by
  by_cases hT : MemLp T 2 μ
  · rw [adversarialErrorEReal_of_memLp hT]
    exact EReal.coe_le_coe_iff.2 (wasted_transport_bound hf hμ hlam hT)
  · rw [adversarialErrorEReal_of_not_memLp hT]; exact le_top

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `adversarialError` under finite second moments. -/
theorem adversarialError_nonneg [BorelSpace E] [SecondCountableTopology E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf : LipschitzWith L_z f_loss) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam)
    {T : E → E} (hT : MemLp T 2 μ) : 0 ≤ adversarialError f_loss μ lam T :=
  (mul_nonneg hlam.le (mongeGap_nonneg hμ hT)).trans (wasted_transport_bound hf hμ hlam hT)

omit [InnerProductSpace ℝ E] in
/-- Proposition 3.1: convergence rate of inexact PGD. -/
theorem convex_bound_inexact [BorelSpace E] [SecondCountableTopology E]
    {Θ : Set P} (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    {f : P → E → ℝ} {gθ : P → E → P}
    (hf_conv : ∀ z : E, ConvexOn ℝ Θ (fun θ ↦ f θ z))
    (hg_diff : ∀ θ ∈ Θ, ∀ z : E, HasGradientAt (fun θ' ↦ f θ' z) (gθ θ z) θ)
    {L_θ : ℝ} (hLθ : 0 < L_θ) (hg_bdd : ∀ θ ∈ Θ, ∀ z : E, ‖gθ θ z‖ ≤ L_θ)
    (hf_lip : ∀ θ ∈ Θ, ∃ L_z : ℝ≥0, LipschitzWith L_z (f θ))
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {lam : ℝ} (hlam : 0 < lam)
    {H : ℕ} (hH : 0 < H) {θ₀ θ_star : P} (hθ₀ : θ₀ ∈ Θ) (hθ_star : θ_star ∈ Θ)
    {T : ℕ → E → E} (hT : ∀ t, MemLp (T t) 2 μ)
    (hg_meas : ∀ t, ∀ θ ∈ Θ, AEStronglyMeasurable (fun zhat ↦ gθ θ (T t zhat)) μ) :
    let α : ℝ := ‖θ₀ - θ_star‖ / (L_θ * Real.sqrt H)
    let θ_seq : ℕ → P := pgdIter Θ gθ μ T α θ₀
    adversarialRisk (f (pgdAvg θ_seq H)) μ lam - adversarialRisk (f θ_star) μ lam ≤
      L_θ * ‖θ₀ - θ_star‖ / Real.sqrt H +
        (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, adversarialError (f (θ_seq t)) μ lam (T t) := by
  intro α θ_seq
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have hθ_mem : ∀ t : ℕ, θ_seq t ∈ Θ := fun t ↦ by
    induction t with
    | zero => exact hθ₀
    | succ t _ => exact Optimization.metricProj_mem hΘ_ne hΘ_closed hΘ_conv _
  have herr_nonneg : ∀ t : ℕ, 0 ≤ adversarialError (f (θ_seq t)) μ lam (T t) := fun t ↦ by
    obtain ⟨_, hL_zt⟩ := hf_lip (θ_seq t) (hθ_mem t)
    exact adversarialError_nonneg hL_zt hμ hlam (hT t)
  by_cases h0 : θ₀ = θ_star
  · have hα : α = 0 := by simp [α, h0]
    have hconst : ∀ t : ℕ, θ_seq t = θ_star := fun t ↦ by
      induction t with
      | zero => exact h0
      | succ t ih =>
          change Optimization.metricProj Θ (θ_seq t - α • _) = θ_star
          rw [ih, hα, zero_smul, sub_zero, Optimization.metricProj_eq_self hθ_star]
    have havg : pgdAvg θ_seq H = θ_star := by
      rw [pgdAvg, Finset.sum_congr rfl fun t _ ↦ hconst t, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hH_pos.ne', one_smul]
    rw [havg, sub_self, h0, sub_self, norm_zero, mul_zero, zero_div, zero_add]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ herr_nonneg t)
  · have hnorm_pos : 0 < ‖θ₀ - θ_star‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
    have hsqrt_pos : 0 < Real.sqrt H := Real.sqrt_pos.2 hH_pos
    have hα_pos : 0 < α := div_pos hnorm_pos (mul_pos hLθ hsqrt_pos)
    have hstep : ∀ t : ℕ, adversarialRisk (f (θ_seq t)) μ lam - adversarialRisk (f θ_star) μ lam ≤
        (‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2) / (2 * α) +
          α * L_θ ^ 2 / 2 + adversarialError (f (θ_seq t)) μ lam (T t) := fun t ↦ by
      let g_t : P := ∫ zhat, gθ (θ_seq t) (T t zhat) ∂μ
      have hg_norm : ‖g_t‖ ≤ L_θ := by
        have hint := Integrable.of_bound (hg_meas t (θ_seq t) (hθ_mem t)) L_θ
          (.of_forall fun zhat ↦ hg_bdd (θ_seq t) (hθ_mem t) (T t zhat))
        calc ‖g_t‖ ≤ ∫ zhat, ‖gθ (θ_seq t) (T t zhat)‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : E, L_θ ∂μ :=
              integral_mono hint.norm (integrable_const L_θ)
                fun zhat ↦ hg_bdd (θ_seq t) (hθ_mem t) (T t zhat)
          _ = L_θ := by simp
      have hsub := eps_subgradient_adversarialRisk hf_conv hg_diff hg_bdd hf_lip hμ hlam
        (hθ_mem t) hθ_star (hT t) (hg_meas t (θ_seq t) (hθ_mem t))
      have hproj : ‖θ_seq (t + 1) - θ_star‖ ≤ ‖(θ_seq t - θ_star) - α • g_t‖ := by
        have h1 := (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul
          (θ_seq t - α • g_t) θ_star
        rw [Optimization.metricProj_eq_self hθ_star, NNReal.coe_one, one_mul, dist_eq_norm,
          dist_eq_norm] at h1
        simpa [θ_seq, pgdIter, g_t, sub_right_comm] using h1
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hproj 2
      have hrhs : ‖(θ_seq t - θ_star) - α • g_t‖ ^ 2 ≤
          ‖θ_seq t - θ_star‖ ^ 2 - 2 * α * ⟪g_t, θ_seq t - θ_star⟫ + α ^ 2 * L_θ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα_pos.le,
          mul_pow, real_inner_comm]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hg_norm 2, sq_nonneg α]
      have hsq := hsq1.trans hrhs
      have hinner_eq : ⟪g_t, θ_seq t - θ_star⟫ = -⟪g_t, θ_star - θ_seq t⟫ := by
        rw [show θ_seq t - θ_star = -(θ_star - θ_seq t) by abel, inner_neg_right]
      have hmul : 2 * α * (adversarialRisk (f (θ_seq t)) μ lam -
          adversarialRisk (f θ_star) μ lam - adversarialError (f (θ_seq t)) μ lam (T t)) ≤
          ‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2 + α ^ 2 * L_θ ^ 2 := by
        nlinarith [hsub, hsq, hinner_eq]
      have hdiv := div_le_div_of_nonneg_right hmul (mul_pos two_pos hα_pos).le
      have heq1 : (2 * α * (adversarialRisk (f (θ_seq t)) μ lam -
          adversarialRisk (f θ_star) μ lam - adversarialError (f (θ_seq t)) μ lam (T t))) /
          (2 * α) = adversarialRisk (f (θ_seq t)) μ lam - adversarialRisk (f θ_star) μ lam -
          adversarialError (f (θ_seq t)) μ lam (T t) := by field_simp [hα_pos.ne']
      have heq2 : (‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2 + α ^ 2 * L_θ ^ 2) /
          (2 * α) = (‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2) / (2 * α) +
          α * L_θ ^ 2 / 2 := by field_simp [hα_pos.ne']
      linarith
    have hsum_step : ∑ t ∈ Finset.range H,
        (adversarialRisk (f (θ_seq t)) μ lam - adversarialRisk (f θ_star) μ lam) ≤
        ‖θ₀ - θ_star‖ ^ 2 / (2 * α) + (H : ℝ) * (α * L_θ ^ 2 / 2) +
          ∑ t ∈ Finset.range H, adversarialError (f (θ_seq t)) μ lam (T t) := by
      calc ∑ t ∈ Finset.range H,
              (adversarialRisk (f (θ_seq t)) μ lam - adversarialRisk (f θ_star) μ lam)
          ≤ ∑ t ∈ Finset.range H, ((‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2) /
              (2 * α) + α * L_θ ^ 2 / 2 + adversarialError (f (θ_seq t)) μ lam (T t)) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
        _ = (∑ t ∈ Finset.range H, (‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2)) /
              (2 * α) + (H : ℝ) * (α * L_θ ^ 2 / 2) +
              ∑ t ∈ Finset.range H, adversarialError (f (θ_seq t)) μ lam (T t) := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ‖θ₀ - θ_star‖ ^ 2 / (2 * α) + (H : ℝ) * (α * L_θ ^ 2 / 2) +
              ∑ t ∈ Finset.range H, adversarialError (f (θ_seq t)) μ lam (T t) := by
            have htel : ∑ t ∈ Finset.range H,
                (‖θ_seq t - θ_star‖ ^ 2 - ‖θ_seq (t + 1) - θ_star‖ ^ 2) =
                ‖θ₀ - θ_star‖ ^ 2 - ‖θ_seq H - θ_star‖ ^ 2 := by
              simpa [θ_seq, pgdIter] using
                Finset.sum_range_sub' (fun t ↦ ‖θ_seq t - θ_star‖ ^ 2) H
            rw [htel]; gcongr; exact sub_le_self _ (sq_nonneg _)
    have hjensen : adversarialRisk (f (pgdAvg θ_seq H)) μ lam ≤
        (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, adversarialRisk (f (θ_seq t)) μ lam := by
      have hj := (convexOn_adversarialRisk hΘ_conv hf_conv hf_lip hμ hlam).map_sum_le
        (t := Finset.range H) (w := fun _ ↦ (H : ℝ)⁻¹) (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hH_pos.ne'])
        (fun t _ ↦ hθ_mem t)
      simp only [← Finset.smul_sum] at hj
      simpa [pgdAvg, smul_eq_mul, one_div, Finset.mul_sum] using hj
    have havg_sub : adversarialRisk (f (pgdAvg θ_seq H)) μ lam - adversarialRisk (f θ_star) μ lam ≤
        (1 / (H : ℝ)) * ∑ t ∈ Finset.range H,
          (adversarialRisk (f (θ_seq t)) μ lam - adversarialRisk (f θ_star) μ lam) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]; linarith
    have hbal : (1 / (H : ℝ)) * (‖θ₀ - θ_star‖ ^ 2 / (2 * α) + (H : ℝ) * (α * L_θ ^ 2 / 2)) =
        L_θ * ‖θ₀ - θ_star‖ / Real.sqrt H := by
      have hsqH := Real.sq_sqrt hH_pos.le
      dsimp only [α]
      field_simp [hLθ.ne', hH_pos.ne', hnorm_pos.ne', hsqrt_pos.ne']
      nlinarith [hsqH]
    calc adversarialRisk (f (pgdAvg θ_seq H)) μ lam - adversarialRisk (f θ_star) μ lam
        ≤ (1 / (H : ℝ)) * ∑ t ∈ Finset.range H,
            (adversarialRisk (f (θ_seq t)) μ lam - adversarialRisk (f θ_star) μ lam) := havg_sub
      _ ≤ (1 / (H : ℝ)) * (‖θ₀ - θ_star‖ ^ 2 / (2 * α) + (H : ℝ) * (α * L_θ ^ 2 / 2) +
            ∑ t ∈ Finset.range H, adversarialError (f (θ_seq t)) μ lam (T t)) :=
          mul_le_mul_of_nonneg_left hsum_step (by positivity)
      _ = L_θ * ‖θ₀ - θ_star‖ / Real.sqrt H +
            (1 / (H : ℝ)) * ∑ t ∈ Finset.range H, adversarialError (f (θ_seq t)) μ lam (T t) := by
          rw [mul_add, hbal]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
/-- Proposition 3.3: any map `Tstar` taking values in
`adversarialMaximizers f_loss lam zhat` everywhere is globally cyclically monotone. -/
theorem isCyclicallyMonotoneMap_of_forall_mem_adversarialMaximizers {f_loss : E → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {Tstar : E → E}
    (hT : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat) :
    IsCyclicallyMonotoneMap Tstar := by
  rw [isCyclicallyMonotoneMap_iff_norm_sq]; intro k zhat σ
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mem_adversarialMaximizers_iff.1 (hT (zhat i)) (Tstar (zhat (σ i)))
  simp only [droDualObjective, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [Equiv.sum_comp (σ : Fin k ≃ Fin k) fun j ↦ f_loss (Tstar (zhat j))] at hsum
  have hmul : lam * ∑ i : Fin k, ‖zhat i - Tstar (zhat i)‖ ^ 2 ≤
      lam * ∑ i : Fin k, ‖zhat i - Tstar (zhat (σ i))‖ ^ 2 := by
    have hr1 : ∑ i : Fin k, ‖zhat i - Tstar (zhat i)‖ ^ 2 =
        ∑ i : Fin k, ‖Tstar (zhat i) - zhat i‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
    have hr2 : ∑ i : Fin k, ‖zhat i - Tstar (zhat (σ i))‖ ^ 2 =
        ∑ i : Fin k, ‖Tstar (zhat (σ i)) - zhat i‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
    rw [hr1, hr2]; linarith
  exact le_of_mul_le_mul_left hmul hlam

/-- Corollary of `\label{prop:optimal_map_cm}`: any measurable maximizer selector has
`mongeGap μ Tstar = 0`. -/
theorem mongeGap_eq_zero_of_forall_mem_adversarialMaximizers [BorelSpace E]
    [SecondCountableTopology E] [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf : LipschitzWith L_z f_loss) {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {lam : ℝ} (hlam : 0 < lam) {Tstar : E → E} (hT_meas : AEMeasurable Tstar μ)
    (hT : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat) :
    mongeGap μ Tstar = 0 :=
  mongeGap_eq_zero_of_isCyclicallyMonotoneOn hμ
    (memLp_of_forall_mem_adversarialMaximizers hf hlam hμ hT_meas hT)
    (.of_forall fun _ ↦ mem_univ _)
    (isCyclicallyMonotoneMap_of_forall_mem_adversarialMaximizers hlam hT)

end Section3

/-! ### 7. Concrete Non-Vacuity Witness -/

section NonVacuity

private def nvBallLoss (θ z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪θ, TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 z⟫

private lemma nvBallLoss_lipschitz {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ ≤ 1) :
    LipschitzWith 1 (nvBallLoss θ) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hsub : nvBallLoss θ z - nvBallLoss θ w =
      ⟪θ, TauCeti.projClosedBall 0 1 z - TauCeti.projClosedBall 0 1 w⟫ := by
    simp only [nvBallLoss, inner_sub_right]
  rw [hsub]
  calc |⟪θ, TauCeti.projClosedBall 0 1 z - TauCeti.projClosedBall 0 1 w⟫|
      ≤ ‖θ‖ * ‖TauCeti.projClosedBall 0 1 z - TauCeti.projClosedBall 0 1 w‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖z - w‖ := mul_le_mul hθ
        (TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 zero_le_one z w) (norm_nonneg _)
        zero_le_one
    _ = ‖z - w‖ := one_mul _

private lemma nvBallLoss_convexOn (z : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun θ ↦ nvBallLoss θ z) :=
  ⟨convex_closedBall 0 1, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [nvBallLoss, inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]⟩

private lemma nvBallLoss_hasGradientAt (θ z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun θ' ↦ nvBallLoss θ' z) (TauCeti.projClosedBall 0 1 z) θ := by
  have heq : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ nvBallLoss θ' z) =
      fun θ' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.projClosedBall 0 1 z)) θ' :=
    funext fun θ' ↦ by
      simp only [nvBallLoss, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (TauCeti.projClosedBall 0 1 z)).hasFDerivAt

private lemma norm_toLp_unit_le_one (x : ℝ) (hx : x ^ 2 ≤ 1) :
    ‖WithLp.toLp (2 : ℝ≥0∞) ![x, 0]‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact hx

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)` with `Θ = closedBall 0 1`, bilinear-ball
loss `f θ z = ⟪θ, projClosedBall 0 1 z⟫`, two-point empirical measure `μ`, `lam = 1`, `L_θ = 1`,
`H = 2`, and `θ₀ ≠ θ_star`, all hypotheses of `convex_bound_inexact`,
`exists_measurable_adversarialSelector`, and `prop:optimal_map_cm` hold jointly. -/
theorem droFoundations_nonvacuity_witness :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ z ↦ ⟪θ, TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 z⟫
    let zhat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure (EuclideanSpace ℝ (Fin 2)))
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θ_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    θ₀ ∈ Θ ∧ θ_star ∈ Θ ∧ θ₀ ≠ θ_star ∧
      (∃ Tstar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), Measurable Tstar ∧
        (∀ z, Tstar z ∈ adversarialMaximizers (f θ₀) 1 z) ∧
        IsCyclicallyMonotoneMap Tstar ∧ mongeGap μ Tstar = 0) ∧
      (let gθ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun _ z ↦ TauCeti.projClosedBall 0 1 z
       let α : ℝ := ‖θ₀ - θ_star‖ / (1 * Real.sqrt 2)
       let θ_seq := pgdIter Θ gθ μ (fun _ z ↦ z) α θ₀
       adversarialRisk (f (pgdAvg θ_seq 2)) μ 1 - adversarialRisk (f θ_star) μ 1 ≤
         1 * ‖θ₀ - θ_star‖ / Real.sqrt 2 +
           (1 / (2 : ℝ)) * ∑ t ∈ Finset.range 2, adversarialError (f (θ_seq t)) μ 1 id) := by
  intro Θ f zhat μ θ₀ θ_star
  have hf_eq : f = nvBallLoss := rfl
  simp_rw [hf_eq]
  let _ : IsProbabilityMeasure μ := inferInstance
  have hθ₀ : θ₀ ∈ Θ := mem_closedBall_zero_iff.2 (norm_toLp_unit_le_one 1 (by norm_num))
  have hθ_star : θ_star ∈ Θ :=
    mem_closedBall_zero_iff.2 (norm_toLp_unit_le_one (-1) (by norm_num))
  have hne : θ₀ ≠ θ_star := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [θ₀, θ_star] at h0
  have hμ := memLp_empirical zhat
  have hf_lip : ∀ θ ∈ Θ, ∃ L_z : ℝ≥0, LipschitzWith L_z (f θ) := fun θ hθ ↦
    ⟨1, nvBallLoss_lipschitz (mem_closedBall_zero_iff.1 hθ)⟩
  obtain ⟨_, hL₀⟩ := hf_lip θ₀ hθ₀
  obtain ⟨Tstar, hT_meas, hT_opt⟩ := exists_measurable_adversarialSelector hL₀ one_pos
  have hg_bdd : ∀ θ ∈ Θ, ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 z‖ ≤ 1 := fun _ _ z ↦ by
    simpa only [sub_zero] using
      TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one z
  exact ⟨hθ₀, hθ_star, hne, ⟨Tstar, hT_meas, hT_opt,
      isCyclicallyMonotoneMap_of_forall_mem_adversarialMaximizers one_pos hT_opt,
      mongeGap_eq_zero_of_forall_mem_adversarialMaximizers hL₀ hμ one_pos hT_meas.aemeasurable
        hT_opt⟩,
    convex_bound_inexact ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1) nvBallLoss_convexOn (fun θ _ z ↦ nvBallLoss_hasGradientAt θ z)
      one_pos hg_bdd hf_lip hμ one_pos (H := 2) two_pos hθ₀ hθ_star (T := fun _ z ↦ z)
      (fun _ ↦ hμ) (fun _ _ _ ↦ (TauCeti.measurable_projClosedBall 0 1).aestronglyMeasurable)⟩

end NonVacuity

end Papers.arxiv_2609_31363

end
end
