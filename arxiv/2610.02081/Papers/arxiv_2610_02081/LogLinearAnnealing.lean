module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02081.VariationalWGF
public import Papers.arxiv_2610_02081.FokkerPlanckSpectral

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Log-Linear Annealing and Fokker--Planck Barrier-Transport Lower Bounds

Formalization under standard Lean axioms of the log-linear (geometric) annealing analysis on
`EuclideanSpace ℝ (Fin D)`, KL equilibration times and WGF--FODP stage equivalence, and direct
Fokker--Planck PDE barrier-transport lower bounds.

## Main declarations

* **Log-linear annealing schedule**:
  * `Papers.arxiv_2610_02081.annealedUnnormDensity`,
    `Papers.arxiv_2610_02081.annealedDensity`,
    `Papers.arxiv_2610_02081.log_annealedUnnormDensity`,
    `Papers.arxiv_2610_02081.integrable_annealedUnnormDensity`,
    `Papers.arxiv_2610_02081.isProbDensity_annealedDensity`,
    `Papers.arxiv_2610_02081.annealedDensity_zero`,
    `Papers.arxiv_2610_02081.annealedDensity_self`,
    `Papers.arxiv_2610_02081.scoreField_annealedDensity`,
    `Papers.arxiv_2610_02081.annealedUnnormDensity_sq_div_succ`,
    `Papers.arxiv_2610_02081.weightedL2Inner_annealedDensity_succ`.
* **KL equilibration time and WGF--FODP stage equivalence**:
  * `Papers.arxiv_2610_02081.stageEquilibrationTime`,
    `Papers.arxiv_2610_02081.totalAnnealingTime`,
    `Papers.arxiv_2610_02081.totalAnnealingTime_one`,
    `Papers.arxiv_2610_02081.stageEquilibrationTime_eq_zero_of_le`,
    `Papers.arxiv_2610_02081.stageEquilibrationTime_anti`,
    `Papers.arxiv_2610_02081.wgf_fodp_totalAnnealingTime_eq`.
* **Direct Fokker--Planck PDE barrier-transport lower bound**:
  * `Papers.arxiv_2610_02081.fpe_weightedL2_energy_dissipation`,
    `Papers.arxiv_2610_02081.fpe_observable_sq_le`,
    `Papers.arxiv_2610_02081.fpe_barrier_transport_time_ge`.

## Source correspondence

`neurips_2026.tex`, `\label{sec:annealing}` (lines 311--332):
geometric/log-linear annealing schedule, KL stage equilibration time, WGF--FODP stage
equivalence, and direct Fokker--Planck PDE transport-time lower bounds across exponential barriers.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_02081

/-! ### 1. Geometric / Log-Linear Annealing Schedule on `EuclideanSpace ℝ (Fin D)` -/

section LogLinearSchedule

variable {D : ℕ}

/-- Unnormalized log-linear (geometric) annealed density
$\tilde{\nu}_k(x) = \rho_0(x)^{1 - k / N_a} \nu(x)^{k / N_a}$ connecting an initial density
$\rho_0$ to a target density $\nu$ over $N_a$ annealing stages. -/
def annealedUnnormDensity (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a k : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ρ₀ x ^ (1 - (k : ℝ) / (N_a : ℝ)) * ν x ^ ((k : ℝ) / (N_a : ℝ))

/-- Definitional unfolding of `annealedUnnormDensity`. -/
theorem annealedUnnormDensity_def (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a k : ℕ) :
    annealedUnnormDensity ρ₀ ν N_a k =
      fun x ↦ ρ₀ x ^ (1 - (k : ℝ) / (N_a : ℝ)) * ν x ^ ((k : ℝ) / (N_a : ℝ)) := rfl

/-- Pointwise evaluation of `annealedUnnormDensity`. -/
@[simp, grind =]
theorem annealedUnnormDensity_apply (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a k : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    annealedUnnormDensity ρ₀ ν N_a k x =
      ρ₀ x ^ (1 - (k : ℝ) / (N_a : ℝ)) * ν x ^ ((k : ℝ) / (N_a : ℝ)) := rfl

/-- Normalized log-linear (geometric) annealed density
$\nu_k(x) = \tilde{\nu}_k(x) / \mathcal{Z}_k$ on `EuclideanSpace ℝ (Fin D)`. -/
def annealedDensity (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a k : ℕ) :
    EuclideanSpace ℝ (Fin D) → ℝ :=
  normalizedDensity (annealedUnnormDensity ρ₀ ν N_a k)

/-- Definitional unfolding of `annealedDensity`. -/
theorem annealedDensity_def (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a k : ℕ) :
    annealedDensity ρ₀ ν N_a k = normalizedDensity (annealedUnnormDensity ρ₀ ν N_a k) := rfl

/-- Pointwise evaluation of `annealedDensity`. -/
@[simp, grind =]
theorem annealedDensity_apply (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a k : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    annealedDensity ρ₀ ν N_a k x = normalizedDensity (annealedUnnormDensity ρ₀ ν N_a k) x := rfl

/-- Log-linear interpolation formula
$\log \tilde{\nu}_k(x) = (1 - k / N_a) \log \rho_0(x) + (k / N_a) \log \nu(x)$
for strictly positive densities $\rho_0(x), \nu(x) > 0$. -/
theorem log_annealedUnnormDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a k : ℕ)
    {x : EuclideanSpace ℝ (Fin D)} (hρ₀ : 0 < ρ₀ x) (hν : 0 < ν x) :
    Real.log (annealedUnnormDensity ρ₀ ν N_a k x) =
      (1 - (k : ℝ) / (N_a : ℝ)) * Real.log (ρ₀ x) + ((k : ℝ) / (N_a : ℝ)) * Real.log (ν x) := by
  rw [annealedUnnormDensity_apply,
    Real.log_mul (Real.rpow_pos_of_pos hρ₀ _).ne' (Real.rpow_pos_of_pos hν _).ne',
    Real.log_rpow hρ₀, Real.log_rpow hν]

/-- Pointwise strict positivity of `annealedUnnormDensity` when $\rho_0(x) > 0$ and $\nu(x) > 0$. -/
theorem annealedUnnormDensity_pos {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a k : ℕ)
    {x : EuclideanSpace ℝ (Fin D)} (hρ₀ : 0 < ρ₀ x) (hν : 0 < ν x) :
    0 < annealedUnnormDensity ρ₀ ν N_a k x := by
  rw [annealedUnnormDensity_apply]
  exact mul_pos (Real.rpow_pos_of_pos hρ₀ _) (Real.rpow_pos_of_pos hν _)

/-- Continuity of `annealedUnnormDensity` for continuous strictly positive densities. -/
theorem continuous_annealedUnnormDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a k : ℕ)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x) :
    Continuous (annealedUnnormDensity ρ₀ ν N_a k) := by
  rw [annealedUnnormDensity_def]
  exact (hρ₀_cont.rpow_const fun x ↦ Or.inl (hρ₀_pos x).ne').mul
    (hν_cont.rpow_const fun x ↦ Or.inl (hν_pos x).ne')

/-- Smoothness (`ContDiff ℝ n`) of `annealedUnnormDensity` for `ContDiff ℝ n` strictly positive
densities. -/
theorem contDiff_annealedUnnormDensity {n : WithTop ℕ∞}
    {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a k : ℕ)
    (hρ₀_cd : ContDiff ℝ n ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hν_cd : ContDiff ℝ n ν) (hν_pos : ∀ x, 0 < ν x) :
    ContDiff ℝ n (annealedUnnormDensity ρ₀ ν N_a k) := by
  rw [annealedUnnormDensity_def]
  exact (hρ₀_cd.rpow_const_of_ne fun x ↦ (hρ₀_pos x).ne').mul
    (hν_cd.rpow_const_of_ne fun x ↦ (hν_pos x).ne')

private lemma div_nat_bounds {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a) :
    0 ≤ (k : ℝ) / (N_a : ℝ) ∧ 0 ≤ 1 - (k : ℝ) / (N_a : ℝ) := by
  have hNa_pos : (0 : ℝ) < (N_a : ℝ) := Nat.cast_pos.mpr hNa
  have hk_le : (k : ℝ) ≤ (N_a : ℝ) := Nat.cast_le.mpr hk
  refine ⟨div_nonneg (Nat.cast_nonneg k) hNa_pos.le, sub_nonneg.mpr ?_⟩
  exact (div_le_one hNa_pos).mpr hk_le

/-- Integrability of `annealedUnnormDensity` for $1 \le N_a$, $k \le N_a$, and probability
densities $\rho_0, \nu$, via the weighted AM--GM inequality. -/
theorem integrable_annealedUnnormDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a)
    (hρ₀ : InformationTheory.IsProbDensity volume ρ₀)
    (hν : InformationTheory.IsProbDensity volume ν) :
    Integrable (annealedUnnormDensity ρ₀ ν N_a k) volume := by
  obtain ⟨hθ0, h1θ0⟩ := div_nat_bounds hNa hk
  have hdom : Integrable (fun x ↦
      (1 - (k : ℝ) / (N_a : ℝ)) * ρ₀ x + ((k : ℝ) / (N_a : ℝ)) * ν x) volume :=
    (hρ₀.integrable.const_mul _).add (hν.integrable.const_mul _)
  refine hdom.mono' (((hρ₀.aemeasurable.pow_const _).mul
    (hν.aemeasurable.pow_const _)).aestronglyMeasurable) ?_
  filter_upwards [hρ₀.ae_nonneg, hν.ae_nonneg] with x hx₀ hxν
  rw [annealedUnnormDensity_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx₀ _) (Real.rpow_nonneg hxν _))]
  exact Real.geom_mean_le_arith_mean2_weighted h1θ0 hθ0 hx₀ hxν (sub_add_cancel 1 _)

/-- Strict positivity of the normalizing partition function of `annealedUnnormDensity` for
$1 \le N_a$, $k \le N_a$, and positive continuous probability densities $\rho_0, \nu$. -/
theorem partitionFunction_annealedUnnormDensity_pos {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₀_prob : InformationTheory.IsProbDensity volume ρ₀)
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hν_prob : InformationTheory.IsProbDensity volume ν) :
    0 < partitionFunction (annealedUnnormDensity ρ₀ ν N_a k) :=
  partitionFunction_pos
    (continuous_annealedUnnormDensity N_a k hρ₀_cont hρ₀_pos hν_cont hν_pos)
    (integrable_annealedUnnormDensity hNa hk hρ₀_prob hν_prob)
    (fun x ↦ annealedUnnormDensity_pos N_a k (hρ₀_pos x) (hν_pos x))

/-- Upper bound $\mathcal{Z}_k \le 1$ on the normalizing partition function of
`annealedUnnormDensity` via weighted AM--GM. -/
theorem partitionFunction_annealedUnnormDensity_le_one {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a)
    (hρ₀ : InformationTheory.IsProbDensity volume ρ₀)
    (hν : InformationTheory.IsProbDensity volume ν) :
    partitionFunction (annealedUnnormDensity ρ₀ ν N_a k) ≤ 1 := by
  obtain ⟨hθ0, h1θ0⟩ := div_nat_bounds hNa hk
  have hint := integrable_annealedUnnormDensity hNa hk hρ₀ hν
  have hdom : Integrable (fun x ↦
      (1 - (k : ℝ) / (N_a : ℝ)) * ρ₀ x + ((k : ℝ) / (N_a : ℝ)) * ν x) volume :=
    (hρ₀.integrable.const_mul _).add (hν.integrable.const_mul _)
  have hle_ae : annealedUnnormDensity ρ₀ ν N_a k ≤ᵐ[volume]
      fun x ↦ (1 - (k : ℝ) / (N_a : ℝ)) * ρ₀ x + ((k : ℝ) / (N_a : ℝ)) * ν x := by
    filter_upwards [hρ₀.ae_nonneg, hν.ae_nonneg] with x hx₀ hxν
    rw [annealedUnnormDensity_apply]
    exact Real.geom_mean_le_arith_mean2_weighted h1θ0 hθ0 hx₀ hxν (sub_add_cancel 1 _)
  rw [partitionFunction_apply]
  calc ∫ x, annealedUnnormDensity ρ₀ ν N_a k x
      ≤ ∫ x, ((1 - (k : ℝ) / (N_a : ℝ)) * ρ₀ x + ((k : ℝ) / (N_a : ℝ)) * ν x) :=
        integral_mono_ae hint hdom hle_ae
    _ = (1 - (k : ℝ) / (N_a : ℝ)) * (∫ x, ρ₀ x) + ((k : ℝ) / (N_a : ℝ)) * (∫ x, ν x) := by
        rw [integral_add (hρ₀.integrable.const_mul _) (hν.integrable.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = 1 := by
        rw [hρ₀.integral_eq_one, hν.integral_eq_one]; ring

/-- Strict positivity of the normalized annealed density `annealedDensity ρ₀ ν N_a k`. -/
theorem annealedDensity_pos {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₀_prob : InformationTheory.IsProbDensity volume ρ₀)
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hν_prob : InformationTheory.IsProbDensity volume ν) (x : EuclideanSpace ℝ (Fin D)) :
    0 < annealedDensity ρ₀ ν N_a k x := by
  rw [annealedDensity_apply, normalizedDensity_apply]
  exact div_pos (annealedUnnormDensity_pos N_a k (hρ₀_pos x) (hν_pos x))
    (partitionFunction_annealedUnnormDensity_pos hNa hk hρ₀_cont hρ₀_pos hρ₀_prob
      hν_cont hν_pos hν_prob)

/-- `annealedDensity ρ₀ ν N_a k` is a Lebesgue probability density for $1 \le N_a$ and
$k \le N_a$. -/
theorem isProbDensity_annealedDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₀_prob : InformationTheory.IsProbDensity volume ρ₀)
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hν_prob : InformationTheory.IsProbDensity volume ν) :
    InformationTheory.IsProbDensity volume (annealedDensity ρ₀ ν N_a k) := by
  rw [annealedDensity_def]
  exact isProbDensity_normalizedDensity
    (ae_of_all _ fun x ↦ (annealedUnnormDensity_pos N_a k (hρ₀_pos x) (hν_pos x)).le)
    (integrable_annealedUnnormDensity hNa hk hρ₀_prob hν_prob)
    (partitionFunction_annealedUnnormDensity_pos hNa hk hρ₀_cont hρ₀_pos hρ₀_prob
      hν_cont hν_pos hν_prob)

/-- Continuity of `annealedDensity ρ₀ ν N_a k` for continuous strictly positive densities. -/
theorem continuous_annealedDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a k : ℕ)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x) :
    Continuous (annealedDensity ρ₀ ν N_a k) := by
  rw [annealedDensity_def, normalizedDensity_def]
  exact (continuous_annealedUnnormDensity N_a k hρ₀_cont hρ₀_pos hν_cont hν_pos).div_const _

/-- Smoothness (`ContDiff ℝ n`) of `annealedDensity ρ₀ ν N_a k` for `ContDiff ℝ n` strictly
positive densities. -/
theorem contDiff_annealedDensity {n : WithTop ℕ∞}
    {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a k : ℕ)
    (hρ₀_cd : ContDiff ℝ n ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hν_cd : ContDiff ℝ n ν) (hν_pos : ∀ x, 0 < ν x) :
    ContDiff ℝ n (annealedDensity ρ₀ ν N_a k) := by
  rw [annealedDensity_def, normalizedDensity_def]
  exact (contDiff_annealedUnnormDensity N_a k hρ₀_cd hρ₀_pos hν_cd hν_pos).div_const _

/-- Unnormalized stage-$0$ endpoint identity $\tilde{\nu}_0 = \rho_0$. -/
theorem annealedUnnormDensity_zero (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ) (N_a : ℕ) :
    annealedUnnormDensity ρ₀ ν N_a 0 = ρ₀ := by
  ext x
  rw [annealedUnnormDensity_apply]
  simp

/-- Unnormalized final-stage endpoint identity $\tilde{\nu}_{N_a} = \nu$ for $1 \le N_a$. -/
theorem annealedUnnormDensity_self (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ)
    {N_a : ℕ} (hNa : 1 ≤ N_a) :
    annealedUnnormDensity ρ₀ ν N_a N_a = ν := by
  have hNe : (N_a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNa)
  ext x
  rw [annealedUnnormDensity_apply, div_self hNe, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]

/-- Exact stage-$0$ endpoint identity $\nu_0 = \rho_0$ when $\int \rho_0 = 1$. -/
theorem annealedDensity_zero {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} (N_a : ℕ)
    (hρ₀_mass : ∫ x, ρ₀ x = 1) :
    annealedDensity ρ₀ ν N_a 0 = ρ₀ := by
  ext x
  rw [annealedDensity_apply, normalizedDensity_apply, annealedUnnormDensity_zero,
    partitionFunction_apply, hρ₀_mass, div_one]

/-- Exact final-stage endpoint identity $\nu_{N_a} = \nu$ when $1 \le N_a$ and $\int \nu = 1$. -/
theorem annealedDensity_self {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ} {N_a : ℕ} (hNa : 1 ≤ N_a)
    (hν_mass : ∫ x, ν x = 1) :
    annealedDensity ρ₀ ν N_a N_a = ν := by
  ext x
  rw [annealedDensity_apply, normalizedDensity_apply, annealedUnnormDensity_self ρ₀ ν hNa,
    partitionFunction_apply, hν_mass, div_one]

private lemma eucGrad_add_lla {u v : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ProbabilityTheory.eucGrad (fun y ↦ u y + v y) x =
      ProbabilityTheory.eucGrad u x + ProbabilityTheory.eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad]
  change fderiv ℝ (u + v) x w = _
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, add_apply, inner_add_left,
    ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad]

private lemma eucGrad_const_mul_lla {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    ProbabilityTheory.eucGrad (fun y ↦ c * u y) x = c • ProbabilityTheory.eucGrad u x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad, (hu.hasFDerivAt.const_mul c).fderiv,
    smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
    ProbabilityTheory.inner_eucGrad]

/-- Score convex-combination formula for `annealedUnnormDensity`:
$\nabla_x \log \tilde{\nu}_k(x) = (1 - k / N_a) \nabla_x \log \rho_0(x) +
(k / N_a) \nabla_x \log \nu(x)$. -/
theorem scoreField_annealedUnnormDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    (N_a k : ℕ) {x : EuclideanSpace ℝ (Fin D)}
    (hρ₀_pos : 0 < ρ₀ x) (hν_pos : 0 < ν x)
    (hρ₀_diff : DifferentiableAt ℝ ρ₀ x) (hν_diff : DifferentiableAt ℝ ν x) :
    scoreField (annealedUnnormDensity ρ₀ ν N_a k) x =
      (1 - (k : ℝ) / (N_a : ℝ)) • scoreField ρ₀ x +
        ((k : ℝ) / (N_a : ℝ)) • scoreField ν x := by
  have hρ₀_nhd : ∀ᶠ y in 𝓝 x, 0 < ρ₀ y :=
    hρ₀_diff.continuousAt.eventually (eventually_gt_nhds hρ₀_pos)
  have hν_nhd : ∀ᶠ y in 𝓝 x, 0 < ν y :=
    hν_diff.continuousAt.eventually (eventually_gt_nhds hν_pos)
  have hev : (fun y ↦ Real.log (annealedUnnormDensity ρ₀ ν N_a k y)) =ᶠ[𝓝 x]
      fun y ↦ (1 - (k : ℝ) / (N_a : ℝ)) * Real.log (ρ₀ y) +
        ((k : ℝ) / (N_a : ℝ)) * Real.log (ν y) := by
    filter_upwards [hρ₀_nhd, hν_nhd] with y hy₀ hyν
    exact log_annealedUnnormDensity N_a k hy₀ hyν
  have hd_log₀ : DifferentiableAt ℝ (fun y ↦ Real.log (ρ₀ y)) x :=
    (Real.differentiableAt_log hρ₀_pos.ne').comp x hρ₀_diff
  have hd_logν : DifferentiableAt ℝ (fun y ↦ Real.log (ν y)) x :=
    (Real.differentiableAt_log hν_pos.ne').comp x hν_diff
  have hfderiv : fderiv ℝ (fun y ↦ Real.log (annealedUnnormDensity ρ₀ ν N_a k y)) x =
      fderiv ℝ (fun y ↦ (1 - (k : ℝ) / (N_a : ℝ)) * Real.log (ρ₀ y) +
        ((k : ℝ) / (N_a : ℝ)) * Real.log (ν y)) x := hev.fderiv_eq
  have hgrad_eq : ProbabilityTheory.eucGrad
      (fun y ↦ Real.log (annealedUnnormDensity ρ₀ ν N_a k y)) x =
      ProbabilityTheory.eucGrad (fun y ↦ (1 - (k : ℝ) / (N_a : ℝ)) * Real.log (ρ₀ y) +
        ((k : ℝ) / (N_a : ℝ)) * Real.log (ν y)) x := by
    simp only [ProbabilityTheory.eucGrad_def, hfderiv]
  rw [scoreField_apply, hgrad_eq,
    eucGrad_add_lla (hd_log₀.const_mul _) (hd_logν.const_mul _),
    eucGrad_const_mul_lla _ hd_log₀, eucGrad_const_mul_lla _ hd_logν,
    ← scoreField_apply, ← scoreField_apply]

/-- Score convex-combination formula for `annealedDensity` given positivity of the partition
function, independent of normalization constants. -/
theorem scoreField_annealedDensity_of_pos {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    (N_a k : ℕ) {x : EuclideanSpace ℝ (Fin D)}
    (hρ₀_pos : 0 < ρ₀ x) (hν_pos : 0 < ν x)
    (hρ₀_diff : DifferentiableAt ℝ ρ₀ x) (hν_diff : DifferentiableAt ℝ ν x)
    (hZ : 0 < partitionFunction (annealedUnnormDensity ρ₀ ν N_a k)) :
    scoreField (annealedDensity ρ₀ ν N_a k) x =
      (1 - (k : ℝ) / (N_a : ℝ)) • scoreField ρ₀ x +
        ((k : ℝ) / (N_a : ℝ)) • scoreField ν x := by
  have hdiff_un : DifferentiableAt ℝ (annealedUnnormDensity ρ₀ ν N_a k) x := by
    have h1 : DifferentiableAt ℝ (fun y ↦ ρ₀ y ^ (1 - (k : ℝ) / (N_a : ℝ))) x :=
      (Real.differentiableAt_rpow_const_of_ne _ hρ₀_pos.ne').comp x hρ₀_diff
    have h2 : DifferentiableAt ℝ (fun y ↦ ν y ^ ((k : ℝ) / (N_a : ℝ))) x :=
      (Real.differentiableAt_rpow_const_of_ne _ hν_pos.ne').comp x hν_diff
    rw [annealedUnnormDensity_def]
    exact h1.mul h2
  rw [annealedDensity_def,
    scoreField_normalizedDensity (annealedUnnormDensity_pos N_a k hρ₀_pos hν_pos) hdiff_un hZ,
    scoreField_annealedUnnormDensity N_a k hρ₀_pos hν_pos hρ₀_diff hν_diff]

/-- Score convex-combination formula for `annealedDensity` along $1 \le N_a$, $k \le N_a$, and
positive continuous probability densities $\rho_0, \nu$ with differentiability at $x$. -/
theorem scoreField_annealedDensity {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hNa : 1 ≤ N_a) (hk : k ≤ N_a)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ y, 0 < ρ₀ y)
    (hρ₀_prob : InformationTheory.IsProbDensity volume ρ₀)
    (hν_cont : Continuous ν) (hν_pos : ∀ y, 0 < ν y)
    (hν_prob : InformationTheory.IsProbDensity volume ν)
    {x : EuclideanSpace ℝ (Fin D)}
    (hρ₀_diff : DifferentiableAt ℝ ρ₀ x) (hν_diff : DifferentiableAt ℝ ν x) :
    scoreField (annealedDensity ρ₀ ν N_a k) x =
      (1 - (k : ℝ) / (N_a : ℝ)) • scoreField ρ₀ x +
        ((k : ℝ) / (N_a : ℝ)) • scoreField ν x :=
  scoreField_annealedDensity_of_pos N_a k (hρ₀_pos x) (hν_pos x) hρ₀_diff hν_diff
    (partitionFunction_annealedUnnormDensity_pos hNa hk hρ₀_cont hρ₀_pos hρ₀_prob
      hν_cont hν_pos hν_prob)

/-- **Three-stage unnormalized density identity**: for $1 \le k$,
$\tilde{\nu}_k(x)^2 / \tilde{\nu}_{k + 1}(x) = \tilde{\nu}_{k - 1}(x)$. -/
theorem annealedUnnormDensity_sq_div_succ {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin D)}
    (hρ₀ : 0 < ρ₀ x) (hν : 0 < ν x) :
    annealedUnnormDensity ρ₀ ν N_a k x ^ 2 / annealedUnnormDensity ρ₀ ν N_a (k + 1) x =
      annealedUnnormDensity ρ₀ ν N_a (k - 1) x := by
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub hk : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
  have h1 : 2 * (1 - (k : ℝ) / (N_a : ℝ)) - (1 - ((k + 1 : ℕ) : ℝ) / (N_a : ℝ)) =
      1 - ((k - 1 : ℕ) : ℝ) / (N_a : ℝ) := by
    rw [hk_cast, Nat.cast_add, Nat.cast_one]; ring
  have h2 : 2 * ((k : ℝ) / (N_a : ℝ)) - ((k + 1 : ℕ) : ℝ) / (N_a : ℝ) =
      ((k - 1 : ℕ) : ℝ) / (N_a : ℝ) := by
    rw [hk_cast, Nat.cast_add, Nat.cast_one]; ring
  rw [annealedUnnormDensity_apply, annealedUnnormDensity_apply, annealedUnnormDensity_apply,
    mul_pow, ← Real.rpow_two, ← Real.rpow_two,
    ← Real.rpow_mul hρ₀.le, ← Real.rpow_mul hν.le,
    mul_div_mul_comm, ← Real.rpow_sub hρ₀, ← Real.rpow_sub hν]
  have hr1 : (1 - (k : ℝ) / (N_a : ℝ)) * 2 - (1 - ((k + 1 : ℕ) : ℝ) / (N_a : ℝ)) =
      1 - ((k - 1 : ℕ) : ℝ) / (N_a : ℝ) := by linarith
  have hr2 : (k : ℝ) / (N_a : ℝ) * 2 - ((k + 1 : ℕ) : ℝ) / (N_a : ℝ) =
      ((k - 1 : ℕ) : ℝ) / (N_a : ℝ) := by linarith
  rw [hr1, hr2]

/-- **Three-stage partition identity**: for $1 \le k$, $k + 1 \le N_a$, and positive continuous
probability densities $\rho_0, \nu$,
$\langle \nu_k, \nu_k \rangle_{\nu_{k+1}^{-1}}
= \mathcal{Z}_{k-1} \mathcal{Z}_{k+1} / \mathcal{Z}_k^2$. -/
theorem weightedL2Inner_annealedDensity_succ {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {N_a k : ℕ} (hk : 1 ≤ k) (hk1 : k + 1 ≤ N_a)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₀_prob : InformationTheory.IsProbDensity volume ρ₀)
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hν_prob : InformationTheory.IsProbDensity volume ν) :
    weightedL2Inner (annealedDensity ρ₀ ν N_a (k + 1))
        (annealedDensity ρ₀ ν N_a k) (annealedDensity ρ₀ ν N_a k) =
      partitionFunction (annealedUnnormDensity ρ₀ ν N_a (k - 1)) *
        partitionFunction (annealedUnnormDensity ρ₀ ν N_a (k + 1)) /
        partitionFunction (annealedUnnormDensity ρ₀ ν N_a k) ^ 2 := by
  have hNa : 1 ≤ N_a := le_trans (le_trans hk (Nat.le_succ k)) hk1
  have hZk_pos : 0 < partitionFunction (annealedUnnormDensity ρ₀ ν N_a k) :=
    partitionFunction_annealedUnnormDensity_pos hNa (Nat.le_of_succ_le hk1)
      hρ₀_cont hρ₀_pos hρ₀_prob hν_cont hν_pos hν_prob
  have hZk1_pos : 0 < partitionFunction (annealedUnnormDensity ρ₀ ν N_a (k + 1)) :=
    partitionFunction_annealedUnnormDensity_pos hNa hk1
      hρ₀_cont hρ₀_pos hρ₀_prob hν_cont hν_pos hν_prob
  rw [weightedL2Inner_apply]
  have hpt : (fun x ↦ annealedDensity ρ₀ ν N_a k x * annealedDensity ρ₀ ν N_a k x /
        annealedDensity ρ₀ ν N_a (k + 1) x) =
      fun x ↦ (partitionFunction (annealedUnnormDensity ρ₀ ν N_a (k + 1)) /
        partitionFunction (annealedUnnormDensity ρ₀ ν N_a k) ^ 2) *
          annealedUnnormDensity ρ₀ ν N_a (k - 1) x := by
    ext x
    rw [annealedDensity_apply, annealedDensity_apply, normalizedDensity_apply,
      normalizedDensity_apply, ← annealedUnnormDensity_sq_div_succ hk (hρ₀_pos x) (hν_pos x)]
    have hne_u : annealedUnnormDensity ρ₀ ν N_a (k + 1) x ≠ 0 :=
      (annealedUnnormDensity_pos N_a (k + 1) (hρ₀_pos x) (hν_pos x)).ne'
    field_simp [hZk_pos.ne', hZk1_pos.ne', hne_u]
  rw [hpt, integral_const_mul, ← partitionFunction_apply]
  ring

end LogLinearSchedule

/-! ### 2. KL Stage Equilibration Time and Total Annealing Time -/

section EquilibrationTime

variable {D : ℕ}

/-- Minimal nonnegative time at which the evolving marginal density $\rho(t)$ reaches forward KL
divergence at most $\varepsilon$ from the target $\nu_{\mathrm{next}}$:
$\inf \{t \ge 0 \mid \mathrm{KL}(\rho(t) \Vert \nu_{\mathrm{next}}) \le \varepsilon\}$
valued in $\mathbb{R}_{\ge 0}^\infty$. -/
def stageEquilibrationTime (ν_next : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ klFunctional ν_next (ρ t) ≤ ε})

/-- Definitional unfolding of `stageEquilibrationTime`. -/
theorem stageEquilibrationTime_def (ν_next : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) :
    stageEquilibrationTime ν_next ρ ε =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ klFunctional ν_next (ρ t) ≤ ε}) := rfl

/-- Evaluation formula for `stageEquilibrationTime`. -/
@[simp, grind =]
theorem stageEquilibrationTime_apply (ν_next : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) :
    stageEquilibrationTime ν_next ρ ε =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ klFunctional ν_next (ρ t) ≤ ε}) := rfl

/-- Total log-linear annealing equilibration time summed across all $N_a$ sequential stages
$k = 0, \dots, N_a - 1$ toward targets $\nu_{k+1}$. -/
def totalAnnealingTime (N_a : ℕ) (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρStage : Fin N_a → ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∑ k : Fin N_a, stageEquilibrationTime (annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρStage k) ε

/-- Definitional unfolding of `totalAnnealingTime`. -/
theorem totalAnnealingTime_def (N_a : ℕ) (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρStage : Fin N_a → ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) :
    totalAnnealingTime N_a ρ₀ ν ρStage ε =
      ∑ k : Fin N_a,
        stageEquilibrationTime (annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρStage k) ε := rfl

/-- Evaluation formula for `totalAnnealingTime`. -/
@[simp, grind =]
theorem totalAnnealingTime_apply (N_a : ℕ) (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρStage : Fin N_a → ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) :
    totalAnnealingTime N_a ρ₀ ν ρStage ε =
      ∑ k : Fin N_a,
        stageEquilibrationTime (annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρStage k) ε := rfl

/-- If the initial distribution already satisfies $\mathrm{KL}(\rho(0) \Vert \nu_{\mathrm{next}})
\le \varepsilon$, the stage equilibration time is $0$. -/
theorem stageEquilibrationTime_eq_zero_of_le {ν_next : EuclideanSpace ℝ (Fin D) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} {ε : ℝ}
    (h0 : klFunctional ν_next (ρ 0) ≤ ε) :
    stageEquilibrationTime ν_next ρ ε = 0 := by
  rw [stageEquilibrationTime_def, ← nonpos_iff_eq_zero]
  exact sInf_le ⟨0, ⟨le_rfl, h0⟩, ENNReal.ofReal_zero⟩

/-- The stage equilibration time equals $\top$ if and only if $\mathrm{KL}(\rho(t) \Vert
\nu_{\mathrm{next}}) > \varepsilon$ for all $t \ge 0$. -/
theorem stageEquilibrationTime_eq_top_iff (ν_next : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) :
    stageEquilibrationTime ν_next ρ ε = ⊤ ↔ ∀ t ≥ 0, ε < klFunctional ν_next (ρ t) := by
  rw [stageEquilibrationTime_def, sInf_eq_top]
  constructor
  · intro h t ht
    by_contra hle
    exact ENNReal.ofReal_ne_top (h (ENNReal.ofReal t) ⟨t, ⟨ht, not_lt.mp hle⟩, rfl⟩)
  · rintro h _ ⟨t, ⟨ht, hle⟩, rfl⟩
    exact False.elim ((not_lt_of_ge hle) (h t ht))

/-- Antitonicity in the tolerance $\varepsilon$: looser KL error tolerances $\varepsilon_1 \le
\varepsilon_2$ require no more equilibration time. -/
theorem stageEquilibrationTime_anti (ν_next : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    stageEquilibrationTime ν_next ρ ε₂ ≤ stageEquilibrationTime ν_next ρ ε₁ := by
  rw [stageEquilibrationTime_def, stageEquilibrationTime_def]
  exact sInf_le_sInf (image_mono fun _ ht ↦ ⟨ht.1, ht.2.trans hε⟩)

/-- Antitonicity of `totalAnnealingTime` in the KL tolerance $\varepsilon$. -/
theorem totalAnnealingTime_anti (N_a : ℕ) (ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (ρStage : Fin N_a → ℝ → EuclideanSpace ℝ (Fin D) → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    totalAnnealingTime N_a ρ₀ ν ρStage ε₂ ≤ totalAnnealingTime N_a ρ₀ ν ρStage ε₁ := by
  rw [totalAnnealingTime_def, totalAnnealingTime_def]
  exact Finset.sum_le_sum fun k _ ↦
    stageEquilibrationTime_anti (annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρStage k) hε

/-- Congruence of `stageEquilibrationTime` under equal marginal evolutions for $t \ge 0$. -/
theorem stageEquilibrationTime_congr (ν_next : EuclideanSpace ℝ (Fin D) → ℝ)
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} (ε : ℝ)
    (heq : ∀ t ≥ 0, ∀ x, ρ₁ t x = ρ₂ t x) :
    stageEquilibrationTime ν_next ρ₁ ε = stageEquilibrationTime ν_next ρ₂ ε := by
  have hset : {t : ℝ | 0 ≤ t ∧ klFunctional ν_next (ρ₁ t) ≤ ε} =
      {t : ℝ | 0 ≤ t ∧ klFunctional ν_next (ρ₂ t) ≤ ε} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ht, hkl⟩
    · refine ⟨ht, ?_⟩
      rwa [show ρ₂ t = ρ₁ t from funext fun x ↦ (heq t ht x).symm]
    · refine ⟨ht, ?_⟩
      rwa [show ρ₁ t = ρ₂ t from funext fun x ↦ heq t ht x]
  rw [stageEquilibrationTime_def, stageEquilibrationTime_def, hset]

/-- Single-stage reduction ($N_a = 1$, no annealing): `totalAnnealingTime 1` coincides with
the unannealed equilibration time toward $\nu$ whenever $\int \nu = 1$. -/
theorem totalAnnealingTime_one (ρ₀ : EuclideanSpace ℝ (Fin D) → ℝ)
    {ν : EuclideanSpace ℝ (Fin D) → ℝ} (hν_mass : ∫ x, ν x = 1)
    (ρStage : Fin 1 → ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ε : ℝ) :
    totalAnnealingTime 1 ρ₀ ν ρStage ε = stageEquilibrationTime ν (ρStage 0) ε := by
  rw [totalAnnealingTime_def, Fin.sum_univ_one]
  change stageEquilibrationTime (annealedDensity ρ₀ ν 1 1) (ρStage 0) ε =
    stageEquilibrationTime ν (ρStage 0) ε
  rw [annealedDensity_self le_rfl hν_mass]

/-- **WGF--FODP total annealing time equivalence**: if at every stage $k \in \{0, \dots, N_a - 1\}$
the canonical KL-WGF density evolution $\rho_{\mathrm{WGF}, k}$ and the FODP Fokker--Planck
density evolution $\rho_{\mathrm{FODP}, k}$ toward the stage target $\nu_{k+1}$ satisfy the
marginal-equivalence hypotheses of `wgf_fodp_marginal_equivalence`, then their total annealing
equilibration times coincide identically. -/
theorem wgf_fodp_totalAnnealingTime_eq
    {N_a : ℕ} {ρ₀ ν : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ₀_cd : ContDiff ℝ 2 ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₀_prob : InformationTheory.IsProbDensity volume ρ₀)
    (hν_cd : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hν_prob : InformationTheory.IsProbDensity volume ν)
    {ρ_WGF ρ_FODP : Fin N_a → ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hWGF_reg : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ContDiff ℝ 2 (ρ_WGF k t))
    (hWGF_pos : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ∀ x, 0 < ρ_WGF k t x)
    (hFODP_reg : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ContDiff ℝ 2 (ρ_FODP k t))
    (hinit : ∀ k : Fin N_a, ∀ x, ρ_WGF k 0 x = ρ_FODP k 0 x)
    (hwgf_pde : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ∀ x,
      deriv (fun s ↦ ρ_WGF k s x) t =
        -ProbabilityTheory.eucDiv
          (fun y ↦ ρ_WGF k t y • wgfKLVelocity (annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρ_WGF k t) y)
          x)
    (hfodp_pde : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ∀ x,
      deriv (fun s ↦ ρ_FODP k s x) t =
        fokkerPlanckOp (annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρ_FODP k t) x)
    (henergy_cont : ∀ k : Fin N_a, ContinuousOn
      (fun t ↦ weightedL2Inner (annealedDensity ρ₀ ν N_a (k.1 + 1))
        (fun x ↦ ρ_WGF k t x - ρ_FODP k t x) (fun x ↦ ρ_WGF k t x - ρ_FODP k t x))
      (Ici 0))
    (henergy_deriv : ∀ k : Fin N_a, ∀ t ∈ Ici 0,
      HasDerivWithinAt
        (fun s ↦ weightedL2Inner (annealedDensity ρ₀ ν N_a (k.1 + 1))
          (fun x ↦ ρ_WGF k s x - ρ_FODP k s x) (fun x ↦ ρ_WGF k s x - ρ_FODP k s x))
        (2 * ∫ x, (deriv (fun s ↦ ρ_WGF k s x) t - deriv (fun s ↦ ρ_FODP k s x) t) *
          (ρ_WGF k t x - ρ_FODP k t x) / annealedDensity ρ₀ ν N_a (k.1 + 1) x)
        (Ici t) t)
    (hibp_prod : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ∀ i : Fin D,
      Integrable
        (fun x ↦ ((ρ_WGF k t x - ρ_FODP k t x) / annealedDensity ρ₀ ν N_a (k.1 + 1) x) *
          (annealedDensity ρ₀ ν N_a (k.1 + 1) x *
            ProbabilityTheory.eucGrad
              (fun z ↦ (ρ_WGF k t z - ρ_FODP k t z) /
                annealedDensity ρ₀ ν N_a (k.1 + 1) z) x i))
        volume)
    (hibp_grad : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i
            (fun z ↦ (ρ_WGF k t z - ρ_FODP k t z) /
              annealedDensity ρ₀ ν N_a (k.1 + 1) z) x *
          (annealedDensity ρ₀ ν N_a (k.1 + 1) x *
            ProbabilityTheory.eucGrad
              (fun z ↦ (ρ_WGF k t z - ρ_FODP k t z) /
                annealedDensity ρ₀ ν N_a (k.1 + 1) z) x i))
        volume)
    (hibp_div : ∀ k : Fin N_a, ∀ t ∈ Ici 0, ∀ i : Fin D,
      Integrable
        (fun x ↦ ((ρ_WGF k t x - ρ_FODP k t x) / annealedDensity ρ₀ ν N_a (k.1 + 1) x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ annealedDensity ρ₀ ν N_a (k.1 + 1) y *
              ProbabilityTheory.eucGrad
                (fun z ↦ (ρ_WGF k t z - ρ_FODP k t z) /
                  annealedDensity ρ₀ ν N_a (k.1 + 1) z) y i) x)
        volume)
    (hsq_int : ∀ k : Fin N_a, ∀ t ∈ Ici 0,
      Integrable
        (fun x ↦ (ρ_WGF k t x - ρ_FODP k t x) * (ρ_WGF k t x - ρ_FODP k t x) /
          annealedDensity ρ₀ ν N_a (k.1 + 1) x)
        volume)
    (ε : ℝ) :
    totalAnnealingTime N_a ρ₀ ν ρ_WGF ε = totalAnnealingTime N_a ρ₀ ν ρ_FODP ε := by
  rw [totalAnnealingTime_def, totalAnnealingTime_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hNa : 1 ≤ N_a := Nat.succ_le_of_lt (Nat.zero_lt_of_lt k.2)
  have hk1 : k.1 + 1 ≤ N_a := k.2
  have hνk_cd : ContDiff ℝ 2 (annealedDensity ρ₀ ν N_a (k.1 + 1)) :=
    contDiff_annealedDensity N_a (k.1 + 1) hρ₀_cd hρ₀_pos hν_cd hν_pos
  have hνk_pos : ∀ x, 0 < annealedDensity ρ₀ ν N_a (k.1 + 1) x :=
    annealedDensity_pos hNa hk1 hρ₀_cd.continuous hρ₀_pos hρ₀_prob
      hν_cd.continuous hν_pos hν_prob
  refine stageEquilibrationTime_congr _ ε fun t ht x ↦ ?_
  have heq := wgf_fodp_marginal_equivalence (D := D)
    (ν := annealedDensity ρ₀ ν N_a (k.1 + 1)) (ρ₁ := ρ_WGF k) (ρ₂ := ρ_FODP k) (T := t)
    hνk_cd hνk_pos
    (fun s hs ↦ hWGF_reg k s (Icc_subset_Ici_self hs))
    (fun s hs ↦ hWGF_pos k s (Icc_subset_Ici_self hs))
    (fun s hs ↦ hFODP_reg k s (Icc_subset_Ici_self hs))
    (hinit k)
    (fun s hs ↦ hwgf_pde k s (Ico_subset_Ici_self hs))
    (fun s hs ↦ hfodp_pde k s (Ico_subset_Ici_self hs))
    ((henergy_cont k).mono Icc_subset_Ici_self)
    (fun s hs ↦ henergy_deriv k s (Ico_subset_Ici_self hs))
    (fun s hs ↦ hibp_prod k s (Ico_subset_Ici_self hs))
    (fun s hs ↦ hibp_grad k s (Ico_subset_Ici_self hs))
    (fun s hs ↦ hibp_div k s (Ico_subset_Ici_self hs))
    (fun s hs ↦ hsq_int k s (Icc_subset_Ici_self hs))
  exact heq t ⟨ht, le_rfl⟩ x

end EquilibrationTime

/-! ### 3. Direct Fokker--Planck PDE Barrier-Transport Time Lower Bound -/

section FPEBarrierTransport

variable {D : ℕ}

private lemma sq_integral_mul_le_weighted {f g w : EuclideanSpace ℝ (Fin D) → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x)
    (hf_int : Integrable (fun x ↦ f x ^ 2 * w x) volume)
    (hg_int : Integrable (fun x ↦ g x ^ 2 * w x) volume)
    (hfg_int : Integrable (fun x ↦ f x * g x * w x) volume) :
    (∫ x, f x * g x * w x) ^ 2 ≤
      (∫ x, f x ^ 2 * w x) * (∫ x, g x ^ 2 * w x) := by
  let A : ℝ := ∫ x, f x ^ 2 * w x
  let B : ℝ := ∫ x, g x ^ 2 * w x
  let C : ℝ := ∫ x, f x * g x * w x
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := fun r ↦ by
    have hint : Integrable (fun x ↦ (r * f x - g x) ^ 2 * w x) volume := by
      have heq : (fun x ↦ (r * f x - g x) ^ 2 * w x) =
          fun x ↦ r ^ 2 * (f x ^ 2 * w x) - 2 * r * (f x * g x * w x) + g x ^ 2 * w x := by
        ext x; ring
      rw [heq]
      exact ((hf_int.const_mul (r ^ 2)).sub (hfg_int.const_mul (2 * r))).add hg_int
    have hnn : 0 ≤ ∫ x, (r * f x - g x) ^ 2 * w x :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
    have hval : ∫ x, (r * f x - g x) ^ 2 * w x = r ^ 2 * A - 2 * r * C + B := by
      have heq : (fun x ↦ (r * f x - g x) ^ 2 * w x) =
          fun x ↦ r ^ 2 * (f x ^ 2 * w x) - 2 * r * (f x * g x * w x) + g x ^ 2 * w x := by
        ext x; ring
      rw [heq, integral_add
          (f := fun x ↦ r ^ 2 * (f x ^ 2 * w x) - 2 * r * (f x * g x * w x))
          (g := fun x ↦ g x ^ 2 * w x)
          ((hf_int.const_mul (r ^ 2)).sub (hfg_int.const_mul (2 * r))) hg_int,
        integral_sub
          (f := fun x ↦ r ^ 2 * (f x ^ 2 * w x))
          (g := fun x ↦ 2 * r * (f x * g x * w x))
          (hf_int.const_mul (r ^ 2)) (hfg_int.const_mul (2 * r)),
        integral_const_mul, integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hC
      have hq := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
        field_simp [hC]
      linarith
    calc C ^ 2 = 0 := by rw [hC0]; ring
      _ ≤ A * B := mul_nonneg hA_nn hB_nn
  · have hq := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at hq
    have hdiv : C ^ 2 / A ≤ B := by linarith
    exact (div_le_iff₀ hA_pos).mp hdiv |>.trans_eq (mul_comm B A)

private lemma sq_intervalIntegral_le_mul_sq {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_int : IntervalIntegrable u volume 0 T)
    (hu2_int : IntervalIntegrable (fun t ↦ u t ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, u t) ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, u t ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · let A : ℝ := ∫ t in (0 : ℝ)..T, u t ^ 2
    let C : ℝ := ∫ t in (0 : ℝ)..T, u t
    let r : ℝ := C / T
    have hint : IntervalIntegrable (fun t ↦ (r - u t) ^ 2) volume 0 T := by
      have heq : (fun t ↦ (r - u t) ^ 2) = fun t ↦ r ^ 2 - 2 * r * u t + u t ^ 2 := by
        ext t; ring
      rw [heq]
      exact (intervalIntegrable_const.sub (hu_int.const_mul (2 * r))).add hu2_int
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (r - u t) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
    have hval : ∫ t in (0 : ℝ)..T, (r - u t) ^ 2 = r ^ 2 * T - 2 * r * C + A := by
      have heq : (fun t ↦ (r - u t) ^ 2) = fun t ↦ r ^ 2 - 2 * r * u t + u t ^ 2 := by
        ext t; ring
      rw [heq, intervalIntegral.integral_add
          (intervalIntegrable_const.sub (hu_int.const_mul (2 * r))) hu2_int,
        intervalIntegral.integral_sub intervalIntegrable_const (hu_int.const_mul (2 * r)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      ring
    have hcalc : r ^ 2 * T - 2 * r * C + A = A - C ^ 2 / T := by
      dsimp [r]; field_simp [hT_pos.ne']; ring
    rw [hval, hcalc] at hnn
    exact ((div_le_iff₀ hT_pos).mp (by linarith)).trans_eq (mul_comm A T)

/-- **Weighted-$L^2(\nu_{\mathrm{next}}^{-1})$ energy dissipation identity** for the Fokker--Planck
equation $\partial_t \rho = \mathcal{L}_{\mathrm{FP}} \rho$ on $[0, T]$:
$\|\rho(T)\|_{L^2(\nu_{\mathrm{next}}^{-1})}^2 +
2 \int_0^T \int \|\nabla(\rho(t) / \nu_{\mathrm{next}})\|^2
\nu_{\mathrm{next}}\,\mathrm{d}x\,\mathrm{d}t
= \|\rho(0)\|_{L^2(\nu_{\mathrm{next}}^{-1})}^2$. -/
theorem fpe_weightedL2_energy_dissipation
    {ν_next : EuclideanSpace ℝ (Fin D) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hν : ContDiff ℝ 2 ν_next) (hν_pos : ∀ x, 0 < ν_next x)
    (hρ_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (ρ t))
    (hfodp_pde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s ↦ ρ s x) t = fokkerPlanckOp ν_next (ρ t) x)
    (henergy_cont : ContinuousOn
      (fun t ↦ weightedL2Inner ν_next (ρ t) (ρ t)) (Icc 0 T))
    (henergy_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt
        (fun s ↦ weightedL2Inner ν_next (ρ s) (ρ s))
        (2 * ∫ x, deriv (fun s ↦ ρ s x) t * ρ t x / ν_next x)
        (Ici t) t)
    (hibp_prod : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ (ρ t x / ν_next x) *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hibp_grad : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ ρ t z / ν_next z) x *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hibp_div : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ (ρ t x / ν_next x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) x)
        volume)
    (hdir_time_int : IntervalIntegrable
      (fun t ↦ ∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x)
      volume 0 T) :
    weightedL2Inner ν_next (ρ T) (ρ T) +
        2 * ∫ t in (0 : ℝ)..T,
          ∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x =
      weightedL2Inner ν_next (ρ 0) (ρ 0) := by
  let D_dir : ℝ → ℝ :=
    fun t ↦ ∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x
  have hderiv_oi : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt (fun s ↦ weightedL2Inner ν_next (ρ s) (ρ s)) (-2 * D_dir t) (Ioi t) t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hpt_eq : (fun x ↦ deriv (fun s ↦ ρ s x) t * ρ t x / ν_next x) =
        fun x ↦ fokkerPlanckOp ν_next (ρ t) x * ρ t x / ν_next x := by
      ext x; rw [hfodp_pde t ht x]
    have hd_val : 2 * ∫ x, deriv (fun s ↦ ρ s x) t * ρ t x / ν_next x = -2 * D_dir t := by
      rw [hpt_eq, ← weightedL2Inner_apply,
        weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet hν hν_pos (hρ_reg t ht_icc)
          ((hρ_reg t ht_icc).of_le (by norm_num))
          (hibp_prod t ht) (hibp_grad t ht) (hibp_div t ht)]
      have hnorm : (fun x ↦ ⟪ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x,
            ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x⟫ * ν_next x) =
          fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x := by
        ext x; rw [real_inner_self_eq_norm_sq]
      rw [hnorm]
      dsimp [D_dir]; ring
    rw [← hd_val]
    exact (henergy_deriv t ht).mono Ioi_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT henergy_cont
    hderiv_oi (hdir_time_int.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [weightedL2Inner_apply, weightedL2Inner_apply]
  dsimp [D_dir] at hftc
  linarith

private lemma measurable_piecewise_Icc {I : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn I (Icc 0 T)) :
    Measurable (Set.piecewise (Icc 0 T) I 0) :=
  ContinuousOn.measurable_piecewise hcont continuous_zero.continuousOn measurableSet_Icc

/-- **Fokker--Planck observable transport Cauchy--Schwarz inequality**: for any $C^1$ test
function $\varphi$ satisfying standard boundary-flux integrability along the FPE evolution $\rho$
on $[0, T]$,
$\left(\int \varphi(x) (\rho(T, x) - \rho(0, x))\,\mathrm{d}x\right)^2
\le \frac{T}{2} \left(\int \|\nabla \varphi(x)\|^2 \nu_{\mathrm{next}}(x)\,\mathrm{d}x\right)
\|\rho(0)\|_{L^2(\nu_{\mathrm{next}}^{-1})}^2$. -/
theorem fpe_observable_sq_le
    {ν_next : EuclideanSpace ℝ (Fin D) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hν : ContDiff ℝ 2 ν_next) (hν_pos : ∀ x, 0 < ν_next x)
    (hρ_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (ρ t))
    (hfodp_pde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s ↦ ρ s x) t = fokkerPlanckOp ν_next (ρ t) x)
    (henergy_cont : ContinuousOn
      (fun t ↦ weightedL2Inner ν_next (ρ t) (ρ t)) (Icc 0 T))
    (henergy_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt
        (fun s ↦ weightedL2Inner ν_next (ρ s) (ρ s))
        (2 * ∫ x, deriv (fun s ↦ ρ s x) t * ρ t x / ν_next x)
        (Ici t) t)
    (hibp_prod : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ (ρ t x / ν_next x) *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hibp_grad : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ ρ t z / ν_next z) x *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hibp_div : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ (ρ t x / ν_next x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) x)
        volume)
    (hdir_time_int : IntervalIntegrable
      (fun t ↦ ∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x)
      volume 0 T)
    (hdir_x_int : ∀ t ∈ Ioo 0 T,
      Integrable
        (fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x)
        volume)
    (hφ : ContDiff ℝ 1 φ)
    (hφ_int₀ : Integrable (fun x ↦ φ x * ρ 0 x) volume)
    (hφ_intT : Integrable (fun x ↦ φ x * ρ T x) volume)
    (hφ_obs_cont : ContinuousOn (fun t ↦ ∫ x, φ x * ρ t x) (Icc 0 T))
    (hφ_obs_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt (fun s ↦ ∫ x, φ x * ρ s x)
        (∫ x, φ x * deriv (fun s ↦ ρ s x) t) (Ici t) t)
    (hφ_ibp_prod : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ φ x * (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hφ_ibp_grad : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i φ x *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hφ_ibp_div : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ φ x * ProbabilityTheory.eucPartial i
          (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) x)
        volume)
    (hφ_grad_int : Integrable (fun x ↦ ‖ProbabilityTheory.eucGrad φ x‖ ^ 2 * ν_next x) volume) :
    (∫ x, φ x * (ρ T x - ρ 0 x)) ^ 2 ≤
      (T / 2) * (∫ x, ‖ProbabilityTheory.eucGrad φ x‖ ^ 2 * ν_next x) *
        weightedL2Inner ν_next (ρ 0) (ρ 0) := by
  let I : ℝ → ℝ := fun t ↦ ∫ x, φ x * ρ t x
  let D_dir : ℝ → ℝ :=
    fun t ↦ ∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x
  let Gφ : ℝ := ∫ x, ‖ProbabilityTheory.eucGrad φ x‖ ^ 2 * ν_next x
  let g : ℝ → ℝ := fun t ↦
    -∫ x, ⟪ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x,
      ProbabilityTheory.eucGrad φ x⟫ * ν_next x
  have hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt I (g t) (Ioi t) t := fun t ht ↦ by
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    let J : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
      fun y ↦ ν_next y • ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y
    have hJi_eq : ∀ i : Fin D, (fun y ↦ J y i) =
        fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i := fun i ↦ by
      ext y; simp [J, smul_eq_mul]
    have hJi_diff : ∀ i : Fin D, Differentiable ℝ (fun y ↦ J y i) := fun i ↦ by
      have hquot : ContDiff ℝ 2 (fun z ↦ ρ t z / ν_next z) :=
        (hρ_reg t ht_icc).div hν fun z ↦ (hν_pos z).ne'
      have hc : (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) =
          fun y ↦ ν_next y * ProbabilityTheory.eucPartial i (fun z ↦ ρ t z / ν_next z) y := by
        ext y; rw [ProbabilityTheory.eucGrad_coord]
      rw [hJi_eq i, hc]
      exact ((hν.of_le (by norm_num)).mul
        (ProbabilityTheory.contDiff_one_eucPartial hquot i)).differentiable one_ne_zero
    have hibp := integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable
      (φ := φ) (J := J) (hφ.differentiable one_ne_zero) hJi_diff
      (fun i ↦ by
        have heq : (fun x ↦ φ x * J x i) = fun x ↦
            φ x * (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i) := by
          ext x; simp [J, smul_eq_mul]
        rw [heq]; exact hφ_ibp_prod t ht i)
      (fun i ↦ by
        have heq : (fun x ↦ ProbabilityTheory.eucPartial i φ x * J x i) = fun x ↦
            ProbabilityTheory.eucPartial i φ x *
              (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i) := by
          ext x; simp [J, smul_eq_mul]
        rw [heq]; exact hφ_ibp_grad t ht i)
      (fun i ↦ by
        have heq : (fun x ↦ φ x * ProbabilityTheory.eucPartial i (fun y ↦ J y i) x) = fun x ↦
            φ x * ProbabilityTheory.eucPartial i
              (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) x := by
          ext x; simp [J, smul_eq_mul]
        rw [heq]; exact hφ_ibp_div t ht i)
    have hpt : (fun x ↦ φ x * deriv (fun s ↦ ρ s x) t) =
        fun x ↦ -(φ x * (-ProbabilityTheory.eucDiv J x)) := by
      ext x
      rw [hfodp_pde t ht x, fokkerPlanckOp_eq_eucDiv hν hν_pos (hρ_reg t ht_icc) x]
      dsimp [J]; ring
    have hg_eq : (∫ x, φ x * deriv (fun s ↦ ρ s x) t) = g t := by
      rw [hpt, integral_neg, hibp]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [J]
      rw [inner_smul_left, RCLike.conj_to_real, mul_comm]
    rw [← hg_eq]
    exact (hφ_obs_deriv t ht).mono Ioi_subset_Ici_self
  have hg_sq_le : ∀ t ∈ Ioo 0 T, g t ^ 2 ≤ D_dir t * Gφ := fun t ht ↦ by
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hquot_cd : ContDiff ℝ 1 (fun z ↦ ρ t z / ν_next z) :=
      ((hρ_reg t ht_icc).of_le (by norm_num)).div (hν.of_le (by norm_num))
        fun z ↦ (hν_pos z).ne'
    have hcont_grad₁ :
        Continuous (fun x ↦ ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x) :=
      ProbabilityTheory.continuous_eucGrad hquot_cd
    have hcont_gradφ : Continuous (fun x ↦ ProbabilityTheory.eucGrad φ x) :=
      ProbabilityTheory.continuous_eucGrad hφ
    let a : EuclideanSpace ℝ (Fin D) → ℝ :=
      fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖
    let b : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ ‖ProbabilityTheory.eucGrad φ x‖
    have hab_int : Integrable (fun x ↦ a x * b x * ν_next x) volume := by
      have hdom : Integrable (fun x ↦
          (a x ^ 2 * ν_next x + b x ^ 2 * ν_next x) / 2) volume :=
        ((hdir_x_int t ht).add hφ_grad_int).div_const 2
      refine hdom.mono'
        (((hcont_grad₁.norm.mul hcont_gradφ.norm).mul hν.continuous).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ a x * b x * ν_next x :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hν_pos x).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h2 := two_mul_le_add_sq (a x) (b x)
      nlinarith [hν_pos x]
    have hinn_int : Integrable (fun x ↦
        ⟪ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x,
          ProbabilityTheory.eucGrad φ x⟫ * ν_next x) volume := by
      refine hab_int.mono'
        ((((hcont_grad₁.inner hcont_gradφ).mul hν.continuous)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hν_pos x)]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (hν_pos x).le
    have habs_le : |g t| ≤ ∫ x, a x * b x * ν_next x := by
      dsimp [g]
      rw [abs_neg]
      calc |∫ x, ⟪ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x,
            ProbabilityTheory.eucGrad φ x⟫ * ν_next x|
          ≤ ∫ x, |⟪ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x,
            ProbabilityTheory.eucGrad φ x⟫ * ν_next x| := abs_integral_le_integral_abs
        _ ≤ ∫ x, a x * b x * ν_next x := by
            refine integral_mono hinn_int.abs hab_int fun x ↦ ?_
            rw [abs_mul, abs_of_pos (hν_pos x)]
            exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (hν_pos x).le
    have hsq1 : g t ^ 2 ≤ (∫ x, a x * b x * ν_next x) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g t)) habs_le 2
    have hcs := sq_integral_mul_le_weighted (fun x ↦ (hν_pos x).le)
      (hdir_x_int t ht) hφ_grad_int hab_int
    exact hsq1.trans hcs
  have hg_aestr : AEStronglyMeasurable g (volume.restrict (uIoc 0 T)) := by
    rw [uIoc_of_le hT]
    have hIext_meas : Measurable (Set.piecewise (Icc 0 T) I 0) :=
      measurable_piecewise_Icc hφ_obs_cont
    let fseq : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) *
      (Set.piecewise (Icc 0 T) I 0 (t + ((n : ℝ) + 1)⁻¹) - Set.piecewise (Icc 0 T) I 0 t)
    have hfseq_aesm : ∀ n : ℕ, AEStronglyMeasurable (fseq n) (volume.restrict (Ioc 0 T)) :=
      fun n ↦ (((hIext_meas.comp (measurable_id.add_const _)).sub hIext_meas).const_mul
        ((n : ℝ) + 1)).aestronglyMeasurable
    have hae_ioo : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∈ Ioo 0 T := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have htend : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        Tendsto (fun n ↦ fseq n t) atTop (𝓝 (g t)) := by
      filter_upwards [hae_ioo] with t ht
      have hderiv_t := hI_deriv t ht
      rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv_t
      have hinv_tend : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[Ioi t \ {t}] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        · refine Eventually.of_forall fun n ↦ ⟨?_, ?_⟩
          · simp only [mem_Ioi, lt_add_iff_pos_right]
            positivity
          · simp only [mem_singleton_iff, add_eq_left]
            positivity
      have hslope_tend := hderiv_t.comp hinv_tend
      have hev_eq : (fun n : ℕ ↦ fseq n t) =ᶠ[atTop]
          fun n : ℕ ↦ slope I t (t + ((n : ℝ) + 1)⁻¹) := by
        have hlt_T : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < T - t := by
          have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h0.eventually (eventually_lt_nhds (sub_pos.mpr ht.2))
        filter_upwards [hlt_T] with n hn
        have ht_mem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
        have htn_mem : t + ((n : ℝ) + 1)⁻¹ ∈ Icc 0 T :=
          ⟨by linarith [ht.1, show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity], by linarith⟩
        dsimp [fseq]
        rw [Set.piecewise_eq_of_mem _ _ _ htn_mem, Set.piecewise_eq_of_mem _ _ _ ht_mem,
          slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
      exact hslope_tend.congr' hev_eq.symm
    exact aestronglyMeasurable_of_tendsto_ae atTop hfseq_aesm htend
  have hGφ_nn : 0 ≤ Gφ := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hν_pos x).le
  have hbound_ae : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)),
      ‖g t‖ ≤ (1 + D_dir t * Gφ) / 2 := by
    rw [uIoc_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have hsq := hg_sq_le t ht
    have h2 : |g t| ≤ (1 + g t ^ 2) / 2 := by
      nlinarith [sq_nonneg (|g t| - 1), sq_abs (g t)]
    linarith
  have hg_int : IntervalIntegrable g volume 0 T := by
    have hdom : IntervalIntegrable (fun t ↦ (1 + D_dir t * Gφ) / 2) volume 0 T :=
      (intervalIntegrable_const.add (hdir_time_int.mul_const Gφ)).div_const 2
    exact hdom.mono_fun' hg_aestr hbound_ae
  have hg2_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T := by
    have hae_sq : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)), ‖g t ^ 2‖ ≤ D_dir t * Gφ := by
      rw [uIoc_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hg_sq_le t ht
    exact (hdir_time_int.mul_const Gφ).mono_fun' (hg_aestr.pow 2) hae_sq
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hφ_obs_cont hI_deriv hg_int
  have hdiff_int : ∫ x, φ x * (ρ T x - ρ 0 x) = I T - I 0 := by
    have hpt : (fun x ↦ φ x * (ρ T x - ρ 0 x)) = fun x ↦ φ x * ρ T x - φ x * ρ 0 x := by
      ext x; ring
    rw [hpt, integral_sub hφ_intT hφ_int₀]
  have hcs_time := sq_intervalIntegral_le_mul_sq hT hg_int hg2_int
  have hg2_le_dir : (∫ t in (0 : ℝ)..T, g t ^ 2) ≤ (∫ t in (0 : ℝ)..T, D_dir t) * Gφ := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_ae_restrict hT hg2_int (hdir_time_int.mul_const Gφ) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hg_sq_le t ht
  have hed := fpe_weightedL2_energy_dissipation hT hν hν_pos hρ_reg hfodp_pde
    henergy_cont henergy_deriv hibp_prod hibp_grad hibp_div hdir_time_int
  have hET_nn : 0 ≤ weightedL2Inner ν_next (ρ T) (ρ T) :=
    weightedL2Inner_self_nonneg hν_pos (ρ T)
  have hdir_le : ∫ t in (0 : ℝ)..T, D_dir t ≤ weightedL2Inner ν_next (ρ 0) (ρ 0) / 2 := by
    dsimp [D_dir] at *; linarith
  calc (∫ x, φ x * (ρ T x - ρ 0 x)) ^ 2
      = (∫ t in (0 : ℝ)..T, g t) ^ 2 := by rw [hdiff_int, hftc]
    _ ≤ T * ∫ t in (0 : ℝ)..T, g t ^ 2 := hcs_time
    _ ≤ T * ((∫ t in (0 : ℝ)..T, D_dir t) * Gφ) :=
        mul_le_mul_of_nonneg_left hg2_le_dir hT
    _ ≤ T * ((weightedL2Inner ν_next (ρ 0) (ρ 0) / 2) * Gφ) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdir_le hGφ_nn) hT
    _ = (T / 2) * Gφ * weightedL2Inner ν_next (ρ 0) (ρ 0) := by ring

/-- **Direct Fokker--Planck PDE barrier-transport time lower bound**: if an FPE evolution
$\rho$ on $[0, T]$ toward $\nu_{\mathrm{next}}$ moves observable expectation by
$|\int \varphi (\rho(T) - \rho(0))| \ge \Delta m > 0$ across a barrier where
$\int \|\nabla \varphi\|^2 \nu_{\mathrm{next}} \le B \exp(-\kappa d^2)$ ($B > 0$), then the
required evolution horizon $T$ satisfies
$T \ge \frac{2 (\Delta m)^2}{B \|\rho(0)\|_{L^2(\nu_{\mathrm{next}}^{-1})}^2} \exp(\kappa d^2)$. -/
theorem fpe_barrier_transport_time_ge
    {ν_next : EuclideanSpace ℝ (Fin D) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T Δm B κ d : ℝ} (hT : 0 ≤ T)
    (hν : ContDiff ℝ 2 ν_next) (hν_pos : ∀ x, 0 < ν_next x)
    (hρ_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (ρ t))
    (hfodp_pde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s ↦ ρ s x) t = fokkerPlanckOp ν_next (ρ t) x)
    (henergy_cont : ContinuousOn
      (fun t ↦ weightedL2Inner ν_next (ρ t) (ρ t)) (Icc 0 T))
    (henergy_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt
        (fun s ↦ weightedL2Inner ν_next (ρ s) (ρ s))
        (2 * ∫ x, deriv (fun s ↦ ρ s x) t * ρ t x / ν_next x)
        (Ici t) t)
    (hibp_prod : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ (ρ t x / ν_next x) *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hibp_grad : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ ρ t z / ν_next z) x *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hibp_div : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ (ρ t x / ν_next x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) x)
        volume)
    (hdir_time_int : IntervalIntegrable
      (fun t ↦ ∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x)
      volume 0 T)
    (hdir_x_int : ∀ t ∈ Ioo 0 T,
      Integrable
        (fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x‖ ^ 2 * ν_next x)
        volume)
    (hφ : ContDiff ℝ 1 φ)
    (hφ_int₀ : Integrable (fun x ↦ φ x * ρ 0 x) volume)
    (hφ_intT : Integrable (fun x ↦ φ x * ρ T x) volume)
    (hφ_obs_cont : ContinuousOn (fun t ↦ ∫ x, φ x * ρ t x) (Icc 0 T))
    (hφ_obs_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt (fun s ↦ ∫ x, φ x * ρ s x)
        (∫ x, φ x * deriv (fun s ↦ ρ s x) t) (Ici t) t)
    (hφ_ibp_prod : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ φ x * (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hφ_ibp_grad : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i φ x *
          (ν_next x * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) x i))
        volume)
    (hφ_ibp_div : ∀ t ∈ Ioo 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ φ x * ProbabilityTheory.eucPartial i
          (fun y ↦ ν_next y * ProbabilityTheory.eucGrad (fun z ↦ ρ t z / ν_next z) y i) x)
        volume)
    (hφ_grad_int : Integrable (fun x ↦ ‖ProbabilityTheory.eucGrad φ x‖ ^ 2 * ν_next x) volume)
    (hΔm : 0 < Δm) (hB : 0 < B)
    (hmass : Δm ≤ |∫ x, φ x * (ρ T x - ρ 0 x)|)
    (hbarrier : (∫ x, ‖ProbabilityTheory.eucGrad φ x‖ ^ 2 * ν_next x) ≤
      B * Real.exp (-κ * d ^ 2)) :
    (2 * Δm ^ 2 / (B * weightedL2Inner ν_next (ρ 0) (ρ 0))) * Real.exp (κ * d ^ 2) ≤ T := by
  have hcs := fpe_observable_sq_le hT hν hν_pos hρ_reg hfodp_pde henergy_cont henergy_deriv
    hibp_prod hibp_grad hibp_div hdir_time_int hdir_x_int hφ hφ_int₀ hφ_intT
    hφ_obs_cont hφ_obs_deriv hφ_ibp_prod hφ_ibp_grad hφ_ibp_div hφ_grad_int
  have hsq_mass : Δm ^ 2 ≤ (∫ x, φ x * (ρ T x - ρ 0 x)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ hΔm.le hmass 2
  have hE0_nn : 0 ≤ weightedL2Inner ν_next (ρ 0) (ρ 0) :=
    weightedL2Inner_self_nonneg hν_pos (ρ 0)
  have hE0_pos : 0 < weightedL2Inner ν_next (ρ 0) (ρ 0) := by
    refine lt_of_le_of_ne hE0_nn ?_
    intro h0
    rw [← h0, mul_zero] at hcs
    nlinarith [sq_pos_of_pos hΔm]
  have hprod : Δm ^ 2 ≤ (T / 2) * (B * Real.exp (-κ * d ^ 2)) *
      weightedL2Inner ν_next (ρ 0) (ρ 0) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbarrier (div_nonneg hT two_pos.le)) hE0_nn
    exact hsq_mass.trans (hcs.trans hmul)
  have hden_pos : 0 < B * weightedL2Inner ν_next (ρ 0) (ρ 0) := mul_pos hB hE0_pos
  have hexp_pos : 0 < Real.exp (-κ * d ^ 2) := Real.exp_pos _
  have hinv_exp : (Real.exp (-κ * d ^ 2))⁻¹ = Real.exp (κ * d ^ 2) := by
    rw [← Real.exp_neg]; congr 1; ring
  have hdiv :
      2 * Δm ^ 2 / (B * weightedL2Inner ν_next (ρ 0) (ρ 0) * Real.exp (-κ * d ^ 2)) ≤ T := by
    rw [div_le_iff₀ (mul_pos hden_pos hexp_pos)]
    linarith
  calc (2 * Δm ^ 2 / (B * weightedL2Inner ν_next (ρ 0) (ρ 0))) * Real.exp (κ * d ^ 2)
      = 2 * Δm ^ 2 / (B * weightedL2Inner ν_next (ρ 0) (ρ 0) * Real.exp (-κ * d ^ 2)) := by
        rw [← hinv_exp]
        field_simp [hden_pos.ne', hexp_pos.ne']
    _ ≤ T := hdiv

end FPEBarrierTransport

end Papers.arxiv_2610_02081
