module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rick Manzanares, Jay-Anne Bulauan, "A
   Probabilistic Interpretation of the Ball Mapper Graph", arXiv:2608.11397 (v1),
   https://arxiv.org/abs/2608.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11397.TransportComparison
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Finite
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Ball Mapper: Relational Measures and Fused Gromov–Wasserstein Comparison

Formalizes pairwise relational structural costs, fused Gromov–Wasserstein discrepancies, endpoint
specializations to Wasserstein and Gromov–Wasserstein distances, pseudometric properties, Ball
Mapper relation matrices (shortest-path distance, normalized soft overlap, and soft-overlap
dissimilarity), and common ordered cover comparisons from Section 3.2 of Manzanares and Bulauan,
*A Probabilistic Interpretation of the Ball Mapper Graph* (`arXiv:2608.11397v1`).

## Main declarations

- **Relational structural cost and Gromov–Wasserstein objective bridge** (Section 3.2):
  `structuralPlanCost`, `structuralPlanCost_eq_gromovWassersteinObjective`, `structuralCost`,
  `structuralCost_nonneg`, `structuralCost_comm`, `structuralCost_eq_gromovWassersteinObjective`.
- **Fused Gromov–Wasserstein discrepancy** (Section 3.2):
  `fgwPlanCost`, `fgwCost`, `fgwCost_nonneg`, `fgwDiscrepancyPow`, `exists_min_fgwCost`,
  `fgwDiscrepancy`, `fgwDiscrepancy_nonneg`.
- **Endpoint specializations and pseudometric properties** (Section 3.2):
  `fgwDiscrepancy_zero_eta`, `fgwDiscrepancy_zero_eta_eq_wassersteinEDist`,
  `fgwDiscrepancy_one_eta`, `fgwDiscrepancy_one_eta_indep_features`,
  `fgwDiscrepancy_one_eta_eq_gromovWassersteinEDist`, `fgwDiscrepancy_comm`,
  `fgwDiscrepancy_self`, `fgwDiscrepancy_triangle`.
- **Ball Mapper relation matrices** (Section 3.2):
  `ProbBallMapperGraph.shortestPathRel`, `ProbBallMapperGraph.shortestPathRel_triangle`,
  `ProbBallMapperGraph.softOverlap_sq_le_diag_mul_diag`,
  `ProbBallMapperGraph.softOverlap_le_sqrt_vertexWeight_mul`,
  `ProbBallMapperGraph.normalizedSoftOverlap`, `ProbBallMapperGraph.softOverlapDissimilarity`,
  `ProbBallMapperGraph.softOverlapDissimilarity_diag_eq_spread`.
- **Common ordered cover comparisons and concrete witnesses** (Section 3.2):
  `ProbBallMapperGraph.commonVertexL1Dist`, `ProbBallMapperGraph.commonOverlapFrobeniusDist`,
  `ProbBallMapperGraph.commonOverlapFrobeniusDist_eq_frobenius_norm`,
  `FinProbCoupling.identityCoupling`, `commonCoverIdentityCoupling`,
  `fgwDiscrepancyPow_le_of_eq_vertexDist`, `sampleProbBallMapperGraph`,
  `sampleCoarseProbBallMapperGraph`, `sample_fgwDiscrepancy_unequal_card`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2608.11397v1`), Section 3.2:
pairwise relation functions and Gromov–Wasserstein structural cost (`structuralPlanCost`,
`structuralCost`, `structuralCost_eq_gromovWassersteinObjective`), fused Gromov–Wasserstein
discrepancy $\mathrm{FGW}_{p,\eta}(\mathsf{G}_X, \mathsf{G}_Y)$ (`fgwCost`, `exists_min_fgwCost`,
`fgwDiscrepancy`), $\eta = 0$ and $\eta = 1$ specializations (`fgwDiscrepancy_zero_eta`,
`fgwDiscrepancy_one_eta`, `fgwDiscrepancy_one_eta_eq_gromovWassersteinEDist`), symmetry,
reflexivity, and triangle inequality (`fgwDiscrepancy_comm`, `fgwDiscrepancy_self`,
`fgwDiscrepancy_triangle`), shortest-path and normalized soft-overlap relation choices
(`shortestPathRel`, `normalizedSoftOverlap`, `softOverlapDissimilarity`), and shared-cover
$\ell_1$, Frobenius, and identity-coupling comparisons (`commonVertexL1Dist`,
`commonOverlapFrobeniusDist`, `commonCoverIdentityCoupling`,
`fgwDiscrepancyPow_le_of_eq_vertexDist`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2608_11397

/-! ### 1. Relational Structural Cost and Gromov–Wasserstein Objective Bridge -/

section StructuralCost

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Relational structural cost $\sum_{i,k \in V_1} \sum_{j,\ell \in V_2} |R_1(i,k) - R_2(j,\ell)|^p
f(i,j) f(k,\ell)$ of a real plan $f : V_1 \times V_2 \to \mathbb{R}$. -/
noncomputable def structuralPlanCost (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (f : V₁ × V₂ → ℝ) : ℝ :=
  ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * f (i, j) * f (k, l)

/-- Unfolding formula for `structuralPlanCost`. -/
theorem structuralPlanCost_def (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (f : V₁ × V₂ → ℝ) :
    structuralPlanCost p R₁ R₂ f =
      ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * f (i, j) * f (k, l) := (rfl)

/-- Evaluation of `structuralPlanCost`. -/
@[simp, grind =]
theorem structuralPlanCost_apply (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (f : V₁ × V₂ → ℝ) :
    structuralPlanCost p R₁ R₂ f =
      ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * f (i, j) * f (k, l) := (rfl)

/-- Identification of `structuralPlanCost` with `TauCeti.gromovWassersteinObjective` on uncurried
real relation kernels. -/
theorem structuralPlanCost_eq_gromovWassersteinObjective (p : ℝ)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (f : V₁ × V₂ → ℝ) :
    structuralPlanCost p R₁ R₂ f =
      TauCeti.gromovWassersteinObjective p (Function.uncurry R₁) (Function.uncurry R₂) f := by
  rw [structuralPlanCost_def, TauCeti.gromovWassersteinObjective_def]
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair, Real.dist_eq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private lemma continuous_structuralPlanCost (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) :
    Continuous (structuralPlanCost p R₁ R₂) := by
  simp_rw [funext (structuralPlanCost_eq_gromovWassersteinObjective p R₁ R₂)]
  exact TauCeti.continuous_gromovWassersteinObjective p _ _

/-- Relational structural cost $\sum_{i,k \in V_1} \sum_{j,\ell \in V_2} |R_1(i,k) - R_2(j,\ell)|^p
\pi_{ij} \pi_{k\ell}$ associated with a coupling $\pi \in \Gamma(\mu_1, \mu_2)$. -/
noncomputable def structuralCost {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) : ℝ :=
  ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * π i j * π k l

/-- Unfolding formula for `structuralCost`. -/
theorem structuralCost_def {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    structuralCost p R₁ R₂ π =
      ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * π i j * π k l := (rfl)

/-- Evaluation of `structuralCost`. -/
@[simp, grind =]
theorem structuralCost_apply {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    structuralCost p R₁ R₂ π =
      ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * π i j * π k l := (rfl)

/-- `structuralCost` agrees with `structuralPlanCost` on the underlying real plan of $\pi$. -/
theorem structuralCost_eq_structuralPlanCost {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    structuralCost p R₁ R₂ π = structuralPlanCost p R₁ R₂ (fun q ↦ π q.1 q.2) := (rfl)

/-- Exact bridge between `structuralCost` and `TauCeti.gromovWassersteinObjective`. -/
theorem structuralCost_eq_gromovWassersteinObjective
    {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    structuralCost p R₁ R₂ π =
      TauCeti.gromovWassersteinObjective p (Function.uncurry R₁) (Function.uncurry R₂)
        (fun q ↦ π q.1 q.2) :=
  structuralPlanCost_eq_gromovWassersteinObjective p R₁ R₂ (fun q ↦ π q.1 q.2)

/-- Nonnegativity of `structuralCost` for every exponent $p \in \mathbb{R}$ and coupling $\pi$. -/
theorem structuralCost_nonneg {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    0 ≤ structuralCost p R₁ R₂ π :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (π.nonneg i j)) (π.nonneg k l)

/-- Symmetry of `structuralCost` under coupling transposition $\pi \mapsto \pi^\top$. -/
theorem structuralCost_comm {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p : ℝ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    structuralCost p R₁ R₂ π = structuralCost p R₂ R₁ π.transpose := by
  rw [structuralCost_def, structuralCost_def]
  calc ∑ i : V₁, ∑ k : V₁, ∑ j : V₂, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * π i j * π k l
      = ∑ i : V₁, ∑ j : V₂, ∑ k : V₁, ∑ l : V₂, |R₁ i k - R₂ j l| ^ p * π i j * π k l :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : V₂, ∑ i : V₁, ∑ l : V₂, ∑ k : V₁, |R₁ i k - R₂ j l| ^ p * π i j * π k l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : V₂, ∑ l : V₂, ∑ i : V₁, ∑ k : V₁,
          |R₂ j l - R₁ i k| ^ p * π.transpose j i * π.transpose l k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_sub_comm, FinProbCoupling.transpose_apply, FinProbCoupling.transpose_apply]

end StructuralCost

/-! ### 2. Fused Gromov–Wasserstein Discrepancy -/

section FusedGromovWasserstein

variable {X₁ X₂ V₁ V₂ Φ₁ Φ₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
  [Fintype X₁] [Fintype X₂] [Fintype V₁] [Fintype V₂]

/-- Fused Gromov–Wasserstein plan cost combining feature transport cost with weight $1 - \eta$ and
relational structural cost with weight $\eta$. -/
noncomputable def fgwPlanCost (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (f : V₁ × V₂ → ℝ) : ℝ :=
  (1 - η) * featureTransportPlanCost cost φ₁ φ₂ f + η * structuralPlanCost p R₁ R₂ f

/-- Unfolding formula for `fgwPlanCost`. -/
theorem fgwPlanCost_def (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (f : V₁ × V₂ → ℝ) :
    fgwPlanCost p η cost φ₁ φ₂ R₁ R₂ f =
      (1 - η) * featureTransportPlanCost cost φ₁ φ₂ f + η * structuralPlanCost p R₁ R₂ f := (rfl)

/-- Evaluation of `fgwPlanCost`. -/
@[simp, grind =]
theorem fgwPlanCost_apply (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (f : V₁ × V₂ → ℝ) :
    fgwPlanCost p η cost φ₁ φ₂ R₁ R₂ f =
      (1 - η) * featureTransportPlanCost cost φ₁ φ₂ f + η * structuralPlanCost p R₁ R₂ f := (rfl)

private lemma continuous_fgwPlanCost (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁)
    (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) :
    Continuous (fgwPlanCost p η cost φ₁ φ₂ R₁ R₂) := by
  have hfeat : Continuous (featureTransportPlanCost cost φ₁ φ₂) := by
    simp_rw [funext (featureTransportPlanCost_def cost φ₁ φ₂)]; fun_prop
  simp_rw [funext (fgwPlanCost_def p η cost φ₁ φ₂ R₁ R₂)]
  exact (continuous_const.mul hfeat).add
    (continuous_const.mul (continuous_structuralPlanCost p R₁ R₂))

/-- Fused Gromov–Wasserstein cost $(1 - \eta) \sum_{i,j} c(\phi_1(i), \phi_2(j)) \pi_{ij} +
\eta \sum_{i,k,j,\ell} |R_1(i,k) - R_2(j,\ell)|^p \pi_{ij} \pi_{k\ell}$ of a coupling $\pi$. -/
noncomputable def fgwCost {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) : ℝ :=
  (1 - η) * featureTransportCost cost φ₁ φ₂ π + η * structuralCost p R₁ R₂ π

/-- Unfolding formula for `fgwCost`. -/
theorem fgwCost_def {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    fgwCost p η cost φ₁ φ₂ R₁ R₂ π =
      (1 - η) * featureTransportCost cost φ₁ φ₂ π + η * structuralCost p R₁ R₂ π := (rfl)

/-- Evaluation of `fgwCost`. -/
@[simp, grind =]
theorem fgwCost_apply {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    fgwCost p η cost φ₁ φ₂ R₁ R₂ π =
      (1 - η) * featureTransportCost cost φ₁ φ₂ π + η * structuralCost p R₁ R₂ π := (rfl)

/-- Nonnegativity of `fgwCost` for $\eta \in [0, 1]$ and nonnegative feature costs. -/
theorem fgwCost_nonneg {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    {p η : ℝ} (hη : η ∈ Set.Icc 0 1) {cost : Φ₁ → Φ₂ → ℝ} {φ₁ : V₁ → Φ₁} {φ₂ : V₂ → Φ₂}
    (hcost : ∀ i j, 0 ≤ cost (φ₁ i) (φ₂ j)) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (π : FinProbCoupling μ₁ μ₂) :
    0 ≤ fgwCost p η cost φ₁ φ₂ R₁ R₂ π := by
  rw [fgwCost_def]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hη.2) (featureTransportCost_nonneg hcost π))
    (mul_nonneg hη.1 (structuralCost_nonneg p R₁ R₂ π))

private def couplingToPlan {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (π : FinProbCoupling μ₁ μ₂) : V₁ × V₂ → ℝ := fun q ↦ π q.1 q.2

private lemma couplingToPlan_mem {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (π : FinProbCoupling μ₁ μ₂) : couplingToPlan π ∈ couplingPlanSet μ₁ μ₂ :=
  ⟨fun q ↦ π.nonneg q.1 q.2, π.row_sum, π.col_sum⟩

private def couplingOfPlan {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    {f : V₁ × V₂ → ℝ} (hf : f ∈ couplingPlanSet μ₁ μ₂) : FinProbCoupling μ₁ μ₂ :=
  ⟨fun i j ↦ f (i, j), fun i j ↦ hf.1 (i, j), hf.2.1, hf.2.2⟩

/-- Minimum fused Gromov–Wasserstein cost $\inf_{\pi \in \Gamma(\nu_1, \nu_2)}
\mathrm{fgwCost}_{p,\eta}(\pi)$ between two probabilistic Ball Mapper graphs. -/
noncomputable def fgwDiscrepancyPow (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) : ℝ :=
  sInf (Set.range fun π : GraphCoupling G₁ G₂ ↦ fgwCost p η cost φ₁ φ₂ R₁ R₂ π)

/-- Unfolding formula for `fgwDiscrepancyPow`. -/
theorem fgwDiscrepancyPow_def (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ G₁ G₂ =
      sInf (Set.range fun π : GraphCoupling G₁ G₂ ↦ fgwCost p η cost φ₁ φ₂ R₁ R₂ π) := (rfl)

/-- Attainment of the minimum fused Gromov–Wasserstein cost over `GraphCoupling G₁ G₂`. -/
theorem exists_min_fgwCost (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    ∃ π : GraphCoupling G₁ G₂, ∀ σ : GraphCoupling G₁ G₂,
      fgwCost p η cost φ₁ φ₂ R₁ R₂ π ≤ fgwCost p η cost φ₁ φ₂ R₁ R₂ σ := by
  obtain ⟨f, hf, hmin⟩ := (isCompact_couplingPlanSet G₁.vertexDist G₂.vertexDist).exists_isMinOn
    ⟨_, couplingToPlan_mem (FinProbCoupling.productCoupling G₁.vertexDist G₂.vertexDist)⟩
    (continuous_fgwPlanCost p η cost φ₁ φ₂ R₁ R₂).continuousOn
  exact ⟨couplingOfPlan hf, fun σ ↦ isMinOn_iff.1 hmin _ (couplingToPlan_mem σ)⟩

private lemma bddBelow_range_fgwCost (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    BddBelow (Set.range fun π : GraphCoupling G₁ G₂ ↦ fgwCost p η cost φ₁ φ₂ R₁ R₂ π) := by
  obtain ⟨π₀, hπ₀⟩ := exists_min_fgwCost p η cost φ₁ φ₂ R₁ R₂ G₁ G₂
  exact ⟨fgwCost p η cost φ₁ φ₂ R₁ R₂ π₀, by rintro r ⟨σ, rfl⟩; exact hπ₀ σ⟩

/-- Every coupling bounds `fgwDiscrepancyPow` from above. -/
theorem fgwDiscrepancyPow_le (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    (π : GraphCoupling G₁ G₂) :
    fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ G₁ G₂ ≤ fgwCost p η cost φ₁ φ₂ R₁ R₂ π :=
  csInf_le (bddBelow_range_fgwCost p η cost φ₁ φ₂ R₁ R₂ G₁ G₂) ⟨π, rfl⟩

/-- A lower bound valid on every coupling bounds `fgwDiscrepancyPow` from below. -/
theorem le_fgwDiscrepancyPow (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂} {r : ℝ}
    (h : ∀ π : GraphCoupling G₁ G₂, r ≤ fgwCost p η cost φ₁ φ₂ R₁ R₂ π) :
    r ≤ fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ G₁ G₂ :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨π, rfl⟩; exact h π)

/-- Existence of an optimal coupling whose `fgwCost` equals `fgwDiscrepancyPow`. -/
theorem exists_fgwCost_eq_fgwDiscrepancyPow (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    ∃ π : GraphCoupling G₁ G₂,
      fgwCost p η cost φ₁ φ₂ R₁ R₂ π = fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ G₁ G₂ := by
  obtain ⟨π, hπ⟩ := exists_min_fgwCost p η cost φ₁ φ₂ R₁ R₂ G₁ G₂
  exact ⟨π, le_antisymm (le_fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ hπ)
    (fgwDiscrepancyPow_le p η cost φ₁ φ₂ R₁ R₂ π)⟩

/-- Nonnegativity of `fgwDiscrepancyPow` for $\eta \in [0, 1]$ and nonnegative feature costs. -/
theorem fgwDiscrepancyPow_nonneg {p η : ℝ} (hη : η ∈ Set.Icc 0 1)
    {cost : Φ₁ → Φ₂ → ℝ} {φ₁ : V₁ → Φ₁} {φ₂ : V₂ → Φ₂}
    (hcost : ∀ i j, 0 ≤ cost (φ₁ i) (φ₂ j)) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    0 ≤ fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ G₁ G₂ :=
  le_fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ fun π ↦ fgwCost_nonneg hη hcost R₁ R₂ π

/-- The fused Gromov–Wasserstein discrepancy $\mathrm{FGW}_{p,\eta}(\mathsf{G}_1, \mathsf{G}_2) =
(\min_{\pi \in \Gamma(\nu_1, \nu_2)} \mathrm{fgwCost}_{p,\eta}(\pi))^{1/p}$ on a pseudometric
feature space $\Phi$. -/
noncomputable def fgwDiscrepancy (p η : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) : ℝ :=
  (fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂) ^ (1 / p)

/-- Unfolding formula for `fgwDiscrepancy`. -/
theorem fgwDiscrepancy_def (p η : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancy p η φ₁ φ₂ R₁ R₂ G₁ G₂ =
      (fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂) ^ (1 / p) := (rfl)

/-- Nonnegativity of `fgwDiscrepancy` for $\eta \in [0, 1]$. -/
theorem fgwDiscrepancy_nonneg (p : ℝ) {η : ℝ} (hη : η ∈ Set.Icc 0 1)
    {Φ : Type*} [PseudoMetricSpace Φ] (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    0 ≤ fgwDiscrepancy p η φ₁ φ₂ R₁ R₂ G₁ G₂ := by
  have h0 : 0 ≤ fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂ :=
    fgwDiscrepancyPow_nonneg hη (φ₁ := φ₁) (φ₂ := φ₂)
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) R₁ R₂ G₁ G₂
  rw [fgwDiscrepancy_def]
  exact Real.rpow_nonneg h0 (1 / p)

end FusedGromovWasserstein

/-! ### 3. Endpoint Specializations and Pseudometric Properties -/

namespace FinProbCoupling

/-- The diagonal identity coupling $\pi_{ik} = \delta_{ik} \mu(\{i\}) \in \Gamma(\mu, \mu)$. -/
def identityCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (μ : FinProbMeasure V) : FinProbCoupling μ μ where
  entry i k := if i = k then μ {i} else 0
  nonneg' i k := by
    split_ifs
    · exact μ.nonneg {i}
    · exact le_rfl
  row_sum' i := by simp
  col_sum' k := by simp

/-- Unfolding formula for `FinProbCoupling.identityCoupling`. -/
theorem identityCoupling_def {V : Type*} [Fintype V] [DecidableEq V] (μ : FinProbMeasure V) :
    (identityCoupling μ : V → V → ℝ) = fun i k ↦ if i = k then μ {i} else 0 := (rfl)

/-- Entrywise evaluation of `FinProbCoupling.identityCoupling`. -/
@[simp, grind =]
theorem identityCoupling_apply {V : Type*} [Fintype V] [DecidableEq V]
    (μ : FinProbMeasure V) (i k : V) :
    identityCoupling μ i k = if i = k then μ {i} else 0 := (rfl)

end FinProbCoupling

section EndpointsAndMetric

variable {X₁ X₂ X₃ V₁ V₂ V₃ : Type*}
  [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace X₃]
  [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- At $\eta = 0$, `fgwDiscrepancyPow` reduces to `vertexWassersteinDistPow`. -/
theorem fgwDiscrepancyPow_zero_eta {Φ₁ Φ₂ : Type*} (p : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancyPow p 0 cost φ₁ φ₂ R₁ R₂ G₁ G₂ =
      vertexWassersteinDistPow cost φ₁ φ₂ G₁ G₂ := by
  rw [fgwDiscrepancyPow_def, vertexWassersteinDistPow_def]; congr 1; ext r; simp

/-- At $\eta = 0$, the fused Gromov–Wasserstein discrepancy reduces to the ordinary
$p$-Wasserstein vertex distance `vertexWassersteinDist`. -/
theorem fgwDiscrepancy_zero_eta (p : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancy p 0 φ₁ φ₂ R₁ R₂ G₁ G₂ = vertexWassersteinDist p φ₁ φ₂ G₁ G₂ := by
  rw [fgwDiscrepancy_def, vertexWassersteinDist_def, fgwDiscrepancyPow_zero_eta]

/-- Bridge from `fgwDiscrepancy` at $\eta = 0$ to `TauCeti.wassersteinEDist` on pushforward
vertex feature measures for $p > 0$. -/
theorem fgwDiscrepancy_zero_eta_eq_wassersteinEDist {Φ : Type*} [PseudoMetricSpace Φ]
    [MeasurableSpace Φ] [MeasurableSingletonClass Φ] {p : ℝ} (hp : 0 < p)
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    ENNReal.ofReal (fgwDiscrepancy p 0 φ₁ φ₂ R₁ R₂ G₁ G₂) =
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (G₁.featureMeasure φ₁) (G₂.featureMeasure φ₂) := by
  rw [fgwDiscrepancy_zero_eta, wassersteinEDist_featureMeasure_eq hp]

/-- At $\eta = 1$, `fgwDiscrepancyPow` equals the pure relational infimum over couplings. -/
theorem fgwDiscrepancyPow_one_eta {Φ₁ Φ₂ : Type*} (p : ℝ) (cost : Φ₁ → Φ₂ → ℝ)
    (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancyPow p 1 cost φ₁ φ₂ R₁ R₂ G₁ G₂ =
      sInf (Set.range fun π : GraphCoupling G₁ G₂ ↦ structuralCost p R₁ R₂ π) := by
  rw [fgwDiscrepancyPow_def]; congr 1; ext r; simp

/-- At $\eta = 1$, `fgwDiscrepancy` compares only the internal relational structures $R_1, R_2$. -/
theorem fgwDiscrepancy_one_eta (p : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancy p 1 φ₁ φ₂ R₁ R₂ G₁ G₂ =
      (sInf (Set.range fun π : GraphCoupling G₁ G₂ ↦ structuralCost p R₁ R₂ π)) ^ (1 / p) := by
  rw [fgwDiscrepancy_def, fgwDiscrepancyPow_one_eta]

/-- At $\eta = 1$, `fgwDiscrepancy` is completely independent of the vertex feature maps. -/
theorem fgwDiscrepancy_one_eta_indep_features (p : ℝ)
    {Φ Ψ : Type*} [PseudoMetricSpace Φ] [PseudoMetricSpace Ψ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (ψ₁ : V₁ → Ψ) (ψ₂ : V₂ → Ψ)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancy p 1 φ₁ φ₂ R₁ R₂ G₁ G₂ = fgwDiscrepancy p 1 ψ₁ ψ₂ R₁ R₂ G₁ G₂ := by
  rw [fgwDiscrepancy_one_eta, fgwDiscrepancy_one_eta]

/-- Bridge from `fgwDiscrepancy` at $\eta = 1$ to `TauCeti.gromovWassersteinEDist` for $p > 0$. -/
theorem fgwDiscrepancy_one_eta_eq_gromovWassersteinEDist
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
    {p : ℝ} (hp : 0 < p) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    ENNReal.ofReal (fgwDiscrepancy p 1 φ₁ φ₂ R₁ R₂ G₁ G₂) =
      TauCeti.gromovWassersteinEDist (ENNReal.ofReal p)
        G₁.vertexDist.toMeasure (Function.uncurry R₁)
        G₂.vertexDist.toMeasure (Function.uncurry R₂) := by
  set ep : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : ep ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp
  have hptop : ep ≠ ∞ := ENNReal.ofReal_ne_top
  have hptoReal : ep.toReal = p := ENNReal.toReal_ofReal hp.le
  let ω₁ : V₁ × V₁ → ℝ := Function.uncurry R₁
  let ω₂ : V₂ × V₂ → ℝ := Function.uncurry R₂
  have hdist_eq : ∀ π : GraphCoupling G₁ G₂,
      ENNReal.ofReal ((structuralCost p R₁ R₂ π) ^ (1 / p)) =
        TauCeti.gromovWassersteinDistortion ep ω₁ ω₂ (toTransportMatrix π).toPMF.toMeasure := by
    intro π
    set A := toTransportMatrix π
    have hAfun : A.toRealFun = fun q ↦ π q.1 q.2 := by
      ext ⟨i, j⟩
      rw [TauCeti.TransportMatrix.toRealFun_apply, toTransportMatrix_apply,
        ENNReal.toReal_ofReal (π.nonneg i j)]
    have hobj : structuralCost p R₁ R₂ π =
        (TauCeti.gromovWassersteinDistortion ep ω₁ ω₂ A.toPMF.toMeasure ^ p).toReal := by
      rw [structuralCost_eq_gromovWassersteinObjective, ← hAfun, ← hptoReal,
        A.gromovWassersteinObjective_toRealFun ω₁ ω₂ hp0 hptop]
    have hfin : TauCeti.gromovWassersteinDistortion ep ω₁ ω₂ A.toPMF.toMeasure ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp.le (A.gromovWassersteinDistortion_ne_top ω₁ ω₂ hp0 hptop)
    rw [← ENNReal.ofReal_rpow_of_nonneg (structuralCost_nonneg p R₁ R₂ π)
        (one_div_nonneg.mpr hp.le),
      hobj, ENNReal.ofReal_toReal hfin, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
      ENNReal.rpow_one]
  rw [FinProbMeasure.toMeasure_def, FinProbMeasure.toMeasure_def,
    TauCeti.gromovWassersteinEDist_eq_iInf_transportMatrix]
  refine le_antisymm (le_iInf fun A ↦ ?_) ?_
  · let π : GraphCoupling G₁ G₂ := ofTransportMatrix A
    have hA : toTransportMatrix π = A :=
      (finProbCouplingEquivTransportMatrix G₁.vertexDist G₂.vertexDist).right_inv A
    have hle_pow : fgwDiscrepancyPow p 1 (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂ ≤
        structuralCost p R₁ R₂ π := by
      simpa [fgwCost_def] using
        fgwDiscrepancyPow_le p 1 (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ π
    have h0pow : 0 ≤ fgwDiscrepancyPow p 1 (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂ :=
      fgwDiscrepancyPow_nonneg ⟨zero_le_one, le_rfl⟩ (φ₁ := φ₁) (φ₂ := φ₂)
        (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) R₁ R₂ G₁ G₂
    calc ENNReal.ofReal (fgwDiscrepancy p 1 φ₁ φ₂ R₁ R₂ G₁ G₂)
        ≤ ENNReal.ofReal ((structuralCost p R₁ R₂ π) ^ (1 / p)) :=
          ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow h0pow hle_pow (one_div_nonneg.mpr hp.le))
      _ = TauCeti.gromovWassersteinDistortion ep ω₁ ω₂ A.toPMF.toMeasure := by
          rw [hdist_eq π, hA]
  · obtain ⟨π₀, hπ₀⟩ :=
      exists_fgwCost_eq_fgwDiscrepancyPow p 1 (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂
    have hπ₀' : structuralCost p R₁ R₂ π₀ =
        fgwDiscrepancyPow p 1 (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂ := by
      simpa [fgwCost_def] using hπ₀
    calc (⨅ A : TauCeti.TransportMatrix G₁.vertexDist.toPMF G₂.vertexDist.toPMF,
          TauCeti.gromovWassersteinDistortion ep ω₁ ω₂ A.toPMF.toMeasure)
        ≤ TauCeti.gromovWassersteinDistortion ep ω₁ ω₂
            (toTransportMatrix π₀).toPMF.toMeasure := iInf_le _ (toTransportMatrix π₀)
      _ = ENNReal.ofReal (fgwDiscrepancy p 1 φ₁ φ₂ R₁ R₂ G₁ G₂) := by
          rw [← hdist_eq π₀, fgwDiscrepancy_def, hπ₀']

private lemma fgwCost_comm {Φ₁ Φ₂ : Type*} {μ₁ : FinProbMeasure V₁} {μ₂ : FinProbMeasure V₂}
    (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V₁ → Φ₁) (φ₂ : V₂ → Φ₂)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (π : FinProbCoupling μ₁ μ₂) :
    fgwCost p η cost φ₁ φ₂ R₁ R₂ π =
      fgwCost p η (Function.swap cost) φ₂ φ₁ R₂ R₁ π.transpose := by
  rw [fgwCost_def, fgwCost_def, structuralCost_comm]
  congr 2; rw [featureTransportCost_def, featureTransportCost_def, Finset.sum_comm]; rfl

/-- Symmetry of `fgwDiscrepancy` in $(\mathsf{G}_1, \phi_1, R_1)$ and
$(\mathsf{G}_2, \phi_2, R_2)$. -/
theorem fgwDiscrepancy_comm (p η : ℝ) {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂) :
    fgwDiscrepancy p η φ₁ φ₂ R₁ R₂ G₁ G₂ = fgwDiscrepancy p η φ₂ φ₁ R₂ R₁ G₂ G₁ := by
  have hswap : Function.swap (fun u v : Φ ↦ dist u v ^ p) = fun u v : Φ ↦ dist u v ^ p := by
    ext u v; simp [Function.swap, dist_comm]
  rw [fgwDiscrepancy_def, fgwDiscrepancy_def]
  congr 1
  refine le_antisymm (le_fgwDiscrepancyPow _ _ _ _ _ _ _ fun σ ↦ ?_)
    (le_fgwDiscrepancyPow _ _ _ _ _ _ _ fun π ↦ ?_)
  · have h := fgwDiscrepancyPow_le p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ σ.transpose
    rwa [fgwCost_comm, hswap, show σ.transpose.transpose = σ from rfl] at h
  · have h := fgwDiscrepancyPow_le p η (fun u v : Φ ↦ dist u v ^ p) φ₂ φ₁ R₂ R₁ π.transpose
    rwa [fgwCost_comm, hswap, show π.transpose.transpose = π from rfl] at h

/-- Reflexivity of `fgwDiscrepancy`: for $p > 0$ and $\eta \in [0, 1]$, comparing any
probabilistic Ball Mapper graph with itself yields discrepancy $0$. -/
theorem fgwDiscrepancy_self {X V Φ : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Φ]
    [Fintype X] [Fintype V] {p η : ℝ} (hp : 0 < p) (hη : η ∈ Set.Icc 0 1)
    (φ : V → Φ) (R : V → V → ℝ) (G : ProbBallMapperGraph X V) :
    fgwDiscrepancy p η φ φ R R G G = 0 := by
  classical
  let π : GraphCoupling G G := FinProbCoupling.identityCoupling G.vertexDist
  have hfeat : featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ φ π = 0 := by
    rw [featureTransportCost_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [dist_self, Real.zero_rpow hp.ne', zero_mul]
    · simp [π, hij]
  have hstruct : structuralCost p R R π = 0 := by
    rw [structuralCost_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hij : i = j
    · by_cases hkl : k = l
      · subst hij; subst hkl
        rw [sub_self, abs_zero, Real.zero_rpow hp.ne', zero_mul, zero_mul]
      · simp [π, hkl]
    · simp [π, hij]
  have hcost0 : fgwCost p η (fun u v : Φ ↦ dist u v ^ p) φ φ R R π = 0 := by
    rw [fgwCost_def, hfeat, hstruct, mul_zero, mul_zero, add_zero]
  have hpow0 : fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ φ R R G G = 0 :=
    le_antisymm ((fgwDiscrepancyPow_le p η _ φ φ R R π).trans_eq hcost0)
      (fgwDiscrepancyPow_nonneg hη (φ₁ := φ) (φ₂ := φ)
        (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) R R G G)
  rw [fgwDiscrepancy_def, hpow0, Real.zero_rpow (one_div_ne_zero hp.ne')]

private lemma rpow_inv_mul_rpow {c d p : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 < p) :
    (c ^ (1 / p) * d) ^ p = c * d ^ p := by
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) hd, ← Real.rpow_mul hc,
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma weighted_sum_rpow_add_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p)
    {c a b : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    (∑ x : ι, c x * (a x + b x) ^ p) ^ (1 / p) ≤
      (∑ x : ι, c x * a x ^ p) ^ (1 / p) + (∑ x : ι, c x * b x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : ι → ℝ := fun x ↦ c x ^ (1 / p) * a x
  let g : ι → ℝ := fun x ↦ c x ^ (1 / p) * b x
  have hf : ∀ x, |f x| ^ p = c x * a x ^ p := fun x ↦ by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc x) _) (ha x)),
      rpow_inv_mul_rpow (hc x) (ha x) hp0]
  have hg : ∀ x, |g x| ^ p = c x * b x ^ p := fun x ↦ by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc x) _) (hb x)),
      rpow_inv_mul_rpow (hc x) (hb x) hp0]
  have hfg : ∀ x, |f x + g x| ^ p = c x * (a x + b x) ^ p := fun x ↦ by
    have hadd : f x + g x = c x ^ (1 / p) * (a x + b x) := (mul_add _ _ _).symm
    rw [hadd, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc x) _) (add_nonneg (ha x) (hb x))),
      rpow_inv_mul_rpow (hc x) (add_nonneg (ha x) (hb x)) hp0]
  simpa only [hf, hg, hfg] using Real.Lp_add_le Finset.univ f g hp

private lemma two_block_rpow_add_le {α β : Type*} [Fintype α] [Fintype β] {p : ℝ} (hp : 1 ≤ p)
    {c₁ a₁ b₁ : α → ℝ} {c₂ a₂ b₂ : β → ℝ}
    (hc₁ : ∀ x, 0 ≤ c₁ x) (ha₁ : ∀ x, 0 ≤ a₁ x) (hb₁ : ∀ x, 0 ≤ b₁ x)
    (hc₂ : ∀ y, 0 ≤ c₂ y) (ha₂ : ∀ y, 0 ≤ a₂ y) (hb₂ : ∀ y, 0 ≤ b₂ y) :
    ((∑ x : α, c₁ x * (a₁ x + b₁ x) ^ p) + (∑ y : β, c₂ y * (a₂ y + b₂ y) ^ p)) ^ (1 / p) ≤
      ((∑ x : α, c₁ x * a₁ x ^ p) + (∑ y : β, c₂ y * a₂ y ^ p)) ^ (1 / p) +
        ((∑ x : α, c₁ x * b₁ x ^ p) + (∑ y : β, c₂ y * b₂ y ^ p)) ^ (1 / p) := by
  have h := weighted_sum_rpow_add_le (ι := α ⊕ β) hp (c := Sum.elim c₁ c₂)
    (a := Sum.elim a₁ a₂) (b := Sum.elim b₁ b₂)
    (fun z ↦ Sum.casesOn z hc₁ hc₂) (fun z ↦ Sum.casesOn z ha₁ ha₂)
    (fun z ↦ Sum.casesOn z hb₁ hb₂)
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h

private noncomputable def gluedWeight {G₁ : ProbBallMapperGraph X₁ V₁}
    {G₂ : ProbBallMapperGraph X₂ V₂} {G₃ : ProbBallMapperGraph X₃ V₃}
    (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃) (i : V₁) (j : V₂) (m : V₃) : ℝ :=
  if G₂.vertexWeight j = 0 then 0 else π₁₂ i j * π₂₃ j m / G₂.vertexWeight j

private lemma gluedWeight_nonneg {G₁ : ProbBallMapperGraph X₁ V₁}
    {G₂ : ProbBallMapperGraph X₂ V₂} {G₃ : ProbBallMapperGraph X₃ V₃}
    (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃) (i : V₁) (j : V₂) (m : V₃) :
    0 ≤ gluedWeight π₁₂ π₂₃ i j m := by
  unfold gluedWeight
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (π₁₂.nonneg i j) (π₂₃.nonneg j m)) (G₂.vertexWeight_nonneg j)

private lemma sum_gluedWeight_right {G₁ : ProbBallMapperGraph X₁ V₁}
    {G₂ : ProbBallMapperGraph X₂ V₂} {G₃ : ProbBallMapperGraph X₃ V₃}
    (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃) (i : V₁) (j : V₂) :
    ∑ m : V₃, gluedWeight π₁₂ π₂₃ i j m = π₁₂ i j := by
  unfold gluedWeight
  by_cases hj : G₂.vertexWeight j = 0
  · have hj' : G₂.vertexDist {j} = 0 := by rwa [← G₂.vertexWeight_apply]
    have hπ0 : π₁₂ i j = 0 := le_antisymm ((π₁₂.le_col i j).trans_eq hj') (π₁₂.nonneg i j)
    simp [hπ0]
  · have hite : ∀ m : V₃, (if G₂.vertexWeight j = 0 then 0
        else π₁₂ i j * π₂₃ j m / G₂.vertexWeight j) =
        (π₁₂ i j / G₂.vertexWeight j) * π₂₃ j m := fun m ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; ring
    simp_rw [hite, ← Finset.mul_sum, π₂₃.row_sum j, ← G₂.vertexWeight_apply j,
      div_mul_cancel₀ _ hj]

private lemma sum_gluedWeight_left {G₁ : ProbBallMapperGraph X₁ V₁}
    {G₂ : ProbBallMapperGraph X₂ V₂} {G₃ : ProbBallMapperGraph X₃ V₃}
    (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃) (j : V₂) (m : V₃) :
    ∑ i : V₁, gluedWeight π₁₂ π₂₃ i j m = π₂₃ j m := by
  unfold gluedWeight
  by_cases hj : G₂.vertexWeight j = 0
  · have hj' : G₂.vertexDist {j} = 0 := by rwa [← G₂.vertexWeight_apply]
    have hπ0 : π₂₃ j m = 0 := le_antisymm ((π₂₃.le_row j m).trans_eq hj') (π₂₃.nonneg j m)
    simp [hπ0]
  · have hite : ∀ i : V₁, (if G₂.vertexWeight j = 0 then 0
        else π₁₂ i j * π₂₃ j m / G₂.vertexWeight j) =
        (π₂₃ j m / G₂.vertexWeight j) * π₁₂ i j := fun i ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; ring
    simp_rw [hite, ← Finset.mul_sum, π₁₂.col_sum j, ← G₂.vertexWeight_apply j,
      div_mul_cancel₀ _ hj]

private noncomputable def gluedCoupling {G₁ : ProbBallMapperGraph X₁ V₁}
    {G₂ : ProbBallMapperGraph X₂ V₂} {G₃ : ProbBallMapperGraph X₃ V₃}
    (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃) : GraphCoupling G₁ G₃ where
  entry i m := ∑ j : V₂, gluedWeight π₁₂ π₂₃ i j m
  nonneg' i m := Finset.sum_nonneg fun j _ ↦ gluedWeight_nonneg π₁₂ π₂₃ i j m
  row_sum' i := by rw [Finset.sum_comm]; simp_rw [sum_gluedWeight_right, π₁₂.row_sum i]
  col_sum' m := by rw [Finset.sum_comm]; simp_rw [sum_gluedWeight_left, π₂₃.col_sum m]

private lemma single_marginal_feature {A U W Φ : Type*} [Fintype A] [Fintype U] [Fintype W]
    [PseudoMetricSpace Φ] {μU : FinProbMeasure U} {μW : FinProbMeasure W}
    (p₁ : A → U) (p₂ : A → W) (wt : A → ℝ) (σ : FinProbCoupling μU μW)
    (hmarg : ∀ g : U → W → ℝ, ∑ a : A, g (p₁ a) (p₂ a) * wt a = ∑ u : U, ∑ v : W, g u v * σ u v)
    (p s : ℝ) (φU : U → Φ) (φW : W → Φ) :
    (∑ a : A, (s * wt a) * dist (φU (p₁ a)) (φW (p₂ a)) ^ p) =
      s * featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φU φW σ := by
  have hpull : ∀ a : A, (s * wt a) * dist (φU (p₁ a)) (φW (p₂ a)) ^ p =
      (s * dist (φU (p₁ a)) (φW (p₂ a)) ^ p) * wt a := fun _ ↦ by ring
  simp_rw [hpull]
  rw [hmarg (fun u v ↦ s * dist (φU u) (φW v) ^ p), featureTransportCost_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]; simp_rw [mul_assoc]

private lemma double_marginal_structural {A U W : Type*} [Fintype A] [Fintype U] [Fintype W]
    {μU : FinProbMeasure U} {μW : FinProbMeasure W}
    (p₁ : A → U) (p₂ : A → W) (wt : A → ℝ) (σ : FinProbCoupling μU μW)
    (hmarg : ∀ g : U → W → ℝ, ∑ a : A, g (p₁ a) (p₂ a) * wt a = ∑ u : U, ∑ v : W, g u v * σ u v)
    (p s : ℝ) (RU : U → U → ℝ) (RW : W → W → ℝ) :
    (∑ q : A × A, (s * (wt q.1 * wt q.2)) * |RU (p₁ q.1) (p₁ q.2) - RW (p₂ q.1) (p₂ q.2)| ^ p) =
      s * structuralCost p RU RW σ := by
  rw [Fintype.sum_prod_type]
  have step1 : ∀ a₁ : A,
      (∑ a₂ : A, (s * (wt a₁ * wt a₂)) * |RU (p₁ a₁) (p₁ a₂) - RW (p₂ a₁) (p₂ a₂)| ^ p) =
        ∑ k : U, ∑ l : W, (s * |RU (p₁ a₁) k - RW (p₂ a₁) l| ^ p * wt a₁) * σ k l := fun a₁ ↦ by
    have hp2 : ∀ a₂ : A, (s * (wt a₁ * wt a₂)) * |RU (p₁ a₁) (p₁ a₂) - RW (p₂ a₁) (p₂ a₂)| ^ p =
        (s * |RU (p₁ a₁) (p₁ a₂) - RW (p₂ a₁) (p₂ a₂)| ^ p * wt a₁) * wt a₂ := fun _ ↦ by ring
    simp_rw [hp2]
    exact hmarg fun k l ↦ s * |RU (p₁ a₁) k - RW (p₂ a₁) l| ^ p * wt a₁
  simp_rw [step1]
  rw [Finset.sum_comm]
  have step2 : ∀ k : U,
      (∑ a₁ : A, ∑ l : W, (s * |RU (p₁ a₁) k - RW (p₂ a₁) l| ^ p * wt a₁) * σ k l) =
        ∑ l : W, ∑ i : U, ∑ j : W, (s * |RU i k - RW j l| ^ p * σ k l) * σ i j := fun k ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hp1 : ∀ a₁ : A, (s * |RU (p₁ a₁) k - RW (p₂ a₁) l| ^ p * wt a₁) * σ k l =
        (s * |RU (p₁ a₁) k - RW (p₂ a₁) l| ^ p * σ k l) * wt a₁ := fun _ ↦ by ring
    simp_rw [hp1]
    exact hmarg fun i j ↦ s * |RU i k - RW j l| ^ p * σ k l
  simp_rw [step2]
  calc (∑ k : U, ∑ l : W, ∑ i : U, ∑ j : W, (s * |RU i k - RW j l| ^ p * σ k l) * σ i j)
      = ∑ k : U, ∑ i : U, ∑ l : W, ∑ j : W, (s * |RU i k - RW j l| ^ p * σ k l) * σ i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : U, ∑ k : U, ∑ l : W, ∑ j : W, (s * |RU i k - RW j l| ^ p * σ k l) * σ i j :=
        Finset.sum_comm
    _ = ∑ i : U, ∑ k : U, ∑ j : W, ∑ l : W, s * (|RU i k - RW j l| ^ p * σ i j * σ k l) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = s * structuralCost p RU RW σ := by
        rw [structuralCost_def]
        simp_rw [← Finset.mul_sum]

private lemma marg_glued_12 {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    {G₃ : ProbBallMapperGraph X₃ V₃} (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃)
    (g : V₁ → V₂ → ℝ) :
    (∑ t : V₁ × V₂ × V₃, g t.1 t.2.1 * gluedWeight π₁₂ π₂₃ t.1 t.2.1 t.2.2) =
      ∑ i : V₁, ∑ j : V₂, g i j * π₁₂ i j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum, sum_gluedWeight_right]

private lemma marg_glued_23 {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    {G₃ : ProbBallMapperGraph X₃ V₃} (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃)
    (g : V₂ → V₃ → ℝ) :
    (∑ t : V₁ × V₂ × V₃, g t.2.1 t.2.2 * gluedWeight π₁₂ π₂₃ t.1 t.2.1 t.2.2) =
      ∑ j : V₂, ∑ m : V₃, g j m * π₂₃ j m := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, sum_gluedWeight_left]

private lemma marg_glued_13 {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    {G₃ : ProbBallMapperGraph X₃ V₃} (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃)
    (g : V₁ → V₃ → ℝ) :
    (∑ t : V₁ × V₂ × V₃, g t.1 t.2.2 * gluedWeight π₁₂ π₂₃ t.1 t.2.1 t.2.2) =
      ∑ i : V₁, ∑ m : V₃, g i m * gluedCoupling π₁₂ π₂₃ i m := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum]
  rfl

private lemma fgw_rpow_triangle_of_bounds {A : Type*} [Fintype A]
    {p η : ℝ} (hp : 1 ≤ p) (hη : η ∈ Set.Icc 0 1)
    {wt : A → ℝ} (hwt : ∀ t, 0 ≤ wt t)
    {a₁ b₁ : A → ℝ} (ha₁ : ∀ t, 0 ≤ a₁ t) (hb₁ : ∀ t, 0 ≤ b₁ t)
    {a₂ b₂ : A × A → ℝ} (ha₂ : ∀ q, 0 ≤ a₂ q) (hb₂ : ∀ q, 0 ≤ b₂ q)
    {c₁₃ c₁₂ c₂₃ : ℝ} (hc₁₃ : 0 ≤ c₁₃)
    (h13 : c₁₃ ≤ (∑ t : A, ((1 - η) * wt t) * (a₁ t + b₁ t) ^ p) +
      (∑ q : A × A, (η * (wt q.1 * wt q.2)) * (a₂ q + b₂ q) ^ p))
    (h12 : c₁₂ = (∑ t : A, ((1 - η) * wt t) * a₁ t ^ p) +
      (∑ q : A × A, (η * (wt q.1 * wt q.2)) * a₂ q ^ p))
    (h23 : c₂₃ = (∑ t : A, ((1 - η) * wt t) * b₁ t ^ p) +
      (∑ q : A × A, (η * (wt q.1 * wt q.2)) * b₂ q ^ p)) :
    c₁₃ ^ (1 / p) ≤ c₁₂ ^ (1 / p) + c₂₃ ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc₁ : ∀ t : A, 0 ≤ (1 - η) * wt t := fun t ↦ mul_nonneg (sub_nonneg.mpr hη.2) (hwt t)
  have hc₂ : ∀ q : A × A, 0 ≤ η * (wt q.1 * wt q.2) :=
    fun q ↦ mul_nonneg hη.1 (mul_nonneg (hwt q.1) (hwt q.2))
  rw [h12, h23]
  exact (Real.rpow_le_rpow hc₁₃ h13 (one_div_nonneg.mpr hp0.le)).trans
    (two_block_rpow_add_le hp hc₁ ha₁ hb₁ hc₂ ha₂ hb₂)

private lemma feature_sum_triangle_le {A U₁ U₂ U₃ Φ : Type*}
    [Fintype A] [Fintype U₁] [Fintype U₃] [PseudoMetricSpace Φ]
    {μ₁ : FinProbMeasure U₁} {μ₃ : FinProbMeasure U₃}
    (p₁ : A → U₁) (p₂ : A → U₂) (p₃ : A → U₃) (wt : A → ℝ) (hwt : ∀ t, 0 ≤ wt t)
    (π₁₃ : FinProbCoupling μ₁ μ₃)
    (hm13 : ∀ g : U₁ → U₃ → ℝ, ∑ a : A, g (p₁ a) (p₃ a) * wt a = ∑ i, ∑ m, g i m * π₁₃ i m)
    {p s : ℝ} (hp0 : 0 ≤ p) (hs : 0 ≤ s) (φ₁ : U₁ → Φ) (φ₂ : U₂ → Φ) (φ₃ : U₃ → Φ) :
    s * featureTransportCost (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₃ π₁₃ ≤
      ∑ t : A, (s * wt t) *
        (dist (φ₁ (p₁ t)) (φ₂ (p₂ t)) + dist (φ₂ (p₂ t)) (φ₃ (p₃ t))) ^ p := by
  rw [← single_marginal_feature p₁ p₃ wt π₁₃ hm13 p s φ₁ φ₃]
  exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (dist_triangle (φ₁ (p₁ t)) (φ₂ (p₂ t)) (φ₃ (p₃ t))) hp0)
    (mul_nonneg hs (hwt t))

private lemma structural_sum_triangle_le {A U₁ U₂ U₃ : Type*}
    [Fintype A] [Fintype U₁] [Fintype U₃]
    {μ₁ : FinProbMeasure U₁} {μ₃ : FinProbMeasure U₃}
    (p₁ : A → U₁) (p₂ : A → U₂) (p₃ : A → U₃) (wt : A → ℝ) (hwt : ∀ t, 0 ≤ wt t)
    (π₁₃ : FinProbCoupling μ₁ μ₃)
    (hm13 : ∀ g : U₁ → U₃ → ℝ, ∑ a : A, g (p₁ a) (p₃ a) * wt a = ∑ i, ∑ m, g i m * π₁₃ i m)
    {p s : ℝ} (hp0 : 0 ≤ p) (hs : 0 ≤ s)
    (R₁ : U₁ → U₁ → ℝ) (R₂ : U₂ → U₂ → ℝ) (R₃ : U₃ → U₃ → ℝ) :
    s * structuralCost p R₁ R₃ π₁₃ ≤
      ∑ q : A × A, (s * (wt q.1 * wt q.2)) *
        (|R₁ (p₁ q.1) (p₁ q.2) - R₂ (p₂ q.1) (p₂ q.2)| +
          |R₂ (p₂ q.1) (p₂ q.2) - R₃ (p₃ q.1) (p₃ q.2)|) ^ p := by
  rw [← double_marginal_structural p₁ p₃ wt π₁₃ hm13 p s R₁ R₃]
  exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _)
      (abs_sub_le (R₁ (p₁ q.1) (p₁ q.2)) (R₂ (p₂ q.1) (p₂ q.2)) (R₃ (p₃ q.1) (p₃ q.2))) hp0)
    (mul_nonneg hs (mul_nonneg (hwt q.1) (hwt q.2)))

private lemma fgwDiscrepancy_triangle_aux {p η : ℝ} (hp : 1 ≤ p) (hη : η ∈ Set.Icc 0 1)
    {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (φ₃ : V₃ → Φ)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (R₃ : V₃ → V₃ → ℝ)
    {G₁ : ProbBallMapperGraph X₁ V₁} {G₂ : ProbBallMapperGraph X₂ V₂}
    {G₃ : ProbBallMapperGraph X₃ V₃}
    (π₁₂ : GraphCoupling G₁ G₂) (π₂₃ : GraphCoupling G₂ G₃) :
    (fgwCost p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₃ R₁ R₃ (gluedCoupling π₁₂ π₂₃)) ^ (1 / p) ≤
      (fgwCost p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ π₁₂) ^ (1 / p) +
        (fgwCost p η (fun u v : Φ ↦ dist u v ^ p) φ₂ φ₃ R₂ R₃ π₂₃) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let wt : V₁ × V₂ × V₃ → ℝ := fun t ↦ gluedWeight π₁₂ π₂₃ t.1 t.2.1 t.2.2
  let a₁ : V₁ × V₂ × V₃ → ℝ := fun t ↦ dist (φ₁ t.1) (φ₂ t.2.1)
  let b₁ : V₁ × V₂ × V₃ → ℝ := fun t ↦ dist (φ₂ t.2.1) (φ₃ t.2.2)
  let a₂ : (V₁ × V₂ × V₃) × (V₁ × V₂ × V₃) → ℝ :=
    fun q ↦ |R₁ q.1.1 q.2.1 - R₂ q.1.2.1 q.2.2.1|
  let b₂ : (V₁ × V₂ × V₃) × (V₁ × V₂ × V₃) → ℝ :=
    fun q ↦ |R₂ q.1.2.1 q.2.2.1 - R₃ q.1.2.2 q.2.2.2|
  have hwt : ∀ t, 0 ≤ wt t := fun t ↦ gluedWeight_nonneg π₁₂ π₂₃ t.1 t.2.1 t.2.2
  have hf12 := single_marginal_feature (·.1) (·.2.1) wt π₁₂ (marg_glued_12 π₁₂ π₂₃)
    p (1 - η) φ₁ φ₂
  have hs12 := double_marginal_structural (·.1) (·.2.1) wt π₁₂ (marg_glued_12 π₁₂ π₂₃)
    p η R₁ R₂
  have hf23 := single_marginal_feature (·.2.1) (·.2.2) wt π₂₃ (marg_glued_23 π₁₂ π₂₃)
    p (1 - η) φ₂ φ₃
  have hs23 := double_marginal_structural (·.2.1) (·.2.2) wt π₂₃ (marg_glued_23 π₁₂ π₂₃)
    p η R₂ R₃
  have hf13 := feature_sum_triangle_le (·.1) (·.2.1) (·.2.2) wt hwt
    (gluedCoupling π₁₂ π₂₃) (marg_glued_13 π₁₂ π₂₃) hp0.le (sub_nonneg.mpr hη.2) φ₁ φ₂ φ₃
  have hs13 := structural_sum_triangle_le (·.1) (·.2.1) (·.2.2) wt hwt
    (gluedCoupling π₁₂ π₂₃) (marg_glued_13 π₁₂ π₂₃) hp0.le hη.1 R₁ R₂ R₃
  have h13 := (fgwCost_def p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₃ R₁ R₃
    (gluedCoupling π₁₂ π₂₃)).trans_le (add_le_add hf13 hs13)
  have h12 := (fgwCost_def p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ π₁₂).trans
    (congrArg₂ (· + ·) hf12.symm hs12.symm)
  have h23 := (fgwCost_def p η (fun u v : Φ ↦ dist u v ^ p) φ₂ φ₃ R₂ R₃ π₂₃).trans
    (congrArg₂ (· + ·) hf23.symm hs23.symm)
  have hc₁₃ :
      0 ≤ fgwCost p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₃ R₁ R₃ (gluedCoupling π₁₂ π₂₃) :=
    fgwCost_nonneg hη (cost := fun u v : Φ ↦ dist u v ^ p) (φ₁ := φ₁) (φ₂ := φ₃)
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) R₁ R₃ (gluedCoupling π₁₂ π₂₃)
  exact fgw_rpow_triangle_of_bounds hp hη (wt := wt) (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    hwt (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    hc₁₃ h13 h12 h23

/-- Triangle inequality for `fgwDiscrepancy` when $p \ge 1$ and $\eta \in [0, 1]$. -/
theorem fgwDiscrepancy_triangle {p η : ℝ} (hp : 1 ≤ p) (hη : η ∈ Set.Icc 0 1)
    {Φ : Type*} [PseudoMetricSpace Φ]
    (φ₁ : V₁ → Φ) (φ₂ : V₂ → Φ) (φ₃ : V₃ → Φ)
    (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ) (R₃ : V₃ → V₃ → ℝ)
    (G₁ : ProbBallMapperGraph X₁ V₁) (G₂ : ProbBallMapperGraph X₂ V₂)
    (G₃ : ProbBallMapperGraph X₃ V₃) :
    fgwDiscrepancy p η φ₁ φ₃ R₁ R₃ G₁ G₃ ≤
      fgwDiscrepancy p η φ₁ φ₂ R₁ R₂ G₁ G₂ + fgwDiscrepancy p η φ₂ φ₃ R₂ R₃ G₂ G₃ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨π₁₂, hπ₁₂⟩ :=
    exists_fgwCost_eq_fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₂ R₁ R₂ G₁ G₂
  obtain ⟨π₂₃, hπ₂₃⟩ :=
    exists_fgwCost_eq_fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ₂ φ₃ R₂ R₃ G₂ G₃
  have hpow₁₃_nn :
      0 ≤ fgwDiscrepancyPow p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₃ R₁ R₃ G₁ G₃ :=
    fgwDiscrepancyPow_nonneg hη (φ₁ := φ₁) (φ₂ := φ₃)
      (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) R₁ R₃ G₁ G₃
  have h1 := Real.rpow_le_rpow hpow₁₃_nn
    (fgwDiscrepancyPow_le p η (fun u v : Φ ↦ dist u v ^ p) φ₁ φ₃ R₁ R₃ (gluedCoupling π₁₂ π₂₃))
    (one_div_nonneg.mpr hp0.le)
  have h2 := fgwDiscrepancy_triangle_aux hp hη φ₁ φ₂ φ₃ R₁ R₂ R₃ π₁₂ π₂₃
  rw [fgwDiscrepancy_def, fgwDiscrepancy_def, fgwDiscrepancy_def, ← hπ₁₂, ← hπ₂₃]
  exact h1.trans h2

end EndpointsAndMetric

/-! ### 4. Ball Mapper Relation Matrices -/

namespace ProbBallMapperGraph

section RelationMatrices

variable {X V : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype V]

/-- Shortest-path distance relation $R_X(i, k) = \mathrm{dist}_{E_X}(i, k)$ on the Ball Mapper
$1$-skeleton graph `G.edgeGraph`. -/
noncomputable def shortestPathRel (G : ProbBallMapperGraph X V) (i k : V) : ℝ :=
  (G.edgeGraph.dist i k : ℝ)

/-- Unfolding formula for `ProbBallMapperGraph.shortestPathRel`. -/
theorem shortestPathRel_def (G : ProbBallMapperGraph X V) (i k : V) :
    G.shortestPathRel i k = (G.edgeGraph.dist i k : ℝ) := (rfl)

/-- Evaluation of `ProbBallMapperGraph.shortestPathRel`. -/
@[simp, grind =]
theorem shortestPathRel_apply (G : ProbBallMapperGraph X V) (i k : V) :
    G.shortestPathRel i k = (G.edgeGraph.dist i k : ℝ) := (rfl)

/-- Diagonal vanishing $R_X(i, i) = 0$ of `shortestPathRel`. -/
theorem shortestPathRel_self (G : ProbBallMapperGraph X V) (i : V) :
    G.shortestPathRel i i = 0 := by
  rw [shortestPathRel_apply, SimpleGraph.dist_self, Nat.cast_zero]

/-- Symmetry $R_X(i, k) = R_X(k, i)$ of `shortestPathRel`. -/
theorem shortestPathRel_comm (G : ProbBallMapperGraph X V) (i k : V) :
    G.shortestPathRel i k = G.shortestPathRel k i := by
  rw [shortestPathRel_apply, shortestPathRel_apply, SimpleGraph.dist_comm]

/-- Nonnegativity $0 \le R_X(i, k)$ of `shortestPathRel`. -/
theorem shortestPathRel_nonneg (G : ProbBallMapperGraph X V) (i k : V) :
    0 ≤ G.shortestPathRel i k :=
  Nat.cast_nonneg _

/-- On a connected Ball Mapper graph, `shortestPathRel i k = 0` iff `i = k`. -/
theorem shortestPathRel_eq_zero_iff (G : ProbBallMapperGraph X V)
    (hconn : G.edgeGraph.Connected) (i k : V) :
    G.shortestPathRel i k = 0 ↔ i = k := by
  rw [shortestPathRel_apply, Nat.cast_eq_zero, hconn.dist_eq_zero_iff]

/-- On a connected Ball Mapper graph, `shortestPathRel` satisfies the triangle inequality. -/
theorem shortestPathRel_triangle (G : ProbBallMapperGraph X V)
    (hconn : G.edgeGraph.Connected) (i j k : V) :
    G.shortestPathRel i k ≤ G.shortestPathRel i j + G.shortestPathRel j k := by
  rw [shortestPathRel_apply, shortestPathRel_apply, shortestPathRel_apply, ← Nat.cast_add]
  exact Nat.cast_le.mpr hconn.dist_triangle

/-- Cauchy–Schwarz inequality for the soft overlap matrix:
$Q_X(i, k)^2 \le Q_X(i, i) Q_X(k, k)$. -/
theorem softOverlap_sq_le_diag_mul_diag (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlap i k ^ 2 ≤ G.softOverlap i i * G.softOverlap k k := by
  let a : X → ℝ := fun x ↦ G.kernel x {i} * Real.sqrt (G.dataMeasure {x})
  let b : X → ℝ := fun x ↦ G.kernel x {k} * Real.sqrt (G.dataMeasure {x})
  have hab : G.softOverlap i k = ∑ x : X, a x * b x := by
    rw [softOverlap_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [a, b]
    calc G.kernel x {i} * G.kernel x {k} * G.dataMeasure {x}
        = G.kernel x {i} * G.kernel x {k} *
            (Real.sqrt (G.dataMeasure {x}) * Real.sqrt (G.dataMeasure {x})) := by
          rw [Real.mul_self_sqrt (G.dataMeasure.nonneg {x})]
      _ = _ := by ring
  have ha2 : G.softOverlap i i = ∑ x : X, a x ^ 2 := by
    rw [softOverlap_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (G.dataMeasure.nonneg {x}), sq]
  have hb2 : G.softOverlap k k = ∑ x : X, b x ^ 2 := by
    rw [softOverlap_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (G.dataMeasure.nonneg {x}), sq]
  rw [hab, ha2, hb2]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- Geometric-mean vertex-weight bound on soft overlap:
$Q_X(i, k) \le \sqrt{\nu_X(i) \nu_X(k)}$. -/
theorem softOverlap_le_sqrt_vertexWeight_mul (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlap i k ≤ Real.sqrt (G.vertexWeight i * G.vertexWeight k) := by
  have hsq : G.softOverlap i k ^ 2 ≤ G.vertexWeight i * G.vertexWeight k :=
    (G.softOverlap_sq_le_diag_mul_diag i k).trans
      (mul_le_mul (G.softOverlap_diag_le_vertexWeight i) (G.softOverlap_diag_le_vertexWeight k)
        (G.softOverlap_nonneg k k) (G.vertexWeight_nonneg i))
  calc G.softOverlap i k
      = Real.sqrt (G.softOverlap i k ^ 2) := (Real.sqrt_sq (G.softOverlap_nonneg i k)).symm
    _ ≤ Real.sqrt (G.vertexWeight i * G.vertexWeight k) := Real.sqrt_le_sqrt hsq

/-- Normalized soft overlap $S_X(i, k) = Q_X(i, k) / \sqrt{\nu_X(i) \nu_X(k)}$ when
$\nu_X(i) \nu_X(k) > 0$, and $0$ otherwise. -/
noncomputable def normalizedSoftOverlap (G : ProbBallMapperGraph X V) (i k : V) : ℝ :=
  if 0 < G.vertexWeight i * G.vertexWeight k then
    G.softOverlap i k / Real.sqrt (G.vertexWeight i * G.vertexWeight k)
  else 0

/-- Unfolding formula for `ProbBallMapperGraph.normalizedSoftOverlap`. -/
theorem normalizedSoftOverlap_def (G : ProbBallMapperGraph X V) (i k : V) :
    G.normalizedSoftOverlap i k =
      if 0 < G.vertexWeight i * G.vertexWeight k then
        G.softOverlap i k / Real.sqrt (G.vertexWeight i * G.vertexWeight k)
      else 0 := (rfl)

/-- Evaluation of `ProbBallMapperGraph.normalizedSoftOverlap`. -/
@[simp, grind =]
theorem normalizedSoftOverlap_apply (G : ProbBallMapperGraph X V) (i k : V) :
    G.normalizedSoftOverlap i k =
      if 0 < G.vertexWeight i * G.vertexWeight k then
        G.softOverlap i k / Real.sqrt (G.vertexWeight i * G.vertexWeight k)
      else 0 := (rfl)

/-- Symmetry $S_X(i, k) = S_X(k, i)$ of `normalizedSoftOverlap`. -/
theorem normalizedSoftOverlap_symm (G : ProbBallMapperGraph X V) (i k : V) :
    G.normalizedSoftOverlap i k = G.normalizedSoftOverlap k i := by
  rw [normalizedSoftOverlap_def, normalizedSoftOverlap_def,
    mul_comm (G.vertexWeight i) (G.vertexWeight k), G.softOverlap_symm i k]

/-- Nonnegativity $0 \le S_X(i, k)$ of `normalizedSoftOverlap`. -/
theorem normalizedSoftOverlap_nonneg (G : ProbBallMapperGraph X V) (i k : V) :
    0 ≤ G.normalizedSoftOverlap i k := by
  rw [normalizedSoftOverlap_def]
  split_ifs
  · exact div_nonneg (G.softOverlap_nonneg i k) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- Upper bound $S_X(i, k) \le 1$ of `normalizedSoftOverlap`. -/
theorem normalizedSoftOverlap_le_one (G : ProbBallMapperGraph X V) (i k : V) :
    G.normalizedSoftOverlap i k ≤ 1 := by
  rw [normalizedSoftOverlap_def]
  split_ifs with hpos
  · exact (div_le_one (Real.sqrt_pos.mpr hpos)).mpr (G.softOverlap_le_sqrt_vertexWeight_mul i k)
  · exact zero_le_one

/-- Unit interval membership $S_X(i, k) \in [0, 1]$ for `normalizedSoftOverlap`. -/
theorem normalizedSoftOverlap_mem_Icc (G : ProbBallMapperGraph X V) (i k : V) :
    G.normalizedSoftOverlap i k ∈ Set.Icc 0 1 :=
  ⟨G.normalizedSoftOverlap_nonneg i k, G.normalizedSoftOverlap_le_one i k⟩

/-- Diagonal formula $S_X(i, i) = Q_X(i, i) / \nu_X(i)$ when $\nu_X(i) > 0$. -/
theorem normalizedSoftOverlap_diag (G : ProbBallMapperGraph X V) {i : V}
    (hpos : 0 < G.vertexWeight i) :
    G.normalizedSoftOverlap i i = G.softOverlap i i / G.vertexWeight i := by
  rw [normalizedSoftOverlap_def,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (mul_pos hpos hpos)),
    Real.sqrt_mul_self hpos.le]

/-- Soft-overlap dissimilarity $R_X(i, k) = 1 - S_X(i, k)$. -/
noncomputable def softOverlapDissimilarity (G : ProbBallMapperGraph X V) (i k : V) : ℝ :=
  1 - G.normalizedSoftOverlap i k

/-- Unfolding formula for `ProbBallMapperGraph.softOverlapDissimilarity`. -/
theorem softOverlapDissimilarity_def (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlapDissimilarity i k = 1 - G.normalizedSoftOverlap i k := (rfl)

/-- Evaluation of `ProbBallMapperGraph.softOverlapDissimilarity`. -/
@[simp, grind =]
theorem softOverlapDissimilarity_apply (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlapDissimilarity i k = 1 - G.normalizedSoftOverlap i k := (rfl)

/-- Symmetry $R_X(i, k) = R_X(k, i)$ of `softOverlapDissimilarity`. -/
theorem softOverlapDissimilarity_symm (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlapDissimilarity i k = G.softOverlapDissimilarity k i := by
  rw [softOverlapDissimilarity_def, softOverlapDissimilarity_def, G.normalizedSoftOverlap_symm]

/-- Nonnegativity $0 \le R_X(i, k)$ of `softOverlapDissimilarity`. -/
theorem softOverlapDissimilarity_nonneg (G : ProbBallMapperGraph X V) (i k : V) :
    0 ≤ G.softOverlapDissimilarity i k :=
  sub_nonneg.mpr (G.normalizedSoftOverlap_le_one i k)

/-- Upper bound $R_X(i, k) \le 1$ of `softOverlapDissimilarity`. -/
theorem softOverlapDissimilarity_le_one (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlapDissimilarity i k ≤ 1 :=
  sub_le_self 1 (G.normalizedSoftOverlap_nonneg i k)

/-- Unit interval membership $R_X(i, k) \in [0, 1]$ for `softOverlapDissimilarity`. -/
theorem softOverlapDissimilarity_mem_Icc (G : ProbBallMapperGraph X V) (i k : V) :
    G.softOverlapDissimilarity i k ∈ Set.Icc 0 1 :=
  ⟨G.softOverlapDissimilarity_nonneg i k, G.softOverlapDissimilarity_le_one i k⟩

/-- For $\nu_X(i) > 0$, the diagonal soft-overlap dissimilarity $R_X(i, i) = 1 - S_X(i, i)$
coincides with the normalized soft-overlap spread $r_X(i)$. -/
theorem softOverlapDissimilarity_diag_eq_spread (G : ProbBallMapperGraph X V) {i : V}
    (hpos : 0 < G.vertexWeight i) :
    G.softOverlapDissimilarity i i = G.normalizedOverlapSpread i := by
  rw [softOverlapDissimilarity_def, G.normalizedSoftOverlap_diag hpos,
    normalizedOverlapSpread_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hpos)]

end RelationMatrices

/-! ### 5. Common Ordered Cover Comparisons -/

section CommonCoverMetrics

variable {X₁ X₂ X₃ V : Type*}
  [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace X₃]
  [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype V]

/-- Entrywise $\ell_1$ distance $\sum_{i \in V} |\nu_1(i) - \nu_2(i)|$ between the vertex
distributions of two probabilistic Ball Mapper graphs on a common vertex set $V$. -/
def commonVertexL1Dist (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) : ℝ :=
  ∑ i : V, |G₁.vertexWeight i - G₂.vertexWeight i|

/-- Unfolding formula for `ProbBallMapperGraph.commonVertexL1Dist`. -/
theorem commonVertexL1Dist_def (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonVertexL1Dist G₂ = ∑ i : V, |G₁.vertexWeight i - G₂.vertexWeight i| := (rfl)

/-- Evaluation of `ProbBallMapperGraph.commonVertexL1Dist`. -/
@[simp, grind =]
theorem commonVertexL1Dist_apply (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonVertexL1Dist G₂ = ∑ i : V, |G₁.vertexWeight i - G₂.vertexWeight i| := (rfl)

/-- Reflexivity of `commonVertexL1Dist`. -/
theorem commonVertexL1Dist_self (G : ProbBallMapperGraph X₁ V) :
    G.commonVertexL1Dist G = 0 := by simp

/-- Symmetry of `commonVertexL1Dist`. -/
theorem commonVertexL1Dist_comm (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonVertexL1Dist G₂ = G₂.commonVertexL1Dist G₁ :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- Nonnegativity of `commonVertexL1Dist`. -/
theorem commonVertexL1Dist_nonneg (G₁ : ProbBallMapperGraph X₁ V) (G₂ : ProbBallMapperGraph X₂ V) :
    0 ≤ G₁.commonVertexL1Dist G₂ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `commonVertexL1Dist`. -/
theorem commonVertexL1Dist_triangle (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) (G₃ : ProbBallMapperGraph X₃ V) :
    G₁.commonVertexL1Dist G₃ ≤ G₁.commonVertexL1Dist G₂ + G₂.commonVertexL1Dist G₃ := by
  rw [commonVertexL1Dist_def, commonVertexL1Dist_def, commonVertexL1Dist_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _

/-- Entrywise Frobenius distance $\sqrt{\sum_{i,k \in V} (Q_1(i,k) - Q_2(i,k))^2}$ between the
soft overlap matrices of two probabilistic Ball Mapper graphs on a common vertex set $V$. -/
noncomputable def commonOverlapFrobeniusDist (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) : ℝ :=
  Real.sqrt (∑ i : V, ∑ k : V, (G₁.softOverlap i k - G₂.softOverlap i k) ^ 2)

/-- Unfolding formula for `ProbBallMapperGraph.commonOverlapFrobeniusDist`. -/
theorem commonOverlapFrobeniusDist_def (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonOverlapFrobeniusDist G₂ =
      Real.sqrt (∑ i : V, ∑ k : V, (G₁.softOverlap i k - G₂.softOverlap i k) ^ 2) := (rfl)

/-- Evaluation of `ProbBallMapperGraph.commonOverlapFrobeniusDist`. -/
@[simp, grind =]
theorem commonOverlapFrobeniusDist_apply (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonOverlapFrobeniusDist G₂ =
      Real.sqrt (∑ i : V, ∑ k : V, (G₁.softOverlap i k - G₂.softOverlap i k) ^ 2) := (rfl)

/-- Reflexivity of `commonOverlapFrobeniusDist`. -/
theorem commonOverlapFrobeniusDist_self (G : ProbBallMapperGraph X₁ V) :
    G.commonOverlapFrobeniusDist G = 0 := by simp

/-- Symmetry of `commonOverlapFrobeniusDist`. -/
theorem commonOverlapFrobeniusDist_comm (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonOverlapFrobeniusDist G₂ = G₂.commonOverlapFrobeniusDist G₁ := by
  rw [commonOverlapFrobeniusDist_def, commonOverlapFrobeniusDist_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Nonnegativity of `commonOverlapFrobeniusDist`. -/
theorem commonOverlapFrobeniusDist_nonneg (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) :
    0 ≤ G₁.commonOverlapFrobeniusDist G₂ :=
  Real.sqrt_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Identification of `commonOverlapFrobeniusDist` with the Frobenius norm
`‖G₁.softOverlap - G₂.softOverlap‖`. -/
theorem commonOverlapFrobeniusDist_eq_frobenius_norm (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) :
    G₁.commonOverlapFrobeniusDist G₂ = ‖G₁.softOverlap - G₂.softOverlap‖ := by
  rw [commonOverlapFrobeniusDist_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- Triangle inequality for `commonOverlapFrobeniusDist`. -/
theorem commonOverlapFrobeniusDist_triangle (G₁ : ProbBallMapperGraph X₁ V)
    (G₂ : ProbBallMapperGraph X₂ V) (G₃ : ProbBallMapperGraph X₃ V) :
    G₁.commonOverlapFrobeniusDist G₃ ≤
      G₁.commonOverlapFrobeniusDist G₂ + G₂.commonOverlapFrobeniusDist G₃ := by
  rw [commonOverlapFrobeniusDist_eq_frobenius_norm, commonOverlapFrobeniusDist_eq_frobenius_norm,
    commonOverlapFrobeniusDist_eq_frobenius_norm]
  simpa only [sub_add_sub_cancel] using
    norm_add_le (G₁.softOverlap - G₂.softOverlap) (G₂.softOverlap - G₃.softOverlap)

end CommonCoverMetrics

end ProbBallMapperGraph

section CommonCoverCoupling

variable {X₁ X₂ V Φ₁ Φ₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
  [Fintype X₁] [Fintype X₂] [Fintype V]

/-- Identity coupling $\pi_{ik} = \delta_{ik} \nu_1(i)$ on a common vertex set $V$ when two
probabilistic Ball Mapper graphs share the same vertex distribution $\nu_1 = \nu_2$. -/
def commonCoverIdentityCoupling [DecidableEq V]
    {G₁ : ProbBallMapperGraph X₁ V} {G₂ : ProbBallMapperGraph X₂ V}
    (hν : G₁.vertexDist = G₂.vertexDist) : GraphCoupling G₁ G₂ where
  entry i k := if i = k then G₁.vertexWeight i else 0
  nonneg' i k := by
    split_ifs
    · exact G₁.vertexWeight_nonneg i
    · exact le_rfl
  row_sum' i := by simp
  col_sum' k := by simp [← hν]

/-- Unfolding formula for `commonCoverIdentityCoupling`. -/
theorem commonCoverIdentityCoupling_def [DecidableEq V]
    {G₁ : ProbBallMapperGraph X₁ V} {G₂ : ProbBallMapperGraph X₂ V}
    (hν : G₁.vertexDist = G₂.vertexDist) :
    (commonCoverIdentityCoupling hν : V → V → ℝ) =
      fun i k ↦ if i = k then G₁.vertexWeight i else 0 := (rfl)

/-- Entrywise evaluation of `commonCoverIdentityCoupling`. -/
@[simp, grind =]
theorem commonCoverIdentityCoupling_apply [DecidableEq V]
    {G₁ : ProbBallMapperGraph X₁ V} {G₂ : ProbBallMapperGraph X₂ V}
    (hν : G₁.vertexDist = G₂.vertexDist) (i k : V) :
    commonCoverIdentityCoupling hν i k = if i = k then G₁.vertexWeight i else 0 := (rfl)

/-- Evaluating `fgwCost` at `commonCoverIdentityCoupling` collapses to the aligned diagonal
vertex-feature and pairwise relational sums. -/
theorem fgwCost_commonCoverIdentityCoupling [DecidableEq V]
    (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V → Φ₁) (φ₂ : V → Φ₂)
    (R₁ : V → V → ℝ) (R₂ : V → V → ℝ)
    {G₁ : ProbBallMapperGraph X₁ V} {G₂ : ProbBallMapperGraph X₂ V}
    (hν : G₁.vertexDist = G₂.vertexDist) :
    fgwCost p η cost φ₁ φ₂ R₁ R₂ (commonCoverIdentityCoupling hν) =
      (1 - η) * (∑ i : V, cost (φ₁ i) (φ₂ i) * G₁.vertexWeight i) +
        η * (∑ i : V, ∑ k : V,
          |R₁ i k - R₂ i k| ^ p * G₁.vertexWeight i * G₁.vertexWeight k) := by
  rw [fgwCost_def, featureTransportCost_def, structuralCost_def]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [commonCoverIdentityCoupling_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [commonCoverIdentityCoupling_apply]

/-- When two graphs on a common vertex set $V$ share the same vertex distribution
$\nu_1 = \nu_2$, restricting to the identity coupling bounds `fgwDiscrepancyPow` from above by the
entrywise aligned cost. -/
theorem fgwDiscrepancyPow_le_of_eq_vertexDist
    (p η : ℝ) (cost : Φ₁ → Φ₂ → ℝ) (φ₁ : V → Φ₁) (φ₂ : V → Φ₂)
    (R₁ : V → V → ℝ) (R₂ : V → V → ℝ)
    {G₁ : ProbBallMapperGraph X₁ V} {G₂ : ProbBallMapperGraph X₂ V}
    (hν : G₁.vertexDist = G₂.vertexDist) :
    fgwDiscrepancyPow p η cost φ₁ φ₂ R₁ R₂ G₁ G₂ ≤
      (1 - η) * (∑ i : V, cost (φ₁ i) (φ₂ i) * G₁.vertexWeight i) +
        η * (∑ i : V, ∑ k : V,
          |R₁ i k - R₂ i k| ^ p * G₁.vertexWeight i * G₁.vertexWeight k) := by
  classical
  exact (fgwDiscrepancyPow_le p η cost φ₁ φ₂ R₁ R₂ (commonCoverIdentityCoupling hν)).trans_eq
    (fgwCost_commonCoverIdentityCoupling p η cost φ₁ φ₂ R₁ R₂ hν)

end CommonCoverCoupling

/-! ### 6. Concrete Non-Vacuity Witness Across Unequal Vertex Cardinalities -/

section ConcreteWitnesses

/-- The $2$-vertex probabilistic Ball Mapper graph on $X = \{0, 1, 2\}$ with landmarks $\{0, 2\}$
at radius $\varepsilon = 2$ and uniform-on-support memberships (`main.tex` Section 2.4). -/
noncomputable def sampleProbBallMapperGraph : ProbBallMapperGraph SampleSpace (Fin 2) :=
  ProbBallMapperGraph.uniform 2 zero_lt_two sampleLandmarks
    isLandmarkFamily_sample sampleEmpiricalMeasure

/-- Unfolding formula for `sampleProbBallMapperGraph`. -/
theorem sampleProbBallMapperGraph_def :
    sampleProbBallMapperGraph =
      ProbBallMapperGraph.uniform 2 zero_lt_two sampleLandmarks
        isLandmarkFamily_sample sampleEmpiricalMeasure := (rfl)

/-- Connectedness of `sampleProbBallMapperGraph.edgeGraph`, witnessing the hypothesis of
`ProbBallMapperGraph.shortestPathRel_triangle` on a $2$-vertex graph. -/
theorem sampleProbBallMapperGraph_connected : sampleProbBallMapperGraph.edgeGraph.Connected := by
  refine ⟨fun i k ↦ ?_⟩
  fin_cases i <;> fin_cases k
  · exact SimpleGraph.Reachable.refl _
  · exact ballMapperGraph_sample_adj.reachable
  · exact ballMapperGraph_sample_adj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- Single-landmark family $0 \mapsto 1$ on $X = \{0, 1, 2\}$. -/
def sampleCoarseLandmarks : Fin 1 → SampleSpace := fun _ ↦ sampleOne

/-- Evaluation of `sampleCoarseLandmarks`. -/
@[simp, grind =]
theorem sampleCoarseLandmarks_apply (j : Fin 1) : sampleCoarseLandmarks j = sampleOne := (rfl)

private lemma sampleOne_val_eq : (sampleOne : ℝ) = 1 := (rfl)

/-- `sampleCoarseLandmarks` is a $3$-net landmark family on $X = \{0, 1, 2\}$. -/
theorem isLandmarkFamily_sampleCoarse : IsLandmarkFamily 3 sampleCoarseLandmarks := by
  refine ⟨Function.injective_of_subsingleton _, fun x ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
  · rcases x with ⟨r, hr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    refine ⟨sampleOne, ⟨0, rfl⟩, ?_⟩
    rcases hr with rfl | rfl | rfl <;>
      · rw [Subtype.dist_eq, Real.dist_eq, sampleOne_val_eq]; norm_num
  · rcases hn₁ with ⟨i, rfl⟩; rcases hn₂ with ⟨j, rfl⟩
    exact False.elim (hne rfl)

/-- Coarse $1$-vertex probabilistic Ball Mapper graph on $X = \{0, 1, 2\}$ at radius
$\varepsilon = 3$. -/
noncomputable def sampleCoarseProbBallMapperGraph : ProbBallMapperGraph SampleSpace (Fin 1) :=
  ProbBallMapperGraph.uniform 3 (by norm_num) sampleCoarseLandmarks
    isLandmarkFamily_sampleCoarse sampleEmpiricalMeasure

/-- Unfolding formula for `sampleCoarseProbBallMapperGraph`. -/
theorem sampleCoarseProbBallMapperGraph_def :
    sampleCoarseProbBallMapperGraph =
      ProbBallMapperGraph.uniform 3 (by norm_num) sampleCoarseLandmarks
        isLandmarkFamily_sampleCoarse sampleEmpiricalMeasure := (rfl)

private lemma sampleProbBallMapperGraph_weights_and_dissim :
    sampleProbBallMapperGraph.vertexWeight 0 = 1 / 2 ∧
      sampleProbBallMapperGraph.vertexWeight 1 = 1 / 2 ∧
      sampleProbBallMapperGraph.softOverlapDissimilarity 0 0 = 1 / 6 ∧
      sampleProbBallMapperGraph.softOverlapDissimilarity 0 1 = 5 / 6 ∧
      sampleProbBallMapperGraph.softOverlapDissimilarity 1 0 = 5 / 6 ∧
      sampleProbBallMapperGraph.softOverlapDissimilarity 1 1 = 1 / 6 := by
  have hν : sampleProbBallMapperGraph.vertexDist = sampleVertexDist := (rfl)
  have hQ : sampleProbBallMapperGraph.softOverlap = sampleSoftOverlap := (rfl)
  obtain ⟨hν0, hν1⟩ := sampleVertexDist_entries
  obtain ⟨hq00, hq01, hq10, hq11⟩ := sampleSoftOverlap_entries
  have hw0 : sampleProbBallMapperGraph.vertexWeight 0 = 1 / 2 := by
    rw [ProbBallMapperGraph.vertexWeight_apply, hν, hν0]
  have hw1 : sampleProbBallMapperGraph.vertexWeight 1 = 1 / 2 := by
    rw [ProbBallMapperGraph.vertexWeight_apply, hν, hν1]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
    rw [Real.sqrt_mul_self (by norm_num)]
  refine ⟨hw0, hw1, ?_, ?_, ?_, ?_⟩
  · simp only [ProbBallMapperGraph.softOverlapDissimilarity_apply,
      ProbBallMapperGraph.normalizedSoftOverlap_apply, hw0, hQ, hq00, hsqrt]; norm_num
  · simp only [ProbBallMapperGraph.softOverlapDissimilarity_apply,
      ProbBallMapperGraph.normalizedSoftOverlap_apply, hw0, hw1, hQ, hq01, hsqrt]; norm_num
  · simp only [ProbBallMapperGraph.softOverlapDissimilarity_apply,
      ProbBallMapperGraph.normalizedSoftOverlap_apply, hw0, hw1, hQ, hq10, hsqrt]; norm_num
  · simp only [ProbBallMapperGraph.softOverlapDissimilarity_apply,
      ProbBallMapperGraph.normalizedSoftOverlap_apply, hw1, hQ, hq11, hsqrt]; norm_num

private lemma sampleCoarseProbBallMapperGraph_dissim_zero :
    sampleCoarseProbBallMapperGraph.softOverlapDissimilarity 0 0 = 0 := by
  have hw : sampleCoarseProbBallMapperGraph.vertexWeight 0 = 1 := by
    have hsum := sampleCoarseProbBallMapperGraph.sum_vertexWeight_eq_one
    rwa [Fin.sum_univ_one] at hsum
  have hq : sampleCoarseProbBallMapperGraph.softOverlap 0 0 = 1 := by
    have hrow := sampleCoarseProbBallMapperGraph.sum_softOverlap_row 0
    rwa [Fin.sum_univ_one, hw] at hrow
  rw [ProbBallMapperGraph.softOverlapDissimilarity_apply,
    ProbBallMapperGraph.normalizedSoftOverlap_apply, hw, hq]
  norm_num

/-- Concrete non-vacuity witness: `sampleProbBallMapperGraph` ($|V_1| = 2$) and
`sampleCoarseProbBallMapperGraph` ($|V_2| = 1$) have unequal vertex cardinalities yet admit an
exact positive fused Gromov–Wasserstein discrepancy $\mathrm{FGW}_{1, 1/2} = 3 / 4$ combining
ambient landmark distances and soft-overlap dissimilarities. -/
theorem sample_fgwDiscrepancy_unequal_card :
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 1) ∧
      fgwDiscrepancy 1 (1 / 2)
        (fun i : Fin 2 ↦ (sampleProbBallMapperGraph.landmark i : ℝ))
        (fun j : Fin 1 ↦ (sampleCoarseProbBallMapperGraph.landmark j : ℝ))
        sampleProbBallMapperGraph.softOverlapDissimilarity
        sampleCoarseProbBallMapperGraph.softOverlapDissimilarity
        sampleProbBallMapperGraph sampleCoarseProbBallMapperGraph = 3 / 4 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨hw0, hw1, hd00, hd01, hd10, hd11⟩ := sampleProbBallMapperGraph_weights_and_dissim
  have hc0 : sampleCoarseProbBallMapperGraph.softOverlapDissimilarity 0 0 = 0 :=
    sampleCoarseProbBallMapperGraph_dissim_zero
  let φ₁ : Fin 2 → ℝ := fun i ↦ (sampleProbBallMapperGraph.landmark i : ℝ)
  let φ₂ : Fin 1 → ℝ := fun j ↦ (sampleCoarseProbBallMapperGraph.landmark j : ℝ)
  have hφ₁0 : φ₁ 0 = 0 := (rfl)
  have hφ₁1 : φ₁ 1 = 2 := (rfl)
  have hφ₂0 : φ₂ 0 = 1 := (rfl)
  have hcost_all : ∀ π : GraphCoupling sampleProbBallMapperGraph sampleCoarseProbBallMapperGraph,
      fgwCost 1 (1 / 2) (fun u v : ℝ ↦ dist u v ^ (1 : ℝ)) φ₁ φ₂
        sampleProbBallMapperGraph.softOverlapDissimilarity
        sampleCoarseProbBallMapperGraph.softOverlapDissimilarity π = 3 / 4 := fun π ↦ by
    have hπ0 : π 0 0 = 1 / 2 := by
      have hr := π.row_sum 0
      rwa [Fin.sum_univ_one, ← sampleProbBallMapperGraph.vertexWeight_apply 0, hw0] at hr
    have hπ1 : π 1 0 = 1 / 2 := by
      have hr := π.row_sum 1
      rwa [Fin.sum_univ_one, ← sampleProbBallMapperGraph.vertexWeight_apply 1, hw1] at hr
    rw [fgwCost_def, featureTransportCost_def, structuralCost_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Real.rpow_one, Real.dist_eq,
      hφ₁0, hφ₁1, hφ₂0, hπ0, hπ1, hd00, hd01, hd10, hd11, hc0]
    norm_num
  have hpow : fgwDiscrepancyPow 1 (1 / 2) (fun u v : ℝ ↦ dist u v ^ (1 : ℝ)) φ₁ φ₂
      sampleProbBallMapperGraph.softOverlapDissimilarity
      sampleCoarseProbBallMapperGraph.softOverlapDissimilarity
      sampleProbBallMapperGraph sampleCoarseProbBallMapperGraph = 3 / 4 :=
    le_antisymm
      ((fgwDiscrepancyPow_le _ _ _ _ _ _ _
        (FinProbCoupling.productCoupling _ _)).trans_eq (hcost_all _))
      (le_fgwDiscrepancyPow _ _ _ _ _ _ _ fun π ↦ (hcost_all π).ge)
  rw [fgwDiscrepancy_def, hpow]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2608_11397
