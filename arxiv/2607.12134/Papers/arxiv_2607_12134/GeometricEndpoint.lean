module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Lecomte, "The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling
and Its Breakdown", arXiv:2607.12134 (v1), https://arxiv.org/abs/2607.12134. Original paper
copyright (c) 2026 Guillaume Lecomte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_12134/README.md. -/

public import Papers.arxiv_2607_12134.AbstractCeiling
public import Papers.arxiv_2607_12134.GeometricCluster

import Mathlib.Analysis.PSeries

/-!
# Geometric Square-Root Ceilings, Endpoint Protection, and Elongated Cluster Bounds

This module establishes the concrete geometric consequences of the universal square-root ceiling on
oriented three-dimensional cluster spaces, the persistence of the $O(\sqrt{N})$ ceiling at and
below the abstract threshold $\gamma = -1/2$ for Lennard--Jones clusters down to
$-8319 / 12288$, and the zeta-series energy bound for elongated Lennard--Jones configurations under
pair-potential stability:

1. **Lennard--Jones ceiling and certified diameter bound**: explicit non-asymptotic and asymptotic
   $O(\sqrt{N})$ span-deficit bounds on `LennardJonesCluster` for $\gamma > -1/2$, together with
   the certified Euclidean diameter bound $\mathrm{diam}(X) < \rho(N)$ whenever $E(X) \le
   V_{\mathrm{ref}}(|X|)$.
2. **Pair-potential ceiling specializations**: explicit and asymptotic $O(\sqrt{N})$ span-deficit
   bounds for arbitrary unit-normalized attractive-tail pair potentials $V$ ($V(1) = -1$ and
   $V(r) \le 0$ for $r \ge \sqrt{2}$), specialized to Morse ($a > 0$) and Mie ($0 < q < p$).
3. **Geometric protection on $(-8319 / 12288, -1/2]$**: using the three-atom chain inequality
   $2\kappa(1) + \kappa(2) \ge 3\gamma + 8319 / 4096 = 3\kappa_\star(\gamma)$ to force
   $\kappa(r) \ge \kappa_\star(\gamma) > 0$ for some $r \in \{1, 2\}$, establishing the explicit
   ceiling $N - \rho(N) \le 2\sqrt{v_\star N} + 35(v_\star + 1)$ for $N \ge 300(v_\star + 1)$
   (with $v_\star = (4096 / 725)\bar{u}$ at $\gamma = -1/2$) and the unified $O(\sqrt{N})$ bound
   across all $\gamma > -8319 / 12288$.
4. **Zeta constants and elongated cluster energy bound**: definition and rational enclosures of
   $q = 1 + 2\zeta(6) - \zeta(12) \in (2, 20345 / 10000]$ and $K = 1 + 2q$, together with the
   partition estimate $-E(X) \le q D + (C + K)(N - D)$ for any oriented Lennard--Jones cluster $X$
   under a stability lower bound $E(Y) \ge -C |Y|$.

## Main declarations

- `Papers.arxiv_2607_12134.lennardJones_deficit_le_explicit_of_ge`,
  `Papers.arxiv_2607_12134.lennardJones_exists_deficit_le_two_mul_sqrt_add`,
  `Papers.arxiv_2607_12134.lennardJones_deficit_isBigO_sqrt`,
  `Papers.arxiv_2607_12134.lennardJones_diam_lt_relaxationSpan`: square-root deficit ceilings and
  certified
  Euclidean diameter upper bound for `LennardJonesCluster`.
- `Papers.arxiv_2607_12134.pairPotential_deficit_le_explicit_of_ge`,
  `Papers.arxiv_2607_12134.pairPotential_exists_deficit_le_two_mul_sqrt_add`,
  `Papers.arxiv_2607_12134.morse_exists_deficit_le_two_mul_sqrt_add`,
  `Papers.arxiv_2607_12134.mie_exists_deficit_le_two_mul_sqrt_add`: square-root deficit ceilings
  for general
  attractive-tail pair potentials, Morse, and Mie.
- `Papers.arxiv_2607_12134.geoEndpointKernelBound`,
`Papers.arxiv_2607_12134.BilinearLayerRelaxation.geoEndpointRate`,
  `Papers.arxiv_2607_12134.exists_kernel_one_or_two_ge_geoEndpointKernelBound`,
  `Papers.arxiv_2607_12134.lennardJones_deficit_le_explicit_geoEndpoint`,
  `Papers.arxiv_2607_12134.lennardJones_deficit_le_explicit_at_neg_half`,
  `Papers.arxiv_2607_12134.lennardJones_deficit_isBigO_sqrt_geoEndpoint`,
  `Papers.arxiv_2607_12134.lennardJones_deficit_isBigO_sqrt_of_gt_endpoint`: geometric kernel
  lower bound
  $\kappa_\star(\gamma)$, endpoint rate $v_\star$, explicit ceilings on $(-8319 / 12288, -1/2]$
  and at $\gamma = -1/2$, and unified $O(\sqrt{N})$ ceiling for $\gamma > -8319 / 12288$.
- `Papers.arxiv_2607_12134.ljZetaConst`, `Papers.arxiv_2607_12134.ljZetaConst_eq_one_add_tsum`,
  `Papers.arxiv_2607_12134.two_lt_ljZetaConst`, `Papers.arxiv_2607_12134.ljZetaConst_le`,
  `Papers.arxiv_2607_12134.ljCrossConst`,
  `Papers.arxiv_2607_12134.neg_energy_lennardJonesCluster_le_of_stability`:
  Lennard--Jones zeta constants $q, K$, rational bounds, and elongated cluster energy inequality.

## Source correspondence

- : Lennard--Jones square-root deficit ceiling and certified diameter bound
  (`lennardJones_deficit_le_explicit_of_ge`, `lennardJones_exists_deficit_le_two_mul_sqrt_add`,
  `lennardJones_deficit_isBigO_sqrt`, `lennardJones_diam_lt_relaxationSpan`).
- : pair-potential square-root deficit ceilings for attractive-tail radial
  potentials, Morse, and Mie (`pairPotential_deficit_le_explicit_of_ge`,
  `pairPotential_exists_deficit_le_two_mul_sqrt_add`, `morse_exists_deficit_le_two_mul_sqrt_add`,
  `mie_exists_deficit_le_two_mul_sqrt_add`).
- , : geometric retention of the square-root
  ceiling on $(-8319 / 12288, -1/2]$ and unified ceiling above $-8319 / 12288$
  (`geoEndpointKernelBound`, `BilinearLayerRelaxation.geoEndpointRate`,
  `exists_kernel_one_or_two_ge_geoEndpointKernelBound`,
  `lennardJones_deficit_le_explicit_geoEndpoint`, `lennardJones_deficit_le_explicit_at_neg_half`,
  `lennardJones_deficit_isBigO_sqrt_geoEndpoint`,
  `lennardJones_deficit_isBigO_sqrt_of_gt_endpoint`).
-  (Step 1): Lennard--Jones zeta constants $q = 1 + 2\zeta(6) - \zeta(12)$
  and $K = 1 + 2q$, rational bounds, and elongated configuration energy estimate
  (`ljZetaConst`, `ljZetaConst_eq_one_add_tsum`, `two_lt_ljZetaConst`, `ljZetaConst_le`,
  `ljCrossConst`, `neg_energy_lennardJonesCluster_le_of_stability`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12134

open PotentialTheory
open scoped BigOperators

/-! ### 1. Lennard--Jones Square-Root Ceiling and Certified Diameter Bound -/

section LennardJonesCeiling

/-- Explicit square-root deficit bound on `LennardJonesCluster` for $\gamma > -1/2$ and
$N \ge 300(v + 1)$: $N - \rho(N) \le 2\sqrt{v N} + 35(v + 1)$. -/
theorem lennardJones_deficit_le_explicit_of_ge {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster) (hγ : -1 / 2 < R.singletonCost)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1))
    {N : ℕ} (hN : 300 * (R.ceilingRate u + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + 35 * (R.ceilingRate u + 1) :=
  R.deficit_le_explicit_of_ge hValid hγ hu_nonneg hu_bdd hN

/-- Uniform additive-constant square-root deficit ceiling on `LennardJonesCluster` above the
singleton-cost threshold $\gamma > -1/2$. -/
theorem lennardJones_exists_deficit_le_two_mul_sqrt_add {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster) (hγ : -1 / 2 < R.singletonCost)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    ∃ C : ℝ, ∀ N : ℕ,
      ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + C :=
  R.exists_deficit_le_two_mul_sqrt_add hValid hγ hu_nonneg hu_bdd

/-- Asymptotic $O(\sqrt{N})$ deficit ceiling on `LennardJonesCluster` for every valid relaxation
with singleton cost $\gamma > -1/2$ and nonnegative bounded-above reference sequence. -/
theorem lennardJones_deficit_isBigO_sqrt {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster) (hγ : -1 / 2 < R.singletonCost)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.sqrt (N : ℝ)) :=
  R.deficit_isBigO_sqrt hValid hγ hu_nonneg hu_bdd

/-- Certified Euclidean diameter bound: for any valid relaxation `R` on `LennardJonesCluster` and
any oriented fully-spanning configuration `X` satisfying $E(X) \le V_{\mathrm{ref}}(|X|)$, the
Euclidean diameter of `X` is strictly bounded above by `R.relaxationSpan Vref X.pts.card`. -/
theorem lennardJones_diam_lt_relaxationSpan {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster) {Vref : ℕ → ℝ}
    (X : LennardJonesCluster) (hSoundX : LayerSpace.energy X ≤ Vref X.pts.card) :
    Metric.diam (X.pts : Set (EuclideanSpace ℝ (Fin 3))) <
      (R.relaxationSpan Vref X.pts.card : ℝ) := by
  have hDiamLt : Metric.diam (X.pts : Set (EuclideanSpace ℝ (Fin 3))) < (LayerSpace.span X : ℝ) :=
    X.span_sub_two_lt_diam_and_diam_lt_span.2
  have hMem : LayerSpace.layerPop X ∈ layerCompositions X.pts.card (LayerSpace.span X) := by
    simpa only [configSize_clusterConfig] using layerPop_mem_layerCompositions X
  have hRelLe : R.relaxationEnergy (LayerSpace.layerPop X) ≤ Vref X.pts.card :=
    (hValid.relaxationEnergy_le X).trans hSoundX
  have hNotExcl : ¬ R.IsExcludedSpan Vref X.pts.card (LayerSpace.span X) :=
    R.not_isExcludedSpan_iff_exists.mpr ⟨LayerSpace.layerPop X, hMem, hRelLe⟩
  have hSpanLeN : LayerSpace.span X ≤ X.pts.card := by
    simpa only [configSize_clusterConfig] using span_le_configSize X
  have hSpanLeRho : LayerSpace.span X ≤ R.relaxationSpan Vref X.pts.card :=
    R.le_relaxationSpan_of_not_isExcludedSpan (LayerSpace.span_pos X) hSpanLeN hNotExcl
  exact hDiamLt.trans_le (Nat.cast_le.mpr hSpanLeRho)

end LennardJonesCeiling

/-! ### 2. Pair-Potential Ceiling Specializations -/

section PairPotentialCeilings

/-- Explicit square-root deficit bound for any radial pair potential `V` satisfying $V(1) = -1$ and
$V(r) \le 0$ for all $r \ge \sqrt{2}$, whenever $\gamma > -1/2$ and $N \ge 300(v + 1)$. -/
theorem pairPotential_deficit_le_explicit_of_ge {V : ℝ → ℝ} (hV1 : V 1 = -1)
    (hV_tail : ∀ r : ℝ, Real.sqrt 2 ≤ r → V r ≤ 0) {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn (ClusterConfig V)) (hγ : -1 / 2 < R.singletonCost)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1))
    {N : ℕ} (hN : 300 * (R.ceilingRate u + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + 35 * (R.ceilingRate u + 1) :=
  @BilinearLayerRelaxation.deficit_le_explicit_of_ge (ClusterConfig V) _
    (hasPairWitness_clusterConfig hV1) (hasChainArmWitness_clusterConfig hV1 hV_tail)
    R hValid hγ u hu_nonneg hu_bdd N hN

/-- Uniform additive-constant square-root deficit ceiling on `ClusterConfig V` for any pair
potential `V` satisfying $V(1) = -1$ and $V(r) \le 0$ for all $r \ge \sqrt{2}$, above the
threshold $\gamma > -1/2$. -/
theorem pairPotential_exists_deficit_le_two_mul_sqrt_add {V : ℝ → ℝ} (hV1 : V 1 = -1)
    (hV_tail : ∀ r : ℝ, Real.sqrt 2 ≤ r → V r ≤ 0) {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn (ClusterConfig V)) (hγ : -1 / 2 < R.singletonCost)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    ∃ C : ℝ, ∀ N : ℕ,
      ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + C :=
  @BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add (ClusterConfig V) _
    (hasPairWitness_clusterConfig hV1) (hasChainArmWitness_clusterConfig hV1 hV_tail)
    R hValid hγ u hu_nonneg hu_bdd

/-- Square-root deficit ceiling on the oriented 3D Morse cluster space at stiffness `0 < a` for
every valid relaxation with $\gamma > -1/2$. -/
theorem morse_exists_deficit_le_two_mul_sqrt_add {a : ℝ} (ha : 0 < a)
    {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn (ClusterConfig (PairPotential.morse a)))
    (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N)
    (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    ∃ C : ℝ, ∀ N : ℕ,
      ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + C :=
  @BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add
    (ClusterConfig (PairPotential.morse a)) _
    hasPairWitness_morse (hasChainArmWitness_morse ha) R hValid hγ u hu_nonneg hu_bdd

/-- Square-root deficit ceiling on the oriented 3D Mie $(p, q)$ cluster space for `0 < q < p` and
every valid relaxation with $\gamma > -1/2$. -/
theorem mie_exists_deficit_le_two_mul_sqrt_add {p q : ℝ} (hq : 0 < q) (hpq : q < p)
    {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn (ClusterConfig (PairPotential.mie p q)))
    (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N)
    (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    ∃ C : ℝ, ∀ N : ℕ,
      ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + C :=
  @BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add
    (ClusterConfig (PairPotential.mie p q)) _
    (hasPairWitness_mie hpq) (hasChainArmWitness_mie hq hpq) R hValid hγ u hu_nonneg hu_bdd

end PairPotentialCeilings

/-! ### 3. Geometric Protection at and Below the Endpoint $\gamma = -1/2$ -/

section GeometricEndpoint

/-- Three-atom-chain kernel lower bound $\kappa_\star(\gamma) := \frac{1}{3}(3\gamma + 8319/4096)$
for valid Lennard--Jones layer relaxations. -/
noncomputable def geoEndpointKernelBound (γ : ℝ) : ℝ :=
  (3 * γ + 8319 / 4096) / 3

/-- Unfolding identity for `geoEndpointKernelBound`. -/
theorem geoEndpointKernelBound_def (γ : ℝ) :
    geoEndpointKernelBound γ = (3 * γ + 8319 / 4096) / 3 := by
  rfl

/-- Strict positivity $\kappa_\star(\gamma) > 0$ for $\gamma > -8319 / 12288$. -/
theorem geoEndpointKernelBound_pos {γ : ℝ} (hγ : -8319 / 12288 < γ) :
    0 < geoEndpointKernelBound γ := by
  rw [geoEndpointKernelBound_def]
  linarith

/-- At the threshold $\gamma = -1/2$, $\kappa_\star(-1/2) = 725 / 4096$. -/
@[simp, grind =]
theorem geoEndpointKernelBound_neg_half :
    geoEndpointKernelBound (-1 / 2) = 725 / 4096 := by
  rw [geoEndpointKernelBound_def]
  norm_num

/-- Geometric endpoint rate constant $v_\star := \bar{u} / \kappa_\star(\gamma)$ governing the
square-root deficit ceiling on $(-8319 / 12288, -1/2]$. -/
noncomputable def BilinearLayerRelaxation.geoEndpointRate (R : BilinearLayerRelaxation)
    (u : ℕ → ℝ) : ℝ :=
  refSup u / geoEndpointKernelBound R.singletonCost

/-- Unfolding identity for `BilinearLayerRelaxation.geoEndpointRate`. -/
theorem BilinearLayerRelaxation.geoEndpointRate_def (R : BilinearLayerRelaxation) (u : ℕ → ℝ) :
    R.geoEndpointRate u = refSup u / geoEndpointKernelBound R.singletonCost := by
  rfl

/-- Above $-8319 / 12288$, with $u_1 \ge 0$ and bounded-above $(u_N)_{N \ge 1}$, the geometric
endpoint rate $v_\star$ is nonnegative. -/
theorem BilinearLayerRelaxation.geoEndpointRate_nonneg {R : BilinearLayerRelaxation} {u : ℕ → ℝ}
    (hγ : -8319 / 12288 < R.singletonCost) (hu1 : 0 ≤ u 1) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    0 ≤ R.geoEndpointRate u :=
  div_nonneg (refSup_nonneg hu1 hu_bdd) (geoEndpointKernelBound_pos hγ).le

/-- At $\gamma = -1/2$, the geometric endpoint rate equals $(4096 / 725)\, \bar{u}$. -/
theorem BilinearLayerRelaxation.geoEndpointRate_neg_half {R : BilinearLayerRelaxation}
    (hγ : R.singletonCost = -1 / 2) (u : ℕ → ℝ) :
    R.geoEndpointRate u = (4096 / 725 : ℝ) * refSup u := by
  rw [geoEndpointRate_def, hγ, geoEndpointKernelBound_neg_half]
  ring

/-- Every valid relaxation on `LennardJonesCluster` satisfies
$\kappa_\star(\gamma) \le \kappa(1)$ or $\kappa_\star(\gamma) \le \kappa(2)$. -/
theorem exists_kernel_one_or_two_ge_geoEndpointKernelBound (R : BilinearLayerRelaxation)
    (hValid : R.IsLowerBoundOn LennardJonesCluster) :
    geoEndpointKernelBound R.singletonCost ≤ R.kernel 1 ∨
      geoEndpointKernelBound R.singletonCost ≤ R.kernel 2 := by
  have hSum := two_mul_kernel_one_add_kernel_two_ge R hValid
  by_contra! hLt
  rcases hLt with ⟨h1, h2⟩
  rw [geoEndpointKernelBound_def] at h1 h2
  linarith

/-- Geometric square-root ceiling at and below the threshold: for any valid relaxation `R` on
`LennardJonesCluster` with $-8319 / 12288 < \gamma \le -1/2$ and any nonnegative bounded-above
reference sequence, $N - \rho(N) \le 2\sqrt{v_\star N} + 35(v_\star + 1)$ for all
$N \ge 300(v_\star + 1)$. -/
theorem lennardJones_deficit_le_explicit_geoEndpoint {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster)
    (hγ_gt : -8319 / 12288 < R.singletonCost) (hγ_le : R.singletonCost ≤ -1 / 2)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1))
    {N : ℕ} (hN : 300 * (R.geoEndpointRate u + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt (R.geoEndpointRate u * (N : ℝ)) + 35 * (R.geoEndpointRate u + 1) := by
  have hBudget : R.ceilingBudget u = refSup u := by
    rw [R.ceilingBudget_def, max_eq_right (by linarith), add_zero]
  have hRateEq : R.ceilingBudget u / geoEndpointKernelBound R.singletonCost =
      R.geoEndpointRate u := by
    rw [hBudget, R.geoEndpointRate_def]
  have hκ_pos : 0 < geoEndpointKernelBound R.singletonCost := geoEndpointKernelBound_pos hγ_gt
  have hγ_43 : -(4 / 3 : ℝ) ≤ R.singletonCost := by linarith
  rw [← hRateEq] at hN ⊢
  rcases exists_kernel_one_or_two_ge_geoEndpointKernelBound R hValid with hκ1 | hκ2
  · exact R.deficit_le_explicit_of_kernel_ge hValid hγ_43 hu_nonneg hu_bdd
      le_rfl (by decide) hκ_pos hκ1 hN
  · exact R.deficit_le_explicit_of_kernel_ge hValid hγ_43 hu_nonneg hu_bdd
      (by decide) le_rfl hκ_pos hκ2 hN

/-- Explicit square-root deficit bound at the endpoint $\gamma = -1/2$ on `LennardJonesCluster`
with $v_\star = (4096 / 725)\, \bar{u}$. -/
theorem lennardJones_deficit_le_explicit_at_neg_half {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster) (hγ : R.singletonCost = -1 / 2)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1))
    {N : ℕ} (hN : 300 * ((4096 / 725 : ℝ) * refSup u + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt (((4096 / 725 : ℝ) * refSup u) * (N : ℝ)) +
        35 * ((4096 / 725 : ℝ) * refSup u + 1) := by
  have hRate := R.geoEndpointRate_neg_half hγ u
  rw [← hRate] at hN ⊢
  exact lennardJones_deficit_le_explicit_geoEndpoint hValid (by linarith) hγ.le
    hu_nonneg hu_bdd hN

/-- Asymptotic $O(\sqrt{N})$ deficit ceiling on `LennardJonesCluster` across the endpoint regime
$-8319 / 12288 < \gamma \le -1/2$. -/
theorem lennardJones_deficit_isBigO_sqrt_geoEndpoint {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster)
    (hγ_gt : -8319 / 12288 < R.singletonCost) (hγ_le : R.singletonCost ≤ -1 / 2)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.sqrt (N : ℝ)) := by
  let vStar : ℝ := R.geoEndpointRate u
  have hv_nn : 0 ≤ vStar := R.geoEndpointRate_nonneg hγ_gt (hu_nonneg 1 le_rfl) hu_bdd
  let N₀ : ℕ := ⌈300 * (vStar + 1)⌉₊ + 1
  refine Asymptotics.IsBigO.of_bound (2 * Real.sqrt vStar + 35 * (vStar + 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_thresh : 300 * (vStar + 1) ≤ (N : ℝ) := by
    have hCeil : 300 * (vStar + 1) ≤ (⌈300 * (vStar + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have hCast : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge
    have hN₀ : (⌈300 * (vStar + 1)⌉₊ : ℝ) + 1 = (N₀ : ℝ) := by
      dsimp [N₀]
      push_cast
      ring
    linarith
  have hExp := lennardJones_deficit_le_explicit_geoEndpoint hValid hγ_gt hγ_le hu_nonneg hu_bdd
    hN_thresh
  have hDef_nn : 0 ≤ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hN1)
  rw [Real.norm_of_nonneg hDef_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (vStar * (N : ℝ)) + 35 * (vStar + 1) := hExp
    _ = 2 * Real.sqrt vStar * Real.sqrt (N : ℝ) + 35 * (vStar + 1) := by
      rw [Real.sqrt_mul hv_nn, mul_assoc]
    _ ≤ 2 * Real.sqrt vStar * Real.sqrt (N : ℝ) +
          35 * (vStar + 1) * Real.sqrt (N : ℝ) := by
      have hMul : 35 * (vStar + 1) * 1 ≤ 35 * (vStar + 1) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hSqrt_ge1 (by positivity)
      linarith
    _ = (2 * Real.sqrt vStar + 35 * (vStar + 1)) * Real.sqrt (N : ℝ) := by ring

/-- Unified asymptotic $O(\sqrt{N})$ deficit ceiling on `LennardJonesCluster` for every valid
relaxation with singleton cost $\gamma > -8319 / 12288$. -/
theorem lennardJones_deficit_isBigO_sqrt_of_gt_endpoint {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn LennardJonesCluster)
    (hγ_gt : -8319 / 12288 < R.singletonCost)
    {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.sqrt (N : ℝ)) := by
  rcases le_or_gt R.singletonCost (-1 / 2) with hle | hgt
  · exact lennardJones_deficit_isBigO_sqrt_geoEndpoint hValid hγ_gt hle hu_nonneg hu_bdd
  · exact lennardJones_deficit_isBigO_sqrt hValid hgt hu_nonneg hu_bdd

end GeometricEndpoint

/-! ### 4. Zeta Constants and Elongated Lennard--Jones Cluster Energy Bound -/

section ElongatedClusterBound

/-- Lennard--Jones per-layer zeta constant $q := 1 + 2\zeta(6) - \zeta(12)$, written via real
$p$-series over `ℕ` (where the `n = 0` term vanishes under `0 ^ k = 0` and `1 / 0 = 0`). -/
noncomputable def ljZetaConst : ℝ :=
  1 + 2 * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 6) - (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 12)

/-- Unfolding identity for `ljZetaConst`. -/
theorem ljZetaConst_def :
    ljZetaConst =
      1 + 2 * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 6) - (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 12) := by
  rfl

private lemma summable_ljTail :
    Summable (fun m : ℕ ↦ 2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) := by
  have hs6 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 6)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have hs12 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 12)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have hs6_shift : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹) :=
    (summable_nat_add_iff 1).mpr hs6
  have hs12_shift : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) :=
    (summable_nat_add_iff 1).mpr hs12
  exact (hs6_shift.mul_left 2).sub hs12_shift

/-- Series representation $q = 1 + \sum_{m=0}^\infty \bigl(2(m + 1)^{-6} - (m + 1)^{-12}\bigr)$. -/
theorem ljZetaConst_eq_one_add_tsum :
    ljZetaConst =
      1 + ∑' m : ℕ, (2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) := by
  have hs6 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hs12 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 12) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have ht6 : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 6) =
      ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ := by
    rw [hs6.tsum_eq_zero_add]
    simp [one_div]
  have ht12 : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 12) =
      ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹ := by
    rw [hs12.tsum_eq_zero_add]
    simp [one_div]
  have hs6' : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  have hs12' : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  have hDiff :
      2 * (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹) - (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) =
        ∑' m : ℕ, (2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) := by
    rw [← tsum_mul_left]
    exact (((hs6'.mul_left 2).hasSum.sub hs12'.hasSum).tsum_eq).symm
  rw [ljZetaConst_def, ht6, ht12]
  linarith

/-- Each shifted term $2(m + 1)^{-6} - (m + 1)^{-12}$ equals $-V_{\mathrm{LJ}}(m + 1)$ and is
strictly positive. -/
private lemma ljTail_eq_neg_lennardJones (m : ℕ) :
    2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹ =
      -PairPotential.lennardJones ((m + 1 : ℕ) : ℝ) := by
  rw [PairPotential.lennardJones_def]
  ring

private lemma ljTail_nonneg (m : ℕ) :
    0 ≤ 2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹ := by
  rw [ljTail_eq_neg_lennardJones]
  have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos m
  linarith [PairPotential.lennardJones_neg_of_ge_one hge1]

/-- Strict lower bound $2 < q$ on `ljZetaConst`. -/
theorem two_lt_ljZetaConst : 2 < ljZetaConst := by
  rw [ljZetaConst_eq_one_add_tsum, ← summable_ljTail.sum_add_tsum_nat_add 2]
  have hRange : (∑ m ∈ Finset.range 2,
      (2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹)) = 1 + 127 / 4096 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hTail_nn : 0 ≤ ∑' m : ℕ,
      (2 * (((m + 2 + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 2 + 1 : ℕ) : ℝ) ^ 12)⁻¹) :=
    tsum_nonneg fun m ↦ ljTail_nonneg (m + 2)
  linarith

/-- Telescoping comparison $\frac{1}{(x + 1)^6} \le \frac{1}{5}\bigl(\frac{1}{x^5} -
\frac{1}{(x + 1)^5}\bigr)$ for every $x > 0$. -/
private lemma inv_add_one_pow_six_le_fifth_sub {x : ℝ} (hx : 0 < x) :
    (1 : ℝ) / (x + 1) ^ 6 ≤ (1 / 5 : ℝ) * ((1 : ℝ) / x ^ 5 - (1 : ℝ) / (x + 1) ^ 5) := by
  have hx1 : 0 < x + 1 := by linarith
  have hxp : 0 < x ^ 5 := pow_pos hx 5
  have hx1p5 : 0 < (x + 1) ^ 5 := pow_pos hx1 5
  have hx1p6 : 0 < (x + 1) ^ 6 := pow_pos hx1 6
  rw [div_sub_div _ _ hxp.ne' hx1p5.ne']
  have hDen : 0 < 5 * (x ^ 5 * (x + 1) ^ 5) := by positivity
  rw [show (1 / 5 : ℝ) * ((1 * (x + 1) ^ 5 - x ^ 5 * 1) / (x ^ 5 * (x + 1) ^ 5)) =
      ((x + 1) ^ 5 - x ^ 5) / (5 * (x ^ 5 * (x + 1) ^ 5)) by field_simp]
  rw [div_le_div_iff₀ hx1p6 hDen]
  have hDiff : ((x + 1) ^ 5 - x ^ 5) * (x + 1) ^ 6 - 1 * (5 * (x ^ 5 * (x + 1) ^ 5)) =
      (x + 1) ^ 5 * (15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1) := by ring
  have hNonneg : 0 ≤ (x + 1) ^ 5 * (15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1) := by
    positivity
  linarith

/-- Rational upper bound $q \le 20345 / 10000$ on `ljZetaConst`. -/
theorem ljZetaConst_le : ljZetaConst ≤ 20345 / 10000 := by
  let f6 : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 6
  let f12 : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 12
  have hs6 : Summable f6 := Real.summable_one_div_nat_pow.mpr (by decide)
  have hs12 : Summable f12 := Real.summable_one_div_nat_pow.mpr (by decide)
  have hZ12_lo : 1 + (1 : ℝ) / 4096 ≤ ∑' n : ℕ, f12 n := by
    have hSub : ∑ n ∈ Finset.range 3, f12 n ≤ ∑' n : ℕ, f12 n :=
      hs12.sum_le_tsum (Finset.range 3) fun n _ ↦ by positivity
    have hEval : ∑ n ∈ Finset.range 3, f12 n = 1 + (1 : ℝ) / 4096 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, f12]
      norm_num
    rw [← hEval]
    exact hSub
  have hs6_tail : Summable (fun m : ℕ ↦ f6 (m + 6)) := (summable_nat_add_iff 6).mpr hs6
  have hTail_le : (∑' m : ℕ, f6 (m + 6)) ≤ 1 / (5 * (5 : ℝ) ^ 5) := by
    let h : ℕ → ℝ := fun m ↦ (1 / 5 : ℝ) * ((1 : ℝ) / ((m + 5 : ℕ) : ℝ) ^ 5)
    have hPart : ∀ M : ℕ, ∑ m ∈ Finset.range M, f6 (m + 6) ≤ 1 / (5 * (5 : ℝ) ^ 5) := by
      intro M
      have hStep : ∀ m ∈ Finset.range M, f6 (m + 6) ≤ h m - h (m + 1) := by
        intro m _
        dsimp only [f6, h]
        have hx : (0 : ℝ) < ((m + 5 : ℕ) : ℝ) := by positivity
        have h1 : ((m + 6 : ℕ) : ℝ) = ((m + 5 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [h1, ← mul_sub]
        exact inv_add_one_pow_six_le_fifth_sub hx
      calc
        ∑ m ∈ Finset.range M, f6 (m + 6) ≤ ∑ m ∈ Finset.range M, (h m - h (m + 1)) :=
          Finset.sum_le_sum hStep
        _ = h 0 - h M := Finset.sum_range_sub' h M
        _ ≤ h 0 := by
          have hM_nn : 0 ≤ h M := by dsimp [h]; positivity
          linarith
        _ = 1 / (5 * (5 : ℝ) ^ 5) := by
          dsimp [h]
          norm_num
    exact le_of_tendsto hs6_tail.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hPart)
  have hZ6_hi : (∑' n : ℕ, f6 n) ≤
      (1 + 1 / 64 + 1 / 729 + 1 / 4096 + 1 / 15625) + 1 / (5 * (5 : ℝ) ^ 5) := by
    rw [← hs6.sum_add_tsum_nat_add 6]
    have hHead : ∑ n ∈ Finset.range 6, f6 n =
        1 + 1 / 64 + 1 / 729 + 1 / 4096 + 1 / 15625 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, f6]
      norm_num
    linarith
  rw [ljZetaConst_def]
  change 1 + 2 * (∑' n : ℕ, f6 n) - (∑' n : ℕ, f12 n) ≤ 20345 / 10000
  linarith [ (by norm_num :
    1 + 2 * ((1 + 1 / 64 + 1 / 729 + 1 / 4096 + 1 / 15625 : ℝ) + 1 / (5 * (5 : ℝ) ^ 5)) -
      (1 + 1 / 4096) ≤ 20345 / 10000) ]

/-- Cross-interaction constant $K := 1 + 2q = 3 + 2(2\zeta(6) - \zeta(12))$ bounding the
interaction of an excess atom with a full unit-slab chain of kept representatives. -/
noncomputable def ljCrossConst : ℝ :=
  1 + 2 * ljZetaConst

/-- Unfolding identity for `ljCrossConst`. -/
theorem ljCrossConst_def : ljCrossConst = 1 + 2 * ljZetaConst := by
  rfl

private noncomputable def ljSlabBound (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else -PairPotential.lennardJones ((d - 1 : ℕ) : ℝ)

private lemma ljSlabBound_eq_kernel {d : ℕ} (hd : 1 ≤ d) :
    ljSlabBound d = (conservativeLJRelaxation 0).kernel d := by
  dsimp only [ljSlabBound]
  rw [kernel_conservativeLJRelaxation]
  have hd0 : d ≠ 0 := by omega
  rcases eq_or_ne d 1 with rfl | hd1
  · simp
  · have hnot : ¬ d ≤ 1 := by omega
    simp [hd0, hd1, hnot]

private lemma ljSlabBound_nonneg (d : ℕ) : 0 ≤ ljSlabBound d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [ljSlabBound]
  · rw [ljSlabBound_eq_kernel (Nat.pos_iff_ne_zero.mpr hd0)]
    exact (conservativeLJRelaxation 0).kernel_nonneg d (Nat.pos_iff_ne_zero.mpr hd0)

private lemma neg_lennardJones_le_ljSlabBound {x y : EuclideanSpace ℝ (Fin 3)} {k₀ : ℤ} {i j : ℕ}
    (hx : x ∈ unitLayer (k₀ + (i : ℤ))) (hy : y ∈ unitLayer (k₀ + (j : ℤ))) :
    -PairPotential.lennardJones (dist x y) ≤ ljSlabBound (Int.natAbs ((j : ℤ) - (i : ℤ))) := by
  by_cases hle1 : Int.natAbs ((j : ℤ) - (i : ℤ)) ≤ 1
  · simp only [ljSlabBound, hle1, ↓reduceIte]
    exact PairPotential.neg_lennardJones_le_one (dist x y)
  · simp only [ljSlabBound, hle1, ↓reduceIte]
    have hge2 : 2 ≤ Int.natAbs ((j : ℤ) - (i : ℤ)) := by omega
    rcases le_total i j with hij | hji
    · have hij2 : i + 2 ≤ j := by omega
      have hnat : Int.natAbs ((j : ℤ) - (i : ℤ)) = j - i := by omega
      rw [hnat]
      have hdist := sub_lt_dist_of_mem_unitLayer hx hy hij2
      have hge1 : (1 : ℝ) ≤ ((j - i - 1 : ℕ) : ℝ) := by
        have : 1 ≤ j - i - 1 := by omega
        exact_mod_cast this
      exact PairPotential.antitoneOn_neg_lennardJones
        (Set.mem_Ici.mpr hge1) (Set.mem_Ici.mpr (hge1.trans hdist.le)) hdist.le
    · have hji2 : j + 2 ≤ i := by omega
      have hnat : Int.natAbs ((j : ℤ) - (i : ℤ)) = i - j := by omega
      rw [hnat, dist_comm]
      have hdist := sub_lt_dist_of_mem_unitLayer hy hx hji2
      have hge1 : (1 : ℝ) ≤ ((i - j - 1 : ℕ) : ℝ) := by
        have : 1 ≤ i - j - 1 := by omega
        exact_mod_cast this
      exact PairPotential.antitoneOn_neg_lennardJones
        (Set.mem_Ici.mpr hge1) (Set.mem_Ici.mpr (hge1.trans hdist.le)) hdist.le

private lemma sum_Ico_ljSlabBound_le_ljZetaConst (D : ℕ) :
    ∑ d ∈ Finset.Ico 1 D, ljSlabBound d ≤ ljZetaConst := by
  rcases le_or_gt D 1 with hD1 | hDgt1
  · have hEmpty : Finset.Ico 1 D = ∅ := by
      ext d
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    rw [hEmpty, Finset.sum_empty]
    linarith [two_lt_ljZetaConst]
  · rw [ljZetaConst_eq_one_add_tsum]
    have hIns : Finset.Ico 1 D = insert 1 (Finset.Ico 2 D) := by
      ext d
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hNot1 : (1 : ℕ) ∉ Finset.Ico 2 D := by simp
    rw [hIns, Finset.sum_insert hNot1]
    have hb1 : ljSlabBound 1 = 1 := by simp [ljSlabBound]
    have hReidx : ∑ d ∈ Finset.Ico 2 D, ljSlabBound d =
        ∑ m ∈ Finset.range (D - 2),
          (2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) := by
      refine Finset.sum_bij (fun d _ ↦ d - 2) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_Ico.mp hd with ⟨hd2, hdD⟩
        exact Finset.mem_range.mpr (by omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        have h₁ := (Finset.mem_Ico.mp hd₁).1
        have h₂ := (Finset.mem_Ico.mp hd₂).1
        omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨m + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd
        have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
        have hnot1 : ¬ d ≤ 1 := by omega
        simp only [ljSlabBound, hnot1, ↓reduceIte]
        have hsub : d - 1 = d - 2 + 1 := by omega
        rw [hsub, ← ljTail_eq_neg_lennardJones (d - 2)]
    have hLeTsum : ∑ m ∈ Finset.range (D - 2),
        (2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) ≤
          ∑' m : ℕ, (2 * (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 12)⁻¹) :=
      summable_ljTail.sum_le_tsum _ fun m _ ↦ ljTail_nonneg m
    rw [hb1, hReidx]
    linarith

/-- Elongated Lennard--Jones cluster energy bound: if every finite configuration $Y \subset
\mathbb{R}^3$ satisfies the stability lower bound $E_{\mathrm{LJ}}(Y) \ge -C |Y|$, then every
oriented fully-spanning cluster $X$ with span $D$ and size $N = |X|$ satisfies
$-E_{\mathrm{LJ}}(X) \le q D + (C + K)(N - D)$. -/
theorem neg_energy_lennardJonesCluster_le_of_stability {C : ℝ}
    (hStab : ∀ Y : Finset (EuclideanSpace ℝ (Fin 3)),
      -C * (Y.card : ℝ) ≤ PairPotential.clusterEnergy PairPotential.lennardJones Y)
    (X : LennardJonesCluster) :
    -LayerSpace.energy X ≤
      ljZetaConst * (LayerSpace.span X : ℝ) +
        (C + ljCrossConst) * ((X.pts.card - LayerSpace.span X : ℕ) : ℝ) := by
  let D : ℕ := X.numLayers
  let rep : Fin D → EuclideanSpace ℝ (Fin 3) := fun k ↦ (X.layerFinset_nonempty k).choose
  have hRepMem : ∀ k : Fin D, rep k ∈ X.pts ∧ rep k ∈ unitLayer (X.minLayer + (k : ℤ)) :=
    fun k ↦ X.mem_layerFinset_iff.mp (X.layerFinset_nonempty k).choose_spec
  let repEmb : Fin D ↪ EuclideanSpace ℝ (Fin 3) :=
    ⟨rep, fun k₁ k₂ h ↦ by
      have hL₁ := (hRepMem k₁).2
      have hL₂ := h ▸ (hRepMem k₂).2
      have heq := eq_of_mem_unitLayer hL₁ hL₂
      exact Fin.ext (by omega)⟩
  let X' : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.map repEmb
  have hX'_sub : X' ⊆ X.pts := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨k, _, rfl⟩
    exact (hRepMem k).1
  have hX'_card : X'.card = D := by
    simp [X', D]
  let E_set : Finset (EuclideanSpace ℝ (Fin 3)) := X.pts \ X'
  have hDisj : Disjoint X' E_set := Finset.disjoint_sdiff
  have hUnion : X' ∪ E_set = X.pts := Finset.union_sdiff_of_subset hX'_sub
  have hE_card : E_set.card = X.pts.card - D := by
    rw [Finset.card_sdiff_of_subset hX'_sub, hX'_card]
  have hDecomp : -LayerSpace.energy X =
      (-PairPotential.clusterEnergy PairPotential.lennardJones X') +
        (-PairPotential.clusterEnergy PairPotential.lennardJones E_set) +
        ∑ e ∈ E_set, ∑ x ∈ X', (-PairPotential.lennardJones (dist x e)) := by
    change -PairPotential.clusterEnergy PairPotential.lennardJones X.pts = _
    rw [← hUnion, PairPotential.clusterEnergy_disjoint_union hDisj]
    have hComm : -(∑ x ∈ X', ∑ e ∈ E_set, PairPotential.lennardJones (dist x e)) =
        ∑ e ∈ E_set, ∑ x ∈ X', (-PairPotential.lennardJones (dist x e)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_neg_distrib]
    linarith
  have hKeptBound :
      -PairPotential.clusterEnergy PairPotential.lennardJones X' ≤ ljZetaConst * (D : ℝ) := by
    rw [PairPotential.clusterEnergy_map_fin_eq_sum_Ioi, ← Finset.sum_neg_distrib]
    have hStep1 :
        (∑ i : Fin D, -(∑ j ∈ Finset.Ioi i,
            PairPotential.lennardJones (dist (repEmb i) (repEmb j)))) ≤
          ∑ i : Fin D, ∑ j ∈ Finset.Ioi i,
            (conservativeLJRelaxation 0).kernel ((j : ℕ) - (i : ℕ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      have hBound := neg_lennardJones_le_ljSlabBound (hRepMem i).2 (hRepMem j).2
      have hNatAbs : Int.natAbs ((j : ℤ) - (i : ℤ)) = (j : ℕ) - (i : ℕ) := by omega
      rw [hNatAbs, ljSlabBound_eq_kernel (by omega)] at hBound
      exact hBound
    rw [(conservativeLJRelaxation 0).sum_Ioi_kernel_sub_eq_allOnesCoupling,
      (conservativeLJRelaxation 0).allOnesCoupling_def] at hStep1
    have hStep2 :
        (∑ d ∈ Finset.Ico 1 D, ((D - d : ℕ) : ℝ) * (conservativeLJRelaxation 0).kernel d) ≤
          (D : ℝ) * ∑ d ∈ Finset.Ico 1 D, ljSlabBound d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      rw [← ljSlabBound_eq_kernel hd1]
      have hleD : ((D - d : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.sub_le D d)
      exact mul_le_mul_of_nonneg_right hleD (ljSlabBound_nonneg d)
    have hStep3 : (D : ℝ) * ∑ d ∈ Finset.Ico 1 D, ljSlabBound d ≤ ljZetaConst * (D : ℝ) := by
      rw [mul_comm ljZetaConst]
      exact mul_le_mul_of_nonneg_left (sum_Ico_ljSlabBound_le_ljZetaConst D) (Nat.cast_nonneg D)
    exact hStep1.trans (hStep2.trans hStep3)
  have hExcessBound :
      -PairPotential.clusterEnergy PairPotential.lennardJones E_set ≤ C * (E_set.card : ℝ) := by
    linarith [hStab E_set]
  have hCrossEach : ∀ e ∈ E_set,
      (∑ x ∈ X', (-PairPotential.lennardJones (dist x e))) ≤ ljCrossConst := by
    intro e he
    have he_pts : e ∈ X.pts := (Finset.mem_sdiff.mp he).1
    obtain ⟨i₀, hi₀⟩ := X.pts_subset_layers e he_pts
    rw [Finset.sum_map, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hDiag : -PairPotential.lennardJones (dist (repEmb i₀) e) ≤ 1 :=
      PairPotential.neg_lennardJones_le_one _
    have hOffDiag :
        (∑ k ∈ Finset.univ.erase i₀, (-PairPotential.lennardJones (dist (repEmb k) e))) ≤
          (conservativeLJRelaxation 0).armPotential D ((i₀ : ℕ) + 1) := by
      have hPoint : ∀ k ∈ (Finset.univ : Finset (Fin D)).erase i₀,
          -PairPotential.lennardJones (dist (repEmb k) e) ≤
            (conservativeLJRelaxation 0).kernel (Int.natAbs ((i₀ : ℤ) - (k : ℤ))) := by
        intro k hk
        have hkne : (k : ℕ) ≠ (i₀ : ℕ) := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        have hpos : 1 ≤ Int.natAbs ((i₀ : ℤ) - (k : ℤ)) := by omega
        have hB := neg_lennardJones_le_ljSlabBound (hRepMem k).2 hi₀
        rwa [ljSlabBound_eq_kernel hpos] at hB
      refine (Finset.sum_le_sum hPoint).trans_eq ?_
      rw [(conservativeLJRelaxation 0).armPotential_def]
      refine Finset.sum_bij (fun (k : Fin D) _ ↦ (k : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hkne : (k : ℕ) ≠ (i₀ : ℕ) := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        have hklt : (k : ℕ) < D := k.isLt
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · intro k₁ _ k₂ _ heq
        ext
        omega
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hjne, hjIcc⟩
        rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, hjD⟩
        refine ⟨⟨j - 1, by omega⟩, ?_, by dsimp; omega⟩
        refine Finset.mem_erase.mpr ⟨fun hv ↦ ?_, Finset.mem_univ _⟩
        have hval : j - 1 = (i₀ : ℕ) := congrArg Fin.val hv
        omega
      · intro k _
        have hAbs : Int.natAbs ((i₀ : ℤ) - (k : ℤ)) =
            Int.natAbs ((((i₀ : ℕ) + 1 : ℕ) : ℤ) - (((k : ℕ) + 1 : ℕ) : ℤ)) := by
          congr 1
          push_cast
          ring
        rw [hAbs]
    have hArmLe : (conservativeLJRelaxation 0).armPotential D ((i₀ : ℕ) + 1) ≤
        2 * ljZetaConst := by
      have hi₀_lt : (i₀ : ℕ) < D := i₀.isLt
      have hUpper := (conservativeLJRelaxation 0).armPotential_le_upperArmPotential
        (m := D) (c := (i₀ : ℕ) + 1) (by omega) (by omega)
      rw [(conservativeLJRelaxation 0).upperArmPotential_def] at hUpper
      have hEq : (∑ d ∈ Finset.Ico 1 D, (conservativeLJRelaxation 0).kernel d) =
          ∑ d ∈ Finset.Ico 1 D, ljSlabBound d :=
        Finset.sum_congr rfl fun d hd ↦ (ljSlabBound_eq_kernel (Finset.mem_Ico.mp hd).1).symm
      rw [hEq] at hUpper
      linarith [sum_Ico_ljSlabBound_le_ljZetaConst D]
    rw [ljCrossConst_def]
    linarith
  have hCrossSum :
      (∑ e ∈ E_set, ∑ x ∈ X', (-PairPotential.lennardJones (dist x e))) ≤
        ljCrossConst * (E_set.card : ℝ) := by
    calc
      (∑ e ∈ E_set, ∑ x ∈ X', (-PairPotential.lennardJones (dist x e))) ≤
          ∑ _e ∈ E_set, ljCrossConst := Finset.sum_le_sum hCrossEach
      _ = ljCrossConst * (E_set.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  change -LayerSpace.energy X ≤
    ljZetaConst * (D : ℝ) + (C + ljCrossConst) * ((X.pts.card - D : ℕ) : ℝ)
  rw [← hE_card]
  linarith [hDecomp, hKeptBound, hExcessBound, hCrossSum]

end ElongatedClusterBound

end Papers.arxiv_2607_12134
