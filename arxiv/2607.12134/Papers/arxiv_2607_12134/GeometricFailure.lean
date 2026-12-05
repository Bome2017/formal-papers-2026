module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Lecomte, "The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling
and Its Breakdown", arXiv:2607.12134 (v1), https://arxiv.org/abs/2607.12134. Original paper
copyright (c) 2026 Guillaume Lecomte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_12134/README.md. -/

public import PaperLib.Analysis.PotentialTheory.PairPotential.Stability
public import Papers.arxiv_2607_12134.GeometricEndpoint

import Mathlib.Order.LiminfLimsup

/-!
# Geometric Breakdown Below the Threshold, Deep Singleton Costs, and Reentrant Regimes

This module completes the analysis of the singleton-cost threshold for oriented three-dimensional
Lennard--Jones cluster relaxations (`LennardJonesCluster`) and energy-scale invariance:

1. **Energy-scale rescaling**: rescaling configuration energies, per-layer costs, kernels, and
   reference bounds by a positive well depth $\varepsilon > 0$ reduces rescaled witness axioms
   $(W1_\varepsilon)$, $(W2_\varepsilon)$ to the unit-normalized ceiling above
   $\gamma > -\varepsilon / 2$.
2. **Exact Lennard--Jones ground-state reference and Ruelle stability bound**: the $N$-particle
   ground-state energy $V^*_N = E_{V_{\mathrm{LJ}}}^*(N)$, bulk stability constant
   $C = C_{\mathrm{stab}}(3, V_{\mathrm{LJ}}) \ge 211867/100000 > q$, exact ground-state reference
   sequence $u_N = -V^*_N / N \to C$, soundness $V_{\mathrm{ref}}(N) \ge V^*_N$, and the uniform
   bound $\bar{u} \le C$ for every sound reference.
3. **Geometric failure far below the threshold**: the two-parameter zero-kernel affine-cost
   family $g(n) = -c n + a$, $\kappa \equiv 0$, yielding a valid relaxation with $\gamma \le -q$
   and linear deficit $N - \rho(N) \ge \frac{\theta}{2} N - 1$ ($\theta \ge 1/125$) for all
   sufficiently large $N$, as well as realization of every singleton cost $\gamma \in (-C, -q)$.
4. **Inertness of very deep singleton costs and reentrant regime characterization**: for every
   sound reference and every relaxation with $\gamma \le -C$ (even without validity), $\rho(N) = N$
   identically; together with the square-root ceilings above $-8319/12288$, this locates the
   linear-deficit regime $\mathcal{F}_{\mathrm{LJ}}$ inside $[-C, -8319/12288]$ with
   $(-C, -q) \subset \mathcal{F}_{\mathrm{LJ}}$ and
   $\mathcal{F}_{\mathrm{LJ}} \cap ((-\infty, -C] \cup (-8319/12288, \infty)) = \emptyset$.

## Main declarations

- `RescaledLayerSpace`, `BilinearLayerRelaxation.rescale`,
  `BilinearLayerRelaxation.deficit_le_explicit_of_rescaled`: energy-scale rescaling of layer
  spaces and bilinear relaxations.
- `ljGroundEnergy`, `ljBulkConst`, `ljGroundRefSeq`, `refFromSeq_ljGroundRefSeq`,
  `tendsto_ljGroundRefSeq`, `refSup_ljGroundRefSeq`, `IsSoundLJRef`,
  `isSoundLJRef_ljGroundEnergy`, `isSoundLJRef_of_isSoundRefOn`,
  `refSup_le_ljBulkConst_of_isSoundLJRef`, `ljZetaConst_lt_ljBulkConst`: exact Lennard--Jones
  ground-state reference, Fekete limit, and stability upper bound.
- `affineZeroKernelRelaxation`, `isLowerBoundOn_affineZeroKernelRelaxation`, `geoFailureTheta`,
  `one_div_125_le_geoFailureTheta`, `geoFailureRelaxation`, `isLowerBoundOn_geoFailureRelaxation`,
  `singletonCost_geoFailureRelaxation_le`, `eventually_linear_deficit_geoFailureRelaxation`,
  `exists_geoFailure_for_singletonCost`: geometric failure far below the threshold and realization
  of the full open interval $(-C, -q)$.
- `relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst`, `ljLinearDeficitSet`,
  `Ioo_neg_ljBulkConst_neg_ljZetaConst_subset_ljLinearDeficitSet`,
  `disjoint_ljLinearDeficitSet_Iic_neg_ljBulkConst`,
  `disjoint_ljLinearDeficitSet_Ioi_neg_endpoint`, `disjoint_ljLinearDeficitSet_union`: vanishing
  deficit for $\gamma \le -C$ and reentrant regime localization.

## Source correspondence

- : energy-scale rescaling (`RescaledLayerSpace`,
  `BilinearLayerRelaxation.rescale`, `BilinearLayerRelaxation.deficit_le_explicit_of_rescaled`).
- : Ruelle stability bound $\bar{u} \le C_{\mathrm{stab}}$ for sound
  Lennard--Jones references (`ljGroundEnergy`, `ljBulkConst`, `IsSoundLJRef`,
  `refSup_le_ljBulkConst_of_isSoundLJRef`).
- : geometric failure far below the threshold and realization of
  $(-C, -q)$ (`ljGroundRefSeq`, `refSup_ljGroundRefSeq`, `ljZetaConst_lt_ljBulkConst`,
  `affineZeroKernelRelaxation`, `isLowerBoundOn_affineZeroKernelRelaxation`, `geoFailureTheta`,
  `one_div_125_le_geoFailureTheta`, `geoFailureRelaxation`, `isLowerBoundOn_geoFailureRelaxation`,
  `singletonCost_geoFailureRelaxation_le`, `eventually_linear_deficit_geoFailureRelaxation`,
  `exists_geoFailure_for_singletonCost`).
- : vanishing deficit for $\gamma \le -C$
  (`relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst`).
-  (reentrant summary): localization of $\mathcal{F}_{\mathrm{LJ}}$
  (`ljLinearDeficitSet`, `Ioo_neg_ljBulkConst_neg_ljZetaConst_subset_ljLinearDeficitSet`,
  `disjoint_ljLinearDeficitSet_Iic_neg_ljBulkConst`,
  `disjoint_ljLinearDeficitSet_Ioi_neg_endpoint`, `disjoint_ljLinearDeficitSet_union`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_12134

open Filter PaperLib.PotentialTheory PotentialTheory Set
open scoped BigOperators Topology

universe u

/-! ### 1. Energy-Scale Rescaling -/

section EnergyScale

/-- Rescaled layer space `RescaledLayerSpace ε X` dividing the energy functional by a positive
well depth $\varepsilon > 0$ while preserving spans and layer populations. -/
def RescaledLayerSpace (_ε : ℝ) (X : Type u) : Type u := X

/-- `LayerSpace` instance on `RescaledLayerSpace ε X` with energy $E(x) / \varepsilon$. -/
noncomputable instance instLayerSpaceRescaledLayerSpace (ε : ℝ) (X : Type u) [LayerSpace X] :
    LayerSpace (RescaledLayerSpace ε X) where
  energy x := LayerSpace.energy (X := X) x / ε
  span x := LayerSpace.span (X := X) x
  layerPop x k := LayerSpace.layerPop (X := X) x k
  span_pos x := LayerSpace.span_pos (X := X) x
  layerPop_pos x k := LayerSpace.layerPop_pos (X := X) x k

/-- Rescaled separable bilinear layer relaxation $(g / \varepsilon, \kappa / \varepsilon)$ for
$\varepsilon > 0$. -/
noncomputable def BilinearLayerRelaxation.rescale (R : BilinearLayerRelaxation) {ε : ℝ}
    (hε : 0 < ε) : BilinearLayerRelaxation where
  layerCost n := R.layerCost n / ε
  kernel d := R.kernel d / ε
  kernel_nonneg d hd := div_nonneg (R.kernel_nonneg d hd) hε.le

/-- Unfolding identity for `(R.rescale hε).layerCost`. -/
theorem BilinearLayerRelaxation.rescale_layerCost (R : BilinearLayerRelaxation) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    (R.rescale hε).layerCost n = R.layerCost n / ε :=
  rfl

/-- Unfolding identity for `(R.rescale hε).kernel`. -/
theorem BilinearLayerRelaxation.rescale_kernel (R : BilinearLayerRelaxation) {ε : ℝ}
    (hε : 0 < ε) (d : ℕ) :
    (R.rescale hε).kernel d = R.kernel d / ε :=
  rfl

/-- Relaxation energy scales linearly by $\varepsilon^{-1}$ under
`BilinearLayerRelaxation.rescale`. -/
theorem BilinearLayerRelaxation.relaxationEnergy_rescale (R : BilinearLayerRelaxation) {ε : ℝ}
    (hε : 0 < ε) {D : ℕ} (n : Fin D → ℕ) :
    (R.rescale hε).relaxationEnergy n = R.relaxationEnergy n / ε := by
  rw [relaxationEnergy_def, relaxationEnergy_def]
  simp_rw [rescale_layerCost, rescale_kernel, div_mul_eq_mul_div, ← Finset.sum_div]
  ring

/-- Validity on `X` transfers to validity of `R.rescale hε` on `RescaledLayerSpace ε X`. -/
theorem BilinearLayerRelaxation.isLowerBoundOn_rescale {X : Type u} [LayerSpace X]
    {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X) {ε : ℝ} (hε : 0 < ε) :
    (R.rescale hε).IsLowerBoundOn (RescaledLayerSpace ε X) := by
  rw [BilinearLayerRelaxation.isLowerBoundOn_iff] at hValid ⊢
  intro x
  change (R.rescale hε).relaxationEnergy (LayerSpace.layerPop (X := X) x) ≤
    LayerSpace.energy (X := X) x / ε
  rw [R.relaxationEnergy_rescale hε]
  exact div_le_div_of_nonneg_right (hValid x) hε.le

/-- Rescaling the reference sequence by $\varepsilon^{-1}$ preserves `relaxationSpan`. -/
theorem BilinearLayerRelaxation.relaxationSpan_rescale (R : BilinearLayerRelaxation) {ε : ℝ}
    (hε : 0 < ε) (u : ℕ → ℝ) (N : ℕ) :
    (R.rescale hε).relaxationSpan (refFromSeq fun k ↦ u k / ε) N =
      R.relaxationSpan (refFromSeq u) N := by
  have hExcl : ∀ D : ℕ,
      (R.rescale hε).IsExcludedSpan (refFromSeq fun k ↦ u k / ε) N D ↔
        R.IsExcludedSpan (refFromSeq u) N D := by
    intro D
    simp only [isExcludedSpan_iff, refFromSeq_apply, R.relaxationEnergy_rescale hε]
    refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
    · have hlt := h n hn
      have hdiv : -(u N * (N : ℝ)) / ε < R.relaxationEnergy n / ε := by
        convert hlt using 1
        ring
      have hmul := (div_lt_div_iff_of_pos_right hε).mp hdiv
      linarith
    · have hlt := h n hn
      have hdiv : -(u N * (N : ℝ)) / ε < R.relaxationEnergy n / ε :=
        (div_lt_div_iff_of_pos_right hε).mpr (by linarith)
      convert hdiv using 1
      ring
  rw [relaxationSpan_def, relaxationSpan_def]
  congr 1
  ext D
  simp only [Finset.mem_filter, hExcl]

/-- Under rescaled witness axioms with well depth $\varepsilon > 0$ ($E \le -\varepsilon$ for the
adjacent pair and $E \le -\varepsilon(3n - 2)$ for the chain-with-arm witnesses), any valid
relaxation with $\gamma > -\varepsilon / 2$ satisfies the explicit square-root ceiling with
rescaled rate $v_\varepsilon = (\bar{u} + \max(\gamma, 0)) / (\varepsilon + 2\gamma)$. -/
theorem BilinearLayerRelaxation.deficit_le_explicit_of_rescaled {X : Type u} [LayerSpace X]
    {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X) {ε : ℝ} (hε : 0 < ε)
    (hW1 : ∃ x : X, ∃ h : LayerSpace.span x = 2,
      (∀ k : Fin 2, LayerSpace.layerPop x (k.cast h.symm) = 1) ∧ LayerSpace.energy x ≤ -ε)
    (hW2 : ∀ n : ℕ, 2 ≤ n →
      ∃ x : X, ∃ h : LayerSpace.span x = 2 * n,
        (∀ k : Fin (2 * n), LayerSpace.layerPop x (k.cast h.symm) = chainArmPop n k) ∧
          LayerSpace.energy x ≤ -ε * (3 * (n : ℝ) - 2))
    (hγ : -ε / 2 < R.singletonCost) {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N)
    (hu_bdd : BddAbove (u '' Set.Ici 1)) {N : ℕ}
    (hN : 300 * ((R.rescale hε).ceilingRate (fun k ↦ u k / ε) + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt ((R.rescale hε).ceilingRate (fun k ↦ u k / ε) * (N : ℝ)) +
        35 * ((R.rescale hε).ceilingRate (fun k ↦ u k / ε) + 1) := by
  have hPairRes : HasPairWitness (RescaledLayerSpace ε X) :=
    ⟨by
      obtain ⟨x, hSpan, hPop, hE⟩ := hW1
      refine ⟨(x : RescaledLayerSpace ε X), hSpan, hPop, ?_⟩
      change LayerSpace.energy (X := X) x / ε ≤ -1
      rw [div_le_iff₀ hε]
      linarith⟩
  have hChainRes : HasChainArmWitness (RescaledLayerSpace ε X) :=
    ⟨fun n hn ↦ by
      obtain ⟨x, hSpan, hPop, hE⟩ := hW2 n hn
      refine ⟨(x : RescaledLayerSpace ε X), hSpan, hPop, ?_⟩
      change LayerSpace.energy (X := X) x / ε ≤ -(3 * (n : ℝ) - 2)
      rw [div_le_iff₀ hε]
      linarith⟩
  have hγ' : -1 / 2 < (R.rescale hε).singletonCost := by
    rw [BilinearLayerRelaxation.singletonCost_def, BilinearLayerRelaxation.rescale_layerCost,
      ← BilinearLayerRelaxation.singletonCost_def, lt_div_iff₀ hε]
    linarith
  have hu'_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N / ε := fun N hN1 ↦
    div_nonneg (hu_nonneg N hN1) hε.le
  have hu'_bdd : BddAbove ((fun k ↦ u k / ε) '' Set.Ici 1) := by
    obtain ⟨B, hB⟩ := hu_bdd
    refine ⟨B / ε, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact div_le_div_of_nonneg_right (hB ⟨k, hk, rfl⟩) hε.le
  have hRes := @BilinearLayerRelaxation.deficit_le_explicit_of_ge (RescaledLayerSpace ε X) _
    hPairRes hChainRes (R.rescale hε) (R.isLowerBoundOn_rescale hValid hε) hγ'
    (fun k ↦ u k / ε) hu'_nonneg hu'_bdd N hN
  rwa [R.relaxationSpan_rescale hε] at hRes

end EnergyScale

/-! ### 2. Exact Lennard--Jones Ground-State Reference and Bulk Stability Constant -/

section GroundStateReference

/-- $N$-particle three-dimensional Lennard--Jones ground-state energy $V^*_N$. -/
noncomputable def ljGroundEnergy (N : ℕ) : ℝ :=
  PairPotential.groundEnergy 3 PairPotential.lennardJones N

/-- Unfolding identity for `ljGroundEnergy`. -/
theorem ljGroundEnergy_def (N : ℕ) :
    ljGroundEnergy N = PairPotential.groundEnergy 3 PairPotential.lennardJones N :=
  rfl

/-- Optimal three-dimensional Lennard--Jones stability constant
$C := \sup_{N \ge 1} (-V^*_N / N)$. -/
noncomputable def ljBulkConst : ℝ :=
  PairPotential.stabilityConst 3 PairPotential.lennardJones

/-- Unfolding identity for `ljBulkConst`. -/
theorem ljBulkConst_def :
    ljBulkConst = PairPotential.stabilityConst 3 PairPotential.lennardJones :=
  rfl

/-- Nonnegativity $0 \le C$ of `ljBulkConst`. -/
theorem ljBulkConst_nonneg : 0 ≤ ljBulkConst :=
  PairPotential.stabilityConst_nonneg (by decide) PairPotential.isRuelleStable_lennardJones_three

/-- Explicit octahedral lower bound $211867 / 100000 \le C$ on `ljBulkConst`. -/
theorem ljBulkConst_ge : (211867 : ℝ) / 100000 ≤ ljBulkConst :=
  PairPotential.stabilityConst_lennardJones_three_ge

/-- Strict separation $q < C$ between the zeta constant $q = 1 + 2\zeta(6) - \zeta(12)$ and
`ljBulkConst`. -/
theorem ljZetaConst_lt_ljBulkConst : ljZetaConst < ljBulkConst := by
  have hq := ljZetaConst_le
  have hC := ljBulkConst_ge
  linarith

/-- Optimal stability lower bound $-C N \le V^*_N$ for all $N \in \mathbb{N}$. -/
theorem neg_ljBulkConst_mul_le_ljGroundEnergy (N : ℕ) :
    -ljBulkConst * (N : ℝ) ≤ ljGroundEnergy N :=
  PairPotential.neg_stabilityConst_mul_le_groundEnergy (by decide)
    PairPotential.isRuelleStable_lennardJones_three N

/-- Nonpositivity $V^*_N \le 0$ for all $N \in \mathbb{N}$. -/
theorem ljGroundEnergy_nonpos (N : ℕ) : ljGroundEnergy N ≤ 0 :=
  PairPotential.groundEnergy_lennardJones_three_nonpos N

/-- Exact ground-state per-particle sequence $u_N := -V^*_N / N$ ($u_0 = 0$). -/
noncomputable def ljGroundRefSeq (N : ℕ) : ℝ :=
  -ljGroundEnergy N / (N : ℝ)

/-- Unfolding identity for `ljGroundRefSeq`. -/
theorem ljGroundRefSeq_def (N : ℕ) :
    ljGroundRefSeq N = -ljGroundEnergy N / (N : ℝ) :=
  rfl

/-- For every $N \ge 1$, the reference associated with `ljGroundRefSeq` equals $V^*_N$. -/
theorem refFromSeq_ljGroundRefSeq {N : ℕ} (hN : 1 ≤ N) :
    refFromSeq ljGroundRefSeq N = ljGroundEnergy N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [refFromSeq_apply, ljGroundRefSeq_def]
  field_simp [hNpos.ne']

/-- Nonnegativity $0 \le u_N$ of `ljGroundRefSeq`. -/
theorem ljGroundRefSeq_nonneg (N : ℕ) : 0 ≤ ljGroundRefSeq N := by
  rw [ljGroundRefSeq_def]
  exact div_nonneg (neg_nonneg.mpr (ljGroundEnergy_nonpos N)) (Nat.cast_nonneg N)

/-- Upper bound $u_N \le C$ for every $N \ge 1$. -/
theorem ljGroundRefSeq_le_ljBulkConst {N : ℕ} (hN : 1 ≤ N) :
    ljGroundRefSeq N ≤ ljBulkConst :=
  PairPotential.neg_groundEnergy_div_le_stabilityConst (by decide)
    PairPotential.isRuelleStable_lennardJones_three hN

/-- The sequence `ljGroundRefSeq` is bounded above by `ljBulkConst` on $\{N \ge 1\}$. -/
theorem bddAbove_ljGroundRefSeq : BddAbove (ljGroundRefSeq '' Set.Ici 1) := by
  refine ⟨ljBulkConst, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  exact ljGroundRefSeq_le_ljBulkConst (Set.mem_Ici.mp hN)

/-- Fekete convergence $u_N = -V^*_N / N \to C$ as $N \to \infty$. -/
theorem tendsto_ljGroundRefSeq :
    Tendsto ljGroundRefSeq atTop (𝓝 ljBulkConst) :=
  PairPotential.tendsto_neg_groundEnergy_lennardJones_three

/-- The uniform bound $\bar{u} = \sup_{N \ge 1} u_N$ of `ljGroundRefSeq` equals `ljBulkConst`. -/
theorem refSup_ljGroundRefSeq : refSup ljGroundRefSeq = ljBulkConst := by
  refine le_antisymm (refSup_le fun N hN ↦ ljGroundRefSeq_le_ljBulkConst hN) ?_
  refine le_of_tendsto' tendsto_ljGroundRefSeq fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ljGroundRefSeq_def, ljGroundEnergy_def, PairPotential.groundEnergy_zero]
    simp only [neg_zero, CharP.cast_eq_zero, div_zero]
    exact refSup_nonneg (ljGroundRefSeq_nonneg 1) bddAbove_ljGroundRefSeq
  · exact le_refSup bddAbove_ljGroundRefSeq hN

private noncomputable def axialChainEmb (N : ℕ) : Fin N ↪ EuclideanSpace ℝ (Fin 3) :=
  ⟨fun k ↦ !₂[(k : ℝ) + 1 / 2, 0, 0], fun k₁ k₂ h ↦ by
    have h0 : (!₂[(k₁ : ℝ) + 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 =
        (!₂[(k₂ : ℝ) + 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (· 0) h
    change (k₁ : ℝ) + 1 / 2 = (k₂ : ℝ) + 1 / 2 at h0
    have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hk)⟩

private lemma axialChainEmb_apply (N : ℕ) (k : Fin N) :
    axialChainEmb N k = !₂[(k : ℝ) + 1 / 2, 0, 0] :=
  rfl

private lemma axialChainEmb_dist (N : ℕ) (k₁ k₂ : Fin N) :
    dist (axialChainEmb N k₁) (axialChainEmb N k₂) = |(k₁ : ℝ) - (k₂ : ℝ)| := by
  have hsq : dist (axialChainEmb N k₁) (axialChainEmb N k₂) ^ 2 = |(k₁ : ℝ) - (k₂ : ℝ)| ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    have h0 : dist (axialChainEmb N k₁ 0) (axialChainEmb N k₂ 0) = |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rw [Real.dist_eq]
      change |((k₁ : ℝ) + 1 / 2) - ((k₂ : ℝ) + 1 / 2)| = |(k₁ : ℝ) - (k₂ : ℝ)|
      ring_nf
    have h1 : dist (axialChainEmb N k₁ 1) (axialChainEmb N k₂ 1) = 0 := by
      rw [Real.dist_eq]
      change |(0 : ℝ) - 0| = 0
      simp
    have h2 : dist (axialChainEmb N k₁ 2) (axialChainEmb N k₂ 2) = 0 := by
      rw [Real.dist_eq]
      change |(0 : ℝ) - 0| = 0
      simp
    rw [h0, h1, h2]
    ring
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq

/-- For every $N \ge 1$, there exists an oriented Lennard--Jones cluster of size $N$. -/
theorem exists_lennardJonesCluster_configSize {N : ℕ} (hN : 1 ≤ N) :
    ∃ X : LennardJonesCluster, configSize X = N := by
  let k₀ : Fin N := ⟨0, hN⟩
  let kLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hLayer : ∀ k : Fin N, axialChainEmb N k ∈ unitLayer (1 + (k : ℤ)) := by
    intro k
    rw [mem_unitLayer_iff, Int.cast_add, Int.cast_one, Int.cast_natCast]
    change (1 + (k : ℝ)) - 1 ≤ (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < 1 + (k : ℝ)
    constructor <;> linarith
  let X : LennardJonesCluster :=
    { pts := Finset.univ.map (axialChainEmb N)
      pts_nonempty := ⟨axialChainEmb N k₀, Finset.mem_map_of_mem _ (Finset.mem_univ k₀)⟩
      minLayer := 1
      numLayers := N
      numLayers_pos := hN
      pts_subset_layers := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨k, _, rfl⟩
        exact ⟨k, hLayer k⟩
      layer_nonempty := by
        intro k
        exact ⟨axialChainEmb N k, Finset.mem_map_of_mem _ (Finset.mem_univ k), hLayer k⟩
      oriented_xExtent := by
        have hSub : (axialChainEmb N kLast) 0 - (axialChainEmb N k₀) 0 = (N : ℝ) - 1 := by
          rw [axialChainEmb_apply, axialChainEmb_apply]
          dsimp [kLast, k₀]
          change ((N - 1 : ℕ) : ℝ) + 1 / 2 - (((0 : ℕ) : ℝ) + 1 / 2) = (N : ℝ) - 1
          rw [Nat.cast_sub hN, Nat.cast_one, Nat.cast_zero]
          ring
        have hSubNn : 0 ≤ (N : ℝ) - 1 := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          linarith
        have hd := diam_eq_xExtent_of_forall_dist_le
          (pts := Finset.univ.map (axialChainEmb N))
          (p := axialChainEmb N k₀) (q := axialChainEmb N kLast)
          (Finset.mem_map_of_mem _ (Finset.mem_univ k₀))
          (Finset.mem_map_of_mem _ (Finset.mem_univ kLast))
          (by linarith [hSub])
          (fun x hx y hy ↦ by
            rw [hSub]
            rcases Finset.mem_map.mp hx with ⟨k₁, _, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨k₂, _, rfl⟩
            rw [axialChainEmb_dist, abs_le]
            have hk₁ : (k₁ : ℝ) ≤ (N : ℝ) - 1 := by
              have hlt : (k₁ : ℕ) + 1 ≤ N := k₁.isLt
              have hc : (k₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
              linarith
            have hk₂ : (k₂ : ℝ) ≤ (N : ℝ) - 1 := by
              have hlt : (k₂ : ℕ) + 1 ≤ N := k₂.isLt
              have hc : (k₂ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
              linarith
            exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k₁],
              by linarith [Nat.cast_nonneg (α := ℝ) k₂]⟩)
        exact hd.1.trans hd.2.symm }
  refine ⟨X, ?_⟩
  rw [configSize_clusterConfig]
  simp [X]

/-- Soundness predicate $V_{\mathrm{ref}}(N) \ge V^*_N$ ($N \ge 1$) for Lennard--Jones reference
sequences. -/
def IsSoundLJRef (Vref : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ljGroundEnergy N ≤ Vref N

/-- Unfolding identity for `IsSoundLJRef`. -/
theorem isSoundLJRef_def (Vref : ℕ → ℝ) :
    IsSoundLJRef Vref = ∀ N : ℕ, 1 ≤ N → ljGroundEnergy N ≤ Vref N :=
  rfl

/-- Equivalence characterization of `IsSoundLJRef`. -/
@[simp, grind =]
theorem isSoundLJRef_iff {Vref : ℕ → ℝ} :
    IsSoundLJRef Vref ↔ ∀ N : ℕ, 1 ≤ N → ljGroundEnergy N ≤ Vref N :=
  Iff.rfl

/-- The exact ground-state energy sequence `ljGroundEnergy` satisfies `IsSoundLJRef`. -/
theorem isSoundLJRef_ljGroundEnergy : IsSoundLJRef ljGroundEnergy :=
  fun _ _ ↦ le_rfl

/-- The exact ground-state reference `refFromSeq ljGroundRefSeq` satisfies `IsSoundLJRef`. -/
theorem isSoundLJRef_refFromSeq_ljGroundRefSeq :
    IsSoundLJRef (refFromSeq ljGroundRefSeq) :=
  fun _ hN ↦ (refFromSeq_ljGroundRefSeq hN).ge

/-- Every reference satisfying `IsSoundRefOn LennardJonesCluster Vref` also satisfies
`IsSoundLJRef Vref` ($V^*_N \le V_{\mathrm{ref}}(N)$). -/
theorem isSoundLJRef_of_isSoundRefOn {Vref : ℕ → ℝ}
    (hSound : IsSoundRefOn LennardJonesCluster Vref) :
    IsSoundLJRef Vref := by
  rw [isSoundRefOn_iff] at hSound
  intro N hN
  refine (hSound N hN).2 (ljGroundEnergy N) fun X hXN ↦ ?_
  rw [configSize_clusterConfig] at hXN
  rw [ljGroundEnergy_def, ← hXN]
  exact PairPotential.groundEnergy_le_clusterEnergy
    PairPotential.isRuelleStable_lennardJones_three X.pts

/-- For any sound reference $V_{\mathrm{ref}}(N) = -u_N N$ ($V_{\mathrm{ref}}(N) \ge V^*_N$),
every per-particle coefficient satisfies $u_N \le C$ ($N \ge 1$), and hence $\bar{u} \le C$. -/
theorem refSup_le_ljBulkConst_of_isSoundLJRef {u : ℕ → ℝ}
    (hSound : IsSoundLJRef (refFromSeq u)) :
    refSup u ≤ ljBulkConst := by
  refine refSup_le fun N hN ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 := hSound N hN
  have h2 := neg_ljBulkConst_mul_le_ljGroundEnergy N
  rw [refFromSeq_apply] at h1
  have h3 : u N * (N : ℝ) ≤ ljBulkConst * (N : ℝ) := by linarith
  exact (mul_le_mul_iff_left₀ hNpos).mp h3

end GroundStateReference

/-! ### 3. Geometric Failure Far Below the Threshold -/

section GeometricFailure

/-- Zero-kernel affine-cost separable bilinear layer relaxation $(g, \kappa)$ with
$g(n) = -c n + a$ and $\kappa \equiv 0$. -/
def affineZeroKernelRelaxation (c a : ℝ) : BilinearLayerRelaxation where
  layerCost n := -c * (n : ℝ) + a
  kernel _ := 0
  kernel_nonneg _ _ := le_rfl

/-- Unfolding identity for `(affineZeroKernelRelaxation c a).layerCost`. -/
theorem affineZeroKernelRelaxation_layerCost (c a : ℝ) (n : ℕ) :
    (affineZeroKernelRelaxation c a).layerCost n = -c * (n : ℝ) + a :=
  rfl

/-- Singleton cost $\gamma = -c + a$ of `affineZeroKernelRelaxation c a`. -/
@[simp, grind =]
theorem singletonCost_affineZeroKernelRelaxation (c a : ℝ) :
    (affineZeroKernelRelaxation c a).singletonCost = -c + a := by
  rw [BilinearLayerRelaxation.singletonCost_def, affineZeroKernelRelaxation_layerCost]
  simp

/-- On any profile $n : \mathrm{Fin}\, D \to \mathbb{N}$, `affineZeroKernelRelaxation c a`
evaluates to $-c \sum_k n_k + a D$. -/
theorem relaxationEnergy_affineZeroKernelRelaxation (c a : ℝ) {D : ℕ} (n : Fin D → ℕ) :
    (affineZeroKernelRelaxation c a).relaxationEnergy n =
      -c * ((∑ k : Fin D, n k : ℕ) : ℝ) + a * (D : ℝ) := by
  rw [BilinearLayerRelaxation.relaxationEnergy_def]
  change (∑ k : Fin D, (-c * (n k : ℝ) + a)) -
    ∑ i : Fin D, ∑ j ∈ Finset.Ioi i, (0 : ℝ) * (n i : ℝ) * (n j : ℝ) = _
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
  ring

/-- Validity criterion for `affineZeroKernelRelaxation (C + a(1 - θ)) a` on
`LennardJonesCluster`. -/
theorem isLowerBoundOn_affineZeroKernelRelaxation {a θ : ℝ} (ha : 0 ≤ a)
    (hCond : θ * (ljBulkConst + ljCrossConst - ljZetaConst + a) ≤ ljBulkConst - ljZetaConst) :
    (affineZeroKernelRelaxation (ljBulkConst + a * (1 - θ)) a).IsLowerBoundOn
      LennardJonesCluster := by
  rw [BilinearLayerRelaxation.isLowerBoundOn_iff]
  intro X
  let N : ℕ := X.pts.card
  let D : ℕ := LayerSpace.span X
  have hSum : ∑ k : Fin (LayerSpace.span X), LayerSpace.layerPop X k = N := by
    rw [← configSize_def]
    exact configSize_clusterConfig X
  rw [relaxationEnergy_affineZeroKernelRelaxation, hSum]
  change -(ljBulkConst + a * (1 - θ)) * (N : ℝ) + a * (D : ℝ) ≤ LayerSpace.energy X
  rcases lt_or_ge (D : ℝ) ((1 - θ) * (N : ℝ)) with hShort | hLong
  · have hStab : -ljBulkConst * (N : ℝ) ≤ LayerSpace.energy X :=
      PairPotential.neg_stabilityConst_mul_card_le_clusterEnergy (by decide)
        PairPotential.isRuelleStable_lennardJones_three X.pts
    have hMul : a * (D : ℝ) ≤ a * ((1 - θ) * (N : ℝ)) := mul_le_mul_of_nonneg_left hShort.le ha
    linarith
  · have hStabAll : ∀ Y : Finset (EuclideanSpace ℝ (Fin 3)),
        -ljBulkConst * (Y.card : ℝ) ≤ PairPotential.clusterEnergy PairPotential.lennardJones Y :=
      PairPotential.neg_stabilityConst_mul_card_le_clusterEnergy (by decide)
        PairPotential.isRuelleStable_lennardJones_three
    have hElong := neg_energy_lennardJonesCluster_le_of_stability hStabAll X
    change -LayerSpace.energy X ≤
      ljZetaConst * (D : ℝ) + (ljBulkConst + ljCrossConst) * ((N - D : ℕ) : ℝ) at hElong
    have hDN : D ≤ N := by
      simpa only [configSize_clusterConfig] using span_le_configSize X
    have hSubCast : ((N - D : ℕ) : ℝ) = (N : ℝ) - (D : ℝ) := Nat.cast_sub hDN
    rw [hSubCast] at hElong
    have hDiffLe : (N : ℝ) - (D : ℝ) ≤ θ * (N : ℝ) := by linarith
    have hDLeN : (D : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hDN
    have hCoeffNn : 0 ≤ ljBulkConst + ljCrossConst - ljZetaConst := by
      have := ljZetaConst_lt_ljBulkConst
      have : 0 ≤ ljCrossConst := by rw [ljCrossConst_def]; linarith [two_lt_ljZetaConst]
      linarith
    have h1 : (ljBulkConst + ljCrossConst - ljZetaConst) * ((N : ℝ) - (D : ℝ)) ≤
        (ljBulkConst + ljCrossConst - ljZetaConst) * (θ * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hDiffLe hCoeffNn
    have h2 : a * (D : ℝ) ≤ a * (N : ℝ) := mul_le_mul_of_nonneg_left hDLeN ha
    have h3 : θ * (ljBulkConst + ljCrossConst - ljZetaConst + a) * (N : ℝ) ≤
        (ljBulkConst - ljZetaConst) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hCond (Nat.cast_nonneg N)
    linarith

/-- For $a > 0$ and $0 < \theta < 1$, `affineZeroKernelRelaxation (C + a(1 - θ)) a` exhibits an
eventual linear deficit $N - \rho(N) \ge \frac{\theta}{2} N - 1$ against the exact ground-state
reference `ljGroundRefSeq`. -/
theorem eventually_linear_deficit_affineZeroKernelRelaxation {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∀ᶠ N : ℕ in atTop,
      (θ / 2) * (N : ℝ) - 1 ≤
        ((N - (affineZeroKernelRelaxation (ljBulkConst + a * (1 - θ)) a).relaxationSpan
          (refFromSeq ljGroundRefSeq) N : ℕ) : ℝ) := by
  let R := affineZeroKernelRelaxation (ljBulkConst + a * (1 - θ)) a
  have hThreshPos : 0 < a * θ / 2 := by positivity
  have hEvDelta : ∀ᶠ N : ℕ in atTop, ljBulkConst - ljGroundRefSeq N ≤ a * θ / 2 := by
    have hLim : Tendsto (fun N : ℕ ↦ ljBulkConst - ljGroundRefSeq N) atTop
        (𝓝 (ljBulkConst - ljBulkConst)) :=
      tendsto_const_nhds.sub tendsto_ljGroundRefSeq
    rw [sub_self] at hLim
    exact ((tendsto_order.mp hLim).2 (a * θ / 2) hThreshPos).mono fun _ h ↦ h.le
  have hOneSubPos : 0 < 1 - θ := by linarith
  let N₁ : ℕ := ⌈1 / (1 - θ)⌉₊ + 1
  filter_upwards [hEvDelta, eventually_ge_atTop N₁, eventually_ge_atTop 1] with N hDelta hN₁ hNpos
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have h1LeOneSubN : (1 : ℝ) ≤ (1 - θ) * (N : ℝ) := by
    have hCeil : 1 / (1 - θ) ≤ (⌈1 / (1 - θ)⌉₊ : ℝ) := Nat.le_ceil _
    have hCast : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN₁
    have hN₁cast : (⌈1 / (1 - θ)⌉₊ : ℝ) + 1 = (N₁ : ℝ) := by
      dsimp [N₁]; push_cast; ring
    have hDiv : 1 / (1 - θ) ≤ (N : ℝ) := by linarith
    exact (div_le_iff₀' hOneSubPos).mp hDiv
  have hExclIff : ∀ D : ℕ, 1 ≤ D → D ≤ N →
      (R.IsExcludedSpan (refFromSeq ljGroundRefSeq) N D ↔
        (a * (1 - θ) + (ljBulkConst - ljGroundRefSeq N)) * (N : ℝ) < a * (D : ℝ)) := by
    intro D hD1 hDN
    rw [BilinearLayerRelaxation.isExcludedSpan_iff]
    constructor
    · intro hEx
      obtain ⟨n, hn⟩ := (layerCompositions_nonempty_iff hNpos).mpr ⟨hD1, hDN⟩
      have hlt := hEx n hn
      rw [refFromSeq_apply, relaxationEnergy_affineZeroKernelRelaxation,
        (mem_layerCompositions_iff.mp hn).2] at hlt
      linarith
    · intro hlt n hn
      rw [refFromSeq_apply, relaxationEnergy_affineZeroKernelRelaxation,
        (mem_layerCompositions_iff.mp hn).2]
      linarith
  have hNotExcl1 : ¬ R.IsExcludedSpan (refFromSeq ljGroundRefSeq) N 1 := by
    rw [hExclIff 1 le_rfl hNpos, Nat.cast_one, mul_one, not_lt]
    have hDeltaNn : 0 ≤ ljBulkConst - ljGroundRefSeq N :=
      sub_nonneg.mpr (ljGroundRefSeq_le_ljBulkConst hNpos)
    have h1 : a ≤ a * ((1 - θ) * (N : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1LeOneSubN ha.le
    have h2 : a * ((1 - θ) * (N : ℝ)) ≤
        (a * (1 - θ) + (ljBulkConst - ljGroundRefSeq N)) * (N : ℝ) := by
      calc
        a * ((1 - θ) * (N : ℝ)) = (a * (1 - θ)) * (N : ℝ) := by ring
        _ ≤ (a * (1 - θ) + (ljBulkConst - ljGroundRefSeq N)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hNRpos.le
    exact h1.trans h2
  have hRhoPos : 1 ≤ R.relaxationSpan (refFromSeq ljGroundRefSeq) N :=
    R.le_relaxationSpan_of_not_isExcludedSpan le_rfl hNpos hNotExcl1
  have hRhoLeN : R.relaxationSpan (refFromSeq ljGroundRefSeq) N ≤ N :=
    R.relaxationSpan_le (refFromSeq ljGroundRefSeq) N
  have hNotExclRho := R.not_isExcludedSpan_relaxationSpan hRhoPos
  rw [hExclIff _ hRhoPos hRhoLeN, not_lt] at hNotExclRho
  have hRhoBound' : a * (R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℝ) ≤
      a * ((1 - θ) * (N : ℝ)) + (ljBulkConst - ljGroundRefSeq N) * (N : ℝ) := by
    calc
      a * (R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℝ) ≤
          (a * (1 - θ) + (ljBulkConst - ljGroundRefSeq N)) * (N : ℝ) := hNotExclRho
      _ = a * ((1 - θ) * (N : ℝ)) + (ljBulkConst - ljGroundRefSeq N) * (N : ℝ) := by ring
  have hDeltaMul : (ljBulkConst - ljGroundRefSeq N) * (N : ℝ) ≤ a * ((θ / 2) * (N : ℝ)) := by
    calc
      (ljBulkConst - ljGroundRefSeq N) * (N : ℝ) ≤ (a * θ / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hDelta hNRpos.le
      _ = a * ((θ / 2) * (N : ℝ)) := by ring
  have hRhoLe : (R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℝ) ≤ (1 - θ / 2) * (N : ℝ) := by
    have hMul : a * (R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℝ) ≤
        a * ((1 - θ / 2) * (N : ℝ)) := by linarith
    exact (mul_le_mul_iff_right₀ ha).mp hMul
  have hDefCast : ((N - R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℕ) : ℝ) =
      (N : ℝ) - (R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℝ) := Nat.cast_sub hRhoLeN
  rw [hDefCast]
  linarith

/-- Explicit linear-deficit parameter $\theta := \frac{C - q}{2(K + 2(C - q))}$
from Proposition 6. -/
noncomputable def geoFailureTheta : ℝ :=
  (ljBulkConst - ljZetaConst) / (2 * (ljCrossConst + 2 * (ljBulkConst - ljZetaConst)))

/-- Unfolding identity for `geoFailureTheta`. -/
theorem geoFailureTheta_def :
    geoFailureTheta =
      (ljBulkConst - ljZetaConst) / (2 * (ljCrossConst + 2 * (ljBulkConst - ljZetaConst))) :=
  rfl

/-- Explicit numerical lower bound $\theta \ge 1 / 125$. -/
theorem one_div_125_le_geoFailureTheta : (1 / 125 : ℝ) ≤ geoFailureTheta := by
  have hq_lo := two_lt_ljZetaConst
  have hq_hi := ljZetaConst_le
  have hC_lo := ljBulkConst_ge
  have hβ : (8417 : ℝ) / 100000 ≤ ljBulkConst - ljZetaConst := by linarith
  have hK_hi : ljCrossConst ≤ 5069 / 1000 := by rw [ljCrossConst_def]; linarith
  have hK_pos : 0 < ljCrossConst := by rw [ljCrossConst_def]; linarith
  have hDenPos : 0 < 2 * (ljCrossConst + 2 * (ljBulkConst - ljZetaConst)) := by linarith
  rw [geoFailureTheta_def, le_div_iff₀ hDenPos]
  linarith

/-- Strict positivity $0 < \theta$ of `geoFailureTheta`. -/
theorem geoFailureTheta_pos : 0 < geoFailureTheta := by
  linarith [one_div_125_le_geoFailureTheta]

/-- Strict upper bound $\theta < 1$ on `geoFailureTheta`. -/
theorem geoFailureTheta_lt_one : geoFailureTheta < 1 := by
  have hβ : 0 < ljBulkConst - ljZetaConst := sub_pos.mpr ljZetaConst_lt_ljBulkConst
  have hK : 0 < ljCrossConst := by rw [ljCrossConst_def]; linarith [two_lt_ljZetaConst]
  have hDenPos : 0 < 2 * (ljCrossConst + 2 * (ljBulkConst - ljZetaConst)) := by linarith
  rw [geoFailureTheta_def, div_lt_one hDenPos]
  linarith

/-- Explicit valid Lennard--Jones relaxation exhibiting linear deficit far below the threshold:
$g(n) = -c n + \beta$ with $\beta = C - q$ and $c = C + \beta(1 - \theta)$, and
$\kappa \equiv 0$. -/
noncomputable def geoFailureRelaxation : BilinearLayerRelaxation :=
  affineZeroKernelRelaxation (ljBulkConst + (ljBulkConst - ljZetaConst) * (1 - geoFailureTheta))
    (ljBulkConst - ljZetaConst)

/-- `geoFailureRelaxation` is valid on `LennardJonesCluster`. -/
theorem isLowerBoundOn_geoFailureRelaxation :
    geoFailureRelaxation.IsLowerBoundOn LennardJonesCluster := by
  have hβ : 0 < ljBulkConst - ljZetaConst := sub_pos.mpr ljZetaConst_lt_ljBulkConst
  have hK : 0 < ljCrossConst := by rw [ljCrossConst_def]; linarith [two_lt_ljZetaConst]
  have hDenPos : 0 < 2 * (ljCrossConst + 2 * (ljBulkConst - ljZetaConst)) := by linarith
  refine isLowerBoundOn_affineZeroKernelRelaxation hβ.le ?_
  rw [geoFailureTheta_def, div_mul_eq_mul_div, div_le_iff₀ hDenPos]
  nlinarith

/-- The singleton cost of `geoFailureRelaxation` satisfies $\gamma \le -q$. -/
theorem singletonCost_geoFailureRelaxation_le :
    geoFailureRelaxation.singletonCost ≤ -ljZetaConst := by
  rw [geoFailureRelaxation, singletonCost_affineZeroKernelRelaxation]
  have hβ : 0 < ljBulkConst - ljZetaConst := sub_pos.mpr ljZetaConst_lt_ljBulkConst
  have hθ := geoFailureTheta_lt_one
  nlinarith

/-- For all sufficiently large $N$, `geoFailureRelaxation` against the exact ground-state
reference satisfies $N - \rho(N) \ge \frac{\theta}{2} N - 1$ with $\theta \ge 1/125$. -/
theorem eventually_linear_deficit_geoFailureRelaxation :
    ∀ᶠ N : ℕ in atTop,
      (geoFailureTheta / 2) * (N : ℝ) - 1 ≤
        ((N - geoFailureRelaxation.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℕ) : ℝ) :=
  eventually_linear_deficit_affineZeroKernelRelaxation (sub_pos.mpr ljZetaConst_lt_ljBulkConst)
    geoFailureTheta_pos geoFailureTheta_lt_one

/-- Every singleton cost $\gamma \in (-C, -q)$ is realized by a valid Lennard--Jones layer
relaxation with an eventual positive linear-deficit rate against the exact ground-state
reference. -/
theorem exists_geoFailure_for_singletonCost {γ : ℝ} (hγ_gt : -ljBulkConst < γ)
    (hγ_lt : γ < -ljZetaConst) :
    ∃ (R : BilinearLayerRelaxation) (α : ℝ),
      R.IsLowerBoundOn LennardJonesCluster ∧
      R.singletonCost = γ ∧
      0 < α ∧
      ∀ᶠ N : ℕ in atTop,
        α * (N : ℝ) - 1 ≤ ((N - R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℕ) : ℝ) := by
  let β : ℝ := ljBulkConst - ljZetaConst
  have hβ : 0 < β := sub_pos.mpr ljZetaConst_lt_ljBulkConst
  have hK : 0 < ljCrossConst := by rw [ljCrossConst_def]; linarith [two_lt_ljZetaConst]
  let M : ℝ := ljBulkConst + ljCrossConst - ljZetaConst
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let η : ℝ := (-ljZetaConst - γ) / (2 * β)
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  have hη_lt_half : η < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hOneSubη : 0 < 1 - η := by linarith
  let x : ℝ := γ + ljBulkConst
  let y : ℝ := (1 - η) * β
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hy_gt_x : x < y := by
    have hηβ : η * β = (-ljZetaConst - γ) / 2 := by
      dsimp [η]
      field_simp [hβ.ne']
    dsimp [x, y, β]
    linarith
  have hyx_pos : 0 < y - x := sub_pos.mpr hy_gt_x
  have hy_pos : 0 < y := hx_pos.trans hy_gt_x
  let a : ℝ := x * M / (y - x)
  have ha_pos : 0 < a := div_pos (mul_pos hx_pos hM_pos) hyx_pos
  let θa : ℝ := y / (M + a)
  have hMa_pos : 0 < M + a := by linarith
  have hθa_pos : 0 < θa := div_pos hy_pos hMa_pos
  have hMa_eq : M + a = y * M / (y - x) := by
    dsimp [a]
    field_simp [hyx_pos.ne']
    ring
  have hθa_lt_one : θa < 1 := by
    rw [div_lt_one hMa_pos, hMa_eq, lt_div_iff₀ hyx_pos]
    have hβ_lt_M : β < M := by dsimp [M, β]; linarith
    have hy_lt_β : y < β := by dsimp [y]; nlinarith
    have hyx_lt_M : y - x < M := by linarith
    exact mul_lt_mul_of_pos_left hyx_lt_M hy_pos
  have haθa : a * θa = x := by
    dsimp [θa]
    rw [hMa_eq]
    dsimp [a]
    field_simp [hyx_pos.ne', hy_pos.ne', hM_pos.ne']
  let R := affineZeroKernelRelaxation (ljBulkConst + a * (1 - θa)) a
  refine ⟨R, θa / 2, ?_, ?_, half_pos hθa_pos,
    eventually_linear_deficit_affineZeroKernelRelaxation ha_pos hθa_pos hθa_lt_one⟩
  · refine isLowerBoundOn_affineZeroKernelRelaxation ha_pos.le ?_
    change θa * (M + a) ≤ β
    dsimp [θa]
    rw [div_mul_cancel₀ _ hMa_pos.ne']
    dsimp [y]
    nlinarith
  · rw [singletonCost_affineZeroKernelRelaxation]
    dsimp [x] at haθa
    linarith

end GeometricFailure

/-! ### 4. Very Deep Singleton Costs Certify Nothing and Reentrant Regime Summary -/

section DeepCostAndReentrantSummary

/-- For `LennardJonesCluster`, every reference bounded below by the ground-state energy
($V_{\mathrm{ref}}(N) \ge V^*_N$ for $N \ge 1$) and every relaxation with $\gamma \le -C$
satisfy $\rho(N) = N$ (and zero deficit $N - \rho(N) = 0$) for all $N \in \mathbb{N}$. -/
theorem relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst (R : BilinearLayerRelaxation)
    (hγ : R.singletonCost ≤ -ljBulkConst) {Vref : ℕ → ℝ}
    (hRef : IsSoundLJRef Vref) (N : ℕ) :
    R.relaxationSpan Vref N = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact R.relaxationSpan_zero Vref
  · rw [R.relaxationSpan_eq_self_iff hN, R.isExcludedSpan_iff, not_forall]
    refine ⟨fun _ : Fin N ↦ 1, ?_⟩
    rw [not_imp, not_lt]
    refine ⟨?_, ?_⟩
    · rw [layerCompositions_self]
      exact Finset.mem_singleton_self _
    · rw [R.relaxationEnergy_allOnes N]
      have hB_nn : 0 ≤ R.allOnesCoupling N := R.allOnesCoupling_nonneg N
      have hGammaN : (N : ℝ) * R.singletonCost ≤ (N : ℝ) * (-ljBulkConst) :=
        mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg N)
      have hGround := neg_ljBulkConst_mul_le_ljGroundEnergy N
      have hSound := hRef N hN
      linarith

/-- Corollary of `relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst` for any reference
satisfying `IsSoundRefOn LennardJonesCluster Vref`. -/
theorem relaxationSpan_eq_self_of_isSoundRefOn_of_singletonCost_le (R : BilinearLayerRelaxation)
    (hγ : R.singletonCost ≤ -ljBulkConst) {Vref : ℕ → ℝ}
    (hSound : IsSoundRefOn LennardJonesCluster Vref) (N : ℕ) :
    R.relaxationSpan Vref N = N :=
  relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst R hγ
    (isSoundLJRef_of_isSoundRefOn hSound) N

/-- The set $\mathcal{F}_{\mathrm{LJ}}$ of singleton costs $\gamma \in \mathbb{R}$ admitting a
valid Lennard--Jones layer relaxation with nonnegative bounded-above sound reference and
positive asymptotic linear deficit rate $\limsup_{N \to \infty} (N - \rho(N)) / N > 0$. -/
def ljLinearDeficitSet : Set ℝ :=
  { γ : ℝ | ∃ (R : BilinearLayerRelaxation) (u : ℕ → ℝ),
      R.IsLowerBoundOn LennardJonesCluster ∧
      R.singletonCost = γ ∧
      (∀ N : ℕ, 1 ≤ N → 0 ≤ u N) ∧
      BddAbove (u '' Set.Ici 1) ∧
      IsSoundLJRef (refFromSeq u) ∧
      0 < limsup (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) / (N : ℝ)) atTop }

/-- Every singleton cost in the open interval $(-C, -q)$ belongs to $\mathcal{F}_{\mathrm{LJ}}$. -/
theorem Ioo_neg_ljBulkConst_neg_ljZetaConst_subset_ljLinearDeficitSet :
    Ioo (-ljBulkConst) (-ljZetaConst) ⊆ ljLinearDeficitSet := by
  rintro γ ⟨hγ_gt, hγ_lt⟩
  obtain ⟨R, α, hValid, hSing, hα, hEv⟩ := exists_geoFailure_for_singletonCost hγ_gt hγ_lt
  refine ⟨R, ljGroundRefSeq, hValid, hSing, fun N _ ↦ ljGroundRefSeq_nonneg N,
    bddAbove_ljGroundRefSeq, isSoundLJRef_refFromSeq_ljGroundRefSeq, ?_⟩
  let f : ℕ → ℝ := fun N ↦ ((N - R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℕ) : ℝ) / (N : ℝ)
  have hBddAbove : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun (N : ℕ) ↦ ?_)⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [f]
    · have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hLe : ((N - R.relaxationSpan (refFromSeq ljGroundRefSeq) N : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le N _)
      dsimp [f]
      exact (div_le_one hNRpos).mpr hLe
  have hEvGe : ∀ᶠ N : ℕ in atTop, α / 2 ≤ f N := by
    let N₂ : ℕ := ⌈2 / α⌉₊ + 1
    filter_upwards [hEv, eventually_ge_atTop N₂, eventually_ge_atTop 1] with N hLin hN₂ hNpos
    have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hTwoDiv : 2 / α ≤ (N : ℝ) := by
      have hCeil : 2 / α ≤ (⌈2 / α⌉₊ : ℝ) := Nat.le_ceil _
      have hCast : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN₂
      have hN₂cast : (⌈2 / α⌉₊ : ℝ) + 1 = (N₂ : ℝ) := by dsimp [N₂]; push_cast; ring
      linarith
    dsimp [f]
    rw [le_div_iff₀ hNRpos]
    have hMul : (α / 2) * (N : ℝ) ≤ α * (N : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (α / 2) * (N : ℝ) := by
        have := (div_le_iff₀' hα).mp hTwoDiv
        linarith
      linarith
    exact hMul.trans hLin
  have hLimsupGe : α / 2 ≤ limsup f atTop :=
    le_limsup_of_frequently_le hEvGe.frequently hBddAbove
  exact (half_pos hα).trans_le hLimsupGe

/-- No singleton cost $\gamma \le -C$ belongs to $\mathcal{F}_{\mathrm{LJ}}$. -/
theorem disjoint_ljLinearDeficitSet_Iic_neg_ljBulkConst :
    Disjoint ljLinearDeficitSet (Iic (-ljBulkConst)) := by
  rw [Set.disjoint_left]
  rintro γ ⟨R, u, _, hSing, _, _, hSound, hLimsupPos⟩ hγ_le
  rw [Set.mem_Iic, ← hSing] at hγ_le
  have hZeroFun :
      (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) / (N : ℝ)) =
        fun _ : ℕ ↦ (0 : ℝ) := by
    ext N
    rw [relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst R hγ_le hSound N, Nat.sub_self]
    simp
  rw [hZeroFun, limsup_const] at hLimsupPos
  exact lt_irrefl 0 hLimsupPos

/-- No singleton cost $\gamma > -8319 / 12288$ belongs to $\mathcal{F}_{\mathrm{LJ}}$. -/
theorem disjoint_ljLinearDeficitSet_Ioi_neg_endpoint :
    Disjoint ljLinearDeficitSet (Ioi (-8319 / 12288)) := by
  rw [Set.disjoint_left]
  rintro γ ⟨R, u, hValid, hSing, hu_nn, hu_bdd, _, hLimsupPos⟩ hγ_gt
  rw [Set.mem_Ioi, ← hSing] at hγ_gt
  have hBigO := lennardJones_deficit_isBigO_sqrt_of_gt_endpoint hValid hγ_gt hu_nn hu_bdd
  obtain ⟨C, hC_bound⟩ := hBigO.bound
  have hTendsto :
      Tendsto (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
    have hUpper : Tendsto (fun N : ℕ ↦ max C 0 * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (max C 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
    · exact Filter.Eventually.of_forall fun N ↦
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [hC_bound, eventually_ge_atTop 1] with N hBound hN1
      have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hBound
      have hBound' : ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
          max C 0 * Real.sqrt (N : ℝ) :=
        hBound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _))
      calc
        ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) / (N : ℝ) ≤
            (max C 0 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hBound' hNRpos.le
        _ = max C 0 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
        _ = max C 0 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          congr 1
          calc
            Real.sqrt (N : ℝ) / (N : ℝ) =
                (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 : ℝ))⁻¹ := by
              rw [Real.sqrt_eq_rpow, Real.rpow_one, div_eq_mul_inv]
            _ = (N : ℝ) ^ (1 / 2 + -1 : ℝ) := by
              rw [← Real.rpow_neg hNRpos.le, ← Real.rpow_add hNRpos]
            _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
  rw [hTendsto.limsup_eq] at hLimsupPos
  exact lt_irrefl 0 hLimsupPos

/-- Combined localization of the reentrant linear-deficit set $\mathcal{F}_{\mathrm{LJ}}$:
$\mathcal{F}_{\mathrm{LJ}} \cap ((-\infty, -C] \cup (-8319 / 12288, \infty)) = \emptyset$. -/
theorem disjoint_ljLinearDeficitSet_union :
    Disjoint ljLinearDeficitSet (Iic (-ljBulkConst) ∪ Ioi (-8319 / 12288)) :=
  disjoint_union_right.mpr
    ⟨disjoint_ljLinearDeficitSet_Iic_neg_ljBulkConst, disjoint_ljLinearDeficitSet_Ioi_neg_endpoint⟩

end DeepCostAndReentrantSummary

end Papers.arxiv_2607_12134
