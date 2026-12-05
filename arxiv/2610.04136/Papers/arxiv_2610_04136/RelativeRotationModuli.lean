module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.NonCollapsedModuli
public import Papers.arxiv_2610_04136.RotatedDesignModuli
public import PaperLib.Topology.Dimension.TotallyNormal
public import PaperLib.Topology.Maps.OpenQuotient
public import PaperLib.Topology.Maps.Proper

import Papers.arxiv_2610_04136.DesignModuliCharts
import Papers.arxiv_2610_04136.EvenPowerDesign
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Properness, Metrizability, and Finite Fibers of Relative-Rotation Moduli

Constructs the generic moduli image `relativeRotationModuliImage` inside
`nonCollapsedWeightedModuli` and proves saturation of `genericRelativeRotationSet`, properness,
closed-quotient behavior, metrizability, paracompactness, total normality, and finiteness of
fibers of `relativeRotationModuliMap` for `arXiv:2610.04136v1` (*Continuous Families of Central
Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.relativeRotationConfig`,
  `Papers.arxiv_2610_04136.relativeRotationConfig_mem_nonCollapsedConfigs`,
  `Papers.arxiv_2610_04136.ambientRelativeRotationModuliMap`,
  `Papers.arxiv_2610_04136.relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.relativeRotationModuliMap`.
* `Papers.arxiv_2610_04136.preimage_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.isProperMap_relativeRotationModuliMap`,
  `Papers.arxiv_2610_04136.isClosedQuotientMap_relativeRotationModuliMap`,
  `Papers.arxiv_2610_04136.finite_relativeRotationModuliMap_preimage`.
* `Papers.arxiv_2610_04136.t2Space_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.metrizableSpace_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.secondCountableTopology_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.paracompactSpace_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.metacompactSpace_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.t4Space_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.totallyNormalSpace_relativeRotationModuliImage`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  Theorem 1.6(ii)–(iii).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset Filter Topology TopologicalSpace
open TauCeti
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology Papers.arxiv_2610_04136

section RelativeRotationModuli

/-- Configuration in `Fin (∑ a, n a) → V` associated with a relative-rotation tuple
`G : Fin (s - 1) → SO(V)`. -/
def relativeRotationConfig {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (hs : 2 ≤ s)
    (q : ∀ a : Fin s, Fin (n a) → V)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) : Fin (∑ a, n a) → V :=
  blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a) x) q

theorem relativeRotationConfig_def {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (hs : 2 ≤ s)
    (q : ∀ a : Fin s, Fin (n a) → V)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relativeRotationConfig hs q G =
      blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a) x) q := by
  rfl

/-- Every rotated union of spherical $k$-designs ($k \ge 1$, $R > 0$, positive masses) is
non-collapsed. -/
theorem relativeRotationConfig_mem_nonCollapsedConfigs {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 1 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relativeRotationConfig hs q G ∈ nonCollapsedConfigs (∑ a, n a) V := by
  let z := relativeRotationConfig hs q G
  have hdes_z := weightedDesign_closure (by omega : 1 ≤ s) hc hdes
    (Q := fun a ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a))
  rcases isWeightedSphericalDesign_iff.mp hdes_z with ⟨hR, hM, _, hz_norm, _⟩
  have hsum_z := weightedDesign_sum_smul_eq_zero hk hdes_z
  have hN_pos : 0 < ∑ a, n a := by
    by_contra h0; have hN0 : ∑ a, n a = 0 := by omega
    have : IsEmpty (Fin (∑ a, n a)) := by rw [hN0]; infer_instance
    simp [totalMass_def] at hM
  let p₀ : Fin (∑ a, n a) := ⟨0, hN_pos⟩
  by_contra hcoll
  simp only [mem_nonCollapsedConfigs_iff, not_exists, not_not] at hcoll
  have hconst : ∑ p : Fin (∑ a, n a), blockUnionMass c m p • z p =
      (totalMass (blockUnionMass c m)) • z p₀ := by
    have hcoll' : ∀ p, z p = z p₀ := fun p ↦ hcoll p p₀
    simp_rw [hcoll', ← Finset.sum_smul, totalMass_def]
  have hsum_z' : ∑ p : Fin (∑ a, n a), blockUnionMass c m p • z p = 0 := by
    dsimp only [z]; rw [relativeRotationConfig_def]; exact hsum_z
  rw [hconst, smul_eq_zero] at hsum_z'
  rcases hsum_z' with hM0 | hz0
  · exact hM.ne' hM0
  · have hnorm0 := hz_norm p₀
    rw [← relativeRotationConfig_def hs q G] at hnorm0
    change ‖z p₀‖ = R at hnorm0
    rw [hz0, norm_zero] at hnorm0
    exact hR.ne' hnorm0.symm

/-- Ambient continuous map from relative rotations `SO(V)^{s-1}` to `nonCollapsedWeightedModuli`.
-/
def ambientRelativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m) :=
  Quotient.mk (nonCollapsedWeightedSetoid (∑ a, n a) V (blockUnionMass c m))
    ⟨relativeRotationConfig hs q G,
      relativeRotationConfig_mem_nonCollapsedConfigs hs (by omega : 1 ≤ k) hc hdes G⟩

theorem ambientRelativeRotationModuliMap_def {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    ambientRelativeRotationModuliMap hs hk hc hdes G =
      Quotient.mk (nonCollapsedWeightedSetoid (∑ a, n a) V (blockUnionMass c m))
        ⟨relativeRotationConfig hs q G,
          relativeRotationConfig_mem_nonCollapsedConfigs hs (by omega : 1 ≤ k) hc hdes G⟩ := by
  rfl

/-- The image of the generic relative-orientation set `genericRelativeRotationSet hs q` in the
Hausdorff similarity moduli space `nonCollapsedWeightedModuli`. -/
def relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    Set (nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) :=
  ambientRelativeRotationModuliMap hs hk hc hdes '' genericRelativeRotationSet hs q

theorem relativeRotationModuliImage_def {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    relativeRotationModuliImage hs hk hc hdes =
      ambientRelativeRotationModuliMap hs hk hc hdes '' genericRelativeRotationSet hs q := by
  rfl

/-- Canonical quotient map from generic relative orientations $\mathcal{U}_{\mathrm{rel}}$ onto
the generic moduli image `relativeRotationModuliImage`. -/
def relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (G : genericRelativeRotationSet hs q) :
    relativeRotationModuliImage hs hk hc hdes :=
  ⟨ambientRelativeRotationModuliMap hs hk hc hdes G.1, ⟨G.1, G.2, rfl⟩⟩

theorem coe_relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (G : genericRelativeRotationSet hs q) :
    (relativeRotationModuliMap hs hk hc hdes G :
        nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) =
      ambientRelativeRotationModuliMap hs hk hc hdes G.1 := by
  rfl

theorem continuous_ambientRelativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    Continuous (ambientRelativeRotationModuliMap hs hk hc hdes) := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _)
  let aj := (finBlockEquiv n).symm p
  have hpt : (fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦
      relativeRotationConfig hs q G p) =
      fun G ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G aj.1) (q aj.1 aj.2) := by
    ext G
    rw [relativeRotationConfig_def,
      show p = finBlockEquiv n aj from ((finBlockEquiv n).apply_symm_apply p).symm,
      blockUnionConfig_finBlockEquiv]
  rw [hpt]
  exact (continuous_soToLinearIsometryEquiv_apply (q aj.1 aj.2)).comp
    ((continuous_apply aj.1).comp (continuous_liftRelativeRotations hs))

theorem isProperMap_ambientRelativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    IsProperMap (ambientRelativeRotationModuliMap hs hk hc hdes) := by
  have : CompactSpace (TauCeti.specialOrthogonalGroup V) := compactSpace_specialOrthogonalGroup V
  have : CompactSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := Pi.compactSpace
  have : T2Space (nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) :=
    t2Space_nonCollapsedWeightedModuli (∑ a, n a) (blockUnionMass c m)
  exact (continuous_ambientRelativeRotationModuliMap hs hk hc hdes).isProperMap

/-- Saturation of `genericRelativeRotationSet`: no non-generic relative orientation can be
weighted-similar to a generic one. -/
theorem preimage_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    ambientRelativeRotationModuliMap hs hk hc hdes ⁻¹'
        relativeRotationModuliImage hs hk hc hdes =
      genericRelativeRotationSet hs q := by
  classical
  ext G
  constructor
  · rintro ⟨G₀, hG₀, heq⟩
    have hsim : IsWeightedSimilar (blockUnionMass c m)
        (relativeRotationConfig hs q G₀) (relativeRotationConfig hs q G) :=
      Quotient.exact heq
    let Q := liftRelativeRotations hs G
    let Q₀ := liftRelativeRotations hs G₀
    let mTot := blockUnionMass c m
    let z := relativeRotationConfig hs q G
    let z₀ := relativeRotationConfig hs q G₀
    have hdes_z := weightedDesign_closure (by omega : 1 ≤ s) hc hdes
      (Q := fun a ↦ soToLinearIsometryEquiv (Q a))
    have hdes_z₀ := weightedDesign_closure (by omega : 1 ≤ s) hc hdes
      (Q := fun a ↦ soToLinearIsometryEquiv (Q₀ a))
    rcases isWeightedSphericalDesign_iff.mp hdes_z with ⟨hR, hM, _, hz_norm, _⟩
    rcases isWeightedSphericalDesign_iff.mp hdes_z₀ with ⟨_, _, _, hz₀_norm, _⟩
    have hsum_z := weightedDesign_sum_smul_eq_zero (by omega : 1 ≤ k) hdes_z
    have hsum_z₀ := weightedDesign_sum_smul_eq_zero (by omega : 1 ≤ k) hdes_z₀
    rcases isWeightedSimilar_iff.mp hsim with ⟨b, ρ, A, σ, hρ, hmass, hrel⟩
    have hN_pos : 0 < ∑ a, n a := by
      by_contra h0; have hN0 : ∑ a, n a = 0 := by omega
      have : IsEmpty (Fin (∑ a, n a)) := by rw [hN0]; infer_instance
      simp [totalMass_def] at hM
    have hb0 : b = 0 := by
      have hsum_term :
          (∑ p : Fin (∑ a, n a), mTot p • (ρ • A (z₀ (σ p)))) =
            ρ • A (∑ p, mTot p • z₀ p) := by
        have h1 : (∑ p : Fin (∑ a, n a), mTot p • (ρ • A (z₀ (σ p)))) =
            ρ • A (∑ p : Fin (∑ a, n a), mTot (σ p) • z₀ (σ p)) := by
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hm' : ∀ i, mTot (σ i) = mTot i := hmass
          rw [← hm' p, map_smul, smul_smul, mul_comm, ← smul_smul]
        rw [h1, Equiv.sum_comp σ (fun p ↦ mTot p • z₀ p)]
      have hsum_z' : ∑ p : Fin (∑ a, n a), mTot p • z p = 0 := by
        dsimp only [mTot, z]; rw [relativeRotationConfig_def]; exact hsum_z
      have hsum_z₀' : ∑ p : Fin (∑ a, n a), mTot p • z₀ p = 0 := by
        dsimp only [mTot, z₀]; rw [relativeRotationConfig_def]; exact hsum_z₀
      have hcalc : ∑ p : Fin (∑ a, n a), mTot p • z p = (totalMass mTot) • b := by
        have hrew : ∀ p, mTot p • z p = mTot p • (b + ρ • A (z₀ (σ p))) := fun p ↦ by
          dsimp only [z, z₀]; rw [hrel p]
        simp_rw [hrew, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← totalMass_def,
          hsum_term, hsum_z₀', map_zero, smul_zero, add_zero]
      rw [hsum_z'] at hcalc
      exact (smul_eq_zero.mp hcalc.symm).resolve_left hM.ne'
    have hz_norm' (p) : ‖z p‖ = R := by
      dsimp only [z]; rw [relativeRotationConfig_def]; exact hz_norm p
    have hz₀_norm' (p) : ‖z₀ p‖ = R := by
      dsimp only [z₀]; rw [relativeRotationConfig_def]; exact hz₀_norm p
    have hρ1 : ρ = 1 := by
      let p₀ : Fin (∑ a, n a) := ⟨0, hN_pos⟩
      have hn := congrArg norm (hrel p₀)
      change ‖z p₀‖ = ‖b + ρ • A (z₀ (σ p₀))‖ at hn
      rw [hb0, zero_add, hz_norm' p₀, norm_smul, Real.norm_of_nonneg hρ.le,
        A.norm_map, hz₀_norm' (σ p₀)] at hn
      exact mul_right_cancel₀ hR.ne' (hn.symm.trans (one_mul R).symm)
    have hA_rel (p) : z p = A (z₀ (σ p)) := by
      dsimp only [z, z₀]; rw [hrel p, hb0, hρ1, zero_add, one_smul]
    have hadj (p₁ p₂) :
        (internalDistanceGraph q Q).Adj p₁ p₂ →
          (internalDistanceGraph q Q₀).Adj (σ p₁) (σ p₂) := by
      rw [internalDistanceGraph_adj, internalDistanceGraph_adj]
      rintro ⟨hne, hdist⟩
      refine ⟨σ.injective.ne hne, ?_⟩
      change ‖z₀ (σ p₁) - z₀ (σ p₂)‖ ∈ internalDistanceSet q
      have hnorm : ‖z₀ (σ p₁) - z₀ (σ p₂)‖ = ‖z p₁ - z p₂‖ := by
        rw [hA_rel p₁, hA_rel p₂, ← map_sub, A.norm_map]
      rw [hnorm]
      simpa only [z, relativeRotationConfig_def] using hdist
    have hna_pos (a : Fin s) : 0 < n a := by
      have hMa := (isWeightedSphericalDesign_iff.mp (hdes a)).2.1
      by_contra h0; have hna0 : n a = 0 := by omega
      have : IsEmpty (Fin (n a)) := by rw [hna0]; infer_instance
      simp [totalMass_def] at hMa
    let j₀ (a : Fin s) : Fin (n a) := ⟨0, hna_pos a⟩
    let f (a : Fin s) : Fin s :=
      ((finBlockEquiv n).symm (σ (finBlockEquiv n ⟨a, j₀ a⟩))).1
    have hf_blk (a : Fin s) (j : Fin (n a)) :
        ((finBlockEquiv n).symm (σ (finBlockEquiv n ⟨a, j⟩))).1 = f a := by
      rcases eq_or_ne j (j₀ a) with rfl | hne
      · rfl
      · have hadj_in : (internalDistanceGraph q Q).Adj
            (finBlockEquiv n ⟨a, j⟩) (finBlockEquiv n ⟨a, j₀ a⟩) := by
          rw [internalDistanceGraph_adj]
          refine ⟨fun heq ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp
            ((finBlockEquiv n).injective heq)).2), ?_⟩
          simp only [blockUnionConfig_finBlockEquiv, ← map_sub, LinearIsometryEquiv.norm_map]
          rw [mem_internalDistanceSet_iff]
          exact ⟨a, j, j₀ a, hne, rfl⟩
        exact (blockRecovery_of_mem_genericRotationSet
          (mem_genericRelativeRotationSet_iff.mp hG₀) _ _).mp
          (hadj _ _ hadj_in).reachable
    have hf_surj : Function.Surjective f := fun b ↦ by
      let p : Fin (∑ a, n a) := σ.symm (finBlockEquiv n ⟨b, j₀ b⟩)
      let a := ((finBlockEquiv n).symm p).1
      let j := ((finBlockEquiv n).symm p).2
      have hp_eq : finBlockEquiv n ⟨a, j⟩ = p := (finBlockEquiv n).apply_symm_apply p
      have hblk := hf_blk a j
      rw [hp_eq] at hblk
      simp only [p, σ.apply_symm_apply, Equiv.symm_apply_apply] at hblk
      exact ⟨a, hblk.symm⟩
    have hf_inj : Function.Injective f := (Finite.injective_iff_surjective.mpr hf_surj)
    rw [mem_genericRelativeRotationSet_iff, mem_genericRotationSet_iff]
    intro a b hab i j
    have hfab : f a ≠ f b := hf_inj.ne hab
    let u := finBlockEquiv n ⟨a, i⟩
    let v := finBlockEquiv n ⟨b, j⟩
    let u₀ := (finBlockEquiv n).symm (σ u)
    let v₀ := (finBlockEquiv n).symm (σ v)
    have hu₀_blk : u₀.1 = f a := hf_blk a i
    have hv₀_blk : v₀.1 = f b := hf_blk b j
    have huv₀ : u₀.1 ≠ v₀.1 := by rw [hu₀_blk, hv₀_blk]; exact hfab
    have hQ₀ := (mem_genericRotationSet_iff.mp (mem_genericRelativeRotationSet_iff.mp hG₀))
      u₀.1 v₀.1 huv₀ u₀.2 v₀.2
    have hzu : soToLinearIsometryEquiv (Q a) (q a i) =
        A (soToLinearIsometryEquiv (Q₀ u₀.1) (q u₀.1 u₀.2)) := by
      have h1 : z u = A (z₀ (σ u)) := hA_rel u
      have h2 : finBlockEquiv n u₀ = σ u := (finBlockEquiv n).apply_symm_apply (σ u)
      dsimp only [z, z₀, relativeRotationConfig, u] at h1
      rw [← h2, blockUnionConfig_finBlockEquiv, blockUnionConfig_finBlockEquiv] at h1
      exact h1
    have hzv : soToLinearIsometryEquiv (Q b) (q b j) =
        A (soToLinearIsometryEquiv (Q₀ v₀.1) (q v₀.1 v₀.2)) := by
      have h1 : z v = A (z₀ (σ v)) := hA_rel v
      have h2 : finBlockEquiv n v₀ = σ v := (finBlockEquiv n).apply_symm_apply (σ v)
      dsimp only [z, z₀, relativeRotationConfig, v] at h1
      rw [← h2, blockUnionConfig_finBlockEquiv, blockUnionConfig_finBlockEquiv] at h1
      exact h1
    refine ⟨?_, ?_⟩
    · rw [hzu, hzv]; exact A.injective.ne hQ₀.1
    · rw [hzu, hzv, ← map_sub, A.norm_map]; exact hQ₀.2
  · intro hG; exact ⟨G, hG, rfl⟩

theorem continuous_relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    Continuous (relativeRotationModuliMap hs hk hc hdes) :=
  ((continuous_ambientRelativeRotationModuliMap hs hk hc hdes).comp
    continuous_subtype_val).subtype_mk _

theorem surjective_relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    Function.Surjective (relativeRotationModuliMap hs hk hc hdes) := by
  rintro ⟨y, G, hG, rfl⟩
  exact ⟨⟨G, hG⟩, rfl⟩

theorem isProperMap_relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    IsProperMap (relativeRotationModuliMap hs hk hc hdes) := by
  let f := ambientRelativeRotationModuliMap hs hk hc hdes
  let S := relativeRotationModuliImage hs hk hc hdes
  have hpre : f ⁻¹' S = genericRelativeRotationSet hs q :=
    preimage_relativeRotationModuliImage hs hk hc hdes
  let e : genericRelativeRotationSet hs q ≃ₜ ↥(f ⁻¹' S) := Homeomorph.setCongr hpre.symm
  have hprop : IsProperMap (S.restrictPreimage f) :=
    (isProperMap_ambientRelativeRotationModuliMap hs hk hc hdes).restrictPreimage S
  have hcomp : relativeRotationModuliMap hs hk hc hdes = (S.restrictPreimage f) ∘ e := rfl
  rw [hcomp]
  exact hprop.comp e.isProperMap

theorem isClosedQuotientMap_relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    IsClosedQuotientMap (relativeRotationModuliMap hs hk hc hdes) :=
  (isProperMap_relativeRotationModuliMap hs hk hc hdes).isClosedQuotientMap
    (surjective_relativeRotationModuliMap hs hk hc hdes)

theorem metrizableSpace_specialOrthogonalGroup (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    MetrizableSpace (TauCeti.specialOrthogonalGroup V) :=
  (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).metrizableSpace

theorem t2Space_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    T2Space (relativeRotationModuliImage hs hk hc hdes) := by
  have : T2Space (nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) :=
    t2Space_nonCollapsedWeightedModuli (∑ a, n a) (blockUnionMass c m)
  exact inferInstance

theorem metrizableSpace_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    MetrizableSpace (relativeRotationModuliImage hs hk hc hdes) := by
  have : MetrizableSpace (TauCeti.specialOrthogonalGroup V) :=
    metrizableSpace_specialOrthogonalGroup V
  have : SecondCountableTopology (TauCeti.specialOrthogonalGroup V) :=
    (Topology.IsEmbedding.subtypeVal.comp
      Topology.IsEmbedding.subtypeVal).secondCountableTopology
  have : MetrizableSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := inferInstance
  have : SecondCountableTopology (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := inferInstance
  have : T3Space (genericRelativeRotationSet hs q) := inferInstance
  have : SecondCountableTopology (genericRelativeRotationSet hs q) := inferInstance
  exact (isProperMap_relativeRotationModuliMap hs hk hc hdes).metrizableSpace
    (surjective_relativeRotationModuliMap hs hk hc hdes)

theorem secondCountableTopology_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    SecondCountableTopology (relativeRotationModuliImage hs hk hc hdes) := by
  have : SecondCountableTopology (nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) :=
    secondCountableTopology_nonCollapsedWeightedModuli (∑ a, n a) (blockUnionMass c m)
  exact inferInstance

theorem paracompactSpace_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    ParacompactSpace (relativeRotationModuliImage hs hk hc hdes) := by
  have : MetrizableSpace (relativeRotationModuliImage hs hk hc hdes) :=
    metrizableSpace_relativeRotationModuliImage hs hk hc hdes
  exact inferInstance

theorem metacompactSpace_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    MetacompactSpace (relativeRotationModuliImage hs hk hc hdes) := by
  have : ParacompactSpace (relativeRotationModuliImage hs hk hc hdes) :=
    paracompactSpace_relativeRotationModuliImage hs hk hc hdes
  exact inferInstance

theorem t4Space_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    T4Space (relativeRotationModuliImage hs hk hc hdes) := by
  have : MetrizableSpace (relativeRotationModuliImage hs hk hc hdes) :=
    metrizableSpace_relativeRotationModuliImage hs hk hc hdes
  let _ := TopologicalSpace.metrizableSpaceMetric (relativeRotationModuliImage hs hk hc hdes)
  exact inferInstance

theorem totallyNormalSpace_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    TotallyNormalSpace (relativeRotationModuliImage hs hk hc hdes) := by
  have : MetrizableSpace (relativeRotationModuliImage hs hk hc hdes) :=
    metrizableSpace_relativeRotationModuliImage hs hk hc hdes
  let _ := TopologicalSpace.metrizableSpaceMetric (relativeRotationModuliImage hs hk hc hdes)
  exact inferInstance

/-- Every fiber of `relativeRotationModuliMap` is finite. -/
theorem finite_relativeRotationModuliMap_preimage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (y : relativeRotationModuliImage hs hk hc hdes) :
    (relativeRotationModuliMap hs hk hc hdes ⁻¹' {y}).Finite := by
  obtain ⟨⟨G₀, hG₀⟩, rfl⟩ := surjective_relativeRotationModuliMap hs hk hc hdes y
  have hfib := finite_relativeRotation_fiber hs hk hc hdes hG₀
  refine (hfib.preimage Subtype.val_injective.injOn).subset fun G hG ↦ ?_
  have heq : ambientRelativeRotationModuliMap hs hk hc hdes G.1 =
      ambientRelativeRotationModuliMap hs hk hc hdes G₀ := congrArg Subtype.val hG
  have hsim : IsWeightedSimilar (blockUnionMass c m) (relativeRotationConfig hs q G.1)
      (relativeRotationConfig hs q G₀) := Quotient.exact heq
  rw [relativeRotationConfig_def, relativeRotationConfig_def] at hsim
  exact ⟨G.2, hsim⟩

end RelativeRotationModuli

end Papers.arxiv_2610_04136
