module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2607_13243.LocalGraph
public import Papers.arxiv_2607_13243.MarginalEstimator
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Probability.Density
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Coordinate-Partition Hausdorff Density and Algorithm 3

Formalizes the coordinate-partition sampling construction and the
two-stage Monte Carlo estimator: root fibers `\mathcal{S}(x, c)`,
root multiplicity `K(x)`, the regular partition locus, the induced Hausdorff density
`coordPartitionDensity`, the measure equality `coordPartitionMeasure_eq_withDensity`, almost
everywhere positivity `ae_pos_coordPartitionDensity`, the option-valued Algorithm 3 sampling
measure `coordPartitionOptionMeasure`, the algebraic weight cancellation
`algCoordPartitionWeight_simplified`, and unbiasedness `algCoordPartitionEst_unbiased`.

## Main declarations
- `Papers.arxiv_2607_13243.rootFiber`, `Papers.arxiv_2607_13243.rootCount`,
  `Papers.arxiv_2607_13243.regularPartitionLocus`: admissible fiber roots and regular interior
  partition locus.
- `Papers.arxiv_2607_13243.coordPartitionDensity`,
  `Papers.arxiv_2607_13243.coordPartitionFiberKernel`,
  `Papers.arxiv_2607_13243.coordPartitionMeasure`,
  `Papers.arxiv_2607_13243.coordPartitionMeasure_eq_withDensity`,
  `Papers.arxiv_2607_13243.ae_pos_coordPartitionDensity`: coordinate-partition Hausdorff density
  and support positivity.
- `Papers.arxiv_2607_13243.coordPartitionOptionKernel`,
  `Papers.arxiv_2607_13243.coordPartitionOptionMeasure`,
  `Papers.arxiv_2607_13243.algCoordPartitionWeight`,
  `Papers.arxiv_2607_13243.algCoordPartitionEst`,
  `Papers.arxiv_2607_13243.algCoordPartitionWeight_simplified`,
  `Papers.arxiv_2607_13243.algCoordPartitionEst_unbiased`: two-stage Algorithm 3 kernel,
  simplified importance weight, and unbiasedness.

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2.2 (`\label{lem:coord_partition}`, L1525–2070).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology ContDiff

namespace Papers.arxiv_2607_13243

/-! ### Coordinate-Partition Density and Algorithm 3 -/

section CoordinatePartitionSampling

/-- Admissible real root fiber `\mathcal{S}(x, c)` at independent coordinate `x`. -/
def rootFiber {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin (d - q))) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {y | partitionEquiv hq σ (x, y) ∈ Θ ∧ F (partitionEquiv hq σ (x, y)) = 0}

theorem rootFiber_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin (d - q))) :
    rootFiber hq σ F Θ x =
      {y | partitionEquiv hq σ (x, y) ∈ Θ ∧ F (partitionEquiv hq σ (x, y)) = 0} := (rfl)

@[simp, grind =]
theorem mem_rootFiber_iff {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin (d - q)))
    (y : EuclideanSpace ℝ (Fin q)) :
    y ∈ rootFiber hq σ F Θ x ↔
      partitionEquiv hq σ (x, y) ∈ Θ ∧ F (partitionEquiv hq σ (x, y)) = 0 := Iff.rfl

/-- Number `K(θ_I)` of admissible real roots in the fiber over `x` (`0` if empty or infinite). -/
def rootCount {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin (d - q))) : ℕ :=
  (rootFiber hq σ F Θ x).ncard

theorem rootCount_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin (d - q))) :
    rootCount hq σ F Θ x = (rootFiber hq σ F Θ x).ncard := (rfl)

/-- Regular interior coordinate-partition locus on the level set. -/
def regularPartitionLocus {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ ∈ identifiableLevelSet ξ Θ c |
    θ ∈ interior Θ ∧ θ ∈ ξ.regularDomain ∧ (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0}

theorem regularPartitionLocus_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) :
    regularPartitionLocus hq σ ξ Θ c =
      {θ ∈ identifiableLevelSet ξ Θ c | θ ∈ interior Θ ∧ θ ∈ ξ.regularDomain ∧
        (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0} := (rfl)

@[simp, grind =]
theorem mem_regularPartitionLocus_iff {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ regularPartitionLocus hq σ ξ Θ c ↔
      θ ∈ identifiableLevelSet ξ Θ c ∧ θ ∈ interior Θ ∧ θ ∈ ξ.regularDomain ∧
        (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0 := Iff.rfl

theorem measurableSet_regularPartitionLocus {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) :
    MeasurableSet (regularPartitionLocus hq σ ξ Θ c) := by
  have heq : regularPartitionLocus hq σ ξ Θ c =
      (interior Θ ∩ ξ.regularDomain) ∩ (levelSetPoly ξ c) ⁻¹' {0} ∩
        {θ | (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0} := by
    ext θ; simp only [mem_regularPartitionLocus_iff, mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hm, hi, hr, hd⟩ ↦ ⟨⟨⟨hi, hr⟩,
      ((mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c hr).mp hm).2⟩, hd⟩,
      fun ⟨⟨⟨hi, hr⟩, hf⟩, hd⟩ ↦
      ⟨(mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c hr).mpr ⟨interior_subset hi, hf⟩,
        hi, hr, hd⟩⟩
  rw [heq]
  have hdep_cont : Continuous fun θ ↦ depJacMatrix hq σ (levelSetPoly ξ c) θ :=
    continuous_matrix fun j k ↦ ((EuclideanSpace.proj j (𝕜 := ℝ)).continuous.comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace.single (partitionIndexEquiv hq σ (Sum.inr k)) 1)).continuous).comp
        ((contDiff_levelSetPoly ξ c).continuous_fderiv (by simp)))).congr fun θ ↦ (by simp)
  exact ((isOpen_interior.inter (isOpen_regularDomain ξ)).measurableSet.inter
    ((contDiff_levelSetPoly ξ c).continuous.measurable (measurableSet_singleton 0))).inter
    (isOpen_ne.preimage hdep_cont.matrix_det).measurableSet

/-- Induced Hausdorff density `q_c` on `\mathcal{M}_{\boldsymbol{c}}`. -/
def coordPartitionDensity {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gDens c ((partitionEquiv hq σ).symm θ).1 /
      (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ)) *
    |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| / coareaJacobian (levelSetPoly ξ c) θ

theorem coordPartitionDensity_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    coordPartitionDensity hq σ ξ Θ gDens c θ =
      (gDens c ((partitionEquiv hq σ).symm θ).1 /
          (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ)) *
        |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| / coareaJacobian (levelSetPoly ξ c) θ :=
  (rfl)

@[simp, grind =]
theorem coordPartitionDensity_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    coordPartitionDensity hq σ ξ Θ gDens c θ =
      (gDens c ((partitionEquiv hq σ).symm θ).1 /
          (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ)) *
        |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| / coareaJacobian (levelSetPoly ξ c) θ :=
  (rfl)

theorem coordPartitionDensity_nonneg {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ}
    {c : EuclideanSpace ℝ (Fin q)} (hg : ∀ x, 0 ≤ gDens c x) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ coordPartitionDensity hq σ ξ Θ gDens c θ := by
  rw [coordPartitionDensity_apply]
  exact div_nonneg (mul_nonneg (div_nonneg (hg _) (Nat.cast_nonneg _)) (abs_nonneg _))
    (coareaJacobian_nonneg _ _)

/-- Positivity of `q_c(θ)` at regular points with `g_c(θ_I) > 0` and finite nonempty fiber. -/
theorem coordPartitionDensity_pos {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {θ : EuclideanSpace ℝ (Fin d)}
    (hg : 0 < gDens c ((partitionEquiv hq σ).symm θ).1)
    (hdet : (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0)
    (hK : 0 < rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1) :
    0 < coordPartitionDensity hq σ ξ Θ gDens c θ := by
  rw [coordPartitionDensity_apply]
  exact div_pos (mul_pos (div_pos hg (Nat.cast_pos.mpr hK)) (abs_pos.mpr hdet))
    (coareaJacobian_pos_of_det_depJacMatrix_ne_zero hq σ hdet)

/-- Fiber sampling sub-probability kernel pushing `Unif(S(x, c))` forward to `ℝ^d`
(`0` if `K(x) = 0`). -/
def coordPartitionFiberKernel {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  if 0 < rootCount hq σ (levelSetPoly ξ c) Θ x then
    ((rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ≥0∞)⁻¹) •
      ((Measure.count.restrict (rootFiber hq σ (levelSetPoly ξ c) Θ x)).map
        fun y ↦ partitionEquiv hq σ (x, y))
  else 0

theorem coordPartitionFiberKernel_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    coordPartitionFiberKernel hq σ ξ Θ c x =
      if 0 < rootCount hq σ (levelSetPoly ξ c) Θ x then
        ((rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ≥0∞)⁻¹) •
          ((Measure.count.restrict (rootFiber hq σ (levelSetPoly ξ c) Θ x)).map
            fun y ↦ partitionEquiv hq σ (x, y))
      else 0 := (rfl)

/-- Measure on `ℝ^d` induced by sampling `x ~ g_c` and uniformly selecting a root in `S(x, c)`.
-/
def coordPartitionMeasure {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)).bind
    (coordPartitionFiberKernel hq σ ξ Θ c)

theorem coordPartitionMeasure_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    coordPartitionMeasure hq σ ξ Θ gDens c =
      (volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)).bind
        (coordPartitionFiberKernel hq σ ξ Θ c) := (rfl)

private structure RegularGraphAtlas {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) where
  U : ℕ → Set (EuclideanSpace ℝ (Fin (d - q)))
  V : ℕ → Set (EuclideanSpace ℝ (Fin q))
  ψ : ℕ → EuclideanSpace ℝ (Fin (d - q)) → EuclideanSpace ℝ (Fin q)
  D : ℕ → Set (EuclideanSpace ℝ (Fin d))
  hU_open : ∀ n, IsOpen (U n)
  hV_open : ∀ n, IsOpen (V n)
  hψ_smooth : ∀ n, ContDiffOn ℝ ⊤ (ψ n) (U n)
  hψ_inv : ∀ n x, x ∈ U n →
    (depDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ n x))).IsInvertible
  hψ_fd : ∀ n x, x ∈ U n → HasFDerivAt (ψ n)
    (-(depDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ n x))).inverse ∘L
      indepDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ n x))) x
  hgraph : ∀ n, (partitionEquiv hq σ) ⁻¹' identifiableLevelSet ξ Θ c ∩ (U n ×ˢ V n) =
    {p | p.1 ∈ U n ∧ p.2 = ψ n p.1}
  hD_meas : ∀ n, MeasurableSet (D n)
  hD_sub : ∀ n, D n ⊆ partitionEquiv hq σ '' (U n ×ˢ V n)
  hD_disj : Pairwise (Disjoint on D)
  hD_cover : regularPartitionLocus hq σ ξ Θ c ⊆ ⋃ n, D n

private theorem nonempty_regularGraphAtlas {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) : Nonempty (RegularGraphAtlas hq σ ξ Θ c) := by
  classical
  let R := regularPartitionLocus hq σ ξ Θ c
  by_cases hne : R.Nonempty
  · choose U₀ V₀ ψ₀ hU₀_open hx₀ hV₀_open hy₀ hψ₀_smooth _ _ hψ₀_inv hψ₀_fd hgraph₀
      using fun θ : R ↦ exists_local_graph_of_regular hq σ ξ Θ c θ.2.1 θ.2.2.1 θ.2.2.2.1
        ((isInvertible_depDeriv_iff_det_ne_zero hq σ (levelSetPoly ξ c) θ.1).mpr θ.2.2.2.2)
    let B₀ : R → Set (EuclideanSpace ℝ (Fin d)) := fun θ ↦ partitionEquiv hq σ '' (U₀ θ ×ˢ V₀ θ)
    have hB₀_open : ∀ θ : R, IsOpen (B₀ θ) := fun θ ↦
      (partitionEquiv hq σ).toHomeomorph.isOpenMap _ ((hU₀_open θ).prod (hV₀_open θ))
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable B₀ hB₀_open
    have hR_sub : R ⊆ ⋃ θ : R, B₀ θ := fun θ hθ ↦ mem_iUnion.mpr ⟨⟨θ, hθ⟩,
      ⟨(partitionEquiv hq σ).symm θ, ⟨hx₀ ⟨θ, hθ⟩, hy₀ ⟨θ, hθ⟩⟩,
        (partitionEquiv hq σ).apply_symm_apply θ⟩⟩
    have hT_ne : T.Nonempty := by
      rcases hne with ⟨θ₀, hθ₀⟩
      rcases mem_iUnion₂.mp (hT_eq ▸ hR_sub hθ₀) with ⟨θ', hθ'T, _⟩; exact ⟨θ', hθ'T⟩
    obtain ⟨enum, henum⟩ := hT_count.exists_surjective hT_ne
    refine ⟨⟨fun n ↦ U₀ (enum n).1, fun n ↦ V₀ (enum n).1, fun n ↦ ψ₀ (enum n).1,
      disjointed (fun n ↦ B₀ (enum n).1), fun n ↦ hU₀_open _, fun n ↦ hV₀_open _,
      fun n ↦ hψ₀_smooth _, fun n x hx ↦ hψ₀_inv _ x hx, fun n x hx ↦ hψ₀_fd _ x hx,
      fun n ↦ hgraph₀ _, fun n ↦ MeasurableSet.disjointed (fun m ↦ (hB₀_open _).measurableSet) n,
      fun n ↦ disjointed_subset _ n, disjoint_disjointed _, ?_⟩⟩
    rw [iUnion_disjointed]
    intro θ hθ; rcases mem_iUnion₂.mp (hT_eq ▸ hR_sub hθ) with ⟨t, htT, hθt⟩
    obtain ⟨n, hn⟩ := henum ⟨t, htT⟩; exact mem_iUnion.mpr ⟨n, by simpa [hn] using hθt⟩
  · refine ⟨⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ ∅, fun _ ↦ isOpen_empty,
      fun _ ↦ isOpen_empty, fun _ _ hx ↦ False.elim hx, fun _ _ hx ↦ hx.elim,
      fun _ _ hx ↦ hx.elim, fun n ↦ by ext p; simp, fun _ ↦ MeasurableSet.empty,
      fun _ ↦ empty_subset _, fun _ _ _ ↦ disjoint_empty _, ?_⟩⟩
    dsimp only [R] at hne
    rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact empty_subset _

private theorem measurableSet_continuousOn_preimage {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Zero Y] {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U)
    {t : Set Y} (ht : MeasurableSet t) : MeasurableSet {x ∈ U | f x ∈ t} := by
  classical
  have heq : {x ∈ U | f x ∈ t} = U ∩ (U.piecewise f (fun _ ↦ 0)) ⁻¹' t := by
    ext x; by_cases hx : x ∈ U <;> simp [hx, Set.piecewise]
  rw [heq]
  exact hU.measurableSet.inter
    (ht.preimage (hf.measurable_piecewise continuousOn_const hU.measurableSet))

private def atlasSlice {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin (d - q))) :=
  {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ A.D n ∩ regularPartitionLocus hq σ ξ Θ c}

private theorem measurableSet_atlasSlice {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c) (n : ℕ) :
    MeasurableSet (atlasSlice A n) :=
  measurableSet_continuousOn_preimage (A.hU_open n)
    ((partitionEquiv hq σ).continuous.comp_continuousOn
      (continuousOn_id.prodMk (A.hψ_smooth n).continuousOn))
    ((A.hD_meas n).inter (measurableSet_regularPartitionLocus hq σ ξ Θ c))

private theorem atlasSlice_image {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c) (n : ℕ) :
    (fun x ↦ partitionEquiv hq σ (x, A.ψ n x)) '' atlasSlice A n =
      A.D n ∩ regularPartitionLocus hq σ ξ Θ c := by
  ext θ; simp only [mem_image, atlasSlice, mem_inter_iff]; constructor
  · rintro ⟨x, ⟨_, hxD, hxR⟩, rfl⟩; exact ⟨hxD, hxR⟩
  · rintro ⟨hθD, hθR⟩
    obtain ⟨⟨x, y⟩, ⟨hxU, hyV⟩, hxy⟩ := A.hD_sub n hθD
    have hmem_graph : (x, y) ∈ (partitionEquiv hq σ) ⁻¹' identifiableLevelSet ξ Θ c ∩
        (A.U n ×ˢ A.V n) := ⟨by simpa [mem_preimage, hxy] using hθR.1, hxU, hyV⟩
    rw [A.hgraph n] at hmem_graph
    have hy_eq : y = A.ψ n x := hmem_graph.2; subst hy_eq
    exact ⟨x, ⟨hxU, hxy ▸ hθD, hxy ▸ hθR⟩, hxy⟩

private theorem atlasSlice_bijection {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c)
    {x : EuclideanSpace ℝ (Fin (d - q))}
    (hx_reg : ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
      partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    (∀ n, x ∈ atlasSlice A n → A.ψ n x ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x) ∧
    (∀ n₁ n₂, x ∈ atlasSlice A n₁ → x ∈ atlasSlice A n₂ → A.ψ n₁ x = A.ψ n₂ x → n₁ = n₂) ∧
    (∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x, ∃ n, x ∈ atlasSlice A n ∧ A.ψ n x = y) := by
  refine ⟨fun n hn ↦ ⟨interior_subset hn.2.2.2.1,
      ((mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c hn.2.2.2.2.1).mp
        hn.2.2.1).2⟩, fun n₁ n₂ h₁ h₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra hne
    exact Set.disjoint_left.mp (A.hD_disj hne) h₁.2.1 (by simpa [heq] using h₂.2.1)
  · have hθR := hx_reg y hy; obtain ⟨n, hn⟩ := mem_iUnion.mp (A.hD_cover hθR)
    obtain ⟨⟨x', y'⟩, ⟨hx'U, hy'V⟩, hxy'⟩ := A.hD_sub n hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((partitionEquiv hq σ).injective hxy')
    have hmem_graph : (x', y') ∈ (partitionEquiv hq σ) ⁻¹' identifiableLevelSet ξ Θ c ∩
        (A.U n ×ˢ A.V n) := ⟨hθR.1, hx'U, hy'V⟩
    rw [A.hgraph n] at hmem_graph
    have hy_eq : A.ψ n x' = y' := hmem_graph.2.symm
    exact ⟨n, ⟨hx'U, hy_eq ▸ hn, hy_eq ▸ hθR⟩, hy_eq⟩

private noncomputable def atlasCount {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c)
    (x : EuclideanSpace ℝ (Fin (d - q))) : ℝ≥0∞ :=
  ∑' n : ℕ, (atlasSlice A n).indicator (fun _ ↦ 1) x

private noncomputable def atlasFiberKernel {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c)
    (x : EuclideanSpace ℝ (Fin (d - q))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (atlasCount A x)⁻¹ • Measure.sum fun n : ℕ ↦
    (atlasSlice A n).indicator (fun _ ↦ Measure.dirac (partitionEquiv hq σ (x, A.ψ n x))) x

private theorem measurable_atlasCount {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c) :
    Measurable (atlasCount A) := by
  unfold atlasCount
  simp_rw [tsum_eq_iSup_sum]
  exact .iSup fun s ↦ s.measurable_fun_sum fun n _ ↦
    measurable_one.indicator (measurableSet_atlasSlice A n)

private theorem measurable_atlasFiberKernel {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c) :
    Measurable (atlasFiberKernel A) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsum_meas : Measurable fun x ↦ ∑' n : ℕ, ((atlasSlice A n).indicator
      (fun _ ↦ Measure.dirac (partitionEquiv hq σ (x, A.ψ n x))) x) s := by
    simp_rw [tsum_eq_iSup_sum]
    refine .iSup fun t ↦ t.measurable_fun_sum fun n _ ↦ ?_
    have heq : (fun x ↦ ((atlasSlice A n).indicator
        (fun _ ↦ Measure.dirac (partitionEquiv hq σ (x, A.ψ n x))) x) s) =
        (atlasSlice A n ∩ {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s}).indicator
          (fun _ ↦ 1) := by
      ext x
      by_cases hx : x ∈ atlasSlice A n
      · by_cases hsx : partitionEquiv hq σ (x, A.ψ n x) ∈ s
        · have hmem : x ∈ atlasSlice A n ∩
              {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s} := ⟨hx, hx.1, hsx⟩
          rw [Set.indicator_of_mem hx, Measure.dirac_apply' _ hs, Set.indicator_of_mem hsx,
            Pi.one_apply, Set.indicator_of_mem hmem]
        · have hnmem : x ∉ atlasSlice A n ∩
              {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s} := fun h ↦ hsx h.2.2
          rw [Set.indicator_of_mem hx, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hsx,
            Set.indicator_of_notMem hnmem]
      · have hnmem : x ∉ atlasSlice A n ∩
            {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s} := fun h ↦ hx h.1
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnmem]; rfl
    rw [heq]
    exact measurable_one.indicator ((measurableSet_atlasSlice A n).inter
      (measurableSet_continuousOn_preimage (A.hU_open n)
        ((partitionEquiv hq σ).continuous.comp_continuousOn
          (continuousOn_id.prodMk (A.hψ_smooth n).continuousOn)) hs))
  have hcoe : (fun x ↦ atlasFiberKernel A x s) = fun x ↦ (atlasCount A x)⁻¹ * ∑' n : ℕ,
      ((atlasSlice A n).indicator
        (fun _ ↦ Measure.dirac (partitionEquiv hq σ (x, A.ψ n x))) x) s := by
    ext x; simp [atlasFiberKernel, smul_apply, Measure.sum_apply _ hs]
  rw [hcoe]; exact (measurable_atlasCount A).inv.mul hsum_meas

private theorem tsum_indicator_one_eq_encard {α : Type*} (S : Set α) :
    (∑' a : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) a) = S.encard :=
  ENNReal.tsum_indicator_one S

private theorem rootCount_eq_atlasCount {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c)
    {x : EuclideanSpace ℝ (Fin (d - q))}
    (hx_fin : (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hx_reg : ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
      partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    (rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ≥0∞) = atlasCount A x := by
  obtain ⟨hmap, hinj, hsurj⟩ := atlasSlice_bijection A hx_reg
  let S_n : Set ℕ := {n | x ∈ atlasSlice A n}
  have hS_bij : Set.BijOn (fun n ↦ A.ψ n x) S_n (rootFiber hq σ (levelSetPoly ξ c) Θ x) :=
    ⟨fun n hn ↦ hmap n hn, fun n₁ hn₁ n₂ hn₂ heq ↦ hinj n₁ n₂ hn₁ hn₂ heq,
      fun y hy ↦ hsurj y hy⟩
  have hS_fin : S_n.Finite :=
    Set.Finite.of_finite_image (hS_bij.image_eq.symm ▸ hx_fin) hS_bij.injOn
  have h_ind : (∑' n : ℕ, (atlasSlice A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
      ∑' n : ℕ, S_n.indicator (fun _ ↦ (1 : ℝ≥0∞)) n :=
    tsum_congr fun n ↦ by by_cases hn : x ∈ atlasSlice A n <;> simp [S_n, hn]
  rw [rootCount_def, ← hS_bij.image_eq, hS_bij.injOn.ncard_image, Set.ncard_def,
    hS_fin.encard_eq_coe_toFinset_card, ENat.toNat_natCast, atlasCount, h_ind,
    tsum_indicator_one_eq_encard, hS_fin.encard_eq_coe_toFinset_card]
  simp

private theorem coordPartitionFiberKernel_eq_atlas {d q : ℕ} {hq : q ≤ d} {σ : Equiv.Perm (Fin d)}
    {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c)
    {x : EuclideanSpace ℝ (Fin (d - q))}
    (hx_fin : (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hx_reg : ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
      partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    coordPartitionFiberKernel hq σ ξ Θ c x = atlasFiberKernel A x := by
  classical
  obtain ⟨hmap, hinj, hsurj⟩ := atlasSlice_bijection A hx_reg
  have hcard := rootCount_eq_atlasCount A hx_fin hx_reg
  have hmap_meas : Measurable fun y ↦ partitionEquiv hq σ (x, y) :=
    ((partitionEquiv hq σ).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  ext s hs; rw [coordPartitionFiberKernel_def]
  split_ifs with hpos
  · rw [smul_apply, smul_eq_mul, hcard, atlasFiberKernel, smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.map_apply hmap_meas hs, Measure.restrict_apply (hmap_meas hs),
      Measure.sum_apply _ hs]
    let S_s : Set ℕ := {n | x ∈ atlasSlice A n ∧ partitionEquiv hq σ (x, A.ψ n x) ∈ s}
    have hS_s_bij : Set.BijOn (fun n ↦ A.ψ n x) S_s
        (((fun y ↦ partitionEquiv hq σ (x, y)) ⁻¹' s) ∩
          rootFiber hq σ (levelSetPoly ξ c) Θ x) := by
      refine ⟨fun n hn ↦ ⟨hn.2, hmap n hn.1⟩, fun n₁ hn₁ n₂ hn₂ heq ↦ hinj n₁ n₂ hn₁.1 hn₂.1 heq,
        fun y hy ↦ ?_⟩
      obtain ⟨n, hn, rfl⟩ := hsurj y hy.2; exact ⟨n, ⟨hn, hy.1⟩, rfl⟩
    rw [Measure.count_apply (hx_fin.subset inter_subset_right).measurableSet,
      ← hS_s_bij.image_eq, hS_s_bij.injOn.encard_image, ← tsum_indicator_one_eq_encard]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : x ∈ atlasSlice A n <;> simp [S_s, hn, Measure.dirac_apply' _ hs, Set.indicator]
  · have hK0 : atlasCount A x = 0 := by rw [← hcard]; simp [Nat.eq_zero_of_not_pos hpos]
    have hnone : ∀ n, x ∉ atlasSlice A n := fun n hn ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ atlasCount A x := by
        unfold atlasCount
        simpa [hn] using le_tsum (fun m ↦ (atlasSlice A m).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) n
      rw [hK0] at h1; exact absurd h1 (by simp)
    simp [atlasFiberKernel, hnone]

private theorem aemeasurable_coordPartitionFiberKernel {d q : ℕ} {hq : q ≤ d}
    {σ : Equiv.Perm (Fin d)} {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} {μI : Measure (EuclideanSpace ℝ (Fin (d - q)))}
    (A : RegularGraphAtlas hq σ ξ Θ c)
    (hF_fin : ∀ᵐ x ∂μI, (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂μI, ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
      partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    coordPartitionFiberKernel hq σ ξ Θ c =ᵐ[μI] atlasFiberKernel A ∧
      AEMeasurable (coordPartitionFiberKernel hq σ ξ Θ c) μI := by
  have hae : coordPartitionFiberKernel hq σ ξ Θ c =ᵐ[μI] atlasFiberKernel A := by
    filter_upwards [hF_fin, hF_reg] with x hx_fin hx_reg
    exact coordPartitionFiberKernel_eq_atlas A hx_fin hx_reg
  exact ⟨hae, (measurable_atlasFiberKernel A).aemeasurable.congr hae.symm⟩

private theorem restrict_identifiableLevelSet_eq_regularPartitionLocus {d q : ℕ} {hq : q ≤ d}
    {σ : Equiv.Perm (Fin d)} {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)}
    (hM_null : μHE[d - q] (identifiableLevelSet ξ Θ c \ regularPartitionLocus hq σ ξ Θ c) = 0) :
    (μHE[d - q]).restrict (identifiableLevelSet ξ Θ c) =
      (μHE[d - q]).restrict (regularPartitionLocus hq σ ξ Θ c) := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
  have heq : t ∩ identifiableLevelSet ξ Θ c =
      (t ∩ regularPartitionLocus hq σ ξ Θ c) ∪
        (t ∩ (identifiableLevelSet ξ Θ c \ regularPartitionLocus hq σ ξ Θ c)) := by
    ext θ; constructor
    · rintro ⟨htθ, hm⟩
      by_cases hr : θ ∈ regularPartitionLocus hq σ ξ Θ c
      · exact Or.inl ⟨htθ, hr⟩
      · exact Or.inr ⟨htθ, hm, hr⟩
    · rintro (⟨htθ, hr⟩ | ⟨htθ, hm, _⟩)
      · exact ⟨htθ, hr.1⟩
      · exact ⟨htθ, hm⟩
  rw [heq]
  exact le_antisymm
    ((measure_union_le _ _).trans (by rw [measure_mono_null inter_subset_right hM_null, add_zero]))
    (measure_mono subset_union_left)

/-- Coordinate-partition Hausdorff density theorem:
sampling `x ~ g_c` and uniformly selecting a root from `\mathcal{S}(x, c)` yields the measure on
`\mathcal{M}_{\boldsymbol{c}}` with Radon–Nikodym density `coordPartitionDensity` with respect
to `\mathcal{H}^{d-q}`. -/
theorem coordPartitionMeasure_eq_withDensity {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (hg_meas : Measurable (gDens c)) (hg_nn : ∀ x, 0 ≤ gDens c x)
    (hM_null : μHE[d - q] (identifiableLevelSet ξ Θ c \ regularPartitionLocus hq σ ξ Θ c) = 0)
    (hF_fin : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
        partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    coordPartitionMeasure hq σ ξ Θ gDens c =
      levelSetProposalMeasure ξ Θ (coordPartitionDensity hq σ ξ Θ gDens) c := by
  classical
  obtain ⟨A⟩ := nonempty_regularGraphAtlas hq σ ξ Θ c
  let μI := volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)
  obtain ⟨hker_ae, _⟩ := aemeasurable_coordPartitionFiberKernel A hF_fin hF_reg
  have hnull_fin : ∀ᵐ x ∂volume,
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite ∨ ENNReal.ofReal (gDens c x) = 0 := by
    rw [ae_iff]
    convert (withDensity_apply_eq_zero hg_meas.ennreal_ofReal).mp (ae_iff.mp hF_fin) using 2
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, not_or, ne_eq]; exact and_comm
  have hnull_reg : ∀ᵐ x ∂volume,
      (∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
        partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) ∨
        ENNReal.ofReal (gDens c x) = 0 := by
    rw [ae_iff]
    convert (withDensity_apply_eq_zero hg_meas.ennreal_ofReal).mp (ae_iff.mp hF_reg) using 2
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, not_or, ne_eq]; exact and_comm
  ext s hs
  rw [coordPartitionMeasure_def, Measure.bind_congr_right hker_ae,
    Measure.bind_apply hs (measurable_atlasFiberKernel A).aemeasurable,
    levelSetProposalMeasure_apply _ _ _ _ hs]
  have hterm_eq : ∫⁻ x, atlasFiberKernel A x s ∂μI =
      ∑' n : ℕ, ∫⁻ x in atlasSlice A n,
        ENNReal.ofReal (coareaJacobian (levelSetPoly ξ c) (partitionEquiv hq σ (x, A.ψ n x)) /
          |(depJacMatrix hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, A.ψ n x))).det|) *
          s.indicator (fun θ ↦ ENNReal.ofReal (coordPartitionDensity hq σ ξ Θ gDens c θ))
            (partitionEquiv hq σ (x, A.ψ n x)) := by
    have hcoe_meas : Measurable fun x ↦ atlasFiberKernel A x s :=
      (Measure.measurable_coe hs).comp (measurable_atlasFiberKernel A)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hg_meas.ennreal_ofReal.aemeasurable
      hcoe_meas.aemeasurable]
    let f_term : ℕ → EuclideanSpace ℝ (Fin (d - q)) → ℝ≥0∞ := fun n ↦
      (atlasSlice A n).indicator fun x ↦
        ENNReal.ofReal (gDens c x) * (atlasCount A x)⁻¹ *
          s.indicator 1 (partitionEquiv hq σ (x, A.ψ n x))
    have hfun_eq : (fun x ↦ ENNReal.ofReal (gDens c x) * atlasFiberKernel A x s) =
        fun x ↦ ∑' n : ℕ, f_term n x := by
      ext x
      simp only [atlasFiberKernel, smul_apply, smul_eq_mul, Measure.sum_apply _ hs, ← mul_assoc]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      by_cases hx : x ∈ atlasSlice A n
      · simp [f_term, hx, Measure.dirac_apply' _ hs]
      · simp [f_term, hx]
    have hf_meas : ∀ n, Measurable (f_term n) := fun n ↦ by
      have hind_meas : Measurable fun x ↦ (atlasSlice A n).indicator
          (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (partitionEquiv hq σ (x, A.ψ n x))) x := by
        have heq : (fun x ↦ (atlasSlice A n).indicator
            (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (partitionEquiv hq σ (x, A.ψ n x))) x) =
            (atlasSlice A n ∩ {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s}).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext x
          by_cases hx : x ∈ atlasSlice A n
          · by_cases hsx : partitionEquiv hq σ (x, A.ψ n x) ∈ s
            · have hmem : x ∈ atlasSlice A n ∩
                  {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s} := ⟨hx, hx.1, hsx⟩
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hsx, Set.indicator_of_mem hmem]
            · have hnmem : x ∉ atlasSlice A n ∩
                  {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s} := fun h ↦ hsx h.2.2
              rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hsx,
                Set.indicator_of_notMem hnmem]
          · have hnmem : x ∉ atlasSlice A n ∩
                {x ∈ A.U n | partitionEquiv hq σ (x, A.ψ n x) ∈ s} := fun h ↦ hx h.1
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnmem]
        rw [heq]
        exact measurable_one.indicator ((measurableSet_atlasSlice A n).inter
          (measurableSet_continuousOn_preimage (A.hU_open n)
            ((partitionEquiv hq σ).continuous.comp_continuousOn
              (continuousOn_id.prodMk (A.hψ_smooth n).continuousOn)) hs))
      have hrewrite : f_term n = fun x ↦ ENNReal.ofReal (gDens c x) * (atlasCount A x)⁻¹ *
          (atlasSlice A n).indicator
            (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (partitionEquiv hq σ (x, A.ψ n x))) x := by
        ext x
        by_cases hx : x ∈ atlasSlice A n
        · simp [f_term, hx]; rfl
        · simp [f_term, hx]
      rw [hrewrite]
      exact (hg_meas.ennreal_ofReal.mul (measurable_atlasCount A).inv).mul hind_meas
    change (∫⁻ x, ENNReal.ofReal (gDens c x) * atlasFiberKernel A x s) = _
    rw [hfun_eq, lintegral_tsum fun n ↦ (hf_meas n).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [show (∫⁻ x, f_term n x) = ∫⁻ x in atlasSlice A n, ENNReal.ofReal (gDens c x) *
        (atlasCount A x)⁻¹ * s.indicator 1 (partitionEquiv hq σ (x, A.ψ n x)) from
      lintegral_indicator (measurableSet_atlasSlice A n) _]
    refine setLIntegral_congr_fun_ae (measurableSet_atlasSlice A n) ?_
    filter_upwards [hnull_fin, hnull_reg] with x hx_fin hx_reg hx_slice
    let θ := partitionEquiv hq σ (x, A.ψ n x)
    have hθ_fst : ((partitionEquiv hq σ).symm θ).1 = x := by simp [θ]
    by_cases hg0 : ENNReal.ofReal (gDens c x) = 0
    · have hg_real0 : gDens c x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hg0) (hg_nn x)
      have hq0 : coordPartitionDensity hq σ ξ Θ gDens c
          (partitionEquiv hq σ (x, A.ψ n x)) = 0 := by
        rw [coordPartitionDensity_apply, show ((partitionEquiv hq σ).symm
            (partitionEquiv hq σ (x, A.ψ n x))).1 = x from by simp,
          hg_real0, zero_div, zero_mul, zero_div]
      have hind0 : s.indicator (fun θ ↦ ENNReal.ofReal (coordPartitionDensity hq σ ξ Θ gDens c θ))
          (partitionEquiv hq σ (x, A.ψ n x)) = 0 := by
        by_cases hmem_s : partitionEquiv hq σ (x, A.ψ n x) ∈ s
        · rw [Set.indicator_of_mem hmem_s, hq0, ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem hmem_s]
      rw [hg0, zero_mul, zero_mul, hind0, mul_zero]
    · have hx_fin' := hx_fin.resolve_right hg0
      have hx_reg' := hx_reg.resolve_right hg0
      have hcard := rootCount_eq_atlasCount A hx_fin' hx_reg'
      have hθR : θ ∈ regularPartitionLocus hq σ ξ Θ c := hx_slice.2.2
      have hdet : (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0 := hθR.2.2.2
      have hJ_pos : 0 < coareaJacobian (levelSetPoly ξ c) θ :=
        coareaJacobian_pos_of_det_depJacMatrix_ne_zero hq σ hdet
      have hK_pos : 0 < rootCount hq σ (levelSetPoly ξ c) Θ x := by
        have h1 : (1 : ℝ≥0∞) ≤ (rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ≥0∞) := by
          rw [hcard, atlasCount]
          simpa [hx_slice] using
            le_tsum (fun m ↦ (atlasSlice A m).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) n
        exact Nat.succ_le_iff.mp (by simpa using h1)
      have hK_inv :
          (atlasCount A x)⁻¹ = ENNReal.ofReal ((rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ)⁻¹) := by
        rw [← hcard, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hK_pos)).symm
      by_cases hθs : θ ∈ s
      · have hθs' : partitionEquiv hq σ (x, A.ψ n x) ∈ s := hθs
        rw [Set.indicator_of_mem hθs', Set.indicator_of_mem hθs', Pi.one_apply, mul_one, hK_inv,
          ← ENNReal.ofReal_mul (hg_nn x),
          ← ENNReal.ofReal_mul (div_nonneg hJ_pos.le (abs_nonneg _)),
          coordPartitionDensity_apply, hθ_fst]
        congr 1; dsimp only [θ] at hJ_pos hdet ⊢
        have hK_ne : (rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hK_pos.ne'
        field_simp [hJ_pos.ne', abs_ne_zero.mpr hdet, hK_ne]
      · have hθs' : partitionEquiv hq σ (x, A.ψ n x) ∉ s := hθs
        rw [Set.indicator_of_notMem hθs', Set.indicator_of_notMem hθs', mul_zero, mul_zero]
  rw [hterm_eq]
  have hpatch : ∀ n : ℕ,
      ∫⁻ x in atlasSlice A n,
          ENNReal.ofReal (coareaJacobian (levelSetPoly ξ c) (partitionEquiv hq σ (x, A.ψ n x)) /
            |(depJacMatrix hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, A.ψ n x))).det|) *
          s.indicator (fun θ ↦ ENNReal.ofReal (coordPartitionDensity hq σ ξ Θ gDens c θ))
            (partitionEquiv hq σ (x, A.ψ n x)) =
        ∫⁻ θ in A.D n ∩ regularPartitionLocus hq σ ξ Θ c,
          s.indicator (fun θ ↦ ENNReal.ofReal (coordPartitionDensity hq σ ξ Θ gDens c θ)) θ
          ∂μHE[d - q] := fun n ↦ by
    rw [← atlasSlice_image A n]
    exact (lintegral_localGraph_eq hq σ ξ c
      (fun x hx ↦
        ((A.hψ_smooth n).contDiffAt ((A.hU_open n).mem_nhds hx)).differentiableAt (by simp))
      (A.hψ_fd n) (A.hψ_inv n) (measurableSet_atlasSlice A n) (fun _ hx ↦ hx.1) _).symm
  simp_rw [hpatch]
  have hdisj : Pairwise (Disjoint on fun n ↦ A.D n ∩ regularPartitionLocus hq σ ξ Θ c) :=
    fun i j hij ↦ (A.hD_disj hij).mono inter_subset_left inter_subset_left
  have hmeas_int : ∀ n : ℕ, MeasurableSet (A.D n ∩ regularPartitionLocus hq σ ξ Θ c) :=
    fun n ↦ (A.hD_meas n).inter (measurableSet_regularPartitionLocus hq σ ξ Θ c)
  rw [← lintegral_iUnion hmeas_int hdisj]
  have hunion : (⋃ n : ℕ, A.D n ∩ regularPartitionLocus hq σ ξ Θ c) =
      regularPartitionLocus hq σ ξ Θ c := by
    rw [← iUnion_inter]; exact inter_eq_right.mpr A.hD_cover
  rw [hunion]
  change (∫⁻ θ, s.indicator (fun θ ↦ ENNReal.ofReal (coordPartitionDensity hq σ ξ Θ gDens c θ)) θ
      ∂((μHE[d - q]).restrict (regularPartitionLocus hq σ ξ Θ c))) = _
  rw [← restrict_identifiableLevelSet_eq_regularPartitionLocus hM_null, lintegral_indicator hs]

/-- Full-support positivity: when `g_c(θ_I) > 0` a.e. on
`\mathcal{M}_{\boldsymbol{c}}`, `q_c(θ) > 0` for `\mathcal{H}^{d-q}`-a.e.
`\boldsymbol{\theta} \in \mathcal{M}_{\boldsymbol{c}}`. -/
theorem ae_pos_coordPartitionDensity {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (hg_meas : Measurable (gDens c))
    (hM_null : μHE[d - q] (identifiableLevelSet ξ Θ c \ regularPartitionLocus hq σ ξ Θ c) = 0)
    (hF_fin : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hg_pos : ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)),
      0 < gDens c ((partitionEquiv hq σ).symm θ).1) :
    ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)),
      0 < coordPartitionDensity hq σ ξ Θ gDens c θ := by
  obtain ⟨A⟩ := nonempty_regularGraphAtlas hq σ ξ Θ c
  let N₀ : Set (EuclideanSpace ℝ (Fin (d - q))) :=
    {x | ¬ (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite ∧ 0 < gDens c x}
  have hN₀ : volume N₀ = 0 := by
    convert (withDensity_apply_eq_zero hg_meas.ennreal_ofReal).mp (ae_iff.mp hF_fin) using 2
    ext x
    simp only [N₀, mem_ofPred_eq, mem_inter_iff, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact and_comm
  obtain ⟨N₁, hN₀_sub, hN₁_meas, hN₁_vol⟩ := exists_measurable_superset_of_null hN₀
  have hR_null : μHE[d - q] (regularPartitionLocus hq σ ξ Θ c ∩
      {θ | ((partitionEquiv hq σ).symm θ).1 ∈ N₁}) = 0 := by
    have hsub : regularPartitionLocus hq σ ξ Θ c ∩ {θ | ((partitionEquiv hq σ).symm θ).1 ∈ N₁} ⊆
        ⋃ n : ℕ, (fun x ↦ partitionEquiv hq σ (x, A.ψ n x)) '' (atlasSlice A n ∩ N₁) := by
      intro θ ⟨hθR, hθN⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (A.hD_cover hθR)
      obtain ⟨x, hx_slice, rfl⟩ := (atlasSlice_image A n).symm.subset ⟨hn, hθR⟩
      exact mem_iUnion.mpr ⟨n, x, ⟨hx_slice, by simpa using hθN⟩, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have harea := lintegral_localGraph_eq hq σ ξ c
      (fun x hx ↦
        ((A.hψ_smooth n).contDiffAt ((A.hU_open n).mem_nhds hx)).differentiableAt (by simp))
      (A.hψ_fd n) (A.hψ_inv n) ((measurableSet_atlasSlice A n).inter hN₁_meas)
      (fun _ hx ↦ hx.1.1) (fun _ ↦ 1)
    rw [setLIntegral_one] at harea
    rw [harea]
    exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hN₁_vol)
  have h_ae_reg : ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)),
      θ ∈ identifiableLevelSet ξ Θ c ∧ θ ∈ regularPartitionLocus hq σ ξ Θ c ∧
        ((partitionEquiv hq σ).symm θ).1 ∉ N₁ := by
    rw [restrict_identifiableLevelSet_eq_regularPartitionLocus hM_null,
      ae_restrict_iff' (measurableSet_regularPartitionLocus hq σ ξ Θ c)]
    have hnot : ∀ᵐ θ ∂μHE[d - q], ¬ (θ ∈ regularPartitionLocus hq σ ξ Θ c ∧
        ((partitionEquiv hq σ).symm θ).1 ∈ N₁) := by
      rw [ae_iff]
      convert hR_null using 2
      ext θ; simp only [mem_ofPred_eq, mem_inter_iff, not_not]
    exact hnot.mono fun θ hθ hR ↦ ⟨hR.1, hR, fun hN ↦ hθ ⟨hR, hN⟩⟩
  filter_upwards [h_ae_reg, hg_pos] with θ ⟨hmem, hR, hnotN⟩ hgθ
  have hfib_fin :
      (rootFiber hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1).Finite := by
    by_contra hinf
    exact hnotN (hN₀_sub ⟨hinf, hgθ⟩)
  have hy_mem : ((partitionEquiv hq σ).symm θ).2 ∈
      rootFiber hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 := by
    rw [mem_rootFiber_iff, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
    exact (mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c hR.2.2.1).mp hmem
  have hK_pos : 0 < rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 := by
    rw [rootCount_def, Set.ncard_pos hfib_fin]; exact ⟨_, hy_mem⟩
  exact coordPartitionDensity_pos hq σ ξ Θ hgθ hR.2.2.2 hK_pos

/-- When `g_c` is a probability density and fibers are nonempty `g_c`-a.e., the induced measure
on `\mathcal{M}_{\boldsymbol{c}}` is a probability measure. -/
theorem isProbabilityMeasure_coordPartitionMeasure {d q : ℕ} (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q))
    (hg_int : ∫⁻ x, ENNReal.ofReal (gDens c x) = 1)
    (hF_fin : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
        partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c)
    (hK_pos : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      0 < rootCount hq σ (levelSetPoly ξ c) Θ x) :
    IsProbabilityMeasure (coordPartitionMeasure hq σ ξ Θ gDens c) := by
  obtain ⟨A⟩ := nonempty_regularGraphAtlas hq σ ξ Θ c
  let μI := volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)
  obtain ⟨hker_ae, hker_aem⟩ := aemeasurable_coordPartitionFiberKernel A hF_fin hF_reg
  refine ⟨?_⟩
  rw [coordPartitionMeasure_def, Measure.bind_apply MeasurableSet.univ hker_aem]
  have h_ae1 : (fun x ↦ coordPartitionFiberKernel hq σ ξ Θ c x Set.univ) =ᵐ[μI] fun _ ↦ 1 := by
    filter_upwards [hK_pos] with x hK
    have hfin : (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite := Set.finite_of_ncard_pos hK
    have hmap_meas : Measurable fun y ↦ partitionEquiv hq σ (x, y) :=
      ((partitionEquiv hq σ).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    rw [coordPartitionFiberKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hK h, smul_apply,
      smul_eq_mul, Measure.map_apply hmap_meas MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.count_apply hfin.measurableSet, hfin.encard_eq_coe_toFinset_card]
    have hK_eq : rootCount hq σ (levelSetPoly ξ c) Θ x = hfin.toFinset.card := by
      rw [rootCount_def, Set.ncard_def, hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    have hcard_pos : 0 < hfin.toFinset.card := hK_eq ▸ hK
    simp only [hK_eq, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)
  rw [lintegral_congr_ae h_ae1, lintegral_one, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, hg_int]

/-- Two-stage Algorithm 3 sampling kernel on `Option ℝ^d`: draws uniformly from `S(x, c)` if
`K(x) > 0`, and emits `none` (corresponding to `w_i = 0`) if `K(x) = 0`. -/
def coordPartitionOptionKernel {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  if 0 < rootCount hq σ (levelSetPoly ξ c) Θ x then
    (coordPartitionFiberKernel hq σ ξ Θ c x).map some
  else Measure.dirac none

theorem coordPartitionOptionKernel_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    coordPartitionOptionKernel hq σ ξ Θ c x =
      if 0 < rootCount hq σ (levelSetPoly ξ c) Θ x then
        (coordPartitionFiberKernel hq σ ξ Θ c x).map some
      else Measure.dirac none := (rfl)

theorem isProbabilityMeasure_coordPartitionOptionKernel {d q : ℕ} (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    IsProbabilityMeasure (coordPartitionOptionKernel hq σ ξ Θ c x) := by
  refine ⟨?_⟩
  rw [coordPartitionOptionKernel_def]
  split_ifs with hK
  · have hfin : (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite := Set.finite_of_ncard_pos hK
    have hmap_meas : Measurable fun y ↦ partitionEquiv hq σ (x, y) :=
      ((partitionEquiv hq σ).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    rw [Measure.map_apply Option.measurable_some MeasurableSet.univ, preimage_univ,
      coordPartitionFiberKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hK h, smul_apply,
      smul_eq_mul, Measure.map_apply hmap_meas MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.count_apply hfin.measurableSet, hfin.encard_eq_coe_toFinset_card]
    have hK_eq : rootCount hq σ (levelSetPoly ξ c) Θ x = hfin.toFinset.card := by
      rw [rootCount_def, Set.ncard_def, hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    have hcard_pos : 0 < hfin.toFinset.card := hK_eq ▸ hK
    simp only [hK_eq, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)
  · simp

/-- Full two-stage Algorithm 3 sampling measure on `Option ℝ^d`. -/
def coordPartitionOptionMeasure {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) : Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)).bind
    (coordPartitionOptionKernel hq σ ξ Θ c)

theorem coordPartitionOptionMeasure_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    coordPartitionOptionMeasure hq σ ξ Θ gDens c =
      (volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)).bind
        (coordPartitionOptionKernel hq σ ξ Θ c) := (rfl)

private theorem aemeasurable_coordPartitionOptionKernel {d q : ℕ} {hq : q ≤ d}
    {σ : Equiv.Perm (Fin d)} {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin q)} {μI : Measure (EuclideanSpace ℝ (Fin (d - q)))}
    (A : RegularGraphAtlas hq σ ξ Θ c)
    (hF_fin : ∀ᵐ x ∂μI, (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂μI, ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
      partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    AEMeasurable (coordPartitionOptionKernel hq σ ξ Θ c) μI := by
  let k_at : EuclideanSpace ℝ (Fin (d - q)) → Measure (Option (EuclideanSpace ℝ (Fin d))) :=
    fun x ↦ if 0 < atlasCount A x then (atlasFiberKernel A x).map some else Measure.dirac none
  have hk_meas : Measurable k_at :=
    ((Measure.measurable_map some Option.measurable_some).comp (measurable_atlasFiberKernel A)).ite
      (measurableSet_lt measurable_const (measurable_atlasCount A)) measurable_const
  refine hk_meas.aemeasurable.congr ?_
  filter_upwards [hF_fin, hF_reg] with x hx_fin hx_reg
  have hcard := rootCount_eq_atlasCount A hx_fin hx_reg
  have hker := coordPartitionFiberKernel_eq_atlas A hx_fin hx_reg
  have hiff : (0 < atlasCount A x) ↔ 0 < rootCount hq σ (levelSetPoly ξ c) Θ x := by
    rw [← hcard]; simp
  by_cases hpos : 0 < rootCount hq σ (levelSetPoly ξ c) Θ x
  · simp [k_at, coordPartitionOptionKernel_def, hiff.mpr hpos, hpos, hker]
  · simp [k_at, coordPartitionOptionKernel_def, show ¬ 0 < atlasCount A x from mt hiff.mp hpos,
      hpos]

theorem isProbabilityMeasure_coordPartitionOptionMeasure {d q : ℕ} (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (hg_int : ∫⁻ x, ENNReal.ofReal (gDens c x) = 1)
    (hF_fin : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
        partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    IsProbabilityMeasure (coordPartitionOptionMeasure hq σ ξ Θ gDens c) := by
  obtain ⟨A⟩ := nonempty_regularGraphAtlas hq σ ξ Θ c
  refine ⟨?_⟩
  rw [coordPartitionOptionMeasure_def,
    Measure.bind_apply MeasurableSet.univ (aemeasurable_coordPartitionOptionKernel A hF_fin hF_reg)]
  have h1 : ∀ x, coordPartitionOptionKernel hq σ ξ Θ c x Set.univ = 1 := fun x ↦
    (isProbabilityMeasure_coordPartitionOptionKernel hq σ ξ Θ c x).measure_univ
  simp_rw [h1]
  rw [lintegral_one, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hg_int]

/-- Importance weight `w_i` in Algorithm 3 (`0` when `K_i = 0`, else
`\tilde{\pi}(\theta) / (J_\xi(\theta) q_c(\theta))`). -/
def algCoordPartitionWeight {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) : Option (EuclideanSpace ℝ (Fin d)) → ℝ
  | none => 0
  | some θ => πtilde θ / (coareaJacobian ξ.eval θ * coordPartitionDensity hq σ ξ Θ gDens c θ)

theorem algCoordPartitionWeight_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (z : Option (EuclideanSpace ℝ (Fin d))) :
    algCoordPartitionWeight hq σ ξ πtilde Θ gDens c z =
      z.elim 0 fun θ ↦
        πtilde θ / (coareaJacobian ξ.eval θ * coordPartitionDensity hq σ ξ Θ gDens c θ) := by
  cases z <;> rfl

@[simp, grind =]
theorem algCoordPartitionWeight_none {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    algCoordPartitionWeight hq σ ξ πtilde Θ gDens c none = 0 := (rfl)

@[simp, grind =]
theorem algCoordPartitionWeight_some {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    algCoordPartitionWeight hq σ ξ πtilde Θ gDens c (some θ) =
      πtilde θ / (coareaJacobian ξ.eval θ * coordPartitionDensity hq σ ξ Θ gDens c θ) := (rfl)

/-- Algorithm 3 Monte Carlo coordinate-partition estimator `\frac{1}{N} \sum_{i=1}^N w_i`. -/
def algCoordPartitionEst {d q N : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → Option (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, algCoordPartitionWeight hq σ ξ πtilde Θ gDens c (U i)

theorem algCoordPartitionEst_def {d q N : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → Option (EuclideanSpace ℝ (Fin d))) :
    algCoordPartitionEst hq σ ξ πtilde Θ gDens c U =
      (N : ℝ)⁻¹ * ∑ i : Fin N, algCoordPartitionWeight hq σ ξ πtilde Θ gDens c (U i) := (rfl)

@[simp, grind =]
theorem algCoordPartitionEst_apply {d q N : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → Option (EuclideanSpace ℝ (Fin d))) :
    algCoordPartitionEst hq σ ξ πtilde Θ gDens c U =
      (N : ℝ)⁻¹ * ∑ i : Fin N, algCoordPartitionWeight hq σ ξ πtilde Θ gDens c (U i) := (rfl)

/-- Algebraic cancellation of `J_{F_c}` and `J_\xi` in Algorithm 3's importance weight. -/
theorem algCoordPartitionWeight_simplified {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    {c : EuclideanSpace ℝ (Fin q)} {θ : EuclideanSpace ℝ (Fin d)}
    (hmem : θ ∈ identifiableLevelSet ξ Θ c) (hreg : θ ∈ ξ.regularDomain)
    (hdet : (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0)
    (hg : gDens c ((partitionEquiv hq σ).symm θ).1 ≠ 0)
    (hK : rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 ≠ 0) :
    algCoordPartitionWeight hq σ ξ πtilde Θ gDens c (some θ) =
      (πtilde θ * (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ) *
          (∏ j : Fin q, |evalPoly (ξ.den j) θ|)) /
        (gDens c ((partitionEquiv hq σ).symm θ).1 *
          |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det|) := by
  have hJF_pos : 0 < coareaJacobian (levelSetPoly ξ c) θ :=
    coareaJacobian_pos_of_det_depJacMatrix_ne_zero hq σ hdet
  have hQ_ne0 : (∏ j : Fin q, |evalPoly (ξ.den j) θ|) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_ne_zero.mpr (hreg j)
  have hJξ_ne0 : coareaJacobian ξ.eval θ ≠ 0 := fun h0 ↦ by
    have h := coareaJacobian_levelSetPoly_eq ξ hmem hreg
    rw [h0, mul_zero] at h; exact hJF_pos.ne' h
  rw [algCoordPartitionWeight_some, coordPartitionDensity_apply,
    coareaJacobian_levelSetPoly_eq ξ hmem hreg]
  have hK_real : (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hK
  have hdet_abs : |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| ≠ 0 := abs_ne_zero.mpr hdet
  field_simp [hJξ_ne0, hQ_ne0, hdet_abs, hg, hK_real]

private theorem aemeasurable_coordPartitionDensity {d q : ℕ} {hq : q ≤ d}
    {σ : Equiv.Perm (Fin d)} {ξ : RationalCombinationMap d q} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ}
    {c : EuclideanSpace ℝ (Fin q)} (A : RegularGraphAtlas hq σ ξ Θ c)
    (hg_meas : Measurable (gDens c)) (hg_nn : ∀ x, 0 ≤ gDens c x)
    (hM_null : μHE[d - q] (identifiableLevelSet ξ Θ c \ regularPartitionLocus hq σ ξ Θ c) = 0)
    (hF_fin : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
        partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) :
    AEMeasurable (coordPartitionDensity hq σ ξ Θ gDens c)
      ((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)) := by
  let ν := (μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)
  let N₀ : Set (EuclideanSpace ℝ (Fin (d - q))) :=
    {x | (¬ (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite ∨
        ¬ ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
          partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c) ∧
      0 < gDens c x}
  have hN₀ : volume N₀ = 0 := by
    have hcomb :=
      (withDensity_apply_eq_zero hg_meas.ennreal_ofReal).mp (ae_iff.mp (hF_fin.and hF_reg))
    convert hcomb using 2
    ext x
    simp only [N₀, mem_ofPred_eq, mem_inter_iff, ne_eq, ENNReal.ofReal_eq_zero, not_le, not_and_or]
    exact and_comm
  obtain ⟨N₁, hN₀_sub, hN₁_meas, hN₁_vol⟩ := exists_measurable_superset_of_null hN₀
  have hR_null : μHE[d - q] (regularPartitionLocus hq σ ξ Θ c ∩
      {θ | ((partitionEquiv hq σ).symm θ).1 ∈ N₁}) = 0 := by
    have hsub : regularPartitionLocus hq σ ξ Θ c ∩ {θ | ((partitionEquiv hq σ).symm θ).1 ∈ N₁} ⊆
        ⋃ n : ℕ, (fun x ↦ partitionEquiv hq σ (x, A.ψ n x)) '' (atlasSlice A n ∩ N₁) := by
      intro θ ⟨hθR, hθN⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (A.hD_cover hθR)
      obtain ⟨x, hx_slice, rfl⟩ := (atlasSlice_image A n).symm.subset ⟨hn, hθR⟩
      exact mem_iUnion.mpr ⟨n, x, ⟨hx_slice, by simpa using hθN⟩, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have harea := lintegral_localGraph_eq hq σ ξ c
      (fun x hx ↦
        ((A.hψ_smooth n).contDiffAt ((A.hU_open n).mem_nhds hx)).differentiableAt (by simp))
      (A.hψ_fd n) (A.hψ_inv n) ((measurableSet_atlasSlice A n).inter hN₁_meas)
      (fun _ hx ↦ hx.1.1) (fun _ ↦ 1)
    rw [setLIntegral_one] at harea
    rw [harea]
    exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hN₁_vol)
  have h_ae_notN : ∀ᵐ θ ∂ν, ((partitionEquiv hq σ).symm θ).1 ∉ N₁ := by
    change ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)), _
    rw [restrict_identifiableLevelSet_eq_regularPartitionLocus hM_null,
      ae_restrict_iff' (measurableSet_regularPartitionLocus hq σ ξ Θ c)]
    have hnot : ∀ᵐ θ ∂μHE[d - q], ¬ (θ ∈ regularPartitionLocus hq σ ξ Θ c ∧
        ((partitionEquiv hq σ).symm θ).1 ∈ N₁) := by
      rw [ae_iff]
      convert hR_null using 2
      ext θ; simp only [mem_ofPred_eq, mem_inter_iff, not_not]
    exact hnot.mono fun θ hθ hR hN ↦ hθ ⟨hR, hN⟩
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    (gDens c ((partitionEquiv hq σ).symm θ).1 /
        (atlasCount A ((partitionEquiv hq σ).symm θ).1).toReal) *
      |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| / coareaJacobian (levelSetPoly ξ c) θ
  have hx_cont : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ ((partitionEquiv hq σ).symm θ).1 :=
    continuous_fst.comp (partitionEquiv hq σ).symm.continuous
  have hdep_cont : Continuous fun θ ↦ depJacMatrix hq σ (levelSetPoly ξ c) θ :=
    continuous_matrix fun j k ↦ ((EuclideanSpace.proj j (𝕜 := ℝ)).continuous.comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace.single (partitionIndexEquiv hq σ (Sum.inr k)) 1)).continuous).comp
        ((contDiff_levelSetPoly ξ c).continuous_fderiv (by simp)))).congr fun θ ↦ (by simp)
  have hco_cont : Continuous fun θ ↦ coareaJacobian (levelSetPoly ξ c) θ :=
    ContinuousLinearMap.continuous_normDet.comp
      (ContinuousLinearMap.adjoint.continuous.comp
        ((contDiff_levelSetPoly ξ c).continuous_fderiv (by simp)))
  have hf₀_meas : Measurable f₀ :=
    (((hg_meas.comp hx_cont.measurable).div
        ((measurable_atlasCount A).ennreal_toReal.comp hx_cont.measurable)).mul
      hdep_cont.matrix_det.abs.measurable).div hco_cont.measurable
  refine hf₀_meas.aemeasurable.congr ?_
  filter_upwards [h_ae_notN] with θ hnotN
  let x := ((partitionEquiv hq σ).symm θ).1
  by_cases hg0 : gDens c x = 0
  · dsimp only [f₀]
    rw [coordPartitionDensity_apply, show ((partitionEquiv hq σ).symm θ).1 = x from rfl, hg0]
    simp
  · have hg_pos : 0 < gDens c x := lt_of_le_of_ne (hg_nn x) (Ne.symm hg0)
    have hnot0 : x ∉ N₀ := fun hmem ↦ hnotN (hN₀_sub hmem)
    have hcond : (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite ∧
        ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
          partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c := by
      by_contra hbad
      rw [not_and_or] at hbad
      exact hnot0 ⟨hbad, hg_pos⟩
    have hcard := rootCount_eq_atlasCount A hcond.1 hcond.2
    have hreal_card : (atlasCount A x).toReal =
        (rootCount hq σ (levelSetPoly ξ c) Θ x : ℝ) := by
      rw [← hcard, ENNReal.toReal_natCast]
    simp only [f₀, coordPartitionDensity_apply, x, hreal_card]

/-- Unbiasedness of the two-stage Algorithm 3 estimator:
even when empty fibers (`K_i = 0`) emit `w_i = 0`, `\mathbb{E}[\widehat{\tilde{\pi}}_{\mathcal{C}}]
= \tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})`. -/
theorem algCoordPartitionEst_unbiased {d q N : ℕ} [NeZero N] (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (gDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (d - q)) → ℝ)
    (c : EuclideanSpace ℝ (Fin q))
    (hg_meas : Measurable (gDens c)) (hg_nn : ∀ x, 0 ≤ gDens c x)
    (hg_int : ∫⁻ x, ENNReal.ofReal (gDens c x) = 1)
    (hM_null : μHE[d - q] (identifiableLevelSet ξ Θ c \ regularPartitionLocus hq σ ξ Θ c) = 0)
    (hF_fin : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      (rootFiber hq σ (levelSetPoly ξ c) Θ x).Finite)
    (hF_reg : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)),
      ∀ y ∈ rootFiber hq σ (levelSetPoly ξ c) Θ x,
        partitionEquiv hq σ (x, y) ∈ regularPartitionLocus hq σ ξ Θ c)
    (hq_pos : ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)),
      πtilde θ ≠ 0 → coordPartitionDensity hq σ ξ Θ gDens c θ ≠ 0)
    (hint : IntegrableOn (fun θ ↦ πtilde θ / coareaJacobian ξ.eval θ)
      (identifiableLevelSet ξ Θ c) μHE[d - q]) :
    ∫ U : Fin N → Option (EuclideanSpace ℝ (Fin d)),
        algCoordPartitionEst hq σ ξ πtilde Θ gDens c U
        ∂(Measure.pi fun _ : Fin N ↦ coordPartitionOptionMeasure hq σ ξ Θ gDens c) =
      unnormalizedMarginal ξ πtilde Θ c := by
  obtain ⟨A⟩ := nonempty_regularGraphAtlas hq σ ξ Θ c
  let μI := volume.withDensity fun x ↦ ENNReal.ofReal (gDens c x)
  let μsub := coordPartitionMeasure hq σ ξ Θ gDens c
  let μopt := coordPartitionOptionMeasure hq σ ξ Θ gDens c
  have : IsProbabilityMeasure μopt :=
    isProbabilityMeasure_coordPartitionOptionMeasure hq σ ξ Θ gDens c hg_int hF_fin hF_reg
  obtain ⟨hker_ae, hker_aem⟩ := aemeasurable_coordPartitionFiberKernel A hF_fin hF_reg
  have hopt_aem := aemeasurable_coordPartitionOptionKernel A hF_fin hF_reg
  have hμopt_split : μopt = μsub.map some + (μopt {none}) • Measure.dirac none := by
    ext t ht
    rw [add_apply, Measure.map_apply Option.measurable_some ht, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ ht]
    have hopt_s : μopt t = ∫⁻ x, coordPartitionOptionKernel hq σ ξ Θ c x t ∂μI :=
      Measure.bind_apply ht hopt_aem
    have hopt_none : μopt {none} = ∫⁻ x, coordPartitionOptionKernel hq σ ξ Θ c x {none} ∂μI :=
      Measure.bind_apply Option.measurableSet_none hopt_aem
    have hsub_s : μsub (some ⁻¹' t) =
        ∫⁻ x, coordPartitionFiberKernel hq σ ξ Θ c x (some ⁻¹' t) ∂μI :=
      Measure.bind_apply (Option.measurable_some ht) hker_aem
    rw [hopt_s, hopt_none, hsub_s]
    have hsplit : (fun x ↦ coordPartitionOptionKernel hq σ ξ Θ c x t) = fun x ↦
        coordPartitionFiberKernel hq σ ξ Θ c x (some ⁻¹' t) +
          coordPartitionOptionKernel hq σ ξ Θ c x {none} * t.indicator 1 none := by
      ext x; rw [coordPartitionOptionKernel_def]
      split_ifs with hK
      · rw [Measure.map_apply Option.measurable_some ht,
          Measure.map_apply Option.measurable_some Option.measurableSet_none]
        have hpre : some ⁻¹' ({none} : Set (Option (EuclideanSpace ℝ (Fin d)))) = ∅ := by
          ext; simp
        simp [coordPartitionFiberKernel_def, hK, hpre]
      · simp [coordPartitionFiberKernel_def, hK, Measure.dirac_apply' _ ht]
    rw [hsplit]
    have hm1 : AEMeasurable (fun x ↦ coordPartitionFiberKernel hq σ ξ Θ c x (some ⁻¹' t)) μI :=
      (Measure.measurable_coe (Option.measurable_some ht)).comp_aemeasurable hker_aem
    have hnone_nt : t.indicator (1 : Option (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) none ≠ ⊤ := by
      by_cases h : none ∈ t <;> simp [h]
    rw [lintegral_add_left' hm1, lintegral_mul_const' _ _ hnone_nt]
  let ν := (μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)
  let q_c := coordPartitionDensity hq σ ξ Θ gDens c
  let w := algCoordPartitionWeight hq σ ξ πtilde Θ gDens c
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ w (some θ)
  have hq_aem : AEMeasurable q_c ν :=
    aemeasurable_coordPartitionDensity A hg_meas hg_nn hM_null hF_fin hF_reg
  have hq_nn : 0 ≤ᵐ[ν] q_c := ae_of_all _ fun θ ↦ coordPartitionDensity_nonneg hq σ ξ Θ hg_nn θ
  have hprod_ae :
      (fun θ ↦ q_c θ • g θ) =ᵐ[ν] fun θ ↦ πtilde θ / coareaJacobian ξ.eval θ := by
    filter_upwards [hq_pos] with θ hθ
    by_cases hπ : πtilde θ = 0
    · simp [g, w, hπ]
    · simp only [g, w, algCoordPartitionWeight_some, smul_eq_mul]
      rw [mul_div_assoc', mul_comm (q_c θ) _, mul_div_mul_right _ _ (hθ hπ)]
  have hμsub_eq : μsub = ν.withDensity fun θ ↦ ENNReal.ofReal (q_c θ) :=
    (coordPartitionMeasure_eq_withDensity hq σ ξ Θ gDens c hg_meas hg_nn hM_null
      hF_fin hF_reg).trans (levelSetProposalMeasure_def _ _ _ _)
  have hg_int_sub : Integrable g μsub := by
    rw [hμsub_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hq_aem hq_nn]
    exact hint.congr_fun_ae hprod_ae.symm
  have hg_int_eq : ∫ θ, g θ ∂μsub = unnormalizedMarginal ξ πtilde Θ c := by
    rw [hμsub_eq, TauCeti.Probability.integral_withDensity_ofReal hq_aem hq_nn,
      integral_congr_ae hprod_ae, unnormalizedMarginal_apply]
  obtain ⟨g', hg'_sm, hg'_ae⟩ := hg_int_sub.aestronglyMeasurable
  let w' : Option (EuclideanSpace ℝ (Fin d)) → ℝ := fun z ↦ z.elim 0 g'
  have hw'_meas : Measurable w' := by
    classical
    intro s hs
    have hpre : w' ⁻¹' s = (some '' (g' ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then {none} else ∅) := by
      ext z; cases z <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp [w', h0]
    rw [hpre]
    refine (Option.measurableEmbedding_some.measurableSet_image.mpr
      (hs.preimage hg'_sm.measurable)).union ?_
    split_ifs <;> simp [Option.measurableSet_none]
  have hnull_sub : μsub {θ | g θ ≠ g' θ} = 0 := ae_iff.mp hg'_ae
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null hnull_sub
  have hw_ae_map : w =ᵐ[μsub.map some] w' := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := some '' S) (fun z hz ↦ ?_) ?_
    · cases z with
      | none => exact absurd rfl hz
      | some θ => exact ⟨θ, hS_sub hz, rfl⟩
    · rw [Measure.map_apply Option.measurable_some
          (Option.measurableEmbedding_some.measurableSet_image.mpr hS_meas),
        Set.preimage_image_eq _ (Option.some_injective (α := EuclideanSpace ℝ (Fin d)))]
      exact hS_null
  have hw_aem_map : AEStronglyMeasurable w (μsub.map some) :=
    hw'_meas.aestronglyMeasurable.congr hw_ae_map.symm
  have hw_int_map : Integrable w (μsub.map some) :=
    (integrable_map_measure hw_aem_map Option.measurable_some.aemeasurable).mpr hg_int_sub
  have hw_eq_map : ∫ z, w z ∂(μsub.map some) = unnormalizedMarginal ξ πtilde Θ c := by
    rw [integral_map Option.measurable_some.aemeasurable hw_aem_map]
    exact hg_int_eq
  have hw_ae_dirac : w =ᵐ[Measure.dirac none] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {z | ¬ w z = 0} ⊆ ({none} : Set _)ᶜ := fun z hz hnone ↦ by
      rw [mem_singleton_iff.mp hnone] at hz
      exact hz (algCoordPartitionWeight_none hq σ ξ πtilde Θ gDens c)
    exact measure_mono_null hsub
      (by rw [Measure.dirac_apply' _ Option.measurableSet_none.compl]; simp)
  have hw_int_dirac : Integrable w ((μopt {none}) • Measure.dirac none) :=
    ((integrable_zero _ _ _).congr hw_ae_dirac.symm).smul_measure (measure_ne_top μopt {none})
  have hw_eq_dirac : ∫ z, w z ∂((μopt {none}) • Measure.dirac none) = 0 := by
    rw [integral_smul_measure, integral_congr_ae hw_ae_dirac, integral_zero, smul_zero]
  have hw_int_opt : Integrable w μopt := by
    rw [hμopt_split]; exact hw_int_map.add_measure hw_int_dirac
  have hw_eq_opt : ∫ z, w z ∂μopt = unnormalizedMarginal ξ πtilde Θ c := by
    rw [hμopt_split, integral_add_measure hw_int_map hw_int_dirac, hw_eq_map, hw_eq_dirac,
      add_zero]
  have hmp_int : ∀ i : Fin N, Integrable (fun U : Fin N → Option (EuclideanSpace ℝ (Fin d)) ↦
      w (U i)) (Measure.pi fun _ : Fin N ↦ μopt) := fun i ↦
    ((measurePreserving_eval (fun _ : Fin N ↦ μopt) i).integrable_comp
      hw_int_opt.aestronglyMeasurable).mpr hw_int_opt
  have hmp_eq : ∀ i : Fin N,
      ∫ U : Fin N → Option (EuclideanSpace ℝ (Fin d)), w (U i)
          ∂(Measure.pi fun _ : Fin N ↦ μopt) =
        ∫ z, w z ∂μopt := fun i ↦ by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N ↦ μopt) i).map_eq]
    refine (integral_map (measurable_pi_apply i).aemeasurable ?_).symm
    rw [(measurePreserving_eval (fun _ : Fin N ↦ μopt) i).map_eq]
    exact hw_int_opt.aestronglyMeasurable
  simp_rw [algCoordPartitionEst_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hmp_int i]
  simp_rw [hmp_eq, hw_eq_opt]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

end CoordinatePartitionSampling

end Papers.arxiv_2607_13243
