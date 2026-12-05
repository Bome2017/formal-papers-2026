module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2608_10612.Defs
public import TauCeti.MeasureTheory.Function.Coarea.Integral

import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Constrained Coarea Measure and Combinatorial Splitting

Formalization of Section 3.1 (constraint-manifold coarea disintegration) and Section 5.1
(multinomial cell-assignment combinatorics and `c_{Nl} → 1`) of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`).

## Main declarations

* `Papers.«arxiv-2608.10612».fderiv_cellConstraintEucMap_mass_zero_of_notMem_frontier`,
  `Papers.«arxiv-2608.10612».not_surjective_fderiv_cellConstraintEucMap_of_notMem_frontier`,
  `Papers.«arxiv-2608.10612».normDet_adjoint_fderiv_cellConstraintEucMap_eq_zero`: degeneracy of
  the full `5 ν`-component derivative off cell frontiers.
* `Papers.«arxiv-2608.10612».pieceTargetRho`, `Papers.«arxiv-2608.10612».pieceTargetUbar`,
  `Papers.«arxiv-2608.10612».pieceTargetEnergy`,
  `Papers.«arxiv-2608.10612».constrainedPieceMeasure_restrict_eq_fiber`,
  `Papers.«arxiv-2608.10612».constrainedPieceMeasure_integral_eq_coarea`: `4 ν`-codimensional
  coarea disintegration of Lebesgue measure over labeled cell boxes.
* `Papers.«arxiv-2608.10612».card_assignments_with_counts`,
  `Papers.«arxiv-2608.10612».card_restricted_assignments`,
  `Papers.«arxiv-2608.10612».cNlPrefactor`,
  `Papers.«arxiv-2608.10612».combinatorial_ratio_eq`,
  `Papers.«arxiv-2608.10612».combinatorialFactor_eq`,
  `Papers.«arxiv-2608.10612».combinatorialFactor_oneCell_eq`,
  `Papers.«arxiv-2608.10612».tendsto_cNlPrefactor`: multinomial cell-assignment formulas
  `(5.1)`–`(5.4)` and `c_{Nl} → 1` in `(5.21)`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - Section 3.1 (lines 811–860): `fderiv_cellConstraintEucMap_mass_zero_of_notMem_frontier`,
    `normDet_adjoint_fderiv_cellConstraintEucMap_eq_zero`,
    `constrainedPieceMeasure_restrict_eq_fiber`, `constrainedPieceMeasure_integral_eq_coarea`.
  - Section 5.1 `(5.1)`–`(5.4)` (lines 1049–1125) and Section 5.5 `(5.21)` (lines 1592–1608):
    `card_assignments_with_counts` through `tendsto_cNlPrefactor`.

## Formalization notes

* Section 3.1 (lines 836–840) states `5 ν_N` smooth constraints (`6N - 5ν_N` dimension), whereas
  `(3.1a)` fixes locally constant cell counts (`normDet = 0` off frontiers), yielding the
  `4 ν_N`-codimensional coarea measure on each labeled piece `M_{J_N}`.

See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Coarea Measure Geometry and Mass-Constraint Degeneracy -/

private lemma continuous_phaseEucToPhase3_fst {N : ℕ} (i : Fin N) :
    Continuous fun e : PhaseEuc N ↦ (phaseEucToPhase3 N e).1 i := by
  have heq : (fun e : PhaseEuc N ↦ (phaseEucToPhase3 N e).1 i) =
      fun e ↦ WithLp.toLp 2 (fun α : Fin 3 ↦ e (0, i, α)) := by
    ext e α; exact phaseEucToPhase3_fst_apply N e i α
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun α ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) (0, i, α))

/-- Away from the cell frontier, the discrete cell-mass coordinate of `cellConstraintEucMap` is
locally constant and therefore has zero Fréchet derivative. -/
theorem fderiv_cellConstraintEucMap_mass_zero_of_notMem_frontier
    {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3) {e : PhaseEuc N} (q : Fin ν)
    (hnot : ∀ i : Fin N, (phaseEucToPhase3 N e).1 i ∉ frontier (R q)) :
    fderiv ℝ (fun e' ↦ cellConstraintEucMap N ν mN K ε Φ R e' (q, 0)) e = 0 := by
  have hev_i (i : Fin N) : ∀ᶠ e' in 𝓝 e,
      ((phaseEucToPhase3 N e').1 i ∈ R q ↔ (phaseEucToPhase3 N e).1 i ∈ R q) := by
    have hc := (continuous_phaseEucToPhase3_fst i).continuousAt (x := e)
    by_cases hcl : (phaseEucToPhase3 N e).1 i ∈ closure (R q)
    · have hint : (phaseEucToPhase3 N e).1 i ∈ interior (R q) := by_contra fun h ↦ hnot i ⟨hcl, h⟩
      exact (hc.eventually (isOpen_interior.mem_nhds hint)).mono fun _ he' ↦
        ⟨fun _ ↦ interior_subset hint, fun _ ↦ interior_subset he'⟩
    · exact (hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)).mono fun _ he' ↦
        ⟨fun h ↦ absurd h fun hR ↦ he' (subset_closure hR),
          fun h ↦ absurd h fun hR ↦ hcl (subset_closure hR)⟩
  have hev : (fun e' ↦ cellConstraintEucMap N ν mN K ε Φ R e' (q, 0)) =ᶠ[𝓝 e]
      fun _ ↦ cellConstraintEucMap N ν mN K ε Φ R e (q, 0) := by
    filter_upwards [Filter.eventually_all.mpr hev_i] with e' he'
    simp only [cellConstraintEucMap_apply, cellConstraintMap_zero, cellMass_def]
    congr 3; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact he' i
  exact ((hasFDerivAt_const _ e).congr_of_eventuallyEq hev).fderiv

/-- When no particle lies on cell `q`'s frontier, the full `5 ν`-component derivative of
`cellConstraintEucMap` is not surjective. -/
theorem not_surjective_fderiv_cellConstraintEucMap_of_notMem_frontier
    {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3) {e : PhaseEuc N} (q : Fin ν)
    (hnot : ∀ i : Fin N, (phaseEucToPhase3 N e).1 i ∉ frontier (R q)) :
    ¬ Function.Surjective (fderiv ℝ (cellConstraintEucMap N ν mN K ε Φ R) e) := by
  let F := cellConstraintEucMap N ν mN K ε Φ R
  let proj : EuclideanSpace ℝ (Fin ν × Fin 5) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (q, (0 : Fin 5))).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ν × Fin 5 ↦ ℝ)).toContinuousLinearMap
  have hzero : proj.comp (fderiv ℝ F e) = 0 := by
    by_cases hdiff : DifferentiableAt ℝ F e
    · have hc : proj ∘ F = fun e' ↦ cellConstraintEucMap N ν mN K ε Φ R e' (q, 0) := rfl
      rw [← (proj.hasFDerivAt.comp e hdiff.hasFDerivAt).fderiv, hc]
      exact fderiv_cellConstraintEucMap_mass_zero_of_notMem_frontier mN K ε Φ R q hnot
    · rw [fderiv_zero_of_not_differentiableAt hdiff, ContinuousLinearMap.comp_zero]
  intro hsurj
  classical
  let w : EuclideanSpace ℝ (Fin ν × Fin 5) := WithLp.toLp 2 (Pi.single (q, (0 : Fin 5)) 1)
  obtain ⟨v, hv⟩ := hsurj w
  have h1 : proj (fderiv ℝ F e v) = 0 := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hzero v
  have h2 : proj w = 1 := by simp [proj, w]
  rw [hv, h2] at h1; exact one_ne_zero h1

/-- Away from cell frontiers (for `ν > 0`), the coarea Jacobian
`(fderiv ℝ cellConstraintEucMap).adjoint.normDet` vanishes identically. -/
theorem normDet_adjoint_fderiv_cellConstraintEucMap_eq_zero
    {N ν : ℕ} (hν : 0 < ν) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3) {e : PhaseEuc N}
    (hnot : ∀ (i : Fin N) (q : Fin ν), (phaseEucToPhase3 N e).1 i ∉ frontier (R q)) :
    ((fderiv ℝ (cellConstraintEucMap N ν mN K ε Φ R) e).adjoint :
      EuclideanSpace ℝ (Fin ν × Fin 5) →ₗ[ℝ] PhaseEuc N).normDet = 0 := by
  have hns := not_surjective_fderiv_cellConstraintEucMap_of_notMem_frontier mN K ε Φ R ⟨0, hν⟩
    fun i ↦ hnot i ⟨0, hν⟩
  have hnpos : ¬ 0 < ((fderiv ℝ (cellConstraintEucMap N ν mN K ε Φ R) e).adjoint :
      EuclideanSpace ℝ (Fin ν × Fin 5) →ₗ[ℝ] PhaseEuc N).normDet := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.normDet_adjoint_pos_iff]
    exact fun h ↦ hns (by simpa using h)
  exact le_antisymm (not_lt.mp hnpos) (LinearMap.normDet_nonneg _)

/-- Piecewise-constant target mass density realizing the cell particle counts of `J` on
disjoint cells `R`. -/
def pieceTargetRho (N ν : ℕ) (mN : ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (x : Space3) : ℝ := by
  classical
  exact ∑ q : Fin ν, (R q).indicator
    (fun _ ↦ mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) / volume.real (R q)) x

/-- Piecewise-constant target mean velocity realizing a `4 ν`-component momentum-energy target `y`
for a fixed assignment `J` on disjoint cells `R`. -/
def pieceTargetUbar (N ν : ℕ) (mN : ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (y : EuclideanSpace ℝ (Fin ν × Fin 4)) (x : Space3) : Space3 := by
  classical
  exact WithLp.toLp 2 fun α : Fin 3 ↦ ∑ q : Fin ν, (R q).indicator (fun _ ↦
    y (q, α.castSucc) / (mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ))) x

/-- Piecewise-constant target specific total energy realizing a `4 ν`-component momentum-energy
target `y` for a fixed assignment `J` on disjoint cells `R`. -/
def pieceTargetEnergy (N ν : ℕ) (mN : ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (y : EuclideanSpace ℝ (Fin ν × Fin 4)) (x : Space3) : ℝ := by
  classical
  exact ∑ q : Fin ν, (R q).indicator (fun _ ↦
    y (q, 3) / (mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ))) x

theorem pieceTargetRho_def (N ν : ℕ) (mN : ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (x : Space3) :
    pieceTargetRho N ν mN R J x = by
      classical
      exact ∑ q : Fin ν, (R q).indicator
        (fun _ ↦ mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) /
          volume.real (R q)) x := rfl

theorem pieceTargetUbar_def (N ν : ℕ) (mN : ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (y : EuclideanSpace ℝ (Fin ν × Fin 4)) (x : Space3) :
    pieceTargetUbar N ν mN R J y x = by
      classical
      exact WithLp.toLp 2 fun α : Fin 3 ↦ ∑ q : Fin ν, (R q).indicator (fun _ ↦
        y (q, α.castSucc) / (mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ))) x :=
  rfl

theorem pieceTargetEnergy_def (N ν : ℕ) (mN : ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (y : EuclideanSpace ℝ (Fin ν × Fin 4)) (x : Space3) :
    pieceTargetEnergy N ν mN R J y x = by
      classical
      exact ∑ q : Fin ν, (R q).indicator (fun _ ↦
        y (q, 3) / (mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ))) x := rfl

private lemma indicator_sum_eq_const_on {ν : ℕ} {R : Fin ν → Set Space3}
    (hdisj : PairwiseDisjoint (univ : Set (Fin ν)) R) (c : Fin ν → ℝ)
    {q : Fin ν} {x : Space3} (hx : x ∈ R q) :
    (∑ q' : Fin ν, (R q').indicator (fun _ ↦ c q') x) = c q :=
  (Finset.sum_eq_single q (fun q' _ hqq' ↦ Set.indicator_of_notMem (fun hx' ↦
    (hdisj (Set.mem_univ q) (Set.mem_univ q') hqq'.symm).notMem_of_mem_left hx hx') _)
    (fun h ↦ absurd (Finset.mem_univ q) h)).trans (Set.indicator_of_mem hx _)

private lemma setIntegral_div_pieceTargetRho {N ν : ℕ} {mN : ℝ} {R : Fin ν → Set Space3}
    {J : Fin N → Fin ν} (hdisj : PairwiseDisjoint (univ : Set (Fin ν)) R)
    (hmeas : ∀ q, MeasurableSet (R q)) (hvol : ∀ q, volume.real (R q) ≠ 0)
    (hmc : ∀ q, mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) ≠ 0)
    (f : Fin ν → ℝ) (q : Fin ν) :
    ∫ x in R q, (∑ q' : Fin ν, (R q').indicator (fun _ ↦
      f q' / (mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q').card : ℝ))) x) *
      pieceTargetRho N ν mN R J x = f q := by
  have hc : Set.EqOn (fun x ↦ (∑ q' : Fin ν, (R q').indicator (fun _ ↦
      f q' / (mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q').card : ℝ))) x) *
      pieceTargetRho N ν mN R J x) (fun _ ↦ f q / volume.real (R q)) (R q) := fun x hx ↦ by
    dsimp only [pieceTargetRho]
    rw [indicator_sum_eq_const_on hdisj _ hx, indicator_sum_eq_const_on hdisj _ hx,
      div_mul_div_cancel₀ (hmc q)]
  rw [setIntegral_congr_fun (hmeas q) hc, setIntegral_const, smul_eq_mul,
    mul_div_cancel₀ _ (hvol q)]

private lemma pieceManifold_inter_box_eq_fiber
    {N ν : ℕ} {mN K ε : ℝ} {Φ : ℝ → ℝ} {R : Fin ν → Set Space3} {J : Fin N → Fin ν}
    (hdisj : PairwiseDisjoint (univ : Set (Fin ν)) R) (hmeas : ∀ q, MeasurableSet (R q))
    (hpos : ∀ q, 0 < volume (R q)) (hne : ∀ q, volume (R q) ≠ ⊤)
    (hmc : ∀ q, mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) ≠ 0)
    (y : EuclideanSpace ℝ (Fin ν × Fin 4)) {p : PhaseEuc N}
    (hp : ∀ i : Fin N, (phaseEucToPhase3 N p).1 i ∈ R (J i)) :
    p ∈ phaseEucToPhase3 N ⁻¹' pieceManifold N ν mN K ε Φ R J
        (pieceTargetRho N ν mN R J) (pieceTargetUbar N ν mN R J y)
        (pieceTargetEnergy N ν mN R J y) ↔
      pieceVelEnergyEucMap N ν mN K ε Φ J p = y := by
  classical
  have hvol (q : Fin ν) : volume.real (R q) ≠ 0 := (ENNReal.toReal_pos (hpos q).ne' (hne q)).ne'
  have hfilt (q : Fin ν) :
      Finset.univ.filter (fun i : Fin N ↦ (phaseEucToPhase3 N p).1 i ∈ R q) =
        Finset.univ.filter (fun i : Fin N ↦ J i = q) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ by_contra fun h ↦ (hdisj (Set.mem_univ q) (Set.mem_univ (J i))
      (Ne.symm h)).notMem_of_mem_left hi (hp i), fun hJ ↦ hJ ▸ hp i⟩
  have ht0 (q : Fin ν) : cellMacroTarget ν R (pieceTargetRho N ν mN R J)
      (pieceTargetUbar N ν mN R J y) (pieceTargetEnergy N ν mN R J y) q 0 =
      mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) := by
    have hc : Set.EqOn (pieceTargetRho N ν mN R J) (fun _ ↦
        mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) / volume.real (R q)) (R q) :=
      fun _ hx ↦ indicator_sum_eq_const_on hdisj _ hx
    rw [cellMacroTarget_zero, setIntegral_congr_fun (hmeas q) hc, setIntegral_const, smul_eq_mul,
      mul_div_cancel₀ _ (hvol q)]
  have htm (q : Fin ν) (α : Fin 3) :
      ∫ x in R q, (pieceTargetUbar N ν mN R J y x α) * (pieceTargetRho N ν mN R J x) =
        y (q, α.castSucc) :=
    setIntegral_div_pieceTargetRho hdisj hmeas hvol hmc (fun q' ↦ y (q', α.castSucc)) q
  have hte (q : Fin ν) : cellMacroTarget ν R (pieceTargetRho N ν mN R J)
      (pieceTargetUbar N ν mN R J y) (pieceTargetEnergy N ν mN R J y) q 4 = y (q, 3) :=
    setIntegral_div_pieceTargetRho hdisj hmeas hvol hmc (fun q' ↦ y (q', 3)) q
  rw [Set.mem_preimage, mem_pieceManifold_iff, mem_constraintManifold_iff, and_iff_right hp]
  constructor
  · intro hcon; ext ⟨q, k⟩; rw [pieceVelEnergyEucMap_apply, pieceVelEnergyMap_def]
    have hq := congrFun hcon q
    fin_cases k
    · simpa [cellConstraintMap_one, cellMomentum_def, hfilt q, cellMacroTarget_one, htm q 0]
        using congrFun hq 1
    · simpa [cellConstraintMap_two, cellMomentum_def, hfilt q, cellMacroTarget_two, htm q 1]
        using congrFun hq 2
    · simpa [cellConstraintMap_three, cellMomentum_def, hfilt q, cellMacroTarget_three, htm q 2]
        using congrFun hq 3
    · simpa [cellConstraintMap_four, cellEnergy_def, hfilt q, hte q] using congrFun hq 4
  · intro hy; ext q k
    have hpy (k' : Fin 4) : y (q, k') =
        pieceVelEnergyMap N ν mN K ε Φ J (phaseEucToPhase3 N p) q k' := by
      rw [← pieceVelEnergyEucMap_apply N ν mN K ε Φ J p q k', hy]
    fin_cases k <;> simp [cellConstraintMap_zero, cellConstraintMap_one, cellConstraintMap_two,
      cellConstraintMap_three, cellConstraintMap_four, cellMass_def, cellMomentum_def,
      cellEnergy_def, hfilt q, ht0 q, htm q 0, htm q 1, htm q 2, hte q, hpy, pieceVelEnergyMap_def]

/-- On a measurable subset `s` of the labeled cell-assignment box, restricting
`constrainedPieceMeasure` with realized macro targets equals the inverse coarea-Jacobian density
over the `6N - 4ν`-dimensional Hausdorff measure on the fiber of `pieceVelEnergyEucMap`. -/
theorem constrainedPieceMeasure_restrict_eq_fiber
    {N ν : ℕ} {mN K ε : ℝ} {Φ : ℝ → ℝ} {R : Fin ν → Set Space3} {J : Fin N → Fin ν}
    (hdisj : PairwiseDisjoint (univ : Set (Fin ν)) R) (hmeas : ∀ q, MeasurableSet (R q))
    (hpos : ∀ q, 0 < volume (R q)) (hne : ∀ q, volume (R q) ≠ ⊤)
    (hmc : ∀ q, mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) ≠ 0)
    {s : Set (PhaseEuc N)} (hs : MeasurableSet s)
    (hs_box : s ⊆ {p | ∀ i : Fin N, (phaseEucToPhase3 N p).1 i ∈ R (J i)})
    (y : EuclideanSpace ℝ (Fin ν × Fin 4)) :
    (constrainedPieceMeasure N ν mN K ε Φ R J (pieceTargetRho N ν mN R J)
        (pieceTargetUbar N ν mN R J y) (pieceTargetEnergy N ν mN R J y)).restrict s =
      ((μHE[6 * N - 4 * ν]).restrict
          (s ∩ pieceVelEnergyEucMap N ν mN K ε Φ J ⁻¹' {y})).withDensity
        fun p ↦ ENNReal.ofReal
          (((fderiv ℝ (pieceVelEnergyEucMap N ν mN K ε Φ J) p).adjoint :
            EuclideanSpace ℝ (Fin ν × Fin 4) →ₗ[ℝ] PhaseEuc N).normDet)⁻¹ := by
  rw [constrainedPieceMeasure_def]; dsimp only
  rw [restrict_withDensity hs, Measure.restrict_restrict hs]
  have hinter : s ∩ phaseEucToPhase3 N ⁻¹' pieceManifold N ν mN K ε Φ R J
      (pieceTargetRho N ν mN R J) (pieceTargetUbar N ν mN R J y)
      (pieceTargetEnergy N ν mN R J y) = s ∩ pieceVelEnergyEucMap N ν mN K ε Φ J ⁻¹' {y} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨hps, hpm⟩ ↦ ⟨hps,
      (pieceManifold_inter_box_eq_fiber hdisj hmeas hpos hne hmc y (hs_box hps)).mp hpm⟩,
      fun ⟨hps, hpy⟩ ↦ ⟨hps,
      (pieceManifold_inter_box_eq_fiber hdisj hmeas hpos hne hmc y (hs_box hps)).mpr hpy⟩⟩
  rw [hinter]

/-- Weighted coarea disintegration of Lebesgue measure into `constrainedPieceMeasure` over all
`4 ν` momentum-energy target vectors on any regular measurable subset of a labeled cell box. -/
theorem constrainedPieceMeasure_integral_eq_coarea
    {N ν : ℕ} {mN K ε : ℝ} {Φ : ℝ → ℝ} {R : Fin ν → Set Space3} {J : Fin N → Fin ν}
    (hdisj : PairwiseDisjoint (univ : Set (Fin ν)) R) (hmeas : ∀ q, MeasurableSet (R q))
    (hpos : ∀ q, 0 < volume (R q)) (hne : ∀ q, volume (R q) ≠ ⊤)
    {s : Set (PhaseEuc N)} (hs : MeasurableSet s)
    (hs_box : s ⊆ {p | ∀ i : Fin N, (phaseEucToPhase3 N p).1 i ∈ R (J i)})
    (hd : ∀ p ∈ s, DifferentiableAt ℝ (pieceVelEnergyEucMap N ν mN K ε Φ J) p)
    (hsurj : ∀ p ∈ s, Function.Surjective (fderiv ℝ (pieceVelEnergyEucMap N ν mN K ε Φ J) p))
    {g : PhaseEuc N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin ν × Fin 4),
      ∫⁻ p in s, g p ∂(constrainedPieceMeasure N ν mN K ε Φ R J
        (pieceTargetRho N ν mN R J) (pieceTargetUbar N ν mN R J y)
        (pieceTargetEnergy N ν mN R J y)) =
      ∫⁻ p in s, g p ∂volume := by
  by_cases hs_ne : s.Nonempty
  · classical
    obtain ⟨p₀, hp₀⟩ := hs_ne
    let F := pieceVelEnergyEucMap N ν mN K ε Φ J
    have hmc (q : Fin ν) : mN * ((Finset.univ.filter fun i : Fin N ↦ J i = q).card : ℝ) ≠ 0 := by
      intro hzero
      let proj : EuclideanSpace ℝ (Fin ν × Fin 4) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (q, (0 : Fin 4))).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ν × Fin 4 ↦ ℝ)).toContinuousLinearMap
      have hcomp : proj ∘ F = fun _ ↦ (0 : ℝ) := funext fun p ↦ by
        change pieceVelEnergyEucMap N ν mN K ε Φ J p (q, 0) = 0
        rw [pieceVelEnergyEucMap_apply, pieceVelEnergyMap_def]; dsimp only
        rcases mul_eq_zero.mp hzero with hm0 | hc0
        · rw [hm0, zero_mul]
        · have hn : (Finset.univ.filter fun i : Fin N ↦ J i = q).card = 0 := by exact_mod_cast hc0
          rw [Finset.card_eq_zero.mp hn, Finset.sum_empty, mul_zero]
      have hderiv : proj.comp (fderiv ℝ F p₀) = 0 := by
        rw [← (proj.hasFDerivAt.comp p₀ (hd p₀ hp₀).hasFDerivAt).fderiv, hcomp,
          (hasFDerivAt_const (0 : ℝ) p₀).fderiv]
      let w₀ : EuclideanSpace ℝ (Fin ν × Fin 4) := WithLp.toLp 2 (Pi.single (q, (0 : Fin 4)) 1)
      obtain ⟨v, hv⟩ := hsurj p₀ hp₀ w₀
      have h1 : proj (fderiv ℝ F p₀ v) = 0 := by
        simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hderiv v
      have h2 : proj w₀ = 1 := by simp [proj, w₀]
      rw [hv, h2] at h1; exact one_ne_zero h1
    let w : PhaseEuc N → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
      (((fderiv ℝ F p).adjoint : EuclideanSpace ℝ (Fin ν × Fin 4) →ₗ[ℝ] PhaseEuc N).normDet)⁻¹
    have hw : Measurable w := ENNReal.measurable_ofReal.comp (Measurable.inv
      (ContinuousLinearMap.continuous_normDet.measurable.comp
        (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ F))))
    have hdimE : Module.finrank ℝ (PhaseEuc N) = 6 * N := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]; ring
    have hdimF : Module.finrank ℝ (EuclideanSpace ℝ (Fin ν × Fin 4)) = 4 * ν := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have hcoarea :=
      MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
        hs.nullMeasurableSet hd hsurj (hw.mul hg)
    rw [hdimE, hdimF] at hcoarea
    have hlhs : ∫⁻ p in s, ENNReal.ofReal (fderiv ℝ F p).adjoint.normDet * (w * g) p =
        ∫⁻ p in s, g p := by
      refine setLIntegral_congr_fun hs fun p hp ↦ ?_
      have hpos_det : 0 < ((fderiv ℝ F p).adjoint :
          EuclideanSpace ℝ (Fin ν × Fin 4) →ₗ[ℝ] PhaseEuc N).normDet := by
        rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.normDet_adjoint_pos_iff]
        exact hsurj p hp
      simp only [Pi.mul_apply, w]; rw [← mul_assoc, ← ENNReal.ofReal_mul hpos_det.le,
        mul_inv_cancel₀ hpos_det.ne', ENNReal.ofReal_one, one_mul]
    rw [hlhs] at hcoarea; rw [hcoarea]
    refine lintegral_congr fun y ↦ ?_
    change ∫⁻ p, g p ∂((constrainedPieceMeasure N ν mN K ε Φ R J
      (pieceTargetRho N ν mN R J) (pieceTargetUbar N ν mN R J y)
      (pieceTargetEnergy N ν mN R J y)).restrict s) =
      ∫⁻ p in s ∩ F ⁻¹' {y}, (w * g) p ∂μHE[6 * N - 4 * ν]
    rw [constrainedPieceMeasure_restrict_eq_fiber hdisj hmeas hpos hne hmc hs hs_box y,
      lintegral_withDensity_eq_lintegral_mul _ hw hg]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs_ne]; simp

/-! ### 2. Combinatorial Splitting and Asymptotics of `c_{Nl}` -/

private lemma heq_subtype_compl {α κ : Type*} {A B : Finset α} (h : A = B)
    {P : ∀ X : Finset α, ({i : α // i ∉ X} → κ) → Prop}
    {f : {i : α // i ∉ A} → κ} {hf : P A f} {g : {i : α // i ∉ B} → κ} {hg : P B g}
    (hfg : ∀ x (hx : x ∉ A), f ⟨x, hx⟩ = g ⟨x, h ▸ hx⟩) :
    HEq (⟨f, hf⟩ : Subtype (P A)) (⟨g, hg⟩ : Subtype (P B)) := by
  subst h; exact heq_of_eq (Subtype.ext (funext fun x ↦ hfg x.1 x.2))

private lemma card_assign_type {κ : Type*} [DecidableEq κ] [Fintype κ]
    (t : Finset κ) (c : κ → ℕ) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α], (∑ q ∈ t, c q = Fintype.card α) →
      Fintype.card {J : α → κ // (∀ i, J i ∈ t) ∧
        ∀ q ∈ t, (Finset.univ.filter fun i : α ↦ J i = q).card = c q} = Nat.multinomial t c := by
  classical
  induction t using Finset.induction with
  | empty =>
    intro α _ _ hsum; simp only [Finset.sum_empty] at hsum
    have hem : IsEmpty α := Fintype.card_eq_zero_iff.mp hsum.symm
    rw [Nat.multinomial_empty, Fintype.card_eq_one_iff]
    exact ⟨⟨fun i ↦ hem.elim i, fun i ↦ hem.elim i, fun q hq ↦ absurd hq (Finset.notMem_empty q)⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ hem.elim i)⟩
  | insert a s ha ih =>
    intro α _ _ hsum; rw [Finset.sum_insert ha] at hsum
    let P (β : Type _) [Fintype β] (u : Finset κ) (J : β → κ) : Prop :=
      (∀ i, J i ∈ u) ∧ ∀ q ∈ u, (Finset.univ.filter fun i : β ↦ J i = q).card = c q
    let Q (X : Finset α) (g : {i : α // i ∉ X} → κ) : Prop := P {i : α // i ∉ X} s g
    let e : Subtype (P α (insert a s)) ≃
        Σ A : (Finset.univ : Finset α).powersetCard (c a), Subtype (Q A.1) :=
      { toFun := fun J ↦
          let A : Finset α := Finset.univ.filter fun i : α ↦ J.1 i = a
          let J' : {i : α // i ∉ A} → κ := fun i ↦ J.1 i.1
          have hJ's (i : {i : α // i ∉ A}) : J' i ∈ s := by
            rcases Finset.mem_insert.mp (J.2.1 i.1) with heq | hs'
            · have hm : i.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              exact absurd hm i.2
            · exact hs'
          have hJ'c (q : κ) (hqs : q ∈ s) :
              (Finset.univ.filter fun i : {i : α // i ∉ A} ↦ J' i = q).card = c q := by
            rw [← J.2.2 q (Finset.mem_insert_of_mem hqs)]
            refine Finset.card_bij (fun i _ ↦ i.1)
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
            have hiq : J.1 i = q := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i, fun hm ↦ ha ((Finset.mem_filter.mp hm).2 ▸ hiq ▸ hqs)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiq⟩, rfl⟩
          ⟨⟨A, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, J.2.2 a (Finset.mem_insert_self a s)⟩⟩, ⟨J', hJ's, hJ'c⟩⟩
        invFun := fun ⟨A, J'⟩ ↦
          let J : α → κ := fun i ↦ if hi : i ∈ A.1 then a else J'.1 ⟨i, hi⟩
          have hJmem (i : α) : J i ∈ insert a s := by
            dsimp only [J]; split_ifs
            exacts [Finset.mem_insert_self a s, Finset.mem_insert_of_mem (J'.2.1 _)]
          have hJc (q : κ) (hq : q ∈ insert a s) :
              (Finset.univ.filter fun i : α ↦ J i = q).card = c q := by
            rcases Finset.mem_insert.mp hq with rfl | hqs
            · rw [← (Finset.mem_powersetCard.mp A.2).2]
              refine Finset.card_bij (fun i _ ↦ i) (fun i hi ↦ by
                  have h := (Finset.mem_filter.mp hi).2; dsimp only [J] at h
                  split_ifs at h with hiA
                  · exact hiA
                  · exact absurd (h ▸ J'.2.1 _) ha)
                (fun _ _ _ _ h ↦ h)
                (fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [J, hi]⟩, rfl⟩)
            · have hqa : q ≠ a := fun heq ↦ ha (heq ▸ hqs)
              rw [← J'.2.2 q hqs]
              refine Finset.card_bij (fun i hi ↦ ⟨i, fun hiA ↦ by
                  have h := (Finset.mem_filter.mp hi).2; simp [J, hiA] at h; exact hqa h.symm⟩)
                (fun i hi ↦ by
                  have h := (Finset.mem_filter.mp hi).2; dsimp only [J] at h
                  split_ifs at h with hiA
                  · exact absurd h.symm hqa
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simp [J, i.2, (Finset.mem_filter.mp hi).2]⟩, Subtype.ext rfl⟩)
          ⟨J, hJmem, hJc⟩
        left_inv := fun ⟨J, _, _⟩ ↦ Subtype.ext (funext fun i ↦ by
          dsimp only; split_ifs with hi
          exacts [(Finset.mem_filter.mp hi).2.symm, rfl])
        right_inv := fun ⟨⟨A, hA⟩, ⟨J', hJ's, _⟩⟩ ↦ by
          have hAeq : (Finset.univ.filter fun i : α ↦
              (if hi : i ∈ A then a else J' ⟨i, hi⟩) = a) = A := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
            · intro hx; by_contra hxA; simp only [hxA, ↓reduceDIte] at hx; exact ha (hx ▸ hJ's _)
            · intro hxA; split_ifs; rfl
          exact Sigma.ext (Subtype.ext hAeq) (heq_subtype_compl (P := Q) hAeq fun x hx ↦ by
            dsimp only; split_ifs with hx'
            · exact absurd (hAeq.symm ▸ hx') hx
            · rfl) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hinner (A : (Finset.univ : Finset α).powersetCard (c a)) :
        Fintype.card (Subtype (Q A.1)) = Nat.multinomial s c := ih (by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset α)) (p := (· ∈ A.1))
      have hm : (Finset.univ.filter (· ∈ A.1)).card = c a := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact (Finset.mem_powersetCard.mp A.2).2
      rw [Finset.card_univ] at hadd; rw [Fintype.card_subtype]; omega)
    simp_rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, ← hsum, Nat.multinomial_insert ha c]

/-- The number of particle-to-cell assignments `J : Fin N → Fin ν` realizing prescribed cell
counts `c` summing to `N` is the multinomial coefficient `N! / ∏ q, (c q)!`. -/
theorem card_assignments_with_counts {N ν : ℕ} {c : Fin ν → ℕ} (hc : ∑ q : Fin ν, c q = N) :
    Fintype.card {J : Fin N → Fin ν //
      ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} =
      N ! / ∏ q : Fin ν, (c q)! := by
  classical
  let e : {J : Fin N → Fin ν //
      ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} ≃
      {J : Fin N → Fin ν // (∀ i, J i ∈ Finset.univ) ∧
        ∀ q ∈ Finset.univ, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} :=
    ⟨fun ⟨J, hJ⟩ ↦ ⟨J, fun _ ↦ Finset.mem_univ _, fun q _ ↦ hJ q⟩,
     fun ⟨J, _, hJ⟩ ↦ ⟨J, fun q ↦ hJ q (Finset.mem_univ q)⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e]
  simpa [Nat.multinomial, hc] using card_assign_type Finset.univ c (α := Fin N) (by simpa using hc)

private lemma sum_sub_lCount_eq {N ν l : ℕ} (hl : l ≤ N) (J₀ : Fin l → Fin ν)
    {c : Fin ν → ℕ} (hc : ∑ q : Fin ν, c q = N)
    (hlc : ∀ q : Fin ν, (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card ≤ c q) :
    ∑ q : Fin ν, (c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card) = N - l := by
  have hsum_l : ∑ q : Fin ν, (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card = l := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]; simp
  exact Nat.add_right_cancel (calc
    ∑ q, (c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card) + l
        = ∑ q, (c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card) +
            ∑ q, (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card := by rw [hsum_l]
    _ = ∑ q, ((c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card) +
            (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card) := Finset.sum_add_distrib.symm
    _ = ∑ q, c q := Finset.sum_congr rfl fun q _ ↦ Nat.sub_add_cancel (hlc q)
    _ = (N - l) + l := hc.trans (Nat.sub_add_cancel hl).symm)

/-- For a fixed prefix assignment `J₀ : Fin l → Fin ν` (`l ≤ N`) with fiber counts `l_q ≤ c_q`,
the number of extending assignments `J : Fin N → Fin ν` with total counts `c` is
`(N - l)! / ∏ q, (c q - l_q)!`. -/
theorem card_restricted_assignments {N ν l : ℕ} (hl : l ≤ N) (J₀ : Fin l → Fin ν)
    {c : Fin ν → ℕ} (hc : ∑ q : Fin ν, c q = N)
    (hlc : ∀ q : Fin ν, (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card ≤ c q) :
    Fintype.card {J : Fin N → Fin ν //
      (∀ i : Fin l, J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = J₀ i) ∧
      ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} =
      (N - l)! / ∏ q : Fin ν,
        (c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card)! := by
  classical
  let lCount : Fin ν → ℕ := fun q ↦ (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card
  let eSum : Fin l ⊕ Fin (N - l) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hl))
  have hsplit (J : Fin N → Fin ν) (q : Fin ν) :
      (Finset.univ.filter fun i : Fin N ↦ J i = q).card =
        (Finset.univ.filter fun i : Fin l ↦ J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = q).card +
        (Finset.univ.filter fun j : Fin (N - l) ↦ J ⟨l + j.1, by omega⟩ = q).card := by
    simp only [Finset.card_filter]; rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]; congr 1
  let e : {J : Fin N → Fin ν //
      (∀ i : Fin l, J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = J₀ i) ∧
      ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} ≃
      {J' : Fin (N - l) → Fin ν //
        ∀ q : Fin ν, (Finset.univ.filter fun j : Fin (N - l) ↦ J' j = q).card = c q - lCount q} :=
    { toFun := fun ⟨J, hJ₀, hJc⟩ ↦
        ⟨fun j ↦ J ⟨l + j.1, by omega⟩, fun q ↦ by
          have hs := hsplit J q
          have h0 : (Finset.univ.filter fun i : Fin l ↦
              J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = q).card = lCount q := by
            congr 1; ext i; simp [hJ₀ i]
          rw [hJc q, h0, add_comm] at hs; exact Nat.eq_sub_of_add_eq hs.symm⟩
      invFun := fun ⟨J', hJ'c⟩ ↦
        ⟨fun i ↦ if hi : i.1 < l then J₀ ⟨i.1, hi⟩ else J' ⟨i.1 - l, by omega⟩,
          fun i ↦ by simp [i.2], fun q ↦ by
            have hs := hsplit
              (fun i : Fin N ↦ if hi : i.1 < l then J₀ ⟨i.1, hi⟩ else J' ⟨i.1 - l, by omega⟩) q
            have h0 : (Finset.univ.filter fun i : Fin l ↦
                (if hi : (⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ : Fin N).1 < l
                  then J₀ ⟨i.1, hi⟩ else J' ⟨i.1 - l, by omega⟩) = q).card = lCount q := by
              congr 1; ext i; simp
            have h1 : (Finset.univ.filter fun j : Fin (N - l) ↦
                (if hi : (⟨l + j.1, by omega⟩ : Fin N).1 < l
                  then J₀ ⟨l + j.1, hi⟩ else J' ⟨(l + j.1) - l, by omega⟩) = q).card =
                  c q - lCount q := by rw [← hJ'c q]; congr 1; ext j; simp
            rw [hs, h0, h1, Nat.add_sub_cancel' (hlc q)]⟩
      left_inv := fun ⟨J, hJ₀, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp only; split_ifs with hi
        exacts [(hJ₀ ⟨i.1, hi⟩).symm, by congr 1; ext; simp; omega])
      right_inv := fun ⟨J', _⟩ ↦ Subtype.ext (funext fun j ↦ by
        dsimp only; split_ifs with h
        exacts [absurd h (by simp), by congr 1; ext; simp]) }
  rw [Fintype.card_congr e]
  exact card_assignments_with_counts (sum_sub_lCount_eq hl J₀ hc hlc)

/-- Combinatorial normalization prefactor `N! / (N^l (N - l)!)` appearing in the normalized
`l`-particle marginal density. -/
def cNlPrefactor (N l : ℕ) : ℝ := (N ! : ℝ) / ((N : ℝ) ^ l * ((N - l)! : ℝ))

theorem cNlPrefactor_def (N l : ℕ) :
    cNlPrefactor N l = (N ! : ℝ) / ((N : ℝ) ^ l * ((N - l)! : ℝ)) := rfl

/-- Ratio of restricted to total cell-assignment counts across all cells. -/
theorem combinatorial_ratio_eq {N ν l : ℕ} (hl : l ≤ N) (J₀ : Fin l → Fin ν)
    {c : Fin ν → ℕ} (hc : ∑ q : Fin ν, c q = N)
    (hlc : ∀ q : Fin ν, (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card ≤ c q) :
    ((Fintype.card {J : Fin N → Fin ν //
        (∀ i : Fin l, J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = J₀ i) ∧
        ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} : ℝ) /
      (Fintype.card {J : Fin N → Fin ν //
        ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} : ℝ)) =
      (((N - l)! : ℝ) / (N ! : ℝ)) * ∏ q : Fin ν, ((c q)! : ℝ) /
        ((c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card)! : ℝ) := by
  let lCount : Fin ν → ℕ := fun q ↦ (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card
  rw [card_restricted_assignments hl J₀ hc hlc, card_assignments_with_counts hc]
  have hdvd_tot : (∏ q : Fin ν, (c q)!) ∣ N ! :=
    hc ▸ Nat.prod_factorial_dvd_factorial_sum Finset.univ c
  have hdvd_rem : (∏ q : Fin ν, (c q - lCount q)!) ∣ (N - l)! :=
    sum_sub_lCount_eq hl J₀ hc hlc ▸
      Nat.prod_factorial_dvd_factorial_sum Finset.univ (fun q ↦ c q - lCount q)
  change (((N - l)! / ∏ q : Fin ν, (c q - lCount q)! : ℕ) : ℝ) /
      (((N ! / ∏ q : Fin ν, (c q)!) : ℕ) : ℝ) = _
  rw [Nat.cast_div hdvd_rem (by positivity), Nat.cast_div hdvd_tot (by positivity)]
  push_cast
  have hne1 : (∏ q : Fin ν, ((c q - lCount q)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (∏ q : Fin ν, ((c q)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN_ne : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib]; dsimp only [lCount] at hne1 ⊢
  field_simp [hne1, hne2, hN_ne]

/-- Multiplying the assignment-count ratio by `m_N^l N! / (N - l)!` with `m_N = ρ * r / N`
extracts `c_{Nl} * ρ^l * r^l` times the residual cell-factorial ratio. -/
theorem combinatorialFactor_eq {N ν l : ℕ} (hN : 0 < N) (hl : l ≤ N) (J₀ : Fin l → Fin ν)
    {c : Fin ν → ℕ} (hc : ∑ q : Fin ν, c q = N)
    (hlc : ∀ q : Fin ν, (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card ≤ c q)
    {mN ρ r : ℝ} (hmN : mN = ρ * r / (N : ℝ)) :
    (mN ^ l * (N ! : ℝ) / ((N - l)! : ℝ)) *
      ((Fintype.card {J : Fin N → Fin ν //
          (∀ i : Fin l, J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = J₀ i) ∧
          ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} : ℝ) /
        (Fintype.card {J : Fin N → Fin ν //
          ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} : ℝ)) =
      cNlPrefactor N l * ρ ^ l * r ^ l * ((((N - l)! : ℝ) / (N ! : ℝ)) *
        ∏ q : Fin ν, ((c q)! : ℝ) /
          ((c q - (Finset.univ.filter fun i : Fin l ↦ J₀ i = q).card)! : ℝ)) := by
  rw [combinatorial_ratio_eq hl J₀ hc hlc, cNlPrefactor_def, hmN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNlf : ((N - l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow, mul_pow]; field_simp [hN0, hNf, hNlf]

/-- In the single-cell specialization where all `N` particles occupy cell `q₀`, the normalized
combinatorial prefactor simplifies directly to `c_{Nl} * ρ^l * r^l`. -/
theorem combinatorialFactor_oneCell_eq {N ν l : ℕ} (hN : 0 < N) (hl : l ≤ N) (q₀ : Fin ν)
    {c : Fin ν → ℕ} (hcq : c q₀ = N) (hc0 : ∀ q ≠ q₀, c q = 0)
    {mN ρ r : ℝ} (hmN : mN = ρ * r / (N : ℝ)) :
    (mN ^ l * (N ! : ℝ) / ((N - l)! : ℝ)) *
      ((Fintype.card {J : Fin N → Fin ν //
          (∀ i : Fin l, J ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ = q₀) ∧
          ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} : ℝ) /
        (Fintype.card {J : Fin N → Fin ν //
          ∀ q : Fin ν, (Finset.univ.filter fun i : Fin N ↦ J i = q).card = c q} : ℝ)) =
      cNlPrefactor N l * ρ ^ l * r ^ l := by
  have hc : ∑ q : Fin ν, c q = N := by
    rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ hc0 q hne) (fun h ↦ absurd (Finset.mem_univ q₀) h),
      hcq]
  have hlc (q : Fin ν) : (Finset.univ.filter fun _ : Fin l ↦ q₀ = q).card ≤ c q := by
    by_cases hq : q = q₀
    · subst hq; simp [hcq, hl]
    · have hf : (Finset.univ.filter fun _ : Fin l ↦ q₀ = q) = ∅ := by ext; simp [Ne.symm hq]
      simp [hf]
  rw [combinatorialFactor_eq hN hl (fun _ ↦ q₀) hc hlc hmN]
  have hprod : ∏ q : Fin ν, ((c q)! : ℝ) /
      ((c q - (Finset.univ.filter fun _ : Fin l ↦ q₀ = q).card)! : ℝ) =
      (N ! : ℝ) / ((N - l)! : ℝ) := by
    rw [Finset.prod_eq_single q₀]
    · simp [hcq]
    · intro q _ hne
      have hf : (Finset.univ.filter fun _ : Fin l ↦ q₀ = q) = ∅ := by ext; simp [Ne.symm hne]
      simp [hf, hc0 q hne]
    · intro h; exact absurd (Finset.mem_univ q₀) h
  have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNlf : ((N - l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hprod]; field_simp [hNf, hNlf]

/-- For every fixed `l`, the combinatorial prefactor `c_{Nl}` converges to `1` as `N → ∞`. -/
theorem tendsto_cNlPrefactor (l : ℕ) : Tendsto (fun N ↦ cNlPrefactor N l) atTop (𝓝 1) := by
  induction l with
  | zero =>
    have hev : (fun N ↦ cNlPrefactor N 0) = fun _ ↦ (1 : ℝ) := funext fun N ↦ by
      rw [cNlPrefactor_def, pow_zero, one_mul, Nat.sub_zero,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rw [hev]; exact tendsto_const_nhds
  | succ l ih =>
    have hev : (fun N ↦ cNlPrefactor N (l + 1)) =ᶠ[atTop]
        fun N ↦ cNlPrefactor N l * (1 - (l : ℝ) / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop (l + 1)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub_eq : N - l = (N - (l + 1)) + 1 := by omega
      have hfac : ((N - l)! : ℝ) = ((N : ℝ) - (l : ℝ)) * ((N - (l + 1))! : ℝ) := by
        rw [hsub_eq, Nat.factorial_succ, Nat.cast_mul]; congr 1
        rw [← hsub_eq, Nat.cast_sub (by omega : l ≤ N)]
      have hfac_ne : ((N - (l + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsub_ne : (N : ℝ) - (l : ℝ) ≠ 0 := by
        have hlt : (l : ℝ) < N := by exact_mod_cast (by omega : l < N)
        linarith
      rw [cNlPrefactor_def, cNlPrefactor_def, pow_succ, hfac]; field_simp [hN0, hfac_ne, hsub_ne]
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa only [sub_zero, mul_one] using ih.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))

end Papers.arxiv_2608_10612
