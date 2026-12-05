module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09609.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.CAD.Partition
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Semialgebraic Graph, Parameter Partition, Gap Function, and Selections

Formalizes the sound static results from Sections 2–5 of Huang, Li, and Wang
(`arXiv:2606.09609`, `PDVI.tex`) under standard Lean axioms:

- Archimedean ball-constraint extension of bounded constraint sets, compactness from the
  Archimedean condition, and uniform norm bounds on compact feasible sets.
- Closedness and semialgebraicity of the VI solution graph `graphS`, parameter feasible set
  `paramFeasibleSet`, and individual fibers `solSet x` (generalizing Theorem 1 without unused
  assumptions).
- Parameter-space partition (`contRegion`, `intRegion`, `bdryRegion`) and finiteness of solution
  fibers outside `contRegion`.
- Interior solution vanishing (`evalF x u = 0` on `solSet x ∩ interior feasibleSet`).
- Gap function nonpositivity on `feasibleSet` and zero-gap characterization of VI solutions on
  compact `feasibleSet`.
- Local continuous semialgebraic selections away from a Lebesgue-null exceptional set and global
  Borel-measurable semialgebraic selections (Theorem 4, proved cleanly via `TauCeti.IsCAD` and
  o-minimal Skolem functions `exists_definableMap_skolem_orderedField` without relying on the
  refuted claims of Theorem 2).
- Zero-switching reduction (Remark 3): regular or minimal-switching solutions with switching degree
  `0` have continuous `u` and `x`, satisfy the VI everywhere on `[0, T]`, and solve the reduced ODE
  everywhere on `[0, T]`.

## Main declarations

- `Papers.«arxiv-2606.09609».PDVISystem.exists_archimedean_extension_of_bdd`
- `Papers.«arxiv-2606.09609».PDVISystem.isCompact_feasibleSet_of_archimedean`
- `Papers.«arxiv-2606.09609».PDVISystem.exists_norm_le_of_isCompact`
- `Papers.«arxiv-2606.09609».PDVISystem.isClosed_graphS`
- `Papers.«arxiv-2606.09609».PDVISystem.isSemialgebraic_graphS`
- `Papers.«arxiv-2606.09609».PDVISystem.isSemialgebraic_paramFeasibleSet`
- `Papers.«arxiv-2606.09609».PDVISystem.isSemialgebraic_solSet`
- `Papers.«arxiv-2606.09609».PDVISystem.finite_solSet_of_not_mem_contRegion`
- `Papers.«arxiv-2606.09609».PDVISystem.contRegion_disjoint_intRegion`
- `Papers.«arxiv-2606.09609».PDVISystem.contRegion_disjoint_bdryRegion`
- `Papers.«arxiv-2606.09609».PDVISystem.intRegion_disjoint_bdryRegion`
- `Papers.«arxiv-2606.09609».PDVISystem.paramFeasibleSet_eq_union_regions`
- `Papers.«arxiv-2606.09609».PDVISystem.evalF_eq_zero_of_mem_solSet_inter_interior`
- `Papers.«arxiv-2606.09609».PDVISystem.gapFunction_nonpos`
- `Papers.«arxiv-2606.09609».PDVISystem.gapFunction_eq_zero_iff`
- `Papers.«arxiv-2606.09609».PDVISystem.exists_local_semialgebraic_selection`
- `Papers.«arxiv-2606.09609».PDVISystem.exists_measurable_selection`
- `Papers.«arxiv-2606.09609».PDVISystem.IsRegularSol.continuousOn_of_switchingDegree_eq_zero`
- `PDVISystem.IsMinimalSwitchingSol.continuousOn_of_minimalSwitchingDegree_eq_zero`

## Source correspondence

- `PDVI.tex:179-183` (Remark 1): `exists_archimedean_extension_of_bdd`,
  `isCompact_feasibleSet_of_archimedean`.
- `PDVI.tex:540-542` (Remark 2): `exists_norm_le_of_isCompact`.
- `PDVI.tex:552-558` (Remark 3): `IsRegularSol.continuousOn_of_switchingDegree_eq_zero`,
  `IsMinimalSwitchingSol.continuousOn_of_minimalSwitchingDegree_eq_zero`.
- `PDVI.tex:242-255` (`\label{thm:eq-semi-graph}`): `isSemialgebraic_graphS`,
  `isSemialgebraic_paramFeasibleSet`, `isSemialgebraic_solSet`.
- `PDVI.tex:307-337` (`\label{thm:selection}`): `exists_local_semialgebraic_selection`,
  `exists_measurable_selection`.
- `PDVI.tex:342-365` (`\label{def:parameter_partition}`): `finite_solSet_of_not_mem_contRegion`,
  `contRegion_disjoint_intRegion`, `contRegion_disjoint_bdryRegion`,
  `intRegion_disjoint_bdryRegion`, `paramFeasibleSet_eq_union_regions`.
- `PDVI.tex:374-375, 414-424` (`\label{thm:structural_properties_general}`, sound interior zero
  claim): `evalF_eq_zero_of_mem_solSet_inter_interior`.
- `PDVI.tex:651-655`: `gapFunction_nonpos`, `gapFunction_eq_zero_iff`.
-/

public section

open Filter FirstOrder MeasureTheory MvPolynomial Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2606_09609

namespace PDVISystem

section ArchimedeanAndBounds

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- Any bounded feasible control set admits a redundant ball constraint `R - ∑ j, u_j^2 ≥ 0`
yielding an equivalent PDVI system satisfying the Archimedean condition. -/
theorem exists_archimedean_extension_of_bdd (hK : Bornology.IsBounded P.feasibleSet) :
    ∃ P' : PDVISystem n m (p + 1),
      P'.f = P.f ∧
      P'.F = P.F ∧
      P'.feasibleSet = P.feasibleSet ∧
      P'.solSet = P.solSet ∧
      P'.paramFeasibleSet = P.paramFeasibleSet ∧
      P'.SatisfiesArchimedean := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  let M : ℝ := max C 0
  let R : ℝ := (m : ℝ) * M ^ 2 + 1
  have hR_pos : 0 < R := by positivity
  have hR_bound : ∀ u ∈ P.feasibleSet, ∑ j : Fin m, u j ^ 2 ≤ R := by
    intro u hu
    have hu_le : ∀ j : Fin m, u j ^ 2 ≤ M ^ 2 := by
      intro j
      have hj : |u j| ≤ M := (norm_le_pi_norm u j).trans ((hC u hu).trans (le_max_left C 0))
      have habs : |u j| ≤ |M| := by rwa [abs_of_nonneg (le_max_right C 0)]
      exact sq_le_sq.mpr habs
    calc
      ∑ j : Fin m, u j ^ 2 ≤ ∑ _j : Fin m, M ^ 2 := Finset.sum_le_sum fun j _ ↦ hu_le j
      _ = (m : ℝ) * M ^ 2 := by simp
      _ ≤ R := by linarith
  let gBall : MvPolynomial (Fin m) ℝ := MvPolynomial.C R - ∑ j : Fin m, MvPolynomial.X j ^ 2
  let P' : PDVISystem n m (p + 1) :=
    { f := P.f
      F := P.F
      g := Fin.snoc P.g gBall }
  have hK' : P'.feasibleSet = P.feasibleSet := by
    ext u
    simp only [P'.mem_feasibleSet_iff, P.mem_feasibleSet_iff, P'.evalg_apply, P.evalg_apply]
    constructor
    · intro h i
      simpa [P', Fin.snoc_castSucc] using h i.castSucc
    · intro h i
      cases i using Fin.lastCases with
      | last =>
        have hg : P'.g (Fin.last p) = gBall := by simp [P']
        rw [hg]
        simp only [gBall, map_sub, eval_C, map_sum, eval_pow, eval_X, sub_nonneg]
        exact hR_bound u (P.mem_feasibleSet_iff.mpr fun i ↦ by simpa [P.evalg_apply] using h i)
      | cast j =>
        simpa [P', Fin.snoc_castSucc] using h j
  have hsol' : P'.solSet = P.solSet := by
    ext x u
    simp only [P'.mem_solSet_iff, P.mem_solSet_iff, hK', P'.evalF_apply, P.evalF_apply]
    rfl
  have hD' : P'.paramFeasibleSet = P.paramFeasibleSet := by
    ext x
    simp [P'.mem_paramFeasibleSet_iff, P.mem_paramFeasibleSet_iff, hsol']
  have hArch : P'.SatisfiesArchimedean := by
    rw [P'.satisfiesArchimedean_iff_exists_sos_repr]
    classical
    refine ⟨R, hR_pos, 0, Pi.single (Fin.last p) 1, IsSumSq.zero, fun i ↦ ?_, ?_⟩
    · by_cases hi : i = Fin.last p
      · subst hi; simp [IsSumSq.one]
      · simp [Pi.single_eq_of_ne hi, IsSumSq.zero]
    · have hg : P'.g (Fin.last p) = gBall := by simp [P']
      simp [gBall, ← hg, Pi.single_apply]
  exact ⟨P', rfl, rfl, hK', hsol', hD', hArch⟩

/-- If `P` satisfies the Archimedean condition, its feasible control set `P.feasibleSet` is
compact. -/
theorem isCompact_feasibleSet_of_archimedean (hArch : P.SatisfiesArchimedean) :
    IsCompact P.feasibleSet := by
  rw [P.feasibleSet_def, ← MvPolynomial.basicClosedSet_quadraticModuleClosure (Set.range P.g)]
  rw [P.satisfiesArchimedean_def] at hArch
  exact hArch.isCompact_basicClosedSet

/-- Controls in a compact feasible control set are uniformly bounded in norm. -/
theorem exists_norm_le_of_isCompact (hK : IsCompact P.feasibleSet) :
    ∃ M : ℝ, ∀ u ∈ P.feasibleSet, ‖u‖ ≤ M :=
  hK.isBounded.exists_norm_le

end ArchimedeanAndBounds

section SemialgebraicStructure

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- The VI solution graph `P.graphS` is a semialgebraic subset of `Fin n ⊕ Fin m → ℝ`. -/
theorem isSemialgebraic_graphS : TauCeti.IsSemialgebraic P.graphS := by
  let S₁ : Set ((Fin n ⊕ Fin m) ⊕ Fin m → ℝ) :=
    (fun q : (Fin n ⊕ Fin m) ⊕ Fin m → ℝ ↦ q ∘ Sum.inr) ⁻¹' P.feasibleSet
  have hS₁ : TauCeti.IsSemialgebraic S₁ := P.isSemialgebraic_feasibleSet.preimage_comp Sum.inr
  let Q : MvPolynomial ((Fin n ⊕ Fin m) ⊕ Fin m) ℝ :=
    ∑ j : Fin m, MvPolynomial.rename Sum.inl (P.F j) *
      (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl (Sum.inr j)))
  let S₂ : Set ((Fin n ⊕ Fin m) ⊕ Fin m → ℝ) := {q | 0 ≤ MvPolynomial.eval q Q}
  have hS₂ : TauCeti.IsSemialgebraic S₂ := TauCeti.isSemialgebraic_eval_nonneg Q
  have hU : TauCeti.IsSemialgebraic {w : Fin n ⊕ Fin m → ℝ | ∀ z : Fin m → ℝ,
      Sum.elim w z ∈ S₁ᶜ ∪ S₂} := (hS₁.compl.union hS₂).setOf_forall_sumElim
  have hK : TauCeti.IsSemialgebraic
      ((fun w : Fin n ⊕ Fin m → ℝ ↦ w ∘ Sum.inr) ⁻¹' P.feasibleSet) :=
    P.isSemialgebraic_feasibleSet.preimage_comp Sum.inr
  convert hK.inter hU using 1
  ext w
  simp only [P.mem_graphS_iff, P.mem_solSet_iff, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    mem_union, mem_compl_iff, S₁, S₂]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  rw [or_iff_not_imp_left, not_not]
  have hQ : MvPolynomial.eval (Sum.elim w z) Q =
      ∑ j : Fin m, P.evalF (w ∘ Sum.inl) (w ∘ Sum.inr) j * (z j - w (Sum.inr j)) := by
    simp only [Q, map_sum, map_mul, map_sub, eval_rename, eval_X, Sum.elim_comp_inl,
      Sum.elim_inr, Sum.elim_inl, P.evalF_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Sum.elim_comp_inl_inr]
  simp only [Sum.elim_comp_inr, hQ]
  rfl

/-- The parameter feasible set `P.paramFeasibleSet` is semialgebraic. -/
theorem isSemialgebraic_paramFeasibleSet : TauCeti.IsSemialgebraic P.paramFeasibleSet := by
  convert P.isSemialgebraic_graphS.setOf_exists_sumElim using 1
  ext x
  simp [P.mem_paramFeasibleSet_iff, P.sumElim_mem_graphS_iff, Set.Nonempty]

/-- For every parameter `x`, the VI solution fiber `P.solSet x` is semialgebraic. -/
theorem isSemialgebraic_solSet (x : Fin n → ℝ) : TauCeti.IsSemialgebraic (P.solSet x) := by
  let q : Fin n ⊕ Fin m → MvPolynomial (Fin m) ℝ :=
    Sum.elim (fun i ↦ MvPolynomial.C (x i)) MvPolynomial.X
  convert P.isSemialgebraic_graphS.preimage_eval q using 1
  ext u
  have hev : (fun i ↦ MvPolynomial.eval u (q i)) = Sum.elim x u := by
    ext (i | j) <;> simp [q]
  simp [mem_preimage, hev, P.sumElim_mem_graphS_iff]

end SemialgebraicStructure

section PartitionAndInterior

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- Outside the continuum-solution region `P.contRegion`, every parameter `x ∈ P.paramFeasibleSet`
has a finite VI solution set `P.solSet x`. -/
theorem finite_solSet_of_not_mem_contRegion {x : Fin n → ℝ}
    (hx : x ∈ P.paramFeasibleSet \ P.contRegion) : (P.solSet x).Finite := by
  rw [← Set.not_infinite, (P.isSemialgebraic_solSet x).infinite_iff_one_le_semialgebraicDim]
  intro hdim
  exact hx.2 (P.mem_contRegion_iff.mpr ⟨hx.1, hdim⟩)

/-- `P.contRegion` and `P.intRegion` are disjoint. -/
theorem contRegion_disjoint_intRegion : Disjoint P.contRegion P.intRegion :=
  Set.disjoint_left.mpr fun _ hx hx' ↦ (P.mem_intRegion_iff.mp hx').1.2 hx

/-- `P.contRegion` and `P.bdryRegion` are disjoint. -/
theorem contRegion_disjoint_bdryRegion : Disjoint P.contRegion P.bdryRegion :=
  Set.disjoint_left.mpr fun _ hx hx' ↦ (P.mem_bdryRegion_iff.mp hx').1.2 hx

/-- `P.intRegion` and `P.bdryRegion` are disjoint. -/
theorem intRegion_disjoint_bdryRegion : Disjoint P.intRegion P.bdryRegion := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨u, hu_sol, hu_int⟩ := (P.mem_intRegion_iff.mp hx₁).2
  have hu_fr : u ∈ frontier P.feasibleSet := (P.mem_bdryRegion_iff.mp hx₂).2 hu_sol
  exact disjoint_interior_frontier (s := P.feasibleSet) |>.notMem_of_mem_left hu_int hu_fr

/-- The parameter feasible set decomposes into the continuum, interior, and boundary regions. -/
theorem paramFeasibleSet_eq_union_regions :
    P.paramFeasibleSet = P.contRegion ∪ P.intRegion ∪ P.bdryRegion := by
  ext x
  constructor
  · intro hx
    by_cases hcont : x ∈ P.contRegion
    · exact Or.inl (Or.inl hcont)
    · by_cases hint : (P.solSet x ∩ interior P.feasibleSet).Nonempty
      · exact Or.inl (Or.inr (P.mem_intRegion_iff.mpr ⟨⟨hx, hcont⟩, hint⟩))
      · refine Or.inr (P.mem_bdryRegion_iff.mpr ⟨⟨hx, hcont⟩, fun u hu ↦ ?_⟩)
        have huK : u ∈ closure P.feasibleSet := by
          rw [P.isClosed_feasibleSet.closure_eq]
          exact P.solSet_subset_feasibleSet x hu
        have hu_nint : u ∉ interior P.feasibleSet := fun huint ↦
          hint ⟨u, hu, huint⟩
        exact ⟨huK, hu_nint⟩
  · rintro ((hx | hx) | hx)
    · exact (P.mem_contRegion_iff.mp hx).1
    · exact (P.mem_intRegion_iff.mp hx).1.1
    · exact (P.mem_bdryRegion_iff.mp hx).1.1

/-- Any VI solution lying in the interior of `P.feasibleSet` is a zero of `P.evalF x`. -/
theorem evalF_eq_zero_of_mem_solSet_inter_interior {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hu : u ∈ P.solSet x ∩ interior P.feasibleSet) : P.evalF x u = 0 := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu.2
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  funext j
  have hz_mem (s : ℝ) (hs : |s| < ε) : u + (Pi.single j s : Fin m → ℝ) ∈ P.feasibleSet := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [Pi.norm_single]
    simpa [Real.norm_eq_abs] using hs
  have hz₁ : u + (Pi.single j δ : Fin m → ℝ) ∈ P.feasibleSet :=
    hz_mem δ (by rw [abs_of_pos hδ_pos]; exact half_lt_self hε_pos)
  have hz₂ : u + (Pi.single j (-δ) : Fin m → ℝ) ∈ P.feasibleSet :=
    hz_mem (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact half_lt_self hε_pos)
  have hvi₁ := (P.mem_solSet_iff.mp hu.1).2 (u + (Pi.single j δ : Fin m → ℝ)) hz₁
  have hvi₂ := (P.mem_solSet_iff.mp hu.1).2 (u + (Pi.single j (-δ) : Fin m → ℝ)) hz₂
  have hsum (s : ℝ) :
      ∑ k : Fin m, P.evalF x u k * ((u + (Pi.single j s : Fin m → ℝ)) k - u k) =
        P.evalF x u j * s := by
    simp [Pi.single_apply]
  rw [hsum δ] at hvi₁
  rw [hsum (-δ)] at hvi₂
  have hnonneg : 0 ≤ P.evalF x u j := nonneg_of_mul_nonneg_left hvi₁ hδ_pos
  have hnonpos : P.evalF x u j ≤ 0 := by
    have hneg : 0 ≤ (-P.evalF x u j) * δ := by linarith
    have := nonneg_of_mul_nonneg_left hneg hδ_pos
    linarith
  exact le_antisymm hnonpos hnonneg

end PartitionAndInterior

section GapFunction

variable {n m p : ℕ} (P : PDVISystem n m p)

/-- The VI gap function `P.gapFunction x u` is nonpositive for every feasible
`u ∈ P.feasibleSet`. -/
theorem gapFunction_nonpos {x : Fin n → ℝ} {u : Fin m → ℝ} (hu : u ∈ P.feasibleSet) :
    P.gapFunction x u ≤ 0 := by
  rw [P.gapFunction_def]
  let φ : (Fin m → ℝ) → ℝ := fun z ↦ ∑ j : Fin m, P.evalF x u j * (z j - u j)
  by_cases hbdd : BddBelow (φ '' P.feasibleSet)
  · have hmem : (0 : ℝ) ∈ φ '' P.feasibleSet := ⟨u, hu, by simp [φ]⟩
    exact csInf_le hbdd hmem
  · exact (Real.sInf_of_not_bddBelow hbdd).le

/-- On a compact feasible control set, a feasible point `u ∈ P.feasibleSet` solves `VI(x)` if and
only if its gap `P.gapFunction x u` vanishes. -/
theorem gapFunction_eq_zero_iff (hK : IsCompact P.feasibleSet)
    {x : Fin n → ℝ} {u : Fin m → ℝ} (hu : u ∈ P.feasibleSet) :
    P.gapFunction x u = 0 ↔ u ∈ P.solSet x := by
  let φ : (Fin m → ℝ) → ℝ := fun z ↦ ∑ j : Fin m, P.evalF x u j * (z j - u j)
  have hφ_cont : Continuous φ := by fun_prop
  have hbdd : BddBelow (φ '' P.feasibleSet) := (hK.image hφ_cont).bddBelow
  have hne : (φ '' P.feasibleSet).Nonempty := ⟨0, u, hu, by simp [φ]⟩
  rw [P.gapFunction_def, P.mem_solSet_iff]
  constructor
  · intro hgap
    refine ⟨hu, fun z hz ↦ ?_⟩
    have hle : sInf (φ '' P.feasibleSet) ≤ φ z := csInf_le hbdd ⟨z, hz, rfl⟩
    rw [hgap] at hle
    exact hle
  · rintro ⟨-, hvi⟩
    refine le_antisymm ?_ ?_
    · rw [← P.gapFunction_def]
      exact P.gapFunction_nonpos hu
    · refine le_csInf hne ?_
      rintro y ⟨z, hz, rfl⟩
      exact hvi z hz

end GapFunction

section Selections

private lemma measurable_mvPolynomial_eval {ι : Type*} (q : MvPolynomial ι ℝ) :
    Measurable (fun x : ι → ℝ ↦ MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact measurable_const
  | add _ _ ih₁ ih₂ => simp only [eval_add]; exact ih₁.add ih₂
  | mul_X _ i ih => simp only [eval_mul, eval_X]; exact ih.mul (measurable_pi_apply i)

private lemma isSemialgebraic_measurableSet {ι : Type*} {s : Set (ι → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : MeasurableSet s := by
  refine TauCeti.IsSemialgebraic.induction ?_ ?_ ?_ ?_ hs
  · intro p
    exact (measurable_mvPolynomial_eval p) (MeasurableSet.singleton 0)
  · intro p
    exact (measurable_mvPolynomial_eval p) measurableSet_Ioi
  · intro _ _ ht
    exact ht.compl
  · intro _ _ _ _ ht₁ ht₂
    exact ht₁.union ht₂

private lemma isSemialgebraicMap_measurable {ι κ : Type*} [Finite κ]
    {f : (ι → ℝ) → (κ → ℝ)} (hf : TauCeti.IsSemialgebraicMap f) : Measurable f := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  refine measurable_of_Iio fun a ↦ ?_
  have hpre : (fun x ↦ f x j) ⁻¹' Set.Iio a =
      f ⁻¹' {y : κ → ℝ | MvPolynomial.eval y (MvPolynomial.X j) <
        MvPolynomial.eval y (MvPolynomial.C a)} := by
    ext x
    simp
  rw [hpre]
  exact isSemialgebraic_measurableSet
    (hf.isSemialgebraic_preimage (TauCeti.isSemialgebraic_eval_lt _ _))

private lemma isOpen_or_volume_zero_of_isCAD {k : ℕ} {𝒞 : Set (Set (Fin k → ℝ))}
    (h𝒞 : TauCeti.IsCAD k 𝒞) {C : Set (Fin k → ℝ)} (hC : C ∈ 𝒞) :
    IsOpen C ∨ volume C = 0 := by
  induction h𝒞 with
  | zero =>
    rw [mem_singleton_iff.mp hC]
    exact Or.inl isOpen_univ
  | @succ d 𝒟 k_fun θ h𝒟 hθ ih =>
    obtain ⟨B, hB, hC⟩ := mem_iUnion₂.mp hC
    have hB_meas : MeasurableSet B := isSemialgebraic_measurableSet (h𝒟.isSemialgebraic hB)
    have hC_meas : MeasurableSet C :=
      isSemialgebraic_measurableSet ((hθ B hB).isSemialgebraic hC)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he_snd (y : Fin (d + 1) → ℝ) : (e y).2 = Fin.tail y := by
      have hy : y = e.symm (y 0, Fin.tail y) := by
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.cons_self_tail]
      conv_lhs => rw [hy, e.apply_symm_apply]
    rcases TauCeti.mem_stackCells.mp hC with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine Or.inr ?_
      have heq : volume (TauCeti.cylinder B '' TauCeti.sectionSet (θ B) i) =
          (volume.prod volume)
            (e.symm ⁻¹' (TauCeti.cylinder B '' TauCeti.sectionSet (θ B) i)) := by
        rw [← he_mp.symm.measure_preimage hC_meas.nullMeasurableSet]
      rw [heq, Measure.prod_apply_symm (he_mp.symm.measurable hC_meas)]
      have hslice_zero (y : Fin d → ℝ) :
          volume ((fun x : ℝ ↦ (x, y)) ⁻¹'
            (e.symm ⁻¹' (TauCeti.cylinder B '' TauCeti.sectionSet (θ B) i))) = 0 := by
        by_cases hy : y ∈ B
        · have hslice : (fun x : ℝ ↦ (x, y)) ⁻¹'
              (e.symm ⁻¹' (TauCeti.cylinder B '' TauCeti.sectionSet (θ B) i)) =
              {θ B i ⟨y, hy⟩} := by
            ext t
            simp only [mem_preimage, e,
              MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
              TauCeti.mem_image_cylinder, Fin.tail_cons, Fin.cons_zero, TauCeti.mem_sectionSet,
              mem_singleton_iff]
            exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hy, h.symm⟩⟩
          rw [hslice, Real.volume_singleton]
        · have hslice : (fun x : ℝ ↦ (x, y)) ⁻¹'
              (e.symm ⁻¹' (TauCeti.cylinder B '' TauCeti.sectionSet (θ B) i)) = ∅ := by
            ext t
            simp only [mem_preimage, e,
              MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
              TauCeti.mem_image_cylinder, Fin.tail_cons, mem_empty_iff_false, iff_false]
            exact fun ⟨h, _⟩ ↦ hy h
          rw [hslice, measure_empty]
      simp_rw [hslice_zero]
      exact lintegral_zero
    · rcases ih hB with hB_open | hB_vol
      · refine Or.inl ?_
        have htail_open : IsOpen (Fin.tail ⁻¹' B : Set (Fin (d + 1) → ℝ)) :=
          hB_open.preimage (continuous_pi fun l : Fin d ↦ continuous_apply l.succ)
        let φ : (Fin.tail ⁻¹' B : Set (Fin (d + 1) → ℝ)) → B × ℝ :=
          fun y ↦ (⟨Fin.tail y.1, y.2⟩, y.1 0)
        have hφ_cont : Continuous φ :=
          Continuous.prodMk
            (((continuous_pi fun l : Fin d ↦ continuous_apply l.succ).comp
              continuous_subtype_val).subtype_mk _)
            ((continuous_apply 0).comp continuous_subtype_val)
        have hsec_open : IsOpen (TauCeti.sectorSet (θ B) j) :=
          TauCeti.isOpen_sectorSet (hθ B hB).continuous j
        have himg_open : IsOpen (Subtype.val '' (φ ⁻¹' TauCeti.sectorSet (θ B) j)) :=
          htail_open.isOpenMap_subtype_val _ (hsec_open.preimage hφ_cont)
        convert himg_open using 1
        ext y
        rw [TauCeti.mem_image_cylinder]
        simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right, φ]
      · refine Or.inr ?_
        have hsub : TauCeti.cylinder B '' TauCeti.sectorSet (θ B) j ⊆ Fin.tail ⁻¹' B := by
          intro y hy
          exact (TauCeti.mem_image_cylinder.mp hy).1
        have hpre_eq : (Fin.tail ⁻¹' B : Set (Fin (d + 1) → ℝ)) = e ⁻¹' (Set.univ ×ˢ B) := by
          ext y
          simp only [mem_preimage, mem_prod, mem_univ, true_and, he_snd]
        have hnull : volume (Fin.tail ⁻¹' B : Set (Fin (d + 1) → ℝ)) = 0 := by
          rw [hpre_eq, he_mp.measure_preimage (MeasurableSet.univ.prod hB_meas).nullMeasurableSet,
            Measure.prod_prod, hB_vol, mul_zero]
        exact measure_mono_null hsub hnull

private lemma addNat_succ_eq {n k : ℕ} (i : Fin n) :
    i.addNat (k + 1) = (i.addNat k).succ :=
  Fin.ext rfl

private lemma addNat_zero_eq {n : ℕ} (i : Fin n) : i.addNat 0 = i :=
  Fin.ext rfl

private lemma isCAD_image_comp_addNat {n k : ℕ} {𝒞 : Set (Set (Fin (n + k) → ℝ))}
    (h : TauCeti.IsCAD (n + k) 𝒞) :
    TauCeti.IsCAD n ((image fun x ↦ x ∘ fun i : Fin n ↦ i.addNat k) '' 𝒞) := by
  induction k with
  | zero =>
    simpa [Function.comp_def, addNat_zero_eq] using h
  | succ k ih =>
    have hp : (fun x : Fin (n + (k + 1)) → ℝ ↦ x ∘ fun i : Fin n ↦ i.addNat (k + 1)) =
        (fun x ↦ Fin.tail x ∘ fun i : Fin n ↦ i.addNat k) := by
      funext x i
      exact congrArg x (addNat_succ_eq i)
    rw [hp]
    convert ih h.image_tail using 1
    ext C
    simp only [Set.mem_image, Set.image_image]
    rfl

private lemma exists_lift_of_isCAD {n k : ℕ} {𝒞 : Set (Set (Fin (n + k) → ℝ))}
    (h𝒞 : TauCeti.IsCAD (n + k) 𝒞) {E : Set (Fin (n + k) → ℝ)} (hE : E ∈ 𝒞)
    {y₀ : Fin (n + k) → ℝ} (hy₀ : y₀ ∈ E) :
    let π : (Fin (n + k) → ℝ) → (Fin n → ℝ) := fun y i ↦ y (i.addNat k)
    let U : Set (Fin n → ℝ) := π '' E
    ∃ s : (Fin n → ℝ) → (Fin (n + k) → ℝ),
      ContinuousOn s U ∧ TauCeti.IsSemialgebraicOn s U ∧
      s (π y₀) = y₀ ∧ ∀ x ∈ U, s x ∈ E ∧ π (s x) = x := by
  classical
  induction k with
  | zero =>
    intro π U
    have hU : U = E := by
      ext y
      simp only [U, π, addNat_zero_eq, mem_image]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
    refine ⟨id, continuousOn_id,
      TauCeti.isSemialgebraicMap_id.isSemialgebraicOn (hU ▸ h𝒞.isSemialgebraic hE), ?_, ?_⟩
    · funext i
      exact congrArg y₀ (addNat_zero_eq i)
    · intro x hx
      refine ⟨hU ▸ hx, ?_⟩
      funext i
      exact congrArg x (addNat_zero_eq i)
  | succ k ih =>
    intro π U
    obtain ⟨h𝒟, hstack⟩ := TauCeti.isCAD_succ_iff_exists_isSemialgebraicStack.mp h𝒞
    set B : Set (Fin (n + k) → ℝ) := Fin.tail '' E
    have hB : B ∈ image Fin.tail '' 𝒞 := mem_image_of_mem _ hE
    obtain ⟨r, θ, hθ, hcells⟩ := hstack B hB
    have hE_stack : E ∈ TauCeti.stackCells B θ := by
      rw [← hcells]
      exact ⟨hE, rfl⟩
    let π' : (Fin (n + k) → ℝ) → (Fin n → ℝ) := fun z i ↦ z (i.addNat k)
    have hπ_eq (y : Fin (n + (k + 1)) → ℝ) : π y = π' (Fin.tail y) := by
      funext i
      exact congrArg y (addNat_succ_eq i)
    have hU_eq : U = π' '' B := by
      ext x
      simp only [U, B, mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Fin.tail y, ⟨y, hy, rfl⟩, (hπ_eq y).symm⟩
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, hπ_eq y⟩
    have hy₀_tail : Fin.tail y₀ ∈ B := ⟨y₀, hy₀, rfl⟩
    obtain ⟨s, hs_cont, hs_sa, hs_at, hs_mem⟩ := ih h𝒟 hB hy₀_tail
    rw [← hU_eq] at hs_cont hs_sa hs_mem
    have hU_sa : TauCeti.IsSemialgebraic U := hs_sa.isSemialgebraic
    let x₀ : Fin n → ℝ := π y₀
    have hx₀_eq : x₀ = π' (Fin.tail y₀) := hπ_eq y₀
    have hs_x₀ : s x₀ = Fin.tail y₀ := by rw [hx₀_eq]; exact hs_at
    let ψ (i : Fin r) : (Fin n → ℝ) → ℝ :=
      fun x ↦ if hx : s x ∈ B then θ i ⟨s x, hx⟩ else 0
    have hψ_at_mem (i : Fin r) {x : Fin n → ℝ} (hx : s x ∈ B) :
        ψ i x = θ i ⟨s x, hx⟩ := by
      dsimp [ψ]
      split_ifs
      rfl
    have hψ_cont (i : Fin r) : ContinuousOn (ψ i) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      let s' : U → B := fun x ↦ ⟨s x.1, (hs_mem x.1 x.2).1⟩
      have hs'_cont : Continuous s' :=
        (continuousOn_iff_continuous_domRestrict.mp hs_cont).subtype_mk _
      have heq : U.domRestrict (ψ i) = θ i ∘ s' := by
        funext x
        exact hψ_at_mem i (hs_mem x.1 x.2).1
      rw [heq]
      exact (hθ.continuous i).comp hs'_cont
    have hψ_sa (i : Fin r) : TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ψ i x) U := by
      rw [TauCeti.isSemialgebraicOn_iff_graph]
      let D : Set (Fin n ⊕ Unit → ℝ) := (fun z ↦ z ∘ Sum.inl) ⁻¹' U
      have hD : TauCeti.IsSemialgebraic D := hU_sa.preimage_comp Sum.inl
      let inlProj : (Fin n ⊕ Unit → ℝ) → (Fin n → ℝ) := fun z ↦ z ∘ Sum.inl
      have hinl_sa : TauCeti.IsSemialgebraicOn inlProj D := by
        simpa [inlProj, Function.comp_def] using
          TauCeti.isSemialgebraicOn_eval (fun l ↦ MvPolynomial.X (Sum.inl l)) hD
      have hs_comp_sa : TauCeti.IsSemialgebraicOn (s ∘ inlProj) D :=
        hs_sa.comp hinl_sa fun _ hz ↦ hz
      let g : (Fin n ⊕ Unit → ℝ) → (Fin ((n + k) + 1) → ℝ) :=
        fun z ↦ Fin.cons (α := fun _ ↦ ℝ) (z (Sum.inr ())) (s (z ∘ Sum.inl))
      have hg_sa : TauCeti.IsSemialgebraicOn g D := by
        refine TauCeti.IsSemialgebraicOn.pi hD fun l ↦ ?_
        cases l using Fin.cases with
        | zero =>
          simpa [g] using
            TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ MvPolynomial.X (Sum.inr ())) hD
        | succ l' =>
          simpa [g, inlProj, Function.comp_def] using
            hs_comp_sa.eval_comp fun _ : Unit ↦ MvPolynomial.X l'
      convert hg_sa.isSemialgebraic_inter_preimage (hθ.isSemialgebraic_sectionSet i) using 1
      ext z
      rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
      simp only [mem_inter_iff, mem_preimage, D, g, TauCeti.mem_image_cylinder, Fin.tail_cons,
        Fin.cons_zero, TauCeti.mem_sectionSet]
      constructor
      · rintro ⟨hzU, hψz⟩
        have hzB : s (z ∘ Sum.inl) ∈ B := (hs_mem _ hzU).1
        refine ⟨hzU, hzB, ?_⟩
        rw [← hψ_at_mem i hzB, hψz]
      · rintro ⟨hzU, hzB, hθz⟩
        refine ⟨hzU, ?_⟩
        rw [hψ_at_mem i hzB, hθz]
    have hassemble (φ : (Fin n → ℝ) → ℝ) (hφ_cont : ContinuousOn φ U)
        (hφ_sa : TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ φ x) U)
        (hφ_at : φ x₀ = y₀ 0)
        (hφ_mem : ∀ x ∈ U, Fin.cons (α := fun _ ↦ ℝ) (φ x) (s x) ∈ E) :
        ∃ σ : (Fin n → ℝ) → (Fin (n + (k + 1)) → ℝ),
          ContinuousOn σ U ∧ TauCeti.IsSemialgebraicOn σ U ∧
          σ (π y₀) = y₀ ∧ ∀ x ∈ U, σ x ∈ E ∧ π (σ x) = x := by
      let σ : (Fin n → ℝ) → (Fin (n + (k + 1)) → ℝ) :=
        fun x ↦ Fin.cons (α := fun _ ↦ ℝ) (φ x) (s x)
      refine ⟨σ, ?_, ?_, ?_, ?_⟩
      · refine continuousOn_pi.mpr fun l ↦ ?_
        cases l using Fin.cases with
        | zero =>
          simp only [σ, Fin.cons_zero]
          exact hφ_cont
        | succ l' =>
          simp only [σ, Fin.cons_succ]
          exact (continuous_apply l').comp_continuousOn hs_cont
      · refine TauCeti.IsSemialgebraicOn.pi hU_sa fun l ↦ ?_
        cases l using Fin.cases with
        | zero => simpa [σ] using hφ_sa
        | succ l' =>
          simpa [σ] using hs_sa.eval_comp fun _ : Unit ↦ MvPolynomial.X l'
      · change Fin.cons (α := fun _ ↦ ℝ) (φ x₀) (s x₀) = y₀
        rw [hφ_at, hs_x₀, Fin.cons_self_tail]
      · intro x hx
        refine ⟨hφ_mem x hx, ?_⟩
        rw [hπ_eq (σ x)]
        change π' (Fin.tail (Fin.cons (α := fun _ ↦ ℝ) (φ x) (s x))) = x
        rw [Fin.tail_cons]
        exact (hs_mem x hx).2
    rcases TauCeti.mem_stackCells.mp hE_stack with ⟨i, hiE⟩ | ⟨j, hjE⟩
    · refine hassemble (ψ i) (hψ_cont i) (hψ_sa i) ?_ ?_
      · have hy₀_cyl : y₀ ∈ TauCeti.cylinder B '' TauCeti.sectionSet θ i := hiE ▸ hy₀
        obtain ⟨h₀, hθ₀⟩ := TauCeti.mem_image_cylinder.mp hy₀_cyl
        rw [TauCeti.mem_sectionSet] at hθ₀
        have hψ₀ : ψ i x₀ = θ i ⟨Fin.tail y₀, h₀⟩ := by
          rw [hψ_at_mem i (hs_x₀ ▸ h₀)]
          congr 1
          exact Subtype.ext hs_x₀
        exact hψ₀.trans hθ₀
      · intro x hx
        rw [← hiE, TauCeti.mem_image_cylinder, Fin.tail_cons, Fin.cons_zero]
        simp only [TauCeti.mem_sectionSet]
        have hxB : s x ∈ B := (hs_mem x hx).1
        exact ⟨hxB, (hψ_at_mem i hxB).symm⟩
    · rcases r with _ | r'
      · refine hassemble (fun _ ↦ y₀ 0) continuousOn_const
          (TauCeti.isSemialgebraicOn_const _ hU_sa) rfl fun x hx ↦ ?_
        rw [← hjE, TauCeti.mem_image_cylinder, Fin.tail_cons, Fin.cons_zero,
          TauCeti.sectorSet_fin_zero]
        exact ⟨(hs_mem x hx).1, mem_univ _⟩
      · have hm : ∀ z, Monotone fun i ↦ θ i z := fun z ↦ (hθ.strictMono z).monotone
        have hy₀_cyl : y₀ ∈ TauCeti.cylinder B '' TauCeti.sectorSet θ j := hjE ▸ hy₀
        obtain ⟨h₀, hy₀_sec⟩ := TauCeti.mem_image_cylinder.mp hy₀_cyl
        cases j using Fin.cases with
        | zero =>
          rw [TauCeti.sectorSet_zero hm] at hy₀_sec
          have hy₀_lt : y₀ 0 < ψ 0 x₀ := by
            have hψ₀ : ψ 0 x₀ = θ 0 ⟨Fin.tail y₀, h₀⟩ := by
              rw [hψ_at_mem 0 (hs_x₀ ▸ h₀)]
              congr 1
              exact Subtype.ext hs_x₀
            simpa [hψ₀] using hy₀_sec
          let δ : ℝ := ψ 0 x₀ - y₀ 0
          have hδ_pos : 0 < δ := sub_pos.mpr hy₀_lt
          refine hassemble (fun x ↦ ψ 0 x - δ) ((hψ_cont 0).sub continuousOn_const)
            ((hψ_sa 0).sub (TauCeti.isSemialgebraicOn_const (fun _ ↦ δ) hU_sa))
            (by simp [δ]) fun x hx ↦ ?_
          rw [← hjE, TauCeti.mem_image_cylinder, Fin.tail_cons, Fin.cons_zero,
            TauCeti.sectorSet_zero hm]
          have hxB : s x ∈ B := (hs_mem x hx).1
          refine ⟨hxB, ?_⟩
          have hψx : ψ 0 x = θ 0 ⟨s x, hxB⟩ := hψ_at_mem 0 hxB
          change ψ 0 x - δ < θ 0 ⟨s x, hxB⟩
          linarith
        | succ j' =>
          cases j' using Fin.lastCases with
          | last =>
            rw [Fin.succ_last, TauCeti.sectorSet_last hm] at hy₀_sec
            have hy₀_gt : ψ (Fin.last r') x₀ < y₀ 0 := by
              have hψ₀ : ψ (Fin.last r') x₀ = θ (Fin.last r') ⟨Fin.tail y₀, h₀⟩ := by
                rw [hψ_at_mem (Fin.last r') (hs_x₀ ▸ h₀)]
                congr 1
                exact Subtype.ext hs_x₀
              simpa [hψ₀] using hy₀_sec
            let δ : ℝ := y₀ 0 - ψ (Fin.last r') x₀
            have hδ_pos : 0 < δ := sub_pos.mpr hy₀_gt
            refine hassemble (fun x ↦ ψ (Fin.last r') x + δ)
              ((hψ_cont (Fin.last r')).add continuousOn_const)
              ((hψ_sa (Fin.last r')).add (TauCeti.isSemialgebraicOn_const (fun _ ↦ δ) hU_sa))
              (by simp [δ]) fun x hx ↦ ?_
            rw [← hjE, TauCeti.mem_image_cylinder, Fin.tail_cons, Fin.cons_zero,
              Fin.succ_last, TauCeti.sectorSet_last hm]
            have hxB : s x ∈ B := (hs_mem x hx).1
            refine ⟨hxB, ?_⟩
            have hψx : ψ (Fin.last r') x = θ (Fin.last r') ⟨s x, hxB⟩ :=
              hψ_at_mem (Fin.last r') hxB
            change θ (Fin.last r') ⟨s x, hxB⟩ < ψ (Fin.last r') x + δ
            linarith
          | cast i =>
            rw [TauCeti.sectorSet_castSucc_succ hm i] at hy₀_sec
            have hψ₀_lo : ψ i.castSucc x₀ = θ i.castSucc ⟨Fin.tail y₀, h₀⟩ := by
              rw [hψ_at_mem i.castSucc (hs_x₀ ▸ h₀)]
              congr 1
              exact Subtype.ext hs_x₀
            have hψ₀_hi : ψ i.succ x₀ = θ i.succ ⟨Fin.tail y₀, h₀⟩ := by
              rw [hψ_at_mem i.succ (hs_x₀ ▸ h₀)]
              congr 1
              exact Subtype.ext hs_x₀
            have ha_lt : ψ i.castSucc x₀ < y₀ 0 := by simpa [hψ₀_lo] using hy₀_sec.1
            have hb_lt : y₀ 0 < ψ i.succ x₀ := by simpa [hψ₀_hi] using hy₀_sec.2
            have hab : ψ i.castSucc x₀ < ψ i.succ x₀ := ha_lt.trans hb_lt
            let t₀ : ℝ := (y₀ 0 - ψ i.castSucc x₀) / (ψ i.succ x₀ - ψ i.castSucc x₀)
            have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr ha_lt) (sub_pos.mpr hab)
            have ht₀_lt : t₀ < 1 := (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)
            let φ : (Fin n → ℝ) → ℝ := fun x ↦ (1 - t₀) * ψ i.castSucc x + t₀ * ψ i.succ x
            have hφ_cont : ContinuousOn φ U :=
              (continuousOn_const.mul (hψ_cont i.castSucc)).add
                (continuousOn_const.mul (hψ_cont i.succ))
            have hφ_sa : TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ φ x) U :=
              ((TauCeti.isSemialgebraicOn_const _ hU_sa).mul (hψ_sa i.castSucc)).add
                ((TauCeti.isSemialgebraicOn_const _ hU_sa).mul (hψ_sa i.succ))
            have hφ_at : φ x₀ = y₀ 0 := by
              dsimp [φ, t₀]
              have hne : ψ i.succ x₀ - ψ i.castSucc x₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
              field_simp [hne]
              ring
            refine hassemble φ hφ_cont hφ_sa hφ_at fun x hx ↦ ?_
            rw [← hjE, TauCeti.mem_image_cylinder, Fin.tail_cons, Fin.cons_zero,
              TauCeti.sectorSet_castSucc_succ hm i]
            have hxB : s x ∈ B := (hs_mem x hx).1
            refine ⟨hxB, ?_⟩
            have hψ_a : ψ i.castSucc x = θ i.castSucc ⟨s x, hxB⟩ := hψ_at_mem i.castSucc hxB
            have hψ_b : ψ i.succ x = θ i.succ ⟨s x, hxB⟩ := hψ_at_mem i.succ hxB
            have hstrict : ψ i.castSucc x < ψ i.succ x := by
              rw [hψ_a, hψ_b]
              exact hθ.strictMono ⟨s x, hxB⟩ i.castSucc_lt_succ
            change θ i.castSucc ⟨s x, hxB⟩ < (1 - t₀) * ψ i.castSucc x + t₀ * ψ i.succ x ∧
              (1 - t₀) * ψ i.castSucc x + t₀ * ψ i.succ x < θ i.succ ⟨s x, hxB⟩
            rw [← hψ_a, ← hψ_b]
            constructor <;> nlinarith

/-- Away from a Lebesgue-null subset `N ⊆ P.paramFeasibleSet`, every solution `(x₀, u₀)` in
`P.graphS` extends to a continuous semialgebraic local selection `σ` on an open neighborhood
`U ⊆ P.paramFeasibleSet \ N` of `x₀`. -/
theorem exists_local_semialgebraic_selection {n m p : ℕ} (P : PDVISystem n m p) :
    ∃ N : Set (Fin n → ℝ), N ⊆ P.paramFeasibleSet ∧ volume N = 0 ∧
      ∀ x₀ ∈ P.paramFeasibleSet \ N, ∀ u₀ ∈ P.solSet x₀,
        ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ P.paramFeasibleSet \ N ∧ x₀ ∈ U ∧
          ∃ σ : (Fin n → ℝ) → (Fin m → ℝ),
            ContinuousOn σ U ∧ TauCeti.IsSemialgebraicOn σ U ∧
            σ x₀ = u₀ ∧ ∀ x ∈ U, σ x ∈ P.solSet x := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) :=
    (Equiv.sumComm (Fin n) (Fin m)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm m n)))
  have he_inl (i : Fin n) : e (Sum.inl i) = i.addNat m := by
    apply Fin.ext
    simp [e, Fin.addNat]
  let G : Set (Fin (n + m) → ℝ) := (fun y ↦ y ∘ e) ⁻¹' P.graphS
  have hG : TauCeti.IsSemialgebraic G := P.isSemialgebraic_graphS.preimage_comp e
  obtain ⟨𝒞, h𝒞, h𝒞_sub⟩ := hG.exists_isCAD_subset_or_disjoint
  let π : (Fin (n + m) → ℝ) → (Fin n → ℝ) := fun y i ↦ y (i.addNat m)
  let 𝒞₀ : Set (Set (Fin n → ℝ)) := (image π) '' 𝒞
  have h𝒞₀ : TauCeti.IsCAD n 𝒞₀ := isCAD_image_comp_addNat h𝒞
  let N : Set (Fin n → ℝ) := P.paramFeasibleSet ∩ ⋃₀ {C ∈ 𝒞₀ | ¬ IsOpen C}
  have hN_sub : N ⊆ P.paramFeasibleSet := Set.inter_subset_left
  have hN_vol : volume N = 0 := by
    refine measure_mono_null Set.inter_subset_right ?_
    rw [sUnion_eq_biUnion,
      measure_biUnion_null_iff (h𝒞₀.finite.subset (sep_subset _ _)).countable]
    intro C hC
    exact (isOpen_or_volume_zero_of_isCAD h𝒞₀ hC.1).resolve_left hC.2
  refine ⟨N, hN_sub, hN_vol, fun x₀ hx₀ u₀ hu₀ ↦ ?_⟩
  let y₀ : Fin (n + m) → ℝ := (Sum.elim x₀ u₀) ∘ e.symm
  have hy₀_G : y₀ ∈ G := by
    simp only [G, mem_preimage]
    have hcomp : y₀ ∘ e = Sum.elim x₀ u₀ := by
      funext a
      simp [y₀]
    rw [hcomp, P.sumElim_mem_graphS_iff]
    exact hu₀
  have hπ_y₀ : π y₀ = x₀ := by
    funext i
    simp [π, y₀, ← he_inl i]
  obtain ⟨E, ⟨hE, hy₀_E⟩, -⟩ := h𝒞.isPartition.2 y₀
  have hE_G : E ⊆ G :=
    (h𝒞_sub E hE).resolve_right (Set.not_disjoint_iff.mpr ⟨y₀, hy₀_E, hy₀_G⟩)
  let U : Set (Fin n → ℝ) := π '' E
  have hU_mem : U ∈ 𝒞₀ := mem_image_of_mem _ hE
  have hx₀_U : x₀ ∈ U := ⟨y₀, hy₀_E, hπ_y₀⟩
  have hU_open : IsOpen U := by
    by_contra hnot
    exact hx₀.2 ⟨hx₀.1, mem_sUnion.mpr ⟨U, ⟨hU_mem, hnot⟩, hx₀_U⟩⟩
  have hU_sub_D : U ⊆ P.paramFeasibleSet := by
    rintro x ⟨y, hyE, rfl⟩
    have hyG : y ∘ e ∈ P.graphS := hE_G hyE
    rw [P.mem_graphS_iff] at hyG
    have hinl : (y ∘ e) ∘ Sum.inl = π y := by
      funext i
      simp [π, he_inl i]
    rw [hinl] at hyG
    exact P.mem_paramFeasibleSet_iff.mpr ⟨_, hyG⟩
  have hU_disj_N : Disjoint U N := by
    refine Set.disjoint_left.mpr fun x hxU hxN ↦ ?_
    obtain ⟨C, ⟨hC_mem, hC_nopen⟩, hxC⟩ := mem_sUnion.mp hxN.2
    have hUC : U ≠ C := fun h ↦ hC_nopen (h ▸ hU_open)
    exact Set.disjoint_left.mp (h𝒞₀.isPartition.pairwiseDisjoint hU_mem hC_mem hUC) hxU hxC
  have hU_sub : U ⊆ P.paramFeasibleSet \ N :=
    Set.subset_sdiff.mpr ⟨hU_sub_D, hU_disj_N⟩
  obtain ⟨s, hs_cont, hs_sa, hs_at, hs_mem⟩ := exists_lift_of_isCAD h𝒞 hE hy₀_E
  let σ : (Fin n → ℝ) → (Fin m → ℝ) := fun x j ↦ s x (e (Sum.inr j))
  refine ⟨U, hU_open, hU_sub, hx₀_U, σ, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_pi.mpr fun j ↦ (continuous_apply (e (Sum.inr j))).comp_continuousOn hs_cont
  · simpa [σ] using hs_sa.eval_comp fun j : Fin m ↦ MvPolynomial.X (e (Sum.inr j))
  · funext j
    have hs_x₀ : s x₀ = y₀ := by rw [← hπ_y₀]; exact hs_at
    simp [σ, hs_x₀, y₀]
  · intro x hxU
    have hyG : (s x) ∘ e ∈ P.graphS := hE_G (hs_mem x hxU).1
    rw [P.mem_graphS_iff] at hyG
    have hinl : ((s x) ∘ e) ∘ Sum.inl = π (s x) := by
      funext i
      simp [π, he_inl i]
    have hinr : ((s x) ∘ e) ∘ Sum.inr = σ x := by
      funext j
      rfl
    rw [hinl, hinr] at hyG
    have hx_eq : π (s x) = x := (hs_mem x hxU).2
    rw [hx_eq] at hyG
    exact hyG

/-- There exists a globally Borel-measurable, semialgebraic selection `σ` of `P.solSet` over the
entire parameter feasible set `P.paramFeasibleSet`. -/
theorem exists_measurable_selection {n m p : ℕ} (P : PDVISystem n m p) :
    ∃ σ : (Fin n → ℝ) → (Fin m → ℝ),
      Measurable σ ∧ TauCeti.IsSemialgebraicMap σ ∧
      ∀ x ∈ P.paramFeasibleSet, σ x ∈ P.solSet x := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  let _ := FirstOrder.Language.isOMinimal_real_orderedRing
  have hG_def : (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) P.graphS :=
    TauCeti.isSemialgebraic_iff_definable_real.mp P.isSemialgebraic_graphS
  obtain ⟨σ, hσ_def, hσ_mem⟩ :=
    FirstOrder.Language.exists_definableMap_skolem_orderedField Set.univ m hG_def
  have hσ_sa : TauCeti.IsSemialgebraicMap σ := by
    rw [TauCeti.isSemialgebraicMap_def, TauCeti.isSemialgebraic_iff_definable_real]
    exact FirstOrder.Language.isDefinableMap_iff.mp
      (FirstOrder.Language.isDefinableMap_iff_definableMap.mpr hσ_def)
  refine ⟨σ, isSemialgebraicMap_measurable hσ_sa, hσ_sa, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := P.mem_paramFeasibleSet_iff.mp hx
  exact P.sumElim_mem_graphS_iff.mp (hσ_mem x ⟨u, P.sumElim_mem_graphS_iff.mpr hu⟩)

end Selections

section ZeroSwitchingReduction

/-- The VI solution graph `P.graphS` is closed in `Fin n ⊕ Fin m → ℝ`. -/
theorem isClosed_graphS {n m p : ℕ} (P : PDVISystem n m p) : IsClosed P.graphS := by
  have heq : P.graphS =
      ((fun w : Fin n ⊕ Fin m → ℝ ↦ w ∘ Sum.inr) ⁻¹' P.feasibleSet) ∩
      ⋂ z ∈ P.feasibleSet, {w : Fin n ⊕ Fin m → ℝ |
        0 ≤ ∑ j : Fin m, P.evalF (w ∘ Sum.inl) (w ∘ Sum.inr) j * (z j - w (Sum.inr j))} := by
    ext w
    simp only [mem_graphS_iff, mem_solSet_iff, mem_inter_iff, mem_preimage, mem_iInter,
      mem_ofPred_eq]
    rfl
  rw [heq]
  have hcont_inl : Continuous (fun w : Fin n ⊕ Fin m → ℝ ↦ w ∘ Sum.inl) :=
    continuous_pi fun i ↦ continuous_apply (Sum.inl i)
  have hcont_inr : Continuous (fun w : Fin n ⊕ Fin m → ℝ ↦ w ∘ Sum.inr) :=
    continuous_pi fun j ↦ continuous_apply (Sum.inr j)
  refine (P.isClosed_feasibleSet.preimage hcont_inr).inter
    (isClosed_biInter fun z _ ↦ isClosed_le continuous_const ?_)
  have hF : Continuous (fun w : Fin n ⊕ Fin m → ℝ ↦ P.evalF (w ∘ Sum.inl) (w ∘ Sum.inr)) :=
    P.continuous_evalF_prod.comp (hcont_inl.prodMk hcont_inr)
  fun_prop

/-- Remark 3 (`PDVI.tex:552-558`): if a regular solution `(x, u)` on `[0, T]` has switching degree
`0`, then both `u` and `x` are continuous on `[0, T]`, `u t ∈ P.solSet (x t)` (and hence
`u t ∈ P.feasibleSet`) at every `t ∈ [0, T]`, and `x` solves the reduced ODE `x'(t) = f(x(t), u(t))`
everywhere on `[0, T]` (within `[0, T]`, and classically on `(0, T)`). -/
theorem IsRegularSol.continuousOn_of_switchingDegree_eq_zero {n m p : ℕ} {P : PDVISystem n m p}
    {T : ℝ} {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hreg : P.IsRegularSol T x₀ x u) (hdeg : switchingDegree u T = 0) :
    ContinuousOn u (Set.Icc 0 T) ∧
      ContinuousOn x (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, u t ∈ P.solSet (x t)) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (P.evalf (x t) (u t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt x (P.evalf (x t) (u t)) t) := by
  obtain ⟨hcar, hpc⟩ := P.isRegularSol_iff.mp hreg
  obtain ⟨hT, hAC, _, _, hderiv, hvi, -⟩ := P.isCaratheodorySol_iff.mp hcar
  have hfin_disc : (discontSetWithin u (Set.Icc 0 T)).Finite := by
    have hsub := (isPiecewiseContinuousOn_iff.mp hpc).1 0 T hT.le Set.Subset.rfl
    rwa [Set.inter_eq_left.mpr fun t ht ↦ (mem_discontSetWithin_iff.mp ht).1] at hsub
  rw [switchingDegree_def, Set.ncard_eq_zero hfin_disc] at hdeg
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun t ht ↦ by
    by_contra hnot
    have hmem : t ∈ discontSetWithin u (Set.Icc 0 T) := mem_discontSetWithin_iff.mpr ⟨ht, hnot⟩
    rw [hdeg] at hmem
    exact hmem
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := hAC.continuousOn hT.le
  have hmap_cont : ContinuousOn (fun s : ℝ ↦ Sum.elim (x s) (u s)) (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun a ↦ match a with
      | Sum.inl i => (continuous_apply i).comp_continuousOn hx_cont
      | Sum.inr j => (continuous_apply j).comp_continuousOn hu_cont
  have hvi_all : ∀ t ∈ Set.Icc 0 T, u t ∈ P.solSet (x t) := by
    intro t ht
    have hex_ball (k : ℕ) : ∃ s ∈ Set.Icc 0 T,
        |s - t| < 1 / ((k : ℝ) + 1) ∧ Sum.elim (x s) (u s) ∈ P.graphS := by
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let a : ℝ := max 0 (t - ε)
      let b : ℝ := min T (t + ε)
      have hab : a < b :=
        lt_min (max_lt hT (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith))
      have hsub_Icc : Set.Ioo a b ⊆ Set.Icc 0 T := fun s hs ↦
        ⟨(le_max_left 0 (t - ε)).trans hs.1.le, hs.2.le.trans (min_le_left T (t + ε))⟩
      have hex_sol : ∃ s ∈ Set.Ioo a b, u s ∈ P.solSet (x s) := by
        by_contra hnone
        push Not at hnone
        have hr0 : (volume.restrict (Set.Icc 0 T)) (Set.Ioo a b) = 0 :=
          measure_mono_null (fun s hs ↦ hnone s hs) (ae_iff.mp hvi)
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc,
          Real.volume_Ioo] at hr0
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hr0
      obtain ⟨s, hs, hs_sol⟩ := hex_sol
      have habs : |s - t| < ε := abs_sub_lt_iff.mpr
        ⟨by linarith [hs.2, min_le_right T (t + ε)], by linarith [hs.1, le_max_right 0 (t - ε)]⟩
      exact ⟨s, hsub_Icc hs, habs, P.sumElim_mem_graphS_iff.mpr hs_sol⟩
    choose s hs_Icc hs_abs hs_graph using hex_ball
    have hs_tend_nhds : Tendsto s atTop (𝓝 t) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact (hs_abs k).trans (hle.trans_lt hN)
    have hs_tend : Tendsto s atTop (𝓝[Set.Icc 0 T] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend_nhds
        (Eventually.of_forall hs_Icc)
    exact P.sumElim_mem_graphS_iff.mp (P.isClosed_graphS.mem_of_tendsto
      ((hmap_cont t ht).tendsto.comp hs_tend) (Eventually.of_forall hs_graph))
  obtain ⟨v, hv_int, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hAC
  have hveq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), v s = P.evalf (x s) (u s) := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hv_rep, hderiv]
      with s hvs hds
    exact hvs.unique hds
  let g : ℝ → Fin n → ℝ := fun s ↦ P.evalf (x s) (u s)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    P.continuous_evalf_prod.comp_continuousOn (hx_cont.prodMk hu_cont)
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT.le
  have hx_rep : ∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    rw [hv_rep t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    have hsub : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hveq)]
      with s hs hsm using hs hsm
  have hderiv_icc : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (P.evalf (x t) (u t)) (Set.Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Icc 0 T] t) volume :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hint := intervalIntegral.integral_hasDerivWithinAt_right
      (hg_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
      (s := Set.Icc 0 T) (t := Set.Icc 0 T) hmeas (hg_cont t ht)
    exact ((hasDerivWithinAt_const t (Set.Icc 0 T) (x 0)).add hint |>.congr_deriv
      (zero_add _)).congr (fun s hs ↦ hx_rep s hs) (hx_rep t ht)
  exact ⟨hu_cont, hx_cont, hvi_all, hderiv_icc,
    fun t ht ↦ (hderiv_icc t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- Remark 3 (`PDVI.tex:552-558`) for minimal-switching solutions: if
`P.minimalSwitchingDegree T x₀ = 0`, any minimal-switching regular solution `(x, u)` satisfies
`switchingDegree u T = 0`, hence `u` and `x` are continuous on `[0, T]`, `u t ∈ P.solSet (x t)`
everywhere on `[0, T]`, and `x` solves the reduced ODE everywhere on `[0, T]`. -/
theorem IsMinimalSwitchingSol.continuousOn_of_minimalSwitchingDegree_eq_zero {n m p : ℕ}
    {P : PDVISystem n m p} {T : ℝ} {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hmin : P.IsMinimalSwitchingSol T x₀ x u) (hmin0 : P.minimalSwitchingDegree T x₀ = 0) :
    ContinuousOn u (Set.Icc 0 T) ∧
      ContinuousOn x (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, u t ∈ P.solSet (x t)) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (P.evalf (x t) (u t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt x (P.evalf (x t) (u t)) t) := by
  obtain ⟨hreg, hmin_le⟩ := P.isMinimalSwitchingSol_iff.mp hmin
  let D : Set ℕ := {d : ℕ | ∃ x' u', P.IsRegularSol T x₀ x' u' ∧ switchingDegree u' T = d}
  have hD_ne : D.Nonempty := ⟨switchingDegree u T, x, u, hreg, rfl⟩
  have h0_mem : 0 ∈ D := by
    rw [← hmin0, minimalSwitchingDegree_def]
    exact Nat.sInf_mem hD_ne
  obtain ⟨x', u', hreg', hdeg'⟩ := h0_mem
  have hdeg0 : switchingDegree u T = 0 :=
    Nat.eq_zero_of_le_zero ((hmin_le x' u' hreg').trans_eq hdeg')
  exact hreg.continuousOn_of_switchingDegree_eq_zero hdeg0

end ZeroSwitchingReduction

end PDVISystem

end Papers.arxiv_2606_09609
