module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zelazo, Louis Theran, "Combinatorial
   Admissibility in Control-Affine Networks", arXiv:2603.17129v2,
   https://arxiv.org/abs/2603.17129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.ZeroSet
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_17129.EdgeGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Admissibility, Analytic Propagation, and Edge-Flow Realization

Formalization of Subsection IV-C (`\label{subsec:admissibility}`), Remark 3 (lines 502–516),
and Lemma 1 (`\label{lem:realize_edge_flow}`, lines 525–544) for
`main.tex` (`arXiv:2603.17129v2`) under standard Lean axioms.

Local metric regularity, curved-manifold Lyapunov counterexamples, and local exponential
convergence without tangency are formalized in `Papers.arxiv_2603_17129.LocalConvergence`.

## Main declarations

* `ControlAffineNetwork.IsExactlyAdmissibleAt`, `IsExactlyAdmissibleOn`,
  `IsLocallyGenericallyAdmissibleOn`, `IsGenericallyAdmissible`,
  `isExactlyAdmissibleAt_iff_sup_ker_eq_top`, `isExactlyAdmissibleAt_iff_rank_eq`:
  admissibility predicates, transversality, and rank criteria (`Definition 1`).
* `ControlAffineNetwork.exists_isOpen_isExactlyAdmissibleOn_of_analytic`,
  `isGenericallyAdmissible_of_analytic`, `isLocallyGenericallyAdmissibleOn_of_analytic`,
  `isLocallyGenericallyAdmissibleOn_iff_isGenericallyAdmissible_of_analytic`,
  `remark3CounterexampleNetwork`, `remark3_converse_counterexample`,
  `isOpen_setOf_isExactlyAdmissibleAt_of_analytic`,
  `isExactlyAdmissibleOn_iff_isLocallyGenericallyAdmissibleOn_of_constant_rank_liftMatrix`,
  `remark3SmoothSeparationNetwork`, `remark3_smooth_separation`:
  real-analytic forward propagation (`Remark 3`), analytic converse counterexample,
  constant-rank `A(x)` repair, and smooth-vs-analytic separation.
* `ControlAffineNetwork.isFeasibleLift_modelController_of_isExactlyAdmissibleAt`,
  `realize_edge_flow`, `edgeLyapunov`, `hasDerivAt_edgeLyapunov_modelController_general`,
  `hasDerivAt_edgeLyapunov_modelController`, `norm_edgeMap_modelController_eq`,
  `reachesOutputAgreement_modelController`, `infDist_agreementManifold_modelController_le`,
  `tendsto_infDist_agreementManifold_modelController`: edge-flow realization (`Lemma 1`),
  Lyapunov dissipation, and asymptotic output/state convergence under tangency.
-/

@[expose] public section
namespace Papers.arxiv_2603_17129
open scoped ComplexOrder InnerProductSpace Matrix
private theorem exists_linearIndependent_submatrix_cols {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) {r : ℕ} (hr : r ≤ M.rank) :
    ∃ cols : Fin r → β, LinearIndependent ℝ (fun j : Fin r ↦ M.col (cols j)) := by
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ M.col
  have : Finite κ := Finite.of_injective a ha_inj; let _ := Fintype.ofFinite κ
  have hcard : r ≤ Fintype.card κ := by
    rwa [Matrix.rank_eq_finrank_span_cols, ← ha_span, finrank_span_eq_card ha_li] at hr
  let e : Fin r ↪ κ := (Fin.castLEEmb hcard).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ e, ha_li.comp e e.injective⟩

private theorem le_rank_iff_exists_submatrix_det_ne_zero {α β : Type*} [Finite α] [Fintype β]
    (M : Matrix α β ℝ) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (rows : Fin r → α) (cols : Fin r → β), (M.submatrix rows cols).det ≠ 0 := by
  let _ := Fintype.ofFinite α
  refine ⟨fun hr ↦ ?_, fun ⟨rows, cols, hdet⟩ ↦ (Fintype.card_fin r).symm.trans_le
    ((Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le M rows cols))⟩
  obtain ⟨cols, hcol_li⟩ := exists_linearIndependent_submatrix_cols M hr
  let N : Matrix α (Fin r) ℝ := M.submatrix id cols
  have hN_rank : r ≤ N.rank := by
    rw [← Matrix.rank_transpose]; have hrl : LinearIndependent ℝ Nᵀ.row := hcol_li
    simp [hrl.rank_matrix]
  obtain ⟨rows, hrow_li⟩ :=
    exists_linearIndependent_submatrix_cols Nᵀ ((Matrix.rank_transpose N).symm ▸ hN_rank)
  refine ⟨rows, cols, fun hdet ↦ ?_⟩
  have hrl : LinearIndependent ℝ (M.submatrix rows cols).row := hrow_li
  have hS_rank : (M.submatrix rows cols).rank = r := by simpa using hrl.rank_matrix
  obtain ⟨V, U, e, _, _, hVU⟩ := (M.submatrix rows cols).exists_rank_normal_form
  let k := (M.submatrix rows cols).rank
  have hk0 : Fintype.card (Fin r) - k = 0 := by simp [k, hS_rank]
  have hblk : (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 0 : Matrix (Fin k ⊕
      Fin (Fintype.card (Fin r) - k)) (Fin k ⊕ Fin (Fintype.card (Fin r) - k)) ℝ) = 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      first | exact Fin.elim0 (hk0 ▸ ‹_›) | simp [Matrix.one_apply]
  rw [hblk, Matrix.submatrix_one_equiv] at hVU; have hdet1 := congrArg Matrix.det hVU
  rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul, Matrix.det_one] at hdet1
  exact zero_ne_one hdet1

namespace ControlAffineNetwork
section AdmissibilityAndLyapunov
variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

/-- Pointwise exact admissibility `\mathrm{Im}(A(x)) = \mathrm{Im}(J(x))`
(`\label{eq:admissibility_exact}`). -/
noncomputable def IsExactlyAdmissibleAt (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) : Prop :=
  LinearMap.range (euclidLin (net.liftMatrix orient x)) = net.edgeTangentSubspace orient x
theorem isExactlyAdmissibleAt_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.IsExactlyAdmissibleAt orient x = (LinearMap.range (euclidLin (net.liftMatrix orient x)) =
      net.edgeTangentSubspace orient x) := rfl
@[simp, grind =] theorem isExactlyAdmissibleAt_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.IsExactlyAdmissibleAt orient x ↔ LinearMap.range (euclidLin (net.liftMatrix orient x)) =
      net.edgeTangentSubspace orient x := Iff.rfl

/-- Exact admissibility on `Ω`. -/
noncomputable def IsExactlyAdmissibleOn (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) : Prop :=
  ∀ x ∈ Ω, net.IsExactlyAdmissibleAt orient x
theorem isExactlyAdmissibleOn_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsExactlyAdmissibleOn orient Ω = ∀ x ∈ Ω, net.IsExactlyAdmissibleAt orient x := rfl
@[simp, grind =] theorem isExactlyAdmissibleOn_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsExactlyAdmissibleOn orient Ω ↔ ∀ x ∈ Ω, net.IsExactlyAdmissibleAt orient x := Iff.rfl

/-- Local generic admissibility on `Ω` (exact admissibility almost everywhere on `Ω`). -/
noncomputable def IsLocallyGenericallyAdmissibleOn (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) : Prop :=
  ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), net.IsExactlyAdmissibleAt orient x
theorem isLocallyGenericallyAdmissibleOn_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω =
      ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), net.IsExactlyAdmissibleAt orient x := rfl
@[simp, grind =] theorem isLocallyGenericallyAdmissibleOn_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω ↔
      ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), net.IsExactlyAdmissibleAt orient x := Iff.rfl

/-- Generic admissibility on the full state space (exact admissibility almost everywhere). -/
noncomputable def IsGenericallyAdmissible (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : Prop :=
  ∀ᵐ x ∂MeasureTheory.volume, net.IsExactlyAdmissibleAt orient x
theorem isGenericallyAdmissible_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : net.IsGenericallyAdmissible orient =
      ∀ᵐ x ∂MeasureTheory.volume, net.IsExactlyAdmissibleAt orient x := rfl
@[simp, grind =] theorem isGenericallyAdmissible_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : net.IsGenericallyAdmissible orient ↔
      ∀ᵐ x ∂MeasureTheory.volume, net.IsExactlyAdmissibleAt orient x := Iff.rfl

theorem isLocallyGenericallyAdmissibleOn_univ_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : net.IsLocallyGenericallyAdmissibleOn orient Set.univ ↔
      net.IsGenericallyAdmissible orient := by
  rw [isLocallyGenericallyAdmissibleOn_iff, isGenericallyAdmissible_iff,
    MeasureTheory.Measure.restrict_univ]

theorem IsGenericallyAdmissible.isLocallyGenericallyAdmissibleOn
    {net : ControlAffineNetwork V n p d} {orient : GraphOrientation G E}
    (hgen : net.IsGenericallyAdmissible orient) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω := MeasureTheory.ae_restrict_of_ae hgen

/-- Transversality equivalence: `\mathrm{Im}(A(x)) = \mathrm{Im}(J(x))` iff
`\mathrm{Im}(G(x)) + \mathrm{Ker}(J(x)) = ℝ^{\sum n_i}`. -/
theorem isExactlyAdmissibleAt_iff_sup_ker_eq_top (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.IsExactlyAdmissibleAt orient x ↔ LinearMap.range (euclidLin (net.stackedInputMat x)) ⊔
      LinearMap.ker (euclidLin (net.edgeJacobian orient x)) = ⊤ := by
  rw [isExactlyAdmissibleAt_iff, edgeTangentSubspace_def, liftMatrix_def, euclidLin_mul,
    LinearMap.range_comp]
  set J := euclidLin (net.edgeJacobian orient x); set G := euclidLin (net.stackedInputMat x)
  refine ⟨fun h ↦ eq_top_iff.mpr fun v _ ↦ ?_, fun h ↦ le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun w _ ↦ ⟨w, rfl⟩) ?_⟩
  · obtain ⟨w, hwG, hJw⟩ := show J v ∈ Submodule.map J (LinearMap.range G) from h.symm ▸ ⟨v, rfl⟩
    exact (show v = w + (v - w) by abel) ▸
      Submodule.add_mem_sup hwG (LinearMap.mem_ker.mpr (by rw [map_sub, hJw, sub_self]))
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hwG, k, hk, rfl⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top (x := v))
    exact ⟨w, hwG, by rw [map_add, LinearMap.mem_ker.mp hk, add_zero]⟩

/-- Rank equivalence: `\mathrm{Im}(A(x)) = \mathrm{Im}(J(x))` iff
`\mathrm{rk}(A(x)) = \mathrm{rk}(J(x))`. -/
theorem isExactlyAdmissibleAt_iff_rank_eq (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.IsExactlyAdmissibleAt orient x ↔
      (net.liftMatrix orient x).rank = (net.edgeJacobian orient x).rank := by
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm; let _ := Fintype.ofFinite E
  rw [isExactlyAdmissibleAt_iff, rank_eq_finrank_range_euclidLin, rank_eq_finrank_range_euclidLin,
    ← edgeTangentSubspace_def]
  exact ⟨fun h ↦ congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (EdgeOutCoord E d)) ↦
    Module.finrank ℝ S) h, Submodule.eq_of_le_of_finrank_eq <| by
      rw [edgeTangentSubspace_def, liftMatrix_def, euclidLin_mul, LinearMap.range_comp]
      exact Submodule.map_le_iff_le_comap.mpr fun _ _ ↦ ⟨_, rfl⟩⟩

theorem isExactlyAdmissibleOn_iff_rank_eq (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsExactlyAdmissibleOn orient Ω ↔
      ∀ x ∈ Ω, (net.liftMatrix orient x).rank = (net.edgeJacobian orient x).rank := by
  simp_rw [isExactlyAdmissibleOn_iff, net.isExactlyAdmissibleAt_iff_rank_eq]

theorem isLocallyGenericallyAdmissibleOn_iff_ae_rank_eq (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω ↔ ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.liftMatrix orient x).rank = (net.edgeJacobian orient x).rank := by
  simp_rw [isLocallyGenericallyAdmissibleOn_iff, net.isExactlyAdmissibleAt_iff_rank_eq]

theorem isGenericallyAdmissible_iff_ae_rank_eq (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : net.IsGenericallyAdmissible orient ↔
      ∀ᵐ x ∂MeasureTheory.volume,
        (net.liftMatrix orient x).rank = (net.edgeJacobian orient x).rank := by
  simp_rw [isGenericallyAdmissible_iff, net.isExactlyAdmissibleAt_iff_rank_eq]

private theorem analyticOnNhd_liftMatrix_entry {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E) (ec : EdgeOutCoord E d)
    (jl : InputCoord p) : AnalyticOnNhd ℝ (fun x ↦ net.liftMatrix orient x ec jl) Set.univ := by
  simpa only [liftMatrix_def, Matrix.mul_apply] using
    Finset.analyticOnNhd_fun_sum Finset.univ fun ik _ ↦
      (hnet.analyticOnNhd_edgeJacobian_entry orient ec ik).mul
        (hnet.analyticOnNhd_stackedInputMat_entry ik jl)

private theorem exists_analytic_minor_of_isExactlyAdmissibleAt
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic) (orient : GraphOrientation G E)
    {r : ℕ} {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (hr₀ : (net.edgeJacobian orient x₀).rank = r) (hadm₀ : net.IsExactlyAdmissibleAt orient x₀) :
    ∃ φ : EuclideanSpace ℝ (StateCoord n) → ℝ, AnalyticOnNhd ℝ φ Set.univ ∧ φ x₀ ≠ 0 ∧
      ∀ x, φ x ≠ 0 → r ≤ (net.liftMatrix orient x).rank := by
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  obtain ⟨rows, cols, hdet₀⟩ := (le_rank_iff_exists_submatrix_det_ne_zero
    (net.liftMatrix orient x₀) r).mp
    (by rw [(net.isExactlyAdmissibleAt_iff_rank_eq orient x₀).mp hadm₀, hr₀])
  exact ⟨fun x ↦ ((net.liftMatrix orient x).submatrix rows cols).det,
    analyticOnNhd_matrix_det fun i j ↦ analyticOnNhd_liftMatrix_entry hnet orient (rows i)
      (cols j), hdet₀, fun x hφx ↦ (le_rank_iff_exists_submatrix_det_ne_zero _ r).mpr ⟨_, _, hφx⟩⟩

/-- Analytic forward propagation (open neighborhood). -/
theorem exists_isOpen_isExactlyAdmissibleOn_of_analytic {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω) {r : ℕ}
    (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (hx₀ : x₀ ∈ Ω) (hadm₀ : net.IsExactlyAdmissibleAt orient x₀) :
    ∃ U : Set (EuclideanSpace ℝ (StateCoord n)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧ net.IsExactlyAdmissibleOn orient U := by
  obtain ⟨φ, hφ_an, hφ₀, hφ_rk⟩ :=
    exists_analytic_minor_of_isExactlyAdmissibleAt hnet orient (hr x₀ hx₀) hadm₀
  exact ⟨Ω ∩ {x | φ x ≠ 0}, hΩ.inter (isOpen_ne_fun hφ_an.continuous continuous_const),
    ⟨hx₀, hφ₀⟩, Set.inter_subset_left, fun x ⟨hxΩ, hφx⟩ ↦
      (net.isExactlyAdmissibleAt_iff_rank_eq orient x).mpr <| by
        rw [hr x hxΩ]
        exact le_antisymm ((Matrix.rank_mul_le_left _ _).trans (hr x hxΩ).le) (hφ_rk x hφx)⟩

/-- Analytic forward propagation (generic on connected component). -/
theorem isLocallyGenericallyAdmissibleOn_connectedComponentIn_of_analytic
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω) {r : ℕ}
    (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (hx₀ : x₀ ∈ Ω) (hadm₀ : net.IsExactlyAdmissibleAt orient x₀) :
    net.IsLocallyGenericallyAdmissibleOn orient (connectedComponentIn Ω x₀) := by
  obtain ⟨φ, hφ_an, hφ₀, hφ_rk⟩ :=
    exists_analytic_minor_of_isExactlyAdmissibleAt hnet orient (hr x₀ hx₀) hadm₀
  let C := connectedComponentIn Ω x₀
  rw [isLocallyGenericallyAdmissibleOn_iff, MeasureTheory.ae_restrict_iff'
    hΩ.connectedComponentIn.measurableSet, MeasureTheory.ae_iff,
    show {x | ¬ (x ∈ C → net.IsExactlyAdmissibleAt orient x)} =
      {x ∈ C | ¬ net.IsExactlyAdmissibleAt orient x} by ext x; simp [not_imp]]
  refine MeasureTheory.measure_mono_null ?_
    ((hφ_an.mono (Set.subset_univ C)).measure_setOf_eq_zero isPreconnected_connectedComponentIn
      ⟨x₀, mem_connectedComponentIn hx₀, hφ₀⟩)
  rintro x ⟨hxC, hnot⟩; refine ⟨hxC, by_contra fun hφx ↦ hnot ?_⟩
  have hrx := hr x (connectedComponentIn_subset Ω x₀ hxC)
  rw [net.isExactlyAdmissibleAt_iff_rank_eq orient x, hrx]
  exact le_antisymm ((Matrix.rank_mul_le_left _ _).trans hrx.le) (hφ_rk x hφx)

/-- Analytic propagation on a preconnected open set `Ω`. -/
theorem isLocallyGenericallyAdmissibleOn_of_isPreconnected_of_analytic
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {r : ℕ} (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r)
    {x₀ : EuclideanSpace ℝ (StateCoord n)} (hx₀ : x₀ ∈ Ω)
    (hadm₀ : net.IsExactlyAdmissibleAt orient x₀) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  simpa only [hconn.connectedComponentIn hx₀] using
    net.isLocallyGenericallyAdmissibleOn_connectedComponentIn_of_analytic hnet orient hΩ hr
      hx₀ hadm₀

/-- Global analytic propagation (`Remark 3`). -/
theorem isGenericallyAdmissible_of_analytic {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω) {r : ℕ}
    (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (hx₀ : x₀ ∈ Ω) (hadm₀ : net.IsExactlyAdmissibleAt orient x₀) :
    net.IsGenericallyAdmissible orient := by
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  have hr_le : ∀ x, (net.edgeJacobian orient x).rank ≤ r := fun x ↦ by_contra fun hnot ↦ by
    obtain ⟨rows, cols, hψx⟩ := (le_rank_iff_exists_submatrix_det_ne_zero
      (net.edgeJacobian orient x) (r + 1)).mp (Nat.lt_of_not_ge hnot)
    have hψ_an : AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ (StateCoord n) ↦
        ((net.edgeJacobian orient z).submatrix rows cols).det) Set.univ :=
      analyticOnNhd_matrix_det fun i j ↦ hnet.analyticOnNhd_edgeJacobian_entry orient
        (rows i) (cols j)
    have hzero_ψ : MeasureTheory.volume {z | ((net.edgeJacobian orient z).submatrix rows
        cols).det = 0} = 0 := by
      simpa using hψ_an.measure_setOf_eq_zero (μ := MeasureTheory.volume) isPreconnected_univ
        ⟨x, Set.mem_univ x, hψx⟩
    obtain ⟨y, hyΩ, hy_not⟩ := Set.not_subset.mp fun hsub ↦ (hΩ.measure_pos MeasureTheory.volume
      ⟨x₀, hx₀⟩).not_ge ((MeasureTheory.measure_mono hsub).trans_eq hzero_ψ)
    have hle := (le_rank_iff_exists_submatrix_det_ne_zero (net.edgeJacobian orient y) (r + 1)).mpr
      ⟨rows, cols, fun h ↦ hy_not h⟩; rw [hr y hyΩ] at hle; omega
  obtain ⟨φ, hφ_an, hφ₀, hφ_rk⟩ :=
    exists_analytic_minor_of_isExactlyAdmissibleAt hnet orient (hr x₀ hx₀) hadm₀
  rw [isGenericallyAdmissible_iff, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_
    (hφ_an.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, Set.mem_univ x₀, hφ₀⟩)
  intro x hnot; refine ⟨Set.mem_univ x, by_contra fun hφx ↦ hnot ?_⟩
  rw [net.isExactlyAdmissibleAt_iff_rank_eq orient x]; have h1 := hφ_rk x hφx
  have h2 : (net.liftMatrix orient x).rank ≤ (net.edgeJacobian orient x).rank := by
    rw [liftMatrix_def]; exact Matrix.rank_mul_le_left _ _
  have h3 := hr_le x; omega

/-- Regional analytic propagation without connectedness (`Remark 3`). -/
theorem isLocallyGenericallyAdmissibleOn_of_analytic {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω) {r : ℕ}
    (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (hx₀ : x₀ ∈ Ω) (hadm₀ : net.IsExactlyAdmissibleAt orient x₀) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω :=
  (net.isGenericallyAdmissible_of_analytic hnet orient hΩ hr hx₀
    hadm₀).isLocallyGenericallyAdmissibleOn Ω

/-- Equivalence between local generic admissibility on a nonempty constant-rank open set `Ω` and
global generic admissibility for real-analytic networks (`Remark 3`). -/
theorem isLocallyGenericallyAdmissibleOn_iff_isGenericallyAdmissible_of_analytic
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {r : ℕ}
    (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) :
    net.IsLocallyGenericallyAdmissibleOn orient Ω ↔ net.IsGenericallyAdmissible orient := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isLocallyGenericallyAdmissibleOn Ω⟩
  have : Filter.NeBot (MeasureTheory.ae (MeasureTheory.volume.restrict Ω)) :=
    MeasureTheory.ae_neBot.mpr
      (mt MeasureTheory.Measure.restrict_eq_zero.mp (hΩ.measure_pos MeasureTheory.volume hne).ne')
  obtain ⟨x₀, hx₀, hadm₀⟩ := ((MeasureTheory.ae_restrict_mem hΩ.measurableSet).and h).exists
  exact net.isGenericallyAdmissible_of_analytic hnet orient hΩ hr hx₀ hadm₀

/-- **Counterexample to converse analytic propagation**: 2-agent real-analytic control-affine
network on `Fin 2` (`0 - 1`, `d = 1`) with `f_i = 0`, `G_i(x_i) = [x_i]`, `h_i(x_i) = x_i`. -/
noncomputable def remark3CounterexampleNetwork :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  drift _ _ := 0; inputMat _ xi := Matrix.of fun _ _ ↦ xi 0; outputMap _ xi := xi

/-- Oriented path graph `0 - 1` on `Fin 2` for `remark3CounterexampleNetwork`. -/
def remark3CounterexampleOrientation : GraphOrientation (⊤ : SimpleGraph (Fin 2)) Unit where
  src _ := 0; tgt _ := 1; adj _ := by decide
  bij := ⟨fun a b _ ↦ Subsingleton.elim a b, fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp he
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact ⟨(), rfl⟩ | exact ⟨(), Subtype.ext Sym2.eq_swap⟩⟩

private theorem remark3CounterexampleNetwork_isAnalytic :
    remark3CounterexampleNetwork.IsAnalytic := by
  rw [ControlAffineNetwork.isAnalytic_iff_entrywise]
  refine ⟨fun _ ↦ analyticOnNhd_const, fun _ r c ↦ ?_, fun _ ↦
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).analyticOnNhd Set.univ⟩
  fin_cases r; fin_cases c
  exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).analyticOnNhd _

private theorem remark3Counterexample_edgeJacobian_apply
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    remark3CounterexampleNetwork.edgeJacobian remark3CounterexampleOrientation x ((), 0)
        ⟨0, 0⟩ = -1 ∧
      remark3CounterexampleNetwork.edgeJacobian remark3CounterexampleOrientation x ((), 0)
        ⟨1, 0⟩ = 1 := by
  have hf : ∀ i : Fin 2, fderiv ℝ (remark3CounterexampleNetwork.outputMap i) (agentState x i) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun _ ↦
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.fderiv
  have hsrc : remark3CounterexampleOrientation.incidenceMatrix 0 () = -1 :=
    remark3CounterexampleOrientation.incidenceMatrix_src ()
  have htgt : remark3CounterexampleOrientation.incidenceMatrix 1 () = 1 :=
    remark3CounterexampleOrientation.incidenceMatrix_tgt ()
  rw [remark3CounterexampleNetwork.edgeJacobian_eq_mul remark3CounterexampleOrientation
    (remark3CounterexampleNetwork_isAnalytic.differentiableOutputAt x)]
  constructor <;> rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one]
  · simp [GraphOrientation.edgeDisagreementMat_apply, hsrc, agentOutputJacobian_apply, hf]
  · simp [GraphOrientation.edgeDisagreementMat_apply, htgt, agentOutputJacobian_apply, hf]

private theorem remark3Counterexample_rank_edgeJacobian
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    (remark3CounterexampleNetwork.edgeJacobian remark3CounterexampleOrientation x).rank = 1 :=
  le_antisymm ((Matrix.rank_le_card_height _).trans_eq (by simp))
    ((le_rank_iff_exists_submatrix_det_ne_zero _ 1).mpr ⟨fun _ ↦ ((), 0), fun _ ↦ ⟨1, 0⟩, by
      simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply,
        (remark3Counterexample_edgeJacobian_apply x).2]; norm_num⟩)

private theorem remark3Counterexample_liftMatrix_apply
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    remark3CounterexampleNetwork.liftMatrix remark3CounterexampleOrientation x ((), 0)
        ⟨0, 0⟩ = -x ⟨0, 0⟩ ∧
      remark3CounterexampleNetwork.liftMatrix remark3CounterexampleOrientation x ((), 0)
        ⟨1, 0⟩ = x ⟨1, 0⟩ := by
  have hJ := remark3Counterexample_edgeJacobian_apply x
  constructor <;> (rw [liftMatrix_def, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one, hJ.1, hJ.2]; simp [remark3CounterexampleNetwork])

/-- Converse analytic propagation counterexample on `Ω = Set.univ`. -/
theorem remark3_converse_counterexample :
    remark3CounterexampleNetwork.IsAnalytic ∧
      remark3CounterexampleNetwork.HasConstantRankNeighborhood
        remark3CounterexampleOrientation Set.univ ∧
      remark3CounterexampleNetwork.IsLocallyGenericallyAdmissibleOn
        remark3CounterexampleOrientation Set.univ ∧
      remark3CounterexampleNetwork.IsGenericallyAdmissible remark3CounterexampleOrientation ∧
      (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
        remark3CounterexampleNetwork.agreementManifold remark3CounterexampleOrientation ∧
      ¬ remark3CounterexampleNetwork.IsExactlyAdmissibleAt remark3CounterexampleOrientation 0 ∧
      ¬ remark3CounterexampleNetwork.IsExactlyAdmissibleOn
          remark3CounterexampleOrientation Set.univ := by
  let x₁ : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := WithLp.toLp 2 fun _ ↦ 1
  have hadm₁ : remark3CounterexampleNetwork.IsExactlyAdmissibleAt
      remark3CounterexampleOrientation x₁ := by
    rw [remark3CounterexampleNetwork.isExactlyAdmissibleAt_iff_rank_eq,
      remark3Counterexample_rank_edgeJacobian x₁]
    exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq (by simp))
      ((le_rank_iff_exists_submatrix_det_ne_zero _ 1).mpr ⟨fun _ ↦ ((), 0), fun _ ↦ ⟨1, 0⟩, by
        simp [(remark3Counterexample_liftMatrix_apply x₁).2, x₁]⟩)
  have hLocGen := remark3CounterexampleNetwork.isLocallyGenericallyAdmissibleOn_of_analytic
    remark3CounterexampleNetwork_isAnalytic remark3CounterexampleOrientation isOpen_univ
    (fun x _ ↦ remark3Counterexample_rank_edgeJacobian x) (Set.mem_univ x₁) hadm₁
  have hNotAt0 : ¬ remark3CounterexampleNetwork.IsExactlyAdmissibleAt
      remark3CounterexampleOrientation 0 := by
    have hA0 :
        remark3CounterexampleNetwork.liftMatrix remark3CounterexampleOrientation 0 = 0 := by
      ext ⟨e, k⟩ ⟨i, r⟩; fin_cases e; fin_cases k; fin_cases i <;> fin_cases r <;>
        simp [remark3Counterexample_liftMatrix_apply]
    rw [remark3CounterexampleNetwork.isExactlyAdmissibleAt_iff_rank_eq,
      remark3Counterexample_rank_edgeJacobian 0, hA0, Matrix.rank_zero]
    exact Nat.zero_ne_add_one 0
  exact ⟨remark3CounterexampleNetwork_isAnalytic, ⟨isOpen_univ, Set.subset_univ _, 1,
      fun x _ ↦ remark3Counterexample_rank_edgeJacobian x⟩, hLocGen,
    (remark3CounterexampleNetwork.isLocallyGenericallyAdmissibleOn_univ_iff _).mp hLocGen,
    by rw [mem_agreementManifold_iff]; ext ⟨e, k⟩; fin_cases e; fin_cases k
       simp [remark3CounterexampleNetwork, remark3CounterexampleOrientation],
    hNotAt0, fun hOn ↦ hNotAt0 (hOn 0 (Set.mem_univ 0))⟩

/-- Openness of the exact-admissibility locus on a constant-rank region `Ω`. -/
theorem isOpen_setOf_isExactlyAdmissibleAt_of_analytic
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hΩ : IsOpen Ω) {r : ℕ} (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) :
    IsOpen {x ∈ Ω | net.IsExactlyAdmissibleAt orient x} := by
  rw [isOpen_iff_mem_nhds]; rintro x ⟨hxΩ, hadm⟩
  obtain ⟨U, hU, hxU, hUΩ, hUadm⟩ :=
    net.exists_isOpen_isExactlyAdmissibleOn_of_analytic hnet orient hΩ hr hxΩ hadm
  exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy ↦ ⟨hUΩ hy, hUadm y hy⟩

/-- Sharp Remark 3 converse under constant rank of both `J(x)` and `A(x)`. -/
theorem isExactlyAdmissibleOn_iff_isLocallyGenericallyAdmissibleOn_of_constant_rank_liftMatrix
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {r rA : ℕ} (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r)
    (hrA : ∀ x ∈ Ω, (net.liftMatrix orient x).rank = rA) :
    net.IsExactlyAdmissibleOn orient Ω ↔ net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  refine ⟨fun h ↦ (isLocallyGenericallyAdmissibleOn_iff _ _ _).mpr
    ((MeasureTheory.ae_restrict_iff' hΩ.measurableSet).mpr (Filter.Eventually.of_forall h)),
    fun h ↦ ?_⟩
  have : Filter.NeBot (MeasureTheory.ae (MeasureTheory.volume.restrict Ω)) :=
    MeasureTheory.ae_neBot.mpr
      (mt MeasureTheory.Measure.restrict_eq_zero.mp (hΩ.measure_pos MeasureTheory.volume hne).ne')
  obtain ⟨x₀, hx₀, hadm₀⟩ := ((MeasureTheory.ae_restrict_mem hΩ.measurableSet).and h).exists
  have hAr : rA = r := (hrA x₀ hx₀).symm.trans <|
    ((net.isExactlyAdmissibleAt_iff_rank_eq orient x₀).mp hadm₀).trans (hr x₀ hx₀)
  exact fun x hx ↦
    (net.isExactlyAdmissibleAt_iff_rank_eq orient x).mpr (by rw [hrA x hx, hr x hx, hAr])

/-- **Smooth vs. analytic separation for Remark 3**: 2-agent `C^\infty` control-affine network on
`Fin 2` (`0 - 1`, `d = 1`) with `f_i = 0`, `G_0 = 0`, `G_1(x_1) = [\psi(2 - x_1)]` via
`Real.smoothTransition`, `h_0(x_0) = 0`, and `h_1(x_1) = x_1`. -/
noncomputable def remark3SmoothSeparationNetwork :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  drift _ _ := 0
  inputMat i xi := Matrix.of fun _ _ ↦ if i = 0 then 0 else Real.smoothTransition (2 - xi 0)
  outputMap i xi := if i = 0 then 0 else xi

/-- Smooth (`C^\infty`) separation for Remark 3: `remark3SmoothSeparationNetwork` satisfies
Assumption 1 on the open neighborhood `Ω = {x | x_1 < 1}` of `\mathcal{A} = {x | x_1 = 0}`
(as well as on `ℝ^2`) and is exactly (hence locally generically) admissible on `Ω`, yet fails
generic admissibility on `ℝ^2` because `A(x) = 0` on `{x | 2 < x_1}`. -/
theorem remark3_smooth_separation :
    let net := remark3SmoothSeparationNetwork
    let orient := remark3CounterexampleOrientation
    let Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) := {x | x ⟨1, 0⟩ < 1}
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (net.drift i) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun xi ↦ euclidCLM (net.inputMat i xi)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (net.outputMap i)) ∧
      net.HasConstantRankNeighborhood orient Ω ∧
      net.HasConstantRankNeighborhood orient Set.univ ∧
      IsOpen Ω ∧ Ω.Nonempty ∧
      net.IsExactlyAdmissibleOn orient Ω ∧
      net.IsLocallyGenericallyAdmissibleOn orient Ω ∧
      ¬ net.IsGenericallyAdmissible orient := by
  let net := remark3SmoothSeparationNetwork
  let orient := remark3CounterexampleOrientation
  let Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) := {x | x ⟨1, 0⟩ < 1}
  have hsmooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (net.drift i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun xi ↦ euclidCLM (net.inputMat i xi)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (net.outputMap i) := fun i ↦ by
    refine ⟨contDiff_const, ?_, ?_⟩
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · have h0 : (fun xi : EuclideanSpace ℝ (Fin 1) ↦ euclidCLM (net.inputMat 0 xi)) =
            fun _ ↦ 0 := by
          funext xi; ext v r
          simp [net, remark3SmoothSeparationNetwork, Matrix.mulVec, dotProduct]
        rw [h0]; exact contDiff_const
      · let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        let I1 := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
        have h1 : (fun xi : EuclideanSpace ℝ (Fin 1) ↦ euclidCLM (net.inputMat 1 xi)) =
            fun xi ↦ Real.smoothTransition (2 - p0 xi) • I1 := by
          funext xi; ext v r; obtain rfl := Fin.eq_zero r
          simp [net, remark3SmoothSeparationNetwork, p0, I1, Matrix.mulVec, dotProduct]
        rw [h1]
        exact (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub p0.contDiff)).smul contDiff_const
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin 1) ↦
          (0 : EuclideanSpace ℝ (Fin 1)))
        exact contDiff_const
      · change ContDiff ℝ (⊤ : ℕ∞) (fun xi : EuclideanSpace ℝ (Fin 1) ↦ xi)
        exact contDiff_id
  have hJ (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      net.edgeJacobian orient x ((), 0) ⟨0, 0⟩ = 0 ∧
      net.edgeJacobian orient x ((), 0) ⟨1, 0⟩ = 1 := by
    have h0 : fderiv ℝ (net.outputMap 0) (agentState x 0) = 0 := by
      simp [net, remark3SmoothSeparationNetwork]
    have h1 : fderiv ℝ (net.outputMap 1) (agentState x 1) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      simp [net, remark3SmoothSeparationNetwork]
    have hsrc : orient.incidenceMatrix 0 () = -1 := orient.incidenceMatrix_src ()
    have htgt : orient.incidenceMatrix 1 () = 1 := orient.incidenceMatrix_tgt ()
    rw [net.edgeJacobian_eq_mul orient fun i ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        [exact differentiableAt_const _; exact differentiableAt_id]]
    constructor <;> rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    · simp [GraphOrientation.edgeDisagreementMat_apply, hsrc, agentOutputJacobian_apply, h0]
    · simp [GraphOrientation.edgeDisagreementMat_apply, htgt, agentOutputJacobian_apply, h1]
  have hJ_rank (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      (net.edgeJacobian orient x).rank = 1 :=
    le_antisymm ((Matrix.rank_le_card_height _).trans_eq (by simp))
      ((le_rank_iff_exists_submatrix_det_ne_zero _ 1).mpr ⟨fun _ ↦ ((), 0), fun _ ↦ ⟨1, 0⟩, by
        simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply, (hJ x).2]
        norm_num⟩)
  have hΩ : IsOpen Ω :=
    isOpen_Iio.preimage (EuclideanSpace.proj (⟨1, 0⟩ : StateCoord (fun _ : Fin 2 ↦ 1))).continuous
  have hΩne : Ω.Nonempty := ⟨0, by change (0 : ℝ) < 1; norm_num⟩
  have hAΩ : net.agreementManifold orient ⊆ Ω := fun x hx ↦ by
    have hmem := (net.mem_agreementManifold_iff orient x).mp hx
    have hval := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 1) ↦ z ((), 0)) hmem
    have hsrc : orient.src () = 0 := rfl
    have htgt : orient.tgt () = 1 := rfl
    have h0 : x ⟨1, 0⟩ = 0 := by
      simpa [net, remark3SmoothSeparationNetwork, hsrc, htgt] using hval
    change x ⟨1, 0⟩ < 1; linarith
  have hCrΩ : net.HasConstantRankNeighborhood orient Ω := ⟨hΩ, hAΩ, 1, fun x _ ↦ hJ_rank x⟩
  have hCr : net.HasConstantRankNeighborhood orient Set.univ :=
    ⟨isOpen_univ, Set.subset_univ _, 1, fun x _ ↦ hJ_rank x⟩
  have hA (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      net.liftMatrix orient x ((), 0) ⟨0, 0⟩ = 0 ∧
      net.liftMatrix orient x ((), 0) ⟨1, 0⟩ = Real.smoothTransition (2 - x ⟨1, 0⟩) := by
    constructor <;>
    · rw [liftMatrix_def, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.sum_univ_one, (hJ x).1, (hJ x).2]
      simp [net, remark3SmoothSeparationNetwork]
  have hAdmOn : net.IsExactlyAdmissibleOn orient Ω := fun x hx ↦ by
    rw [net.isExactlyAdmissibleAt_iff_rank_eq orient x, hJ_rank x]
    exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq (by simp))
      ((le_rank_iff_exists_submatrix_det_ne_zero _ 1).mpr ⟨fun _ ↦ ((), 0), fun _ ↦ ⟨1, 0⟩, by
        have hge : (1 : ℝ) ≤ 2 - x ⟨1, 0⟩ := by change x ⟨1, 0⟩ < 1 at hx; linarith
        simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply, (hA x).2,
          Real.smoothTransition.one_of_one_le hge]
        norm_num⟩)
  have hLocGen : net.IsLocallyGenericallyAdmissibleOn orient Ω :=
    (isLocallyGenericallyAdmissibleOn_iff _ _ _).mpr
      ((MeasureTheory.ae_restrict_iff' hΩ.measurableSet).mpr (Filter.Eventually.of_forall hAdmOn))
  have hNotGen : ¬ net.IsGenericallyAdmissible orient := fun hgen ↦ by
    let U₀ : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) := {x | 2 < x ⟨1, 0⟩}
    have hU₀ : IsOpen U₀ := isOpen_Ioi.preimage
      (EuclideanSpace.proj (⟨1, 0⟩ : StateCoord (fun _ : Fin 2 ↦ 1))).continuous
    have hU₀ne : U₀.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ 3, by change (2 : ℝ) < 3; norm_num⟩
    have hsub : U₀ ⊆ {x | ¬ net.IsExactlyAdmissibleAt orient x} := fun x hx hadm ↦ by
      have hle : 2 - x ⟨1, 0⟩ ≤ 0 := by change 2 < x ⟨1, 0⟩ at hx; linarith
      have hA0 : net.liftMatrix orient x = 0 := by
        ext ⟨e, k⟩ ⟨i, r⟩; fin_cases e; fin_cases k; fin_cases i <;> fin_cases r
        · exact (hA x).1
        · exact (hA x).2.trans (Real.smoothTransition.zero_of_nonpos hle)
      rw [net.isExactlyAdmissibleAt_iff_rank_eq orient x, hJ_rank x, hA0, Matrix.rank_zero] at hadm
      exact Nat.zero_ne_add_one 0 hadm
    exact (hU₀.measure_pos MeasureTheory.volume hU₀ne).not_ge
      ((MeasureTheory.measure_mono hsub).trans_eq (MeasureTheory.ae_iff.mp hgen))
  exact ⟨hsmooth, hCrΩ, hCr, hΩ, hΩne, hAdmOn, hLocGen, hNotGen⟩

/-- Under exact admissibility at `x`, `u^\star(x)` is a feasible lift
(`\label{lem:realize_edge_flow}`). -/
theorem isFeasibleLift_modelController_of_isExactlyAdmissibleAt [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} (hadm : net.IsExactlyAdmissibleAt orient x) :
    net.IsFeasibleLift orient x (net.modelController orient x) :=
  net.isFeasibleLift_modelController_of_mem_range orient <| by
    rw [(net.isExactlyAdmissibleAt_iff orient x).mp hadm, liftRhs_def]
    exact Submodule.sub_mem _ (net.desiredEdgeVelocity_mem_edgeTangentSubspace orient x)
      ⟨net.stackedDrift x, rfl⟩

/-- **Edge-flow realization**: under exact admissibility, `\dot z(t) = -\Pi(x(t)) F(x(t))`. -/
theorem realize_edge_flow [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {S : Set ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) S)
    {t : ℝ} (ht : t ∈ S) (hdiff : net.DifferentiableOutputAt (x t))
    (hadm : net.IsExactlyAdmissibleAt orient (x t)) :
    HasDerivAt (fun s ↦ net.edgeMap orient (x s)) (net.desiredEdgeVelocity orient (x t)) t := by
  have hfeas := net.isFeasibleLift_modelController_of_isExactlyAdmissibleAt orient hadm
  rw [isFeasibleLift_iff] at hfeas
  simpa only [← liftMatrix_def, hfeas, liftRhs_def, add_sub_cancel] using
    net.hasDerivAt_edgeMap_trajectory orient htraj ht hdiff

/-- Edge-space quadratic Lyapunov function `V_e(z) := \tfrac{1}{2} ‖z‖^2`. -/
noncomputable def edgeLyapunov {E : Type*} [Fintype E] {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : ℝ := (1 / 2 : ℝ) * ‖z‖ ^ 2
theorem edgeLyapunov_def {E : Type*} [Fintype E] {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : edgeLyapunov z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl
@[simp, grind =] theorem edgeLyapunov_apply {E : Type*} [Fintype E] {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : edgeLyapunov z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl
theorem edgeLyapunov_nonneg {E : Type*} [Fintype E] {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : 0 ≤ edgeLyapunov z :=
  mul_nonneg (by norm_num) (sq_nonneg _)
theorem edgeLyapunov_eq_zero_iff {E : Type*} [Fintype E] {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : edgeLyapunov z = 0 ↔ z = 0 := by
  rw [edgeLyapunov_apply]; simp [norm_eq_zero]

/-- Unconditional Lyapunov dissipation `\dot V_e(z(t)) = -‖\Pi(x(t)) z(t)‖^2`. -/
theorem hasDerivAt_edgeLyapunov_modelController_general [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {S : Set ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) S)
    {t : ℝ} (ht : t ∈ S) (hdiff : net.DifferentiableOutputAt (x t))
    (hadm : net.IsExactlyAdmissibleAt orient (x t)) :
    HasDerivAt (fun s ↦ edgeLyapunov (net.edgeMap orient (x s)))
      (-‖euclidLin (net.edgeOrthProjector orient (x t)) (net.edgeMap orient (x t))‖ ^ 2) t := by
  have hproj : ⟪net.edgeMap orient (x t),
      euclidLin (net.edgeOrthProjector orient (x t)) (net.edgeMap orient (x t))⟫_ℝ =
      ‖euclidLin (net.edgeOrthProjector orient (x t)) (net.edgeMap orient (x t))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← net.edgeOrthProjector_mul_self orient (x t),
      euclidLin_mul_apply, inner_euclidLin_right, net.transpose_edgeOrthProjector orient (x t),
      ← euclidLin_mul_apply, net.edgeOrthProjector_mul_self orient (x t)]
  simpa only [edgeLyapunov_apply, show (1 / 2 : ℝ) * (2 * ⟪net.edgeMap orient (x t),
    net.desiredEdgeVelocity orient (x t)⟫_ℝ) = -‖euclidLin (net.edgeOrthProjector orient
      (x t)) (net.edgeMap orient (x t))‖ ^ 2 by
        rw [desiredEdgeVelocity_def, inner_neg_right, hproj]; ring]
    using (net.realize_edge_flow orient htraj ht hdiff hadm).norm_sq.const_mul (1 / 2 : ℝ)

/-- Instantaneous Lyapunov dissipation `\dot V_e(z(t)) = -2 V_e(z(t))` under tangency. -/
theorem hasDerivAt_edgeLyapunov_modelController [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {S : Set ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) S)
    {t : ℝ} (ht : t ∈ S) (hdiff : net.DifferentiableOutputAt (x t))
    (hadm : net.IsExactlyAdmissibleAt orient (x t))
    (htan : net.edgeMap orient (x t) ∈ net.edgeTangentSubspace orient (x t)) :
    HasDerivAt (fun s ↦ edgeLyapunov (net.edgeMap orient (x s)))
      (-2 * edgeLyapunov (net.edgeMap orient (x t))) t := by
  have hgen := net.hasDerivAt_edgeLyapunov_modelController_general orient htraj ht hdiff hadm
  rw [(net.euclidLin_edgeOrthProjector_eq_self_iff orient (x t)
    (net.edgeMap orient (x t))).mpr htan] at hgen
  simpa only [edgeLyapunov_apply, show -(‖net.edgeMap orient (x t)‖ ^ 2) =
    -2 * ((1 / 2 : ℝ) * ‖net.edgeMap orient (x t)‖ ^ 2) by ring] using hgen

/-- Exponential norm decay `‖z(t)‖ = e^{-(t - t₀)} ‖z(t₀)‖` under tangency. -/
theorem norm_edgeMap_modelController_eq [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀))
    (hdiff : ∀ t ∈ Set.Ici t₀, net.DifferentiableOutputAt (x t))
    (hadm : ∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t))
    (htan : ∀ t ∈ Set.Ici t₀, net.edgeMap orient (x t) ∈ net.edgeTangentSubspace orient (x t))
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖net.edgeMap orient (x t)‖ = Real.exp (-(t - t₀)) * ‖net.edgeMap orient (x t₀)‖ := by
  let V s := edgeLyapunov (net.edgeMap orient (x s)); let W s := Real.exp (2 * (s - t₀)) * V s
  have hW : ∀ s ∈ Set.Ici t₀, HasDerivAt W 0 s := fun s hs ↦ by
    convert (by simpa using (((hasDerivAt_id s).sub_const t₀).const_mul (2 : ℝ)).exp :
      HasDerivAt (fun u ↦ Real.exp (2 * (u - t₀))) (Real.exp (2 * (s - t₀)) * 2) s).mul
      (net.hasDerivAt_edgeLyapunov_modelController orient htraj hs
        (hdiff s hs) (hadm s hs) (htan s hs)) using 1; ring
  have hW_const : W t = W t₀ := (convex_Ici t₀).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hW s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
      ext; simp only [zero_apply]
      exact (hW s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ s hs)) ht Set.self_mem_Ici
  have h2 : ‖net.edgeMap orient (x t)‖ ^ 2 =
      (Real.exp (-(t - t₀)) * ‖net.edgeMap orient (x t₀)‖) ^ 2 := by
    have hmul := congrArg (Real.exp (-2 * (t - t₀)) * ·) hW_const; dsimp only [W] at hmul
    rw [sub_self, mul_zero, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add,
      show -2 * (t - t₀) + 2 * (t - t₀) = 0 by ring, Real.exp_zero, one_mul] at hmul
    simp only [V, edgeLyapunov_apply] at hmul
    rw [show ‖net.edgeMap orient (x t)‖ ^ 2 = Real.exp (-2 * (t - t₀)) *
      ‖net.edgeMap orient (x t₀)‖ ^ 2 by linarith, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  nlinarith [norm_nonneg (net.edgeMap orient (x t)),
    mul_nonneg (Real.exp_pos (-(t - t₀))).le (norm_nonneg (net.edgeMap orient (x t₀)))]

private theorem tendsto_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (t₀ c : ℝ) :
    Filter.Tendsto (fun t ↦ c * Real.exp (-a * (t - t₀))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t ↦ a * (t - t₀)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop ha
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp <|
    (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun t ↦ (neg_mul a (t - t₀)).symm)

/-- Asymptotic output agreement `\lim_{t \to \infty} ‖F(x(t))‖ = 0` under tangency. -/
theorem reachesOutputAgreement_modelController [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀))
    (hdiff : ∀ t ∈ Set.Ici t₀, net.DifferentiableOutputAt (x t))
    (hadm : ∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t))
    (htan : ∀ t ∈ Set.Ici t₀, net.edgeMap orient (x t) ∈ net.edgeTangentSubspace orient (x t)) :
    net.ReachesOutputAgreement orient x :=
  (net.reachesOutputAgreement_iff orient x).mpr <|
    (tendsto_mul_exp_neg_mul one_pos t₀ ‖net.edgeMap orient (x t₀)‖).congr'
      ((Filter.eventually_ge_atTop t₀).mono fun t ht ↦ by
        dsimp only; rw [net.norm_edgeMap_modelController_eq orient htraj hdiff hadm htan ht,
          neg_one_mul, mul_comm])

/-- Local exponential state bound on a set `K` admitting metric regularity. -/
theorem infDist_agreementManifold_modelController_le [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {K : Set (EuclideanSpace ℝ (StateCoord n))} {C : ℝ}
    (hreg : ∀ y ∈ K, Metric.infDist y (net.agreementManifold orient) ≤ C * ‖net.edgeMap orient y‖)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ} (hK : ∀ t ∈ Set.Ici t₀, x t ∈ K)
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀))
    (hdiff : ∀ t ∈ Set.Ici t₀, net.DifferentiableOutputAt (x t))
    (hadm : ∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t))
    (htan : ∀ t ∈ Set.Ici t₀, net.edgeMap orient (x t) ∈ net.edgeTangentSubspace orient (x t))
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    Metric.infDist (x t) (net.agreementManifold orient) ≤
      (C * ‖net.edgeMap orient (x t₀)‖) * Real.exp (-(t - t₀)) := by
  have hnorm := net.norm_edgeMap_modelController_eq orient htraj hdiff hadm htan ht
  by_cases hzt : net.edgeMap orient (x t) = 0
  · rw [hzt, norm_zero] at hnorm
    simpa [hzt, (mul_eq_zero.mp hnorm.symm).resolve_left (Real.exp_pos _).ne'] using
      hreg (x t) (hK t ht)
  · have hC0 : 0 ≤ C := le_of_not_gt fun _ ↦ by
      nlinarith [Metric.infDist_nonneg.trans (hreg (x t) (hK t ht)), norm_pos_iff.mpr hzt]
    exact (hreg (x t) (hK t ht)).trans <|
      (mul_le_mul_of_nonneg_left hnorm.le hC0).trans_eq (by ring)

/-- Local convergence `\lim_{t \to \infty} \mathrm{dist}(x(t), \mathcal{A}) = 0`. -/
theorem tendsto_infDist_agreementManifold_modelController [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {K : Set (EuclideanSpace ℝ (StateCoord n))} {C : ℝ}
    (hreg : ∀ y ∈ K, Metric.infDist y (net.agreementManifold orient) ≤ C * ‖net.edgeMap orient y‖)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ} (hK : ∀ t ∈ Set.Ici t₀, x t ∈ K)
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) (Set.Ici t₀))
    (hdiff : ∀ t ∈ Set.Ici t₀, net.DifferentiableOutputAt (x t))
    (hadm : ∀ t ∈ Set.Ici t₀, net.IsExactlyAdmissibleAt orient (x t))
    (htan : ∀ t ∈ Set.Ici t₀, net.edgeMap orient (x t) ∈ net.edgeTangentSubspace orient (x t)) :
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (net.agreementManifold orient))
      Filter.atTop (nhds 0) := by
  have hlim := tendsto_mul_exp_neg_mul one_pos t₀ (C * ‖net.edgeMap orient (x t₀)‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [neg_one_mul] using hlim) (Filter.Eventually.of_forall fun _ ↦
      Metric.infDist_nonneg) ((Filter.eventually_ge_atTop t₀).mono fun _ ht ↦
      net.infDist_agreementManifold_modelController_le orient hreg hK htraj hdiff hadm htan ht)

end AdmissibilityAndLyapunov
end ControlAffineNetwork
end Papers.arxiv_2603_17129
