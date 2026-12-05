module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhibrata Mukhopadhyay, Sajid Ahmed,
   Mohamed-Slim Alouini, "MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing
   and Communication", arXiv:2606.11351 (v1), https://arxiv.org/abs/2606.11351v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.McCormick.QuadraticProgram
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_11351.SpectrahedronDesign

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# McCormick Relaxation, Sequential MJSAC Algorithm, and Complexity Analysis

This module formalizes the convex McCormick relaxation of the sequential MJSAC covariance design
subproblems, the sequential constellation-generation algorithm and its boundedness and subsequential
convergence properties, the directional beampattern mask and angular power conservation identity,
and the worst-case semidefinite programming (SDP) complexity analysis from Sections III and IV of
Mukhopadhyay, Ahmed, and Alouini, *MJSAC: McCormick Relaxation-based Waveform Design for Joint
Sensing and Communication* (`arXiv:2606.11351v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `mjsacMcCormickFeasible`, `mjsacMcCormickObjective`: feasible lifted spectrahedron and linearized
  objective for the `k`-th sequential MJSAC subproblem, with equivalence to
  `Optimization.quadMcCormickSet` and `Optimization.mccormickLinearObj`
  (`mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet`,
  `mjsacMcCormickObjective_eq_mccormickLinearObj`).
* `convex_mjsacMcCormickFeasible`, `isClosed_mjsacMcCormickFeasible`,
  `entry_mem_Icc_of_mem_mjsacMcCormickFeasible`, `isCompact_mjsacMcCormickFeasible`,
  `exists_isMaxOn_mjsacMcCormickObjective`, `exists_isMaxOn_mjsacMcCormickObjective_unit_trace`,
  `mem_frontier_of_isMaxOn_mjsacMcCormickObjective`: convexity, closedness, entrywise interval
  recovery, compactness, global attainment, and topological frontier attainment.
* `mjsacSeqExpandedObjective_le_of_isMaxOn_mjsacMcCormick`, `mjsacMcCormick_gap_le`,
  `isMaxOn_mjsacSeqObjective_of_isMaxOn_mjsacMcCormick_corners`: relaxation upper bound,
  `N ^ 2 * (β - α) ^ 2 / 4` approximation gap bound, and corner exactness.
* `IsMJSACIterates`, `mjsacConstellationSymbol`, `exists_isMJSACIterates`,
  `exists_isMJSACIterates_unit_trace`, `mjsacConstellationSymbol_posSemidef`,
  `transpose_synthWaveform_mjsacConstellationSymbol`,
  `frobenius_norm_sq_synthWaveform_mjsacConstellationSymbol_eq_one`,
  `beampattern_mjsacConstellationSymbol_sq_eq`, `mjsacIterates_bounded_and_tendsto_subseq`:
  sequential MJSAC iterate existence, waveform covariance and transmit power preservation,
  beampattern invariance across all `L` symbols, and boundedness/subsequential convergence.
* `direcBeampatternSupport`, `direcTargetMask`, `direcTargetMask_neg`,
  `integral_beampattern_arcsin_eq_two_mul_trace`: symmetric three-lobe directional target mask and
  angular power conservation `∫ u in (-1)..1, beampattern R (Real.arcsin u) = 2 * R.trace`.
* `sdpComplexity`, `mjsacSdpInnerPoly`, `mjsacExactConeInnerComplexity`,
  `mjsacSlackConeInnerComplexity`, `fanOmniComplexity`, `fanDirecComplexity`,
  `sdpComplexity_mjsac_paper_model`, `mjsacExactConeInnerComplexity_eq`,
  `mjsacExactConeInnerComplexity_le_paper_poly`,
  `mjsacSlackConeInnerComplexity_le_mul_paper_poly`, `mjsacComplexity_const_in_M_I₂`:
  worst-case SDP complexity bounds and independence from frame length `M` and transmission count.

## Source correspondence

* Section III (`\eqref{Eq:relax_McCormick}`, Algorithm 1, and convergence analysis):
  `mjsacMcCormickFeasible`, `mjsacMcCormickObjective`, `IsMJSACIterates`,
  `mjsacConstellationSymbol` (using `CFC.sqrt R` for the `L`-th symbol so that all `L`
  constellation symbols satisfy `S_i * S_i = Z_i` with `Z_L = R`), and
  `mjsacIterates_bounded_and_tendsto_subseq`.
* Section IV (Numerical Results and Complexity): `direcBeampatternSupport`, `direcTargetMask`,
  `integral_beampattern_arcsin_eq_two_mul_trace`, `sdpComplexity`, `mjsacSdpInnerPoly`,
  `mjsacExactConeInnerComplexity`, `mjsacSlackConeInnerComplexity`, `fanOmniComplexity`, and
  `fanDirecComplexity`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11351

open PaperLib
open scoped Matrix MatrixOrder

/-! ### McCormick Relaxation of the Sequential MJSAC Subproblem -/

/-- Lifted feasible set of matrix pairs `(Z, W)` for the McCormick relaxation of the sequential
MJSAC subproblem, requiring `Z ∈ beampatternSpectrahedron R` and entrywise membership of
`(Z i j, W i j)` in the univariate square McCormick envelope over `[α, β]`. -/
def mjsacMcCormickFeasible {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) :
    Set (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) :=
  {p | p.1 ∈ beampatternSpectrahedron R ∧
    ∀ i j : Fin N, Optimization.InSquareMcCormick α β (p.1 i j) (p.2 i j)}

theorem mjsacMcCormickFeasible_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) :
    mjsacMcCormickFeasible R α β =
      {p | p.1 ∈ beampatternSpectrahedron R ∧
        ∀ i j : Fin N, Optimization.InSquareMcCormick α β (p.1 i j) (p.2 i j)} :=
  rfl

@[simp, grind =]
theorem mem_mjsacMcCormickFeasible_iff {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ} :
    p ∈ mjsacMcCormickFeasible R α β ↔
      p.1 ∈ beampatternSpectrahedron R ∧
        ∀ i j : Fin N, Optimization.InSquareMcCormick α β (p.1 i j) (p.2 i j) :=
  Iff.rfl

/-- Linearized McCormick objective for the `k`-th sequential MJSAC subproblem given previous
iterates `prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def mjsacMcCormickObjective {N : ℕ} (k : ℕ) (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, p.2 i j) -
    (2 / (k : ℝ)) *
      ∑ i : Fin N, ∑ j : Fin N, (R i j + ∑ r : Fin (k - 1), prev r i j) * p.1 i j

theorem mjsacMcCormickObjective_def {N : ℕ} (k : ℕ) (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) :
    mjsacMcCormickObjective k R prev p =
      (∑ i : Fin N, ∑ j : Fin N, p.2 i j) -
        (2 / (k : ℝ)) *
          ∑ i : Fin N, ∑ j : Fin N, (R i j + ∑ r : Fin (k - 1), prev r i j) * p.1 i j :=
  rfl

private noncomputable def mjsacLinearWeight {N : ℕ} (k : ℕ) (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) : Fin N × Fin N → ℝ :=
  fun idx ↦ -(2 / (k : ℝ)) * (R idx.1 idx.2 + ∑ r : Fin (k - 1), prev r idx.1 idx.2)

private def mjsacProdHomeomorph (N : ℕ) :
    (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) ≃ₜ
      ((Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) where
  toFun p := (Function.uncurry p.1, Function.uncurry p.2)
  invFun q := (Function.curry q.1, Function.curry q.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun idx ↦ (continuous_apply idx.2).comp
      ((continuous_apply idx.1).comp continuous_fst)).prodMk
    (continuous_pi fun idx ↦ (continuous_apply idx.2).comp
      ((continuous_apply idx.1).comp continuous_snd))
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (i, j)).comp continuous_fst).prodMk
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (i, j)).comp continuous_snd)

private lemma isClosed_curry_preimage_spectrahedron {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℝ) :
    IsClosed (Function.curry ⁻¹' beampatternSpectrahedron R : Set (Fin N × Fin N → ℝ)) :=
  (isClosed_beampatternSpectrahedron R).preimage
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))

private lemma sum_mjsacLinearWeight_mul {N : ℕ} (k : ℕ) (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) :
    (∑ idx : Fin N × Fin N, mjsacLinearWeight k R prev idx * Function.uncurry Z idx) =
      -(2 / (k : ℝ)) *
        ∑ i : Fin N, ∑ j : Fin N, (R i j + ∑ r : Fin (k - 1), prev r i j) * Z i j := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin N,
      mjsacLinearWeight k R prev (i, j) * Function.uncurry Z (i, j) =
        -(2 / (k : ℝ)) * ((R i j + ∑ r : Fin (k - 1), prev r i j) * Z i j) := by
    intro i j
    have hunc : Function.uncurry Z (i, j) = Z i j := rfl
    dsimp [mjsacLinearWeight]
    rw [hunc]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

private lemma mjsacSeqExpandedObjective_eq_quadLinearObj {N : ℕ} (k : ℕ)
    (R : Matrix (Fin N) (Fin N) ℝ) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin N) ℝ) :
    mjsacSeqExpandedObjective k R prev Z =
      Optimization.quadLinearObj (mjsacLinearWeight k R prev) (Function.uncurry Z) := by
  rw [mjsacSeqExpandedObjective_def, Optimization.quadLinearObj_apply, sum_mjsacLinearWeight_mul]
  have hsq :
      (∑ idx : Fin N × Fin N, Function.uncurry Z idx ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, Z i j ^ 2 :=
    Fintype.sum_prod_type _
  rw [hsq]
  ring

private lemma mjsacMcCormickObjective_eq_linearWeight {N : ℕ} (k : ℕ)
    (R : Matrix (Fin N) (Fin N) ℝ) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) :
    mjsacMcCormickObjective k R prev p =
      Optimization.mccormickLinearObj (mjsacLinearWeight k R prev)
        (Function.uncurry p.1) (Function.uncurry p.2) := by
  rw [mjsacMcCormickObjective_def, Optimization.mccormickLinearObj_apply,
    sum_mjsacLinearWeight_mul]
  have hsum :
      (∑ idx : Fin N × Fin N, Function.uncurry p.2 idx) =
        ∑ i : Fin N, ∑ j : Fin N, p.2 i j :=
    Fintype.sum_prod_type _
  rw [hsum]
  ring

/-- Equivalence between membership in `mjsacMcCormickFeasible R α β` and membership in
`Optimization.quadMcCormickSet` indexed over `Fin N × Fin N`. -/
theorem mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ} :
    p ∈ mjsacMcCormickFeasible R α β ↔
      (Function.uncurry p.1, Function.uncurry p.2) ∈
        Optimization.quadMcCormickSet
          (Function.curry ⁻¹' beampatternSpectrahedron R)
          (fun _ : Fin N × Fin N ↦ α) (fun _ : Fin N × Fin N ↦ β) := by
  rw [mem_mjsacMcCormickFeasible_iff, Optimization.mem_quadMcCormickSet_iff]
  simp only [Prod.forall]
  rfl

/-- Exact agreement between `mjsacMcCormickObjective` and `Optimization.mccormickLinearObj`
indexed over `Fin N × Fin N`. -/
theorem mjsacMcCormickObjective_eq_mccormickLinearObj {N : ℕ} (k : ℕ)
    (R : Matrix (Fin N) (Fin N) ℝ) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) :
    mjsacMcCormickObjective k R prev p =
      Optimization.mccormickLinearObj
        (fun idx : Fin N × Fin N ↦
          -(2 / (k : ℝ)) * (R idx.1 idx.2 + ∑ r : Fin (k - 1), prev r idx.1 idx.2))
        (Function.uncurry p.1) (Function.uncurry p.2) :=
  mjsacMcCormickObjective_eq_linearWeight k R prev p

/-- `mjsacMcCormickFeasible R α β` is convex. -/
theorem convex_mjsacMcCormickFeasible {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) :
    Convex ℝ (mjsacMcCormickFeasible R α β) := by
  intro p hp q hq a b ha hb hab
  rw [mem_mjsacMcCormickFeasible_iff] at hp hq ⊢
  refine ⟨convex_beampatternSpectrahedron R hp.1 hq.1 ha hb hab, fun i j ↦ ?_⟩
  have hij : (a • (p.1 i j, p.2 i j) + b • (q.1 i j, q.2 i j)) ∈
      Optimization.squareMcCormickSet α β :=
    Optimization.convex_squareMcCormickSet α β
      ((Optimization.mem_squareMcCormickSet_iff _ _ _).mpr (hp.2 i j))
      ((Optimization.mem_squareMcCormickSet_iff _ _ _).mpr (hq.2 i j)) ha hb hab
  simpa only [Optimization.mem_squareMcCormickSet_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.smul_apply] using hij

/-- `mjsacMcCormickFeasible R α β` is closed in
`Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ`. -/
theorem isClosed_mjsacMcCormickFeasible {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) :
    IsClosed (mjsacMcCormickFeasible R α β) := by
  have hpre :
      mjsacMcCormickFeasible R α β =
        mjsacProdHomeomorph N ⁻¹'
          Optimization.quadMcCormickSet
            (Function.curry ⁻¹' beampatternSpectrahedron R)
            (fun _ : Fin N × Fin N ↦ α) (fun _ : Fin N × Fin N ↦ β) := by
    ext p
    exact mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet
  rw [hpre]
  exact (Optimization.isClosed_quadMcCormickSet (fun _ ↦ α) (fun _ ↦ β)
    (isClosed_curry_preimage_spectrahedron R)).preimage (mjsacProdHomeomorph N).continuous

/-- Automatic entrywise box and lifted-variable interval recovery for
`p ∈ mjsacMcCormickFeasible R α β` when `α < β`. -/
theorem entry_mem_Icc_of_mem_mjsacMcCormickFeasible {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ} (hαβ : α < β)
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ}
    (hp : p ∈ mjsacMcCormickFeasible R α β) (i j : Fin N) :
    p.1 i j ∈ Set.Icc α β ∧
      p.2 i j ∈ Set.Icc (min (α ^ 2) (min (α * β) (β ^ 2))) (max (α ^ 2) (β ^ 2)) := by
  have hq := mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet.mp hp
  exact Optimization.mem_Icc_of_mem_quadMcCormickSet (fun _ : Fin N × Fin N ↦ hαβ) hq (i, j)

/-- `mjsacMcCormickFeasible R α β` is compact whenever `α < β`. -/
theorem isCompact_mjsacMcCormickFeasible {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    {α β : ℝ} (hαβ : α < β) :
    IsCompact (mjsacMcCormickFeasible R α β) := by
  have hpre :
      mjsacMcCormickFeasible R α β =
        mjsacProdHomeomorph N ⁻¹'
          Optimization.quadMcCormickSet
            (Function.curry ⁻¹' beampatternSpectrahedron R)
            (fun _ : Fin N × Fin N ↦ α) (fun _ : Fin N × Fin N ↦ β) := by
    ext p
    exact mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet
  rw [hpre, (mjsacProdHomeomorph N).isCompact_preimage]
  exact Optimization.isCompact_quadMcCormickSet (fun _ : Fin N × Fin N ↦ hαβ)
    (isClosed_curry_preimage_spectrahedron R)

/-- Existence of a global maximizer for `mjsacMcCormickObjective k R prev` over
`mjsacMcCormickFeasible R α β` whenever `α < β`, `R` is positive semidefinite, and all entries of
`R` lie in `[α, β]`. -/
theorem exists_isMaxOn_mjsacMcCormickObjective {N k : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (hαβ : α < β) (hR : R.PosSemidef) (hbox : ∀ i j, α ≤ R i j ∧ R i j ≤ β) :
    ∃ p ∈ mjsacMcCormickFeasible R α β,
      IsMaxOn (mjsacMcCormickObjective k R prev) (mjsacMcCormickFeasible R α β) p := by
  obtain ⟨q, hq, hqmax⟩ :=
    Optimization.exists_isMaxOn_mccormickLinearObj (mjsacLinearWeight k R prev)
      (fun _ : Fin N × Fin N ↦ hαβ) (isClosed_curry_preimage_spectrahedron R)
      ⟨Function.uncurry R, self_mem_beampatternSpectrahedron hR,
        fun idx ↦ hbox idx.1 idx.2⟩
  refine ⟨(Function.curry q.1, Function.curry q.2), ?_, ?_⟩
  · exact mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet.mpr hq
  · intro p' hp'
    change mjsacMcCormickObjective k R prev p' ≤
      mjsacMcCormickObjective k R prev (Function.curry q.1, Function.curry q.2)
    rw [mjsacMcCormickObjective_eq_linearWeight, mjsacMcCormickObjective_eq_linearWeight]
    exact hqmax (mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet.mp hp')

/-- Existence of a global maximizer for `mjsacMcCormickObjective k R prev` over the unit-trace
box `[-1, 1]` whenever `R` is positive semidefinite with `R.trace = 1`. -/
theorem exists_isMaxOn_mjsacMcCormickObjective_unit_trace {N k : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (hR : R.PosSemidef) (htr : R.trace = 1) :
    ∃ p ∈ mjsacMcCormickFeasible R (-1) 1,
      IsMaxOn (mjsacMcCormickObjective k R prev) (mjsacMcCormickFeasible R (-1) 1) p := by
  have hbox : ∀ i j : Fin N, (-1 : ℝ) ≤ R i j ∧ R i j ≤ 1 := fun i j ↦
    abs_le.mp (abs_entry_le_one_of_mem_beampatternSpectrahedron
      (self_mem_beampatternSpectrahedron hR) htr i j)
  exact exists_isMaxOn_mjsacMcCormickObjective prev (by norm_num) hR hbox

/-- Every maximizer of `mjsacMcCormickObjective k R prev` over `mjsacMcCormickFeasible R α β`
lies on the topological frontier of `mjsacMcCormickFeasible R α β` whenever `N ≥ 1` and `α < β`. -/
theorem mem_frontier_of_isMaxOn_mjsacMcCormickObjective {N k : ℕ} (hN : N ≥ 1)
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ} (_hαβ : α < β)
    {prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ}
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ}
    (hp : p ∈ mjsacMcCormickFeasible R α β)
    (hmax : IsMaxOn (mjsacMcCormickObjective k R prev) (mjsacMcCormickFeasible R α β) p) :
    p ∈ frontier (mjsacMcCormickFeasible R α β) := by
  open scoped Matrix.Norms.Frobenius in
  let φ : (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) →L[ℝ] ℝ :=
    { toFun := mjsacMcCormickObjective k R prev
      map_add' := fun u v ↦ by
        simp only [mjsacMcCormickObjective_def, Prod.fst_add, Prod.snd_add, Matrix.add_apply,
          mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a u ↦ by
        simp only [mjsacMcCormickObjective_def, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        have h1 : (∑ i : Fin N, ∑ j : Fin N, a * u.2 i j) =
            a * ∑ i : Fin N, ∑ j : Fin N, u.2 i j := by
          simp_rw [← Finset.mul_sum]
        have h2 :
            (∑ i : Fin N, ∑ j : Fin N,
              (R i j + ∑ r : Fin (k - 1), prev r i j) * (a * u.1 i j)) =
              a * ∑ i : Fin N, ∑ j : Fin N,
                (R i j + ∑ r : Fin (k - 1), prev r i j) * u.1 i j := by
          have hpt : ∀ i j : Fin N,
              (R i j + ∑ r : Fin (k - 1), prev r i j) * (a * u.1 i j) =
                a * ((R i j + ∑ r : Fin (k - 1), prev r i j) * u.1 i j) :=
            fun i j ↦ by ring
          simp_rw [hpt, ← Finset.mul_sum]
        rw [h1, h2]
        ring
      cont := by
        have hfn :
            mjsacMcCormickObjective k R prev =
              fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ↦
                (∑ i : Fin N, ∑ j : Fin N, q.2 i j) -
                  (2 / (k : ℝ)) *
                    ∑ i : Fin N, ∑ j : Fin N,
                      (R i j + ∑ r : Fin (k - 1), prev r i j) * q.1 i j :=
          funext (mjsacMcCormickObjective_def k R prev)
        rw [hfn]
        fun_prop }
  have hφ : φ ≠ 0 := by
    intro h0
    have heval : φ (0, fun _ _ ↦ (1 : ℝ)) = 0 := by
      rw [h0]
      rfl
    simp only [φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      mjsacMcCormickObjective_def, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at heval
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  exact Optimization.mem_frontier_of_isMaxOn_continuousLinearMap hφ hp hmax

/-- Relaxation upper bound: the optimal value of `mjsacMcCormickObjective k R prev` over
`mjsacMcCormickFeasible R α β` dominates `mjsacSeqExpandedObjective k R prev Z` for every
`Z ∈ beampatternSpectrahedron R` whose entries lie in `[α, β]`. -/
theorem mjsacSeqExpandedObjective_le_of_isMaxOn_mjsacMcCormick {N k : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ}
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ}
    (_hp : p ∈ mjsacMcCormickFeasible R α β)
    (hmax : IsMaxOn (mjsacMcCormickObjective k R prev) (mjsacMcCormickFeasible R α β) p) :
    ∀ Z ∈ beampatternSpectrahedron R, (∀ i j, α ≤ Z i j ∧ Z i j ≤ β) →
      mjsacSeqExpandedObjective k R prev Z ≤ mjsacMcCormickObjective k R prev p := by
  intro Z hZ hbox
  rw [mjsacSeqExpandedObjective_eq_quadLinearObj, mjsacMcCormickObjective_eq_linearWeight]
  refine Optimization.quadLinearObj_le_of_isMaxOn_mccormickLinearObj
    (mjsacLinearWeight k R prev) (p := (Function.uncurry p.1, Function.uncurry p.2)) ?_
    (Function.uncurry Z)
    (show Function.uncurry Z ∈ Function.curry ⁻¹' beampatternSpectrahedron R from hZ)
    fun idx ↦ hbox idx.1 idx.2
  intro q hq
  change Optimization.mccormickLinearObj (mjsacLinearWeight k R prev) q.1 q.2 ≤
    Optimization.mccormickLinearObj (mjsacLinearWeight k R prev)
      (Function.uncurry p.1) (Function.uncurry p.2)
  have hle :
      mjsacMcCormickObjective k R prev (Function.curry q.1, Function.curry q.2) ≤
        mjsacMcCormickObjective k R prev p :=
    hmax ((mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet
      (p := (Function.curry q.1, Function.curry q.2))).mpr hq)
  rwa [mjsacMcCormickObjective_eq_linearWeight, mjsacMcCormickObjective_eq_linearWeight] at hle

/-- Worst-case overestimation gap certificate: for every `p ∈ mjsacMcCormickFeasible R α β`,
`mjsacMcCormickObjective k R prev p - mjsacSeqExpandedObjective k R prev p.1` is at most
`(N : ℝ) ^ 2 * (β - α) ^ 2 / 4`. -/
theorem mjsacMcCormick_gap_le {N : ℕ} (k : ℕ) {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ}
    (hp : p ∈ mjsacMcCormickFeasible R α β) :
    mjsacMcCormickObjective k R prev p - mjsacSeqExpandedObjective k R prev p.1 ≤
      (N : ℝ) ^ 2 * (β - α) ^ 2 / 4 := by
  rw [mjsacMcCormickObjective_eq_linearWeight, mjsacSeqExpandedObjective_eq_quadLinearObj]
  have hgap := Optimization.mccormickLinearObj_le_quadLinearObj_add
    (mjsacLinearWeight k R prev) (mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet.mp hp)
  have hsum : (∑ _idx : Fin N × Fin N, (β - α) ^ 2) = (N : ℝ) ^ 2 * (β - α) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hsum] at hgap
  linarith

/-- Corner exactness: if `p ∈ mjsacMcCormickFeasible R α β` maximizes
`mjsacMcCormickObjective k R prev` (`k ≥ 1`, `α ≤ β`) and every entry `p.1 i j` equals `α` or
`β`, then `p.2 i j = p.1 i j ^ 2` for all `i, j` and `p.1` globally maximizes
`mjsacSeqObjective R prev` over
`beampatternSpectrahedron R ∩ {Z | ∀ i j, α ≤ Z i j ∧ Z i j ≤ β}`. -/
theorem isMaxOn_mjsacSeqObjective_of_isMaxOn_mjsacMcCormick_corners {N k : ℕ} (hk : k ≥ 1)
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ} (hαβ : α ≤ β)
    {prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ}
    {p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ}
    (hp : p ∈ mjsacMcCormickFeasible R α β)
    (hmax : IsMaxOn (mjsacMcCormickObjective k R prev) (mjsacMcCormickFeasible R α β) p)
    (hcor : ∀ i j, p.1 i j = α ∨ p.1 i j = β) :
    (∀ i j, p.2 i j = p.1 i j ^ 2) ∧
      IsMaxOn (mjsacSeqObjective R prev)
        (beampatternSpectrahedron R ∩ {Z | ∀ i j, α ≤ Z i j ∧ Z i j ≤ β}) p.1 := by
  have hqmax :
      IsMaxOn (fun q ↦ Optimization.mccormickLinearObj (mjsacLinearWeight k R prev) q.1 q.2)
        (Optimization.quadMcCormickSet (Function.curry ⁻¹' beampatternSpectrahedron R)
          (fun _ : Fin N × Fin N ↦ α) (fun _ : Fin N × Fin N ↦ β))
        (Function.uncurry p.1, Function.uncurry p.2) := by
    intro q hq
    change Optimization.mccormickLinearObj (mjsacLinearWeight k R prev) q.1 q.2 ≤
      Optimization.mccormickLinearObj (mjsacLinearWeight k R prev)
        (Function.uncurry p.1) (Function.uncurry p.2)
    have hle :
        mjsacMcCormickObjective k R prev (Function.curry q.1, Function.curry q.2) ≤
          mjsacMcCormickObjective k R prev p :=
      hmax ((mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet
        (p := (Function.curry q.1, Function.curry q.2))).mpr hq)
    rwa [mjsacMcCormickObjective_eq_linearWeight, mjsacMcCormickObjective_eq_linearWeight] at hle
  obtain ⟨hsq, hquad⟩ :=
    Optimization.isMaxOn_quadLinearObj_of_isMaxOn_mccormickLinearObj_corners
      (mjsacLinearWeight k R prev) (fun _ : Fin N × Fin N ↦ hαβ)
      (mem_mjsacMcCormickFeasible_iff_mem_quadMcCormickSet.mp hp) hqmax
      (fun idx ↦ hcor idx.1 idx.2)
  refine ⟨fun i j ↦ hsq (i, j), fun Z hZ ↦ ?_⟩
  change mjsacSeqObjective R prev Z ≤ mjsacSeqObjective R prev p.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mjsacSeqObjective_eq_expanded hk R prev Z, mjsacSeqObjective_eq_expanded hk R prev p.1,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hk_pos,
    mjsacSeqExpandedObjective_eq_quadLinearObj, mjsacSeqExpandedObjective_eq_quadLinearObj]
  exact hquad ⟨hZ.1, fun idx ↦ hZ.2 idx.1 idx.2⟩

/-! ### Sequential MJSAC Algorithm and Subsequential Convergence -/

/-- Predicate asserting that `Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ` is a sequence of
optimal iterates generated by solving the McCormick-relaxed subproblem at each step `k`. -/
def IsMJSACIterates {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (L : ℕ)
    (Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ k : Fin (L - 1), ∃ W : Matrix (Fin N) (Fin N) ℝ,
    (Z k, W) ∈ mjsacMcCormickFeasible R α β ∧
      IsMaxOn
        (mjsacMcCormickObjective (k.1 + 1) R (fun r : Fin k.1 ↦ Z ⟨r.1, Nat.lt_trans r.2 k.2⟩))
        (mjsacMcCormickFeasible R α β) (Z k, W)

theorem isMJSACIterates_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (L : ℕ)
    (Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ) :
    IsMJSACIterates R α β L Z ↔
      ∀ k : Fin (L - 1), ∃ W : Matrix (Fin N) (Fin N) ℝ,
        (Z k, W) ∈ mjsacMcCormickFeasible R α β ∧
          IsMaxOn
            (mjsacMcCormickObjective (k.1 + 1) R
              (fun r : Fin k.1 ↦ Z ⟨r.1, Nat.lt_trans r.2 k.2⟩))
            (mjsacMcCormickFeasible R α β) (Z k, W) :=
  Iff.rfl

/-- Constellation symbol matrix `S_i` generated by the sequential MJSAC algorithm for `i : Fin L`,
taking `CFC.sqrt (Z i)` for `i < L - 1` and `CFC.sqrt R` for the final symbol `i = L - 1`. -/
noncomputable def mjsacConstellationSymbol {N L : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ) (i : Fin L) :
    Matrix (Fin N) (Fin N) ℝ :=
  if h : i.1 < L - 1 then CFC.sqrt (Z ⟨i.1, h⟩) else CFC.sqrt R

theorem mjsacConstellationSymbol_def {N L : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ) (i : Fin L) :
    mjsacConstellationSymbol R Z i =
      if h : i.1 < L - 1 then CFC.sqrt (Z ⟨i.1, h⟩) else CFC.sqrt R :=
  rfl

/-- Existence of a sequential MJSAC iterate family of length `L - 1` whenever `α < β`, `R` is
positive semidefinite, and all entries of `R` lie in `[α, β]`. -/
theorem exists_isMJSACIterates {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    (hαβ : α < β) (hR : R.PosSemidef) (hbox : ∀ i j, α ≤ R i j ∧ R i j ≤ β) (L : ℕ) :
    ∃ Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ, IsMJSACIterates R α β L Z := by
  classical
  let step : ∀ n : ℕ, (Fin n → Matrix (Fin N) (Fin N) ℝ) →
      Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ :=
    fun n prev ↦
      Classical.choose (exists_isMaxOn_mjsacMcCormickObjective (k := n + 1) prev hαβ hR hbox)
  have hstep : ∀ (n : ℕ) (prev : Fin n → Matrix (Fin N) (Fin N) ℝ),
      step n prev ∈ mjsacMcCormickFeasible R α β ∧
        IsMaxOn (mjsacMcCormickObjective (n + 1) R prev)
          (mjsacMcCormickFeasible R α β) (step n prev) :=
    fun n prev ↦
      Classical.choose_spec
        (exists_isMaxOn_mjsacMcCormickObjective (k := n + 1) prev hαβ hR hbox)
  let build : ∀ m : ℕ, Fin m → Matrix (Fin N) (Fin N) ℝ :=
    Nat.rec Fin.elim0 fun m prev ↦
      Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℝ) prev (step m prev).1
  let Zinf : ℕ → Matrix (Fin N) (Fin N) ℝ := fun n ↦ (step n (build n)).1
  have hbuild : ∀ (m : ℕ) (r : Fin m), build m r = Zinf r.1 := by
    intro m
    induction m with
    | zero =>
      intro r
      exact Fin.elim0 r
    | succ m ih =>
      intro r
      refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · change Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℝ)
          (build m) (step m (build m)).1 (Fin.last m) = Zinf m
        rw [Fin.snoc_last]
      · change Fin.snoc (α := fun _ ↦ Matrix (Fin N) (Fin N) ℝ)
          (build m) (step m (build m)).1 j.castSucc = Zinf j.1
        rw [Fin.snoc_castSucc, ih j]
  let Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ := fun k ↦ Zinf k.1
  refine ⟨Z, fun k ↦ ⟨(step k.1 (build k.1)).2, ?_⟩⟩
  have hprev :
      (fun r : Fin k.1 ↦ Z ⟨r.1, Nat.lt_trans r.2 k.2⟩) = build k.1 := by
    ext r i j
    exact congrFun (congrFun (hbuild k.1 r).symm i) j
  rw [hprev]
  exact hstep k.1 (build k.1)

/-- Existence of a sequential MJSAC iterate family of length `L - 1` over the unit-trace box
`[-1, 1]` whenever `R` is positive semidefinite with `R.trace = 1`. -/
theorem exists_isMJSACIterates_unit_trace {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) (htr : R.trace = 1) (L : ℕ) :
    ∃ Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ, IsMJSACIterates R (-1) 1 L Z := by
  have hbox : ∀ i j : Fin N, (-1 : ℝ) ≤ R i j ∧ R i j ≤ 1 := fun i j ↦
    abs_le.mp (abs_entry_le_one_of_mem_beampatternSpectrahedron
      (self_mem_beampatternSpectrahedron hR) htr i j)
  exact exists_isMJSACIterates (by norm_num) hR hbox L

private lemma mem_beampatternSpectrahedron_of_isMJSACIterates {N L : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ} {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (hZ : IsMJSACIterates R α β L Z) (k : Fin (L - 1)) :
    Z k ∈ beampatternSpectrahedron R := by
  obtain ⟨_, hmem, _⟩ := hZ k
  exact hmem.1

/-- Every constellation symbol `mjsacConstellationSymbol R Z i` is positive semidefinite. -/
theorem mjsacConstellationSymbol_posSemidef {N L : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    {α β : ℝ} {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (_hR : R.PosSemidef) (_hZ : IsMJSACIterates R α β L Z) (i : Fin L) :
    (mjsacConstellationSymbol R Z i).PosSemidef := by
  rw [mjsacConstellationSymbol_def]
  split_ifs
  · exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  · exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)

/-- For any sequential MJSAC iterate family `Z` and column-orthonormal spreading matrix `Φ`
(`Φᵀ * Φ = 1`), the synthesized waveform `synthWaveform Φ (mjsacConstellationSymbol R Z i)`
recovers the `i`-th covariance matrix `Z i` (for `i < L - 1`) or `R` (for `i = L - 1`). -/
theorem transpose_synthWaveform_mjsacConstellationSymbol {M N L : ℕ}
    {Φ : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) (hZ : IsMJSACIterates R α β L Z) (i : Fin L) :
    (synthWaveform Φ (mjsacConstellationSymbol R Z i))ᵀ *
        synthWaveform Φ (mjsacConstellationSymbol R Z i) =
      if h : i.1 < L - 1 then Z ⟨i.1, h⟩ else R := by
  rw [mjsacConstellationSymbol_def]
  split_ifs with h
  · exact transpose_synthWaveform_cfcSqrt_mul_self hΦ
      (mem_beampatternSpectrahedron_of_isMJSACIterates hZ ⟨i.1, h⟩).1
  · exact transpose_synthWaveform_cfcSqrt_mul_self hΦ hR

/-- Every synthesized MJSAC waveform `synthWaveform Φ (mjsacConstellationSymbol R Z i)` has unit
total transmit power when `Φᵀ * Φ = 1` and `R.trace = 1`. -/
theorem frobenius_norm_sq_synthWaveform_mjsacConstellationSymbol_eq_one {M N L : ℕ}
    {Φ : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) (htr : R.trace = 1)
    (hZ : IsMJSACIterates R α β L Z) (i : Fin L) :
    (open scoped Matrix.Norms.Frobenius in
      ‖synthWaveform Φ (mjsacConstellationSymbol R Z i)‖ ^ 2) = 1 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul,
    transpose_synthWaveform_mjsacConstellationSymbol hΦ hR hZ i]
  split_ifs with h
  · rw [trace_eq_of_mem_beampatternSpectrahedron
      (mem_beampatternSpectrahedron_of_isMJSACIterates hZ ⟨i.1, h⟩), htr]
  · exact htr

/-- Every constellation symbol `mjsacConstellationSymbol R Z i` generates the exact same radar
beampattern as `R` at every angle `θ`. -/
theorem beampattern_mjsacConstellationSymbol_sq_eq {N L : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) (hZ : IsMJSACIterates R α β L Z) (i : Fin L) (θ : ℝ) :
    beampattern (mjsacConstellationSymbol R Z i * mjsacConstellationSymbol R Z i) θ =
      beampattern R θ := by
  have hRsymm : R.IsSymm := by simpa [Matrix.IsSymm] using hR.isHermitian.eq
  rw [mjsacConstellationSymbol_def]
  split_ifs with h
  · have hmem := mem_beampatternSpectrahedron_of_isMJSACIterates hZ ⟨i.1, h⟩
    rw [CFC.sqrt_mul_sqrt_self _ hmem.1.nonneg]
    exact beampattern_eq_of_mem_beampatternSpectrahedron hRsymm hmem θ
  · rw [CFC.sqrt_mul_sqrt_self R hR.nonneg]

private def matHomeo (N : ℕ) : Matrix (Fin N) (Fin N) ℝ ≃ₜ (Fin N × Fin N → ℝ) where
  toFun Z := Function.uncurry Z
  invFun x := Function.curry x
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_pi fun idx ↦ (continuous_apply idx.2).comp (continuous_apply idx.1)
  continuous_invFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)

/-- Non-divergence and subsequential convergence of sequential MJSAC iterates: any sequence
`Z : ℕ → Matrix (Fin N) (Fin N) ℝ` in `beampatternSpectrahedron R` is uniformly bounded in
Frobenius norm and entrywise by `R.trace` and admits a subsequence converging to a limit in
`beampatternSpectrahedron R`. -/
theorem mjsacIterates_bounded_and_tendsto_subseq {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {Z : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hZ : ∀ k, Z k ∈ beampatternSpectrahedron R) :
    (∀ k, (open scoped Matrix.Norms.Frobenius in ‖Z k‖) ≤ R.trace) ∧
      (∀ k i j, |Z k i j| ≤ R.trace) ∧
      ∃ Z_lim ∈ beampatternSpectrahedron R, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Filter.Tendsto (Z ∘ φ) Filter.atTop (nhds Z_lim) := by
  refine ⟨fun k ↦ frobenius_norm_le_trace_of_mem_beampatternSpectrahedron (hZ k),
    fun k i j ↦ abs_entry_le_trace_of_mem_beampatternSpectrahedron (hZ k) i j, ?_⟩
  have hcomp : IsCompact (matHomeo N '' beampatternSpectrahedron R) :=
    (matHomeo N).isCompact_image.mpr (isCompact_beampatternSpectrahedron R)
  obtain ⟨x_lim, hx_lim, φ, hφ, htend⟩ :=
    hcomp.tendsto_subseq (fun k ↦ Set.mem_image_of_mem (matHomeo N) (hZ k))
  refine ⟨(matHomeo N).symm x_lim, ?_, φ, hφ, ?_⟩
  · rcases hx_lim with ⟨W, hW, rfl⟩
    exact hW
  · exact ((matHomeo N).continuous_symm.tendsto x_lim).comp htend

/-! ### Directional Target Beampattern Mask and Angular Power Conservation -/

/-- Three-lobe directional target beampattern support
`[-70°, -50°] ∪ [-10°, 10°] ∪ [50°, 70°]` in degrees. -/
def direcBeampatternSupport (θDeg : ℝ) : Prop :=
  (-70 ≤ θDeg ∧ θDeg ≤ -50) ∨ (-10 ≤ θDeg ∧ θDeg ≤ 10) ∨ (50 ≤ θDeg ∧ θDeg ≤ 70)

theorem direcBeampatternSupport_def (θDeg : ℝ) :
    direcBeampatternSupport θDeg =
      ((-70 ≤ θDeg ∧ θDeg ≤ -50) ∨ (-10 ≤ θDeg ∧ θDeg ≤ 10) ∨ (50 ≤ θDeg ∧ θDeg ≤ 70)) :=
  rfl

@[simp, grind =]
theorem direcBeampatternSupport_iff (θDeg : ℝ) :
    direcBeampatternSupport θDeg ↔
      (-70 ≤ θDeg ∧ θDeg ≤ -50) ∨ (-10 ≤ θDeg ∧ θDeg ≤ 10) ∨ (50 ≤ θDeg ∧ θDeg ≤ 70) :=
  Iff.rfl

noncomputable instance : DecidablePred direcBeampatternSupport := fun θDeg ↦
  decidable_of_iff
    ((-70 ≤ θDeg ∧ θDeg ≤ -50) ∨ (-10 ≤ θDeg ∧ θDeg ≤ 10) ∨ (50 ≤ θDeg ∧ θDeg ≤ 70))
    Iff.rfl

private lemma direcBeampatternSupport_neg (θDeg : ℝ) :
    direcBeampatternSupport (-θDeg) ↔ direcBeampatternSupport θDeg := by
  simp only [direcBeampatternSupport_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- Piecewise-constant directional target beampattern mask with mainlobe level `c` on
`direcBeampatternSupport θDeg` and `0` elsewhere. -/
noncomputable def direcTargetMask (c : ℝ) (θDeg : ℝ) : ℝ :=
  if direcBeampatternSupport θDeg then c else 0

theorem direcTargetMask_def (c : ℝ) (θDeg : ℝ) :
    direcTargetMask c θDeg = if direcBeampatternSupport θDeg then c else 0 :=
  rfl

/-- Symmetry of the directional target beampattern mask: `direcTargetMask c (-θDeg) =
direcTargetMask c θDeg`. -/
theorem direcTargetMask_neg (c θDeg : ℝ) :
    direcTargetMask c (-θDeg) = direcTargetMask c θDeg := by
  rw [direcTargetMask_def, direcTargetMask_def]
  exact ite_congr (propext (direcBeampatternSupport_neg θDeg)) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma intervalIntegral_cos_nat_mul_pi {m : ℕ} (hm : 0 < m) :
    ∫ u in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * u) = 0 := by
  have hc : (m : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
  have h1 : Real.sin ((m : ℝ) * Real.pi * 1) = 0 := by
    simp [Real.sin_nat_mul_pi]
  have h2 : Real.sin ((m : ℝ) * Real.pi * (-1)) = 0 := by
    have heq : (m : ℝ) * Real.pi * (-1) = -((m : ℝ) * Real.pi) := by ring
    rw [heq, Real.sin_neg, Real.sin_nat_mul_pi m, neg_zero]
  rw [h1, h2, sub_zero, smul_zero]

/-- Angular power conservation in `u = sin θ`: for any symmetric real covariance matrix `R`,
`∫ u in (-1 : ℝ)..1, beampattern R (Real.arcsin u) = 2 * R.trace`. -/
theorem integral_beampattern_arcsin_eq_two_mul_trace {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) :
    ∫ u in (-1 : ℝ)..1, beampattern R (Real.arcsin u) = 2 * R.trace := by
  let s : Finset (Fin N) := Finset.univ.filter fun m : Fin N ↦ 0 < m.val
  have hcongr :
      Set.EqOn (fun u : ℝ ↦ beampattern R (Real.arcsin u))
        (fun u : ℝ ↦
          R.trace + 2 * ∑ m ∈ s,
            (subdiagMatrix N m * R).trace * Real.cos ((m.val : ℝ) * Real.pi * u))
        (Set.uIcc (-1 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    dsimp only
    rw [beampattern_eq_trace_add_sum_cos hR (Real.arcsin u), Real.sin_arcsin hu.1 hu.2]
  rw [intervalIntegral.integral_congr hcongr]
  have hint_sum :
      IntervalIntegrable
        (fun u : ℝ ↦
          2 * ∑ m ∈ s, (subdiagMatrix N m * R).trace * Real.cos ((m.val : ℝ) * Real.pi * u))
        MeasureTheory.volume (-1) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hint_term : ∀ m ∈ s,
      IntervalIntegrable
        (fun u : ℝ ↦ (subdiagMatrix N m * R).trace * Real.cos ((m.val : ℝ) * Real.pi * u))
        MeasureTheory.volume (-1) 1 :=
    fun m _ ↦ (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
  rw [intervalIntegral.integral_finsetSum hint_term]
  have hsum0 :
      (∑ m ∈ s, ∫ u in (-1 : ℝ)..1,
        (subdiagMatrix N m * R).trace * Real.cos ((m.val : ℝ) * Real.pi * u)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_pos : 0 < m.val := (Finset.mem_filter.mp hm).2
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul_pi hm_pos, mul_zero]
  rw [hsum0, mul_zero, add_zero, smul_eq_mul]
  ring

/-! ### Worst-Case SDP Computational Complexity -/

/-- Worst-case interior-point SDP complexity bound
`I₁ * (p * ∑ i, d i ^ 3 + p ^ 2 * ∑ i, d i ^ 2 + p ^ 3)` for `I₁` iterations, `p` equality
constraints, and `Nsd` semidefinite cones of dimensions `d i`. -/
def sdpComplexity (I₁ p : ℕ) {Nsd : ℕ} (d : Fin Nsd → ℕ) : ℕ :=
  I₁ * (p * (∑ i, d i ^ 3) + p ^ 2 * (∑ i, d i ^ 2) + p ^ 3)

theorem sdpComplexity_def (I₁ p : ℕ) {Nsd : ℕ} (d : Fin Nsd → ℕ) :
    sdpComplexity I₁ p d = I₁ * (p * (∑ i, d i ^ 3) + p ^ 2 * (∑ i, d i ^ 2) + p ^ 3) :=
  rfl

/-- Per-iteration MJSAC SDP inner polynomial `4 * N ^ 6 + 2 * N ^ 7 + 8 * N ^ 3`. -/
def mjsacSdpInnerPoly (N : ℕ) : ℕ :=
  4 * N ^ 6 + 2 * N ^ 7 + 8 * N ^ 3

theorem mjsacSdpInnerPoly_def (N : ℕ) :
    mjsacSdpInnerPoly N = 4 * N ^ 6 + 2 * N ^ 7 + 8 * N ^ 3 :=
  rfl

/-- Per-iteration inner complexity of the MJSAC SDP with `p = 2 * N` equality constraints, one
`N × N` semidefinite cone, and `3 * N ^ 2` scalar McCormick cones. -/
def mjsacExactConeInnerComplexity (N : ℕ) : ℕ :=
  (2 * N) * (N ^ 3 + 3 * N ^ 2) + (2 * N) ^ 2 * (N ^ 2 + 3 * N ^ 2) + (2 * N) ^ 3

theorem mjsacExactConeInnerComplexity_def (N : ℕ) :
    mjsacExactConeInnerComplexity N =
      (2 * N) * (N ^ 3 + 3 * N ^ 2) + (2 * N) ^ 2 * (N ^ 2 + 3 * N ^ 2) + (2 * N) ^ 3 :=
  rfl

/-- Per-iteration inner complexity of the MJSAC SDP when converting the `3 * N ^ 2` scalar
McCormick inequalities into equality constraints via `3 * N ^ 2` slack variables. -/
def mjsacSlackConeInnerComplexity (N : ℕ) : ℕ :=
  (2 * N + 3 * N ^ 2) * (N ^ 3 + 3 * N ^ 2) +
    (2 * N + 3 * N ^ 2) ^ 2 * (N ^ 2 + 3 * N ^ 2) + (2 * N + 3 * N ^ 2) ^ 3

theorem mjsacSlackConeInnerComplexity_def (N : ℕ) :
    mjsacSlackConeInnerComplexity N =
      (2 * N + 3 * N ^ 2) * (N ^ 3 + 3 * N ^ 2) +
        (2 * N + 3 * N ^ 2) ^ 2 * (N ^ 2 + 3 * N ^ 2) + (2 * N + 3 * N ^ 2) ^ 3 :=
  rfl

/-- Worst-case online complexity `I₂ * N * M ^ 2` of the omnidirectional benchmark scheme across
`I₂` transmissions and frame length `M`. -/
def fanOmniComplexity (I₂ N M : ℕ) : ℕ :=
  I₂ * N * M ^ 2

theorem fanOmniComplexity_def (I₂ N M : ℕ) :
    fanOmniComplexity I₂ N M = I₂ * N * M ^ 2 :=
  rfl

/-- Worst-case online complexity `I₂ * (N * M ^ 2 + N ^ 2 * M + N ^ 3)` of the directional
benchmark scheme across `I₂` transmissions and frame length `M`. -/
def fanDirecComplexity (I₂ N M : ℕ) : ℕ :=
  I₂ * (N * M ^ 2 + N ^ 2 * M + N ^ 3)

theorem fanDirecComplexity_def (I₂ N M : ℕ) :
    fanDirecComplexity I₂ N M = I₂ * (N * M ^ 2 + N ^ 2 * M + N ^ 3) :=
  rfl

/-- Specialization of `sdpComplexity` to `p = 2 * N` equality constraints and a single cone of
dimension `N ^ 2` yields `I₁ * (4 * N ^ 6 + 2 * N ^ 7 + 8 * N ^ 3)`. -/
theorem sdpComplexity_mjsac_paper_model (I₁ N : ℕ) :
    sdpComplexity I₁ (2 * N) (fun _ : Fin 1 ↦ N ^ 2) = I₁ * mjsacSdpInnerPoly N := by
  simp only [sdpComplexity_def, mjsacSdpInnerPoly_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  ring

/-- Polynomial expansion `mjsacExactConeInnerComplexity N = 18 * N ^ 4 + 14 * N ^ 3`. -/
theorem mjsacExactConeInnerComplexity_eq (N : ℕ) :
    mjsacExactConeInnerComplexity N = 18 * N ^ 4 + 14 * N ^ 3 := by
  rw [mjsacExactConeInnerComplexity_def]
  ring

/-- Dominance of `mjsacSdpInnerPoly N` over `mjsacExactConeInnerComplexity N` for all `N ≥ 2`. -/
theorem mjsacExactConeInnerComplexity_le_paper_poly {N : ℕ} (hN : N ≥ 2) :
    mjsacExactConeInnerComplexity N ≤ mjsacSdpInnerPoly N := by
  rw [mjsacExactConeInnerComplexity_eq, mjsacSdpInnerPoly_def]
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hN3 : 8 ≤ N ^ 3 := by nlinarith
  have hN4 : 16 ≤ N ^ 4 := by nlinarith
  have h1 : 18 * N ^ 4 ≤ 4 * N ^ 6 + N ^ 7 := by
    have ha : 16 * N ^ 4 ≤ 4 * N ^ 6 := by
      calc 16 * N ^ 4 = 4 * 4 * N ^ 4 := by ring
        _ ≤ 4 * N ^ 2 * N ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hN2)
        _ = 4 * N ^ 6 := by ring
    have hb : 2 * N ^ 4 ≤ N ^ 7 := by
      calc 2 * N ^ 4 ≤ 8 * N ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ N ^ 3 * N ^ 4 := Nat.mul_le_mul_right _ hN3
        _ = N ^ 7 := by ring
    omega
  have h2 : 14 * N ^ 3 ≤ N ^ 7 + 8 * N ^ 3 := by
    have ha : 6 * N ^ 3 ≤ N ^ 7 := by
      calc 6 * N ^ 3 ≤ 16 * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ N ^ 4 * N ^ 3 := Nat.mul_le_mul_right _ hN4
        _ = N ^ 7 := by ring
    omega
  omega

/-- Constant-factor upper bound `mjsacSlackConeInnerComplexity N ≤ 18 * mjsacSdpInnerPoly N` for
all `N : ℕ`. -/
theorem mjsacSlackConeInnerComplexity_le_mul_paper_poly (N : ℕ) :
    mjsacSlackConeInnerComplexity N ≤ 18 * mjsacSdpInnerPoly N := by
  have hexp :
      mjsacSlackConeInnerComplexity N =
        63 * N ^ 6 + 105 * N ^ 5 + 63 * N ^ 4 + 14 * N ^ 3 := by
    rw [mjsacSlackConeInnerComplexity_def]
    ring
  rw [hexp, mjsacSdpInnerPoly_def]
  rcases lt_or_ge N 2 with hlt | hge
  · interval_cases N <;> norm_num
  · have hN2 : 4 ≤ N ^ 2 := by nlinarith
    have h6 : 63 * N ^ 6 ≤ 18 * (4 * N ^ 6) := by
      calc 63 * N ^ 6 ≤ 72 * N ^ 6 := Nat.mul_le_mul_right _ (by omega)
        _ = 18 * (4 * N ^ 6) := by ring
    have h54 : 105 * N ^ 5 + 63 * N ^ 4 ≤ 18 * (2 * N ^ 7) := by
      have ha : 144 * N ^ 5 ≤ 36 * N ^ 7 := by
        calc 144 * N ^ 5 = 36 * 4 * N ^ 5 := by ring
          _ ≤ 36 * N ^ 2 * N ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hN2)
          _ = 36 * N ^ 7 := by ring
      have hb : 63 * N ^ 4 ≤ 39 * N ^ 5 := by
        calc 63 * N ^ 4 ≤ 78 * N ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = 39 * 2 * N ^ 4 := by ring
          _ ≤ 39 * N * N ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 39 hge)
          _ = 39 * N ^ 5 := by ring
      have hc : 18 * (2 * N ^ 7) = 36 * N ^ 7 := by ring
      omega
    have h3 : 14 * N ^ 3 ≤ 18 * (8 * N ^ 3) := by
      calc 14 * N ^ 3 ≤ 144 * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = 18 * (8 * N ^ 3) := by ring
    omega

/-- Invariance of the MJSAC SDP complexity with respect to the communication frame length `M` and
the number of transmissions `I₂`. -/
theorem mjsacComplexity_const_in_M_I₂ (I₁ N : ℕ) :
    ∃ C : ℕ, ∀ _M _I₂ : ℕ,
      sdpComplexity I₁ (2 * N) (fun _ : Fin 1 ↦ N ^ 2) = C ∧
        C = I₁ * (4 * N ^ 6 + 2 * N ^ 7 + 8 * N ^ 3) :=
  ⟨I₁ * mjsacSdpInnerPoly N, fun _ _ ↦ ⟨sdpComplexity_mjsac_paper_model I₁ N, rfl⟩⟩

end Papers.arxiv_2606_11351
