module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import Papers.arxiv_2604_20988.OptimalityAndReduction

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Concrete Complementarity, Affine VI, Directional Derivative, and Non-Smooth Branch Examples

This module formalizes the concrete analytical and geometric examples from the workshop exercises:

1. **Complementarity rays and Bouligand tangent cones**: explicit ray decomposition and Bouligand
   tangent cone at the origin for `Ω = {(u, v) ∈ ℝ² : u ≥ 0, v ≥ 0, u v = 0}` and
   `ℱ = {(x, y) ∈ ℝ² : y ≥ 0, x + y ≥ 0, y (x + y) = 0}`, together with vanishing gradients of
   the complementarity products at `(0, 0)`.
2. **Concrete one-dimensional AVI-constrained MPEC**: explicit solution `y(x) = max (1 - x) 0`
   of the lower-level variational inequality `y ≥ 0, (y' - y)(x + y - 1) ≥ 0`, exact branchwise
   and global minimizer verification at `(0, 1)`, and tangent cones on both smooth rays and at the
   switching point `(1, 0)`.
3. **Directional versus Fréchet differentiability and multi-branch failure**: directional
   derivatives and non-Fréchet differentiability at `0` for `t ↦ min t (2 * t)` and
   `x ↦ max x 0`, non-existence of a continuous single-valued selection for a discontinuous
   multi-valued solution map `S`, and failure of local minimality at `(0, 0)` for the nonlinear
   complementarity problem `min x² + x` subject to `0 ≤ y ⊥ (-x² - x + y) ≥ 0`.

## Main declarations

- `Papers.arxiv_2604_20988.orthantComplementaritySet`,
  `Papers.arxiv_2604_20988.orthantComplementaritySet_eq_union`,
  `Papers.arxiv_2604_20988.posTangentConeAt_orthantComplementaritySet`,
  `Papers.arxiv_2604_20988.hasFDerivAt_orthantComplementarity_prod_zero`: ray decomposition,
  tangent cone, and vanishing product gradient of the planar complementarity set at `(0, 0)`.
- `Papers.arxiv_2604_20988.slantedComplementaritySet`,
  `Papers.arxiv_2604_20988.slantedComplementaritySet_eq_union`,
  `Papers.arxiv_2604_20988.posTangentConeAt_slantedComplementaritySet`,
  `Papers.arxiv_2604_20988.hasFDerivAt_slantedComplementarity_prod_zero`: ray decomposition,
  tangent cone, and vanishing product gradient of `{(x, y) : y ≥ 0, x + y ≥ 0, y(x + y) = 0}`.
- `Papers.arxiv_2604_20988.concreteAVISol_iff_eq_max`,
  `Papers.arxiv_2604_20988.concreteAVIFeasibleSet`,
  `Papers.arxiv_2604_20988.concreteAVIFeasibleSet_eq_union`,
  `Papers.arxiv_2604_20988.posTangentConeAt_concreteAVIFeasibleSet_right`,
  `Papers.arxiv_2604_20988.posTangentConeAt_concreteAVIFeasibleSet_left`,
  `Papers.arxiv_2604_20988.posTangentConeAt_concreteAVIFeasibleSet_switching`,
  `Papers.arxiv_2604_20988.concreteAVIObj_global_min`: exact lower-level reaction map, branch
  decomposition, regime-dependent tangent cones, and global optimality of `(0, 1)`.
- `Papers.arxiv_2604_20988.hasDirDerivAt_min_two`,
  `Papers.arxiv_2604_20988.not_differentiableAt_min_two`,
  `Papers.arxiv_2604_20988.hasDirDerivAt_max_zero`,
  `Papers.arxiv_2604_20988.not_differentiableAt_max_zero`,
  `Papers.arxiv_2604_20988.no_continuous_selection_discontinuousSolutionSet`,
  `Papers.arxiv_2604_20988.parabolicComplementaritySet_eq_parabola`,
  `Papers.arxiv_2604_20988.posTangentConeAt_parabolicComplementaritySet`,
  `Papers.arxiv_2604_20988.nonlinearComplementaritySet_eq_union`,
  `Papers.arxiv_2604_20988.hasDirDerivAt_nonlinearComplementarityObj_neg_one`,
  `Papers.arxiv_2604_20988.not_isLocalMinOn_nonlinear_complementarity`: piecewise smooth
  directional derivatives, multi-valued non-selection, parabolic complementarity, and failure of
  sufficiency on curved complementarity branches.

## Source correspondence

- `ch4.tex`: Section 4 exercises on complementarity sets,
  affine variational inequalities, directional versus Fréchet differentiability, multi-valued
  response maps, and nonlinear complementarity branches.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_20988

/-! ### 1. Planar Complementarity Sets and Bouligand Tangent Cones -/

section PlanarComplementarity

/-- The standard planar complementarity set `Ω = {(u, v) ∈ ℝ × ℝ : 0 ≤ u ∧ 0 ≤ v ∧ u * v = 0}`. -/
def orthantComplementaritySet : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * p.2 = 0}

/-- Decomposition of `orthantComplementaritySet` into the union of the two nonnegative
coordinate rays. -/
theorem orthantComplementaritySet_eq_union :
    orthantComplementaritySet =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} ∪ {p : ℝ × ℝ | p.1 = 0 ∧ 0 ≤ p.2} := by
  ext ⟨u, v⟩
  simp only [orthantComplementaritySet, mem_ofPred_eq, mem_union, mul_eq_zero]
  constructor
  · rintro ⟨hu, hv, huv | huv⟩
    · exact Or.inr ⟨huv, hv⟩
    · exact Or.inl ⟨hu, huv⟩
  · rintro (⟨hu, rfl⟩ | ⟨rfl, hv⟩)
    · exact ⟨hu, le_rfl, Or.inr rfl⟩
    · exact ⟨le_rfl, hv, Or.inl rfl⟩

/-- The Bouligand tangent cone of `orthantComplementaritySet` at `(0, 0)` equals
`orthantComplementaritySet`. -/
theorem posTangentConeAt_orthantComplementaritySet :
    posTangentConeAt orthantComplementaritySet (0, 0) = orthantComplementaritySet := by
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ orthantComplementaritySet,
      c • v ∈ orthantComplementaritySet := by
    rintro c hc ⟨u, v⟩ ⟨hu, hv, huv⟩
    refine ⟨mul_nonneg hc hu, mul_nonneg hc hv, ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul]
    calc c * u * (c * v) = c * c * (u * v) := by ring
      _ = 0 := by rw [huv, mul_zero]
  have hclosed : IsClosed orthantComplementaritySet := by
    rw [orthantComplementaritySet_eq_union]
    exact (isClosed_le continuous_const continuous_fst).inter
        (isClosed_eq continuous_snd continuous_const) |>.union
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
  have htr : ((0, (0 : ℝ)) + ·) '' orthantComplementaritySet = orthantComplementaritySet := by
    ext ⟨u, v⟩
    simp
  have hres := VariationalAnalysis.posTangentConeAt_cone_eq hclosed hcone (0, (0 : ℝ))
  rwa [htr] at hres

/-- The complementarity product `(u, v) ↦ u * v` has zero Fréchet derivative at `(0, 0)`. -/
theorem hasFDerivAt_orthantComplementarity_prod_zero :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  convert (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))) using 1
  simp

/-- The slanted planar complementarity set
`ℱ = {(x, y) ∈ ℝ × ℝ : 0 ≤ y ∧ 0 ≤ x + y ∧ y * (x + y) = 0}`. -/
def slantedComplementaritySet : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ 0 ≤ p.1 + p.2 ∧ p.2 * (p.1 + p.2) = 0}

/-- Decomposition of `slantedComplementaritySet` into the union of the nonnegative `x`-axis and
the second-quadrant ray `{(-t, t) : 0 ≤ t}`. -/
theorem slantedComplementaritySet_eq_union :
    slantedComplementaritySet =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} ∪ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 + p.2 = 0} := by
  ext ⟨x, y⟩
  simp only [slantedComplementaritySet, mem_ofPred_eq, mem_union, mul_eq_zero]
  constructor
  · rintro ⟨hy, hxy, hprod | hprod⟩
    · subst hprod
      rw [add_zero] at hxy
      exact Or.inl ⟨hxy, rfl⟩
    · exact Or.inr ⟨hy, hprod⟩
  · rintro (⟨hx, rfl⟩ | ⟨hy, hxy⟩)
    · rw [add_zero]
      exact ⟨le_rfl, hx, Or.inl rfl⟩
    · rw [hxy]
      exact ⟨hy, le_rfl, Or.inr rfl⟩

/-- The Bouligand tangent cone of `slantedComplementaritySet` at `(0, 0)` equals
`slantedComplementaritySet`. -/
theorem posTangentConeAt_slantedComplementaritySet :
    posTangentConeAt slantedComplementaritySet (0, 0) = slantedComplementaritySet := by
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ slantedComplementaritySet,
      c • v ∈ slantedComplementaritySet := by
    rintro c hc ⟨x, y⟩ ⟨hy, hxy, hprod⟩
    simp only [slantedComplementaritySet, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul]
    refine ⟨mul_nonneg hc hy, ?_, ?_⟩
    · calc 0 ≤ c * (x + y) := mul_nonneg hc hxy
        _ = c * x + c * y := by ring
    · calc c * y * (c * x + c * y) = c * c * (y * (x + y)) := by ring
        _ = 0 := by rw [hprod, mul_zero]
  have hclosed : IsClosed slantedComplementaritySet := by
    rw [slantedComplementaritySet_eq_union]
    exact (isClosed_le continuous_const continuous_fst).inter
        (isClosed_eq continuous_snd continuous_const) |>.union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq (continuous_fst.add continuous_snd) continuous_const))
  have htr : ((0, (0 : ℝ)) + ·) '' slantedComplementaritySet = slantedComplementaritySet := by
    ext ⟨x, y⟩
    simp
  have hres := VariationalAnalysis.posTangentConeAt_cone_eq hclosed hcone (0, (0 : ℝ))
  rwa [htr] at hres

/-- The slanted complementarity product `(x, y) ↦ y * (x + y)` has zero Fréchet derivative at
`(0, 0)`. -/
theorem hasFDerivAt_slantedComplementarity_prod_zero :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * (p.1 + p.2)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  convert (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).mul
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).add
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ))))) using 1
  simp

end PlanarComplementarity

/-! ### 2. Concrete One-Dimensional Affine Variational Inequality MPEC -/

section ConcreteAVIModel

/-- Explicit characterization of the lower-level affine variational inequality on `{y : ℝ | 0 ≤ y}`
with operator `y ↦ x + y - 1`: `y` solves the VI if and only if `y = max (1 - x) 0`. -/
theorem concreteAVISol_iff_eq_max (x y : ℝ) :
    GameTheory.IsVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ x + w - 1) y ↔
      y = max (1 - x) 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  simp only [Set.mem_Ici, RCLike.inner_apply, conj_trivial]
  constructor
  · rintro ⟨hy, hvi⟩
    have h0 := hvi 0 le_rfl
    have h2 := hvi (y + 1) (by linarith)
    have hnonneg : 0 ≤ x + y - 1 := by linarith
    have hcompl : y * (x + y - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hcompl with rfl | heq
    · have hx1 : 1 - x ≤ 0 := by linarith
      rw [max_eq_right hx1]
    · have hy_eq : y = 1 - x := by linarith
      rw [hy_eq, max_eq_left (hy_eq ▸ hy)]
  · rintro rfl
    refine ⟨le_max_right _ _, fun v hv ↦ ?_⟩
    rcases le_total (1 - x) 0 with hle | hge
    · rw [max_eq_right hle, sub_zero, add_zero]
      exact mul_nonneg hv (by linarith)
    · rw [max_eq_left hge]
      have hzero : x + (1 - x) - 1 = 0 := by ring
      rw [hzero, mul_zero]

/-- Feasible set `ℱ = {(x, y) ∈ ℝ × ℝ : y solves VI(x + · - 1, [0, ∞))}` of the concrete
one-dimensional affine variational inequality MPEC. -/
def concreteAVIFeasibleSet : Set (ℝ × ℝ) :=
  {p | GameTheory.IsVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ p.1 + w - 1) p.2}

/-- Two-branch decomposition of `concreteAVIFeasibleSet` into `{(x, 0) : 1 ≤ x}` and
`{(x, 1 - x) : x ≤ 1}`. -/
theorem concreteAVIFeasibleSet_eq_union :
    concreteAVIFeasibleSet =
      {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.2 = 0} ∪ {p : ℝ × ℝ | p.1 ≤ 1 ∧ p.2 = 1 - p.1} := by
  ext ⟨x, y⟩
  change GameTheory.IsVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ x + w - 1) y ↔ _
  rw [concreteAVISol_iff_eq_max]
  simp only [mem_union, mem_ofPred_eq]
  rcases le_total (1 - x) 0 with hle | hge
  · rw [max_eq_right hle]
    constructor
    · rintro rfl
      exact Or.inl ⟨by linarith, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨hx1, rfl⟩)
      · rfl
      · linarith
  · rw [max_eq_left hge]
    constructor
    · rintro rfl
      exact Or.inr ⟨by linarith, rfl⟩
    · rintro (⟨hx1, rfl⟩ | ⟨_, rfl⟩)
      · linarith
      · rfl

/-- At a point `(xBar, 0)` strictly on the horizontal branch (`1 < xBar`), the Bouligand tangent
cone of `concreteAVIFeasibleSet` is the horizontal line `{(α, 0) : α ∈ ℝ}`. -/
theorem posTangentConeAt_concreteAVIFeasibleSet_right {xBar : ℝ} (hx : 1 < xBar) :
    posTangentConeAt concreteAVIFeasibleSet (xBar, 0) = {d : ℝ × ℝ | d.2 = 0} := by
  let A : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.2 = 0}
  let B : Set (ℝ × ℝ) := {p | p.1 ≤ 1 ∧ p.2 = 1 - p.1}
  have hBclosed : IsClosed B :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd (continuous_const.sub continuous_fst))
  have hnotB : (xBar, (0 : ℝ)) ∉ closure B := by
    rw [hBclosed.closure_eq]
    rintro ⟨hx1, _⟩
    linarith
  rw [concreteAVIFeasibleSet_eq_union, VariationalAnalysis.posTangentConeAt_union_eq_left hnotB]
  ext d
  simp only [mem_ofPred_eq]
  constructor
  · intro hd
    let K : Submodule ℝ (ℝ × ℝ) :=
      LinearMap.ker (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    have hsub : A ⊆ (K : Set (ℝ × ℝ)) := fun _ hp ↦ hp.2
    have hker : d ∈ posTangentConeAt (K : Set (ℝ × ℝ)) (xBar, 0) := tangentConeAt_mono hsub hd
    rw [VariationalAnalysis.posTangentConeAt_submodule_of_isClosed K
      K.isClosed_of_finiteDimensional (by simp [K])] at hker
    exact hker
  · intro hd2
    have hopen : IsOpen {p : ℝ × ℝ | 1 < p.1} := isOpen_lt continuous_const continuous_fst
    have hnhds : {p : ℝ × ℝ | 1 < p.1} ∈ 𝓝 (xBar, (0 : ℝ)) := hopen.mem_nhds hx
    have hlim : Tendsto (fun t : ℝ ↦ (xBar, (0 : ℝ)) + t • d) (𝓝[>] 0) (𝓝 (xBar, (0 : ℝ))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add
        ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul_const d)
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t : ℝ ↦ (xBar, (0 : ℝ)) + t • d) ?_ ?_
    · filter_upwards [hlim.eventually hnhds] with t ht
      refine ⟨le_of_lt ht, ?_⟩
      simp [hd2]
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']

/-- At a point `(xBar, 1 - xBar)` strictly on the slanted branch (`xBar < 1`), the Bouligand
tangent cone of `concreteAVIFeasibleSet` is the line `{(α, -α) : α ∈ ℝ}`. -/
theorem posTangentConeAt_concreteAVIFeasibleSet_left {xBar : ℝ} (hx : xBar < 1) :
    posTangentConeAt concreteAVIFeasibleSet (xBar, 1 - xBar) = {d : ℝ × ℝ | d.1 + d.2 = 0} := by
  let A : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.2 = 0}
  let B : Set (ℝ × ℝ) := {p | p.1 ≤ 1 ∧ p.2 = 1 - p.1}
  have hAclosed : IsClosed A :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd continuous_const)
  have hnotA : (xBar, 1 - xBar) ∉ closure A := by
    rw [hAclosed.closure_eq]
    rintro ⟨hx1, _⟩
    linarith
  rw [concreteAVIFeasibleSet_eq_union, VariationalAnalysis.posTangentConeAt_union_eq_right hnotA]
  ext d
  simp only [mem_ofPred_eq]
  constructor
  · intro hd
    let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    let K : Submodule ℝ (ℝ × ℝ) := LinearMap.ker L
    have hsub : B ⊆ ((xBar, 1 - xBar) + ·) '' (K : Set (ℝ × ℝ)) := by
      rintro ⟨u, v⟩ ⟨_, hv⟩
      refine ⟨(u - xBar, v - (1 - xBar)), ?_, ?_⟩
      · change (u - xBar) + (v - (1 - xBar)) = 0
        linarith
      · ext <;> simp
    have hmono : d ∈ posTangentConeAt (((xBar, 1 - xBar) + ·) '' (K : Set (ℝ × ℝ)))
        (xBar, 1 - xBar) := tangentConeAt_mono hsub hd
    rw [VariationalAnalysis.posTangentConeAt_add_left,
      VariationalAnalysis.posTangentConeAt_submodule_of_isClosed K
        K.isClosed_of_finiteDimensional (K.zero_mem)] at hmono
    exact hmono
  · intro hd12
    have hopen : IsOpen {p : ℝ × ℝ | p.1 < 1} := isOpen_lt continuous_fst continuous_const
    have hnhds : {p : ℝ × ℝ | p.1 < 1} ∈ 𝓝 (xBar, 1 - xBar) := hopen.mem_nhds hx
    have hlim : Tendsto (fun t : ℝ ↦ (xBar, 1 - xBar) + t • d) (𝓝[>] 0)
        (𝓝 (xBar, 1 - xBar)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add
        ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul_const d)
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t : ℝ ↦ (xBar, 1 - xBar) + t • d) ?_ ?_
    · filter_upwards [hlim.eventually hnhds] with t ht
      refine ⟨le_of_lt ht, ?_⟩
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
      calc 1 - xBar + t * d.2
        _ = 1 - (xBar + t * d.1) + t * (d.1 + d.2) := by ring
        _ = 1 - (xBar + t * d.1) := by rw [hd12, mul_zero, add_zero]
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']

/-- At the switching point `(1, 0)` between the two branches of `concreteAVIFeasibleSet`, the
Bouligand tangent cone equals `slantedComplementaritySet`. -/
theorem posTangentConeAt_concreteAVIFeasibleSet_switching :
    posTangentConeAt concreteAVIFeasibleSet (1, 0) = slantedComplementaritySet := by
  have htr : ((1, (0 : ℝ)) + ·) '' slantedComplementaritySet = concreteAVIFeasibleSet := by
    rw [slantedComplementaritySet_eq_union, concreteAVIFeasibleSet_eq_union]
    ext ⟨x, y⟩
    simp only [mem_image, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, v⟩, (⟨hu, hv0⟩ | ⟨hv, huv⟩), hxy⟩
      · have hx : 1 + u = x := congrArg Prod.fst hxy
        have hy : 0 + v = y := congrArg Prod.snd hxy
        dsimp only at hv0
        exact Or.inl ⟨by linarith, by linarith⟩
      · have hx : 1 + u = x := congrArg Prod.fst hxy
        have hy : 0 + v = y := congrArg Prod.snd hxy
        dsimp only at hv huv
        exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨hx1, hy0⟩ | ⟨hx1, hxy⟩)
      · refine ⟨(x - 1, 0), Or.inl ⟨by linarith, rfl⟩, ?_⟩
        ext <;> dsimp <;> linarith
      · refine ⟨(x - 1, 1 - x), Or.inr ⟨by linarith, by dsimp; ring⟩, ?_⟩
        ext <;> dsimp <;> linarith
  rw [← htr, VariationalAnalysis.posTangentConeAt_add_left, Prod.zero_eq_mk,
    posTangentConeAt_slantedComplementaritySet]

/-- Global optimality of `(0, 1)` for `f(x, y) = (1 / 2) * (x - 1)^2 + (1 / 2) * (y - 2)^2`
over the feasible set `{(x, y) : y = max (1 - x) 0}`: `(0, 1)` is feasible with value `1`, and
every feasible point `(x, y)` satisfies `1 ≤ f(x, y)`. -/
theorem concreteAVIObj_global_min :
    let obj : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.1 - 1) ^ 2 + (1 / 2 : ℝ) * (p.2 - 2) ^ 2
    obj (0, 1) = 1 ∧
      ∀ x y : ℝ,
        GameTheory.IsVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ x + w - 1) y →
        obj (0, 1) ≤ obj (x, y) := by
  dsimp only
  refine ⟨by norm_num, fun x y hvi ↦ ?_⟩
  rw [concreteAVISol_iff_eq_max] at hvi
  subst hvi
  rcases le_total (1 - x) 0 with hle | hge
  · rw [max_eq_right hle]
    nlinarith [sq_nonneg (x - 1)]
  · rw [max_eq_left hge]
    nlinarith [sq_nonneg x]

end ConcreteAVIModel

/-! ### 3. Directional vs. Fréchet Differentiability and Curved Complementarity Branches -/

section PiecewiseSmoothExamples

/-- The piecewise linear map `G(t) = min t (2 * t)` has one-sided directional derivative
`min d (2 * d)` at `0` in every direction `d : ℝ`. -/
theorem hasDirDerivAt_min_two (d : ℝ) :
    HasDirDerivAt (fun t : ℝ ↦ min t (2 * t)) (min d (2 * d)) 0 d := by
  rw [hasDirDerivAt_def]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, smul_eq_mul, min_zero_of_pos, sub_zero, smul_eq_mul]
  · rcases le_total d 0 with hd | hd
    · have htd : t * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hd
      have h1 : 2 * (t * d) ≤ t * d := by
        rw [two_mul]
        exact add_le_of_nonpos_right htd
      have h2 : 2 * d ≤ d := by
        rw [two_mul]
        exact add_le_of_nonpos_right hd
      rw [min_eq_right h1, min_eq_right h2]
      field_simp [ht.ne']
    · have htd : 0 ≤ t * d := mul_nonneg ht.le hd
      have h1 : t * d ≤ 2 * (t * d) := by
        rw [two_mul]
        exact le_add_of_nonneg_right htd
      have h2 : d ≤ 2 * d := by
        rw [two_mul]
        exact le_add_of_nonneg_right hd
      rw [min_eq_left h1, min_eq_left h2, inv_mul_cancel_left₀ ht.ne']
  where
    min_zero_of_pos : min (0 : ℝ) (2 * 0) = 0 := by norm_num

/-- `G(t) = min t (2 * t)` is not Fréchet differentiable at `0` because its right and left
directional derivatives disagree (`min 1 2 = 1 ≠ -2 = min (-1) (-2)`). -/
theorem not_differentiableAt_min_two :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ min t (2 * t)) 0 := by
  intro hdiff
  have h1 := (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt (1 : ℝ)).eq_dirDeriv
  have h2 := (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt (-1 : ℝ)).eq_dirDeriv
  rw [(hasDirDerivAt_min_two 1).eq_dirDeriv] at h1
  rw [(hasDirDerivAt_min_two (-1)).eq_dirDeriv] at h2
  have hlin : (fderiv ℝ (fun t : ℝ ↦ min t (2 * t)) 0) (-1 : ℝ) =
      -((fderiv ℝ (fun t : ℝ ↦ min t (2 * t)) 0) (1 : ℝ)) := by
    rw [← neg_one_smul ℝ (1 : ℝ), map_smul, neg_one_smul]
  rw [← h1, ← h2] at hlin
  norm_num at hlin

/-- The half-line Euclidean projection `y(x) = max x 0` has one-sided directional derivative
`max d 0` at `0` in every direction `d : ℝ`. -/
theorem hasDirDerivAt_max_zero (d : ℝ) :
    HasDirDerivAt (fun x : ℝ ↦ max x 0) (max d 0) 0 d := by
  rw [hasDirDerivAt_def]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, smul_eq_mul, max_self, sub_zero, smul_eq_mul]
  rcases le_total d 0 with hd | hd
  · have htd : t * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hd
    rw [max_eq_right htd, max_eq_right hd, mul_zero]
  · have htd : 0 ≤ t * d := mul_nonneg ht.le hd
    rw [max_eq_left htd, max_eq_left hd, inv_mul_cancel_left₀ ht.ne']

/-- `y(x) = max x 0` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_max_zero :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ max x 0) 0 := by
  intro hdiff
  have h1 := (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt (1 : ℝ)).eq_dirDeriv
  have h2 := (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt (-1 : ℝ)).eq_dirDeriv
  rw [(hasDirDerivAt_max_zero 1).eq_dirDeriv] at h1
  rw [(hasDirDerivAt_max_zero (-1)).eq_dirDeriv] at h2
  have hlin : (fderiv ℝ (fun x : ℝ ↦ max x 0) 0) (-1 : ℝ) =
      -((fderiv ℝ (fun x : ℝ ↦ max x 0) 0) (1 : ℝ)) := by
    rw [← neg_one_smul ℝ (1 : ℝ), map_smul, neg_one_smul]
  rw [← h1, ← h2] at hlin
  norm_num at hlin

/-- Non-existence of a continuous single-valued selection at `0` for the jumping multi-valued
response mapping `S(0) = {-1, 1}`, `S(x) = {1}` (`x > 0`), `S(x) = {-1}` (`x < 0`). -/
theorem no_continuous_selection_discontinuousSolutionSet :
    let S : ℝ → Set ℝ := fun x ↦ if x = 0 then {-1, 1} else if 0 < x then {1} else {-1}
    ¬ ∃ y : ℝ → ℝ, ContinuousAt y 0 ∧ ∀ x, y x ∈ S x := by
  dsimp only
  rintro ⟨y, hcont, hmem⟩
  have hpos : Tendsto y (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hx0 : x ≠ 0 := hx.ne'
    have hxm := hmem x
    simp only [hx0, ↓reduceIte, hx, mem_singleton_iff] at hxm
    exact hxm.symm
  have hneg : Tendsto y (𝓝[<] 0) (𝓝 (-1)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    have hx0 : x ≠ 0 := hx.ne
    have hnot : ¬ 0 < x := not_lt.mpr hx.le
    have hxm := hmem x
    simp only [hx0, ↓reduceIte, hnot, mem_singleton_iff] at hxm
    exact hxm.symm
  have hy1 : y 0 = 1 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hpos
  have hym1 : y 0 = -1 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hneg
  linarith

/-- The parabolic complementarity set `{(x, y) ∈ ℝ × ℝ : 0 ≤ y ∧ 0 ≤ y - x^2 ∧ y * (y - x^2) = 0}`
coincides globally with the parabola `{(x, x^2) : x ∈ ℝ}`. -/
theorem parabolicComplementaritySet_eq_parabola :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.2 - p.1 ^ 2 ∧ p.2 * (p.2 - p.1 ^ 2) = 0} =
      {p : ℝ × ℝ | p.2 = p.1 ^ 2} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, mul_eq_zero]
  constructor
  · rintro ⟨_, hyx, rfl | h0⟩
    · nlinarith [sq_nonneg x]
    · linarith
  · rintro rfl
    exact ⟨sq_nonneg x, by simp, Or.inr (by ring)⟩

/-- The Bouligand tangent cone of the parabolic complementarity set at `(0, 0)` is the horizontal
axis `{(α, 0) : α ∈ ℝ}`. -/
theorem posTangentConeAt_parabolicComplementaritySet :
    posTangentConeAt {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.2 - p.1 ^ 2 ∧ p.2 * (p.2 - p.1 ^ 2) = 0}
      (0, 0) = {d : ℝ × ℝ | d.2 = 0} := by
  rw [parabolicComplementaritySet_eq_parabola]
  ext d
  simp only [mem_ofPred_eq]
  constructor
  · intro hd
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
      ⟨c, w, hc_pos, hc_lim, hw_lim, hw_mem⟩
    have hw1 : Tendsto (fun n ↦ (w n).1) atTop (𝓝 d.1) :=
      (continuous_fst.tendsto d).comp hw_lim
    have hw2 : Tendsto (fun n ↦ (w n).2) atTop (𝓝 d.2) :=
      (continuous_snd.tendsto d).comp hw_lim
    have hw2_eq : ∀ n, (w n).2 = c n * (w n).1 ^ 2 := fun n ↦ by
      have hm : c n * (w n).2 = (c n * (w n).1) ^ 2 := by simpa using hw_mem n
      have hcne : c n ≠ 0 := (hc_pos n).ne'
      calc (w n).2 = (c n)⁻¹ * (c n * (w n).2) := by field_simp [hcne]
        _ = (c n)⁻¹ * (c n * (w n).1) ^ 2 := by rw [hm]
        _ = c n * (w n).1 ^ 2 := by field_simp [hcne]
    have hzero : Tendsto (fun n ↦ c n * (w n).1 ^ 2) atTop (𝓝 0) := by
      simpa using hc_lim.mul (hw1.pow 2)
    have hfun : (fun n ↦ (w n).2) = (fun n ↦ c n * (w n).1 ^ 2) := funext hw2_eq
    rw [hfun] at hw2
    exact tendsto_nhds_unique hw2 hzero
  · intro hd2
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t : ℝ ↦ (t * d.1, (t * d.1) ^ 2))
      (Eventually.of_forall fun _ ↦ rfl) ?_
    have hsec : Tendsto (fun t : ℝ ↦ (d.1, t * d.1 ^ 2)) (𝓝[>] 0) (𝓝 d) := by
      have h2 : Tendsto (fun t : ℝ ↦ t * d.1 ^ 2) (𝓝[>] 0) (𝓝 0) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa using (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).mul_const (d.1 ^ 2)
      have hpair := tendsto_const_nhds (x := d.1) (f := 𝓝[>] (0 : ℝ)).prodMk_nhds h2
      have hd_eq : (d.1, (0 : ℝ)) = d := Prod.ext rfl hd2.symm
      rwa [hd_eq] at hpair
    refine hsec.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext
    · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, sub_zero]
      field_simp [ht.ne']
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, sub_zero]
      field_simp [ht.ne']

/-- Two-branch decomposition of the curved complementarity feasible set
`{(x, y) : 0 ≤ y ∧ 0 ≤ -x^2 - x + y ∧ y * (-x^2 - x + y) = 0}` into the line segment
`{(x, 0) : -1 ≤ x ≤ 0}` and the parabolic arcs `{(x, x^2 + x) : x ≤ -1 ∨ 0 ≤ x}`. -/
theorem nonlinearComplementaritySet_eq_union :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ -p.1 ^ 2 - p.1 + p.2 ∧
        p.2 * (-p.1 ^ 2 - p.1 + p.2) = 0} =
      {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = 0} ∪
        {p : ℝ × ℝ | (p.1 ≤ -1 ∨ 0 ≤ p.1) ∧ p.2 = p.1 ^ 2 + p.1} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, mem_union, mul_eq_zero]
  constructor
  · rintro ⟨hy, hquad, rfl | h0⟩
    · refine Or.inl ⟨?_, ?_, rfl⟩ <;> nlinarith
    · have hy_eq : y = x ^ 2 + x := by linarith
      refine Or.inr ⟨?_, hy_eq⟩
      by_contra hnot
      push Not at hnot
      nlinarith
  · rintro (⟨hx1, hx2, rfl⟩ | ⟨hx, rfl⟩)
    · refine ⟨le_rfl, ?_, Or.inl rfl⟩
      nlinarith
    · refine ⟨?_, by simp, Or.inr (by ring)⟩
      rcases hx with hle | hge <;> nlinarith

/-- Along the horizontal branch direction `(-1, 0)`, the objective `f(x, y) = x^2 + x` has
strictly negative directional derivative `-1` at `(0, 0)`. -/
theorem hasDirDerivAt_nonlinearComplementarityObj_neg_one :
    HasDirDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.1) (-1) (0, 0) (-1, 0) := by
  rw [hasDirDerivAt_def]
  have hlim : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).sub_const (1 : ℝ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, zero_add, mul_neg, mul_one, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
  field_simp [ht.ne']
  ring

/-- Failure of local minimality at `(0, 0)` for the curved complementarity MPEC
`min x^2 + x` subject to `0 ≤ y`, `0 ≤ -x^2 - x + y`, `y * (-x^2 - x + y) = 0`:
arbitrary neighborhoods of `(0, 0)` contain feasible points `(x, 0)` with `x ∈ (-1, 0)`, where
`x^2 + x < 0`. -/
theorem not_isLocalMinOn_nonlinear_complementarity :
    ¬ IsLocalMinOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.1)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ -p.1 ^ 2 - p.1 + p.2 ∧
        p.2 * (-p.1 ^ 2 - p.1 + p.2) = 0} (0, 0) := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  rintro ⟨δ, hδ, hmin⟩
  let x : ℝ := -min (δ / 2) (1 / 2)
  have hx_neg : x < 0 := by
    dsimp [x]
    linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hx_gt : -1 < x := by
    dsimp [x]
    linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]
  have hdist : dist (x, (0 : ℝ)) (0, 0) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_zero]
    rw [abs_of_neg hx_neg]
    have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    have hneg : -x ≤ δ / 2 := by dsimp [x]; linarith
    exact max_lt (by linarith [hneg]) hδ
  have hfeas : (x, (0 : ℝ)) ∈
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ -p.1 ^ 2 - p.1 + p.2 ∧
        p.2 * (-p.1 ^ 2 - p.1 + p.2) = 0} := by
    simp only [mem_ofPred_eq, add_zero, zero_mul, and_true, le_rfl, true_and]
    nlinarith
  have hle := hmin hdist hfeas
  dsimp only at hle
  nlinarith

end PiecewiseSmoothExamples

end Papers.arxiv_2604_20988
