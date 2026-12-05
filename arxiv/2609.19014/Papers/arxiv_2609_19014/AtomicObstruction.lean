module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "A Direct Proof of the
   Locally Dense Graphon Inequality", arXiv:2609.19014, https://arxiv.org/abs/2609.19014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_19014.RandomRounding

/-!
# The Three-Point Atomic Obstruction

This module formalizes the three-point uniform probability space counterexample showing that
atomlessness is necessary in both the locally dense graphon inequality and the kernel lemma,
together with the separate-convexity and rounding-obstruction remarks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_19014.atomicGraphon`, `Papers.arxiv_2609_19014.atomicMatrix`,
  `Papers.arxiv_2609_19014.atomicTestFn`: the `3 × 3` graphon `W`, shifted matrix `M = 2W - J`,
  and test function `f = (1, 2/3, 2/3)` on `Fin 3` with `ProbabilityTheory.uniformOn Set.univ`.
- `Papers.arxiv_2609_19014.not_isAtomless_uniformOn_fin3`: the uniform probability measure on
  `Fin 3` is not atomless.
- `Papers.arxiv_2609_19014.eighteen_mul_kernelQuadForm_atomicGraphon`,
  `Papers.arxiv_2609_19014.atomicQuadForm_indicator_values`,
  `Papers.arxiv_2609_19014.isLocallyDense_atomicGraphon`,
  `Papers.arxiv_2609_19014.atomicQuadForm_atomicTestFn`,
  `Papers.arxiv_2609_19014.kernelQuadForm_atomicGraphon_atomicTestFn`,
  `Papers.arxiv_2609_19014.atomicGraphon_counterexample`: proof that `atomicGraphon` is
  `(1 / 2)`-locally dense while `f = (1, 2/3, 2/3)` violates the fractional inequality with
  `q(f) = -1 / 54`.
- `Papers.arxiv_2609_19014.atomicMatrix_diag_eq_one`,
  `Papers.arxiv_2609_19014.convexOn_atomicQuadForm_coord`,
  `Papers.arxiv_2609_19014.atomicQuadForm_vertex_nonneg`,
  `Papers.arxiv_2609_19014.separate_convexity_not_minimized_at_vertex`: separate convexity of
  `a ↦ aᵀ M a` with nonnegative vertex values on `[0, 1]^3` yet strictly negative value `-1 / 3`
  at `(1, 2/3, 2/3)`.
- `Papers.arxiv_2609_19014.atomicTestFn_singleton_decomp`,
  `Papers.arxiv_2609_19014.not_exists_equal_measure_split_singleton`,
  `Papers.arxiv_2609_19014.roundingDiagError_atomicGraphon_one`,
  `Papers.arxiv_2609_19014.expected_rounded_atomicGraphon_one`: failure of equal-measure
  splitting into `m > 1` pieces on singletons and the exact `m = 1` rounding identity
  `Δ_1 = 2 / 81`, `𝔼[q(1_U)] = 1 / 162`.

## Source correspondence

`locally_dense_graphon.tex` (`arXiv:2609.19014`):
- `\label{sec:atoms}` and `\label{prop:atomic-example}`:
  `atomicGraphon`, `atomicMatrix`, `atomicTestFn`, `not_isAtomless_uniformOn_fin3`,
  `eighteen_mul_kernelQuadForm_atomicGraphon`, `atomicQuadForm_indicator_values`,
  `isLocallyDense_atomicGraphon`, `atomicQuadForm_atomicTestFn`,
  `kernelQuadForm_atomicGraphon_atomicTestFn`, `atomicGraphon_counterexample`
- `\label{rem:convexity}`:
  `atomicMatrix_diag_eq_one`, `convexOn_atomicQuadForm_coord`, `atomicQuadForm_vertex_nonneg`,
  `separate_convexity_not_minimized_at_vertex`
- `\label{rem:failure}`:
  `atomicTestFn_singleton_decomp`, `not_exists_equal_measure_split_singleton`,
  `singletonBlocks`, `roundingDiagError_atomicGraphon_one`, `expected_rounded_atomicGraphon_one`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19014

open Function MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal

/-! ### Three-point uniform space, graphon, shifted matrix, and test function -/

section AtomicDefs

/-- Entry function of the three-point graphon `W` with `W_{ii} = 1`, `W_{12} = W_{21} = 3/4`
(in 0-based indexing on `Fin 3`), and `0` elsewhere. -/
noncomputable def atomicGraphonEntry : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | 1, 2 => 3 / 4
  | 2, 1 => 3 / 4
  | _, _ => 0

private lemma atomicGraphonEntry_symm (i j : Fin 3) :
    atomicGraphonEntry i j = atomicGraphonEntry j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma atomicGraphonEntry_mem_Icc (i j : Fin 3) :
    atomicGraphonEntry i j ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [atomicGraphonEntry]

/-- The three-point graphon `W` on `(Fin 3, uniformOn Set.univ)` with matrix
`[[1, 0, 0], [0, 1, 3/4], [0, 3/4, 1]]`. -/
noncomputable def atomicGraphon : Graphon (Fin 3) (uniformOn (Set.univ : Set (Fin 3))) where
  toFun := atomicGraphonEntry
  symm' := atomicGraphonEntry_symm
  meas' := measurable_of_countable _
  bdd' := ⟨1, fun i j ↦ by
    have h := atomicGraphonEntry_mem_Icc i j
    rw [abs_of_nonneg h.1]
    exact h.2⟩
  mem01' := atomicGraphonEntry_mem_Icc

/-- Pointwise evaluation of `atomicGraphon`. -/
@[simp, grind =]
theorem atomicGraphon_apply (i j : Fin 3) :
    atomicGraphon i j = atomicGraphonEntry i j := by
  rfl

/-- The symmetric matrix `M = 2 W - J = [[1, -1, -1], [-1, 1, 1/2], [-1, 1/2, 1]]`. -/
noncomputable def atomicMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ 2 * atomicGraphon i j - 1

/-- Entry evaluation of `atomicMatrix`. -/
@[simp, grind =]
theorem atomicMatrix_apply (i j : Fin 3) :
    atomicMatrix i j = 2 * atomicGraphon i j - 1 := by
  rfl

/-- The quadratic form `h ↦ hᵀ M h` associated with `atomicMatrix`. -/
noncomputable def atomicQuadForm (h : Fin 3 → ℝ) : ℝ :=
  dotProduct h (atomicMatrix.mulVec h)

/-- Defining formula of `atomicQuadForm`. -/
theorem atomicQuadForm_def (h : Fin 3 → ℝ) :
    atomicQuadForm h = dotProduct h (atomicMatrix.mulVec h) := by
  rfl

/-- Coordinate expansion of `atomicQuadForm h` on `Fin 3`. -/
theorem atomicQuadForm_eq (h : Fin 3 → ℝ) :
    atomicQuadForm h =
      h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 - 2 * h 0 * h 1 - 2 * h 0 * h 2 + h 1 * h 2 := by
  rw [atomicQuadForm_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, atomicMatrix_apply,
    atomicGraphon_apply, atomicGraphonEntry]
  ring

/-- The counterexample function `f = (1, 2/3, 2/3)` on `Fin 3`. -/
noncomputable def atomicTestFn : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2 / 3
  | 2 => 2 / 3

/-- Evaluation of `atomicTestFn` at coordinate `0`. -/
@[simp]
theorem atomicTestFn_zero : atomicTestFn 0 = 1 := by rfl

/-- Evaluation of `atomicTestFn` at coordinate `1`. -/
@[simp]
theorem atomicTestFn_one : atomicTestFn 1 = 2 / 3 := by rfl

/-- Evaluation of `atomicTestFn` at coordinate `2`. -/
@[simp]
theorem atomicTestFn_two : atomicTestFn 2 = 2 / 3 := by rfl

/-- Every coordinate of `atomicTestFn` lies in `[0, 1]`. -/
theorem atomicTestFn_mem_Icc (i : Fin 3) : atomicTestFn i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

/-- Every coordinate of `atomicTestFn` is nonnegative. -/
theorem atomicTestFn_nonneg (i : Fin 3) : 0 ≤ atomicTestFn i :=
  (atomicTestFn_mem_Icc i).1

end AtomicDefs

/-! ### Atomicity, quadratic form identity, and local-density counterexample -/

section Counterexample

private lemma uniformOn_fin3_singleton (i : Fin 3) :
    uniformOn (Set.univ : Set (Fin 3)) {i} = (3 : ℝ≥0∞)⁻¹ := by
  simp [uniformOn_univ]

private lemma uniformOn_fin3_real_singleton (i : Fin 3) :
    (uniformOn (Set.univ : Set (Fin 3))).real {i} = 1 / 3 := by
  rw [measureReal_def, uniformOn_fin3_singleton, ENNReal.toReal_inv]
  norm_num

private lemma integral_uniformOn_fin3 (g : Fin 3 → ℝ) :
    ∫ i, g i ∂uniformOn (Set.univ : Set (Fin 3)) = (1 / 3 : ℝ) * ∑ i : Fin 3, g i := by
  rw [integral_fintype (hf := Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, uniformOn_fin3_real_singleton]

/-- The uniform probability measure on `Fin 3` is not atomless (every singleton is an atom). -/
theorem not_isAtomless_uniformOn_fin3 :
    ¬ IsAtomless (uniformOn (Set.univ : Set (Fin 3))) := by
  intro h
  have hzero : uniformOn (Set.univ : Set (Fin 3)) {0} = 0 :=
    IsAtomless.measure_singleton_eq_zero (measurableSet_singleton (0 : Fin 3))
  rw [uniformOn_fin3_singleton] at hzero
  norm_num at hzero

/-- Scaling identity `18 * q(h) = hᵀ M h` for the shifted kernel `K = atomicGraphon - 1 / 2`
under the uniform probability measure on `Fin 3`. -/
theorem eighteen_mul_kernelQuadForm_atomicGraphon (h : Fin 3 → ℝ) :
    18 * kernelQuadForm (uniformOn (Set.univ : Set (Fin 3)))
        (shiftedKernel atomicGraphon (1 / 2)) h =
      atomicQuadForm h := by
  have hint : Integrable (fun z : Fin 3 × Fin 3 ↦
      h z.1 * shiftedKernel atomicGraphon (1 / 2) z.1 z.2 * h z.2)
      ((uniformOn (Set.univ : Set (Fin 3))).prod (uniformOn (Set.univ : Set (Fin 3)))) :=
    Integrable.of_finite
  rw [kernelQuadForm_def, integral_prod _ hint, integral_uniformOn_fin3]
  simp_rw [integral_uniformOn_fin3, shiftedKernel_apply]
  rw [atomicQuadForm_eq]
  simp only [Fin.sum_univ_three, atomicGraphon_apply, atomicGraphonEntry]
  ring

/-- Exact values of `1_Uᵀ M 1_U` for all eight subsets `U ⊆ Fin 3`:
`0` on `∅`, `{0, 1}`, `{0, 2}`, and `Set.univ`; `1` on the three singletons; and `3` on `{1, 2}`. -/
theorem atomicQuadForm_indicator_values :
    atomicQuadForm ((∅ : Set (Fin 3)).indicator 1) = 0 ∧
    atomicQuadForm (({0} : Set (Fin 3)).indicator 1) = 1 ∧
    atomicQuadForm (({1} : Set (Fin 3)).indicator 1) = 1 ∧
    atomicQuadForm (({2} : Set (Fin 3)).indicator 1) = 1 ∧
    atomicQuadForm (({0, 1} : Set (Fin 3)).indicator 1) = 0 ∧
    atomicQuadForm (({0, 2} : Set (Fin 3)).indicator 1) = 0 ∧
    atomicQuadForm (({1, 2} : Set (Fin 3)).indicator 1) = 3 ∧
    atomicQuadForm ((Set.univ : Set (Fin 3)).indicator 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [atomicQuadForm_eq]; norm_num [indicator_apply])

/-- For every subset `U ⊆ Fin 3`, `0 ≤ 1_Uᵀ M 1_U`. -/
theorem atomicQuadForm_indicator_nonneg (U : Set (Fin 3)) :
    0 ≤ atomicQuadForm (U.indicator 1) := by
  rw [atomicQuadForm_eq]
  by_cases h0 : (0 : Fin 3) ∈ U <;>
    by_cases h1 : (1 : Fin 3) ∈ U <;>
    by_cases h2 : (2 : Fin 3) ∈ U <;>
    norm_num [indicator_apply, h0, h1, h2]

/-- The three-point graphon `atomicGraphon` is `(1 / 2)`-locally dense. -/
theorem isLocallyDense_atomicGraphon : IsLocallyDense atomicGraphon (1 / 2) := by
  rw [isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg]
  intro U _
  have h18 := eighteen_mul_kernelQuadForm_atomicGraphon (U.indicator 1)
  have hnonneg := atomicQuadForm_indicator_nonneg U
  linarith

/-- At `f = (1, 2/3, 2/3)`, the matrix quadratic form evaluates to `fᵀ M f = -1 / 3`. -/
theorem atomicQuadForm_atomicTestFn : atomicQuadForm atomicTestFn = -1 / 3 := by
  rw [atomicQuadForm_eq]
  norm_num

/-- At `f = (1, 2/3, 2/3)`, the shifted kernel quadratic form evaluates to `q(f) = -1 / 54`. -/
theorem kernelQuadForm_atomicGraphon_atomicTestFn :
    kernelQuadForm (uniformOn (Set.univ : Set (Fin 3)))
        (shiftedKernel atomicGraphon (1 / 2)) atomicTestFn =
      -1 / 54 := by
  have h18 := eighteen_mul_kernelQuadForm_atomicGraphon atomicTestFn
  rw [atomicQuadForm_atomicTestFn] at h18
  linarith

/-- **Three-point atomic counterexample**: on `(Fin 3, uniformOn Set.univ)`, `atomicGraphon` is
`(1 / 2)`-locally dense, yet `atomicTestFn = (1, 2/3, 2/3)` is bounded, measurable, and nonnegative
and strictly violates the fractional quadratic inequality (with defect `-1 / 54`). -/
theorem atomicGraphon_counterexample :
    let μ : Measure (Fin 3) := uniformOn (Set.univ : Set (Fin 3))
    ¬ IsAtomless μ ∧
    IsLocallyDense atomicGraphon (1 / 2) ∧
    Measurable atomicTestFn ∧
    (∀ x, 0 ≤ atomicTestFn x) ∧
    BddAbove (range atomicTestFn) ∧
    (∫ z, atomicTestFn z.1 * atomicGraphon z.1 z.2 * atomicTestFn z.2 ∂(μ.prod μ)) -
        (1 / 2 : ℝ) * (eLpNorm atomicTestFn 1 μ).toReal ^ 2 = -1 / 54 ∧
    ¬ ((1 / 2 : ℝ) * (eLpNorm atomicTestFn 1 μ).toReal ^ 2 ≤
        ∫ z, atomicTestFn z.1 * atomicGraphon z.1 z.2 * atomicTestFn z.2 ∂(μ.prod μ)) := by
  dsimp only
  let μ : Measure (Fin 3) := uniformOn (Set.univ : Set (Fin 3))
  have hred :
      (∫ z, atomicTestFn z.1 * atomicGraphon z.1 z.2 * atomicTestFn z.2 ∂(μ.prod μ)) -
          (1 / 2 : ℝ) * (eLpNorm atomicTestFn 1 μ).toReal ^ 2 = -1 / 54 := by
    rw [← kernelQuadForm_shiftedKernel_of_nonneg atomicGraphon (1 / 2)
      Integrable.of_finite (ae_of_all _ atomicTestFn_nonneg)]
    exact kernelQuadForm_atomicGraphon_atomicTestFn
  refine ⟨not_isAtomless_uniformOn_fin3, isLocallyDense_atomicGraphon,
    measurable_of_countable _, atomicTestFn_nonneg, Set.Finite.bddAbove (Set.finite_range _),
    hred, ?_⟩
  linarith

end Counterexample

/-! ### Separate convexity on `[0, 1]^3` without a vertex minimum -/

section SeparateConvexity

/-- Every diagonal entry of `atomicMatrix` equals `1`. -/
theorem atomicMatrix_diag_eq_one (i : Fin 3) : atomicMatrix i i = 1 := by
  fin_cases i <;> norm_num [atomicMatrix_apply, atomicGraphon_apply, atomicGraphonEntry]

/-- Because `M_{ii} = 1 > 0`, the quadratic form `a ↦ aᵀ M a` is convex in each coordinate
separately on `ℝ`. -/
theorem convexOn_atomicQuadForm_coord (a : Fin 3 → ℝ) (i : Fin 3) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ atomicQuadForm (Function.update a i t)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hquad :
      α * atomicQuadForm (Function.update a i x) + β * atomicQuadForm (Function.update a i y) -
          atomicQuadForm (Function.update a i (α * x + β * y)) =
        α * β * (x - y) ^ 2 := by
    have hα' : α = 1 - β := by linarith
    subst hα'
    fin_cases i <;>
      (simp only [atomicQuadForm_eq, Function.update, Fin.isValue, Fin.ext_iff, Fin.val_zero,
        Fin.val_one, Fin.val_two, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.one_ne_zero,
        Nat.reduceEqDiff, ↓reduceDIte];
       ring)
  have hnonneg : 0 ≤ α * β * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x - y))
  linarith

/-- All eight vertices `v ∈ {0, 1}^3` of the unit cube `[0, 1]^3` satisfy `0 ≤ vᵀ M v`. -/
theorem atomicQuadForm_vertex_nonneg {v : Fin 3 → ℝ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    0 ≤ atomicQuadForm v := by
  rw [atomicQuadForm_eq]
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;>
    norm_num [h0, h1, h2]

/-- Separate convexity on `[0, 1]^3` does not force a minimum to occur at a vertex:
`atomicTestFn ∈ [0, 1]^3` achieves strictly smaller value (`-1 / 3`) than every vertex of
`{0, 1}^3`. -/
theorem separate_convexity_not_minimized_at_vertex :
    (∀ i, atomicTestFn i ∈ Icc (0 : ℝ) 1) ∧
    (∀ i a, ConvexOn ℝ Set.univ (fun t : ℝ ↦ atomicQuadForm (Function.update a i t))) ∧
    ∀ v : Fin 3 → ℝ, (∀ i, v i = 0 ∨ v i = 1) → atomicQuadForm atomicTestFn < atomicQuadForm v := by
  refine ⟨atomicTestFn_mem_Icc, fun i a ↦ convexOn_atomicQuadForm_coord a i, fun v hv ↦ ?_⟩
  have hv_nonneg := atomicQuadForm_vertex_nonneg hv
  rw [atomicQuadForm_atomicTestFn]
  linarith

end SeparateConvexity

/-! ### Failure of equal-measure splitting and exact `m = 1` rounding defect -/

section RoundingObstruction

/-- Singleton decomposition `f = 1_{0} + (2/3) 1_{1} + (2/3) 1_{2}` of `atomicTestFn` on `Fin 3`. -/
theorem atomicTestFn_singleton_decomp :
    atomicTestFn = fun x ↦ ∑ i : Fin 3, atomicTestFn i * ({i} : Set (Fin 3)).indicator 1 x := by
  ext x
  rw [Finset.sum_eq_single x (fun i _ hi ↦ ?_) (fun hx ↦ (hx (Finset.mem_univ x)).elim),
    indicator_of_mem (mem_singleton x), Pi.one_apply, mul_one]
  have hnot : x ∉ ({i} : Set (Fin 3)) := by simpa [mem_singleton_iff] using hi.symm
  simp [indicator_of_notMem hnot]

/-- No singleton block `{i} ⊆ Fin 3` can be partitioned into `m > 1` equal-measure pieces under
`uniformOn Set.univ`. -/
theorem not_exists_equal_measure_split_singleton (i : Fin 3) {m : ℕ} (hm : 1 < m) :
    ¬ ∃ P : Fin m → Set (Fin 3), Pairwise (Disjoint on P) ∧ (⋃ s, P s) = {i} ∧
        ∀ s, uniformOn (Set.univ : Set (Fin 3)) (P s) =
          uniformOn (Set.univ : Set (Fin 3)) {i} / m := by
  rintro ⟨P, hdisj, hunion, heq⟩
  let s₀ : Fin m := ⟨0, by omega⟩
  let s₁ : Fin m := ⟨1, hm⟩
  have hs_ne : s₀ ≠ s₁ := by simp [s₀, s₁, Fin.ext_iff]
  have hsub : ∀ s : Fin m, P s ⊆ {i} := fun s ↦ by
    rw [← hunion]
    exact subset_iUnion P s
  have hpos : 0 < uniformOn (Set.univ : Set (Fin 3)) {i} / m := by
    rw [uniformOn_fin3_singleton]
    exact ENNReal.div_pos (by norm_num) (ENNReal.natCast_ne_top m)
  have hne0 : (P s₀).Nonempty := by
    by_contra hemp
    have hP0 : P s₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    have h0 := heq s₀
    rw [hP0, measure_empty] at h0
    exact hpos.ne h0
  have hne1 : (P s₁).Nonempty := by
    by_contra hemp
    have hP1 : P s₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    have h1 := heq s₁
    rw [hP1, measure_empty] at h1
    exact hpos.ne h1
  obtain ⟨x₀, hx₀⟩ := hne0
  obtain ⟨x₁, hx₁⟩ := hne1
  have hx₀_eq : x₀ = i := mem_singleton_iff.mp (hsub s₀ hx₀)
  have hx₁_eq : x₁ = i := mem_singleton_iff.mp (hsub s₁ hx₁)
  exact Disjoint.notMem_of_mem_left (hdisj hs_ne) (hx₀_eq ▸ hx₀) (hx₁_eq ▸ hx₁)

/-- Trivial `m = 1` block subdivision assigning each singleton `{i}` to itself. -/
def singletonBlocks : Fin 3 → Fin 1 → Set (Fin 3) :=
  fun i _ ↦ {i}

/-- Evaluation of `singletonBlocks`. -/
@[simp, grind =]
theorem singletonBlocks_apply (i : Fin 3) (s : Fin 1) :
    singletonBlocks i s = {i} := by
  rfl

/-- At `m = 1` on the singleton decomposition, the diagonal rounding correction equals
`Δ_1 = 2 / 81`. -/
theorem roundingDiagError_atomicGraphon_one :
    roundingDiagError (uniformOn (Set.univ : Set (Fin 3)))
        (shiftedKernel atomicGraphon (1 / 2)) atomicTestFn singletonBlocks =
      2 / 81 := by
  have hdiag : ∀ i : Fin 3,
      kernelRectIntegral (uniformOn (Set.univ : Set (Fin 3)))
          (shiftedKernel atomicGraphon (1 / 2)) {i} {i} = 1 / 18 := by
    intro i
    rw [← kernelQuadForm_indicator_one _ _ (measurableSet_singleton i)]
    have h18 := eighteen_mul_kernelQuadForm_atomicGraphon (({i} : Set (Fin 3)).indicator 1)
    have hv : atomicQuadForm (({i} : Set (Fin 3)).indicator 1) = 1 := by
      fin_cases i
      · exact atomicQuadForm_indicator_values.2.1
      · exact atomicQuadForm_indicator_values.2.2.1
      · exact atomicQuadForm_indicator_values.2.2.2.1
    linarith
  rw [roundingDiagError_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    singletonBlocks_apply, hdiag, Fin.sum_univ_three, atomicTestFn_zero,
    atomicTestFn_one, atomicTestFn_two]
  norm_num

/-- At `m = 1` on the singleton decomposition, the expected rounded quadratic value equals
`𝔼[q(1_U)] = q(f) + Δ_1 = -1 / 54 + 2 / 81 = 1 / 162 ≥ 0`, even though `q(f) = -1 / 54 < 0`. -/
theorem expected_rounded_atomicGraphon_one :
    ∫ ω, kernelQuadForm (uniformOn (Set.univ : Set (Fin 3)))
        (shiftedKernel atomicGraphon (1 / 2)) ((roundedBoolSet singletonBlocks ω).indicator 1)
        ∂bernoulliProdMeasure (fun p : Fin 3 × Fin 1 ↦
          ⟨atomicTestFn p.1, atomicTestFn_mem_Icc p.1⟩) =
      1 / 162 := by
  have hK : MemLp (uncurry (shiftedKernel atomicGraphon (1 / 2))) ⊤
      ((uniformOn (Set.univ : Set (Fin 3))).prod (uniformOn (Set.univ : Set (Fin 3)))) :=
    symmKernel_memLp_uncurry_top (shiftedKernel atomicGraphon (1 / 2))
  have hA_disj : Pairwise (Disjoint on fun i : Fin 3 ↦ ({i} : Set (Fin 3))) :=
    fun _ _ hij ↦ disjoint_singleton.mpr hij
  have hB_meas : ∀ (i : Fin 3) (s : Fin 1), MeasurableSet (singletonBlocks i s) :=
    fun i _ ↦ measurableSet_singleton i
  have hB_disj : ∀ i : Fin 3, Pairwise (Disjoint on singletonBlocks i) :=
    fun _ s t hst ↦ (hst (Subsingleton.elim s t)).elim
  have hB_union : ∀ i : Fin 3, (⋃ s, singletonBlocks i s) = {i} := fun i ↦ by
    ext x
    simp [singletonBlocks_apply]
  rw [integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure hK atomicTestFn_mem_Icc
    hB_meas hA_disj hB_disj hB_union, ← atomicTestFn_singleton_decomp,
    kernelQuadForm_atomicGraphon_atomicTestFn, roundingDiagError_atomicGraphon_one]
  norm_num

end RoundingObstruction

end Papers.arxiv_2609_19014
