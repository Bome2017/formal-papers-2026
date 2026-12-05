module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.HeatFlow
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2601_07095.Defs
public import Papers.arxiv_2601_07095.GaussianOptimality

import PaperLib.InformationTheory.FisherInformation.StamInequality
import PaperLib.Statistics.Bayesian.RidgePrecision
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Decoupling Principle, Symmetry Mechanisms, and Entropic CLT (`arXiv:2601.07095v1`)

Formalizes Section VI of Tadashi Wadayama and Takumi Takahashi,
*"Score-Based VAMP with Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`,
`main.tex`, lines 1223–1389) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, using standard Lean axioms.

## Main declarations

- **Statistical coordinate symmetry (Section VI-A & VI-B)**:
  `permIsometry`, `IsPermInvariantLaw`, `isPermInvariantLaw_isotropicGaussian`,
  `IsPermInvariantLaw.map_coord_eq`, `IsPermInvariantLaw.integral_coord_sq_eq`.
- **Component-wise factor graph & cycle-freeness (Section VI-C & VI-D1)**:
  `componentwiseFactorGraph`, `isAcyclic_componentwiseFactorGraph`, `componentwiseMap`,
  `permIsometry_componentwiseMap`, `IsPermInvariantLaw.map_componentwiseMap`,
  `fderiv_componentwiseMap_single_apply`, `vecDiv_componentwiseMap`.
- **Random interleavers, RRI matrix laws, and random modulation (Section VI-D2–VI-D4)**:
  `interleaveMap`, `interleaveMap_one`, `interleaveMap_comp`, `interleavedOutputLaw`,
  `isPermInvariantLaw_interleavedOutputLaw`, `modulatedChannel`, `IsRightOrthogonallyInvariant`,
  `IsRightOrthogonallyInvariant.map_modulatedChannel`, `isotropicMatrixLaw`,
  `isProbabilityMeasure_isotropicMatrixLaw`, `isRightOrthogonallyInvariant_isotropicMatrixLaw`,
  `modulatedChannel_transpose_mul_self`, `charpoly_modulatedChannel_gram`,
  `trace_modulatedChannel_gram`, `det_one_add_smul_modulatedChannel_gram`,
  `trace_lmmsePosteriorCov_modulatedChannel`, `toReal_mutualInfoRV_modulatedChannel`.
- **Entropic CLT Gaussianizer & double-sided orthogonal mixing (Section VI-E)**:
  `gaussianEntropyGap`, `gaussianEntropyGap_nonneg`, `gaussianEntropyGap_eq_integral_mul_log_div`,
  `shannonDiffEntropy_orthogonalMix_ge`, `gaussianEntropyGap_orthogonalMix_le`,
  `orthogonalMix_gaussianizer`, `orthConjMap`, `orthConjMap_one`, `orthConjMap_mul`,
  `orthConjMap_comp`, `toEuclideanLin_sisoPosteriorMean`, `toEuclideanLin_sisoExtrinsicMean`,
  `orthConjMap_sisoUpdateFromScore_xOut`.

## Source correspondence

- `main.tex`:
  - Section VI-A & VI-B (lines 1236–1264): `permIsometry`, `IsPermInvariantLaw`,
    `isPermInvariantLaw_isotropicGaussian`, `IsPermInvariantLaw.map_coord_eq`,
    `IsPermInvariantLaw.integral_coord_sq_eq`.
  - Section VI-C & VI-D1 (lines 1265–1300): `componentwiseFactorGraph`,
    `isAcyclic_componentwiseFactorGraph`, `componentwiseMap`, `permIsometry_componentwiseMap`,
    `IsPermInvariantLaw.map_componentwiseMap`, `fderiv_componentwiseMap_single_apply`,
    `vecDiv_componentwiseMap`.
  - Section VI-D2–VI-D4 (lines 1301–1346): `IsRightOrthogonallyInvariant`, `isotropicMatrixLaw`,
    `isRightOrthogonallyInvariant_isotropicMatrixLaw`, `interleaveMap`, `interleavedOutputLaw`,
    `isPermInvariantLaw_interleavedOutputLaw`, `modulatedChannel`,
    `charpoly_modulatedChannel_gram`, `trace_modulatedChannel_gram`,
    `det_one_add_smul_modulatedChannel_gram`, `trace_lmmsePosteriorCov_modulatedChannel`,
    `toReal_mutualInfoRV_modulatedChannel`.
  - Section VI-E (, lines 1347–1389): `gaussianEntropyGap`,
    `gaussianEntropyGap_nonneg`, `gaussianEntropyGap_eq_integral_mul_log_div`,
    `shannonDiffEntropy_orthogonalMix_ge`, `gaussianEntropyGap_orthogonalMix_le`,
    `orthogonalMix_gaussianizer`, `orthConjMap`, `orthConjMap_comp`,
    `toEuclideanLin_sisoPosteriorMean`, `toEuclideanLin_sisoExtrinsicMean`,
    `orthConjMap_sisoUpdateFromScore_xOut`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Pointwise Convolution Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_07095

/-! ### 1. Statistical Symmetry and Coordinate Permutation Invariance -/

section StatisticalSymmetry

/-- Coordinate permutation linear isometry `(permIsometry perm x)_i = x_{perm⁻¹(i)}`. -/
noncomputable def permIsometry {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm

theorem permIsometry_def {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    permIsometry perm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm := by rfl

@[simp, grind =]
theorem permIsometry_apply_coord {N : ℕ} (perm : Equiv.Perm (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : permIsometry perm x i = x (perm.symm i) := by rfl

@[simp, grind =]
theorem permIsometry_symm {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    (permIsometry perm).symm = permIsometry perm.symm := by
  rw [permIsometry_def, permIsometry_def, LinearIsometryEquiv.piLpCongrLeft_symm]

@[simp, grind =]
theorem permIsometry_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    permIsometry 1 x = x := by ext i; rw [permIsometry_apply_coord]; rfl

theorem permIsometry_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    permIsometry (σ * τ) x = permIsometry σ (permIsometry τ x) := by
  ext i; simp [Equiv.Perm.mul_def]

/-- Statistical coordinate permutation invariance of a measure `μ` on `EuclideanSpace ℝ (Fin N)`. -/
def IsPermInvariantLaw {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ perm : Equiv.Perm (Fin N), μ.map (permIsometry perm) = μ

theorem isPermInvariantLaw_def {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    IsPermInvariantLaw μ = ∀ perm : Equiv.Perm (Fin N), μ.map (permIsometry perm) = μ := by rfl

@[simp, grind =]
theorem isPermInvariantLaw_iff {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))} :
    IsPermInvariantLaw μ ↔ ∀ perm : Equiv.Perm (Fin N), μ.map (permIsometry perm) = μ := by rfl

/-- Lebesgue measure weighted by `isotropicGaussianPDF v` satisfies `IsPermInvariantLaw` for every
dimension `N` and variance parameter `v`. -/
theorem isPermInvariantLaw_isotropicGaussian (N : ℕ) (v : ℝ) :
    IsPermInvariantLaw ((volume : Measure (EuclideanSpace ℝ (Fin N))).withDensity
      fun x ↦ ENNReal.ofReal (isotropicGaussianPDF v x)) := by
  intro perm
  let e := permIsometry perm
  have hinv (y : EuclideanSpace ℝ (Fin N)) :
      isotropicGaussianPDF v (e y) = isotropicGaussianPDF v y := by
    by_cases hv : 0 < v
    · simp [isotropicGaussianPDF_apply hv, e.norm_map]
    · simp [isotropicGaussianPDF_of_nonpos (le_of_not_gt hv)]
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (hs.preimage e.continuous.measurable), ← lintegral_indicator hs,
    ← lintegral_indicator (hs.preimage e.continuous.measurable)]
  conv_rhs => rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
  congr 1; ext y
  change (e ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (isotropicGaussianPDF v x)) y =
    s.indicator (fun x ↦ ENNReal.ofReal (isotropicGaussianPDF v x)) (e y)
  by_cases hy : e y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ e ⁻¹' s from hy), hinv y]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ e ⁻¹' s from hy)]

/-- Under `IsPermInvariantLaw μ`, all coordinates have identical one-dimensional marginals. -/
theorem IsPermInvariantLaw.map_coord_eq {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : IsPermInvariantLaw μ) (i j : Fin N) :
    μ.map (fun e ↦ e i) = μ.map (fun e ↦ e j) := by
  have hm_i : Measurable (fun e : EuclideanSpace ℝ (Fin N) ↦ e i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  have hm_swap : Measurable (permIsometry (Equiv.swap i j)) :=
    (permIsometry (Equiv.swap i j)).continuous.measurable
  calc μ.map (fun e ↦ e i)
      = (μ.map (permIsometry (Equiv.swap i j))).map (fun e ↦ e i) := by rw [hμ (Equiv.swap i j)]
    _ = μ.map ((fun e ↦ e i) ∘ permIsometry (Equiv.swap i j)) := Measure.map_map hm_i hm_swap
    _ = μ.map (fun e ↦ e j) := by congr 1; ext e; simp [Function.comp_apply]

/-- Under `IsPermInvariantLaw μ` and `MemLp id 2 μ`,
$\int e_i^2\,\mathrm{d}\mu = N^{-1}\int \|e\|^2\,\mathrm{d}\mu$. -/
theorem IsPermInvariantLaw.integral_coord_sq_eq {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : IsPermInvariantLaw μ) (h2 : MemLp id 2 μ) (i : Fin N) :
    ∫ e, (e i) ^ 2 ∂μ = (N : ℝ)⁻¹ * ∫ e, ‖e‖ ^ 2 ∂μ := by
  have hcoord_int (j : Fin N) : Integrable (fun e : EuclideanSpace ℝ (Fin N) ↦ (e j) ^ 2) μ :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) j).comp_memLp' h2).integrable_sq
  have hcoord_eq (j : Fin N) : ∫ e, (e j) ^ 2 ∂μ = ∫ e, (e i) ^ 2 ∂μ := by
    let S := permIsometry (Equiv.swap i j)
    have hmp : MeasurePreserving S μ μ := ⟨S.continuous.measurable, hμ (Equiv.swap i j)⟩
    have hfun (e : EuclideanSpace ℝ (Fin N)) : (e j) ^ 2 = (S e i) ^ 2 := by simp [S]
    simp_rw [hfun]
    exact hmp.integral_comp S.toHomeomorph.measurableEmbedding (fun y ↦ (y i) ^ 2)
  have hnorm_eq : (fun e : EuclideanSpace ℝ (Fin N) ↦ ‖e‖ ^ 2) = fun e ↦ ∑ j : Fin N, (e j) ^ 2 :=
    funext fun e ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, integral_finsetSum _ fun j _ ↦ hcoord_int j]
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fin.pos i).ne') _).symm

end StatisticalSymmetry

/-! ### 2. Component-Wise Factor Graphs and Cycle-Freeness -/

section ComponentwiseFactorGraph

/-- Bipartite factor graph on `Fin N ⊕ Fin N` of a component-wise observation model $y_i = g(x_i)$,
where variable node `Sum.inl i` is adjacent solely to factor node `Sum.inr i`. -/
def componentwiseFactorGraph (N : ℕ) : SimpleGraph (Fin N ⊕ Fin N) where
  Adj u v := ∃ i : Fin N, (u = Sum.inl i ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl i)
  symm := ⟨by
    rintro _ _ ⟨i, h | h⟩
    · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by rintro _ ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> cases h1.symm.trans h2⟩

theorem componentwiseFactorGraph_def (N : ℕ) (u v : Fin N ⊕ Fin N) :
    (componentwiseFactorGraph N).Adj u v =
      ∃ i : Fin N, (u = Sum.inl i ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl i) := by rfl

@[simp, grind =]
theorem componentwiseFactorGraph_adj_inl_inr {N : ℕ} (i j : Fin N) :
    (componentwiseFactorGraph N).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  simp [componentwiseFactorGraph_def, eq_comm]

@[simp, grind =]
theorem componentwiseFactorGraph_adj_inr_inl {N : ℕ} (i j : Fin N) :
    (componentwiseFactorGraph N).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  simp [componentwiseFactorGraph_def, eq_comm]

@[simp]
theorem componentwiseFactorGraph_not_adj_inl_inl {N : ℕ} (i j : Fin N) :
    ¬ (componentwiseFactorGraph N).Adj (Sum.inl i) (Sum.inl j) := by
  simp [componentwiseFactorGraph_def]

@[simp]
theorem componentwiseFactorGraph_not_adj_inr_inr {N : ℕ} (i j : Fin N) :
    ¬ (componentwiseFactorGraph N).Adj (Sum.inr i) (Sum.inr j) := by
  simp [componentwiseFactorGraph_def]

private lemma componentwiseFactorGraph_adj_unique {N : ℕ} {u w z : Fin N ⊕ Fin N}
    (h1 : (componentwiseFactorGraph N).Adj u w) (h2 : (componentwiseFactorGraph N).Adj w z) :
    u = z := by
  rcases h1 with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h2 with ⟨j, ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩⟩ <;> cases h2a <;> rfl

/-- Exact cycle-freeness (`SimpleGraph.IsAcyclic`) of `componentwiseFactorGraph N`: every
component-wise observation channel $y_i = g(x_i)$ has a cycle-free bipartite factor graph. -/
theorem isAcyclic_componentwiseFactorGraph (N : ℕ) :
    (componentwiseFactorGraph N).IsAcyclic := by
  intro v c hc
  match c with
  | .nil => exact hc.ne_nil rfl
  | .cons h1 .nil => exact (componentwiseFactorGraph N).loopless.irrefl v h1
  | .cons (v := w) h1 (.cons (v := z) h2 rest) =>
    have hvz : v = z := componentwiseFactorGraph_adj_unique h1 h2
    subst hvz
    have hnodup := hc.edges_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
    exact hnodup.1 (Or.inl Sym2.eq_swap)

/-- Component-wise nonlinear map `(componentwiseMap g x)_i = g (x_i)` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def componentwiseMap {N : ℕ} (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ g (x i)

theorem componentwiseMap_def {N : ℕ} (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    componentwiseMap g x = WithLp.toLp 2 fun i ↦ g (x i) := by rfl

@[simp, grind =]
theorem componentwiseMap_apply {N : ℕ} (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : componentwiseMap g x i = g (x i) := by rfl

/-- Component-wise maps are equivariant under every coordinate permutation isometry. -/
theorem permIsometry_componentwiseMap {N : ℕ} (perm : Equiv.Perm (Fin N)) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    permIsometry perm (componentwiseMap g x) = componentwiseMap g (permIsometry perm x) := by
  ext i; rfl

/-- Pushforward under a measurable component-wise map preserves `IsPermInvariantLaw`. -/
theorem IsPermInvariantLaw.map_componentwiseMap {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : IsPermInvariantLaw μ) {g : ℝ → ℝ} (hg : Measurable g) :
    IsPermInvariantLaw (μ.map (componentwiseMap g)) := by
  have hm_raw : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ g (x i)) :=
    Measurable.of_eval fun i ↦ hg.comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable
  have hm_comp : Measurable (componentwiseMap g : EuclideanSpace ℝ (Fin N) → _) :=
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable.comp hm_raw
  intro perm
  have hm_perm : Measurable (permIsometry perm) := (permIsometry perm).continuous.measurable
  rw [Measure.map_map hm_perm hm_comp,
    show permIsometry perm ∘ componentwiseMap g = componentwiseMap g ∘ permIsometry perm from
      funext (permIsometry_componentwiseMap perm g),
    ← Measure.map_map hm_comp hm_perm, hμ perm]

/-- Diagonal Jacobian of a differentiable component-wise map on `EuclideanSpace ℝ (Fin N)`. -/
theorem fderiv_componentwiseMap_single_apply {N : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    fderiv ℝ (componentwiseMap g) x (EuclideanSpace.single j 1) i =
      if i = j then deriv g (x i) else 0 := by
  have hcoord (k : Fin N) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ g (y k))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv g (x k))).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) k)) x :=
    (hg (x k)).hasDerivAt.hasFDerivAt.comp x
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin N ↦ ℝ) x k)
  have hdiff : DifferentiableAt ℝ (componentwiseMap g) x :=
    (differentiableAt_piLp 2).mpr fun k ↦ (hcoord k).differentiableAt
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ componentwiseMap g y i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).comp (fderiv ℝ (componentwiseMap g) x)) x :=
    HasFDerivAt.comp x
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin N ↦ ℝ) (componentwiseMap g x) i)
      hdiff.hasFDerivAt
  have happ := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j 1)) (hproj.unique (hcoord i))
  by_cases hij : i = j <;>
    simpa [hij, eq_comm, EuclideanSpace.single, PiLp.ofLp_single] using happ

/-- Divergence of a differentiable component-wise map equals `∑ i, deriv g (x i)`. -/
theorem vecDiv_componentwiseMap {N : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin N)) :
    vecDiv (componentwiseMap g) x = ∑ i : Fin N, deriv g (x i) := by
  rw [vecDiv_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp [fderiv_componentwiseMap_single_apply hg]

end ComponentwiseFactorGraph

/-! ### 3. Random Interleavers, RRI Matrix Laws, and Random Modulation -/

section InterleaversAndModulation

/-- Interleaved operator `f'(x) = perm⁻¹(f(perm(x)))` sandwiching `f` with `perm`. -/
noncomputable def interleaveMap {N : ℕ} (perm : Equiv.Perm (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (permIsometry perm).symm (f (permIsometry perm x))

theorem interleaveMap_def {N : ℕ} (perm : Equiv.Perm (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    interleaveMap perm f = fun x ↦ (permIsometry perm).symm (f (permIsometry perm x)) := by rfl

@[simp, grind =]
theorem interleaveMap_apply {N : ℕ} (perm : Equiv.Perm (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    interleaveMap perm f x = (permIsometry perm).symm (f (permIsometry perm x)) := by rfl

/-- Interleaving with the identity permutation leaves `f` unchanged. -/
@[simp, grind =]
theorem interleaveMap_one {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : interleaveMap 1 f = f := by
  ext x i; simp [interleaveMap_apply]

/-- Composition of two interleavers satisfies
`interleaveMap σ (interleaveMap τ f) = interleaveMap (τ * σ) f`. -/
theorem interleaveMap_comp {N : ℕ} (σ τ : Equiv.Perm (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    interleaveMap σ (interleaveMap τ f) = interleaveMap (τ * σ) f := by
  ext x i; simp only [interleaveMap_apply, permIsometry_symm]
  change permIsometry σ⁻¹ (permIsometry τ⁻¹ (f (permIsometry τ (permIsometry σ x)))) i =
    permIsometry (τ * σ)⁻¹ (f (permIsometry (τ * σ) x)) i
  rw [← permIsometry_mul, ← permIsometry_mul, mul_inv_rev]

/-- Output measure obtained by pushing `μ` through `interleaveMap τ f` averaged uniformly over
`τ : Equiv.Perm (Fin N)`. -/
noncomputable def interleavedOutputLaw {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ •
    ∑ τ : Equiv.Perm (Fin N), μ.map (interleaveMap τ f)

theorem interleavedOutputLaw_def {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    interleavedOutputLaw μ f = (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ •
      ∑ τ : Equiv.Perm (Fin N), μ.map (interleaveMap τ f) := by rfl

@[simp, grind =]
theorem interleavedOutputLaw_apply {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    interleavedOutputLaw μ f = (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ •
      ∑ τ : Equiv.Perm (Fin N), μ.map (interleaveMap τ f) := by rfl

private lemma measure_map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (ν : ι → Measure α) {g : α → β} (hg : Measurable g) :
    (∑ i ∈ s, ν i).map g = ∑ i ∈ s, (ν i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hg, ih]

/-- Symmetry restoration by uniform random interleaving for any `IsPermInvariantLaw μ` and
measurable `f`. -/
theorem isPermInvariantLaw_interleavedOutputLaw {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : IsPermInvariantLaw μ) {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : Measurable f) : IsPermInvariantLaw (interleavedOutputLaw μ f) := by
  intro σ
  have hm_σ : Measurable (permIsometry σ) := (permIsometry σ).continuous.measurable
  have hm_int (τ : Equiv.Perm (Fin N)) : Measurable (interleaveMap τ f) :=
    (permIsometry τ).symm.continuous.measurable.comp
      (hf.comp (permIsometry τ).continuous.measurable)
  rw [interleavedOutputLaw_apply, Measure.map_smul _ hm_σ.aemeasurable,
    measure_map_finset_sum _ _ hm_σ]
  congr 1
  have hterm (τ : Equiv.Perm (Fin N)) :
      (μ.map (interleaveMap τ f)).map (permIsometry σ) = μ.map (interleaveMap (τ * σ⁻¹) f) := by
    have hconj : permIsometry σ ∘ interleaveMap τ f =
        interleaveMap (τ * σ⁻¹) f ∘ permIsometry σ := by
      ext x i; simp only [Function.comp_apply, interleaveMap_apply, permIsometry_symm]
      change permIsometry σ (permIsometry τ⁻¹ (f (permIsometry τ x))) i =
        permIsometry (τ * σ⁻¹)⁻¹ (f (permIsometry (τ * σ⁻¹) (permIsometry σ x))) i
      rw [← permIsometry_mul, ← permIsometry_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel,
        mul_one]
    rw [Measure.map_map hm_σ (hm_int τ), hconj, ← Measure.map_map (hm_int (τ * σ⁻¹)) hm_σ, hμ σ]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight σ⁻¹) fun τ ↦ μ.map (interleaveMap τ f)

/-- Right-modulated linear channel matrix $\bm{J} = \bm{A} \bm{\Xi}$ for
`Ξ : Matrix.orthogonalGroup (Fin N) ℝ`. -/
def modulatedChannel {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  A * Ξ.1

theorem modulatedChannel_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) : modulatedChannel A Ξ = A * Ξ.1 := by rfl

@[simp, grind =]
theorem modulatedChannel_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) : modulatedChannel A Ξ = A * Ξ.1 := by rfl

private lemma orth_transpose_mul_self {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) :
    Ξ.1ᵀ * Ξ.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Ξ.2.1

private lemma orth_mul_transpose_self {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) :
    Ξ.1 * Ξ.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Ξ.2.2

/-- Right-Rotationally Invariant (RRI) law on `Matrix (Fin M) (Fin N) ℝ`: right-multiplication by
any orthogonal matrix `Ξ ∈ O(N)` preserves the distribution `μA`. -/
def IsRightOrthogonallyInvariant {M N : ℕ} (μA : Measure (Matrix (Fin M) (Fin N) ℝ)) : Prop :=
  ∀ Ξ : Matrix.orthogonalGroup (Fin N) ℝ, μA.map (fun A ↦ A * Ξ.1) = μA

theorem isRightOrthogonallyInvariant_def {M N : ℕ} (μA : Measure (Matrix (Fin M) (Fin N) ℝ)) :
    IsRightOrthogonallyInvariant μA =
      ∀ Ξ : Matrix.orthogonalGroup (Fin N) ℝ, μA.map (fun A ↦ A * Ξ.1) = μA := by rfl

@[simp, grind =]
theorem isRightOrthogonallyInvariant_iff {M N : ℕ} {μA : Measure (Matrix (Fin M) (Fin N) ℝ)} :
    IsRightOrthogonallyInvariant μA ↔
      ∀ Ξ : Matrix.orthogonalGroup (Fin N) ℝ, μA.map (fun A ↦ A * Ξ.1) = μA := by rfl

private lemma measurable_mul_right_matrix {M N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (fun A : Matrix (Fin M) (Fin N) ℝ ↦ A * B) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply]
  have hrow : Measurable (fun A : Matrix (Fin M) (Fin N) ℝ ↦ A i) := measurable_pi_apply i
  exact Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp hrow).mul_const (B k j)

/-- Right-modulation preserves `IsRightOrthogonallyInvariant` and leaves any RRI matrix law
unchanged. -/
theorem IsRightOrthogonallyInvariant.map_modulatedChannel {M N : ℕ}
    {μA : Measure (Matrix (Fin M) (Fin N) ℝ)} (hμ : IsRightOrthogonallyInvariant μA)
    (Ξ₀ : Matrix.orthogonalGroup (Fin N) ℝ) :
    μA.map (fun A ↦ modulatedChannel A Ξ₀) = μA ∧
      IsRightOrthogonallyInvariant (μA.map (fun A ↦ modulatedChannel A Ξ₀)) := by
  have heq : μA.map (fun A ↦ modulatedChannel A Ξ₀) = μA := hμ Ξ₀
  rw [heq]
  exact ⟨rfl, hμ⟩

/-- Isotropic Gaussian (Ginibre) matrix ensemble on `Matrix (Fin M) (Fin N) ℝ` with independent
rows distributed according to `multivariateGaussian 0 (sigma2 • 1)`. -/
noncomputable def isotropicMatrixLaw (M N : ℕ) (sigma2 : ℝ) :
    Measure (Matrix (Fin M) (Fin N) ℝ) :=
  (Measure.pi fun _ : Fin M ↦
    multivariateGaussian 0 (sigma2 • (1 : Matrix (Fin N) (Fin N) ℝ))).map
    (fun rows : Fin M → EuclideanSpace ℝ (Fin N) ↦ Matrix.of fun i j ↦ rows i j)

theorem isotropicMatrixLaw_def (M N : ℕ) (sigma2 : ℝ) :
    isotropicMatrixLaw M N sigma2 =
      (Measure.pi fun _ : Fin M ↦
        multivariateGaussian 0 (sigma2 • (1 : Matrix (Fin N) (Fin N) ℝ))).map
        (fun rows : Fin M → EuclideanSpace ℝ (Fin N) ↦ Matrix.of fun i j ↦ rows i j) := by rfl

private lemma measurable_rowsToMatrix (M N : ℕ) :
    Measurable (fun rows : Fin M → EuclideanSpace ℝ (Fin N) ↦ Matrix.of fun i j ↦ rows i j) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).measurable.comp (measurable_pi_apply i)

/-- For every `M, N : ℕ` and `sigma2 : ℝ`, `isotropicMatrixLaw M N sigma2` is a genuine probability
measure on `Matrix (Fin M) (Fin N) ℝ`. -/
theorem isProbabilityMeasure_isotropicMatrixLaw (M N : ℕ) (sigma2 : ℝ) :
    IsProbabilityMeasure (isotropicMatrixLaw M N sigma2) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_rowsToMatrix M N).aemeasurable).mpr inferInstance

/-- Non-vacuity witness for RRI matrix ensembles: for every `M, N : ℕ` and `0 ≤ sigma2`, the
isotropic Gaussian matrix law `isotropicMatrixLaw M N sigma2` satisfies
`IsRightOrthogonallyInvariant`. -/
theorem isRightOrthogonallyInvariant_isotropicMatrixLaw (M N : ℕ) {sigma2 : ℝ}
    (hsigma2 : 0 ≤ sigma2) :
    IsRightOrthogonallyInvariant (isotropicMatrixLaw M N sigma2) := by
  intro Ξ
  let ν : Measure (EuclideanSpace ℝ (Fin N)) :=
    multivariateGaussian 0 (sigma2 • (1 : Matrix (Fin N) (Fin N) ℝ))
  let Φ : (Fin M → EuclideanSpace ℝ (Fin N)) → Matrix (Fin M) (Fin N) ℝ :=
    fun rows ↦ Matrix.of fun i j ↦ rows i j
  have hS : (sigma2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hsigma2
  have hrow_mp : MeasurePreserving (fun r : EuclideanSpace ℝ (Fin N) ↦ Ξ.1ᵀ.toEuclideanLin r)
      ν ν := by
    refine ⟨(Ξ.1ᵀ.toEuclideanLin).toContinuousLinearMap.measurable, ?_⟩
    have haff := map_affine_multivariateGaussian 0 hS Ξ.1ᵀ 0
    simp only [map_zero, add_zero, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, orth_transpose_mul_self Ξ] at haff
    exact haff
  have hpi_mp : MeasurePreserving
      (fun rows : Fin M → EuclideanSpace ℝ (Fin N) ↦ fun i ↦ Ξ.1ᵀ.toEuclideanLin (rows i))
      (Measure.pi fun _ : Fin M ↦ ν) (Measure.pi fun _ : Fin M ↦ ν) := by
    refine ⟨Measurable.of_eval fun i ↦ hrow_mp.measurable.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ hrow_mp.measurable.aemeasurable]
    simp_rw [hrow_mp.map_eq]
  have hintertwine : (fun A : Matrix (Fin M) (Fin N) ℝ ↦ A * Ξ.1) ∘ Φ =
      Φ ∘ (fun rows : Fin M → EuclideanSpace ℝ (Fin N) ↦ fun i ↦ Ξ.1ᵀ.toEuclideanLin (rows i)) := by
    ext rows i j
    have hl := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) Ξ.1ᵀ (rows i)) j
    simp only [Function.comp_apply, Φ, Matrix.of_apply, Matrix.mul_apply]
    change ∑ k : Fin N, rows i k * Ξ.1 k j = (Ξ.1ᵀ.toEuclideanLin (rows i)).ofLp j
    rw [hl]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [isotropicMatrixLaw_def, Measure.map_map (measurable_mul_right_matrix Ξ.1)
    (measurable_rowsToMatrix M N), hintertwine, ← Measure.map_map (measurable_rowsToMatrix M N)
    hpi_mp.measurable, hpi_mp.map_eq]

/-- Orthogonal conjugation of the Gram matrix under right modulation. -/
theorem modulatedChannel_transpose_mul_self {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) :
    (modulatedChannel A Ξ)ᵀ * modulatedChannel A Ξ = Ξ.1ᵀ * (Aᵀ * A) * Ξ.1 := by
  rw [modulatedChannel_apply, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Invariance of the Gram characteristic polynomial under right orthogonal modulation. -/
theorem charpoly_modulatedChannel_gram {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) :
    ((modulatedChannel A Ξ)ᵀ * modulatedChannel A Ξ).charpoly = (Aᵀ * A).charpoly := by
  rw [modulatedChannel_transpose_mul_self, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    orth_mul_transpose_self Ξ, Matrix.one_mul]

/-- Invariance of the Gram matrix trace under right orthogonal modulation. -/
theorem trace_modulatedChannel_gram {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) :
    ((modulatedChannel A Ξ)ᵀ * modulatedChannel A Ξ).trace = (Aᵀ * A).trace := by
  rw [modulatedChannel_transpose_mul_self, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    orth_mul_transpose_self Ξ, Matrix.one_mul]

/-- Invariance of `det(1 + c • Jᵀ J)` under right orthogonal modulation for every SNR scaling
`c : ℝ`. -/
theorem det_one_add_smul_modulatedChannel_gram {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) (c : ℝ) :
    (1 + c • ((modulatedChannel A Ξ)ᵀ * modulatedChannel A Ξ)).det =
      (1 + c • (Aᵀ * A)).det := by
  have hconj : (1 : Matrix (Fin N) (Fin N) ℝ) +
      c • ((modulatedChannel A Ξ)ᵀ * modulatedChannel A Ξ) = Ξ.1ᵀ * (1 + c • (Aᵀ * A)) * Ξ.1 := by
    rw [modulatedChannel_transpose_mul_self, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      orth_transpose_mul_self Ξ, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    orth_transpose_mul_self Ξ, Matrix.det_one, one_mul]

/-- Invariance of `(lmmsePosteriorCov J vIn sigmaW2).trace` under right orthogonal modulation. -/
theorem trace_lmmsePosteriorCov_modulatedChannel {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Ξ : Matrix.orthogonalGroup (Fin N) ℝ) {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hs : 0 < sigmaW2) :
    (lmmsePosteriorCov (modulatedChannel A Ξ) vIn sigmaW2).trace =
      (lmmsePosteriorCov A vIn sigmaW2).trace := by
  let P := lmmsePrecision A vIn sigmaW2
  have hP_eq : P = ridgePrecision (Real.sqrt sigmaW2⁻¹ • A) (fun _ ↦ vIn⁻¹) := by
    ext i j
    simp only [P, lmmsePrecision_apply, ridgePrecision_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt (inv_nonneg.mpr hs.le)]; split_ifs <;> ring
  have hdet : 0 < P.det :=
    hP_eq ▸ det_ridgePrecision_pos (Real.sqrt sigmaW2⁻¹ • A) fun _ ↦ inv_pos.mpr hv
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hdet.ne')
  have hprec : lmmsePrecision (modulatedChannel A Ξ) vIn sigmaW2 = Ξ.1ᵀ * P * Ξ.1 := by
    dsimp only [P]
    rw [lmmsePrecision_apply, lmmsePrecision_apply, modulatedChannel_transpose_mul_self,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      orth_transpose_mul_self Ξ, Matrix.mul_smul, Matrix.smul_mul]
  have hinv : (Ξ.1ᵀ * P * Ξ.1)⁻¹ = Ξ.1ᵀ * P⁻¹ * Ξ.1 := Matrix.inv_eq_right_inv (by
    have h1 : (Ξ.1ᵀ * P * Ξ.1) * (Ξ.1ᵀ * P⁻¹ * Ξ.1) =
        Ξ.1ᵀ * (P * ((Ξ.1 * Ξ.1ᵀ) * (P⁻¹ * Ξ.1))) := by simp only [Matrix.mul_assoc]
    rw [h1, orth_mul_transpose_self Ξ, Matrix.one_mul, ← Matrix.mul_assoc P P⁻¹ Ξ.1, hP_mul,
      Matrix.one_mul, orth_transpose_mul_self Ξ])
  rw [lmmsePosteriorCov_apply, lmmsePosteriorCov_apply, hprec, hinv, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, orth_mul_transpose_self Ξ, Matrix.one_mul]

/-- Exact invariance of the vector linear Gaussian mutual information $I(X; (A \Xi) X + Z) =
I(X; A X + Z)$ under right orthogonal modulation `modulatedChannel A Ξ`. -/
theorem toReal_mutualInfoRV_modulatedChannel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N : ℕ} {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (A : Matrix (Fin M) (Fin N) ℝ) (Ξ : Matrix.orthogonalGroup (Fin N) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin N)} {Z : Ω → EuclideanSpace ℝ (Fin M)}
    (hXZ : IndepFun X Z μ) (hX : HasLaw X (multivariateGaussian 0 (P • 1)) μ)
    (hZ : HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ) :
    (mutualInfoRV X (fun ω ↦ (modulatedChannel A Ξ).toEuclideanLin (X ω) + Z ω) μ).toReal =
      (mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) μ).toReal := by
  rw [toReal_mutualInfoRV_vector_linear_gaussian_det hP hsigma2 (modulatedChannel A Ξ) hXZ hX hZ,
    toReal_mutualInfoRV_vector_linear_gaussian_det hP hsigma2 A hXZ hX hZ,
    det_one_add_smul_modulatedChannel_gram]

end InterleaversAndModulation

/-! ### 4. Entropic CLT Gaussianizer and Double-Sided Orthogonal Mixing -/

section OrthogonalGaussianizerAndMixing

/-- One-dimensional Gaussian differential-entropy deficit
$D(f) = h(\mathcal{N}(0, v)) - h(f)$. -/
noncomputable def gaussianEntropyGap (v : ℝ) (f : ℝ → ℝ) : ℝ :=
  shannonDiffEntropy (isotropicGaussianPDF v : ℝ → ℝ) - shannonDiffEntropy f

theorem gaussianEntropyGap_def (v : ℝ) (f : ℝ → ℝ) : gaussianEntropyGap v f =
    shannonDiffEntropy (isotropicGaussianPDF v : ℝ → ℝ) - shannonDiffEntropy f := by rfl

@[simp, grind =]
theorem gaussianEntropyGap_apply (v : ℝ) (f : ℝ → ℝ) : gaussianEntropyGap v f =
    shannonDiffEntropy (isotropicGaussianPDF v : ℝ → ℝ) - shannonDiffEntropy f := by rfl

theorem gaussianEntropyGap_isotropicGaussianPDF (v : ℝ) :
    gaussianEntropyGap v (isotropicGaussianPDF v : ℝ → ℝ) = 0 := by simp [gaussianEntropyGap_apply]

/-- Nonnegativity of `gaussianEntropyGap v f` for any 1D probability density `f` of variance
`v > 0`. -/
theorem gaussianEntropyGap_nonneg {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : HasFiniteSecondMoment f) (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hm2 : densitySecondMoment f = v) : 0 ≤ gaussianEntropyGap v f := by
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  have hle := shannonDiffEntropy_le_gaussian_of_secondMoment hdim hf hlog
  have hg := shannonDiffEntropy_isotropicGaussianPDF (E := ℝ) hv
  rw [hm2, Module.finrank_self, Nat.cast_one, div_one] at hle
  rw [Module.finrank_self, Nat.cast_one] at hg
  rw [gaussianEntropyGap_apply, hg]; linarith

/-- Kullback–Leibler representation `gaussianEntropyGap v f = ∫ f(x) log(f(x) / N(0, v)(x)) dx`
for any 1D probability density `f` of second moment `v > 0`. -/
theorem gaussianEntropyGap_eq_integral_mul_log_div {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : HasFiniteSecondMoment f) (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hm2 : densitySecondMoment f = v) :
    gaussianEntropyGap v f = ∫ x : ℝ, f x * Real.log (f x / isotropicGaussianPDF v x) := by
  have hlog_g : (fun x : ℝ ↦ f x * Real.log (isotropicGaussianPDF v x)) =
      fun x ↦ (-(1 : ℝ) / 2 * Real.log (2 * Real.pi * v)) * f x -
        (2 * v)⁻¹ * (‖x‖ ^ 2 * f x) := funext fun x ↦ by
    rw [isotropicGaussianPDF_apply hv, Module.finrank_self, Nat.cast_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by positivity),
      Real.log_exp]; ring
  have hg_int : Integrable (fun x : ℝ ↦ f x * Real.log (isotropicGaussianPDF v x)) volume :=
    hlog_g ▸ (hf.1.integrable.const_mul _).sub (hf.2.const_mul _)
  have hg_val : ∫ x : ℝ, f x * Real.log (isotropicGaussianPDF v x) =
      -shannonDiffEntropy (isotropicGaussianPDF v : ℝ → ℝ) := by
    rw [hlog_g, integral_sub (hf.1.integrable.const_mul _) (hf.2.const_mul _), integral_const_mul,
      integral_const_mul, hf.1.integral_eq_one, mul_one, ← densitySecondMoment_def, hm2,
      shannonDiffEntropy_isotropicGaussianPDF hv, Module.finrank_self, Nat.cast_one,
      show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp [hv.ne']; ring
  have hpt : (fun x : ℝ ↦ f x * Real.log (f x / isotropicGaussianPDF v x)) =
      fun x ↦ f x * Real.log (f x) - f x * Real.log (isotropicGaussianPDF v x) := funext fun x ↦ by
    rcases (hf.1.nonneg x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' (isotropicGaussianPDF_pos hv x).ne']; ring
  rw [hpt, integral_sub hlog hg_int, hg_val, gaussianEntropyGap_apply]
  simp only [shannonDiffEntropy_apply]
  ring

private lemma differentiable_dilateDensity_real {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) : Differentiable ℝ (dilateDensity c f) := by
  have hfun : dilateDensity c f = fun x : ℝ ↦ c * f (c * x) := funext fun x ↦ by
    rw [dilateDensity_of_pos hc, Module.finrank_self, pow_one, smul_eq_mul]
  exact hfun ▸ (hf.comp (differentiable_id.const_mul c)).const_mul c

private lemma integrable_fisherQuot_dilateDensity_real {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hJ : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2 / f x) volume) :
    Integrable (fun x : ℝ ↦ (deriv (dilateDensity c f) x) ^ 2 / dilateDensity c f x) volume := by
  have hfun : dilateDensity c f = fun x : ℝ ↦ c * f (c * x) := funext fun x ↦ by
    rw [dilateDensity_of_pos hc, Module.finrank_self, pow_one, smul_eq_mul]
  have hquot : (fun x : ℝ ↦ (deriv (dilateDensity c f) x) ^ 2 / dilateDensity c f x) =
      fun x ↦ c ^ 3 * ((deriv f (c • x)) ^ 2 / f (c • x)) := funext fun x ↦ by
    have hd : HasDerivAt (dilateDensity c f) (c ^ 2 * deriv f (c * x)) x := by
      rw [hfun]; simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
        (((hf_diff (c * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul c)).const_mul c)
    rw [hd.deriv, dilateDensity_of_pos hc, Module.finrank_self, pow_one, smul_eq_mul]
    field_simp [hc.ne']
  exact hquot ▸ (hJ.comp_smul hc.ne').const_mul (c ^ 3)

private lemma shannonEntropyPower_dilate_inv_real {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hJf : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2 / f x) volume) :
    shannonEntropyPower (dilateDensity a⁻¹ f) = a ^ 2 * shannonEntropyPower f := by
  have hμ := hasLocationScore_withDensity_of_differentiable hf_diff hf.1.nonneg
    hf.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hf.1 hJf) hJf
  have hμ2 := memLp_id_two_withDensity_real hf_diff hf
  have hlog := integrable_mul_log_of_diffEntropy_ne_bot_ne_top hf.1
    (hμ.diffEntropy_ne_bot hμ2) (hμ.diffEntropy_ne_top hμ2)
  rw [shannonEntropyPower_dilateDensity (inv_pos.mpr ha) (by simp) hf.1 hlog,
    Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma densityFirstMoment_dilateDensity_real {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    densityFirstMoment (dilateDensity c f) = c⁻¹ * densityFirstMoment f := by
  have hrew : (fun x : ℝ ↦ dilateDensity c f x • x) = fun x ↦ f (c • x) • (c • x) :=
    funext fun x ↦ by
      rw [dilateDensity_of_pos hc, Module.finrank_self, pow_one, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]; ring
  rw [densityFirstMoment_def, densityFirstMoment_def, hrew,
    Measure.integral_comp_smul_of_nonneg volume (fun y : ℝ ↦ f y • y) c (hR := hc.le),
    Module.finrank_self, pow_one, smul_eq_mul]

private lemma exp_convex_two {w₁ w₂ x y : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    Real.exp (w₁ * x + w₂ * y) ≤ w₁ * Real.exp x + w₂ * Real.exp y := by
  set m := w₁ * x + w₂ * y
  have h1 : 1 ≤ w₁ * Real.exp (x - m) + w₂ * Real.exp (y - m) := by
    have hlin : w₁ * (x - m + 1) + w₂ * (y - m + 1) = 1 := by
      calc w₁ * (x - m + 1) + w₂ * (y - m + 1) = (1 - (w₁ + w₂)) * m + (w₁ + w₂) := by
            dsimp only [m]; ring
        _ = 1 := by rw [hw]; ring
    nlinarith [Real.add_one_le_exp (x - m), Real.add_one_le_exp (y - m)]
  calc Real.exp m ≤ (w₁ * Real.exp (x - m) + w₂ * Real.exp (y - m)) * Real.exp m := by
        simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos m).le
    _ = w₁ * Real.exp x + w₂ * Real.exp y := by
        rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; simp

/-- Differential entropy superadditivity under orthogonal linear mixing `a * U₁ + b * U₂`
(`a > 0`, `b > 0`, `a ^ 2 + b ^ 2 = 1`) deduced from the 1D Shannon Entropy Power Inequality. -/
theorem shannonDiffEntropy_orthogonalMix_ge {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hJf : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : HasFiniteSecondMoment g)
    (hJg : Integrable (fun x : ℝ ↦ (deriv g x) ^ 2 / g x) volume)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    a ^ 2 * shannonDiffEntropy f + b ^ 2 * shannonDiffEntropy g ≤
      shannonDiffEntropy (densityConv (dilateDensity a⁻¹ f) (dilateDensity b⁻¹ g)) := by
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  have hai : 0 < a⁻¹ := inv_pos.mpr ha; have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hepi := shannonEntropyPower_add_le_densityConv_real
    (differentiable_dilateDensity_real hai hf_diff) (hasFiniteSecondMoment_dilateDensity hai.ne' hf)
    (integrable_fisherQuot_dilateDensity_real hai hf_diff hJf)
    (differentiable_dilateDensity_real hbi hg_diff) (hasFiniteSecondMoment_dilateDensity hbi.ne' hg)
    (integrable_fisherQuot_dilateDensity_real hbi hg_diff hJg)
  rw [shannonEntropyPower_dilate_inv_real ha hf_diff hf hJf,
    shannonEntropyPower_dilate_inv_real hb hg_diff hg hJg,
    shannonEntropyPower_of_finrank_pos hdim, shannonEntropyPower_of_finrank_pos hdim,
    shannonEntropyPower_of_finrank_pos hdim, Module.finrank_self, Nat.cast_one, div_one] at hepi
  have hconv := exp_convex_two (sq_nonneg a) (sq_nonneg b) hab
    (x := 2 * shannonDiffEntropy f) (y := 2 * shannonDiffEntropy g)
  have hexp_le : Real.exp (2 * (a ^ 2 * shannonDiffEntropy f + b ^ 2 * shannonDiffEntropy g)) ≤
      Real.exp (2 * shannonDiffEntropy
        (densityConv (dilateDensity a⁻¹ f) (dilateDensity b⁻¹ g))) :=
    (le_of_eq (by congr 1; ring)).trans (hconv.trans hepi)
  linarith [Real.exp_le_exp.mp hexp_le]

/-- Convexity-type contraction of `gaussianEntropyGap v` under normalized orthogonal mixing. -/
theorem gaussianEntropyGap_orthogonalMix_le (v : ℝ) {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hJf : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : HasFiniteSecondMoment g)
    (hJg : Integrable (fun x : ℝ ↦ (deriv g x) ^ 2 / g x) volume)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    gaussianEntropyGap v (densityConv (dilateDensity a⁻¹ f) (dilateDensity b⁻¹ g)) ≤
      a ^ 2 * gaussianEntropyGap v f + b ^ 2 * gaussianEntropyGap v g := by
  have hent := shannonDiffEntropy_orthogonalMix_ge hf_diff hf hJf hg_diff hg hJg ha hb hab
  simp only [gaussianEntropyGap_apply]
  set hG := shannonDiffEntropy (isotropicGaussianPDF v : ℝ → ℝ)
  have h1 : hG = (a ^ 2 + b ^ 2) * hG := by rw [hab, one_mul]
  linarith

/-- Tulino–Verdú orthogonal linear-mixing KL Gaussianizer theorem: for zero-mean 1D densities
`f, g : ℝ → ℝ` with common variance `v > 0` and `a, b > 0` (`a ^ 2 + b ^ 2 = 1`), the mixed density
`densityConv (dilateDensity a⁻¹ f) (dilateDensity b⁻¹ g)` preserves zero mean and variance `v`, has
nonnegative `gaussianEntropyGap v`, and reduces non-Gaussianness below `max (D(f)) (D(g))`. -/
theorem orthogonalMix_gaussianizer {v : ℝ} (hv : 0 < v) {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hJf : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2 / f x) volume)
    (hm1f : densityFirstMoment f = 0) (hm2f : densitySecondMoment f = v)
    (hg_diff : Differentiable ℝ g) (hg : HasFiniteSecondMoment g)
    (hJg : Integrable (fun x : ℝ ↦ (deriv g x) ^ 2 / g x) volume)
    (hm1g : densityFirstMoment g = 0) (hm2g : densitySecondMoment g = v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    let mixed := densityConv (dilateDensity a⁻¹ f) (dilateDensity b⁻¹ g)
    densityFirstMoment mixed = 0 ∧ densitySecondMoment mixed = v ∧
      0 ≤ gaussianEntropyGap v mixed ∧
      gaussianEntropyGap v mixed ≤
        a ^ 2 * gaussianEntropyGap v f + b ^ 2 * gaussianEntropyGap v g ∧
      gaussianEntropyGap v mixed ≤ max (gaussianEntropyGap v f) (gaussianEntropyGap v g) := by
  dsimp only
  set f_a := dilateDensity a⁻¹ f; set g_b := dilateDensity b⁻¹ g; set mixed := densityConv f_a g_b
  have hai : 0 < a⁻¹ := inv_pos.mpr ha; have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hfa_fin := hasFiniteSecondMoment_dilateDensity hai.ne' hf
  have hgb_fin := hasFiniteSecondMoment_dilateDensity hbi.ne' hg
  have hm1_fa : densityFirstMoment f_a = 0 := by
    rw [densityFirstMoment_dilateDensity_real hai, hm1f, mul_zero]
  have hm1_gb : densityFirstMoment g_b = 0 := by
    rw [densityFirstMoment_dilateDensity_real hbi, hm1g, mul_zero]
  have hm1_mix : densityFirstMoment mixed = 0 := by
    rw [densityFirstMoment_densityConv hfa_fin hgb_fin, hm1_fa, hm1_gb, add_zero]
  obtain ⟨hmix_fin, hm2_raw⟩ := densitySecondMoment_densityConv hfa_fin hgb_fin
  have hm2_mix : densitySecondMoment mixed = v := by
    rw [hm2_raw, hm1_fa, hm1_gb, inner_zero_left, mul_zero, add_zero,
      densitySecondMoment_dilateDensity hai, densitySecondMoment_dilateDensity hbi, hm2f, hm2g,
      Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv,
      Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    calc a ^ 2 * v + b ^ 2 * v = (a ^ 2 + b ^ 2) * v := by ring
      _ = v := by rw [hab, one_mul]
  have hmix_log : Integrable (fun x : ℝ ↦ mixed x * Real.log (mixed x)) volume := by
    have hfa_diff := differentiable_dilateDensity_real hai hf_diff
    have hfa_J := integrable_fisherQuot_dilateDensity_real hai hf_diff hJf
    have hμf := hasLocationScore_withDensity_of_differentiable hfa_diff hfa_fin.1.nonneg
      hfa_fin.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hfa_fin.1 hfa_J) hfa_J
    have hμf2 := memLp_id_two_withDensity_real hfa_diff hfa_fin
    have hgb_diff := differentiable_dilateDensity_real hbi hg_diff
    have hgb_J := integrable_fisherQuot_dilateDensity_real hbi hg_diff hJg
    have hμg := hasLocationScore_withDensity_of_differentiable hgb_diff hgb_fin.1.nonneg
      hgb_fin.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hgb_fin.1 hgb_J) hgb_J
    have hμg2 := memLp_id_two_withDensity_real hgb_diff hgb_fin
    let _ := hμf.isProbabilityMeasure; let _ := hμg.isProbabilityMeasure
    have hconv := hμf.conv (volume.withDensity fun x ↦ ENNReal.ofReal (g_b x))
    have hwith := withDensity_densityConv_real hfa_fin.1 hgb_fin.1
    have hconv2 : MemLp id 2 ((volume.withDensity fun x ↦ ENNReal.ofReal (f_a x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g_b x))) := by
      rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
      exact (hμf2.comp_measurePreserving measurePreserving_fst).add
        (hμg2.comp_measurePreserving measurePreserving_snd)
    exact integrable_mul_log_of_diffEntropy_ne_bot_ne_top hmix_fin.1
      (hwith ▸ hconv.diffEntropy_ne_bot hconv2) (hwith ▸ hconv.diffEntropy_ne_top hconv2)
  have hgap_nn := gaussianEntropyGap_nonneg hv hmix_fin hmix_log hm2_mix
  have hgap_le := gaussianEntropyGap_orthogonalMix_le v hf_diff hf hJf hg_diff hg hJg ha hb hab
  have hgap_max :
      gaussianEntropyGap v mixed ≤ max (gaussianEntropyGap v f) (gaussianEntropyGap v g) := by
    refine hgap_le.trans ?_
    have hle1 := mul_le_mul_of_nonneg_left
      (le_max_left (gaussianEntropyGap v f) (gaussianEntropyGap v g)) (sq_nonneg a)
    have hle2 := mul_le_mul_of_nonneg_left
      (le_max_right (gaussianEntropyGap v f) (gaussianEntropyGap v g)) (sq_nonneg b)
    calc a ^ 2 * gaussianEntropyGap v f + b ^ 2 * gaussianEntropyGap v g
        ≤ (a ^ 2 + b ^ 2) * max (gaussianEntropyGap v f) (gaussianEntropyGap v g) := by linarith
      _ = max (gaussianEntropyGap v f) (gaussianEntropyGap v g) := by rw [hab, one_mul]
  exact ⟨hm1_mix, hm2_mix, hgap_nn, hgap_le, hgap_max⟩

/-- Double-sided orthogonal conjugation `orthConjMap Ξ η x = Ξᵀ (η (Ξ x))` wrapping a SISO block
`η` in an orthogonally mixed coordinate frame. -/
noncomputable def orthConjMap {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ)
    (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Ξ.1ᵀ.toEuclideanLin (η (Ξ.1.toEuclideanLin x))

theorem orthConjMap_def {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ)
    (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    orthConjMap Ξ η = fun x ↦ Ξ.1ᵀ.toEuclideanLin (η (Ξ.1.toEuclideanLin x)) := by rfl

@[simp, grind =]
theorem orthConjMap_apply {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ)
    (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    orthConjMap Ξ η x = Ξ.1ᵀ.toEuclideanLin (η (Ξ.1.toEuclideanLin x)) := by rfl

@[simp, grind =]
theorem orthConjMap_one {N : ℕ} (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    orthConjMap 1 η = η := by
  ext x i
  simp [orthConjMap_apply]

private lemma toEuclideanLin_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul_same 2 A B

private lemma toEuclideanLin_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = LinearMap.id :=
  Matrix.toLpLin_one 2

/-- Composing two orthogonal conjugations satisfies
`orthConjMap Ξ₁ (orthConjMap Ξ₂ η) = orthConjMap (Ξ₂ * Ξ₁) η`. -/
theorem orthConjMap_mul {N : ℕ} (Ξ₁ Ξ₂ : Matrix.orthogonalGroup (Fin N) ℝ)
    (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    orthConjMap Ξ₁ (orthConjMap Ξ₂ η) = orthConjMap (Ξ₂ * Ξ₁) η := by
  ext x i
  simp only [orthConjMap_apply, Submonoid.coe_mul, Matrix.transpose_mul]
  have h1 : Ξ₂.1.toEuclideanLin (Ξ₁.1.toEuclideanLin x) = (Ξ₂.1 * Ξ₁.1).toEuclideanLin x := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, h1]

/-- End-to-end cancellation between back-to-back orthogonally mixed stages: the inverse transform
`Ξᵀ` leaving the first stage and forward transform `Ξ` entering the second stage cancel
identically (`orthConjMap Ξ η₂ ∘ orthConjMap Ξ η₁ = orthConjMap Ξ (η₂ ∘ η₁)`). -/
theorem orthConjMap_comp {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ)
    (η₂ η₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    orthConjMap Ξ η₂ ∘ orthConjMap Ξ η₁ = orthConjMap Ξ (η₂ ∘ η₁) := by
  ext x i
  simp only [Function.comp_apply, orthConjMap_apply]
  have hcancel : Ξ.1.toEuclideanLin (Ξ.1ᵀ.toEuclideanLin (η₁ (Ξ.1.toEuclideanLin x))) =
      η₁ (Ξ.1.toEuclideanLin x) := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, orth_mul_transpose_self Ξ,
      toEuclideanLin_one, LinearMap.id_apply]
  rw [hcancel]

/-- Orthogonal equivariance of `sisoPosteriorMean`. -/
theorem toEuclideanLin_sisoPosteriorMean {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ) (s : EuclideanSpace ℝ (Fin N)) :
    M.toEuclideanLin (sisoPosteriorMean xIn vIn s) =
      sisoPosteriorMean (M.toEuclideanLin xIn) vIn (M.toEuclideanLin s) := by
  rw [sisoPosteriorMean_apply, sisoPosteriorMean_apply, map_add, map_smul]

/-- Orthogonal equivariance of `sisoExtrinsicMean`. -/
theorem toEuclideanLin_sisoExtrinsicMean {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (xPost xIn : EuclideanSpace ℝ (Fin N)) (alpha : ℝ) :
    M.toEuclideanLin (sisoExtrinsicMean xPost xIn alpha) =
      sisoExtrinsicMean (M.toEuclideanLin xPost) (M.toEuclideanLin xIn) alpha := by
  rw [sisoExtrinsicMean_apply, sisoExtrinsicMean_apply, map_smul, map_sub, map_smul]

/-- End-to-end invariance of `sisoUpdateFromScore` under double-sided orthogonal mixing when the
score in the rotated frame `u = Ξ x` is `Ξ (s (Ξᵀ u))`. -/
theorem orthConjMap_sisoUpdateFromScore_xOut {N : ℕ} (Ξ : Matrix.orthogonalGroup (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (vIn J : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    orthConjMap Ξ (fun u ↦
      (sisoUpdateFromScore u vIn (Ξ.1.toEuclideanLin (s (Ξ.1ᵀ.toEuclideanLin u))) J).xOut) xIn =
      (sisoUpdateFromScore xIn vIn (s xIn) J).xOut := by
  have h1 : Ξ.1ᵀ.toEuclideanLin (Ξ.1.toEuclideanLin xIn) = xIn := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, orth_transpose_mul_self Ξ,
      toEuclideanLin_one, LinearMap.id_apply]
  have h2 : Ξ.1ᵀ.toEuclideanLin (Ξ.1.toEuclideanLin (s xIn)) = s xIn := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, orth_transpose_mul_self Ξ,
      toEuclideanLin_one, LinearMap.id_apply]
  rw [orthConjMap_apply, sisoUpdateFromScore_xOut, toEuclideanLin_sisoExtrinsicMean,
    toEuclideanLin_sisoPosteriorMean, h1, h2, ← sisoUpdateFromScore_xOut]

end OrthogonalGaussianizerAndMixing

end Papers.arxiv_2601_07095
