module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.LimitingMirrorFlow
public import Papers.arxiv_2606_23198.MirrorFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Entropic Mirror Flows on the Non-Negative Orthant and Weighted `ℓ₁` Potentials

This module formalizes under standard Lean axioms the convex analysis, support-function geometry,
active-set complementarity, smooth entropic mirror-flow trajectories, and singular-initialization
limiting dynamics on the non-negative orthant `ℝ_{≥ 0}^d`, together with the Fenchel conjugate,
relative interior, and primal/dual subdifferential calculus of positively weighted `ℓ₁` mirror
potentials `x ↦ ∑ᵢ λᵢ |xᵢ|` used in the limiting theory of asymmetric diagonal linear networks.

## Main declarations

* `Papers.arxiv_2606_23198.nonnegOrthant`, `Papers.arxiv_2606_23198.nonposOrthant`,
  `Papers.arxiv_2606_23198.negOrthant`, `Papers.arxiv_2606_23198.onesVec`,
  `Papers.arxiv_2606_23198.hadamardProd`: orthant cones, all-ones vector, and componentwise
  Hadamard product on `EuclideanSpace ℝ (Fin d)` with inner-product, norm, and time-derivative
  calculus.
* `Papers.arxiv_2606_23198.orthantEntropicPotential`,
  `Papers.arxiv_2606_23198.isGammaZero_orthantEntropicPotential`,
  `Papers.arxiv_2606_23198.fenchelConj_orthantEntropicPotential`,
  `Papers.arxiv_2606_23198.hasGradientAt_fenchelConj_orthantEntropicPotential`,
  `Papers.arxiv_2606_23198.hasGradientAt_orthantEntropicPotential`: entropic mirror potential
  `h(x) = ∑ᵢ (xᵢ log xᵢ - xᵢ)` on `ℝ_{≥ 0}^d`, its Fenchel conjugate `h^*(w) = ∑ₖ exp(wₖ)`, and
  their primal and dual gradient formulas.
* `Papers.arxiv_2606_23198.supportFun_nonnegOrthant`,
  `Papers.arxiv_2606_23198.intrinsicInterior_nonposOrthant`,
  `Papers.arxiv_2606_23198.affineSpan_nonposOrthant`,
  `Papers.arxiv_2606_23198.orthantActiveSet`,
  `Papers.arxiv_2606_23198.subdiff_indicatorFun_nonposOrthant_of_mem`,
  `Papers.arxiv_2606_23198.subdiff_indicatorFun_nonposOrthant_eq_activeSet`: support function
  `σ_{ℝ_{≥ 0}^d} = ι_{ℝ_{≤ 0}^d}`, relative interior `ℝ_{< 0}^d`, full affine span, and active-set
  sparsity/complementarity characterizations of `∂ι_{ℝ_{≤ 0}^d}(w)`.
* `Papers.arxiv_2606_23198.orthantEntropicDual`,
  `Papers.arxiv_2606_23198.orthantEntropicPrimal`,
  `Papers.arxiv_2606_23198.limiting_mirrorFlow_orthant`,
  `Papers.arxiv_2606_23198.limiting_mirrorFlow_orthant_canonical`: smooth entropic mirror-flow
  trajectories and singular-initialization limiting dynamics from `x₀^ε = ε 1` (`w₀^ε = (log ε) 1`).
* `Papers.arxiv_2606_23198.weightedL1Potential`,
  `Papers.arxiv_2606_23198.isGammaZero_weightedL1Potential`,
  `Papers.arxiv_2606_23198.subdiff_weightedL1Potential`,
  `Papers.arxiv_2606_23198.fenchelConj_weightedL1Potential`,
  `Papers.arxiv_2606_23198.subdiff_fenchelConj_weightedL1Potential`: weighted `ℓ₁` mirror
  potential `x ↦ ∑ᵢ λᵢ |xᵢ|`, its hyperrectangle indicator conjugate, and primal/dual
  subdifferential sign characterizations.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{subsec:diagonal}` and `\label{eq:diagonal-limit-dual}` (Section 4.1.1, lines 325–354):
  `nonnegOrthant`, `nonposOrthant`, `negOrthant`, `onesVec`, `orthantEntropicPotential`,
  `fenchelConj_orthantEntropicPotential`, `supportFun_nonnegOrthant`,
  `intrinsicInterior_nonposOrthant`, `affineSpan_nonposOrthant`, `orthantActiveSet`,
  `subdiff_indicatorFun_nonposOrthant_of_mem`, `subdiff_indicatorFun_nonposOrthant_eq_activeSet`,
  `norm_log_smul_onesVec`, `tendsto_normalized_log_smul_onesVec`, `limiting_mirrorFlow_orthant`,
  `limiting_mirrorFlow_orthant_canonical`.
* `\label{thm:dln-asym}`, and Appendix B `\label{sec:proof-dln-asym}` (Section
  4.1.2 lines 440–475 and Appendix B lines 1129–1225): `hadamardProd`, `weightedL1Potential`,
  `isGammaZero_weightedL1Potential`, `subdiff_weightedL1Potential`,
  `fenchelConj_weightedL1Potential`, `subdiff_fenchelConj_weightedL1Potential`,
  `intrinsicInterior_effDom_fenchelConj_weightedL1Potential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Private coordinate calculus helpers on `EuclideanSpace ℝ (Fin d)` -/

section PrivateCoordHelpers

private noncomputable def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM i x = x i := rfl

private lemma euclidean_inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma euclidean_norm_sq_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

private lemma norm_coord_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have hle : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [euclidean_norm_sq_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hle

private noncomputable def stdBasisVec {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ if j = i then (1 : ℝ) else 0)

private lemma stdBasisVec_apply {d : ℕ} (i j : Fin d) :
    stdBasisVec i j = if j = i then (1 : ℝ) else 0 := rfl

private lemma norm_stdBasisVec {d : ℕ} (i : Fin d) : ‖stdBasisVec i‖ = 1 := by
  have hsq : ‖stdBasisVec i‖ ^ 2 = 1 := by
    rw [euclidean_norm_sq_eq_sum, Finset.sum_eq_single i]
    · simp [stdBasisVec_apply]
    · intro j _ hji; simp [stdBasisVec_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

private lemma sum_coord_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ a ∈ s, g a) j = ∑ a ∈ s, g a j :=
  map_sum (coordCLM j) g s

private lemma sum_smul_stdBasisVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (v i) • stdBasisVec i = v := by
  ext j
  change (∑ i : Fin d, (v i) • stdBasisVec i) j = v j
  rw [sum_coord_apply, Finset.sum_eq_single j]
  · simp [stdBasisVec_apply]
  · intro i _ hij; simp [stdBasisVec_apply, hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma continuous_sum_univ {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {d : ℕ} {f : Fin d → X → Y}
    (hf : ∀ i : Fin d, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin d, f i x) := by
  classical
  have haux : ∀ s : Finset (Fin d), Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using
          (show Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) from (hf a).add ih)
  exact haux Finset.univ

private lemma convexOn_univ_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    {f : Fin d → E → ℝ} (hf : ∀ i : Fin d, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun x ↦ ∑ i : Fin d, f i x) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2 hx hy ha hb hab

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma hasDerivAt_euclidean_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin d, HasDerivAt (fun s ↦ (f s i : ℝ)) (f' i : ℝ) t := by
  constructor
  · intro hf i
    simpa only [coordCLM_apply, Function.comp_def] using
      (coordCLM i).hasFDerivAt.comp_hasDerivAt t hf
  · intro hf
    have hsum : f = fun s ↦ ∑ i : Fin d, (f s i) • stdBasisVec i :=
      funext fun s ↦ (sum_smul_stdBasisVec (f s)).symm
    have hsum' : f' = ∑ i : Fin d, (f' i) • stdBasisVec i :=
      (sum_smul_stdBasisVec f').symm
    rw [hsum, hsum']
    convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hf i).smul_const (stdBasisVec i) using 1
    ext s j
    rw [Finset.sum_apply, sum_coord_apply]

private lemma hasGradientAt_sum_coord {d : ℕ} {g g' : Fin d → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin d, HasDerivAt (g i) (g' i (x i)) (x i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, g i (y i))
      (WithLp.toLp 2 (fun i ↦ g' i (x i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, g i (y i))
      (∑ i : Fin d, (g' i (x i)) • coordCLM i) x := by
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hg i).comp_hasFDerivAt x (hasFDerivAt_coord i x) using 1
    ext y
    simp [Finset.sum_apply]
  refine hfderiv.congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_sum, coordCLM_apply]

private lemma intrinsicInterior_eq_interior_of_affineSpan_eq_top {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C : Set E}
    (hspan : affineSpan ℝ C = ⊤) :
    intrinsicInterior ℝ C = interior C := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨V, hVC, hV_open, hyV⟩ := mem_interior.1 hy
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.1 hV_open
    refine mem_interior.2 ⟨W, fun z hzW ↦ ?_, hW_open, hyV⟩
    have hz_aff : z ∈ affineSpan ℝ C := by rw [hspan]; trivial
    exact hVC (show (⟨z, hz_aff⟩ : affineSpan ℝ C) ∈ (↑) ⁻¹' W from hzW)
  · intro hx
    have hx_aff : x ∈ affineSpan ℝ C := subset_affineSpan ℝ C (interior_subset hx)
    refine ⟨⟨x, hx_aff⟩, mem_interior.2 ⟨(↑) ⁻¹' interior C, preimage_mono interior_subset,
      isOpen_interior.preimage continuous_subtype_val,
      show (⟨x, hx_aff⟩ : affineSpan ℝ C) ∈ (↑) ⁻¹' interior C from hx⟩, rfl⟩

end PrivateCoordHelpers

/-! ### Orthants, all-ones vector, and componentwise Hadamard product -/

section OrthantAndHadamard

/-- The non-negative orthant `ℝ_{≥ 0}^d = {x | ∀ i, 0 ≤ x i}` in `EuclideanSpace ℝ (Fin d)`. -/
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 ≤ x i}
/-- Definitional set-comprehension of `nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) :
    nonnegOrthant d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} := (rfl)
/-- Pointwise membership characterization of `nonnegOrthant`. -/
@[simp, grind =] theorem mem_nonnegOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ x i := (Iff.rfl)
/-- `0` belongs to `nonnegOrthant d`. -/
theorem zero_mem_nonnegOrthant (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d :=
  fun _ ↦ le_rfl
/-- `nonnegOrthant d` is nonempty. -/
theorem nonnegOrthant_nonempty (d : ℕ) : (nonnegOrthant d).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant d⟩

/-- `nonnegOrthant d` is convex. -/
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `nonnegOrthant d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_nonnegOrthant (d : ℕ) : IsClosed (nonnegOrthant d) := by
  have heq : nonnegOrthant d = ⋂ i : Fin d, coordCLM i ⁻¹' Ici (0 : ℝ) := by
    ext x; simp [coordCLM_apply]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (coordCLM i).continuous

/-- The non-positive orthant `ℝ_{≤ 0}^d = {w | ∀ i, w i ≤ 0}` in `EuclideanSpace ℝ (Fin d)`. -/
def nonposOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ i, w i ≤ 0}
/-- Definitional set-comprehension of `nonposOrthant`. -/
theorem nonposOrthant_def (d : ℕ) :
    nonposOrthant d = {w : EuclideanSpace ℝ (Fin d) | ∀ i, w i ≤ 0} := (rfl)
/-- Pointwise membership characterization of `nonposOrthant`. -/
@[simp, grind =] theorem mem_nonposOrthant_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ nonposOrthant d ↔ ∀ i, w i ≤ 0 := (Iff.rfl)
/-- `0` belongs to `nonposOrthant d`. -/
theorem zero_mem_nonposOrthant (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonposOrthant d :=
  fun _ ↦ le_rfl
/-- `nonposOrthant d` is nonempty. -/
theorem nonposOrthant_nonempty (d : ℕ) : (nonposOrthant d).Nonempty :=
  ⟨0, zero_mem_nonposOrthant d⟩

/-- `nonposOrthant d` is convex. -/
theorem convex_nonposOrthant (d : ℕ) : Convex ℝ (nonposOrthant d) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy i))

/-- `nonposOrthant d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_nonposOrthant (d : ℕ) : IsClosed (nonposOrthant d) := by
  have heq : nonposOrthant d = ⋂ i : Fin d, coordCLM i ⁻¹' Iic (0 : ℝ) := by
    ext w; simp [coordCLM_apply]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (coordCLM i).continuous

/-- The strictly negative orthant `ℝ_{< 0}^d = {w | ∀ i, w i < 0}` in `EuclideanSpace ℝ (Fin d)`. -/
def negOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ i, w i < 0}
/-- Definitional set-comprehension of `negOrthant`. -/
theorem negOrthant_def (d : ℕ) :
    negOrthant d = {w : EuclideanSpace ℝ (Fin d) | ∀ i, w i < 0} := (rfl)
/-- Pointwise membership characterization of `negOrthant`. -/
@[simp, grind =] theorem mem_negOrthant_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ negOrthant d ↔ ∀ i, w i < 0 := (Iff.rfl)
/-- Inclusion `negOrthant d ⊆ nonposOrthant d`. -/
theorem negOrthant_subset_nonposOrthant (d : ℕ) : negOrthant d ⊆ nonposOrthant d :=
  fun _ hw i ↦ (hw i).le

/-- `negOrthant d` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_negOrthant (d : ℕ) : IsOpen (negOrthant d) := by
  have heq : negOrthant d = ⋂ i : Fin d, coordCLM i ⁻¹' Iio (0 : ℝ) := by
    ext w; simp [coordCLM_apply]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (coordCLM i).continuous

/-- The all-ones vector `1 = (1, …, 1)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
/-- Definitional formula of `onesVec`. -/
theorem onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := (rfl)
/-- Coordinate evaluation `onesVec d i = 1`. -/
@[simp, grind =] theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := (rfl)
/-- Euclidean norm `‖onesVec d‖ = √d`. -/
@[simp] theorem norm_onesVec (d : ℕ) : ‖onesVec d‖ = Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]; simp
/-- `onesVec d` belongs to `nonnegOrthant d`. -/
theorem onesVec_mem_nonnegOrthant (d : ℕ) : onesVec d ∈ nonnegOrthant d :=
  fun _ ↦ zero_le_one
/-- For `c < 0`, `c • onesVec d` belongs to `negOrthant d`. -/
theorem smul_onesVec_mem_negOrthant {d : ℕ} {c : ℝ} (hc : c < 0) :
    c • onesVec d ∈ negOrthant d := fun i ↦ by simpa using hc

/-- Componentwise Hadamard product `x ∘ y` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hadamardProd {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ x i * y i)
/-- Definitional formula of `hadamardProd`. -/
theorem hadamardProd_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x y = WithLp.toLp 2 (fun i ↦ x i * y i) := (rfl)
/-- Coordinatewise evaluation of `hadamardProd`. -/
@[simp, grind =] theorem hadamardProd_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : hadamardProd x y i = x i * y i := (rfl)
/-- Commutativity of `hadamardProd`. -/
theorem hadamardProd_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x y = hadamardProd y x := by ext i; exact mul_comm (x i) (y i)
/-- Associativity of `hadamardProd`. -/
theorem hadamardProd_assoc {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (hadamardProd x y) z = hadamardProd x (hadamardProd y z) := by
  ext i; exact mul_assoc (x i) (y i) (z i)
/-- Left distributivity of `hadamardProd` over addition. -/
theorem hadamardProd_add_right {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x (y + z) = hadamardProd x y + hadamardProd x z := by
  ext i; exact mul_add (x i) (y i) (z i)
/-- Right distributivity of `hadamardProd` over addition. -/
theorem hadamardProd_add_left {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (x + y) z = hadamardProd x z + hadamardProd y z := by
  ext i; exact add_mul (x i) (y i) (z i)
/-- Left distributivity of `hadamardProd` over subtraction. -/
theorem hadamardProd_sub_right {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x (y - z) = hadamardProd x y - hadamardProd x z := by
  ext i; exact mul_sub (x i) (y i) (z i)
/-- Right distributivity of `hadamardProd` over subtraction. -/
theorem hadamardProd_sub_left {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (x - y) z = hadamardProd x z - hadamardProd y z := by
  ext i; exact sub_mul (x i) (y i) (z i)
/-- Left scalar-multiplication compatibility of `hadamardProd`. -/
theorem hadamardProd_smul_left {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (c • x) y = c • hadamardProd x y := by ext i; exact mul_assoc c (x i) (y i)
/-- Right scalar-multiplication compatibility of `hadamardProd`. -/
theorem hadamardProd_smul_right {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x (c • y) = c • hadamardProd x y := by ext i; simp [mul_left_comm]
/-- Left negation rule for `hadamardProd`. -/
theorem hadamardProd_neg_left {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (-x) y = -hadamardProd x y := by ext i; exact neg_mul (x i) (y i)
/-- Right negation rule for `hadamardProd`. -/
theorem hadamardProd_neg_right {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x (-y) = -hadamardProd x y := by ext i; exact mul_neg (x i) (y i)

/-- Self-adjointness of Hadamard multiplication with respect to the Euclidean inner product:
`⟪hadamardProd x y, z⟫_ℝ = ⟪y, hadamardProd x z⟫_ℝ`. -/
theorem inner_hadamardProd_left {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    ⟪hadamardProd x y, z⟫_ℝ = ⟪y, hadamardProd x z⟫_ℝ := by
  simp only [euclidean_inner_eq_sum, hadamardProd_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Submultiplicativity of the Euclidean norm under `hadamardProd`:
`‖hadamardProd x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_hadamardProd_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardProd x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hsq : ‖hadamardProd x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [euclidean_norm_sq_eq_sum, mul_pow, euclidean_norm_sq_eq_sum x, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hadamardProd_apply, mul_pow]
    have hyi : (y i) ^ 2 ≤ ‖y‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (norm_coord_le y i) 2
    exact mul_le_mul_of_nonneg_left hyi (sq_nonneg (x i))
  simpa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg x) (norm_nonneg y))] using Real.sqrt_le_sqrt hsq

/-- Quadratic AM–GM bound `‖hadamardProd x y‖ ≤ (1 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2)`. -/
theorem norm_hadamardProd_le_half_sum_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardProd x y‖ ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 := norm_hadamardProd_le x y
  have h2 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  linarith

/-- Product rule for the time derivative of `s ↦ hadamardProd (f s) (g s)`. -/
theorem HasDerivAt.hadamardProd {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' g' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Papers.arxiv_2606_23198.hadamardProd (f s) (g s))
      (Papers.arxiv_2606_23198.hadamardProd f' (g t) +
        Papers.arxiv_2606_23198.hadamardProd (f t) g') t := by
  rw [hasDerivAt_euclidean_iff] at hf hg ⊢
  intro i
  exact ((hf i).mul (hg i)).congr_deriv (by simp)

end OrthantAndHadamard

/-! ### Entropic mirror potential on `ℝ_{≥ 0}^d` and its Fenchel conjugate -/

section OrthantEntropicPotential

/-- Entropic mirror potential `h(x) = ∑ᵢ (xᵢ log xᵢ - xᵢ)` on `nonnegOrthant d` and `⊤` outside. -/
noncomputable def orthantEntropicPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  if ∀ i, 0 ≤ x i then ((∑ i : Fin d, (x i * Real.log (x i) - x i) : ℝ) : EReal) else ⊤
/-- Definitional formula of `orthantEntropicPotential`. -/
theorem orthantEntropicPotential_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    orthantEntropicPotential d x =
      if ∀ i, 0 ≤ x i then ((∑ i : Fin d, (x i * Real.log (x i) - x i) : ℝ) : EReal) else ⊤ :=
  (rfl)
/-- Evaluation of `orthantEntropicPotential d` on `nonnegOrthant d`. -/
theorem orthantEntropicPotential_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) :
    orthantEntropicPotential d x = ((∑ i : Fin d, (x i * Real.log (x i) - x i) : ℝ) : EReal) :=
  ite_eq_left_iff.2 fun h ↦ absurd hx h
/-- Evaluation of `orthantEntropicPotential d` outside `nonnegOrthant d`. -/
theorem orthantEntropicPotential_of_notMem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ nonnegOrthant d) : orthantEntropicPotential d x = ⊤ :=
  ite_eq_right_iff.2 fun h ↦ absurd h hx

/-- The effective domain of `orthantEntropicPotential d` is `nonnegOrthant d`. -/
@[simp] theorem effDom_orthantEntropicPotential (d : ℕ) :
    effDom (orthantEntropicPotential d) = nonnegOrthant d := by
  ext x
  by_cases hx : x ∈ nonnegOrthant d
  · rw [mem_effDom_iff, orthantEntropicPotential_of_mem hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [mem_effDom_iff, orthantEntropicPotential_of_notMem hx]; simp [hx]

/-- Closedness of `effDom (orthantEntropicPotential d)`. -/
theorem isClosed_effDom_orthantEntropicPotential (d : ℕ) :
    IsClosed (effDom (orthantEntropicPotential d)) := by
  rw [effDom_orthantEntropicPotential]; exact isClosed_nonnegOrthant d

/-- `orthantEntropicPotential d` belongs to `Γ₀(EuclideanSpace ℝ (Fin d))`. -/
theorem isGammaZero_orthantEntropicPotential (d : ℕ) :
    IsGammaZero (orthantEntropicPotential d) := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin d, (x i * Real.log (x i) - x i)
  have hcont_1d : Continuous (fun r : ℝ ↦ r * Real.log r - r) :=
    Real.continuous_mul_log.sub continuous_id
  have hcont_F : Continuous F :=
    continuous_sum_univ fun i ↦ hcont_1d.comp (coordCLM i).continuous
  have hconv_1d : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r * Real.log r - r) :=
    Real.convexOn_mul_log.sub (concaveOn_id (convex_Ici 0))
  have hconv_F : ConvexOn ℝ (nonnegOrthant d) F := by
    refine ⟨convex_nonnegOrthant d, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [F, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hconv_1d.2 (hx i) (hy i) ha hb hab
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩, ?_, ?_⟩
  · by_cases hx : x ∈ nonnegOrthant d
    · rw [orthantEntropicPotential_of_mem hx]; exact EReal.coe_ne_bot _
    · rw [orthantEntropicPotential_of_notMem hx]; exact top_ne_bot
  · rw [orthantEntropicPotential_of_mem (zero_mem_nonnegOrthant d)]
    exact EReal.coe_ne_top _
  · have hrew : {p : EuclideanSpace ℝ (Fin d) × ℝ | orthantEntropicPotential d p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ nonnegOrthant d ∧ F p.1 ≤ p.2} := by
      ext ⟨x, r⟩
      by_cases hx : x ∈ nonnegOrthant d
      · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, orthantEntropicPotential_of_mem hx,
          EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, orthantEntropicPotential_of_notMem hx]
        exact ⟨fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top r), fun h ↦ absurd h.1 hx⟩
    rw [hrew]
    exact hconv_F.convex_epigraph
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
        have hmt : orthantEntropicPotential d ⁻¹' Iic ⊥ = ∅ := by
          ext x
          by_cases hx : x ∈ nonnegOrthant d
          · rw [Set.mem_preimage, Set.mem_Iic, le_bot_iff, orthantEntropicPotential_of_mem hx,
              Set.mem_empty_iff_false, iff_false]
            exact EReal.coe_ne_bot _
          · rw [Set.mem_preimage, Set.mem_Iic, le_bot_iff, orthantEntropicPotential_of_notMem hx]
            simp
        rw [hmt]; exact isClosed_empty
    | top => rw [Iic_top, preimage_univ]; exact isClosed_univ
    | coe r =>
        have hpre : orthantEntropicPotential d ⁻¹' Iic (r : EReal) =
            nonnegOrthant d ∩ F ⁻¹' Iic r := by
          ext x
          by_cases hx : x ∈ nonnegOrthant d
          · rw [Set.mem_preimage, Set.mem_Iic, orthantEntropicPotential_of_mem hx,
              EReal.coe_le_coe_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
            exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
          · rw [Set.mem_preimage, Set.mem_Iic, orthantEntropicPotential_of_notMem hx,
              Set.mem_inter_iff]
            exact ⟨fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top r), fun h ↦ absurd h.1 hx⟩
        rw [hpre]
        exact (isClosed_nonnegOrthant d).inter (isClosed_Iic.preimage hcont_F)

/-- Fenchel conjugate of `orthantEntropicPotential d`:
`fenchelConj (orthantEntropicPotential d) w = ∑ k, exp (w k)`. -/
@[simp] theorem fenchelConj_orthantEntropicPotential (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (orthantEntropicPotential d) w =
      ((∑ k : Fin d, Real.exp (w k) : ℝ) : EReal) := by
  rw [fenchelConj_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : x ∈ nonnegOrthant d
    · rw [orthantEntropicPotential_of_mem hx, euclidean_inner_eq_sum, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hxk0 : x k = 0
      · simp [hxk0, (Real.exp_pos (w k)).le]
      · have hxk_pos : 0 < x k := lt_of_le_of_ne (hx k) (Ne.symm hxk0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (w k)) hxk_pos)
        rw [Real.log_div (Real.exp_pos (w k)).ne' hxk_pos.ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hxk_pos.le
        rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hxk_pos.ne'] at hmul
        linarith
    · rw [orthantEntropicPotential_of_notMem hx]
      simp
  · let x_star : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ Real.exp (w k))
    have hx_mem : x_star ∈ nonnegOrthant d := fun k ↦ (Real.exp_pos (w k)).le
    have hval : ((⟪w, x_star⟫_ℝ : EReal) - orthantEntropicPotential d x_star) =
        ((∑ k : Fin d, Real.exp (w k) : ℝ) : EReal) := by
      rw [orthantEntropicPotential_of_mem hx_mem, euclidean_inner_eq_sum, ← EReal.coe_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change w k * Real.exp (w k) - (Real.exp (w k) * Real.log (Real.exp (w k)) - Real.exp (w k)) =
        Real.exp (w k)
      rw [Real.log_exp]
      ring
    exact hval ▸ le_iSup (fun x ↦ (⟪w, x⟫_ℝ : EReal) - orthantEntropicPotential d x) x_star

/-- The effective domain of `fenchelConj (orthantEntropicPotential d)` is `Set.univ`. -/
@[simp] theorem effDom_fenchelConj_orthantEntropicPotential (d : ℕ) :
    effDom (fenchelConj (orthantEntropicPotential d)) = Set.univ := by
  ext w; simp

/-- Dual gradient formula `∇ h^*(w) = (exp (w₁), …, exp (w_d))` for
`orthantEntropicPotential d`. -/
theorem hasGradientAt_fenchelConj_orthantEntropicPotential (d : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun v ↦ (fenchelConj (orthantEntropicPotential d) v).toReal)
      (WithLp.toLp 2 (fun k ↦ Real.exp (w k))) w := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
      (fenchelConj (orthantEntropicPotential d) v).toReal) =
      fun v ↦ ∑ k : Fin d, Real.exp (v k) := by
    ext v; simp
  rw [heq]
  exact hasGradientAt_sum_coord fun k ↦ Real.hasDerivAt_exp (w k)

/-- Singleton subdifferential formula for `fenchelConj (orthantEntropicPotential d)`:
`subdiff (fenchelConj (orthantEntropicPotential d)) w = {exp w}`. -/
theorem subdiff_fenchelConj_orthantEntropicPotential (d : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) :
    subdiff (fenchelConj (orthantEntropicPotential d)) w =
      {WithLp.toLp 2 (fun k ↦ Real.exp (w k))} := by
  have hconv : ConvexOn ℝ univ (fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, Real.exp (v k)) :=
    convexOn_univ_sum fun k ↦ convexOn_exp.comp_linearMap (coordCLM k).toLinearMap
  have hgrad : HasGradientAt (fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, Real.exp (v k))
      (WithLp.toLp 2 (fun k ↦ Real.exp (w k))) w :=
    hasGradientAt_sum_coord fun k ↦ Real.hasDerivAt_exp (w k)
  have hcoe : fenchelConj (orthantEntropicPotential d) =
      fun v : EuclideanSpace ℝ (Fin d) ↦ ((∑ k : Fin d, Real.exp (v k) : ℝ) : EReal) := by
    ext v; simp
  rw [hcoe]
  exact subdiff_coe_eq_singleton_of_hasGradientAt hconv hgrad

/-- Primal gradient formula `∇ h(x) = (log x₁, …, log x_d)` on the strictly positive orthant
`{x | ∀ i, 0 < x i}`. -/
theorem hasGradientAt_orthantEntropicPotential {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, 0 < x i) :
    HasGradientAt (fun y ↦ (orthantEntropicPotential d y).toReal)
      (WithLp.toLp 2 (fun i ↦ Real.log (x i))) x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < y i} := by
    have heq : {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < y i} =
        ⋂ i : Fin d, coordCLM i ⁻¹' Ioi (0 : ℝ) := by
      ext y; simp [coordCLM_apply]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (coordCLM i).continuous
  have hEq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (orthantEntropicPotential d y).toReal) =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin d, (y i * Real.log (y i) - y i) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [orthantEntropicPotential_of_mem (fun i ↦ (hy i).le), EReal.toReal_coe]
  have hsum : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (y i * Real.log (y i) - y i))
      (WithLp.toLp 2 (fun i ↦ Real.log (x i))) x := by
    refine hasGradientAt_sum_coord (g := fun _ r ↦ r * Real.log r - r)
      (g' := fun _ r ↦ Real.log r) fun i ↦ ?_
    convert (Real.hasDerivAt_mul_log (hx i).ne').sub (hasDerivAt_id (x i)) using 1
    · ext r; rfl
    · ring
  exact hsum.congr_of_eventuallyEq hEq

end OrthantEntropicPotential

/-! ### Support function, relative interior, and active-set sparsity on `ℝ_{≥ 0}^d` -/

section OrthantSupportAndSparsity

/-- The support function of `nonnegOrthant d` is `indicatorFun (nonposOrthant d)`. -/
@[simp] theorem supportFun_nonnegOrthant (d : ℕ) :
    supportFun (nonnegOrthant d) = indicatorFun (nonposOrthant d) := by
  ext w
  rw [supportFun_apply]
  by_cases hw : w ∈ nonposOrthant d
  · rw [indicatorFun_of_mem hw]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
    · rw [euclidean_inner_eq_sum]
      exact EReal.coe_le_coe_iff.2
        (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hw i) (hx i))
    · simpa using le_biSup (fun x ↦ (⟪w, x⟫_ℝ : EReal)) (zero_mem_nonnegOrthant d)
  · rw [indicatorFun_of_notMem hw]
    simp only [mem_nonposOrthant_iff, not_forall, not_le] at hw
    obtain ⟨i₀, hi₀⟩ := hw
    by_contra hne
    set S : EReal := ⨆ x ∈ nonnegOrthant d, (⟪w, x⟫_ℝ : EReal)
    have h0 : (0 : EReal) ≤ S := by
      simpa [S] using le_biSup (fun x ↦ (⟪w, x⟫_ℝ : EReal)) (zero_mem_nonnegOrthant d)
    have hS_eq : S = (S.toReal : EReal) :=
      (EReal.coe_toReal hne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)).symm
    let t : ℝ := max 0 ((S.toReal + 1) / w i₀)
    have ht_nn : 0 ≤ t := le_max_left _ _
    let x_t : EuclideanSpace ℝ (Fin d) := t • stdBasisVec i₀
    have hxt_mem : x_t ∈ nonnegOrthant d := by
      intro j
      simp only [x_t, PiLp.smul_apply, stdBasisVec_apply, smul_eq_mul]
      split_ifs <;> positivity
    have hle : (⟪w, x_t⟫_ℝ : EReal) ≤ S :=
      le_biSup (fun x ↦ (⟪w, x⟫_ℝ : EReal)) hxt_mem
    have hinner : ⟪w, x_t⟫_ℝ = w i₀ * t := by
      rw [euclidean_inner_eq_sum, Finset.sum_eq_single i₀]
      · simp [x_t, stdBasisVec_apply, mul_comm]
      · intro j _ hji; simp [x_t, stdBasisVec_apply, hji]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hS_eq, hinner, EReal.coe_le_coe_iff] at hle
    have hmul : w i₀ * ((S.toReal + 1) / w i₀) ≤ w i₀ * t :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hi₀.le
    rw [mul_div_cancel₀ _ hi₀.ne'] at hmul
    linarith

/-- Effective domain of `supportFun (nonnegOrthant d)`: `nonposOrthant d`. -/
theorem effDom_supportFun_nonnegOrthant (d : ℕ) :
    effDom (supportFun (nonnegOrthant d)) = nonposOrthant d := by
  rw [supportFun_nonnegOrthant, effDom_indicatorFun]

/-- The affine span of `nonposOrthant d` is the whole space `⊤`. -/
@[simp] theorem affineSpan_nonposOrthant (d : ℕ) :
    affineSpan ℝ (nonposOrthant d) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ (nonposOrthant d) :=
    subset_affineSpan ℝ _ (zero_mem_nonposOrthant d)
  have hbasis : ∀ i : Fin d, stdBasisVec i ∈ (affineSpan ℝ (nonposOrthant d)).direction := by
    intro i
    have hneg_mem : -stdBasisVec i ∈ nonposOrthant d := by
      intro j
      simp only [PiLp.neg_apply, stdBasisVec_apply]
      split_ifs <;> linarith
    have hvsub : (0 : EuclideanSpace ℝ (Fin d)) -ᵥ (-stdBasisVec i) = stdBasisVec i := by simp
    rw [← hvsub]
    exact AffineSubspace.vsub_mem_direction h0 (subset_affineSpan ℝ _ hneg_mem)
  have hv_dir : v ∈ (affineSpan ℝ (nonposOrthant d)).direction := by
    rw [← sum_smul_stdBasisVec v]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (hbasis i)
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv_dir h0

/-- The relative interior of `nonposOrthant d` is `negOrthant d`. -/
@[simp] theorem intrinsicInterior_nonposOrthant (d : ℕ) :
    intrinsicInterior ℝ (nonposOrthant d) = negOrthant d := by
  rw [intrinsicInterior_eq_interior_of_affineSpan_eq_top (affineSpan_nonposOrthant d)]
  refine le_antisymm ?_ ((isOpen_negOrthant d).interior_eq ▸
    interior_mono (negOrthant_subset_nonposOrthant d))
  intro w hw i
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
  let v : EuclideanSpace ℝ (Fin d) := w + (r / 2) • stdBasisVec i
  have hv_ball : v ∈ Metric.ball w r := by
    rw [Metric.mem_ball, dist_eq_norm, show v - w = (r / 2) • stdBasisVec i by simp [v],
      norm_smul, Real.norm_of_nonneg (by positivity), norm_stdBasisVec, mul_one]
    linarith
  have hvi : v i ≤ 0 := hball hv_ball i
  have hvi_eq : v i = w i + r / 2 := by simp [v, stdBasisVec_apply]
  linarith

/-- Active coordinate set `I(w) = {i | w i = 0}` of a dual vector `w : EuclideanSpace ℝ (Fin d)`. -/
def orthantActiveSet {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Set (Fin d) := {i : Fin d | w i = 0}
/-- Definitional set-comprehension of `orthantActiveSet`. -/
theorem orthantActiveSet_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    orthantActiveSet w = {i : Fin d | w i = 0} := (rfl)
/-- Pointwise membership characterization of `orthantActiveSet`. -/
@[simp, grind =] theorem mem_orthantActiveSet_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} : i ∈ orthantActiveSet w ↔ w i = 0 := (Iff.rfl)

/-- Complementarity characterization of `subdiff (indicatorFun (nonposOrthant d)) w` for
`w ∈ nonposOrthant d`: `{x ∈ nonnegOrthant d | ⟪x, w⟫_ℝ = 0}`. -/
theorem subdiff_indicatorFun_nonposOrthant_of_mem {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ nonposOrthant d) :
    subdiff (indicatorFun (nonposOrthant d)) w =
      {x ∈ nonnegOrthant d | ⟪x, w⟫_ℝ = 0} := by
  ext x
  rw [mem_subdiff_iff, indicatorFun_of_mem hw, Set.mem_sep_iff]
  constructor
  · rintro ⟨-, -, h⟩
    have hx_nn : x ∈ nonnegOrthant d := by
      intro i
      have hv_mem : w - stdBasisVec i ∈ nonposOrthant d := by
        intro j
        simp only [PiLp.sub_apply, stdBasisVec_apply]
        split_ifs <;> linarith [hw j]
      have hi := h (w - stdBasisVec i)
      rw [zero_add, indicatorFun_of_mem hv_mem, show w - stdBasisVec i - w = -stdBasisVec i by abel,
        inner_neg_right, EReal.coe_neg] at hi
      have hreal : -⟪x, stdBasisVec i⟫_ℝ ≤ 0 := by exact_mod_cast hi
      have heval : ⟪x, stdBasisVec i⟫_ℝ = x i := by
        rw [euclidean_inner_eq_sum, Finset.sum_eq_single i]
        · simp [stdBasisVec_apply]
        · intro j _ hji; simp [stdBasisVec_apply, hji]
        · intro hi0; exact absurd (Finset.mem_univ i) hi0
      linarith
    have h0 := h 0
    rw [zero_add, indicatorFun_of_mem (zero_mem_nonposOrthant d), zero_sub, inner_neg_right,
      EReal.coe_neg] at h0
    have hge0 : 0 ≤ ⟪x, w⟫_ℝ := by
      have : -⟪x, w⟫_ℝ ≤ 0 := by exact_mod_cast h0
      linarith
    have hle0 : ⟪x, w⟫_ℝ ≤ 0 := by
      rw [euclidean_inner_eq_sum]
      exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hx_nn i) (hw i)
    exact ⟨hx_nn, le_antisymm hle0 hge0⟩
  · rintro ⟨hx_nn, hxw0⟩
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ ?_⟩
    rw [zero_add]
    by_cases hy : y ∈ nonposOrthant d
    · rw [indicatorFun_of_mem hy, inner_sub_right, hxw0, sub_zero, euclidean_inner_eq_sum]
      exact EReal.coe_le_coe_iff.2
        (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hx_nn i) (hy i))
    · rw [indicatorFun_of_notMem hy]
      exact le_top

/-- Outside `nonposOrthant d`, `subdiff (indicatorFun (nonposOrthant d)) w` is empty. -/
theorem subdiff_indicatorFun_nonposOrthant_of_notMem {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∉ nonposOrthant d) :
    subdiff (indicatorFun (nonposOrthant d)) w = ∅ := by
  ext x
  simp [mem_subdiff_iff, indicatorFun_of_notMem hw]

/-- On `nonnegOrthant d` and `nonposOrthant d`, orthogonality `⟪x, w⟫_ℝ = 0` is equivalent to
support inclusion `Function.support (fun i ↦ x i) ⊆ orthantActiveSet w`. -/
theorem inner_eq_zero_iff_support_subset_orthantActiveSet {d : ℕ}
    {x w : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonnegOrthant d) (hw : w ∈ nonposOrthant d) :
    ⟪x, w⟫_ℝ = 0 ↔ Function.support (fun i ↦ x i) ⊆ orthantActiveSet w := by
  rw [euclidean_inner_eq_sum]
  have hneg : -(∑ i : Fin d, x i * w i) = ∑ i : Fin d, x i * (-w i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_neg (x i) (w i)).symm
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ x i * (-w i) :=
    fun i _ ↦ mul_nonneg (hx i) (neg_nonneg.2 (hw i))
  constructor
  · intro hsum i hi
    have h0 : ∑ j : Fin d, x j * (-w j) = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 hterm with hxi | hwi
    · exact absurd hxi hi
    · exact neg_eq_zero.1 hwi
  · intro hsupp
    have h0 : ∑ j : Fin d, x j * (-w j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hxj : x j = 0
      · simp [hxj]
      · have hwj : w j = 0 := hsupp hxj
        simp [hwj]
    linarith

/-- Active-set sparsity characterization of `subdiff (indicatorFun (nonposOrthant d)) w` for
`w ∈ nonposOrthant d`:
`{x ∈ nonnegOrthant d | Function.support (fun i ↦ x i) ⊆ orthantActiveSet w}`. -/
theorem subdiff_indicatorFun_nonposOrthant_eq_activeSet {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ nonposOrthant d) :
    subdiff (indicatorFun (nonposOrthant d)) w =
      {x ∈ nonnegOrthant d | Function.support (fun i ↦ x i) ⊆ orthantActiveSet w} := by
  rw [subdiff_indicatorFun_nonposOrthant_of_mem hw]
  ext x
  exact and_congr_right fun hx ↦ inner_eq_zero_iff_support_subset_orthantActiveSet hx hw

/-- Subdifferential domain of `indicatorFun (nonposOrthant d)` is `nonposOrthant d`. -/
@[simp] theorem subdiffDom_indicatorFun_nonposOrthant (d : ℕ) :
    subdiffDom (indicatorFun (nonposOrthant d)) = nonposOrthant d := by
  ext w
  by_cases hw : w ∈ nonposOrthant d
  · rw [mem_subdiffDom_iff, subdiff_indicatorFun_nonposOrthant_of_mem hw]
    exact ⟨fun _ ↦ hw, fun _ ↦ ⟨0, zero_mem_nonnegOrthant d, by simp⟩⟩
  · rw [mem_subdiffDom_iff, subdiff_indicatorFun_nonposOrthant_of_notMem hw]
    simp [hw]

/-- Subdifferential domain of `supportFun (nonnegOrthant d)` is `nonposOrthant d`. -/
theorem subdiffDom_supportFun_nonnegOrthant (d : ℕ) :
    subdiffDom (supportFun (nonnegOrthant d)) = nonposOrthant d := by
  rw [supportFun_nonnegOrthant, subdiffDom_indicatorFun_nonposOrthant]

end OrthantSupportAndSparsity

/-! ### Smooth entropic mirror flows and Section 4.1.1 limiting dynamics on `ℝ_{≥ 0}^d` -/

section OrthantLimitingDynamics

/-- Canonical smooth dual mirror-flow trajectory on `EuclideanSpace ℝ (Fin d)` for the entropic
potential `orthantEntropicPotential d` and loss `(M, q)` initialized at `w₀` (extended by its
initial tangent for `t < 0` so that two-sided differentiability holds at `t = 0`). -/
noncomputable def orthantEntropicDual {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q w₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ t then mirrorFlowTrajectory (orthantEntropicPotential d) M.toEuclideanLin q w₀ t
  else w₀ - t • gradQuadLoss M.toEuclideanLin q (WithLp.toLp 2 (fun i ↦ Real.exp (w₀ i)))

/-- Definitional formula of `orthantEntropicDual`. -/
theorem orthantEntropicDual_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q w₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    orthantEntropicDual M q w₀ t =
      if 0 ≤ t then mirrorFlowTrajectory (orthantEntropicPotential d) M.toEuclideanLin q w₀ t
      else w₀ - t • gradQuadLoss M.toEuclideanLin q
        (WithLp.toLp 2 (fun i ↦ Real.exp (w₀ i))) := (rfl)

/-- Canonical strictly positive primal trajectory `x(t) = exp(w(t))` associated with
`orthantEntropicDual M q w₀`. -/
noncomputable def orthantEntropicPrimal {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q w₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Real.exp (orthantEntropicDual M q w₀ t i))
/-- Definitional formula of `orthantEntropicPrimal`. -/
theorem orthantEntropicPrimal_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q w₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    orthantEntropicPrimal M q w₀ t =
      WithLp.toLp 2 (fun i ↦ Real.exp (orthantEntropicDual M q w₀ t i)) := (rfl)
/-- Initial value `orthantEntropicDual M q w₀ 0 = w₀`. -/
@[simp] theorem orthantEntropicDual_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q w₀ : EuclideanSpace ℝ (Fin d)) :
    orthantEntropicDual M q w₀ 0 = w₀ := by simp [orthantEntropicDual_def]
/-- Initial value `orthantEntropicPrimal M q w₀ 0 = exp w₀`. -/
@[simp] theorem orthantEntropicPrimal_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q w₀ : EuclideanSpace ℝ (Fin d)) :
    orthantEntropicPrimal M q w₀ 0 = WithLp.toLp 2 (fun i ↦ Real.exp (w₀ i)) := by
  simp [orthantEntropicPrimal_def]

/-- For positive semidefinite `M`, `q ∈ range M`, and `w₀ : EuclideanSpace ℝ (Fin d)`,
`(orthantEntropicDual M q w₀, orthantEntropicPrimal M q w₀)` is Lipschitz on `[0, ∞)` and solves
both `IsSmoothMirrorFlowWithPrimal` and `IsMirrorFlowWithPrimal` for
`orthantEntropicPotential d`. -/
theorem isSmoothMirrorFlowWithPrimal_orthantEntropic {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) (w₀ : EuclideanSpace ℝ (Fin d)) :
    (∃ K : ℝ≥0, LipschitzOnWith K (orthantEntropicDual M q w₀) (Ici 0)) ∧
      orthantEntropicDual M q w₀ 0 = w₀ ∧
      IsSmoothMirrorFlowWithPrimal (orthantEntropicPotential d) M.toEuclideanLin q
        (orthantEntropicDual M q w₀) (orthantEntropicPrimal M q w₀) ∧
      IsMirrorFlowWithPrimal (orthantEntropicPotential d) M.toEuclideanLin q
        (orthantEntropicDual M q w₀) (orthantEntropicPrimal M q w₀) := by
  have hh := isGammaZero_orthantEntropicPotential d
  have hL := isSymmPSD_toEuclideanLin hM
  have hinit := mem_mirrorFlow_init_of_effDom_eq_univ hh
    (effDom_fenchelConj_orthantEntropicPotential d) M.toEuclideanLin w₀
  set w_traj := mirrorFlowTrajectory (orthantEntropicPotential d) M.toEuclideanLin q w₀
  obtain ⟨K_traj, hLip_traj⟩ : ∃ K : ℝ≥0, LipschitzWith K w_traj :=
    ⟨_, lipschitzWith_mirrorFlowTrajectory hh hL q hinit⟩
  have hw0_traj : w_traj 0 = w₀ :=
    mirrorFlowTrajectory_zero (orthantEntropicPotential d) M.toEuclideanLin q w₀
  have hw_eq_Ici : EqOn w_traj (orthantEntropicDual M q w₀) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    simp [orthantEntropicDual_def, ht, w_traj]
  have hLip_on : LipschitzOnWith K_traj (orthantEntropicDual M q w₀) (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [← hw_eq_Ici hs, ← hw_eq_Ici ht]
      exact hLip_traj.dist_le_mul s t
  obtain ⟨x_raw, hx_raw⟩ :=
    (isMirrorFlow_def _ _ _ _).1 (isMirrorFlow_mirrorFlowTrajectory hh hL hq hinit)
  let x_traj : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ WithLp.toLp 2 (fun i ↦ Real.exp (w_traj s i))
  let rhs : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ -gradQuadLoss M.toEuclideanLin q (x_traj s)
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      DifferentiableAt ℝ w_traj t ∧ deriv w_traj t = rhs t := by
    rw [isMirrorFlowWithPrimal_def] at hx_raw
    filter_upwards [hx_raw] with t ⟨hdw, hderiv, hsub⟩
    have hx_conj : x_raw t ∈ subdiff (fenchelConj (orthantEntropicPotential d)) (w_traj t) :=
      hh.mem_subdiff_iff_mem_subdiff_fenchelConj.1 hsub
    rw [subdiff_fenchelConj_orthantEntropicPotential, Set.mem_singleton_iff] at hx_conj
    exact ⟨hdw, by rw [hderiv, hx_conj]⟩
  have hcont_x : Continuous x_traj := by
    have hsum : x_traj = fun s ↦ ∑ i : Fin d, Real.exp (w_traj s i) • stdBasisVec i :=
      funext fun s ↦ (sum_smul_stdBasisVec (x_traj s)).symm
    rw [hsum]
    exact continuous_sum_univ fun i ↦
      (Real.continuous_exp.comp ((coordCLM i).continuous.comp hLip_traj.continuous)).smul
        continuous_const
  have hcont_rhs : Continuous rhs := by
    have hrhs_eq : rhs = fun s ↦ -(M.toEuclideanLin.toContinuousLinearMap (x_traj s) - q) := by
      ext s; simp [rhs]
    rw [hrhs_eq]
    exact ((M.toEuclideanLin.toContinuousLinearMap.continuous.comp hcont_x).sub
      continuous_const).neg
  have hftc : ∀ t ≥ (0 : ℝ), w_traj t = w₀ + ∫ s in (0 : ℝ)..t, rhs s := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hw0_traj]
    ext i
    have hgi_lip : LipschitzOnWith K_traj (fun s : ℝ ↦ (w_traj s i : ℝ)) (uIcc 0 t) :=
      LipschitzOnWith.of_dist_le_mul fun s _ r _ ↦ by
        rw [Real.dist_eq, show (w_traj s i : ℝ) - w_traj r i = (w_traj s - w_traj r) i from rfl]
        exact (norm_coord_le (w_traj s - w_traj r) i).trans
          (by simpa [dist_eq_norm] using hLip_traj.dist_le_mul s r)
    have hae_i : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
        deriv (fun r : ℝ ↦ (w_traj r i : ℝ)) s = rhs s i := by
      rw [uIoc_of_le ht_pos.le, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hae_eq] with s ⟨hds, hderiv_s⟩
      have hd_i : HasDerivAt (fun r : ℝ ↦ (w_traj r i : ℝ)) (deriv w_traj s i) s :=
        (coordCLM i).hasFDerivAt.comp_hasDerivAt s hds.hasDerivAt
      rw [hd_i.deriv, hderiv_s]
    have hint_i := hgi_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hae_i, hw0_traj] at hint_i
    have hcomm := (coordCLM i).intervalIntegral_comp_comm
      (μ := volume) (hcont_rhs.intervalIntegrable 0 t)
    simp only [coordCLM_apply] at hcomm
    simp only [PiLp.add_apply]
    linarith
  have hsmooth : IsSmoothMirrorFlowWithPrimal (orthantEntropicPotential d) M.toEuclideanLin q
      (orthantEntropicDual M q w₀) (orthantEntropicPrimal M q w₀) := by
    rw [isSmoothMirrorFlowWithPrimal_def]
    intro t ht
    have hprim : HasDerivAt (fun r : ℝ ↦ w₀ + ∫ s in (0 : ℝ)..r, rhs s) (rhs t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hcont_rhs.intervalIntegrable 0 t)
        (hcont_rhs.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_rhs.continuousAt).const_add w₀
    have hdw : HasDerivAt (orthantEntropicDual M q w₀) (rhs t) t := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · have h_r : HasDerivWithinAt (orthantEntropicDual M q w₀) (rhs 0) (Ici 0) 0 :=
          hprim.hasDerivWithinAt.congr
            (fun r (hr : 0 ≤ r) ↦ (hw_eq_Ici hr).symm.trans (hftc r hr))
            (by simp [orthantEntropicDual_zero])
        have hrhs0 : rhs 0 = -gradQuadLoss M.toEuclideanLin q
            (WithLp.toLp 2 (fun i ↦ Real.exp (w₀ i))) := by
          simp [rhs, x_traj, hw0_traj]
        have hlin : HasDerivAt (fun r : ℝ ↦ w₀ + r • rhs 0) (rhs 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rhs 0)).const_add w₀
        have h_l : HasDerivWithinAt (orthantEntropicDual M q w₀) (rhs 0) (Iic 0) 0 := by
          refine hlin.hasDerivWithinAt.congr (fun r (hr : r ≤ 0) ↦ ?_)
            (by simp [orthantEntropicDual_zero])
          rcases hr.eq_or_lt with rfl | hr_neg
          · simp [orthantEntropicDual_zero]
          · simp [orthantEntropicDual_def, not_le.2 hr_neg, hrhs0, sub_eq_add_neg]
        have huniv : HasDerivWithinAt (orthantEntropicDual M q w₀) (rhs 0) univ 0 := by
          rw [← Iic_union_Ici (a := (0 : ℝ))]
          exact h_l.union h_r
        exact hasDerivWithinAt_univ.1 huniv
      · refine hprim.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with r (hr : 0 < r)
        exact (hw_eq_Ici hr.le).symm.trans (hftc r hr.le)
    have hprimal_t : orthantEntropicPrimal M q w₀ t = x_traj t := by
      simp [orthantEntropicPrimal_def, x_traj, hw_eq_Ici ht]
    have hx_pos : ∀ i : Fin d, 0 < orthantEntropicPrimal M q w₀ t i :=
      fun i ↦ Real.exp_pos _
    have hlog_eq : WithLp.toLp 2 (fun i ↦ Real.log (orthantEntropicPrimal M q w₀ t i)) =
        orthantEntropicDual M q w₀ t := by
      ext i; simp [orthantEntropicPrimal_def]
    refine ⟨hdw.differentiableAt, ?_, ?_,
      hlog_eq ▸ hasGradientAt_orthantEntropicPotential hx_pos⟩
    · rw [hdw.deriv, hprimal_t]
    · rw [effDom_orthantEntropicPotential]
      exact fun i ↦ (hx_pos i).le
  exact ⟨⟨_, hLip_on⟩, orthantEntropicDual_zero M q w₀, hsmooth,
    hsmooth.isMirrorFlowWithPrimal hh.convex_epigraph hh.ne_bot⟩

/-- Norm of the uniform initialization `w₀^ε = (log ε) • onesVec d` for `0 < ε < 1`:
`‖(log ε) • onesVec d‖ = √d * log (1 / ε)`. -/
theorem norm_log_smul_onesVec (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖(Real.log ε) • onesVec d‖ = Real.sqrt d * Real.log (1 / ε) := by
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
  rw [norm_smul, norm_onesVec, Real.norm_eq_abs, abs_of_neg hlog_neg, one_div, Real.log_inv,
    mul_comm]

/-- Divergence `‖(log ε) • onesVec d‖ → +∞` as `ε → 0⁺` when `0 < d`. -/
theorem tendsto_norm_log_smul_onesVec {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ ‖(Real.log ε) • onesVec d‖) (𝓝[>] (0 : ℝ)) atTop := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have heq : (fun ε : ℝ ↦ ‖(Real.log ε) • onesVec d‖) =
      fun ε : ℝ ↦ |Real.log ε| * Real.sqrt d := by
    ext ε; rw [norm_smul, norm_onesVec, Real.norm_eq_abs]
  rw [heq]
  exact (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const hsqrt_pos

/-- Normalized initialization limit `‖w₀^ε‖⁻¹ • w₀^ε → -(1 / √d) • onesVec d` as `ε → 0⁺`
when `0 < d`. -/
theorem tendsto_normalized_log_smul_onesVec {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ ‖(Real.log ε) • onesVec d‖⁻¹ • ((Real.log ε) • onesVec d))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / Real.sqrt d) • onesVec d)) := by
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)).ne'
  have hev : (fun ε : ℝ ↦ ‖(Real.log ε) • onesVec d‖⁻¹ • ((Real.log ε) • onesVec d)) =ᶠ[
      𝓝[>] (0 : ℝ)] fun _ ↦ -(1 / Real.sqrt d) • onesVec d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
    ext i
    simp only [norm_smul, norm_onesVec, Real.norm_eq_abs, abs_of_neg hlog_neg, PiLp.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    field_simp [hlog_neg.ne, hsqrt_ne]
  exact tendsto_const_nhds.congr' hev.symm

/-- **Limiting mirror-flow dynamics on the non-negative orthant `ℝ_{≥ 0}^d` from `x₀^ε = ε 1`.**
For `0 < d`, positive semidefinite `M`, `q ∈ range M`, and any entropic mirror-flow family
`(w_fam ε, x_fam ε)` initialized at `w₀^ε = (log ε) • onesVec d`, the limiting dual trajectory
`w̄` initialized at `-(1 / √d) • onesVec d` exists uniquely, satisfies `w̄(s) ∈ nonposOrthant d`
almost everywhere, and governs uniform dual convergence, weighted `L²(s ds)` gradient convergence,
weighted `L¹(s ds)` loss convergence to the active-set constrained minimum over
`{y ∈ nonnegOrthant d | support y ⊆ orthantActiveSet (w̄ s)}`, and almost-everywhere optimality of
essential pointwise primal accumulation points. -/
theorem limiting_mirrorFlow_orthant {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ)
    {w_fam x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = (Real.log ε) • onesVec d ∧
        IsMirrorFlowWithPrimal (orthantEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε)) :
    let w₀_fam : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ (Real.log ε) • onesVec d
    let wBar₀ : EuclideanSpace ℝ (Fin d) := -(1 / Real.sqrt d) • onesVec d
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar' →
          wBar' 0 = wBar₀ → EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖w₀_fam ε‖) w_fam) wBar
          (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M.toEuclideanLin q
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M.toEuclideanLin q c
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          wBar s ∈ nonposOrthant d ∧
          xBar s ∈ argminSet
            {y ∈ nonnegOrthant d | Function.support (fun i ↦ y i) ⊆ orthantActiveSet (wBar s)}
            (quadLoss M.toEuclideanLin q c) ∧
          quadLoss M.toEuclideanLin q c (xBar s) = sInf (quadLoss M.toEuclideanLin q c ''
            {y ∈ nonnegOrthant d |
              Function.support (fun i ↦ y i) ⊆ orthantActiveSet (wBar s)})) ∧
        (∀ {yBar : ℝ → EuclideanSpace ℝ (Fin d)} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam (ε_seq k) s)
              atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet
              {y ∈ nonnegOrthant d | Function.support (fun i ↦ y i) ⊆ orthantActiveSet (wBar s)}
              (quadLoss M.toEuclideanLin q c)) := by
  intro w₀_fam wBar₀
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hwBar₀_neg : wBar₀ ∈ negOrthant d := by
    rw [show wBar₀ = (-(1 / Real.sqrt d)) • onesVec d by simp [wBar₀, neg_smul]]
    exact smul_onesVec_mem_negOrthant (neg_lt_zero.2 (one_div_pos.2 hsqrt_pos))
  have hwBar₀_ri : wBar₀ ∈
      intrinsicInterior ℝ (effDom (supportFun (effDom (orthantEntropicPotential d)))) := by
    simpa using hwBar₀_neg
  have hwBar₀_init : wBar₀ ∈
      subdiffDom (supportFun (effDom (orthantEntropicPotential d))) ∩
        (intrinsicInterior ℝ (effDom (supportFun (effDom (orthantEntropicPotential d)))) +
          (LinearMap.range M.toEuclideanLin : Set _)) := by
    have hgamma_ind : IsGammaZero (indicatorFun (effDom (orthantEntropicPotential d))) := by
      rw [effDom_orthantEntropicPotential]
      exact isGammaZero_indicatorFun (nonnegOrthant_nonempty d) (convex_nonnegOrthant d)
        (isClosed_nonnegOrthant d)
    simpa only [fenchelConj_indicatorFun] using
      mem_mirrorFlow_init_of_mem_intrinsicInterior hgamma_ind M.toEuclideanLin
        (by simpa only [fenchelConj_indicatorFun] using hwBar₀_ri)
  have haff_top :
      affineSpan ℝ (effDom (supportFun (effDom (orthantEntropicPotential d)))) = ⊤ := by
    simp
  have hmain := limiting_mirrorFlow_euclidean (isGammaZero_orthantEntropicPotential d)
    (isClosed_effDom_orthantEntropicPotential d) (effDom_fenchelConj_orthantEntropicPotential d)
    hM hq c (tendsto_norm_log_smul_onesVec hd) hflow_fam (tendsto_normalized_log_smul_onesVec hd)
    hwBar₀_init (eventually_sub_mem_affineSpan_of_eq_top haff_top _ _ _)
  refine ⟨by simpa only [effDom_orthantEntropicPotential] using hmain.1, ?_⟩
  intro wBar xBar K_bar hLip_bar hwBar0 hxBar S hS
  have hxBar' : IsMirrorFlowWithPrimal (indicatorFun (effDom (orthantEntropicPotential d)))
      M.toEuclideanLin q wBar xBar := by
    simpa only [effDom_orthantEntropicPotential] using hxBar
  obtain ⟨hunif, -, -, hgrad_lp, -, -, -, hloss_lp, -, hae_min, hacc⟩ :=
    hmain.2 hLip_bar hwBar0 hxBar' hS
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), wBar s ∈ nonposOrthant d := by
    filter_upwards [hae_min] with s ⟨_, hne, _, _⟩
    have hmem : wBar s ∈ subdiffDom (supportFun (nonnegOrthant d)) := by
      simpa only [effDom_orthantEntropicPotential, mem_subdiffDom_iff] using hne
    simpa using hmem
  refine ⟨hunif, hgrad_lp, hloss_lp, ?_, ?_⟩
  · filter_upwards [hae_nonpos, hae_min] with s hws ⟨hx_arg, _, _, hsinf⟩
    have hsub_eq : subdiff (supportFun (effDom (orthantEntropicPotential d))) (wBar s) =
        {y ∈ nonnegOrthant d | Function.support (fun i ↦ y i) ⊆ orthantActiveSet (wBar s)} := by
      rw [effDom_orthantEntropicPotential, supportFun_nonnegOrthant,
        subdiff_indicatorFun_nonposOrthant_eq_activeSet hws]
    rw [hsub_eq] at hx_arg hsinf
    exact ⟨hws, hx_arg, hsinf⟩
  · intro yBar ε_seq hε_seq hpt_y
    filter_upwards [hae_nonpos, hacc hε_seq hpt_y] with s hws hy_arg
    have hsub_eq : subdiff (supportFun (effDom (orthantEntropicPotential d))) (wBar s) =
        {y ∈ nonnegOrthant d | Function.support (fun i ↦ y i) ⊆ orthantActiveSet (wBar s)} := by
      rw [effDom_orthantEntropicPotential, supportFun_nonnegOrthant,
        subdiff_indicatorFun_nonposOrthant_eq_activeSet hws]
    rwa [hsub_eq] at hy_arg

/-- Concrete instantiation of `limiting_mirrorFlow_orthant` on the canonical smooth entropic
mirror-flow trajectories `(orthantEntropicDual M q ((log ε) • 1),
orthantEntropicPrimal M q ((log ε) • 1))`, which start at `x₀^ε = ε • onesVec d` for `ε > 0`. -/
theorem limiting_mirrorFlow_orthant_canonical {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ) :
    let w₀_fam : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ (Real.log ε) • onesVec d
    let w_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ orthantEntropicDual M q (w₀_fam ε)
    let x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ orthantEntropicPrimal M q (w₀_fam ε)
    let wBar₀ : EuclideanSpace ℝ (Fin d) := -(1 / Real.sqrt d) • onesVec d
    (∀ {ε : ℝ}, 0 < ε → x_fam ε 0 = ε • onesVec d) ∧
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar' →
          wBar' 0 = wBar₀ → EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (nonnegOrthant d)) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖w₀_fam ε‖) w_fam) wBar
          (𝓝[>] (0 : ℝ)) (Icc 0 S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M.toEuclideanLin q
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M.toEuclideanLin q c
                (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro w₀_fam w_fam x_fam wBar₀
  have hx0 : ∀ {ε : ℝ}, 0 < ε → x_fam ε 0 = ε • onesVec d := fun {ε} hε ↦ by
    ext i
    simp [x_fam, w₀_fam, Real.exp_log hε]
  have hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧
        w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal (orthantEntropicPotential d) M.toEuclideanLin q
          (w_fam ε) (x_fam ε) := by
    refine Eventually.of_forall fun ε ↦ ?_
    have hsm := isSmoothMirrorFlowWithPrimal_orthantEntropic hM hq (w₀_fam ε)
    exact ⟨hsm.1, hsm.2.1, hsm.2.2.2⟩
  have hlim := limiting_mirrorFlow_orthant hd hM hq c hflow_fam
  refine ⟨hx0, hlim.1, fun {wBar xBar K_bar} hLip hw0 hxBar {S} hS ↦ ?_⟩
  obtain ⟨h1, h2, h3, _, _⟩ := hlim.2 hLip hw0 hxBar hS
  exact ⟨h1, h2, h3⟩

end OrthantLimitingDynamics

/-! ### Positively weighted `ℓ₁` mirror potential and subdifferential calculus -/

section WeightedL1Potential

/-- Weighted `ℓ₁` mirror potential `h(x) = ∑ᵢ λᵢ |xᵢ|` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weightedL1Potential {d : ℕ} (lam : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EReal := ((∑ i : Fin d, lam i * |x i| : ℝ) : EReal)
/-- Definitional formula of `weightedL1Potential`. -/
theorem weightedL1Potential_def {d : ℕ} (lam x : EuclideanSpace ℝ (Fin d)) :
    weightedL1Potential lam x = ((∑ i : Fin d, lam i * |x i| : ℝ) : EReal) := (rfl)
/-- Pointwise evaluation of `weightedL1Potential`. -/
@[simp, grind =] theorem weightedL1Potential_apply {d : ℕ} (lam x : EuclideanSpace ℝ (Fin d)) :
    weightedL1Potential lam x = ((∑ i : Fin d, lam i * |x i| : ℝ) : EReal) := (rfl)
/-- The effective domain of `weightedL1Potential lam` is `Set.univ`. -/
@[simp] theorem effDom_weightedL1Potential {d : ℕ} (lam : EuclideanSpace ℝ (Fin d)) :
    effDom (weightedL1Potential lam) = Set.univ := by ext x; simp

/-- For `∀ i, 0 < lam i`, `weightedL1Potential lam` belongs to `Γ₀(EuclideanSpace ℝ (Fin d))`. -/
theorem isGammaZero_weightedL1Potential {d : ℕ} {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : ∀ i, 0 < lam i) :
    IsGammaZero (weightedL1Potential lam) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin d, lam i * |x i|
  have hg_cont : Continuous g :=
    continuous_sum_univ fun i ↦
      continuous_const.mul (continuous_abs.comp (coordCLM i).continuous)
  have hg_conv : ConvexOn ℝ univ g := by
    refine convexOn_univ_sum fun i ↦ ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc lam i * |a * x i + b * y i|
        ≤ lam i * (|a * x i| + |b * y i|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (hlam i).le
      _ = a * (lam i * |x i|) + b * (lam i * |y i|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _,
    ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous⟩
  have hepi : {p : EuclideanSpace ℝ (Fin d) × ℝ | weightedL1Potential lam p.1 ≤ p.2} =
      {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ univ ∧ g p.1 ≤ p.2} := by
    ext ⟨x, r⟩
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, weightedL1Potential_apply, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  rw [hepi]
  exact hg_conv.convex_epigraph

/-- Primal subdifferential of `weightedL1Potential lam`:
`w ∈ ∂h(x)` iff `|w i| ≤ lam i`, `w i = lam i` when `x i > 0`, and `w i = -lam i` when `x i < 0`. -/
theorem subdiff_weightedL1Potential {d : ℕ} (lam x : EuclideanSpace ℝ (Fin d)) :
    subdiff (weightedL1Potential lam) x =
      {w : EuclideanSpace ℝ (Fin d) |
        ∀ i, |w i| ≤ lam i ∧ (0 < x i → w i = lam i) ∧ (x i < 0 → w i = -lam i)} := by
  ext w
  rw [mem_subdiff_iff]
  simp only [weightedL1Potential_apply, ne_eq, EReal.coe_ne_bot, not_false_eq_true,
    EReal.coe_ne_top, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff, euclidean_inner_eq_sum,
    PiLp.sub_apply, Set.mem_ofPred_eq]
  constructor
  · intro h i
    have h1d : ∀ t : ℝ, lam i * |x i| + w i * (t - x i) ≤ lam i * |t| := by
      intro t
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp i t)
      have hy := h y
      have hdiff_sum : ∑ j : Fin d, w j * (y j - x j) = w i * (t - x i) := by
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hji; simp [y, Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_sum : ∑ j : Fin d, lam j * |y j| - ∑ j : Fin d, lam j * |x j| =
          lam i * |t| - lam i * |x i| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hji; simp [y, Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    have ht0 := h1d 0
    simp only [zero_sub, mul_neg, abs_zero, mul_zero] at ht0
    have ht2 := h1d (2 * x i)
    have h2abs : |2 * x i| = 2 * |x i| := by rw [abs_mul, abs_of_pos two_pos]
    rw [h2abs, show 2 * x i - x i = x i by ring] at ht2
    have hwx_eq : w i * x i = lam i * |x i| := by linarith
    have hwt : ∀ t : ℝ, w i * t ≤ lam i * |t| := by
      intro t
      have ht := h1d t
      linarith
    have hw_le : w i ≤ lam i := by simpa using hwt 1
    have hw_ge : -lam i ≤ w i := by
      have hm := hwt (-1)
      simp at hm
      linarith
    refine ⟨abs_le.2 ⟨hw_ge, hw_le⟩, fun hx_pos ↦ ?_, fun hx_neg ↦ ?_⟩
    · rw [abs_of_pos hx_pos] at hwx_eq
      exact mul_right_cancel₀ hx_pos.ne' hwx_eq
    · rw [abs_of_neg hx_neg] at hwx_eq
      exact mul_right_cancel₀ hx_neg.ne (by linarith : w i * x i = (-lam i) * x i)
  · intro hw y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hwi_abs, hpos_i, hneg_i⟩ := hw i
    have hwx_eq : w i * x i = lam i * |x i| := by
      rcases lt_trichotomy (x i) 0 with hlt | h0 | hgt
      · rw [hneg_i hlt, abs_of_neg hlt]; ring
      · simp [h0]
      · rw [hpos_i hgt, abs_of_pos hgt]
    have hwy_le : w i * y i ≤ lam i * |y i| := by
      calc w i * y i ≤ |w i * y i| := le_abs_self _
        _ = |w i| * |y i| := abs_mul _ _
        _ ≤ lam i * |y i| := mul_le_mul_of_nonneg_right hwi_abs (abs_nonneg _)
    linarith

/-- Fenchel conjugate of `weightedL1Potential lam`:
`fenchelConj (weightedL1Potential lam) = indicatorFun {w | ∀ i, |w i| ≤ lam i}`. -/
@[simp] theorem fenchelConj_weightedL1Potential {d : ℕ} (lam : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (weightedL1Potential lam) =
      indicatorFun {w : EuclideanSpace ℝ (Fin d) | ∀ i, |w i| ≤ lam i} := by
  ext w
  rw [fenchelConj_apply]
  by_cases hw : ∀ i, |w i| ≤ lam i
  · rw [indicatorFun_of_mem hw]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [weightedL1Potential_apply, euclidean_inner_eq_sum, ← EReal.coe_sub,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have h1 : w i * x i ≤ lam i * |x i| := by
        calc w i * x i ≤ |w i * x i| := le_abs_self _
          _ = |w i| * |x i| := abs_mul _ _
          _ ≤ lam i * |x i| := mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
      linarith
    · have h0 : ((⟪w, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ : EReal) -
          weightedL1Potential lam 0) = 0 := by simp
      exact h0 ▸ le_iSup (fun x ↦ (⟪w, x⟫_ℝ : EReal) - weightedL1Potential lam x) 0
  · rw [indicatorFun_of_notMem hw]
    push Not at hw
    obtain ⟨i₀, hi₀⟩ := hw
    by_contra hne
    set S : EReal := ⨆ x : EuclideanSpace ℝ (Fin d),
      ((⟪w, x⟫_ℝ : EReal) - weightedL1Potential lam x)
    have h0 : (0 : EReal) ≤ S := by
      have hz : ((⟪w, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ : EReal) -
          weightedL1Potential lam 0) = 0 := by simp
      exact hz ▸ le_iSup (fun x ↦ (⟪w, x⟫_ℝ : EReal) - weightedL1Potential lam x) 0
    have hS_eq : S = (S.toReal : EReal) :=
      (EReal.coe_toReal hne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)).symm
    let sgn : ℝ := if 0 ≤ w i₀ then 1 else -1
    have hsgn_mul : w i₀ * sgn = |w i₀| := by
      dsimp only [sgn]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hgap : 0 < |w i₀| - lam i₀ := sub_pos.2 hi₀
    let t : ℝ := max 0 ((S.toReal + 1) / (|w i₀| - lam i₀))
    have ht_nn : 0 ≤ t := le_max_left _ _
    let x_t : EuclideanSpace ℝ (Fin d) := (t * sgn) • stdBasisVec i₀
    have hle : ((⟪w, x_t⟫_ℝ : EReal) - weightedL1Potential lam x_t) ≤ S :=
      le_iSup (fun x ↦ (⟪w, x⟫_ℝ : EReal) - weightedL1Potential lam x) x_t
    have heval : ⟪w, x_t⟫_ℝ - ∑ i : Fin d, lam i * |x_t i| = t * (|w i₀| - lam i₀) := by
      have h1 : ⟪w, x_t⟫_ℝ = t * |w i₀| := by
        rw [euclidean_inner_eq_sum, Finset.sum_eq_single i₀]
        · simp only [x_t, PiLp.smul_apply, stdBasisVec_apply, ↓reduceIte, smul_eq_mul, mul_one]
          rw [← mul_assoc, mul_comm (w i₀) t, mul_assoc, hsgn_mul]
        · intro j _ hji; simp [x_t, stdBasisVec_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have h2 : ∑ i : Fin d, lam i * |x_t i| = t * lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp only [x_t, PiLp.smul_apply, stdBasisVec_apply, ↓reduceIte, smul_eq_mul, mul_one,
            abs_mul, abs_of_nonneg ht_nn, hsgn_abs]
          ring
        · intro j _ hji; simp [x_t, stdBasisVec_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      linarith
    rw [weightedL1Potential_apply, ← EReal.coe_sub, heval, hS_eq, EReal.coe_le_coe_iff] at hle
    have hmul : ((S.toReal + 1) / (|w i₀| - lam i₀)) * (|w i₀| - lam i₀) ≤
        t * (|w i₀| - lam i₀) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hgap.le
    rw [div_mul_cancel₀ _ hgap.ne'] at hmul
    linarith

/-- Effective domain of `fenchelConj (weightedL1Potential lam)`. -/
theorem effDom_fenchelConj_weightedL1Potential {d : ℕ} (lam : EuclideanSpace ℝ (Fin d)) :
    effDom (fenchelConj (weightedL1Potential lam)) =
      {w : EuclideanSpace ℝ (Fin d) | ∀ i, |w i| ≤ lam i} := by
  rw [fenchelConj_weightedL1Potential lam, effDom_indicatorFun]

/-- Conjugate subdifferential of `weightedL1Potential lam` for `∀ i, 0 < lam i` and
`∀ i, |w i| ≤ lam i`: coordinatewise sign constraints matching `w i = lam i`,
`w i ∈ (-lam i, lam i)`, and `w i = -lam i`. -/
theorem subdiff_fenchelConj_weightedL1Potential {d : ℕ} {lam w : EuclideanSpace ℝ (Fin d)}
    (hlam : ∀ i, 0 < lam i) (hw : ∀ i, |w i| ≤ lam i) :
    subdiff (fenchelConj (weightedL1Potential lam)) w =
      {y : EuclideanSpace ℝ (Fin d) |
        ∀ i, (w i = lam i → 0 ≤ y i) ∧
          (w i ∈ Set.Ioo (-lam i) (lam i) → y i = 0) ∧
          (w i = -lam i → y i ≤ 0)} := by
  have hgamma := isGammaZero_weightedL1Potential hlam
  ext y
  rw [← hgamma.mem_subdiff_iff_mem_subdiff_fenchelConj, subdiff_weightedL1Potential lam y]
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hwi := abs_le.1 (hw i)
  have hli := hlam i
  constructor
  · rintro ⟨_, hpos, hneg⟩
    refine ⟨fun hweq ↦ ?_, fun hwoo ↦ ?_, fun hweq ↦ ?_⟩
    · by_contra hy_lt
      have := hneg (not_le.1 hy_lt)
      linarith
    · rcases lt_trichotomy (y i) 0 with hlt | h0 | hgt
      · have := hneg hlt; linarith [hwoo.1]
      · exact h0
      · have := hpos hgt; linarith [hwoo.2]
    · by_contra hy_gt
      have := hpos (not_le.1 hy_gt)
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hw i, fun hy_pos ↦ ?_, fun hy_neg ↦ ?_⟩
    · by_contra hne_top
      have hlt_top : w i < lam i := lt_of_le_of_ne hwi.2 hne_top
      rcases eq_or_lt_of_le hwi.1 with hbot | hgt_bot
      · linarith [h3 hbot.symm]
      · linarith [h2 ⟨hgt_bot, hlt_top⟩]
    · by_contra hne_bot
      have hgt_bot : -lam i < w i := lt_of_le_of_ne hwi.1 (Ne.symm hne_bot)
      rcases eq_or_lt_of_le hwi.2 with htop | hlt_top
      · linarith [h1 htop]
      · linarith [h2 ⟨hgt_bot, hlt_top⟩]

/-- Subdifferential domain of `fenchelConj (weightedL1Potential lam)` for `∀ i, 0 < lam i`. -/
theorem subdiffDom_fenchelConj_weightedL1Potential {d : ℕ} {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : ∀ i, 0 < lam i) :
    subdiffDom (fenchelConj (weightedL1Potential lam)) =
      {w : EuclideanSpace ℝ (Fin d) | ∀ i, |w i| ≤ lam i} := by
  ext w
  by_cases hw : ∀ i, |w i| ≤ lam i
  · rw [mem_subdiffDom_iff, subdiff_fenchelConj_weightedL1Potential hlam hw]
    exact ⟨fun _ ↦ hw, fun _ ↦ ⟨0, fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ ↦ le_rfl⟩⟩⟩
  · refine ⟨fun hmem ↦ ?_, fun h ↦ absurd h hw⟩
    have hdom := subdiffDom_subset_effDom _ hmem
    rwa [effDom_fenchelConj_weightedL1Potential lam] at hdom

/-- Affine span of `effDom (fenchelConj (weightedL1Potential lam))` is `⊤` when `∀ i, 0 < lam i`. -/
theorem affineSpan_effDom_fenchelConj_weightedL1Potential {d : ℕ}
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : ∀ i, 0 < lam i) :
    affineSpan ℝ (effDom (fenchelConj (weightedL1Potential lam))) = ⊤ := by
  rw [effDom_fenchelConj_weightedL1Potential lam, eq_top_iff]
  set B : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ i, |w i| ≤ lam i}
  intro v _
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := fun i ↦ by simp [(hlam i).le]
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ B := subset_affineSpan ℝ B h0B
  have hbasis : ∀ i : Fin d, stdBasisVec i ∈ (affineSpan ℝ B).direction := by
    intro i
    have hmem : (lam i) • stdBasisVec i ∈ B := by
      intro j
      simp only [PiLp.smul_apply, stdBasisVec_apply, smul_eq_mul]
      split_ifs with hji
      · subst hji; simp [abs_of_pos (hlam j)]
      · simp [(hlam j).le]
    have hdir := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hmem) h0
    rw [vsub_eq_sub, sub_zero] at hdir
    simpa [smul_smul, inv_mul_cancel₀ (hlam i).ne'] using Submodule.smul_mem _ (lam i)⁻¹ hdir
  have hv_dir : v ∈ (affineSpan ℝ B).direction := by
    rw [← sum_smul_stdBasisVec v]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (hbasis i)
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv_dir h0

/-- Relative interior of `effDom (fenchelConj (weightedL1Potential lam))` for `∀ i, 0 < lam i`:
`{w | ∀ i, |w i| < lam i}`. -/
theorem intrinsicInterior_effDom_fenchelConj_weightedL1Potential {d : ℕ}
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : ∀ i, 0 < lam i) :
    intrinsicInterior ℝ (effDom (fenchelConj (weightedL1Potential lam))) =
      {w : EuclideanSpace ℝ (Fin d) | ∀ i, |w i| < lam i} := by
  rw [intrinsicInterior_eq_interior_of_affineSpan_eq_top
      (affineSpan_effDom_fenchelConj_weightedL1Potential hlam),
    effDom_fenchelConj_weightedL1Potential lam]
  set U : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ i, |w i| < lam i}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin d, (fun w : EuclideanSpace ℝ (Fin d) ↦ |w i|) ⁻¹' Iio (lam i) := by
      ext w; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage (continuous_abs.comp (coordCLM i).continuous)
  refine le_antisymm ?_ (hU_open.interior_eq ▸ interior_mono fun _ hw i ↦ (hw i).le)
  intro w hw i
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
  let sgn : ℝ := if 0 ≤ w i then 1 else -1
  have hsgn_norm : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let v : EuclideanSpace ℝ (Fin d) := w + ((r / 2) * sgn) • stdBasisVec i
  have hv_ball : v ∈ Metric.ball w r := by
    rw [Metric.mem_ball, dist_eq_norm, show v - w = ((r / 2) * sgn) • stdBasisVec i by simp [v],
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr_pos), hsgn_norm,
      norm_stdBasisVec]
    linarith
  have hvi_le : |v i| ≤ lam i := hball hv_ball i
  have hvi_abs : |v i| = |w i| + r / 2 := by
    have hvi_eq : v i = w i + (r / 2) * sgn := by simp [v, stdBasisVec_apply]
    rw [hvi_eq]
    dsimp only [sgn]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg (by linarith), abs_of_nonneg h]
    · have hw_neg : w i < 0 := not_le.1 h
      rw [mul_neg_one, abs_of_neg (by linarith), abs_of_neg hw_neg]
      ring
  linarith

end WeightedL1Potential

end Papers.arxiv_2606_23198

end

end
