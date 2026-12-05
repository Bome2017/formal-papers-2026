module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou,
   "Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint
   Satisfaction", arXiv:2610.38197 (v1), https://arxiv.org/abs/2610.38197. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.BoundedRegularity
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Convex.Continuous

/-!
# Core Definitions, Halfspace Containment, and Block Geometry

Foundational definitions and basic API for the Convex-SKM-Net block halfspace repair method on
finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin q)`), using canonical `Mathlib` and
`PaperLib` carriers (`Optimization.hilbertSubdiff`, `Metric.nearestPointProj`,
`Matrix.IsHermitian.maxEigenvalue`).

## Main declarations

- **Feasible set & linearization halfspaces**: `feasibleSet`, `linearizationHalfspace`,
  `subgradient_ne_zero_of_pos`, `feasibleSet_subset_linearizationHalfspace`.
- **Row normalization & norm floor**: `normDenom`, `normalizedRow`, `normalizedResidual`,
  `fullRowMatrix`, `fullOffset`, `blockMatrix`, `blockVec`, `singleRowSKMDisp`.
- **Block polyhedron, Gram matrix, and Rayleigh quotient**: `posPart`, `gramMatrix`,
  `gramMatrix_posSemidef`, `gramMatrix_isHermitian`, `gramMaxEig`, `gramInfNorm`, `blockEnergy`,
  `blockRayleigh`, `blockPolyhedron`, `exactBlockProj`, `exactBlockDispNorm`,
  `blockRayleigh_pos_and_le_maxEig`.
- **Dual objective & Dual PGD**: `dualObj`, `dualProgress`, `primalDisp`, `dualPGDStep`,
  `dualPGDIter`, `dualPGD`.
- **Outer residuals & top-`b` selection**: `normViolation`, `totalNormViolationSq`, `maxViolation`,
  `IsTopBSelection`, `topBSelection`, `isTopBSelection_topBSelection`.

## Source correspondence

Formalizes the definitions, notation, and basic lemmas of `arXiv:2610.38197v1`
(`sections/04_method.tex` Sections `sec:single-block`–`sec:dual`,
`sections/05_theory.tex`, and `sections/app_a_theory.tex` Section `app:mobility-theory`):

- `\label{lem:nonzero}`: `subgradient_ne_zero_of_pos`.
- `\label{lem:containment}`: `feasibleSet_subset_linearizationHalfspace`,
  `sub_mem_blockPolyhedron_of_mem_feasibleSet`.
- Normalized rows, norm floor, and Rayleigh bounds (`app:mobility-theory` Eqs. (34)–(45)):
  `normalizedRow`, `normalizedResidual`, `norm_normalizedRow_le_one`,
  `blockRayleigh_pos_and_le_maxEig`.

## Formalization Notes

None.
-/

public section

open Set BigOperators Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2610_38197

section FeasibleAndLinearization

variable {q m : ℕ}

/-- Reduced feasible set `Ω = {z ∈ ℝ^q | ∀ i, h_i(z) ≤ 0}`. -/
def feasibleSet (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {z | ∀ i, h i z ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ) :
    feasibleSet h = {z | ∀ i, h i z ≤ 0} := by rfl

@[simp]
theorem mem_feasibleSet_iff {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} :
    z ∈ feasibleSet h ↔ ∀ i, h i z ≤ 0 := by rfl

/-- Every finite convex function `h_i` on `ℝ^q` is continuous, so `feasibleSet h` is closed. -/
theorem isClosed_feasibleSet {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i)) : IsClosed (feasibleSet h) := by
  have hcont : ∀ i, Continuous (h i) := fun i ↦
    continuousOn_univ.mp ((hconv i).continuousOn isOpen_univ)
  have heq : feasibleSet h = ⋂ i : Fin m, {z | h i z ≤ 0} := by
    ext z; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (hcont i) continuous_const

/-- The feasible set `feasibleSet h` is convex whenever every `h_i` is convex on `ℝ^q`. -/
theorem convex_feasibleSet {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (h i)) : Convex ℝ (feasibleSet h) := by
  intro x hx y hy a b ha hb hab i
  calc
    h i (a • x + b • y) ≤ a * h i x + b * h i y :=
      (hconv i).2 (mem_univ x) (mem_univ y) ha hb hab
    _ ≤ a * 0 + b * 0 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 0 := by ring

/-- Linearization halfspace `H_i(z) = {w | h_i(z) + ⟪a_i, w - z⟫ ≤ 0}` at `z` with subgradient
`a_i`. -/
def linearizationHalfspace (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {w | h i z + ⟪a i, w - z⟫_ℝ ≤ 0}

/-- Definitional unfolding of `linearizationHalfspace`. -/
theorem linearizationHalfspace_def (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    linearizationHalfspace h a z i = {w | h i z + ⟪a i, w - z⟫_ℝ ≤ 0} := by rfl

@[simp]
theorem mem_linearizationHalfspace_iff {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z w : EuclideanSpace ℝ (Fin q)} {i : Fin m} :
    w ∈ linearizationHalfspace h a z i ↔ h i z + ⟪a i, w - z⟫_ℝ ≤ 0 := by rfl

/-- **Nonzero subgradient at a violated row**: if `h_i(z) > 0`, `a_i ∈ ∂h_i(z)`, and `Ω` is
nonempty, then `a_i ≠ 0`. -/
theorem subgradient_ne_zero_of_pos {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {z a_i : EuclideanSpace ℝ (Fin q)} {i : Fin m}
    (hpos : 0 < h i z) (hsub : a_i ∈ Optimization.hilbertSubdiff (h i) z)
    (hne : (feasibleSet h).Nonempty) : a_i ≠ 0 := by
  intro ha0
  rcases hne with ⟨zStar, hzStar⟩
  have hineq := (Optimization.mem_hilbertSubdiff_iff.mp hsub) zStar
  rw [ha0, inner_zero_left, add_zero] at hineq
  linarith [hzStar i]

/-- **Feasible-set containment**: if `a_i ∈ ∂h_i(z)`, then `Ω ⊆ H_i(z)`. -/
theorem feasibleSet_subset_linearizationHalfspace {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)} {i : Fin m}
    (hsub : a i ∈ Optimization.hilbertSubdiff (h i) z) :
    feasibleSet h ⊆ linearizationHalfspace h a z i := by
  intro zStar hzStar
  have hineq := (Optimization.mem_hilbertSubdiff_iff.mp hsub) zStar
  exact hineq.trans (hzStar i)

/-- Single-row SKM correction `Δ_i = -([h_i(z)]_+ / ‖a_i‖^2) a_i` (zero when `a_i = 0`). -/
noncomputable def singleRowSKMDisp (hval : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  if a = 0 then 0 else -(max 0 hval / ‖a‖ ^ 2) • a

/-- Definitional unfolding of `singleRowSKMDisp`. -/
theorem singleRowSKMDisp_def (hval : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    singleRowSKMDisp hval a = if a = 0 then 0 else -(max 0 hval / ‖a‖ ^ 2) • a := by rfl

@[simp]
theorem singleRowSKMDisp_of_nonpos {hval : ℝ} (h : hval ≤ 0) (a : EuclideanSpace ℝ (Fin q)) :
    singleRowSKMDisp hval a = 0 := by
  rw [singleRowSKMDisp_def, max_eq_left h]
  split_ifs <;> simp

end FeasibleAndLinearization

section NormalizationAndBlocks

variable {q m b : ℕ}

/-- Normalization denominator `ν(ε, a) = max ‖a‖ ε` supporting exact (`ε = 0`) and floored
(`ε > 0`) normalization. -/
noncomputable def normDenom (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) : ℝ :=
  max ‖a‖ ε

/-- Definitional unfolding of `normDenom`. -/
theorem normDenom_def (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    normDenom ε a = max ‖a‖ ε := by rfl

@[simp]
theorem normDenom_zero (a : EuclideanSpace ℝ (Fin q)) : normDenom 0 a = ‖a‖ := by
  rw [normDenom_def]
  exact max_eq_left (norm_nonneg a)

theorem norm_le_normDenom (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) : ‖a‖ ≤ normDenom ε a := by
  rw [normDenom_def]
  exact le_max_left _ _

theorem normDenom_nonneg (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) : 0 ≤ normDenom ε a :=
  (norm_nonneg a).trans (norm_le_normDenom ε a)

theorem normDenom_pos_of_ne_zero (ε : ℝ) {a : EuclideanSpace ℝ (Fin q)} (ha : a ≠ 0) :
    0 < normDenom ε a :=
  (norm_pos_iff.mpr ha).trans_le (norm_le_normDenom ε a)

/-- Normalized subgradient row `u_i = a_i / max(‖a_i‖, ε)`, with zero placeholder when the
denominator vanishes. -/
noncomputable def normalizedRow (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  if normDenom ε a = 0 then 0 else (normDenom ε a)⁻¹ • a

/-- Definitional unfolding of `normalizedRow`. -/
theorem normalizedRow_def (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    normalizedRow ε a = if normDenom ε a = 0 then 0 else (normDenom ε a)⁻¹ • a := by rfl

/-- Normalized signed residual `s_i = h_i(z) / max(‖a_i‖, ε)`, with zero placeholder when the
denominator vanishes. -/
noncomputable def normalizedResidual (ε : ℝ) (hval : ℝ) (a : EuclideanSpace ℝ (Fin q)) : ℝ :=
  if normDenom ε a = 0 then 0 else hval / normDenom ε a

/-- Definitional unfolding of `normalizedResidual`. -/
theorem normalizedResidual_def (ε : ℝ) (hval : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    normalizedResidual ε hval a = if normDenom ε a = 0 then 0 else hval / normDenom ε a := by rfl

theorem normalizedRow_of_pos {ε : ℝ} {a : EuclideanSpace ℝ (Fin q)} (hpos : 0 < normDenom ε a) :
    normalizedRow ε a = (normDenom ε a)⁻¹ • a := by
  rw [normalizedRow_def]; simp [hpos.ne']

theorem normalizedResidual_of_pos {ε : ℝ} (hval : ℝ) {a : EuclideanSpace ℝ (Fin q)}
    (hpos : 0 < normDenom ε a) :
    normalizedResidual ε hval a = hval / normDenom ε a := by
  rw [normalizedResidual_def]; simp [hpos.ne']

theorem norm_normalizedRow_le_one (ε : ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    ‖normalizedRow ε a‖ ≤ 1 := by
  rw [normalizedRow_def]
  split_ifs with h0
  · simp
  · have hpos : 0 < normDenom ε a := lt_of_le_of_ne (normDenom_nonneg ε a) (Ne.symm h0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_normDenom ε a

theorem norm_normalizedRow_zero_eq_one {a : EuclideanSpace ℝ (Fin q)} (ha : a ≠ 0) :
    ‖normalizedRow 0 a‖ = 1 := by
  have hpos : 0 < normDenom 0 a := normDenom_pos_of_ne_zero 0 ha
  rw [normalizedRow_of_pos hpos, normDenom_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

/-- Containment holds for normalized rows (both exact `ε = 0` and norm-floored `ε > 0`). -/
theorem normalizedResidual_add_inner_le_zero {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)} {i : Fin m}
    (ε : ℝ) (hsub : a i ∈ Optimization.hilbertSubdiff (h i) z) (hzStar : zStar ∈ feasibleSet h) :
    normalizedResidual ε (h i z) (a i) + ⟪normalizedRow ε (a i), zStar - z⟫_ℝ ≤ 0 := by
  rw [normalizedResidual_def, normalizedRow_def]
  split_ifs with h0
  · simp
  · have hpos : 0 < normDenom ε (a i) := lt_of_le_of_ne (normDenom_nonneg ε (a i)) (Ne.symm h0)
    have hcont : h i z + ⟪a i, zStar - z⟫_ℝ ≤ 0 :=
      feasibleSet_subset_linearizationHalfspace hsub hzStar
    rw [inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) hcont

/-- Full normalized row matrix `Ū ∈ ℝ^{m × q}` stacking `normalizedRow ε (a i)` as rows. -/
noncomputable def fullRowMatrix (ε : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin m) (Fin q) ℝ :=
  Matrix.of fun i j ↦ normalizedRow ε (a i) j

/-- Definitional unfolding of `fullRowMatrix`. -/
theorem fullRowMatrix_def (ε : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin q)) :
    fullRowMatrix ε a = Matrix.of fun i j ↦ normalizedRow ε (a i) j := by rfl

@[simp]
theorem fullRowMatrix_apply (ε : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin q)) (i : Fin m) (j : Fin q) :
    fullRowMatrix ε a i j = normalizedRow ε (a i) j := by rfl

/-- Full signed residual vector `s̄ ∈ ℝ^m` at `z`. -/
noncomputable def fullResidual (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) : Fin m → ℝ :=
  fun i ↦ normalizedResidual ε (h i z) (a i)

/-- Definitional unfolding of `fullResidual`. -/
theorem fullResidual_def (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) :
    fullResidual ε h a z = fun i ↦ normalizedResidual ε (h i z) (a i) := by rfl

@[simp]
theorem fullResidual_apply (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    fullResidual ε h a z i = normalizedResidual ε (h i z) (a i) := by rfl

/-- Full linearization offset vector `β̄_i = ⟪u_i, z⟫ - s_i`. -/
noncomputable def fullOffset (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) : Fin m → ℝ :=
  fun i ↦ ⟪normalizedRow ε (a i), z⟫_ℝ - normalizedResidual ε (h i z) (a i)

/-- Definitional unfolding of `fullOffset`. -/
theorem fullOffset_def (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) :
    fullOffset ε h a z =
      fun i ↦ ⟪normalizedRow ε (a i), z⟫_ℝ - normalizedResidual ε (h i z) (a i) := by rfl

@[simp]
theorem fullOffset_apply (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    fullOffset ε h a z i = ⟪normalizedRow ε (a i), z⟫_ℝ - normalizedResidual ε (h i z) (a i) := by
  rfl

/-- Equivalence between offset form `Ū w - β̄` and shifted residual form `s̄ + Ū (w - z)`. -/
theorem fullRowMatrix_mulVec_sub_fullOffset (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z w : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    (fullRowMatrix ε a *ᵥ w.ofLp) i - fullOffset ε h a z i =
      fullResidual ε h a z i + (fullRowMatrix ε a *ᵥ (w - z).ofLp) i := by
  have hdot : ∀ v : EuclideanSpace ℝ (Fin q),
      (fullRowMatrix ε a *ᵥ v.ofLp) i = ⟪normalizedRow ε (a i), v⟫_ℝ := fun v ↦ by
    simp only [mulVec, dotProduct, fullRowMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  rw [hdot w, hdot (w - z), fullOffset_apply, fullResidual_apply, inner_sub_right]
  ring

/-- Submatrix `U_B` extracting rows indexed by `idx : Fin b → Fin m`. -/
def blockMatrix (Ubar : Matrix (Fin m) (Fin q) ℝ) (idx : Fin b → Fin m) :
    Matrix (Fin b) (Fin q) ℝ :=
  Matrix.of fun r j ↦ Ubar (idx r) j

/-- Definitional unfolding of `blockMatrix`. -/
theorem blockMatrix_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (idx : Fin b → Fin m) :
    blockMatrix Ubar idx = Matrix.of fun r j ↦ Ubar (idx r) j := by rfl

@[simp]
theorem blockMatrix_apply (Ubar : Matrix (Fin m) (Fin q) ℝ) (idx : Fin b → Fin m)
    (r : Fin b) (j : Fin q) :
    blockMatrix Ubar idx r j = Ubar (idx r) j := by rfl

/-- Subvector `s_B` extracting coordinates indexed by `idx : Fin b → Fin m`. -/
def blockVec (sbar : Fin m → ℝ) (idx : Fin b → Fin m) : Fin b → ℝ :=
  fun r ↦ sbar (idx r)

/-- Definitional unfolding of `blockVec`. -/
theorem blockVec_def (sbar : Fin m → ℝ) (idx : Fin b → Fin m) :
    blockVec sbar idx = fun r ↦ sbar (idx r) := by rfl

@[simp]
theorem blockVec_apply (sbar : Fin m → ℝ) (idx : Fin b → Fin m) (r : Fin b) :
    blockVec sbar idx r = sbar (idx r) := by rfl

end NormalizationAndBlocks

section BlockGeometryAndDualPGD

variable {q b : ℕ}

/-- Coordinatewise positive part `[v]_+ = (max 0 (v_j))_j`. -/
def posPart (v : Fin b → ℝ) : Fin b → ℝ :=
  fun j ↦ max 0 (v j)

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (v : Fin b → ℝ) : posPart v = fun j ↦ max 0 (v j) := by rfl

@[simp]
theorem posPart_apply (v : Fin b → ℝ) (j : Fin b) : posPart v j = max 0 (v j) := by rfl

theorem posPart_nonneg (v : Fin b → ℝ) (j : Fin b) : 0 ≤ posPart v j :=
  le_max_left 0 (v j)

theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin b → ℝ) :
    posPart (c • v) = c • posPart v := by
  ext j
  simp only [posPart_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-- Orthant projection variational inequality: `⟪v - [v]_+, μ - [v]_+⟫ ≤ 0` for all `μ ≥ 0`. -/
theorem dotProduct_sub_posPart_le_zero (v μ : Fin b → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    (v - posPart v) ⬝ᵥ (μ - posPart v) ≤ 0 := by
  simp only [dotProduct, Pi.sub_apply, posPart_apply]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  by_cases hj : 0 ≤ v j
  · simp [max_eq_right hj]
  · push Not at hj
    rw [max_eq_left hj.le, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hj.le (hμ j)

/-- Block Gram matrix `G_B = U Uᵀ`. -/
def gramMatrix (U : Matrix (Fin b) (Fin q) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  U * Uᵀ

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def (U : Matrix (Fin b) (Fin q) ℝ) : gramMatrix U = U * Uᵀ := by rfl

theorem gramMatrix_posSemidef (U : Matrix (Fin b) (Fin q) ℝ) : (gramMatrix U).PosSemidef := by
  rw [gramMatrix_def]
  simpa only [transpose_transpose] using Matrix.posSemidef_transpose_mul_self Uᵀ

theorem gramMatrix_isHermitian (U : Matrix (Fin b) (Fin q) ℝ) : (gramMatrix U).IsHermitian :=
  (gramMatrix_posSemidef U).isHermitian

theorem gramMatrix_isSymm (U : Matrix (Fin b) (Fin q) ℝ) : (gramMatrix U).IsSymm :=
  (gramMatrix_isHermitian U).isSymm

/-- Largest eigenvalue `ρ_B = λ_max(G_B)` of the block Gram matrix. -/
noncomputable def gramMaxEig [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) : ℝ :=
  (gramMatrix_isHermitian U).maxEigenvalue

/-- Definitional unfolding of `gramMaxEig`. -/
theorem gramMaxEig_def [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) :
    gramMaxEig U = (gramMatrix_isHermitian U).maxEigenvalue := by rfl

theorem gramMaxEig_nonneg [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) : 0 ≤ gramMaxEig U := by
  rw [gramMaxEig_def]
  have hpsd := (gramMatrix_isHermitian U).posSemidef_iff_minEigenvalue_nonneg.mp
    (gramMatrix_posSemidef U)
  exact hpsd.trans (gramMatrix_isHermitian U).minEigenvalue_le_maxEigenvalue

theorem dotProduct_gramMatrix_le_maxEig [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ)
    (v : Fin b → ℝ) :
    v ⬝ᵥ (gramMatrix U *ᵥ v) ≤ gramMaxEig U * (v ⬝ᵥ v) := by
  rw [gramMaxEig_def]
  exact (gramMatrix_isHermitian U).dotProduct_le_maxEigenvalue_mul v

theorem gramMaxEig_pos_of_ne_zero [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ}
    (hG : gramMatrix U ≠ 0) : 0 < gramMaxEig U := by
  rcases lt_or_eq_of_le (gramMaxEig_nonneg U) with hpos | heq
  · exact hpos
  · exfalso
    apply hG
    have hH := gramMatrix_isHermitian U
    have hmin0 : 0 ≤ hH.minEigenvalue :=
      hH.posSemidef_iff_minEigenvalue_nonneg.mp (gramMatrix_posSemidef U)
    have hzero : ∀ i : Fin b, hH.eigenvalues i = 0 := fun i ↦ by
      have hlo := hmin0.trans (hH.minEigenvalue_le_eigenvalues i)
      have hhi := (hH.eigenvalues_le_maxEigenvalue i).trans heq.symm.le
      linarith
    have hspec := hH.spectral_theorem
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin b) (Fin b) ℝ) = 0 := by
      ext i j
      simp [Matrix.diagonal_apply, hzero]
    simpa only [hdiag, map_zero] using hspec

/-- Maximum absolute row sum `‖G_B‖_∞ = max_i ∑_j |(G_B)_{ij}|`. -/
def gramInfNorm [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Fin b, |gramMatrix U i j|)

/-- Definitional unfolding of `gramInfNorm`. -/
theorem gramInfNorm_def [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) :
    gramInfNorm U =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Fin b, |gramMatrix U i j|) := by rfl

/-- Squared positive violation energy `E_B = ‖[s]_+‖^2 = ∑_j [s_j]_+^2`. -/
def blockEnergy (s : Fin b → ℝ) : ℝ :=
  posPart s ⬝ᵥ posPart s

/-- Definitional unfolding of `blockEnergy`. -/
theorem blockEnergy_def (s : Fin b → ℝ) : blockEnergy s = posPart s ⬝ᵥ posPart s := by rfl

theorem blockEnergy_eq_sum (s : Fin b → ℝ) : blockEnergy s = ∑ j : Fin b, (max 0 (s j)) ^ 2 := by
  simp only [blockEnergy_def, dotProduct, posPart_apply, sq]

theorem blockEnergy_nonneg (s : Fin b → ℝ) : 0 ≤ blockEnergy s := by
  rw [blockEnergy_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem dotProduct_posPart_eq_blockEnergy (s : Fin b → ℝ) :
    s ⬝ᵥ posPart s = blockEnergy s := by
  simp only [dotProduct, blockEnergy_eq_sum, posPart_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 ≤ s j
  · simp [max_eq_right hj, sq]
  · push Not at hj
    simp [max_eq_left hj.le]

theorem blockEnergy_eq_zero_iff (s : Fin b → ℝ) : blockEnergy s = 0 ↔ ∀ j, s j ≤ 0 := by
  rw [blockEnergy_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h j
    have hj : max 0 (s j) = 0 := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    exact max_eq_left_iff.mp hj
  · intro h j _
    rw [max_eq_left (h j), zero_pow (by norm_num)]

theorem blockEnergy_pos_iff (s : Fin b → ℝ) : 0 < blockEnergy s ↔ ∃ j, 0 < s j := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    by_contra hall
    push Not at hall
    exact hne ((blockEnergy_eq_zero_iff s).mpr hall).symm
  · rintro ⟨j, hj⟩
    refine ⟨blockEnergy_nonneg s, fun h0 ↦ ?_⟩
    exact absurd ((blockEnergy_eq_zero_iff s).mp h0.symm j) (not_le.mpr hj)

/-- Block directional Rayleigh quotient `r_B = δ_Bᵀ G_B δ_B / E_B`. -/
noncomputable def blockRayleigh (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) : ℝ :=
  (posPart s ⬝ᵥ (gramMatrix U *ᵥ posPart s)) / blockEnergy s

/-- Definitional unfolding of `blockRayleigh`. -/
theorem blockRayleigh_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    blockRayleigh U s = (posPart s ⬝ᵥ (gramMatrix U *ᵥ posPart s)) / blockEnergy s := by rfl

theorem blockRayleigh_mul_energy (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ}
    (hE : 0 < blockEnergy s) :
    blockRayleigh U s * blockEnergy s = posPart s ⬝ᵥ (gramMatrix U *ᵥ posPart s) := by
  rw [blockRayleigh_def, div_mul_cancel₀ _ hE.ne']

theorem blockRayleigh_nonneg (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    0 ≤ blockRayleigh U s := by
  rw [blockRayleigh_def]
  have hq : 0 ≤ posPart s ⬝ᵥ (gramMatrix U *ᵥ posPart s) := by
    simpa only [star_trivial] using (gramMatrix_posSemidef U).dotProduct_mulVec_nonneg (posPart s)
  exact div_nonneg hq (blockEnergy_nonneg s)

theorem blockRayleigh_le_maxEig [NeZero b] (U : Matrix (Fin b) (Fin q) ℝ) {s : Fin b → ℝ}
    (hE : 0 < blockEnergy s) :
    blockRayleigh U s ≤ gramMaxEig U := by
  rw [blockRayleigh_def, div_le_iff₀ hE]
  exact dotProduct_gramMatrix_le_maxEig U (posPart s)

/-- Block linearized halfspace intersection polyhedron `C_B(z) = {Δ | U Δ + s ≤ 0}`. -/
def blockPolyhedron (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {Δ | ∀ j, (U *ᵥ Δ.ofLp) j + s j ≤ 0}

/-- Definitional unfolding of `blockPolyhedron`. -/
theorem blockPolyhedron_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    blockPolyhedron U s = {Δ | ∀ j, (U *ᵥ Δ.ofLp) j + s j ≤ 0} := by rfl

@[simp]
theorem mem_blockPolyhedron_iff {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {Δ : EuclideanSpace ℝ (Fin q)} :
    Δ ∈ blockPolyhedron U s ↔ ∀ j, (U *ᵥ Δ.ofLp) j + s j ≤ 0 := by rfl

theorem isClosed_blockPolyhedron (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    IsClosed (blockPolyhedron U s) := by
  have heq : blockPolyhedron U s =
      ⋂ j : Fin b, {Δ : EuclideanSpace ℝ (Fin q) | (U *ᵥ Δ.ofLp) j + s j ≤ 0} := by
    ext Δ; simp
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  have hcont : Continuous (fun Δ : EuclideanSpace ℝ (Fin q) ↦ ∑ k : Fin q, U j k * Δ k) := by
    fun_prop
  exact hcont.add continuous_const

theorem convex_blockPolyhedron (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    Convex ℝ (blockPolyhedron U s) := by
  intro x hx y hy c d hc hd hcd j
  have hmul : (U *ᵥ (c • x + d • y).ofLp) j = c * (U *ᵥ x.ofLp) j + d * (U *ᵥ y.ofLp) j := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change U j k * (c * x k + d * y k) = c * (U j k * x k) + d * (U j k * y k)
    ring
  rw [hmul]
  have h1 := mul_le_mul_of_nonneg_left (hx j) hc
  have h2 := mul_le_mul_of_nonneg_left (hy j) hd
  linarith [show c * s j + d * s j = s j by rw [← add_mul, hcd, one_mul]]

/-- Containment in the block polyhedron: `Ω - z ⊆ C_B(z)`. -/
theorem sub_mem_blockPolyhedron_of_mem_feasibleSet {m : ℕ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)}
    (ε : ℝ) (idx : Fin b → Fin m)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) (hzStar : zStar ∈ feasibleSet h) :
    zStar - z ∈ blockPolyhedron (blockMatrix (fullRowMatrix ε a) idx)
      (blockVec (fullResidual ε h a z) idx) := by
  intro r
  have hcont := normalizedResidual_add_inner_le_zero ε (hsub (idx r)) hzStar
  have hdot : (blockMatrix (fullRowMatrix ε a) idx *ᵥ (zStar - z).ofLp) r =
      ⟪normalizedRow ε (a (idx r)), zStar - z⟫_ℝ := by
    simp only [mulVec, dotProduct, blockMatrix_apply, fullRowMatrix_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hdot, blockVec_apply, fullResidual_apply, add_comm]
  exact hcont

/-- Primal displacement `Δ(λ) = -Uᵀ λ` in `ℝ^q`. -/
def primalDisp (U : Matrix (Fin b) (Fin q) ℝ) (lam : Fin b → ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (-(Uᵀ *ᵥ lam))

/-- Definitional unfolding of `primalDisp`. -/
theorem primalDisp_def (U : Matrix (Fin b) (Fin q) ℝ) (lam : Fin b → ℝ) :
    primalDisp U lam = WithLp.toLp 2 (-(Uᵀ *ᵥ lam)) := by rfl

@[simp]
theorem primalDisp_apply (U : Matrix (Fin b) (Fin q) ℝ) (lam : Fin b → ℝ) (k : Fin q) :
    primalDisp U lam k = -(Uᵀ *ᵥ lam) k := by rfl

@[simp]
theorem primalDisp_zero (U : Matrix (Fin b) (Fin q) ℝ) : primalDisp U 0 = 0 := by
  ext k; simp [primalDisp_apply]

theorem inner_primalDisp (U : Matrix (Fin b) (Fin q) ℝ) (lam : Fin b → ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    ⟪primalDisp U lam, v⟫_ℝ = -(lam ⬝ᵥ (U *ᵥ v.ofLp)) := by
  have h1 : ⟪primalDisp U lam, v⟫_ℝ = (-(Uᵀ *ᵥ lam)) ⬝ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, primalDisp_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change v.ofLp k * -(Uᵀ *ᵥ lam) k = -(Uᵀ *ᵥ lam) k * v.ofLp k
    ring
  rw [h1, neg_dotProduct, dotProduct_comm (Uᵀ *ᵥ lam), Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

theorem norm_sq_primalDisp (U : Matrix (Fin b) (Fin q) ℝ) (lam : Fin b → ℝ) :
    ‖primalDisp U lam‖ ^ 2 = lam ⬝ᵥ (gramMatrix U *ᵥ lam) := by
  have h1 : ‖primalDisp U lam‖ ^ 2 = (Uᵀ *ᵥ lam) ⬝ᵥ (Uᵀ *ᵥ lam) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, primalDisp_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_neg, sq_abs, sq]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, gramMatrix_def,
    ← Matrix.mulVec_mulVec, dotProduct_comm]

/-- For every feasible displacement `Δ ∈ C_B(z)`, `δ_Bᵀ U Δ ≤ -E_B`, hence `Uᵀ δ_B ≠ 0` and
`0 < r_B ≤ ρ_B` whenever `E_B > 0` and `C_B(z)` is nonempty. -/
theorem dotProduct_posPart_mulVec_le_neg_energy {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    {Δ : EuclideanSpace ℝ (Fin q)} (hΔ : Δ ∈ blockPolyhedron U s) :
    posPart s ⬝ᵥ (U *ᵥ Δ.ofLp) ≤ -blockEnergy s := by
  have h1 : posPart s ⬝ᵥ (U *ᵥ Δ.ofLp) + posPart s ⬝ᵥ s ≤ 0 := by
    rw [← dotProduct_add]
    exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg s j) (hΔ j)
  rw [dotProduct_comm (posPart s) s, dotProduct_posPart_eq_blockEnergy] at h1
  linarith

theorem blockRayleigh_pos_and_le_maxEig [NeZero b] {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    0 < blockRayleigh U s ∧ blockRayleigh U s ≤ gramMaxEig U := by
  refine ⟨?_, blockRayleigh_le_maxEig U hE⟩
  rcases hne with ⟨Δ, hΔ⟩
  have hle := dotProduct_posPart_mulVec_le_neg_energy hΔ
  have hne0 : primalDisp U (posPart s) ≠ 0 := by
    intro h0
    have hinner : ⟪primalDisp U (posPart s), Δ⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    rw [inner_primalDisp] at hinner
    linarith
  have hquad : 0 < posPart s ⬝ᵥ (gramMatrix U *ᵥ posPart s) := by
    rw [← norm_sq_primalDisp]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne0)
  rw [blockRayleigh_def]
  exact div_pos hquad hE

theorem gramMatrix_ne_zero_of_energy_pos {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) (hE : 0 < blockEnergy s) :
    gramMatrix U ≠ 0 := by
  intro hG0
  rcases hne with ⟨Δ, hΔ⟩
  have hle := dotProduct_posPart_mulVec_le_neg_energy hΔ
  have hnorm0 : ‖primalDisp U (posPart s)‖ ^ 2 = 0 := by
    rw [norm_sq_primalDisp, hG0, Matrix.zero_mulVec, dotProduct_zero]
  have hdisp0 : primalDisp U (posPart s) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hinner : ⟪primalDisp U (posPart s), Δ⟫_ℝ = 0 := by rw [hdisp0, inner_zero_left]
  rw [inner_primalDisp] at hinner
  linarith

/-- Exact minimum-displacement block projection `Δ_⋆ = P_{C_B(z)}(0)`. -/
noncomputable def exactBlockProj (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  Metric.nearestPointProj (blockPolyhedron U s) 0

/-- Definitional unfolding of `exactBlockProj`. -/
theorem exactBlockProj_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    exactBlockProj U s = Metric.nearestPointProj (blockPolyhedron U s) 0 := by rfl

/-- Exact minimum-displacement norm `D_B = ‖P_{C_B(z)}(0)‖`. -/
noncomputable def exactBlockDispNorm (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) : ℝ :=
  ‖exactBlockProj U s‖

/-- Definitional unfolding of `exactBlockDispNorm`. -/
theorem exactBlockDispNorm_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    exactBlockDispNorm U s = ‖exactBlockProj U s‖ := by rfl

theorem exactBlockProj_mem {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hne : (blockPolyhedron U s).Nonempty) :
    exactBlockProj U s ∈ blockPolyhedron U s :=
  Metric.nearestPointProj_mem_of_isClosed_convex hne (isClosed_blockPolyhedron U s)
    (convex_blockPolyhedron U s) 0

theorem exactBlockProj_eq_zero_of_energy_eq_zero {U : Matrix (Fin b) (Fin q) ℝ} {s : Fin b → ℝ}
    (hE : blockEnergy s = 0) :
    exactBlockProj U s = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin q)) ∈ blockPolyhedron U s := by
    intro j
    have hs := (blockEnergy_eq_zero_iff s).mp hE j
    simpa [Matrix.mulVec_zero] using hs
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin q)) - exactBlockProj U s‖ =
      Metric.infDist 0 (blockPolyhedron U s) := by
    rw [exactBlockProj_def]
    exact Metric.norm_sub_nearestPointProj_eq_infDist ⟨0, h0⟩ (isClosed_blockPolyhedron U s)
      (convex_blockPolyhedron U s) 0
  rw [Metric.infDist_zero_of_mem h0, zero_sub, norm_neg, norm_eq_zero] at hnorm
  exact hnorm

/-- Dual objective `φ(λ) = sᵀ λ - (1/2) λᵀ G_B λ`. -/
noncomputable def dualObj (U : Matrix (Fin b) (Fin q) ℝ) (s lam : Fin b → ℝ) : ℝ :=
  s ⬝ᵥ lam - (1 / 2 : ℝ) * (lam ⬝ᵥ (gramMatrix U *ᵥ lam))

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def (U : Matrix (Fin b) (Fin q) ℝ) (s lam : Fin b → ℝ) :
    dualObj U s lam = s ⬝ᵥ lam - (1 / 2 : ℝ) * (lam ⬝ᵥ (gramMatrix U *ᵥ lam)) := by rfl

@[simp]
theorem dualObj_zero (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) : dualObj U s 0 = 0 := by
  simp [dualObj_def]

/-- Dual progress quantity `c_B(λ) = 2 φ(λ)`. -/
noncomputable def dualProgress (U : Matrix (Fin b) (Fin q) ℝ) (s lam : Fin b → ℝ) : ℝ :=
  2 * dualObj U s lam

/-- Definitional unfolding of `dualProgress`. -/
theorem dualProgress_def (U : Matrix (Fin b) (Fin q) ℝ) (s lam : Fin b → ℝ) :
    dualProgress U s lam = 2 * dualObj U s lam := by rfl

@[simp]
theorem dualProgress_zero (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) :
    dualProgress U s 0 = 0 := by
  simp [dualProgress_def]

/-- One dual PGD step `λ⁺ = [λ + α (s - G_B λ)]_+`. -/
def dualPGDStep (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (lam : Fin b → ℝ) :
    Fin b → ℝ :=
  posPart (lam + α • (s - gramMatrix U *ᵥ lam))

/-- Definitional unfolding of `dualPGDStep`. -/
theorem dualPGDStep_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (lam : Fin b → ℝ) :
    dualPGDStep U s α lam = posPart (lam + α • (s - gramMatrix U *ᵥ lam)) := by rfl

/-- Zero-initialized `t`-step dual PGD iterate `λ^t`. -/
def dualPGDIter (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) : ℕ → (Fin b → ℝ)
  | 0 => 0
  | t + 1 => dualPGDStep U s α (dualPGDIter U s α t)

@[simp]
theorem dualPGDIter_zero (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) :
    dualPGDIter U s α 0 = 0 := by rfl

@[simp]
theorem dualPGDIter_succ (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (t : ℕ) :
    dualPGDIter U s α (t + 1) = dualPGDStep U s α (dualPGDIter U s α t) := by rfl

theorem dualPGDIter_nonneg (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (t : ℕ)
    (j : Fin b) : 0 ≤ dualPGDIter U s α t j := by
  cases t with
  | zero => simp
  | succ t =>
    rw [dualPGDIter_succ, dualPGDStep_def]
    exact posPart_nonneg _ j

/-- Full block Dual PGD output returning `0` on zero blocks (`G_B = 0`) and `dualPGDIter`
otherwise. -/
noncomputable def dualPGD (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (T : ℕ) :
    Fin b → ℝ :=
  if gramMatrix U = 0 then 0 else dualPGDIter U s α T

/-- Definitional unfolding of `dualPGD`. -/
theorem dualPGD_def (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (T : ℕ) :
    dualPGD U s α T = if gramMatrix U = 0 then 0 else dualPGDIter U s α T := by rfl

theorem dualPGD_of_gram_ne_zero {U : Matrix (Fin b) (Fin q) ℝ} (hG : gramMatrix U ≠ 0)
    (s : Fin b → ℝ) (α : ℝ) (T : ℕ) :
    dualPGD U s α T = dualPGDIter U s α T := by
  rw [dualPGD_def]
  simp [hG]

theorem dualPGD_of_gram_eq_zero {U : Matrix (Fin b) (Fin q) ℝ} (hG : gramMatrix U = 0)
    (s : Fin b → ℝ) (α : ℝ) (T : ℕ) :
    dualPGD U s α T = 0 := by
  rw [dualPGD_def]
  simp [hG]

theorem dualPGD_nonneg (U : Matrix (Fin b) (Fin q) ℝ) (s : Fin b → ℝ) (α : ℝ) (T : ℕ) (j : Fin b) :
    0 ≤ dualPGD U s α T j := by
  rw [dualPGD_def]
  split_ifs
  · exact le_rfl
  · exact dualPGDIter_nonneg U s α T j

end BlockGeometryAndDualPGD

section OuterResidualsAndTopB

variable {q m b : ℕ}

/-- Normalized positive violation `δ_i(z) = h_i(z) / max(‖a_i‖, ε)` when `h_i(z) > 0`, else `0`. -/
noncomputable def normViolation (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) : ℝ :=
  max 0 (normalizedResidual ε (h i z) (a i))

/-- Definitional unfolding of `normViolation`. -/
theorem normViolation_def (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    normViolation ε h a z i = max 0 (normalizedResidual ε (h i z) (a i)) := by rfl

theorem normViolation_nonneg (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    0 ≤ normViolation ε h a z i :=
  le_max_left 0 _

/-- Total squared normalized violation `Ψ(z) = ∑_i δ_i(z)^2`. -/
noncomputable def totalNormViolationSq (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ i : Fin m, (normViolation ε h a z i) ^ 2

/-- Definitional unfolding of `totalNormViolationSq`. -/
theorem totalNormViolationSq_def (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) :
    totalNormViolationSq ε h a z = ∑ i : Fin m, (normViolation ε h a z i) ^ 2 := by rfl

theorem totalNormViolationSq_nonneg (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) :
    0 ≤ totalNormViolationSq ε h a z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Maximum native positive inequality violation `v(z) = max_i [h_i(z)]_+` (zero if `m = 0`). -/
def maxViolation (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  if hm : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' hm (fun i : Fin m ↦ max (0 : ℝ) (h i z))
  else 0

/-- Definitional unfolding of `maxViolation`. -/
theorem maxViolation_def (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    maxViolation h z =
      if hm : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' hm (fun i : Fin m ↦ max (0 : ℝ) (h i z))
      else 0 := by rfl

theorem maxViolation_nonneg (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : 0 ≤ maxViolation h z := by
  rw [maxViolation_def]
  split_ifs with hm
  · rcases hm with ⟨i, hi⟩
    exact (le_max_left 0 (h i z)).trans (Finset.le_sup' (fun j : Fin m ↦ max (0 : ℝ) (h j z)) hi)
  · exact le_rfl

theorem max_zero_le_maxViolation (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    max 0 (h i z) ≤ maxViolation h z := by
  rw [maxViolation_def]
  have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [hm, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin m ↦ max (0 : ℝ) (h j z)) (Finset.mem_univ i)

theorem maxViolation_le_iff {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} {c : ℝ} (hc : 0 ≤ c) :
    maxViolation h z ≤ c ↔ ∀ i, h i z ≤ c := by
  rw [maxViolation_def]
  split_ifs with hm
  · rw [Finset.sup'_le_iff]
    constructor
    · intro H i
      exact (le_max_right 0 (h i z)).trans (H i (Finset.mem_univ i))
    · intro H i _
      exact max_le hc (H i)
  · constructor
    · intro _ i
      exact absurd ⟨i, Finset.mem_univ i⟩ hm
    · intro _; exact hc

theorem maxViolation_eq_zero_iff {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} :
    maxViolation h z = 0 ↔ z ∈ feasibleSet h := by
  constructor
  · intro h0
    exact (maxViolation_le_iff le_rfl).mp h0.le
  · intro hz
    exact le_antisymm ((maxViolation_le_iff le_rfl).mpr hz) (maxViolation_nonneg h z)

/-- Predicate asserting that `idx : Fin b → Fin m` selects `b` distinct rows achieving the `b`
largest scores under `δ : Fin m → ℝ`. -/
def IsTopBSelection (δ : Fin m → ℝ) (idx : Fin b → Fin m) : Prop :=
  Function.Injective idx ∧ ∀ r : Fin b, ∀ j : Fin m, j ∉ Set.range idx → δ j ≤ δ (idx r)

/-- Definitional unfolding of `IsTopBSelection`. -/
theorem isTopBSelection_def (δ : Fin m → ℝ) (idx : Fin b → Fin m) :
    IsTopBSelection δ idx =
      (Function.Injective idx ∧ ∀ r : Fin b, ∀ j : Fin m, j ∉ Set.range idx → δ j ≤ δ (idx r)) :=
  by rfl

/-- Canonical deterministic top-`b` row selection via descending sort of `δ`. -/
noncomputable def topBSelection (δ : Fin m → ℝ) (hb : b ≤ m) : Fin b → Fin m :=
  fun r ↦ Tuple.sort (fun i ↦ -δ i) ⟨r.1, lt_of_lt_of_le r.2 hb⟩

/-- Definitional unfolding of `topBSelection`. -/
theorem topBSelection_def (δ : Fin m → ℝ) (hb : b ≤ m) :
    topBSelection δ hb = fun r ↦ Tuple.sort (fun i ↦ -δ i) ⟨r.1, lt_of_lt_of_le r.2 hb⟩ := by rfl

/-- The canonical `topBSelection` satisfies `IsTopBSelection`. -/
theorem isTopBSelection_topBSelection (δ : Fin m → ℝ) (hb : b ≤ m) :
    IsTopBSelection δ (topBSelection δ hb) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ heq
    have hfin := (Tuple.sort (fun i ↦ -δ i)).injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro r j hj
    let σ := Tuple.sort (fun i ↦ -δ i)
    let k : Fin m := σ.symm j
    have hk : b ≤ k.1 := by
      by_contra hlt
      push Not at hlt
      apply hj
      refine ⟨⟨k.1, hlt⟩, ?_⟩
      change σ ⟨k.1, _⟩ = j
      simp [k]
    have hle : (⟨r.1, lt_of_lt_of_le r.2 hb⟩ : Fin m) ≤ k :=
      Fin.mk_le_mk.mpr (r.2.le.trans hk)
    have hmono := Tuple.monotone_sort (fun i ↦ -δ i) hle
    have hval : σ k = j := σ.apply_symm_apply j
    change -δ (topBSelection δ hb r) ≤ -δ (σ k) at hmono
    rw [hval] at hmono
    linarith

end OuterResidualsAndTopB

end Papers.arxiv_2610_38197
