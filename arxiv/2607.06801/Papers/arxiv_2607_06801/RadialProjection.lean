module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Hana Dal Poz
   Kourimska, Arijit Ghosh, Mathijs Wintraecken, "Simplicial subdivision of simplices of
   arbitrary dimension in spaces of constant curvature with bounded quality", arXiv:2607.06801
   (v1), https://arxiv.org/abs/2607.06801v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Models of Constant-Curvature Spaces, Radial Projection, and Induced Metric Tensor

This module formalizes the constant-curvature model spaces (the symmetrically embedded sphere
$\mathbb{S}_\kappa^d \subset \mathbb{R}^{d+1}$ for $\kappa > 0$ and the upper-sheet hyperboloid
$\mathbb{H}_\kappa^d \subset \mathbb{R}^{d,1}$ for $\kappa < 0$), the horizontal hyperplane
$\Pi_h$, the disc $D \subseteq \Pi_h$, the convex cap $C$, the radial projection
$\rho : D \to C$ and its inverse $\rho^{-1} : C \to D$, the coordinate partial derivatives
$\partial_i \rho$, and the induced Riemannian metric tensor $(g_{ij})$ (Part One of the distortion
analysis in Boissonnat, Dal Poz Kourimska, Ghosh, and Wintraecken, arXiv:2607.06801v1).

## Main declarations

* `ambientEuclideanInner`, `minkowskiInner`, `ambientInner`: Euclidean, Minkowski, and
  curvature-indexed ambient bilinear forms on $\mathbb{R}^d \times \mathbb{R}$.
* `sphereModel`, `hyperboloidModel`, `constantCurvatureModel`: constant-curvature model spaces
  $\mathbb{S}_\kappa^d$ and $\mathbb{H}_\kappa^d$.
* `hyperplanePi`, `toHyperplanePi`, `projDiscCoord`, `projDisc`, `projCap`: the hyperplane
  $\Pi_h$, the disc $D$, and the cap $C$.
* `radialScaleSq`, `radialProj`, `radialProjInv`, `bijOn_radialProj`,
  `radialProj_segment_mem_cone`: the radial projection $\rho : D \to C$, its inverse
  $\rho^{-1} : C \to D$, bijection properties, and ray/plane geodesic preservation.
* `radialProjPartial`, `hasFDerivAt_radialProj`, `radialMetricMatrix`,
  `radialMetricMatrix_eq_pos`, `radialMetricMatrix_eq_neg`: the coordinate partial derivatives
  $\partial_i \rho$, Fréchet derivative, and closed-form induced Riemannian metric tensor $g_{ij}$.

## Source correspondence

* `mainArXiv.tex`, Section 2 ("Models for Simply Connected Spaces of Constant Curvature and
  Radial Projection", lines 278–383): Equations `eq:Pi_definition`, `eq:radial_projection`,
  Remark 2.8, and Part One of the proof of Lemma 2.6.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators Matrix
open Set

namespace Papers.arxiv_2607_06801

/-! ### 1. Ambient Bilinear Pairings and Constant-Curvature Models -/

/-- The standard Euclidean inner product on the ambient space $\mathbb{R}^d \times \mathbb{R}$,
given by $\langle (p, t), (q, s) \rangle = \langle p, q \rangle + t s$. -/
noncomputable def ambientEuclideanInner {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ⟪x.1, y.1⟫_ℝ + x.2 * y.2

theorem ambientEuclideanInner_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientEuclideanInner x y = ⟪x.1, y.1⟫_ℝ + x.2 * y.2 := by rfl

@[simp, grind =]
theorem ambientEuclideanInner_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientEuclideanInner x x = ‖x.1‖ ^ 2 + x.2 ^ 2 := by
  rw [ambientEuclideanInner, real_inner_self_eq_norm_sq, sq (x.2)]

theorem ambientEuclideanInner_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientEuclideanInner x y = ambientEuclideanInner y x := by
  simp only [ambientEuclideanInner, real_inner_comm]
  ring

@[simp, grind =]
theorem ambientEuclideanInner_smul_left {d : ℕ} (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientEuclideanInner (c • x) y = c * ambientEuclideanInner x y := by
  simp only [ambientEuclideanInner, Prod.smul_fst, Prod.smul_snd, inner_smul_left,
    conj_trivial, smul_eq_mul]
  ring

@[simp, grind =]
theorem ambientEuclideanInner_smul_right {d : ℕ} (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientEuclideanInner x (c • y) = c * ambientEuclideanInner x y := by
  rw [ambientEuclideanInner_comm, ambientEuclideanInner_smul_left, ambientEuclideanInner_comm]

/-- The Minkowski bilinear pairing on $\mathbb{R}^{d,1} \cong \mathbb{R}^d \times \mathbb{R}$,
given by $\langle (p, t), (q, s) \rangle = \langle p, q \rangle - t s$. -/
noncomputable def minkowskiInner {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ⟪x.1, y.1⟫_ℝ - x.2 * y.2

theorem minkowskiInner_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    minkowskiInner x y = ⟪x.1, y.1⟫_ℝ - x.2 * y.2 := by rfl

@[simp, grind =]
theorem minkowskiInner_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d) × ℝ) :
    minkowskiInner x x = ‖x.1‖ ^ 2 - x.2 ^ 2 := by
  rw [minkowskiInner, real_inner_self_eq_norm_sq, sq (x.2)]

theorem minkowskiInner_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner, real_inner_comm]
  ring

@[simp, grind =]
theorem minkowskiInner_smul_left {d : ℕ} (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    minkowskiInner (c • x) y = c * minkowskiInner x y := by
  simp only [minkowskiInner, Prod.smul_fst, Prod.smul_snd, inner_smul_left,
    conj_trivial, smul_eq_mul]
  ring

@[simp, grind =]
theorem minkowskiInner_smul_right {d : ℕ} (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    minkowskiInner x (c • y) = c * minkowskiInner x y := by
  rw [minkowskiInner_comm, minkowskiInner_smul_left, minkowskiInner_comm]

/-- The curvature-indexed ambient bilinear form: Euclidean when $\kappa > 0$ and Minkowski when
$\kappa \le 0$. -/
noncomputable def ambientInner {d : ℕ} (κ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if 0 < κ then ambientEuclideanInner x y else minkowskiInner x y

theorem ambientInner_def {d : ℕ} (κ : ℝ) (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientInner κ x y = if 0 < κ then ambientEuclideanInner x y else minkowskiInner x y := by rfl

theorem ambientInner_of_pos {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientInner κ x y = ambientEuclideanInner x y := by
  simp [ambientInner, hκ]

theorem ambientInner_of_not_pos {d : ℕ} {κ : ℝ} (hκ : ¬ 0 < κ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientInner κ x y = minkowskiInner x y := by
  simp [ambientInner, hκ]

theorem ambientInner_of_neg {d : ℕ} {κ : ℝ} (hκ : κ < 0)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientInner κ x y = minkowskiInner x y := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [ambientInner, this]

@[simp, grind =]
theorem ambientInner_smul_left {d : ℕ} (κ c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientInner κ (c • x) y = c * ambientInner κ x y := by
  by_cases hκ : 0 < κ <;> simp [ambientInner, hκ]

@[simp, grind =]
theorem ambientInner_smul_right {d : ℕ} (κ c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    ambientInner κ x (c • y) = c * ambientInner κ x y := by
  by_cases hκ : 0 < κ <;> simp [ambientInner, hκ]

/-- The symmetrically embedded sphere model $\mathbb{S}_\kappa^d \subset \mathbb{R}^{d+1}$ of
constant positive curvature $\kappa > 0$, defined by $\langle x, x \rangle = 1 / \kappa$. -/
def sphereModel (d : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {x | ambientEuclideanInner x x = 1 / κ}

theorem sphereModel_def (d : ℕ) (κ : ℝ) :
    sphereModel d κ = {x | ambientEuclideanInner x x = 1 / κ} := by rfl

@[simp, grind =]
theorem mem_sphereModel_iff {d : ℕ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin d) × ℝ} :
    x ∈ sphereModel d κ ↔ ‖x.1‖ ^ 2 + x.2 ^ 2 = 1 / κ := by
  simp [sphereModel]

/-- The upper-sheet hyperboloid model $\mathbb{H}_\kappa^d \subset \mathbb{R}^{d,1}$ of constant
negative curvature $\kappa < 0$, defined by $\langle x, x \rangle = 1 / \kappa$ with $x_{d+1} > 0$.
-/
def hyperboloidModel (d : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {x | minkowskiInner x x = 1 / κ ∧ 0 < x.2}

theorem hyperboloidModel_def (d : ℕ) (κ : ℝ) :
    hyperboloidModel d κ = {x | minkowskiInner x x = 1 / κ ∧ 0 < x.2} := by rfl

@[simp, grind =]
theorem mem_hyperboloidModel_iff {d : ℕ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin d) × ℝ} :
    x ∈ hyperboloidModel d κ ↔ ‖x.1‖ ^ 2 - x.2 ^ 2 = 1 / κ ∧ 0 < x.2 := by
  simp [hyperboloidModel]

/-- Unified constant-curvature model space: $\mathbb{S}_\kappa^d$ for $\kappa > 0$ and
$\mathbb{H}_\kappa^d$ for $\kappa \le 0$. -/
noncomputable def constantCurvatureModel (d : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  if 0 < κ then sphereModel d κ else hyperboloidModel d κ

theorem constantCurvatureModel_def (d : ℕ) (κ : ℝ) :
    constantCurvatureModel d κ =
      if 0 < κ then sphereModel d κ else hyperboloidModel d κ := by rfl

theorem constantCurvatureModel_of_pos (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    constantCurvatureModel d κ = sphereModel d κ := by
  simp [constantCurvatureModel, hκ]

theorem constantCurvatureModel_of_neg (d : ℕ) {κ : ℝ} (hκ : κ < 0) :
    constantCurvatureModel d κ = hyperboloidModel d κ := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [constantCurvatureModel, this]

/-! ### 2. Hyperplane $\Pi_h$, Disc $D$, and Convex Cap $C$ -/

/-- The horizontal hyperplane $\Pi_h = \{x \in \mathbb{R}^{d+1} \mid x_{d+1} = h\}$ at height $h$.
-/
def hyperplanePi (d : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {x | x.2 = h}

theorem hyperplanePi_def (d : ℕ) (h : ℝ) :
    hyperplanePi d h = {x | x.2 = h} := by rfl

@[simp, grind =]
theorem mem_hyperplanePi_iff {d : ℕ} {h : ℝ} {x : EuclideanSpace ℝ (Fin d) × ℝ} :
    x ∈ hyperplanePi d h ↔ x.2 = h := by rfl

/-- Coordinate embedding $p \mapsto (p, h)$ identifying $\mathbb{R}^d$ with the hyperplane
$\Pi_h$. -/
def toHyperplanePi {d : ℕ} (h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (p, h)

@[simp, grind =]
theorem toHyperplanePi_fst {d : ℕ} (h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (toHyperplanePi h p).1 = p := by rfl

@[simp, grind =]
theorem toHyperplanePi_snd {d : ℕ} (h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (toHyperplanePi h p).2 = h := by rfl

theorem toHyperplanePi_mem_hyperplanePi {d : ℕ} (h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    toHyperplanePi h p ∈ hyperplanePi d h := by rfl

/-- The projection disc $D \subseteq \mathbb{R}^d$ in hyperplane coordinates $p \in \mathbb{R}^d$,
defined by $\|p\|^2 + h^2 \le 1 / \kappa$ for $\kappa > 0$ and $\|p\|^2 - h^2 \le 1 / \kappa$ for
$\kappa \le 0$. -/
noncomputable def projDiscCoord (d : ℕ) (κ h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if 0 < κ then {p | ‖p‖ ^ 2 + h ^ 2 ≤ 1 / κ} else {p | ‖p‖ ^ 2 - h ^ 2 ≤ 1 / κ}

theorem projDiscCoord_def (d : ℕ) (κ h : ℝ) :
    projDiscCoord d κ h =
      if 0 < κ then {p | ‖p‖ ^ 2 + h ^ 2 ≤ 1 / κ} else {p | ‖p‖ ^ 2 - h ^ 2 ≤ 1 / κ} := by rfl

theorem mem_projDiscCoord_pos_iff {d : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ projDiscCoord d κ h ↔ ‖p‖ ^ 2 + h ^ 2 ≤ 1 / κ := by
  simp [projDiscCoord, hκ]

theorem mem_projDiscCoord_neg_iff {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ projDiscCoord d κ h ↔ ‖p‖ ^ 2 - h ^ 2 ≤ 1 / κ := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [projDiscCoord, this]

/-- The projection disc $D \subseteq \Pi_h$ in the ambient space $\mathbb{R}^d \times \mathbb{R}$.
-/
def projDisc (d : ℕ) (κ h : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {x ∈ hyperplanePi d h |
    if 0 < κ then ambientEuclideanInner x x ≤ 1 / κ else minkowskiInner x x ≤ 1 / κ}

theorem projDisc_def (d : ℕ) (κ h : ℝ) :
    projDisc d κ h =
      {x ∈ hyperplanePi d h |
        if 0 < κ then ambientEuclideanInner x x ≤ 1 / κ else minkowskiInner x x ≤ 1 / κ} := by
  rfl

@[simp, grind =]
theorem pair_mem_projDisc_iff {d : ℕ} {κ h : ℝ} {p : EuclideanSpace ℝ (Fin d)} :
    (p, h) ∈ projDisc d κ h ↔ p ∈ projDiscCoord d κ h := by
  by_cases hκ : 0 < κ <;> simp [projDisc, projDiscCoord, hκ]

/-- In positive curvature $\kappa > 0$, `projDiscCoord d κ h` is the set of points with
$\|p\|^2 \le 1 / \kappa - h^2$. -/
theorem projDiscCoord_eq_pos (d : ℕ) {κ h : ℝ} (hκ : 0 < κ) :
    projDiscCoord d κ h = {p : EuclideanSpace ℝ (Fin d) | ‖p‖ ^ 2 ≤ 1 / κ - h ^ 2} := by
  ext p
  rw [mem_projDiscCoord_pos_iff hκ, Set.mem_ofPred_eq]
  constructor <;> intro hp <;> linarith

/-- In negative curvature $\kappa < 0$, `projDiscCoord d κ h` is the set of points with
$\|p\|^2 \le h^2 - 1 / |\kappa|$. -/
theorem projDiscCoord_eq_neg (d : ℕ) {κ h : ℝ} (hκ : κ < 0) :
    projDiscCoord d κ h = {p : EuclideanSpace ℝ (Fin d) | ‖p‖ ^ 2 ≤ h ^ 2 - 1 / |κ|} := by
  ext p
  rw [mem_projDiscCoord_neg_iff hκ, Set.mem_ofPred_eq, abs_of_neg hκ]
  have h1 : 1 / (-κ) = -(1 / κ) := by ring
  rw [h1]
  constructor <;> intro hp <;> linarith

/-- Every sublevel set of $\|p\|^2$ in $\mathbb{R}^d$ is either empty (when the bound is negative)
or a closed Euclidean ball centered at the origin. -/
private theorem setOf_norm_sq_le_eq_ite (d : ℕ) (R : ℝ) :
    {p : EuclideanSpace ℝ (Fin d) | ‖p‖ ^ 2 ≤ R} =
      if 0 ≤ R then Metric.closedBall 0 (Real.sqrt R) else ∅ := by
  split_ifs with hR
  · ext p
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hp
      rw [← Real.sqrt_sq (norm_nonneg p)]
      exact Real.sqrt_le_sqrt hp
    · intro hp
      have h1 : ‖p‖ ^ 2 ≤ (Real.sqrt R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg p) hp 2
      rwa [Real.sq_sqrt hR] at h1
  · ext p
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le (not_le.mp hR) (sq_nonneg ‖p‖)

/-- The coordinate disc `projDiscCoord d κ h` is convex for all $d, \kappa, h$. -/
theorem convex_projDiscCoord (d : ℕ) (κ h : ℝ) :
    Convex ℝ (projDiscCoord d κ h) := by
  by_cases hκ : 0 < κ
  · rw [projDiscCoord_eq_pos d hκ, setOf_norm_sq_le_eq_ite]
    split_ifs
    · exact convex_closedBall 0 _
    · exact convex_empty
  · have hsub : projDiscCoord d κ h =
        {p : EuclideanSpace ℝ (Fin d) | ‖p‖ ^ 2 ≤ 1 / κ + h ^ 2} := by
      ext p
      simp only [projDiscCoord, hκ, ↓reduceIte, Set.mem_ofPred_eq, sub_le_iff_le_add]
    rw [hsub, setOf_norm_sq_le_eq_ite]
    split_ifs
    · exact convex_closedBall 0 _
    · exact convex_empty

/-- The coordinate disc `projDiscCoord d κ h` is compact for all $d, \kappa, h$. -/
theorem isCompact_projDiscCoord (d : ℕ) (κ h : ℝ) :
    IsCompact (projDiscCoord d κ h) := by
  by_cases hκ : 0 < κ
  · rw [projDiscCoord_eq_pos d hκ, setOf_norm_sq_le_eq_ite]
    split_ifs
    · exact isCompact_closedBall 0 _
    · exact isCompact_empty
  · have hsub : projDiscCoord d κ h =
        {p : EuclideanSpace ℝ (Fin d) | ‖p‖ ^ 2 ≤ 1 / κ + h ^ 2} := by
      ext p
      simp only [projDiscCoord, hκ, ↓reduceIte, Set.mem_ofPred_eq, sub_le_iff_le_add]
    rw [hsub, setOf_norm_sq_le_eq_ite]
    split_ifs
    · exact isCompact_closedBall 0 _
    · exact isCompact_empty

/-- The coordinate disc `projDiscCoord d κ h` is closed for all $d, \kappa, h$. -/
theorem isClosed_projDiscCoord (d : ℕ) (κ h : ℝ) :
    IsClosed (projDiscCoord d κ h) :=
  (isCompact_projDiscCoord d κ h).isClosed

/-- The convex cap $C$ in the constant-curvature model space:
$\mathbb{S}_\kappa^d \cap \{x \mid x_{d+1} \ge h\}$ for $\kappa > 0$, and
$\mathbb{H}_\kappa^d \cap \{x \mid x_{d+1} \le h\}$ for $\kappa \le 0$. -/
noncomputable def projCap (d : ℕ) (κ h : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  if 0 < κ then {x ∈ sphereModel d κ | h ≤ x.2} else {x ∈ hyperboloidModel d κ | x.2 ≤ h}

theorem projCap_def (d : ℕ) (κ h : ℝ) :
    projCap d κ h =
      if 0 < κ then {x ∈ sphereModel d κ | h ≤ x.2}
      else {x ∈ hyperboloidModel d κ | x.2 ≤ h} := by rfl

theorem mem_projCap_pos_iff {d : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {x : EuclideanSpace ℝ (Fin d) × ℝ} :
    x ∈ projCap d κ h ↔ (‖x.1‖ ^ 2 + x.2 ^ 2 = 1 / κ ∧ h ≤ x.2) := by
  simp [projCap, hκ]

theorem mem_projCap_neg_iff {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {x : EuclideanSpace ℝ (Fin d) × ℝ} :
    x ∈ projCap d κ h ↔ ((‖x.1‖ ^ 2 - x.2 ^ 2 = 1 / κ ∧ 0 < x.2) ∧ x.2 ≤ h) := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [projCap, this]

theorem projCap_subset_constantCurvatureModel (d : ℕ) (κ h : ℝ) :
    projCap d κ h ⊆ constantCurvatureModel d κ := by
  intro x hx
  by_cases hκ : 0 < κ
  · simp only [projCap, constantCurvatureModel, hκ, ↓reduceIte, Set.mem_ofPred_eq] at hx ⊢
    exact hx.1
  · simp only [projCap, constantCurvatureModel, hκ, ↓reduceIte, Set.mem_ofPred_eq] at hx ⊢
    exact hx.1

/-! ### 3. Radial Projection $\rho : D \to C$ and its Inverse $\rho^{-1} : C \to D$ -/

/-- The signed squared radial scale $\|p\|^2 + h^2$ (for $\kappa > 0$) or $\|p\|^2 - h^2$
(for $\kappa \le 0$) of a point $x = (p, h) \in \Pi_h$. -/
noncomputable def radialScaleSq {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < κ then ‖p‖ ^ 2 + h ^ 2 else ‖p‖ ^ 2 - h ^ 2

theorem radialScaleSq_def {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    radialScaleSq κ h p = if 0 < κ then ‖p‖ ^ 2 + h ^ 2 else ‖p‖ ^ 2 - h ^ 2 := by rfl

theorem radialScaleSq_of_pos {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    radialScaleSq κ h p = ‖p‖ ^ 2 + h ^ 2 := by
  simp [radialScaleSq, hκ]

theorem radialScaleSq_of_neg {d : ℕ} {κ : ℝ} (hκ : κ < 0) (h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    radialScaleSq κ h p = ‖p‖ ^ 2 - h ^ 2 := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [radialScaleSq, this]

@[simp, grind =]
theorem ambientInner_toHyperplanePi_self {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    ambientInner κ (p, h) (p, h) = radialScaleSq κ h p := by
  by_cases hκ : 0 < κ <;> simp [ambientInner, radialScaleSq, hκ]

/-- The radial projection $\rho : D \to C$, mapping $p \in \mathbb{R}^d$ (representing
$x = (p, h) \in \Pi_h$) to $\frac{(p, h)}{\sqrt{\kappa (\|p\|^2 \pm h^2)}}$. -/
noncomputable def radialProj {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (1 / Real.sqrt (κ * radialScaleSq κ h p)) • (p, h)

theorem radialProj_def {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    radialProj κ h p = (1 / Real.sqrt (κ * radialScaleSq κ h p)) • (p, h) := by rfl

@[simp, grind =]
theorem radialProj_fst {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (radialProj κ h p).1 = (1 / Real.sqrt (κ * radialScaleSq κ h p)) • p := by rfl

@[simp, grind =]
theorem radialProj_snd {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (radialProj κ h p).2 = h / Real.sqrt (κ * radialScaleSq κ h p) := by
  simp [radialProj, div_eq_inv_mul]

/-- The inverse radial projection $\rho^{-1} : C \to D$ in hyperplane coordinates, mapping
$y = (y_1, y_2) \in C$ to $(h / y_2) y_1 \in \mathbb{R}^d$. -/
noncomputable def radialProjInv {d : ℕ} (h : ℝ) (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (h / y.2) • y.1

theorem radialProjInv_def {d : ℕ} (h : ℝ) (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    radialProjInv h y = (h / y.2) • y.1 := by rfl

/-- In positive curvature $\kappa > 0$, any $p \in \mathrm{projDiscCoord}\ d\ \kappa\ h$ satisfies
$h^2 \le \|p\|^2 + h^2 \le 1 / \kappa$. -/
theorem norm_sq_add_sq_bounds_of_mem_projDiscCoord_pos {d : ℕ} {κ h : ℝ}
    (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    h ^ 2 ≤ ‖p‖ ^ 2 + h ^ 2 ∧ ‖p‖ ^ 2 + h ^ 2 ≤ 1 / κ := by
  rw [mem_projDiscCoord_pos_iff hκ] at hp
  exact ⟨by linarith [sq_nonneg ‖p‖], hp⟩

/-- In negative curvature $\kappa < 0$, any $p \in \mathrm{projDiscCoord}\ d\ \kappa\ h$ satisfies
$1 / |\kappa| \le h^2 - \|p\|^2 \le h^2$. -/
theorem sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg {d : ℕ} {κ h : ℝ}
    (hκ : κ < 0) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    1 / |κ| ≤ h ^ 2 - ‖p‖ ^ 2 ∧ h ^ 2 - ‖p‖ ^ 2 ≤ h ^ 2 := by
  rw [mem_projDiscCoord_neg_iff hκ] at hp
  rw [abs_of_neg hκ]
  have h1 : 1 / (-κ) = -(1 / κ) := by ring
  rw [h1]
  exact ⟨by linarith, by linarith [sq_nonneg ‖p‖]⟩

/-- For $\kappa > 0$, $0 < h$, and $p \in \mathrm{projDiscCoord}\ d\ \kappa\ h$, we have
$0 < \kappa \cdot \mathrm{radialScaleSq}\ \kappa\ h\ p \le 1$. -/
theorem mul_radialScaleSq_bounds_pos {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    0 < κ * radialScaleSq κ h p ∧ κ * radialScaleSq κ h p ≤ 1 := by
  rw [radialScaleSq_of_pos hκ]
  have hb := norm_sq_add_sq_bounds_of_mem_projDiscCoord_pos hκ hp
  have hpos : 0 < ‖p‖ ^ 2 + h ^ 2 := by positivity
  refine ⟨mul_pos hκ hpos, ?_⟩
  calc κ * (‖p‖ ^ 2 + h ^ 2) ≤ κ * (1 / κ) := mul_le_mul_of_nonneg_left hb.2 (le_of_lt hκ)
    _ = 1 := mul_one_div_cancel (ne_of_gt hκ)

/-- For $\kappa < 0$ and $p \in \mathrm{projDiscCoord}\ d\ \kappa\ h$, we have
$1 \le \kappa \cdot \mathrm{radialScaleSq}\ \kappa\ h\ p \le |\kappa| h^2$. -/
theorem mul_radialScaleSq_bounds_neg {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    1 ≤ κ * radialScaleSq κ h p ∧ κ * radialScaleSq κ h p ≤ |κ| * h ^ 2 := by
  rw [radialScaleSq_of_neg hκ]
  have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
  have habs : |κ| = -κ := abs_of_neg hκ
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have heq : κ * (‖p‖ ^ 2 - h ^ 2) = |κ| * (h ^ 2 - ‖p‖ ^ 2) := by
    rw [habs]
    ring
  rw [heq]
  refine ⟨?_, mul_le_mul_of_nonneg_left hb.2 (le_of_lt hκpos)⟩
  calc 1 = |κ| * (1 / |κ|) := (mul_one_div_cancel (ne_of_gt hκpos)).symm
    _ ≤ |κ| * (h ^ 2 - ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left hb.1 (le_of_lt hκpos)

/-- For $\kappa > 0$ and $0 < h$, the radial projection maps `projDiscCoord d κ h` into
`projCap d κ h`. -/
theorem radialProj_mem_projCap_pos {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    radialProj κ h p ∈ projCap d κ h := by
  rw [mem_projCap_pos_iff hκ]
  have hb := mul_radialScaleSq_bounds_pos hκ hh hp
  set s := Real.sqrt (κ * radialScaleSq κ h p) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hb.1
  have hs_le : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb.2
  have hs_sq : s ^ 2 = κ * (‖p‖ ^ 2 + h ^ 2) := by
    rw [Real.sq_sqrt (le_of_lt hb.1), radialScaleSq_of_pos hκ]
  have hsum_pos : 0 < ‖p‖ ^ 2 + h ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · simp only [radialProj_fst, radialProj_snd, ← hs_def, norm_smul, Real.norm_eq_abs,
      abs_one_div, abs_of_pos hs_pos]
    have hcalc : (1 / s * ‖p‖) ^ 2 + (h / s) ^ 2 = (‖p‖ ^ 2 + h ^ 2) / s ^ 2 := by ring
    rw [hcalc, hs_sq]
    field_simp [ne_of_gt hκ, ne_of_gt hsum_pos]
  · rw [radialProj_snd, ← hs_def]
    exact le_div_iff₀ hs_pos |>.mpr (by nlinarith)

/-- For $\kappa < 0$ and $0 < h$, the radial projection maps `projDiscCoord d κ h` into
`projCap d κ h`. -/
theorem radialProj_mem_projCap_neg {d : ℕ} {κ h : ℝ} (hκ : κ < 0) (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    radialProj κ h p ∈ projCap d κ h := by
  rw [mem_projCap_neg_iff hκ]
  have hb := mul_radialScaleSq_bounds_neg hκ hp
  set s := Real.sqrt (κ * radialScaleSq κ h p) with hs_def
  have hs_ge : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb.1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
  have hs_sq : s ^ 2 = κ * (‖p‖ ^ 2 - h ^ 2) := by
    rw [Real.sq_sqrt (by linarith), radialScaleSq_of_neg hκ]
  have hdiff_ne : ‖p‖ ^ 2 - h ^ 2 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hs_sq
    linarith [sq_pos_of_pos hs_pos]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [radialProj_fst, radialProj_snd, ← hs_def, norm_smul, Real.norm_eq_abs,
      abs_one_div, abs_of_pos hs_pos]
    have hcalc : (1 / s * ‖p‖) ^ 2 - (h / s) ^ 2 = (‖p‖ ^ 2 - h ^ 2) / s ^ 2 := by ring
    rw [hcalc, hs_sq]
    field_simp [ne_of_lt hκ, hdiff_ne]
  · rw [radialProj_snd, ← hs_def]
    exact div_pos hh hs_pos
  · rw [radialProj_snd, ← hs_def]
    exact div_le_iff₀ hs_pos |>.mpr (by nlinarith)

/-- Unified theorem: under admissible curvature and height, `radialProj κ h` maps
`projDiscCoord d κ h` into `projCap d κ h`. -/
theorem radialProj_mem_projCap {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    radialProj κ h p ∈ projCap d κ h := by
  rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, hh⟩
  · exact radialProj_mem_projCap_pos hκ hh hp
  · have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
    have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh
    exact radialProj_mem_projCap_neg hκ hhpos hp

/-- For $\kappa > 0$ and $0 < h$, the inverse radial projection maps `projCap d κ h` into
`projDiscCoord d κ h`. -/
theorem radialProjInv_mem_projDiscCoord_pos {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin d) × ℝ} (hy : y ∈ projCap d κ h) :
    radialProjInv h y ∈ projDiscCoord d κ h := by
  rw [mem_projCap_pos_iff hκ] at hy
  rw [mem_projDiscCoord_pos_iff hκ]
  have hy2_pos : 0 < y.2 := lt_of_lt_of_le hh hy.2
  simp only [radialProjInv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hy2_pos)]
  have hcalc : (h / y.2 * ‖y.1‖) ^ 2 + h ^ 2 = (h / y.2) ^ 2 * (‖y.1‖ ^ 2 + y.2 ^ 2) := by
    field_simp [ne_of_gt hy2_pos]
  rw [hcalc, hy.1]
  have hdiv_le : h / y.2 ≤ 1 := (div_le_one hy2_pos).mpr hy.2
  have hsq_le : (h / y.2) ^ 2 ≤ 1 := by
    nlinarith [div_pos hh hy2_pos]
  calc (h / y.2) ^ 2 * (1 / κ) ≤ 1 * (1 / κ) :=
      mul_le_mul_of_nonneg_right hsq_le (by positivity)
    _ = 1 / κ := one_mul _

/-- For $\kappa < 0$ and $0 < h$, the inverse radial projection maps `projCap d κ h` into
`projDiscCoord d κ h`. -/
theorem radialProjInv_mem_projDiscCoord_neg {d : ℕ} {κ h : ℝ} (hκ : κ < 0) (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin d) × ℝ} (hy : y ∈ projCap d κ h) :
    radialProjInv h y ∈ projDiscCoord d κ h := by
  rw [mem_projCap_neg_iff hκ] at hy
  rw [mem_projDiscCoord_neg_iff hκ]
  have hy2_pos : 0 < y.2 := hy.1.2
  simp only [radialProjInv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hy2_pos)]
  have hcalc : (h / y.2 * ‖y.1‖) ^ 2 - h ^ 2 = (h / y.2) ^ 2 * (‖y.1‖ ^ 2 - y.2 ^ 2) := by
    field_simp [ne_of_gt hy2_pos]
  rw [hcalc, hy.1.1]
  have hdiv_ge : 1 ≤ h / y.2 := (one_le_div hy2_pos).mpr hy.2
  have hsq_ge : 1 ≤ (h / y.2) ^ 2 := by nlinarith
  have hκinv_neg : 1 / κ < 0 := one_div_neg.mpr hκ
  nlinarith

/-- Unified theorem: under admissible curvature and height, `radialProjInv h` maps
`projCap d κ h` into `projDiscCoord d κ h`. -/
theorem radialProjInv_mem_projDiscCoord {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {y : EuclideanSpace ℝ (Fin d) × ℝ} (hy : y ∈ projCap d κ h) :
    radialProjInv h y ∈ projDiscCoord d κ h := by
  rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, hh⟩
  · exact radialProjInv_mem_projDiscCoord_pos hκ hh hy
  · have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
    have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh
    exact radialProjInv_mem_projDiscCoord_neg hκ hhpos hy

/-- Left inverse identity $\rho^{-1}(\rho(p)) = p$ whenever $h \ne 0$ and
$\kappa \cdot \mathrm{radialScaleSq}\ \kappa\ h\ p > 0$. -/
theorem radialProjInv_radialProj_of_pos {d : ℕ} {κ h : ℝ} (hh : h ≠ 0)
    {p : EuclideanSpace ℝ (Fin d)} (hs : 0 < κ * radialScaleSq κ h p) :
    radialProjInv h (radialProj κ h p) = p := by
  have hsqrt : Real.sqrt (κ * radialScaleSq κ h p) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hs)
  simp only [radialProjInv, radialProj_fst, radialProj_snd, smul_smul]
  have hscalar : h / (h / Real.sqrt (κ * radialScaleSq κ h p)) *
      (1 / Real.sqrt (κ * radialScaleSq κ h p)) = 1 := by
    field_simp [hh, hsqrt]
  rw [hscalar, one_smul]

/-- Left inverse identity $\rho^{-1}(\rho(p)) = p$ on `projDiscCoord d κ h` under admissible
curvature and height. -/
theorem radialProjInv_radialProj {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    radialProjInv h (radialProj κ h p) = p := by
  rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, hh⟩
  · exact radialProjInv_radialProj_of_pos (ne_of_gt hh)
      (mul_radialScaleSq_bounds_pos hκ hh hp).1
  · have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
    have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh
    have hb := (mul_radialScaleSq_bounds_neg hκ hp).1
    exact radialProjInv_radialProj_of_pos (ne_of_gt hhpos) (lt_of_lt_of_le zero_lt_one hb)

/-- Right inverse identity $\rho(\rho^{-1}(y)) = y$ on `projCap d κ h` under admissible curvature
and height. -/
theorem radialProj_radialProjInv {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {y : EuclideanSpace ℝ (Fin d) × ℝ} (hy : y ∈ projCap d κ h) :
    radialProj κ h (radialProjInv h y) = y := by
  have hh : 0 < h := by
    rcases hadm with ⟨_, hh⟩ | ⟨hκ, hh⟩
    · exact hh
    · have : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
      exact lt_of_lt_of_le (by positivity) hh
  have hy2_pos : 0 < y.2 := by
    rcases hadm with ⟨hκ, _⟩ | ⟨hκ, _⟩
    · rw [mem_projCap_pos_iff hκ] at hy
      exact lt_of_lt_of_le hh hy.2
    · rw [mem_projCap_neg_iff hκ] at hy
      exact hy.1.2
  have hscale : κ * radialScaleSq κ h (radialProjInv h y) = (h / y.2) ^ 2 := by
    rcases hadm with ⟨hκ, _⟩ | ⟨hκ, _⟩
    · rw [mem_projCap_pos_iff hκ] at hy
      rw [radialScaleSq_of_pos hκ]
      simp only [radialProjInv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hy2_pos)]
      have hcalc : (h / y.2 * ‖y.1‖) ^ 2 + h ^ 2 = (h / y.2) ^ 2 * (‖y.1‖ ^ 2 + y.2 ^ 2) := by
        field_simp [ne_of_gt hy2_pos]
      rw [hcalc, hy.1]
      field_simp [ne_of_gt hκ]
    · rw [mem_projCap_neg_iff hκ] at hy
      rw [radialScaleSq_of_neg hκ]
      simp only [radialProjInv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hy2_pos)]
      have hcalc : (h / y.2 * ‖y.1‖) ^ 2 - h ^ 2 = (h / y.2) ^ 2 * (‖y.1‖ ^ 2 - y.2 ^ 2) := by
        field_simp [ne_of_gt hy2_pos]
      rw [hcalc, hy.1.1]
      field_simp [ne_of_lt hκ]
  have hsqrt : Real.sqrt (κ * radialScaleSq κ h (radialProjInv h y)) = h / y.2 := by
    rw [hscale, Real.sqrt_sq (le_of_lt (div_pos hh hy2_pos))]
  apply Prod.ext
  · rw [radialProj_fst, hsqrt, radialProjInv, smul_smul]
    have h1 : 1 / (h / y.2) * (h / y.2) = 1 :=
      one_div_mul_cancel (ne_of_gt (div_pos hh hy2_pos))
    rw [h1, one_smul]
  · rw [radialProj_snd, hsqrt]
    field_simp [ne_of_gt hh, ne_of_gt hy2_pos]

/-- The radial projection $\rho$ restricts to a bijection between `projDiscCoord d κ h` and
`projCap d κ h`. -/
theorem bijOn_radialProj {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h)) :
    Set.BijOn (radialProj κ h) (projDiscCoord d κ h) (projCap d κ h) := by
  refine ⟨fun p hp ↦ radialProj_mem_projCap hadm hp, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg (radialProjInv h) heq
    rwa [radialProjInv_radialProj hadm hp₁, radialProjInv_radialProj hadm hp₂] at h1
  · intro y hy
    exact ⟨radialProjInv h y, radialProjInv_mem_projDiscCoord hadm hy,
      radialProj_radialProjInv hadm hy⟩

/-- On the boundary $\partial D = \{p \mid \kappa \cdot \mathrm{radialScaleSq}\ \kappa\ h\ p = 1\}$
(where $\Pi_h$ intersects the model space $\mathbb{S}_\kappa^d$ or $\mathbb{H}_\kappa^d$), the
radial projection is the identity coordinate embedding $p \mapsto (p, h)$. -/
theorem radialProj_eq_self_of_mem_boundary {d : ℕ} {κ h : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} (hbd : κ * radialScaleSq κ h p = 1) :
    radialProj κ h p = (p, h) := by
  simp [radialProj, hbd]

/-- For positive curvature $\kappa > 0$, any point $p$ on the boundary of $D$ (satisfying
$\|p\|^2 + h^2 = 1 / \kappa$) has Euclidean distance $1 / \sqrt{\kappa}$ from the origin in
$\mathbb{R}^{d+1}$, and $\sqrt{\kappa} h = \frac{h}{1 / \sqrt{\kappa}}$ is the cosine of the
cone half-angle $\arccos(\sqrt{\kappa} h)$ when $0 \le h \le 1 / \sqrt{\kappa}$. -/
theorem remark_boundary_dist_and_cone_angle_pos {d : ℕ} {κ h : ℝ}
    (hκ : 0 < κ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / Real.sqrt κ)
    {p : EuclideanSpace ℝ (Fin d)} (hbd : ‖p‖ ^ 2 + h ^ 2 = 1 / κ) :
    Real.sqrt (ambientEuclideanInner (p, h) (p, h)) = 1 / Real.sqrt κ ∧
      h / (1 / Real.sqrt |κ|) = Real.sqrt κ * h ∧
      Real.cos (Real.arccos (Real.sqrt κ * h)) = Real.sqrt κ * h := by
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  refine ⟨?_, ?_, ?_⟩
  · rw [ambientEuclideanInner_self, hbd, Real.sqrt_div zero_le_one, Real.sqrt_one]
  · rw [abs_of_pos hκ, one_div, div_inv_eq_mul, mul_comm]
  · apply Real.cos_arccos
    · linarith [mul_nonneg (le_of_lt hsqrt_pos) hh0]
    · calc Real.sqrt κ * h ≤ Real.sqrt κ * (1 / Real.sqrt κ) :=
          mul_le_mul_of_nonneg_left hh1 (le_of_lt hsqrt_pos)
        _ = 1 := mul_one_div_cancel (ne_of_gt hsqrt_pos)

/-- Radial projection maps any convex combination $(1 - t) p + t q$ in `projDiscCoord d κ h`
into the positive-cone linear span $\{\alpha \rho(p) + \beta \rho(q) \mid \alpha, \beta \ge 0\}$
determined by $\rho(p)$ and $\rho(q)$ (the two-dimensional plane through the origin intersecting
the model space in the geodesic segment from $\rho(p)$ to $\rho(q)$). -/
theorem radialProj_segment_mem_cone {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ projDiscCoord d κ h) (hq : q ∈ projDiscCoord d κ h)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ),
      radialProj κ h ((1 - t) • p + t • q) =
        α • radialProj κ h p + β • radialProj κ h q := by
  have hptq : (1 - t) • p + t • q ∈ projDiscCoord d κ h :=
    (convex_projDiscCoord d κ h) hp hq (by linarith) ht0 (by ring)
  have hpos_of_mem : ∀ r ∈ projDiscCoord d κ h, 0 < κ * radialScaleSq κ h r := by
    intro r hr
    rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, _⟩
    · exact (mul_radialScaleSq_bounds_pos hκ hh hr).1
    · exact lt_of_lt_of_le zero_lt_one (mul_radialScaleSq_bounds_neg hκ hr).1
  set sp := Real.sqrt (κ * radialScaleSq κ h p) with hsp_def
  set sq := Real.sqrt (κ * radialScaleSq κ h q) with hsq_def
  set st := Real.sqrt (κ * radialScaleSq κ h ((1 - t) • p + t • q)) with hst_def
  have hsp : 0 < sp := Real.sqrt_pos.mpr (hpos_of_mem p hp)
  have hsq : 0 < sq := Real.sqrt_pos.mpr (hpos_of_mem q hq)
  have hst : 0 < st := Real.sqrt_pos.mpr (hpos_of_mem _ hptq)
  refine ⟨(1 - t) * sp / st, by positivity, t * sq / st, by positivity, ?_⟩
  apply Prod.ext
  · simp only [radialProj_fst, ← hsp_def, ← hsq_def, ← hst_def, Prod.fst_add,
      Prod.smul_fst, smul_add, smul_smul]
    have h1 : 1 / st * (1 - t) = (1 - t) * sp / st * (1 / sp) := by
      field_simp [ne_of_gt hsp, ne_of_gt hst]
    have h2 : 1 / st * t = t * sq / st * (1 / sq) := by
      field_simp [ne_of_gt hsq, ne_of_gt hst]
    rw [h1, h2]
  · simp only [radialProj_snd, ← hsp_def, ← hsq_def, ← hst_def, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul]
    field_simp [ne_of_gt hsp, ne_of_gt hsq, ne_of_gt hst]
    ring

/-! ### 4. Coordinate Partial Derivatives $\partial_i \rho$ and Induced Metric Tensor $g_{ij}$ -/

/-- The $i$-th coordinate partial derivative
$\partial_i \rho(p, h) = \frac{\partial \rho}{\partial p_i}(p, h)$ of the radial projection at
$x = (p, h) \in D$. -/
noncomputable def radialProjPartial {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) : EuclideanSpace ℝ (Fin d) × ℝ :=
  if 0 < κ then
    (1 / (Real.sqrt κ * (‖p‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))) •
      ((‖p‖ ^ 2 + h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h))
  else
    (-1 / (Real.sqrt |κ| * (-‖p‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))) •
      ((‖p‖ ^ 2 - h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h))

theorem radialProjPartial_def {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    radialProjPartial κ h p i =
      if 0 < κ then
        (1 / (Real.sqrt κ * (‖p‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))) •
          ((‖p‖ ^ 2 + h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h))
      else
        (-1 / (Real.sqrt |κ| * (-‖p‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))) •
          ((‖p‖ ^ 2 - h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h)) := by
  rfl

theorem radialProjPartial_of_pos {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    radialProjPartial κ h p i =
      (1 / (Real.sqrt κ * (‖p‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))) •
        ((‖p‖ ^ 2 + h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h)) := by
  simp [radialProjPartial, hκ]

theorem radialProjPartial_of_neg {d : ℕ} {κ : ℝ} (hκ : κ < 0) (h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    radialProjPartial κ h p i =
      (-1 / (Real.sqrt |κ| * (-‖p‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))) •
        ((‖p‖ ^ 2 - h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h)) := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [radialProjPartial, this]

private theorem rpow_three_halves_eq {s : ℝ} (hs : 0 < s) :
    s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
  have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by ring
  rw [h32, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]

private theorem sq_rpow_three_halves {s : ℝ} (hs : 0 < s) :
    (s ^ ((3 : ℝ) / 2)) ^ 2 = s ^ 3 := by
  rw [rpow_three_halves_eq hs]
  have h1 : (s * Real.sqrt s) ^ 2 = s ^ 2 * (Real.sqrt s) ^ 2 := by ring
  rw [h1, Real.sq_sqrt (le_of_lt hs)]
  ring

private theorem inner_single_one_right {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪p, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = p.ofLp i := by
  rw [EuclideanSpace.inner_single_right]
  simp

private theorem inner_single_one_left {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ), p⟫_ℝ = p.ofLp i := by
  rw [EuclideanSpace.inner_single_left]
  simp

private theorem single_ofLp_apply {d : ℕ} (i j : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)).ofLp j = if i = j then 1 else 0 := by
  rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- The continuous linear map representing the Fréchet derivative of `radialProj κ h` at $p$. -/
noncomputable def radialProjFDerivCLM {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
  (1 / Real.sqrt (κ * radialScaleSq κ h p)) •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0 -
  ((κ / ((κ * radialScaleSq κ h p) * Real.sqrt (κ * radialScaleSq κ h p))) •
    innerSL ℝ p).smulRight (p, h)

/-- At any point $p$ with $\kappa \cdot \mathrm{radialScaleSq}\ \kappa\ h\ p > 0$, the radial
projection `radialProj κ h` is Fréchet differentiable with derivative
`radialProjFDerivCLM κ h p`. -/
theorem hasFDerivAt_radialProj {d : ℕ} {κ h : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hs : 0 < κ * radialScaleSq κ h p) :
    HasFDerivAt (radialProj κ h) (radialProjFDerivCLM κ h p) p := by
  have hnorm_sq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ ‖q‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ p) p :=
    (hasFDerivAt_id p).norm_sq
  have hscale : HasFDerivAt (radialScaleSq κ h) ((2 : ℕ) • innerSL ℝ p) p := by
    by_cases hκ : 0 < κ
    · have heq : (radialScaleSq κ h : EuclideanSpace ℝ (Fin d) → ℝ) = fun q ↦ ‖q‖ ^ 2 + h ^ 2 := by
        ext q
        exact radialScaleSq_of_pos hκ h q
      rw [heq]
      simpa using hnorm_sq.add_const (h ^ 2)
    · have heq : (radialScaleSq κ h : EuclideanSpace ℝ (Fin d) → ℝ) = fun q ↦ ‖q‖ ^ 2 - h ^ 2 := by
        ext q
        simp [radialScaleSq, hκ]
      rw [heq]
      simpa using hnorm_sq.sub_const (h ^ 2)
  have hmul : HasFDerivAt (fun q ↦ κ * radialScaleSq κ h q)
      (κ • ((2 : ℕ) • innerSL ℝ p)) p :=
    hscale.const_mul κ
  set u := κ * radialScaleSq κ h p with hu_def
  have hsqrt_u : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u :=
    Real.hasDerivAt_sqrt (ne_of_gt hs)
  have hsqrt_comp : HasFDerivAt (fun q ↦ Real.sqrt (κ * radialScaleSq κ h q))
      ((1 / (2 * Real.sqrt u)) • (κ • ((2 : ℕ) • innerSL ℝ p))) p :=
    hsqrt_u.comp_hasFDerivAt p hmul
  have hsqrt_ne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / (Real.sqrt u) ^ 2) (Real.sqrt u) := by
    simpa [one_div, neg_div] using hasDerivAt_inv hsqrt_ne
  have hscalar : HasFDerivAt (fun q ↦ 1 / Real.sqrt (κ * radialScaleSq κ h q))
      ((-1 / (Real.sqrt u) ^ 2) • ((1 / (2 * Real.sqrt u)) • (κ • ((2 : ℕ) • innerSL ℝ p)))) p :=
    hinv.comp_hasFDerivAt p hsqrt_comp
  have hpair : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ (q, h))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const h p)
  have hprod : HasFDerivAt (radialProj κ h)
      ((1 / Real.sqrt u) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0 +
        ((-1 / (Real.sqrt u) ^ 2) •
          ((1 / (2 * Real.sqrt u)) • (κ • ((2 : ℕ) • innerSL ℝ p)))).smulRight (p, h)) p :=
    hscalar.smul hpair
  have hfderiv_eq : radialProjFDerivCLM κ h p =
      (1 / Real.sqrt u) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0 +
        ((-1 / (Real.sqrt u) ^ 2) •
          ((1 / (2 * Real.sqrt u)) • (κ • ((2 : ℕ) • innerSL ℝ p)))).smulRight (p, h) := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
    · simp only [radialProjFDerivCLM, ← hu_def, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, innerSL_apply_apply,
        Real.sq_sqrt (le_of_lt hs), Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, smul_smul]
      have hu_ne : u ≠ 0 := ne_of_gt hs
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp [hu_ne, hsqrt_ne]
    · simp only [radialProjFDerivCLM, ← hu_def, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, innerSL_apply_apply,
        Real.sq_sqrt (le_of_lt hs), Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_zero, zero_add]
      have hu_ne : u ≠ 0 := ne_of_gt hs
      field_simp [hu_ne, hsqrt_ne]
      ring
  rw [hfderiv_eq]
  exact hprod

/-- Evaluating the Fréchet derivative of `radialProj κ h` at $p$ on the $i$-th standard basis
vector $e_i$ recovers `radialProjPartial κ h p i`. -/
theorem radialProjFDerivCLM_apply_single {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) (i : Fin d) :
    radialProjFDerivCLM κ h p (EuclideanSpace.single i (1 : ℝ)) =
      radialProjPartial κ h p i := by
  simp only [radialProjFDerivCLM, sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply, innerSL_apply_apply, smul_eq_mul, inner_single_one_right]
  rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, _⟩
  · rw [radialProjPartial_of_pos hκ, radialScaleSq_of_pos hκ]
    set S := ‖p‖ ^ 2 + h ^ 2 with hS_def
    have hS : 0 < S := by positivity
    rw [rpow_three_halves_eq hS, Real.sqrt_mul (le_of_lt hκ)]
    have hsqrtκ : Real.sqrt κ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hκ)
    have hsqrtS : Real.sqrt S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
    have hS_ne : S ≠ 0 := ne_of_gt hS
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    rw [smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1
      field_simp [hsqrtκ, hsqrtS, hS_ne]
    · congr 1
      have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt (le_of_lt hκ)
      field_simp [hsqrtκ, hsqrtS, hS_ne, hκ_ne]
  · rw [radialProjPartial_of_neg hκ, radialScaleSq_of_neg hκ]
    set S := -‖p‖ ^ 2 + h ^ 2 with hS_def
    have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
    have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
    have hS : 0 < S := by
      have : 0 < 1 / |κ| := by positivity
      linarith [hb.1]
    have hκS : κ * (‖p‖ ^ 2 - h ^ 2) = |κ| * S := by
      rw [abs_of_neg hκ, hS_def]
      ring
    rw [hκS, rpow_three_halves_eq hS, Real.sqrt_mul (le_of_lt hκpos)]
    have hsqrtκ : Real.sqrt |κ| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hκpos)
    have hsqrtS : Real.sqrt S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
    have hS_ne : S ≠ 0 := ne_of_gt hS
    have hκabs_ne : |κ| ≠ 0 := ne_of_gt hκpos
    have hdiff : ‖p‖ ^ 2 - h ^ 2 = -S := by
      rw [hS_def]
      ring
    rw [hdiff, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1
      field_simp [hsqrtκ, hsqrtS, hS_ne]
    · congr 1
      have habs : κ * p.ofLp i = -(|κ| * p.ofLp i) := by
        rw [abs_of_neg hκ]
        ring
      field_simp [hsqrtκ, hsqrtS, hS_ne, hκabs_ne]
      exact habs

/-- The partial derivative `fderiv ℝ (radialProj κ h) p (EuclideanSpace.single i 1)` equals
`radialProjPartial κ h p i`. -/
theorem fderiv_radialProj_apply_single {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) (i : Fin d) :
    fderiv ℝ (radialProj κ h) p (EuclideanSpace.single i (1 : ℝ)) =
      radialProjPartial κ h p i := by
  have hs : 0 < κ * radialScaleSq κ h p := by
    rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, _⟩
    · exact (mul_radialScaleSq_bounds_pos hκ hh hp).1
    · exact lt_of_lt_of_le zero_lt_one (mul_radialScaleSq_bounds_neg hκ hp).1
  rw [(hasFDerivAt_radialProj hs).fderiv, radialProjFDerivCLM_apply_single hadm hp i]

/-- The induced Riemannian metric tensor $(g_{ij})$ of the radial projection at $p \in D$, defined
by $g_{ij} = \langle \partial_i \rho(p, h), \partial_j \rho(p, h) \rangle$. -/
noncomputable def radialMetricMatrix {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ambientInner κ (radialProjPartial κ h p i) (radialProjPartial κ h p j)

theorem radialMetricMatrix_def {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    radialMetricMatrix κ h p =
      Matrix.of fun i j ↦
        ambientInner κ (radialProjPartial κ h p i) (radialProjPartial κ h p j) := by rfl

@[simp, grind =]
theorem radialMetricMatrix_apply {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    radialMetricMatrix κ h p i j =
      ambientInner κ (radialProjPartial κ h p i) (radialProjPartial κ h p j) := by rfl

/-- Closed-form entrywise formula for the induced Riemannian metric tensor $g_{ij}$ in positive
curvature $\kappa > 0$:
$$g_{ij} = \frac{1}{\kappa (\|p\|^2 + h^2)^2} \left((\|p\|^2 + h^2)\delta_{ij} - p_i p_j\right).$$
-/
theorem radialMetricMatrix_apply_pos {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    radialMetricMatrix κ h p i j =
      (1 / (κ * (‖p‖ ^ 2 + h ^ 2) ^ 2)) *
        ((‖p‖ ^ 2 + h ^ 2) * (if i = j then 1 else 0) - p i * p j) := by
  rw [radialMetricMatrix_apply, ambientInner_of_pos hκ, radialProjPartial_of_pos hκ,
    radialProjPartial_of_pos hκ, ambientEuclideanInner_smul_left,
    ambientEuclideanInner_smul_right]
  set S := ‖p‖ ^ 2 + h ^ 2 with hS_def
  have hS : 0 < S := by positivity
  have hinner : ambientEuclideanInner
      (S • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h))
      (S • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) - p j • (p, h)) =
      S * (S * (if i = j then 1 else 0) - p i * p j) := by
    simp only [ambientEuclideanInner, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub,
      Prod.smul_snd, smul_eq_mul, mul_zero, zero_sub, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial, inner_single_one_left,
      inner_single_one_right, single_ofLp_apply, real_inner_self_eq_norm_sq]
    have hnorm : ‖p‖ ^ 2 = S - h ^ 2 := by
      rw [hS_def]
      ring
    rw [hnorm]
    ring
  rw [hinner]
  have hdenom : (1 / (Real.sqrt κ * S ^ ((3 : ℝ) / 2))) *
      ((1 / (Real.sqrt κ * S ^ ((3 : ℝ) / 2))) *
        (S * (S * (if i = j then 1 else 0) - p i * p j))) =
      (S / ((Real.sqrt κ) ^ 2 * (S ^ ((3 : ℝ) / 2)) ^ 2)) *
        (S * (if i = j then 1 else 0) - p i * p j) := by
    ring
  rw [hdenom, Real.sq_sqrt (le_of_lt hκ), sq_rpow_three_halves hS]
  have hS_ne : S ≠ 0 := ne_of_gt hS
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  field_simp [hS_ne, hκ_ne]

/-- Matrix form of the induced Riemannian metric tensor $(g_{ij})$ in positive curvature
$\kappa > 0$:
$$(g_{ij}) = \frac{1}{\kappa (\|p\|^2 + h^2)^2} \left((\|p\|^2 + h^2) I - p p^T\right).$$ -/
theorem radialMetricMatrix_eq_pos {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (p : EuclideanSpace ℝ (Fin d)) :
    radialMetricMatrix κ h p =
      (1 / (κ * (‖p‖ ^ 2 + h ^ 2) ^ 2)) •
        ((‖p‖ ^ 2 + h ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec p p) := by
  ext i j
  rw [radialMetricMatrix_apply_pos hκ hh]
  simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Closed-form entrywise formula for the induced Riemannian metric tensor $g_{ij}$ in negative
curvature $\kappa < 0$:
$$g_{ij} = \frac{-1}{|\kappa| (-\|p\|^2 + h^2)^2}
  \left((\|p\|^2 - h^2)\delta_{ij} - p_i p_j\right).$$ -/
theorem radialMetricMatrix_apply_neg {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) (i j : Fin d) :
    radialMetricMatrix κ h p i j =
      (-1 / (|κ| * (-‖p‖ ^ 2 + h ^ 2) ^ 2)) *
        ((‖p‖ ^ 2 - h ^ 2) * (if i = j then 1 else 0) - p i * p j) := by
  rw [radialMetricMatrix_apply, ambientInner_of_neg hκ, radialProjPartial_of_neg hκ,
    radialProjPartial_of_neg hκ, minkowskiInner_smul_left, minkowskiInner_smul_right]
  set S := -‖p‖ ^ 2 + h ^ 2 with hS_def
  have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hS : 0 < S := by
    have : 0 < 1 / |κ| := by positivity
    linarith [hb.1]
  have hinner : minkowskiInner
      ((‖p‖ ^ 2 - h ^ 2) • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) - p i • (p, h))
      ((‖p‖ ^ 2 - h ^ 2) • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) - p j • (p, h)) =
      -S * ((‖p‖ ^ 2 - h ^ 2) * (if i = j then 1 else 0) - p i * p j) := by
    simp only [minkowskiInner, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub,
      Prod.smul_snd, smul_eq_mul, mul_zero, zero_sub, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial, inner_single_one_left,
      inner_single_one_right, single_ofLp_apply, real_inner_self_eq_norm_sq]
    rw [hS_def]
    ring
  rw [hinner]
  have hdenom : (-1 / (Real.sqrt |κ| * S ^ ((3 : ℝ) / 2))) *
      ((-1 / (Real.sqrt |κ| * S ^ ((3 : ℝ) / 2))) *
        (-S * ((‖p‖ ^ 2 - h ^ 2) * (if i = j then 1 else 0) - p i * p j))) =
      (-S / ((Real.sqrt |κ|) ^ 2 * (S ^ ((3 : ℝ) / 2)) ^ 2)) *
        ((‖p‖ ^ 2 - h ^ 2) * (if i = j then 1 else 0) - p i * p j) := by
    ring
  rw [hdenom, Real.sq_sqrt (le_of_lt hκpos), sq_rpow_three_halves hS]
  have hS_ne : S ≠ 0 := ne_of_gt hS
  have hκ_ne : |κ| ≠ 0 := ne_of_gt hκpos
  field_simp [hS_ne, hκ_ne]

/-- Matrix form of the induced Riemannian metric tensor $(g_{ij})$ in negative curvature
$\kappa < 0$:
$$(g_{ij}) = \frac{1}{|\kappa| (h^2 - \|p\|^2)^2} \left((h^2 - \|p\|^2) I + p p^T\right).$$ -/
theorem radialMetricMatrix_eq_neg {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    radialMetricMatrix κ h p =
      (1 / (|κ| * (h ^ 2 - ‖p‖ ^ 2) ^ 2)) •
        ((h ^ 2 - ‖p‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec p p) := by
  ext i j
  rw [radialMetricMatrix_apply_neg hκ hp]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

end Papers.arxiv_2607_06801
