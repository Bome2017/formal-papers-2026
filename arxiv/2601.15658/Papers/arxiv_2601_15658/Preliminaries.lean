module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiswarya T, Srijanani Anurag Prasad,
   "Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
   Interpolation Function", arXiv:2601.15658, https://arxiv.org/abs/2601.15658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Topology.FixedPoint.Edelstein
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Preliminaries on Generalized Contractions, Iterated Function Systems, and Box Dimension

Formalization of Section 2 (, lines 85–130) of Aiswarya T and Srijanani Anurag
Prasad, *Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
Interpolation Function* (`arXiv:2601.15658v1`).

We treat:
1. Banach contractions (`Papers.arxiv_2601_15658.IsBanachContraction`), the bridge to Mathlib's
   `ContractingWith` and `IsEdelsteinContractive`, and the Banach fixed-point theorem
   (`Papers.arxiv_2601_15658.IsBanachContraction.existsUnique_fixedPt`), together with positive
   and negative witnesses on $\mathbb{R}$.
2. Edelstein contractions (`IsEdelsteinContractive`) on compact metric spaces
   (`Papers.arxiv_2601_15658.existsUnique_eq_of_isEdelsteinContractive`), together with explicit
   nonlinear non-Banach Edelstein contractions on $\mathbb{R}$
   (`Papers.arxiv_2601_15658.realEdelsteinMap`) and $[0, 1]$
   (`Papers.arxiv_2601_15658.compactEdelsteinMap`).
3. Iterated function system attractors (`Papers.arxiv_2601_15658.IsIFSAttractor`) on
   `TopologicalSpace.NonemptyCompacts X`, strict Hausdorff contractivity of the Hutchinson
   operator for finite nonempty families of Edelstein contractions
   (`Papers.arxiv_2601_15658.isEdelsteinContractive_hutchinsonOp`), and existence/uniqueness plus
   orbit convergence of the attractor (`Papers.arxiv_2601_15658.edelsteinIFSAttractor`,
   `Papers.arxiv_2601_15658.existsUnique_attractor_of_isEdelsteinContractive`,
   `Papers.arxiv_2601_15658.tendsto_iterate_hutchinsonOp_of_isEdelsteinContractive`).
4. Mesh-cube upper box-counting dimension on $\mathbb{R}^n$ (`Fin n → ℝ` with the supremum
   metric): closed $\varepsilon$-mesh cubes (`Papers.arxiv_2601_15658.meshCube`), intersection
   counts (`Papers.arxiv_2601_15658.meshCubeCount`), extended and real upper mesh box dimensions
   (`Papers.arxiv_2601_15658.eMeshUpperBoxDim`, `Papers.arxiv_2601_15658.meshUpperBoxDim`),
   two-sided comparison bounds with `Metric.diamCoveringNumber`, exact equivalence with
   `Metric.eUpperBoxDim` / `Metric.realUpperBoxDim` on every bounded subset, and planar graph
   comparison (`Papers.arxiv_2601_15658.planarGraphVec`,
   `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec`).

## Main declarations

- `Papers.arxiv_2601_15658.IsBanachContraction`,
  `Papers.arxiv_2601_15658.isBanachContraction_def`,
  `Papers.arxiv_2601_15658.isBanachContraction_iff`,
  `Papers.arxiv_2601_15658.isBanachContraction_iff_exists_contractingWith`,
  `Papers.arxiv_2601_15658.IsBanachContraction.isEdelsteinContractive`,
  `Papers.arxiv_2601_15658.IsBanachContraction.existsUnique_fixedPt`: Banach contractions and
  fixed points.
- `Papers.arxiv_2601_15658.existsUnique_eq_of_isEdelsteinContractive`,
  `Papers.arxiv_2601_15658.realEdelsteinMap`,
  `Papers.arxiv_2601_15658.isEdelsteinContractive_realEdelsteinMap`,
  `Papers.arxiv_2601_15658.not_isBanachContraction_realEdelsteinMap`,
  `Papers.arxiv_2601_15658.compactEdelsteinMap`,
  `Papers.arxiv_2601_15658.isEdelsteinContractive_compactEdelsteinMap`,
  `Papers.arxiv_2601_15658.not_isBanachContraction_compactEdelsteinMap`: Edelstein fixed-point
  theorem and nonlinear non-Banach separating witnesses.
- `Papers.arxiv_2601_15658.IsIFSAttractor`, `Papers.arxiv_2601_15658.isIFSAttractor_def`,
  `Papers.arxiv_2601_15658.isIFSAttractor_iff`,
  `Papers.arxiv_2601_15658.isEdelsteinContractive_hutchinsonOp`,
  `Papers.arxiv_2601_15658.edelsteinIFSAttractor`,
  `Papers.arxiv_2601_15658.isIFSAttractor_edelsteinIFSAttractor`,
  `Papers.arxiv_2601_15658.existsUnique_attractor_of_isEdelsteinContractive`,
  `Papers.arxiv_2601_15658.tendsto_iterate_hutchinsonOp_of_isEdelsteinContractive`: Edelstein IFS
  attractors.
- `Papers.arxiv_2601_15658.meshCube`, `Papers.arxiv_2601_15658.meshCubeCount`,
  `Papers.arxiv_2601_15658.eMeshUpperBoxDim`, `Papers.arxiv_2601_15658.meshUpperBoxDim`,
  `Papers.arxiv_2601_15658.finite_inter_meshCube_of_isBounded`,
  `Papers.arxiv_2601_15658.diamCoveringNumber_le_meshCubeCount`,
  `Papers.arxiv_2601_15658.meshCubeCount_le_mul_diamCoveringNumber`,
  `Papers.arxiv_2601_15658.hasFiniteUpperBoxDim_of_isBounded`,
  `Papers.arxiv_2601_15658.eMeshUpperBoxDim_eq_eUpperBoxDim`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_eq_realUpperBoxDim`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_le_of_rpow`,
  `Papers.arxiv_2601_15658.planarGraphVec`,
  `Papers.arxiv_2601_15658.eMeshUpperBoxDim_planarGraphVec`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec`: mesh-cube upper box-counting
  dimension on `Fin n → ℝ` and equivalence with `Metric.realUpperBoxDim`.

## Source correspondence

- `main.tex` (, lines 85–130):
  - Definition 1 (lines 89–95): `Papers.arxiv_2601_15658.IsBanachContraction`,
    `Papers.arxiv_2601_15658.isBanachContraction_def`,
    `Papers.arxiv_2601_15658.isBanachContraction_iff`,
    `Papers.arxiv_2601_15658.isBanachContraction_iff_exists_contractingWith`,
    `Papers.arxiv_2601_15658.IsBanachContraction.isEdelsteinContractive`
  - Proposition 1 (lines 97–99):
    `Papers.arxiv_2601_15658.IsBanachContraction.existsUnique_fixedPt`
  - Definition 2 (lines 101–107): `IsEdelsteinContractive` (reused)
  - Proposition 2 (lines 109–111):
    `Papers.arxiv_2601_15658.existsUnique_eq_of_isEdelsteinContractive`
  - Definitions 3–4 (lines 113–121): `TopologicalSpace.NonemptyCompacts` (reused),
    `Dynamics.hutchinsonOp` (reused), `Papers.arxiv_2601_15658.IsIFSAttractor`,
    `Papers.arxiv_2601_15658.isIFSAttractor_def`, `Papers.arxiv_2601_15658.isIFSAttractor_iff`
  - Proposition 3 (, lines 122–124):
    `Papers.arxiv_2601_15658.isEdelsteinContractive_hutchinsonOp`,
    `Papers.arxiv_2601_15658.edelsteinIFSAttractor`,
    `Papers.arxiv_2601_15658.isIFSAttractor_edelsteinIFSAttractor`,
    `Papers.arxiv_2601_15658.existsUnique_attractor_of_isEdelsteinContractive`,
    `Papers.arxiv_2601_15658.tendsto_iterate_hutchinsonOp_of_isEdelsteinContractive`
  - Definition 5 (lines 126–130): `Papers.arxiv_2601_15658.meshCube`,
    `Papers.arxiv_2601_15658.meshCubeCount`, `Papers.arxiv_2601_15658.eMeshUpperBoxDim`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim`,
    `Papers.arxiv_2601_15658.eMeshUpperBoxDim_eq_eUpperBoxDim`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_eq_realUpperBoxDim`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_le_of_rpow`,
    `Papers.arxiv_2601_15658.planarGraphVec`,
    `Papers.arxiv_2601_15658.eMeshUpperBoxDim_planarGraphVec`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15658

/-! ### Banach Contractions and Fixed-Point Theorem -/

section BanachContractions

open Function
open scoped NNReal

/-- A self-map $h : X \to X$ on a pseudometric space is a *Banach contraction* if there exists
$k \in [0, 1)$ such that $\mathrm{dist}(h(x), h(y)) \le k\,\mathrm{dist}(x, y)$ for all
$x, y \in X$. -/
def IsBanachContraction {X : Type*} [PseudoMetricSpace X] (h : X → X) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (h x) (h y) ≤ k * dist x y

/-- Definitional equality for `Papers.arxiv_2601_15658.IsBanachContraction`. -/
lemma isBanachContraction_def {X : Type*} [PseudoMetricSpace X] (h : X → X) :
    IsBanachContraction h =
      (∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (h x) (h y) ≤ k * dist x y) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2601_15658.IsBanachContraction`. -/
@[simp, grind =]
lemma isBanachContraction_iff {X : Type*} [PseudoMetricSpace X] {h : X → X} :
    IsBanachContraction h ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (h x) (h y) ≤ k * dist x y :=
  Iff.rfl

/-- On a metric space, a self-map is a Banach contraction if and only if it satisfies Mathlib's
`ContractingWith k h` for some $k \in \mathbb{R}_{\ge 0}$. -/
theorem isBanachContraction_iff_exists_contractingWith {X : Type*} [MetricSpace X] {h : X → X} :
    IsBanachContraction h ↔ ∃ k : ℝ≥0, ContractingWith k h := by
  constructor
  · rintro ⟨k, hk₀, hk₁, hdist⟩
    refine ⟨⟨k, hk₀⟩, Subtype.mk_lt_mk.mpr hk₁, LipschitzWith.of_dist_le_mul hdist⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, k.coe_nonneg, NNReal.coe_lt_one.mpr hk.1, hk.dist_le_mul⟩

/-- Every Banach contraction on a pseudometric space is continuous. -/
theorem IsBanachContraction.continuous {X : Type*} [PseudoMetricSpace X] {h : X → X}
    (hh : IsBanachContraction h) : Continuous h := by
  rcases hh with ⟨k, hk₀, _, hdist⟩
  exact (LipschitzWith.of_dist_le_mul (K := ⟨k, hk₀⟩) hdist).continuous

/-- Every Banach contraction on a metric space is Edelstein contractive. -/
theorem IsBanachContraction.isEdelsteinContractive {X : Type*} [MetricSpace X] {h : X → X}
    (hh : IsBanachContraction h) : IsEdelsteinContractive h := by
  obtain ⟨k, hk⟩ := isBanachContraction_iff_exists_contractingWith.mp hh
  exact hk.isEdelsteinContractive

/-- Every Banach contraction on a nonempty complete metric space has a unique fixed point. -/
theorem IsBanachContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {h : X → X} (hh : IsBanachContraction h) : ∃! x : X, h x = x := by
  obtain ⟨k, hk⟩ := isBanachContraction_iff_exists_contractingWith.mp hh
  exact ⟨hk.fixedPoint h, hk.fixedPoint_isFixedPt, fun y hy ↦ hk.fixedPoint_unique hy⟩

/-- Positive benchmark witness on $\mathbb{R}$: $x \mapsto x / 2$ is a Banach contraction. -/
theorem isBanachContraction_half : IsBanachContraction (fun x : ℝ ↦ x / 2) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2) * (x - y) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Negative benchmark witness on $\mathbb{R}$: the identity map is not a Banach contraction. -/
theorem not_isBanachContraction_id : ¬ IsBanachContraction (id : ℝ → ℝ) := by
  rintro ⟨k, _, hk₁, hdist⟩
  have h10 := hdist 1 0
  simp only [id_eq, Real.dist_eq, sub_zero, abs_one, mul_one] at h10
  linarith

/-- Non-vacuity witness: there exists a Banach contraction on $\mathbb{R}$. -/
theorem exists_isBanachContraction : ∃ h : ℝ → ℝ, IsBanachContraction h :=
  ⟨fun x ↦ x / 2, isBanachContraction_half⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ that is not a Banach
contraction. -/
theorem exists_not_isBanachContraction : ∃ h : ℝ → ℝ, ¬ IsBanachContraction h :=
  ⟨id, not_isBanachContraction_id⟩

end BanachContractions

/-! ### Edelstein Contractions and Separating Nonlinear Examples -/

section EdelsteinContractions

open Set

/-- Every Edelstein contraction on a nonempty compact metric space has a unique fixed point
$x' \in X$ satisfying $g(x') = x'$. -/
theorem existsUnique_eq_of_isEdelsteinContractive {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {g : X → X} (hg : IsEdelsteinContractive g) : ∃! x' : X, g x' = x' :=
  hg.existsUnique_fixedPt_of_compactSpace

/-- Nonlinear Edelstein contraction on $\mathbb{R}$ defined by $v \mapsto v / (1 + |v|)$. -/
noncomputable def realEdelsteinMap (v : ℝ) : ℝ := v / (1 + |v|)

/-- Definitional equality for `Papers.arxiv_2601_15658.realEdelsteinMap`. -/
lemma realEdelsteinMap_def : realEdelsteinMap = fun v : ℝ ↦ v / (1 + |v|) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_15658.realEdelsteinMap`. -/
@[simp, grind =]
lemma realEdelsteinMap_apply (v : ℝ) : realEdelsteinMap v = v / (1 + |v|) :=
  rfl

/-- `Papers.arxiv_2601_15658.realEdelsteinMap` fixes $0$. -/
theorem realEdelsteinMap_zero : realEdelsteinMap 0 = 0 := by
  simp [realEdelsteinMap_apply]

/-- For every $v \in \mathbb{R}$, $|v / (1 + |v|)| < 1$. -/
theorem abs_realEdelsteinMap_lt_one (v : ℝ) : |realEdelsteinMap v| < 1 := by
  have hden : 0 < 1 + |v| := by positivity
  rw [realEdelsteinMap_apply, abs_div, abs_of_pos hden]
  exact (div_lt_one hden).mpr (by linarith [abs_nonneg v])

/-- For every $v \in \mathbb{R}$, $|v / (1 + |v|)| \le |v|$. -/
theorem abs_realEdelsteinMap_le (v : ℝ) : |realEdelsteinMap v| ≤ |v| := by
  have hden : 0 < 1 + |v| := by positivity
  rw [realEdelsteinMap_apply, abs_div, abs_of_pos hden]
  exact div_le_self (abs_nonneg v) (by linarith [abs_nonneg v])

private lemma abs_realEdelsteinMap_lt_self {v : ℝ} (hv : v ≠ 0) :
    |realEdelsteinMap v| < |v| := by
  have hden : 0 < 1 + |v| := by positivity
  rw [realEdelsteinMap_apply, abs_div, abs_of_pos hden]
  exact div_lt_self (abs_pos.mpr hv) (by linarith [abs_pos.mpr hv])

/-- `Papers.arxiv_2601_15658.realEdelsteinMap` is Edelstein contractive on all of $\mathbb{R}$. -/
theorem isEdelsteinContractive_realEdelsteinMap :
    IsEdelsteinContractive realEdelsteinMap := by
  intro x y hxy
  wlog hlt : x < y generalizing x y
  · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    rw [dist_comm x y, dist_comm (realEdelsteinMap x) (realEdelsteinMap y)]
    exact this hxy.symm hgt
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_or_gt 0 x with hx0 | hx0
  · have hy0 : 0 < y := hx0.trans_lt hlt
    have hdiff : realEdelsteinMap y - realEdelsteinMap x =
        (y - x) / ((1 + x) * (1 + y)) := by
      simp only [realEdelsteinMap_apply, abs_of_nonneg hx0, abs_of_nonneg hy0.le]
      field_simp
      ring
    have hden : 0 < (1 + x) * (1 + y) := by positivity
    rw [abs_sub_comm (realEdelsteinMap x), abs_sub_comm x, hdiff, abs_div,
      abs_of_pos hden, abs_of_pos (sub_pos.mpr hlt)]
    exact div_lt_self (sub_pos.mpr hlt) (by nlinarith)
  · rcases le_or_gt y 0 with hy0 | hy0
    · have hx1 : 1 - x ≠ 0 := by linarith
      have hy1 : 1 - y ≠ 0 := by linarith
      have hdiff : realEdelsteinMap y - realEdelsteinMap x =
          (y - x) / ((1 - x) * (1 - y)) := by
        simp only [realEdelsteinMap_apply, abs_of_nonpos hx0.le, abs_of_nonpos hy0,
          ← sub_eq_add_neg]
        field_simp [hx1, hy1]
        ring
      have hden : 0 < (1 - x) * (1 - y) := by nlinarith
      rw [abs_sub_comm (realEdelsteinMap x), abs_sub_comm x, hdiff, abs_div,
        abs_of_pos hden, abs_of_pos (sub_pos.mpr hlt)]
      exact div_lt_self (sub_pos.mpr hlt) (by nlinarith)
    · have hlt_x : |realEdelsteinMap x| < -x := by
        simpa [abs_of_neg hx0] using abs_realEdelsteinMap_lt_self hx0.ne
      have hle_y : |realEdelsteinMap y| ≤ y := by
        simpa [abs_of_pos hy0] using abs_realEdelsteinMap_le y
      have htri : |realEdelsteinMap x - realEdelsteinMap y| ≤
          |realEdelsteinMap x| + |realEdelsteinMap y| := abs_sub _ _
      rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
      linarith

/-- `Papers.arxiv_2601_15658.realEdelsteinMap` is not a Banach contraction on $\mathbb{R}$
(its derivative at $0$ is $1$). -/
theorem not_isBanachContraction_realEdelsteinMap :
    ¬ IsBanachContraction realEdelsteinMap := by
  rintro ⟨k, hk₀, hk₁, hdist⟩
  let x : ℝ := (1 - k) / 2
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hden : 0 < 1 + x := by positivity
  have h10 := hdist x 0
  rw [realEdelsteinMap_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    realEdelsteinMap_apply, abs_of_pos hx_pos, abs_div, abs_of_pos hx_pos,
    abs_of_pos hden] at h10
  have hmul : x ≤ k * x * (1 + x) := (div_le_iff₀ hden).mp h10
  have h1 : 1 ≤ k * (1 + x) := by nlinarith
  dsimp [x] at h1
  nlinarith

/-- Restriction of $v \mapsto v / (1 + v)$ to the compact unit interval $[0, 1] \subseteq
\mathbb{R}$. -/
noncomputable def compactEdelsteinMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / (1 + x.1), by
    have hx₀ : 0 ≤ x.1 := x.2.1
    exact ⟨div_nonneg hx₀ (by positivity), (div_le_one (by positivity)).mpr (by linarith [x.2.2])⟩⟩

/-- Definitional equality for `Papers.arxiv_2601_15658.compactEdelsteinMap`. -/
lemma compactEdelsteinMap_def :
    compactEdelsteinMap = fun x : Set.Icc (0 : ℝ) 1 ↦
      ⟨x.1 / (1 + x.1), by
        have hx₀ : 0 ≤ x.1 := x.2.1
        exact ⟨div_nonneg hx₀ (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [x.2.2])⟩⟩ :=
  rfl

/-- Underlying real value of `Papers.arxiv_2601_15658.compactEdelsteinMap x`. -/
@[simp, norm_cast, grind =]
lemma coe_compactEdelsteinMap (x : Set.Icc (0 : ℝ) 1) :
    (compactEdelsteinMap x : ℝ) = x.1 / (1 + x.1) :=
  rfl

private lemma coe_compactEdelsteinMap_eq_realEdelsteinMap (x : Set.Icc (0 : ℝ) 1) :
    (compactEdelsteinMap x : ℝ) = realEdelsteinMap x.1 := by
  rw [coe_compactEdelsteinMap, realEdelsteinMap_apply, abs_of_nonneg x.2.1]

/-- `Papers.arxiv_2601_15658.compactEdelsteinMap` is Edelstein contractive on $[0, 1]$. -/
theorem isEdelsteinContractive_compactEdelsteinMap :
    IsEdelsteinContractive compactEdelsteinMap := by
  intro x y hxy
  have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_compactEdelsteinMap_eq_realEdelsteinMap,
    coe_compactEdelsteinMap_eq_realEdelsteinMap]
  exact isEdelsteinContractive_realEdelsteinMap hne

/-- `Papers.arxiv_2601_15658.compactEdelsteinMap` is not a Banach contraction on $[0, 1]$. -/
theorem not_isBanachContraction_compactEdelsteinMap :
    ¬ IsBanachContraction compactEdelsteinMap := by
  rintro ⟨k, hk₀, hk₁, hdist⟩
  let x₀ : ℝ := (1 - k) / 2
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
  have hx₀_le : x₀ ≤ 1 := by dsimp [x₀]; linarith
  have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₀_pos.le, hx₀_le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hden : 0 < 1 + x₀ := by positivity
  have h10 := hdist ⟨x₀, hx₀_mem⟩ ⟨0, h0_mem⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_compactEdelsteinMap, coe_compactEdelsteinMap,
    zero_div, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hx₀_pos, abs_div,
    abs_of_pos hx₀_pos, abs_of_pos hden] at h10
  have hmul : x₀ ≤ k * x₀ * (1 + x₀) := (div_le_iff₀ hden).mp h10
  have h1 : 1 ≤ k * (1 + x₀) := by nlinarith
  dsimp [x₀] at h1
  nlinarith

/-- Separating witness on a nonempty compact metric space: there exists an Edelstein contraction
on $[0, 1]$ that is not a Banach contraction. -/
theorem exists_compactSpace_isEdelsteinContractive_not_isBanachContraction :
    ∃ g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      IsEdelsteinContractive g ∧ ¬ IsBanachContraction g :=
  ⟨compactEdelsteinMap, isEdelsteinContractive_compactEdelsteinMap,
    not_isBanachContraction_compactEdelsteinMap⟩

end EdelsteinContractions

/-! ### Iterated Function Systems and Edelstein Attractors -/

section EdelsteinIFS

open Dynamics Set Filter TopologicalSpace Metric
open scoped Topology

/-- A nonempty compact subset $A \in \mathcal{H}(X)$ is an *attractor* of an indexed iterated
function system $f : \iota \to X \to X$ if $A$ is the unique element of $\mathcal{H}(X)$
satisfying $A = \bigcup_{j \in \iota} f_j(A)$. -/
def IsIFSAttractor {ι X : Type*} [TopologicalSpace X] (f : ι → X → X)
    (A : NonemptyCompacts X) : Prop :=
  (A : Set X) = ⋃ j : ι, f j '' (A : Set X) ∧
    ∀ B : NonemptyCompacts X, (B : Set X) = ⋃ j : ι, f j '' (B : Set X) → B = A

/-- Definitional equality for `Papers.arxiv_2601_15658.IsIFSAttractor`. -/
lemma isIFSAttractor_def {ι X : Type*} [TopologicalSpace X] (f : ι → X → X)
    (A : NonemptyCompacts X) :
    IsIFSAttractor f A =
      ((A : Set X) = ⋃ j : ι, f j '' (A : Set X) ∧
        ∀ B : NonemptyCompacts X, (B : Set X) = ⋃ j : ι, f j '' (B : Set X) → B = A) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2601_15658.IsIFSAttractor`. -/
@[simp, grind =]
lemma isIFSAttractor_iff {ι X : Type*} [TopologicalSpace X] {f : ι → X → X}
    {A : NonemptyCompacts X} :
    IsIFSAttractor f A ↔
      (A : Set X) = ⋃ j : ι, f j '' (A : Set X) ∧
        ∀ B : NonemptyCompacts X, (B : Set X) = ⋃ j : ι, f j '' (B : Set X) → B = A :=
  Iff.rfl

/-- Self-similarity equation for an IFS attractor. -/
lemma IsIFSAttractor.iUnion_image_eq {ι X : Type*} [TopologicalSpace X] {f : ι → X → X}
    {A : NonemptyCompacts X} (hA : IsIFSAttractor f A) :
    (A : Set X) = ⋃ j : ι, f j '' (A : Set X) :=
  hA.1

/-- Uniqueness of solutions to the set-level self-similarity equation for an IFS attractor. -/
lemma IsIFSAttractor.eq_of_iUnion_image_eq {ι X : Type*} [TopologicalSpace X] {f : ι → X → X}
    {A B : NonemptyCompacts X} (hA : IsIFSAttractor f A)
    (hB : (B : Set X) = ⋃ j : ι, f j '' (B : Set X)) : B = A :=
  hA.2 B hB

/-- An IFS has at most one attractor in `TopologicalSpace.NonemptyCompacts X`. -/
lemma IsIFSAttractor.unique {ι X : Type*} [TopologicalSpace X] {f : ι → X → X}
    {A B : NonemptyCompacts X} (hA : IsIFSAttractor f A) (hB : IsIFSAttractor f B) :
    B = A :=
  hA.2 B hB.1

/-- Every hyperbolic IFS on a nonempty complete metric space satisfies
`Papers.arxiv_2601_15658.IsIFSAttractor` at its Hutchinson–Barnsley attractor. -/
theorem isIFSAttractor_of_isHyperbolicIFS {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    IsIFSAttractor w hw.attractor :=
  ⟨(iUnion_image_attractor hw).symm, fun _ hB ↦ eq_attractor_of_iUnion_image_eq hw hB.symm⟩

private lemma exists_bound_infDist_image_lt {X : Type*} [MetricSpace X] {g : X → X}
    (hg : IsEdelsteinContractive g) {A B : NonemptyCompacts X} (hAB : A ≠ B) :
    ∃ c : ℝ, 0 ≤ c ∧ c < dist A B ∧ ∀ u ∈ g '' (A : Set X), infDist u (g '' (B : Set X)) ≤ c := by
  let U : Set X := g '' (A : Set X)
  let V : Set X := g '' (B : Set X)
  have hU_cpct : IsCompact U := A.isCompact.image hg.continuous
  have hU_ne : U.Nonempty := A.nonempty.image g
  obtain ⟨u₀, hu₀U, hu₀_max⟩ := hU_cpct.exists_isMaxOn hU_ne (continuous_infDist_pt V).continuousOn
  obtain ⟨a₀, ha₀, rfl⟩ := hu₀U
  obtain ⟨b₀, hb₀, hdist_eq⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a₀
  have hfin : hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty A.isCompact.isBounded
      B.isCompact.isBounded
  have hle_distAB : dist a₀ b₀ ≤ dist A B := by
    rw [← hdist_eq, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem ha₀ hfin
  have hlt_distAB : infDist (g a₀) V < dist A B := by
    have hinf_le : infDist (g a₀) V ≤ dist (g a₀) (g b₀) :=
      infDist_le_dist_of_mem (mem_image_of_mem g hb₀)
    by_cases hab : a₀ = b₀
    · subst hab
      rw [dist_self] at hinf_le
      exact hinf_le.trans_lt (dist_pos.mpr hAB)
    · exact hinf_le.trans_lt ((hg.dist_lt hab).trans_le hle_distAB)
  exact ⟨infDist (g a₀) V, infDist_nonneg, hlt_distAB, fun u hu ↦ hu₀_max hu⟩

private lemma hausdorffDist_image_lt_dist {X : Type*} [MetricSpace X] {g : X → X}
    (hg : IsEdelsteinContractive g) {A B : NonemptyCompacts X} (hAB : A ≠ B) :
    hausdorffDist (g '' (A : Set X)) (g '' (B : Set X)) < dist A B := by
  obtain ⟨c₁, hc₁₀, hc₁_lt, hc₁_le⟩ := exists_bound_infDist_image_lt hg hAB
  obtain ⟨c₂, _, hc₂_lt, hc₂_le⟩ := exists_bound_infDist_image_lt hg hAB.symm
  rw [dist_comm B A] at hc₂_lt
  refine (hausdorffDist_le_of_infDist (hc₁₀.trans (le_max_left c₁ c₂))
    (fun u hu ↦ (hc₁_le u hu).trans (le_max_left c₁ c₂))
    (fun v hv ↦ (hc₂_le v hv).trans (le_max_right c₁ c₂))).trans_lt ?_
  exact max_lt hc₁_lt hc₂_lt

/-- For a finite nonempty family of Edelstein contractions $f : \iota \to X \to X$ on a metric
space $X$, the induced Hutchinson operator `Dynamics.hutchinsonOp` on
`TopologicalSpace.NonemptyCompacts X` is Edelstein contractive under the Hausdorff metric. -/
theorem isEdelsteinContractive_hutchinsonOp {ι X : Type*} [MetricSpace X] [Finite ι]
    [Nonempty ι] {f : ι → X → X} (hf : ∀ j : ι, IsEdelsteinContractive (f j)) :
    IsEdelsteinContractive (hutchinsonOp f fun j ↦ (hf j).continuous) := by
  let _ := Fintype.ofFinite ι
  intro A B hAB
  let c : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦
      hausdorffDist (f j '' (A : Set X)) (f j '' (B : Set X))
  have hc₀ : 0 ≤ c :=
    hausdorffDist_nonneg.trans
      (Finset.le_sup' (fun j : ι ↦ hausdorffDist (f j '' (A : Set X)) (f j '' (B : Set X)))
        (Finset.mem_univ (Classical.arbitrary ι)))
  have hc_lt : c < dist A B :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
      hausdorffDist_image_lt_dist (hf j) hAB
  have hle_c :
      dist (hutchinsonOp f (fun j ↦ (hf j).continuous) A)
        (hutchinsonOp f (fun j ↦ (hf j).continuous) B) ≤ c := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_hutchinsonOp, coe_hutchinsonOp]
    refine ENNReal.toReal_le_of_le_ofReal hc₀ (hausdorffEDist_iUnion_le.trans (iSup_le fun j ↦ ?_))
    have hfin : hausdorffEDist (f j '' (A : Set X)) (f j '' (B : Set X)) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (A.nonempty.image _) (B.nonempty.image _)
        (A.isCompact.image (hf j).continuous).isBounded
        (B.isCompact.image (hf j).continuous).isBounded
    exact (ENNReal.le_ofReal_iff_toReal_le hfin hc₀).mpr
      (Finset.le_sup' (fun k : ι ↦ hausdorffDist (f k '' (A : Set X)) (f k '' (B : Set X)))
        (Finset.mem_univ j))
  exact hle_c.trans_lt hc_lt

section CompactAttractor

variable {ι X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- Distinguished attractor in `TopologicalSpace.NonemptyCompacts X` of an IFS of Edelstein
contractions on a nonempty compact metric space. -/
noncomputable def edelsteinIFSAttractor {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) : NonemptyCompacts X :=
  (isEdelsteinContractive_hutchinsonOp hf).fixedPoint

/-- Definitional equality for `Papers.arxiv_2601_15658.edelsteinIFSAttractor`. -/
lemma edelsteinIFSAttractor_def {f : ι → X → X} (hf : ∀ j : ι, IsEdelsteinContractive (f j)) :
    edelsteinIFSAttractor hf = (isEdelsteinContractive_hutchinsonOp hf).fixedPoint :=
  rfl

/-- `Papers.arxiv_2601_15658.edelsteinIFSAttractor hf` is a fixed point of
`Dynamics.hutchinsonOp`. -/
@[simp, grind =]
theorem hutchinsonOp_edelsteinIFSAttractor {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) :
    hutchinsonOp f (fun j ↦ (hf j).continuous) (edelsteinIFSAttractor hf) =
      edelsteinIFSAttractor hf :=
  (isEdelsteinContractive_hutchinsonOp hf).isFixedPt_fixedPoint

/-- Set-level self-similarity equation for `Papers.arxiv_2601_15658.edelsteinIFSAttractor`. -/
@[simp]
theorem iUnion_image_edelsteinIFSAttractor {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) :
    (⋃ j : ι, f j '' (edelsteinIFSAttractor hf : Set X)) = (edelsteinIFSAttractor hf : Set X) :=
  congr_arg SetLike.coe (hutchinsonOp_edelsteinIFSAttractor hf)

/-- Uniqueness of solutions $B \in \mathcal{H}(X)$ to $\bigcup_{j} f_j(B) = B$ for an Edelstein
IFS on a nonempty compact metric space. -/
theorem eq_edelsteinIFSAttractor_of_iUnion_image_eq {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) {B : NonemptyCompacts X}
    (hB : (⋃ j : ι, f j '' (B : Set X)) = (B : Set X)) : B = edelsteinIFSAttractor hf :=
  (isEdelsteinContractive_hutchinsonOp hf).eq_fixedPoint_of_isFixedPt (NonemptyCompacts.ext hB)

/-- `Papers.arxiv_2601_15658.edelsteinIFSAttractor hf` satisfies
`Papers.arxiv_2601_15658.IsIFSAttractor`. -/
theorem isIFSAttractor_edelsteinIFSAttractor {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) :
    IsIFSAttractor f (edelsteinIFSAttractor hf) :=
  ⟨(iUnion_image_edelsteinIFSAttractor hf).symm,
    fun _ hB ↦ eq_edelsteinIFSAttractor_of_iUnion_image_eq hf hB.symm⟩

/-- Every finite nonempty IFS of Edelstein contractions on a nonempty compact metric space
possesses a unique attractor in `TopologicalSpace.NonemptyCompacts X`. -/
theorem existsUnique_attractor_of_isEdelsteinContractive {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) :
    ∃! A : NonemptyCompacts X, IsIFSAttractor f A :=
  ⟨edelsteinIFSAttractor hf, isIFSAttractor_edelsteinIFSAttractor hf,
    fun _ hA ↦ (isIFSAttractor_edelsteinIFSAttractor hf).unique hA⟩

/-- For every initial nonempty compact set $B_0 \in \mathcal{H}(X)$, the Hutchinson iterates
converge in the Hausdorff metric to `Papers.arxiv_2601_15658.edelsteinIFSAttractor hf`. -/
theorem tendsto_iterate_hutchinsonOp_of_isEdelsteinContractive {f : ι → X → X}
    (hf : ∀ j : ι, IsEdelsteinContractive (f j)) (B₀ : NonemptyCompacts X) :
    Tendsto (fun n ↦ (hutchinsonOp f fun j ↦ (hf j).continuous)^[n] B₀)
      atTop (𝓝 (edelsteinIFSAttractor hf)) :=
  (isEdelsteinContractive_hutchinsonOp hf).tendsto_iterate_of_compactSpace B₀

/-- Non-vacuity witness on $[0, 1]$: the one-map IFS given by
`Papers.arxiv_2601_15658.compactEdelsteinMap` is Edelstein contractive (without being
hyperbolic/Banach) and has unique attractor `{⟨0, ...⟩}`. -/
theorem edelsteinIFSAttractor_compactEdelsteinMap_eq_singleton_zero :
    let f : Fin 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ compactEdelsteinMap
    let hf : ∀ j : Fin 1, IsEdelsteinContractive (f j) :=
      fun _ ↦ isEdelsteinContractive_compactEdelsteinMap
    edelsteinIFSAttractor hf = {⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩} := by
  intro f hf
  refine (eq_edelsteinIFSAttractor_of_iUnion_image_eq hf ?_).symm
  have hzero :
      compactEdelsteinMap ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ =
        ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ := by
    ext
    simp
  simp only [TopologicalSpace.NonemptyCompacts.coe_singleton, image_singleton, f, hzero,
    iUnion_const]

end CompactAttractor

end EdelsteinIFS

section MeshBoxDimension

open Bornology Filter Metric Set
open scoped Topology

/-- Closed $\varepsilon$-mesh cube in $\mathbb{R}^n$ (`Fin n → ℝ`) indexed by $m \in \mathbb{Z}^n$:
$\prod_{i=1}^n [m_i \varepsilon, (m_i + 1) \varepsilon]$. -/
def meshCube {n : ℕ} (ε : ℝ) (m : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, (m i : ℝ) * ε ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * ε}

/-- Definitional equality for `Papers.arxiv_2601_15658.meshCube`. -/
lemma meshCube_def {n : ℕ} (ε : ℝ) (m : Fin n → ℤ) :
    meshCube ε m = {x | ∀ i : Fin n, (m i : ℝ) * ε ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * ε} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2601_15658.meshCube`. -/
@[simp, grind =]
lemma mem_meshCube_iff {n : ℕ} {ε : ℝ} {m : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ meshCube ε m ↔ ∀ i : Fin n, (m i : ℝ) * ε ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * ε :=
  Iff.rfl

private lemma dist_le_of_mem_meshCube {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (m : Fin n → ℤ)
    {x y : Fin n → ℝ} (hx : x ∈ meshCube ε m) (hy : y ∈ meshCube ε m) : dist x y ≤ ε := by
  refine (dist_pi_le_iff hε).mpr fun i ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩

/-- For $\varepsilon \ge 0$, every closed $\varepsilon$-mesh cube in $\mathbb{R}^n$ is bounded. -/
theorem isBounded_meshCube {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (m : Fin n → ℤ) :
    IsBounded (meshCube ε m) :=
  isBounded_iff.mpr ⟨ε, fun _ hx _ hy ↦ dist_le_of_mem_meshCube hε m hx hy⟩

/-- For $\varepsilon \ge 0$, every closed $\varepsilon$-mesh cube in $\mathbb{R}^n$ has diameter at
most $\varepsilon$ under the supremum ($\ell^\infty$) metric on `Fin n → ℝ`. -/
theorem diam_meshCube_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (m : Fin n → ℤ) :
    diam (meshCube ε m) ≤ ε :=
  diam_le_of_forall_dist_le hε fun _ hx _ hy ↦ dist_le_of_mem_meshCube hε m hx hy

/-- Number of closed $\varepsilon$-mesh cubes in $\mathbb{R}^n$ intersecting $F \subseteq
\mathbb{R}^n$. -/
noncomputable def meshCubeCount {n : ℕ} (ε : ℝ) (F : Set (Fin n → ℝ)) : ℕ :=
  Set.ncard {m : Fin n → ℤ | (meshCube ε m ∩ F).Nonempty}

/-- Definitional equality for `Papers.arxiv_2601_15658.meshCubeCount`. -/
lemma meshCubeCount_def {n : ℕ} (ε : ℝ) (F : Set (Fin n → ℝ)) :
    meshCubeCount ε F = Set.ncard {m : Fin n → ℤ | (meshCube ε m ∩ F).Nonempty} :=
  rfl

/-- At every scale $\varepsilon \in \mathbb{R}$,
`Papers.arxiv_2601_15658.meshCubeCount ε ∅ = 0`. -/
@[simp]
lemma meshCubeCount_empty {n : ℕ} (ε : ℝ) :
    meshCubeCount ε (∅ : Set (Fin n → ℝ)) = 0 := by
  simp [meshCubeCount_def]

/-- Extended upper box-counting dimension in $\overline{\mathbb{R}}$ defined via closed
$\varepsilon$-mesh cube counts:
$\limsup_{\varepsilon \to 0^+} \frac{\log N_\varepsilon^{\mathrm{mesh}}(F)}{-\log \varepsilon}$. -/
noncomputable def eMeshUpperBoxDim {n : ℕ} (F : Set (Fin n → ℝ)) : EReal :=
  Filter.limsup (boxDimScaleRatio (meshCubeCount · F)) (𝓝[>] 0)

/-- Definitional equality for `Papers.arxiv_2601_15658.eMeshUpperBoxDim`. -/
lemma eMeshUpperBoxDim_def {n : ℕ} (F : Set (Fin n → ℝ)) :
    eMeshUpperBoxDim F = Filter.limsup (boxDimScaleRatio (meshCubeCount · F)) (𝓝[>] 0) :=
  rfl

/-- Real-valued upper box-counting dimension defined via closed $\varepsilon$-mesh cube counts. -/
noncomputable def meshUpperBoxDim {n : ℕ} (F : Set (Fin n → ℝ)) : ℝ :=
  (eMeshUpperBoxDim F).toReal

/-- Definitional equality for `Papers.arxiv_2601_15658.meshUpperBoxDim`. -/
lemma meshUpperBoxDim_def {n : ℕ} (F : Set (Fin n → ℝ)) :
    meshUpperBoxDim F = (eMeshUpperBoxDim F).toReal :=
  rfl

private lemma mem_Icc_of_mem_meshCube_inter_closedBall {n : ℕ} {R ε : ℝ} (hε : 0 < ε)
    {m : Fin n → ℤ} {x : Fin n → ℝ} (hxm : x ∈ meshCube ε m)
    (hxR : x ∈ closedBall (0 : Fin n → ℝ) R) :
    ∀ i : Fin n, m i ∈ Finset.Icc ⌈-R / ε - 1⌉ ⌊R / ε⌋ := fun i ↦ by
  have hx_abs : |x i| ≤ R := by
    simpa [Real.dist_eq] using (dist_le_pi_dist x 0 i).trans (mem_closedBall.mp hxR)
  have hx_bounds : -R ≤ x i ∧ x i ≤ R := abs_le.mp hx_abs
  have hm_hi : (m i : ℝ) ≤ R / ε := (le_div_iff₀ hε).mpr ((hxm i).1.trans hx_bounds.2)
  have hm_lo : -R / ε - 1 ≤ (m i : ℝ) := by
    have h1 : -R / ε ≤ (m i : ℝ) + 1 := (div_le_iff₀ hε).mpr (hx_bounds.1.trans (hxm i).2)
    linarith
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hm_lo, Int.le_floor.mpr hm_hi⟩

/-- For any bounded subset $F \subseteq \mathbb{R}^n$ and scale $\varepsilon > 0$, only finitely
many closed $\varepsilon$-mesh cubes intersect $F$. -/
theorem finite_inter_meshCube_of_isBounded {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    {m : Fin n → ℤ | (meshCube ε m ∩ F).Nonempty}.Finite := by
  obtain ⟨R, hFR⟩ := hF.subset_closedBall (0 : Fin n → ℝ)
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc ⌈-R / ε - 1⌉ ⌊R / ε⌋
  refine B.finite_toSet.subset fun m ⟨x, hxm, hxF⟩ ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun i ↦ mem_Icc_of_mem_meshCube_inter_closedBall hε hxm (hFR hxF) i

/-- At every scale $\varepsilon > 0$, a bounded subset $F \subseteq \mathbb{R}^n$ is covered by
the closed $\varepsilon$-mesh cubes meeting $F$, giving `HasDiamCover ε F (meshCubeCount ε F)`. -/
private lemma hasDiamCover_meshCubeCount {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    HasDiamCover ε F (meshCubeCount ε F) := by
  let S : Set (Fin n → ℤ) := {m | (meshCube ε m ∩ F).Nonempty}
  have hS_fin : S.Finite := finite_inter_meshCube_of_isBounded hF hε
  classical
  have hcard : hS_fin.toFinset.card = meshCubeCount ε F := by
    rw [meshCubeCount_def, Set.ncard_eq_toFinset_card S hS_fin]
  let e : hS_fin.toFinset ≃ Fin (meshCubeCount ε F) :=
    hS_fin.toFinset.equivFin.trans (finCongr hcard)
  refine ⟨fun j ↦ meshCube ε (e.symm j).1, fun x hxF ↦ ?_,
    fun j ↦ ⟨isBounded_meshCube hε.le _, diam_meshCube_le hε.le _⟩⟩
  let m : Fin n → ℤ := fun i ↦ ⌊x i / ε⌋
  have hxm : x ∈ meshCube ε m := fun i ↦ by
    have h1 : (m i : ℝ) * ε ≤ x i := (le_div_iff₀ hε).mp (Int.floor_le (x i / ε))
    have h2 : x i < ((m i : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (x i / ε))
    exact ⟨h1, h2.le⟩
  have hmS : m ∈ S := ⟨x, hxm, hxF⟩
  refine mem_iUnion.mpr ⟨e ⟨m, hS_fin.mem_toFinset.mpr hmS⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hxm

/-- For every bounded subset $F \subseteq \mathbb{R}^n$ and scale $\varepsilon > 0$, the
diameter-covering number is at most the $\varepsilon$-mesh cube count. -/
theorem diamCoveringNumber_le_meshCubeCount {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    diamCoveringNumber ε F ≤ meshCubeCount ε F :=
  diamCoveringNumber_le_of_hasDiamCover (hasDiamCover_meshCubeCount hF hε)

private lemma ncard_inter_meshCube_le_three_pow {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB_bdd : IsBounded B) {ε : ℝ} (hε : 0 < ε) (hB_diam : diam B ≤ ε) :
    Set.ncard {m : Fin n → ℤ | (meshCube ε m ∩ B).Nonempty} ≤ 3 ^ n := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  · obtain ⟨R, hBR⟩ := hB_bdd.subset_closedBall (0 : Fin n → ℝ)
    let a : Fin n → ℝ := fun i ↦ sInf ((fun x : Fin n → ℝ ↦ x i) '' B)
    have hbdd : ∀ i, BddBelow ((fun x : Fin n → ℝ ↦ x i) '' B) := fun i ↦
      ⟨-R, by rintro _ ⟨x, hx, rfl⟩
              have hle := (dist_le_pi_dist x 0 i).trans (mem_closedBall.mp (hBR hx))
              simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hle
              exact (abs_le.mp hle).1⟩
    have ha_bounds : ∀ x ∈ B, ∀ i : Fin n, a i ≤ x i ∧ x i ≤ a i + ε := fun x hx i ↦ by
      refine ⟨csInf_le (hbdd i) ⟨x, hx, rfl⟩, ?_⟩
      have hlow : x i - ε ∈ lowerBounds ((fun y : Fin n → ℝ ↦ y i) '' B) := by
        rintro _ ⟨y, hy, rfl⟩
        have hxy : dist x y ≤ ε := (dist_le_diam_of_mem hB_bdd hx hy).trans hB_diam
        have hxy_i : |x i - y i| ≤ ε := by
          simpa [Real.dist_eq] using (dist_le_pi_dist x y i).trans hxy
        linarith [(abs_le.mp hxy_i).2]
      linarith [le_csInf (hB_ne.image _) hlow]
    let k : Fin n → ℤ := fun i ↦ ⌊a i / ε⌋
    let T : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun i : Fin n ↦ Finset.Icc (k i - 1) (k i + 1)
    have hsub : {m : Fin n → ℤ | (meshCube ε m ∩ B).Nonempty} ⊆ (T : Set (Fin n → ℤ)) := by
      rintro m ⟨x, hxm, hxB⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hax := ha_bounds x hxB i
      have hdiv_add : (a i + ε) / ε = a i / ε + 1 := by field_simp [hε.ne']
      have hm_le_sum : (m i : ℝ) ≤ (a i + ε) / ε :=
        (le_div_iff₀ hε).mpr (by linarith [(hxm i).1, hax.2])
      have hm_hi_real : (m i : ℝ) < (k i : ℝ) + 2 := by
        have h2 : a i / ε < (k i : ℝ) + 1 := Int.lt_floor_add_one (a i / ε)
        linarith
      have h_le_m1 : a i / ε ≤ (m i : ℝ) + 1 :=
        (div_le_iff₀ hε).mpr (by linarith [hax.1, (hxm i).2])
      have hm_lo_real : (k i : ℝ) - 1 ≤ (m i : ℝ) := by
        have h1 : (k i : ℝ) ≤ a i / ε := Int.floor_le (a i / ε)
        linarith
      have hm_hi : m i ≤ k i + 1 := by
        have hlt : m i < k i + 2 := by exact_mod_cast hm_hi_real
        omega
      have hm_lo : k i - 1 ≤ m i := by exact_mod_cast hm_lo_real
      exact Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩
    have hT_card : T.card = 3 ^ n := by
      dsimp [T]
      rw [Fintype.card_piFinset]
      have h3 : ∀ i : Fin n, (Finset.Icc (k i - 1) (k i + 1)).card = 3 := fun i ↦ by
        rw [Int.card_Icc]
        omega
      simp [h3]
    exact (Set.ncard_le_ncard hsub T.finite_toSet).trans_eq
      ((Set.ncard_coe_finset T).trans hT_card)

/-- For every bounded subset $F \subseteq \mathbb{R}^n$ and scale $\varepsilon > 0$, the
$\varepsilon$-mesh cube count is at most $3^n \cdot \mathrm{diamCoveringNumber}\,\varepsilon\,F$. -/
theorem meshCubeCount_le_mul_diamCoveringNumber {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    meshCubeCount ε F ≤ 3 ^ n * diamCoveringNumber ε F := by
  obtain ⟨R, hFR⟩ := hF.subset_closedBall (0 : Fin n → ℝ)
  have hF_tb : TotallyBounded F :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).totallyBounded.subset hFR
  obtain ⟨U, hU_cov, hU_diam⟩ := hasDiamCover_diamCoveringNumber_of_totallyBounded hF_tb hε
  let S : Set (Fin n → ℤ) := {m | (meshCube ε m ∩ F).Nonempty}
  let Sj : Fin (diamCoveringNumber ε F) → Set (Fin n → ℤ) :=
    fun j ↦ {m | (meshCube ε m ∩ U j).Nonempty}
  have hS_fin : S.Finite := finite_inter_meshCube_of_isBounded hF hε
  have hSj_fin : ∀ j, (Sj j).Finite := fun j ↦
    finite_inter_meshCube_of_isBounded (hU_diam j).1 hε
  have hsub : S ⊆ ⋃ j, Sj j := fun m ⟨x, hxm, hxF⟩ ↦ by
    rcases mem_iUnion.mp (hU_cov hxF) with ⟨j, hxUj⟩
    exact mem_iUnion.mpr ⟨j, ⟨x, hxm, hxUj⟩⟩
  classical
  have hsub_fin : hS_fin.toFinset ⊆ Finset.univ.biUnion fun j ↦ (hSj_fin j).toFinset := by
    intro m hm
    rcases mem_iUnion.mp (hsub (hS_fin.mem_toFinset.mp hm)) with ⟨j, hmj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hSj_fin j).mem_toFinset.mpr hmj⟩
  rw [meshCubeCount_def, Set.ncard_eq_toFinset_card S hS_fin]
  calc
    hS_fin.toFinset.card
      ≤ (Finset.univ.biUnion fun j ↦ (hSj_fin j).toFinset).card := Finset.card_le_card hsub_fin
    _ ≤ ∑ j : Fin (diamCoveringNumber ε F), (hSj_fin j).toFinset.card := Finset.card_biUnion_le
    _ = ∑ j : Fin (diamCoveringNumber ε F), (Sj j).ncard := by
        refine Finset.sum_congr rfl fun j _ ↦ (Set.ncard_eq_toFinset_card (Sj j) (hSj_fin j)).symm
    _ ≤ ∑ _j : Fin (diamCoveringNumber ε F), 3 ^ n :=
        Finset.sum_le_sum fun j _ ↦
          ncard_inter_meshCube_le_three_pow (hU_diam j).1 hε (hU_diam j).2
    _ = 3 ^ n * diamCoveringNumber ε F := by simp [mul_comm]

/-- Every bounded subset $F \subseteq \mathbb{R}^n$ (`Fin n → ℝ`) has finite upper box-counting
dimension (at most $n$). -/
theorem hasFiniteUpperBoxDim_of_isBounded {n : ℕ} {F : Set (Fin n → ℝ)} (hF : IsBounded F) :
    HasFiniteUpperBoxDim F := by
  obtain ⟨R, hFR⟩ := hF.subset_closedBall (0 : Fin n → ℝ)
  let R' : ℝ := max R 0
  have hR'_nonneg : 0 ≤ R' := le_max_right R 0
  have hFR' : F ⊆ closedBall (0 : Fin n → ℝ) R' :=
    hFR.trans (closedBall_subset_closedBall (le_max_left R 0))
  let C : ℝ := (2 * R' + 2) ^ n
  have hC_pos : 0 < C := pow_pos (by linarith) n
  refine hasFiniteUpperBoxDim_of_hasDiamCover_rpow hC_pos (Nat.cast_nonneg n) zero_lt_one
    fun ε hε0 hε1 ↦ ?_
  refine ⟨meshCubeCount ε F, hasDiamCover_meshCubeCount hF hε0, ?_⟩
  let a : ℤ := ⌈-R' / ε - 1⌉
  let b : ℤ := ⌊R' / ε⌋
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc a b
  have hsub : {m : Fin n → ℤ | (meshCube ε m ∩ F).Nonempty} ⊆ (B : Set (Fin n → ℤ)) := by
    rintro m ⟨x, hxm, hxF⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i ↦ mem_Icc_of_mem_meshCube_inter_closedBall hε0 hxm (hFR' hxF) i
  have hcard_le : meshCubeCount ε F ≤ B.card :=
    (Set.ncard_le_ncard hsub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
  have hIcc_le : ((Finset.Icc a b).card : ℝ) ≤ (2 * R' + 2) * ε⁻¹ := by
    have hnonneg : a ≤ b + 1 := by
      have ha_lt : (a : ℝ) < -R' / ε := by
        simpa [a] using Int.ceil_lt_add_one (-R' / ε - 1)
      have hb_gt : R' / ε - 1 < (b : ℝ) := Int.sub_one_lt_floor (R' / ε)
      have h0 : (-R' / ε : ℝ) ≤ R' / ε :=
        div_le_div_of_nonneg_right (by linarith) hε0.le
      have hdiff_lt : (a : ℝ) < (b : ℝ) + 1 := by linarith
      have hint : a < b + 1 := by exact_mod_cast hdiff_lt
      omega
    have hcard_z : ((Finset.Icc a b).card : ℤ) = b + 1 - a := Int.card_Icc_of_le a b hnonneg
    have hcard_r : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      exact_mod_cast hcard_z
    rw [hcard_r]
    have ha_ge : -R' / ε - 1 ≤ (a : ℝ) := Int.le_ceil (-R' / ε - 1)
    have hb_le : (b : ℝ) ≤ R' / ε := Int.floor_le (R' / ε)
    have h2_le : (2 : ℝ) ≤ 2 * ε⁻¹ := by
      have h1_le : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
      linarith
    calc
      (b : ℝ) + 1 - (a : ℝ) ≤ R' / ε + 1 - (-R' / ε - 1) := by linarith
      _ = 2 * R' * ε⁻¹ + 2 := by rw [div_eq_mul_inv, neg_div]; ring
      _ ≤ 2 * R' * ε⁻¹ + 2 * ε⁻¹ := by linarith
      _ = (2 * R' + 2) * ε⁻¹ := by ring
  have hB_le : (B.card : ℝ) ≤ C * ε ^ (-(n : ℝ)) := by
    have hB_card : B.card = (Finset.Icc a b).card ^ n := by
      dsimp [B]
      rw [Fintype.card_piFinset]
      simp
    rw [hB_card, Nat.cast_pow]
    calc
      ((Finset.Icc a b).card : ℝ) ^ n ≤ ((2 * R' + 2) * ε⁻¹) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc_le n
      _ = C * (ε⁻¹) ^ n := by dsimp [C]; rw [mul_pow]
      _ = C * ε ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg hε0.le, Real.rpow_natCast, inv_pow]
  exact (Nat.cast_le.mpr hcard_le).trans hB_le

private lemma tendsto_const_div_neg_log_zero (c : ℝ) :
    Tendsto (fun r : ℝ ↦ ((c / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ ↦ c / -Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  exact (continuous_coe_real_ereal.tendsto 0).comp h0

/-- On every bounded subset $F \subseteq \mathbb{R}^n$, the closed $\varepsilon$-mesh cube upper
box-counting dimension equals `Metric.eUpperBoxDim F`. -/
theorem eMeshUpperBoxDim_eq_eUpperBoxDim {n : ℕ} {F : Set (Fin n → ℝ)} (hF : IsBounded F) :
    eMeshUpperBoxDim F = eUpperBoxDim F := by
  refine le_antisymm ?_ ?_
  · have hle :
        boxDimScaleRatio (meshCubeCount · F) ≤ᶠ[𝓝[>] 0]
          boxDimScaleRatio (diamCoveringNumber · F) +
            fun ε : ℝ ↦ ((Real.log ((3 ^ n : ℕ) : ℝ) / -Real.log ε : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hnlog : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε.1 hε.2)
      have hcount := meshCubeCount_le_mul_diamCoveringNumber hF hε.1
      have hlog_le :
          Real.log (meshCubeCount ε F) ≤
            Real.log (diamCoveringNumber ε F) + Real.log ((3 ^ n : ℕ) : ℝ) := by
        rcases (diamCoveringNumber ε F).eq_zero_or_pos with h0 | hpos
        · rw [h0, mul_zero, Nat.le_zero] at hcount
          rw [hcount, h0, Nat.cast_zero, Real.log_zero, zero_add]
          exact Real.log_nonneg (by exact_mod_cast Nat.one_le_pow n 3 (by decide))
        · rcases (meshCubeCount ε F).eq_zero_or_pos with hm0 | hmpos
          · rw [hm0, Nat.cast_zero, Real.log_zero]
            exact add_nonneg (Real.log_nonneg (by exact_mod_cast hpos))
              (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow n 3 (by decide)))
          · have h1 : (meshCubeCount ε F : ℝ) ≤
                (diamCoveringNumber ε F : ℝ) * ((3 ^ n : ℕ) : ℝ) := by
              rw [mul_comm]
              exact_mod_cast hcount
            have h3pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (pow_pos (by decide) n)
            exact (Real.log_le_log (Nat.cast_pos.mpr hmpos) h1).trans_eq
              (Real.log_mul (Nat.cast_pos.mpr hpos).ne' h3pos.ne')
      rw [Pi.add_apply, boxDimScaleRatio_apply, boxDimScaleRatio_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff, ← add_div]
      exact div_le_div_of_nonneg_right hlog_le hnlog.le
    have he_ne_bot : eUpperBoxDim F ≠ ⊥ :=
      ne_bot_of_le_ne_bot EReal.zero_ne_bot (eUpperBoxDim_nonneg F)
    have hlim0 :
        Filter.limsup (fun ε : ℝ ↦ ((Real.log ((3 ^ n : ℕ) : ℝ) / -Real.log ε : ℝ) : EReal))
          (𝓝[>] 0) = 0 :=
      (tendsto_const_div_neg_log_zero (Real.log ((3 ^ n : ℕ) : ℝ))).limsup_eq
    have hadd := EReal.limsup_add_le
      (u := boxDimScaleRatio (diamCoveringNumber · F))
      (v := fun ε : ℝ ↦ ((Real.log ((3 ^ n : ℕ) : ℝ) / -Real.log ε : ℝ) : EReal))
      (f := 𝓝[>] 0)
      (Or.inl he_ne_bot) (Or.inr (by rw [hlim0]; exact EReal.zero_ne_bot))
    calc
      eMeshUpperBoxDim F
        ≤ Filter.limsup
            (boxDimScaleRatio (diamCoveringNumber · F) +
              fun ε : ℝ ↦ ((Real.log ((3 ^ n : ℕ) : ℝ) / -Real.log ε : ℝ) : EReal))
            (𝓝[>] 0) := Filter.limsup_le_limsup hle
      _ ≤ eUpperBoxDim F +
            Filter.limsup
              (fun ε : ℝ ↦ ((Real.log ((3 ^ n : ℕ) : ℝ) / -Real.log ε : ℝ) : EReal))
              (𝓝[>] 0) := hadd
      _ = eUpperBoxDim F := by rw [hlim0, add_zero]
  · refine Filter.limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hnlog : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε.1 hε.2)
    have hle := diamCoveringNumber_le_meshCubeCount hF hε.1
    rw [boxDimScaleRatio_apply, boxDimScaleRatio_apply, EReal.coe_le_coe_iff]
    refine div_le_div_of_nonneg_right ?_ hnlog.le
    rcases (diamCoveringNumber ε F).eq_zero_or_pos with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      rcases (meshCubeCount ε F).eq_zero_or_pos with hm0 | hmpos
      · simp [hm0]
      · exact Real.log_nonneg (by exact_mod_cast hmpos)
    · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hle)

/-- On every bounded subset $F \subseteq \mathbb{R}^n$, the closed $\varepsilon$-mesh cube upper
box-counting dimension equals `Metric.realUpperBoxDim F`. -/
theorem meshUpperBoxDim_eq_realUpperBoxDim {n : ℕ} {F : Set (Fin n → ℝ)} (hF : IsBounded F) :
    meshUpperBoxDim F = realUpperBoxDim F := by
  rw [meshUpperBoxDim_def, realUpperBoxDim_def, eMeshUpperBoxDim_eq_eUpperBoxDim hF]

/-- Power-law upper bound for `Papers.arxiv_2601_15658.meshUpperBoxDim` on bounded subsets of
`Fin n → ℝ`: if `meshCubeCount ε F ≤ C * ε ^ (-s)` for all `ε ∈ (0, r₀)` (`C > 0`, `s ≥ 0`,
`r₀ > 0`), then `meshUpperBoxDim F ≤ s`. -/
theorem meshUpperBoxDim_le_of_rpow {n : ℕ} {F : Set (Fin n → ℝ)} (hF : IsBounded F)
    {C s r₀ : ℝ} (hC : 0 < C) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hcov : ∀ ε, 0 < ε → ε < r₀ → (meshCubeCount ε F : ℝ) ≤ C * ε ^ (-s)) :
    meshUpperBoxDim F ≤ s := by
  rw [meshUpperBoxDim_eq_realUpperBoxDim hF]
  exact realUpperBoxDim_le_of_hasDiamCover_rpow hC hs hr₀ fun ε hε0 hε_lt ↦
    ⟨meshCubeCount ε F, hasDiamCover_meshCubeCount hF hε0, hcov ε hε0 hε_lt⟩

/-- The planar graph of $f : \mathbb{R} \to \mathbb{R}$ over $I \subseteq \mathbb{R}$ embedded
into $\mathbb{R}^2$ (`Fin 2 → ℝ`) via $t \mapsto [t, f(t)]$. -/
def planarGraphVec (I : Set ℝ) (f : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  (fun t ↦ ![t, f t]) '' I

/-- Definitional equality for `Papers.arxiv_2601_15658.planarGraphVec`. -/
lemma planarGraphVec_def (I : Set ℝ) (f : ℝ → ℝ) :
    planarGraphVec I f = (fun t ↦ ![t, f t]) '' I :=
  rfl

/-- Membership characterization for `Papers.arxiv_2601_15658.planarGraphVec`. -/
@[simp, grind =]
lemma mem_planarGraphVec_iff {I : Set ℝ} {f : ℝ → ℝ} {x : Fin 2 → ℝ} :
    x ∈ planarGraphVec I f ↔ ∃ t ∈ I, ![t, f t] = x :=
  Iff.rfl

private lemma isometry_prodToFinTwo : Isometry (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
  fun p q ↦ by simp [edist_pi_def, Fin.univ_succ, Prod.edist_eq]

/-- `Papers.arxiv_2601_15658.planarGraphVec I f` is the image of `Set.graphOn f I` under the
canonical isometry `p ↦ ![p.1, p.2]` from `ℝ × ℝ` to `Fin 2 → ℝ`. -/
lemma planarGraphVec_eq_image_graphOn (I : Set ℝ) (f : ℝ → ℝ) :
    planarGraphVec I f = (fun p : ℝ × ℝ ↦ ![p.1, p.2]) '' Set.graphOn f I := by
  ext x
  simp [planarGraphVec_def, Set.graphOn]

/-- Whenever the graph `(fun t ↦ (t, f t)) '' I` is bounded in `ℝ × ℝ`,
`Papers.arxiv_2601_15658.eMeshUpperBoxDim (Papers.arxiv_2601_15658.planarGraphVec I f)` equals
`Metric.eUpperBoxDim ((fun t ↦ (t, f t)) '' I)`. -/
theorem eMeshUpperBoxDim_planarGraphVec {I : Set ℝ} {f : ℝ → ℝ}
    (hbdd : IsBounded ((fun t ↦ (t, f t)) '' I)) :
    eMeshUpperBoxDim (planarGraphVec I f) = eUpperBoxDim ((fun t ↦ (t, f t)) '' I) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have htb : TotallyBounded ((fun t ↦ (t, f t)) '' I) :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).totallyBounded.subset hR
  have himg_eq : planarGraphVec I f =
      (fun p : ℝ × ℝ ↦ ![p.1, p.2]) '' ((fun t ↦ (t, f t)) '' I) := by
    rw [planarGraphVec_eq_image_graphOn, Set.graphOn]
  have hvec_bdd : IsBounded (planarGraphVec I f) :=
    himg_eq ▸ isometry_prodToFinTwo.lipschitzWith.isBounded_image hbdd
  rw [eMeshUpperBoxDim_eq_eUpperBoxDim hvec_bdd, himg_eq]
  exact isometry_prodToFinTwo.biLipschitzOnWith.eUpperBoxDim_image htb

/-- Whenever the graph `(fun t ↦ (t, f t)) '' I` is bounded in `ℝ × ℝ`,
`Papers.arxiv_2601_15658.meshUpperBoxDim (Papers.arxiv_2601_15658.planarGraphVec I f)` equals
`Metric.realUpperBoxDim ((fun t ↦ (t, f t)) '' I)`. -/
theorem meshUpperBoxDim_planarGraphVec {I : Set ℝ} {f : ℝ → ℝ}
    (hbdd : IsBounded ((fun t ↦ (t, f t)) '' I)) :
    meshUpperBoxDim (planarGraphVec I f) = realUpperBoxDim ((fun t ↦ (t, f t)) '' I) := by
  rw [meshUpperBoxDim_def, realUpperBoxDim_def, eMeshUpperBoxDim_planarGraphVec hbdd]

/-- Sanity check: `Papers.arxiv_2601_15658.meshUpperBoxDim` of the graph of the zero function on
$[0, 1]$ equals $1$. -/
theorem meshUpperBoxDim_planarGraphVec_zero_Icc_zero_one :
    meshUpperBoxDim (planarGraphVec (Icc (0 : ℝ) 1) (fun _ ↦ 0)) = 1 := by
  let emb : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
  have hemb : Isometry emb := fun x y ↦ by simp [emb, Prod.edist_eq]
  have hbdd : IsBounded ((fun t ↦ (t, (0 : ℝ))) '' Icc (0 : ℝ) 1) :=
    hemb.lipschitzWith.isBounded_image (isBounded_Icc 0 1)
  rw [meshUpperBoxDim_planarGraphVec hbdd]
  change realUpperBoxDim (emb '' Icc (0 : ℝ) 1) = 1
  rw [hemb.biLipschitzOnWith.realUpperBoxDim_image isCompact_Icc.totallyBounded,
    realUpperBoxDim_Icc zero_lt_one]

end MeshBoxDimension

end Papers.arxiv_2601_15658

end
