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

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_06801.FreudenthalKuhn
public import Papers.arxiv_2607_06801.RadialDistortion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdivision of Simplices in Spaces of Constant Non-Zero Curvature

This module formalizes Section 3 (`sec:mainConstruction`: Theorem 3.1 `thm:main`, Equations `eq:h`
and `eq:bounds_fatness`, and Remark 3.2 `remark:circumradius_dependence`) of Boissonnat, Dal Poz
Kourimska, Ghosh, and Wintraecken (arXiv:2607.06801v1): intrinsic geodesic distance on
$\mathbb{S}_\kappa^d$ and $\mathbb{H}_\kappa^d$, cap height $h(r)$ as a function of circumradius
$r$, Euclidean chord versus curved geodesic edge-length comparisons, the fatness lower bound
for factor-$k$ Freudenthal–Kuhn subdivisions under radial projection, a concrete counterexample to
the intermediate negative-curvature edge estimate at `mainArXiv.tex:508–509`, and a concrete
non-vacuity witness in both positive and negative curvature.

## Main declarations

* `sphereGeodesicDist`, `hyperboloidGeodesicDist`, `curvedGeodesicDist`: intrinsic geodesic
  distances on $\mathbb{S}_\kappa^d$ and $\mathbb{H}_\kappa^d$.
* `capHeight`, `capHeight_pos_of_pos_curv`, `capHeight_ge_of_neg_curv`,
  `capHeight_zero_at_hemisphere`: cap height $h$ from circumradius $r$ (`eq:h`) and hemisphere
  degeneration (Remark 3.2).
* `chord_le_sphereGeodesicDist`, `chord_le_hyperboloidGeodesicDist_mul`: comparison between
  Euclidean chord length in $\Pi_h$ and intrinsic geodesic distance on $\mathbb{S}_\kappa^d$ and
  $\mathbb{H}_\kappa^d$.
* `curvedSubSimplexLongestEdgeUpper_le_pos_curv`,
  `curvedSubSimplexLongestEdgeUpper_le_neg_curv`: upper bounds on subsimplex edge lengths in
  positive and negative curvature.
* `main_subdivision_fatness_pos_curv`, `main_subdivision_fatness_neg_curv`: main subdivision
  fatness lower bounds (Theorem 3.1 `thm:main`, Equation `eq:bounds_fatness`).
* `neg_curv_edge_step_counterexample`: counterexample to the intermediate negative-curvature
  edge inequality at `mainArXiv.tex:508–509`.
* `nonvacuous_main_theorem_witness`: concrete non-degenerate simplices in $\mathbb{S}_1^2$ and
  $\mathbb{H}_{-1}^2$ satisfying all hypotheses of Theorem 3.1 jointly.

## Source correspondence

* `mainArXiv.tex`, Section 3 ("Subdivision of Simplices of Constant Curvature", lines 443–534):
  Theorem 3.1 (`thm:main`), Remark 3.2 (`remark:circumradius_dependence`), Equation `eq:h`, and
  Equation `eq:bounds_fatness`.

## Formalization Notes

* At `mainArXiv.tex:508–509` (`arXiv:2607.06801v1`), the intermediate edge-length bound for
  $\kappa < 0$ is written as
  $\mathrm{length}(e_T) \le \frac{1}{k} \|M\| \|M^{-1}\| \sqrt{\kappa} h\,
  \mathrm{length}(e_\Delta)$
  (with $\sqrt{\kappa}$ for $\kappa < 0$ and omitting the chord-to-geodesic ratio
  $\sinh(\sqrt{|\kappa|}\ell/2)/(\sqrt{|\kappa|}\ell/2) \le \sqrt{|\kappa|} h$). The sharp bound
  has factor $(|\kappa| h^2) = \cosh^2(\sqrt{|\kappa|} r)$, yielding denominator
  $\cosh^{3d+1}(\sqrt{|\kappa|} r) \|M\|^d \|M^{-1}\|^d$ in `main_subdivision_fatness_neg_curv`.
  See `neg_curv_edge_step_counterexample` and `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace BigOperators
open Set MeasureTheory

namespace Papers.arxiv_2607_06801

/-! ### 1. Intrinsic Geodesic Distances on $\mathbb{S}_\kappa^d$ and $\mathbb{H}_\kappa^d$ -/

/-- Intrinsic spherical geodesic distance on $\mathbb{S}_\kappa^d$ ($\kappa > 0$), given by
$\frac{1}{\sqrt{\kappa}} \arccos(\kappa \langle x, y \rangle_{\mathbb{R}^{d+1}})$. -/
noncomputable def sphereGeodesicDist {d : ℕ} (κ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (1 / Real.sqrt κ) * Real.arccos (κ * ambientEuclideanInner x y)

theorem sphereGeodesicDist_def {d : ℕ} (κ : ℝ) (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    sphereGeodesicDist κ x y =
      (1 / Real.sqrt κ) * Real.arccos (κ * ambientEuclideanInner x y) := by rfl

theorem sphereGeodesicDist_nonneg {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : 0 ≤ sphereGeodesicDist κ x y := by
  rw [sphereGeodesicDist_def]
  exact mul_nonneg (by positivity) (Real.arccos_nonneg _)

theorem sphereGeodesicDist_comm {d : ℕ} (κ : ℝ) (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    sphereGeodesicDist κ x y = sphereGeodesicDist κ y x := by
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def, ambientEuclideanInner_comm]

@[simp]
theorem sphereGeodesicDist_self {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {x : EuclideanSpace ℝ (Fin d) × ℝ} (hx : x ∈ sphereModel d κ) :
    sphereGeodesicDist κ x x = 0 := by
  rw [mem_sphereModel_iff] at hx
  rw [sphereGeodesicDist_def, ambientEuclideanInner_self, hx,
    mul_one_div_cancel (ne_of_gt hκ), Real.arccos_one, mul_zero]

/-- Intrinsic hyperbolic geodesic distance on $\mathbb{H}_\kappa^d$ ($\kappa < 0$), given by
$\frac{1}{\sqrt{|\kappa|}} \mathrm{arcosh}(|\kappa| (-\langle x, y \rangle_{\mathbb{R}^{d,1}}))$. -/
noncomputable def hyperboloidGeodesicDist {d : ℕ} (κ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (1 / Real.sqrt |κ|) * Real.arcosh (|κ| * (-minkowskiInner x y))

theorem hyperboloidGeodesicDist_def {d : ℕ} (κ : ℝ) (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    hyperboloidGeodesicDist κ x y =
      (1 / Real.sqrt |κ|) * Real.arcosh (|κ| * (-minkowskiInner x y)) := by rfl

theorem hyperboloidGeodesicDist_nonneg {d : ℕ} (κ : ℝ)
    {x y : EuclideanSpace ℝ (Fin d) × ℝ} (hxy : 1 ≤ |κ| * (-minkowskiInner x y)) :
    0 ≤ hyperboloidGeodesicDist κ x y := by
  rw [hyperboloidGeodesicDist_def]
  exact mul_nonneg (by positivity) (Real.arcosh_nonneg hxy)

theorem hyperboloidGeodesicDist_comm {d : ℕ} (κ : ℝ) (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    hyperboloidGeodesicDist κ x y = hyperboloidGeodesicDist κ y x := by
  rw [hyperboloidGeodesicDist_def, hyperboloidGeodesicDist_def, minkowskiInner_comm]

@[simp]
theorem hyperboloidGeodesicDist_self {d : ℕ} {κ : ℝ} (hκ : κ < 0)
    {x : EuclideanSpace ℝ (Fin d) × ℝ} (hx : x ∈ hyperboloidModel d κ) :
    hyperboloidGeodesicDist κ x x = 0 := by
  rw [hyperboloidGeodesicDist_def]
  rw [mem_hyperboloidModel_iff] at hx
  rw [minkowskiInner_self, hx.1, abs_of_neg hκ]
  have h1 : (-κ) * -(1 / κ) = 1 := by
    field_simp [ne_of_lt hκ]
  rw [h1, Real.arcosh_zero, mul_zero]

/-- Unified intrinsic geodesic distance on the constant-curvature model space: spherical for
$\kappa > 0$ and hyperbolic for $\kappa \le 0$. -/
noncomputable def curvedGeodesicDist {d : ℕ} (κ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if 0 < κ then sphereGeodesicDist κ x y else hyperboloidGeodesicDist κ x y

theorem curvedGeodesicDist_def {d : ℕ} (κ : ℝ) (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    curvedGeodesicDist κ x y =
      if 0 < κ then sphereGeodesicDist κ x y else hyperboloidGeodesicDist κ x y := by rfl

theorem curvedGeodesicDist_of_pos {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    curvedGeodesicDist κ x y = sphereGeodesicDist κ x y := by
  simp [curvedGeodesicDist, hκ]

theorem curvedGeodesicDist_of_neg {d : ℕ} {κ : ℝ} (hκ : κ < 0)
    (x y : EuclideanSpace ℝ (Fin d) × ℝ) :
    curvedGeodesicDist κ x y = hyperboloidGeodesicDist κ x y := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [curvedGeodesicDist, this]

/-! ### 2. Cap Height `eq:h` and Circumradius Geometry (Theorem 3.1 & Remark 3.2) -/

/-- The height $h$ of the horizontal hyperplane $\Pi_h$ supporting a simplex of circumradius $r$
in curvature $\kappa \ne 0$ (`eq:h`):
$$h = \begin{cases}
  \frac{1}{\sqrt{\kappa}} \cos(\sqrt{\kappa} r) & \text{if } \kappa > 0, \\
  \frac{1}{\sqrt{|\kappa|}} \cosh(\sqrt{|\kappa|} r) & \text{if } \kappa < 0.
\end{cases}$$ -/
noncomputable def capHeight (κ r : ℝ) : ℝ :=
  if 0 < κ then (1 / Real.sqrt κ) * Real.cos (Real.sqrt κ * r)
  else (1 / Real.sqrt |κ|) * Real.cosh (Real.sqrt |κ| * r)

theorem capHeight_def (κ r : ℝ) :
    capHeight κ r =
      if 0 < κ then (1 / Real.sqrt κ) * Real.cos (Real.sqrt κ * r)
      else (1 / Real.sqrt |κ|) * Real.cosh (Real.sqrt |κ| * r) := by rfl

theorem capHeight_of_pos {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    capHeight κ r = (1 / Real.sqrt κ) * Real.cos (Real.sqrt κ * r) := by
  simp [capHeight, hκ]

theorem capHeight_of_neg {κ : ℝ} (hκ : κ < 0) (r : ℝ) :
    capHeight κ r = (1 / Real.sqrt |κ|) * Real.cosh (Real.sqrt |κ| * r) := by
  have : ¬ 0 < κ := not_lt.mpr (le_of_lt hκ)
  simp [capHeight, this]

/-- For $\kappa > 0$ and circumradius $0 \le r < \frac{\pi}{2\sqrt{\kappa}}$ (strictly less than
the open-hemisphere circumradius of $\mathbb{S}_\kappa^d$), $0 < h \le \frac{1}{\sqrt{\kappa}}$. -/
theorem capHeight_pos_of_pos_curv {κ r : ℝ} (hκ : 0 < κ)
    (hr0 : 0 ≤ r) (hr : r < Real.pi / (2 * Real.sqrt κ)) :
    0 < capHeight κ r ∧ capHeight κ r ≤ 1 / Real.sqrt κ := by
  rw [capHeight_of_pos hκ]
  have hsqrtκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have harg_nonneg : 0 ≤ Real.sqrt κ * r := mul_nonneg (le_of_lt hsqrtκ) hr0
  have harg_lt : Real.sqrt κ * r < Real.pi / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hr
    linarith
  have hcos_pos : 0 < Real.cos (Real.sqrt κ * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  refine ⟨mul_pos (by positivity) hcos_pos, ?_⟩
  calc (1 / Real.sqrt κ) * Real.cos (Real.sqrt κ * r)
      ≤ (1 / Real.sqrt κ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
    _ = 1 / Real.sqrt κ := mul_one _

/-- Remark 3.2 (`remark:circumradius_dependence`): when $\kappa > 0$ and
$r = \frac{\pi}{2\sqrt{\kappa}}$, the cap height $h$ vanishes so radial projection degenerates. -/
theorem capHeight_zero_at_hemisphere {κ : ℝ} (hκ : 0 < κ) :
    capHeight κ (Real.pi / (2 * Real.sqrt κ)) = 0 := by
  rw [capHeight_of_pos hκ]
  have hsqrtκ : Real.sqrt κ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hκ)
  have harg : Real.sqrt κ * (Real.pi / (2 * Real.sqrt κ)) = Real.pi / 2 := by
    field_simp [hsqrtκ]
  rw [harg, Real.cos_pi_div_two, mul_zero]

/-- For $\kappa < 0$ and any finite circumradius $r \ge 0$, $\frac{1}{\sqrt{|\kappa|}} \le h$. -/
theorem capHeight_ge_of_neg_curv {κ r : ℝ} (hκ : κ < 0) (_hr0 : 0 ≤ r) :
    1 / Real.sqrt |κ| ≤ capHeight κ r := by
  rw [capHeight_of_neg hκ]
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hcosh_ge : 1 ≤ Real.cosh (Real.sqrt |κ| * r) := Real.one_le_cosh _
  calc 1 / Real.sqrt |κ| = (1 / Real.sqrt |κ|) * 1 := (mul_one _).symm
    _ ≤ (1 / Real.sqrt |κ|) * Real.cosh (Real.sqrt |κ| * r) :=
        mul_le_mul_of_nonneg_left hcosh_ge (by positivity)

/-- The north pole $\frac{1}{\sqrt{\kappa}} e_{d+1}$ on $\mathbb{S}_\kappa^d$ ($\kappa > 0$). -/
noncomputable def spherePole (d : ℕ) (κ : ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (0, 1 / Real.sqrt κ)

/-- The apex $\frac{1}{\sqrt{|\kappa|}} e_{d+1}$ on $\mathbb{H}_\kappa^d$ ($\kappa < 0$). -/
noncomputable def hyperboloidPole (d : ℕ) (κ : ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (0, 1 / Real.sqrt |κ|)

/-- A point $w \in \mathbb{S}_\kappa^d$ lies at intrinsic geodesic distance
$r \in [0, \pi/\sqrt{\kappa}]$ from `spherePole d κ` iff its height equals `capHeight κ r`. -/
theorem sphereGeodesicDist_pole_eq_iff {d : ℕ} {κ r : ℝ} (hκ : 0 < κ)
    (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / Real.sqrt κ)
    {w : EuclideanSpace ℝ (Fin d) × ℝ} (hw : w ∈ sphereModel d κ) :
    sphereGeodesicDist κ (spherePole d κ) w = r ↔ w.2 = capHeight κ r := by
  rw [sphereGeodesicDist_def, capHeight_of_pos hκ]
  have hsqrtκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsqrtκ_ne : Real.sqrt κ ≠ 0 := ne_of_gt hsqrtκ
  have hinner : κ * ambientEuclideanInner (spherePole d κ) w = Real.sqrt κ * w.2 := by
    rw [spherePole, ambientEuclideanInner_def, inner_zero_left, zero_add]
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt (le_of_lt hκ)
    calc κ * (1 / Real.sqrt κ * w.2) = (Real.sqrt κ * Real.sqrt κ) * (1 / Real.sqrt κ * w.2) := by
          rw [hsq]
      _ = Real.sqrt κ * w.2 := by field_simp [hsqrtκ_ne]
  rw [hinner]
  rw [mem_sphereModel_iff] at hw
  have hw2_sq : w.2 ^ 2 ≤ 1 / κ := by linarith [sq_nonneg ‖w.1‖]
  have hw2_abs : |w.2| ≤ 1 / Real.sqrt κ := by
    rw [← Real.sqrt_sq (abs_nonneg w.2), sq_abs, ← Real.sqrt_one,
      ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt hw2_sq
  have harg_bounds : -1 ≤ Real.sqrt κ * w.2 ∧ Real.sqrt κ * w.2 ≤ 1 := by
    have habs : |Real.sqrt κ * w.2| ≤ 1 := by
      rw [abs_mul, abs_of_pos hsqrtκ]
      calc Real.sqrt κ * |w.2| ≤ Real.sqrt κ * (1 / Real.sqrt κ) :=
            mul_le_mul_of_nonneg_left hw2_abs (le_of_lt hsqrtκ)
        _ = 1 := mul_one_div_cancel hsqrtκ_ne
    exact abs_le.mp habs
  have hr_bounds : 0 ≤ Real.sqrt κ * r ∧ Real.sqrt κ * r ≤ Real.pi := by
    refine ⟨mul_nonneg (le_of_lt hsqrtκ) hr0, ?_⟩
    rwa [le_div_iff₀ hsqrtκ, mul_comm] at hr
  constructor
  · intro hdist
    have harccos : Real.arccos (Real.sqrt κ * w.2) = Real.sqrt κ * r := by
      have h1 : (1 / Real.sqrt κ) * Real.arccos (Real.sqrt κ * w.2) = r := hdist
      field_simp [hsqrtκ_ne] at h1
      linarith
    have hcos := congrArg Real.cos harccos
    rw [Real.cos_arccos harg_bounds.1 harg_bounds.2] at hcos
    field_simp [hsqrtκ_ne]
    linarith
  · intro hw2
    have harg : Real.sqrt κ * w.2 = Real.cos (Real.sqrt κ * r) := by
      rw [hw2]
      field_simp [hsqrtκ_ne]
    rw [harg, Real.arccos_cos hr_bounds.1 hr_bounds.2]
    field_simp [hsqrtκ_ne]

/-- A point $w \in \mathbb{H}_\kappa^d$ lies at intrinsic geodesic distance $r \ge 0$ from
`hyperboloidPole d κ` if and only if its height coordinate equals `capHeight κ r`. -/
theorem hyperboloidGeodesicDist_pole_eq_iff {d : ℕ} {κ r : ℝ} (hκ : κ < 0) (hr0 : 0 ≤ r)
    {w : EuclideanSpace ℝ (Fin d) × ℝ} (hw : w ∈ hyperboloidModel d κ) :
    hyperboloidGeodesicDist κ (hyperboloidPole d κ) w = r ↔ w.2 = capHeight κ r := by
  rw [hyperboloidGeodesicDist_def, capHeight_of_neg hκ]
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hsqrtκ : 0 < Real.sqrt |κ| := Real.sqrt_pos.mpr hκpos
  have hsqrtκ_ne : Real.sqrt |κ| ≠ 0 := ne_of_gt hsqrtκ
  have hinner : |κ| * (-minkowskiInner (hyperboloidPole d κ) w) = Real.sqrt |κ| * w.2 := by
    rw [hyperboloidPole, minkowskiInner_def, inner_zero_left, zero_sub, neg_neg]
    have hsq : Real.sqrt |κ| * Real.sqrt |κ| = |κ| := Real.mul_self_sqrt (le_of_lt hκpos)
    calc |κ| * (1 / Real.sqrt |κ| * w.2) =
          (Real.sqrt |κ| * Real.sqrt |κ|) * (1 / Real.sqrt |κ| * w.2) := by rw [hsq]
      _ = Real.sqrt |κ| * w.2 := by field_simp [hsqrtκ_ne]
  rw [hinner]
  rw [mem_hyperboloidModel_iff] at hw
  rw [abs_of_neg hκ] at hsqrtκ hsqrtκ_ne ⊢
  have hw2_ge : 1 / Real.sqrt (-κ) ≤ w.2 := by
    have h1 : 1 / (-κ) ≤ w.2 ^ 2 := by
      have : 1 / κ = -(1 / (-κ)) := by field_simp [ne_of_lt hκ]
      linarith [hw.1, sq_nonneg ‖w.1‖]
    calc 1 / Real.sqrt (-κ) = Real.sqrt (1 / (-κ)) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt (w.2 ^ 2) := Real.sqrt_le_sqrt h1
      _ = w.2 := Real.sqrt_sq (le_of_lt hw.2)
  have harg_ge : 1 ≤ Real.sqrt (-κ) * w.2 := by
    calc 1 = Real.sqrt (-κ) * (1 / Real.sqrt (-κ)) := (mul_one_div_cancel hsqrtκ_ne).symm
      _ ≤ Real.sqrt (-κ) * w.2 := mul_le_mul_of_nonneg_left hw2_ge (le_of_lt hsqrtκ)
  constructor
  · intro hdist
    have harcosh : Real.arcosh (Real.sqrt (-κ) * w.2) = Real.sqrt (-κ) * r := by
      have h1 : (1 / Real.sqrt (-κ)) * Real.arcosh (Real.sqrt (-κ) * w.2) = r := hdist
      field_simp [hsqrtκ_ne] at h1
      linarith
    have hcosh := congrArg Real.cosh harcosh
    rw [Real.cosh_arcosh harg_ge] at hcosh
    field_simp [hsqrtκ_ne]
    linarith
  · intro hw2
    have harg : Real.sqrt (-κ) * w.2 = Real.cosh (Real.sqrt (-κ) * r) := by
      rw [hw2]
      field_simp [hsqrtκ_ne]
    rw [harg, Real.arcosh_cosh (mul_nonneg (le_of_lt hsqrtκ) hr0)]
    field_simp [hsqrtκ_ne]

/-! ### 3. Chord Length vs. Intrinsic Geodesic Distance on $\partial D$ -/

/-- In positive curvature $\kappa > 0$, the Euclidean chord length $\|p - q\|$ between two points on
$\partial D$ is at most the spherical geodesic distance between $\rho(p) = (p, h)$ and
$\rho(q) = (q, h)$ on $\mathbb{S}_\kappa^d$ (Step 3 of Theorem 3.1). -/
theorem chord_le_sphereGeodesicDist {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (_hh : 0 < h)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : ‖p‖ ^ 2 + h ^ 2 = 1 / κ) (hq : ‖q‖ ^ 2 + h ^ 2 = 1 / κ) :
    ‖p - q‖ ≤ sphereGeodesicDist κ (radialProj κ h p) (radialProj κ h q) := by
  have hp_bd : κ * radialScaleSq κ h p = 1 := by
    rw [radialScaleSq_of_pos hκ, hp]
    exact mul_one_div_cancel (ne_of_gt hκ)
  have hq_bd : κ * radialScaleSq κ h q = 1 := by
    rw [radialScaleSq_of_pos hκ, hq]
    exact mul_one_div_cancel (ne_of_gt hκ)
  rw [radialProj_eq_self_of_mem_boundary hp_bd, radialProj_eq_self_of_mem_boundary hq_bd,
    sphereGeodesicDist_def]
  have hsqrtκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsqrtκ_ne : Real.sqrt κ ≠ 0 := ne_of_gt hsqrtκ
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hpq_norm_sq := norm_sub_sq_real p q
  have hinner_eq : κ * ambientEuclideanInner (p, h) (q, h) = 1 - (κ / 2) * ‖p - q‖ ^ 2 := by
    rw [ambientEuclideanInner_def]
    have h1 : ⟪p, q⟫_ℝ + h * h = 1 / κ - (1 / 2) * ‖p - q‖ ^ 2 := by linarith
    rw [h1]
    field_simp [hκ_ne]
  have hp_le : ‖p‖ ≤ 1 / Real.sqrt κ := by
    have : ‖p‖ ^ 2 ≤ 1 / κ := by linarith [sq_nonneg h]
    calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
      _ ≤ Real.sqrt (1 / κ) := Real.sqrt_le_sqrt this
      _ = 1 / Real.sqrt κ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hq_le : ‖q‖ ≤ 1 / Real.sqrt κ := by
    have : ‖q‖ ^ 2 ≤ 1 / κ := by linarith [sq_nonneg h]
    calc ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
      _ ≤ Real.sqrt (1 / κ) := Real.sqrt_le_sqrt this
      _ = 1 / Real.sqrt κ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hpq_le : ‖p - q‖ ≤ 2 / Real.sqrt κ := by
    calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
      _ ≤ 1 / Real.sqrt κ + 1 / Real.sqrt κ := add_le_add hp_le hq_le
      _ = 2 / Real.sqrt κ := by ring
  have harg_bounds : -1 ≤ κ * ambientEuclideanInner (p, h) (q, h) ∧
      κ * ambientEuclideanInner (p, h) (q, h) ≤ 1 := by
    rw [hinner_eq]
    refine ⟨?_, by linarith [show 0 ≤ (κ / 2) * ‖p - q‖ ^ 2 by positivity]⟩
    have hsq_le : ‖p - q‖ ^ 2 ≤ 4 / κ := by
      calc ‖p - q‖ ^ 2 ≤ (2 / Real.sqrt κ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpq_le 2
        _ = 4 / κ := by rw [div_pow, Real.sq_sqrt (le_of_lt hκ)]; norm_num
    have : (κ / 2) * ‖p - q‖ ^ 2 ≤ 2 := by
      calc (κ / 2) * ‖p - q‖ ^ 2 ≤ (κ / 2) * (4 / κ) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 2 := by field_simp [hκ_ne]; norm_num
    linarith
  set θ := Real.arccos (κ * ambientEuclideanInner (p, h) (q, h)) with hθ_def
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
  have hcosθ : Real.cos θ = 1 - (κ / 2) * ‖p - q‖ ^ 2 := by
    rw [hθ_def, Real.cos_arccos harg_bounds.1 harg_bounds.2, hinner_eq]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = ((Real.sqrt κ / 2) * ‖p - q‖) ^ 2 := by
    have hhalf : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
      have := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith
    rw [hhalf, hcosθ]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ)
    calc (1 - (1 - κ / 2 * ‖p - q‖ ^ 2)) / 2
        = (Real.sqrt κ ^ 2 / 4) * ‖p - q‖ ^ 2 := by rw [hsq]; ring
      _ = ((Real.sqrt κ / 2) * ‖p - q‖) ^ 2 := by ring
  have hθ_le_pi : θ / 2 ≤ Real.pi / 2 := by
    linarith [Real.arccos_le_pi (κ * ambientEuclideanInner (p, h) (q, h))]
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_eq : Real.sin (θ / 2) = (Real.sqrt κ / 2) * ‖p - q‖ := by
    have h1 := congrArg Real.sqrt hsin_sq
    rwa [Real.sqrt_sq hsin_nonneg, Real.sqrt_sq (by positivity)] at h1
  have hsin_le := Real.sin_le (by positivity : 0 ≤ θ / 2)
  rw [hsin_eq] at hsin_le
  calc ‖p - q‖ = (2 / Real.sqrt κ) * ((Real.sqrt κ / 2) * ‖p - q‖) := by
        field_simp [hsqrtκ_ne]
    _ ≤ (2 / Real.sqrt κ) * (θ / 2) := mul_le_mul_of_nonneg_left hsin_le (by positivity)
    _ = (1 / Real.sqrt κ) * θ := by ring

private theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t * Real.sinh t) t := by
    intro t _
    have hd1 : HasDerivAt (fun s ↦ s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have hd2 := hd1.sub (Real.hasDerivAt_sinh t)
    convert hd2 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (by fun_prop)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact mul_nonneg ht'.1 (Real.sinh_nonneg_iff.mpr ht'.1))
  have h0 : f 0 ≤ f u := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
  dsimp [f] at h0
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- In negative curvature $\kappa < 0$, the Euclidean chord length $\|p - q\|$ between two points
on $\partial D$ is bounded above by $\sqrt{|\kappa|} h$ times the hyperbolic geodesic distance
between $\rho(p) = (p, h)$ and $\rho(q) = (q, h)$ on $\mathbb{H}_\kappa^d$. -/
theorem chord_le_hyperboloidGeodesicDist_mul {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : ‖p‖ ^ 2 - h ^ 2 = 1 / κ) (hq : ‖q‖ ^ 2 - h ^ 2 = 1 / κ) :
    ‖p - q‖ ≤
      (Real.sqrt |κ| * h) *
        hyperboloidGeodesicDist κ (radialProj κ h p) (radialProj κ h q) := by
  have hp_bd : κ * radialScaleSq κ h p = 1 := by
    rw [radialScaleSq_of_neg hκ, hp]
    exact mul_one_div_cancel (ne_of_lt hκ)
  have hq_bd : κ * radialScaleSq κ h q = 1 := by
    rw [radialScaleSq_of_neg hκ, hq]
    exact mul_one_div_cancel (ne_of_lt hκ)
  rw [radialProj_eq_self_of_mem_boundary hp_bd, radialProj_eq_self_of_mem_boundary hq_bd,
    hyperboloidGeodesicDist_def]
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hsqrtκ : 0 < Real.sqrt |κ| := Real.sqrt_pos.mpr hκpos
  have hsqrtκ_ne : Real.sqrt |κ| ≠ 0 := ne_of_gt hsqrtκ
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hpq_norm_sq := norm_sub_sq_real p q
  have hinner_eq : |κ| * (-minkowskiInner (p, h) (q, h)) = 1 + (|κ| / 2) * ‖p - q‖ ^ 2 := by
    rw [minkowskiInner_def, abs_of_neg hκ]
    have h1 : -(⟪p, q⟫_ℝ - h * h) = -(1 / κ) + (1 / 2) * ‖p - q‖ ^ 2 := by linarith
    rw [h1]
    field_simp [ne_of_lt hκ]
    ring
  have hp_sq : ‖p‖ ^ 2 = h ^ 2 - 1 / |κ| := by
    rw [abs_of_neg hκ]
    have : 1 / (-κ) = -(1 / κ) := by field_simp [ne_of_lt hκ]
    linarith
  have hq_sq : ‖q‖ ^ 2 = h ^ 2 - 1 / |κ| := by
    rw [abs_of_neg hκ]
    have : 1 / (-κ) = -(1 / κ) := by field_simp [ne_of_lt hκ]
    linarith
  have harg_ge : 1 ≤ |κ| * (-minkowskiInner (p, h) (q, h)) := by
    rw [hinner_eq]
    linarith [show 0 ≤ (|κ| / 2) * ‖p - q‖ ^ 2 by positivity]
  set ψ := Real.arcosh (|κ| * (-minkowskiInner (p, h) (q, h))) with hψ_def
  have hψ_nonneg : 0 ≤ ψ := Real.arcosh_nonneg harg_ge
  have hcoshψ : Real.cosh ψ = 1 + (|κ| / 2) * ‖p - q‖ ^ 2 := by
    rw [hψ_def, Real.cosh_arcosh harg_ge, hinner_eq]
  have hsinh_sq : Real.sinh (ψ / 2) ^ 2 = ((Real.sqrt |κ| / 2) * ‖p - q‖) ^ 2 := by
    have hhalf : Real.sinh (ψ / 2) ^ 2 = (Real.cosh ψ - 1) / 2 := by
      have := Real.cosh_sq_sub_sinh_sq (ψ / 2)
      have h2 := Real.cosh_two_mul (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at h2
      linarith
    rw [hhalf, hcoshψ]
    have hsq : Real.sqrt |κ| ^ 2 = |κ| := Real.sq_sqrt (le_of_lt hκpos)
    calc (1 + |κ| / 2 * ‖p - q‖ ^ 2 - 1) / 2
        = (Real.sqrt |κ| ^ 2 / 4) * ‖p - q‖ ^ 2 := by rw [hsq]; ring
      _ = ((Real.sqrt |κ| / 2) * ‖p - q‖) ^ 2 := by ring
  have hsinh_nonneg : 0 ≤ Real.sinh (ψ / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hsinh_eq : Real.sinh (ψ / 2) = (Real.sqrt |κ| / 2) * ‖p - q‖ := by
    have h1 := congrArg Real.sqrt hsinh_sq
    rwa [Real.sqrt_sq hsinh_nonneg, Real.sqrt_sq (by positivity)] at h1
  have hcosh_le : Real.cosh (ψ / 2) ≤ Real.sqrt |κ| * h := by
    have hcosh_sq : Real.cosh (ψ / 2) ^ 2 = 1 + (|κ| / 4) * ‖p - q‖ ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (ψ / 2)
      rw [hsinh_sq] at this
      have hsq : Real.sqrt |κ| ^ 2 = |κ| := Real.sq_sqrt (le_of_lt hκpos)
      calc Real.cosh (ψ / 2) ^ 2 = 1 + (Real.sqrt |κ| / 2 * ‖p - q‖) ^ 2 := by linarith
        _ = 1 + (Real.sqrt |κ| ^ 2 / 4) * ‖p - q‖ ^ 2 := by ring
        _ = 1 + (|κ| / 4) * ‖p - q‖ ^ 2 := by rw [hsq]
    have hpq_sq_le : ‖p - q‖ ^ 2 ≤ 4 * (h ^ 2 - 1 / |κ|) := by
      have hsub_nonneg : 0 ≤ h ^ 2 - 1 / |κ| := by linarith [sq_nonneg ‖p‖]
      have hp_le : ‖p‖ ≤ Real.sqrt (h ^ 2 - 1 / |κ|) := by
        rw [← Real.sqrt_sq (norm_nonneg p), hp_sq]
      have hq_le : ‖q‖ ≤ Real.sqrt (h ^ 2 - 1 / |κ|) := by
        rw [← Real.sqrt_sq (norm_nonneg q), hq_sq]
      have hpq_le : ‖p - q‖ ≤ 2 * Real.sqrt (h ^ 2 - 1 / |κ|) := by
        calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
          _ ≤ Real.sqrt (h ^ 2 - 1 / |κ|) + Real.sqrt (h ^ 2 - 1 / |κ|) := add_le_add hp_le hq_le
          _ = 2 * Real.sqrt (h ^ 2 - 1 / |κ|) := by ring
      calc ‖p - q‖ ^ 2 ≤ (2 * Real.sqrt (h ^ 2 - 1 / |κ|)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpq_le 2
        _ = 4 * (h ^ 2 - 1 / |κ|) := by rw [mul_pow, Real.sq_sqrt hsub_nonneg]; norm_num
    have hsq_bound : Real.cosh (ψ / 2) ^ 2 ≤ (Real.sqrt |κ| * h) ^ 2 := by
      rw [hcosh_sq, mul_pow, Real.sq_sqrt (le_of_lt hκpos)]
      calc 1 + (|κ| / 4) * ‖p - q‖ ^ 2
          ≤ 1 + (|κ| / 4) * (4 * (h ^ 2 - 1 / |κ|)) := by gcongr
        _ = |κ| * h ^ 2 := by field_simp [ne_of_gt hκpos]; ring
    calc Real.cosh (ψ / 2) = Real.sqrt (Real.cosh (ψ / 2) ^ 2) :=
          (Real.sqrt_sq (le_of_lt (Real.cosh_pos _))).symm
      _ ≤ Real.sqrt ((Real.sqrt |κ| * h) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt |κ| * h := Real.sqrt_sq (by positivity)
  have hsinh_le := sinh_le_mul_cosh (div_nonneg hψ_nonneg zero_le_two)
  rw [hsinh_eq] at hsinh_le
  have hprod : (Real.sqrt |κ| / 2) * ‖p - q‖ ≤ (ψ / 2) * (Real.sqrt |κ| * h) :=
    hsinh_le.trans (mul_le_mul_of_nonneg_left hcosh_le (div_nonneg hψ_nonneg zero_le_two))
  calc ‖p - q‖ = (2 / Real.sqrt |κ|) * ((Real.sqrt |κ| / 2) * ‖p - q‖) := by
        field_simp [hsqrtκ_ne]
    _ ≤ (2 / Real.sqrt |κ|) * ((ψ / 2) * (Real.sqrt |κ| * h)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (Real.sqrt |κ| * h) * ((1 / Real.sqrt |κ|) * ψ) := by ring

/-! ### 4. Main Subdivision Fatness Theorem (Theorem 3.1, Equation `eq:bounds_fatness`) -/

/-- The Riemannian volume of the radial projection $\rho(\tilde{T}) \subseteq C$ of a Euclidean
$d$-simplex $\tilde{T} \subseteq D$. -/
noncomputable def curvedSimplexVolume {d : ℕ} (κ h : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  radialCapVolume κ h T.closedInterior

theorem curvedSimplexVolume_def {d : ℕ} (κ h : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    curvedSimplexVolume κ h T = radialCapVolume κ h T.closedInterior := by rfl

/-- The intrinsic longest edge length of a curved simplex $\Delta = \rho(\tilde{\Delta})$ whose
vertices lie in $C$, defined as the maximum intrinsic geodesic distance between its vertices. -/
noncomputable def curvedVertexLongestEdge {d : ℕ} (κ h : ℝ)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ij : Fin (d + 1) × Fin (d + 1) ↦
      curvedGeodesicDist κ (radialProj κ h (Δ.points ij.1)) (radialProj κ h (Δ.points ij.2)))

theorem curvedVertexLongestEdge_def {d : ℕ} (κ h : ℝ)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    curvedVertexLongestEdge κ h Δ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : Fin (d + 1) × Fin (d + 1) ↦
          curvedGeodesicDist κ (radialProj κ h (Δ.points ij.1))
            (radialProj κ h (Δ.points ij.2))) := by rfl

/-- The fatness $\mathrm{fatness}(\Delta) = \mathrm{vol}(\Delta) / \mathrm{length}(e_\Delta)^d$
of a curved simplex $\Delta = \rho(\tilde{\Delta})$. -/
noncomputable def curvedVertexSimplexFatness {d : ℕ} (κ h : ℝ)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  curvedSimplexVolume κ h Δ / (curvedVertexLongestEdge κ h Δ) ^ d

theorem curvedVertexSimplexFatness_def {d : ℕ} (κ h : ℝ)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    curvedVertexSimplexFatness κ h Δ =
      curvedSimplexVolume κ h Δ / (curvedVertexLongestEdge κ h Δ) ^ d := by rfl

/-- Upper bound on the longest edge length of a curved subsimplex $T = \rho(\tilde{T})$ given by
the maximum Riemannian arc length `radialSegmentLength κ h` of its projected edges. -/
noncomputable def curvedSubSimplexLongestEdgeUpper {d : ℕ} (κ h : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ij : Fin (d + 1) × Fin (d + 1) ↦ radialSegmentLength κ h (T.points ij.1) (T.points ij.2))

theorem curvedSubSimplexLongestEdgeUpper_def {d : ℕ} (κ h : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    curvedSubSimplexLongestEdgeUpper κ h T =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : Fin (d + 1) × Fin (d + 1) ↦
          radialSegmentLength κ h (T.points ij.1) (T.points ij.2)) := by rfl

/-- The guaranteed fatness lower bound $\mathrm{vol}(T) / (\mathrm{edgeUpper}(T))^d$ for a
curved subsimplex $T = \rho(\tilde{T})$. -/
noncomputable def curvedSubSimplexFatnessLower {d : ℕ} (κ h : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  curvedSimplexVolume κ h T / (curvedSubSimplexLongestEdgeUpper κ h T) ^ d

theorem curvedSubSimplexFatnessLower_def {d : ℕ} (κ h : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    curvedSubSimplexFatnessLower κ h T =
      curvedSimplexVolume κ h T / (curvedSubSimplexLongestEdgeUpper κ h T) ^ d := by rfl

private theorem closedInterior_measurableSet {d : ℕ}
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    MeasurableSet Δ.closedInterior :=
  Δ.isCompact_closedInterior.measurableSet

private theorem closedInterior_subset_projDiscCoord {d : ℕ} {κ h : ℝ}
    {Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hverts : ∀ i : Fin (d + 1), Δ.points i ∈ projDiscCoord d κ h) :
    Δ.closedInterior ⊆ projDiscCoord d κ h := by
  rw [← Δ.convexHull_eq_closedInterior]
  refine convexHull_min ?_ (convex_projDiscCoord d κ h)
  rintro _ ⟨i, rfl⟩
  exact hverts i

/-- Edge-length bound in positive curvature $\kappa > 0$ (`mainArXiv.tex:501–507`):
$$\mathrm{length}(e_T) \le \frac{1}{k} \|M\| \|M^{-1}\| \frac{\sqrt{2}}{\sqrt{\kappa} h}
  \mathrm{length}(e_\Delta).$$ -/
theorem curvedSubSimplexLongestEdgeUpper_le_pos_curv {d : ℕ} {κ r : ℝ} (hκ : 0 < κ)
    (hr0 : 0 ≤ r) (hr : r < Real.pi / (2 * Real.sqrt κ))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hbd : ∀ i : Fin (d + 1), ‖Δ.points i‖ ^ 2 + (capHeight κ r) ^ 2 = 1 / κ)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ)
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d))
    (hsub : (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).closedInterior ⊆
      Δ.closedInterior) :
    curvedSubSimplexLongestEdgeUpper κ (capHeight κ r)
        (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ) ≤
      (k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt 2 / (Real.sqrt κ * capHeight κ r)) *
        curvedVertexLongestEdge κ (capHeight κ r) Δ := by
  set h := capHeight κ r
  have hh : 0 < h := (capHeight_pos_of_pos_curv hκ hr0 hr).1
  have hΔ_verts : ∀ i : Fin (d + 1), Δ.points i ∈ projDiscCoord d κ h := fun i ↦ by
    rw [mem_projDiscCoord_pos_iff hκ]
    exact le_of_eq (hbd i)
  have hΔ_sub := closedInterior_subset_projDiscCoord hΔ_verts
  let T := euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ
  have hT_verts : ∀ i : Fin (d + 1), T.points i ∈ projDiscCoord d κ h :=
    fun i ↦ hΔ_sub (hsub (T.point_mem_closedInterior i))
  have hedge_Δ : longestEdgeLength Δ ≤ curvedVertexLongestEdge κ h Δ := by
    rw [longestEdgeLength_le_iff]
    intro i j
    calc dist (Δ.points i) (Δ.points j) = ‖Δ.points i - Δ.points j‖ := dist_eq_norm _ _
      _ ≤ sphereGeodesicDist κ (radialProj κ h (Δ.points i)) (radialProj κ h (Δ.points j)) :=
          chord_le_sphereGeodesicDist hκ hh (hbd i) (hbd j)
      _ = curvedGeodesicDist κ (radialProj κ h (Δ.points i)) (radialProj κ h (Δ.points j)) :=
          (curvedGeodesicDist_of_pos hκ _ _).symm
      _ ≤ curvedVertexLongestEdge κ h Δ :=
          Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
            curvedGeodesicDist κ (radialProj κ h (Δ.points ij.1))
              (radialProj κ h (Δ.points ij.2))) (Finset.mem_univ (i, j))
  rw [curvedSubSimplexLongestEdgeUpper_def, Finset.sup'_le_iff]
  rintro ⟨i, j⟩ _
  have hseg := radialSegmentLength_le_pos_curv hκ hh (hT_verts i) (hT_verts j)
  have hdist_T : ‖T.points i - T.points j‖ ≤ longestEdgeLength T := by
    rw [← dist_eq_norm]
    exact dist_points_le_longestEdgeLength T i j
  have hT_le := euclideanSubdivisionSimplex_longestEdgeLength_le Δ M hDiag k hk z τ
  calc radialSegmentLength κ h (T.points i) (T.points j)
      ≤ (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖T.points i - T.points j‖ := hseg
    _ ≤ (Real.sqrt 2 / (Real.sqrt κ * h)) *
          ((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            longestEdgeLength Δ) :=
        mul_le_mul_of_nonneg_left (hdist_T.trans hT_le) (by positivity)
    _ ≤ (Real.sqrt 2 / (Real.sqrt κ * h)) *
          ((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            curvedVertexLongestEdge κ h Δ) := by gcongr
    _ = (k : ℝ)⁻¹ *
          ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          (Real.sqrt 2 / (Real.sqrt κ * h)) *
          curvedVertexLongestEdge κ h Δ := by ring

private theorem curvedSimplexVolume_nonneg {d : ℕ} (κ h : ℝ)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 ≤ curvedSimplexVolume κ h Δ := by
  rw [curvedSimplexVolume_def, radialCapVolume_def]
  exact setIntegral_nonneg (closedInterior_measurableSet Δ)
    (fun _ _ ↦ by rw [radialVolDistortion_def]; exact Real.sqrt_nonneg _)

private theorem radialSegmentLength_pos_of_ne_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ projDiscCoord d κ h) (hq : q ∈ projDiscCoord d κ h) (hpq : p ≠ q) :
    0 < radialSegmentLength κ h p q := by
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt κ * h * ‖q - p‖ ≤
        Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)) := by
    intro t ht
    set x := (1 - t) • p + t • q
    have hx : x ∈ projDiscCoord d κ h :=
      convex_projDiscCoord d κ h hp hq (by linarith [ht.2]) ht.1 (by ring)
    have hb := norm_sq_add_sq_bounds_of_mem_projDiscCoord_pos hκ hx
    set S := ‖x‖ ^ 2 + h ^ 2
    have hS_pos : 0 < S := by positivity
    have hS_le : S ≤ 1 / κ := hb.2
    have hcs : ⟪x, q - p⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖q - p‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm x (q - p)
      calc ⟪x, q - p⟫_ℝ ^ 2 = |⟪x, q - p⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖x‖ * ‖q - p‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖x‖ ^ 2 * ‖q - p‖ ^ 2 := mul_pow _ _ _
    have hnum : h ^ 2 * ‖q - p‖ ^ 2 ≤ S * ‖q - p‖ ^ 2 - ⟪x, q - p⟫_ℝ ^ 2 := by
      have : ‖x‖ ^ 2 * ‖q - p‖ ^ 2 ≤ S * ‖q - p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [S]; linarith [sq_nonneg h]) (sq_nonneg _)
      linarith
    have hden_le : κ * S ^ 2 ≤ 1 / κ := by
      calc κ * S ^ 2 ≤ κ * (1 / κ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hS_pos) hS_le 2) (le_of_lt hκ)
        _ = 1 / κ := by field_simp [ne_of_gt hκ]
    have hinv_ge : κ ≤ 1 / (κ * S ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : κ * (κ * S ^ 2) ≤ κ * (1 / κ) :=
        mul_le_mul_of_nonneg_left hden_le (le_of_lt hκ)
      rwa [mul_one_div_cancel (ne_of_gt hκ)] at h1
    have hsq_ge : (Real.sqrt κ * h * ‖q - p‖) ^ 2 ≤ radialLineElementSq κ h x (q - p) := by
      rw [radialLineElementSq_eq_pos_curv hκ hh x (q - p)]
      have hlhs : (Real.sqrt κ * h * ‖q - p‖) ^ 2 = κ * (h ^ 2 * ‖q - p‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hκ)]; ring
      rw [hlhs]
      exact mul_le_mul hinv_ge hnum (by positivity) (by positivity)
    calc Real.sqrt κ * h * ‖q - p‖
        = Real.sqrt ((Real.sqrt κ * h * ‖q - p‖) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (radialLineElementSq κ h x (q - p)) := Real.sqrt_le_sqrt hsq_ge
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
      volume 0 1 := by
    have heq : Set.EqOn
        (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
        (fun t : ℝ ↦ Real.sqrt ((1 / (κ * (‖(1 - t) • p + t • q‖ ^ 2 + h ^ 2) ^ 2)) *
          ((‖(1 - t) • p + t • q‖ ^ 2 + h ^ 2) * ‖q - p‖ ^ 2 -
            ⟪(1 - t) • p + t • q, q - p⟫_ℝ ^ 2)))
        (Set.uIcc 0 1) := by
      intro t _; dsimp only; rw [radialLineElementSq_eq_pos_curv hκ hh]
    refine (ContinuousOn.intervalIntegrable ?_).congr
      (fun t ht ↦ (heq (Set.uIoc_subset_uIcc ht)).symm)
    fun_prop (disch := intro t _; positivity)
  have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hbound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  rw [radialSegmentLength_def]
  have hqp_pos : 0 < ‖q - p‖ := norm_sub_pos_iff.mpr (Ne.symm hpq)
  exact lt_of_lt_of_le (by positivity) hmono

private theorem radialSegmentLength_pos_of_ne_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ projDiscCoord d κ h) (hq : q ∈ projDiscCoord d κ h) (hpq : p ≠ q) :
    0 < radialSegmentLength κ h p q := by
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ projDiscCoord d κ h :=
    fun t ht ↦ convex_projDiscCoord d κ h hp hq (by linarith [ht.2]) ht.1 (by ring)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / (|κ| * h ^ 2)) * ‖q - p‖ ≤
        Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)) := by
    intro t ht
    set x := (1 - t) • p + t • q
    have hx := hseg t ht
    have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hx
    set S := h ^ 2 - ‖x‖ ^ 2
    have hS_ge : 1 / |κ| ≤ S := hb.1
    have hS_le : S ≤ h ^ 2 := hb.2
    have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
    have hnum : (1 / |κ|) * ‖q - p‖ ^ 2 ≤ S * ‖q - p‖ ^ 2 + ⟪x, q - p⟫_ℝ ^ 2 := by
      have h1 : (1 / |κ|) * ‖q - p‖ ^ 2 ≤ S * ‖q - p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hS_ge (sq_nonneg _)
      linarith [sq_nonneg ⟪x, q - p⟫_ℝ]
    have hden_le : |κ| * S ^ 2 ≤ |κ| * h ^ 4 := by
      have : S ^ 2 ≤ h ^ 4 := by
        calc S ^ 2 ≤ (h ^ 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hS_pos) hS_le 2
          _ = h ^ 4 := by ring
      exact mul_le_mul_of_nonneg_left this (le_of_lt hκpos)
    have hinv_ge : 1 / (|κ| * h ^ 4) ≤ 1 / (|κ| * S ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    have hsq_ge : ((1 / (|κ| * h ^ 2)) * ‖q - p‖) ^ 2 ≤ radialLineElementSq κ h x (q - p) := by
      rw [radialLineElementSq_eq_neg_curv hκ hx (q - p)]
      have hlhs : ((1 / (|κ| * h ^ 2)) * ‖q - p‖) ^ 2 =
          (1 / (|κ| * h ^ 4)) * ((1 / |κ|) * ‖q - p‖ ^ 2) := by
        field_simp [ne_of_gt hκpos, ne_of_gt hh_pos]
      rw [hlhs]
      exact mul_le_mul hinv_ge hnum (by positivity) (by positivity)
    calc (1 / (|κ| * h ^ 2)) * ‖q - p‖
        = Real.sqrt (((1 / (|κ| * h ^ 2)) * ‖q - p‖) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (radialLineElementSq κ h x (q - p)) := Real.sqrt_le_sqrt hsq_ge
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
      volume 0 1 := by
    have heq : Set.EqOn
        (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
        (fun t : ℝ ↦ Real.sqrt ((1 / (|κ| * (h ^ 2 - ‖(1 - t) • p + t • q‖ ^ 2) ^ 2)) *
          ((h ^ 2 - ‖(1 - t) • p + t • q‖ ^ 2) * ‖q - p‖ ^ 2 +
            ⟪(1 - t) • p + t • q, q - p⟫_ℝ ^ 2)))
        (Set.uIcc 0 1) := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht; dsimp only
      rw [radialLineElementSq_eq_neg_curv hκ (hseg t ht)]
    refine (ContinuousOn.intervalIntegrable ?_).congr
      (fun t ht ↦ (heq (Set.uIoc_subset_uIcc ht)).symm)
    have hS_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < h ^ 2 - ‖(1 - t) • p + t • q‖ ^ 2 := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ (hseg t ht)
      have : 0 < 1 / |κ| := by positivity
      linarith [hb.1]
    fun_prop (disch := intro t ht; have := hS_pos t ht; positivity)
  have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hbound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  rw [radialSegmentLength_def]
  have hqp_pos : 0 < ‖q - p‖ := norm_sub_pos_iff.mpr (Ne.symm hpq)
  exact lt_of_lt_of_le (by positivity) hmono

/-- **Theorem 3.1 (`thm:main`, Equation `eq:bounds_fatness`) in positive curvature $\kappa > 0$**:
for any simplex $\Delta \subseteq \mathbb{S}_\kappa^d$ of circumradius
$0 < r < \frac{\pi}{2\sqrt{\kappa}}$ subdivided by a factor $k \ge 1$ via Freudenthal's scheme
and radial projection, every subsimplex $T$ in the subdivision satisfies
$$\mathrm{fatness}(T) \ge
  \frac{\cos^{2d+1}(\sqrt{\kappa} r)}{2^{d/2} \|M\|^d \|M^{-1}\|^d} \cdot
    \mathrm{fatness}(\Delta),$$
independently of $k$. -/
theorem main_subdivision_fatness_pos_curv {d : ℕ} [NeZero d] {κ r : ℝ} (hκ : 0 < κ)
    (hr0 : 0 < r) (hr : r < Real.pi / (2 * Real.sqrt κ))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hbd : ∀ i : Fin (d + 1), ‖Δ.points i‖ ^ 2 + (capHeight κ r) ^ 2 = 1 / κ)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM : ∀ i : Fin (d + 1),
      Δ.points i = Δ.points 0 + M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ)
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d))
    (hsub : (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).closedInterior ⊆
      Δ.closedInterior) :
    (Real.cos (Real.sqrt κ * r) ^ (2 * d + 1) /
        (Real.rpow 2 ((d : ℝ) / 2) *
          ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
          ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d)) *
      curvedVertexSimplexFatness κ (capHeight κ r) Δ ≤
    curvedSubSimplexFatnessLower κ (capHeight κ r)
      (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ) := by
  set h := capHeight κ r
  have hh : 0 < h := (capHeight_pos_of_pos_curv hκ (le_of_lt hr0) hr).1
  have hsqrtκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsqrtκ_ne : Real.sqrt κ ≠ 0 := ne_of_gt hsqrtκ
  have hcos_eq : Real.sqrt κ * h = Real.cos (Real.sqrt κ * r) := by
    rw [show h = capHeight κ r from rfl, capHeight_of_pos hκ]
    field_simp [hsqrtκ_ne]
  have hcos_pos : 0 < Real.cos (Real.sqrt κ * r) := by
    rw [← hcos_eq]; exact mul_pos hsqrtκ hh
  have hΔ_verts : ∀ i : Fin (d + 1), Δ.points i ∈ projDiscCoord d κ h := fun i ↦ by
    rw [mem_projDiscCoord_pos_iff hκ]; exact le_of_eq (hbd i)
  have hΔ_sub := closedInterior_subset_projDiscCoord hΔ_verts
  let T := euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ
  have hT_verts : ∀ i : Fin (d + 1), T.points i ∈ projDiscCoord d κ h :=
    fun i ↦ hΔ_sub (hsub (T.point_mem_closedInterior i))
  have hT_sub : T.closedInterior ⊆ projDiscCoord d κ h := hsub.trans hΔ_sub
  have hvol_T : (Real.sqrt κ * h) * T.volume ≤ curvedSimplexVolume κ h T := by
    rw [curvedSimplexVolume_def, Affine.Simplex.volume_eq_volume_real_closedInterior
      finrank_euclideanSpace_fin]
    exact (radialCapVolume_bounds_pos_curv hκ hh (closedInterior_measurableSet T) hT_sub).1
  have hvol_Δ : (Real.sqrt κ * h) ^ d * curvedSimplexVolume κ h Δ ≤ Δ.volume := by
    rw [curvedSimplexVolume_def, Affine.Simplex.volume_eq_volume_real_closedInterior
      finrank_euclideanSpace_fin]
    exact (radialCapVolume_inv_bounds_pos_curv hκ hh (closedInterior_measurableSet Δ) hΔ_sub).1
  have hvol_T_euc : T.volume = Δ.volume / (k : ℝ) ^ d :=
    euclideanSubdivisionSimplex_volume_eq Δ M hM k hk z τ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hvol_chain :
      (Real.cos (Real.sqrt κ * r) ^ (d + 1) / (k : ℝ) ^ d) * curvedSimplexVolume κ h Δ ≤
        curvedSimplexVolume κ h T := by
    rw [← hcos_eq]
    calc ((Real.sqrt κ * h) ^ (d + 1) / (k : ℝ) ^ d) * curvedSimplexVolume κ h Δ
        = ((Real.sqrt κ * h) / (k : ℝ) ^ d) *
            ((Real.sqrt κ * h) ^ d * curvedSimplexVolume κ h Δ) := by
          rw [pow_succ']; ring
      _ ≤ ((Real.sqrt κ * h) / (k : ℝ) ^ d) * Δ.volume :=
          mul_le_mul_of_nonneg_left hvol_Δ (by positivity)
      _ = (Real.sqrt κ * h) * T.volume := by rw [hvol_T_euc]; ring
      _ ≤ curvedSimplexVolume κ h T := hvol_T
  have hM_ne : ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≠ 0 := by
    intro hzero
    have h0 := norm_eq_zero.mp hzero
    have hd_pos : 0 < d := NeZero.pos d
    have he0 : stdBasisVec (⟨0, hd_pos⟩ : Fin d) = 0 := by
      apply M.injective
      change (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (stdBasisVec ⟨0, hd_pos⟩) = M 0
      rw [h0, zero_apply, map_zero]
    have hnorm := norm_stdBasisVec (⟨0, hd_pos⟩ : Fin d)
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  have hMinv_ne :
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≠ 0 := by
    intro hzero
    have h0 := norm_eq_zero.mp hzero
    have hd_pos : 0 < d := NeZero.pos d
    have he0 : stdBasisVec (⟨0, hd_pos⟩ : Fin d) = 0 := by
      apply M.symm.injective
      change (M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (stdBasisVec ⟨0, hd_pos⟩) = M.symm 0
      rw [h0, zero_apply, map_zero]
    have hnorm := norm_stdBasisVec (⟨0, hd_pos⟩ : Fin d)
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  have hedge_Δ_pos : 0 < curvedVertexLongestEdge κ h Δ := by
    have hpos_euc : 0 < longestEdgeLength Δ := longestEdgeLength_pos Δ
    have hle : longestEdgeLength Δ ≤ curvedVertexLongestEdge κ h Δ := by
      rw [longestEdgeLength_le_iff]; intro i j
      calc dist (Δ.points i) (Δ.points j) = ‖Δ.points i - Δ.points j‖ := dist_eq_norm _ _
        _ ≤ sphereGeodesicDist κ (radialProj κ h (Δ.points i)) (radialProj κ h (Δ.points j)) :=
            chord_le_sphereGeodesicDist hκ hh (hbd i) (hbd j)
        _ = curvedGeodesicDist κ (radialProj κ h (Δ.points i)) (radialProj κ h (Δ.points j)) :=
            (curvedGeodesicDist_of_pos hκ _ _).symm
        _ ≤ curvedVertexLongestEdge κ h Δ :=
            Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
              curvedGeodesicDist κ (radialProj κ h (Δ.points ij.1))
                (radialProj κ h (Δ.points ij.2))) (Finset.mem_univ (i, j))
    exact lt_of_lt_of_le hpos_euc hle
  have hedge_T := curvedSubSimplexLongestEdgeUpper_le_pos_curv hκ (le_of_lt hr0) hr Δ hbd M
    hDiag k hk z τ hsub
  have hrpow_sq : Real.rpow 2 ((d : ℝ) / 2) ^ 2 = (2 : ℝ) ^ d := by
    simpa [sq, add_halves] using
      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) ((d : ℝ) / 2) ((d : ℝ) / 2)).symm
  have hsqrt2_pow : (Real.sqrt 2) ^ d = Real.rpow 2 ((d : ℝ) / 2) := by
    have hpos1 : 0 < (Real.sqrt 2) ^ d := by positivity
    have hpos2 : 0 < Real.rpow 2 ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq_eq : ((Real.sqrt 2) ^ d) ^ 2 = (Real.rpow 2 ((d : ℝ) / 2)) ^ 2 := by
      rw [hrpow_sq, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by norm_num)]
    have h1 := congrArg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq (le_of_lt hpos1), Real.sqrt_sq (le_of_lt hpos2)] at h1
  have hT_edge_pos : 0 < curvedSubSimplexLongestEdgeUpper κ h T := by
    have hd_pos : 0 < d := NeZero.pos d
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    have hne_idx : (0 : Fin (d + 1)) ≠ i1 := by
      intro h01; exact absurd (congrArg Fin.val h01) (by simp [i1])
    have hne_pts : T.points 0 ≠ T.points i1 := T.independent.injective.ne hne_idx
    have hpos_seg :=
      radialSegmentLength_pos_of_ne_pos_curv hκ hh (hT_verts 0) (hT_verts i1) hne_pts
    rw [curvedSubSimplexLongestEdgeUpper_def]
    exact lt_of_lt_of_le hpos_seg
      (Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
        radialSegmentLength κ h (T.points ij.1) (T.points ij.2)) (Finset.mem_univ (0, i1)))
  have hB_pos : 0 <
      (k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt 2 / (Real.sqrt κ * h)) *
        curvedVertexLongestEdge κ h Δ := by positivity
  have hpow_le := pow_le_pow_left₀ (le_of_lt hT_edge_pos) hedge_T d
  have hpow_B :
      ((k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt 2 / (Real.sqrt κ * h)) *
        curvedVertexLongestEdge κ h Δ) ^ d =
      ((k : ℝ) ^ d)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
        (Real.rpow 2 ((d : ℝ) / 2) / Real.cos (Real.sqrt κ * r) ^ d) *
        (curvedVertexLongestEdge κ h Δ) ^ d := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, div_pow, hsqrt2_pow, hcos_eq]
  rw [curvedSubSimplexFatnessLower_def, curvedVertexSimplexFatness_def]
  have hB_pow_pos : 0 <
      ((k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt 2 / (Real.sqrt κ * h)) *
        curvedVertexLongestEdge κ h Δ) ^ d := pow_pos hB_pos d
  calc (Real.cos (Real.sqrt κ * r) ^ (2 * d + 1) /
          (Real.rpow 2 ((d : ℝ) / 2) *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d)) *
        (curvedSimplexVolume κ h Δ / (curvedVertexLongestEdge κ h Δ) ^ d)
      = ((Real.cos (Real.sqrt κ * r) ^ (d + 1) / (k : ℝ) ^ d) * curvedSimplexVolume κ h Δ) /
          (((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            (Real.sqrt 2 / (Real.sqrt κ * h)) *
            curvedVertexLongestEdge κ h Δ) ^ d) := by
          rw [hpow_B]
          have h2d : Real.cos (Real.sqrt κ * r) ^ (2 * d + 1) =
              Real.cos (Real.sqrt κ * r) ^ (d + 1) * Real.cos (Real.sqrt κ * r) ^ d := by
            rw [← pow_add]; congr 1; omega
          rw [h2d]
          have hk_pow_ne : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hk_pos)
          have hcos_pow_ne : Real.cos (Real.sqrt κ * r) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hcos_pos)
          have hrpow_ne : Real.rpow 2 ((d : ℝ) / 2) ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
          have hM_pow_ne :
              ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d ≠ 0 :=
            pow_ne_zero d hM_ne
          have hMinv_pow_ne :
              ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d ≠ 0 :=
            pow_ne_zero d hMinv_ne
          have hedge_pow_ne : (curvedVertexLongestEdge κ h Δ) ^ d ≠ 0 :=
            pow_ne_zero d (ne_of_gt hedge_Δ_pos)
          field_simp [hk_pow_ne, hcos_pow_ne, hrpow_ne, hM_pow_ne, hMinv_pow_ne, hedge_pow_ne]
    _ ≤ curvedSimplexVolume κ h T /
          (((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            (Real.sqrt 2 / (Real.sqrt κ * h)) *
            curvedVertexLongestEdge κ h Δ) ^ d) :=
        div_le_div_of_nonneg_right hvol_chain (le_of_lt hB_pow_pos)
    _ ≤ curvedSimplexVolume κ h T / (curvedSubSimplexLongestEdgeUpper κ h T) ^ d :=
        div_le_div_of_nonneg_left (curvedSimplexVolume_nonneg κ h T)
          (pow_pos hT_edge_pos d) hpow_le

/-- Sharp edge-length bound in negative curvature $\kappa < 0$:
$$\mathrm{length}(e_T) \le
  \frac{1}{k} \|M\| \|M^{-1}\| (|\kappa| h^2) \mathrm{length}(e_\Delta).$$ -/
theorem curvedSubSimplexLongestEdgeUpper_le_neg_curv {d : ℕ} {κ r : ℝ} (hκ : κ < 0)
    (hr0 : 0 ≤ r)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hbd : ∀ i : Fin (d + 1), ‖Δ.points i‖ ^ 2 - (capHeight κ r) ^ 2 = 1 / κ)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ)
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d))
    (hsub : (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).closedInterior ⊆
      Δ.closedInterior) :
    curvedSubSimplexLongestEdgeUpper κ (capHeight κ r)
        (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ) ≤
      (k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt |κ| * capHeight κ r) ^ 2 *
        curvedVertexLongestEdge κ (capHeight κ r) Δ := by
  set h := capHeight κ r
  have hh : 1 / Real.sqrt |κ| ≤ h := capHeight_ge_of_neg_curv hκ hr0
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hΔ_verts : ∀ i : Fin (d + 1), Δ.points i ∈ projDiscCoord d κ h := fun i ↦ by
    rw [mem_projDiscCoord_neg_iff hκ]; exact le_of_eq (hbd i)
  have hΔ_sub := closedInterior_subset_projDiscCoord hΔ_verts
  let T := euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ
  have hT_verts : ∀ i : Fin (d + 1), T.points i ∈ projDiscCoord d κ h :=
    fun i ↦ hΔ_sub (hsub (T.point_mem_closedInterior i))
  have hedge_Δ : longestEdgeLength Δ ≤ (Real.sqrt |κ| * h) * curvedVertexLongestEdge κ h Δ := by
    rw [longestEdgeLength_le_iff]; intro i j
    calc dist (Δ.points i) (Δ.points j) = ‖Δ.points i - Δ.points j‖ := dist_eq_norm _ _
      _ ≤ (Real.sqrt |κ| * h) *
            hyperboloidGeodesicDist κ (radialProj κ h (Δ.points i))
              (radialProj κ h (Δ.points j)) :=
          chord_le_hyperboloidGeodesicDist_mul hκ hh (hbd i) (hbd j)
      _ = (Real.sqrt |κ| * h) *
            curvedGeodesicDist κ (radialProj κ h (Δ.points i)) (radialProj κ h (Δ.points j)) := by
          rw [curvedGeodesicDist_of_neg hκ]
      _ ≤ (Real.sqrt |κ| * h) * curvedVertexLongestEdge κ h Δ := by
          gcongr
          exact Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
            curvedGeodesicDist κ (radialProj κ h (Δ.points ij.1))
              (radialProj κ h (Δ.points ij.2))) (Finset.mem_univ (i, j))
  rw [curvedSubSimplexLongestEdgeUpper_def, Finset.sup'_le_iff]
  rintro ⟨i, j⟩ _
  have hseg := radialSegmentLength_le_neg_curv hκ hh (hT_verts i) (hT_verts j)
  have hdist_T : ‖T.points i - T.points j‖ ≤ longestEdgeLength T := by
    rw [← dist_eq_norm]; exact dist_points_le_longestEdgeLength T i j
  have hT_le := euclideanSubdivisionSimplex_longestEdgeLength_le Δ M hDiag k hk z τ
  calc radialSegmentLength κ h (T.points i) (T.points j)
      ≤ Real.sqrt |κ| * h * ‖T.points i - T.points j‖ := hseg
    _ ≤ Real.sqrt |κ| * h *
          ((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            longestEdgeLength Δ) :=
        mul_le_mul_of_nonneg_left (hdist_T.trans hT_le) (by positivity)
    _ ≤ Real.sqrt |κ| * h *
          ((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ((Real.sqrt |κ| * h) * curvedVertexLongestEdge κ h Δ)) := by gcongr
    _ = (k : ℝ)⁻¹ *
          ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          (Real.sqrt |κ| * h) ^ 2 *
          curvedVertexLongestEdge κ h Δ := by ring

/-- **Theorem 3.1 (`thm:main`) in negative curvature $\kappa < 0$ (sharp repaired bound)**:
for any simplex $\Delta \subseteq \mathbb{H}_\kappa^d$ of finite circumradius $r > 0$
subdivided by a factor $k \ge 1$ via Freudenthal's scheme and radial projection, every subsimplex
$T$ in the subdivision satisfies
$$\mathrm{fatness}(T) \ge
  \frac{1}{\cosh^{3d+1}(\sqrt{|\kappa|} r) \|M\|^d \|M^{-1}\|^d} \cdot \mathrm{fatness}(\Delta),$$
independently of $k$. -/
theorem main_subdivision_fatness_neg_curv {d : ℕ} [NeZero d] {κ r : ℝ} (hκ : κ < 0) (hr0 : 0 < r)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hbd : ∀ i : Fin (d + 1), ‖Δ.points i‖ ^ 2 - (capHeight κ r) ^ 2 = 1 / κ)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM : ∀ i : Fin (d + 1),
      Δ.points i = Δ.points 0 + M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ)
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d))
    (hsub : (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).closedInterior ⊆
      Δ.closedInterior) :
    (1 / (Real.cosh (Real.sqrt |κ| * r) ^ (3 * d + 1) *
          ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
          ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d)) *
      curvedVertexSimplexFatness κ (capHeight κ r) Δ ≤
    curvedSubSimplexFatnessLower κ (capHeight κ r)
      (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ) := by
  set h := capHeight κ r
  have hh : 1 / Real.sqrt |κ| ≤ h := capHeight_ge_of_neg_curv hκ (le_of_lt hr0)
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hsqrtκ : 0 < Real.sqrt |κ| := Real.sqrt_pos.mpr hκpos
  have hsqrtκ_ne : Real.sqrt |κ| ≠ 0 := ne_of_gt hsqrtκ
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hcosh_eq : Real.sqrt |κ| * h = Real.cosh (Real.sqrt |κ| * r) := by
    rw [show h = capHeight κ r from rfl, capHeight_of_neg hκ]
    field_simp [hsqrtκ_ne]
  have hcosh_pos : 0 < Real.cosh (Real.sqrt |κ| * r) := Real.cosh_pos _
  have hΔ_verts : ∀ i : Fin (d + 1), Δ.points i ∈ projDiscCoord d κ h := fun i ↦ by
    rw [mem_projDiscCoord_neg_iff hκ]; exact le_of_eq (hbd i)
  have hΔ_sub := closedInterior_subset_projDiscCoord hΔ_verts
  let T := euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ
  have hT_verts : ∀ i : Fin (d + 1), T.points i ∈ projDiscCoord d κ h :=
    fun i ↦ hΔ_sub (hsub (T.point_mem_closedInterior i))
  have hT_sub : T.closedInterior ⊆ projDiscCoord d κ h := hsub.trans hΔ_sub
  have hvol_T : (1 / (Real.sqrt |κ| * h) ^ d) * T.volume ≤ curvedSimplexVolume κ h T := by
    rw [curvedSimplexVolume_def, Affine.Simplex.volume_eq_volume_real_closedInterior
      finrank_euclideanSpace_fin]
    exact (radialCapVolume_bounds_neg_curv hκ hh (closedInterior_measurableSet T) hT_sub).1
  have hvol_Δ : (1 / (Real.sqrt |κ| * h)) * curvedSimplexVolume κ h Δ ≤ Δ.volume := by
    rw [curvedSimplexVolume_def, Affine.Simplex.volume_eq_volume_real_closedInterior
      finrank_euclideanSpace_fin]
    exact (radialCapVolume_inv_bounds_neg_curv hκ hh (closedInterior_measurableSet Δ) hΔ_sub).1
  have hvol_T_euc : T.volume = Δ.volume / (k : ℝ) ^ d :=
    euclideanSubdivisionSimplex_volume_eq Δ M hM k hk z τ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hvol_chain :
      (1 / (Real.cosh (Real.sqrt |κ| * r) ^ (d + 1) * (k : ℝ) ^ d)) *
        curvedSimplexVolume κ h Δ ≤ curvedSimplexVolume κ h T := by
    rw [← hcosh_eq]
    calc (1 / ((Real.sqrt |κ| * h) ^ (d + 1) * (k : ℝ) ^ d)) * curvedSimplexVolume κ h Δ
        = (1 / ((Real.sqrt |κ| * h) ^ d * (k : ℝ) ^ d)) *
            ((1 / (Real.sqrt |κ| * h)) * curvedSimplexVolume κ h Δ) := by
          rw [pow_succ']; ring
      _ ≤ (1 / ((Real.sqrt |κ| * h) ^ d * (k : ℝ) ^ d)) * Δ.volume :=
          mul_le_mul_of_nonneg_left hvol_Δ (by positivity)
      _ = (1 / (Real.sqrt |κ| * h) ^ d) * T.volume := by rw [hvol_T_euc]; ring
      _ ≤ curvedSimplexVolume κ h T := hvol_T
  have hM_ne : ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≠ 0 := by
    intro hzero
    have h0 := norm_eq_zero.mp hzero
    have hd_pos : 0 < d := NeZero.pos d
    have he0 : stdBasisVec (⟨0, hd_pos⟩ : Fin d) = 0 := by
      apply M.injective
      change (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (stdBasisVec ⟨0, hd_pos⟩) = M 0
      rw [h0, zero_apply, map_zero]
    have hnorm := norm_stdBasisVec (⟨0, hd_pos⟩ : Fin d)
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  have hMinv_ne :
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≠ 0 := by
    intro hzero
    have h0 := norm_eq_zero.mp hzero
    have hd_pos : 0 < d := NeZero.pos d
    have he0 : stdBasisVec (⟨0, hd_pos⟩ : Fin d) = 0 := by
      apply M.symm.injective
      change (M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (stdBasisVec ⟨0, hd_pos⟩) = M.symm 0
      rw [h0, zero_apply, map_zero]
    have hnorm := norm_stdBasisVec (⟨0, hd_pos⟩ : Fin d)
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  have hedge_Δ_pos : 0 < curvedVertexLongestEdge κ h Δ := by
    have hpos_euc : 0 < longestEdgeLength Δ := longestEdgeLength_pos Δ
    have hle : longestEdgeLength Δ ≤ (Real.sqrt |κ| * h) * curvedVertexLongestEdge κ h Δ := by
      rw [longestEdgeLength_le_iff]; intro i j
      calc dist (Δ.points i) (Δ.points j) = ‖Δ.points i - Δ.points j‖ := dist_eq_norm _ _
        _ ≤ (Real.sqrt |κ| * h) *
              hyperboloidGeodesicDist κ (radialProj κ h (Δ.points i))
                (radialProj κ h (Δ.points j)) :=
            chord_le_hyperboloidGeodesicDist_mul hκ hh (hbd i) (hbd j)
        _ = (Real.sqrt |κ| * h) *
              curvedGeodesicDist κ (radialProj κ h (Δ.points i)) (radialProj κ h (Δ.points j)) := by
            rw [curvedGeodesicDist_of_neg hκ]
        _ ≤ (Real.sqrt |κ| * h) * curvedVertexLongestEdge κ h Δ := by
            gcongr
            exact Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
              curvedGeodesicDist κ (radialProj κ h (Δ.points ij.1))
                (radialProj κ h (Δ.points ij.2))) (Finset.mem_univ (i, j))
    by_contra hle0
    push Not at hle0
    have hnonpos : (Real.sqrt |κ| * h) * curvedVertexLongestEdge κ h Δ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    linarith
  have hedge_T := curvedSubSimplexLongestEdgeUpper_le_neg_curv hκ (le_of_lt hr0) Δ hbd M
    hDiag k hk z τ hsub
  have hT_edge_pos : 0 < curvedSubSimplexLongestEdgeUpper κ h T := by
    have hd_pos : 0 < d := NeZero.pos d
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    have hne_idx : (0 : Fin (d + 1)) ≠ i1 := by
      intro h01; exact absurd (congrArg Fin.val h01) (by simp [i1])
    have hne_pts : T.points 0 ≠ T.points i1 := T.independent.injective.ne hne_idx
    have hpos_seg :=
      radialSegmentLength_pos_of_ne_neg_curv hκ hh (hT_verts 0) (hT_verts i1) hne_pts
    rw [curvedSubSimplexLongestEdgeUpper_def]
    exact lt_of_lt_of_le hpos_seg
      (Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
        radialSegmentLength κ h (T.points ij.1) (T.points ij.2)) (Finset.mem_univ (0, i1)))
  have hB_pos : 0 <
      (k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt |κ| * h) ^ 2 *
        curvedVertexLongestEdge κ h Δ := by positivity
  have hpow_le := pow_le_pow_left₀ (le_of_lt hT_edge_pos) hedge_T d
  have hpow_B :
      ((k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt |κ| * h) ^ 2 *
        curvedVertexLongestEdge κ h Δ) ^ d =
      ((k : ℝ) ^ d)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
        Real.cosh (Real.sqrt |κ| * r) ^ (2 * d) *
        (curvedVertexLongestEdge κ h Δ) ^ d := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, ← pow_mul, mul_comm 2 d, hcosh_eq]
  rw [curvedSubSimplexFatnessLower_def, curvedVertexSimplexFatness_def]
  have hB_pow_pos : 0 <
      ((k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        (Real.sqrt |κ| * h) ^ 2 *
        curvedVertexLongestEdge κ h Δ) ^ d := pow_pos hB_pos d
  calc (1 / (Real.cosh (Real.sqrt |κ| * r) ^ (3 * d + 1) *
          ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
          ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d)) *
        (curvedSimplexVolume κ h Δ / (curvedVertexLongestEdge κ h Δ) ^ d)
      = ((1 / (Real.cosh (Real.sqrt |κ| * r) ^ (d + 1) * (k : ℝ) ^ d)) *
          curvedSimplexVolume κ h Δ) /
          (((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            (Real.sqrt |κ| * h) ^ 2 *
            curvedVertexLongestEdge κ h Δ) ^ d) := by
          rw [hpow_B]
          have h3d : Real.cosh (Real.sqrt |κ| * r) ^ (3 * d + 1) =
              Real.cosh (Real.sqrt |κ| * r) ^ (d + 1) *
                Real.cosh (Real.sqrt |κ| * r) ^ (2 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [h3d]
          have hk_pow_ne : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hk_pos)
          have hcosh_pow_ne : Real.cosh (Real.sqrt |κ| * r) ^ (d + 1) ≠ 0 :=
            pow_ne_zero _ (ne_of_gt hcosh_pos)
          have hcosh_2d_ne : Real.cosh (Real.sqrt |κ| * r) ^ (2 * d) ≠ 0 :=
            pow_ne_zero _ (ne_of_gt hcosh_pos)
          have hM_pow_ne :
              ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d ≠ 0 :=
            pow_ne_zero d hM_ne
          have hMinv_pow_ne :
              ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d ≠ 0 :=
            pow_ne_zero d hMinv_ne
          have hedge_pow_ne : (curvedVertexLongestEdge κ h Δ) ^ d ≠ 0 :=
            pow_ne_zero d (ne_of_gt hedge_Δ_pos)
          field_simp [hk_pow_ne, hcosh_pow_ne, hcosh_2d_ne, hM_pow_ne, hMinv_pow_ne, hedge_pow_ne]
    _ ≤ curvedSimplexVolume κ h T /
          (((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            (Real.sqrt |κ| * h) ^ 2 *
            curvedVertexLongestEdge κ h Δ) ^ d) :=
        div_le_div_of_nonneg_right hvol_chain (le_of_lt hB_pow_pos)
    _ ≤ curvedSimplexVolume κ h T / (curvedSubSimplexLongestEdgeUpper κ h T) ^ d :=
        div_le_div_of_nonneg_left (curvedSimplexVolume_nonneg κ h T)
          (pow_pos hT_edge_pos d) hpow_le

/-! ### 5. Counterexample to Intermediate Hyperbolic Step (`mainArXiv.tex:508–509`) & Non-Vacuity -/

/-- Counterexample to the intermediate negative-curvature chord comparison at
`mainArXiv.tex:508–509`: for $\kappa = -1$, $d = 2$, $r = 1$, and antipodal boundary points
$p = (\sinh 1, 0), q = (-\sinh 1, 0) \in \partial D \subset \mathbb{R}^2$, the Euclidean chord
length $\|p - q\| = 2 \sinh 1$ strictly exceeds the hyperbolic geodesic length $2$ of
$\rho([p, q])$. -/
theorem neg_curv_edge_step_counterexample :
    let h := capHeight (-1) 1
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sinh 1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sinh 1, 0]
    ‖p‖ ^ 2 - h ^ 2 = 1 / (-1 : ℝ) ∧
    ‖q‖ ^ 2 - h ^ 2 = 1 / (-1 : ℝ) ∧
    hyperboloidGeodesicDist (-1) (radialProj (-1) h p) (radialProj (-1) h q) < ‖p - q‖ := by
  dsimp only
  set h := capHeight (-1) 1
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sinh 1, 0]
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sinh 1, 0]
  have hh_eq : h = Real.cosh 1 := by
    rw [show h = capHeight (-1) 1 from rfl, capHeight_of_neg (by norm_num)]
    norm_num
  have hsinh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hp_norm : ‖p‖ = Real.sinh 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [p, Real.sqrt_sq (le_of_lt hsinh1_pos)]
  have hq_norm : ‖q‖ = Real.sinh 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [q, Real.sqrt_sq (le_of_lt hsinh1_pos)]
  have hp_bd : ‖p‖ ^ 2 - h ^ 2 = 1 / (-1 : ℝ) := by
    rw [hp_norm, hh_eq]
    have := Real.cosh_sq_sub_sinh_sq 1
    linarith
  have hq_bd : ‖q‖ ^ 2 - h ^ 2 = 1 / (-1 : ℝ) := by
    rw [hq_norm, hh_eq]
    have := Real.cosh_sq_sub_sinh_sq 1
    linarith
  have hpq_eq : p - q = (2 : ℝ) • p := by
    ext i; fin_cases i <;> simp [p, q]; ring
  have hpq_norm : ‖p - q‖ = 2 * Real.sinh 1 := by
    rw [hpq_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hp_norm]
  have hp_scale : (-1 : ℝ) * radialScaleSq (-1) h p = 1 := by
    rw [radialScaleSq_of_neg (by norm_num), hp_bd]; norm_num
  have hq_scale : (-1 : ℝ) * radialScaleSq (-1) h q = 1 := by
    rw [radialScaleSq_of_neg (by norm_num), hq_bd]; norm_num
  have hdist : hyperboloidGeodesicDist (-1) (radialProj (-1) h p) (radialProj (-1) h q) = 2 := by
    rw [radialProj_eq_self_of_mem_boundary hp_scale, radialProj_eq_self_of_mem_boundary hq_scale,
      hyperboloidGeodesicDist_def]
    have hinner : minkowskiInner (p, h) (q, h) = -Real.cosh 2 := by
      rw [minkowskiInner_def]
      have hip : ⟪p, q⟫_ℝ = -(Real.sinh 1) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [p, q]; ring
      rw [hip, hh_eq, show (2 : ℝ) = 2 * 1 by norm_num, Real.cosh_two_mul 1, Real.cosh_sq]
      linarith [Real.cosh_sq_sub_sinh_sq 1]
    rw [hinner]
    norm_num [Real.arcosh_cosh (by norm_num : (0 : ℝ) ≤ 2)]
  have hsinh_gt : 1 < Real.sinh 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, one_pow, div_one] at hsum
    have h2 : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    rw [Real.sinh_eq]
    linarith
  exact ⟨hp_bd, hq_bd, by linarith⟩

/-- Non-vacuity witness for Theorem 3.1: there exists a non-degenerate $2$-simplex $\Delta$
in $\mathbb{S}_1^2$ (at circumradius $r = \pi / 6 < \pi / 2$) with linear equivalence $M$ and
subdivision factor $k = 2$ satisfying all hypotheses of `main_subdivision_fatness_pos_curv`
jointly. -/
theorem nonvacuous_main_theorem_witness :
    ∃ (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
      (M : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 3, ‖Δ.points i‖ ^ 2 + (capHeight 1 (Real.pi / 6)) ^ 2 = 1 / 1) ∧
      (∀ i : Fin 3,
        Δ.points i = Δ.points 0 + M ((kuhnSimplex (1 : Equiv.Perm (Fin 2))).points i)) ∧
      ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin 2))).points (Fin.last 2))‖ =
        longestEdgeLength Δ := by
  let R : ℝ := 1 / 2
  have hR_pos : 0 < R := by norm_num [R]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![-R, 0]
    | 1 => WithLp.toLp 2 ![0, R]
    | 2 => WithLp.toLp 2 ![R, 0]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0]
    let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, invFun := fun x ↦ x.1.pred x.2
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
    rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    dsimp [e] at h0 h1
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at h0 h1
    have h10_0 : (pts 1 - pts 0) 0 = R := by simp [pts]
    have h10_1 : (pts 1 - pts 0) 1 = R := by simp [pts]
    have h20_0 : (pts 2 - pts 0) 0 = 2 * R := by simp [pts]; ring
    have h20_1 : (pts 2 - pts 0) 1 = 0 := by simp [pts]
    rw [h10_0, h20_0] at h0
    rw [h10_1, h20_1] at h1
    have hc0 : c 0 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by nlinarith
    intro i; fin_cases i <;> assumption
  let Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨pts, hind⟩
  have hcap : capHeight 1 (Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [capHeight_of_pos zero_lt_one]
    simp [Real.cos_pi_div_six]
  have hbd : ∀ i : Fin 3, ‖Δ.points i‖ ^ 2 + (capHeight 1 (Real.pi / 6)) ^ 2 = 1 / 1 := by
    intro i
    rw [hcap]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · have hp0 : ‖Δ.points 0‖ = R := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Δ, pts, Real.norm_eq_abs, sq_abs, neg_sq, Matrix.cons_val_zero,
          Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq (le_of_lt hR_pos)
      rw [hp0]; dsimp [R]; nlinarith
    · have hp1 : ‖Δ.points 1‖ = R := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Δ, pts, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact Real.sqrt_sq (le_of_lt hR_pos)
      rw [hp1]; dsimp [R]; nlinarith
    · have hp2 : ‖Δ.points 2‖ = R := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Δ, pts, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq (le_of_lt hR_pos)
      rw [hp2]; dsimp [R]; nlinarith
  let M : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (simplexFromKuhnLinearEquiv Δ).toContinuousLinearEquiv
  have hM : ∀ i : Fin 3,
      Δ.points i = Δ.points 0 + M ((kuhnSimplex (1 : Equiv.Perm (Fin 2))).points i) := by
    intro i
    have h1 := add_simplexFromKuhnLinearEquiv_kuhnVertex_one Δ i
    exact h1.symm
  have hdist01 : dist (Δ.points 0) (Δ.points 1) = Real.sqrt 2 * R := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Δ, pts, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (-R - 0) ^ 2 + (0 - R) ^ 2 = 2 * R ^ 2 := by ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hR_pos)]
  have hdist12 : dist (Δ.points 1) (Δ.points 2) = Real.sqrt 2 * R := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Δ, pts, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (0 - R) ^ 2 + (R - 0) ^ 2 = 2 * R ^ 2 := by ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hR_pos)]
  have hdist02 : dist (Δ.points 0) (Δ.points 2) = 2 * R := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Δ, pts, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (-R - R) ^ 2 + (0 - 0) ^ 2 = (2 * R) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hle_2R : longestEdgeLength Δ ≤ 2 * R := by
    rw [longestEdgeLength_le_iff]; intro i j
    have hsqrt2 : Real.sqrt 2 * R ≤ 2 * R := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right this (le_of_lt hR_pos)
    fin_cases i <;> fin_cases j
    · rw [dist_self]; positivity
    · linarith [hdist01]
    · linarith [hdist02]
    · rw [dist_comm]; linarith [hdist01]
    · rw [dist_self]; positivity
    · linarith [hdist12]
    · rw [dist_comm]; linarith [hdist02]
    · rw [dist_comm]; linarith [hdist12]
    · rw [dist_self]; positivity
  have hedge_eq : longestEdgeLength Δ = 2 * R := by
    apply le_antisymm hle_2R
    rw [← hdist02]
    exact dist_points_le_longestEdgeLength Δ 0 2
  have hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin 2))).points (Fin.last 2))‖ =
      longestEdgeLength Δ := by
    have hlast : M ((kuhnSimplex (1 : Equiv.Perm (Fin 2))).points (Fin.last 2)) =
        Δ.points 2 - Δ.points 0 := by
      exact simplexFromKuhnLinearEquiv_kuhnVertex_one Δ (Fin.last 2)
    rw [hlast, ← dist_eq_norm, dist_comm, hdist02, hedge_eq]
  exact ⟨Δ, M, hbd, hM, hDiag⟩

end Papers.arxiv_2607_06801
