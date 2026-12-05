module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.AdaptiveQuadrature

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quadrature Choice, Box Bisection, Directional Indicators, and Section 4.3 Erratum

Formalization of Section 4.2 (`adaptive-quad.tex:156–179`) and Section 4.3
(`\label{subsec:anisotropic-refinement-rules}`, `adaptive-quad.tex:180–254`) of `arXiv:2605.00308`:

* `AxisBox`, `AxisBox.bisectMinus`, `AxisBox.bisectPlus`,
  `integral_openSet_eq_bisectMinus_add_bisectPlus`: closed and open axis-aligned hyperrectangles,
  coordinate bisection along hyperplane `j`, disjointness and covering of child boxes, and exact
  integral additivity.
* `idealDirEst`, `idealDirReduction`: the post-bisection remaining error sum
  $\widehat{\zeta}_K^j = \delta_{K_j^+} + \delta_{K_j^-}$ (`\label{eq:ideal-dir-estimate}`,
  `adaptive-quad.tex:209`) and the ideal directional error reduction
  $\delta_K - \widehat{\zeta}_K^j$.
* `centeredFivePointFourthDiff`, `genzMalikIndicator`,
  `centeredFivePointFourthDiff_quartic`,
  `centeredFivePointFourthDiff_eq_zero_of_mem_coordPolySubmodule`: symmetric 5-point fourth
  difference stencil, Genz–Malik directional difficulty indicator $\zeta_K^j$, exact quartic
  scaling $24 a_4 h^4$, and vanishing on tensor-product polynomials of coordinate degree $\le 3$.
* `IsMonotoneDirIndicator`, `isMonotoneDirIndicator_iff_idealDirEst_antitone`,
  `idealDirEst_direction_erratum_counterexample`: repaired directional monotonicity criterion and
  compiling counterexample on $K_0 = [0, 1]^2$ with $f(x) = \frac{1}{16} x_0^4 + x_1^4$
  ($0 < \zeta_{K_0}^0 < \zeta_{K_0}^1$) refuting the reversed inequality printed in
  `adaptive-quad.tex:228`.
* `sum_boxEval_nonneg_of_isPositive`, `compositeQuadLoss_boxEval_nonneg_of_isPositive`,
  `tensorGaussLegendre_exact_and_positive`, `exists_neg_quad_of_neg_weight_closedNewtonCotes`:
  nonnegativity of composite positive-weight box quadrature, polynomial exactness and weight
  positivity of tensor-product Gauss–Legendre rules, and negative-weight unboundedness from below
  for the `9`-point closed Newton–Cotes rule.

## Source correspondence

* `adaptive-quad.tex`:
  - Section 4.2 (`lines 156–179`): `sum_boxEval_nonneg_of_isPositive`,
    `compositeQuadLoss_boxEval_nonneg_of_isPositive`, `tensorGaussLegendre_exact_and_positive`,
    `exists_neg_quad_of_neg_weight_closedNewtonCotes`.
  - Section 4.3 (`\label{subsec:anisotropic-refinement-rules}`, `lines 180–254`):
    - Coordinate bisection (`lines 194–213`): `AxisBox`, `AxisBox.bisectMinus`,
      `AxisBox.bisectPlus`, `integral_openSet_eq_bisectMinus_add_bisectPlus`.
    - Ideal post-bisection directional quantities (`\label{eq:ideal-dir-estimate}`,
      `lines 208–210`): `idealDirEst`, `idealDirReduction`.
    - Genz–Malik 5-point fourth difference and directional indicator (`lines 230–245`):
      `centeredFivePointFourthDiff`, `genzMalikIndicator`,
      `centeredFivePointFourthDiff_quartic`,
      `centeredFivePointFourthDiff_eq_zero_of_mem_coordPolySubmodule`.
    - Directional ordering condition (`lines 222–229`): `IsMonotoneDirIndicator`,
      `isMonotoneDirIndicator_iff_idealDirEst_antitone`,
      `idealDirEst_direction_erratum_counterexample`.

## Formalization Notes

* `adaptive-quad.tex:228` (`arXiv:2605.00308`): defines
  $\widehat{\zeta}_K^j \doteq \delta_{K_j^+} + \delta_{K_j^-}$ in `\eqref{eq:ideal-dir-estimate}`
  (post-bisection remaining error), selects $\mathrm{argmax}_j \zeta_K^j$ for bisection, yet
  prints $\zeta_K^j \le \zeta_K^l \implies \widehat{\zeta}_K^j \le \widehat{\zeta}_K^l$ in line
  228. Refuted with strictly positive directional indicators $0 < \zeta_{K_0}^0 < \zeta_{K_0}^1$ by
  `idealDirEst_direction_erratum_counterexample` and repaired in `IsMonotoneDirIndicator` via
  `idealDirReduction` (equivalently, antitone `idealDirEst`).
-/

@[expose] public section

namespace Papers.arxiv_2605_00308

open MeasureTheory

/-! ### Axis-aligned boxes and anisotropic bisection -/

section AxisBoxSec

/-- Closed axis-aligned hyperrectangle `∏ i, [lower i, upper i]` in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure AxisBox (d : ℕ) where
  /-- Coordinatewise lower endpoint `a_i` of the box. -/
  lower : Fin d → ℝ
  /-- Coordinatewise upper endpoint `b_i` of the box. -/
  upper : Fin d → ℝ
  /-- Coordinatewise non-degeneracy `lower i ≤ upper i`. -/
  lower_le : ∀ i : Fin d, lower i ≤ upper i

/-- Classical decidable equality on `AxisBox d` for finite partition operations. -/
noncomputable instance instDecidableEqAxisBox (d : ℕ) : DecidableEq (AxisBox d) :=
  Classical.decEq _

/-- Strictly positive edge length `lower i < upper i` in every coordinate. -/
def AxisBox.IsPositive {d : ℕ} (K : AxisBox d) : Prop := ∀ i : Fin d, K.lower i < K.upper i
theorem AxisBox.isPositive_def {d : ℕ} (K : AxisBox d) :
    K.IsPositive = (∀ i : Fin d, K.lower i < K.upper i) := rfl
@[simp, grind =] theorem AxisBox.isPositive_iff {d : ℕ} {K : AxisBox d} :
    K.IsPositive ↔ ∀ i : Fin d, K.lower i < K.upper i := Iff.rfl

/-- Underlying closed box set `TauCeti.PDE.closedBox K.lower K.upper`. -/
def AxisBox.set {d : ℕ} (K : AxisBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.PDE.closedBox K.lower K.upper
theorem AxisBox.set_def {d : ℕ} (K : AxisBox d) :
    K.set = TauCeti.PDE.closedBox K.lower K.upper := rfl
@[simp, grind =] theorem AxisBox.mem_set_iff {d : ℕ} {K : AxisBox d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.set ↔ ∀ i : Fin d, K.lower i ≤ x i ∧ x i ≤ K.upper i := by
  rw [AxisBox.set_def, TauCeti.PDE.mem_closedBox]

/-- Underlying open box set `FiniteElement.openBox K.lower K.upper`. -/
def AxisBox.openSet {d : ℕ} (K : AxisBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  (FiniteElement.openBox K.lower K.upper : Set (EuclideanSpace ℝ (Fin d)))
theorem AxisBox.openSet_def {d : ℕ} (K : AxisBox d) :
    K.openSet = (FiniteElement.openBox K.lower K.upper : Set (EuclideanSpace ℝ (Fin d))) := rfl
@[simp, grind =] theorem AxisBox.mem_openSet_iff {d : ℕ} {K : AxisBox d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.openSet ↔ ∀ i : Fin d, K.lower i < x i ∧ x i < K.upper i := by
  rw [AxisBox.openSet_def, SetLike.mem_coe, FiniteElement.mem_openBox_iff]

/-- Coordinate edge length `K.upper i - K.lower i`. -/
noncomputable def AxisBox.edgeLength {d : ℕ} (K : AxisBox d) (i : Fin d) : ℝ :=
  K.upper i - K.lower i
theorem AxisBox.edgeLength_def {d : ℕ} (K : AxisBox d) (i : Fin d) :
    K.edgeLength i = K.upper i - K.lower i := rfl
@[simp, grind =] theorem AxisBox.edgeLength_apply {d : ℕ} (K : AxisBox d) (i : Fin d) :
    K.edgeLength i = K.upper i - K.lower i := rfl
theorem AxisBox.edgeLength_nonneg {d : ℕ} (K : AxisBox d) (i : Fin d) : 0 ≤ K.edgeLength i :=
  sub_nonneg.mpr (K.lower_le i)
theorem AxisBox.edgeLength_pos {d : ℕ} {K : AxisBox d} (hK : K.IsPositive) (i : Fin d) :
    0 < K.edgeLength i := sub_pos.mpr (hK i)

/-- Geometric centroid `((K.lower i + K.upper i) / 2)_i`. -/
noncomputable def AxisBox.center {d : ℕ} (K : AxisBox d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (K.lower i + K.upper i) / 2)
theorem AxisBox.center_def {d : ℕ} (K : AxisBox d) :
    K.center = WithLp.toLp 2 (fun i ↦ (K.lower i + K.upper i) / 2) := rfl
@[simp, grind =] theorem AxisBox.center_apply {d : ℕ} (K : AxisBox d) (i : Fin d) :
    K.center i = (K.lower i + K.upper i) / 2 := rfl
theorem AxisBox.openSet_subset_set {d : ℕ} (K : AxisBox d) : K.openSet ⊆ K.set :=
  Quadrature.openBox_subset_closedBox K.lower K.upper
theorem AxisBox.nonempty_openSet {d : ℕ} {K : AxisBox d} (hK : K.IsPositive) :
    K.openSet.Nonempty := FiniteElement.nonempty_openBox hK

/-- Lower half-box `K_j^-` obtained by bisecting `K` along coordinate `j`. -/
noncomputable def AxisBox.bisectMinus {d : ℕ} (K : AxisBox d) (j : Fin d) : AxisBox d where
  lower := K.lower
  upper := Function.update K.upper j ((K.lower j + K.upper j) / 2)
  lower_le i := by
    rw [Function.update_apply]; split_ifs with h
    exacts [h ▸ (by linarith [K.lower_le i]), K.lower_le i]

/-- Upper half-box `K_j^+` obtained by bisecting `K` along coordinate `j`. -/
noncomputable def AxisBox.bisectPlus {d : ℕ} (K : AxisBox d) (j : Fin d) : AxisBox d where
  lower := Function.update K.lower j ((K.lower j + K.upper j) / 2)
  upper := K.upper
  lower_le i := by
    rw [Function.update_apply]; split_ifs with h
    exacts [h ▸ (by linarith [K.lower_le i]), K.lower_le i]

@[simp, grind =] theorem AxisBox.bisectMinus_lower {d : ℕ} (K : AxisBox d) (j i : Fin d) :
    (K.bisectMinus j).lower i = K.lower i := rfl
@[simp, grind =] theorem AxisBox.bisectMinus_upper {d : ℕ} (K : AxisBox d) (j i : Fin d) :
    (K.bisectMinus j).upper i = if i = j then (K.lower j + K.upper j) / 2 else K.upper i := by
  dsimp [bisectMinus]; rw [Function.update_apply]
@[simp, grind =] theorem AxisBox.bisectPlus_lower {d : ℕ} (K : AxisBox d) (j i : Fin d) :
    (K.bisectPlus j).lower i = if i = j then (K.lower j + K.upper j) / 2 else K.lower i := by
  dsimp [bisectPlus]; rw [Function.update_apply]
@[simp, grind =] theorem AxisBox.bisectPlus_upper {d : ℕ} (K : AxisBox d) (j i : Fin d) :
    (K.bisectPlus j).upper i = K.upper i := rfl
@[grind =] theorem edgeLength_bisectMinus {d : ℕ} (K : AxisBox d) (j i : Fin d) :
    (K.bisectMinus j).edgeLength i = if i = j then K.edgeLength j / 2 else K.edgeLength i := by
  by_cases hij : i = j <;> simp [AxisBox.edgeLength_apply, hij]; ring
@[grind =] theorem edgeLength_bisectPlus {d : ℕ} (K : AxisBox d) (j i : Fin d) :
    (K.bisectPlus j).edgeLength i = if i = j then K.edgeLength j / 2 else K.edgeLength i := by
  by_cases hij : i = j <;> simp [AxisBox.edgeLength_apply, hij]; ring
theorem isPositive_bisectMinus {d : ℕ} {K : AxisBox d} (hK : K.IsPositive) (j : Fin d) :
    (K.bisectMinus j).IsPositive := fun i ↦ by
  rcases eq_or_ne i j with rfl | hij <;> [exact (by simp; linarith [hK i]); simp [hij, hK i]]
theorem isPositive_bisectPlus {d : ℕ} {K : AxisBox d} (hK : K.IsPositive) (j : Fin d) :
    (K.bisectPlus j).IsPositive := fun i ↦ by
  rcases eq_or_ne i j with rfl | hij <;> [exact (by simp; linarith [hK i]); simp [hij, hK i]]
theorem bisectMinus_ne_bisectPlus {d : ℕ} {K : AxisBox d} {j : Fin d}
    (hj : K.lower j < K.upper j) : K.bisectMinus j ≠ K.bisectPlus j := fun h ↦ by
  have hl := congrFun (congrArg AxisBox.lower h) j; simp at hl; linarith

theorem openSet_bisectMinus_disjoint_openSet_bisectPlus {d : ℕ} (K : AxisBox d) (j : Fin d) :
    Disjoint (K.bisectMinus j).openSet (K.bisectPlus j).openSet := by
  rw [Set.disjoint_left]; intro x hxm hxp
  have hm := (AxisBox.mem_openSet_iff.mp hxm) j; have hp := (AxisBox.mem_openSet_iff.mp hxp) j
  simp only [AxisBox.bisectMinus_upper, AxisBox.bisectPlus_lower, ↓reduceIte] at hm hp; linarith

private lemma box_subset_of_le {d : ℕ} {A B : AxisBox d}
    (h : ∀ i, B.lower i ≤ A.lower i ∧ A.upper i ≤ B.upper i) :
    A.openSet ⊆ B.openSet ∧ A.set ⊆ B.set :=
  ⟨fun _ hx ↦ AxisBox.mem_openSet_iff.mpr fun i ↦
      ⟨(h i).1.trans_lt ((AxisBox.mem_openSet_iff.mp hx) i).1,
        ((AxisBox.mem_openSet_iff.mp hx) i).2.trans_le (h i).2⟩,
    fun _ hx ↦ AxisBox.mem_set_iff.mpr fun i ↦
      ⟨(h i).1.trans ((AxisBox.mem_set_iff.mp hx) i).1,
        ((AxisBox.mem_set_iff.mp hx) i).2.trans (h i).2⟩⟩

private lemma bisect_box_subset {d : ℕ} (K : AxisBox d) (j : Fin d) (b : Bool) :
    let C := if b then K.bisectMinus j else K.bisectPlus j
    C.openSet ⊆ K.openSet ∧ C.set ⊆ K.set := by
  cases b <;> refine box_subset_of_le fun i ↦ by
    by_cases hij : i = j <;> simp [hij]; linarith [K.lower_le j]

theorem openSet_bisectMinus_subset {d : ℕ} (K : AxisBox d) (j : Fin d) :
    (K.bisectMinus j).openSet ⊆ K.openSet := (bisect_box_subset K j true).1
theorem openSet_bisectPlus_subset {d : ℕ} (K : AxisBox d) (j : Fin d) :
    (K.bisectPlus j).openSet ⊆ K.openSet := (bisect_box_subset K j false).1
theorem set_bisectMinus_subset {d : ℕ} (K : AxisBox d) (j : Fin d) :
    (K.bisectMinus j).set ⊆ K.set := (bisect_box_subset K j true).2
theorem set_bisectPlus_subset {d : ℕ} (K : AxisBox d) (j : Fin d) :
    (K.bisectPlus j).set ⊆ K.set := (bisect_box_subset K j false).2

/-- The closed child boxes `K.bisectMinus j` and `K.bisectPlus j` cover `K.set`. -/
theorem set_bisectMinus_union_set_bisectPlus {d : ℕ} (K : AxisBox d) (j : Fin d) :
    (K.bisectMinus j).set ∪ (K.bisectPlus j).set = K.set := by
  refine subset_antisymm (Set.union_subset (set_bisectMinus_subset K j)
    (set_bisectPlus_subset K j)) fun x hx ↦ ?_
  have hx' := AxisBox.mem_set_iff.mp hx
  rcases le_total (x j) ((K.lower j + K.upper j) / 2) with hle | hge
  · exact Or.inl (AxisBox.mem_set_iff.mpr fun i ↦ by
      rw [AxisBox.bisectMinus_lower, AxisBox.bisectMinus_upper]; split_ifs with hij
      exacts [by subst hij; exact ⟨(hx' i).1, hle⟩, hx' i])
  · exact Or.inr (AxisBox.mem_set_iff.mpr fun i ↦ by
      rw [AxisBox.bisectPlus_lower, AxisBox.bisectPlus_upper]; split_ifs with hij
      exacts [by subst hij; exact ⟨hge, (hx' i).2⟩, hx' i])

/-- Integral additivity over the two half-boxes produced by bisecting `K` along coordinate `j`. -/
theorem integral_openSet_eq_bisectMinus_add_bisectPlus {d : ℕ} (K : AxisBox d) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f K.set volume) :
    (∫ x in K.openSet, f x) =
      (∫ x in (K.bisectMinus j).openSet, f x) + ∫ x in (K.bisectPlus j).openSet, f x := by
  have hae_u := (Quadrature.openBox_ae_eq_closedBox (K.bisectMinus j).lower_le).union
    (Quadrature.openBox_ae_eq_closedBox (K.bisectPlus j).lower_le)
  rw [AxisBox.openSet_def, setIntegral_congr_set (Quadrature.openBox_ae_eq_closedBox K.lower_le),
    ← AxisBox.set_def, ← set_bisectMinus_union_set_bisectPlus K j, AxisBox.set_def,
    AxisBox.set_def, ← setIntegral_congr_set hae_u, ← AxisBox.openSet_def, ← AxisBox.openSet_def]
  exact setIntegral_union (openSet_bisectMinus_disjoint_openSet_bisectPlus K j)
    (FiniteElement.openBox _ _).isOpen.measurableSet
    (hf.mono_set ((AxisBox.openSet_subset_set _).trans (set_bisectMinus_subset K j)))
    (hf.mono_set ((AxisBox.openSet_subset_set _).trans (set_bisectPlus_subset K j)))

end AxisBoxSec

/-! ### Directional error indicators, Genz–Malik 4th difference, and Section 4.3 erratum -/

section DirectionalIndicators

/-- Ideal post-bisection remaining error `\hat{\zeta}_K^j = \delta_{K_j^-} + \delta_{K_j^+}`
(`adaptive-quad.tex:209`). -/
noncomputable def idealDirEst {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d) (j : Fin d) : ℝ :=
  cellErrorEst Q Q' (K.bisectMinus j) + cellErrorEst Q Q' (K.bisectPlus j)
theorem idealDirEst_def {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d) (j : Fin d) :
    idealDirEst Q Q' K j =
      cellErrorEst Q Q' (K.bisectMinus j) + cellErrorEst Q Q' (K.bisectPlus j) := rfl
@[simp, grind =] theorem idealDirEst_apply {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d)
    (j : Fin d) : idealDirEst Q Q' K j = |Q' (K.bisectMinus j) - Q (K.bisectMinus j)| +
      |Q' (K.bisectPlus j) - Q (K.bisectPlus j)| := rfl
theorem idealDirEst_nonneg {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d) (j : Fin d) :
    0 ≤ idealDirEst Q Q' K j := add_nonneg (cellErrorEst_nonneg Q Q' _) (cellErrorEst_nonneg Q Q' _)

/-- Ideal directional error reduction `\delta_K - \hat{\zeta}_K^j`. -/
noncomputable def idealDirReduction {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d)
    (j : Fin d) : ℝ := cellErrorEst Q Q' K - idealDirEst Q Q' K j
theorem idealDirReduction_def {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d) (j : Fin d) :
    idealDirReduction Q Q' K j = cellErrorEst Q Q' K - idealDirEst Q Q' K j := rfl
@[simp, grind =] theorem idealDirReduction_apply {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d)
    (j : Fin d) : idealDirReduction Q Q' K j = |Q' K - Q K| -
      (|Q' (K.bisectMinus j) - Q (K.bisectMinus j)| +
        |Q' (K.bisectPlus j) - Q (K.bisectPlus j)|) := rfl

/-- Centered 5-point fourth-difference stencil along coordinate `j` with step `h` around `c`. -/
noncomputable def centeredFivePointFourthDiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (j : Fin d) (h : ℝ) : ℝ :=
  let ej := EuclideanSpace.basisFun (Fin d) ℝ j
  f (c - (2 * h) • ej) - 4 * f (c - h • ej) + 6 * f c - 4 * f (c + h • ej) +
    f (c + (2 * h) • ej)
@[simp, grind =] theorem centeredFivePointFourthDiff_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d)) (j : Fin d) (h : ℝ) :
    centeredFivePointFourthDiff f c j h =
      f (c - (2 * h) • EuclideanSpace.basisFun (Fin d) ℝ j) -
        4 * f (c - h • EuclideanSpace.basisFun (Fin d) ℝ j) + 6 * f c -
        4 * f (c + h • EuclideanSpace.basisFun (Fin d) ℝ j) +
        f (c + (2 * h) • EuclideanSpace.basisFun (Fin d) ℝ j) := rfl
theorem centeredFivePointFourthDiff_add {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (j : Fin d) (h : ℝ) :
    centeredFivePointFourthDiff (fun x ↦ f x + g x) c j h =
      centeredFivePointFourthDiff f c j h + centeredFivePointFourthDiff g c j h := by
  simp only [centeredFivePointFourthDiff_apply]; ring
theorem centeredFivePointFourthDiff_smul {d : ℕ} (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (j : Fin d) (h : ℝ) :
    centeredFivePointFourthDiff (fun x ↦ r * f x) c j h =
      r * centeredFivePointFourthDiff f c j h := by
  simp only [centeredFivePointFourthDiff_apply]; ring

private lemma coord_add_smul_basisFun {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (j i : Fin d) (t : ℝ) :
    (c + t • EuclideanSpace.basisFun (Fin d) ℝ j) i = if i = j then c i + t else c i := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]; split_ifs with hij <;> simp [hij]

/-- Exact quartic identity for `centeredFivePointFourthDiff`. -/
theorem centeredFivePointFourthDiff_quartic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (j : Fin d) (h a₀ a₁ a₂ a₃ a₄ : ℝ)
    (hf : ∀ t : ℝ, f (c + t • EuclideanSpace.basisFun (Fin d) ℝ j) =
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) :
    centeredFivePointFourthDiff f c j h = 24 * a₄ * h ^ 4 := by
  have h0 : f c = a₀ + a₁ * 0 + a₂ * 0 ^ 2 + a₃ * 0 ^ 3 + a₄ * 0 ^ 4 := by simpa using hf 0
  rw [centeredFivePointFourthDiff_apply]; simp_rw [sub_eq_add_neg, ← neg_smul]
  rw [hf, hf, hf, hf, h0]; ring

/-- Exact vanishing of `centeredFivePointFourthDiff` on coordinate cubics. -/
theorem centeredFivePointFourthDiff_cubic_eq_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (j : Fin d) (h a₀ a₁ a₂ a₃ : ℝ)
    (hf : ∀ t : ℝ, f (c + t • EuclideanSpace.basisFun (Fin d) ℝ j) =
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) :
    centeredFivePointFourthDiff f c j h = 0 := by
  simpa using centeredFivePointFourthDiff_quartic f c j h a₀ a₁ a₂ a₃ 0 fun t ↦ by rw [hf t]; ring

/-- Vanishing of `centeredFivePointFourthDiff` on `FiniteElement.coordPolySubmodule p` (`p j ≤ 3`).
-/
theorem centeredFivePointFourthDiff_eq_zero_of_mem_coordPolySubmodule {d : ℕ} {p : Fin d → ℕ}
    {j : Fin d} (hpj : p j ≤ 3) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.coordPolySubmodule p) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    centeredFivePointFourthDiff q c j h = 0 := by
  rw [FiniteElement.coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ (by simp [centeredFivePointFourthDiff_apply])
    (fun f₁ f₂ _ _ h₁ h₂ ↦ by
      change centeredFivePointFourthDiff (fun x ↦ f₁ x + f₂ x) c j h = 0
      rw [centeredFivePointFourthDiff_add, h₁, h₂, add_zero])
    (fun a f _ hf ↦ by
      change centeredFivePointFourthDiff (fun x ↦ a * f x) c j h = 0
      rw [centeredFivePointFourthDiff_smul, hf, mul_zero]) hq
  rintro _ ⟨α, hα, rfl⟩; have hdeg : α j ≤ 3 := (hα j).trans hpj
  let r : ℝ := ∏ i ∈ Finset.univ.erase j, c i ^ α i
  have hline : ∀ t : ℝ, FiniteElement.monomialFun α
      (c + t • EuclideanSpace.basisFun (Fin d) ℝ j) = r * (c j + t) ^ α j := fun t ↦ by
    rw [FiniteElement.monomialFun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hprod : ∏ i ∈ Finset.univ.erase j,
        (c + t • EuclideanSpace.basisFun (Fin d) ℝ j) i ^ α i = r :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hprod]; simp only [coord_add_smul_basisFun, ↓reduceIte]; rw [mul_comm]
  have cz := centeredFivePointFourthDiff_cubic_eq_zero (FiniteElement.monomialFun α) c j h
  rcases (by omega : α j = 0 ∨ α j = 1 ∨ α j = 2 ∨ α j = 3) with h0 | h1 | h2 | h3
  · exact cz r 0 0 0 fun t ↦ by rw [hline t, h0]; ring
  · exact cz (r * c j) r 0 0 fun t ↦ by rw [hline t, h1]; ring
  · exact cz (r * c j ^ 2) (2 * r * c j) r 0 fun t ↦ by rw [hline t, h2]; ring
  · exact cz (r * c j ^ 3) (3 * r * c j ^ 2) (3 * r * c j) r fun t ↦ by rw [hline t, h3]; ring

/-- Genz–Malik directional difficulty indicator `\zeta_K^j = |Δ⁴_j f(c_K; λ h_j)|`. -/
noncomputable def genzMalikIndicator {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : AxisBox d)
    (lam : ℝ) (j : Fin d) : ℝ :=
  |centeredFivePointFourthDiff f K.center j (lam * K.edgeLength j)|
@[simp, grind =] theorem genzMalikIndicator_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : AxisBox d) (lam : ℝ) (j : Fin d) : genzMalikIndicator f K lam j =
      |centeredFivePointFourthDiff f K.center j (lam * K.edgeLength j)| := rfl
theorem genzMalikIndicator_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : AxisBox d)
    (lam : ℝ) (j : Fin d) : 0 ≤ genzMalikIndicator f K lam j := abs_nonneg _

/-- Repaired directional indicator monotonicity: `zeta j ≤ zeta l` implies greater ideal error
reduction `idealDirReduction Q Q' K j ≤ idealDirReduction Q Q' K l`. -/
def IsMonotoneDirIndicator {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d)
    (zeta : Fin d → ℝ) : Prop :=
  ∀ j l : Fin d, zeta j ≤ zeta l → idealDirReduction Q Q' K j ≤ idealDirReduction Q Q' K l
theorem isMonotoneDirIndicator_def {d : ℕ} (Q Q' : AxisBox d → ℝ) (K : AxisBox d)
    (zeta : Fin d → ℝ) : IsMonotoneDirIndicator Q Q' K zeta =
      (∀ j l : Fin d, zeta j ≤ zeta l → idealDirReduction Q Q' K j ≤ idealDirReduction Q Q' K l) :=
  rfl
@[simp, grind =] theorem isMonotoneDirIndicator_iff {d : ℕ} {Q Q' : AxisBox d → ℝ} {K : AxisBox d}
    {zeta : Fin d → ℝ} : IsMonotoneDirIndicator Q Q' K zeta ↔
      ∀ j l : Fin d, zeta j ≤ zeta l → idealDirReduction Q Q' K j ≤ idealDirReduction Q Q' K l :=
  Iff.rfl
theorem isMonotoneDirIndicator_iff_idealDirEst_antitone {d : ℕ} {Q Q' : AxisBox d → ℝ}
    {K : AxisBox d} {zeta : Fin d → ℝ} : IsMonotoneDirIndicator Q Q' K zeta ↔
      ∀ j l : Fin d, zeta j ≤ zeta l → idealDirEst Q Q' K l ≤ idealDirEst Q Q' K j := by
  refine forall₂_congr fun j l ↦ imp_congr_right fun _ ↦ ?_
  rw [idealDirReduction_def, idealDirReduction_def]; constructor <;> intro h <;> linarith

private lemma boxAffineMap_fin2_quartic_coord (B : AxisBox 2) (m : Fin 2) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (FiniteElement.boxAffineMap B.lower B.upper x) m ^ 4) =
      fun x ↦ ∏ i : Fin 2,
        (if i = m then (B.lower m + B.edgeLength m * x i) ^ 4 else (1 : ℝ)) := by
  ext x; fin_cases m
  · simp [FiniteElement.boxAffineMap_apply, AxisBox.edgeLength_apply]
  · simp [FiniteElement.boxAffineMap_apply, AxisBox.edgeLength_apply]

private lemma gaussLegendre_one_eval_affine_quartic (c h : ℝ) :
    (Quadrature.gaussLegendreUnitRule 1).eval (fun t ↦ (c + h * t) ^ 4) =
      c ^ 4 + 2 * c ^ 3 * h + 2 * c ^ 2 * h ^ 2 + c * h ^ 3 + 7 / 36 * h ^ 4 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_two, Quadrature.gaussLegendreUnitRule_nodes,
    Quadrature.gaussLegendreUnitRule_one_weights_zero,
    Quadrature.gaussLegendreUnitRule_one_weights_one, Quadrature.gaussLegendreUnitNodes_one_zero,
    Quadrature.gaussLegendreUnitNodes_one_one]; simp only [smul_eq_mul]
  field_simp [hpos.ne']; ring_nf
  rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; ring

/-- Closed-form 2-point Gauss–Legendre box evaluation on `x ↦ x m ^ 4` in `ℝ²`. -/
theorem boxGaussLegendreEval_one_quartic_coord (B : AxisBox 2) (m : Fin 2) :
    Quadrature.boxGaussLegendreEval 2 1 B.lower B.upper (fun x ↦ x m ^ 4) =
      (B.edgeLength 0 * B.edgeLength 1) * (B.lower m ^ 4 + 2 * B.lower m ^ 3 * B.edgeLength m +
        2 * B.lower m ^ 2 * B.edgeLength m ^ 2 + B.lower m * B.edgeLength m ^ 3 +
        7 / 36 * B.edgeLength m ^ 4) := by
  have hw1 : (Quadrature.gaussLegendreUnitRule 1).eval (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
    rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_two,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one]; norm_num
  rw [Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_apply, Fin.prod_univ_two,
    smul_eq_mul, boxAffineMap_fin2_quartic_coord B m,
    Quadrature.tensorProdEval_prod (g := fun i t ↦
      if i = m then (B.lower m + B.edgeLength m * t) ^ 4 else (1 : ℝ)), Fin.prod_univ_two]
  fin_cases m
  · have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.zero_eta, ↓reduceIte, h01, hw1, mul_one,
      gaussLegendre_one_eval_affine_quartic, AxisBox.edgeLength_apply]
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Fin.mk_one, h01, ↓reduceIte, hw1, one_mul,
      gaussLegendre_one_eval_affine_quartic, AxisBox.edgeLength_apply]

/-- Closed-form exact integral on `B.openSet` for `x ↦ x m ^ 4` in `ℝ²`. -/
theorem integral_openSet_quartic_coord {B : AxisBox 2} (hB : B.IsPositive) (m : Fin 2) :
    (∫ x in B.openSet, x m ^ 4) = (B.edgeLength 0 * B.edgeLength 1) *
      (B.lower m ^ 4 + 2 * B.lower m ^ 3 * B.edgeLength m +
        2 * B.lower m ^ 2 * B.edgeLength m ^ 2 + B.lower m * B.edgeLength m ^ 3 +
        1 / 5 * B.edgeLength m ^ 4) := by
  have hlen := B.edgeLength_pos hB m
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t ↦ (B.lower m + B.edgeLength m * t) ^ 5 / (5 * B.edgeLength m))
      ((B.lower m + B.edgeLength m * t) ^ 4) t := fun t _ ↦
    (((((hasDerivAt_id t).const_mul _).const_add _).pow 5).div_const _).congr_deriv <| by
      simp only [id_eq, mul_one, Nat.cast_ofNat]; field_simp [hlen.ne']
  rw [AxisBox.openSet_def, Quadrature.integral_openBox_eq_affine_pullback_real hB,
    Fin.prod_univ_two, boxAffineMap_fin2_quartic_coord B m,
    Quadrature.integral_openBox_zero_one_prod (g := fun i t ↦
      if i = m then (B.lower m + B.edgeLength m * t) ^ 4 else (1 : ℝ)), Fin.prod_univ_two]
  fin_cases m
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.zero_eta, ↓reduceIte, h10, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] at *
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [mul_one, mul_zero, add_zero]
    field_simp [hlen.ne']; simp only [AxisBox.edgeLength_apply]; ring
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Fin.mk_one, ↓reduceIte, h01, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul] at *
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [mul_one, mul_zero, add_zero]
    field_simp [hlen.ne']; simp only [AxisBox.edgeLength_apply]; ring

/-- Exactness of 3-point Gauss–Legendre (`k = 2`) on `x ↦ x m ^ 4` over `B`. -/
theorem boxGaussLegendreEval_two_quartic_coord (B : AxisBox 2) (m : Fin 2) :
    Quadrature.boxGaussLegendreEval 2 2 B.lower B.upper (fun x ↦ x m ^ 4) =
      ∫ x in B.openSet, x m ^ 4 :=
  Quadrature.boxGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule (m := 4) (by decide)
    B.lower_le (by
      fin_cases m
      · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x ((fun i ↦ i) ⟨0, by decide⟩) ^ 4) =
            FiniteElement.monomialFun ![4, 0]
          from by ext x; simp [FiniteElement.monomialFun_def, Fin.prod_univ_two]]
        exact FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by simp [Fin.sum_univ_two])
      · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x ((fun i ↦ i) ⟨1, by decide⟩) ^ 4) =
            FiniteElement.monomialFun ![0, 4]
          from by ext x; simp [FiniteElement.monomialFun_def, Fin.prod_univ_two]]
        exact FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by simp [Fin.sum_univ_two]))

/-- Cellwise error `cellErrorEst` for `x ↦ x 1 ^ 4` comparing `k = 1` and `k = 2` Gauss–Legendre. -/
theorem cellErrorEst_quartic {B : AxisBox 2} (hB : B.IsPositive) :
    cellErrorEst (fun K ↦ Quadrature.boxGaussLegendreEval 2 1 K.lower K.upper fun x ↦ x 1 ^ 4)
        (fun K ↦ Quadrature.boxGaussLegendreEval 2 2 K.lower K.upper fun x ↦ x 1 ^ 4) B =
      (1 / 180 : ℝ) * B.edgeLength 0 * B.edgeLength 1 ^ 5 := by
  have hpos0 := B.edgeLength_pos hB 0; have hpos1 := B.edgeLength_pos hB 1
  rw [cellErrorEst_apply, boxGaussLegendreEval_two_quartic_coord B 1,
    integral_openSet_quartic_coord hB 1, boxGaussLegendreEval_one_quartic_coord B 1,
    show _ - _ = (1 / 180 : ℝ) * B.edgeLength 0 * B.edgeLength 1 ^ 5 by ring,
    abs_of_nonneg (by positivity)]

/-- Genz–Malik indicator values on `[0, 1]^2` for `f(x) = a * x₁⁴`. -/
theorem genzMalikIndicator_unitSquare_quartic {a lam : ℝ} (ha : 0 ≤ a) :
    let K₀ : AxisBox 2 := ⟨0, 1, fun _ ↦ zero_le_one⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ a * x 1 ^ 4
    genzMalikIndicator f K₀ lam 0 = 0 ∧ genzMalikIndicator f K₀ lam 1 = 24 * a * lam ^ 4 := by
  intro K₀ f; have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [genzMalikIndicator_apply, centeredFivePointFourthDiff_cubic_eq_zero f K₀.center 0 _
      (a / 16) 0 0 0 fun t ↦ by simp [f, h10, K₀]; ring, abs_zero]
  · rw [genzMalikIndicator_apply, show K₀.edgeLength 1 = 1 by simp [K₀], mul_one,
      centeredFivePointFourthDiff_quartic f K₀.center 1 lam (a / 16) (a / 2) (3 * a / 2) (2 * a) a
        fun t ↦ by simp [f, K₀]; ring, abs_of_nonneg (by positivity)]

private lemma boxGL_linear_comb {d k : ℕ} (a b : Fin d → ℝ) (c₀ : ℝ)
    (g₀ g₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Quadrature.boxGaussLegendreEval d k a b (fun x ↦ c₀ * g₀ x + g₁ x) =
      c₀ * Quadrature.boxGaussLegendreEval d k a b g₀ +
        Quadrature.boxGaussLegendreEval d k a b g₁ := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ c₀ * g₀ x + g₁ x) =
      fun x ↦ (fun y ↦ c₀ • g₀ y) x + g₁ x := rfl
  rw [Quadrature.boxGaussLegendreEval_apply, h1, Quadrature.boxEval_add,
    Quadrature.boxEval_smul (f := g₀), smul_eq_mul,
    ← Quadrature.boxGaussLegendreEval_apply, ← Quadrature.boxGaussLegendreEval_apply]

private lemma cellErrorEst_two_quartics {B : AxisBox 2} (hB : B.IsPositive) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 16 : ℝ) * x 0 ^ 4 + x 1 ^ 4
    cellErrorEst (fun K ↦ Quadrature.boxGaussLegendreEval 2 1 K.lower K.upper f)
        (fun K ↦ Quadrature.boxGaussLegendreEval 2 2 K.lower K.upper f) B =
      (1 / 2880 : ℝ) * B.edgeLength 0 ^ 5 * B.edgeLength 1 +
        (1 / 180 : ℝ) * B.edgeLength 0 * B.edgeLength 1 ^ 5 := by
  intro f; have hpos0 := B.edgeLength_pos hB 0; have hpos1 := B.edgeLength_pos hB 1
  rw [cellErrorEst_apply, boxGL_linear_comb, boxGL_linear_comb,
    boxGaussLegendreEval_two_quartic_coord B 0, boxGaussLegendreEval_two_quartic_coord B 1,
    integral_openSet_quartic_coord hB 0, integral_openSet_quartic_coord hB 1,
    boxGaussLegendreEval_one_quartic_coord B 0, boxGaussLegendreEval_one_quartic_coord B 1,
    show _ - _ = (1 / 2880 : ℝ) * B.edgeLength 0 ^ 5 * B.edgeLength 1 +
      (1 / 180 : ℝ) * B.edgeLength 0 * B.edgeLength 1 ^ 5 by ring,
    abs_of_nonneg (by positivity)]

/-- **Erratum counterexample refuting `adaptive-quad.tex:228`**: on `K₀ = [0, 1]^2` with
`f(x) = (1 / 16) * x₀⁴ + x₁⁴`, 2-point Gauss–Legendre `Q`, and 3-point Gauss–Legendre `Q'`,
both directional indicators are strictly positive (`0 < ζ⁰ = (3 / 2) * lam ^ 4 < 24 * lam ^ 4 =
ζ¹`, matching `adaptive-quad.tex:197`), yet `idealDirEst Q Q' K₀ 1 = 1 / 1440 < 257 / 46080 =
idealDirEst Q Q' K₀ 0`, refuting `ζ⁰ ≤ ζ¹ ⟹ \hat{ζ}⁰ ≤ \hat{ζ}¹`. The repaired reduction
`idealDirReduction` satisfies `IsMonotoneDirIndicator`. -/
theorem idealDirEst_direction_erratum_counterexample {lam : ℝ} (hlam : 0 < lam) :
    let K₀ : AxisBox 2 := ⟨0, 1, fun _ ↦ zero_le_one⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 16 : ℝ) * x 0 ^ 4 + x 1 ^ 4
    let Q : AxisBox 2 → ℝ := fun K ↦ Quadrature.boxGaussLegendreEval 2 1 K.lower K.upper f
    let Q' : AxisBox 2 → ℝ := fun K ↦ Quadrature.boxGaussLegendreEval 2 2 K.lower K.upper f
    0 < genzMalikIndicator f K₀ lam 0 ∧ 0 < genzMalikIndicator f K₀ lam 1 ∧
      genzMalikIndicator f K₀ lam 0 = (3 / 2 : ℝ) * lam ^ 4 ∧
      genzMalikIndicator f K₀ lam 1 = 24 * lam ^ 4 ∧
      genzMalikIndicator f K₀ lam 0 ≤ genzMalikIndicator f K₀ lam 1 ∧
      idealDirEst Q Q' K₀ 1 = 1 / 1440 ∧ idealDirEst Q Q' K₀ 0 = 257 / 46080 ∧
      ¬ (idealDirEst Q Q' K₀ 0 ≤ idealDirEst Q Q' K₀ 1) ∧
      idealDirReduction Q Q' K₀ 0 = 5 / 15360 ∧ idealDirReduction Q Q' K₀ 1 = 1 / 192 ∧
      IsMonotoneDirIndicator Q Q' K₀ (genzMalikIndicator f K₀ lam) := by
  intro K₀ f Q Q'; have hK₀_pos : K₀.IsPositive := fun _ ↦ zero_lt_one
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hzeta0 : genzMalikIndicator f K₀ lam 0 = (3 / 2 : ℝ) * lam ^ 4 := by
    rw [genzMalikIndicator_apply, show K₀.edgeLength 0 = 1 by simp [K₀], mul_one,
      centeredFivePointFourthDiff_quartic f K₀.center 0 lam (17 / 256) (1 / 32) (3 / 32) (1 / 8)
        (1 / 16) fun t ↦ by simp [f, K₀, h01.symm]; ring,
      show (24 : ℝ) * (1 / 16) * lam ^ 4 = (3 / 2 : ℝ) * lam ^ 4 by ring,
      abs_of_nonneg (by positivity)]
  have hzeta1 : genzMalikIndicator f K₀ lam 1 = 24 * lam ^ 4 := by
    rw [genzMalikIndicator_apply, show K₀.edgeLength 1 = 1 by simp [K₀], mul_one,
      centeredFivePointFourthDiff_quartic f K₀.center 1 lam (17 / 256) (1 / 2) (3 / 2) 2 1
        fun t ↦ by simp [f, K₀, h01]; ring,
      show (24 : ℝ) * 1 * lam ^ 4 = 24 * lam ^ 4 by ring,
      abs_of_nonneg (by positivity)]
  have hdelta : cellErrorEst Q Q' K₀ = 17 / 2880 := by
    rw [cellErrorEst_two_quartics hK₀_pos]; simp [K₀]; norm_num
  have hideal0 : idealDirEst Q Q' K₀ 0 = 257 / 46080 := by
    rw [idealDirEst_def, cellErrorEst_two_quartics (isPositive_bisectMinus hK₀_pos 0),
      cellErrorEst_two_quartics (isPositive_bisectPlus hK₀_pos 0)]; simp [K₀, h01.symm]; norm_num
  have hideal1 : idealDirEst Q Q' K₀ 1 = 1 / 1440 := by
    rw [idealDirEst_def, cellErrorEst_two_quartics (isPositive_bisectMinus hK₀_pos 1),
      cellErrorEst_two_quartics (isPositive_bisectPlus hK₀_pos 1)]; simp [K₀, h01]; norm_num
  have hred0 : idealDirReduction Q Q' K₀ 0 = 5 / 15360 := by
    rw [idealDirReduction_def, hdelta, hideal0]; norm_num
  have hred1 : idealDirReduction Q Q' K₀ 1 = 1 / 192 := by
    rw [idealDirReduction_def, hdelta, hideal1]; norm_num
  refine ⟨by rw [hzeta0]; positivity, by rw [hzeta1]; positivity, hzeta0, hzeta1,
    by rw [hzeta0, hzeta1]; nlinarith [pow_pos hlam 4], hideal1, hideal0,
    by rw [hideal0, hideal1]; norm_num, hred0, hred1, fun j l hjle ↦ ?_⟩
  fin_cases j <;> fin_cases l <;> try exact le_rfl
  · change idealDirReduction Q Q' K₀ 0 ≤ idealDirReduction Q Q' K₀ 1; rw [hred0, hred1]; norm_num
  · change genzMalikIndicator f K₀ lam 1 ≤ genzMalikIndicator f K₀ lam 0 at hjle
    rw [hzeta1, hzeta0] at hjle; nlinarith [pow_pos hlam 4]

end DirectionalIndicators

/-! ### Positive-weight guarantees and negative-weight instability -/

section WeightSignAndChoice

/-- Composite box quadrature using unit rules with positive weights on a nonnegative integrand
always yields a nonnegative integral approximation `0 ≤ ∑ K ∈ T, boxEval rules (a K) (b K) f`. -/
theorem sum_boxEval_nonneg_of_isPositive {ι : Type*} {d : ℕ} {n : Fin d → ℕ}
    (T : Finset ι) (rules : ∀ i : Fin d, Quadrature.UnitRule (n i))
    (hrules : ∀ i, (rules i).IsPositive) (a b : ι → Fin d → ℝ)
    (hab : ∀ K ∈ T, ∀ i, a K i ≤ b K i) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∑ K ∈ T, Quadrature.boxEval rules (a K) (b K) f :=
  Finset.sum_nonneg fun K hK ↦ Quadrature.boxEval_nonneg
    (fun i j ↦ ((Quadrature.UnitRule.isPositive_iff _).mp (hrules i) j).le)
    (hab K hK) fun _ ↦ hf _

/-- Consequently, composite discrete loss built from positive-weight box quadrature rules on a
nonnegative integrand is automatically nonnegative. -/
theorem compositeQuadLoss_boxEval_nonneg_of_isPositive {ι : Type*} {d : ℕ} {n : Fin d → ℕ}
    (T : Finset ι) (rules : ∀ i : Fin d, Quadrature.UnitRule (n i))
    (hrules : ∀ i, (rules i).IsPositive) (a b : ι → Fin d → ℝ)
    (hab : ∀ K ∈ T, ∀ i, a K i ≤ b K i) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (p : ℝ) :
    0 ≤ compositeQuadLoss T (fun K ↦ Quadrature.boxEval rules (a K) (b K) f) p :=
  compositeQuadLoss_nonneg (sum_boxEval_nonneg_of_isPositive T rules hrules a b hab f hf) p

/-- For `k ≥ 1`, the `k`-point-per-coordinate tensor-product Gauss–Legendre rule
`Quadrature.tensorGaussLegendreEval d (k - 1)` is exact on `FiniteElement.coordPolySubmodule
(fun _ ↦ 2 * k - 1)`, has strictly positive 1D and tensor-product weights, and has unit `ℓ¹`
weight norm `1`. -/
theorem tensorGaussLegendre_exact_and_positive (d k : ℕ) (hk : 1 ≤ k) :
    (∀ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 2 * k - 1),
      Quadrature.tensorGaussLegendreEval d (k - 1) q =
        ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))), q x) ∧
    (Quadrature.gaussLegendreUnitRule (k - 1)).IsPositive ∧
    (∀ idx : Fin d → Fin ((k - 1) + 1),
      0 < ∏ i : Fin d, (Quadrature.gaussLegendreUnitRule (k - 1)).weights (idx i)) ∧
    Quadrature.tensorProdWeightNorm (fun _ : Fin d ↦ Quadrature.gaussLegendreUnitRule (k - 1)) =
      1 := by
  have hdeg : ∀ _ : Fin d, 2 * k - 1 ≤ 2 * (k - 1) + 1 := fun _ ↦ by omega
  have hpos1 : (Quadrature.gaussLegendreUnitRule (k - 1)).IsPositive :=
    Quadrature.isPositive_gaussLegendreUnitRule (k - 1)
  refine ⟨fun _ hq ↦ Quadrature.tensorGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule
    hdeg hq, hpos1, ?_, Quadrature.tensorProdWeightNorm_gaussLegendre d (k - 1)⟩
  intro idx
  exact Finset.prod_pos fun i _ ↦ (Quadrature.UnitRule.isPositive_iff _).mp hpos1 (idx i)

/-- **Negative-weight quadrature instability**: using the negative weight at index `6` of the
`9`-point closed Newton–Cotes rule (`Quadrature.closedNewtonCotesRule 8`), there exists a
continuous nonnegative function `f : ℝ → ℝ` (`∀ x, 0 ≤ f x`) whose quadrature integral is
strictly negative, and scaling `c • f` drives the discrete quadrature arbitrarily negative
(unbounded from below). -/
theorem exists_neg_quad_of_neg_weight_closedNewtonCotes :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (Quadrature.closedNewtonCotesRule 8).eval f < 0 ∧
      ∀ M : ℝ, ∃ c > 0, (Quadrature.closedNewtonCotesRule 8).eval (fun x ↦ c * f x) < -M := by
  let f : ℝ → ℝ := fun x ↦ max 0 (1 - 8 * |x - 3 / 4|)
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ le_max_left 0 _
  have hf_node : ∀ j : Fin 9,
      f ((Quadrature.closedNewtonCotesRule 8).nodes j) = if j = 6 then 1 else 0 := by
    intro j
    rw [Quadrature.closedNewtonCotesRule_nodes, Quadrature.equidistantUnitNodes_apply]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    by_cases hj : j = 6
    · subst hj
      norm_num [f]
    · simp only [hj, ↓reduceIte]
      have hne : (j : ℕ) ≠ 6 := fun h ↦ hj (Fin.ext h)
      have hgap : (1 : ℝ) / 8 ≤ |(j : ℝ) / 8 - 3 / 4| := by
        have hnat : ((j : ℕ) : ℤ) ≤ 5 ∨ (7 : ℤ) ≤ (j : ℕ) := by omega
        rcases hnat with hle | hge
        · have hjR : (j : ℝ) ≤ 5 := by exact_mod_cast hle
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hjR : (7 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
          rw [abs_of_nonneg (by linarith)]
          linarith
      exact max_eq_left (by linarith)
  have heval_eq : (Quadrature.closedNewtonCotesRule 8).eval f =
      (Quadrature.closedNewtonCotesRule 8).weights 6 := by
    rw [Quadrature.UnitRule.eval_apply]
    simp_rw [hf_node, smul_eq_mul]
    rw [Finset.sum_eq_single (6 : Fin 9)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact absurd (Finset.mem_univ (6 : Fin 9)) hnot
  have heval_neg : (Quadrature.closedNewtonCotesRule 8).eval f < 0 := by
    rw [heval_eq]
    exact Quadrature.closedNewtonCotesRule_eight_weight_six_neg
  refine ⟨f, hf_cont, hf_nn, heval_neg, fun M ↦ ?_⟩
  let v : ℝ := -(Quadrature.closedNewtonCotesRule 8).eval f
  have hv_pos : 0 < v := neg_pos.mpr heval_neg
  refine ⟨max 1 ((M + 1) / v), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hsmul : (Quadrature.closedNewtonCotesRule 8).eval (fun x ↦ max 1 ((M + 1) / v) * f x) =
      max 1 ((M + 1) / v) * (Quadrature.closedNewtonCotesRule 8).eval f := by
    simpa [smul_eq_mul] using
      (Quadrature.closedNewtonCotesRule 8).eval_smul (max 1 ((M + 1) / v)) f
  rw [hsmul, show (Quadrature.closedNewtonCotesRule 8).eval f = -v from (neg_neg _).symm]
  have hge : (M + 1) / v ≤ max 1 ((M + 1) / v) := le_max_right _ _
  have hmul : M + 1 ≤ max 1 ((M + 1) / v) * v := by
    calc M + 1 = (M + 1) / v * v := by field_simp [hv_pos.ne']
      _ ≤ max 1 ((M + 1) / v) * v := mul_le_mul_of_nonneg_right hge hv_pos.le
  linarith

end WeightSignAndChoice

end Papers.arxiv_2605_00308
