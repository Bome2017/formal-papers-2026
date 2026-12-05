module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, "FI-KAN:
   Fractal Interpolation Kolmogorov-Arnold Networks", arXiv:2603.28288 (v1),
   https://arxiv.org/abs/2603.28288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_28288.FIF

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.Interval

/-!
# Truncated FIF Basis Evaluation, Alpha-Fractal Decomposition, and FI-KAN Architecture

Formalization of Navascués's `\alpha`-fractal interpolation operator (together with the collapse
analysis of printed Equations (7)--(8)), the depth-`K` Read--Bajraktarević basis evaluation
algorithm, exponential truncation error bounds and logarithmic depth selection, Pure and Hybrid
FI-KAN edge activations, and the box-counting fractal dimension regularizer from
`arXiv:2603.28288v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_28288.alphaPerturb`, `alphaFractal`, `alphaPerturb_rb_eq`,
  `alphaPerturb_apply_grid`, `alphaFractal_rb_eq`, `alphaFractal_apply_grid`,
  `eq_zero_of_printed_alphaPerturb_eq`, `eq_base_of_printed_navascues_eq`, `alphaPerturb_eq_zero`,
  `alphaFractal_eq_base`, `alphaFractal_zero_eq`, `continuous_alphaFractal`: printed Equations
  (7)--(8) and formal proof that substituting `b(L_i(x))` for `f(L_i(x))` forces `h = 0` and
  `f_b^α = b` identically for all `α ∈ (-1, 1)^N`.
* `Papers.arxiv_2603_28288.navascuesRbOp`, `navascuesRbOp_apply_affineSubMap`,
  `contractingWith_navascuesRbOp`, `navascuesAlphaFractal`, `navascuesAlphaFractal_rb_eq`,
  `existsUnique_navascuesAlphaFractal`, `eq_navascuesAlphaFractal_of_rb_eq`,
  `navascuesAlphaFractal_apply_grid`, `navascuesAlphaPerturb`,
  `navascuesAlphaFractal_eq_add_perturb`, `navascuesAlphaPerturb_rb_eq`,
  `navascuesAlphaPerturb_apply_grid`, `navascuesAlphaFractal_zero_eq`,
  `navascuesAlphaFractal_eq_target_iff`, `exists_navascuesAlphaFractal_nontrivial`,
  `norm_navascuesAlphaPerturb_le`, `norm_navascuesAlphaFractal_sub_le`,
  `lipschitzOnWith_navascuesAlphaFractal`, `continuous_navascuesAlphaFractal`: Navascués's
  genuine `\alpha`-fractal operator `f^α(L_i(x)) = f(L_i(x)) + α_i (f^α(x) - b(x))`, grid
  interpolation, recovery at `α = 0`, non-triviality iff `α ≠ 0` and `f ≠ b`, and sharp
  `O((1 - δ)⁻²)` Lipschitz/continuous dependence on `α`.
* `Papers.arxiv_2603_28288.algFractalBasisStep`, `algFractalBasisState`, `algFractalBasis`,
  `hatBasisBoundaryMap`, `algFractalBasis_eq_iterate_rbOp`, `algFractalBasis_zero_depth`,
  `algFractalBasis_zero_d`, `sum_algFractalBasis_eq_one`: depth-`K` basis evaluation algorithm
  and its equivalence to `K`-fold iteration of the Read--Bajraktarević operator on hat bases.
* `Papers.arxiv_2603_28288.truncatedFif`, `abs_algFractalBasis_sub_fifBasis_le_tight`,
  `abs_algFractalBasis_sub_fifBasis_le`, `abs_truncatedFif_sub_fif_le`,
  `truncation_bound_le_of_log_le`: uniform geometric truncation error bounds and logarithmic
  recursion depth sufficiency.
* `Papers.arxiv_2603_28288.silu`, `kanEdge`, `pureFIKANEdge`, `hybridFIKANEdge`,
  `pureFIKANEdge_zero_d_eq_hat`, `pureFIKANEdge_interp_eq`, `hybridFIKANEdge_zero_eq_kanEdge`,
  `fractalEnergyRatio`, `fractalDimFormula`, `edgeFractalReg`, `totalFractalReg`, `totalLoss`:
  KAN, Pure FI-KAN, and Hybrid FI-KAN edge functions and fractal dimension regularization.

## Source correspondence

* Section `\label{sec:prelim:alpha}` (`\alpha`-fractal interpolation)
* Algorithm `\label{alg:fractal-bases}` and Proposition `\label{prop:truncation}`
* Definitions `\label{def:reg}` and edge activations in Section `\label{sec:architecture}`
* Theorem `\label{thm:truncation}` and Corollary `\label{cor:depth-choice}`

## Formalization Notes

* **Section 2.3 (`\label{sec:prelim:alpha}`, Eqs. `\label{eq:navascues}` and
  `\label{eq:navascues-perturbation}`)**: Printed Equation (7) writes
  `f_b^α(L_i(x)) = α_i f_b^α(x) + b(L_i(x)) - α_i b(x)` (substituting the base function
  `b(L_i(x))` in place of the target `f(L_i(x))` from Navascués, 2005), which reduces Equation (8)
  for `h = f_b^α - b` to the homogeneous equation `h(L_i(x)) = α_i h(x)`. For `|α_i| < 1`, the
  unique continuous solution is `h = 0`, forcing `f_b^α = b` independently of `α`
  (`eq_zero_of_printed_alphaPerturb_eq`, `eq_base_of_printed_navascues_eq`, `alphaPerturb_eq_zero`,
  `alphaFractal_eq_base`). Navascués's genuine `\alpha`-fractal operator for target `f` and
  endpoint-compatible base `b` (`b(a) = f(a)`, `b(b) = f(b)`) solves
  `f^α(L_i(x)) = f(L_i(x)) + α_i (f^α(x) - b(x))` with inhomogeneous residual equation
  `h(L_i(x)) = α_i (h(x) + f(x) - b(x))` for `h = f^α - f` (`navascuesAlphaFractal`,
  `navascuesAlphaPerturb_rb_eq`, `navascuesAlphaFractal_eq_target_iff`,
  `continuous_navascuesAlphaFractal`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28288

open scoped NNReal

section AlphaFractal

/-- Homogeneous self-affine perturbation `h` solving printed Equation (8) `h(L_i(x)) = α_i h(x)`
with zero grid ordinates. -/
def alphaPerturb {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) : C(Set.Icc a b, ℝ) :=
  fif hab hN (fun _ ↦ 0) α hα

/-- Printed `\alpha`-fractal expression `f_b^α = b + h` satisfying printed Equation (7). -/
def alphaFractal {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) : C(Set.Icc a b, ℝ) :=
  bFun + alphaPerturb hab hN α hα

/-- Homogeneous functional equation `h(L_i(x)) = α_i h(x)` for `alphaPerturb`. -/
theorem alphaPerturb_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (i : Fin N) (x : Set.Icc a b) :
    alphaPerturb hab hN α hα
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      α i * alphaPerturb hab hN α hα x := by
  unfold alphaPerturb
  have h := fif_rb_eq hab hN (fun _ ↦ 0) α hα i x
  simpa [fifShear_def, fifShift_def] using h

/-- Grid-node vanishing `h(x_k) = 0` for `alphaPerturb`. -/
theorem alphaPerturb_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (k : Fin (N + 1)) :
    alphaPerturb hab hN α hα
      ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ = 0 :=
  fif_apply_grid hab hN (fun _ ↦ 0) α hα k

/-- Printed Read--Bajraktarević equation `f_b^α(L_i(x)) = α_i f_b^α(x) + b(L_i(x)) - α_i b(x)`. -/
theorem alphaFractal_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1)
    (i : Fin N) (x : Set.Icc a b) :
    alphaFractal hab hN bFun α hα
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      α i * alphaFractal hab hN bFun α hα x +
        bFun ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ -
        α i * bFun x := by
  simp only [alphaFractal, ContinuousMap.add_apply, alphaPerturb_rb_eq hab hN α hα i x]
  ring

/-- Grid-node agreement `f_b^α(x_k) = b(x_k)` for `alphaFractal`. -/
theorem alphaFractal_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (k : Fin (N + 1)) :
    alphaFractal hab hN bFun α hα
      ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ =
      bFun ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ := by
  simp [alphaFractal, alphaPerturb_apply_grid]

/-- Every continuous solution `h : C(Set.Icc a b, ℝ)` to the homogeneous recursion
`h(L_i(x)) = α_i h(x)` with `|α_i| < 1` vanishes identically on `[a, b]`. -/
theorem eq_zero_of_printed_alphaPerturb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {α : Fin N → ℝ} (hα : ∀ i, |α i| < 1) {h : C(Set.Icc a b, ℝ)}
    (hh : ∀ (i : Fin N) (x : Set.Icc a b),
      h ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ = α i * h x) :
    h = 0 := by
  have hle : ‖h‖ ≤ (maxContraction α : ℝ) * ‖h‖ := by
    rw [h.norm_le (mul_nonneg (maxContraction α).coe_nonneg (norm_nonneg h))]
    intro z
    obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN z
    rw [Real.norm_eq_abs, hh i u, abs_mul]
    have hαi : |α i| ≤ (maxContraction α : ℝ) := by
      rw [maxContraction_def]
      exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ‖α j‖₊) (Finset.mem_univ i)
    exact mul_le_mul hαi (h.norm_coe_le_norm u) (abs_nonneg _) (maxContraction α).coe_nonneg
  have hlt : (maxContraction α : ℝ) < 1 := maxContraction_lt_one hN hα
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg h])

/-- Every continuous solution `g : C(Set.Icc a b, ℝ)` to printed Equation (7)
`g(L_i(x)) = α_i g(x) + bFun(L_i(x)) - α_i bFun(x)` with `|α_i| < 1` collapses to `g = bFun`
independently of `α`. -/
theorem eq_base_of_printed_navascues_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) {α : Fin N → ℝ} (hα : ∀ i, |α i| < 1)
    {g : C(Set.Icc a b, ℝ)}
    (hg : ∀ (i : Fin N) (x : Set.Icc a b),
      g ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
        α i * g x +
          bFun ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ -
          α i * bFun x) :
    g = bFun := by
  have hzero : g - bFun = 0 := eq_zero_of_printed_alphaPerturb_eq hab hN hα fun i x ↦ by
    simp only [ContinuousMap.sub_apply, hg i x]; ring
  exact sub_eq_zero.1 hzero

/-- The homogeneous perturbation `alphaPerturb` is identically zero for every `α ∈ (-1, 1)^N`. -/
theorem alphaPerturb_eq_zero {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) : alphaPerturb hab hN α hα = 0 :=
  eq_zero_of_printed_alphaPerturb_eq hab hN hα (alphaPerturb_rb_eq hab hN α hα)

/-- Under printed Equation (7), `alphaFractal` collapses identically to `bFun` for all `α`. -/
theorem alphaFractal_eq_base {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) :
    alphaFractal hab hN bFun α hα = bFun := by
  simp [alphaFractal, alphaPerturb_eq_zero]

/-- Recovery `f_b^0 = b` for `alphaFractal` at `α = 0`. -/
theorem alphaFractal_zero_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) (hα0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) :
    alphaFractal hab hN bFun 0 hα0 = bFun :=
  alphaFractal_eq_base hab hN bFun 0 hα0

/-- Continuity of `alphaFractal` in `α` (degenerate because `alphaFractal` equals `bFun`). -/
theorem continuous_alphaFractal {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (bFun : C(Set.Icc a b, ℝ)) :
    Continuous (fun α : ContractionVec N ↦ alphaFractal hab hN bFun α.1 α.2) := by
  have hconst : (fun α : ContractionVec N ↦ alphaFractal hab hN bFun α.1 α.2) = fun _ ↦ bFun := by
    ext α x; simp [alphaFractal_eq_base]
  rw [hconst]
  exact continuous_const

private def navascuesSubPullback {a b : ℝ} (hab : a < b) (N : ℕ) (j : Fin N)
    (x : Set.Icc a b) : Set.Icc a b :=
  Set.projIcc a b hab.le (affineSubMapInv a b N j x.1)

private theorem continuous_navascuesSubPullback {a b : ℝ} (hab : a < b) (N : ℕ) (j : Fin N) :
    Continuous (navascuesSubPullback hab N j) :=
  continuous_projIcc.comp (by
    have hfn : (fun x : Set.Icc a b ↦ affineSubMapInv a b N j x.1) =
        fun x ↦ a + (N : ℝ) * (x.1 - uniformGrid a b N j.castSucc) := by
      ext x; exact affineSubMapInv_def a b N j x.1
    rw [hfn]; fun_prop)

private theorem navascuesSubPullback_apply_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (i : Fin N) (x : Set.Icc a b) :
    navascuesSubPullback hab N i
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ = x := by
  simp [navascuesSubPullback, affineSubMapInv_affineSubMap hN, Set.projIcc_of_mem hab.le x.2]

private theorem navascuesSubPullback_apply_ne {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {i j : Fin N} (hij : j ≠ i) (x : Set.Icc a b) :
    navascuesSubPullback hab N j
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
        ⟨a, Set.left_mem_Icc.2 hab.le⟩ ∨
    navascuesSubPullback hab N j
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
        ⟨b, Set.right_mem_Icc.2 hab.le⟩ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsub := affineSubMap_mem_subIcc hN i x.2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · right
    have hj_succ : uniformGrid a b N j.succ ≤ uniformGrid a b N i.castSucc :=
      uniformGrid_mono hab.le hN (Fin.le_def.2 (by have : j.val < i.val := hlt; simp; omega))
    have hright : a + (N : ℝ) * (uniformGrid a b N j.succ - uniformGrid a b N j.castSucc) = b := by
      rw [← affineSubMap_right hN j]
      have hinv := affineSubMapInv_affineSubMap (a := a) (b := b) hN j b
      rwa [affineSubMapInv_def] at hinv
    have hge : b ≤ affineSubMapInv a b N j (affineSubMap a b N i x.1) := by
      rw [affineSubMapInv_def]
      nlinarith [hsub.1, hj_succ]
    exact Set.projIcc_of_right_le hab.le hge
  · left
    have hi_succ : uniformGrid a b N i.succ ≤ uniformGrid a b N j.castSucc :=
      uniformGrid_mono hab.le hN (Fin.le_def.2 (by have : i.val < j.val := hgt; simp; omega))
    have hle : affineSubMapInv a b N j (affineSubMap a b N i x.1) ≤ a := by
      rw [affineSubMapInv_def]
      nlinarith [hsub.2, hi_succ]
    exact Set.projIcc_of_le_left hab.le hle

private theorem navascuesSum_apply_affineSubMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ)
    (g : BoundaryFixedCMap hab
      (f ⟨a, Set.left_mem_Icc.2 hab.le⟩) (f ⟨b, Set.right_mem_Icc.2 hab.le⟩))
    (i : Fin N) (x : Set.Icc a b) :
    (∑ j : Fin N, α j *
        (g.1 (navascuesSubPullback hab N j
            ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩) -
          bFun (navascuesSubPullback hab N j
            ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩))) =
      α i * (g.1 x - bFun x) := by
  rw [Finset.sum_eq_single i]
  · rw [navascuesSubPullback_apply_eq hab hN i x]
  · intro j _ hij
    rcases navascuesSubPullback_apply_ne hab hN hij x with hA | hB
    · rw [hA, g.2.1, hb_left, sub_self, mul_zero]
    · rw [hB, g.2.2, hb_right, sub_self, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Navascués's Read--Bajraktarević operator `(T_α g)(L_i(x)) = f(L_i(x)) + α_i (g(x) - bFun(x))`
on continuous functions matching `f` at the interval endpoints `a` and `b`. -/
def navascuesRbOp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ)
    (g : BoundaryFixedCMap hab
      (f ⟨a, Set.left_mem_Icc.2 hab.le⟩) (f ⟨b, Set.right_mem_Icc.2 hab.le⟩)) :
    BoundaryFixedCMap hab
      (f ⟨a, Set.left_mem_Icc.2 hab.le⟩) (f ⟨b, Set.right_mem_Icc.2 hab.le⟩) :=
  ⟨⟨fun x ↦ f x + ∑ j : Fin N,
        α j * (g.1 (navascuesSubPullback hab N j x) - bFun (navascuesSubPullback hab N j x)),
      by
        have hpull : ∀ j : Fin N, Continuous (navascuesSubPullback hab N j) :=
          continuous_navascuesSubPullback hab N
        fun_prop⟩,
    by
      let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
      have ha : ptA = ⟨affineSubMap a b N ⟨0, hN⟩ ptA.1,
          affineSubMap_mem_Icc hab.le hN ⟨0, hN⟩ ptA.2⟩ := by ext; simp [ptA]
      change f ptA + ∑ j : Fin N,
        α j * (g.1 (navascuesSubPullback hab N j ptA) -
          bFun (navascuesSubPullback hab N j ptA)) = f ptA
      conv_lhs => rw [ha]
      rw [navascuesSum_apply_affineSubMap hab hN f bFun hb_left hb_right α g ⟨0, hN⟩ ptA,
        ← ha, g.2.1, hb_left, sub_self, mul_zero, add_zero],
    by
      let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hlast_idx : iLast.succ = Fin.last N := by ext; simp [iLast]; omega
      have hb : ptB = ⟨affineSubMap a b N iLast ptB.1,
          affineSubMap_mem_Icc hab.le hN iLast ptB.2⟩ := by
        ext; simp [ptB, hN, hlast_idx]
      change f ptB + ∑ j : Fin N,
        α j * (g.1 (navascuesSubPullback hab N j ptB) -
          bFun (navascuesSubPullback hab N j ptB)) = f ptB
      conv_lhs => rw [hb]
      rw [navascuesSum_apply_affineSubMap hab hN f bFun hb_left hb_right α g iLast ptB,
        ← hb, g.2.2, hb_right, sub_self, mul_zero, add_zero]⟩

/-- Subinterval action `(T_α g)(L_i(x)) = f(L_i(x)) + α_i (g(x) - bFun(x))` of `navascuesRbOp`. -/
theorem navascuesRbOp_apply_affineSubMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ)
    (g : BoundaryFixedCMap hab
      (f ⟨a, Set.left_mem_Icc.2 hab.le⟩) (f ⟨b, Set.right_mem_Icc.2 hab.le⟩))
    (i : Fin N) (x : Set.Icc a b) :
    (navascuesRbOp hab hN f bFun hb_left hb_right α g).1
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ +
        α i * (g.1 x - bFun x) := by
  dsimp only [navascuesRbOp, ContinuousMap.coe_mk]
  rw [navascuesSum_apply_affineSubMap hab hN f bFun hb_left hb_right α g i x]

/-- `navascuesRbOp` is a strict contraction with factor `maxContraction α < 1` whenever
`|α_i| < 1` for all `i`. -/
theorem contractingWith_navascuesRbOp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    {α : Fin N → ℝ} (hα : ∀ i, |α i| < 1) :
    ContractingWith (maxContraction α) (navascuesRbOp hab hN f bFun hb_left hb_right α) := by
  refine ⟨maxContraction_lt_one hN hα, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ContinuousMap.norm_le _ (mul_nonneg (maxContraction α).coe_nonneg (norm_nonneg _))]
  intro z
  obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN z
  rw [ContinuousMap.sub_apply, navascuesRbOp_apply_affineSubMap, navascuesRbOp_apply_affineSubMap]
  have hsub : (f ⟨affineSubMap a b N i u.1, affineSubMap_mem_Icc hab.le hN i u.2⟩ +
        α i * (g₁.1 u - bFun u)) -
      (f ⟨affineSubMap a b N i u.1, affineSubMap_mem_Icc hab.le hN i u.2⟩ +
        α i * (g₂.1 u - bFun u)) =
      α i * (g₁.1 - g₂.1) u := by simp only [ContinuousMap.sub_apply]; ring
  rw [Real.norm_eq_abs, hsub, abs_mul]
  have hαi : |α i| ≤ (maxContraction α : ℝ) := by
    rw [maxContraction_def]
    exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ‖α j‖₊) (Finset.mem_univ i)
  exact mul_le_mul hαi ((g₁.1 - g₂.1).norm_coe_le_norm u)
    (abs_nonneg _) (maxContraction α).coe_nonneg

/-- Navascués's genuine `\alpha`-fractal function `f^α` associated to target `f` and
endpoint-compatible base function `bFun`, defined as the unique fixed point of `navascuesRbOp`. -/
def navascuesAlphaFractal {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) : C(Set.Icc a b, ℝ) :=
  ((contractingWith_navascuesRbOp hab hN f bFun hb_left hb_right hα).fixedPoint
    (navascuesRbOp hab hN f bFun hb_left hb_right α)).1

/-- Navascués's Read--Bajraktarević functional equation
`f^α(L_i(x)) = f(L_i(x)) + α_i (f^α(x) - bFun(x))`. -/
theorem navascuesAlphaFractal_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (i : Fin N) (x : Set.Icc a b) :
    navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ +
        α i * (navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα x - bFun x) := by
  let hc := contractingWith_navascuesRbOp hab hN f bFun hb_left hb_right hα
  have h := navascuesRbOp_apply_affineSubMap hab hN f bFun hb_left hb_right α
    (hc.fixedPoint (navascuesRbOp hab hN f bFun hb_left hb_right α)) i x
  have hfp : navascuesRbOp hab hN f bFun hb_left hb_right α
      (hc.fixedPoint (navascuesRbOp hab hN f bFun hb_left hb_right α)) =
      hc.fixedPoint (navascuesRbOp hab hN f bFun hb_left hb_right α) := hc.fixedPoint_isFixedPt
  rwa [hfp] at h

/-- Existence and uniqueness of the continuous solution to Navascués's `\alpha`-fractal equation
`g(L_i(x)) = f(L_i(x)) + α_i (g(x) - bFun(x))` on `[a, b]`. -/
theorem existsUnique_navascuesAlphaFractal {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) :
    ∃! g : C(Set.Icc a b, ℝ),
      ∀ (i : Fin N) (x : Set.Icc a b),
        g ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
          f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ +
            α i * (g x - bFun x) := by
  refine ⟨navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα,
    navascuesAlphaFractal_rb_eq hab hN f bFun hb_left hb_right α hα, fun g hg ↦ ?_⟩
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  have hgA : g ptA = f ptA := by
    have h0 := hg ⟨0, hN⟩ ptA
    have ha : (⟨affineSubMap a b N ⟨0, hN⟩ ptA.1,
        affineSubMap_mem_Icc hab.le hN ⟨0, hN⟩ ptA.2⟩ : Set.Icc a b) = ptA := by ext; simp [ptA]
    rw [ha, hb_left] at h0
    have hne : 1 - α ⟨0, hN⟩ ≠ 0 := sub_ne_zero.2 (ne_of_gt (abs_lt.1 (hα ⟨0, hN⟩)).2)
    exact sub_eq_zero.1 ((mul_eq_zero.1
      (show (1 - α ⟨0, hN⟩) * (g ptA - f ptA) = 0 by linarith)).resolve_left hne)
  have hgB : g ptB = f ptB := by
    let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hlast_idx : iLast.succ = Fin.last N := by ext; simp [iLast]; omega
    have hN' := hg iLast ptB
    have hb : (⟨affineSubMap a b N iLast ptB.1,
        affineSubMap_mem_Icc hab.le hN iLast ptB.2⟩ : Set.Icc a b) = ptB := by
      ext; simp [ptB, hN, hlast_idx]
    rw [hb, hb_right] at hN'
    have hne : 1 - α iLast ≠ 0 := sub_ne_zero.2 (ne_of_gt (abs_lt.1 (hα iLast)).2)
    exact sub_eq_zero.1 ((mul_eq_zero.1
      (show (1 - α iLast) * (g ptB - f ptB) = 0 by linarith)).resolve_left hne)
  let gBdry : BoundaryFixedCMap hab (f ptA) (f ptB) := ⟨g, hgA, hgB⟩
  let hc := contractingWith_navascuesRbOp hab hN f bFun hb_left hb_right hα
  let op := navascuesRbOp hab hN f bFun hb_left hb_right α
  have hfix : Function.IsFixedPt op gBdry := by
    apply Subtype.ext; ext z
    obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN z
    rw [navascuesRbOp_apply_affineSubMap, hg]
  exact congrArg Subtype.val (hc.fixedPoint_unique hfix)

/-- Uniqueness helper: any continuous function satisfying Navascués's RB equation equals
`navascuesAlphaFractal`. -/
theorem eq_navascuesAlphaFractal_of_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) {g : C(Set.Icc a b, ℝ)}
    (hg : ∀ (i : Fin N) (x : Set.Icc a b),
      g ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
        f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ +
          α i * (g x - bFun x)) :
    g = navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα :=
  (existsUnique_navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα).unique hg
    (navascuesAlphaFractal_rb_eq hab hN f bFun hb_left hb_right α hα)

/-- Grid-node interpolation `f^α(x_k) = f(x_k)` for all `k : Fin (N + 1)`. -/
theorem navascuesAlphaFractal_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (k : Fin (N + 1)) :
    navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα
      ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ =
      f ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ := by
  let hc := contractingWith_navascuesRbOp hab hN f bFun hb_left hb_right hα
  let fp := hc.fixedPoint (navascuesRbOp hab hN f bFun hb_left hb_right α)
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · have h0 : (⟨uniformGrid a b N 0, uniformGrid_mem_Icc hab.le hN 0⟩ : Set.Icc a b) =
        ⟨a, Set.left_mem_Icc.2 hab.le⟩ := by ext; simp
    rw [h0]
    exact fp.2.1
  · let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
    have hi : (⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩ : Set.Icc a b) =
        ⟨affineSubMap a b N i ptB.1, affineSubMap_mem_Icc hab.le hN i ptB.2⟩ := by
      ext; simp [ptB, hN]
    rw [hi, navascuesAlphaFractal_rb_eq]
    have hfpB : navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα ptB = f ptB := fp.2.2
    rw [hfpB, hb_right, sub_self, mul_zero, add_zero]

/-- Navascués's `\alpha`-fractal perturbation `h = f^α - f`. -/
def navascuesAlphaPerturb {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) : C(Set.Icc a b, ℝ) :=
  navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα - f

/-- Additive decomposition `f^α = f + navascuesAlphaPerturb`. -/
theorem navascuesAlphaFractal_eq_add_perturb {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) :
    navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα =
      f + navascuesAlphaPerturb hab hN f bFun hb_left hb_right α hα := by
  ext x; simp [navascuesAlphaPerturb]

/-- Inhomogeneous self-affine functional equation
`h(L_i(x)) = α_i (h(x) + f(x) - bFun(x))` driven by the smooth-approximation residual `f - bFun`. -/
theorem navascuesAlphaPerturb_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (i : Fin N) (x : Set.Icc a b) :
    navascuesAlphaPerturb hab hN f bFun hb_left hb_right α hα
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      α i * (navascuesAlphaPerturb hab hN f bFun hb_left hb_right α hα x + f x - bFun x) := by
  simp only [navascuesAlphaPerturb, ContinuousMap.sub_apply, navascuesAlphaFractal_rb_eq]
  ring

/-- Grid-node vanishing `h(x_k) = 0` for `navascuesAlphaPerturb`. -/
theorem navascuesAlphaPerturb_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) (k : Fin (N + 1)) :
    navascuesAlphaPerturb hab hN f bFun hb_left hb_right α hα
      ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ = 0 := by
  simp [navascuesAlphaPerturb, navascuesAlphaFractal_apply_grid]

/-- Exact recovery `f^0 = f` when all fractal scaling parameters vanish. -/
theorem navascuesAlphaFractal_zero_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (hα0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) :
    navascuesAlphaFractal hab hN f bFun hb_left hb_right 0 hα0 = f := by
  symm
  refine eq_navascuesAlphaFractal_of_rb_eq hab hN f bFun hb_left hb_right 0 hα0 fun i x ↦ ?_
  simp

/-- Exact non-triviality characterization: `f^α = f` if and only if either `α = 0` or `f = bFun`. -/
theorem navascuesAlphaFractal_eq_target_iff {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    (α : Fin N → ℝ) (hα : ∀ i, |α i| < 1) :
    navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα = f ↔
      (∀ i, α i = 0) ∨ f = bFun := by
  constructor
  · intro heq
    by_cases hα_zero : ∀ i, α i = 0
    · exact Or.inl hα_zero
    · push Not at hα_zero
      rcases hα_zero with ⟨i₀, hi₀⟩
      refine Or.inr ?_
      ext x
      have hrb := navascuesAlphaFractal_rb_eq hab hN f bFun hb_left hb_right α hα i₀ x
      rw [heq] at hrb
      have hmul : α i₀ * (f x - bFun x) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hi₀)
  · rintro (hα_zero | rfl)
    · symm
      refine eq_navascuesAlphaFractal_of_rb_eq hab hN f bFun hb_left hb_right α hα fun i x ↦ ?_
      simp [hα_zero i]
    · symm
      refine eq_navascuesAlphaFractal_of_rb_eq hab hN f f hb_left hb_right α hα fun i x ↦ ?_
      simp

/-- Concrete non-degenerate witness on `[0, 1]` with `N = 2` for which `f ≠ bFun` and
`navascuesAlphaFractal` differs from both `f` and `bFun`. -/
theorem exists_navascuesAlphaFractal_nontrivial :
    ∃ (f bFun : C(Set.Icc (0 : ℝ) 1, ℝ))
      (hb_left : bFun ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ = f ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)
      (hb_right : bFun ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ =
        f ⟨1, Set.right_mem_Icc.2 zero_le_one⟩)
      (α : Fin 2 → ℝ) (hα : ∀ i, |α i| < 1),
      f ≠ bFun ∧
      navascuesAlphaFractal zero_lt_one Nat.zero_lt_two f bFun hb_left hb_right α hα ≠ f ∧
      navascuesAlphaFractal zero_lt_one Nat.zero_lt_two f bFun hb_left hb_right α hα ≠ bFun := by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := hatBasis zero_lt_one Nat.zero_lt_two 1
  let bFun : C(Set.Icc (0 : ℝ) 1, ℝ) := 0
  have hb_left : bFun ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ =
      f ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ := by
    simp [f, bFun, hatBasis_apply, uniformGrid_def]
  have hb_right : bFun ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ =
      f ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ := by
    simp only [f, bFun, ContinuousMap.zero_apply, hatBasis_apply, uniformGrid_def]
    norm_num
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα : ∀ i, |α i| < 1 := fun _ ↦ by dsimp [α]; norm_num
  have hf_mid : f ⟨1 / 2, by norm_num⟩ = 1 := by
    simp [f, hatBasis_apply, uniformGrid_def]
  have hf_ne_b : f ≠ bFun := by
    intro hEq
    have hval := congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨1 / 2, by norm_num⟩) hEq
    rw [hf_mid] at hval
    norm_num [bFun] at hval
  refine ⟨f, bFun, hb_left, hb_right, α, hα, hf_ne_b, ?_, ?_⟩
  · rw [ne_eq, navascuesAlphaFractal_eq_target_iff]
    rintro (hα0 | hfb)
    · have h0 := hα0 0; dsimp [α] at h0; norm_num at h0
    · exact hf_ne_b hfb
  · intro hEq
    have hgrid := navascuesAlphaFractal_apply_grid zero_lt_one Nat.zero_lt_two f bFun
      hb_left hb_right α hα 1
    rw [hEq] at hgrid
    have hmid : (⟨uniformGrid 0 1 2 1,
        uniformGrid_mem_Icc zero_le_one Nat.zero_lt_two 1⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨1 / 2, by norm_num⟩ := by ext; simp [uniformGrid_def]
    rw [hmid, hf_mid] at hgrid
    norm_num [bFun] at hgrid

/-- Residual norm bound `‖f^α - f‖ ≤ (δ / (1 - δ)) ‖f - bFun‖` for `α ∈ [-δ, δ]^N`. -/
theorem norm_navascuesAlphaPerturb_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : Fin N → ℝ} (hα_le : ∀ i, |α i| ≤ δ) (hα : ∀ i, |α i| < 1) :
    ‖navascuesAlphaPerturb hab hN f bFun hb_left hb_right α hα‖ ≤
      (δ / (1 - δ)) * ‖f - bFun‖ := by
  let h := navascuesAlphaPerturb hab hN f bFun hb_left hb_right α hα
  have hstep : ‖h‖ ≤ δ * (‖h‖ + ‖f - bFun‖) := by
    rw [h.norm_le (mul_nonneg hδ0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    intro z
    obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN z
    rw [Real.norm_eq_abs]
    dsimp only [h]
    rw [navascuesAlphaPerturb_rb_eq, abs_mul]
    have hdecomp : h u + f u - bFun u = h u + (f - bFun) u := by
      simp only [ContinuousMap.sub_apply]
      ring
    have hub : |h u + f u - bFun u| ≤ ‖h‖ + ‖f - bFun‖ := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans
        (add_le_add (h.norm_coe_le_norm u) ((f - bFun).norm_coe_le_norm u))
    exact mul_le_mul (hα_le i) hub (abs_nonneg _) hδ0
  calc ‖h‖ ≤ (δ * ‖f - bFun‖) / (1 - δ) := by rw [le_div_iff₀ (sub_pos.2 hδ1)]; linarith
    _ = (δ / (1 - δ)) * ‖f - bFun‖ := by ring

/-- Quantitative Lipschitz estimate `‖f^α - f^{α'}‖ ≤ (‖f - bFun‖ / (1 - δ)^2) ‖α - α'‖` on
`[-δ, δ]^N`. -/
theorem norm_navascuesAlphaFractal_sub_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α α' : Fin N → ℝ} (hα_le : ∀ i, |α i| ≤ δ) (hα'_le : ∀ i, |α' i| ≤ δ)
    (hα : ∀ i, |α i| < 1) (hα' : ∀ i, |α' i| < 1) :
    ‖navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα -
        navascuesAlphaFractal hab hN f bFun hb_left hb_right α' hα'‖ ≤
      (‖f - bFun‖ / (1 - δ) ^ 2) * ‖α - α'‖ := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  let fα := navascuesAlphaFractal hab hN f bFun hb_left hb_right α hα
  let fα' := navascuesAlphaFractal hab hN f bFun hb_left hb_right α' hα'
  let diff : C(Set.Icc a b, ℝ) := fα - fα'
  have hpert' := norm_navascuesAlphaPerturb_le hab hN f bFun hb_left hb_right hδ0 hδ1 hα'_le hα'
  have hres' : ‖fα' - bFun‖ ≤ ‖f - bFun‖ / (1 - δ) := by
    have hsplit : fα' - bFun =
        navascuesAlphaPerturb hab hN f bFun hb_left hb_right α' hα' + (f - bFun) := by
      ext x
      simp only [fα', navascuesAlphaPerturb, ContinuousMap.sub_apply, ContinuousMap.add_apply]
      ring
    have htri : ‖fα' - bFun‖ ≤
        ‖navascuesAlphaPerturb hab hN f bFun hb_left hb_right α' hα'‖ + ‖f - bFun‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hsum : (δ / (1 - δ)) * ‖f - bFun‖ + ‖f - bFun‖ = ‖f - bFun‖ / (1 - δ) := by
      field_simp [h1δ.ne']; ring
    linarith
  have hstep : ‖diff‖ ≤ δ * ‖diff‖ + (‖f - bFun‖ / (1 - δ)) * ‖α - α'‖ := by
    rw [diff.norm_le (add_nonneg (mul_nonneg hδ0 (norm_nonneg _))
      (mul_nonneg (div_nonneg (norm_nonneg _) h1δ.le) (norm_nonneg _)))]
    intro z
    obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN z
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
    have hrb1 := navascuesAlphaFractal_rb_eq hab hN f bFun hb_left hb_right α hα i u
    have hrb2 := navascuesAlphaFractal_rb_eq hab hN f bFun hb_left hb_right α' hα' i u
    have hsub : fα ⟨affineSubMap a b N i u.1, affineSubMap_mem_Icc hab.le hN i u.2⟩ -
        fα' ⟨affineSubMap a b N i u.1, affineSubMap_mem_Icc hab.le hN i u.2⟩ =
        α i * diff u + (α i - α' i) * (fα' - bFun) u := by
      change navascuesAlphaFractal _ _ _ _ _ _ α _ _ - navascuesAlphaFractal _ _ _ _ _ _ α' _ _ = _
      rw [hrb1, hrb2]
      simp only [diff, fα, fα', ContinuousMap.sub_apply]
      ring
    rw [hsub]
    have h1 : |α i * diff u| ≤ δ * ‖diff‖ := by
      rw [abs_mul]; exact mul_le_mul (hα_le i) (diff.norm_coe_le_norm u) (abs_nonneg _) hδ0
    have hαi : |α i - α' i| ≤ ‖α - α'‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (α - α') i
    have h2 : |(α i - α' i) * (fα' - bFun) u| ≤ (‖f - bFun‖ / (1 - δ)) * ‖α - α'‖ := by
      rw [abs_mul, mul_comm (‖f - bFun‖ / (1 - δ))]
      exact mul_le_mul hαi (((fα' - bFun).norm_coe_le_norm u).trans hres')
        (abs_nonneg _) (norm_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hdiv : ((‖f - bFun‖ / (1 - δ)) * ‖α - α'‖) / (1 - δ) =
      (‖f - bFun‖ / (1 - δ) ^ 2) * ‖α - α'‖ := by
    field_simp [h1δ.ne']
  rw [← hdiv, le_div_iff₀ h1δ]
  linarith

/-- Uniform `LipschitzOnWith` bound for `α ↦ navascuesAlphaFractal` on `[-δ, δ]^N`. -/
theorem lipschitzOnWith_navascuesAlphaFractal {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    LipschitzOnWith ⟨‖f - bFun‖ / (1 - δ) ^ 2, by have : 0 < 1 - δ := sub_pos.2 hδ1; positivity⟩
      (fun α : ContractionVec N ↦ navascuesAlphaFractal hab hN f bFun hb_left hb_right α.1 α.2)
      {α : ContractionVec N | ∀ i, |α.1 i| ≤ δ} := by
  refine LipschitzOnWith.of_dist_le_mul fun α hα_le α' hα'_le ↦ ?_
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact norm_navascuesAlphaFractal_sub_le hab hN f bFun hb_left hb_right hδ0 hδ1
    hα_le hα'_le α.2 α'.2

/-- Genuine continuous dependence of Navascués's `\alpha`-fractal function `f^α` on
`α ∈ (-1, 1)^N` in `C([a, b])`. -/
theorem continuous_navascuesAlphaFractal {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (f bFun : C(Set.Icc a b, ℝ))
    (hb_left : bFun ⟨a, Set.left_mem_Icc.2 hab.le⟩ = f ⟨a, Set.left_mem_Icc.2 hab.le⟩)
    (hb_right : bFun ⟨b, Set.right_mem_Icc.2 hab.le⟩ = f ⟨b, Set.right_mem_Icc.2 hab.le⟩) :
    Continuous (fun α : ContractionVec N ↦
      navascuesAlphaFractal hab hN f bFun hb_left hb_right α.1 α.2) := by
  rw [continuous_iff_continuousAt]
  intro α₀
  have hlt1 : ‖α₀.1‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i ↦ by
    simpa [Real.norm_eq_abs] using α₀.2 i
  let δ : ℝ := (1 + ‖α₀.1‖) / 2
  have hδ0 : 0 ≤ δ := by have := norm_nonneg α₀.1; dsimp [δ]; linarith
  have hδ_gt : ‖α₀.1‖ < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hnhds : {α : ContractionVec N | ∀ i, |α.1 i| ≤ δ} ∈ nhds α₀ := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds α₀ (sub_pos.2 hδ_gt)) fun α hα i ↦ ?_
    have hi0 : |α₀.1 i| ≤ ‖α₀.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm α₀.1 i
    have hid : |α.1 i - α₀.1 i| < δ - ‖α₀.1‖ := by
      have : ‖α.1 - α₀.1‖ < δ - ‖α₀.1‖ := hα
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (α.1 - α₀.1) i) this
    calc |α.1 i| = |(α.1 i - α₀.1 i) + α₀.1 i| := by ring_nf
      _ ≤ |α.1 i - α₀.1 i| + |α₀.1 i| := abs_add_le _ _
      _ ≤ (δ - ‖α₀.1‖) + ‖α₀.1‖ := add_le_add hid.le hi0
      _ = δ := sub_add_cancel _ _
  exact (lipschitzOnWith_navascuesAlphaFractal hab hN f bFun hb_left hb_right
    hδ0 hδ1).continuousOn.continuousAt hnhds

end AlphaFractal

section AlgorithmAndTruncation

private def algClampIdx (N : ℕ) (hN : 0 < N) (u : ℝ) : Fin N :=
  ⟨min ⌊u * N⌋₊ (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩

private def algLocalCoord (N : ℕ) (hN : 0 < N) (u : ℝ) : ℝ :=
  u * N - ((algClampIdx N hN u).val : ℝ)

private theorem algLocalCoord_mem_Icc {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    algLocalCoord N hN u ∈ Set.Icc (0 : ℝ) 1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · have hfloor : ⌊(1 : ℝ) * N⌋₊ = N := by
      rw [one_mul]
      exact Nat.floor_natCast N
    have hidx : (algClampIdx N hN 1).val = N - 1 := by
      dsimp only [algClampIdx]
      rw [hfloor, Nat.min_eq_right (Nat.sub_le N 1)]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using Nat.cast_sub (Nat.succ_le_of_lt hN)
    simp only [algLocalCoord, hidx, hcast, one_mul, Set.mem_Icc]
    constructor <;> linarith
  · have huN0 : 0 ≤ u * N := mul_nonneg hu.1 hN0.le
    have huN_lt : u * N < N := by nlinarith
    have hfl_lt : ⌊u * N⌋₊ < N := (Nat.floor_lt huN0).2 (by exact_mod_cast huN_lt)
    have hidx : (algClampIdx N hN u).val = ⌊u * N⌋₊ := by
      dsimp only [algClampIdx]
      exact Nat.min_eq_left (Nat.le_sub_one_of_lt hfl_lt)
    simp only [algLocalCoord, hidx, Set.mem_Icc]
    exact ⟨sub_nonneg.2 (Nat.floor_le huN0),
      by linarith [Nat.lt_floor_add_one (u * (N : ℝ))]⟩

private def unitCoord {a b : ℝ} (x : Set.Icc a b) : ℝ :=
  (x.1 - a) / (b - a)

private theorem unitCoord_mem_Icc {a b : ℝ} (hab : a < b) (x : Set.Icc a b) :
    unitCoord x ∈ Set.Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  exact ⟨div_nonneg (sub_nonneg.2 x.2.1) hba.le, (div_le_one hba).2 (by linarith [x.2.2])⟩

private def algSubPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (x : Set.Icc a b) :
    Set.Icc a b :=
  let t := algLocalCoord N hN (unitCoord x)
  have ht := algLocalCoord_mem_Icc hN (unitCoord_mem_Icc hab x)
  have hba : 0 < b - a := sub_pos.2 hab
  ⟨a + t * (b - a), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩

private theorem unitCoord_algSubPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (x : Set.Icc a b) : unitCoord (algSubPt hab hN x) = algLocalCoord N hN (unitCoord x) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  simp [unitCoord, algSubPt, hba]

private theorem affineSubMap_algSubPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (x : Set.Icc a b) :
    affineSubMap a b N (algClampIdx N hN (unitCoord x)) (algSubPt hab hN x).1 = x.1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  simp only [affineSubMap_def, uniformGrid_def, Fin.val_castSucc, algSubPt, algLocalCoord,
    unitCoord]
  field_simp [hN_ne, hba]
  ring

private def bdryLinearFun {a b : ℝ} (hab : a < b) (N : ℕ)
    (j : Fin (N + 1)) : C(Set.Icc a b, ℝ) :=
  (linearBoundaryMap hab (kroneckerOrd N j 0) (kroneckerOrd N j (Fin.last N))).1

private theorem bdryLinearFun_mem_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) : bdryLinearFun hab N j x ∈ Set.Icc 0 1 := by
  have hu := unitCoord_mem_Icc hab x
  simp only [bdryLinearFun, linearBoundaryMap_apply, kroneckerOrd_def, mul_div_assoc]
  change (if (0 : Fin (N + 1)) = j then 1 else 0) +
    ((if Fin.last N = j then 1 else 0) - (if (0 : Fin (N + 1)) = j then 1 else 0)) *
      unitCoord x ∈ Set.Icc 0 1
  split_ifs with h0 hN'
  · subst h0
    have hN0 : N = 0 := by simpa [Fin.ext_iff] using congrArg Fin.val hN'
    exact False.elim (Nat.ne_of_gt hN hN0)
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · simp

private theorem bdryLinearFun_algSubPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) :
    bdryLinearFun hab N j (algSubPt hab hN x) =
      (if j = 0 then 1 - algLocalCoord N hN (unitCoord x) else 0) +
      (if j = Fin.last N then algLocalCoord N hN (unitCoord x) else 0) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have : (0 : ℕ) = N := congrArg Fin.val h
    omega
  simp only [bdryLinearFun, linearBoundaryMap_apply, algSubPt, kroneckerOrd_def]
  have hdiv : (a + algLocalCoord N hN (unitCoord x) * (b - a) - a) / (b - a) =
      algLocalCoord N hN (unitCoord x) := by
    field_simp [hba]
    ring
  rw [mul_div_assoc, hdiv]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [h0N, h0N.symm, ↓reduceIte]
    ring
  · by_cases hjN : j = Fin.last N
    · subst hjN
      simp only [h0N, h0N.symm, ↓reduceIte]
      ring
    · have h0j : (0 : Fin (N + 1)) ≠ j := Ne.symm hj0
      have hNj : Fin.last N ≠ j := Ne.symm hjN
      simp [hj0, hjN, h0j, hNj]

private theorem hatBasis_mem_Icc' {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) : hatBasis hab hN j x ∈ Set.Icc 0 1 := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  rw [hatBasis_apply]
  exact ⟨le_max_left _ _, max_le zero_le_one
    (by linarith [div_nonneg (abs_nonneg (x.1 - uniformGrid a b N j)) hh.le])⟩

private theorem hatBasis_eq_algCoeff {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) :
    let i := algClampIdx N hN (unitCoord x)
    let t := algLocalCoord N hN (unitCoord x)
    hatBasis hab hN j x =
      (if j = i.castSucc then 1 - t else 0) + (if j = i.succ then t else 0) := by
  dsimp only
  set i := algClampIdx N hN (unitCoord x)
  set t := algLocalCoord N hN (unitCoord x)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := algLocalCoord_mem_Icc hN (unitCoord_mem_Icc hab x)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hx_eq : x.1 = uniformGrid a b N i.castSucc + t * ((b - a) / N) := by
    have h1 := affineSubMap_algSubPt hab hN x
    rw [affineSubMap_def] at h1
    dsimp only [algSubPt] at h1
    rw [← h1]
    field_simp [hN_ne]
    ring
  have hcs_ne : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
  rw [hatBasis_apply]
  by_cases hj1 : j = i.castSucc
  · subst hj1
    simp only [↓reduceIte, hcs_ne, add_zero, hx_eq, add_sub_cancel_left]
    rw [abs_of_nonneg (mul_nonneg ht0 hh.le), mul_div_cancel_right₀ _ hh.ne',
      max_eq_right (by linarith)]
  · by_cases hj2 : j = i.succ
    · subst hj2
      simp only [hj1, ↓reduceIte, zero_add]
      have hsub_grid : uniformGrid a b N i.succ - uniformGrid a b N i.castSucc = (b - a) / N := by
        simp only [uniformGrid_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        field_simp [hN_ne]
        ring
      have hdiff : x.1 - uniformGrid a b N i.succ = -((1 - t) * ((b - a) / N)) := by
        linarith
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.2 ht1) hh.le),
        mul_div_cancel_right₀ _ hh.ne', max_eq_right (by linarith)]
      ring
    · simp only [hj1, hj2, ↓reduceIte, add_zero]
      have hge1 : 1 ≤ |x.1 - uniformGrid a b N j| / ((b - a) / N) := by
        rw [one_le_div hh]
        have hx_sub := affineSubMap_mem_subIcc hN i (algSubPt hab hN x).2
        rw [affineSubMap_algSubPt hab hN x] at hx_sub
        rcases lt_or_gt_of_ne hj1 with hlt | hgt
        · have hj1' : (j.val : ℝ) + 1 ≤ i.val := by
            have : j.val < i.val := hlt
            exact_mod_cast this
          have hstep : (b - a) / N ≤ uniformGrid a b N i.castSucc - uniformGrid a b N j := by
            simp only [uniformGrid_def, Fin.val_castSucc]
            rw [mul_div_assoc, mul_div_assoc]
            nlinarith
          rw [abs_of_nonneg (by linarith [hx_sub.1])]
          linarith [hx_sub.1]
        · have hj2' : (i.val : ℝ) + 1 + 1 ≤ j.val := by
            have h1 : i.val < j.val := hgt
            have h2 : j.val ≠ i.val + 1 := fun e ↦ hj2 (Fin.ext e)
            have : i.val + 2 ≤ j.val := by omega
            exact_mod_cast this
          have hstep : (b - a) / N ≤ uniformGrid a b N j - uniformGrid a b N i.succ := by
            simp only [uniformGrid_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            rw [mul_div_assoc, mul_div_assoc]
            nlinarith
          rw [abs_of_nonpos (by linarith [hx_sub.2])]
          linarith [hx_sub.2]
      exact max_eq_left (by linarith)

private theorem fif_kronecker_eq_fifBasis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (j : Fin (N + 1)) :
    fif hab hN (kroneckerOrd N j) d hd = fifBasis hab hN d hd j := by
  ext z
  simp [fif_eq_sum_fifBasis, kroneckerOrd_def]

private theorem rbOp_apply_algPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (j : Fin (N + 1))
    (g : BoundaryFixedCMap hab (kroneckerOrd N j 0) (kroneckerOrd N j (Fin.last N)))
    (x : Set.Icc a b) :
    let i := algClampIdx N hN (unitCoord x)
    (rbOp hab hN (kroneckerOrd N j) d g).1 x =
      (hatBasis hab hN j x - d i * bdryLinearFun hab N j (algSubPt hab hN x)) +
        d i * g.1 (algSubPt hab hN x) := by
  intro i
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hd0 : ∀ m : Fin N, |(0 : Fin N → ℝ) m| < 1 := by simp
  have hx_pt : x = ⟨affineSubMap a b N i (algSubPt hab hN x).1,
      affineSubMap_mem_Icc hab.le hN i (algSubPt hab hN x).2⟩ :=
    Subtype.ext (affineSubMap_algSubPt hab hN x).symm
  have hrb := rbOp_apply_affineSubMap hab hN (kroneckerOrd N j) d g i (algSubPt hab hN x)
  rw [← hx_pt] at hrb
  have hhat := fif_rb_eq hab hN (kroneckerOrd N j) 0 hd0 i (algSubPt hab hN x)
  rw [fif_kronecker_eq_fifBasis, fifBasis_zero_eq_hat, ← hx_pt] at hhat
  simp only [Pi.zero_apply, zero_mul] at hhat
  have hlin : fifShear a b (kroneckerOrd N j) d i * (algSubPt hab hN x).1 +
      fifShift a b (kroneckerOrd N j) d i =
      (fifShear a b (kroneckerOrd N j) 0 i * (algSubPt hab hN x).1 + 0 +
        fifShift a b (kroneckerOrd N j) 0 i) -
        d i * bdryLinearFun hab N j (algSubPt hab hN x) := by
    simp only [fifShift_def, fifShear_def, Pi.zero_apply, zero_mul, sub_zero, bdryLinearFun,
      linearBoundaryMap_apply]
    field_simp [hba]
    ring
  linarith

/-- Piecewise linear hat basis function `hatBasis hab hN j` viewed in `BoundaryFixedCMap`. -/
def hatBasisBoundaryMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    BoundaryFixedCMap hab (kroneckerOrd N j 0) (kroneckerOrd N j (Fin.last N)) :=
  have hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1 := by simp
  ⟨hatBasis hab hN j,
    by
      have h0 := fifBasis_apply_grid hab hN 0 hd0 j 0
      rw [fifBasis_zero_eq_hat] at h0
      simpa using h0,
    by
      have hN' := fifBasis_apply_grid hab hN 0 hd0 j (Fin.last N)
      rw [fifBasis_zero_eq_hat] at hN'
      simpa [uniformGrid_last hN] using hN'⟩

/-- Single Read--Bajraktarević recursion step of Algorithm 1 updating `(r, u, Φ)`. -/
def algFractalBasisStep {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ)
    (state : ℝ × ℝ × (Fin (N + 1) → ℝ)) : ℝ × ℝ × (Fin (N + 1) → ℝ) :=
  let r := state.1
  let u := state.2.1
  let Φ := state.2.2
  let j := algClampIdx N hN u
  let t := algLocalCoord N hN u
  let Φ' : Fin (N + 1) → ℝ := fun m ↦
    Φ m +
      (if m = j.castSucc then r * (1 - t) else 0) +
      (if m = j.succ then r * t else 0) -
      (if m = 0 then r * d j * (1 - t) else 0) -
      (if m = Fin.last N then r * d j * t else 0)
  (r * d j, t, Φ')

/-- State `(r_K, u_K, Φ_K)` after `K` loop iterations of Algorithm 1 starting from
`(1, u₀, 0)`. -/
def algFractalBasisState {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) (K : ℕ) (u₀ : ℝ) :
    ℝ × ℝ × (Fin (N + 1) → ℝ) :=
  (algFractalBasisStep hN d)^[K] (1, u₀, fun _ ↦ 0)

/-- `j`-th FIF basis function value `φ_j^{(K)}(x; d)` computed by Algorithm 1 at depth `K`. -/
def algFractalBasis {a b : ℝ} (_hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (K : ℕ) (j : Fin (N + 1)) (x : Set.Icc a b) : ℝ :=
  let st := algFractalBasisState hN d K (unitCoord x)
  let r := st.1
  let u := st.2.1
  let Φ := st.2.2
  let i := algClampIdx N hN u
  let t := algLocalCoord N hN u
  Φ j + (if j = i.castSucc then r * (1 - t) else 0) + (if j = i.succ then r * t else 0)

private def algEvalFrom {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) :
    ℕ → ℝ × ℝ × (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ
  | 0, st, m =>
      let i := algClampIdx N hN st.2.1
      let t := algLocalCoord N hN st.2.1
      st.2.2 m +
        (if m = i.castSucc then st.1 * (1 - t) else 0) +
        (if m = i.succ then st.1 * t else 0)
  | K + 1, st, m => algEvalFrom hN d K (algFractalBasisStep hN d st) m

private theorem algEvalFrom_eq_iterate {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) (K : ℕ)
    (st : ℝ × ℝ × (Fin (N + 1) → ℝ)) (m : Fin (N + 1)) :
    algEvalFrom hN d K st m = algEvalFrom hN d 0 ((algFractalBasisStep hN d)^[K] st) m := by
  induction K generalizing st with
  | zero => rfl
  | succ K ih =>
    change algEvalFrom hN d K (algFractalBasisStep hN d st) m =
      algEvalFrom hN d 0 ((algFractalBasisStep hN d)^[K + 1] st) m
    rw [ih, Function.iterate_succ_apply]

private theorem algEvalFrom_linear {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) (K : ℕ)
    (r u : ℝ) (Φ : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    algEvalFrom hN d K (r, u, Φ) m =
      Φ m + r * algEvalFrom hN d K (1, u, fun _ ↦ 0) m := by
  induction K generalizing r u Φ with
  | zero =>
    simp only [algEvalFrom, one_mul, zero_add]
    split_ifs <;> ring
  | succ K ih =>
    simp only [algEvalFrom, algFractalBasisStep, one_mul, zero_add]
    rw [ih, ih (d (algClampIdx N hN u))]
    split_ifs <;> ring

private theorem algFractalBasis_succ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (K : ℕ) (j : Fin (N + 1)) (x : Set.Icc a b) :
    let i := algClampIdx N hN (unitCoord x)
    algFractalBasis hab hN d (K + 1) j x =
      (hatBasis hab hN j x - d i * bdryLinearFun hab N j (algSubPt hab hN x)) +
        d i * algFractalBasis hab hN d K j (algSubPt hab hN x) := by
  intro i
  have h0 : ∀ n z, algFractalBasis hab hN d n j z =
      algEvalFrom hN d n (1, unitCoord z, fun _ ↦ 0) j := fun n z ↦
    (algEvalFrom_eq_iterate hN d n (1, unitCoord z, fun _ ↦ 0) j).symm
  rw [h0 (K + 1) x, h0 K (algSubPt hab hN x), algEvalFrom]
  simp only [algFractalBasisStep, one_mul, zero_add]
  rw [algEvalFrom_linear, unitCoord_algSubPt hab hN x]
  have hhat := hatBasis_eq_algCoeff hab hN j x
  have hlin := bdryLinearFun_algSubPt hab hN j x
  dsimp only at hhat hlin
  have hstep_eq :
      ((((if j = i.castSucc then 1 - algLocalCoord N hN (unitCoord x) else 0) +
          if j = i.succ then algLocalCoord N hN (unitCoord x) else 0) -
        if j = 0 then d i * (1 - algLocalCoord N hN (unitCoord x)) else 0) -
      if j = Fin.last N then d i * algLocalCoord N hN (unitCoord x) else 0) =
      hatBasis hab hN j x - d i * bdryLinearFun hab N j (algSubPt hab hN x) := by
    rw [hhat, hlin]
    split_ifs <;> ring
  linarith

/-- Algorithm 1 at depth `K` coincides pointwise with `K` applications of the
Read--Bajraktarević operator starting from the piecewise linear hat basis. -/
theorem algFractalBasis_eq_iterate_rbOp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (K : ℕ) (j : Fin (N + 1)) (x : Set.Icc a b) :
    algFractalBasis hab hN d K j x =
      ((rbOp hab hN (kroneckerOrd N j) d)^[K] (hatBasisBoundaryMap hab hN j)).1 x := by
  induction K generalizing x with
  | zero =>
    simp only [algFractalBasis, algFractalBasisState, Function.iterate_zero, id_eq, zero_add,
      one_mul]
    dsimp only [hatBasisBoundaryMap]
    exact (hatBasis_eq_algCoeff hab hN j x).symm
  | succ K ih =>
    rw [algFractalBasis_succ hab hN d K j x, Function.iterate_succ_apply',
      rbOp_apply_algPt hab hN d j _ x, ih (algSubPt hab hN x)]

/-- At recursion depth `K = 0`, Algorithm 1 returns the piecewise linear hat basis. -/
theorem algFractalBasis_zero_depth {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (j : Fin (N + 1)) (x : Set.Icc a b) :
    algFractalBasis hab hN d 0 j x = hatBasis hab hN j x := by
  rw [algFractalBasis_eq_iterate_rbOp]
  rfl

/-- When `d = 0`, Algorithm 1 returns the piecewise linear hat basis at every depth `K`. -/
theorem algFractalBasis_zero_d {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (K : ℕ) (j : Fin (N + 1)) (x : Set.Icc a b) :
    algFractalBasis hab hN 0 K j x = hatBasis hab hN j x := by
  rw [algFractalBasis_eq_iterate_rbOp]
  have hfix : ∀ n, (rbOp hab hN (kroneckerOrd N j) 0)^[n] (hatBasisBoundaryMap hab hN j) =
      hatBasisBoundaryMap hab hN j := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Subtype.ext
      ext z
      rw [rbOp_apply_algPt]
      simp [hatBasisBoundaryMap]
  rw [hfix]
  rfl

/-- Partition of unity `∑_j φ_j^{(K)}(x; d) = 1` for Algorithm 1 at every depth `K`. -/
theorem sum_algFractalBasis_eq_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (K : ℕ) (x : Set.Icc a b) :
    ∑ j : Fin (N + 1), algFractalBasis hab hN d K j x = 1 := by
  have hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1 := by simp
  have hhat_sum : ∀ z : Set.Icc a b, ∑ j : Fin (N + 1), hatBasis hab hN j z = 1 := by
    intro z
    have h := sum_fifBasis_eq_one hab hN 0 hd0 z
    simpa [fifBasis_zero_eq_hat] using h
  induction K generalizing x with
  | zero =>
    simp_rw [algFractalBasis_zero_depth]
    exact hhat_sum x
  | succ K ih =>
    simp_rw [algFractalBasis_succ hab hN d K _ x]
    set i := algClampIdx N hN (unitCoord x)
    set z := algSubPt hab hN x
    have hlin_sum : ∑ j : Fin (N + 1), bdryLinearFun hab N j z = 1 := by
      simp only [bdryLinearFun, linearBoundaryMap_apply, kroneckerOrd_def,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hhat_sum x, hlin_sum, ih z]
    ring

/-- Truncated fractal interpolation function `f^{*(K)}(x) = ∑_j y_j φ_j^{(K)}(x; d)`. -/
def truncatedFif {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (K : ℕ) (x : Set.Icc a b) : ℝ :=
  ∑ j : Fin (N + 1), y j * algFractalBasis hab hN d K j x

/-- Tight geometric truncation bound
`|φ_j^{(K)}(x; d) - φ_j(x; d)| ≤ d_max^(K + 1) / (1 - d_max)`. -/
theorem abs_algFractalBasis_sub_fifBasis_le_tight {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (K : ℕ) (j : Fin (N + 1)) (x : Set.Icc a b) :
    |algFractalBasis hab hN d K j x - fifBasis hab hN d hd j x| ≤
      (maxContraction d : ℝ) ^ (K + 1) / (1 - maxContraction d) := by
  let hc := contractingWith_rbOp hab hN (kroneckerOrd N j) hd
  let g₀ := hatBasisBoundaryMap hab hN j
  have h1step : dist g₀ (rbOp hab hN (kroneckerOrd N j) d g₀) ≤ (maxContraction d : ℝ) := by
    rw [Subtype.dist_eq, dist_eq_norm,
      ContinuousMap.norm_le _ (maxContraction d).coe_nonneg]
    intro z
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, rbOp_apply_algPt]
    set i := algClampIdx N hN (unitCoord z)
    set u := algSubPt hab hN z
    have hdiff : g₀.1 z - ((hatBasis hab hN j z - d i * bdryLinearFun hab N j u) +
        d i * g₀.1 u) = d i * (bdryLinearFun hab N j u - g₀.1 u) := by
      dsimp only [g₀, hatBasisBoundaryMap]
      ring
    rw [hdiff, abs_mul]
    have hhat := hatBasis_mem_Icc' hab hN j u
    have hbdry := bdryLinearFun_mem_Icc hab hN j u
    have hbd : |bdryLinearFun hab N j u - g₀.1 u| ≤ 1 := by
      dsimp only [g₀, hatBasisBoundaryMap]
      exact abs_le.2 ⟨by linarith [hbdry.1, hhat.2], by linarith [hbdry.2, hhat.1]⟩
    have hle_sup : |d i| ≤ (maxContraction d : ℝ) := by
      rw [maxContraction_def]
      exact Finset.le_sup (f := fun m : Fin N ↦ ‖d m‖₊) (Finset.mem_univ i)
    exact (mul_le_mul hle_sup hbd (abs_nonneg _) (maxContraction d).coe_nonneg).trans_eq
      (mul_one _)
  have hfp_eq : (hc.fixedPoint (rbOp hab hN (kroneckerOrd N j) d)).1 =
      fifBasis hab hN d hd j := by
    rw [← fif_kronecker_eq_fifBasis hab hN d hd j]
    apply eq_fif_of_rb_eq hab hN (kroneckerOrd N j) d hd
    intro m z
    have h := rbOp_apply_affineSubMap hab hN (kroneckerOrd N j) d
      (hc.fixedPoint (rbOp hab hN (kroneckerOrd N j) d)) m z
    rwa [hc.fixedPoint_isFixedPt] at h
  have hapriori := hc.apriori_dist_iterate_fixedPoint_le g₀ K
  have hpt : |algFractalBasis hab hN d K j x - fifBasis hab hN d hd j x| ≤
      dist ((rbOp hab hN (kroneckerOrd N j) d)^[K] g₀)
        (hc.fixedPoint (rbOp hab hN (kroneckerOrd N j) d)) := by
    rw [algFractalBasis_eq_iterate_rbOp, ← hfp_eq, Subtype.dist_eq, dist_eq_norm]
    exact (((rbOp hab hN (kroneckerOrd N j) d)^[K] g₀).1 -
      (hc.fixedPoint (rbOp hab hN (kroneckerOrd N j) d)).1).norm_coe_le_norm x
  have hgeom : dist g₀ (rbOp hab hN (kroneckerOrd N j) d g₀) *
      (maxContraction d : ℝ) ^ K / (1 - maxContraction d) ≤
      (maxContraction d : ℝ) ^ (K + 1) / (1 - maxContraction d) := by
    have hpos : 0 < 1 - (maxContraction d : ℝ) := sub_pos.2 (maxContraction_lt_one hN hd)
    rw [div_le_div_iff_of_pos_right hpos, pow_succ']
    exact mul_le_mul_of_nonneg_right h1step (pow_nonneg (maxContraction d).coe_nonneg K)
  exact hpt.trans (hapriori.trans hgeom)

/-- Basis truncation error bound `|φ_j^{(K)}(x; d) - φ_j(x; d)| ≤ d_max^K / (1 - d_max)`
(Theorem 4.3). -/
theorem abs_algFractalBasis_sub_fifBasis_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (K : ℕ) (j : Fin (N + 1)) (x : Set.Icc a b) :
    |algFractalBasis hab hN d K j x - fifBasis hab hN d hd j x| ≤
      (maxContraction d : ℝ) ^ K / (1 - maxContraction d) := by
  have htight := abs_algFractalBasis_sub_fifBasis_le_tight hab hN d hd K j x
  have hpos : 0 < 1 - (maxContraction d : ℝ) := sub_pos.2 (maxContraction_lt_one hN hd)
  have hle1 : (maxContraction d : ℝ) ≤ 1 := (maxContraction_lt_one hN hd).le
  have hpow : (maxContraction d : ℝ) ^ (K + 1) ≤ (maxContraction d : ℝ) ^ K := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (maxContraction d).coe_nonneg K) hle1
  exact htight.trans ((div_le_div_iff_of_pos_right hpos).2 hpow)

/-- Uniform truncation error bound `|f^{*(K)}(x) - f^*(x)| ≤ (d_max^K / (1 - d_max)) * ∑_j |y_j|`
(Theorem 4.3 and Proposition 3.1). -/
theorem abs_truncatedFif_sub_fif_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (K : ℕ) (x : Set.Icc a b) :
    |truncatedFif hab hN y d K x - fif hab hN y d hd x| ≤
      ((maxContraction d : ℝ) ^ K / (1 - maxContraction d)) * ∑ j : Fin (N + 1), |y j| := by
  rw [truncatedFif, fif_eq_sum_fifBasis, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin (N + 1), (y j * algFractalBasis hab hN d K j x -
          y j * fifBasis hab hN d hd j x)|
      ≤ ∑ j : Fin (N + 1), |y j * algFractalBasis hab hN d K j x -
          y j * fifBasis hab hN d hd j x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (N + 1), |y j| * |algFractalBasis hab hN d K j x -
          fifBasis hab hN d hd j x| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_sub, abs_mul]
    _ ≤ ∑ j : Fin (N + 1), |y j| * ((maxContraction d : ℝ) ^ K / (1 - maxContraction d)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (abs_algFractalBasis_sub_fifBasis_le hab hN d hd K j x) (abs_nonneg _)
    _ = ((maxContraction d : ℝ) ^ K / (1 - maxContraction d)) * ∑ j : Fin (N + 1), |y j| := by
        rw [← Finset.sum_mul, mul_comm]

/-- Sufficient recursion depth `K ≥ log(ε (1 - d_max)) / log d_max` for basis truncation
accuracy `ε` (Corollary 4.4). -/
theorem truncation_bound_le_of_log_le {N : ℕ} {d : Fin N → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hd_pos : 0 < (maxContraction d : ℝ)) (hd_lt : maxContraction d < 1) {K : ℕ}
    (hK : Real.log (ε * (1 - maxContraction d)) / Real.log (maxContraction d) ≤ K) :
    (maxContraction d : ℝ) ^ K / (1 - maxContraction d) ≤ ε := by
  have h1d : 0 < 1 - (maxContraction d : ℝ) := sub_pos.2 hd_lt
  have hlog_neg : Real.log (maxContraction d : ℝ) < 0 := Real.log_neg hd_pos hd_lt
  have hmul : (K : ℝ) * Real.log (maxContraction d : ℝ) ≤
      Real.log (ε * (1 - maxContraction d)) :=
    (div_le_iff_of_neg hlog_neg).1 hK
  rw [← Real.log_pow] at hmul
  have hpow : (maxContraction d : ℝ) ^ K ≤ ε * (1 - maxContraction d) :=
    (Real.log_le_log_iff (pow_pos hd_pos K) (mul_pos hε h1d)).1 hmul
  exact (div_le_iff₀ h1d).2 hpow

end AlgorithmAndTruncation

section ArchitectureAndRegularization

/-- Sigmoid Linear Unit activation `σ(x) = x / (1 + exp(-x))`. -/
def silu (x : ℝ) : ℝ :=
  x / (1 + Real.exp (-x))

theorem silu_def (x : ℝ) : silu x = x / (1 + Real.exp (-x)) := by rfl

/-- Standard KAN edge activation combining a SiLU base path and a clamped uniform B-spline
path. -/
def kanEdge {a b : ℝ} (_hab : a < b) (p n : ℕ) (wBase wScale : ℝ)
    (wSpl : Fin (n + 1) → ℝ) (x : Set.Icc a b) : ℝ :=
  wBase * silu x.1 +
    wScale * ∑ m : Fin (n + 1),
      wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1

theorem kanEdge_apply {a b : ℝ} (hab : a < b) (p n : ℕ) (wBase wScale : ℝ)
    (wSpl : Fin (n + 1) → ℝ) (x : Set.Icc a b) :
    kanEdge hab p n wBase wScale wSpl x =
      wBase * silu x.1 +
        wScale * ∑ m : Fin (n + 1),
          wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1 := by rfl

/-- Pure FI-KAN edge activation combining a SiLU base path and a fractal interpolation basis
path (Definition 3.2). -/
def pureFIKANEdge {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (wBase wScale : ℝ)
    (wFrac : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) : ℝ :=
  wBase * silu x.1 + wScale * ∑ m : Fin (N + 1), wFrac m * fifBasis hab hN d hd m x

theorem pureFIKANEdge_apply {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (wBase wScale : ℝ)
    (wFrac : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) :
    pureFIKANEdge hab hN wBase wScale wFrac d hd x =
      wBase * silu x.1 + wScale * ∑ m : Fin (N + 1), wFrac m * fifBasis hab hN d hd m x := by rfl

/-- Hybrid FI-KAN edge activation combining SiLU, B-spline, and fractal interpolation paths
(Definition 3.3). -/
def hybridFIKANEdge {a b : ℝ} (hab : a < b) (p n : ℕ) {N : ℕ} (hN : 0 < N)
    (wBase wSsc : ℝ) (wSpl : Fin (n + 1) → ℝ) (wFrac : Fin (N + 1) → ℝ)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) : ℝ :=
  wBase * silu x.1 +
    wSsc * ∑ m : Fin (n + 1),
      wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1 +
    ∑ m : Fin (N + 1), wFrac m * fifBasis hab hN d hd m x

theorem hybridFIKANEdge_apply {a b : ℝ} (hab : a < b) (p n : ℕ) {N : ℕ} (hN : 0 < N)
    (wBase wSsc : ℝ) (wSpl : Fin (n + 1) → ℝ) (wFrac : Fin (N + 1) → ℝ)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) :
    hybridFIKANEdge hab p n hN wBase wSsc wSpl wFrac d hd x =
      wBase * silu x.1 +
        wSsc * ∑ m : Fin (n + 1),
          wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1 +
        ∑ m : Fin (N + 1), wFrac m * fifBasis hab hN d hd m x := by rfl

/-- When `d = 0`, Pure FI-KAN edge activations reduce to piecewise linear hat-basis
combinations. -/
theorem pureFIKANEdge_zero_d_eq_hat {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (wBase wScale : ℝ) (wFrac : Fin (N + 1) → ℝ)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) (x : Set.Icc a b) :
    pureFIKANEdge hab hN wBase wScale wFrac 0 hd0 x =
      wBase * silu x.1 + wScale * ∑ m : Fin (N + 1), wFrac m * hatBasis hab hN m x := by
  simp [pureFIKANEdge, fifBasis_zero_eq_hat]

/-- With `wBase = 0` and `wScale = 1`, a Pure FI-KAN edge equals the FIF with ordinates
`wFrac`. -/
theorem pureFIKANEdge_interp_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (wFrac : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) :
    pureFIKANEdge hab hN 0 1 wFrac d hd x = fif hab hN wFrac d hd x := by
  simp [pureFIKANEdge, fif_eq_sum_fifBasis]

/-- When `d = 0` and `wFrac = 0`, a Hybrid FI-KAN edge reduces identically to `kanEdge`. -/
theorem hybridFIKANEdge_zero_eq_kanEdge {a b : ℝ} (hab : a < b) (p n : ℕ)
    {N : ℕ} (hN : 0 < N) (wBase wSsc : ℝ) (wSpl : Fin (n + 1) → ℝ)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) (x : Set.Icc a b) :
    hybridFIKANEdge hab p n hN wBase wSsc wSpl 0 0 hd0 x =
      kanEdge hab p n wBase wSsc wSpl x := by
  simp [hybridFIKANEdge, kanEdge]

/-- Fractal energy ratio `ρ = ‖w^(frac)‖₁ / (‖w^(spl)‖₁ + ε)`. -/
def fractalEnergyRatio {n N : ℕ} (wFrac : Fin (N + 1) → ℝ) (wSpl : Fin (n + 1) → ℝ)
    (ε : ℝ) : ℝ :=
  (∑ m, |wFrac m|) / ((∑ m, |wSpl m|) + ε)

theorem fractalEnergyRatio_def {n N : ℕ} (wFrac : Fin (N + 1) → ℝ) (wSpl : Fin (n + 1) → ℝ)
    (ε : ℝ) : fractalEnergyRatio wFrac wSpl ε = (∑ m, |wFrac m|) / ((∑ m, |wSpl m|) + ε) := by
  rfl

/-- Box-counting fractal dimension formula `dim_B(d) = 1 + log⁺(∑_i |d_i|) / log N`
(Definition 3.4). -/
def fractalDimFormula (N : ℕ) (d : Fin N → ℝ) : ℝ :=
  1 + max (Real.log (∑ i : Fin N, |d i|)) 0 / Real.log N

theorem fractalDimFormula_def (N : ℕ) (d : Fin N → ℝ) :
    fractalDimFormula N d = 1 + max (Real.log (∑ i : Fin N, |d i|)) 0 / Real.log N := by rfl

/-- Per-edge fractal dimension regularizer `R_edge(d) = (dim_B(d) - 1)^2`
(Definition 3.4). -/
def edgeFractalReg (N : ℕ) (d : Fin N → ℝ) : ℝ :=
  (fractalDimFormula N d - 1) ^ 2

theorem edgeFractalReg_def (N : ℕ) (d : Fin N → ℝ) :
    edgeFractalReg N d = (fractalDimFormula N d - 1) ^ 2 := by rfl

/-- Total fractal dimension regularization loss summed over layers `l` and input features `i`
(Definition 3.4). -/
def totalFractalReg {L D N : ℕ} (d : Fin L → Fin D → Fin N → ℝ) : ℝ :=
  ∑ l, ∑ i, edgeFractalReg N (d l i)

theorem totalFractalReg_def {L D N : ℕ} (d : Fin L → Fin D → Fin N → ℝ) :
    totalFractalReg d = ∑ l, ∑ i, edgeFractalReg N (d l i) := by rfl

/-- Total training objective combining data loss with activation, entropy, and fractal
regularization terms. -/
def totalLoss {L D N : ℕ} (lData rAct rEnt lambdaAct lambdaEnt lambdaFrac : ℝ)
    (d : Fin L → Fin D → Fin N → ℝ) : ℝ :=
  lData + lambdaAct * rAct + lambdaEnt * rEnt + lambdaFrac * totalFractalReg d

theorem totalLoss_def {L D N : ℕ} (lData rAct rEnt lambdaAct lambdaEnt lambdaFrac : ℝ)
    (d : Fin L → Fin D → Fin N → ℝ) :
    totalLoss lData rAct rEnt lambdaAct lambdaEnt lambdaFrac d =
      lData + lambdaAct * rAct + lambdaEnt * rEnt + lambdaFrac * totalFractalReg d := by rfl

/-- Nonnegativity of the per-edge fractal dimension regularizer. -/
theorem edgeFractalReg_nonneg (N : ℕ) (d : Fin N → ℝ) : 0 ≤ edgeFractalReg N d :=
  sq_nonneg _

/-- Nonnegativity of the total fractal dimension regularization loss. -/
theorem totalFractalReg_nonneg {L D N : ℕ} (d : Fin L → Fin D → Fin N → ℝ) :
    0 ≤ totalFractalReg d :=
  Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun i _ ↦ edgeFractalReg_nonneg N (d l i)

/-- Vanishing of the per-edge fractal regularizer whenever `∑_i |d_i| ≤ 1`. -/
theorem edgeFractalReg_eq_zero_of_sum_le_one {N : ℕ} {d : Fin N → ℝ}
    (hd : ∑ i : Fin N, |d i| ≤ 1) : edgeFractalReg N d = 0 := by
  have hsum_nn : 0 ≤ ∑ i : Fin N, |d i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hlog_le : Real.log (∑ i : Fin N, |d i|) ≤ 0 := by
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · simp [← hzero]
    · exact Real.log_nonpos hpos.le hd
  simp [edgeFractalReg, fractalDimFormula, max_eq_right hlog_le]

/-- Smooth contraction reparameterization `d_i = 0.99 * tanh(d_i^(raw))` mapping `ℝ` into
`(-1, 1)` (Section 3.1). -/
def contractionReparam (dRaw : ℝ) : ℝ :=
  (99 / 100 : ℝ) * Real.tanh dRaw

theorem contractionReparam_def (dRaw : ℝ) :
    contractionReparam dRaw = (99 / 100 : ℝ) * Real.tanh dRaw := by rfl

/-- The `tanh` contraction reparameterization always satisfies `|d_i| < 1`. -/
theorem abs_contractionReparam_lt_one (dRaw : ℝ) : |contractionReparam dRaw| < 1 := by
  have h1 : |Real.tanh dRaw| < 1 := abs_lt.2 ⟨Real.neg_one_lt_tanh dRaw, Real.tanh_lt_one dRaw⟩
  rw [contractionReparam_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 99 / 100)]
  linarith

/-- Standard KAN layer mapping `(Set.Icc a b)^nIn → (Fin nOut → ℝ)` by summing edge activations
across input features (Equation (2)). -/
def kanLayer {a b : ℝ} (hab : a < b) (p n nIn nOut : ℕ)
    (wBase wScale : Fin nOut → Fin nIn → ℝ) (wSpl : Fin nOut → Fin nIn → Fin (n + 1) → ℝ)
    (x : Fin nIn → Set.Icc a b) (j : Fin nOut) : ℝ :=
  ∑ i : Fin nIn, kanEdge hab p n (wBase j i) (wScale j i) (wSpl j i) (x i)

/-- Pure FI-KAN layer mapping `(Set.Icc a b)^nIn → (Fin nOut → ℝ)` with feature-shared contraction
vectors `d : Fin nIn → Fin N → ℝ` (Section 3.2). -/
def pureFIKANLayer {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (nIn nOut : ℕ)
    (wBase wScale : Fin nOut → Fin nIn → ℝ) (wFrac : Fin nOut → Fin nIn → Fin (N + 1) → ℝ)
    (d : Fin nIn → Fin N → ℝ) (hd : ∀ i m, |d i m| < 1)
    (x : Fin nIn → Set.Icc a b) (j : Fin nOut) : ℝ :=
  ∑ i : Fin nIn, pureFIKANEdge hab hN (wBase j i) (wScale j i) (wFrac j i) (d i) (hd i) (x i)

/-- Hybrid FI-KAN layer mapping `(Set.Icc a b)^nIn → (Fin nOut → ℝ)` combining B-spline and
fractal correction paths across all edges (Section 3.3). -/
def hybridFIKANLayer {a b : ℝ} (hab : a < b) (p n : ℕ) {N : ℕ} (hN : 0 < N) (nIn nOut : ℕ)
    (wBase wSsc : Fin nOut → Fin nIn → ℝ) (wSpl : Fin nOut → Fin nIn → Fin (n + 1) → ℝ)
    (wFrac : Fin nOut → Fin nIn → Fin (N + 1) → ℝ)
    (d : Fin nIn → Fin N → ℝ) (hd : ∀ i m, |d i m| < 1)
    (x : Fin nIn → Set.Icc a b) (j : Fin nOut) : ℝ :=
  ∑ i : Fin nIn,
    hybridFIKANEdge hab p n hN (wBase j i) (wSsc j i) (wSpl j i) (wFrac j i) (d i) (hd i) (x i)

/-- When `d = 0` and `wFrac = 0`, a Hybrid FI-KAN layer reduces identically to `kanLayer`. -/
theorem hybridFIKANLayer_zero_eq_kanLayer {a b : ℝ} (hab : a < b) (p n : ℕ)
    {N : ℕ} (hN : 0 < N) (nIn nOut : ℕ)
    (wBase wSsc : Fin nOut → Fin nIn → ℝ) (wSpl : Fin nOut → Fin nIn → Fin (n + 1) → ℝ)
    (hd0 : ∀ (i : Fin nIn) (m : Fin N), |(0 : Fin nIn → Fin N → ℝ) i m| < 1)
    (x : Fin nIn → Set.Icc a b) (j : Fin nOut) :
    hybridFIKANLayer hab p n hN nIn nOut wBase wSsc wSpl 0 0 hd0 x j =
      kanLayer hab p n nIn nOut wBase wSsc wSpl x j := by
  simp [hybridFIKANLayer, kanLayer, hybridFIKANEdge_zero_eq_kanEdge]

end ArchitectureAndRegularization

end Papers.arxiv_2603_28288

end
