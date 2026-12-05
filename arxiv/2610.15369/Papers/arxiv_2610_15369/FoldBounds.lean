module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.CurvatureOde
public import Papers.arxiv_2610_15369.InverseBranches
public import Papers.arxiv_2610_15369.WhiteningGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Branch Sums and Fold-Curve Bounds

Scalar branch sums, fold-curve calculus, curvature interval property, three-fold bound, and
last-acute-branch convexity bound for Rintaro Okahara and Kei Kobayashi, *Three Homoscedastic
Gaussian Components Have at Most Four Modes* (`arXiv:2610.15369`,
`Four_Modes_arXiv_HTMLfix.tex`).

## Main declarations

* `Papers.arxiv_2610_15369.allLowerSum`, `Papers.arxiv_2610_15369.lowerComplementSum`,
  `Papers.arxiv_2610_15369.upperBranchSum`, `Papers.arxiv_2610_15369.branchCurvatureK`,
  `Papers.arxiv_2610_15369.foldCurve`, `Papers.arxiv_2610_15369.foldCriticalHeight`: scalar
  branch sums,
  auxiliary curvature, fold curve, and critical height.
* `Papers.arxiv_2610_15369.isLowerPairOdeOn_of_pos_barriers`,
  `Papers.arxiv_2610_15369.isLowerPairOdeOn_of_mixed_sign`,
  `Papers.arxiv_2610_15369.branchCurvatureK_eq_lowerPairK`,
  `Papers.arxiv_2610_15369.ordConnected_superlevel_branchCurvatureK`: curvature interval property.
* `Papers.arxiv_2610_15369.finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero`,
  `Papers.arxiv_2610_15369.existsUnique_foldCurve_eq_of_barrier_zero`,
  `Papers.arxiv_2610_15369.deriv_deriv_upperBranchSum_pos_of_max_barrier`,
  `Papers.arxiv_2610_15369.last_acute_branch_bounds`: three-fold and last-acute-branch bounds.

## Source correspondence

* Section 2 `\label{eq:sumderivative}` (lines 295–332), Section 3 `\label{sec:curvature}`,
  `\label{lem:curvature}` (lines 334–498): `allLowerSum`, `lowerComplementSum`,
  `upperBranchSum`, `branchCurvatureK`, `ordConnected_superlevel_branchCurvatureK`.
* Section 4 `\label{sec:folds}`,
  `\label{cor:lastbranch}` (lines 500–682), Appendix C `\label{app:branches}` (lines 1301–1399,
  1475–1541): `foldCurve`, `foldCriticalHeight`,
  `finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero`,
  `existsUnique_foldCurve_eq_of_barrier_zero`, `last_acute_branch_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2610_15369

/-! ### 1. Scalar branch sums, curvature, fold curve, and critical height -/

section BranchDefs

/-- The all-lower coordinate branch sum $S_0(\lambda) = \sum_{r=0}^2 p_r^-(\lambda)$. -/
noncomputable def allLowerSum (a w : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  ∑ r : Fin 3, coordLower (a r) (w r) lam

theorem allLowerSum_def (a w : Fin 3 → ℝ) (lam : ℝ) :
    allLowerSum a w lam = ∑ r : Fin 3, coordLower (a r) (w r) lam := rfl

/-- Sum of the two lower-branch coordinates complementary to $i$,
$G_i(\lambda) = \sum_{j \ne i} p_j^-(\lambda)$. -/
noncomputable def lowerComplementSum (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, coordLower (a j) (w j) lam

theorem lowerComplementSum_def (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) :
    lowerComplementSum a w i lam = ∑ j ∈ Finset.univ.erase i, coordLower (a j) (w j) lam := rfl

/-- Upper-branch sum $S_i(\lambda) = p_i^+(\lambda) + G_i(\lambda)$. -/
noncomputable def upperBranchSum (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) : ℝ :=
  coordUpper (a i) (w i) lam + lowerComplementSum a w i lam

theorem upperBranchSum_def (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) :
    upperBranchSum a w i lam = coordUpper (a i) (w i) lam + lowerComplementSum a w i lam := rfl

/-- Auxiliary curvature ratio
$K_i(\lambda) = G_i'(\lambda) / (1 + \sqrt{G_i''(\lambda) / G_i'(\lambda)})$. -/
noncomputable def branchCurvatureK (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) : ℝ :=
  deriv (lowerComplementSum a w i) lam /
    (1 + √(deriv (deriv (lowerComplementSum a w i)) lam / deriv (lowerComplementSum a w i) lam))

theorem branchCurvatureK_def (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) :
    branchCurvatureK a w i lam = deriv (lowerComplementSum a w i) lam /
      (1 + √(deriv (deriv (lowerComplementSum a w i)) lam /
        deriv (lowerComplementSum a w i) lam)) := rfl

/-- Fold curve $B_i(\lambda) = \lambda + \psi(G_i'(\lambda) / (G_i'(\lambda) - a_i^{-1}))$. -/
noncomputable def foldCurve (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) : ℝ :=
  lam + branchPsi (deriv (lowerComplementSum a w i) lam /
    (deriv (lowerComplementSum a w i) lam - (a i)⁻¹))

theorem foldCurve_def (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) :
    foldCurve a w i lam = lam + branchPsi (deriv (lowerComplementSum a w i) lam /
      (deriv (lowerComplementSum a w i) lam - (a i)⁻¹)) := rfl

/-- Critical height $G_i(\lambda) + a_i^{-1} G_i'(\lambda) / (G_i'(\lambda) - a_i^{-1})$. -/
noncomputable def foldCriticalHeight (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) : ℝ :=
  lowerComplementSum a w i lam + (a i)⁻¹ *
    (deriv (lowerComplementSum a w i) lam / (deriv (lowerComplementSum a w i) lam - (a i)⁻¹))

theorem foldCriticalHeight_def (a w : Fin 3 → ℝ) (i : Fin 3) (lam : ℝ) :
    foldCriticalHeight a w i lam = lowerComplementSum a w i lam + (a i)⁻¹ *
      (deriv (lowerComplementSum a w i) lam /
        (deriv (lowerComplementSum a w i) lam - (a i)⁻¹)) := rfl

end BranchDefs

section BasicBranchProperties

theorem fin3_sum_erase_eq {f : Fin 3 → ℝ} (i : Fin 3) :
    ∑ j ∈ Finset.univ.erase i, f j = f (otherIndices i).1 + f (otherIndices i).2 := by
  fin_cases i <;> simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> ring

theorem distinct_of_otherIndices (i : Fin 3) :
    i ≠ (otherIndices i).1 ∧ i ≠ (otherIndices i).2 ∧ (otherIndices i).1 ≠ (otherIndices i).2 := by
  fin_cases i <;> decide

theorem fin3_forall_ne_iff {P : Fin 3 → Prop} (i : Fin 3) :
    (∀ j ≠ i, P j) ↔ P (otherIndices i).1 ∧ P (otherIndices i).2 := by
  refine ⟨fun h ↦ ⟨h _ (distinct_of_otherIndices i).1.symm,
    h _ (distinct_of_otherIndices i).2.1.symm⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem fin3_erase_eq_pair (i : Fin 3) :
    Finset.univ.erase i = {(otherIndices i).1, (otherIndices i).2} := by
  fin_cases i <;> ext x <;> fin_cases x <;> simp

theorem fin3_erase_eq_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Finset.univ.erase i = {j, k} := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try contradiction) <;> decide

private lemma continuous_coordLower_of_pos_w {a w : ℝ} (hw : 0 < w) :
    Continuous (coordLower a w) := by
  rcases lt_or_ge 0 a with ha | ha
  · refine (continuous_const.mul (continuous_lowerBranch.comp
      (continuous_const.sub continuous_id))).congr fun lam ↦ (coordLower_of_pos ha w lam).symm
  · exact (analyticOnNhd_coordLower_of_nonpos ha hw).continuousOn.comp_continuous continuous_id
      fun _ ↦ trivial

private lemma continuous_coordUpper (a w : ℝ) : Continuous (coordUpper a w) :=
  (continuous_const.mul (continuous_upperBranch.comp (continuous_const.sub continuous_id))).congr
    fun lam ↦ (coordUpper_def a w lam).symm

/-- Continuity of the all-lower branch sum $S_0$ on $\mathbb{R}$ when all weights are positive. -/
theorem continuous_allLowerSum {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) :
    Continuous (allLowerSum a w) := by
  have heq : allLowerSum a w = fun lam ↦ coordLower (a 0) (w 0) lam + coordLower (a 1) (w 1) lam +
      coordLower (a 2) (w 2) lam := funext fun lam ↦ by rw [allLowerSum_def, Fin.sum_univ_three]
  rw [heq]
  exact ((continuous_coordLower_of_pos_w (hw 0)).add
    (continuous_coordLower_of_pos_w (hw 1))).add (continuous_coordLower_of_pos_w (hw 2))

/-- Continuity of $G_i$ on $\mathbb{R}$ when complementary weights are positive. -/
theorem continuous_lowerComplementSum {a w : Fin 3 → ℝ} {i : Fin 3} (hw : ∀ j ≠ i, 0 < w j) :
    Continuous (lowerComplementSum a w i) := by
  have heq : lowerComplementSum a w i = fun lam ↦
      coordLower (a (otherIndices i).1) (w (otherIndices i).1) lam +
        coordLower (a (otherIndices i).2) (w (otherIndices i).2) lam :=
    funext fun lam ↦ by rw [lowerComplementSum_def, fin3_sum_erase_eq]
  rw [heq]
  exact (continuous_coordLower_of_pos_w (hw _ (distinct_of_otherIndices i).1.symm)).add
    (continuous_coordLower_of_pos_w (hw _ (distinct_of_otherIndices i).2.1.symm))

/-- Continuity of $S_i$ on $\mathbb{R}$ when complementary weights are positive. -/
theorem continuous_upperBranchSum {a w : Fin 3 → ℝ} {i : Fin 3} (hw : ∀ j ≠ i, 0 < w j) :
    Continuous (upperBranchSum a w i) := by
  rw [show upperBranchSum a w i = fun lam ↦
      coordUpper (a i) (w i) lam + lowerComplementSum a w i lam from
    funext (upperBranchSum_def a w i)]
  exact (continuous_coordUpper (a i) (w i)).add (continuous_lowerComplementSum hw)

/-- At the barrier $\eta_i$, $S_i(\eta_i) = S_0(\eta_i)$ whenever $a_i > 0$. -/
theorem upperBranchSum_coordBarrier {a w : Fin 3 → ℝ} {i : Fin 3} (ha : 0 < a i) :
    upperBranchSum a w i (coordBarrier (a i) (w i)) =
      allLowerSum a w (coordBarrier (a i) (w i)) := by
  rw [upperBranchSum_def, allLowerSum_def, lowerComplementSum_def,
    coordUpper_coordBarrier, ← coordLower_coordBarrier ha (w i)]
  exact Finset.add_sum_erase Finset.univ
    (fun r ↦ coordLower (a r) (w r) (coordBarrier (a i) (w i))) (Finset.mem_univ i)

/-- Derivative of $S_0$ on the lower-branch physical domain. -/
theorem hasDerivAt_allLowerSum {a w : Fin 3 → ℝ} {lam : ℝ} (hw : ∀ r, 0 < w r)
    (hlam : ∀ r, 0 < a r → lam < coordBarrier (a r) (w r)) :
    HasDerivAt (allLowerSum a w) (∑ r : Fin 3, coordSlopeLower (a r) (w r) lam) lam := by
  rw [show allLowerSum a w = fun x ↦ ∑ r : Fin 3, coordLower (a r) (w r) x from
    funext (allLowerSum_def a w)]
  exact HasDerivAt.fun_sum fun r _ ↦ hasDerivAt_coordLower (hw r) (hlam r)

/-- Derivative of $G_i$ on the complementary lower domain. -/
theorem hasDerivAt_lowerComplementSum {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hw : ∀ j ≠ i, 0 < w j) (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    HasDerivAt (lowerComplementSum a w i)
      (∑ j ∈ Finset.univ.erase i, coordSlopeLower (a j) (w j) lam) lam := by
  rw [show lowerComplementSum a w i = fun x ↦
      ∑ j ∈ Finset.univ.erase i, coordLower (a j) (w j) x from
    funext (lowerComplementSum_def a w i)]
  exact HasDerivAt.fun_sum fun j hj ↦
    hasDerivAt_coordLower (hw j (Finset.mem_erase.mp hj).1) (hlam j (Finset.mem_erase.mp hj).1)

private lemma isOpen_lowerComplementDomain (a w : Fin 3 → ℝ) (i : Fin 3) :
    IsOpen { lam : ℝ | ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) } := by
  rw [show { lam : ℝ | ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) } =
      ⋂ j ∈ Finset.univ.erase i, if 0 < a j then Iio (coordBarrier (a j) (w j)) else univ by
    ext lam; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase]
    exact ⟨fun h j hj ↦ by split_ifs with ha; exacts [h j hj.1 ha, trivial],
      fun h j hji ha ↦ by
        have hj := h j ⟨hji, Finset.mem_univ j⟩; simp only [ha, ↓reduceIte] at hj; exact hj⟩]
  refine isOpen_biInter_finset fun j _ ↦ ?_
  split_ifs <;> [exact isOpen_Iio; exact isOpen_univ]

/-- Second derivative $G_i''(\lambda) = \sum_{j \ne i} \rho_j^-(\lambda) z_j^-(\lambda)^2$ on
the complementary lower domain. -/
theorem hasDerivAt_deriv_lowerComplementSum {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hw : ∀ j ≠ i, 0 < w j) (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    HasDerivAt (deriv (lowerComplementSum a w i))
      (∑ j ∈ Finset.univ.erase i,
        coordSlopeLower (a j) (w j) lam * coordZLower (a j) (w j) lam ^ 2) lam := by
  have hev : deriv (lowerComplementSum a w i) =ᶠ[𝓝 lam]
      fun x ↦ ∑ j ∈ Finset.univ.erase i, coordSlopeLower (a j) (w j) x := by
    filter_upwards [(isOpen_lowerComplementDomain a w i).mem_nhds hlam] with x hx
    exact (hasDerivAt_lowerComplementSum hw hx).deriv
  exact (HasDerivAt.fun_sum fun j hj ↦ hasDerivAt_coordSlopeLower
    (hw j (Finset.mem_erase.mp hj).1) (hlam j (Finset.mem_erase.mp hj).1)).congr_of_eventuallyEq hev

/-- Strict positivity of $G_i'(\lambda)$ on the complementary lower domain. -/
theorem deriv_lowerComplementSum_pos {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hw : ∀ j ≠ i, 0 < w j) (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    0 < deriv (lowerComplementSum a w i) lam := by
  rw [(hasDerivAt_lowerComplementSum hw hlam).deriv]
  exact Finset.sum_pos (fun j hj ↦ coordSlopeLower_pos
    (hw j (Finset.mem_erase.mp hj).1) (hlam j (Finset.mem_erase.mp hj).1))
    ⟨(otherIndices i).1, Finset.mem_erase.mpr
      ⟨(distinct_of_otherIndices i).1.symm, Finset.mem_univ _⟩⟩

/-- Strict positivity of $G_i''(\lambda)$ on the complementary lower domain. -/
theorem deriv_deriv_lowerComplementSum_pos {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hw : ∀ j ≠ i, 0 < w j) (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    0 < deriv (deriv (lowerComplementSum a w i)) lam := by
  rw [(hasDerivAt_deriv_lowerComplementSum hw hlam).deriv]
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨(otherIndices i).1, Finset.mem_erase.mpr
    ⟨(distinct_of_otherIndices i).1.symm, Finset.mem_univ _⟩⟩
  have hji := (Finset.mem_erase.mp hj).1
  exact mul_pos (coordSlopeLower_pos (hw j hji) (hlam j hji))
    (sq_pos_of_pos (coordZLower_pos (hw j hji) (hlam j hji)))

/-- Strict monotonicity of $G_i'$ on the complementary lower domain. -/
theorem strictMonoOn_deriv_lowerComplementSum {a w : Fin 3 → ℝ} {i : Fin 3}
    (hw : ∀ j ≠ i, 0 < w j) :
    StrictMonoOn (deriv (lowerComplementSum a w i))
      { lam : ℝ | ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) } := by
  have hord : Set.OrdConnected
      { lam : ℝ | ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) } :=
    ordConnected_iff.mpr fun _ _ _ hy _ _ hz j hji haj ↦ hz.2.trans_lt (hy j hji haj)
  exact strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr hord) (fun x hx ↦
    (hasDerivAt_deriv_lowerComplementSum hw hx).continuousAt.continuousWithinAt) fun _ hx ↦
    deriv_deriv_lowerComplementSum_pos hw (interior_subset hx)

/-- Derivative of $S_i$ on its physical domain. -/
theorem hasDerivAt_upperBranchSum {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlami : lam < coordBarrier (a i) (w i))
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    HasDerivAt (upperBranchSum a w i)
      (coordSlopeUpper (a i) (w i) lam + deriv (lowerComplementSum a w i) lam) lam := by
  rw [show upperBranchSum a w i = fun x ↦ coordUpper (a i) (w i) x + lowerComplementSum a w i x
    from funext (upperBranchSum_def a w i), (hasDerivAt_lowerComplementSum hw hlam).deriv]
  exact (hasDerivAt_coordUpper hai hlami).add (hasDerivAt_lowerComplementSum hw hlam)

/-- Second derivative of $S_i$ on its physical domain. -/
theorem hasDerivAt_deriv_upperBranchSum {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlami : lam < coordBarrier (a i) (w i))
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    HasDerivAt (deriv (upperBranchSum a w i))
      (coordSlopeUpper (a i) (w i) lam * coordZUpper (a i) (w i) lam ^ 2 +
        deriv (deriv (lowerComplementSum a w i)) lam) lam := by
  have hU : IsOpen ({ lam : ℝ | lam < coordBarrier (a i) (w i) } ∩
      { lam : ℝ | ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) }) :=
    isOpen_Iio.inter (isOpen_lowerComplementDomain a w i)
  have hev : deriv (upperBranchSum a w i) =ᶠ[𝓝 lam]
      fun x ↦ coordSlopeUpper (a i) (w i) x + deriv (lowerComplementSum a w i) x := by
    filter_upwards [hU.mem_nhds ⟨hlami, hlam⟩] with x hx
    exact (hasDerivAt_upperBranchSum hai hw hx.1 hx.2).deriv
  rw [(hasDerivAt_deriv_lowerComplementSum hw hlam).deriv]
  exact ((hasDerivAt_coordSlopeUpper hai hlami).fun_add
    (hasDerivAt_deriv_lowerComplementSum hw hlam)).congr_of_eventuallyEq hev

/-- Strict monotonicity of $S_0$ on
$\{ \lambda \mid \forall r,\, a_r > 0 \implies \lambda \le \eta_r \}$. -/
theorem strictMonoOn_allLowerSum {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) :
    StrictMonoOn (allLowerSum a w)
      { lam : ℝ | ∀ r, 0 < a r → lam ≤ coordBarrier (a r) (w r) } := by
  let D : Set ℝ := { lam : ℝ | ∀ r, 0 < a r → lam ≤ coordBarrier (a r) (w r) }
  have hord : D.OrdConnected :=
    ordConnected_iff.mpr fun _ _ _ hy _ _ hz r har ↦ hz.2.trans (hy r har)
  refine strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr hord)
    (continuous_allLowerSum hw).continuousOn fun x hx ↦ ?_
  have hx_lt : ∀ r, 0 < a r → x < coordBarrier (a r) (w r) := fun r har ↦ by
    obtain ⟨u, v, hxuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
    have hv' : (x + v) / 2 ∈ D := huv ⟨by linarith [hxuv.1, hxuv.2], by linarith [hxuv.2]⟩
    linarith [hv' r har, hxuv.2]
  rw [(hasDerivAt_allLowerSum hw hx_lt).deriv]
  exact Finset.sum_pos (fun r _ ↦ coordSlopeLower_pos (hw r) (hx_lt r)) Finset.univ_nonempty

/-- The all-lower branch sum $S_0$ takes the value $1$ at most once on its physical domain. -/
theorem allLowerSum_eq_one_subsingleton {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) :
    { lam : ℝ | (∀ r, 0 < a r → lam ≤ coordBarrier (a r) (w r)) ∧
      allLowerSum a w lam = 1 }.Subsingleton := fun _ hx _ hy ↦
  (strictMonoOn_allLowerSum hw).injOn hx.1 hy.1 (hx.2.trans hy.2.symm)

end BasicBranchProperties

/-! ### 2. Fold domain, stationary-point characterization, and endpoint limits -/

section FoldCurveCalculus

/-- As $\lambda \to -\infty$, $S_0(\lambda) \to 0$. -/
theorem tendsto_allLowerSum_atBot {a w : Fin 3 → ℝ} (hw : ∀ r, 0 < w r) :
    Tendsto (allLowerSum a w) atBot (𝓝 0) := by
  have h000 : (0 : ℝ) + 0 + 0 = 0 := by norm_num
  rw [← h000]
  exact (((tendsto_coordLower_atBot (a := a 0) (hw 0)).add
    (tendsto_coordLower_atBot (a := a 1) (hw 1))).add
    (tendsto_coordLower_atBot (a := a 2) (hw 2))).congr fun lam ↦ by
      simp [allLowerSum_def, Fin.sum_univ_three]

/-- As $\lambda \to -\infty$, $G_i'(\lambda) \to 0$. -/
theorem tendsto_deriv_lowerComplementSum_atBot {a w : Fin 3 → ℝ} {i : Fin 3}
    (hw : ∀ j ≠ i, 0 < w j) :
    Tendsto (deriv (lowerComplementSum a w i)) atBot (𝓝 0) := by
  obtain ⟨hij1, hij2, _⟩ := distinct_of_otherIndices i
  have hlim : Tendsto (fun lam ↦ coordSlopeLower (a (otherIndices i).1) (w (otherIndices i).1) lam +
      coordSlopeLower (a (otherIndices i).2) (w (otherIndices i).2) lam) atBot (𝓝 0) := by
    simpa using (tendsto_coordSlopeLower_atBot (hw _ hij1.symm)).add
      (tendsto_coordSlopeLower_atBot (hw _ hij2.symm))
  let b1 := coordBarrier (a (otherIndices i).1) (w (otherIndices i).1)
  let b2 := coordBarrier (a (otherIndices i).2) (w (otherIndices i).2)
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (min b1 b2)] with lam hlam
  have hdom : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) := (fin3_forall_ne_iff i).mpr
    ⟨fun _ ↦ hlam.trans_le (min_le_left b1 b2), fun _ ↦ hlam.trans_le (min_le_right b1 b2)⟩
  rw [(hasDerivAt_lowerComplementSum hw hdom).deriv, fin3_sum_erase_eq]

/-- As $\lambda \to -\infty$, $S_i'(\lambda) \to -a_i^{-1}$ for $a_i > 0$. -/
theorem tendsto_deriv_upperBranchSum_atBot {a w : Fin 3 → ℝ} {i : Fin 3}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j) :
    Tendsto (deriv (upperBranchSum a w i)) atBot (𝓝 (-(a i)⁻¹)) := by
  have hlim : Tendsto (fun lam ↦ coordSlopeUpper (a i) (w i) lam +
      deriv (lowerComplementSum a w i) lam) atBot (𝓝 (-(a i)⁻¹)) := by
    simpa using (tendsto_coordSlopeUpper_atBot hai (w i)).add
      (tendsto_deriv_lowerComplementSum_atBot hw)
  let b1 := coordBarrier (a (otherIndices i).1) (w (otherIndices i).1)
  let b2 := coordBarrier (a (otherIndices i).2) (w (otherIndices i).2)
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (min (coordBarrier (a i) (w i)) (min b1 b2))] with lam hlam
  have hlami : lam < coordBarrier (a i) (w i) := hlam.trans_le (min_le_left _ _)
  have hdom : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) := (fin3_forall_ne_iff i).mpr
    ⟨fun _ ↦ hlam.trans_le ((min_le_right _ _).trans (min_le_left b1 b2)),
      fun _ ↦ hlam.trans_le ((min_le_right _ _).trans (min_le_right b1 b2))⟩
  exact ((hasDerivAt_upperBranchSum hai hw hlami hdom).deriv).symm

theorem pair_dom_of_mem_erase {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (herase : Finset.univ.erase i = {j, k}) {lam : ℝ}
    (hlamj : lam < coordBarrier (a j) (w j))
    (hlamk : 0 < a k → lam < coordBarrier (a k) (w k)) :
    ∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r) := fun r hri har ↦ by
  have hr : r ∈ ({j, k} : Finset (Fin 3)) :=
    herase ▸ Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
  rcases Finset.mem_insert.mp hr with rfl | hrk
  · exact hlamj
  · rw [Finset.mem_singleton.mp hrk] at har ⊢; exact hlamk har

/-- When complementary coordinate $j \ne i$ has $a_j > 0$ and the other complementary coordinate
$k$ satisfies $a_k > 0 \implies \eta_j < \eta_k$, $G_i'(\lambda) \to +\infty$ as
$\lambda \to \eta_j^-$. -/
theorem tendsto_deriv_lowerComplementSum_nhdsLT {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : ∀ r ≠ i, 0 < w r)
    (haj : 0 < a j) (hk : 0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k)) :
    Tendsto (deriv (lowerComplementSum a w i)) (𝓝[<] (coordBarrier (a j) (w j))) atTop := by
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hdom_nhds : { lam : ℝ | lam < coordBarrier (a j) (w j) ∧
      (0 < a k → lam < coordBarrier (a k) (w k)) } ∈ 𝓝[<] (coordBarrier (a j) (w j)) := by
    rcases lt_or_ge 0 (a k) with hak | hak
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (hk hak))] with lam h1 h2 using ⟨h1, fun _ ↦ h2⟩
    · filter_upwards [self_mem_nhdsWithin] with lam h1 using ⟨h1, fun h ↦ (hak.not_gt h).elim⟩
  have hcont_k : ContinuousAt (coordSlopeLower (a k) (w k)) (coordBarrier (a j) (w j)) := by
    rcases lt_or_ge 0 (a k) with hak | hak
    · exact (hasDerivAt_coordSlopeLower_of_pos hak (hk hak)).continuousAt
    · exact (hasDerivAt_coordSlopeLower_of_nonpos hak (hw k hik.symm) _).continuousAt
  refine ((tendsto_coordSlopeLower_nhdsLT_coordBarrier haj (w j)).atTop_add
    (hcont_k.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [hdom_nhds] with lam ⟨hlamj, hlamk⟩
  rw [(hasDerivAt_lowerComplementSum hw (pair_dom_of_mem_erase herase hlamj hlamk)).deriv,
    herase, Finset.sum_pair hjk]

/-- On $(-\infty, \eta_j)$ where $j \ne i$ is the smallest positive complementary barrier, the
fold domain $\{ \lambda < \eta_j \mid a_i^{-1} < G_i'(\lambda) \}$ equals an open interval
$(\lambda_{\min}, \eta_j)$ with $G_i'(\lambda_{\min}) = a_i^{-1}$. -/
theorem exists_foldDomain_eq_Ioo {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hai : 0 < a i) (hw : ∀ r ≠ i, 0 < w r)
    (haj : 0 < a j) (hk : 0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k)) :
    ∃ lamMin < coordBarrier (a j) (w j),
      deriv (lowerComplementSum a w i) lamMin = (a i)⁻¹ ∧
      { lam : ℝ | lam < coordBarrier (a j) (w j) ∧
        (a i)⁻¹ < deriv (lowerComplementSum a w i) lam } =
        Ioo lamMin (coordBarrier (a j) (w j)) := by
  let ηj := coordBarrier (a j) (w j)
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hsub : Iio ηj ⊆ { lam : ℝ | ∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r) } :=
    fun _ hlam ↦ pair_dom_of_mem_erase herase hlam fun har ↦ hlam.trans (hk har)
  have hmono : StrictMonoOn (deriv (lowerComplementSum a w i)) (Iio ηj) :=
    (strictMonoOn_deriv_lowerComplementSum hw).mono hsub
  have hcont : ContinuousOn (deriv (lowerComplementSum a w i)) (Iio ηj) := fun x hx ↦
    (hasDerivAt_deriv_lowerComplementSum hw (hsub hx)).continuousAt.continuousWithinAt
  have hbot := tendsto_deriv_lowerComplementSum_atBot (a := a) hw
  have htop := tendsto_deriv_lowerComplementSum_nhdsLT hij hik hjk hw haj hk
  obtain ⟨u, hu_lt_ηj, hu_val⟩ := ((eventually_lt_atBot ηj).and
    (hbot.eventually (Iio_mem_nhds (inv_pos.mpr hai)))).exists
  obtain ⟨v, hvIoo, hv_val⟩ := (nhdsLT_neBot ηj).nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsLT hu_lt_ηj) (htop.eventually_gt_atTop (a i)⁻¹))
  obtain ⟨lamMin, hIcc, heq⟩ := intermediate_value_Icc hvIoo.1.le
    (hcont.mono fun _ hx ↦ hx.2.trans_lt hvIoo.2) ⟨hu_val.le, hv_val.le⟩
  have hlt : lamMin < ηj := hIcc.2.trans_lt hvIoo.2
  refine ⟨lamMin, hlt, heq, ?_⟩
  ext lam; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨hlam_η, hgt⟩ ↦ ⟨?_, hlam_η⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, heq ▸ hmono hlt h2 h1⟩⟩
  by_contra! hle
  exact hgt.not_ge (heq ▸ hmono.monotoneOn hlam_η hlt hle)

/-- If $G_i'(\lambda) \le a_i^{-1}$ on the physical domain of $S_i$, then $S_i'(\lambda) < 0$. -/
theorem deriv_upperBranchSum_neg_of_le {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlami : lam < coordBarrier (a i) (w i))
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j))
    (hle : deriv (lowerComplementSum a w i) lam ≤ (a i)⁻¹) :
    deriv (upperBranchSum a w i) lam < 0 := by
  rw [(hasDerivAt_upperBranchSum hai hw hlami hlam).deriv, coordSlopeUpper_eq hai hlami]
  have hu : 1 < upperBranch (coordBarrier (a i) (w i) - lam) :=
    one_lt_upperBranch (sub_pos.mpr hlami)
  have hquot : 1 < upperBranch (coordBarrier (a i) (w i) - lam) /
      (upperBranch (coordBarrier (a i) (w i) - lam) - 1) :=
    (one_lt_div (sub_pos.mpr hu)).mpr (by linarith)
  linarith [lt_mul_of_one_lt_right (inv_pos.mpr hai) hquot]

/-- Whenever $a_i^{-1} < G_i'(\lambda)$ and $a_i > 0$, $\lambda < B_i(\lambda)$. -/
theorem lt_foldCurve {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ} (hai : 0 < a i)
    (hgt : (a i)⁻¹ < deriv (lowerComplementSum a w i) lam) :
    lam < foldCurve a w i lam := by
  rw [foldCurve_def]
  have hα : 0 < (a i)⁻¹ := inv_pos.mpr hai
  have hU1 : 1 < deriv (lowerComplementSum a w i) lam /
      (deriv (lowerComplementSum a w i) lam - (a i)⁻¹) :=
    (one_lt_div (sub_pos.mpr hgt)).mpr (by linarith)
  linarith [branchPsi_pos_of_ne_one (zero_lt_one.trans hU1) hU1.ne']

/-- **Stationary-point fold equivalence**: on the complementary lower domain,
$\lambda < \eta_i \wedge S_i'(\lambda) = 0$ holds iff $a_i^{-1} < G_i'(\lambda)$ and
$B_i(\lambda) = \eta_i$. -/
theorem deriv_upperBranchSum_eq_zero_iff_foldCurve {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j)) :
    (lam < coordBarrier (a i) (w i) ∧ deriv (upperBranchSum a w i) lam = 0) ↔
      ((a i)⁻¹ < deriv (lowerComplementSum a w i) lam ∧
        foldCurve a w i lam = coordBarrier (a i) (w i)) := by
  set α : ℝ := (a i)⁻¹ with hα_def
  have hα : 0 < α := inv_pos.mpr hai
  refine ⟨fun ⟨hlami, h0⟩ ↦ ?_, fun ⟨hgt, hB⟩ ↦ ?_⟩
  · have hgt : α < deriv (lowerComplementSum a w i) lam := by
      by_contra! hle; exact (deriv_upperBranchSum_neg_of_le hai hw hlami hlam hle).ne h0
    refine ⟨hgt, ?_⟩
    rw [(hasDerivAt_upperBranchSum hai hw hlami hlam).deriv, coordSlopeUpper_eq hai hlami,
      ← hα_def] at h0
    set U := upperBranch (coordBarrier (a i) (w i) - lam)
    have hU_ne : U - 1 ≠ 0 := (sub_pos.mpr (one_lt_upperBranch (sub_pos.mpr hlami))).ne'
    have hU_eq : U = deriv (lowerComplementSum a w i) lam /
        (deriv (lowerComplementSum a w i) lam - α) := by
      have hdiv : α * (U / (U - 1)) = deriv (lowerComplementSum a w i) lam := by linarith
      have hmul : deriv (lowerComplementSum a w i) lam * (U - 1) = α * U := by
        rw [← hdiv]; field_simp [hU_ne]
      rw [eq_div_iff (sub_pos.mpr hgt).ne']; linarith
    rw [foldCurve_def, ← hα_def, ← hU_eq, branchPsi_upperBranch (sub_pos.mpr hlami).le]; ring
  · have hlami : lam < coordBarrier (a i) (w i) := hB ▸ lt_foldCurve hai hgt
    refine ⟨hlami, ?_⟩
    rw [(hasDerivAt_upperBranchSum hai hw hlami hlam).deriv, coordSlopeUpper_eq hai hlami, ← hα_def]
    set G1 := deriv (lowerComplementSum a w i) lam
    set U_B := G1 / (G1 - α)
    have hden : 0 < G1 - α := sub_pos.mpr hgt
    have hUB1 : 1 < U_B := (one_lt_div hden).mpr (by linarith)
    have hpsi_eq : coordBarrier (a i) (w i) - lam = branchPsi U_B := by
      rw [← hB, foldCurve_def, ← hα_def]; change lam + branchPsi U_B - lam = _; ring
    rw [hpsi_eq, upperBranch_branchPsi hUB1.le, show U_B - 1 = α / (G1 - α) by
      dsimp only [U_B]; field_simp [hden.ne']; ring]
    dsimp only [U_B]; field_simp [hden.ne', hα.ne']; ring

/-- At any stationary point of $S_i$ on its physical domain, $S_i(\lambda)$ equals
`foldCriticalHeight a w i lam`. -/
theorem upperBranchSum_eq_foldCriticalHeight_of_deriv_eq_zero {a w : Fin 3 → ℝ} {i : Fin 3}
    {lam : ℝ} (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlami : lam < coordBarrier (a i) (w i))
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j))
    (h0 : deriv (upperBranchSum a w i) lam = 0) :
    upperBranchSum a w i lam = foldCriticalHeight a w i lam := by
  obtain ⟨hgt, hB⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve hai hw hlam).mp ⟨hlami, h0⟩
  set U_B := deriv (lowerComplementSum a w i) lam /
    (deriv (lowerComplementSum a w i) lam - (a i)⁻¹)
  have hUB1 : 1 < U_B := (one_lt_div (sub_pos.mpr hgt)).mpr (by linarith [inv_pos.mpr hai])
  have hpsi : coordBarrier (a i) (w i) - lam = branchPsi U_B := by rw [← hB, foldCurve_def]; ring
  rw [upperBranchSum_def, foldCriticalHeight_def, coordUpper_def, hpsi,
    upperBranch_branchPsi hUB1.le, add_comm]

/-- Derivative of the fold curve $B_i$ on the fold domain:
$B_i' = 1 - a_i^{-2} G_i'' / (G_i' (G_i' - a_i^{-1})^2)$. -/
theorem hasDerivAt_foldCurve {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j))
    (hgt : (a i)⁻¹ < deriv (lowerComplementSum a w i) lam) :
    HasDerivAt (foldCurve a w i)
      (1 - ((a i)⁻¹) ^ 2 * deriv (deriv (lowerComplementSum a w i)) lam /
        (deriv (lowerComplementSum a w i) lam *
          (deriv (lowerComplementSum a w i) lam - (a i)⁻¹) ^ 2)) lam := by
  set α : ℝ := (a i)⁻¹
  have hα : 0 < α := inv_pos.mpr hai
  set G1 := deriv (lowerComplementSum a w i) lam
  set G2 := deriv (deriv (lowerComplementSum a w i)) lam
  have hG1_pos : 0 < G1 := hα.trans hgt
  have hden_pos : 0 < G1 - α := sub_pos.mpr hgt
  have hG1_der : HasDerivAt (deriv (lowerComplementSum a w i)) G2 lam :=
    (hasDerivAt_deriv_lowerComplementSum hw hlam).differentiableAt.hasDerivAt
  have hUB_der : HasDerivAt
      (fun x ↦ deriv (lowerComplementSum a w i) x / (deriv (lowerComplementSum a w i) x - α))
      (-(α * G2) / (G1 - α) ^ 2) lam :=
    (hG1_der.div (hG1_der.sub_const α) hden_pos.ne').congr_deriv (by ring)
  have hpsi_der := (hasDerivAt_branchPsi (div_pos hG1_pos hden_pos).ne').comp lam hUB_der
  rw [show foldCurve a w i = fun x ↦ x + branchPsi
      (deriv (lowerComplementSum a w i) x / (deriv (lowerComplementSum a w i) x - α)) from
    funext (foldCurve_def a w i)]
  refine ((hasDerivAt_id lam).fun_add hpsi_der).congr_deriv ?_
  field_simp [hG1_pos.ne', hden_pos.ne']; ring

/-- **Fold-curve derivative sign law**: on the fold domain, the sign of $B_i'(\lambda)$ coincides
with the sign of $K_i(\lambda) - a_i^{-1}$. -/
theorem deriv_foldCurve_sign_iff {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j))
    (hgt : (a i)⁻¹ < deriv (lowerComplementSum a w i) lam) :
    DifferentiableAt ℝ (foldCurve a w i) lam ∧
      (0 < deriv (foldCurve a w i) lam ↔ (a i)⁻¹ < branchCurvatureK a w i lam) ∧
      (deriv (foldCurve a w i) lam = 0 ↔ branchCurvatureK a w i lam = (a i)⁻¹) ∧
      (deriv (foldCurve a w i) lam < 0 ↔ branchCurvatureK a w i lam < (a i)⁻¹) := by
  have hder := hasDerivAt_foldCurve hai hw hlam hgt
  set α : ℝ := (a i)⁻¹
  have hα : 0 < α := inv_pos.mpr hai
  set G1 := deriv (lowerComplementSum a w i) lam
  set G2 := deriv (deriv (lowerComplementSum a w i)) lam
  have hG1 : 0 < G1 := hα.trans hgt
  have hG2 : 0 < G2 := deriv_deriv_lowerComplementSum_pos hw hlam
  have hden : 0 < G1 - α := sub_pos.mpr hgt
  set r := √(G2 / G1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hG2 hG1)
  have hr_sq : r ^ 2 = G2 / G1 := Real.sq_sqrt (div_pos hG2 hG1).le
  have h1r : 0 < 1 + r := by linarith
  have hB' : deriv (foldCurve a w i) lam =
      ((G1 - α * (1 + r)) * (G1 - α * (1 - r))) / (G1 - α) ^ 2 := by
    rw [hder.deriv, show α ^ 2 * G2 / (G1 * (G1 - α) ^ 2) = (α * r) ^ 2 / (G1 - α) ^ 2 by
      rw [mul_pow, hr_sq]; field_simp [hG1.ne', hden.ne']]
    field_simp [hden.ne']; ring
  have hfac2_pos : 0 < G1 - α * (1 - r) := by nlinarith
  have hpos_den : 0 < (G1 - α) ^ 2 := sq_pos_of_pos hden
  have hK_diff : branchCurvatureK a w i lam - α = (G1 - α * (1 + r)) / (1 + r) := by
    rw [branchCurvatureK_def]; change G1 / (1 + r) - α = _; field_simp [h1r.ne']
  refine ⟨hder.differentiableAt, ?_, ?_, ?_⟩
  · rw [hB', div_pos_iff_of_pos_right hpos_den, mul_pos_iff_of_pos_right hfac2_pos,
      ← sub_pos (b := α), hK_diff, div_pos_iff_of_pos_right h1r]
  · rw [hB', div_eq_zero_iff, or_iff_left hpos_den.ne', mul_eq_zero, or_iff_left hfac2_pos.ne',
      ← sub_eq_zero (b := α), hK_diff, div_eq_zero_iff, or_iff_left h1r.ne']
  · rw [hB', div_neg_iff, or_iff_right (not_and_of_not_right _ hpos_den.not_gt),
      and_iff_left hpos_den]
    refine ⟨fun hneg ↦ ?_, fun hlt_K ↦ ?_⟩
    · have h1 : G1 - α * (1 + r) < 0 := by nlinarith [hfac2_pos]
      have h2 : branchCurvatureK a w i lam - α < 0 := hK_diff ▸ div_neg_of_neg_of_pos h1 h1r
      linarith
    · have h2 : (G1 - α * (1 + r)) / (1 + r) < 0 := hK_diff ▸ sub_neg.mpr hlt_K
      have h1 : G1 - α * (1 + r) < 0 := by
        by_contra! hnn; exact h2.not_ge (div_nonneg hnn h1r.le)
      exact mul_neg_of_neg_of_pos h1 hfac2_pos

/-- **Critical-height derivative identity**:
$\frac{d}{d\lambda}[G_i + a_i^{-1} G_i' / (G_i' - a_i^{-1})] = G_i'(\lambda) B_i'(\lambda)$. -/
theorem hasDerivAt_foldCriticalHeight {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hlam : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j))
    (hgt : (a i)⁻¹ < deriv (lowerComplementSum a w i) lam) :
    HasDerivAt (foldCriticalHeight a w i)
      (deriv (lowerComplementSum a w i) lam * deriv (foldCurve a w i) lam) lam := by
  set α : ℝ := (a i)⁻¹ with hα_def
  have hα : 0 < α := inv_pos.mpr hai
  set G1 := deriv (lowerComplementSum a w i) lam
  set G2 := deriv (deriv (lowerComplementSum a w i)) lam
  have hG1_pos : 0 < G1 := hα.trans hgt
  have hden_pos : 0 < G1 - α := sub_pos.mpr hgt
  have hG_der : HasDerivAt (lowerComplementSum a w i) G1 lam :=
    (hasDerivAt_lowerComplementSum hw hlam).differentiableAt.hasDerivAt
  have hG1_der : HasDerivAt (deriv (lowerComplementSum a w i)) G2 lam :=
    (hasDerivAt_deriv_lowerComplementSum hw hlam).differentiableAt.hasDerivAt
  have hUB_der : HasDerivAt
      (fun x ↦ deriv (lowerComplementSum a w i) x / (deriv (lowerComplementSum a w i) x - α))
      (-(α * G2) / (G1 - α) ^ 2) lam :=
    (hG1_der.div (hG1_der.sub_const α) hden_pos.ne').congr_deriv (by ring)
  rw [show foldCriticalHeight a w i = fun x ↦ lowerComplementSum a w i x + α *
      (deriv (lowerComplementSum a w i) x / (deriv (lowerComplementSum a w i) x - α)) from
    funext (foldCriticalHeight_def a w i), (hasDerivAt_foldCurve hai hw hlam hgt).deriv, ← hα_def]
  refine (hG_der.fun_add (hUB_der.const_mul α)).congr_deriv ?_
  change G1 + α * (-(α * G2) / (G1 - α) ^ 2) = G1 * (1 - α ^ 2 * G2 / (G1 * (G1 - α) ^ 2))
  field_simp [hG1_pos.ne', hden_pos.ne']; ring

/-- Left-endpoint blowup $B_i(\lambda) \to +\infty$ as $\lambda \downarrow \lambda_{\min}$ where
$G_i'(\lambda_{\min}) = a_i^{-1}$. -/
theorem tendsto_foldCurve_nhdsGT_lamMin {a w : Fin 3 → ℝ} {i : Fin 3} {lamMin : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hdom : ∀ j ≠ i, 0 < a j → lamMin < coordBarrier (a j) (w j))
    (heq : deriv (lowerComplementSum a w i) lamMin = (a i)⁻¹) :
    Tendsto (foldCurve a w i) (𝓝[>] lamMin) atTop := by
  have hα : 0 < (a i)⁻¹ := inv_pos.mpr hai
  have hcont : ContinuousAt (deriv (lowerComplementSum a w i)) lamMin :=
    (hasDerivAt_deriv_lowerComplementSum hw hdom).continuousAt
  have hmono := strictMonoOn_deriv_lowerComplementSum (a := a) (i := i) hw
  have hsub_zero : Tendsto (fun lam ↦ deriv (lowerComplementSum a w i) lam - (a i)⁻¹)
      (𝓝[>] lamMin) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← sub_eq_zero.mpr heq]
      exact ((hcont.sub (continuousAt_const (y := (a i)⁻¹))).tendsto.mono_left
        nhdsWithin_le_nhds).congr fun _ ↦ rfl
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lowerComplementDomain a w i).mem_nhds hdom)] with lam hgt hlam
      exact sub_pos.mpr (heq ▸ hmono hdom hlam hgt)
  have hUB_top : Tendsto (fun lam ↦ deriv (lowerComplementSum a w i) lam /
      (deriv (lowerComplementSum a w i) lam - (a i)⁻¹)) (𝓝[>] lamMin) atTop :=
    (heq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hα
      (tendsto_inv_nhdsGT_zero.comp hsub_zero) |>.congr fun _ ↦ (div_eq_mul_inv _ _).symm
  exact ((continuous_id.tendsto lamMin).mono_left nhdsWithin_le_nhds).add_atTop
    (tendsto_branchPsi_atTop.comp hUB_top) |>.congr fun lam ↦ (foldCurve_def a w i lam).symm

/-- At $\lambda_{\min}$ where $G_i'(\lambda_{\min}) = a_i^{-1}$,
$K_i(\lambda_{\min}) < a_i^{-1}$. -/
theorem branchCurvatureK_lt_at_lamMin {a w : Fin 3 → ℝ} {i : Fin 3} {lamMin : ℝ}
    (hai : 0 < a i) (hw : ∀ j ≠ i, 0 < w j)
    (hdom : ∀ j ≠ i, 0 < a j → lamMin < coordBarrier (a j) (w j))
    (heq : deriv (lowerComplementSum a w i) lamMin = (a i)⁻¹) :
    branchCurvatureK a w i lamMin < (a i)⁻¹ := by
  have hα : 0 < (a i)⁻¹ := inv_pos.mpr hai
  rw [branchCurvatureK_def, heq]
  have hr := Real.sqrt_pos.mpr (div_pos (deriv_deriv_lowerComplementSum_pos hw hdom) hα)
  exact div_lt_self hα (by linarith)

theorem tendsto_quot_sub_const_one {g : ℝ → ℝ} {l : Filter ℝ} (hg : Tendsto g l atTop)
    (c : ℝ) : Tendsto (fun x ↦ g x / (g x - c)) l (𝓝 1) := by
  have hz : Tendsto (fun x ↦ c * (g x)⁻¹) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hg)
  have h1 : Tendsto (fun x ↦ (1 - c * (g x)⁻¹)⁻¹) l (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).inv₀ (by norm_num)
  refine h1.congr' ?_
  filter_upwards [hg.eventually_gt_atTop (max 1 c)] with x hx
  have hg_pos : 0 < g x := zero_lt_one.trans ((le_max_left _ _).trans_lt hx)
  have hden_ne : g x - c ≠ 0 := (sub_pos.mpr ((le_max_right _ _).trans_lt hx)).ne'
  field_simp [hg_pos.ne', hden_ne]

/-- Right-endpoint limits: if $j \ne i$ has $a_j > 0$ and the other complementary coordinate $k$
satisfies $a_k > 0 \implies \eta_j < \eta_k$, then $B_i(\lambda) \to \eta_j$ and
$K_i(\lambda) \to a_j^{-1}$ as $\lambda \to \eta_j^-$. -/
theorem tendsto_foldCurve_and_branchCurvatureK_nhdsLT {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : ∀ r ≠ i, 0 < w r)
    (haj : 0 < a j) (hk : 0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k)) :
    Tendsto (foldCurve a w i) (𝓝[<] (coordBarrier (a j) (w j))) (𝓝 (coordBarrier (a j) (w j))) ∧
      Tendsto (branchCurvatureK a w i) (𝓝[<] (coordBarrier (a j) (w j))) (𝓝 (a j)⁻¹) := by
  let ηj := coordBarrier (a j) (w j)
  have hαj : 0 < (a j)⁻¹ := inv_pos.mpr haj
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hUB_one := tendsto_quot_sub_const_one
    (tendsto_deriv_lowerComplementSum_nhdsLT hij hik hjk hw haj hk) (a i)⁻¹
  have hB_lim : Tendsto (foldCurve a w i) (𝓝[<] ηj) (𝓝 ηj) := by
    have hpsi : Tendsto (fun lam ↦ branchPsi (deriv (lowerComplementSum a w i) lam /
        (deriv (lowerComplementSum a w i) lam - (a i)⁻¹))) (𝓝[<] ηj) (𝓝 0) := by
      rw [← branchPsi_one]
      exact (((analyticAt_branchPsi zero_lt_one).continuousAt.tendsto).comp hUB_one).congr
        fun _ ↦ rfl
    simpa [add_zero] using
      (((continuous_id.tendsto ηj).mono_left nhdsWithin_le_nhds).add hpsi).congr
        fun lam ↦ (foldCurve_def a w i lam).symm
  refine ⟨hB_lim, ?_⟩
  have hdom_nhds : { lam : ℝ | lam < ηj ∧
      (0 < a k → lam < coordBarrier (a k) (w k)) } ∈ 𝓝[<] ηj := by
    rcases lt_or_ge 0 (a k) with hak | hak
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (hk hak))] with lam h1 h2 using ⟨h1, fun _ ↦ h2⟩
    · filter_upwards [self_mem_nhdsWithin] with lam h1 using ⟨h1, fun h ↦ (hak.not_gt h).elim⟩
  have hz_inv_zero : Tendsto (fun lam ↦ (coordZLower (a j) (w j) lam)⁻¹) (𝓝[<] ηj) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_coordZLower_nhdsLT_coordBarrier haj (w j))
  have hpj_lim := tendsto_coordLower_nhdsLT_coordBarrier haj (w j)
  have hρk_cont : ContinuousAt (coordSlopeLower (a k) (w k)) ηj := by
    rcases lt_or_ge 0 (a k) with hak | hak
    · exact (hasDerivAt_coordSlopeLower_of_pos hak (hk hak)).continuousAt
    · exact (hasDerivAt_coordSlopeLower_of_nonpos hak (hw k hik.symm) ηj).continuousAt
  have hzk_cont : ContinuousAt (coordZLower (a k) (w k)) ηj := by
    rcases lt_or_ge 0 (a k) with hak | hak
    · exact (hasDerivAt_coordZLower_of_pos hak (hk hak)).continuousAt
    · exact (hasDerivAt_coordZLower_of_nonpos hak (hw k hik.symm) ηj).continuousAt
  have hG1_div_z : Tendsto (fun lam ↦ deriv (lowerComplementSum a w i) lam /
      coordZLower (a j) (w j) lam) (𝓝[<] ηj) (𝓝 (a j)⁻¹) := by
    have haux : Tendsto (fun lam ↦ coordLower (a j) (w j) lam +
        coordSlopeLower (a k) (w k) lam * (coordZLower (a j) (w j) lam)⁻¹)
        (𝓝[<] ηj) (𝓝 (a j)⁻¹) := by
      simpa using hpj_lim.add ((hρk_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hz_inv_zero)
    refine haux.congr' ?_
    filter_upwards [hdom_nhds] with lam ⟨hlamj, hlamk⟩
    have hzj_ne := (zero_lt_one.trans (one_lt_coordZLower_of_pos haj hlamj)).ne'
    rw [(hasDerivAt_lowerComplementSum hw (pair_dom_of_mem_erase herase hlamj hlamk)).deriv,
      herase, Finset.sum_pair hjk, coordSlopeLower_def (a j)]
    field_simp [hzj_ne]
  have hG2_div_z3 : Tendsto (fun lam ↦ deriv (deriv (lowerComplementSum a w i)) lam /
      coordZLower (a j) (w j) lam ^ 3) (𝓝[<] ηj) (𝓝 (a j)⁻¹) := by
    have hterm2 : Tendsto (fun lam ↦
        (coordSlopeLower (a k) (w k) lam * coordZLower (a k) (w k) lam ^ 2) *
          ((coordZLower (a j) (w j) lam)⁻¹) ^ 3) (𝓝[<] ηj) (𝓝 0) := by
      simpa using ((hρk_cont.mul (hzk_cont.pow 2)).tendsto.mono_left nhdsWithin_le_nhds).mul
        (hz_inv_zero.pow 3)
    refine (by simpa using hpj_lim.add hterm2 : Tendsto _ _ _).congr' ?_
    filter_upwards [hdom_nhds] with lam ⟨hlamj, hlamk⟩
    have hzj_ne := (zero_lt_one.trans (one_lt_coordZLower_of_pos haj hlamj)).ne'
    rw [(hasDerivAt_deriv_lowerComplementSum hw (pair_dom_of_mem_erase herase hlamj hlamk)).deriv,
      herase, Finset.sum_pair hjk, coordSlopeLower_def (a j)]
    field_simp [hzj_ne]
  have hr_div_z : Tendsto (fun lam ↦
      √(deriv (deriv (lowerComplementSum a w i)) lam / deriv (lowerComplementSum a w i) lam) /
        coordZLower (a j) (w j) lam) (𝓝[<] ηj) (𝓝 1) := by
    have hquot : Tendsto (fun lam ↦
        (deriv (deriv (lowerComplementSum a w i)) lam / coordZLower (a j) (w j) lam ^ 3) /
          (deriv (lowerComplementSum a w i) lam / coordZLower (a j) (w j) lam))
        (𝓝[<] ηj) (𝓝 1) := by
      rw [← div_self hαj.ne']; exact (hG2_div_z3.div hG1_div_z hαj.ne').congr fun _ ↦ rfl
    have hsqrt : Tendsto (fun lam ↦
        √((deriv (deriv (lowerComplementSum a w i)) lam / coordZLower (a j) (w j) lam ^ 3) /
          (deriv (lowerComplementSum a w i) lam / coordZLower (a j) (w j) lam)))
        (𝓝[<] ηj) (𝓝 1) := by
      rw [← Real.sqrt_one]; exact ((Real.continuous_sqrt.tendsto 1).comp hquot).congr fun _ ↦ rfl
    refine hsqrt.congr' ?_
    filter_upwards [hdom_nhds] with lam ⟨hlamj, _⟩
    have hzj_pos := zero_lt_one.trans (one_lt_coordZLower_of_pos haj hlamj)
    rw [show (deriv (deriv (lowerComplementSum a w i)) lam / coordZLower (a j) (w j) lam ^ 3) /
        (deriv (lowerComplementSum a w i) lam / coordZLower (a j) (w j) lam) =
        (deriv (deriv (lowerComplementSum a w i)) lam / deriv (lowerComplementSum a w i) lam) /
          coordZLower (a j) (w j) lam ^ 2 by field_simp [hzj_pos.ne'],
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hzj_pos.le]
  have hden_div_z : Tendsto (fun lam ↦
      (1 + √(deriv (deriv (lowerComplementSum a w i)) lam /
        deriv (lowerComplementSum a w i) lam)) / coordZLower (a j) (w j) lam) (𝓝[<] ηj) (𝓝 1) := by
    rw [← zero_add (1 : ℝ)]
    refine (hz_inv_zero.add hr_div_z).congr' ?_
    filter_upwards [hdom_nhds] with lam ⟨hlamj, _⟩
    have hzj_ne := (zero_lt_one.trans (one_lt_coordZLower_of_pos haj hlamj)).ne'
    field_simp [hzj_ne]; ring
  have hK_lim : Tendsto (fun lam ↦
      (deriv (lowerComplementSum a w i) lam / coordZLower (a j) (w j) lam) /
        ((1 + √(deriv (deriv (lowerComplementSum a w i)) lam /
          deriv (lowerComplementSum a w i) lam)) / coordZLower (a j) (w j) lam))
      (𝓝[<] ηj) (𝓝 (a j)⁻¹) := by
    rw [← div_one (a j)⁻¹]; exact (hG1_div_z.div hden_div_z one_ne_zero).congr fun _ ↦ rfl
  refine hK_lim.congr' ?_
  filter_upwards [hdom_nhds] with lam ⟨hlamj, _⟩
  have hzj_ne := (zero_lt_one.trans (one_lt_coordZLower_of_pos haj hlamj)).ne'
  rw [branchCurvatureK_def]; field_simp [hzj_ne]

end FoldCurveCalculus

/-! ### 3. Curvature interval property, three-fold bound, and last acute branch -/

section CurvatureAndFolds

theorem gramCyclicSum_perm3 {a : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gramCyclicSum a = a i * a j + a j * a k + a k * a i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try contradiction) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gramCyclicSum_apply] <;> ring

theorem inv_lt_inv_neg_sub_inv_of_gram {a : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hai : 0 < a i) (haj : 0 < a j) (hak : a k < 0) (hgram : 0 < gramCyclicSum a) :
    (a i)⁻¹ < (-a k)⁻¹ - (a j)⁻¹ := by
  rw [gramCyclicSum_perm3 hij hik hjk] at hgram
  have hlt : (a i)⁻¹ + (a j)⁻¹ < (-a k)⁻¹ := by
    rw [inv_add_inv hai.ne' haj.ne', inv_eq_one_div,
      div_lt_div_iff₀ (mul_pos hai haj) (neg_pos.mpr hak)]; linarith
  linarith

/-- Instantiation of `IsLowerPairOdeOn` on two positive lower coordinates with $\eta_j < \eta_k$. -/
theorem isLowerPairOdeOn_of_pos_barriers {a w : Fin 3 → ℝ} {j k : Fin 3}
    (hwj : 0 < w j) (hwk : 0 < w k) (haj : 0 < a j) (hak : 0 < a k)
    (hη : coordBarrier (a j) (w j) < coordBarrier (a k) (w k)) :
    IsLowerPairOdeOn (Iio (coordBarrier (a j) (w j)))
      (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
      (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) := by
  rw [isLowerPairOdeOn_iff]
  intro lam (hlamj : lam < coordBarrier (a j) (w j))
  have hlamk : lam < coordBarrier (a k) (w k) := hlamj.trans hη
  have hvu : coordZLower (a k) (w k) lam < coordZLower (a j) (w j) lam := by
    have hlk_lt_lj := strictAntiOn_lowerBranch (sub_pos.mpr hlamj).le (sub_pos.mpr hlamk).le
      (by linarith)
    rw [coordZLower_def, coordZLower_def, coordLower_of_pos haj, coordLower_of_pos hak,
      mul_inv_cancel_left₀ haj.ne', mul_inv_cancel_left₀ hak.ne']
    exact (inv_lt_inv₀ (sub_pos.mpr (lowerBranch_lt_one (sub_pos.mpr hlamk)))
      (sub_pos.mpr (lowerBranch_lt_one (sub_pos.mpr hlamj)))).mpr (by linarith)
  exact ⟨zero_lt_one.trans (one_lt_coordZLower_of_pos hak hlamk), hvu,
    coordSlopeLower_pos hwj (fun _ ↦ hlamj), coordSlopeLower_pos hwk (fun _ ↦ hlamk),
    hasDerivAt_coordZLower_of_pos haj hlamj, hasDerivAt_coordZLower_of_pos hak hlamk,
    hasDerivAt_coordSlopeLower_of_pos haj hlamj, hasDerivAt_coordSlopeLower_of_pos hak hlamk⟩

/-- Instantiation of `IsLowerPairOdeOn` in the mixed-sign regime $a_j > 0 > a_k$. -/
theorem isLowerPairOdeOn_of_mixed_sign {a w : Fin 3 → ℝ} {j k : Fin 3}
    (hwj : 0 < w j) (hwk : 0 < w k) (haj : 0 < a j) (hak : a k < 0) :
    IsLowerPairOdeOn (Iio (coordBarrier (a j) (w j)))
      (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
      (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) := by
  rw [isLowerPairOdeOn_iff]
  intro lam (hlamj : lam < coordBarrier (a j) (w j))
  obtain ⟨hv0, hv1⟩ := coordZLower_mem_Ioo_of_neg hak hwk lam
  exact ⟨hv0, hv1.trans (one_lt_coordZLower_of_pos haj hlamj),
    coordSlopeLower_pos hwj (fun _ ↦ hlamj),
    coordSlopeLower_pos hwk (fun h ↦ (hak.not_gt h).elim),
    hasDerivAt_coordZLower_of_pos haj hlamj, hasDerivAt_coordZLower_of_nonpos hak.le hwk lam,
    hasDerivAt_coordSlopeLower_of_pos haj hlamj,
    hasDerivAt_coordSlopeLower_of_nonpos hak.le hwk lam⟩

theorem lowerPair_ode_and_delta_of_ordered {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hai : 0 < a i) (hw : ∀ r ≠ i, 0 < w r)
    (hgram : 0 < gramCyclicSum a) (haj : 0 < a j) (hak_ne : a k ≠ 0)
    (hk : 0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k)) :
    IsLowerPairOdeOn (Iio (coordBarrier (a j) (w j)))
      (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
      (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) ∧
    ∀ x ∈ Iio (coordBarrier (a j) (w j)),
      lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
        (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) x ≤ (a i)⁻¹ →
      1 < lowerPairDelta (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
        (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) x := by
  rcases lt_or_gt_of_ne hak_ne with hak_neg | hak_pos
  · have hode := isLowerPairOdeOn_of_mixed_sign (hw j hij.symm) (hw k hik.symm) haj hak_neg
    have hcap := inv_lt_inv_neg_sub_inv_of_gram hij hik hjk hai haj hak_neg hgram
    refine ⟨hode, one_lt_lowerPairDelta_of_le_mixed_cap hode (inv_pos.mpr haj)
      (inv_pos.mpr (neg_pos.mpr hak_neg)) hcap fun x hx ↦ ⟨(coordZLower_mem_Ioo_of_neg hak_neg
        (hw k hik.symm) x).2, one_lt_coordZLower_of_pos haj hx, ?_, ?_⟩⟩
    · rw [coordSlopeLower_eq_sub_one_div haj.ne' (hw j hij.symm) (fun _ ↦ hx)]; ring
    · rw [coordSlopeLower_eq_sub_one_div hak_neg.ne (hw k hik.symm)
        (fun h ↦ (hak_neg.not_gt h).elim)]; ring
  · have hode := isLowerPairOdeOn_of_pos_barriers (hw j hij.symm) (hw k hik.symm)
      haj hak_pos (hk hak_pos)
    exact ⟨hode, fun x hx _ ↦ one_lt_lowerPairDelta_on_of_one_lt_v hode
      (fun y hy ↦ one_lt_coordZLower_of_pos hak_pos (hy.trans (hk hak_pos))) x hx⟩

/-- Identification of `branchCurvatureK a w i` with `lowerPairK` on the complementary lower
domain. -/
theorem branchCurvatureK_eq_lowerPairK {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : ∀ r ≠ i, 0 < w r) {lam : ℝ}
    (hlam : ∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r)) :
    branchCurvatureK a w i lam =
      lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
        (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) lam := by
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hG : ∀ y ∈ { x : ℝ | ∀ r ≠ i, 0 < a r → x < coordBarrier (a r) (w r) },
      HasDerivAt (lowerComplementSum a w i)
        (coordSlopeLower (a j) (w j) y + coordSlopeLower (a k) (w k) y) y := fun y hy ↦ by
    have hd := hasDerivAt_lowerComplementSum hw hy; rwa [herase, Finset.sum_pair hjk] at hd
  have hG'' := (hasDerivAt_coordSlopeLower (hw j hij.symm) (hlam j hij.symm)).fun_add
    (hasDerivAt_coordSlopeLower (hw k hik.symm) (hlam k hik.symm))
  rw [branchCurvatureK_def]
  exact (lowerPairK_eq_deriv_of_open (isOpen_lowerComplementDomain a w i) hlam hG hG'' rfl).symm

private lemma exists_ordered_lowerPair {a w : Fin 3 → ℝ} {i : Fin 3}
    (hgen : ∀ r ≠ i, a r ≠ 0) (hpos_pair : ∃ j ≠ i, 0 < a j)
    (hbar : ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < a j → 0 < a k →
      coordBarrier (a j) (w j) ≠ coordBarrier (a k) (w k)) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < a j ∧ a k ≠ 0 ∧
      (0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k)) := by
  let p := (otherIndices i).1; let q := (otherIndices i).2
  obtain ⟨hip, hiq, hpq⟩ := distinct_of_otherIndices i
  rcases lt_or_gt_of_ne (hgen p hip.symm) with hap_neg | hap_pos
  · obtain ⟨r, hri, har⟩ := hpos_pair
    have haq_pos : 0 < a q := by
      have hr : r ∈ ({p, q} : Finset (Fin 3)) :=
        fin3_erase_eq_pair i ▸ Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
      rcases Finset.mem_insert.mp hr with rfl | hrq
      · linarith
      · rwa [Finset.mem_singleton.mp hrq] at har
    exact ⟨q, p, hiq, hip, hpq.symm, haq_pos, hap_neg.ne, fun h ↦ (hap_neg.not_gt h).elim⟩
  · rcases lt_or_gt_of_ne (hgen q hiq.symm) with haq_neg | haq_pos
    · exact ⟨p, q, hip, hiq, hpq, hap_pos, haq_neg.ne, fun h ↦ (haq_neg.not_gt h).elim⟩
    · rcases lt_or_gt_of_ne (hbar p q hip.symm hiq.symm hpq hap_pos haq_pos) with hη | hη
      · exact ⟨p, q, hip, hiq, hpq, hap_pos, haq_pos.ne', fun _ ↦ hη⟩
      · exact ⟨q, p, hiq, hip, hpq.symm, haq_pos, hap_pos.ne', fun _ ↦ hη⟩

theorem foldCurve_sign_on_U {a w : Fin 3 → ℝ} {i j k : Fin 3} {lamMin : ℝ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hai : 0 < a i) (hw : ∀ r ≠ i, 0 < w r)
    (hk : 0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k))
    (hfold_eq : { lam : ℝ | lam < coordBarrier (a j) (w j) ∧
      (a i)⁻¹ < deriv (lowerComplementSum a w i) lam } = Ioo lamMin (coordBarrier (a j) (w j))) :
    ∀ x ∈ Ioo lamMin (coordBarrier (a j) (w j)), DifferentiableAt ℝ (foldCurve a w i) x ∧
      (0 < deriv (foldCurve a w i) x ↔ (a i)⁻¹ <
        lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
          (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) x) ∧
      (deriv (foldCurve a w i) x = 0 ↔
        lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
          (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) x = (a i)⁻¹) ∧
      (deriv (foldCurve a w i) x < 0 ↔
        lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
          (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) x < (a i)⁻¹) := by
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  intro x hx
  have hx_fold : x < coordBarrier (a j) (w j) ∧ (a i)⁻¹ < deriv (lowerComplementSum a w i) x :=
    (Set.ext_iff.mp hfold_eq x).mpr hx
  have hdom_x := pair_dom_of_mem_erase herase hx_fold.1 fun har ↦ hx_fold.1.trans (hk har)
  rw [← branchCurvatureK_eq_lowerPairK hij hik hjk hw hdom_x]
  exact deriv_foldCurve_sign_iff hai hw hdom_x hx_fold.2

/-- **Curvature interval lemma**: for every upper branch $S_i$ in the noncollinear generic setup,
$\{ \lambda \in D_{\mathrm{low}}(i) \mid a_i^{-1} < K_i(\lambda) \}$ is order-connected. -/
theorem ordConnected_superlevel_branchCurvatureK {a w : Fin 3 → ℝ} {i : Fin 3}
    (hai : 0 < a i) (hw : ∀ r ≠ i, 0 < w r) (hgram : 0 < gramCyclicSum a)
    (hgen : ∀ r ≠ i, a r ≠ 0) (hpos_pair : ∃ j ≠ i, 0 < a j)
    (hbar : ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < a j → 0 < a k →
      coordBarrier (a j) (w j) ≠ coordBarrier (a k) (w k)) :
    Set.OrdConnected { lam : ℝ |
      (∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
        (a i)⁻¹ < branchCurvatureK a w i lam } := by
  obtain ⟨j, k, hij, hik, hjk, haj, hak_ne, hk⟩ := exists_ordered_lowerPair hgen hpos_pair hbar
  obtain ⟨hode, hβ⟩ := lowerPair_ode_and_delta_of_ordered hij hik hjk hai hw hgram haj hak_ne hk
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hset_eq : { lam : ℝ | (∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
      (a i)⁻¹ < branchCurvatureK a w i lam } =
      { lam ∈ Iio (coordBarrier (a j) (w j)) |
        (a i)⁻¹ < lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
          (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) lam } := by
    ext lam; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    refine ⟨fun ⟨hdom, hK⟩ ↦ ⟨hdom j hij.symm haj,
      branchCurvatureK_eq_lowerPairK hij hik hjk hw hdom ▸ hK⟩, fun ⟨hlam, hK⟩ ↦ ?_⟩
    have hdom := pair_dom_of_mem_erase herase hlam fun har ↦ hlam.trans (hk har)
    exact ⟨hdom, (branchCurvatureK_eq_lowerPairK hij hik hjk hw hdom).symm ▸ hK⟩
  rw [hset_eq]; exact ordConnected_superlevel_lowerPairK isOpen_Iio hode hβ

/-- **Three-fold bound** (part 1): for every upper branch $S_i$ in the noncollinear generic setup,
$S_i'$ has finitely many zeros on its physical domain, with `ncard ≤ 3`. -/
theorem finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero {a w : Fin 3 → ℝ} {i : Fin 3}
    (hai : 0 < a i) (hw : ∀ r ≠ i, 0 < w r) (hgram : 0 < gramCyclicSum a)
    (hgen : ∀ r ≠ i, a r ≠ 0) (hpos_pair : ∃ j ≠ i, 0 < a j)
    (hbar : ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < a j → 0 < a k →
      coordBarrier (a j) (w j) ≠ coordBarrier (a k) (w k)) :
    { lam : ℝ | lam < coordBarrier (a i) (w i) ∧
      (∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
      deriv (upperBranchSum a w i) lam = 0 }.Finite ∧
      { lam : ℝ | lam < coordBarrier (a i) (w i) ∧
        (∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
        deriv (upperBranchSum a w i) lam = 0 }.ncard ≤ 3 := by
  obtain ⟨j, k, hij, hik, hjk, haj, hak_ne, hk⟩ := exists_ordered_lowerPair hgen hpos_pair hbar
  obtain ⟨hode, hβ⟩ := lowerPair_ode_and_delta_of_ordered hij hik hjk hai hw hgram haj hak_ne hk
  obtain ⟨lamMin, _, _, hfold_eq⟩ := exists_foldDomain_eq_Ioo hij hik hjk hai hw haj hk
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hB_U := foldCurve_sign_on_U hij hik hjk hai hw hk hfold_eq
  have hzeros_eq : { lam : ℝ | lam < coordBarrier (a i) (w i) ∧
      (∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r)) ∧
      deriv (upperBranchSum a w i) lam = 0 } =
      { x ∈ Ioo lamMin (coordBarrier (a j) (w j)) |
        foldCurve a w i x = coordBarrier (a i) (w i) } := by
    ext lam; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hlami, hdom, h0⟩ ↦ ?_, fun ⟨hxU, hB⟩ ↦ ?_⟩
    · obtain ⟨hgt, hB⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve hai hw hdom).mp ⟨hlami, h0⟩
      exact ⟨(Set.ext_iff.mp hfold_eq lam).mp ⟨hdom j hij.symm haj, hgt⟩, hB⟩
    · obtain ⟨hlamj, hgt⟩ := (Set.ext_iff.mp hfold_eq lam).mpr hxU
      have hdom := pair_dom_of_mem_erase herase hlamj fun har ↦ hlamj.trans (hk har)
      obtain ⟨hlami, h0⟩ := (deriv_upperBranchSum_eq_zero_iff_foldCurve hai hw hdom).mpr ⟨hgt, hB⟩
      exact ⟨hlami, hdom, h0⟩
  rw [hzeros_eq]
  exact finite_and_ncard_le_three_eq isOpen_Ioo (hode.mono fun _ hx ↦ hx.2)
    (fun x hx ↦ hβ x hx.2) hB_U (coordBarrier (a i) (w i))

/-- **Terminal fold-curve uniqueness** (part 2): when the smallest positive complementary barrier
of $S_i$ is $\eta_j = 0$ and $a_i^{-1} < a_j^{-1}$, every horizontal level $\eta \ge 0$ meets $B_i$
at a unique point of $\{ \lambda < 0 \mid a_i^{-1} < G_i'(\lambda) \}$. -/
theorem existsUnique_foldCurve_eq_of_barrier_zero {a w : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hai : 0 < a i) (hw : ∀ r ≠ i, 0 < w r) (hgram : 0 < gramCyclicSum a)
    (haj : 0 < a j) (hak_ne : a k ≠ 0) (hηj : coordBarrier (a j) (w j) = 0)
    (hk : 0 < a k → 0 < coordBarrier (a k) (w k))
    (hα : (a i)⁻¹ < (a j)⁻¹) {η : ℝ} (hη : 0 ≤ η) :
    ∃! lam ∈ { x : ℝ | x < 0 ∧ (a i)⁻¹ < deriv (lowerComplementSum a w i) x },
      foldCurve a w i lam = η := by
  have hk' : 0 < a k → coordBarrier (a j) (w j) < coordBarrier (a k) (w k) := hηj.symm ▸ hk
  obtain ⟨lamMin, hlamMin_lt, hG_lamMin, hfold_eq⟩ :=
    exists_foldDomain_eq_Ioo hij hik hjk hai hw haj hk'
  obtain ⟨hode, hβ⟩ := lowerPair_ode_and_delta_of_ordered hij hik hjk hai hw hgram haj hak_ne hk'
  have hB_U := foldCurve_sign_on_U hij hik hjk hai hw hk' hfold_eq
  rw [hηj] at hlamMin_lt hfold_eq hode hβ hB_U
  rw [hfold_eq]
  have herase := fin3_erase_eq_of_distinct hij hik hjk
  have hdom_iff : ∀ x, x < 0 → ∀ r ≠ i, 0 < a r → x < coordBarrier (a r) (w r) :=
    fun x hx ↦ pair_dom_of_mem_erase herase (hηj.symm ▸ hx) fun har ↦ hx.trans (hk har)
  have hdom_min := hdom_iff lamMin hlamMin_lt
  obtain ⟨hB_right, hK_right⟩ :=
    tendsto_foldCurve_and_branchCurvatureK_nhdsLT hij hik hjk hw haj hk'
  rw [hηj] at hB_right hK_right
  have hK_lt_min : lowerPairK (coordZLower (a j) (w j)) (coordZLower (a k) (w k))
      (coordSlopeLower (a j) (w j)) (coordSlopeLower (a k) (w k)) lamMin < (a i)⁻¹ :=
    branchCurvatureK_eq_lowerPairK hij hik hjk hw hdom_min ▸
      branchCurvatureK_lt_at_lamMin hai hw hdom_min hG_lamMin
  obtain ⟨x₀, hx₀Ioo, hx₀K⟩ := (nhdsGT_neBot lamMin).nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsGT hlamMin_lt) (((differentiableAt_lowerPairK hode
      hlamMin_lt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hK_lt_min)))
  have hev := hK_right.eventually (Ioi_mem_nhds hα)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨u, v, huv, hsub_ev⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  exact existsUnique_mem_Ioo_eq_of_terminal_superlevel (hode.mono fun _ hx ↦ hx.2)
    (fun x hx ↦ hβ x hx.2) hB_U (tendsto_foldCurve_nhdsGT_lamMin hai hw hdom_min hG_lamMin)
    hB_right ⟨x₀, hx₀Ioo, hx₀K⟩ ⟨-u, by linarith [huv.1], fun x ⟨hx1, _⟩ ↦
      branchCurvatureK_eq_lowerPairK hij hik hjk hw (hdom_iff x hx1.2) ▸
        hsub_ev ⟨by linarith [hx1.1], hx1.2.trans huv.2⟩ hx1.2⟩ hη

/-- **Strict convexity at stationary points of the largest-barrier acute branch**: when all
$a_r > 0$, $w_r > 0$, and $\eta_j < \eta_i$ for every $j \ne i$, every stationary point
$\lambda < \min_{j \ne i} \eta_j$ of $S_i$ satisfies $0 < S_i''(\lambda)$. -/
theorem deriv_deriv_upperBranchSum_pos_of_max_barrier {a w : Fin 3 → ℝ} {i : Fin 3} {lam : ℝ}
    (ha : ∀ r, 0 < a r) (hw : ∀ r, 0 < w r)
    (hmax : ∀ j ≠ i, coordBarrier (a j) (w j) < coordBarrier (a i) (w i))
    (hlam : ∀ j ≠ i, lam < coordBarrier (a j) (w j))
    (h0 : deriv (upperBranchSum a w i) lam = 0) :
    0 < deriv (deriv (upperBranchSum a w i)) lam := by
  obtain ⟨hij1, hij2, hj12⟩ := distinct_of_otherIndices i
  let j := (otherIndices i).1; let k := (otherIndices i).2
  have hlami : lam < coordBarrier (a i) (w i) := (hlam j hij1.symm).trans (hmax j hij1.symm)
  have hdom : ∀ r ≠ i, 0 < a r → lam < coordBarrier (a r) (w r) := fun r hri _ ↦ hlam r hri
  have herase := fin3_erase_eq_of_distinct hij1 hij2 hj12
  have h1 := (hasDerivAt_upperBranchSum (ha i) (fun r _ ↦ hw r) hlami hdom).deriv
  rw [(hasDerivAt_lowerComplementSum (fun r _ ↦ hw r) hdom).deriv, herase,
    Finset.sum_pair hj12, h0] at h1
  have h2 := (hasDerivAt_deriv_upperBranchSum (ha i) (fun r _ ↦ hw r) hlami hdom).deriv
  rw [(hasDerivAt_deriv_lowerComplementSum (fun r _ ↦ hw r) hdom).deriv, herase,
    Finset.sum_pair hj12] at h2
  rw [h2, show coordSlopeUpper (a i) (w i) lam =
      -(coordSlopeLower (a j) (w j) lam + coordSlopeLower (a k) (w k) lam) by linarith]
  have hz_gt : ∀ r ≠ i, coordZUpper (a i) (w i) lam ^ 2 < coordZLower (a r) (w r) lam ^ 2 := by
    intro r hri
    have hlamr := hlam r hri; have hηri := hmax r hri
    have hconj := two_lt_lowerBranch_add_upperBranch (sub_pos.mpr hlami)
    have hl_lt := strictAntiOn_lowerBranch (sub_pos.mpr hlamr).le (sub_pos.mpr hlami).le
      (by linarith)
    have hsub_r := sub_pos.mpr (lowerBranch_lt_one (sub_pos.mpr hlamr))
    have hsub_u := sub_pos.mpr (one_lt_upperBranch (sub_pos.mpr hlami))
    have habs_lt : -coordZUpper (a i) (w i) lam < coordZLower (a r) (w r) lam := by
      rw [coordZUpper_def, coordUpper_def, mul_inv_cancel_left₀ (ha i).ne', ← inv_neg, neg_sub,
        coordZLower_def, coordLower_of_pos (ha r), mul_inv_cancel_left₀ (ha r).ne']
      exact (inv_lt_inv₀ hsub_u hsub_r).mpr (by linarith)
    have hzi_pos := neg_pos.mpr (coordZUpper_neg (ha i) hlami)
    nlinarith
  nlinarith [hz_gt j hij1.symm, hz_gt k hij2.symm,
    coordSlopeLower_pos (hw j) (fun _ ↦ hlam j hij1.symm),
    coordSlopeLower_pos (hw k) (fun _ ↦ hlam k hij2.symm)]

theorem exists_lt_right_of_deriv_neg {f : ℝ → ℝ} {x v : ℝ} (hxv : x < v)
    (hf : DifferentiableAt ℝ f x) (hneg : deriv f x < 0) : ∃ y ∈ Ioo x v, f y < f x := by
  have hsl := hf.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono x (s := Ioi x) fun _ hy ↦ ne_of_gt hy)
  obtain ⟨y, hy_Ioo, hy_sl⟩ := (nhdsGT_neBot x).nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT hxv) (hsl.eventually (Iio_mem_nhds hneg)))
  change slope f x y < 0 at hy_sl; rw [slope_def_field] at hy_sl
  exact ⟨y, hy_Ioo, by by_contra! hge; exact hy_sl.not_ge (div_nonneg (by linarith)
    (sub_pos.mpr hy_Ioo.1).le)⟩

theorem exists_gt_right_of_deriv_pos {f : ℝ → ℝ} {x v : ℝ} (hxv : x < v)
    (hf : DifferentiableAt ℝ f x) (hpos : 0 < deriv f x) : ∃ y ∈ Ioo x v, f x < f y := by
  obtain ⟨y, hy, hlt⟩ := exists_lt_right_of_deriv_neg (f := -f) hxv hf.neg
    (by rw [deriv.neg]; linarith)
  exact ⟨y, hy, by simp only [Pi.neg_apply] at hlt; linarith⟩

theorem exists_gt_left_of_deriv_neg {f : ℝ → ℝ} {u x : ℝ} (hux : u < x)
    (hf : DifferentiableAt ℝ f x) (hneg : deriv f x < 0) : ∃ y ∈ Ioo u x, f x < f y := by
  have hsl := hf.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono x (s := Iio x) fun _ hy ↦ ne_of_lt hy)
  obtain ⟨y, hy_Ioo, hy_sl⟩ := (nhdsLT_neBot x).nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsLT hux) (hsl.eventually (Iio_mem_nhds hneg)))
  change slope f x y < 0 at hy_sl; rw [slope_def_field] at hy_sl
  exact ⟨y, hy_Ioo, by by_contra! hle; exact hy_sl.not_ge (div_nonneg_of_nonpos (by linarith)
    (sub_neg.mpr hy_Ioo.2).le)⟩

theorem exists_lt_left_of_deriv_pos {f : ℝ → ℝ} {u x : ℝ} (hux : u < x)
    (hf : DifferentiableAt ℝ f x) (hpos : 0 < deriv f x) : ∃ y ∈ Ioo u x, f y < f x := by
  obtain ⟨y, hy, hgt⟩ := exists_gt_left_of_deriv_neg (f := -f) hux hf.neg
    (by rw [deriv.neg]; linarith)
  exact ⟨y, hy, by simp only [Pi.neg_apply] at hgt; linarith⟩

private lemma subsingleton_zeros_and_downward_crossings_of_convex_at_crit {f : ℝ → ℝ} {b c : ℝ}
    (hf : ∀ x < b, DifferentiableAt ℝ f x) (hf' : ∀ x < b, DifferentiableAt ℝ (deriv f) x)
    (hpos : ∀ x < b, deriv f x = 0 → 0 < deriv (deriv f) x) :
    { x : ℝ | x < b ∧ deriv f x = 0 }.Subsingleton ∧
      { x : ℝ | x < b ∧ f x = c ∧ deriv f x < 0 }.Subsingleton := by
  have hzero_sub : { x : ℝ | x < b ∧ deriv f x = 0 }.Subsingleton := by
    intro x₁ ⟨hx₁b, hz₁⟩ x₂ ⟨hx₂b, hz₂⟩
    wlog hlt : x₁ < x₂ generalizing x₁ x₂
    · rcases eq_or_lt_of_not_gt hlt with rfl | hgt
      exacts [rfl, (this hx₂b hz₂ hx₁b hz₁ hgt).symm]
    exfalso
    obtain ⟨u₁, hu₁_Ioo, hu₁_pos⟩ := exists_gt_right_of_deriv_pos hlt (hf' x₁ hx₁b)
      (hpos x₁ hx₁b hz₁)
    obtain ⟨u₂, hu₂_Ioo, hu₂_neg⟩ := exists_lt_left_of_deriv_pos hu₁_Ioo.2 (hf' x₂ hx₂b)
      (hpos x₂ hx₂b hz₂)
    rw [hz₁] at hu₁_pos; rw [hz₂] at hu₂_neg
    obtain ⟨m, hm_Icc, hm_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨u₁, left_mem_Icc.mpr hu₂_Ioo.1.le⟩
      (fun y hy ↦ (hf y (hy.2.trans_lt (hu₂_Ioo.2.trans hx₂b))).continuousAt.continuousWithinAt)
    have hm_ne₁ : m ≠ u₁ := fun hm_eq ↦ by
      obtain ⟨y, hy, hfy⟩ := exists_gt_right_of_deriv_pos hu₂_Ioo.1
        (hf u₁ (hu₁_Ioo.2.trans hx₂b)) hu₁_pos
      have hmax_y : f y ≤ f u₁ := hm_eq ▸ hm_max ⟨hy.1.le, hy.2.le⟩; linarith
    have hm_ne₂ : m ≠ u₂ := fun hm_eq ↦ by
      obtain ⟨y, hy, hfy⟩ := exists_gt_left_of_deriv_neg hu₂_Ioo.1
        (hf u₂ (hu₂_Ioo.2.trans hx₂b)) hu₂_neg
      have hmax_y : f y ≤ f u₂ := hm_eq ▸ hm_max ⟨hy.1.le, hy.2.le⟩; linarith
    have hm_Ioo : m ∈ Ioo u₁ u₂ := ⟨hm_Icc.1.lt_of_ne' hm_ne₁, hm_Icc.2.lt_of_ne hm_ne₂⟩
    have hm_loc : IsLocalMax f m := hm_max.isLocalMax (Icc_mem_nhds hm_Ioo.1 hm_Ioo.2)
    have hmb : m < b := hm_Ioo.2.trans (hu₂_Ioo.2.trans hx₂b)
    have hm_zero := hm_loc.deriv_eq_zero
    have hsl := (hf' m hmb).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono m (s := Ioi m) fun _ hy ↦ ne_of_gt hy)
    have hev_pos : ∀ᶠ y in 𝓝[>] m, 0 < deriv f y := by
      filter_upwards [self_mem_nhdsWithin, hsl.eventually (Ioi_mem_nhds (hpos m hmb hm_zero))]
        with y (hy : m < y) hsl_y
      rw [slope_def_field, hm_zero, sub_zero] at hsl_y
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp hsl_y
    rw [eventually_nhdsWithin_iff] at hev_pos
    obtain ⟨p, q, hmq, hpq⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Filter.inter_mem hm_loc (Filter.inter_mem (Ioo_mem_nhds hm_Ioo.1 hm_Ioo.2) hev_pos))
    let w_pt := (m + q) / 2
    have hw_gt : m < w_pt := by dsimp [w_pt]; linarith [hmq.2]
    have hw_Ioo : w_pt ∈ Ioo p q := ⟨by dsimp [w_pt]; linarith [hmq.1, hmq.2],
      by dsimp [w_pt]; linarith [hmq.2]⟩
    have hlt_f := strictMonoOn_of_deriv_pos (convex_Icc m w_pt)
      (fun y hy ↦ (hf y ((hpq ⟨hmq.1.trans_le hy.1, hy.2.trans_lt hw_Ioo.2⟩).2.1.2.trans
        (hu₂_Ioo.2.trans hx₂b))).continuousAt.continuousWithinAt)
      (fun y hy ↦ by rw [interior_Icc] at hy; exact (hpq ⟨hmq.1.trans hy.1,
        hy.2.trans hw_Ioo.2⟩).2.2 hy.1)
      (left_mem_Icc.mpr hw_gt.le) (right_mem_Icc.mpr hw_gt.le) hw_gt
    have hle_f : f w_pt ≤ f m := (hpq hw_Ioo).1; linarith
  refine ⟨hzero_sub, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  wlog hlt : x₁ < x₂ generalizing x₁ x₂
  · rcases eq_or_lt_of_not_gt hlt with rfl | hgt
    exacts [rfl, (this hx₂ hx₁ hgt).symm]
  obtain ⟨hx₁b, hfx₁, hdx₁⟩ := hx₁; obtain ⟨hx₂b, hfx₂, hdx₂⟩ := hx₂
  exfalso
  by_cases hall : ∀ y ∈ Ioo x₁ x₂, deriv f y ≤ 0
  · have hanti : AntitoneOn f (Icc x₁ x₂) := antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂)
      (fun y hy ↦ (hf y (hy.2.trans_lt hx₂b)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf y ((interior_subset hy).2.trans_lt hx₂b)).differentiableWithinAt)
      fun y hy ↦ hall y (by rwa [interior_Icc] at hy)
    obtain ⟨y, hy, hfy⟩ := exists_lt_right_of_deriv_neg hlt (hf x₁ hx₁b) hdx₁
    linarith [hanti ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr hlt.le) hy.2.le]
  · push Not at hall; obtain ⟨y, hy_Ioo, hy_pos⟩ := hall
    obtain ⟨z₁, hz₁_Icc, hz₁_0⟩ := intermediate_value_Icc hy_Ioo.1.le
      (fun z hz ↦ (hf' z (hz.2.trans_lt (hy_Ioo.2.trans hx₂b))).continuousAt.continuousWithinAt)
      ⟨hdx₁.le, hy_pos.le⟩
    obtain ⟨z₂, hz₂_Icc, hz₂_0⟩ := intermediate_value_Icc' hy_Ioo.2.le
      (fun z hz ↦ (hf' z (hz.2.trans_lt hx₂b)).continuousAt.continuousWithinAt)
      ⟨hdx₂.le, hy_pos.le⟩
    have hz₁_lt_y : z₁ < y := hz₁_Icc.2.lt_of_ne fun h ↦ by subst h; linarith
    have hy_lt_z₂ : y < z₂ := hz₂_Icc.1.lt_of_ne' fun h ↦ by subst h; linarith
    have heq_z : z₁ = z₂ := hzero_sub ⟨hz₁_lt_y.trans (hy_Ioo.2.trans hx₂b), hz₁_0⟩
      ⟨hz₂_Icc.2.trans_lt hx₂b, hz₂_0⟩
    linarith

/-- **Last acute branch bound**: in the acute case ($a_r > 0$,
$w_r > 0$), when coordinate $i$ has strictly the largest barrier ($\eta_j < \eta_i$ for all
$j \ne i$), $S_i$ has at most one stationary point and at most one downward crossing of level $1$
below $\min_{j \ne i} \eta_j$ ($m_3 \le 1$). -/
theorem last_acute_branch_bounds {a w : Fin 3 → ℝ} {i : Fin 3}
    (ha : ∀ r, 0 < a r) (hw : ∀ r, 0 < w r)
    (hmax : ∀ j ≠ i, coordBarrier (a j) (w j) < coordBarrier (a i) (w i)) :
    let ηMinLow := min (coordBarrier (a (otherIndices i).1) (w (otherIndices i).1))
      (coordBarrier (a (otherIndices i).2) (w (otherIndices i).2))
    { lam : ℝ | lam < ηMinLow ∧ deriv (upperBranchSum a w i) lam = 0 }.Finite ∧
      { lam : ℝ | lam < ηMinLow ∧ deriv (upperBranchSum a w i) lam = 0 }.ncard ≤ 1 ∧
      { lam : ℝ | lam < ηMinLow ∧ upperBranchSum a w i lam = 1 ∧
        deriv (upperBranchSum a w i) lam < 0 }.Finite ∧
      { lam : ℝ | lam < ηMinLow ∧ upperBranchSum a w i lam = 1 ∧
        deriv (upperBranchSum a w i) lam < 0 }.ncard ≤ 1 := by
  intro ηMinLow
  obtain ⟨hij1, _, _⟩ := distinct_of_otherIndices i
  have hlt_iff : ∀ x, x < ηMinLow ↔ ∀ j ≠ i, x < coordBarrier (a j) (w j) := fun x ↦ by
    rw [fin3_forall_ne_iff]; exact lt_min_iff
  have hf : ∀ x < ηMinLow, DifferentiableAt ℝ (upperBranchSum a w i) x := fun x hx ↦ by
    have hdom := (hlt_iff x).mp hx
    exact (hasDerivAt_upperBranchSum (ha i) (fun r _ ↦ hw r)
      ((hdom _ hij1.symm).trans (hmax _ hij1.symm)) (fun r hri _ ↦ hdom r hri)).differentiableAt
  have hf' : ∀ x < ηMinLow, DifferentiableAt ℝ (deriv (upperBranchSum a w i)) x := fun x hx ↦ by
    have hdom := (hlt_iff x).mp hx
    exact (hasDerivAt_deriv_upperBranchSum (ha i) (fun r _ ↦ hw r)
      ((hdom _ hij1.symm).trans (hmax _ hij1.symm)) (fun r hri _ ↦ hdom r hri)).differentiableAt
  obtain ⟨hsub0, hsub1⟩ := subsingleton_zeros_and_downward_crossings_of_convex_at_crit (c := 1)
    hf hf' fun x hx h0 ↦ deriv_deriv_upperBranchSum_pos_of_max_barrier ha hw hmax
      ((hlt_iff x).mp hx) h0
  exact ⟨hsub0.finite, (Set.ncard_le_one hsub0.finite).mpr hsub0,
    hsub1.finite, (Set.ncard_le_one hsub1.finite).mpr hsub1⟩

end CurvatureAndFolds

end Papers.arxiv_2610_15369
