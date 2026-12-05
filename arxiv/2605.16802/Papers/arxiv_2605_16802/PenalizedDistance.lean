module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ge, "Unbounded mean convex domains in
   Euclidean space", arXiv:2605.16802, https://arxiv.org/abs/2605.16802. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16802.BoundaryGeometry
public import Papers.arxiv_2605_16802.SegmentSeparation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic

/-!
# Penalty Function, Penalized Distance, Non-Touching, and Matched Orthonormal Bases

This module formalizes under standard Lean axioms the first half of the variational argument
of `arXiv:2605.16802` (`MC.tex`, Section 1):
* the penalty function `penaltyPhi p = √(1 + ‖p‖²)` with its exact gradient, Hessian, and
  `‖∇φ‖ ≤ 1`, `‖Hess φ‖ ≤ 1` bounds (`(1.1)`),
* the penalized distance functional `penalizedDist ε x y = √(dist x y) + ε * (φ x + φ y)` (`(1.2)`),
* properness and existence of a minimizing pair `(x_ε, y_ε) ∈ S × (frontier X \ S)` with uniform
  distance upper bound `R₀` (`lem:properness`, `(1.3)`, `(1.4)`),
* non-touching of `openSegment ℝ x_ε y_ε` with `frontier X` for `ε < 1 / (2 * √R₀)`
  (`lem:NonTouchness`),
* inward-looking endpoint condition (`cor:InwardLooking`) and asymptotic normal alignment
  (`lem:NormalConvergence`, `(1.5)`),
* existence of matched orthonormal bases `(vᵢ, wᵢ)` of `T_{x_ε}(∂X)` and `T_{y_ε}(∂X)` via
  isometric reflection (`\eqref{eq:KEY}`, `(1.6)`).

## Main declarations

* `Papers.arxiv_2605_16802.penaltyPhi`, `Papers.arxiv_2605_16802.penalizedDist`,
  `Papers.arxiv_2605_16802.contDiffAt_dist_prod`,
  `Papers.arxiv_2605_16802.contDiffAt_penalizedDist`:
  penalty function, penalized distance functional, and off-diagonal `C^2` regularity.
* `Papers.arxiv_2605_16802.penaltyPhi_lipschitzWith`,
  `Papers.arxiv_2605_16802.penaltyPhi_hessian_opNorm_le_one`:
  `1`-Lipschitz, `‖∇φ‖ ≤ 1`, and `‖Hess φ‖ ≤ 1` bounds.
* `Papers.arxiv_2605_16802.isProperMap_penalizedDist`,
  `Papers.arxiv_2605_16802.exists_isMinOn_penalizedDist`,
  `Papers.arxiv_2605_16802.openSegment_disjoint_frontier_of_isMinOn`:
  properness, existence of minimizers, and non-touching lemma.
* `Papers.arxiv_2605_16802.normal_alignment_bounds`,
  `Papers.arxiv_2605_16802.tendsto_normal_alignment_of_isMinOn`,
  `Papers.arxiv_2605_16802.norm_tangentialProj_unitVec_le_left`:
  inward-looking endpoints, asymptotic normal alignment, and small tangential projection bounds.
* `Papers.arxiv_2605_16802.exists_matched_orthonormalBasis`:
  matched orthonormal bases of `tangentSpace X x` and `tangentSpace X y`.

## Source correspondence

* `MC.tex` (`arXiv:2605.16802`):
  Section 1, `\eqref{eq:GradHessian}` (`(1.1)`), `\eqref{eq:TheFun}` (`(1.2)`), `\eqref{eq:def}`
  (`(1.3)`), `\eqref{eq:F_UpperBound}` (`(1.4)`), `\label{lem:NormalConvergence}`
  (`(1.5)`), and `\eqref{eq:KEY}` (`(1.6)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16802

open Filter Metric Module Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### Part 1: Penalty Function `φ` and Penalized Distance `F_ε` -/

/-- The penalty function `φ(p) = √(1 + ‖p‖²)` on `ℝⁿ`. -/
noncomputable def penaltyPhi {n : ℕ} (p : Euc[n]) : ℝ :=
  √(1 + ‖p‖ ^ 2)

/-- Unfolding lemma for `penaltyPhi`. -/
lemma penaltyPhi_def {n : ℕ} (p : Euc[n]) :
    penaltyPhi p = √(1 + ‖p‖ ^ 2) := by rfl

private lemma one_add_norm_sq_pos {n : ℕ} (p : Euc[n]) : 0 < 1 + ‖p‖ ^ 2 := by
  positivity

/-- Lower bound `1 ≤ penaltyPhi p`. -/
theorem one_le_penaltyPhi {n : ℕ} (p : Euc[n]) : 1 ≤ penaltyPhi p := by
  rw [penaltyPhi, Real.one_le_sqrt]; linarith [sq_nonneg ‖p‖]

/-- Positivity `0 < penaltyPhi p`. -/
theorem penaltyPhi_pos {n : ℕ} (p : Euc[n]) : 0 < penaltyPhi p :=
  lt_of_lt_of_le zero_lt_one (one_le_penaltyPhi p)

/-- Upper bound `‖p‖ ≤ penaltyPhi p`. -/
theorem norm_le_penaltyPhi {n : ℕ} (p : Euc[n]) : ‖p‖ ≤ penaltyPhi p := by
  rw [penaltyPhi]; exact Real.le_sqrt_of_sq_le (by linarith)

/-- `penaltyPhi` is smooth (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_penaltyPhi {n : ℕ} : ContDiff ℝ ∞ (penaltyPhi (n := n)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun p ↦ (one_add_norm_sq_pos p).ne'

/-- Explicit first Fréchet derivative of `penaltyPhi`:
`Dφ(p)(v) = (√(1 + ‖p‖²))⁻¹ * ⟪p, v⟫`. -/
theorem hasFDerivAt_penaltyPhi {n : ℕ} (p : Euc[n]) :
    HasFDerivAt (penaltyPhi (n := n)) ((penaltyPhi p)⁻¹ • innerSL ℝ p) p := by
  have h1 : HasFDerivAt (fun x : Euc[n] ↦ 1 + ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
    have hsq := ((hasFDerivAt_id p).norm_sq).const_add (1 : ℝ)
    refine hsq.congr_fderiv ?_
    ext v; simp
  have h2 := h1.sqrt (one_add_norm_sq_pos p).ne'
  refine h2.congr_fderiv ?_
  ext v; simp only [penaltyPhi, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring

/-- Gradient of `penaltyPhi` at `p`: `∇φ(p) = (penaltyPhi p)⁻¹ • p`. -/
theorem gradient_penaltyPhi {n : ℕ} (p : Euc[n]) :
    gradient (penaltyPhi (n := n)) p = (penaltyPhi p)⁻¹ • p := by
  have h : (InnerProductSpace.toDual ℝ Euc[n]).symm ((penaltyPhi p)⁻¹ • innerSL ℝ p) =
      (penaltyPhi p)⁻¹ • p := by
    rw [map_smul]; congr 1
    exact (InnerProductSpace.toDual ℝ Euc[n]).symm_apply_eq.mpr rfl
  rw [(hasFDerivAt_penaltyPhi p).hasGradientAt.gradient, h]

/-- Explicit gradient norm bound `‖∇φ(p)‖ ≤ 1`. -/
theorem norm_gradient_penaltyPhi_le_one {n : ℕ} (p : Euc[n]) :
    ‖gradient (penaltyPhi (n := n)) p‖ ≤ 1 := by
  rw [gradient_penaltyPhi, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (penaltyPhi_pos p)), inv_mul_le_iff₀ (penaltyPhi_pos p), mul_one]
  exact norm_le_penaltyPhi p

/-- Operator norm bound `‖fderiv ℝ penaltyPhi p‖ ≤ 1`. -/
theorem norm_fderiv_penaltyPhi_le_one {n : ℕ} (p : Euc[n]) :
    ‖fderiv ℝ (penaltyPhi (n := n)) p‖ ≤ 1 := by
  rw [(hasFDerivAt_penaltyPhi p).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (penaltyPhi_pos p)), innerSL_apply_apply, real_inner_comm]
  have h1 : (penaltyPhi p)⁻¹ * ‖p‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ (penaltyPhi_pos p), mul_one]; exact norm_le_penaltyPhi p
  calc (penaltyPhi p)⁻¹ * |⟪v, p⟫_ℝ|
      ≤ (penaltyPhi p)⁻¹ * (‖v‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v p)
          (inv_nonneg.mpr (penaltyPhi_pos p).le)
    _ = ((penaltyPhi p)⁻¹ * ‖p‖) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- `penaltyPhi` is `1`-Lipschitz on `ℝⁿ`. -/
theorem penaltyPhi_lipschitzWith {n : ℕ} : LipschitzWith 1 (penaltyPhi (n := n)) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (contDiff_penaltyPhi.differentiable (by simp)) fun p ↦ ?_
  change ‖fderiv ℝ (penaltyPhi (n := n)) p‖ ≤ (1 : ℝ)
  exact norm_fderiv_penaltyPhi_le_one p

/-- `1`-Lipschitz inequality `|penaltyPhi p - penaltyPhi q| ≤ dist p q`. -/
theorem abs_penaltyPhi_sub_le_dist {n : ℕ} (p q : Euc[n]) :
    |penaltyPhi p - penaltyPhi q| ≤ dist p q := by
  simpa [Real.dist_eq] using penaltyPhi_lipschitzWith.dist_le_mul p q

/-- Explicit formula for the second derivative of `penaltyPhi`:
`D²φ(p)(u, v) = (penaltyPhi p)⁻¹ * ⟪u, v⟫ - (penaltyPhi p)⁻³ * ⟪p, u⟫ * ⟪p, v⟫`. -/
theorem fderiv_fderiv_penaltyPhi_apply {n : ℕ} (p u v : Euc[n]) :
    fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) p u v =
      (penaltyPhi p)⁻¹ * ⟪u, v⟫_ℝ - (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ * ⟪p, v⟫_ℝ := by
  have hfd_eq : fderiv ℝ (penaltyPhi (n := n)) = fun x ↦ (penaltyPhi x)⁻¹ • innerSL ℝ x :=
    funext fun x ↦ (hasFDerivAt_penaltyPhi x).fderiv
  rw [hfd_eq]
  have hinv_d : HasFDerivAt (fun x : Euc[n] ↦ (penaltyPhi x)⁻¹)
      (-((penaltyPhi p) ^ 2)⁻¹ • ((penaltyPhi p)⁻¹ • innerSL ℝ p)) p := by
    have h1 := (hasFDerivAt_inv (𝕜 := ℝ) (penaltyPhi_pos p).ne').comp p (hasFDerivAt_penaltyPhi p)
    refine h1.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hinn_d : HasFDerivAt (fun x : Euc[n] ↦ innerSL ℝ x) (innerSL ℝ) p :=
    (innerSL ℝ (E := Euc[n])).hasFDerivAt
  have hsmul_d := hinv_d.smul hinn_d
  have hf_eq : (fun x : Euc[n] ↦ (penaltyPhi x)⁻¹ • innerSL ℝ x) =
      ((fun x : Euc[n] ↦ (penaltyPhi x)⁻¹) • fun x : Euc[n] ↦ innerSL ℝ x) := rfl
  rw [hf_eq, hsmul_d.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  have hphi_ne : penaltyPhi p ≠ 0 := (penaltyPhi_pos p).ne'
  rw [show ((penaltyPhi p) ^ (-3 : ℤ)) = ((penaltyPhi p) ^ 3)⁻¹ from by norm_num [zpow_neg]]
  have h1 : (penaltyPhi p)⁻¹ * ⟪u, v⟫_ℝ +
      (-(penaltyPhi p ^ 2)⁻¹ * ((penaltyPhi p)⁻¹ * ⟪p, u⟫_ℝ)) * ⟪p, v⟫_ℝ =
      (penaltyPhi p)⁻¹ * ⟪u, v⟫_ℝ - ((penaltyPhi p) ^ 3)⁻¹ * ⟪p, u⟫_ℝ * ⟪p, v⟫_ℝ := by
    field_simp [hphi_ne]
    ring
  exact h1

/-- Quadratic form bound `|D²φ(p)(u, u)| ≤ ‖u‖²` (and Hessian operator norm bound `≤ 1`). -/
theorem abs_fderiv_fderiv_penaltyPhi_diag_le {n : ℕ} (p u : Euc[n]) :
    |fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) p u u| ≤ ‖u‖ ^ 2 := by
  rw [fderiv_fderiv_penaltyPhi_apply, real_inner_self_eq_norm_sq]
  have hphi_pos : 0 < penaltyPhi p := penaltyPhi_pos p
  have hphi_ge1 : 1 ≤ penaltyPhi p := one_le_penaltyPhi p
  have hp_le : ‖p‖ ≤ penaltyPhi p := norm_le_penaltyPhi p
  have hcs : ⟪p, u⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ⟪p, u⟫_ℝ ^ 2 = |⟪p, u⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖p‖ * ‖u‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm p u
      _ = ‖p‖ ^ 2 * ‖u‖ ^ 2 := by ring
  have hterm_le : (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ * ⟪p, u⟫_ℝ ≤ (penaltyPhi p)⁻¹ * ‖u‖ ^ 2 := by
    rw [show (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ * ⟪p, u⟫_ℝ =
        ((penaltyPhi p) ^ 3)⁻¹ * ⟪p, u⟫_ℝ ^ 2 by norm_num [zpow_neg]; ring]
    calc ((penaltyPhi p) ^ 3)⁻¹ * ⟪p, u⟫_ℝ ^ 2
        ≤ ((penaltyPhi p) ^ 3)⁻¹ * (‖p‖ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (pow_nonneg hphi_pos.le 3))
      _ ≤ ((penaltyPhi p) ^ 3)⁻¹ * ((penaltyPhi p) ^ 2 * ‖u‖ ^ 2) := by
          gcongr
      _ = (penaltyPhi p)⁻¹ * ‖u‖ ^ 2 := by
          field_simp [hphi_pos.ne']
  have hnonneg : 0 ≤ (penaltyPhi p)⁻¹ * ‖u‖ ^ 2 - (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ * ⟪p, u⟫_ℝ :=
    sub_nonneg.mpr hterm_le
  rw [abs_of_nonneg hnonneg]
  have hinv_le : (penaltyPhi p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
  have hterm_nn : 0 ≤ (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ * ⟪p, u⟫_ℝ := by
    rw [show (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ * ⟪p, u⟫_ℝ =
      (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, u⟫_ℝ ^ 2 by ring]
    positivity
  have h1 : (penaltyPhi p)⁻¹ * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖u‖)
  linarith

/-- Bilinear operator norm bound `|D²φ(p)(u, v)| ≤ ‖u‖ * ‖v‖` (`‖Hess φ(p)‖ ≤ 1`). -/
theorem penaltyPhi_hessian_opNorm_le_one {n : ℕ} (p u v : Euc[n]) :
    |fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) p u v| ≤ ‖u‖ * ‖v‖ := by
  let H := fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) p
  have hsym : ∀ x y : Euc[n], H x y = H y x := fun x y ↦
    (contDiff_penaltyPhi.contDiffAt.isSymmSndFDerivAt (by norm_num)) x y
  have hdiag : ∀ w : Euc[n], 0 ≤ H w w ∧ H w w ≤ ‖w‖ ^ 2 := fun w ↦ by
    have h1 := abs_fderiv_fderiv_penaltyPhi_diag_le p w
    have hnn : 0 ≤ H w w := by
      change 0 ≤ fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) p w w
      rw [fderiv_fderiv_penaltyPhi_apply, real_inner_self_eq_norm_sq]
      have hphi_pos : 0 < penaltyPhi p := penaltyPhi_pos p
      have hp_le : ‖p‖ ≤ penaltyPhi p := norm_le_penaltyPhi p
      have hcs : ⟪p, w⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖w‖ ^ 2 := by
        calc ⟪p, w⟫_ℝ ^ 2 = |⟪p, w⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖p‖ * ‖w‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm p w
          _ = ‖p‖ ^ 2 * ‖w‖ ^ 2 := by ring
      rw [show (penaltyPhi p) ^ (-3 : ℤ) * ⟪p, w⟫_ℝ * ⟪p, w⟫_ℝ =
          ((penaltyPhi p) ^ 3)⁻¹ * ⟪p, w⟫_ℝ ^ 2 by norm_num [zpow_neg]; ring]
      have hle : ((penaltyPhi p) ^ 3)⁻¹ * ⟪p, w⟫_ℝ ^ 2 ≤ (penaltyPhi p)⁻¹ * ‖w‖ ^ 2 := by
        calc ((penaltyPhi p) ^ 3)⁻¹ * ⟪p, w⟫_ℝ ^ 2
            ≤ ((penaltyPhi p) ^ 3)⁻¹ * (‖p‖ ^ 2 * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (pow_nonneg hphi_pos.le 3))
          _ ≤ ((penaltyPhi p) ^ 3)⁻¹ * ((penaltyPhi p) ^ 2 * ‖w‖ ^ 2) := by gcongr
          _ = (penaltyPhi p)⁻¹ * ‖w‖ ^ 2 := by field_simp [hphi_pos.ne']
      linarith
    exact ⟨hnn, (abs_le.mp h1).2⟩
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  let a : ℝ := ‖v‖
  let b : ℝ := ‖u‖
  have ha : 0 < a := norm_pos_iff.mpr hv
  have hb : 0 < b := norm_pos_iff.mpr hu
  have hplus : 0 ≤ H (a • u + b • v) (a • u + b • v) := (hdiag _).1
  have hminus : 0 ≤ H (a • u - b • v) (a • u - b • v) := (hdiag _).1
  have hexp_p : H (a • u + b • v) (a • u + b • v) =
      a ^ 2 * H u u + 2 * a * b * H u v + b ^ 2 * H v v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym v u]
    ring
  have hexp_m : H (a • u - b • v) (a • u - b • v) =
      a ^ 2 * H u u - 2 * a * b * H u v + b ^ 2 * H v v := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym v u]
    ring
  have hquad_u : H u u ≤ b ^ 2 := (hdiag u).2
  have hquad_v : H v v ≤ a ^ 2 := (hdiag v).2
  have hbound : 2 * a * b * |H u v| ≤ a ^ 2 * b ^ 2 + b ^ 2 * a ^ 2 := by
    rw [← abs_of_pos (by positivity : 0 < 2 * a * b), ← abs_mul, abs_le]
    have hp : 0 ≤ a ^ 2 * H u u + 2 * a * b * H u v + b ^ 2 * H v v := by linarith
    have hm : 0 ≤ a ^ 2 * H u u - 2 * a * b * H u v + b ^ 2 * H v v := by linarith
    have h1 : a ^ 2 * H u u + b ^ 2 * H v v ≤ a ^ 2 * b ^ 2 + b ^ 2 * a ^ 2 := by nlinarith
    constructor <;> linarith
  have hfin : 2 * a * b * |H u v| ≤ 2 * a * b * (b * a) := by linarith
  exact le_of_mul_le_mul_left hfin (by positivity : 0 < 2 * a * b)

/-- Operator norm bound `‖fderiv ℝ (fderiv ℝ penaltyPhi) p‖ ≤ 1`. -/
theorem norm_fderiv_fderiv_penaltyPhi_le_one {n : ℕ} (p : Euc[n]) :
    ‖fderiv ℝ (fderiv ℝ (penaltyPhi (n := n))) p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa [Real.norm_eq_abs, one_mul] using penaltyPhi_hessian_opNorm_le_one p u v

/-- The penalized distance functional
`F_ε(x, y) = √(dist x y) + ε * (penaltyPhi x + penaltyPhi y)`. -/
noncomputable def penalizedDist {n : ℕ} (ε : ℝ) (x y : Euc[n]) : ℝ :=
  √(dist x y) + ε * (penaltyPhi x + penaltyPhi y)

/-- Unfolding lemma for `penalizedDist`. -/
lemma penalizedDist_def {n : ℕ} (ε : ℝ) (x y : Euc[n]) :
    penalizedDist ε x y = √(dist x y) + ε * (penaltyPhi x + penaltyPhi y) := by rfl

/-- Continuity of `penalizedDist ε`. -/
theorem continuous_penalizedDist {n : ℕ} (ε : ℝ) :
    Continuous (fun p : Euc[n] × Euc[n] ↦ penalizedDist ε p.1 p.2) := by
  unfold penalizedDist
  exact (continuous_dist.sqrt).add
    (continuous_const.mul ((contDiff_penaltyPhi.continuous.comp continuous_fst).add
      (contDiff_penaltyPhi.continuous.comp continuous_snd)))

/-- Lower bound `ε * (penaltyPhi x + penaltyPhi y) ≤ penalizedDist ε x y`. -/
theorem mul_penaltyPhi_le_penalizedDist {n : ℕ} (ε : ℝ) (x y : Euc[n]) :
    ε * (penaltyPhi x + penaltyPhi y) ≤ penalizedDist ε x y := by
  unfold penalizedDist
  linarith [Real.sqrt_nonneg (dist x y)]

/-! ### Part 2: Properness and Existence of Minimizers -/

/-- Compactness of closed sublevel sets of `penalizedDist ε` on `S × (frontier X \ S)`: for every
`L : ℝ`, `{(x, y) ∈ S × (frontier X \ S) | penalizedDist ε x y ≤ L}` is compact whenever `X` has
`C^2` boundary, `S` is a boundary component of `X`, and `0 < ε`. -/
theorem isCompact_sublevel_penalizedDist {n : ℕ} {X S : Set Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S) (hε : 0 < ε) (L : ℝ) :
    IsCompact {p : Euc[n] × Euc[n] |
      p.1 ∈ S ∧ p.2 ∈ frontier X \ S ∧ penalizedDist ε p.1 p.2 ≤ L} := by
  let A : Set (Euc[n] × Euc[n]) := S ×ˢ (frontier X \ S)
  let B : Set (Euc[n] × Euc[n]) := {p | penalizedDist ε p.1 p.2 ≤ L}
  have hA_cl : IsClosed A := hS.isClosed.prod (hS.isClosed_diff hX)
  have hB_cl : IsClosed B := isClosed_le (continuous_penalizedDist ε) continuous_const
  let R : ℝ := max (L / ε) 0
  have hsub : A ∩ B ⊆ closedBall (0 : Euc[n]) R ×ˢ closedBall (0 : Euc[n]) R := by
    intro p ⟨_, hpL⟩
    have hle : ε * (penaltyPhi p.1 + penaltyPhi p.2) ≤ L :=
      (mul_penaltyPhi_le_penalizedDist ε p.1 p.2).trans hpL
    have hphi1 : penaltyPhi p.1 ≤ L / ε := by
      have h1 : ε * penaltyPhi p.1 ≤ ε * (penaltyPhi p.1 + penaltyPhi p.2) := by
        nlinarith [penaltyPhi_pos p.2]
      exact (le_div_iff₀ hε).mpr (by linarith)
    have hphi2 : penaltyPhi p.2 ≤ L / ε := by
      have h2 : ε * penaltyPhi p.2 ≤ ε * (penaltyPhi p.1 + penaltyPhi p.2) := by
        nlinarith [penaltyPhi_pos p.1]
      exact (le_div_iff₀ hε).mpr (by linarith)
    exact ⟨mem_closedBall_zero_iff.mpr
        ((norm_le_penaltyPhi p.1).trans (hphi1.trans (le_max_left _ _))),
      mem_closedBall_zero_iff.mpr
        ((norm_le_penaltyPhi p.2).trans (hphi2.trans (le_max_left _ _)))⟩
  have hK : IsCompact (closedBall (0 : Euc[n]) R ×ˢ closedBall (0 : Euc[n]) R) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have heq : {p : Euc[n] × Euc[n] |
      p.1 ∈ S ∧ p.2 ∈ frontier X \ S ∧ penalizedDist ε p.1 p.2 ≤ L} = A ∩ B := by
    ext p; simp [A, B, and_assoc]
  rw [heq]
  exact hK.of_isClosed_subset (hA_cl.inter hB_cl) hsub

/-- The penalized distance functional `penalizedDist ε` restricted to `S × (frontier X \ S)` is a
proper map into `ℝ` whenever `X` has `C^2` boundary, `S` is a boundary component of `X`, and
`0 < ε`. -/
theorem isProperMap_penalizedDist {n : ℕ} {X S : Set Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S) (hε : 0 < ε) :
    IsProperMap (fun p : ↥(S ×ˢ (frontier X \ S)) ↦ penalizedDist ε p.1.1 p.1.2) := by
  let f : ↥(S ×ˢ (frontier X \ S)) → ℝ := fun p ↦ penalizedDist ε p.1.1 p.1.2
  have hf_cont : Continuous f := (continuous_penalizedDist ε).comp continuous_subtype_val
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf_cont, fun {K} hK ↦ ?_⟩
  rcases hK.isBounded.subset_closedBall (0 : ℝ) with ⟨L, hL⟩
  have hcl_dom : IsClosed (S ×ˢ (frontier X \ S)) :=
    hS.isClosed.prod (hS.isClosed_diff hX)
  have hemb := hcl_dom.isClosedEmbedding_subtypeVal
  refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
  refine (isCompact_sublevel_penalizedDist hX hS hε L).of_isClosed_subset
    (hemb.isClosedMap _ (hK.isClosed.preimage hf_cont)) ?_
  rintro _ ⟨p, hpK, rfl⟩
  have hpL : penalizedDist ε p.1.1 p.1.2 ≤ L :=
    (le_abs_self _).trans (by simpa [mem_closedBall, Real.dist_eq] using hL hpK)
  exact ⟨p.2.1, p.2.2, hpL⟩

/-- Existence of a minimizing pair `(x, y) ∈ S × (frontier X \ S)` for `penalizedDist ε` for every
`ε > 0`, together with the uniform comparison bound `penalizedDist ε x y ≤ penalizedDist ε x₀ y₀`
for fixed base points `x₀ ∈ S`, `y₀ ∈ frontier X \ S`. -/
theorem exists_isMinOn_penalizedDist {n : ℕ} {X S : Set Euc[n]} {x₀ y₀ : Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ frontier X \ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, ∃ y ∈ frontier X \ S,
      (∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q) ∧
      √(dist x y) ≤ penalizedDist ε x₀ y₀ := by
  let L : ℝ := penalizedDist ε x₀ y₀
  let K : Set (Euc[n] × Euc[n]) :=
    {p | p.1 ∈ S ∧ p.2 ∈ frontier X \ S ∧ penalizedDist ε p.1 p.2 ≤ L}
  have hK_cpct : IsCompact K := isCompact_sublevel_penalizedDist hX hS hε L
  have hK_ne : K.Nonempty := ⟨(x₀, y₀), hx₀, hy₀, le_rfl⟩
  have hex : ∃ p ∈ K, IsMinOn (fun q : Euc[n] × Euc[n] ↦ penalizedDist ε q.1 q.2) K p :=
    hK_cpct.exists_isMinOn hK_ne (continuous_penalizedDist ε).continuousOn
  rcases hex with ⟨⟨x, y⟩, hxy_mem, hmin⟩
  rw [isMinOn_iff] at hmin
  have hxS : x ∈ S := hxy_mem.1
  have hyB : y ∈ frontier X \ S := hxy_mem.2.1
  have hxyL : penalizedDist ε x y ≤ L := hxy_mem.2.2
  refine ⟨x, hxS, y, hyB, ?_, ?_⟩
  · intro p hp q hq
    by_cases hpqL : penalizedDist ε p q ≤ L
    · exact hmin (p, q) ⟨hp, hq, hpqL⟩
    · have hlt : L ≤ penalizedDist ε p q := le_of_not_ge hpqL
      exact le_trans hxyL hlt
  · have hpos1 : 0 ≤ penaltyPhi x := (penaltyPhi_pos x).le
    have hpos2 : 0 ≤ penaltyPhi y := (penaltyPhi_pos y).le
    have hmul : 0 ≤ ε * (penaltyPhi x + penaltyPhi y) := mul_nonneg hε.le (add_nonneg hpos1 hpos2)
    have hsq_le : √(dist x y) ≤ penalizedDist ε x y := by
      rw [penalizedDist_def]
      exact le_add_of_nonneg_right hmul
    exact le_trans hsq_le hxyL

/-- Uniform distance upper bound along minimizers: for base points `x₀ ∈ S`, `y₀ ∈ frontier X \ S`
and any `ε ∈ [0, 1]`, any minimizer `(x, y)` has `dist x y ≤ R₀` where
`R₀ = (penalizedDist 1 x₀ y₀) ^ 2`. -/
theorem dist_le_uniform_of_isMinOn {n : ℕ} {X S : Set Euc[n]} {x₀ y₀ x y : Euc[n]}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q)
    (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ frontier X \ S) :
    dist x y ≤ (penalizedDist 1 x₀ y₀) ^ 2 := by
  have hF_le : √(dist x y) ≤ penalizedDist 1 x₀ y₀ := by
    calc √(dist x y) ≤ penalizedDist ε x y :=
          le_add_of_nonneg_right
            (mul_nonneg hε0 (add_nonneg (penaltyPhi_pos x).le (penaltyPhi_pos y).le))
      _ ≤ penalizedDist ε x₀ y₀ := hmin x₀ hx₀ y₀ hy₀
      _ ≤ penalizedDist 1 x₀ y₀ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hε1
            (add_nonneg (penaltyPhi_pos x₀).le (penaltyPhi_pos y₀).le))
  have h0 : 0 ≤ √(dist x y) := Real.sqrt_nonneg _
  rw [← Real.sq_sqrt dist_nonneg]
  exact pow_le_pow_left₀ h0 hF_le 2

/-! ### Part 3: Non-Touching Lemma, Inward-Looking Corollary, and Normal Convergence -/

/-- If `(x, y) ∈ S × (frontier X \ S)` minimizes `penalizedDist ε`, `dist x y ≤ R₀` with `0 < R₀`,
and `ε < 1 / (2 * √R₀)`, then `openSegment ℝ x y` is disjoint from `frontier X`. -/
theorem openSegment_disjoint_frontier_of_isMinOn {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]}
    {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀) (hdist_le : dist x y ≤ R₀)
    (hε_small : ε < 1 / (2 * √R₀))
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) :
    Disjoint (openSegment ℝ x y) (frontier X) := by
  rw [Set.disjoint_left]
  intro p hp_seg hp_fr
  rcases hp_seg with ⟨a, b, ha, hb, hab, rfl⟩
  let q : Euc[n] := a • x + b • y
  have hx_ne_y : x ≠ y := fun h ↦ by subst h; exact hy.2 hx
  have hR_pos : 0 < dist x y := dist_pos.mpr hx_ne_y
  have hdx : dist x q = b * dist x y := by
    have hq_sub : x - q = b • (x - y) := by
      have ha_eq : a = 1 - b := by linarith
      rw [show q = (1 - b) • x + b • y from ha_eq ▸ rfl]
      module
    rw [dist_eq_norm, hq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb, ← dist_eq_norm]
  have hdy : dist q y = a * dist x y := by
    have hq_sub : q - y = a • (x - y) := by
      have hb_eq : b = 1 - a := by linarith
      rw [show q = a • x + (1 - a) • y from hb_eq ▸ rfl]
      module
    rw [dist_eq_norm, hq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, ← dist_eq_norm]
  have hsq_diff : ∀ u v : ℝ, 0 < u → v < u → 0 ≤ v →
      √v - √u ≤ -(u - v) / (2 * √u) := fun u v hu hvu hv0 ↦ by
    have hsum_pos : 0 < √v + √u :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg v) (Real.sqrt_pos.mpr hu)
    have hmul : (√v - √u) * (√v + √u) = v - u := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hu.le, Real.sq_sqrt hv0]
    have hdiv : √v - √u = -(u - v) / (√v + √u) := by
      rw [eq_div_iff hsum_pos.ne']; linarith
    rw [hdiv]
    have hle : √v + √u ≤ 2 * √u := by
      have : √v ≤ √u := Real.sqrt_le_sqrt hvu.le; linarith
    have hneg_num : -(u - v) ≤ 0 := by linarith
    have hinv : (2 * √u)⁻¹ ≤ (√v + √u)⁻¹ := inv_anti₀ hsum_pos hle
    calc -(u - v) / (√v + √u) = -(u - v) * (√v + √u)⁻¹ := div_eq_mul_inv _ _
      _ ≤ -(u - v) * (2 * √u)⁻¹ := by nlinarith [hinv, hneg_num]
      _ = -(u - v) / (2 * √u) := (div_eq_mul_inv _ _).symm
  by_cases hqS : q ∈ S
  · have hF_le := hmin q hqS y hy
    have hphi_le : penaltyPhi q - penaltyPhi x ≤ dist x q :=
      (le_abs_self _).trans (by rw [dist_comm]; exact abs_penaltyPhi_sub_le_dist q x)
    have hdy_lt : dist q y < dist x y := by nlinarith
    have hsq := hsq_diff (dist x y) (dist q y) hR_pos hdy_lt dist_nonneg
    have hR_sub : dist x y - dist q y = b * dist x y := by
      rw [hdy]; calc dist x y - a * dist x y = (1 - a) * dist x y := by ring
        _ = b * dist x y := by rw [← hab]; ring
    rw [hR_sub] at hsq
    have hdx_pos : 0 < b * dist x y := mul_pos hb hR_pos
    have hsqrt_le : √(dist x y) ≤ √R₀ := Real.sqrt_le_sqrt hdist_le
    have hcmp : √(dist q y) - √(dist x y) + ε * (penaltyPhi q - penaltyPhi x) < 0 := by
      have h1 : ε * (penaltyPhi q - penaltyPhi x) ≤ ε * (b * dist x y) := by
        rw [← hdx]; exact mul_le_mul_of_nonneg_left hphi_le hε.le
      have h2 : -(b * dist x y) / (2 * √(dist x y)) ≤ -(b * dist x y) / (2 * √R₀) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hdx_pos.le (by positivity) (by linarith)
      have h3 : -(b * dist x y) / (2 * √R₀) + ε * (b * dist x y) =
          (b * dist x y) * (ε - 1 / (2 * √R₀)) := by ring
      have h4 : (b * dist x y) * (ε - 1 / (2 * √R₀)) < 0 :=
        mul_neg_of_pos_of_neg hdx_pos (sub_neg.mpr hε_small)
      linarith
    unfold penalizedDist at hF_le
    linarith
  · have hqB : q ∈ frontier X \ S := ⟨hp_fr, hqS⟩
    have hF_le := hmin x hx q hqB
    have hphi_le : penaltyPhi q - penaltyPhi y ≤ dist q y :=
      (le_abs_self _).trans (abs_penaltyPhi_sub_le_dist q y)
    have hdx_lt : dist x q < dist x y := by nlinarith
    have hsq := hsq_diff (dist x y) (dist x q) hR_pos hdx_lt dist_nonneg
    have hR_sub : dist x y - dist x q = a * dist x y := by
      rw [hdx]; calc dist x y - b * dist x y = (1 - b) * dist x y := by ring
        _ = a * dist x y := by rw [← hab]; ring
    rw [hR_sub] at hsq
    have hdy_pos : 0 < a * dist x y := mul_pos ha hR_pos
    have hsqrt_le : √(dist x y) ≤ √R₀ := Real.sqrt_le_sqrt hdist_le
    have hcmp : √(dist x q) - √(dist x y) + ε * (penaltyPhi q - penaltyPhi y) < 0 := by
      have h1 : ε * (penaltyPhi q - penaltyPhi y) ≤ ε * (a * dist x y) := by
        rw [← hdy]; exact mul_le_mul_of_nonneg_left hphi_le hε.le
      have h2 : -(a * dist x y) / (2 * √(dist x y)) ≤ -(a * dist x y) / (2 * √R₀) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hdy_pos.le (by positivity) (by linarith)
      have h3 : -(a * dist x y) / (2 * √R₀) + ε * (a * dist x y) =
          (a * dist x y) * (ε - 1 / (2 * √R₀)) := by ring
      have h4 : (a * dist x y) * (ε - 1 / (2 * √R₀)) < 0 :=
        mul_neg_of_pos_of_neg hdy_pos (sub_neg.mpr hε_small)
      linarith
    unfold penalizedDist at hF_le
    linarith

/-- The unit vector `↑_x^y = ‖y - x‖⁻¹ • (y - x)` from `x` toward `y`. -/
noncomputable def unitVec {n : ℕ} (x y : Euc[n]) : Euc[n] :=
  ‖y - x‖⁻¹ • (y - x)

/-- Unfolding lemma for `unitVec`. -/
lemma unitVec_def {n : ℕ} (x y : Euc[n]) :
    unitVec x y = ‖y - x‖⁻¹ • (y - x) := by rfl

/-- `unitVec y x = -unitVec x y`. -/
theorem unitVec_symm {n : ℕ} (x y : Euc[n]) : unitVec y x = -unitVec x y := by
  rw [unitVec, unitVec, ← neg_sub y x, norm_neg, smul_neg]

/-- For distinct points `x ≠ y`, `‖unitVec x y‖ = 1`. -/
theorem norm_unitVec {n : ℕ} {x y : Euc[n]} (hne : x ≠ y) :
    ‖unitVec x y‖ = 1 := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Away from the diagonal (`x ≠ y`), the Euclidean distance `(p, q) ↦ dist p q` on `ℝⁿ × ℝⁿ`
is `C^2` at `(x, y)`. -/
theorem contDiffAt_dist_prod {n : ℕ} {x y : Euc[n]} (hne : x ≠ y) :
    ContDiffAt ℝ 2 (fun p : Euc[n] × Euc[n] ↦ dist p.1 p.2) (x, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : Euc[n] × Euc[n] ↦ ‖p.1 - p.2‖ ^ 2) (x, y) :=
    (contDiff_norm_sq ℝ).contDiffAt.comp (x, y) (contDiff_fst.sub contDiff_snd).contDiffAt
  have hsq_ne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have h2 : ContDiffAt ℝ ∞ (fun p : Euc[n] × Euc[n] ↦ √(‖p.1 - p.2‖ ^ 2)) (x, y) :=
    (Real.contDiffAt_sqrt hsq_ne).comp (x, y) h1
  refine (h2.of_le (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- Away from the diagonal (`x ≠ y`), the penalized distance `(p, q) ↦ penalizedDist ε p q` on
`ℝⁿ × ℝⁿ` is `C^2` at `(x, y)`. -/
theorem contDiffAt_penalizedDist {n : ℕ} {x y : Euc[n]} (ε : ℝ) (hne : x ≠ y) :
    ContDiffAt ℝ 2 (fun p : Euc[n] × Euc[n] ↦ penalizedDist ε p.1 p.2) (x, y) := by
  have hdist_pos : 0 < dist x y := dist_pos.mpr hne
  have hsqrt : ContDiffAt ℝ 2 (fun p : Euc[n] × Euc[n] ↦ √(dist p.1 p.2)) (x, y) :=
    (Real.contDiffAt_sqrt hdist_pos.ne').comp (x, y) (contDiffAt_dist_prod hne)
  have hphi_raw : ContDiffAt ℝ ∞ (fun p : Euc[n] × Euc[n] ↦
      ε * (penaltyPhi p.1 + penaltyPhi p.2)) (x, y) :=
    contDiffAt_const.mul ((contDiff_penaltyPhi.contDiffAt.comp (x, y) contDiffAt_fst).add
      (contDiff_penaltyPhi.contDiffAt.comp (x, y) contDiffAt_snd))
  exact hsqrt.add (hphi_raw.of_le (by simp))

/-- First-variation tangential inner product bound at `x`:
`|⟪unitVec x y, v⟫_ℝ| ≤ 2 * ε * √(dist x y) * ‖v‖` for `v ∈ tangentSpace X x`. -/
theorem abs_inner_unitVec_le_left {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) (hε : 0 ≤ ε)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q)
    {v : Euc[n]} (hv : v ∈ tangentSpace X x) :
    |⟪unitVec x y, v⟫_ℝ| ≤ 2 * ε * √(dist x y) * ‖v‖ := by
  have hne : x ≠ y := fun h ↦ by subst h; exact hy.2 hx
  have hdist_pos : 0 < dist x y := dist_pos.mpr hne
  have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hfv := firstVariation_left_eq_zero_of_isMinOn hX hS hx hy
    (contDiffAt_penalizedDist ε hne) hmin hv
  have hleft_d : HasFDerivAt (fun p ↦ penalizedDist ε p y)
      ((-(2 * √(dist x y))⁻¹ • innerSL ℝ (unitVec x y)) +
        ε • fderiv ℝ (penaltyPhi (n := n)) x) x := by
    have hsq_norm :
        HasFDerivAt (fun p : Euc[n] ↦ ‖p - y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - y)) x := by
      have h := ((hasFDerivAt_id x).sub_const y).norm_sq
      refine h.congr_fderiv ?_
      ext w; simp
    have hdist_d : HasFDerivAt (fun p : Euc[n] ↦ dist p y) (innerSL ℝ (-unitVec x y)) x := by
      have h1 := hsq_norm.sqrt (pow_ne_zero 2 hR_pos.ne')
      have heq_f : (fun p : Euc[n] ↦ √(‖p - y‖ ^ 2)) = fun p ↦ dist p y := by
        ext p; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
      rw [heq_f] at h1
      refine h1.congr_fderiv ?_
      ext w
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq
        (norm_nonneg _), unitVec, inner_neg_left, real_inner_smul_left, ← neg_sub y x, norm_neg]
      have hne_norm : ‖y - x‖ ≠ 0 := by rw [norm_sub_rev]; exact hR_pos.ne'
      field_simp [hne_norm]
    have hsqrt_d : HasFDerivAt (fun p : Euc[n] ↦ √(dist p y))
        ((2 * √(dist x y))⁻¹ • innerSL ℝ (-unitVec x y)) x := by
      simpa [one_div] using hdist_d.sqrt hdist_pos.ne'
    have hphi_d : HasFDerivAt (fun p : Euc[n] ↦ ε * (penaltyPhi p + penaltyPhi y))
        (ε • fderiv ℝ (penaltyPhi (n := n)) x) x := by
      have h := ((hasFDerivAt_penaltyPhi x).add_const (penaltyPhi y)).const_smul ε
      rw [(hasFDerivAt_penaltyPhi x).fderiv]
      exact h
    refine (hsqrt_d.add hphi_d).congr_fderiv ?_
    ext w
    simp [add_apply, smul_apply, smul_eq_mul, unitVec]
  rw [hleft_d.fderiv] at hfv
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply] at hfv
  have h2sq_pos : 0 < 2 * √(dist x y) := by positivity
  have heq_inn :
      ⟪unitVec x y, v⟫_ℝ = 2 * √(dist x y) * (ε * fderiv ℝ (penaltyPhi (n := n)) x v) := by
    have h1 : (2 * √(dist x y))⁻¹ * ⟪unitVec x y, v⟫_ℝ =
        ε * fderiv ℝ (penaltyPhi (n := n)) x v := by linarith
    rw [← h1]
    field_simp [h2sq_pos.ne']
  rw [heq_inn, abs_mul, abs_of_pos h2sq_pos, abs_mul, abs_of_nonneg hε]
  have hphi_b : |fderiv ℝ (penaltyPhi (n := n)) x v| ≤ ‖v‖ := by
    calc |fderiv ℝ (penaltyPhi (n := n)) x v| = ‖fderiv ℝ (penaltyPhi (n := n)) x v‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (penaltyPhi (n := n)) x‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_fderiv_penaltyPhi_le_one x) (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  calc 2 * √(dist x y) * (ε * |fderiv ℝ (penaltyPhi (n := n)) x v|)
      ≤ 2 * √(dist x y) * (ε * ‖v‖) := by gcongr
    _ = 2 * ε * √(dist x y) * ‖v‖ := by ring

/-- First-variation tangential inner product bound at `y`:
`|⟪unitVec y x, w⟫_ℝ| ≤ 2 * ε * √(dist x y) * ‖w‖` for `w ∈ tangentSpace X y`. -/
theorem abs_inner_unitVec_le_right {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) (hε : 0 ≤ ε)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q)
    {w : Euc[n]} (hw : w ∈ tangentSpace X y) :
    |⟪unitVec y x, w⟫_ℝ| ≤ 2 * ε * √(dist x y) * ‖w‖ := by
  have hne : x ≠ y := fun h ↦ by subst h; exact hy.2 hx
  have hdist_pos : 0 < dist x y := dist_pos.mpr hne
  have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hfv := firstVariation_right_eq_zero_of_isMinOn hX hS hx hy
    (contDiffAt_penalizedDist ε hne) hmin hw
  have hright_d : HasFDerivAt (fun q ↦ penalizedDist ε x q)
      ((-(2 * √(dist x y))⁻¹ • innerSL ℝ (unitVec y x)) +
        ε • fderiv ℝ (penaltyPhi (n := n)) y) y := by
    have hsq_norm :
        HasFDerivAt (fun q : Euc[n] ↦ ‖x - q‖ ^ 2) ((2 : ℝ) • innerSL ℝ (-(x - y))) y := by
      have h := ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)).norm_sq
      refine h.congr_fderiv ?_
      ext u; simp
    have hdist_d : HasFDerivAt (fun q : Euc[n] ↦ dist x q) (innerSL ℝ (-unitVec y x)) y := by
      have h1 := hsq_norm.sqrt (pow_ne_zero 2 hR_pos.ne')
      have heq_f : (fun q : Euc[n] ↦ √(‖x - q‖ ^ 2)) = fun q ↦ dist x q := by
        ext q; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
      rw [heq_f] at h1
      refine h1.congr_fderiv ?_
      ext u
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq
        (norm_nonneg _), unitVec, inner_neg_left, real_inner_smul_left]
      ring
    have hsqrt_d : HasFDerivAt (fun q : Euc[n] ↦ √(dist x q))
        ((2 * √(dist x y))⁻¹ • innerSL ℝ (-unitVec y x)) y := by
      simpa [one_div] using hdist_d.sqrt hdist_pos.ne'
    have hphi_d : HasFDerivAt (fun q : Euc[n] ↦ ε * (penaltyPhi x + penaltyPhi q))
        (ε • fderiv ℝ (penaltyPhi (n := n)) y) y := by
      have h := ((hasFDerivAt_penaltyPhi y).const_add (penaltyPhi x)).const_smul ε
      rw [(hasFDerivAt_penaltyPhi y).fderiv]
      exact h
    refine (hsqrt_d.add hphi_d).congr_fderiv ?_
    ext u
    simp [add_apply, smul_apply, smul_eq_mul, unitVec]
  rw [hright_d.fderiv] at hfv
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply] at hfv
  have h2sq_pos : 0 < 2 * √(dist x y) := by positivity
  have heq_inn :
      ⟪unitVec y x, w⟫_ℝ = 2 * √(dist x y) * (ε * fderiv ℝ (penaltyPhi (n := n)) y w) := by
    have h1 : (2 * √(dist x y))⁻¹ * ⟪unitVec y x, w⟫_ℝ =
        ε * fderiv ℝ (penaltyPhi (n := n)) y w := by linarith
    rw [← h1]
    field_simp [h2sq_pos.ne']
  rw [heq_inn, abs_mul, abs_of_pos h2sq_pos, abs_mul, abs_of_nonneg hε]
  have hphi_b : |fderiv ℝ (penaltyPhi (n := n)) y w| ≤ ‖w‖ := by
    calc |fderiv ℝ (penaltyPhi (n := n)) y w| = ‖fderiv ℝ (penaltyPhi (n := n)) y w‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (penaltyPhi (n := n)) y‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (norm_fderiv_penaltyPhi_le_one y) (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  calc 2 * √(dist x y) * (ε * |fderiv ℝ (penaltyPhi (n := n)) y w|)
      ≤ 2 * √(dist x y) * (ε * ‖w‖) := by gcongr
    _ = 2 * ε * √(dist x y) * ‖w‖ := by ring

/-- Tangential projection bound at `x`:
`‖tangentialProj X x (unitVec x y)‖ ≤ 2 * ε * √(dist x y)`. -/
theorem norm_tangentialProj_unitVec_le_left {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) (hε : 0 ≤ ε)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q) :
    ‖tangentialProj X x (unitVec x y)‖ ≤ 2 * ε * √(dist x y) := by
  let p := tangentialProj X x (unitVec x y)
  by_cases hp : p = 0
  · change ‖p‖ ≤ _
    rw [hp, norm_zero]; positivity
  have hp_mem : p ∈ tangentSpace X x := tangentialProj_mem_tangentSpace hX (hS.subset_frontier hx) _
  have hsq : ‖p‖ ^ 2 = ⟪unitVec x y, p⟫_ℝ := by
    have hnu : ⟪outwardUnitNormal X x, p⟫_ℝ = 0 := mem_tangentSpace_iff.mp hp_mem
    have hdecomp :
        unitVec x y = p + ⟪outwardUnitNormal X x, unitVec x y⟫_ℝ • outwardUnitNormal X x := by
      simp [p, tangentialProj_apply]
    conv_rhs => rw [hdecomp]
    rw [inner_add_left, real_inner_smul_left, hnu, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hbound := abs_inner_unitVec_le_left hX hS hx hy hε hmin hp_mem
  rw [← hsq, abs_of_nonneg (sq_nonneg ‖p‖)] at hbound
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h1 : ‖p‖ * ‖p‖ ≤ (2 * ε * √(dist x y)) * ‖p‖ := by
    linarith [show ‖p‖ ^ 2 = ‖p‖ * ‖p‖ by ring]
  exact le_of_mul_le_mul_right h1 hp_pos

/-- Tangential projection bound at `y`:
`‖tangentialProj X y (unitVec y x)‖ ≤ 2 * ε * √(dist x y)`. -/
theorem norm_tangentialProj_unitVec_le_right {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) (hε : 0 ≤ ε)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q) :
    ‖tangentialProj X y (unitVec y x)‖ ≤ 2 * ε * √(dist x y) := by
  let p := tangentialProj X y (unitVec y x)
  by_cases hp : p = 0
  · change ‖p‖ ≤ _
    rw [hp, norm_zero]; positivity
  have hp_mem : p ∈ tangentSpace X y := tangentialProj_mem_tangentSpace hX hy.1 _
  have hsq : ‖p‖ ^ 2 = ⟪unitVec y x, p⟫_ℝ := by
    have hnu : ⟪outwardUnitNormal X y, p⟫_ℝ = 0 := mem_tangentSpace_iff.mp hp_mem
    have hdecomp :
        unitVec y x = p + ⟪outwardUnitNormal X y, unitVec y x⟫_ℝ • outwardUnitNormal X y := by
      simp [p, tangentialProj_apply]
    conv_rhs => rw [hdecomp]
    rw [inner_add_left, real_inner_smul_left, hnu, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hbound := abs_inner_unitVec_le_right hX hS hx hy hε hmin hp_mem
  rw [← hsq, abs_of_nonneg (sq_nonneg ‖p‖)] at hbound
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h1 : ‖p‖ * ‖p‖ ≤ (2 * ε * √(dist x y)) * ‖p‖ := by
    linarith [show ‖p‖ ^ 2 = ‖p‖ * ‖p‖ by ring]
  exact le_of_mul_le_mul_right h1 hp_pos

/-- Normal alignment bounds at `x` and `y`: for a minimizing pair `(x, y)` with
`openSegment ℝ x y ⊆ X` and `2 * ε * √(dist x y) ≤ 1`, the radicand `1 - (2 * ε * √(dist x y)) ^ 2`
is nonnegative and both `a = ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ` and
`b = ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ` lie in `[√(1 - (2 * ε * √(dist x y)) ^ 2), 1]`. -/
theorem normal_alignment_bounds {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]} {ε : ℝ}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) (hε : 0 ≤ ε)
    (hseg : openSegment ℝ x y ⊆ X)
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, penalizedDist ε x y ≤ penalizedDist ε p q)
    (hsmall : 2 * ε * √(dist x y) ≤ 1) :
    √(1 - (2 * ε * √(dist x y)) ^ 2) ≤ ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ ∧
      ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ ≤ 1 ∧
    √(1 - (2 * ε * √(dist x y)) ^ 2) ≤ ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ ∧
      ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ ≤ 1 ∧
    0 ≤ 1 - (2 * ε * √(dist x y)) ^ 2 := by
  have hne : x ≠ y := fun h ↦ by subst h; exact hy.2 hx
  have hR_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hR_pos' : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hx_nonneg : 0 ≤ ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ := by
    rw [inner_neg_right, unitVec, real_inner_smul_left, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hR_pos.le)
      (inner_sub_outwardUnitNormal_nonpos hX (hS.subset_frontier hx) hseg)
  have hy_nonneg : 0 ≤ ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ := by
    rw [inner_neg_right, unitVec, real_inner_smul_left, neg_nonneg]
    have hseg_sym : openSegment ℝ y x ⊆ X := by rwa [openSegment_symm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hR_pos'.le)
      (inner_sub_outwardUnitNormal_nonpos hX hy.1 hseg_sym)
  have hx_pyth := norm_sq_eq_norm_sq_tangentialProj_add_inner_sq
    hX (hS.subset_frontier hx) (unitVec x y)
  have hy_pyth := norm_sq_eq_norm_sq_tangentialProj_add_inner_sq hX hy.1 (unitVec y x)
  rw [norm_unitVec hne, one_pow] at hx_pyth
  rw [norm_unitVec hne.symm, one_pow] at hy_pyth
  have htx := norm_tangentialProj_unitVec_le_left hX hS hx hy hε hmin
  have hty := norm_tangentialProj_unitVec_le_right hX hS hx hy hε hmin
  have htx_sq : ‖tangentialProj X x (unitVec x y)‖ ^ 2 ≤ (2 * ε * √(dist x y)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htx 2
  have hty_sq : ‖tangentialProj X y (unitVec y x)‖ ^ 2 ≤ (2 * ε * √(dist x y)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hty 2
  have hx_sq : ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ ^ 2 =
      1 - ‖tangentialProj X x (unitVec x y)‖ ^ 2 := by
    rw [inner_neg_right, neg_sq]; linarith
  have hy_sq : ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ ^ 2 =
      1 - ‖tangentialProj X y (unitVec y x)‖ ^ 2 := by
    rw [inner_neg_right, neg_sq]; linarith
  have hx_le1 : ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ ≤ 1 := by
    have h1 : ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ ^ 2 ≤ 1 ^ 2 := by
      linarith [sq_nonneg ‖tangentialProj X x (unitVec x y)‖]
    nlinarith [hx_nonneg]
  have hy_le1 : ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ ≤ 1 := by
    have h1 : ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ ^ 2 ≤ 1 ^ 2 := by
      linarith [sq_nonneg ‖tangentialProj X y (unitVec y x)‖]
    nlinarith [hy_nonneg]
  have hx_ge : √(1 - (2 * ε * √(dist x y)) ^ 2) ≤ ⟪unitVec x y, -outwardUnitNormal X x⟫_ℝ := by
    rw [← Real.sqrt_sq hx_nonneg]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy_ge : √(1 - (2 * ε * √(dist x y)) ^ 2) ≤ ⟪unitVec y x, -outwardUnitNormal X y⟫_ℝ := by
    rw [← Real.sqrt_sq hy_nonneg]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrad : 0 ≤ 1 - (2 * ε * √(dist x y)) ^ 2 := by
    have hsq : (2 * ε * √(dist x y)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hε) (Real.sqrt_nonneg _)) hsmall 2
    linarith
  exact ⟨hx_ge, hx_le1, hy_ge, hy_le1, hrad⟩

/-- Asymptotic normal alignment as `ε → 0⁺`: for any connected `C^2` boundary domain `X`, boundary
component `S` with base points `x₀ ∈ S`, `y₀ ∈ frontier X \ S`, and family `(xFam ε, yFam ε)` of
minimizers of `penalizedDist ε` on `S × (frontier X \ S)` for `ε > 0`, both endpoint inner products
`⟪unitVec (xFam ε) (yFam ε), -outwardUnitNormal X (xFam ε)⟫_ℝ` and
`⟪unitVec (yFam ε) (xFam ε), -outwardUnitNormal X (yFam ε)⟫_ℝ` converge to `1` along `𝓝[>] 0`. -/
theorem tendsto_normal_alignment_of_isMinOn {n : ℕ} {X S : Set Euc[n]} {x₀ y₀ : Euc[n]}
    {xFam yFam : ℝ → Euc[n]}
    (hX : HasC2Boundary X) (hconn : IsConnected X) (hS : IsBoundaryComponent X S)
    (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ frontier X \ S)
    (hxFam : ∀ ε > 0, xFam ε ∈ S) (hyFam : ∀ ε > 0, yFam ε ∈ frontier X \ S)
    (hmin : ∀ ε > 0, ∀ p ∈ S, ∀ q ∈ frontier X \ S,
      penalizedDist ε (xFam ε) (yFam ε) ≤ penalizedDist ε p q) :
    Tendsto (fun ε ↦ ⟪unitVec (xFam ε) (yFam ε), -outwardUnitNormal X (xFam ε)⟫_ℝ)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε ↦ ⟪unitVec (yFam ε) (xFam ε), -outwardUnitNormal X (yFam ε)⟫_ℝ)
      (𝓝[>] 0) (𝓝 1) := by
  let R₀ : ℝ := (penalizedDist 1 x₀ y₀) ^ 2
  have hF1_pos : 0 < penalizedDist 1 x₀ y₀ := by
    rw [penalizedDist_def]
    linarith [Real.sqrt_nonneg (dist x₀ y₀), penaltyPhi_pos x₀, penaltyPhi_pos y₀]
  have hR₀_pos : 0 < R₀ := sq_pos_of_pos hF1_pos
  have hsqR₀_pos : 0 < √R₀ := Real.sqrt_pos.mpr hR₀_pos
  let δ : ℝ := min 1 (1 / (4 * √R₀))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let lower : ℝ → ℝ := fun ε ↦ √(1 - (2 * ε * √R₀) ^ 2)
  have hlower_cont : Continuous lower := by
    unfold lower; fun_prop
  have hlower_tendsto : Tendsto lower (𝓝[>] 0) (𝓝 1) := by
    have h0 : lower 0 = 1 := by simp [lower]
    exact h0 ▸ (hlower_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (lower ε ≤ ⟪unitVec (xFam ε) (yFam ε), -outwardUnitNormal X (xFam ε)⟫_ℝ ∧
        ⟪unitVec (xFam ε) (yFam ε), -outwardUnitNormal X (xFam ε)⟫_ℝ ≤ 1) ∧
      (lower ε ≤ ⟪unitVec (yFam ε) (xFam ε), -outwardUnitNormal X (yFam ε)⟫_ℝ ∧
        ⟪unitVec (yFam ε) (xFam ε), -outwardUnitNormal X (yFam ε)⟫_ℝ ≤ 1) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)]
      with ε hε_pos hε_lt
    have hε_pos' : 0 < ε := hε_pos
    have hε_lt' : ε < δ := hε_lt
    have hε1 : ε ≤ 1 := hε_lt'.le.trans (min_le_left _ _)
    have hε_quarter : ε ≤ 1 / (4 * √R₀) := hε_lt'.le.trans (min_le_right _ _)
    have hε_nonTouch : ε < 1 / (2 * √R₀) := by
      refine hε_quarter.trans_lt ?_
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    have hdist : dist (xFam ε) (yFam ε) ≤ R₀ :=
      dist_le_uniform_of_isMinOn hε_pos'.le hε1 (hmin ε hε_pos') hx₀ hy₀
    have hdisj : Disjoint (openSegment ℝ (xFam ε) (yFam ε)) (frontier X) :=
      openSegment_disjoint_frontier_of_isMinOn hε_pos' hR₀_pos hdist hε_nonTouch
        (hmin ε hε_pos') (hxFam ε hε_pos') (hyFam ε hε_pos')
    have hseg : openSegment ℝ (xFam ε) (yFam ε) ⊆ X :=
      openSegment_subset_of_disjoint_frontier hX hconn hS
        (hxFam ε hε_pos') (hyFam ε hε_pos') hdisj
    have h2εR₀ : 2 * ε * √R₀ ≤ 1 / 2 := by
      calc 2 * ε * √R₀ ≤ 2 * (1 / (4 * √R₀)) * √R₀ := by gcongr
        _ = 1 / 2 := by field_simp [hsqR₀_pos.ne']; norm_num
    have h2εd_le : 2 * ε * √(dist (xFam ε) (yFam ε)) ≤ 2 * ε * √R₀ := by
      gcongr
    have hbounds := normal_alignment_bounds hX hS (hxFam ε hε_pos') (hyFam ε hε_pos')
      hε_pos'.le hseg (hmin ε hε_pos') (by linarith)
    have hlow_le : lower ε ≤ √(1 - (2 * ε * √(dist (xFam ε) (yFam ε))) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hsq : (2 * ε * √(dist (xFam ε) (yFam ε))) ^ 2 ≤ (2 * ε * √R₀) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2εd_le 2
      linarith
    exact ⟨⟨hlow_le.trans hbounds.1, hbounds.2.1⟩,
      ⟨hlow_le.trans hbounds.2.2.1, hbounds.2.2.2.1⟩⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds
      (hev.mono fun _ h ↦ h.1.1) (hev.mono fun _ h ↦ h.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds
      (hev.mono fun _ h ↦ h.2.1) (hev.mono fun _ h ↦ h.2.2)⟩

/-! ### Part 4: Matched Orthonormal Bases of `T_x(∂X)` and `T_y(∂X)` -/

private noncomputable def unitReflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) : E ≃ₗᵢ[ℝ] E := by
  classical
  exact if hw : w = 0 then LinearIsometryEquiv.refl ℝ E
  else
    let c : ℝ := 2 / ‖w‖ ^ 2
    let f : E →ₗ[ℝ] E :=
      { toFun := fun v ↦ v - (c * ⟪w, v⟫_ℝ) • w
        map_add' := fun u v ↦ by rw [inner_add_right]; module
        map_smul' := fun r v ↦ by simp only [real_inner_smul_right, RingHom.id_apply]; module }
    { toLinearEquiv :=
        { toFun := f
          invFun := f
          map_add' := f.map_add'
          map_smul' := f.map_smul'
          left_inv := fun v ↦ by
            have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
            have hlin : f (f v) = (f v) - (c * ⟪w, f v⟫_ℝ) • w := rfl
            have hf1 : ∀ x, f x = x - (c * ⟪w, x⟫_ℝ) • w := fun _ ↦ rfl
            have hinner : ⟪w, f v⟫_ℝ = -⟪w, v⟫_ℝ := by
              rw [hf1 v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
              dsimp [c]; field_simp [hw2]; ring
            change f (f v) = v
            rw [hlin, hinner, hf1 v]
            module
          right_inv := fun v ↦ by
            have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
            have hlin : f (f v) = (f v) - (c * ⟪w, f v⟫_ℝ) • w := rfl
            have hf1 : ∀ x, f x = x - (c * ⟪w, x⟫_ℝ) • w := fun _ ↦ rfl
            have hinner : ⟪w, f v⟫_ℝ = -⟪w, v⟫_ℝ := by
              rw [hf1 v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
              dsimp [c]; field_simp [hw2]; ring
            change f (f v) = v
            rw [hlin, hinner, hf1 v]
            module }
      norm_map' := fun v ↦ by
        have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hf1 : ∀ x, f x = x - (c * ⟪w, x⟫_ℝ) • w := fun _ ↦ rfl
        have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [hf1 v, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
          have hcomm : ⟪v, w⟫_ℝ = ⟪w, v⟫_ℝ := real_inner_comm w v
          rw [hcomm]
          have hzero : 2 * (c * ⟪w, v⟫_ℝ * ⟪w, v⟫_ℝ) - (c * ⟪w, v⟫_ℝ) ^ 2 * ‖w‖ ^ 2 = 0 := by
            dsimp [c]; field_simp [hw2]; ring
          linarith
        change ‖f v‖ = ‖v‖
        nlinarith [norm_nonneg (f v), norm_nonneg v] }

private lemma unitReflection_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (v : E) :
    unitReflection w v = v - (2 / ‖w‖ ^ 2 * ⟪w, v⟫_ℝ) • w := by
  classical
  simp only [unitReflection, dite_eq_right_of_eq_false (eq_false hw)]
  rfl

private lemma exists_unitVec_isometry_close {n : ℕ} {a b : Euc[n]} {δ : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hclose : ‖a - b‖ ≤ δ) (hδ : δ ≤ 1) :
    ∃ T : Euc[n] ≃ₗᵢ[ℝ] Euc[n], T a = b ∧
      ∀ v : Euc[n], ⟪a, v⟫_ℝ = 0 → ‖T v - v‖ ≤ 4 * δ * ‖v‖ := by
  have hab_sq : ‖a + b‖ ^ 2 = 4 - ‖a - b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, ha, hb]; ring
  have hab_ge1 : 1 ≤ ‖a + b‖ := by
    have h1 : ‖a - b‖ ^ 2 ≤ 1 := by
      have : 0 ≤ ‖a - b‖ := norm_nonneg _
      nlinarith
    have h2 : (1 : ℝ) ^ 2 ≤ ‖a + b‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (a + b)]
  have hab_ne : a + b ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let T : Euc[n] ≃ₗᵢ[ℝ] Euc[n] := (unitReflection (a + b)).trans (unitReflection b)
  refine ⟨T, ?_, fun v hv ↦ ?_⟩
  · have h1 : unitReflection (a + b) a = -b := by
      rw [unitReflection_apply hab_ne, inner_add_left, real_inner_self_eq_norm_sq, ha, one_pow]
      have hden : ‖a + b‖ ^ 2 = 2 * (1 + ⟪b, a⟫_ℝ) := by
        rw [norm_add_sq_real, ha, hb, real_inner_comm a b]; ring
      rw [hden]
      have hne1 : 1 + ⟪b, a⟫_ℝ ≠ 0 := by
        intro hz
        have hzero : ‖a + b‖ ^ 2 = 0 := by rw [hden, hz, mul_zero]
        have hpos : 0 < ‖a + b‖ ^ 2 := by nlinarith [hab_ge1]
        exact hpos.ne' hzero
      have hc : 2 / (2 * (1 + ⟪b, a⟫_ℝ)) * (1 + ⟪b, a⟫_ℝ) = 1 := by field_simp [hne1]
      rw [hc, one_smul]
      abel
    change unitReflection b (unitReflection (a + b) a) = b
    rw [h1, map_neg, unitReflection_apply hb_ne, hb, one_pow, real_inner_self_eq_norm_sq, hb]
    norm_num
    module
  · have hinner_bv : |⟪b, v⟫_ℝ| ≤ δ * ‖v‖ := by
      have heq : ⟪b, v⟫_ℝ = ⟪b - a, v⟫_ℝ := by rw [inner_sub_left, hv, sub_zero]
      rw [heq]
      calc |⟪b - a, v⟫_ℝ| ≤ ‖b - a‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖a - b‖ * ‖v‖ := by rw [norm_sub_rev]
        _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right hclose (norm_nonneg v)
    have hstep1 : ‖unitReflection (a + b) v - v‖ ≤ 2 * δ * ‖v‖ := by
      rw [unitReflection_apply hab_ne, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        inner_add_left, hv, zero_add, abs_mul, abs_of_pos (by positivity : 0 < 2 / ‖a + b‖ ^ 2)]
      calc 2 / ‖a + b‖ ^ 2 * |⟪b, v⟫_ℝ| * ‖a + b‖
          = (2 / ‖a + b‖) * |⟪b, v⟫_ℝ| := by
              have hne : ‖a + b‖ ≠ 0 := by linarith
              field_simp [hne]
        _ ≤ 2 * |⟪b, v⟫_ℝ| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact div_le_self (by positivity) hab_ge1
        _ ≤ 2 * (δ * ‖v‖) := mul_le_mul_of_nonneg_left hinner_bv (by positivity)
        _ = 2 * δ * ‖v‖ := by ring
    have hstep2 : ‖unitReflection b v - v‖ ≤ 2 * δ * ‖v‖ := by
      rw [unitReflection_apply hb_ne, hb, one_pow, div_one, sub_sub_cancel_left, norm_neg,
        norm_smul, Real.norm_eq_abs, hb, mul_one, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      calc 2 * |⟪b, v⟫_ℝ| ≤ 2 * (δ * ‖v‖) := mul_le_mul_of_nonneg_left hinner_bv (by positivity)
        _ = 2 * δ * ‖v‖ := by ring
    change ‖unitReflection b (unitReflection (a + b) v) - v‖ ≤ 4 * δ * ‖v‖
    calc ‖unitReflection b (unitReflection (a + b) v) - v‖
        ≤ ‖unitReflection b (unitReflection (a + b) v) - unitReflection b v‖ +
          ‖unitReflection b v - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖unitReflection (a + b) v - v‖ + ‖unitReflection b v - v‖ := by
          rw [← map_sub, (unitReflection b).norm_map]
      _ ≤ 2 * δ * ‖v‖ + 2 * δ * ‖v‖ := add_le_add hstep1 hstep2
      _ = 4 * δ * ‖v‖ := by ring

/-- Existence of matched orthonormal bases `(vᵢ, wᵢ)` of `tangentSpace X x` and `tangentSpace X y`:
if `‖-outwardUnitNormal X x - u‖ ≤ δ` and `‖outwardUnitNormal X y - u‖ ≤ δ` with `‖u‖ = 1` and
`δ ≤ 1`, then there exist orthonormal bases `b₁` of `tangentSpace X x` and `b₂` of
`tangentSpace X y` indexed by `Fin (n - 1)` with `‖(b₁ i : Euc[n]) - (b₂ i : Euc[n])‖ ≤ 8 * δ`. -/
theorem exists_matched_orthonormalBasis {n : ℕ} {X : Set Euc[n]} {x y u : Euc[n]} {δ : ℝ}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) (hy : y ∈ frontier X)
    (hu_norm : ‖u‖ = 1) (hx_close : ‖-outwardUnitNormal X x - u‖ ≤ δ)
    (hy_close : ‖outwardUnitNormal X y - u‖ ≤ δ) (hδ : δ ≤ 1) :
    ∃ (b₁ : OrthonormalBasis (Fin (n - 1)) ℝ (tangentSpace X x))
      (b₂ : OrthonormalBasis (Fin (n - 1)) ℝ (tangentSpace X y)),
      ∀ i : Fin (n - 1), ‖(b₁ i : Euc[n]) - (b₂ i : Euc[n])‖ ≤ 8 * δ := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  by_cases hn : n = 0
  · subst hn
    exact absurd (Subsingleton.elim _ _) (outwardUnitNormal_ne_zero hX hx)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let U_sub : Submodule ℝ Euc[n] := (ℝ ∙ u)ᗮ
  have hU_dim : Module.finrank ℝ U_sub = n - 1 := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  let b₀ : OrthonormalBasis (Fin (n - 1)) ℝ U_sub :=
    (stdOrthonormalBasis ℝ U_sub).reindex (finCongr hU_dim)
  have hmap : ∀ {z : Euc[n]} (hz : z ∈ frontier X) (s : ℝ), (s = 1 ∨ s = -1) →
      ‖s • outwardUnitNormal X z - u‖ ≤ δ →
      ∃ b : OrthonormalBasis (Fin (n - 1)) ℝ (tangentSpace X z),
        ∀ i : Fin (n - 1), ‖(b i : Euc[n]) - (b₀ i : Euc[n])‖ ≤ 4 * δ := by
    intro z hz s hs_sign hclose
    have hnu_norm : ‖s • outwardUnitNormal X z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, norm_outwardUnitNormal hX hz, mul_one]
      rcases hs_sign with rfl | rfl <;> norm_num
    have hclose' : ‖u - s • outwardUnitNormal X z‖ ≤ δ := by rwa [norm_sub_rev]
    rcases exists_unitVec_isometry_close hu_norm hnu_norm hclose' hδ with ⟨T, hTu, hTdiff⟩
    have hs_ne : s ≠ 0 := by rcases hs_sign with rfl | rfl <;> norm_num
    let φ_lin : U_sub ≃ₗᵢ[ℝ] tangentSpace X z :=
      { toLinearEquiv :=
          { toFun := fun v ↦ ⟨T v.1, by
              rw [mem_tangentSpace_iff]
              have h1 : ⟪s • outwardUnitNormal X z, T v.1⟫_ℝ = 0 := by
                rw [← hTu, T.inner_map_map]
                exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
              rw [real_inner_smul_left] at h1
              exact (mul_eq_zero.mp h1).resolve_left hs_ne⟩
            invFun := fun w ↦ ⟨T.symm w.1, by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
              have h1 : ⟪T.symm (s • outwardUnitNormal X z), T.symm w.1⟫_ℝ = 0 := by
                rw [T.symm.inner_map_map, real_inner_smul_left, mem_tangentSpace_iff.mp w.2,
                  mul_zero]
              have hTu' : T.symm (s • outwardUnitNormal X z) = u := by
                apply T.injective; simp [hTu]
              rwa [hTu'] at h1⟩
            map_add' := fun v₁ v₂ ↦ Subtype.ext (T.map_add v₁.1 v₂.1)
            map_smul' := fun r v ↦ Subtype.ext (T.map_smul r v.1)
            left_inv := fun v ↦ Subtype.ext (T.left_inv v.1)
            right_inv := fun w ↦ Subtype.ext (T.right_inv w.1) }
        norm_map' := fun v ↦ T.norm_map v.1 }
    refine ⟨b₀.map φ_lin, fun i ↦ ?_⟩
    have hb0_orth : ⟪u, (b₀ i : Euc[n])⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b₀ i).2
    have hb0_norm : ‖(b₀ i : Euc[n])‖ = 1 := b₀.orthonormal.1 i
    have heq := hTdiff (b₀ i : Euc[n]) hb0_orth
    rw [hb0_norm, mul_one] at heq
    exact heq
  rcases hmap hx (-1) (Or.inr rfl) (by simpa [neg_one_smul] using hx_close) with ⟨b₁, hb₁⟩
  rcases hmap hy 1 (Or.inl rfl) (by simpa [one_smul] using hy_close) with ⟨b₂, hb₂⟩
  refine ⟨b₁, b₂, fun i ↦ ?_⟩
  calc ‖(b₁ i : Euc[n]) - (b₂ i : Euc[n])‖
      ≤ ‖(b₁ i : Euc[n]) - (b₀ i : Euc[n])‖ + ‖(b₀ i : Euc[n]) - (b₂ i : Euc[n])‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(b₁ i : Euc[n]) - (b₀ i : Euc[n])‖ + ‖(b₂ i : Euc[n]) - (b₀ i : Euc[n])‖ := by
        rw [norm_sub_rev (b₀ i : Euc[n])]
    _ ≤ 4 * δ + 4 * δ := add_le_add (hb₁ i) (hb₂ i)
    _ = 8 * δ := by ring

end Papers.arxiv_2605_16802
