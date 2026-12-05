module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Minimax.ParametricEnvelope

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Standing Assumptions, Minimum-Norm Minimizer, and Tikhonov Viscosity Curve

Formalization of the standing optimization setup (`\eqref{assumption}`), minimum-norm minimizer,
Tikhonov regularization objective (`\eqref{def:function_varphi_k}`), and classical properties of
the discrete viscosity curve from Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`),
in an arbitrary real Hilbert space `H` without finite-dimensionality restrictions.

## Main declarations

* Minimizer set and minimum-norm minimizer: `Papers.arxiv_2601_23035.minimizerSet`,
  `Papers.arxiv_2601_23035.minimizerSet_def`, `Papers.arxiv_2601_23035.mem_minimizerSet_iff`,
  `Papers.arxiv_2601_23035.isClosed_minimizerSet`,
  `Papers.arxiv_2601_23035.convex_minimizerSet`,
  `Papers.arxiv_2601_23035.existsUnique_minNormMinimizer`,
  `Papers.arxiv_2601_23035.minNormMinimizer`, `Papers.arxiv_2601_23035.minNormMinimizer_def`,
  `Papers.arxiv_2601_23035.minNormMinimizer_mem`,
  `Papers.arxiv_2601_23035.norm_minNormMinimizer_le`,
  `Papers.arxiv_2601_23035.eq_minNormMinimizer_of_mem_of_norm_le`,
  `Papers.arxiv_2601_23035.minNormMinimizer_apply_le`.
* Tikhonov schedules: `Papers.arxiv_2601_23035.IsTikhonovSchedule`,
  `Papers.arxiv_2601_23035.isTikhonovSchedule_def`,
  `Papers.arxiv_2601_23035.isTikhonovSchedule_iff`,
  `Papers.arxiv_2601_23035.IsTikhonovSchedule.pos`,
  `Papers.arxiv_2601_23035.IsTikhonovSchedule.antitoneOn`,
  `Papers.arxiv_2601_23035.IsTikhonovSchedule.tendsto_zero`,
  `Papers.arxiv_2601_23035.IsTikhonovSchedule.le_of_le`,
  `Papers.arxiv_2601_23035.IsTikhonovSchedule.ne_zero`.
* Tikhonov objective and viscosity curve: `Papers.arxiv_2601_23035.tikhonovObj`,
  `Papers.arxiv_2601_23035.tikhonovObj_def`, `Papers.arxiv_2601_23035.tikhonovObj_apply`,
  `Papers.arxiv_2601_23035.tikhonovGrad`, `Papers.arxiv_2601_23035.tikhonovGrad_def`,
  `Papers.arxiv_2601_23035.tikhonovGrad_apply`,
  `Papers.arxiv_2601_23035.strongConvexOn_tikhonovObj`,
  `Papers.arxiv_2601_23035.hasLipschitzGrad_tikhonovObj`,
  `Papers.arxiv_2601_23035.existsUnique_isMinOn_tikhonovObj`,
  `Papers.arxiv_2601_23035.viscosityPoint`, `Papers.arxiv_2601_23035.viscosityPoint_def`,
  `Papers.arxiv_2601_23035.viscosityPoint_isMinOn`,
  `Papers.arxiv_2601_23035.viscosityPoint_unique`,
  `Papers.arxiv_2601_23035.tikhonovGrad_viscosityPoint_eq_zero`,
  `Papers.arxiv_2601_23035.tikhonovObj_viscosityPoint_add_half_le`.
* Viscosity curve convergence and sensitivity:
  `Papers.arxiv_2601_23035.norm_viscosityPoint_le_norm_minNormMinimizer`,
  `Papers.arxiv_2601_23035.tendsto_viscosityPoint_minNormMinimizer`,
  `Papers.arxiv_2601_23035.tikhonovObj_viscosityPoint_sub_le`,
  `Papers.arxiv_2601_23035.norm_viscosityPoint_sub_sq_le`,
  `Papers.arxiv_2601_23035.norm_viscosityPoint_sub_le`.

## Source correspondence

From `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
* Section 2.1 (`\eqref{assumption}`): `minimizerSet`, `existsUnique_minNormMinimizer`,
  `minNormMinimizer`, `IsTikhonovSchedule`.
* Section 2.2 (`\eqref{def:function_varphi_k}`): `tikhonovObj`, `tikhonovGrad`,
  `strongConvexOn_tikhonovObj`, `hasLipschitzGrad_tikhonovObj`,
  `existsUnique_isMinOn_tikhonovObj`, `viscosityPoint`.
* : `norm_viscosityPoint_le_norm_minNormMinimizer`,
  `tendsto_viscosityPoint_minNormMinimizer`.
* : `tikhonovObj_viscosityPoint_sub_le`,
  `norm_viscosityPoint_sub_sq_le`, `norm_viscosityPoint_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Set Topology PaperLib.Optimization
open scoped InnerProductSpace

/-! ### Standing assumptions, minimum-norm minimizer, and Tikhonov schedules -/

section MinimizerSet

/-- The set of global minimizers `{x : H | IsMinOn f Set.univ x}` of `f : H → ℝ`. -/
def minimizerSet {H : Type*} (f : H → ℝ) : Set H :=
  {x : H | IsMinOn f Set.univ x}

/-- Definitional equality for `minimizerSet`. -/
theorem minimizerSet_def {H : Type*} (f : H → ℝ) :
    minimizerSet f = {x : H | IsMinOn f Set.univ x} := by rfl

@[simp, grind =]
theorem mem_minimizerSet_iff {H : Type*} {f : H → ℝ} {x : H} :
    x ∈ minimizerSet f ↔ IsMinOn f Set.univ x := by exact Iff.rfl

/-- For a continuous objective `f : H → ℝ`, `minimizerSet f` is closed. -/
theorem isClosed_minimizerSet {H : Type*} [TopologicalSpace H] {f : H → ℝ}
    (hf : Continuous f) : IsClosed (minimizerSet f) := by
  have heq : minimizerSet f = ⋂ y : H, {x : H | f x ≤ f y} := by
    ext x
    simp only [mem_minimizerSet_iff, isMinOn_iff, Set.mem_univ, forall_true_left, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

/-- For a convex objective `f : H → ℝ`, `minimizerSet f` is convex. -/
theorem convex_minimizerSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ (minimizerSet f) := by
  intro x hx y hy a b ha hb hab z hz
  have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hxz : f x ≤ f z := hx hz
  have hyz : f y ≤ f z := hy hz
  calc f (a • x + b • y)
      ≤ a • f x + b • f y := hconv
    _ = a * f x + b * f y := by simp only [smul_eq_mul]
    _ ≤ a * f z + b * f z := add_le_add (mul_le_mul_of_nonneg_left hxz ha)
        (mul_le_mul_of_nonneg_left hyz hb)
    _ = f z := by rw [← add_mul, hab, one_mul]

end MinimizerSet

section MinNormMinimizer

variable {H : Type*} [NormedAddCommGroup H]

/-- Canonical minimum-norm minimizer of `f : H → ℝ`, selected via `Classical.epsilon`. -/
def minNormMinimizer (f : H → ℝ) : H :=
  Classical.epsilon (fun x ↦ x ∈ minimizerSet f ∧ ∀ y ∈ minimizerSet f, ‖x‖ ≤ ‖y‖)

/-- Definitional formula for `minNormMinimizer`. -/
theorem minNormMinimizer_def (f : H → ℝ) :
    minNormMinimizer f =
      Classical.epsilon (fun x ↦ x ∈ minimizerSet f ∧ ∀ y ∈ minimizerSet f, ‖x‖ ≤ ‖y‖) := by
  rfl

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence and uniqueness of the minimum-norm global minimizer of a continuous convex
objective `f : H → ℝ` with nonempty minimizer set in an arbitrary real Hilbert space `H`. -/
theorem existsUnique_minNormMinimizer {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) :
    ∃! xStar : H, xStar ∈ minimizerSet f ∧ ∀ y ∈ minimizerSet f, ‖xStar‖ ≤ ‖y‖ := by
  have hclosed : IsClosed (minimizerSet f) := isClosed_minimizerSet hf_cont
  have hcomp : IsComplete (minimizerSet f) := hclosed.isComplete
  have hconv : Convex ℝ (minimizerSet f) := convex_minimizerSet hf_conv
  obtain ⟨xStar, hxStar, hinf⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hconv 0
  have hbdd : BddBelow (Set.range fun w : minimizerSet f ↦ ‖(0 : H) - w‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  refine ⟨xStar, ⟨hxStar, fun y hy ↦ ?_⟩, fun y ⟨hy_mem, hy_le⟩ ↦ ?_⟩
  · have hle := ciInf_le hbdd ⟨y, hy⟩
    simpa only [zero_sub, norm_neg] using hinf.trans_le hle
  · have hnorm_eq : ‖y‖ = ‖xStar‖ := le_antisymm (hy_le xStar hxStar) (by
      have h0 := ciInf_le hbdd ⟨y, hy_mem⟩
      simpa only [zero_sub, norm_neg] using hinf.trans_le h0)
    have hmid : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ minimizerSet f :=
      hconv hxStar hy_mem (by positivity) (by positivity) (by norm_num)
    have hmid_norm : ‖xStar‖ ≤ ‖(1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y‖ := by
      have h0 := ciInf_le hbdd ⟨_, hmid⟩
      simpa only [zero_sub, norm_neg] using hinf.trans_le h0
    have hpar : ‖xStar + y‖ ^ 2 + ‖xStar - y‖ ^ 2 = 2 * (‖xStar‖ ^ 2 + ‖y‖ ^ 2) := by
      have ha := norm_add_sq_real xStar y
      have hs := norm_sub_sq_real xStar y
      linarith
    have h2m : xStar + y = (2 : ℝ) • ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    have hsum_ge : 4 * ‖xStar‖ ^ 2 ≤ ‖xStar + y‖ ^ 2 := by
      rw [h2m, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hsq : ‖xStar‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y‖ ^ 2 :=
        sq_le_sq' (by
          linarith [norm_nonneg xStar, norm_nonneg ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y)])
          hmid_norm
      linarith
    have hsub_sq : ‖xStar - y‖ ^ 2 ≤ 0 := by rw [hnorm_eq] at hpar; linarith
    have hsub0 : xStar - y = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_sq (sq_nonneg _)))
    exact (sub_eq_zero.mp hsub0).symm

/-- `minNormMinimizer f` belongs to `minimizerSet f`. -/
theorem minNormMinimizer_mem {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) :
    minNormMinimizer f ∈ minimizerSet f :=
  (Classical.epsilon_spec (existsUnique_minNormMinimizer hf_conv hf_cont hne).exists).1

/-- `minNormMinimizer f` has norm at most that of any minimizer `y ∈ minimizerSet f`. -/
theorem norm_minNormMinimizer_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty)
    {y : H} (hy : y ∈ minimizerSet f) :
    ‖minNormMinimizer f‖ ≤ ‖y‖ :=
  (Classical.epsilon_spec (existsUnique_minNormMinimizer hf_conv hf_cont hne).exists).2 y hy

/-- Uniqueness characterization of `minNormMinimizer f`: any minimizer with minimal norm among
minimizers equals `minNormMinimizer f`. -/
theorem eq_minNormMinimizer_of_mem_of_norm_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) {x : H}
    (hx : x ∈ minimizerSet f) (hle : ∀ y ∈ minimizerSet f, ‖x‖ ≤ ‖y‖) :
    x = minNormMinimizer f :=
  (existsUnique_minNormMinimizer hf_conv hf_cont hne).unique ⟨hx, hle⟩
    (Classical.epsilon_spec (existsUnique_minNormMinimizer hf_conv hf_cont hne).exists)

/-- `minNormMinimizer f` attains the global minimum value of `f`. -/
theorem minNormMinimizer_apply_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) (x : H) :
    f (minNormMinimizer f) ≤ f x :=
  (minNormMinimizer_mem hf_conv hf_cont hne) (Set.mem_univ x)

end MinNormMinimizer

section TikhonovSchedule

/-- Admissible Tikhonov regularization parameter schedule `ε : ℕ → ℝ`: positive for `k ≥ 1`,
nonincreasing on `[1, ∞)`, and tending to `0` as `k → +∞`. -/
def IsTikhonovSchedule (ε : ℕ → ℝ) : Prop :=
  (∀ k ≥ 1, 0 < ε k) ∧ AntitoneOn ε (Set.Ici 1) ∧ Filter.Tendsto ε Filter.atTop (nhds 0)

/-- Definitional equality for `IsTikhonovSchedule`. -/
theorem isTikhonovSchedule_def (ε : ℕ → ℝ) :
    IsTikhonovSchedule ε =
      ((∀ k ≥ 1, 0 < ε k) ∧ AntitoneOn ε (Set.Ici 1) ∧ Filter.Tendsto ε Filter.atTop (nhds 0)) := by
  rfl

@[simp, grind =]
theorem isTikhonovSchedule_iff {ε : ℕ → ℝ} :
    IsTikhonovSchedule ε ↔
      (∀ k ≥ 1, 0 < ε k) ∧ AntitoneOn ε (Set.Ici 1) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) := by
  exact Iff.rfl

namespace IsTikhonovSchedule

/-- Positivity of `ε k` for all `k ≥ 1`. -/
theorem pos {ε : ℕ → ℝ} (hε : IsTikhonovSchedule ε) {k : ℕ} (hk : 1 ≤ k) : 0 < ε k :=
  hε.1 k hk

/-- Antitonicity of `ε` on `Set.Ici 1`. -/
theorem antitoneOn {ε : ℕ → ℝ} (hε : IsTikhonovSchedule ε) : AntitoneOn ε (Set.Ici 1) :=
  hε.2.1

/-- Convergence `ε k → 0` as `k → +∞`. -/
theorem tendsto_zero {ε : ℕ → ℝ} (hε : IsTikhonovSchedule ε) :
    Filter.Tendsto ε Filter.atTop (nhds 0) :=
  hε.2.2

/-- Monotonicity comparison `ε k ≤ ε j` for `1 ≤ j ≤ k`. -/
theorem le_of_le {ε : ℕ → ℝ} (hε : IsTikhonovSchedule ε) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    ε k ≤ ε j :=
  hε.antitoneOn hj (hj.trans hjk) hjk

/-- Nonvanishing `ε k ≠ 0` for all `k ≥ 1`. -/
theorem ne_zero {ε : ℕ → ℝ} (hε : IsTikhonovSchedule ε) {k : ℕ} (hk : 1 ≤ k) : ε k ≠ 0 :=
  (hε.pos hk).ne'

end IsTikhonovSchedule

end TikhonovSchedule

/-! ### Tikhonov objective, viscosity curve, and sensitivity estimates -/

section TikhonovDefs

/-- Tikhonov regularized objective `φ_r(x) = f(x) + (r / 2) * ‖x‖ ^ 2`. -/
def tikhonovObj {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (r : ℝ) (x : H) : ℝ :=
  f x + r / 2 * ‖x‖ ^ 2

/-- Definitional formula for `tikhonovObj`. -/
theorem tikhonovObj_def {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (r : ℝ) :
    tikhonovObj f r = fun x ↦ f x + r / 2 * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem tikhonovObj_apply {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (r : ℝ) (x : H) :
    tikhonovObj f r x = f x + r / 2 * ‖x‖ ^ 2 := by rfl

/-- Tikhonov regularized gradient `x ↦ g x + r • x`. -/
def tikhonovGrad {H : Type*} [Add H] [SMul ℝ H] (g : H → H) (r : ℝ) (x : H) : H :=
  g x + r • x

/-- Definitional formula for `tikhonovGrad`. -/
theorem tikhonovGrad_def {H : Type*} [Add H] [SMul ℝ H] (g : H → H) (r : ℝ) :
    tikhonovGrad g r = fun x ↦ g x + r • x := by rfl

@[simp, grind =]
theorem tikhonovGrad_apply {H : Type*} [Add H] [SMul ℝ H] (g : H → H) (r : ℝ) (x : H) :
    tikhonovGrad g r x = g x + r • x := by rfl

/-- Canonical viscosity curve point `argmin_x (f(x) + (r / 2) * ‖x‖ ^ 2)` via
`Classical.epsilon`. -/
def viscosityPoint {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (r : ℝ) : H :=
  Classical.epsilon (fun x ↦ IsMinOn (tikhonovObj f r) Set.univ x)

/-- Definitional formula for `viscosityPoint`. -/
theorem viscosityPoint_def {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (r : ℝ) :
    viscosityPoint f r = Classical.epsilon (fun x ↦ IsMinOn (tikhonovObj f r) Set.univ x) := by rfl

end TikhonovDefs

section TikhonovRegularity

private lemma strongConvexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : StrongConvexOn Set.univ 1 (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun x : H ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

private lemma strongConvexOn_const_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set H} {c m : ℝ} {φ : H → ℝ} (hc : 0 ≤ c) (hφ : StrongConvexOn s m φ) :
    StrongConvexOn s (c * m) (fun x ↦ c * φ x) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hφ.2 hx hy ha hb hab) hc
  simp only [smul_eq_mul] at hmul ⊢
  linarith

/-- For a convex function `f` and `0 ≤ r`, `tikhonovObj f r` is `r`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_tikhonovObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {r : ℝ} (hf : ConvexOn ℝ Set.univ f) (hr : 0 ≤ r) :
    StrongConvexOn Set.univ r (tikhonovObj f r) := by
  have hf0 : StrongConvexOn Set.univ 0 f := strongConvexOn_zero.mpr hf
  have hq : StrongConvexOn Set.univ (r * 1) (fun x : H ↦ r * (‖x‖ ^ 2 / 2)) :=
    strongConvexOn_const_mul hr strongConvexOn_half_norm_sq
  have hadd := hf0.add hq
  have hobj : (f + fun x : H ↦ r * (‖x‖ ^ 2 / 2)) = tikhonovObj f r := by
    ext x
    simp only [Pi.add_apply, tikhonovObj_apply]
    ring
  have hmod : (fun t : ℝ ↦ 0 / 2 * t ^ 2) + (fun t : ℝ ↦ r * 1 / 2 * t ^ 2) =
      fun t : ℝ ↦ r / 2 * t ^ 2 := by
    ext t
    simp only [Pi.add_apply]
    ring
  change UniformConvexOn Set.univ (fun t : ℝ ↦ r / 2 * t ^ 2) (tikhonovObj f r)
  rwa [← hobj, ← hmod]

/-- For an `L`-smooth function `f` with gradient `g` and `0 ≤ r`, `tikhonovObj f r` has
`(L + r)`-Lipschitz gradient `tikhonovGrad g r`. -/
theorem hasLipschitzGrad_tikhonovObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L r : ℝ} {f : H → ℝ} {g : H → H} (hf : TauCeti.HasLipschitzGrad L f g) (hr : 0 ≤ r) :
    TauCeti.HasLipschitzGrad (L + r) (tikhonovObj f r) (tikhonovGrad g r) := by
  refine ⟨add_nonneg hf.nonneg hr, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hq : HasFDerivAt (fun y : H ↦ r / 2 * ‖y‖ ^ 2) (innerSL ℝ (r • x)) x := by
      have h0 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (r / 2)
      refine h0.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]
      ring
    have hsum := (hf.hasFDerivAt x).fun_add hq
    rw [← map_add (innerSL ℝ)] at hsum
    simpa only [tikhonovObj_def, tikhonovGrad_apply] using hsum
  · have hdiff : tikhonovGrad g r x - tikhonovGrad g r y = (g x - g y) + r • (x - y) := by
      simp only [tikhonovGrad_apply, smul_sub]
      abel
    rw [hdiff]
    calc ‖(g x - g y) + r • (x - y)‖
        ≤ ‖g x - g y‖ + ‖r • (x - y)‖ := norm_add_le _ _
      _ ≤ L * ‖x - y‖ + r * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr]
          exact add_le_add (hf.lipschitz x y) le_rfl
      _ = (L + r) * ‖x - y‖ := by ring

end TikhonovRegularity

section ViscosityHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence and uniqueness of the global minimizer of `tikhonovObj f r` for `0 < r` in an
arbitrary real Hilbert space `H`. -/
theorem existsUnique_isMinOn_tikhonovObj {f : H → ℝ} {r : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hr : 0 < r) :
    ∃! x : H, IsMinOn (tikhonovObj f r) Set.univ x := by
  have hcont : Continuous (tikhonovObj f r) := by
    rw [tikhonovObj_def]
    exact hf_cont.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨x, ⟨-, hmin⟩, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn_closed
    isClosed_univ Set.univ_nonempty hr (strongConvexOn_tikhonovObj hf_conv hr.le)
    hcont.continuousOn.lowerSemicontinuousOn
  exact ⟨x, hmin, fun y hy ↦ huniq y ⟨Set.mem_univ y, hy⟩⟩

/-- `viscosityPoint f r` globally minimizes `tikhonovObj f r` when `0 < r`. -/
theorem viscosityPoint_isMinOn {f : H → ℝ} {r : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hr : 0 < r) :
    IsMinOn (tikhonovObj f r) Set.univ (viscosityPoint f r) :=
  Classical.epsilon_spec (existsUnique_isMinOn_tikhonovObj hf_conv hf_cont hr).exists

/-- Uniqueness characterization of `viscosityPoint f r`: any global minimizer of `tikhonovObj f r`
coincides with `viscosityPoint f r`. -/
theorem viscosityPoint_unique {f : H → ℝ} {r : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hr : 0 < r) {x : H} (hx : IsMinOn (tikhonovObj f r) Set.univ x) :
    x = viscosityPoint f r :=
  (existsUnique_isMinOn_tikhonovObj hf_conv hf_cont hr).unique hx
    (viscosityPoint_isMinOn hf_conv hf_cont hr)

/-- First-order stationarity at the viscosity point: `g (x_r) + r • x_r = 0`. -/
theorem tikhonovGrad_viscosityPoint_eq_zero {L r : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g) (hr : 0 < r) :
    tikhonovGrad g r (viscosityPoint f r) = 0 :=
  (hasLipschitzGrad_tikhonovObj hf_lip hr.le).grad_eq_zero_of_isMin
    (viscosityPoint_isMinOn hf_conv hf_lip.continuous hr)

/-- Strong-convexity quadratic growth around `viscosityPoint f r`:
`tikhonovObj f r (viscosityPoint f r) + r / 2 * ‖x - viscosityPoint f r‖ ^ 2 ≤ tikhonovObj f r x`.
-/
theorem tikhonovObj_viscosityPoint_add_half_le {f : H → ℝ} {r : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hr : 0 < r) (x : H) :
    tikhonovObj f r (viscosityPoint f r) + r / 2 * ‖x - viscosityPoint f r‖ ^ 2 ≤
      tikhonovObj f r x := by
  have hqg := (strongConvexOn_tikhonovObj hf_conv hr.le).half_mul_norm_sub_sq_le_of_isMin
    (viscosityPoint_isMinOn hf_conv hf_cont hr) x
  linarith

/-- Norm bound along the viscosity curve: `‖viscosityPoint f r‖ ≤ ‖minNormMinimizer f‖` for all
`0 < r`. -/
theorem norm_viscosityPoint_le_norm_minNormMinimizer {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) {r : ℝ} (hr : 0 < r) :
    ‖viscosityPoint f r‖ ≤ ‖minNormMinimizer f‖ := by
  set xr := viscosityPoint f r
  set xStar := minNormMinimizer f
  have hmin_r : tikhonovObj f r xr ≤ tikhonovObj f r xStar :=
    isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_cont hr) xStar (Set.mem_univ xStar)
  have hmin_f : f xStar ≤ f xr := minNormMinimizer_apply_le hf_conv hf_cont hne xr
  simp only [tikhonovObj_apply] at hmin_r
  have hsq : r / 2 * ‖xr‖ ^ 2 ≤ r / 2 * ‖xStar‖ ^ 2 := by linarith
  have hsq' : ‖xr‖ ^ 2 ≤ ‖xStar‖ ^ 2 := le_of_mul_le_mul_left hsq (half_pos hr)
  nlinarith [norm_nonneg xr, norm_nonneg xStar]

/-- Weak sequential compactness for norm-bounded sequences in an arbitrary real Hilbert space `H`
via `InnerProductSpace.isCompact_toWeakSpace_closedBall` and
`TauCeti.isSeqCompact_toWeakSpace_of_isCompact`. -/
private lemma exists_subseq_tendsto_inner_of_bounded {u : ℕ → H} {C : ℝ}
    (hu : ∀ k : ℕ, ‖u k‖ ≤ C) :
    ∃ y : H, ‖y‖ ≤ C ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ z : H, Filter.Tendsto (fun k ↦ ⟪u (ψ k), z⟫_ℝ) Filter.atTop (nhds ⟪y, z⟫_ℝ) := by
  have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) C) :=
    InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : H) C
  have hseq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) C) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  have hu_mem : ∀ k : ℕ, toWeakSpace ℝ H (u k) ∈ toWeakSpace ℝ H '' Metric.closedBall (0 : H) C :=
    fun k ↦ ⟨u k, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hu k), rfl⟩
  obtain ⟨w, ⟨y, hy_ball, hy_eq⟩, ψ, hψ_mono, hψ_lim⟩ := hseq hu_mem
  rw [← hy_eq] at hψ_lim
  refine ⟨y, by simpa [dist_zero_right] using Metric.mem_closedBall.mp hy_ball, ψ, hψ_mono,
    fun z ↦ ?_⟩
  have hlim :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hψ_lim) (InnerProductSpace.toDual ℝ H z)
  simp only [InnerProductSpace.toDual_apply_apply] at hlim
  rw [real_inner_comm y z] at hlim
  exact hlim.congr fun k ↦ real_inner_comm (u (ψ k)) z

/-- Strong convergence of the discrete viscosity curve in an arbitrary real Hilbert space `H`:
`viscosityPoint f (ε k) → minNormMinimizer f` as `k → +∞`. -/
theorem tendsto_viscosityPoint_minNormMinimizer {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) {ε : ℕ → ℝ} (hε : IsTikhonovSchedule ε) :
    Filter.Tendsto (fun k ↦ viscosityPoint f (ε k)) Filter.atTop (nhds (minNormMinimizer f)) := by
  set xStar := minNormMinimizer f
  let x : ℕ → H := fun k ↦ viscosityPoint f (ε k)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη, hfreq⟩ := hnot
  have hfreq1 : ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ η ≤ dist (x k) xStar := fun N ↦ by
    obtain ⟨k, hkN, hkdist⟩ := hfreq (max N 1)
    exact ⟨k, (le_max_left N 1).trans hkN, (le_max_right N 1).trans hkN, hkdist⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq1 1))
    fun n prev ↦ Classical.choose (hfreq1 (prev + 1))
  have hφ_prop : ∀ n : ℕ, 1 ≤ φ n ∧ η ≤ dist (x (φ n)) xStar := fun n ↦ by
    induction n with
    | zero => exact (Classical.choose_spec (hfreq1 1)).2
    | succ n _ => exact (Classical.choose_spec (hfreq1 (φ n + 1))).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hfreq1 (φ n + 1))).1
  let u : ℕ → H := fun k ↦ x (φ k)
  have hu_bd : ∀ k : ℕ, ‖u k‖ ≤ ‖xStar‖ := fun k ↦
    norm_viscosityPoint_le_norm_minNormMinimizer hf_conv hf_lip.continuous hne
      (hε.pos (hφ_prop k).1)
  obtain ⟨y, hy_norm, ψ, hψ_mono, hy_weak⟩ := exists_subseq_tendsto_inner_of_bounded hu_bd
  have hε_sub : Filter.Tendsto (fun k ↦ ε (φ (ψ k))) Filter.atTop (nhds 0) :=
    hε.tendsto_zero.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hfy_le : f y ≤ f xStar := by
    have hineq : ∀ k : ℕ, f y + ⟪g y, u (ψ k) - y⟫_ℝ ≤
        f xStar + ε (φ (ψ k)) / 2 * ‖xStar‖ ^ 2 := fun k ↦ by
      have htan := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt y) (u (ψ k))
      have hrk : 0 < ε (φ (ψ k)) := hε.pos (hφ_prop (ψ k)).1
      have hmin := isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_lip.continuous hrk)
        xStar (Set.mem_univ xStar)
      simp only [tikhonovObj_apply] at hmin
      have hnn : 0 ≤ ε (φ (ψ k)) / 2 * ‖u (ψ k)‖ ^ 2 := by positivity
      linarith
    have hlhs : Filter.Tendsto (fun k ↦ f y + ⟪g y, u (ψ k) - y⟫_ℝ) Filter.atTop (nhds (f y)) := by
      have hinner :
          Filter.Tendsto (fun k ↦ ⟪u (ψ k), g y⟫_ℝ - ⟪y, g y⟫_ℝ) Filter.atTop (nhds 0) := by
        simpa [sub_self] using (hy_weak (g y)).sub (tendsto_const_nhds (x := ⟪y, g y⟫_ℝ))
      have hlim := (tendsto_const_nhds (x := f y)).add hinner
      rw [add_zero] at hlim
      refine hlim.congr fun k ↦ ?_
      rw [inner_sub_right, real_inner_comm (g y) (u (ψ k)), real_inner_comm (g y) y]
    have hrhs : Filter.Tendsto (fun k ↦ f xStar + ε (φ (ψ k)) / 2 * ‖xStar‖ ^ 2)
        Filter.atTop (nhds (f xStar)) := by
      simpa using (tendsto_const_nhds (x := f xStar)).add ((hε_sub.div_const 2).mul_const _)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hineq)
  have hy_mem : y ∈ minimizerSet f := fun z _ ↦
    hfy_le.trans (minNormMinimizer_apply_le hf_conv hf_lip.continuous hne z)
  have hy_eq : y = xStar :=
    eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_lip.continuous hne hy_mem
      fun z hz ↦ hy_norm.trans (norm_minNormMinimizer_le hf_conv hf_lip.continuous hne hz)
  have hsq_tendsto : Filter.Tendsto (fun k ↦ ‖u (ψ k) - xStar‖ ^ 2) Filter.atTop (nhds 0) := by
    have hupp : Filter.Tendsto (fun k ↦ 2 * ‖xStar‖ ^ 2 - 2 * ⟪u (ψ k), xStar⟫_ℝ)
        Filter.atTop (nhds 0) := by
      have hinn :
          Filter.Tendsto (fun k ↦ ⟪u (ψ k), xStar⟫_ℝ) Filter.atTop (nhds (‖xStar‖ ^ 2)) := by
        simpa [hy_eq, real_inner_self_eq_norm_sq] using hy_weak xStar
      have hsub := (tendsto_const_nhds (x := 2 * ‖xStar‖ ^ 2)).sub (hinn.const_mul 2)
      rwa [sub_self] at hsub
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hupp
    rw [norm_sub_sq_real]
    have hsq_k : ‖u (ψ k)‖ ^ 2 ≤ ‖xStar‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u (ψ k)), norm_nonneg xStar]) (hu_bd (ψ k))
    linarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsq_tendsto (η ^ 2) (sq_pos_of_pos hη)
  have hlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  have hge := (hφ_prop (ψ K)).2
  rw [dist_eq_norm] at hge
  change η ≤ ‖u (ψ K) - xStar‖ at hge
  nlinarith

/-- Objective difference along the viscosity curve:
`tikhonovObj f r₁ (viscosityPoint f r₁) - tikhonovObj f r₂ (viscosityPoint f r₂)` is at most
`(r₁ - r₂) / 2 * ‖viscosityPoint f r₂‖ ^ 2`. -/
theorem tikhonovObj_viscosityPoint_sub_le {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) :
    tikhonovObj f r₁ (viscosityPoint f r₁) - tikhonovObj f r₂ (viscosityPoint f r₂) ≤
      (r₁ - r₂) / 2 * ‖viscosityPoint f r₂‖ ^ 2 := by
  have hmin := isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_cont hr₁)
    (viscosityPoint f r₂) (Set.mem_univ _)
  simp only [tikhonovObj_apply] at hmin ⊢
  linarith

/-- Inner-product sensitivity bound along the viscosity curve for `0 < r₁, r₂`:
`‖viscosityPoint f r₂ - viscosityPoint f r₁‖ ^ 2` is at most
`((r₁ - r₂) / r₁) * ⟪viscosityPoint f r₂, viscosityPoint f r₂ - viscosityPoint f r₁⟫_ℝ`. -/
theorem norm_viscosityPoint_sub_sq_le {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖viscosityPoint f r₂ - viscosityPoint f r₁‖ ^ 2 ≤
      ((r₁ - r₂) / r₁) * ⟪viscosityPoint f r₂, viscosityPoint f r₂ - viscosityPoint f r₁⟫_ℝ := by
  set x₁ := viscosityPoint f r₁
  set x₂ := viscosityPoint f r₂
  have hg₁ : g x₁ = -(r₁ • x₁) := eq_neg_of_add_eq_zero_left
    (by simpa [tikhonovGrad_apply] using tikhonovGrad_viscosityPoint_eq_zero hf_conv hf_lip hr₁)
  have hg₂ : g x₂ = -(r₂ • x₂) := eq_neg_of_add_eq_zero_left
    (by simpa [tikhonovGrad_apply] using tikhonovGrad_viscosityPoint_eq_zero hf_conv hf_lip hr₂)
  have h12 := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt x₁) x₂
  have h21 := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt x₂) x₁
  have hmono : 0 ≤ ⟪g x₂ - g x₁, x₂ - x₁⟫_ℝ := by
    rw [← neg_sub x₂ x₁, inner_neg_right] at h21
    rw [inner_sub_left]
    linarith
  have hid : g x₂ - g x₁ = (r₁ - r₂) • x₂ - r₁ • (x₂ - x₁) := by
    rw [hg₁, hg₂]
    module
  rw [hid, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  have hmul : r₁ * ‖x₂ - x₁‖ ^ 2 ≤ (r₁ - r₂) * ⟪x₂, x₂ - x₁⟫_ℝ := by linarith
  have hdiv := div_le_div_of_nonneg_right hmul hr₁.le
  rw [mul_div_cancel_left₀ _ hr₁.ne'] at hdiv
  exact hdiv.trans_eq (div_mul_eq_mul_div _ _ _).symm

/-- Norm sensitivity bound along the viscosity curve for `0 < r₂ ≤ r₁`:
`‖viscosityPoint f r₂ - viscosityPoint f r₁‖ ≤ ((r₁ - r₂) / r₁) * ‖viscosityPoint f r₂‖`. -/
theorem norm_viscosityPoint_sub_le {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂₁ : r₂ ≤ r₁) :
    ‖viscosityPoint f r₂ - viscosityPoint f r₁‖ ≤
      ((r₁ - r₂) / r₁) * ‖viscosityPoint f r₂‖ := by
  set x₁ := viscosityPoint f r₁
  set x₂ := viscosityPoint f r₂
  have hcoef : 0 ≤ (r₁ - r₂) / r₁ := div_nonneg (sub_nonneg.mpr hr₂₁) hr₁.le
  by_cases hx : x₂ - x₁ = 0
  · rw [hx, norm_zero]
    exact mul_nonneg hcoef (norm_nonneg _)
  · have hpos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr hx
    have hsq := (norm_viscosityPoint_sub_sq_le hf_conv hf_lip hr₁ hr₂).trans
      (mul_le_mul_of_nonneg_left (real_inner_le_norm x₂ (x₂ - x₁)) hcoef)
    have hsq' : ‖x₂ - x₁‖ * ‖x₂ - x₁‖ ≤ (((r₁ - r₂) / r₁) * ‖x₂‖) * ‖x₂ - x₁‖ := by
      simpa only [sq, mul_assoc] using hsq
    exact le_of_mul_le_mul_right hsq' hpos

end ViscosityHilbert

end

end Papers.arxiv_2601_23035
