module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2603_00071.Preliminaries

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Subdifferential Calculus for the Generalized Heron–Waist Problem

Second half of Section 2 (`\label{sec:preliminaries}`, lines 457–615) of
`Heron_Waist_Final.tex`: distance and singleton norm
subdifferentials (Prop. 2.13 `\label{subgradientformula}`,
`\eqref{subgradientformula_forsingleton}`), affine composition (Thm. 2.14 `\label{affinetheorem}`),
block partial subdifferentials (`\eqref{subset_inclusion}`, Rem. 2.15
`\label{remark:subgradient_equality}`, `\eqref{sub_cartessian}`, Ex. 2.16
`\label{ex:subdiff_distance}`), and Moreau–Rockafellar finite-sum rule (Thm. 2.17
`\label{sumofsubgradient}`).
-/

public section

namespace Papers.arxiv_2603_00071

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

/-! ### Subdifferentials of distance functions and singleton norms -/

section DistanceSubdifferential

private lemma hilbertSubdiff_eq_singleton_inv_norm_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x p : E} (hxp : x ≠ p)
    (hfx : f x = ‖x - p‖) (hfp : f p = 0) (hle : ∀ z, f z ≤ ‖z - p‖)
    (hlower : ∀ y, ∃ q, f y = ‖y - q‖ ∧ ⟪x - p, q - p⟫_ℝ ≤ 0) :
    Optimization.hilbertSubdiff f x = {‖x - p‖⁻¹ • (x - p)} := by
  have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  ext v; rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv y ↦ ?_⟩
  · have hvp := hv p
    rw [hfp, hfx, show p - x = -(x - p) by abel, inner_neg_right] at hvp
    have hv_plus := hv (x + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, hfx] at hv_plus
    have htri := (hle (x + v)).trans (by simpa [add_sub_right_comm] using norm_add_le (x - p) v)
    have hv_norm : ‖v‖ = 1 := le_antisymm (by nlinarith [norm_nonneg v])
      (by nlinarith [real_inner_le_norm v (x - p), norm_nonneg v])
    have hinner_eq : ⟪v, x - p⟫_ℝ = ‖x - p‖ :=
      le_antisymm (by simpa [hv_norm] using real_inner_le_norm v (x - p)) (by linarith)
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hv_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hxp_pos.le), inv_mul_cancel₀ hxp_pos.ne',
      real_inner_smul_right, hinner_eq, inv_mul_cancel₀ hxp_pos.ne']; ring
  · subst hv; obtain ⟨q, hfy, hvi⟩ := hlower y
    have hsplit : ⟪x - p, y - x⟫_ℝ = ⟪x - p, y - q⟫_ℝ + ⟪x - p, q - p⟫_ℝ - ‖x - p‖ ^ 2 := by
      rw [show y - x = (y - q) + (q - p) - (x - p) by abel, inner_sub_right, inner_add_right,
        real_inner_self_eq_norm_sq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith [real_inner_le_norm (x - p) (y - q)] :
      ⟪x - p, y - x⟫_ℝ ≤ ‖x - p‖ * ‖y - q‖ - ‖x - p‖ ^ 2) (inv_nonneg.2 hxp_pos.le)
    rw [← real_inner_smul_left] at hmul
    have hrhs : ‖x - p‖⁻¹ * (‖x - p‖ * ‖y - q‖ - ‖x - p‖ ^ 2) = ‖y - q‖ - ‖x - p‖ := by
      field_simp [hxp_pos.ne']
    linarith

/-- Subdifferential of `z ↦ Metric.infDist z C` outside `C`: for nonempty closed convex `C` in a
complete real inner product space and `x ∉ C`, `hilbertSubdiff (fun z ↦ Metric.infDist z C) x` is
the singleton `{‖x - Optimization.metricProj C x‖⁻¹ • (x - Optimization.metricProj C x)}`. -/
theorem subdifferential_infDist_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x : E} (hx : x ∉ C) :
    Optimization.hilbertSubdiff (fun z ↦ Metric.infDist z C) x =
      {‖x - Optimization.metricProj C x‖⁻¹ • (x - Optimization.metricProj C x)} :=
  have hpC := Optimization.metricProj_mem hne hclosed hconv x
  hilbertSubdiff_eq_singleton_inv_norm_smul (fun h ↦ hx (h ▸ hpC))
    (dist_metricProj_eq_infDist hne hclosed hconv x).symm (Metric.infDist_zero_of_mem hpC)
    (fun z ↦ by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpC)
    fun y ↦ ⟨Optimization.metricProj C y, (dist_metricProj_eq_infDist hne hclosed hconv y).symm,
      Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x
        (Optimization.metricProj_mem hne hclosed hconv y)⟩

/-- Subdifferential of `z ↦ Metric.infDist z C` at `x ∈ C`: equals
`Optimization.normalCone C x ∩ Metric.closedBall 0 1`. -/
theorem subdifferential_infDist_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {x : E} (hx : x ∈ C) :
    Optimization.hilbertSubdiff (fun z ↦ Metric.infDist z C) x =
      Optimization.normalCone C x ∩ Metric.closedBall 0 1 := by
  ext v
  rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_inter_iff, Optimization.mem_normalCone_iff,
    Metric.mem_closedBall, dist_zero_right, Metric.infDist_zero_of_mem hx]
  refine ⟨fun hv ↦ ⟨⟨hx, fun y hy ↦ ?_⟩, ?_⟩, fun ⟨⟨_, hN⟩, hv_ball⟩ y ↦ ?_⟩
  · simpa [Metric.infDist_zero_of_mem hy] using hv y
  · have h := hv (x + v)
    have hle : Metric.infDist (x + v) C ≤ ‖v‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x + v) hx
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, zero_add] at h; nlinarith [norm_nonneg v]
  · rw [zero_add, Metric.le_infDist ⟨x, hx⟩]; intro ω hω
    have hsplit : ⟪v, y - x⟫_ℝ = ⟪v, y - ω⟫_ℝ + ⟪v, ω - x⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have h1 : ‖v‖ * ‖y - ω‖ ≤ 1 * dist y ω := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hv_ball (norm_nonneg _)
    linarith [real_inner_le_norm v (y - ω), hN ω hω]

/-- Subdifferential of the singleton distance `z ↦ ‖z - y‖` away from `y`: for `x ≠ y`,
`Optimization.hilbertSubdiff (fun z ↦ ‖z - y‖) x = {‖x - y‖⁻¹ • (x - y)}`. -/
theorem subdifferential_norm_sub_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hxy : x ≠ y) :
    Optimization.hilbertSubdiff (fun z ↦ ‖z - y‖) x = {‖x - y‖⁻¹ • (x - y)} :=
  hilbertSubdiff_eq_singleton_inv_norm_smul hxy rfl (by simp) (fun _ ↦ le_rfl)
    fun z ↦ ⟨y, rfl, by simp⟩

end DistanceSubdifferential

/-! ### Affine composition rule and block partial subdifferentials -/

section AffineAndPartialSubdiff

private lemma convex_epigraph_coe_univ {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  have h := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at h; nlinarith

private lemma hilbertSubdiff_zero_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x = {0} := by
  ext u
  rw [show (fun _ : H ↦ (0 : EReal)) = fun _ : H ↦ ((0 : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hu y ↦ by simp [hu]⟩
  have h1 := h (x + u)
  rw [add_sub_cancel_left, zero_add, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u))

/-- **Affine Composition Rule**: for `T₀ : H₁ →L[ℝ] H₂`, `c : H₂`, and globally convex
`ψ : H₂ → ℝ` continuous at `T₀ x + c`,
`hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x = T₀.adjoint '' hilbertSubdiff ψ (T₀ x + c)`. -/
theorem subdifferential_comp_affine {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (T₀ : H₁ →L[ℝ] H₂) (c : H₂)
    {ψ : H₂ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {x : H₁} (hcont : ContinuousAt ψ (T₀ x + c)) :
    Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x =
      ContinuousLinearMap.adjoint T₀ '' Optimization.hilbertSubdiff ψ (T₀ x + c) := by
  let ψc : H₂ → ℝ := fun w ↦ ψ (w + c)
  have hψc_conv : ConvexOn ℝ Set.univ ψc := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    simpa only [ψc, smul_eq_mul, show (a • u + b • v) + c = a • (u + c) + b • (v + c) by
      rw [smul_add, smul_add, ← add_add_add_comm, ← add_smul, hab, one_smul]] using
      hψ.2 (Set.mem_univ (u + c)) (Set.mem_univ (v + c)) ha hb hab⟩
  have hqual : ∃ x₀ : H₁, (0 : EReal) ≠ ⊤ ∧ (ψc (T₀ x₀) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (T₀ x₀), (ψc w : EReal) ≤ M :=
    ⟨x, EReal.zero_ne_top, EReal.coe_ne_top _, ψc (T₀ x) + 1,
      ((ContinuousAt.comp (g := ψ) (f := fun w : H₂ ↦ w + c) hcont
        (continuousAt_id.add continuousAt_const)).eventually
        (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hmr := TauCeti.subdifferential_innerₗ_add_comp_eq T₀
    (convex_epigraph_coe_univ (convexOn_const (0 : ℝ) convex_univ))
    (convex_epigraph_coe_univ hψc_conv)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x
  have hlhs : TauCeti.subdifferential (innerₗ H₁)
      (fun z ↦ ((0 : ℝ) : EReal) + (ψc (T₀ z) : EReal)) x =
      Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x := by
    rw [Optimization.hilbertSubdiff_def]; congr 1; ext z; simp [ψc]
  have hshift : TauCeti.subdifferential (innerₗ H₂) (fun w ↦ (ψc w : EReal)) (T₀ x) =
      Optimization.hilbertSubdiff ψ (T₀ x + c) := by
    ext v; rw [TauCeti.mem_subdifferential_coe_iff, Optimization.mem_hilbertSubdiff_iff]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have h' := h (y - c); rw [innerₗ_apply_apply, real_inner_comm] at h'
      simpa [ψc, show y - c - T₀ x = y - (T₀ x + c) by abel] using h'
    · have h' := h (y + c); rw [innerₗ_apply_apply, real_inner_comm]
      simpa [ψc, show y + c - (T₀ x + c) = y - T₀ x by abel] using h'
  rw [hlhs, show (fun _ : H₁ ↦ ((0 : ℝ) : EReal)) = fun _ ↦ (0 : EReal) from rfl,
    hilbertSubdiff_zero_ereal, Set.singleton_add, hshift] at hmr; simpa using hmr

/-- Finite-dimensional **Affine Composition Rule**: when `H₂` is finite-dimensional over `ℝ`,
global convexity of `ψ : H₂ → ℝ` automatically guarantees continuity at `T₀ x + c`. -/
theorem subdifferential_comp_affine_finiteDimensional {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂] (T₀ : H₁ →L[ℝ] H₂) (c : H₂)
    {ψ : H₂ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (x : H₁) :
    Optimization.hilbertSubdiff (fun z ↦ ψ (T₀ z + c)) x =
      ContinuousLinearMap.adjoint T₀ '' Optimization.hilbertSubdiff ψ (T₀ x + c) :=
  subdifferential_comp_affine T₀ c hψ
    ((hψ.continuousOn isOpen_univ).continuousAt (isOpen_univ.mem_nhds (Set.mem_univ _)))

/-- Partial block function fixing all coordinates except block `i : Fin m` of
`x : PiLp 2 (fun _ : Fin m ↦ E)`. -/
@[expose] def partialBlockFun {E : Type*} {m : ℕ} (f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ)
    (x : PiLp 2 (fun _ : Fin m ↦ E)) (i : Fin m) (y : E) : ℝ :=
  f (WithLp.toLp 2 (Function.update x.ofLp i y))

/-- Definitional unfolding of `Papers.arxiv_2603_00071.partialBlockFun`. -/
theorem partialBlockFun_def {E : Type*} {m : ℕ} (f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ)
    (x : PiLp 2 (fun _ : Fin m ↦ E)) (i : Fin m) :
    partialBlockFun f x i = fun y ↦ f (WithLp.toLp 2 (Function.update x.ofLp i y)) := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.partialBlockFun`. -/
@[simp, grind =]
theorem partialBlockFun_apply {E : Type*} {m : ℕ} (f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ)
    (x : PiLp 2 (fun _ : Fin m ↦ E)) (i : Fin m) (y : E) :
    partialBlockFun f x i y = f (WithLp.toLp 2 (Function.update x.ofLp i y)) := rfl

/-- Evaluating `partialBlockFun f x i` at `x i` recovers `f x`. -/
theorem partialBlockFun_self {E : Type*} {m : ℕ} (f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ)
    (x : PiLp 2 (fun _ : Fin m ↦ E)) (i : Fin m) :
    partialBlockFun f x i (x i) = f x := by
  rw [partialBlockFun_apply]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]

/-- Each coordinate of a subgradient of `f` at `x` is a subgradient of the corresponding partial
block function `partialBlockFun f x i` at `x i`. -/
theorem mem_partialBlockSubdiff_of_mem_hilbertSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ}
    {x v : PiLp 2 (fun _ : Fin m ↦ E)} (hv : v ∈ Optimization.hilbertSubdiff f x) (i : Fin m) :
    v i ∈ Optimization.hilbertSubdiff (partialBlockFun f x i) (x i) := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv ⊢; intro y
  have hle := hv (WithLp.toLp 2 (Function.update x.ofLp i y))
  have hinner : ⟪v, WithLp.toLp 2 (Function.update x.ofLp i y) - x⟫_ℝ = ⟪v i, y - x i⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact (Finset.sum_eq_single i (fun j _ hj ↦ by
      change ⟪v j, Function.update x.ofLp i y j - x j⟫_ℝ = 0; simp [hj]) (by simp)).trans
      (by change ⟪v i, Function.update x.ofLp i y i - x i⟫_ℝ = ⟪v i, y - x i⟫_ℝ; simp)
  rw [hinner] at hle; simpa [partialBlockFun_self, partialBlockFun_apply] using hle

/-- Every subdifferential of `f` on `PiLp 2 (fun _ : Fin m ↦ E)` is contained in the Cartesian
product of its partial block subdifferentials. -/
theorem hilbertSubdiff_subset_productSet_partialBlockFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ)
    (x : PiLp 2 (fun _ : Fin m ↦ E)) :
    Optimization.hilbertSubdiff f x ⊆ Optimization.productSet
        (fun i ↦ Optimization.hilbertSubdiff (partialBlockFun f x i) (x i)) :=
  fun _ hv i ↦ mem_partialBlockSubdiff_of_mem_hilbertSubdiff hv i

private noncomputable def blockInsertCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (i : Fin m) : E →L[ℝ] PiLp 2 (fun _ : Fin m ↦ E) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ PiLp.single 2 i z
      map_add' := fun a b ↦ by ext j; by_cases hj : j = i <;> simp [hj]
      map_smul' := fun r a ↦ by ext j; by_cases hj : j = i <;> simp [hj] } 1 fun z ↦ by
    rw [one_mul, PiLp.norm_eq_of_L2]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ j : Fin m, ‖(PiLp.single 2 i z : PiLp 2 (fun _ : Fin m ↦ E)) j‖ ^ 2 = ‖z‖ ^ 2 :=
      (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)).trans (by simp)
    rw [hsum, Real.sqrt_sq (norm_nonneg z)]

/-- For globally convex `f` continuous at `x`, the subdifferential of `partialBlockFun f x i` at
`x i` is the `i`-th coordinate projection of `Optimization.hilbertSubdiff f x`. -/
theorem hilbertSubdiff_partialBlockFun_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : PiLp 2 (fun _ : Fin m ↦ E)}
    (hcont : ContinuousAt f x) (i : Fin m) :
    Optimization.hilbertSubdiff (partialBlockFun f x i) (x i) =
      (fun v : PiLp 2 (fun _ : Fin m ↦ E) ↦ v i) '' Optimization.hilbertSubdiff f x := by
  let T₀ := blockInsertCLM (E := E) i
  let c : PiLp 2 (fun _ : Fin m ↦ E) := WithLp.toLp 2 (Function.update x.ofLp i 0)
  have hcomp : (fun z ↦ f (T₀ z + c)) = partialBlockFun f x i := by
    ext z; rw [partialBlockFun_apply]; congr 1; ext j
    by_cases hj : j = i <;> simp [T₀, blockInsertCLM, c, hj]
  have hTxc : T₀ (x i) + c = x := by
    ext j; by_cases hj : j = i <;> simp [T₀, blockInsertCLM, c, hj]
  have hadj : ∀ v : PiLp 2 (fun _ : Fin m ↦ E), ContinuousLinearMap.adjoint T₀ v = v i := by
    intro v; refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
    exact (Finset.sum_eq_single i (fun j _ hj ↦ by
      change ⟪v j, (T₀ z) j⟫_ℝ = 0; simp [T₀, blockInsertCLM, hj]) (by simp)).trans
      (by change ⟪v i, (T₀ z) i⟫_ℝ = ⟪v i, z⟫_ℝ; simp [T₀, blockInsertCLM])
  have hres := subdifferential_comp_affine T₀ c hf (hTxc.symm ▸ hcont)
  rw [hcomp, hTxc] at hres; simpa [hadj] using hres

/-- Finite-dimensional specialization of `hilbertSubdiff_partialBlockFun_eq`: when `E` is
finite-dimensional over `ℝ`, global convexity of `f` automatically provides continuity at `x`. -/
theorem hilbertSubdiff_partialBlockFun_eq_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    {f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x : PiLp 2 (fun _ : Fin m ↦ E)) (i : Fin m) :
    Optimization.hilbertSubdiff (partialBlockFun f x i) (x i) =
      (fun v : PiLp 2 (fun _ : Fin m ↦ E) ↦ v i) '' Optimization.hilbertSubdiff f x :=
  hilbertSubdiff_partialBlockFun_eq hf
    ((hf.continuousOn isOpen_univ).continuousAt (isOpen_univ.mem_nhds (Set.mem_univ _))) i

private lemma hasDerivAt_partialBlockFun_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ}
    {x : PiLp 2 (fun _ : Fin m ↦ E)} {i : Fin m} {g w : E}
    (hg : HasGradientAt (partialBlockFun f x i) g (x i)) :
    HasDerivAt (fun s : ℝ ↦ partialBlockFun f x i (x i + s • w)) ⟪g, w⟫_ℝ 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x i + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x i)
  have hfd : HasFDerivAt (partialBlockFun f x i)
      (InnerProductSpace.toDual ℝ E g) (x i + (0 : ℝ) • w) := by simpa using hg.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
  simp only [InnerProductSpace.toDual_apply_apply] at hcomp; exact hcomp

private lemma mem_hilbertSubdiff_of_hasGradientAt_partial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : PiLp 2 (fun _ : Fin m ↦ E)} {g : Fin m → E}
    (hg : ∀ i : Fin m, HasGradientAt (partialBlockFun f x i) (g i) (x i)) :
    WithLp.toLp 2 g ∈ Optimization.hilbertSubdiff f x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y; rcases Nat.eq_zero_or_pos m with rfl | _
  · obtain rfl : y = x := Subsingleton.elim y x; simp
  · let w : ℝ := ((m : ℝ) + 1)⁻¹; have hw_pos : 0 < w := by positivity
    have hmw : ((m : ℝ) + 1) * w = 1 := mul_inv_cancel₀ (by positivity)
    have hw_sum : w + ∑ _ : Fin m, w = 1 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith
    have hconv_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∑ i : Fin m, (f x - partialBlockFun f x i (x i + (-t) • (y i - x i))) / t ≤
          f y - f x := fun t ht_pos ht_le ↦ by
      let yt : PiLp 2 (fun _ : Fin m ↦ E) := (1 - t) • x + t • y
      let zi : Fin m → PiLp 2 (fun _ : Fin m ↦ E) :=
        fun i ↦ WithLp.toLp 2 (Function.update x.ofLp i (x i + (-t) • (y i - x i)))
      have hcombo : w • yt + ∑ i : Fin m, w • zi i = x := by
        ext j
        have hterm : ∀ i : Fin m,
            (w • zi i) j = w • x j + if i = j then -(w * t) • (y j - x j) else 0 := fun i ↦ by
          rw [PiLp.smul_apply]; by_cases hij : j = i
          · subst hij; simp [zi, smul_add, smul_smul]
          · simp [zi, hij, Ne.symm hij]
        rw [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
        dsimp only [yt]; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        rw [show w • ((1 - t) • x j + t • y j) + (((m : ℝ) * w) • x j + -(w * t) • (y j - x j)) =
          (((m : ℝ) + 1) * w) • x j by simp only [smul_add, smul_sub, smul_smul, neg_smul]; module,
          hmw, one_smul]
      have hj := hf.map_add_sum_le (t := Finset.univ) (w := fun _ ↦ w) (p := zi) (v := w) (q := yt)
        (fun _ _ ↦ hw_pos.le) hw_sum (fun _ _ ↦ Set.mem_univ _) hw_pos.le (Set.mem_univ _)
      rw [hcombo] at hj; simp only [smul_eq_mul] at hj
      have h1 := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      rw [mul_add, Finset.mul_sum] at h1; simp_rw [← mul_assoc, hmw, one_mul] at h1
      have hyt : f yt ≤ (1 - t) * f x + t * f y := by
        simpa [yt, smul_eq_mul] using
          hf.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
      have hsum_le : ∑ i : Fin m, (f x - f (zi i)) ≤ (f y - f x) * t := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith
      simpa only [partialBlockFun_apply, ← Finset.sum_div] using (div_le_iff₀ ht_pos).2 hsum_le
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ht ↦ neg_lt_zero.2 ht)
    have hlim_i : ∀ i : Fin m, Tendsto
        (fun t : ℝ ↦ (f x - partialBlockFun f x i (x i + (-t) • (y i - x i))) / t)
        (𝓝[>] 0) (𝓝 ⟪g i, y i - x i⟫_ℝ) := fun i ↦ by
      refine ((hasDerivAt_partialBlockFun_line (hg i)
        (w := y i - x i)).tendsto_slope_zero_left.comp hneg).congr fun t ↦ ?_
      dsimp only [Function.comp_def]
      rw [zero_add, smul_eq_mul, show partialBlockFun f x i (x i + (0 : ℝ) • (y i - x i)) =
        f x by rw [zero_smul, add_zero, partialBlockFun_self]]; ring
    have hle_sum := le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦ hlim_i i)
      (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ hconv_t t ht.1 ht.2)
    simp only [PiLp.inner_apply, PiLp.sub_apply]; linarith

/-- If `f` is globally convex on `PiLp 2 (fun _ : Fin m ↦ E)` and every partial block function
`partialBlockFun f x i` has gradient `g i` at `x i`, then `Optimization.hilbertSubdiff f x`
equals the singleton `{WithLp.toLp 2 g}`. -/
theorem hilbertSubdiff_eq_singleton_of_hasGradientAt_partial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {f : PiLp 2 (fun _ : Fin m ↦ E) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : PiLp 2 (fun _ : Fin m ↦ E)} {g : Fin m → E}
    (hg : ∀ i : Fin m, HasGradientAt (partialBlockFun f x i) (g i) (x i)) :
    Optimization.hilbertSubdiff f x = {WithLp.toLp 2 g} := by
  ext v; rw [Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ mem_hilbertSubdiff_of_hasGradientAt_partial hf hg⟩; ext i
  have hvi := Optimization.mem_hilbertSubdiff_iff.1
    (mem_partialBlockSubdiff_of_mem_hilbertSubdiff hv i)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hmin : IsLocalMin (fun s : ℝ ↦ partialBlockFun f x i (x i + s • w) - s * ⟪v i, w⟫_ℝ) 0 :=
    Filter.Eventually.of_forall fun s ↦ by
      have h1 := hvi (x i + s • w); rw [add_sub_cancel_left, real_inner_smul_right] at h1
      dsimp only; rw [zero_smul, add_zero, zero_mul, sub_zero]; linarith
  have hsub := IsLocalMin.hasDerivAt_eq_zero hmin
    ((hasDerivAt_partialBlockFun_line (hg i)).sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪v i, w⟫_ℝ))
  simp only [one_mul, sub_eq_zero] at hsub; exact hsub.symm

private lemma hasGradientAt_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u v : E} (huv : u ≠ v) :
    HasGradientAt (fun y : E ↦ ‖y - v‖) (‖u - v‖⁻¹ • (u - v)) u := by
  have hpos : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - v‖ ^ 2) (2 • innerSL ℝ (u - v)) u := by
    simpa using ((hasFDerivAt_id u).sub_const v).norm_sq
  have hsqrt := hsq.sqrt (sq_pos_of_pos hpos).ne'
  rw [show (fun y : E ↦ √(‖y - v‖ ^ 2)) = fun y : E ↦ ‖y - v‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt; rw [hasGradientAt_iff_hasFDerivAt]
  refine hsqrt.congr_fderiv ?_; ext w
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply, smul_apply,
    innerSL_apply_apply, Real.sqrt_sq hpos.le, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

/-- **Example (Subdifferential of pairwise distance)**: on `PiLp 2 (fun _ : Fin m ↦ E)` with
`2 ≤ m` and `a 0 ≠ a 1`, the subdifferential of `z ↦ ‖z 0 - z 1‖` at `a` is the singleton
`{(‖a 0 - a 1‖⁻¹ • (a 0 - a 1), ‖a 0 - a 1‖⁻¹ • (a 1 - a 0), 0, ..., 0)}`. -/
theorem hilbertSubdiff_pair_dist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} [NeZero m] (hm : 2 ≤ m) {a : PiLp 2 (fun _ : Fin m ↦ E)}
    (ha : a 0 ≠ a 1) :
    Optimization.hilbertSubdiff (fun z : PiLp 2 (fun _ : Fin m ↦ E) ↦ ‖z 0 - z 1‖) a =
      {WithLp.toLp 2 (fun k : Fin m ↦ if k = 0 then ‖a 0 - a 1‖⁻¹ • (a 0 - a 1)
        else if k = 1 then ‖a 0 - a 1‖⁻¹ • (a 1 - a 0) else 0)} := by
  have h01 : (0 : Fin m) ≠ (1 : Fin m) := fun h ↦ by
    have hval := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)] at hval; omega
  have hconv : ConvexOn ℝ Set.univ (fun z : PiLp 2 (fun _ : Fin m ↦ E) ↦ ‖z 0 - z 1‖) :=
    ⟨convex_univ, fun x _ y _ s t hs ht _ ↦ by
      change ‖(s • x + t • y : PiLp 2 (fun _ : Fin m ↦ E)) 0 -
          (s • x + t • y : PiLp 2 (fun _ : Fin m ↦ E)) 1‖ ≤ s • ‖x 0 - x 1‖ + t • ‖y 0 - y 1‖
      rw [show (s • x + t • y : PiLp 2 (fun _ : Fin m ↦ E)) 0 -
          (s • x + t • y : PiLp 2 (fun _ : Fin m ↦ E)) 1 = s • (x 0 - x 1) + t • (y 0 - y 1) by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_sub]; abel, smul_eq_mul, smul_eq_mul]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])⟩
  let F : PiLp 2 (fun _ : Fin m ↦ E) → ℝ := fun z ↦ ‖z 0 - z 1‖
  refine hilbertSubdiff_eq_singleton_of_hasGradientAt_partial (f := F) hconv fun k ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; simpa [show partialBlockFun F a 0 = fun y : E ↦ ‖y - a 1‖ from
      funext fun y ↦ by simp [F, partialBlockFun_apply, h01.symm]] using hasGradientAt_norm_sub ha
  · by_cases hk1 : k = 1
    · subst hk1; simpa [hk0, norm_sub_rev, show partialBlockFun F a 1 = fun y : E ↦ ‖y - a 0‖ from
        funext fun y ↦ by simp [F, partialBlockFun_apply, h01, norm_sub_rev]]
        using hasGradientAt_norm_sub ha.symm
    · simpa [hk0, hk1, show partialBlockFun F a k = fun _ : E ↦ ‖a 0 - a 1‖ from
        funext fun y ↦ by simp [F, partialBlockFun_apply, Ne.symm hk0, Ne.symm hk1]]
        using hasGradientAt_const (𝕜 := ℝ) (F := E) (c := ‖a 0 - a 1‖) (x := a k)

end AffineAndPartialSubdiff

/-! ### Moreau–Rockafellar finite-sum rule -/

section MoreauRockafellarFiniteSum

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f₁ f₂ : E → EReal}
    (hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    (hf₂ : Convex ℝ {p : E × ℝ | f₂ p.1 ≤ (p.2 : EReal)})
    (hbot₁ : ∀ z, f₁ z ≠ ⊥) (hbot₂ : ∀ z, f₂ z ≠ ⊥) :
    Convex ℝ {p : E × ℝ | f₁ p.1 + f₂ p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hxr hys ⊢
  have hne : ∀ {u : E} {t : ℝ}, f₁ u + f₂ u ≤ (t : EReal) → f₁ u ≠ ⊤ ∧ f₂ u ≠ ⊤ := fun {u t} hut ↦
    ⟨fun h ↦ (hut.trans_lt (EReal.coe_lt_top t)).ne (h ▸ EReal.top_add_of_ne_bot (hbot₂ u)),
     fun h ↦ (hut.trans_lt (EReal.coe_lt_top t)).ne (h ▸ EReal.add_top_of_ne_bot (hbot₁ u))⟩
  obtain ⟨hx₁, hx₂⟩ := hne hxr; obtain ⟨hy₁, hy₂⟩ := hne hys
  have hmem₂ : ∀ {u : E} {t : ℝ}, f₁ u ≠ ⊤ → f₂ u ≠ ⊤ → f₁ u + f₂ u ≤ (t : EReal) →
      (u, t - (f₁ u).toReal) ∈ {p : E × ℝ | f₂ p.1 ≤ (p.2 : EReal)} := fun hu₁ hu₂ hut ↦ by
    rw [Set.mem_ofPred_eq, ← EReal.coe_toReal hu₂ (hbot₂ _), EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hu₁ (hbot₁ _), ← EReal.coe_toReal hu₂ (hbot₂ _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hut; linarith
  have h1 := hf₁ (x := (x, (f₁ x).toReal)) (EReal.le_coe_toReal hx₁)
    (y := (y, (f₁ y).toReal)) (EReal.le_coe_toReal hy₁) ha hb hab
  have h2 := hf₂ (hmem₂ hx₁ hx₂ hxr) (hmem₂ hy₁ hy₂ hys) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2
  exact (add_le_add h1 h2).trans_eq (by rw [← EReal.coe_add]; congr 1; ring)

private lemma convex_epigraph_finset_sum_and_ne_bot {ι E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (t : Finset ι) {ψ : ι → E → EReal}
    (hconv : ∀ i ∈ t, Convex ℝ {p : E × ℝ | ψ i p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ i ∈ t, ∀ y, ψ i y ≠ ⊥) :
    Convex ℝ {p : E × ℝ | (∑ i ∈ t, ψ i p.1) ≤ (p.2 : EReal)} ∧ ∀ y, (∑ i ∈ t, ψ i y) ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb _ ↦ ?_, fun _ ↦ by simp⟩
    simp only [Set.mem_ofPred_eq, Finset.sum_empty, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at hxr hys ⊢
    have hxr' : (0 : ℝ) ≤ r := by simpa using hxr
    have hys' : (0 : ℝ) ≤ s := by simpa using hys
    simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_nonneg] using
      (by positivity : (0 : ℝ) ≤ a * r + b * s)
  | @insert a t' hat ih =>
    obtain ⟨hconv_t', hbot_t'⟩ := ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    refine ⟨(show {p : E × ℝ | (∑ i ∈ insert a t', ψ i p.1) ≤ (p.2 : EReal)} =
        {p : E × ℝ | ψ a p.1 + (∑ i ∈ t', ψ i p.1) ≤ (p.2 : EReal)} from
        Set.ext fun p ↦ by simp [Finset.sum_insert hat]) ▸
      convex_epigraph_add (hconv a (Finset.mem_insert_self a t')) hconv_t'
        (hbot a (Finset.mem_insert_self a t')) hbot_t', fun y ↦ ?_⟩
    rw [Finset.sum_insert hat, EReal.add_ne_bot_iff]
    exact ⟨hbot a (Finset.mem_insert_self a t') y, hbot_t' y⟩

private lemma eventually_finset_sum_le_of_bdd_above {ι E : Type*} [TopologicalSpace E]
    (t : Finset ι) {ψ : ι → E → EReal} {xBar : E}
    (hbdd : ∀ i ∈ t, ∃ M : ℝ, ∀ᶠ w in 𝓝 xBar, ψ i w ≤ (M : EReal)) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝 xBar, (∑ i ∈ t, ψ i w) ≤ (M : EReal) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | @insert a t' hat ih =>
    obtain ⟨Ma, hMa⟩ := hbdd a (Finset.mem_insert_self a t')
    obtain ⟨Mt, hMt⟩ := ih fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
    exact ⟨Ma + Mt, (hMa.and hMt).mono fun w ⟨hwa, hwt⟩ ↦ by
      rw [Finset.sum_insert hat, EReal.coe_add]; exact add_le_add hwa hwt⟩

private lemma erealSubdifferential_insert_of_bdd_above {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {a : ι} {t' : Finset ι}
    (hat : a ∉ t') {ψ : ι → E → EReal}
    (hconv : ∀ i ∈ insert a t', Convex ℝ {p : E × ℝ | ψ i p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ i ∈ insert a t', ∀ y, ψ i y ≠ ⊥) {xBar : E} (hdom : ∀ i ∈ insert a t', ψ i xBar ≠ ⊤)
    (hbdd_t' : ∀ i ∈ t', ∃ M : ℝ, ∀ᶠ w in 𝓝 xBar, ψ i w ≤ (M : EReal)) (x : E)
    (ih : Optimization.erealSubdifferential (fun y ↦ ∑ i ∈ t', ψ i y) x = {u : E | ∃ w : ι → E,
        (∀ i ∈ t', w i ∈ Optimization.erealSubdifferential (ψ i) x) ∧ u = ∑ i ∈ t', w i}) :
    Optimization.erealSubdifferential (fun y ↦ ∑ i ∈ insert a t', ψ i y) x = {u : E | ∃ w : ι → E,
        (∀ i ∈ insert a t', w i ∈ Optimization.erealSubdifferential (ψ i) x) ∧
          u = ∑ i ∈ insert a t', w i} := by
  classical
  obtain ⟨hsum_conv, hsum_bot⟩ := convex_epigraph_finset_sum_and_ne_bot t'
    (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
    (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
  obtain ⟨M, hM⟩ := eventually_finset_sum_le_of_bdd_above t' hbdd_t'
  have hsum_top : (∑ i ∈ t', ψ i xBar) ≠ ⊤ :=
    Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) EReal.zero_ne_top
      fun i hi ↦ hdom i (Finset.mem_insert_of_mem hi)
  have hsum_eq : (fun y ↦ ∑ i ∈ insert a t', ψ i y) = ψ a + fun y ↦ ∑ i ∈ t', ψ i y :=
    funext fun y ↦ Finset.sum_insert hat
  rw [Optimization.erealSubdifferential_def, hsum_eq,
    TauCeti.subdifferential_innerₗ_add_eq (hconv a (Finset.mem_insert_self a t')) hsum_conv
      (hbot a (Finset.mem_insert_self a t')) hsum_bot
      ⟨xBar, hdom a (Finset.mem_insert_self a t'), hsum_top, M, hM⟩ x,
    ← Optimization.erealSubdifferential_def, ← Optimization.erealSubdifferential_def, ih]
  ext u; simp only [Set.mem_add, Set.mem_ofPred_eq]; constructor
  · rintro ⟨wa, hwa, _, ⟨wt, hwt, rfl⟩, rfl⟩
    refine ⟨fun i ↦ if i = a then wa else wt i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hit'
      · simpa using hwa
      · simpa [show i ≠ a from fun h ↦ hat (h ▸ hit')] using hwt i hit'
    · rw [Finset.sum_insert hat, ite_eq_left rfl]
      exact congrArg (wa + ·) (Finset.sum_congr rfl fun i hit' ↦
        (ite_eq_right (c := i = a) fun h ↦ hat (h ▸ hit')).symm)
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w a, hw a (by simp), ∑ i ∈ t', w i, ⟨w, fun i hi ↦ hw i (by simp [hi]), rfl⟩,
      (Finset.sum_insert (f := w) hat).symm⟩

private lemma erealSubdifferential_finset_sum_of_bdd_above {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (t : Finset ι) {ψ : ι → E → EReal}
    (hconv : ∀ i ∈ t, Convex ℝ {p : E × ℝ | ψ i p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ i ∈ t, ∀ y, ψ i y ≠ ⊥) {xBar : E} (hdom : ∀ i ∈ t, ψ i xBar ≠ ⊤)
    (hbdd : ∀ i ∈ t, ∃ M : ℝ, ∀ᶠ w in 𝓝 xBar, ψ i w ≤ (M : EReal)) (x : E) :
    Optimization.erealSubdifferential (fun y ↦ ∑ i ∈ t, ψ i y) x = {u : E | ∃ w : ι → E,
        (∀ i ∈ t, w i ∈ Optimization.erealSubdifferential (ψ i) x) ∧ u = ∑ i ∈ t, w i} := by
  classical
  induction t using Finset.induction_on with
  | empty => ext u; simp [Optimization.erealSubdifferential_def, hilbertSubdiff_zero_ereal]
  | @insert a t' hat ih =>
    have mem {i : ι} (hi : i ∈ t') : i ∈ insert a t' := Finset.mem_insert_of_mem hi
    exact erealSubdifferential_insert_of_bdd_above hat hconv hbot hdom
      (fun i hi ↦ hbdd i (mem hi)) x
      (ih (fun i hi ↦ hconv i (mem hi)) (fun i hi ↦ hbot i (mem hi))
        (fun i hi ↦ hdom i (mem hi)) (fun i hi ↦ hbdd i (mem hi)))

/-- **Moreau–Rockafellar finite-sum rule**: for a finite family `ψ : ι → E → EReal` of functions
with convex real epigraphs never taking `⊥`, if there exists `xBar` in the intersection of their
effective domains at which all but at most one summand are continuous (`ContinuousAt (ψ i) xBar`),
then at every `x : E`, `Optimization.erealSubdifferential (fun y ↦ ∑ i ∈ s, ψ i y) x` equals the
Minkowski sum of `Optimization.erealSubdifferential (ψ i) x` over `i ∈ s`. -/
theorem erealSubdifferential_finset_sum_of_all_but_one_continuous {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι)
    {ψ : ι → E → EReal} (hconv : ∀ i ∈ s, Convex ℝ {p : E × ℝ | ψ i p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ i ∈ s, ∀ y, ψ i y ≠ ⊥) (hqual : ∃ xBar : E, (∀ i ∈ s, ψ i xBar ≠ ⊤) ∧
      ∃ i₀ ∈ s, ∀ i ∈ s, i ≠ i₀ → ContinuousAt (ψ i) xBar) (x : E) :
    Optimization.erealSubdifferential (fun y ↦ ∑ i ∈ s, ψ i y) x = {u : E | ∃ w : ι → E,
        (∀ i ∈ s, w i ∈ Optimization.erealSubdifferential (ψ i) x) ∧ u = ∑ i ∈ s, w i} := by
  classical
  obtain ⟨xBar, hdom, i₀, hi₀, hrest⟩ := hqual
  let t : Finset ι := s.erase i₀; have ht_sub : t ⊆ s := Finset.erase_subset i₀ s
  have hbdd_t : ∀ i ∈ t, ∃ M : ℝ, ∀ᶠ w in 𝓝 xBar, ψ i w ≤ (M : EReal) := fun i hi ↦ by
    have hlt : ψ i xBar < (((ψ i xBar).toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (hdom i (ht_sub hi)) (hbot i (ht_sub hi) xBar), EReal.coe_lt_coe_iff]
      exact lt_add_one _
    exact ⟨_, ((hrest i (ht_sub hi) (Finset.ne_of_mem_erase hi)).eventually
      (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦ hw.le⟩
  have hins := erealSubdifferential_insert_of_bdd_above (Finset.notMem_erase i₀ s)
    (by simpa [t, Finset.insert_erase hi₀] using hconv)
    (by simpa [t, Finset.insert_erase hi₀] using hbot)
    (by simpa [t, Finset.insert_erase hi₀] using hdom) hbdd_t x
    (erealSubdifferential_finset_sum_of_bdd_above t
      (fun i hi ↦ hconv i (ht_sub hi)) (fun i hi ↦ hbot i (ht_sub hi))
      (fun i hi ↦ hdom i (ht_sub hi)) hbdd_t x)
  simpa only [t, Finset.insert_erase hi₀] using hins

end MoreauRockafellarFiniteSum

end Papers.arxiv_2603_00071
