module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_17127.Defs
import PaperLib.Optimization.Conic.FinitelyGenerated
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences

/-!
# Uniqueness, Rescaled Frank--Wolfe Recursions, Gamma Bounds, and Dual Gap Growth

This module establishes uniqueness under exposed-face coercivity, open-loop reciprocal schedule
rescaling, Euler Gamma polynomial bounds, and radial quadratic growth for the dual variational
inequality gap on compact polytopes (`arXiv:2610.17127`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.eq_of_isVariationalInequalitySol_of_isFaceCoerciveAt`,
  `Papers.arxiv_2610_17127.viSolutionSet_eq_singleton_of_hasFaceCoercivityAt`,
  `Papers.arxiv_2610_17127.isFaceCoerciveAt_of_isStronglyMonotoneOperatorOn`.
- `Papers.arxiv_2610_17127.rectCounterexampleSet`,
  `Papers.arxiv_2610_17127.rectCounterexampleOp`,
  `Papers.arxiv_2610_17127.isFaceCoerciveAt_rectCounterexample`,
  `Papers.arxiv_2610_17127.not_isStronglyMonotoneOperatorOn_rectCounterexample`.
- `Papers.arxiv_2610_17127.isAdmissibleSchedule_reciprocalStep`,
  `Papers.arxiv_2610_17127.scheduleRho_smul_sub_succ`,
  `Papers.arxiv_2610_17127.gammaRho_smul_sub_succ`,
  `Papers.arxiv_2610_17127.exists_gammaRho_asymp_bounds`,
  `Papers.arxiv_2610_17127.exists_gammaWeight_asymp_bounds`.
- `Papers.arxiv_2610_17127.exists_radial_quadratic_growth`,
  `Papers.arxiv_2610_17127.dualGap_le_inner_add_sq`,
  `Papers.arxiv_2610_17127.exists_radial_quadratic_growth_and_dualGap_le`.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `lem:unique` and face-coercivity comparison (L510–534),
  `sec:rescale` and `\eqref{eq:rescale}` (L725–796, L1820), and `lem:dual-growth`,
  `\eqref{eq:radial-growth}`, `\eqref{eq:dual-gap-bound}` (L1070–1115).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Uniqueness under Exposed-Face Coercivity and Strong Monotonicity Comparison -/

section UniquenessAndFaceCoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_inner_segment {Φ : E → E} {x h : E} (hdiff : DifferentiableAt ℝ Φ x) :
    HasDerivAt (fun t : ℝ ↦ ⟪Φ (x + t • h), h⟫_ℝ) ⟪fderiv ℝ Φ x h, h⟫_ℝ 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add x
  have hf : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
  simpa using (hf.comp_hasDerivAt 0 hlin).inner ℝ (hasDerivAt_const (0 : ℝ) h)

private theorem eq_of_mem_of_inner_le_zero {K : Set E} (hconv : Convex ℝ K) {Φ : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E} (hdiff : DifferentiableAt ℝ Φ xStar)
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) {μStar : ℝ}
    (hcoerc : IsFaceCoerciveAt K Φ xStar μStar) {y : E} (hyK : y ∈ K)
    (hinner : ⟪Φ y, y - xStar⟫_ℝ ≤ 0) : y = xStar := by
  let h : E := y - xStar
  have h1 : 0 ≤ ⟪Φ xStar, h⟫_ℝ := hxStar.inner_nonneg hyK
  have h2 := hmono y hyK xStar hxStar.mem; rw [inner_sub_left] at h2
  have hx0 : ⟪Φ xStar, h⟫_ℝ = 0 := by linarith
  have hy0 : ⟪Φ y, h⟫_ℝ = 0 := by linarith
  have hy_face : y ∈ exposedSolFace K Φ xStar := mem_exposedSolFace_iff.mpr ⟨hyK, fun v hv ↦ by
    have hv0 := hxStar.inner_nonneg hv; rw [inner_sub_right] at hx0 hv0; linarith⟩
  have hh_sub := sub_mem_exposedSolSubspace hy_face (mem_exposedSolFace_self hxStar)
  have hseg_zero : ∀ t ∈ Ioo (0 : ℝ) 1, ⟪Φ (xStar + t • h), h⟫_ℝ = 0 := fun t ⟨ht0, ht1⟩ ↦ by
    have hxt : xStar + t • h ∈ K := by
      rw [show xStar + t • h = (1 - t) • xStar + t • y by
        dsimp [h]; rw [sub_smul, smul_sub, one_smul]; abel]
      exact hconv hxStar.mem hyK (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hm_lo := hmono (xStar + t • h) hxt xStar hxStar.mem
    rw [add_sub_cancel_left, inner_smul_right, inner_sub_left, hx0, sub_zero] at hm_lo
    have hm_hi := hmono y hyK (xStar + t • h) hxt
    rw [show y - (xStar + t • h) = (1 - t) • h by dsimp [h]; rw [sub_smul, one_smul]; abel,
      inner_smul_right, inner_sub_left, hy0, zero_sub] at hm_hi
    linarith [nonneg_of_mul_nonneg_right hm_lo ht0,
      nonneg_of_mul_nonneg_right hm_hi (sub_pos.mpr ht1)]
  have hderiv := (hasDerivAt_inner_segment (h := h) hdiff).tendsto_slope_zero_right
  have hev : (fun t : ℝ ↦ t⁻¹ • (⟪Φ (xStar + (0 + t) • h), h⟫_ℝ -
      ⟪Φ (xStar + (0 : ℝ) • h), h⟫_ℝ)) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp [zero_add, zero_smul, add_zero, hseg_zero t ht, hx0]
  have hfderiv_zero := tendsto_nhds_unique hderiv (tendsto_const_nhds.congr' hev.symm)
  rcases isFaceCoerciveAt_iff.mp hcoerc with ⟨hμ, hcoerc_h⟩
  have hnorm0 : ‖h‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith [hcoerc_h h hh_sub]) hμ
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Strict radial positivity $\langle \Phi(y), y - x^* \rangle > 0$ for feasible $y \neq x^*$
under monotonicity, differentiability at $x^*$, and exposed-face coercivity. -/
theorem inner_pos_of_ne_of_isFaceCoerciveAt {K : Set E} (hconv : Convex ℝ K) {Φ : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E} (hdiff : DifferentiableAt ℝ Φ xStar)
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) {μStar : ℝ}
    (hcoerc : IsFaceCoerciveAt K Φ xStar μStar) {y : E} (hyK : y ∈ K) (hne : y ≠ xStar) :
    0 < ⟪Φ y, y - xStar⟫_ℝ := by
  by_contra hle; push Not at hle
  exact hne (eq_of_mem_of_inner_le_zero hconv hmono hdiff hxStar hcoerc hyK hle)

/-- Exposed-face coercivity at $x^*$ implies uniqueness for $\mathrm{VI}(K, \Phi)$. -/
theorem eq_of_isVariationalInequalitySol_of_isFaceCoerciveAt {K : Set E} (hconv : Convex ℝ K)
    {Φ : E → E} (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hdiff : DifferentiableAt ℝ Φ xStar) (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    {μStar : ℝ} (hcoerc : IsFaceCoerciveAt K Φ xStar μStar) {y : E}
    (hy : GameTheory.IsVariationalInequalitySol K Φ y) : y = xStar := by
  refine eq_of_mem_of_inner_le_zero hconv hmono hdiff hxStar hcoerc hy.mem ?_
  have h := hy.inner_nonneg hxStar.mem; rw [inner_sub_right] at h ⊢; linarith

/-- Existential exposed-face coercivity implies uniqueness of the VI solution. -/
theorem eq_of_isVariationalInequalitySol_of_hasFaceCoercivityAt {K : Set E} (hconv : Convex ℝ K)
    {Φ : E → E} (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hdiff : DifferentiableAt ℝ Φ xStar) (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {y : E}
    (hy : GameTheory.IsVariationalInequalitySol K Φ y) : y = xStar := by
  rcases hasFaceCoercivityAt_iff.mp hcoerc with ⟨μStar, hμ⟩
  exact eq_of_isVariationalInequalitySol_of_isFaceCoerciveAt hconv hmono hdiff hxStar hμ hy

/-- Under exposed-face coercivity, the variational inequality solution set equals $\{x^*\}$. -/
theorem viSolutionSet_eq_singleton_of_hasFaceCoercivityAt {K : Set E} (hconv : Convex ℝ K)
    {Φ : E → E} (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hdiff : DifferentiableAt ℝ Φ xStar) (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) : viSolutionSet K Φ = {xStar} := by
  ext y; simp only [mem_viSolutionSet_iff, mem_singleton_iff]
  exact ⟨eq_of_isVariationalInequalitySol_of_hasFaceCoercivityAt hconv hmono hdiff hxStar hcoerc,
    fun hy ↦ hy ▸ hxStar⟩

private theorem exists_two_sided_segment_of_mem_exposedSolSubspace {K : Set E}
    (hconv : Convex ℝ K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) {h : E}
    (hh : h ∈ exposedSolSubspace K Φ xStar) :
    ∃ z ∈ K, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → z + t • h ∈ K := by
  rw [exposedSolSubspace_eq_span_sub] at hh; refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro x ⟨u, hu, v, hv, rfl⟩
    have huK : u ∈ K := (mem_exposedSolFace_iff.mp hu).1
    have hvK : v ∈ K := (mem_exposedSolFace_iff.mp hv).1
    refine ⟨(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v,
      hconv huK hvK (by positivity) (by positivity) (by norm_num), 1 / 2, by positivity,
      fun t ht ↦ ?_⟩
    have h_abs := abs_le.mp ht
    rw [show (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + t • (u - v) =
      (1 / 2 + t) • u + (1 / 2 - t) • v by rw [add_smul, sub_smul, smul_sub]; abel]
    exact hconv huK hvK (by linarith) (by linarith) (by ring)
  · exact ⟨xStar, hxStar.mem, 1, zero_lt_one, fun _ _ ↦ by simp [hxStar.mem]⟩
  · rintro h₁ h₂ _ _ ⟨z₁, hz₁, δ₁, hδ₁, hseg₁⟩ ⟨z₂, hz₂, δ₂, hδ₂, hseg₂⟩
    refine ⟨(1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂,
      hconv hz₁ hz₂ (by positivity) (by positivity) (by norm_num), min δ₁ δ₂ / 2, by positivity,
      fun t ht ↦ ?_⟩
    have ht1 : |2 * t| ≤ δ₁ := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [ht.trans (div_le_div_of_nonneg_right (min_le_left δ₁ δ₂) zero_le_two)]
    have ht2 : |2 * t| ≤ δ₂ := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [ht.trans (div_le_div_of_nonneg_right (min_le_right δ₁ δ₂) zero_le_two)]
    rw [show (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ + t • (h₁ + h₂) =
      (1 / 2 : ℝ) • (z₁ + (2 * t) • h₁) + (1 / 2 : ℝ) • (z₂ + (2 * t) • h₂) by
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul,
        show (1 / 2 : ℝ) * (2 * t) = t by ring]; abel]
    exact hconv (hseg₁ (2 * t) ht1) (hseg₂ (2 * t) ht2)
      (by positivity) (by positivity) (by norm_num)
  · rintro r h₀ _ ⟨z₀, hz₀, δ₀, hδ₀, hseg₀⟩
    by_cases hr : r = 0
    · exact ⟨z₀, hz₀, 1, zero_lt_one, fun _ _ ↦ by simp [hr, hz₀]⟩
    · have hr_pos : 0 < |r| := abs_pos.mpr hr
      refine ⟨z₀, hz₀, δ₀ / |r|, div_pos hδ₀ hr_pos, fun t ht ↦ ?_⟩; rw [← mul_smul]
      exact hseg₀ (t * r) ((abs_mul t r).trans_le
        ((mul_le_mul_of_nonneg_right ht hr_pos.le).trans_eq (div_mul_cancel₀ δ₀ hr_pos.ne')))

/-- Global $\mu$-strong monotonicity on a convex set $K$ implies exposed-face coercivity with
modulus $\mu > 0$ at any variational inequality solution $x^*$ when $\Phi$ is $C^1$ near $K$. -/
theorem isFaceCoerciveAt_of_isStronglyMonotoneOperatorOn {K : Set E} (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) {μ : ℝ}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ) (hμ : 0 < μ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) :
    IsFaceCoerciveAt K Φ xStar μ := by
  refine isFaceCoerciveAt_iff.mpr ⟨hμ, fun h hh ↦ ?_⟩
  obtain ⟨z, hzK, δ, hδ, hseg⟩ :=
    exists_two_sided_segment_of_mem_exposedSolSubspace hconv hxStar hh
  let w : ℝ → E := fun θ ↦ (1 - θ) • xStar + θ • z
  have hw_mem : ∀ θ ∈ Ioc (0 : ℝ) 1, w θ ∈ K := fun θ ⟨hθ0, hθ1⟩ ↦
    hconv hxStar.mem hzK (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
  have hw_fderiv : ∀ θ ∈ Ioc (0 : ℝ) 1, μ * ‖h‖ ^ 2 ≤ ⟪fderiv ℝ Φ (w θ) h, h⟫_ℝ := by
    intro θ ⟨hθ0, hθ1⟩
    have hwK : w θ ∈ K := hw_mem θ ⟨hθ0, hθ1⟩
    have hderiv :=
      (hasDerivAt_inner_segment (h := h) (hΦ.differentiableAt hwK)).tendsto_slope_zero_right
    refine ge_of_tendsto hderiv ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos hθ0 hδ)] with t ⟨ht0, htδ⟩
    have htθ_le : |t / θ| ≤ δ := by
      rw [abs_of_pos (div_pos ht0 hθ0)]; exact (div_le_iff₀' hθ0).mpr htδ.le
    have hwtK : w θ + t • h ∈ K := by
      rw [show w θ + t • h = (1 - θ) • xStar + θ • (z + (t / θ) • h) by
        dsimp [w]; rw [smul_add, smul_smul, mul_div_cancel₀ t hθ0.ne']; abel]
      exact hconv hxStar.mem (hseg (t / θ) htθ_le)
        (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
    have hsm := hstrong (w θ + t • h) hwtK (w θ) hwK
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, ← mul_assoc,
      inner_smul_right, inner_sub_left] at hsm
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    calc μ * ‖h‖ ^ 2 = t⁻¹ * (μ * t * ‖h‖ ^ 2) := by field_simp
      _ ≤ t⁻¹ * (⟪Φ (w θ + t • h), h⟫_ℝ - ⟪Φ (w θ), h⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr ht0.le)
  have hw_tendsto : Tendsto w (𝓝[>] 0) (𝓝[K] xStar) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous w := ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
      exact (show w 0 = xStar by simp [w]) ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ ⟨hθ0, hθ1⟩; exact hw_mem θ ⟨hθ0, hθ1.le⟩
  have h1 := (hΦ.continuousOn_fderiv xStar hxStar.mem).tendsto.comp hw_tendsto
  refine ge_of_tendsto
    ((((ContinuousLinearMap.apply ℝ E h).continuous.tendsto _).comp h1).inner tendsto_const_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ ⟨hθ0, hθ1⟩
  exact hw_fderiv θ ⟨hθ0, hθ1.le⟩

/-- Global strong monotonicity implies `HasFaceCoercivityAt` at any variational inequality
solution when $\Phi$ is $C^1$ near $K$. -/
theorem hasFaceCoercivityAt_of_isStronglyMonotoneOperatorOn {K : Set E} (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) {μ : ℝ}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ) (hμ : 0 < μ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) :
    HasFaceCoercivityAt K Φ xStar :=
  hasFaceCoercivityAt_iff.mpr
    ⟨μ, isFaceCoerciveAt_of_isStronglyMonotoneOperatorOn hconv hΦ hstrong hμ hxStar⟩

/-- Planar rectangle $[-1, 1] \times [0, 1] \subseteq \mathbb{R}^2$ witnessing that exposed-face
coercivity does not imply global strong monotonicity. -/
def rectCounterexampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

theorem rectCounterexampleSet_def :
    rectCounterexampleSet = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_rectCounterexampleSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectCounterexampleSet ↔ p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Monotone planar mapping $\Phi(x, y) = (x, 1)$ on `rectCounterexampleSet`. -/
noncomputable def rectCounterexampleOp (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0, 1]

theorem rectCounterexampleOp_def (p : EuclideanSpace ℝ (Fin 2)) :
    rectCounterexampleOp p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0, 1] := by rfl

@[simp]
theorem rectCounterexampleOp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    rectCounterexampleOp p 0 = p 0 := by simp [rectCounterexampleOp]

@[simp]
theorem rectCounterexampleOp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    rectCounterexampleOp p 1 = 1 := by simp [rectCounterexampleOp]

/-- `rectCounterexampleSet` is the convex hull of its four corners, hence a convex polytope. -/
theorem isPolytope_rectCounterexampleSet : Convex.IsPolytope rectCounterexampleSet := by
  classical
  let v₀₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]
  let v₁₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let v₀₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 1]
  let v₁₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀₀, v₁₀, v₀₁, v₁₁}
  refine Convex.isPolytope_iff.mpr ⟨S, Subset.antisymm ?_ ?_⟩
  · refine convexHull_min (fun p hp ↦ ?_) (fun x ⟨⟨_, _⟩, ⟨_, _⟩⟩ y ⟨⟨_, _⟩, ⟨_, _⟩⟩ a b _ _ _ ↦ ?_)
    · simp only [S, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [v₀₀, v₁₀, v₀₁, v₁₁]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        nlinarith
  · intro p ⟨⟨hp0_lo, hp0_hi⟩, ⟨hp1_lo, hp1_hi⟩⟩
    have hmem : ∀ u ∈ S, u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun u hu ↦ subset_convexHull ℝ _ hu
    have hconv_hull := convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    let α : ℝ := (1 + p 0) / 2
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith
    have hq₀ := hconv_hull (hmem v₀₀ (by simp [S])) (hmem v₁₀ (by simp [S]))
      hα1 hα0 (sub_add_cancel 1 α)
    have hq₁ := hconv_hull (hmem v₀₁ (by simp [S])) (hmem v₁₁ (by simp [S]))
      hα1 hα0 (sub_add_cancel 1 α)
    have hp_eq : (1 - p 1) • ((1 - α) • v₀₀ + α • v₁₀) + p 1 • ((1 - α) • v₀₁ + α • v₁₁) = p := by
      ext i; fin_cases i <;> simp [α, v₀₀, v₁₀, v₀₁, v₁₁] <;> ring
    exact hp_eq ▸ hconv_hull hq₀ hq₁ (sub_nonneg.mpr hp1_hi) hp1_lo (sub_add_cancel 1 (p 1))

private noncomputable def rectProjLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private theorem rectCounterexampleOp_eq_affine : rectCounterexampleOp =
    fun p ↦ rectProjLin p + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1] := by
  ext p i; fin_cases i <;> simp [rectProjLin]

/-- `rectCounterexampleOp` is $C^1$ near `rectCounterexampleSet`. -/
theorem isContDiffNear_rectCounterexampleOp :
    IsContDiffNear rectCounterexampleSet rectCounterexampleOp := by
  refine isContDiffNear_iff.mpr ⟨Set.univ, isOpen_univ, subset_univ _, ?_⟩
  rw [rectCounterexampleOp_eq_affine]; exact (rectProjLin.contDiff.add contDiff_const).contDiffOn

/-- `rectCounterexampleOp` is monotone on `rectCounterexampleSet`. -/
theorem isMonotoneOperatorOn_rectCounterexampleOp :
    GameTheory.IsMonotoneOperatorOn rectCounterexampleSet rectCounterexampleOp := by
  intro x _ y _; rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, rectCounterexampleOp_apply_zero,
    rectCounterexampleOp_apply_one, sub_self, mul_zero, add_zero]
  exact mul_self_nonneg (x 0 - y 0)

/-- The origin $(0, 0)$ solves $\mathrm{VI}(K, \Phi)$ on `rectCounterexampleSet`. -/
theorem isVariationalInequalitySol_rectCounterexample_zero :
    GameTheory.IsVariationalInequalitySol rectCounterexampleSet rectCounterexampleOp 0 := by
  refine GameTheory.isVariationalInequalitySol_iff.mpr ⟨by simp, fun y hy ↦ ?_⟩
  rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.zero_apply, rectCounterexampleOp_apply_zero,
    rectCounterexampleOp_apply_one, mul_zero, mul_one, zero_add]
  exact hy.2.1

/-- `rectCounterexampleOp` is coercive with modulus $1$ on the exposed solution face at $(0, 0)$. -/
theorem isFaceCoerciveAt_rectCounterexample :
    IsFaceCoerciveAt rectCounterexampleSet rectCounterexampleOp 0 1 := by
  refine isFaceCoerciveAt_iff.mpr ⟨zero_lt_one, fun h hh ↦ ?_⟩
  have hh1_inner :=
    inner_eq_zero_of_mem_exposedSolSubspace isVariationalInequalitySol_rectCounterexample_zero hh
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hh1_inner
  simp only [RCLike.inner_apply, conj_trivial, PiLp.zero_apply, rectCounterexampleOp_apply_zero,
    rectCounterexampleOp_apply_one, mul_zero, mul_one, zero_add] at hh1_inner
  let c : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hfderiv : HasFDerivAt rectCounterexampleOp rectProjLin 0 := by
    rw [rectCounterexampleOp_eq_affine]
    have h0 := (rectProjLin.hasFDerivAt (x := 0)).add (hasFDerivAt_const c 0)
    rwa [add_zero] at h0
  rw [hfderiv.fderiv, one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp [rectProjLin, hh1_inner, sq]

/-- `rectCounterexampleOp` is not $\mu$-strongly monotone on `rectCounterexampleSet` ($\mu > 0$). -/
theorem not_isStronglyMonotoneOperatorOn_rectCounterexample {μ : ℝ} (hμ : 0 < μ) :
    ¬ GameTheory.IsStronglyMonotoneOperatorOn rectCounterexampleSet μ rectCounterexampleOp := by
  intro hstrong
  let p : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hineq := hstrong p (by simp [p]) 0 (by simp)
  have hnorm : ‖p - 0‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p]
  have hinner : ⟪rectCounterexampleOp p - rectCounterexampleOp 0, p - 0⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p]
  rw [hnorm, hinner] at hineq; linarith

end UniquenessAndFaceCoercivity

/-! ### Rescaling the Frank--Wolfe Recursion and Euler Gamma Asymptotics -/

section RescalingAndGammaBounds

/-- Open-loop reciprocal step sizes $\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$) are
strictly positive. -/
theorem reciprocalStep_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    0 < reciprocalStep α β k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [reciprocalStep_apply]; exact div_pos hα (by linarith)

/-- Open-loop reciprocal step sizes $\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$) are
at most $1$. -/
theorem reciprocalStep_le_one {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    reciprocalStep α β k ≤ 1 := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [reciprocalStep_apply, div_le_one (by linarith)]; linarith

/-- For $k \ge 1$ and $0 < \alpha \le \beta$, `reciprocalStep α β k < 1`. -/
theorem reciprocalStep_lt_one {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    reciprocalStep α β k < 1 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [reciprocalStep_apply, div_lt_one (by linarith)]; linarith

private theorem tendsto_reciprocalStep_zero (α β : ℝ) :
    Tendsto (reciprocalStep α β) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + β)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [show reciprocalStep α β = fun k : ℕ ↦ α * ((k : ℝ) + β)⁻¹ from
    funext fun k ↦ by rw [reciprocalStep_apply, div_eq_mul_inv]]
  simpa using hinv.const_mul α

private theorem not_summable_reciprocalStep {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ Summable (reciprocalStep α β) := fun hsum ↦ by
  have h1 : Summable (fun k : ℕ ↦ α⁻¹ * reciprocalStep α β k) := hsum.mul_left α⁻¹
  have heq : (fun k : ℕ ↦ α⁻¹ * reciprocalStep α β k) =
      fun k : ℕ ↦ 1 / |(k : ℝ) + β| ^ (1 : ℝ) := funext fun k ↦ by
    rw [reciprocalStep_apply, abs_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hβ),
      Real.rpow_one]; field_simp
  rw [heq, Real.summable_one_div_nat_add_rpow] at h1; exact lt_irrefl (1 : ℝ) h1

/-- For $0 < \alpha \le \beta$, `reciprocalStep α β` is an admissible step-size schedule. -/
theorem isAdmissibleSchedule_reciprocalStep {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    IsAdmissibleSchedule (reciprocalStep α β) :=
  isAdmissibleSchedule_iff.mpr
    ⟨fun k ↦ ⟨reciprocalStep_pos hα hαβ k, reciprocalStep_le_one hα hαβ k⟩,
      tendsto_reciprocalStep_zero α β, not_summable_reciprocalStep hα (hα.trans_le hαβ)⟩

/-- Additive rescaling identity for any Frank--Wolfe step under `scheduleRho` and
`scheduleWeight`. -/
theorem scheduleRho_smul_sub_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n k : ℕ} (hnk : n ≤ k) {γ : ℕ → ℝ} (hγ : γ k < 1) {x s : ℕ → E} (xStar : E)
    (hstep : x (k + 1) = x k + γ k • (s k - x k)) :
    scheduleRho n γ (k + 1) • (x (k + 1) - xStar) =
      scheduleRho n γ k • (x k - xStar) + scheduleWeight n γ k • (s k - xStar) := by
  have hdiff : x (k + 1) - xStar = (1 - γ k) • (x k - xStar) + γ k • (s k - xStar) := by
    rw [hstep, sub_smul, one_smul]; simp only [smul_sub]; abel
  rw [hdiff, smul_add, smul_smul, smul_smul, scheduleRho_succ_mul_one_sub hnk hγ,
    ← scheduleWeight_def]

/-- Positivity of `gammaRho α β k` for $0 < \alpha \le \beta$ and $k \ge 1$. -/
theorem gammaRho_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    0 < gammaRho α β k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [gammaRho_def]; exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Positivity of `gammaWeight α β k` for $0 < \alpha \le \beta$ and $k \ge 1$. -/
theorem gammaWeight_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    0 < gammaWeight α β k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [gammaWeight_def]; exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos (by linarith)))

/-- Contraction-cancellation recurrence $\rho_{k+1} (1 - \gamma_k) = \rho_k$ for `gammaRho`. -/
theorem gammaRho_succ_mul_one_sub {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    gammaRho α β (k + 1) * (1 - reciprocalStep α β k) = gammaRho α β k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((k : ℝ) + β - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hkβ : (k : ℝ) + β ≠ 0 := by linarith
  have hkβα : (k : ℝ) + β - α ≠ 0 := by linarith
  have ha1 : Real.Gamma ((k : ℝ) + 1 + β) = ((k : ℝ) + β) * Real.Gamma ((k : ℝ) + β) := by
    rw [show (k : ℝ) + 1 + β = ((k : ℝ) + β) + 1 by ring, Real.Gamma_add_one hkβ]
  have ha2 : Real.Gamma ((k : ℝ) + 1 + β - α) =
      ((k : ℝ) + β - α) * Real.Gamma ((k : ℝ) + β - α) := by
    rw [show (k : ℝ) + 1 + β - α = ((k : ℝ) + β - α) + 1 by ring, Real.Gamma_add_one hkβα]
  rw [gammaRho_def, gammaRho_def, reciprocalStep_apply, Nat.cast_add, Nat.cast_one, ha1, ha2]
  field_simp

/-- Relation $w_k = \rho_{k+1} \gamma_k$ between `gammaWeight` and `gammaRho`. -/
theorem gammaWeight_eq_gammaRho_succ_mul {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ}
    (hk : 1 ≤ k) : gammaWeight α β k = gammaRho α β (k + 1) * reciprocalStep α β k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hG2 : Real.Gamma ((k : ℝ) + β + 1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hkβ : (k : ℝ) + β ≠ 0 := by linarith
  have ha1 : Real.Gamma ((k : ℝ) + 1 + β) = ((k : ℝ) + β) * Real.Gamma ((k : ℝ) + β) := by
    rw [show (k : ℝ) + 1 + β = ((k : ℝ) + β) + 1 by ring, Real.Gamma_add_one hkβ]
  rw [gammaWeight_def, gammaRho_def, reciprocalStep_apply, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + β - α = (k : ℝ) + β + 1 - α by ring, ha1, Real.Gamma_add_one hα.ne']
  field_simp

/-- Proportionality `gammaRho α β k = gammaRho α β 1 * scheduleRho 1 (reciprocalStep α β) k`. -/
theorem gammaRho_eq_mul_scheduleRho {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    gammaRho α β k = gammaRho α β 1 * scheduleRho 1 (reciprocalStep α β) k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [scheduleRho_succ hk, ← mul_div_assoc, ← ih]
    exact eq_div_of_mul_eq (sub_ne_zero.mpr (reciprocalStep_lt_one hα hαβ hk).ne')
      (gammaRho_succ_mul_one_sub hα hαβ hk)

/-- Proportionality between `gammaWeight α β k` and `scheduleWeight 1 (reciprocalStep α β) k`. -/
theorem gammaWeight_eq_mul_scheduleWeight {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ}
    (hk : 1 ≤ k) :
    gammaWeight α β k = gammaRho α β 1 * scheduleWeight 1 (reciprocalStep α β) k := by
  rw [gammaWeight_eq_gammaRho_succ_mul hα hαβ hk,
    gammaRho_eq_mul_scheduleRho hα hαβ (hk.trans (Nat.le_succ k)), mul_assoc, ← scheduleWeight_def]

/-- Additive rescaling identity for open-loop reciprocal steps under `gammaRho` and
`gammaWeight`. -/
theorem gammaRho_smul_sub_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) {x s : ℕ → E} (xStar : E)
    (hstep : x (k + 1) = x k + reciprocalStep α β k • (s k - x k)) :
    gammaRho α β (k + 1) • (x (k + 1) - xStar) =
      gammaRho α β k • (x k - xStar) + gammaWeight α β k • (s k - xStar) := by
  rw [gammaRho_eq_mul_scheduleRho hα hαβ (hk.trans (Nat.le_succ k)),
    gammaRho_eq_mul_scheduleRho hα hαβ hk, gammaWeight_eq_mul_scheduleWeight hα hαβ hk,
    mul_smul, mul_smul, mul_smul, ← smul_add,
    scheduleRho_smul_sub_succ hk (reciprocalStep_lt_one hα hαβ hk) xStar hstep]

/-- Closed form $\rho_k = k + \beta - 1$ when $\alpha = 1$ and $\beta \ge 1$ ($k \ge 1$). -/
theorem gammaRho_one {β : ℝ} (hβ : 1 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    gammaRho 1 β k = (k : ℝ) + β - 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpos : 0 < (k : ℝ) + β - 1 := by linarith
  have ha : Real.Gamma ((k : ℝ) + β) = ((k : ℝ) + β - 1) * Real.Gamma ((k : ℝ) + β - 1) :=
    (congrArg Real.Gamma (by ring : (k : ℝ) + β = ((k : ℝ) + β - 1) + 1)).trans
      (Real.Gamma_add_one hpos.ne')
  rw [gammaRho_def, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, one_mul, ha,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hpos).ne']

/-- Closed form $w_k = 1$ when $\alpha = 1$ and $\beta \ge 1$ ($k \ge 1$). -/
theorem gammaWeight_one {β : ℝ} (hβ : 1 ≤ β) {k : ℕ} (hk : 1 ≤ k) : gammaWeight 1 β k = 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [gammaWeight_def, Real.Gamma_one, one_mul, show (k : ℝ) + β + 1 - 1 = (k : ℝ) + β by ring,
    div_self (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- Closed form $\rho_k = k$ for the harmonic schedule $\alpha = \beta = 1$ ($k \ge 1$). -/
theorem gammaRho_one_one {k : ℕ} (hk : 1 ≤ k) : gammaRho 1 1 k = k := by
  rw [gammaRho_one le_rfl hk, add_sub_cancel_right]

/-- Closed form $w_k = 1$ for the harmonic schedule $\alpha = \beta = 1$ ($k \ge 1$). -/
theorem gammaWeight_one_one {k : ℕ} (hk : 1 ≤ k) : gammaWeight 1 1 k = 1 :=
  gammaWeight_one le_rfl hk

/-- Closed form $\rho_k = k(k+1)/2$ for the standard schedule $\alpha = \beta = 2$ ($k \ge 1$). -/
theorem gammaRho_two_two {k : ℕ} (hk : 1 ≤ k) : gammaRho 2 2 k = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hGk : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (2 + 1) = 2 := by
    rw [Real.Gamma_add_one two_ne_zero, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
  rw [gammaRho_def, hG3, show (k : ℝ) + 2 - 2 = (k : ℝ) by ring,
    show (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one (by linarith)]; field_simp

/-- Closed form $w_k = k + 1$ for the standard schedule $\alpha = \beta = 2$ ($k \ge 1$). -/
theorem gammaWeight_two_two {k : ℕ} (hk : 1 ≤ k) : gammaWeight 2 2 k = (k : ℝ) + 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have ha : Real.Gamma ((k : ℝ) + 2) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) :=
    (congrArg Real.Gamma (by ring : (k : ℝ) + 2 = ((k : ℝ) + 1) + 1)).trans
      (Real.Gamma_add_one (by linarith))
  rw [gammaWeight_def, hG2, one_mul, show (k : ℝ) + 2 + 1 - 2 = (k : ℝ) + 1 by ring, ha,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- Exact weight-to-rescaling ratio $w_k / \rho_k = \alpha / (k + \beta - \alpha)$ ($k \ge 1$). -/
theorem gammaWeight_div_gammaRho {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    gammaWeight α β k / gammaRho α β k = α / ((k : ℝ) + β - α) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hGkβ : Real.Gamma ((k : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGsub : Real.Gamma ((k : ℝ) + β - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [gammaWeight_def, gammaRho_def, Real.Gamma_add_one hα.ne',
    show (k : ℝ) + β + 1 - α = ((k : ℝ) + β - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  field_simp

/-- Exact consecutive weight ratio $w_k / w_{k+1} = (k + \beta + 1 - \alpha) / (k + \beta)$
($k \ge 1$). -/
theorem gammaWeight_div_gammaWeight_succ {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ}
    (hk : 1 ≤ k) :
    gammaWeight α β k / gammaWeight α β (k + 1) = ((k : ℝ) + β + 1 - α) / ((k : ℝ) + β) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hGkβ : Real.Gamma ((k : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGsub : Real.Gamma ((k : ℝ) + β + 1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [gammaWeight_def, gammaWeight_def, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + β + 1 - α = ((k : ℝ) + β + 1 - α) + 1 by ring,
    show (k : ℝ) + 1 + β = ((k : ℝ) + β) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]; field_simp

/-- For $\alpha > 1$ and $\beta \ge \alpha$, `gammaWeight α β` strictly increases ($k \ge 1$). -/
theorem gammaWeight_lt_succ_of_one_lt {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) {k : ℕ}
    (hk : 1 ≤ k) : gammaWeight α β k < gammaWeight α β (k + 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [← div_lt_one (gammaWeight_pos hα0 hαβ (hk.trans (Nat.le_succ k))),
    gammaWeight_div_gammaWeight_succ hα0 hαβ hk, div_lt_one (by linarith)]; linarith

/-- For $0 < \alpha < 1$ and $\beta \ge \alpha$, `gammaWeight α β` decreases ($k \ge 1$). -/
theorem gammaWeight_succ_lt_of_lt_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α ≤ β)
    {k : ℕ} (hk : 1 ≤ k) : gammaWeight α β (k + 1) < gammaWeight α β k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [← one_lt_div (gammaWeight_pos hα0 hαβ (hk.trans (Nat.le_succ k))),
    gammaWeight_div_gammaWeight_succ hα0 hαβ hk, one_lt_div (by linarith)]; linarith

private theorem abs_neg_log_one_sub_sub_le {t : ℝ} (ht : t ≤ 1 / 2) :
    |-Real.log (1 - t) - t| ≤ 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h1
  have h2 : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]; nlinarith
  exact abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos hpos], by linarith⟩

private theorem abs_log_one_add_sub_le {s : ℝ} (hs0 : 0 ≤ s) :
    |Real.log (1 + s) - s| ≤ s ^ 2 := by
  have hpos : 0 < 1 + s := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h1
  have h2 : (1 + s)⁻¹ - 1 ≤ -(s - s ^ 2) := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]; nlinarith [mul_nonneg hs0 (sq_nonneg s)]
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hpos]⟩

/-- Two-sided polynomial bounds $c_1 k^\alpha \le \rho_k \le c_2 k^\alpha$ for the normalized
product sequence `scheduleRho 1 (reciprocalStep α β) k` ($k \ge 1$). -/
theorem exists_scheduleRho_reciprocalStep_asymp_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ α ≤ scheduleRho 1 (reciprocalStep α β) k ∧
        scheduleRho 1 (reciprocalStep α β) k ≤ c₂ * (k : ℝ) ^ α := by
  let γ : ℕ → ℝ := reciprocalStep α β
  let d : ℕ → ℝ := fun j ↦ -Real.log (1 - γ j) - α * Real.log (1 + 1 / (j : ℝ))
  have hd_sum : Summable (fun j : ℕ ↦ |d j|) := by
    obtain ⟨J, hJ⟩ := exists_nat_ge (2 * α + 1)
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * α ^ 2 + α * β + α)) ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj_ge : 2 * α + 1 ≤ (j : ℝ) := hJ.trans (Nat.cast_le.mpr hj)
    have hj_pos : 0 < (j : ℝ) := by linarith
    have hβ_pos : 0 < β := hα.trans_le hαβ
    have hγ0 : 0 ≤ γ j := (reciprocalStep_pos hα hαβ j).le
    have hγ_le : γ j ≤ α / (j : ℝ) := by
      dsimp [γ]; rw [reciprocalStep_apply]
      exact div_le_div_of_nonneg_left hα.le hj_pos (by linarith)
    have hγ_half : γ j ≤ 1 / 2 :=
      hγ_le.trans ((div_le_div_iff₀ hj_pos zero_lt_two).mpr (by linarith))
    have hb1 : |-Real.log (1 - γ j) - γ j| ≤ 2 * α ^ 2 * (1 / (j : ℝ) ^ 2) :=
      (abs_neg_log_one_sub_sub_le hγ_half).trans
        (by calc 2 * (γ j) ^ 2 ≤ 2 * (α / (j : ℝ)) ^ 2 := by gcongr
              _ = 2 * α ^ 2 * (1 / (j : ℝ) ^ 2) := by ring)
    have hb2 : |γ j - α / (j : ℝ)| ≤ α * β * (1 / (j : ℝ) ^ 2) := by
      rw [show γ j - α / (j : ℝ) = -(α * β / (((j : ℝ) + β) * (j : ℝ))) by
          dsimp [γ]; rw [reciprocalStep_apply]; field_simp; ring,
        abs_neg, abs_of_pos (div_pos (mul_pos hα hβ_pos) (mul_pos (by linarith) hj_pos))]
      calc α * β / (((j : ℝ) + β) * (j : ℝ)) ≤ α * β / (j : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hj_pos) (by nlinarith)
        _ = α * β * (1 / (j : ℝ) ^ 2) := by ring
    have hb3 : |α / (j : ℝ) - α * Real.log (1 + 1 / (j : ℝ))| ≤ α * (1 / (j : ℝ) ^ 2) := by
      rw [show α / (j : ℝ) - α * Real.log (1 + 1 / (j : ℝ)) =
          -(α * (Real.log (1 + 1 / (j : ℝ)) - 1 / (j : ℝ))) by ring,
        abs_neg, abs_mul, abs_of_pos hα]
      have hlog := abs_log_one_add_sub_le (one_div_nonneg.mpr hj_pos.le)
      rw [one_div_pow] at hlog; exact mul_le_mul_of_nonneg_left hlog hα.le
    rw [Real.norm_eq_abs, abs_abs]
    calc |d j| = |((-Real.log (1 - γ j) - γ j) + (γ j - α / (j : ℝ))) +
          (α / (j : ℝ) - α * Real.log (1 + 1 / (j : ℝ)))| := congrArg abs (by dsimp [d]; ring)
      _ ≤ |-Real.log (1 - γ j) - γ j| + |γ j - α / (j : ℝ)| +
          |α / (j : ℝ) - α * Real.log (1 + 1 / (j : ℝ))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (2 * α ^ 2 + α * β + α) * (1 / (j : ℝ) ^ 2) := by linarith
  let S : ℝ := ∑' j : ℕ, |d j|
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨Real.exp (-S), Real.exp S, Real.exp_pos (-S),
    Real.exp_le_exp.mpr (by linarith), fun k hk ↦ ?_⟩
  have htele : ∑ j ∈ Finset.Ico 1 k, Real.log (1 + 1 / (j : ℝ)) = Real.log (k : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [Finset.sum_Ico_succ_top hm, ih, show 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by
        field_simp, Real.log_div (by positivity) hm_pos.ne', Nat.cast_add, Nat.cast_one]; ring
  have hrho_pos : 0 < scheduleRho 1 γ k :=
    scheduleRho_pos (fun j hj ↦ reciprocalStep_lt_one hα hαβ hj)
  have hdiff_eq : Real.log (scheduleRho 1 γ k) - α * Real.log (k : ℝ) =
      ∑ j ∈ Finset.Ico 1 k, d j := by
    rw [scheduleRho_def, Real.log_inv, Real.log_prod fun j hj ↦
        (sub_pos.mpr (reciprocalStep_lt_one hα hαβ (Finset.mem_Ico.mp hj).1)).ne',
      ← Finset.sum_neg_distrib, ← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have habs_le : |Real.log (scheduleRho 1 γ k) - α * Real.log (k : ℝ)| ≤ S :=
    hdiff_eq ▸ (Finset.abs_sum_le_sum_abs _ _).trans
      (hd_sum.sum_le_tsum (Finset.Ico 1 k) fun _ _ ↦ abs_nonneg _)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog_bounds := abs_le.mp habs_le
  rw [show Real.exp (-S) * (k : ℝ) ^ α = Real.exp (-S + α * Real.log (k : ℝ)) by
      rw [Real.exp_add, Real.rpow_def_of_pos hk_pos, mul_comm α],
    show Real.exp S * (k : ℝ) ^ α = Real.exp (S + α * Real.log (k : ℝ)) by
      rw [Real.exp_add, Real.rpow_def_of_pos hk_pos, mul_comm α], ← Real.exp_log hrho_pos]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Two-sided polynomial bounds $c_1 k^\alpha \le \rho_k \le c_2 k^\alpha$ for `gammaRho α β k`
($k \ge 1$). -/
theorem exists_gammaRho_asymp_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ α ≤ gammaRho α β k ∧ gammaRho α β k ≤ c₂ * (k : ℝ) ^ α := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbounds⟩ := exists_scheduleRho_reciprocalStep_asymp_bounds hα hαβ
  have h1 : 0 < gammaRho α β 1 := gammaRho_pos hα hαβ le_rfl
  refine ⟨gammaRho α β 1 * c₁, gammaRho α β 1 * c₂, mul_pos h1 hc₁,
    mul_le_mul_of_nonneg_left hc₁₂ h1.le, fun k hk ↦ ?_⟩
  rw [gammaRho_eq_mul_scheduleRho hα hαβ hk, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hbounds k hk).1 h1.le,
    mul_le_mul_of_nonneg_left (hbounds k hk).2 h1.le⟩

/-- Two-sided polynomial bounds $c_1 k^{\alpha - 1} \le w_k \le c_2 k^{\alpha - 1}$ for
`gammaWeight α β k` ($k \ge 1$). -/
theorem exists_gammaWeight_asymp_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (α - 1) ≤ gammaWeight α β k ∧
        gammaWeight α β k ≤ c₂ * (k : ℝ) ^ (α - 1) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrho⟩ := exists_gammaRho_asymp_bounds hα hαβ
  have hden_pos : 0 < 1 + β - α := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  refine ⟨c₁ * (α / (1 + β - α)), c₂ * α, mul_pos hc₁ (div_pos hα hden_pos),
    mul_le_mul hc₁₂ (div_le_self hα.le (by linarith)) (div_pos hα hden_pos).le hc₂.le,
    fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hrho_pos : 0 < gammaRho α β k := gammaRho_pos hα hαβ hk
  have hw_eq : gammaWeight α β k = gammaRho α β k * (α / ((k : ℝ) + β - α)) := by
    rw [← gammaWeight_div_gammaRho hα hαβ hk, mul_div_cancel₀ _ hrho_pos.ne']
  have hrpow : (k : ℝ) ^ α * (k : ℝ)⁻¹ = (k : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, sub_eq_add_neg]
  have hrat_lo : α / (1 + β - α) * (k : ℝ)⁻¹ ≤ α / ((k : ℝ) + β - α) := by
    rw [← div_eq_mul_inv, div_div]; refine div_le_div_of_nonneg_left hα.le (by linarith) ?_
    linarith [mul_nonneg (sub_nonneg.mpr hαβ) (sub_nonneg.mpr hk1)]
  have hrat_hi : α / ((k : ℝ) + β - α) ≤ α * (k : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hk_pos]; nlinarith
  rw [hw_eq]; refine ⟨?_, ?_⟩
  · calc c₁ * (α / (1 + β - α)) * (k : ℝ) ^ (α - 1)
        = (c₁ * (k : ℝ) ^ α) * (α / (1 + β - α) * (k : ℝ)⁻¹) := by rw [← hrpow]; ring
      _ ≤ gammaRho α β k * (α / ((k : ℝ) + β - α)) :=
        mul_le_mul (hrho k hk).1 hrat_lo (by positivity) hrho_pos.le
  · calc gammaRho α β k * (α / ((k : ℝ) + β - α))
        ≤ (c₂ * (k : ℝ) ^ α) * (α * (k : ℝ)⁻¹) :=
        mul_le_mul (hrho k hk).2 hrat_hi (div_nonneg hα.le (by linarith))
          (mul_nonneg hc₂.le (Real.rpow_nonneg hk_pos.le α))
      _ = c₂ * α * (k : ℝ) ^ (α - 1) := by rw [← hrpow]; ring

private theorem rpow_le_one_add_rpow_max {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (q : ℝ) :
    (k : ℝ) ^ q ≤ 1 + (m : ℝ) ^ max q 0 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hkm' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  by_cases hq : q ≤ 0
  · linarith [Real.rpow_le_one_of_one_le_of_nonpos hk1 hq,
      Real.rpow_nonneg (Nat.cast_nonneg m) (max q 0)]
  · push Not at hq; rw [max_eq_left hq.le]
    linarith [Real.rpow_le_rpow (Nat.cast_nonneg k) hkm' hq.le]

/-- Uniform running-maximum upper bound $w_k \le C_W (1 + m^{\max\{\alpha - 1, 0\}})$ for
$1 \le N \le k < m$. -/
theorem exists_gammaWeight_sup_bound {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {N : ℕ}
    (hN : 1 ≤ N) : ∃ C_W : ℝ, 0 < C_W ∧ ∀ m > N, ∀ k, N ≤ k → k < m →
      gammaWeight α β k ≤ C_W * (1 + (m : ℝ) ^ max (α - 1) 0) := by
  obtain ⟨_, c₂, hc₁, hc₁₂, hw⟩ := exists_gammaWeight_asymp_bounds hα hαβ
  refine ⟨c₂, hc₁.trans_le hc₁₂, fun m _ k hNk hkm ↦ ?_⟩
  exact (hw k (hN.trans hNk)).2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_one_add_rpow_max (hN.trans hNk) hkm.le (α - 1)) (hc₁.trans_le hc₁₂).le)

/-- Uniform bound on `scheduleMaxWeight 1 (reciprocalStep α β) m` for $m > 1$. -/
theorem exists_scheduleMaxWeight_reciprocalStep_bound {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ m > 1,
      scheduleMaxWeight 1 (reciprocalStep α β) m ≤ C_W * (1 + (m : ℝ) ^ max (α - 1) 0) := by
  obtain ⟨C_W, hCW, hbound⟩ := exists_gammaWeight_sup_bound hα hαβ le_rfl
  have h1 : 0 < gammaRho α β 1 := gammaRho_pos hα hαβ le_rfl
  refine ⟨C_W / gammaRho α β 1, div_pos hCW h1, fun m hm ↦
    (scheduleMaxWeight_le_iff hm).mpr fun k h1k hkm ↦ ?_⟩
  have hw := hbound m hm k h1k hkm; rw [gammaWeight_eq_mul_scheduleWeight hα hαβ h1k] at hw
  calc scheduleWeight 1 (reciprocalStep α β) k
      = (gammaRho α β 1 * scheduleWeight 1 (reciprocalStep α β) k) / gammaRho α β 1 :=
        (mul_div_cancel_left₀ _ h1.ne').symm
    _ ≤ C_W / gammaRho α β 1 * (1 + (m : ℝ) ^ max (α - 1) 0) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hw h1.le

/-- Uniform running-maximum bound $\rho_k (k + 1)^{-p} \le C_E (1 + m^{\max\{\alpha - p, 0\}})$ for
inexact-oracle error accumulation ($p > 0$, $1 \le N \le k < m$). -/
theorem exists_gammaRho_decay_sup_bound {α β p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp : 0 < p)
    {N : ℕ} (hN : 1 ≤ N) : ∃ C_E : ℝ, 0 < C_E ∧ ∀ m > N, ∀ k, N ≤ k → k < m →
      gammaRho α β k * ((k : ℝ) + 1) ^ (-p) ≤ C_E * (1 + (m : ℝ) ^ max (α - p) 0) := by
  obtain ⟨_, c₂, hc₁, hc₁₂, hrho⟩ := exists_gammaRho_asymp_bounds hα hαβ
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  refine ⟨c₂, hc₂, fun m _ k hNk hkm ↦ ?_⟩
  have hk1 : 1 ≤ k := hN.trans hNk
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hpow_le : ((k : ℝ) + 1) ^ (-p) ≤ (k : ℝ) ^ (-p) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos p)
      (Real.rpow_le_rpow hk_pos.le (by linarith) hp.le)
  calc gammaRho α β k * ((k : ℝ) + 1) ^ (-p)
      ≤ (c₂ * (k : ℝ) ^ α) * (k : ℝ) ^ (-p) :=
        mul_le_mul (hrho k hk1).2 hpow_le (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg hc₂.le (Real.rpow_nonneg hk_pos.le α))
    _ = c₂ * (k : ℝ) ^ (α - p) := by rw [mul_assoc, ← Real.rpow_add hk_pos, sub_eq_add_neg]
    _ ≤ c₂ * (1 + (m : ℝ) ^ max (α - p) 0) :=
        mul_le_mul_of_nonneg_left (rpow_le_one_add_rpow_max hk1 hkm.le (α - p)) hc₂.le

end RescalingAndGammaBounds

/-! ### Radial Quadratic Growth and Dual Variational Inequality Gap Bound -/

section QuadraticGrowthAndDualGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a convex polytope $K$ in a finite-dimensional real inner product space, monotonicity of
$\Phi$, $C^1$ regularity near $K$, and exposed-face coercivity at $x^*$ imply global radial
quadratic growth $\langle \Phi(s), s - x^* \rangle \ge \lambda \|s - x^*\|^2$ on $K$ for some
$\lambda > 0$. -/
theorem exists_radial_quadratic_growth [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ s ∈ K, lam * ‖s - xStar‖ ^ 2 ≤ ⟪Φ s, s - xStar⟫_ℝ := by
  classical
  rcases hasFaceCoercivityAt_iff.mp hcoerc with ⟨μStar, hμStar⟩
  have hμ_pos : 0 < μStar := (isFaceCoerciveAt_iff.mp hμStar).1
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK; have hK_conv : Convex ℝ K := hK.convex
  have hdiff : DifferentiableAt ℝ Φ xStar := hΦ.differentiableAt hxStar.mem
  let H : E → ℝ := fun s ↦ ⟪Φ s, s - xStar⟫_ℝ
  have hH_pos : ∀ s ∈ K, s ≠ xStar → 0 < H s := fun s hs hne ↦
    inner_pos_of_ne_of_isFaceCoerciveAt hK_conv hmono hdiff hxStar hμStar hs hne
  by_contra hno; push Not at hno
  choose s hsK hs_lt using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hs_ne : ∀ n : ℕ, s n ≠ xStar := fun n heq ↦ by have h := hs_lt n; simp [heq] at h
  obtain ⟨xLim, hxLimK, φ₁, hφ₁, hφ₁_lim⟩ := hK_comp.tendsto_subseq hsK
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hxLim_eq : xLim = xStar := by
    have hH_cont : ContinuousOn H K :=
      hΦ.continuousOn.inner (continuousOn_id.sub continuousOn_const)
    have hH_tendsto : Tendsto (fun n ↦ H (s (φ₁ n))) atTop (𝓝 (H xLim)) :=
      (hH_cont xLim hxLimK).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hφ₁_lim, Filter.Eventually.of_forall fun n ↦ hsK (φ₁ n)⟩)
    have hbound_zero :
        Tendsto (fun n : ℕ ↦ (1 / ((φ₁ n : ℝ) + 1)) * ‖s (φ₁ n) - xStar‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hinv_zero.comp hφ₁.tendsto_atTop).mul
        ((hφ₁_lim.sub tendsto_const_nhds).norm.pow 2)
    have hH_zero : H xLim = 0 := tendsto_nhds_unique hH_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_zero
        (fun n ↦ (hH_pos (s (φ₁ n)) (hsK (φ₁ n)) (hs_ne (φ₁ n))).le) (fun n ↦ (hs_lt (φ₁ n)).le))
    by_contra hne; linarith [hH_pos xLim hxLimK hne]
  rw [hxLim_eq] at hφ₁_lim
  let s₁ : ℕ → E := s ∘ φ₁; let u : ℕ → E := fun n ↦ ‖s₁ n - xStar‖⁻¹ • (s₁ n - xStar)
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    have hne : ‖s₁ n - xStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs_ne (φ₁ n)))
    simp [u, norm_smul, inv_mul_cancel₀ hne]
  obtain ⟨v, hv_sphere, φ₂, hφ₂, hφ₂_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
  have hv_norm : ‖v‖ = 1 := by simpa using hv_sphere
  let z : ℕ → E := s₁ ∘ φ₂; let w : ℕ → E := u ∘ φ₂
  have hzK : ∀ n, z n ∈ K := fun n ↦ hsK (φ₁ (φ₂ n))
  have hz_ne : ∀ n, z n ≠ xStar := fun n ↦ hs_ne (φ₁ (φ₂ n))
  have hz_lim : Tendsto z atTop (𝓝 xStar) := hφ₁_lim.comp hφ₂.tendsto_atTop
  have hw_lim : Tendsto w atTop (𝓝 v) := hφ₂_lim
  have hquot_zero : Tendsto (fun n ↦ H (z n) / ‖z n - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hinv_zero.comp (hφ₁.comp hφ₂).tendsto_atTop)
      (fun n ↦ div_nonneg (hH_pos (z n) (hzK n) (hz_ne n)).le (sq_nonneg _)) fun n ↦
        (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne n))))).mpr
          (hs_lt (φ₁ (φ₂ n))).le
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hK
  let g : S → E := fun p ↦ p.1 - xStar; let C : ProperCone ℝ E := ProperCone.fgSpan g
  have hw_mem_C : ∀ n, w n ∈ (C : Set E) := fun n ↦ by
    have hzn := hzK n; rw [← hS, Finset.convexHull_eq] at hzn
    rcases hzn with ⟨c, hc0, hc1, hcm⟩; rw [S.centerMass_eq_of_sum_1 id hc1] at hcm
    refine ProperCone.mem_fgSpan_iff.mpr ⟨fun p ↦ ‖z n - xStar‖⁻¹ * c p.1,
      fun p ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hc0 p.1 p.2), ?_⟩
    dsimp only [g]; simp_rw [mul_smul]
    rw [← Finset.smul_sum, S.sum_coe_sort (fun y ↦ c y • (y - xStar))]; simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, show (∑ i ∈ S, c i • i) = z n from hcm,
      ← Finset.sum_smul, hc1, one_smul]; rfl
  have hv_mem_C : v ∈ C := C.isClosed.mem_of_tendsto hw_lim (Filter.Eventually.of_forall hw_mem_C)
  obtain ⟨lam, hlam_nonneg, hlam_sum⟩ := ProperCone.mem_fgSpan_iff.mp hv_mem_C
  let M : ℝ := 1 + ∑ p : S, lam p
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ ↦ hlam_nonneg p)
  let t₀ : ℝ := M⁻¹; have ht₀_pos : 0 < t₀ := inv_pos.mpr hM_pos
  have hxt_mem_K : xStar + t₀ • v ∈ K := by
    let wt : Option S → ℝ := Option.elim' (1 - t₀ * ∑ p : S, lam p) (fun p ↦ t₀ * lam p)
    let pt : Option S → E := Option.elim' xStar (fun p ↦ p.1)
    have hwt0 : ∀ i ∈ (Finset.univ : Finset (Option S)), 0 ≤ wt i := by
      rintro (_ | p) _
      · dsimp only [wt, Option.elim'_none, t₀]; rw [sub_nonneg, inv_mul_le_one₀ hM_pos]
        exact le_add_of_nonneg_left zero_le_one
      · exact mul_nonneg ht₀_pos.le (hlam_nonneg p)
    have hwt1 : ∑ i ∈ (Finset.univ : Finset (Option S)), wt i = 1 := by
      simp [wt, Fintype.sum_option, Finset.mul_sum]
    have hptK : ∀ i ∈ (Finset.univ : Finset (Option S)), pt i ∈ K := by
      rintro (_ | p) _; · exact hxStar.mem
      · rw [← hS]; exact subset_convexHull ℝ _ p.2
    have hcomb_eq : ∑ i ∈ (Finset.univ : Finset (Option S)), wt i • pt i = xStar + t₀ • v := by
      simp only [wt, pt, Fintype.sum_option, Option.elim'_none, Option.elim'_some]
      rw [← hlam_sum, Finset.smul_sum]; dsimp only [g]
      simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
      rw [sub_smul, one_smul]; abel
    exact hcomb_eq ▸ hK_conv.sum_mem hwt0 hwt1 hptK
  have hinner_v_zero : ⟪Φ xStar, v⟫_ℝ = 0 := by
    have hw_upper : Tendsto (fun n ↦ (H (z n) / ‖z n - xStar‖ ^ 2) * ‖z n - xStar‖)
        atTop (𝓝 0) := by
      simpa using hquot_zero.mul (by simpa using (hz_lim.sub tendsto_const_nhds).norm)
    refine tendsto_nhds_unique (tendsto_const_nhds.inner hw_lim)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_upper (fun n ↦ ?_)
        (fun n ↦ ?_))
    · dsimp [w, u, s₁, z]; rw [inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hxStar.inner_nonneg (hzK n))
    · dsimp [w, u, s₁, z]; rw [inner_smul_right]
      have hm := hmono (z n) (hzK n) xStar hxStar.mem; rw [inner_sub_left] at hm
      have hle : ⟪Φ xStar, z n - xStar⟫_ℝ ≤ H (z n) := by dsimp [H]; linarith
      have hpos_n : 0 < ‖z n - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne n))
      calc ‖z n - xStar‖⁻¹ * ⟪Φ xStar, z n - xStar⟫_ℝ
          ≤ ‖z n - xStar‖⁻¹ * H (z n) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos_n.le)
        _ = (H (z n) / ‖z n - xStar‖ ^ 2) * ‖z n - xStar‖ := by field_simp
  have hxt_face : xStar + t₀ • v ∈ exposedSolFace K Φ xStar := by
    refine mem_exposedSolFace_iff.mpr ⟨hxt_mem_K, fun y hy ↦ ?_⟩
    have hy0 := hxStar.inner_nonneg hy; rw [inner_sub_right] at hy0
    rw [inner_add_right, inner_smul_right, hinner_v_zero, mul_zero, add_zero]; linarith
  have hv_sub : v ∈ exposedSolSubspace K Φ xStar := by
    have htv : t₀ • v ∈ exposedSolSubspace K Φ xStar :=
      (add_sub_cancel_left xStar (t₀ • v)) ▸
        sub_mem_exposedSolSubspace hxt_face (mem_exposedSolFace_self hxStar)
    simpa [smul_smul, inv_mul_cancel₀ ht₀_pos.ne'] using
      (exposedSolSubspace K Φ xStar).smul_mem t₀⁻¹ htv
  let r : E → E := fun x ↦ Φ x - Φ xStar - fderiv ℝ Φ xStar (x - xStar)
  have hr_o : Tendsto (fun n ↦ ‖r (z n)‖ / ‖z n - xStar‖) atTop (𝓝 0) :=
    ((hasFDerivAt_iff_isLittleO.mp
      hdiff.hasFDerivAt).norm_left.norm_right.tendsto_div_nhds_zero).comp hz_lim
  have hmain_tendsto : Tendsto (fun n ↦ ⟪fderiv ℝ Φ xStar (w n), w n⟫_ℝ +
      ⟪‖z n - xStar‖⁻¹ • r (z n), w n⟫_ℝ) atTop (𝓝 ⟪fderiv ℝ Φ xStar v, v⟫_ℝ) := by
    have h1 : Tendsto (fun n ↦ ⟪fderiv ℝ Φ xStar (w n), w n⟫_ℝ) atTop
        (𝓝 ⟪fderiv ℝ Φ xStar v, v⟫_ℝ) :=
      (((fderiv ℝ Φ xStar).continuous.tendsto v).comp hw_lim).inner hw_lim
    have h2 : Tendsto (fun n ↦ ⟪‖z n - xStar‖⁻¹ • r (z n), w n⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hr_o
      have hwn : ‖w n‖ = 1 := by simpa [w] using hu_sphere (φ₂ n)
      calc ‖⟪‖z n - xStar‖⁻¹ • r (z n), w n⟫_ℝ‖
          ≤ ‖‖z n - xStar‖⁻¹ • r (z n)‖ * ‖w n‖ := norm_inner_le_norm _ _
        _ = ‖r (z n)‖ / ‖z n - xStar‖ := by
            rw [hwn, mul_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              div_eq_inv_mul]
    simpa using h1.add h2
  have hle_quot : ∀ n, ⟪fderiv ℝ Φ xStar (w n), w n⟫_ℝ +
      ⟪‖z n - xStar‖⁻¹ • r (z n), w n⟫_ℝ ≤ H (z n) / ‖z n - xStar‖ ^ 2 := fun n ↦ by
    have hpos_n : 0 < ‖z n - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne n))
    have hH_eq : H (z n) = ⟪Φ xStar, z n - xStar⟫_ℝ +
        ⟪fderiv ℝ Φ xStar (z n - xStar) + r (z n), z n - xStar⟫_ℝ := by
      dsimp [H]; rw [show Φ (z n) = Φ xStar + (fderiv ℝ Φ xStar (z n - xStar) + r (z n)) by
        dsimp [r]; abel, inner_add_left]
    have hH_ge : ⟪fderiv ℝ Φ xStar (z n - xStar) + r (z n), z n - xStar⟫_ℝ ≤ H (z n) := by
      linarith [hxStar.inner_nonneg (hzK n)]
    change ⟪fderiv ℝ Φ xStar (‖z n - xStar‖⁻¹ • (z n - xStar)),
      ‖z n - xStar‖⁻¹ • (z n - xStar)⟫_ℝ + ⟪‖z n - xStar‖⁻¹ • r (z n),
      ‖z n - xStar‖⁻¹ • (z n - xStar)⟫_ℝ ≤ H (z n) / ‖z n - xStar‖ ^ 2
    rw [map_smul, ← inner_add_left, ← smul_add, inner_smul_left, inner_smul_right, conj_trivial]
    calc ‖z n - xStar‖⁻¹ * (‖z n - xStar‖⁻¹ *
          ⟪fderiv ℝ Φ xStar (z n - xStar) + r (z n), z n - xStar⟫_ℝ)
        = ⟪fderiv ℝ Φ xStar (z n - xStar) + r (z n), z n - xStar⟫_ℝ / ‖z n - xStar‖ ^ 2 := by
          field_simp
      _ ≤ H (z n) / ‖z n - xStar‖ ^ 2 := div_le_div_of_nonneg_right hH_ge (sq_nonneg _)
  have hfderiv_le_zero :=
    le_of_tendsto_of_tendsto hmain_tendsto hquot_zero (Filter.Eventually.of_forall hle_quot)
  have hfderiv_ge := (isFaceCoerciveAt_iff.mp hμStar).2 v hv_sub
  rw [hv_norm, one_pow, mul_one] at hfderiv_ge; linarith

/-- Radial quadratic growth with modulus $\lambda > 0$ and $L$-Lipschitz continuity on $K$ yield
$0 \le G(x) \le \langle \Phi(x^*), x - x^* \rangle + \frac{L^2}{4\lambda} \|x - x^*\|^2$ on $K$. -/
theorem dualGap_le_inner_add_sq {K : Set E} (hK : IsCompact K) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) {xStar : E} (hxStar : xStar ∈ K) {lam : ℝ} (hlam : 0 < lam)
    (hgrowth : ∀ s ∈ K, lam * ‖s - xStar‖ ^ 2 ≤ ⟪Φ s, s - xStar⟫_ℝ) {L : ℝ≥0}
    (hlip : LipschitzOnWith L Φ K) {x : E} (hx : x ∈ K) :
    0 ≤ dualGap K Φ x ∧
      dualGap K Φ x ≤ ⟪Φ xStar, x - xStar⟫_ℝ + (L : ℝ) ^ 2 / (4 * lam) * ‖x - xStar‖ ^ 2 := by
  refine ⟨dualGap_nonneg hK hΦ hx, (dualGap_le_iff hK ⟨x, hx⟩ hΦ).mpr fun s hs ↦ ?_⟩
  let e : E := x - xStar; let h : E := s - xStar
  have hident : ⟪Φ s, x - s⟫_ℝ = ⟪Φ xStar, e⟫_ℝ + ⟪Φ s - Φ xStar, e⟫_ℝ - ⟪Φ s, h⟫_ℝ := by
    rw [show x - s = e - h by dsimp [e, h]; abel, inner_sub_right, inner_sub_left]; ring
  have hlip_s : ‖Φ s - Φ xStar‖ ≤ (L : ℝ) * ‖h‖ := by
    simpa [dist_eq_norm, h] using hlip.dist_le_mul s hs xStar hxStar
  have hcs := (real_inner_le_norm (Φ s - Φ xStar) e).trans
    (mul_le_mul_of_nonneg_right hlip_s (norm_nonneg e))
  have hquad : (L : ℝ) * ‖h‖ * ‖e‖ - lam * ‖h‖ ^ 2 ≤ (L : ℝ) ^ 2 / (4 * lam) * ‖e‖ ^ 2 := by
    rw [← sub_nonneg, show (L : ℝ) ^ 2 / (4 * lam) * ‖e‖ ^ 2 -
      ((L : ℝ) * ‖h‖ * ‖e‖ - lam * ‖h‖ ^ 2) =
      (2 * lam * ‖h‖ - (L : ℝ) * ‖e‖) ^ 2 / (4 * lam) by field_simp; ring]
    exact div_nonneg (sq_nonneg _) (by positivity)
  rw [hident]; linarith [hgrowth s hs]

/-- Combined radial quadratic growth and dual variational inequality gap bound on a convex
polytope under exposed-face coercivity. -/
theorem exists_radial_quadratic_growth_and_dualGap_le [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) :
    ∃ lam : ℝ, 0 < lam ∧ (∀ s ∈ K, lam * ‖s - xStar‖ ^ 2 ≤ ⟪Φ s, s - xStar⟫_ℝ) ∧
      ∀ (L : ℝ≥0), LipschitzOnWith L Φ K → ∀ x ∈ K, 0 ≤ dualGap K Φ x ∧
        dualGap K Φ x ≤ ⟪Φ xStar, x - xStar⟫_ℝ + (L : ℝ) ^ 2 / (4 * lam) * ‖x - xStar‖ ^ 2 := by
  obtain ⟨lam, hlam, hgrowth⟩ := exists_radial_quadratic_growth hK hΦ hmono hxStar hcoerc
  exact ⟨lam, hlam, hgrowth, fun L hlip x hx ↦
    dualGap_le_inner_add_sq (isCompact_of_isPolytope hK) hΦ.continuousOn hxStar.mem hlam
      hgrowth hlip hx⟩

end QuadraticGrowthAndDualGap

end Papers.arxiv_2610_17127
