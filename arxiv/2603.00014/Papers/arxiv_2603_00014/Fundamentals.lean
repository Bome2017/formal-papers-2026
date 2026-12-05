module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Fedor S. Stonyakin,
   "Lipschitz-Free Mirror Descent Methods for Relatively Strongly Convex Functions with/without
   Absolute and Relative Inexactness", arXiv:2603.00014, https://arxiv.org/abs/2603.00014v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00014.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Identities and Inequalities for Mirror Descent

Formalizes Section 2 of Alkousa and Stonyakin (`arXiv:2603.00014v1`),
including the dual norm formula and finite-dimensional attainment, quadratic lower bound on
Bregman divergence, the three-points identity of Chen–Teboulle (1993), the Fenchel–Young
dual-pairing inequality, subgradient norm bounds for Lipschitz functions, and the strong-convexity
optimality gap bounds at constrained minimizers.

## Main declarations

- `Papers.arxiv_2603_00014.dualNorm_eq_sSup`,
  `Papers.arxiv_2603_00014.dualNorm_isGreatest_of_finiteDimensional`: characterization of the
  dual norm `‖y‖` as the supremum (and maximum in finite dimensions) of `y x` over `‖x‖ ≤ 1`.
- `Papers.arxiv_2603_00014.bregmanDivergence_ge_half_norm_sq`: quadratic lower bound
  `(1 / 2) * ‖y - x‖ ^ 2 ≤ bregmanDivergence ψ x y` for `1`-strongly convex `ψ`.
- `Papers.arxiv_2603_00014.three_points_identity`,
  `Papers.arxiv_2603_00014.three_points_identity_of_hasFDerivAt`: Chen–Teboulle three-points
  identity.
- `Papers.arxiv_2603_00014.fenchel_young_dual_ineq`: corrected Fenchel–Young dual-pairing bound
  `|b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2`.
- `Papers.arxiv_2603_00014.not_uncorrected_fenchel_young_ineq`: counterexample on any
  `[Nontrivial E]` real normed space showing that omitting the square on `‖b‖` in
  Eq. `\eqref{Fenchel_Young_ineq}` fails.
- `Papers.arxiv_2603_00014.isLipschitzOn_of_norm_subgradient_le`,
  `Papers.arxiv_2603_00014.norm_subgradient_le_of_lipschitz_of_mem_interior`,
  `Papers.arxiv_2603_00014.norm_subgradient_le_of_lipschitz`,
  `Papers.arxiv_2603_00014.norm_subgradient_le_of_lipschitzOn_of_subset_interior`,
  `Papers.arxiv_2603_00014.not_norm_subgradient_le_of_lipschitzOn_boundary`: equivalence
  between `M`-Lipschitz continuity and bounded subgradients `‖g x‖ ≤ M`, plus boundary
  counterexample for the unrestricted compact-convex claim.
- `Papers.arxiv_2603_00014.mul_bregmanDivergence_le_sub_of_isMinOn`,
  `Papers.arxiv_2603_00014.half_mul_norm_sq_le_sub_of_isMinOn`: Bregman divergence and quadratic
  norm lower bounds on `f y - f xStar` for any constrained minimizer `IsMinOn f Q xStar` of a
  relatively `μ`-strongly convex function.
- `Papers.arxiv_2603_00014.nonneg_fderiv_sub_of_isMinOn`,
  `Papers.arxiv_2603_00014.mul_bregmanDivergence_le_sub_of_variational_opt`,
  `Papers.arxiv_2603_00014.half_mul_norm_sq_le_sub_of_variational_opt`: first-order variational
  optimality conditions and Bregman/norm distance bounds.

## Source correspondence

- `main.tex` (`arXiv:2603.00014v1`):
  - Section 2, dual norm formula (line 83): `dualNorm_eq_sSup`,
    `dualNorm_isGreatest_of_finiteDimensional`.
  - Section 2, Eq. `\eqref{eq_breg}`: `bregmanDivergence_ge_half_norm_sq`.
  - Section 2, Lemma `\ref{three_points_lemma}`, Eq. `\eqref{eq_three_points}`:
    `three_points_identity`, `three_points_identity_of_hasFDerivAt`.
  - Section 2, Eq. `\eqref{Fenchel_Young_ineq}`: `fenchel_young_dual_ineq` (and
    `not_uncorrected_fenchel_young_ineq`).
  - Section 2, Eqs. `\eqref{lipschitz_cond}` and `\eqref{lip_2}`:
    `isLipschitzOn_of_norm_subgradient_le`, `norm_subgradient_le_of_lipschitz_of_mem_interior`,
    `norm_subgradient_le_of_lipschitz`, `norm_subgradient_le_of_lipschitzOn_of_subset_interior`,
    `not_norm_subgradient_le_of_lipschitzOn_boundary`.
  - Section 3, Remark `\ref{remark_cov_variable}` (line 291):
    `mul_bregmanDivergence_le_sub_of_isMinOn`, `half_mul_norm_sq_le_sub_of_isMinOn`.

## Formalization notes

- `main.tex:114` (`\eqref{Fenchel_Young_ineq}`): states
  `|\langle a, b \rangle| \le \|a\|^2 / (2\lambda) + \lambda \|b\|_* / 2` with `\|b\|_*` instead
  of `\|b\|_*^2`; disproved in `not_uncorrected_fenchel_young_ineq` and repaired in
  `fenchel_young_dual_ineq`.
- `main.tex:126–129` (`\eqref{lip_2}`): states that
  `\eqref{gfdsdfg8521}` (a label typo for `\eqref{lipschitz_cond}`) is equivalent to
  `\|\nabla f(x)\|_* \le M_f` for all `x ∈ Q`; this fails at boundary points of a compact
  convex set `Q` (`not_norm_subgradient_le_of_lipschitzOn_boundary`) and is repaired via
  interior/neighborhood/global hypotheses in
  `norm_subgradient_le_of_lipschitz_of_mem_interior`, `norm_subgradient_le_of_lipschitz`, and
  `norm_subgradient_le_of_lipschitzOn_of_subset_interior`.
-/

public section

namespace Papers.arxiv_2603_00014

open Filter Set Topology
open scoped InnerProductSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma apply_le_opNorm_of_norm_le_one (y : StrongDual ℝ E) {x : E} (hx : ‖x‖ ≤ 1) :
    y x ≤ ‖y‖ := by
  calc
    y x ≤ |y x| := le_abs_self _
    _ = ‖y x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖y‖ * ‖x‖ := y.le_opNorm x
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg y)
    _ = ‖y‖ := mul_one _

/-- Characterization of the dual norm on `StrongDual ℝ E` as the supremum of `y x` over the
closed unit ball `‖x‖ ≤ 1`. -/
theorem dualNorm_eq_sSup (y : StrongDual ℝ E) :
    ‖y‖ = sSup {r : ℝ | ∃ x : E, ‖x‖ ≤ 1 ∧ r = y x} := by
  set S : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ ≤ 1 ∧ r = y x}
  have hS_ne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hS_bdd : BddAbove S := ⟨‖y‖, fun _ ⟨_, hx, hr⟩ ↦ hr ▸ apply_le_opNorm_of_norm_le_one y hx⟩
  have hsSup_nonneg : 0 ≤ sSup S :=
    le_csSup_of_le hS_bdd ⟨0, by simp, by simp⟩ le_rfl
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨_, hx,
    hr⟩ ↦ hr ▸ apply_le_opNorm_of_norm_le_one y hx)
  refine ContinuousLinearMap.opNorm_le_bound y hsSup_nonneg fun z ↦ ?_
  by_cases hz : z = 0
  · simp [hz]
  · have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set u : E := ‖z‖⁻¹ • z
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hznorm),
        inv_mul_cancel₀ hznorm.ne']
    have hneg_u : ‖-u‖ ≤ 1 := by simpa using hu
    have hpos_le : y u ≤ sSup S := le_csSup hS_bdd ⟨u, hu, rfl⟩
    have hneg_le : y (-u) ≤ sSup S := le_csSup hS_bdd ⟨-u, hneg_u, rfl⟩
    rw [map_neg] at hneg_le
    have hyu : |y u| ≤ sSup S := abs_le.mpr ⟨by linarith, hpos_le⟩
    have hscale : |y z| = ‖z‖ * |y u| := by
      dsimp [u]
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hznorm),
        mul_inv_cancel_left₀ hznorm.ne']
    rw [Real.norm_eq_abs, hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hyu hznorm.le

/-- In a finite-dimensional real normed space, the dual norm `‖y‖` is attained on the closed unit
ball: `‖y‖ = max_{‖x‖ ≤ 1} y x` (`main.tex:83`). -/
theorem dualNorm_isGreatest_of_finiteDimensional [FiniteDimensional ℝ E]
    (y : StrongDual ℝ E) :
    IsGreatest {r : ℝ | ∃ x : E, ‖x‖ ≤ 1 ∧ r = y x} ‖y‖ := by
  set S : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ ≤ 1 ∧ r = y x}
  have hS_upper : ‖y‖ ∈ upperBounds S :=
    fun _ ⟨_, hx, hr⟩ ↦ hr ▸ apply_le_opNorm_of_norm_le_one y hx
  have : ProperSpace E := FiniteDimensional.proper (𝕜 := ℝ) (E := E)
  have hcomp : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcomp.exists_isMaxOn hne y.continuous.continuousOn
  have hx₀_norm : ‖x₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_mem
  have h_le : y x₀ ≤ ‖y‖ := hS_upper ⟨x₀, hx₀_norm, rfl⟩
  have h_ge : ‖y‖ ≤ y x₀ := by
    rw [dualNorm_eq_sSup y]
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_ball : x ∈ Metric.closedBall (0 : E) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact hx₀_max hx_ball
  exact ⟨⟨x₀, hx₀_norm, le_antisymm h_ge h_le⟩, hS_upper⟩

/-- Quadratic lower bound `bregmanDivergence ψ x y ≥ (1 / 2) * ‖y - x‖ ^ 2` for a `1`-strongly
convex potential `ψ` differentiable at `y`. -/
theorem bregmanDivergence_ge_half_norm_sq {Q : Set E} {ψ : E → ℝ} {x y : E}
    (hψ : StrongConvexOn Q 1 ψ) (hx : x ∈ Q) (hy : y ∈ Q)
    (hdiff : DifferentiableAt ℝ ψ y) :
    (1 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ bregmanDivergence ψ x y := by
  have h := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hx hy hdiff
  rwa [norm_sub_rev] at h

/-- **Three-points identity** (Chen–Teboulle 1993):
`(fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) = V_ψ(c, a) + V_ψ(a, b) - V_ψ(c, b)`. -/
theorem three_points_identity (ψ : E → ℝ) (a b c : E) :
    (fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) =
      bregmanDivergence ψ c a + bregmanDivergence ψ a b - bregmanDivergence ψ c b := by
  have h3 := bregmanDivergence_three_point ψ c a b
  have hsub : (fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) =
      -((fderiv ℝ ψ a - fderiv ℝ ψ b) (c - a)) := by
    simp only [sub_apply]
    ring
  linarith

/-- **Three-points identity** (`HasFDerivAt` form). -/
theorem three_points_identity_of_hasFDerivAt {ψ : E → ℝ} {ψ'a ψ'b : StrongDual ℝ E} {a b : E}
    (ha : HasFDerivAt ψ ψ'a a) (hb : HasFDerivAt ψ ψ'b b) (c : E) :
    (ψ'b - ψ'a) (c - a) =
      bregmanDivergence ψ c a + bregmanDivergence ψ a b - bregmanDivergence ψ c b := by
  rw [← ha.fderiv, ← hb.fderiv]
  exact three_points_identity ψ a b c

/-- **Fenchel–Young dual-pairing inequality**: for any `a : E`, `b : StrongDual ℝ E`, and
`0 < lam`, `|b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2`. -/
theorem fenchel_young_dual_ineq (a : E) (b : StrongDual ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    |b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 := by
  have hop : |b a| ≤ ‖b‖ * ‖a‖ := by
    rw [← Real.norm_eq_abs]
    exact b.le_opNorm a
  have hsq : 0 ≤ (‖a‖ - lam * ‖b‖) ^ 2 := sq_nonneg _
  have h2lam : 0 < 2 * lam := by positivity
  have hdiv : ‖b‖ * ‖a‖ ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 := by
    rw [div_add_div _ _ h2lam.ne' two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith
  exact hop.trans hdiv

/-- Counterexample on any nontrivial real normed space showing that omitting the square on `‖b‖`
in Eq. `\eqref{Fenchel_Young_ineq}` (`|b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ / 2`) fails. -/
theorem not_uncorrected_fenchel_young_ineq [Nontrivial E] :
    ∃ (a : E) (b : StrongDual ℝ E) (lam : ℝ),
      0 < lam ∧ ¬ (|b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ / 2) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x hxnorm.ne'
  refine ⟨(2 / ‖x‖) • x, (2 : ℝ) • f, 1, zero_lt_one, ?_⟩
  have ha_norm : ‖(2 / ‖x‖) • x‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hxnorm.ne']
  have hb_norm : ‖(2 : ℝ) • f‖ = 2 := by
    rw [norm_smul, hf_norm, Real.norm_eq_abs, abs_of_pos zero_lt_two, mul_one]
  have hba : ((2 : ℝ) • f) ((2 / ‖x‖) • x) = 4 := by
    simp only [smul_apply, map_smul, smul_eq_mul, hfx, RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hxnorm.ne']
    ring
  rw [ha_norm, hb_norm, hba]
  norm_num

/-- If `g : E → StrongDual ℝ E` selects subgradients of `f : E → ℝ` on `Q` with dual norm
bounded by `M` (`∀ x ∈ Q, ‖g x‖ ≤ M`), then `f` is `M`-Lipschitz on `Q`
(`\eqref{lip_2}` → `\eqref{lipschitz_cond}`). -/
theorem isLipschitzOn_of_norm_subgradient_le {Q : Set E} {M : ℝ} {f : E → ℝ}
    {g : E → StrongDual ℝ E} (hsub : IsSubgradientOn Q f g)
    (hbd : ∀ x ∈ Q, ‖g x‖ ≤ M) :
    IsLipschitzOn Q M f := by
  rw [isSubgradientOn_iff] at hsub
  rw [isLipschitzOn_iff]
  intro x hx y hy
  have hxy : f x - f y ≤ M * ‖x - y‖ := by
    have h1 := hsub x hx y hy
    have hneg : g x (x - y) = -g x (y - x) := by
      rw [← map_neg]
      congr 1
      abel
    have hop : g x (x - y) ≤ M * ‖x - y‖ := by
      calc
        g x (x - y) ≤ |g x (x - y)| := le_abs_self _
        _ = ‖g x (x - y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g x‖ * ‖x - y‖ := (g x).le_opNorm (x - y)
        _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg _)
    linarith
  have hyx : f y - f x ≤ M * ‖x - y‖ := by
    have h2 := hsub y hy x hx
    have hneg : g y (y - x) = -g y (x - y) := by
      rw [← map_neg]
      congr 1
      abel
    have hop : g y (y - x) ≤ M * ‖x - y‖ := by
      calc
        g y (y - x) ≤ |g y (y - x)| := le_abs_self _
        _ = ‖g y (y - x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g y‖ * ‖y - x‖ := (g y).le_opNorm (y - x)
        _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (hbd y hy) (norm_nonneg _)
        _ = M * ‖x - y‖ := by rw [norm_sub_rev]
    linarith
  exact abs_le.mpr ⟨by linarith, hxy⟩

/-- If `g x` is a subgradient of an `M`-Lipschitz function `f : E → ℝ` (`0 ≤ M`) on `Q` at an
interior point `x ∈ interior Q`, then `‖g x‖ ≤ M` (`\eqref{lipschitz_cond}` → `\eqref{lip_2}`). -/
theorem norm_subgradient_le_of_lipschitz_of_mem_interior {Q : Set E} {M : ℝ} (hM : 0 ≤ M)
    {f : E → ℝ} {g : E → StrongDual ℝ E} (hsub : IsSubgradientOn Q f g)
    (hlip : IsLipschitzOn Q M f) {x : E} (hx : x ∈ interior Q) :
    ‖g x‖ ≤ M := by
  rw [isSubgradientOn_iff] at hsub
  rw [isLipschitzOn_iff] at hlip
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hx_mem : x ∈ Q := interior_subset hx
  refine ContinuousLinearMap.opNorm_le_bound (g x) hM fun h ↦ ?_
  by_cases hh : h = 0
  · simp [hh]
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let t : ℝ := r / (2 * ‖h‖)
    have ht_pos : 0 < t := by positivity
    have hnorm_th : ‖t • h‖ = r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp [t]
      field_simp [hh_pos.ne']
    have hx_add : x + t • h ∈ Q := by
      refine hr_ball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm_th]
      linarith
    have hx_sub : x - t • h ∈ Q := by
      refine hr_ball ?_
      have hdist : dist (x - t • h) x = ‖t • h‖ := by
        rw [dist_eq_norm]
        have hvec : x - t • h - x = -(t • h) := by abel
        rw [hvec, norm_neg]
      rw [Metric.mem_ball, hdist, hnorm_th]
      linarith
    have h1 := hsub x hx_mem (x + t • h) hx_add
    have h2 := hsub x hx_mem (x - t • h) hx_sub
    have hl1 := hlip (x + t • h) hx_add x hx_mem
    have hl2 := hlip (x - t • h) hx_sub x hx_mem
    simp only [add_sub_cancel_left] at h1 hl1
    have hsub_eq : x - t • h - x = -(t • h) := by abel
    rw [hsub_eq, map_neg] at h2
    rw [hsub_eq, norm_neg] at hl2
    have habs1 : f (x + t • h) - f x ≤ M * ‖t • h‖ := (le_abs_self _).trans hl1
    have habs2 : f (x - t • h) - f x ≤ M * ‖t • h‖ := (le_abs_self _).trans hl2
    have hnorm : ‖t • h‖ = t * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hpos_bound : t * g x h ≤ t * (M * ‖h‖) := by
      calc
        t * g x h = g x (t • h) := (map_smul (g x) t h).symm
        _ ≤ f (x + t • h) - f x := by linarith
        _ ≤ M * ‖t • h‖ := habs1
        _ = t * (M * ‖h‖) := by rw [hnorm]; ring
    have hneg_bound : t * (-g x h) ≤ t * (M * ‖h‖) := by
      calc
        t * (-g x h) = -(g x (t • h)) := by
          rw [map_smul, smul_eq_mul]
          ring
        _ ≤ f (x - t • h) - f x := by linarith
        _ ≤ M * ‖t • h‖ := habs2
        _ = t * (M * ‖h‖) := by rw [hnorm]; ring
    have hle1 : g x h ≤ M * ‖h‖ := le_of_mul_le_mul_left hpos_bound ht_pos
    have hle2 : -(M * ‖h‖) ≤ g x h := by
      have hle' := le_of_mul_le_mul_left hneg_bound ht_pos
      linarith
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hle2, hle1⟩

/-- If `g x` is a global subgradient of an `M`-Lipschitz function `f : E → ℝ` (`0 ≤ M`), then
`‖g x‖ ≤ M`. -/
theorem norm_subgradient_le_of_lipschitz {M : ℝ} (hM : 0 ≤ M) {f : E → ℝ}
    {g : E → StrongDual ℝ E} (hsub : IsSubgradientOn univ f g)
    (hlip : IsLipschitzOn univ M f) (x : E) :
    ‖g x‖ ≤ M :=
  norm_subgradient_le_of_lipschitz_of_mem_interior hM hsub hlip (by simp)

/-- If `g x` is a subgradient of `f : E → ℝ` on `U` (`IsSubgradientOn U f g`), `f` is
`M`-Lipschitz on `U` (`0 ≤ M`), and `Q ⊆ interior U`, then `‖g x‖ ≤ M` for all `x ∈ Q`. -/
theorem norm_subgradient_le_of_lipschitzOn_of_subset_interior {Q U : Set E} {M : ℝ} (hM : 0 ≤ M)
    {f : E → ℝ} {g : E → StrongDual ℝ E} (hQU : Q ⊆ interior U)
    (hsub : IsSubgradientOn U f g) (hlip : IsLipschitzOn U M f) {x : E} (hx : x ∈ Q) :
    ‖g x‖ ≤ M :=
  norm_subgradient_le_of_lipschitz_of_mem_interior hM hsub hlip (hQU hx)

/-- First-order necessary optimality condition for a convex function differentiable within `Q` at a
minimizer `xStar ∈ Q`. -/
theorem nonneg_fderiv_sub_of_isMinOn {Q : Set E} {f : E → ℝ} {f' : StrongDual ℝ E}
    {xStar : E} (hQ : Convex ℝ Q) (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hf' : HasFDerivWithinAt f f' Q xStar) {y : E} (hy : y ∈ Q) :
    0 ≤ f' (y - xStar) := by
  set g : ℝ → ℝ := fun t ↦ f (xStar + t • (y - xStar))
  have hline : HasLineDerivWithinAt ℝ f (f' (y - xStar)) Q xStar (y - xStar) :=
    hf'.hasLineDerivWithinAt (y - xStar)
  have hg : HasDerivWithinAt g (f' (y - xStar)) (Ioi 0) 0 :=
    HasDerivWithinAt.mono_of_mem_nhdsWithin hline <|
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun _ ht ↦ hQ.add_smul_sub_mem hxStar hy (Ioo_subset_Icc_self ht)
  have hgs : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (f' (y - xStar))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope g 0 t := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hmem : xStar + t • (y - xStar) ∈ Q :=
      hQ.add_smul_sub_mem hxStar hy (Ioo_subset_Icc_self ht)
    have hle : f xStar ≤ f (xStar + t • (y - xStar)) := hmin hmem
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
  exact ge_of_tendsto hgs hnonneg

/-- **Non-smooth minimizer Bregman optimality gap bound**: for any relatively `μ`-strongly convex
function `f` on a convex set `Q` (`μ : ℝ` arbitrary) and any constrained minimizer `xStar ∈ Q`
of `f` over `Q` (`IsMinOn f Q xStar`) at which `ψ` is Fréchet differentiable, every `y ∈ Q`
satisfies `μ * bregmanDivergence ψ y xStar ≤ f y - f xStar`. -/
theorem mul_bregmanDivergence_le_sub_of_isMinOn {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hQ : Convex ℝ Q)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g) {xStar y : E} (hxStar : xStar ∈ Q)
    (hmin : IsMinOn f Q xStar) (hψ_diff : DifferentiableAt ℝ ψ xStar) (hy : y ∈ Q) :
    μ * bregmanDivergence ψ y xStar ≤ f y - f xStar := by
  set h : E → ℝ := fun z ↦ f z - μ * ψ z
  have hh : ConvexOn ℝ Q h := hf.convexOn_sub_mul hQ
  have hline : HasLineDerivAt ℝ ψ (fderiv ℝ ψ xStar (y - xStar)) xStar (y - xStar) :=
    hψ_diff.hasFDerivAt.hasLineDerivAt (y - xStar)
  have htend_ne :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (xStar + t • (y - xStar)) - ψ xStar))
        (𝓝[≠] 0) (𝓝 (fderiv ℝ ψ xStar (y - xStar))) := by
    simpa [smul_eq_mul] using hasLineDerivAt_iff_tendsto_slope_zero.mp hline
  have htend :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (xStar + t • (y - xStar)) - ψ xStar))
        (𝓝[>] 0) (𝓝 (fderiv ℝ ψ xStar (y - xStar))) :=
    htend_ne.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hnonneg :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ (h y - h xStar) + μ * (t⁻¹ * (ψ (xStar + t • (y - xStar)) - ψ xStar)) := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hz_mem : xStar + t • (y - xStar) ∈ Q :=
      hQ.add_smul_sub_mem hxStar hy (Ioo_subset_Icc_self ht)
    have hf_le : f xStar ≤ f (xStar + t • (y - xStar)) := hmin hz_mem
    have hconv_comb :
        h ((1 - t) • xStar + t • y) ≤ (1 - t) • h xStar + t • h y :=
      hh.2 hxStar hy (by linarith [ht.2]) ht.1.le (by ring)
    have hz_eq : (1 - t) • xStar + t • y = xStar + t • (y - xStar) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hz_eq] at hconv_comb
    simp only [h, smul_eq_mul] at hconv_comb ⊢
    have ht_ineq : 0 ≤ t * ((f y - μ * ψ y) - (f xStar - μ * ψ xStar)) +
        μ * (ψ (xStar + t • (y - xStar)) - ψ xStar) := by
      linarith
    have hmul :
        0 ≤ t⁻¹ * (t * ((f y - μ * ψ y) - (f xStar - μ * ψ xStar)) +
          μ * (ψ (xStar + t • (y - xStar)) - ψ xStar)) :=
      mul_nonneg (inv_nonneg.mpr ht.1.le) ht_ineq
    have hmul_eq : t⁻¹ * (t * ((f y - μ * ψ y) - (f xStar - μ * ψ xStar)) +
        μ * (ψ (xStar + t • (y - xStar)) - ψ xStar)) =
        (f y - μ * ψ y) - (f xStar - μ * ψ xStar) +
          μ * (t⁻¹ * (ψ (xStar + t • (y - xStar)) - ψ xStar)) := by
      field_simp [ht.1.ne']
    rwa [hmul_eq] at hmul
  have hlim : 0 ≤ (h y - h xStar) + μ * fderiv ℝ ψ xStar (y - xStar) :=
    ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul htend)) hnonneg
  dsimp [h] at hlim
  rw [bregmanDivergence_def]
  linarith

/-- Combining `mul_bregmanDivergence_le_sub_of_isMinOn` with `1`-strong convexity of `ψ` gives
`(μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar` for any constrained minimizer `xStar ∈ Q` of `f`
over `Q` (`IsMinOn f Q xStar`). -/
theorem half_mul_norm_sq_le_sub_of_isMinOn {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hQ : Convex ℝ Q)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g) (hμ : 0 ≤ μ)
    (hψ_sc : StrongConvexOn Q 1 ψ) {xStar y : E} (hψ_diff : DifferentiableAt ℝ ψ xStar)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar) (hy : y ∈ Q) :
    (μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
  have hbreg := mul_bregmanDivergence_le_sub_of_isMinOn hQ hf hxStar hmin hψ_diff hy
  have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hy hxStar hψ_diff
  have hmul : μ * ((1 : ℝ) / 2 * ‖y - xStar‖ ^ 2) ≤ μ * bregmanDivergence ψ y xStar :=
    mul_le_mul_of_nonneg_left hquad hμ
  linarith

/-- For a relatively `μ`-strongly convex function `f` on `Q`, if `xStar ∈ Q` satisfies the
first-order variational optimality condition `∀ y ∈ Q, 0 ≤ g xStar (y - xStar)`, then
`μ * bregmanDivergence ψ y xStar ≤ f y - f xStar` for all `y ∈ Q`. -/
theorem mul_bregmanDivergence_le_sub_of_variational_opt {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    {xStar y : E} (hxStar : xStar ∈ Q) (hy : y ∈ Q)
    (hopt : 0 ≤ g xStar (y - xStar)) :
    μ * bregmanDivergence ψ y xStar ≤ f y - f xStar := by
  have hrel := (isRelativelyStronglyConvexOn_iff.mp hf) xStar hxStar y hy
  linarith

/-- Combining `mul_bregmanDivergence_le_sub_of_variational_opt` with `1`-strong convexity of `ψ`
gives `(μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar`. -/
theorem half_mul_norm_sq_le_sub_of_variational_opt {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hμ : 0 ≤ μ) (hψ_sc : StrongConvexOn Q 1 ψ) {xStar y : E}
    (hψ_diff : DifferentiableAt ℝ ψ xStar) (hxStar : xStar ∈ Q) (hy : y ∈ Q)
    (hopt : 0 ≤ g xStar (y - xStar)) :
    (μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
  have hbreg := mul_bregmanDivergence_le_sub_of_variational_opt hf hxStar hy hopt
  have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hy hxStar hψ_diff
  have hmul : μ * ((1 : ℝ) / 2 * ‖y - xStar‖ ^ 2) ≤ μ * bregmanDivergence ψ y xStar :=
    mul_le_mul_of_nonneg_left hquad hμ
  linarith

end NormedSpace

section BoundaryCounterexample

/-- Counterexample on `ℝ` (`Q = Set.Icc 0 1`) showing that the unrestricted subgradient bound
`\eqref{lip_2}` (`‖g x‖ ≤ M` for all `x ∈ Q`) can fail at boundary points of a compact convex
set `Q`, even when `f` is `M`-Lipschitz on `Q`, `μ`-strongly convex relative to a `1`-strongly
convex everywhere-differentiable prox-function `ψ`, and `g` is a global subgradient selection on
`Set.univ`. This justifies the interior/global hypotheses in
`norm_subgradient_le_of_lipschitz_of_mem_interior`, `norm_subgradient_le_of_lipschitz`, and
`norm_subgradient_le_of_lipschitzOn_of_subset_interior`. -/
theorem not_norm_subgradient_le_of_lipschitzOn_boundary :
    ∃ (Q : Set ℝ) (M μ : ℝ) (ψ f : ℝ → ℝ) (g : ℝ → StrongDual ℝ ℝ) (x : ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧ 0 < M ∧ 0 < μ ∧
      StrongConvexOn Set.univ 1 ψ ∧ (∀ z : ℝ, DifferentiableAt ℝ ψ z) ∧
      IsRelativelyStronglyConvexOn Set.univ μ ψ f g ∧
      IsSubgradientOn Set.univ f g ∧
      IsLipschitzOn Q M f ∧ x ∈ Q ∧ ¬ (‖g x‖ ≤ M) := by
  let Q : Set ℝ := Set.Icc 0 1
  let ψ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + 10 * max 0 (z - 1)
  let g : ℝ → StrongDual ℝ ℝ :=
    fun z ↦ (z + if z < 1 then (0 : ℝ) else 10) • ContinuousLinearMap.id ℝ ℝ
  have hψ_sc : StrongConvexOn Set.univ 1 ψ :=
    Optimization.strongConvexOn_half_norm_sq convex_univ
  have hψ_diff : ∀ z : ℝ, DifferentiableAt ℝ ψ z :=
    fun z ↦ (hasFDerivAt_half_norm_sq z).differentiableAt
  have hf_rel : IsRelativelyStronglyConvexOn Set.univ 1 ψ f g := by
    rw [isRelativelyStronglyConvexOn_iff]
    intro u _ v _
    rw [bregmanDivergence_half_norm_sq v u]
    simp only [f, g, smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    have hquad : (1 / 2 : ℝ) * u ^ 2 + u * (v - u) + 1 * ((1 / 2 : ℝ) * (v - u) ^ 2) =
        (1 / 2 : ℝ) * v ^ 2 := by ring
    have hhinge : 10 * max 0 (u - 1) + (if u < 1 then (0 : ℝ) else 10) * (v - u) ≤
        10 * max 0 (v - 1) := by
      split_ifs with hu
      · have hmax0 : max (0 : ℝ) (u - 1) = 0 := max_eq_left (by linarith)
        have hnonneg : 0 ≤ 10 * max (0 : ℝ) (v - 1) := by
          exact mul_nonneg (by norm_num) (le_max_left _ _)
        linarith
      · have hle : (1 : ℝ) ≤ u := not_lt.mp hu
        have hmax_u : max (0 : ℝ) (u - 1) = u - 1 := max_eq_right (by linarith)
        have hmax_v : v - 1 ≤ max (0 : ℝ) (v - 1) := le_max_right _ _
        linarith
    linarith
  have hf_sub : IsSubgradientOn Set.univ f g :=
    hf_rel.isSubgradientOn zero_le_one hψ_sc (fun z _ ↦ hψ_diff z)
  have hf_lip : IsLipschitzOn Q 1 f := by
    rw [isLipschitzOn_iff]
    intro u hu v hv
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hv0 : 0 ≤ v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hmu : max (0 : ℝ) (u - 1) = 0 := max_eq_left (by linarith)
    have hmv : max (0 : ℝ) (v - 1) = 0 := max_eq_left (by linarith)
    simp only [f, hmu, hmv, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have hdiff : (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * v ^ 2 = ((u + v) / 2) * (u - v) := by ring
    have havg_nn : 0 ≤ (u + v) / 2 := by linarith
    have havg_le : (u + v) / 2 ≤ 1 := by linarith
    rw [hdiff, abs_mul, abs_of_nonneg havg_nn, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) havg_le
  have hgnorm : ¬ (‖g 1‖ ≤ 1) := by
    have heq : g 1 = (11 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      simp only [g, lt_self_iff_false, ↓reduceIte]
      norm_num
    rw [heq, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id]
    norm_num
  exact ⟨Q, 1, 1, ψ, f, g, 1, isCompact_Icc, convex_Icc 0 1, ⟨0, left_mem_Icc.mpr zero_le_one⟩,
    zero_lt_one, zero_lt_one, hψ_sc, hψ_diff, hf_rel, hf_sub, hf_lip,
    right_mem_Icc.mpr zero_le_one, hgnorm⟩

end BoundaryCounterexample

end Papers.arxiv_2603_00014
