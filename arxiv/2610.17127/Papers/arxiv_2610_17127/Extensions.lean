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
public import Papers.arxiv_2610_17127.Attraction
public import Papers.arxiv_2610_17127.PerceptronCycling
public import Papers.arxiv_2610_17127.UniquenessAndRescaling
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Inexact Vertex Oracles, Gap Rates, and Bounded Delays

This module establishes uniform last-iterate convergence rates and variational inequality gap rates
for inexact vertex-returning Frank--Wolfe trajectories with polynomially decaying oracle errors, as
well as the reduction from bounded-delay and score-evaluation errors (`arXiv:2610.17127`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.inexact_vertex_last_iterate_rate`: uniform last-iterate distance rate
  $O(T^{-\min\{\alpha, 1, p\}})$ for additive tolerances $\delta_k \le D (k + 1)^{-p}$.
- `Papers.arxiv_2610_17127.inexact_vertex_rate_preserves_exponent`: preservation of the
  exact-oracle distance exponent $\min\{\alpha, 1\}$ when $p \ge \min\{\alpha, 1\}$.
- `Papers.arxiv_2610_17127.inexact_vertex_gap_and_sq_dist_rates`: uniform rates for the
  Frank--Wolfe gap $V(x_k)$, dual (Minty) gap $G(x_k)$, and squared distance under inexact oracles.
- `Papers.arxiv_2610_17127.isInexactVertexFWTrajectory_of_isDelayedVertexFWTrajectory`:
  reduction of bounded score delays and evaluation errors to the additive inexact-oracle model.
- `Papers.arxiv_2610_17127.delayed_vertex_last_iterate_rate`: uniform $O(T^{-\min\{\alpha, 1\}})$
  last-iterate distance rate under bounded delays and $O(k^{-1})$ score-evaluation errors.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `sec:inexact-extensions` (`thm:inexact`, L1455–1486; `cor:delays`,
  L1494–1509), `app:inexact-proof` (L1758–1827), `app:inexact-gaps` (L1829–1839), and
  `app:delays-proof` (L1841–1865).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Helper Lemmas for Taylor Remainders, Face Geometry, and Schedule Rescaling -/

section InexactHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma prefix_rpow_neg_bound {M : ℝ} (hM : 0 ≤ M) {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {r : ℝ} (hr : 0 ≤ r) : M ≤ (M * (N : ℝ) ^ r) * (k : ℝ) ^ (-r) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : 1 ≤ (N : ℝ) ^ r * (k : ℝ) ^ (-r) := by
    calc (1 : ℝ) = (k : ℝ) ^ (r + -r) := by rw [add_neg_cancel, Real.rpow_zero]
      _ = (k : ℝ) ^ r * (k : ℝ) ^ (-r) := Real.rpow_add hk_pos r (-r)
      _ ≤ (N : ℝ) ^ r * (k : ℝ) ^ (-r) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hkN) hr)
            (Real.rpow_nonneg hk_pos.le _)
  calc M = M * 1 := (mul_one M).symm
    _ ≤ M * ((N : ℝ) ^ r * (k : ℝ) ^ (-r)) := mul_le_mul_of_nonneg_left hpow hM
    _ = (M * (N : ℝ) ^ r) * (k : ℝ) ^ (-r) := by ring

private lemma exists_taylor_remainder_ball_le {K : Set E} {Φ : E → E}
    (hΦ : IsContDiffNear K Φ) {xStar : E} (hxStar : xStar ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : E, ‖x - xStar‖ < δ →
      ‖Φ x - Φ xStar - fderiv ℝ Φ xStar (x - xStar)‖ ≤ ε * ‖x - xStar‖ := by
  have ho := hasFDerivAt_iff_isLittleO.mp (hΦ.differentiableAt hxStar).hasFDerivAt
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ho hε)
  exact ⟨δ, hδ, fun x hx ↦ hball x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)⟩

private lemma one_add_rpow_max_le_rpow {m : ℕ} (hm : 1 ≤ m) {α q r : ℝ} (hrα : r ≤ α)
    (hrq : r ≤ q) : 1 + (m : ℝ) ^ max (α - q) 0 ≤ 2 * (m : ℝ) ^ (α - r) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (α - r) := Real.one_le_rpow hm1 (sub_nonneg.mpr hrα)
  have h2 : (m : ℝ) ^ max (α - q) 0 ≤ (m : ℝ) ^ (α - r) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (max_le (sub_le_sub_left hrq α) (sub_nonneg.mpr hrα))
  linarith

private lemma exposedSolFace_extremePoints_nonempty {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) :
    ((exposedSolFace K Φ xStar).extremePoints ℝ).Nonempty := by
  have hF_poly : Convex.IsPolytope (exposedSolFace K Φ xStar) := by
    rw [exposedSolFace_def]; exact hK.of_isFace (isFace_lmoSet K (Φ xStar))
  have hF_ne : (exposedSolFace K Φ xStar).Nonempty := ⟨xStar, mem_exposedSolFace_self hxStar⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hEq := hF_poly.convexHull_extremePoints
  rw [hemp, convexHull_empty] at hEq
  exact hF_ne.ne_empty hEq

private lemma zero_mem_convexHull_exposedSolFace_sub {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) :
    (0 : E) ∈ convexHull ℝ ((fun s ↦ s - xStar) '' (exposedSolFace K Φ xStar).extremePoints ℝ) := by
  have hF_poly : Convex.IsPolytope (exposedSolFace K Φ xStar) := by
    rw [exposedSolFace_def]; exact hK.of_isFace (isFace_lmoSet K (Φ xStar))
  let f : E →ᵃ[ℝ] E :=
    { toFun := fun s ↦ s - xStar
      linear := LinearMap.id
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; abel }
  have h_eq : f '' (exposedSolFace K Φ xStar).extremePoints ℝ =
      (fun s ↦ s - xStar) '' (exposedSolFace K Φ xStar).extremePoints ℝ := rfl
  rw [← h_eq, ← f.image_convexHull, ← hF_poly.convexHull_extremePoints]
  exact ⟨xStar, mem_exposedSolFace_self hxStar, sub_self xStar⟩

private lemma mem_polytope_inexact_vertex_trajectory {K : Set E} (hK : Convex.IsPolytope K)
    {Φ : E → E} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {δ : ℕ → ℝ} {x s : ℕ → E}
    (hxs : IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s) (k : ℕ) : x k ∈ K := by
  rw [isInexactVertexFWTrajectory_iff] at hxs
  exact mem_of_convex_step hK.convex
    (fun j ↦ ⟨(reciprocalStep_pos hα hαβ j).le, reciprocalStep_le_one hα hαβ j⟩)
    hxs.1 (fun j ↦ approxLmoSet_subset K (δ j) (Φ (x j)) (hxs.2.1 j).2) hxs.2.2 k

private def exposedSolShiftSet (K : Set E) (Φ : E → E) (xStar : E) :
    Set (exposedSolSubspace K Φ xStar) :=
  {u | ∃ s ∈ (exposedSolFace K Φ xStar).extremePoints ℝ, (u : E) = s - xStar}

private lemma inexact_vertex_singleton_face_rate [FiniteDimensional ℝ E]
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hp : 0 < p)
    (hsingleton : ∀ s ∈ (exposedSolFace K Φ xStar).extremePoints ℝ, s = xStar)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁)
    (hident : ∀ (δ : ℕ → ℝ) (x s : ℕ → E),
      (∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
      IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s →
      ∀ k ≥ N₁, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (δ : ℕ → ℝ) (x s : ℕ → E),
        (∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
        IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s →
        ∀ T : ℕ, 1 ≤ T → ‖x T - xStar‖ ≤ C * (T : ℝ) ^ (-min α (min 1 p)) := by
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK
  obtain ⟨c₁, _, hc₁_pos, _, hrho⟩ := exists_gammaRho_asymp_bounds hα hαβ
  let r : ℝ := min α (min 1 p)
  have hr_nn : 0 ≤ r := le_min hα.le (le_min zero_le_one hp.le)
  let C_tail : ℝ := gammaRho α β N₁ * Metric.diam K / c₁
  let C_pref : ℝ := Metric.diam K * (N₁ : ℝ) ^ r
  refine ⟨max C_tail C_pref, le_max_of_le_right (mul_nonneg Metric.diam_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg N₁) r)), fun δ x s hδ hxs T hT ↦ ?_⟩
  have hxK : ∀ k, x k ∈ K := mem_polytope_inexact_vertex_trajectory hK hα hαβ hxs
  rcases le_or_gt T N₁ with hTN | hNT
  · have hdiam : ‖x T - xStar‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded (hxK T) hxStar.mem
    exact (hdiam.trans (prefix_rpow_neg_bound Metric.diam_nonneg hT hTN hr_nn)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_tail C_pref)
        (Real.rpow_nonneg (Nat.cast_nonneg T) _))
  · have hxs' := isInexactVertexFWTrajectory_iff.mp hxs
    have hconst : ∀ k ≥ N₁,
        gammaRho α β k • (x k - xStar) = gammaRho α β N₁ • (x N₁ - xStar) := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hsk : s k = xStar := hsingleton (s k) (hident δ x s hδ hxs k hk)
        rw [gammaRho_smul_sub_succ hα hαβ (hN₁.trans hk) xStar (hxs'.2.2 k), hsk, sub_self,
          smul_zero, add_zero, ih]
    have hT_ge1 : 1 ≤ T := hN₁.trans hNT.le
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
    have hrhoT_pos : 0 < gammaRho α β T := gammaRho_pos hα hαβ hT_ge1
    have hrhoN_pos : 0 < gammaRho α β N₁ := gammaRho_pos hα hαβ hN₁
    have hnorm_eq := congrArg norm (hconst T hNT.le)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hrhoT_pos.le,
      Real.norm_of_nonneg hrhoN_pos.le] at hnorm_eq
    have hdiamN : ‖x N₁ - xStar‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded (hxK N₁) hxStar.mem
    have hbound1 : gammaRho α β T * ‖x T - xStar‖ ≤ gammaRho α β N₁ * Metric.diam K := by
      rw [hnorm_eq]; exact mul_le_mul_of_nonneg_left hdiamN hrhoN_pos.le
    have hpow_le : (T : ℝ) ^ (-α) ≤ (T : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT_ge1) (neg_le_neg (min_le_left _ _))
    calc ‖x T - xStar‖
        ≤ gammaRho α β N₁ * Metric.diam K / gammaRho α β T := (le_div_iff₀' hrhoT_pos).mpr hbound1
      _ ≤ gammaRho α β N₁ * Metric.diam K / (c₁ * (T : ℝ) ^ α) :=
          div_le_div_of_nonneg_left (mul_nonneg hrhoN_pos.le Metric.diam_nonneg)
            (mul_pos hc₁_pos (Real.rpow_pos_of_pos hT_pos α)) (hrho T hT_ge1).1
      _ = C_tail * (T : ℝ) ^ (-α) := by
          dsimp [C_tail]; rw [div_mul_eq_div_div, div_eq_mul_inv, Real.rpow_neg hT_pos.le]
      _ ≤ C_tail * (T : ℝ) ^ (-r) :=
          mul_le_mul_of_nonneg_left hpow_le (by dsimp [C_tail]; positivity)
      _ ≤ max C_tail C_pref * (T : ℝ) ^ (-r) :=
          mul_le_mul_of_nonneg_right (le_max_left C_tail C_pref) (Real.rpow_nonneg hT_pos.le _)

private lemma inexact_vertex_shifted_system [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    {μStar RStar ε δ_T C_E : ℝ} (hμ : 0 < μStar) (hR : 0 < RStar) (hε : 0 < ε)
    {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hD : 0 ≤ D) {N m : ℕ} (hN : 1 ≤ N) (hm : N < m)
    (hcoerc_sub : ∀ h ∈ exposedSolSubspace K Φ xStar, μStar * ‖h‖ ^ 2 ≤ ⟪fderiv ℝ Φ xStar h, h⟫_ℝ)
    (hUR : ∀ u ∈ exposedSolShiftSet K Φ xStar, ‖u‖ ≤ RStar)
    (hTaylor : ∀ x : E, ‖x - xStar‖ < δ_T →
      ‖Φ x - Φ xStar - fderiv ℝ Φ xStar (x - xStar)‖ ≤ ε * ‖x - xStar‖)
    (hE_sup : ∀ k, N ≤ k → k < m →
      gammaRho α β k * ((k : ℝ) + 1) ^ (-p) ≤ C_E * (1 + (m : ℝ) ^ max (α - p) 0))
    {δ : ℕ → ℝ} {x s : ℕ → E}
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p))
    (hxs : IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s)
    (hident : ∀ k ≥ N, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ)
    (hclose : ∀ k ≥ N, ‖x k - xStar‖ < δ_T) :
    let TStar := exposedSolSubspace K Φ xStar
    let Q_N : ℝ := gammaRho α β N * Metric.diam K * (1 + ‖fderiv ℝ Φ xStar‖ / μStar)
    let E_m : ℝ := D * C_E * (1 + (m : ℝ) ^ max (α - p) 0)
    ∃ (yTilde uT : ℕ → TStar),
      ‖yTilde N‖ ≤ Q_N ∧ ‖gammaRho α β m • (x m - xStar)‖ ≤ ‖yTilde m‖ + Q_N ∧
      (∀ k, N ≤ k → k < m → yTilde (k + 1) = yTilde k + gammaWeight α β k • uT k) ∧
      (∀ k, N ≤ k → k < m → uT k ∈ exposedSolShiftSet K Φ xStar) ∧
      (∀ k, N ≤ k → k < m → ∀ v ∈ exposedSolShiftSet K Φ xStar,
        ⟪tangentialOp TStar (fderiv ℝ Φ xStar) (yTilde k), uT k⟫_ℝ ≤
          ⟪tangentialOp TStar (fderiv ℝ Φ xStar) (yTilde k), v⟫_ℝ +
            (2 * RStar * ε * Q_N + E_m + (2 * RStar * ε) * ‖yTilde k‖)) := by
  intro TStar Q_N E_m
  let L : E →L[ℝ] E := fderiv ℝ Φ xStar
  let AStar : TStar →L[ℝ] TStar := tangentialOp TStar L
  let PStar : E →L[ℝ] TStar := TStar.orthogonalProjectionOnto
  let AEquiv := tangentialEquiv TStar L hμ hcoerc_sub
  let ρ := gammaRho α β; let w := gammaWeight α β
  let z : ℕ → E := fun k ↦ ρ k • (x k - xStar)
  let y : ℕ → TStar := fun k ↦ PStar (z k)
  let q : E := (TStarᗮ.orthogonalProjectionOnto (z N) : E)
  let d : TStar := AEquiv.symm (PStar (L q))
  let yTilde : ℕ → TStar := fun k ↦ y k + d
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK
  have hxK : ∀ k, x k ∈ K := mem_polytope_inexact_vertex_trajectory hK hα hαβ hxs
  have hxs' := isInexactVertexFWTrajectory_iff.mp hxs
  have hu_mem : ∀ k ≥ N, s k - xStar ∈ TStar := fun k hk ↦
    sub_mem_exposedSolSubspace (extremePoints_subset (hident k hk)) (mem_exposedSolFace_self hxStar)
  let uT : ℕ → TStar := fun k ↦ if hk : N ≤ k then ⟨s k - xStar, hu_mem k hk⟩ else 0
  have huT_coe : ∀ k, N ≤ k → (uT k : E) = s k - xStar := fun k hk ↦ by simp [uT, hk]
  have huT_in : ∀ k, N ≤ k → uT k ∈ exposedSolShiftSet K Φ xStar := fun k hk ↦
    ⟨s k, hident k hk, huT_coe k hk⟩
  have hzq_step : ∀ k ≥ N,
      z (k + 1) = z k + w k • (uT k : E) ∧ y (k + 1) = y k + w k • uT k := fun k hk ↦ by
    have hzk : z (k + 1) = z k + w k • (uT k : E) := by
      simpa [z, ρ, w, huT_coe k hk] using
        gammaRho_smul_sub_succ hα hαβ (hN.trans hk) xStar (hxs'.2.2 k)
    have hPu : PStar (uT k : E) = uT k :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (uT k)
    exact ⟨hzk, by dsimp [y]; rw [hzk]; simp only [map_add, map_smul, hPu]⟩
  have hzq : ∀ k ≥ N, z k = (y k : E) + q := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      simpa only [Submodule.starProjection_apply] using
        (Submodule.starProjection_add_starProjection_orthogonal (K := TStar) (z N)).symm
    | succ k hk ih =>
      obtain ⟨hzk, hyk⟩ := hzq_step k hk
      rw [hyk]; simp only [Submodule.coe_add, Submodule.coe_smul]; rw [hzk, ih]; abel
  have hrhoN_pos : 0 < ρ N := gammaRho_pos hα hαβ hN
  have hzN_norm : ‖z N‖ ≤ ρ N * Metric.diam K := by
    have hdiamN : ‖x N - xStar‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded (hxK N) hxStar.mem
    rw [show z N = ρ N • (x N - xStar) from rfl, norm_smul, Real.norm_of_nonneg hrhoN_pos.le]
    exact mul_le_mul_of_nonneg_left hdiamN hrhoN_pos.le
  have hyN_norm : ‖y N‖ ≤ ρ N * Metric.diam K :=
    (PStar.le_opNorm (z N)).trans ((mul_le_mul_of_nonneg_right
      (Submodule.orthogonalProjectionOnto_norm_le TStar) (norm_nonneg _)).trans
      (by simpa using hzN_norm))
  have hq_norm : ‖q‖ ≤ ρ N * Metric.diam K :=
    (TStarᗮ.orthogonalProjectionOnto.le_opNorm (z N)).trans ((mul_le_mul_of_nonneg_right
      (Submodule.orthogonalProjectionOnto_norm_le TStarᗮ) (norm_nonneg _)).trans
      (by simpa using hzN_norm))
  have hd_norm : ‖d‖ ≤ (‖L‖ / μStar) * (ρ N * Metric.diam K) := by
    have hP : ‖PStar (L q)‖ ≤ ‖L q‖ :=
      (PStar.le_opNorm (L q)).trans ((mul_le_mul_of_nonneg_right
        (Submodule.orthogonalProjectionOnto_norm_le TStar) (norm_nonneg _)).trans (by simp))
    have hLq : ‖L q‖ ≤ ‖L‖ * (ρ N * Metric.diam K) :=
      (L.le_opNorm q).trans (mul_le_mul_of_nonneg_left hq_norm (norm_nonneg L))
    calc ‖d‖ ≤ μStar⁻¹ * ‖PStar (L q)‖ := norm_tangentialEquiv_symm_le TStar L hμ hcoerc_sub _
      _ ≤ μStar⁻¹ * (‖L‖ * (ρ N * Metric.diam K)) :=
          mul_le_mul_of_nonneg_left (hP.trans hLq) (inv_nonneg.mpr hμ.le)
      _ = (‖L‖ / μStar) * (ρ N * Metric.diam K) := by rw [div_eq_mul_inv]; ring
  have hz_le_yTilde : ∀ k ≥ N, ‖z k‖ ≤ ‖yTilde k‖ + Q_N := fun k hk ↦ by
    have hzq_eq : z k = ((yTilde k : E) - (d : E)) + q := by
      rw [hzq k hk, show (yTilde k : E) = (y k : E) + (d : E) from rfl]; abel
    have hsub : ‖(yTilde k : E) - (d : E)‖ ≤ ‖yTilde k‖ + ‖d‖ := norm_sub_le _ _
    have hdq : ‖d‖ + ‖q‖ ≤ Q_N := (add_le_add hd_norm hq_norm).trans_eq (by dsimp [Q_N, ρ]; ring)
    have htr := norm_add_le ((yTilde k : E) - (d : E)) q
    rw [← hzq_eq] at htr; linarith
  refine ⟨yTilde, uT, (norm_add_le (y N) d).trans ((add_le_add hyN_norm hd_norm).trans_eq
      (by dsimp [Q_N, ρ]; ring)), hz_le_yTilde m hm.le,
    fun k hk _ ↦ by dsimp [yTilde]; rw [(hzq_step k hk).2]; abel,
    fun k hk _ ↦ huT_in k hk, fun k hkN hkm v hvU ↦ ?_⟩
  rcases hvU with ⟨vs, hvs_ext, hvs_eq⟩
  have hvsK : vs ∈ K := by
    have hvsF : vs ∈ exposedSolFace K Φ xStar := extremePoints_subset hvs_ext
    rw [exposedSolFace_def] at hvsF; exact (isFace_lmoSet K (Φ xStar)).subset hvsF
  have hrhok_pos : 0 < ρ k := gammaRho_pos hα hαβ (hN.trans hkN)
  let rk : E := ρ k • (Φ (x k) - Φ xStar - L (x k - xStar))
  have hrk_norm : ‖PStar rk‖ ≤ ε * ‖z k‖ := by
    have hP : ‖PStar rk‖ ≤ ‖rk‖ := (PStar.le_opNorm rk).trans ((mul_le_mul_of_nonneg_right
      (Submodule.orthogonalProjectionOnto_norm_le TStar) (norm_nonneg _)).trans (by simp))
    have hrk_le : ‖rk‖ ≤ ε * ‖z k‖ := by
      have htay := hTaylor (x k) (hclose k hkN)
      rw [show rk = ρ k • (Φ (x k) - Φ xStar - L (x k - xStar)) from rfl, norm_smul,
        Real.norm_of_nonneg hrhok_pos.le, show ‖z k‖ = ρ k * ‖x k - xStar‖ by
          rw [show z k = ρ k • (x k - xStar) from rfl, norm_smul, Real.norm_of_nonneg hrhok_pos.le]]
      exact (mul_le_mul_of_nonneg_left htay hrhok_pos.le).trans_eq (by ring)
    exact hP.trans hrk_le
  have hscore_id : ∀ wT : TStar,
      ⟪AStar (yTilde k) + PStar rk, wT⟫_ℝ = ρ k * ⟪Φ (x k), (wT : E)⟫_ℝ := fun wT ↦ by
    have hshift := inner_tangentialOp_shift_eq TStar L hμ hcoerc_sub (y k) q (hzq k hkN) wT
    have hPrk : ⟪PStar rk, wT⟫_ℝ = ⟪rk, (wT : E)⟫_ℝ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right wT rk
    have hΦ0 : ⟪Φ xStar, (wT : E)⟫_ℝ = 0 := inner_eq_zero_of_mem_exposedSolSubspace hxStar wT.2
    rw [inner_add_left, hshift, hPrk, show rk = ρ k • (Φ (x k) - Φ xStar - L (x k - xStar)) from
      rfl, show L (z k) = ρ k • L (x k - xStar) from by simp [z, map_smul], ← inner_add_left,
      show ρ k • L (x k - xStar) + ρ k • (Φ (x k) - Φ xStar - L (x k - xStar)) =
        ρ k • (Φ (x k) - Φ xStar) by rw [← smul_add]; congr 1; abel,
      inner_smul_left, RCLike.conj_to_real, inner_sub_left, hΦ0, sub_zero]
  have hor_orig := (mem_approxLmoSet_iff.mp (hxs'.2.1 k).2).2 vs hvsK
  have hor_sub : ⟪Φ (x k), (uT k : E)⟫_ℝ ≤ ⟪Φ (x k), (v : E)⟫_ℝ + δ k := by
    rw [huT_coe k hkN, hvs_eq, inner_sub_right, inner_sub_right]; linarith
  have hor_shifted : ⟪AStar (yTilde k) + PStar rk, uT k⟫_ℝ ≤
      ⟪AStar (yTilde k) + PStar rk, v⟫_ℝ + ρ k * δ k := by
    rw [hscore_id (uT k), hscore_id v]; nlinarith [hrhok_pos]
  have hpert :=
    linearized_oracle_perturbation_le hUR (huT_in k hkN) ⟨vs, hvs_ext, hvs_eq⟩ hor_shifted
  have htol1 : 2 * RStar * ‖PStar rk‖ ≤ 2 * RStar * ε * Q_N + 2 * RStar * ε * ‖yTilde k‖ := by
    calc 2 * RStar * ‖PStar rk‖ ≤ 2 * RStar * (ε * ‖z k‖) :=
          mul_le_mul_of_nonneg_left hrk_norm (by positivity)
      _ ≤ 2 * RStar * (ε * (‖yTilde k‖ + Q_N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz_le_yTilde k hkN) hε.le)
            (by positivity)
      _ = 2 * RStar * ε * Q_N + 2 * RStar * ε * ‖yTilde k‖ := by ring
  have htol2 : ρ k * δ k ≤ E_m := by
    calc ρ k * δ k ≤ ρ k * (D * ((k : ℝ) + 1) ^ (-p)) :=
          mul_le_mul_of_nonneg_left (hδ k).2 hrhok_pos.le
      _ = D * (ρ k * ((k : ℝ) + 1) ^ (-p)) := by ring
      _ ≤ D * (C_E * (1 + (m : ℝ) ^ max (α - p) 0)) :=
          mul_le_mul_of_nonneg_left (hE_sup k hkN hkm) hD
      _ = E_m := by dsimp [E_m]; ring
  linarith

private lemma inexact_vertex_nontrivial_tail_bound [FiniteDimensional ℝ E]
    {K : Set E} {Φ : E → E} {xStar : E}
    {μStar C_w RStar ε C_W C_E c₁ : ℝ} (hμ : 0 < μStar) (hR : 0 < RStar) (hε : 0 < ε)
    (hCη : C_w * (2 * RStar * ε) < 1) (hCw1 : 1 ≤ C_w) (hc₁ : 0 < c₁) (hCW : 0 ≤ C_W)
    (hCE : 0 ≤ C_E) {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hD : 0 ≤ D)
    {N m : ℕ} (hN : 1 ≤ N) (hm : N < m)
    (hCw : ∀ (m : ℕ) (W B : ℝ) (z : ℕ → exposedSolSubspace K Φ xStar) (w : ℕ → ℝ)
      (u : ℕ → exposedSolSubspace K Φ xStar),
      0 ≤ W → 0 ≤ B → (∀ k < m, z (k + 1) = z k + w k • u k) →
      (∀ k < m, u k ∈ exposedSolShiftSet K Φ xStar) → (∀ k < m, 0 ≤ w k ∧ w k ≤ W) →
      (∀ k < m, ∀ v ∈ exposedSolShiftSet K Φ xStar,
        ⟪tangentialOp (exposedSolSubspace K Φ xStar) (fderiv ℝ Φ xStar) (z k), u k⟫_ℝ ≤
          ⟪tangentialOp (exposedSolSubspace K Φ xStar) (fderiv ℝ Φ xStar) (z k), v⟫_ℝ + B) →
      ∀ k ≤ m, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B))
    (hW_sup : ∀ k, N ≤ k → k < m → gammaWeight α β k ≤ C_W * (1 + (m : ℝ) ^ max (α - 1) 0))
    (hrho_lo : c₁ * (m : ℝ) ^ α ≤ gammaRho α β m) {x : ℕ → E}
    (yTilde uT : ℕ → exposedSolSubspace K Φ xStar)
    (hyN_le : ‖yTilde N‖ ≤ gammaRho α β N * Metric.diam K * (1 + ‖fderiv ℝ Φ xStar‖ / μStar))
    (hzm_le_y : ‖gammaRho α β m • (x m - xStar)‖ ≤
      ‖yTilde m‖ + gammaRho α β N * Metric.diam K * (1 + ‖fderiv ℝ Φ xStar‖ / μStar))
    (hy_step : ∀ k, N ≤ k → k < m → yTilde (k + 1) = yTilde k + gammaWeight α β k • uT k)
    (hu_in : ∀ k, N ≤ k → k < m → uT k ∈ exposedSolShiftSet K Φ xStar)
    (horacle : ∀ k, N ≤ k → k < m → ∀ v ∈ exposedSolShiftSet K Φ xStar,
      ⟪tangentialOp (exposedSolSubspace K Φ xStar) (fderiv ℝ Φ xStar) (yTilde k), uT k⟫_ℝ ≤
        ⟪tangentialOp (exposedSolSubspace K Φ xStar) (fderiv ℝ Φ xStar) (yTilde k), v⟫_ℝ +
          (2 * RStar * ε * (gammaRho α β N * Metric.diam K * (1 + ‖fderiv ℝ Φ xStar‖ / μStar)) +
            D * C_E * (1 + (m : ℝ) ^ max (α - p) 0) + (2 * RStar * ε) * ‖yTilde k‖)) :
    let Q_N : ℝ := gammaRho α β N * Metric.diam K * (1 + ‖fderiv ℝ Φ xStar‖ / μStar)
    ‖x m - xStar‖ ≤
      ((C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * (2 * RStar * ε)) +
        Q_N) / c₁) * (m : ℝ) ^ (-min α (min 1 p)) := by
  intro Q_N
  let E_m : ℝ := D * C_E * (1 + (m : ℝ) ^ max (α - p) 0)
  let η : ℝ := 2 * RStar * ε; let b : ℝ := 2 * RStar * ε * Q_N + E_m
  have hQN_nn : 0 ≤ Q_N := mul_nonneg (mul_nonneg (gammaRho_pos hα hαβ hN).le Metric.diam_nonneg)
    (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hμ.le))
  have hE_m_nn : 0 ≤ E_m := mul_nonneg (mul_nonneg hD hCE) (by positivity)
  have habs := norm_le_of_state_dependent_tolerance hCw hm (add_nonneg (by positivity) hE_m_nn)
    (by positivity : 0 ≤ η) hCη hy_step hu_in
    (fun k hkN _ ↦ (gammaWeight_pos hα hαβ (hN.trans hkN)).le) horacle m hm.le le_rfl
  let r : ℝ := min α (min 1 p)
  have hm1 : 1 ≤ m := hN.trans hm.le
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrα : r ≤ α := min_le_left _ _
  have h1_le_m : (1 : ℝ) ≤ (m : ℝ) ^ (α - r) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hm1) (sub_nonneg.mpr hrα)
  have hWm_le :
      (Finset.Ico N m).sup' (Finset.nonempty_Ico.mpr hm) (gammaWeight α β) ≤
        2 * C_W * (m : ℝ) ^ (α - r) :=
    Finset.sup'_le _ _ fun k hk ↦ (hW_sup k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).trans
      ((mul_le_mul_of_nonneg_left (one_add_rpow_max_le_rpow hm1 hrα
        ((min_le_right _ _).trans (min_le_left _ _))) hCW).trans_eq (by ring))
  have hEm_le : E_m ≤ 2 * D * C_E * (m : ℝ) ^ (α - r) := by
    calc E_m ≤ D * C_E * (2 * (m : ℝ) ^ (α - r)) := mul_le_mul_of_nonneg_left
          (one_add_rpow_max_le_rpow hm1 hrα ((min_le_right _ _).trans (min_le_right _ _)))
          (mul_nonneg hD hCE)
      _ = 2 * D * C_E * (m : ℝ) ^ (α - r) := by ring
  have hq1 : Q_N ≤ Q_N * (m : ℝ) ^ (α - r) := by
    simpa using mul_le_mul_of_nonneg_left h1_le_m hQN_nn
  have hq2 : 2 * RStar * ε * Q_N ≤ (2 * RStar * ε * Q_N) * (m : ℝ) ^ (α - r) := by
    simpa using mul_le_mul_of_nonneg_left h1_le_m (by positivity)
  change ‖yTilde N‖ ≤ Q_N at hyN_le
  have hnum : (Finset.Ico N m).sup' (Finset.nonempty_Ico.mpr hm) (gammaWeight α β) +
      ‖yTilde N‖ + b ≤
      (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) * (m : ℝ) ^ (α - r) := by
    rw [show b = 2 * RStar * ε * Q_N + E_m from rfl]
    linarith [hWm_le, hEm_le, hyN_le, hq1, hq2]
  have hCw_nn : 0 ≤ C_w := zero_le_one.trans hCw1
  have hyTilde_m : ‖yTilde m‖ ≤
      C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * η) *
        (m : ℝ) ^ (α - r) :=
    habs.trans <| (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCw_nn)
      (sub_pos.mpr hCη).le).trans_eq (by ring)
  change ‖gammaRho α β m • (x m - xStar)‖ ≤ ‖yTilde m‖ + Q_N at hzm_le_y
  have hzm_le : ‖gammaRho α β m • (x m - xStar)‖ ≤
      (C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * η) + Q_N) *
        (m : ℝ) ^ (α - r) := by
    linarith
  have hrhom_pos : 0 < gammaRho α β m := gammaRho_pos hα hαβ hm1
  have hzm_eq : ‖gammaRho α β m • (x m - xStar)‖ = gammaRho α β m * ‖x m - xStar‖ := by
    rw [norm_smul, Real.norm_of_nonneg hrhom_pos.le]
  have hrpow_div : (m : ℝ) ^ (α - r) / (m : ℝ) ^ α = (m : ℝ) ^ (-r) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]; congr 1; ring
  calc ‖x m - xStar‖
      = ‖gammaRho α β m • (x m - xStar)‖ / gammaRho α β m := by
        rw [hzm_eq, mul_comm, mul_div_cancel_right₀ _ hrhom_pos.ne']
    _ ≤ ((C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * η) + Q_N) *
          (m : ℝ) ^ (α - r)) / gammaRho α β m := div_le_div_of_nonneg_right hzm_le hrhom_pos.le
    _ ≤ ((C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * η) + Q_N) *
          (m : ℝ) ^ (α - r)) / (c₁ * (m : ℝ) ^ α) :=
        div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hCw_nn
            (add_nonneg (add_nonneg (add_nonneg (by positivity) hQN_nn) (by positivity))
              (by positivity))) (sub_pos.mpr hCη).le) hQN_nn)
          (Real.rpow_nonneg hm_pos.le _)) (mul_pos hc₁ (Real.rpow_pos_of_pos hm_pos α)) hrho_lo
    _ = ((C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * η) + Q_N) / c₁) *
          (m : ℝ) ^ (-r) := by rw [← hrpow_div]; ring

end InexactHelpers

/-! ### Inexact Vertex-Returning Frank--Wolfe Rates -/

section InexactRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform last-iterate distance rate $O(T^{-\min\{\alpha, 1, p\}})$ for inexact vertex-returning
Frank--Wolfe trajectories with additive oracle tolerances $\delta_k \le D (k + 1)^{-p}$
($D \ge 0$, $p > 0$) and open-loop reciprocal step sizes $\gamma_k = \alpha / (k + \beta)$
($0 < \alpha \le \beta$). -/
theorem inexact_vertex_last_iterate_rate
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar)
    {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hD : 0 ≤ D) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (δ : ℕ → ℝ) (x s : ℕ → E),
        (∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
        IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s →
        ∀ T : ℕ, 1 ≤ T → ‖x T - xStar‖ ≤ C * (T : ℝ) ^ (-min α (min 1 p)) := by
  classical
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK
  have hγ : IsAdmissibleSchedule (reciprocalStep α β) := isAdmissibleSchedule_reciprocalStep hα hαβ
  have hS : viSolutionSet K Φ = {xStar} :=
    viSolutionSet_eq_singleton_of_hasFaceCoercivityAt hK.convex hmono
      (hΦ.differentiableAt hxStar.mem) hxStar hcoerc
  let e : ℕ → ℝ := fun k ↦ D * ((k : ℝ) + 1) ^ (-p)
  have he_nonneg : ∀ k, 0 ≤ e k := fun k ↦ mul_nonneg hD (Real.rpow_nonneg (by positivity) _)
  have he_zero : Tendsto e atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [e] using hpow.const_mul D
  obtain ⟨N₀, hN₀⟩ := exists_common_index_inexact_vertex_face_identification hK hΦ hmono hγ
    he_nonneg he_zero hS
  by_cases hsing : ∀ s ∈ (exposedSolFace K Φ xStar).extremePoints ℝ, s = xStar
  · exact inexact_vertex_singleton_face_rate hK hxStar hα hαβ hp hsing (le_max_left 1 N₀)
      (fun δ x s hδ hxs k hk ↦ hN₀ δ x s hδ hxs k ((le_max_right 1 N₀).trans hk))
  · push Not at hsing
    obtain ⟨s₀, hs₀_ext, hs₀_ne⟩ := hsing
    rcases hasFaceCoercivityAt_iff.mp hcoerc with ⟨μStar, hμStar⟩
    rcases isFaceCoerciveAt_iff.mp hμStar with ⟨hμ_pos, hcoerc_sub⟩
    let TStar := exposedSolSubspace K Φ xStar
    let U_T : Set TStar := exposedSolShiftSet K Φ xStar
    have hu_mem_TStar : ∀ s ∈ (exposedSolFace K Φ xStar).extremePoints ℝ, s - xStar ∈ TStar :=
      fun s hs ↦
        sub_mem_exposedSolSubspace (extremePoints_subset hs) (mem_exposedSolFace_self hxStar)
    have hUT_ne : U_T.Nonempty := by
      obtain ⟨s₁, hs₁⟩ := exposedSolFace_extremePoints_nonempty hK hxStar
      exact ⟨⟨s₁ - xStar, hu_mem_TStar s₁ hs₁⟩, s₁, hs₁, rfl⟩
    have hF_ext_fin : ((exposedSolFace K Φ xStar).extremePoints ℝ).Finite := by
      rw [exposedSolFace_def]
      exact (hK.of_isFace (isFace_lmoSet K (Φ xStar))).extremePoints_finite
    have hUT_fin : U_T.Finite := by
      have hpre : U_T = Subtype.val ⁻¹'
          ((fun s ↦ s - xStar) '' (exposedSolFace K Φ xStar).extremePoints ℝ) := by
        ext u
        simp only [U_T, exposedSolShiftSet, Set.mem_preimage, Set.mem_image]
        exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
      rw [hpre]
      exact (hF_ext_fin.image _).preimage Subtype.coe_injective.injOn
    have hUT_zero : (0 : TStar) ∈ convexHull ℝ U_T := by
      have h0E := zero_mem_convexHull_exposedSolFace_sub hK hxStar
      have himg : TStar.subtype '' U_T =
          (fun s ↦ s - xStar) '' (exposedSolFace K Φ xStar).extremePoints ℝ := by
        ext x; constructor
        · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩; exact ⟨s, hs, hu.symm⟩
        · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s - xStar, hu_mem_TStar s hs⟩, ⟨s, hs, rfl⟩, rfl⟩
      rw [← himg, ← TStar.subtype.image_convexHull] at h0E
      rcases h0E with ⟨u, hu, hu0⟩
      exact (show u = 0 from Subtype.ext hu0) ▸ hu
    let U_fin := hUT_fin.toFinset
    have hU_fin_ne : U_fin.Nonempty := hUT_fin.toFinset_nonempty.mpr hUT_ne
    let RStar : ℝ := U_fin.sup' hU_fin_ne norm
    have hRStar_pos : 0 < RStar := by
      let u₀ : TStar := ⟨s₀ - xStar, hu_mem_TStar s₀ hs₀_ext⟩
      have hu₀_nz : u₀ ≠ 0 := fun h0 ↦ hs₀_ne (sub_eq_zero.mp (congrArg Subtype.val h0))
      exact (norm_pos_iff.mpr hu₀_nz).trans_le
        (Finset.le_sup' norm (hUT_fin.mem_toFinset.mpr ⟨s₀, hs₀_ext, rfl⟩))
    have hUR : ∀ u ∈ U_T, ‖u‖ ≤ RStar := fun u hu ↦
      Finset.le_sup' norm (hUT_fin.mem_toFinset.mpr hu)
    let L : E →L[ℝ] E := fderiv ℝ Φ xStar
    let AStar : TStar →L[ℝ] TStar := tangentialOp TStar L
    obtain ⟨C_w, hCw1, hCw⟩ := exists_weighted_cycling_bound hUT_ne hUT_fin hUT_zero
      AStar.toLinearMap hμ_pos (fun h ↦ coercive_tangentialOp TStar L hcoerc_sub h)
    have hC_w_pos : 0 < C_w := zero_lt_one.trans_le hCw1
    let ε : ℝ := 1 / (4 * C_w * RStar)
    have hε : 0 < ε := by positivity
    have hCη : C_w * (2 * RStar * ε) < 1 := by
      rw [show C_w * (2 * RStar * ε) = 1 / 2 by dsimp [ε]; field_simp; norm_num]
      norm_num
    obtain ⟨δ_T, hδT_pos, hTaylor⟩ := exists_taylor_remainder_ball_le hΦ hxStar.mem hε
    obtain ⟨N₂, hN₂⟩ := exists_common_index_norm_sub_lt_approxFWTrajectory_of_unique
      hK_comp hK.convex hΦ hmono hγ he_nonneg he_zero hS hδT_pos
    let N : ℕ := max 1 (max N₀ N₂)
    have hN : 1 ≤ N := le_max_left 1 _
    obtain ⟨C_W, hCW_pos, hW_sup⟩ := exists_gammaWeight_sup_bound hα hαβ hN
    obtain ⟨C_E, hCE_pos, hE_sup⟩ := exists_gammaRho_decay_sup_bound hα hαβ hp hN
    obtain ⟨c₁, _, hc₁_pos, _, hrho⟩ := exists_gammaRho_asymp_bounds hα hαβ
    let Q_N : ℝ := gammaRho α β N * Metric.diam K * (1 + ‖L‖ / μStar)
    let C_tail : ℝ :=
      (C_w * (2 * C_W + Q_N + 2 * RStar * ε * Q_N + 2 * D * C_E) / (1 - C_w * (2 * RStar * ε)) +
        Q_N) / c₁
    let r : ℝ := min α (min 1 p)
    have hr_nn : 0 ≤ r := le_min hα.le (le_min zero_le_one hp.le)
    let C_pref : ℝ := Metric.diam K * (N : ℝ) ^ r
    refine ⟨max C_tail C_pref, le_max_of_le_right (mul_nonneg Metric.diam_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg N) r)), fun δ x s hδ hxs T hT ↦ ?_⟩
    have hxK : ∀ k, x k ∈ K := mem_polytope_inexact_vertex_trajectory hK hα hαβ hxs
    rcases le_or_gt T N with hTN | hNT
    · have hdiam : ‖x T - xStar‖ ≤ Metric.diam K := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded (hxK T) hxStar.mem
      exact (hdiam.trans (prefix_rpow_neg_bound Metric.diam_nonneg hT hTN hr_nn)).trans
        (mul_le_mul_of_nonneg_right (le_max_right C_tail C_pref)
          (Real.rpow_nonneg (Nat.cast_nonneg T) _))
    · have hident : ∀ k ≥ N, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ := fun k hk ↦
        hN₀ δ x s hδ hxs k ((le_max_left N₀ N₂).trans ((le_max_right 1 _).trans hk))
      have hclose : ∀ k ≥ N, ‖x k - xStar‖ < δ_T := fun k hk ↦
        hN₂ x s (hxs.isGeneralApproxFWTrajectory_of_le fun j ↦ (hδ j).2) k
          ((le_max_right N₀ N₂).trans ((le_max_right 1 _).trans hk))
      obtain ⟨yTilde, uT, hyN_le, hzm_le_y, hy_step, hu_in, horacle⟩ :=
        inexact_vertex_shifted_system hK hxStar hμ_pos hRStar_pos hε hα hαβ hD hN hNT
          hcoerc_sub hUR hTaylor (hE_sup T hNT) hδ hxs hident hclose
      have htail := inexact_vertex_nontrivial_tail_bound hμ_pos hRStar_pos hε hCη hCw1 hc₁_pos
        hCW_pos.le hCE_pos.le hα hαβ hD hN hNT hCw (hW_sup T hNT) (hrho T (hN.trans hNT.le)).1
        yTilde uT hyN_le hzm_le_y hy_step hu_in horacle
      exact htail.trans (mul_le_mul_of_nonneg_right (le_max_left C_tail C_pref)
        (Real.rpow_nonneg (Nat.cast_nonneg T) _))

/-- Preservation of the exact-oracle last-iterate exponent $\min\{\alpha, 1\}$ when the additive
vertex-oracle tolerances decay at rate $O((k + 1)^{-p})$ with $p \ge \min\{\alpha, 1\}$. -/
theorem inexact_vertex_rate_preserves_exponent
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar)
    {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hD : 0 ≤ D) (hp : 0 < p)
    (hpres : min α 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (δ : ℕ → ℝ) (x s : ℕ → E),
        (∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
        IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s →
        ∀ T : ℕ, 1 ≤ T → ‖x T - xStar‖ ≤ C * (T : ℝ) ^ (-min α 1) := by
  have heq : min α (min 1 p) = min α 1 := by rw [← min_assoc, min_eq_left hpres]
  simpa only [heq] using inexact_vertex_last_iterate_rate hK hΦ hmono hxStar hcoerc hα hαβ hD hp

end InexactRates

/-! ### Frank--Wolfe and Dual Gap Rates with Inexact Oracles -/

section InexactGapRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma fwGap_le_mul_norm_sub {K : Set E} (hK : IsCompact K) {Φ : E → E}
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    {L : ℝ≥0} (hlip : LipschitzOnWith L Φ K) {x : E} (hx : x ∈ K) :
    fwGap K Φ x ≤ ((L : ℝ) * Metric.diam K + ‖Φ xStar‖) * ‖x - xStar‖ := by
  refine (fwGap_le_iff hK ⟨xStar, hxStar.mem⟩ Φ).mpr fun s hs ↦ ?_
  have hident : ⟪Φ x, x - s⟫_ℝ =
      ⟪Φ x - Φ xStar, x - s⟫_ℝ + ⟪Φ xStar, x - xStar⟫_ℝ - ⟪Φ xStar, s - xStar⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have h1 : ⟪Φ x - Φ xStar, x - s⟫_ℝ ≤ (L : ℝ) * ‖x - xStar‖ * Metric.diam K := by
    have hΦx : ‖Φ x - Φ xStar‖ ≤ (L : ℝ) * ‖x - xStar‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul x hx xStar hxStar.mem
    have hxs : ‖x - s‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK.isBounded hx hs
    exact (real_inner_le_norm _ _).trans (mul_le_mul hΦx hxs (norm_nonneg _) (by positivity))
  have h2 : ⟪Φ xStar, x - xStar⟫_ℝ ≤ ‖Φ xStar‖ * ‖x - xStar‖ := real_inner_le_norm _ _
  have h3 : 0 ≤ ⟪Φ xStar, s - xStar⟫_ℝ := hxStar.inner_nonneg hs
  linarith

private lemma inexact_vertex_inner_sol_decay
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar)
    {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hD : 0 ≤ D) (hp : 0 < p) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧
      ∀ (δ : ℕ → ℝ) (x s : ℕ → E),
        (∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
        IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s →
        ∀ k : ℕ, 1 ≤ k → ⟪Φ xStar, x k - xStar⟫_ℝ ≤ C_b * (k : ℝ) ^ (-α) := by
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK
  have hγ : IsAdmissibleSchedule (reciprocalStep α β) := isAdmissibleSchedule_reciprocalStep hα hαβ
  have hS : viSolutionSet K Φ = {xStar} :=
    viSolutionSet_eq_singleton_of_hasFaceCoercivityAt hK.convex hmono
      (hΦ.differentiableAt hxStar.mem) hxStar hcoerc
  let e : ℕ → ℝ := fun k ↦ D * ((k : ℝ) + 1) ^ (-p)
  have he_nonneg : ∀ k, 0 ≤ e k := fun k ↦ mul_nonneg hD (Real.rpow_nonneg (by positivity) _)
  have he_zero : Tendsto e atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [e] using hpow.const_mul D
  obtain ⟨N₀, hN₀⟩ := exists_common_index_inexact_vertex_face_identification hK hΦ hmono hγ
    he_nonneg he_zero hS
  let N : ℕ := max 1 N₀
  have hN : 1 ≤ N := le_max_left 1 N₀
  obtain ⟨c₁, _, hc₁_pos, _, hrho⟩ := exists_gammaRho_asymp_bounds hα hαβ
  let M_b : ℝ := ‖Φ xStar‖ * Metric.diam K
  have hMb_nn : 0 ≤ M_b := mul_nonneg (norm_nonneg _) Metric.diam_nonneg
  let C_tail : ℝ := gammaRho α β N * M_b / c₁
  let C_pref : ℝ := M_b * (N : ℝ) ^ α
  refine ⟨max C_tail C_pref, le_max_of_le_right (mul_nonneg hMb_nn
    (Real.rpow_nonneg (Nat.cast_nonneg N) α)), fun δ x s hδ hxs k hk ↦ ?_⟩
  have hxK : ∀ j, x j ∈ K := mem_polytope_inexact_vertex_trajectory hK hα hαβ hxs
  have hb_le : ∀ j, ⟪Φ xStar, x j - xStar⟫_ℝ ≤ M_b := fun j ↦ by
    have hdiam : ‖x j - xStar‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded (hxK j) hxStar.mem
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdiam (norm_nonneg _))
  rcases le_or_gt k N with hkN | hNk
  · exact ((hb_le k).trans (prefix_rpow_neg_bound hMb_nn hk hkN hα.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_tail C_pref)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  · have hxs' := isInexactVertexFWTrajectory_iff.mp hxs
    have hconst : ∀ j ≥ N, gammaRho α β j * ⟪Φ xStar, x j - xStar⟫_ℝ =
        gammaRho α β N * ⟪Φ xStar, x N - xStar⟫_ℝ := fun j hj ↦ by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have hsj : s j ∈ exposedSolFace K Φ xStar :=
          extremePoints_subset (hN₀ δ x s hδ hxs j ((le_max_right 1 N₀).trans hj))
        have hs0 : ⟪Φ xStar, s j - xStar⟫_ℝ = 0 := inner_eq_zero_of_mem_exposedSolFace hxStar hsj
        have hdiff : x (j + 1) - xStar =
            (1 - reciprocalStep α β j) • (x j - xStar) + reciprocalStep α β j • (s j - xStar) := by
          rw [hxs'.2.2 j, sub_smul, one_smul]; simp only [smul_sub]; abel
        have hstep_b : ⟪Φ xStar, x (j + 1) - xStar⟫_ℝ =
            (1 - reciprocalStep α β j) * ⟪Φ xStar, x j - xStar⟫_ℝ := by
          rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right, hs0, mul_zero, add_zero]
        rw [hstep_b, ← mul_assoc, gammaRho_succ_mul_one_sub hα hαβ (hN.trans hj), ih]
    have hrhok_pos : 0 < gammaRho α β k := gammaRho_pos hα hαβ hk
    have hrhoN_pos : 0 < gammaRho α β N := gammaRho_pos hα hαβ hN
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    calc ⟪Φ xStar, x k - xStar⟫_ℝ
        = (gammaRho α β k * ⟪Φ xStar, x k - xStar⟫_ℝ) / gammaRho α β k :=
          (mul_div_cancel_left₀ _ hrhok_pos.ne').symm
      _ = (gammaRho α β N * ⟪Φ xStar, x N - xStar⟫_ℝ) / gammaRho α β k := by rw [hconst k hNk.le]
      _ ≤ (gammaRho α β N * M_b) / (c₁ * (k : ℝ) ^ α) :=
          div_le_div₀ (mul_nonneg hrhoN_pos.le hMb_nn)
            (mul_le_mul_of_nonneg_left (hb_le N) hrhoN_pos.le)
            (mul_pos hc₁_pos (Real.rpow_pos_of_pos hk_pos α)) (hrho k hk).1
      _ = C_tail * (k : ℝ) ^ (-α) := by
          dsimp [C_tail]; rw [div_mul_eq_div_div, div_eq_mul_inv, Real.rpow_neg hk_pos.le]
      _ ≤ max C_tail C_pref * (k : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_left C_tail C_pref) (Real.rpow_nonneg hk_pos.le _)

/-- Uniform Frank--Wolfe gap, dual (Minty) gap, and squared distance convergence rates for inexact
vertex-returning Frank--Wolfe trajectories with additive tolerances $\delta_k \le D (k + 1)^{-p}$
($D \ge 0$, $p > 0$). -/
theorem inexact_vertex_gap_and_sq_dist_rates
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar)
    {α β D p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hD : 0 ≤ D) (hp : 0 < p) :
    let r : ℝ := min α (min 1 p)
    ∃ C_V C_G C_D : ℝ, 0 ≤ C_V ∧ 0 ≤ C_G ∧ 0 ≤ C_D ∧
      ∀ (δ : ℕ → ℝ) (x s : ℕ → E),
        (∀ k, 0 ≤ δ k ∧ δ k ≤ D * ((k : ℝ) + 1) ^ (-p)) →
        IsInexactVertexFWTrajectory K Φ (reciprocalStep α β) δ x s →
        ∀ k : ℕ, 1 ≤ k →
          fwGap K Φ (x k) ≤ C_V * (k : ℝ) ^ (-r) ∧
            dualGap K Φ (x k) ≤ C_G * (k : ℝ) ^ (-min α (min 2 (2 * p))) ∧
            ‖x k - xStar‖ ^ 2 ≤ C_D * (k : ℝ) ^ (-(2 * r)) := by
  intro r
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK
  obtain ⟨L, hlip⟩ := hΦ.exists_lipschitzOnWith hK_comp hK.convex
  obtain ⟨C, hC_nn, hdist⟩ :=
    inexact_vertex_last_iterate_rate hK hΦ hmono hxStar hcoerc hα hαβ hD hp
  obtain ⟨C_b, hCb_nn, hinner⟩ :=
    inexact_vertex_inner_sol_decay hK hΦ hmono hxStar hcoerc hα hαβ hD hp
  obtain ⟨lam, hlam_pos, _, hdual_bound⟩ :=
    exists_radial_quadratic_growth_and_dualGap_le hK hΦ hmono hxStar hcoerc
  let K_V : ℝ := (L : ℝ) * Metric.diam K + ‖Φ xStar‖
  have hKV_nn : 0 ≤ K_V := add_nonneg (mul_nonneg L.coe_nonneg Metric.diam_nonneg) (norm_nonneg _)
  let C_V : ℝ := K_V * C
  let C_D : ℝ := C ^ 2
  let K_G : ℝ := (L : ℝ) ^ 2 / (4 * lam)
  have hKG_nn : 0 ≤ K_G := by positivity
  let C_G : ℝ := C_b + K_G * C_D
  refine ⟨C_V, C_G, C_D, mul_nonneg hKV_nn hC_nn,
    add_nonneg hCb_nn (mul_nonneg hKG_nn (sq_nonneg C)), sq_nonneg C, fun δ x s hδ hxs k hk ↦ ?_⟩
  have hxK : x k ∈ K := mem_polytope_inexact_vertex_trajectory hK hα hαβ hxs k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hdk := hdist δ x s hδ hxs k hk
  have hV : fwGap K Φ (x k) ≤ C_V * (k : ℝ) ^ (-r) :=
    (fwGap_le_mul_norm_sub hK_comp hxStar hlip hxK).trans
      ((mul_le_mul_of_nonneg_left hdk hKV_nn).trans_eq (by dsimp [C_V]; ring))
  have hD2 : ‖x k - xStar‖ ^ 2 ≤ C_D * (k : ℝ) ^ (-(2 * r)) := by
    have hsq : ‖x k - xStar‖ ^ 2 ≤ (C * (k : ℝ) ^ (-r)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdk 2
    have hpow2 : ((k : ℝ) ^ (-r)) ^ 2 = (k : ℝ) ^ (-(2 * r)) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (-r)) 2, ← Real.rpow_mul hk_pos.le]
      congr 1; push_cast; ring
    calc ‖x k - xStar‖ ^ 2 ≤ C ^ 2 * ((k : ℝ) ^ (-r)) ^ 2 := hsq.trans_eq (mul_pow _ _ 2)
      _ = C_D * (k : ℝ) ^ (-(2 * r)) := by dsimp [C_D]; rw [hpow2]
  have hs_exp : min α (2 * r) = min α (min 2 (2 * p)) := by
    have h2r : 2 * r = min (2 * α) (min 2 (2 * p)) := by
      rw [show r = min α (min 1 p) from rfl, mul_min_of_nonneg _ _ zero_le_two,
        mul_min_of_nonneg _ _ zero_le_two, mul_one]
    rw [h2r, ← min_assoc, min_eq_left (by linarith : α ≤ 2 * α)]
  have hpow_α : (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (-min α (min 2 (2 * p))) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg (min_le_left _ _))
  have hpow_2r : (k : ℝ) ^ (-(2 * r)) ≤ (k : ℝ) ^ (-min α (min 2 (2 * p))) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg (hs_exp ▸ min_le_right α (2 * r)))
  have hG : dualGap K Φ (x k) ≤ C_G * (k : ℝ) ^ (-min α (min 2 (2 * p))) := by
    have hg := (hdual_bound L hlip (x k) hxK).2
    have hb := hinner δ x s hδ hxs k hk
    have hterm1 : ⟪Φ xStar, x k - xStar⟫_ℝ ≤ C_b * (k : ℝ) ^ (-min α (min 2 (2 * p))) :=
      hb.trans (mul_le_mul_of_nonneg_left hpow_α hCb_nn)
    have hterm2 : K_G * ‖x k - xStar‖ ^ 2 ≤ K_G * C_D * (k : ℝ) ^ (-min α (min 2 (2 * p))) :=
      (mul_le_mul_of_nonneg_left hD2 hKG_nn).trans
        ((mul_le_mul_of_nonneg_left hpow_2r (mul_nonneg hKG_nn (sq_nonneg C))).trans_eq' (by ring))
    dsimp [C_G, K_G] at *; linarith
  exact ⟨hV, hG, hD2⟩

end InexactGapRates

/-! ### Bounded Delays and Score-Evaluation Errors -/

section DelayedTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma sum_Ico_succ_sub {x : ℕ → E} {j k : ℕ} (hjk : j ≤ k) :
    x k - x j = ∑ i ∈ Finset.Ico j k, (x (i + 1) - x i) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih => rw [Finset.sum_Ico_succ_top hjk, ← ih]; abel

private lemma reciprocalStep_le_max_div_succ {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (i : ℕ) :
    reciprocalStep α β i ≤ max 1 α / ((i : ℝ) + 1) := by
  rw [reciprocalStep_apply]
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  refine (div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_
  have h1 : α * (i : ℝ) ≤ max 1 α * (i : ℝ) := mul_le_mul_of_nonneg_right (le_max_right 1 α) hi0
  have h2 : α ≤ max 1 α * β :=
    hαβ.trans ((by linarith : β = 1 * β).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left 1 α) (by linarith)))
  linarith

/-- Reduction of bounded score delays $\max\{0, k - \tau\} \le j_k \le k$ and score-evaluation
errors $\|\widehat{\Phi}_k - \Phi(x_{j_k})\| \le E_0 / (k + 1)$ with oracle tolerance
$H_0 / (k + 1)$ to an inexact vertex-returning Frank--Wolfe trajectory with additive error bound
$O((k + 1)^{-1})$. -/
theorem isInexactVertexFWTrajectory_of_isDelayedVertexFWTrajectory
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} {L : ℝ≥0} (hlip : LipschitzOnWith L Φ K)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    {τ : ℕ} {E₀ H₀ : ℝ}
    {x s ΦHat : ℕ → E} {j : ℕ → ℕ}
    (h : IsDelayedVertexFWTrajectory K Φ (reciprocalStep α β) τ E₀ H₀ x s ΦHat j) :
    IsInexactVertexFWTrajectory K Φ (reciprocalStep α β)
      (fun k ↦ (H₀ + Metric.diam K * E₀ +
        2 * (L : ℝ) * max 1 α * Metric.diam K ^ 2 * (τ : ℝ)) * ((k : ℝ) + 1) ^ (-1 : ℝ)) x s := by
  rw [isDelayedVertexFWTrajectory_iff] at h
  let D_K : ℝ := Metric.diam K; let G : ℝ := max 1 α
  have hDK_nn : 0 ≤ D_K := Metric.diam_nonneg
  have hG1 : 1 ≤ G := le_max_left 1 α
  have hxK : ∀ k, x k ∈ K := mem_of_convex_step hconv
    (fun k ↦ ⟨(reciprocalStep_pos hα hαβ k).le, reciprocalStep_le_one hα hαβ k⟩)
    h.1 (fun k ↦ approxLmoSet_subset K _ _ (h.2.2.2.1 k).2) h.2.2.2.2
  have hstep_norm : ∀ i : ℕ, ‖x (i + 1) - x i‖ ≤ G * D_K / ((i : ℝ) + 1) := fun i ↦ by
    have hdiff : x (i + 1) - x i = reciprocalStep α β i • (s i - x i) := by
      rw [h.2.2.2.2 i]; abel
    have hdiam : ‖s i - x i‖ ≤ D_K := by
      simpa [dist_eq_norm, D_K] using Metric.dist_le_diam_of_mem hK.isBounded
        (approxLmoSet_subset K _ _ (h.2.2.2.1 i).2) (hxK i)
    rw [hdiff, norm_smul, Real.norm_of_nonneg (reciprocalStep_pos hα hαβ i).le]
    calc reciprocalStep α β i * ‖s i - x i‖
        ≤ (G / ((i : ℝ) + 1)) * D_K :=
          mul_le_mul (reciprocalStep_le_max_div_succ hα hαβ i) hdiam (norm_nonneg _) (by positivity)
      _ = G * D_K / ((i : ℝ) + 1) := by ring
  have hx_delay : ∀ k : ℕ, ‖x k - x (j k)‖ ≤ 2 * G * D_K * (τ : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    rcases Nat.eq_zero_or_pos τ with rfl | hτ
    · have hj_eq : j k = k := le_antisymm (h.2.1 k).2 (by simpa using (h.2.1 k).1)
      simp [hj_eq]
    · rcases lt_or_ge k (2 * τ) with hk_lt | hk_ge
      · have hdiam : ‖x k - x (j k)‖ ≤ D_K := by
          simpa [dist_eq_norm, D_K] using
            Metric.dist_le_diam_of_mem hK.isBounded (hxK k) (hxK (j k))
        have hk2τ : (k : ℝ) + 1 ≤ 2 * (τ : ℝ) := by exact_mod_cast hk_lt
        refine hdiam.trans ((le_div_iff₀ hk_pos).mpr ?_)
        calc D_K * ((k : ℝ) + 1) ≤ D_K * (2 * (τ : ℝ)) := mul_le_mul_of_nonneg_left hk2τ hDK_nn
          _ = 2 * 1 * D_K * (τ : ℝ) := by ring
          _ ≤ 2 * G * D_K * (τ : ℝ) := by gcongr
      · have hτk : τ ≤ k := by omega
        have hden_pos : 0 < (k : ℝ) - (τ : ℝ) + 1 := by
          have : (τ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hτk; linarith
        have hsum_le : ‖x k - x (j k)‖ ≤
            ((k - j k : ℕ) : ℝ) * (G * D_K / ((k : ℝ) - (τ : ℝ) + 1)) := by
          rw [sum_Ico_succ_sub (h.2.1 k).2]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ i ∈ Finset.Ico (j k) k, ‖x (i + 1) - x i‖
              ≤ ∑ i ∈ Finset.Ico (j k) k, G * D_K / ((k : ℝ) - (τ : ℝ) + 1) := by
                refine Finset.sum_le_sum fun i hi ↦ (hstep_norm i).trans ?_
                refine div_le_div_of_nonneg_left (mul_nonneg (by positivity) hDK_nn) hden_pos ?_
                have hki : k - τ ≤ i := (h.2.1 k).1.trans (Finset.mem_Ico.mp hi).1
                have hcast : (k : ℝ) - (τ : ℝ) ≤ (i : ℝ) := by
                  have h1 : ((k - τ : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hki
                  rwa [Nat.cast_sub hτk] at h1
                linarith
            _ = ((k - j k : ℕ) : ℝ) * (G * D_K / ((k : ℝ) - (τ : ℝ) + 1)) := by
                simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hcard_le : ((k - j k : ℕ) : ℝ) ≤ (τ : ℝ) := by
          have : k - j k ≤ τ := by have := (h.2.1 k).1; omega
          exact_mod_cast this
        have hrecip : 1 / ((k : ℝ) - (τ : ℝ) + 1) ≤ 2 / ((k : ℝ) + 1) := by
          refine (div_le_div_iff₀ hden_pos hk_pos).mpr ?_
          have h2τk : 2 * (τ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith
        calc ‖x k - x (j k)‖
            ≤ (τ : ℝ) * (G * D_K / ((k : ℝ) - (τ : ℝ) + 1)) :=
              hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
          _ = G * D_K * (τ : ℝ) * (1 / ((k : ℝ) - (τ : ℝ) + 1)) := by ring
          _ ≤ G * D_K * (τ : ℝ) * (2 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hrecip (by positivity)
          _ = 2 * G * D_K * (τ : ℝ) / ((k : ℝ) + 1) := by ring
  have hΦ_err : ∀ k : ℕ, ‖ΦHat k - Φ (x k)‖ ≤
      (E₀ + 2 * (L : ℝ) * G * D_K * (τ : ℝ)) / ((k : ℝ) + 1) := fun k ↦ by
    have h1 := h.2.2.1 k
    have h2 : ‖Φ (x (j k)) - Φ (x k)‖ ≤ (L : ℝ) * ‖x k - x (j k)‖ := by
      rw [norm_sub_rev (x k) (x (j k))]
      simpa [dist_eq_norm] using hlip.dist_le_mul (x (j k)) (hxK (j k)) (x k) (hxK k)
    have h3 : ‖ΦHat k - Φ (x k)‖ ≤ ‖ΦHat k - Φ (x (j k))‖ + ‖Φ (x (j k)) - Φ (x k)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : (L : ℝ) * ‖x k - x (j k)‖ ≤
        (2 * (L : ℝ) * G * D_K * (τ : ℝ)) / ((k : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_left (hx_delay k) L.coe_nonneg).trans_eq (by ring)
    linarith [add_div E₀ (2 * (L : ℝ) * G * D_K * (τ : ℝ)) ((k : ℝ) + 1)]
  refine isInexactVertexFWTrajectory_iff.mpr ⟨h.1, fun k ↦ ⟨(h.2.2.2.1 k).1, ?_⟩, h.2.2.2.2⟩
  refine mem_approxLmoSet_iff.mpr ⟨approxLmoSet_subset K _ _ (h.2.2.2.1 k).2, fun v hv ↦ ?_⟩
  have hident : ⟪Φ (x k), s k⟫_ℝ - ⟪Φ (x k), v⟫_ℝ =
      (⟪ΦHat k, s k⟫_ℝ - ⟪ΦHat k, v⟫_ℝ) + ⟪Φ (x k) - ΦHat k, s k - v⟫_ℝ := by
    rw [← inner_sub_right, ← inner_sub_right, ← inner_add_left, add_sub_cancel, inner_sub_right]
  have h_hat := (mem_approxLmoSet_iff.mp (h.2.2.2.1 k).2).2 v hv
  have hsv : ‖s k - v‖ ≤ D_K := by
    simpa [dist_eq_norm, D_K] using
      Metric.dist_le_diam_of_mem hK.isBounded (approxLmoSet_subset K _ _ (h.2.2.2.1 k).2) hv
  have herr_inner : ⟪Φ (x k) - ΦHat k, s k - v⟫_ℝ ≤
      (D_K * E₀ + 2 * (L : ℝ) * G * D_K ^ 2 * (τ : ℝ)) / ((k : ℝ) + 1) := by
    calc ⟪Φ (x k) - ΦHat k, s k - v⟫_ℝ
        ≤ ‖Φ (x k) - ΦHat k‖ * ‖s k - v‖ := real_inner_le_norm _ _
      _ = ‖ΦHat k - Φ (x k)‖ * ‖s k - v‖ := by rw [norm_sub_rev]
      _ ≤ ((E₀ + 2 * (L : ℝ) * G * D_K * (τ : ℝ)) / ((k : ℝ) + 1)) * D_K :=
          mul_le_mul (hΦ_err k) hsv (norm_nonneg _) ((norm_nonneg _).trans (hΦ_err k))
      _ = (D_K * E₀ + 2 * (L : ℝ) * G * D_K ^ 2 * (τ : ℝ)) / ((k : ℝ) + 1) := by ring
  dsimp [D_K, G] at herr_inner
  rw [Real.rpow_neg_one ((k : ℝ) + 1), ← div_eq_mul_inv]
  have hadd := add_div H₀
    (Metric.diam K * E₀ + 2 * (L : ℝ) * max 1 α * Metric.diam K ^ 2 * (τ : ℝ)) ((k : ℝ) + 1)
  rw [← add_assoc] at hadd
  linarith [hadd]

/-- Uniform last-iterate convergence rate $O(T^{-\min\{\alpha, 1\}})$ for vertex-returning
Frank--Wolfe trajectories with bounded score delays $\tau$, score-evaluation errors of order
$E_0 / (k + 1)$, and LMO tolerances of order $H_0 / (k + 1)$. -/
theorem delayed_vertex_last_iterate_rate [FiniteDimensional ℝ E]
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (τ : ℕ) {E₀ H₀ : ℝ} (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x s ΦHat : ℕ → E) (j : ℕ → ℕ),
        IsDelayedVertexFWTrajectory K Φ (reciprocalStep α β) τ E₀ H₀ x s ΦHat j →
        ∀ T : ℕ, 1 ≤ T → ‖x T - xStar‖ ≤ C * (T : ℝ) ^ (-min α 1) := by
  have hK_comp : IsCompact K := isCompact_of_isPolytope hK
  obtain ⟨L, hlip⟩ := hΦ.exists_lipschitzOnWith hK_comp hK.convex
  let D : ℝ := H₀ + Metric.diam K * E₀ +
    2 * (L : ℝ) * max 1 α * Metric.diam K ^ 2 * (τ : ℝ)
  have hD_nn : 0 ≤ D := by have hDK : 0 ≤ Metric.diam K := Metric.diam_nonneg; positivity
  obtain ⟨C, hC_nn, hrate⟩ := inexact_vertex_last_iterate_rate hK hΦ hmono hxStar hcoerc
    hα hαβ hD_nn zero_lt_one
  refine ⟨C, hC_nn, fun x s ΦHat j h T hT ↦ ?_⟩
  have hinexact := isInexactVertexFWTrajectory_of_isDelayedVertexFWTrajectory hK_comp hK.convex hlip
    hα hαβ h
  have hδ : ∀ k : ℕ, 0 ≤ D * ((k : ℝ) + 1) ^ (-1 : ℝ) ∧
      D * ((k : ℝ) + 1) ^ (-1 : ℝ) ≤ D * ((k : ℝ) + 1) ^ (-1 : ℝ) := fun k ↦
    ⟨mul_nonneg hD_nn (Real.rpow_nonneg (by positivity) _), le_rfl⟩
  simpa [min_self] using hrate (fun k ↦ D * ((k : ℝ) + 1) ^ (-1 : ℝ)) x s hδ hinexact T hT

end DelayedTrajectories

end Papers.arxiv_2610_17127
