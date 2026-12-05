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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Last-Iterate Rates, General Schedules, Gap Bounds, and Roadmap Witness

Uniform last-iterate convergence rates for exact vertex-returning Frank--Wolfe trajectories with
reciprocal and general admissible step-size schedules, exact unit-step affine harmonic convergence,
primal and dual VI gap decay bounds, and a 2D nonsymmetric boundary-solution witness
(`arXiv:2610.17127`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.taylor_remainder_bound_near`, `general_schedule_last_iterate_rate`,
  `uniform_last_iterate_rate`, `uniform_last_iterate_rate_of_one_le`,
  `scheduleWeight_nondecreasing_iff`,
  `general_schedule_rate_of_eventually_nondecreasing_weights`, `power_schedule_last_iterate_rate`,
  `tendsto_scheduleMaxWeight_div_scheduleRho_zero`,
  `two_step_max_le_scheduleRateFactor_of_monotone_weights`,
  `scheduleRho_eq_one_add_sum_scheduleWeight`, `scheduleMaxWeight_div_scheduleRho_lower_bound`,
  `eventually_mul_scheduleMaxWeight_div_scheduleRho_ge`, `affine_harmonic_last_iterate_rate`,
  `fwGap_le_mul_norm_sub`, `general_schedule_gap_rates`, `gap_and_sq_dist_rates`,
  `roadmapPolytope`, `roadmapOp`, `roadmapSol`, `roadmap_harmonic_last_iterate_rate`.

## Source correspondence

- `fw_nonlinear_polytopes.tex`: `thm:app-fw` (L155–169, L880–971), `\eqref{eq:boundary-remainder}`,
  `\eqref{eq:boundary-oracle-error}`, `cor:general-schedules` (L981–1031),
  `\eqref{eq:schedule-weight-monotonicity}`, `cor:affine-harmonic` (L1034–1054),
  `cor:gap-distance` (L1117–1157), `par:matching-upper-bounds` (L1206–1225), L1254–1260.
- `proof_roadmap.tex`: Figure 1 (`fig:proof-roadmap`, L76–91).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Core Taylor Remainder and Tangential Decomposition Helpers -/

section CoreEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized first-order Taylor remainder bound near a point of $C^1$ regularity: for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $\|x - x^*\| < \delta$ implies
$\|\Phi(x) - \Phi(x^*) - D\Phi(x^*)(x - x^*)\| \le \varepsilon \|x - x^*\|$. -/
theorem taylor_remainder_bound_near {K : Set E} {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    {xStar : E} (hxStar : xStar ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ‖x - xStar‖ < δ →
      ‖Φ x - Φ xStar - fderiv ℝ Φ xStar (x - xStar)‖ ≤ ε * ‖x - xStar‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp (hΦ.differentiableAt hxStar).hasFDerivAt).bound hε)
  exact ⟨δ, hδ, fun x _ hx ↦ by
    simpa [Real.norm_eq_abs] using hball (by simpa [Metric.mem_ball, dist_eq_norm] using hx)⟩

private lemma vertex_mem_K {K : Set E} (hconv : Convex ℝ K) {Φ : E → E} {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E} (hxs : IsVertexFWTrajectory K Φ γ x s) (k : ℕ) :
    x k ∈ K := let ⟨hx0, hs, hst⟩ := isVertexFWTrajectory_iff.mp hxs; mem_of_convex_step hconv
  (fun j ↦ ⟨(hγ.pos j).le, hγ.le_one j⟩) hx0 (fun j ↦ lmoSet_subset K _ (hs j).2) hst k

private lemma vertex_dist_le_diam {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) {Φ : E → E}
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E}
    (hxs : IsVertexFWTrajectory K Φ γ x s) {xStar : E} (hxStar : xStar ∈ K) (k : ℕ) :
    ‖x k - xStar‖ ≤ Metric.diam K := (dist_eq_norm (x k) xStar).symm.trans_le
  (Metric.dist_le_diam_of_mem hK.isBounded (vertex_mem_K hconv hγ hxs k) hxStar)

private lemma scheduleWeight_pos {n : ℕ} {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    (hγ_lt : ∀ k ≥ n, γ k < 1) (k : ℕ) : 0 < scheduleWeight n γ k :=
  scheduleWeight_def n γ k ▸ mul_pos (scheduleRho_pos hγ_lt) (hγ.pos k)

private lemma scheduleWeight_nn {n : ℕ} {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    (hγ_lt : ∀ k ≥ n, γ k < 1) (k : ℕ) : 0 ≤ scheduleWeight n γ k :=
  (scheduleWeight_pos hγ hγ_lt k).le

private lemma scheduleRho_mono_of_lt_one {n : ℕ} {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγ_lt : ∀ k ≥ n, γ k < 1) {j k : ℕ} (hnj : n ≤ j) (hjk : j ≤ k) :
    scheduleRho n γ j ≤ scheduleRho n γ k :=
  Nat.le_induction le_rfl (fun m hm ih ↦ ih.trans <| by
    rw [scheduleRho_succ (hnj.trans hm)]
    exact (le_div_self (scheduleRho_pos hγ_lt).le (sub_pos.mpr (hγ_lt m (hnj.trans hm)))
      (by linarith [hγ_pos m])).trans_eq (div_eq_mul_inv _ _)) k hjk

private lemma general_schedule_prefix_le {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {n : ℕ}
    (hγ_lt : ∀ k ≥ n, γ k < 1) {xStar : E} (hxStar : xStar ∈ K) (N : ℕ)
    {x s : ℕ → E} (hxs : IsVertexFWTrajectory K Φ γ x s) {m : ℕ} (hnm : n < m) (hmN : m ≤ N) :
    ‖x m - xStar‖ ≤ (Metric.diam K * (scheduleRho n γ N / scheduleWeight n γ n)) *
      (scheduleMaxWeight n γ m / scheduleRho n γ m) := by
  have h1 : 1 ≤ (scheduleRho n γ N / scheduleWeight n γ n) *
      (scheduleMaxWeight n γ m / scheduleRho n γ m) := by
    rw [div_mul_div_comm, one_le_div (mul_pos (scheduleWeight_pos hγ hγ_lt n)
      (scheduleRho_pos hγ_lt)), mul_comm (scheduleRho n γ N)]
    exact mul_le_mul (le_scheduleMaxWeight le_rfl hnm γ) (scheduleRho_mono_of_lt_one hγ.pos
      hγ_lt hnm.le hmN) (scheduleRho_pos hγ_lt).le
      ((scheduleWeight_nn hγ hγ_lt n).trans (le_scheduleMaxWeight le_rfl hnm γ))
  exact (vertex_dist_le_diam hK hconv hγ hxs hxStar m).trans
    ((le_mul_of_one_le_right Metric.diam_nonneg h1).trans_eq (mul_assoc _ _ _).symm)

private lemma orth_proj_sub_norm_le (T : Submodule ℝ E) [T.HasOrthogonalProjection] (z : E) :
    ‖z - (T.orthogonalProjectionOnto z : E)‖ ≤ ‖z‖ := by
  let y := T.orthogonalProjectionOnto z; refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [norm_sub_sq_real, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y z,
    real_inner_self_eq_norm_sq]
  exact (by linarith [sq_nonneg ‖y‖] : ‖z‖ ^ 2 - 2 * ‖y‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖z‖ ^ 2)

private def faceTangentVertices (K : Set E) (Φ : E → E) (xStar : E) :
    Set (exposedSolSubspace K Φ xStar) :=
  {u | (u : E) + xStar ∈ (exposedSolFace K Φ xStar).extremePoints ℝ}

private lemma faceTangentVertices_props [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) :
    let U := faceTangentVertices K Φ xStar
    U.Nonempty ∧ U.Finite ∧ (0 : exposedSolSubspace K Φ xStar) ∈ convexHull ℝ U := by
  classical
  let FStar := exposedSolFace K Φ xStar; let TStar := exposedSolSubspace K Φ xStar
  let P := FStar.extremePoints ℝ; let PStar := TStar.orthogonalProjectionOnto
  have hF_poly : Convex.IsPolytope FStar := by
    dsimp only [FStar]; rw [exposedSolFace_def]; exact hK.of_isFace (isFace_lmoSet K (Φ xStar))
  have hF_fin := hF_poly.extremePoints_finite; have hxF := mem_exposedSolFace_self hxStar
  have hx_hull : xStar ∈ convexHull ℝ P := hF_poly.convexHull_extremePoints ▸ hxF
  obtain ⟨v₀, hv₀⟩ : P.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hx_hull
  obtain ⟨c, hc0, hc1, hcm⟩ := (Finset.convexHull_eq (R := ℝ) hF_fin.toFinset).subset
    (by simpa [hF_fin.coe_toFinset] using hx_hull)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc1] at hcm; simp only [id_eq] at hcm
  have hlift v (hv : v ∈ hF_fin.toFinset) : (PStar (v - xStar) : E) = v - xStar :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v - xStar,
      sub_mem_exposedSolSubspace (extremePoints_subset (hF_fin.mem_toFinset.mp hv)) hxF⟩)
  refine ⟨⟨⟨v₀ - xStar, sub_mem_exposedSolSubspace (extremePoints_subset hv₀) hxF⟩,
      by change v₀ - xStar + xStar ∈ P; rwa [sub_add_cancel]⟩,
    hF_fin.preimage fun x _ y _ hxy ↦ Subtype.ext (add_right_cancel hxy), (Subtype.ext <| by
      simp_rw [Submodule.coe_sum, ZeroMemClass.coe_zero, Submodule.coe_smul]
      rw [Finset.sum_congr rfl fun v hv ↦ congrArg (c v • ·) (hlift v hv)]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcm, hc1, one_smul, sub_self]
      : ∑ v ∈ hF_fin.toFinset, c v • PStar (v - xStar) = 0) ▸
      (convex_convexHull ℝ _).sum_mem hc0 hc1 fun v hv ↦ subset_convexHull ℝ _ (by
        change (PStar (v - xStar) : E) + xStar ∈ P
        rw [hlift v hv, sub_add_cancel]; exact hF_fin.mem_toFinset.mp hv)⟩

private lemma rescaled_norm_le_of_singleton_face {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E}
    (hxs : IsVertexFWTrajectory K Φ γ x s) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) {ρ w : ℕ → ℝ} {N : ℕ}
    (hρN : 0 ≤ ρ N) (hstep : ∀ k ≥ N, ρ (k + 1) • (x (k + 1) - xStar) =
      ρ k • (x k - xStar) + w k • (s k - xStar))
    (hface : ∀ k ≥ N, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ)
    (hU0 : ∀ u ∈ faceTangentVertices K Φ xStar, u = 0) {m : ℕ} (hNm : N ≤ m) :
    ‖ρ m • (x m - xStar)‖ ≤ ρ N * Metric.diam K := by
  have hconst : ρ m • (x m - xStar) = ρ N • (x N - xStar) := Nat.le_induction rfl (fun j hj ih ↦ by
    have h0 : s j - xStar = 0 := congrArg Subtype.val (hU0 ⟨s j - xStar,
      sub_mem_exposedSolSubspace (extremePoints_subset (hface j hj))
        (mem_exposedSolFace_self hxStar)⟩ (by simpa [faceTangentVertices] using hface j hj))
    rw [hstep j hj, h0, smul_zero, add_zero, ih]) m hNm
  rw [hconst, norm_smul, Real.norm_of_nonneg hρN]
  exact mul_le_mul_of_nonneg_left (vertex_dist_le_diam hK hconv hγ hxs hxStar.mem N) hρN

private lemma exists_tangential_shifted_recursion [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    {μStar : ℝ} (hμStar : IsFaceCoerciveAt K Φ xStar μStar)
    {RStar ε : ℝ} (hRStar_le : ∀ u ∈ faceTangentVertices K Φ xStar, ‖u‖ ≤ RStar) (hε : 0 ≤ ε)
    {x s z : ℕ → E} {ρ w : ℕ → ℝ} {N : ℕ}
    (hz_def : ∀ k ≥ N, z k = ρ k • (x k - xStar)) (hρ_pos : ∀ k ≥ N, 0 < ρ k)
    (hx_mem : ∀ k, x k ∈ K) (hs_lmo : ∀ k, s k ∈ lmoSet K (Φ (x k)))
    (hstep : ∀ k ≥ N, z (k + 1) = z k + w k • (s k - xStar))
    (hface : ∀ k ≥ N, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ)
    (hrem : ∀ k ≥ N,
      ‖Φ (x k) - Φ xStar - fderiv ℝ Φ xStar (x k - xStar)‖ ≤ ε * ‖x k - xStar‖) :
    let TStar := exposedSolSubspace K Φ xStar; let L := fderiv ℝ Φ xStar
    let Q_N := (1 + μStar⁻¹ * ‖L‖) * (ρ N * Metric.diam K)
    ∃ (yTilde u : ℕ → TStar),
      ‖yTilde N‖ ≤ Q_N ∧ (∀ k ≥ N, ‖z k‖ ≤ ‖yTilde k‖ + Q_N) ∧
      (∀ k ≥ N, yTilde (k + 1) = yTilde k + w k • u k) ∧
      (∀ k ≥ N, u k ∈ faceTangentVertices K Φ xStar) ∧
      (∀ k ≥ N, ∀ v ∈ faceTangentVertices K Φ xStar,
        ⟪(tangentialOp TStar L).toLinearMap (yTilde k), u k⟫_ℝ ≤
          ⟪(tangentialOp TStar L).toLinearMap (yTilde k), v⟫_ℝ +
            (2 * RStar * ε * Q_N + (2 * RStar * ε) * ‖yTilde k‖)) := by
  intro TStar L Q_N; let PStar := TStar.orthogonalProjectionOnto
  have hμ := isFaceCoerciveAt_iff.mp hμStar; let q := z N - (PStar (z N) : E)
  let d := (tangentialEquiv TStar L hμ.1 hμ.2).symm (PStar (L q))
  let yTilde : ℕ → TStar := fun k ↦ PStar (z k) + d
  let u : ℕ → TStar := fun k ↦ PStar (s k - xStar); have hxF := mem_exposedSolFace_self hxStar
  have hu_coe : ∀ k ≥ N, (u k : E) = s k - xStar := fun k hk ↦ congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨s k - xStar,
      sub_mem_exposedSolSubspace (extremePoints_subset (hface k hk)) hxF⟩)
  have hq_const : ∀ k ≥ N, z k - (PStar (z k) : E) = q := fun k hk ↦ Nat.le_induction rfl
    (fun m hm ih ↦ by rw [hstep m hm, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
                      change z m + w m • (s m - xStar) - ((PStar (z m) : E) + w m • (u m : E)) = q
                      rw [hu_coe m hm, ← ih]; abel) k hk
  have hP_le : ∀ v : E, ‖PStar v‖ ≤ ‖v‖ := fun v ↦ (PStar.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) (Submodule.orthogonalProjectionOnto_norm_le _))
  have hzN_norm : ‖z N‖ ≤ ρ N * Metric.diam K := by
    rw [hz_def N le_rfl, norm_smul, Real.norm_of_nonneg (hρ_pos N le_rfl).le]
    exact mul_le_mul_of_nonneg_left ((dist_eq_norm (x N) xStar).symm.trans_le
      (Metric.dist_le_diam_of_mem hK.isBounded (hx_mem N) hxStar.mem)) (hρ_pos N le_rfl).le
  have hq_norm : ‖q‖ ≤ ρ N * Metric.diam K := (orth_proj_sub_norm_le TStar (z N)).trans hzN_norm
  have hd_norm : ‖d‖ ≤ (μStar⁻¹ * ‖L‖) * (ρ N * Metric.diam K) :=
    mul_assoc μStar⁻¹ ‖L‖ _ ▸ (norm_tangentialEquiv_symm_le TStar L hμ.1 hμ.2 _).trans
      (mul_le_mul_of_nonneg_left ((hP_le _).trans ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hq_norm (norm_nonneg L)))) (inv_nonneg.mpr hμ.1.le))
  have hz_le_y : ∀ k ≥ N, ‖z k‖ ≤ ‖yTilde k‖ + Q_N := fun k hk ↦
    (show z k = ((yTilde k - d : TStar) : E) + q by rw [← hq_const k hk]; simp [yTilde]) ▸
      (norm_add_le _ _).trans ((add_le_add (norm_sub_le (yTilde k) d) hq_norm).trans
        (by rw [add_assoc]; exact add_le_add le_rfl ((add_le_add hd_norm le_rfl).trans_eq
          (by dsimp [Q_N]; ring))))
  have hu_mem : ∀ k ≥ N, u k ∈ faceTangentVertices K Φ xStar := fun k hk ↦ by
    change (u k : E) + xStar ∈ (exposedSolFace K Φ xStar).extremePoints ℝ
    rw [hu_coe k hk, sub_add_cancel]; exact hface k hk
  refine ⟨yTilde, u, (norm_add_le _ _).trans ((add_le_add ((hP_le _).trans hzN_norm)
      hd_norm).trans_eq (by dsimp [Q_N]; ring)), hz_le_y, fun k hk ↦ by
    dsimp [yTilde, u]; rw [hstep k hk, map_add, map_smul]; abel, hu_mem, fun k hk v hv ↦ ?_⟩
  let e_k := Φ (x k) - Φ xStar - L (x k - xStar)
  let rk := PStar (ρ k • e_k); have hρk := (hρ_pos k hk).le
  have h_id : ∀ w : TStar, ⟪(tangentialOp TStar L).toLinearMap (yTilde k) + rk, w⟫_ℝ =
      ⟪ρ k • (Φ (x k) - Φ xStar), (w : E)⟫_ℝ := fun w ↦ by
    change ⟪tangentialOp TStar L (PStar (z k) + d) + rk, w⟫_ℝ = _
    rw [inner_add_left, inner_tangentialOp_shift_eq TStar L hμ.1 hμ.2 (z := z k) (PStar (z k)) q
        (by rw [← hq_const k hk, Submodule.coe_subtype]; abel) w,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w _, ← inner_add_left,
      ← show ρ k • (Φ (x k) - Φ xStar) = L (z k) + ρ k • e_k by
        dsimp [e_k]; rw [hz_def k hk, map_smul, ← smul_add, add_sub_cancel]]
  have hor' : ⟪(tangentialOp TStar L).toLinearMap (yTilde k) + rk, u k⟫_ℝ ≤
      ⟪(tangentialOp TStar L).toLinearMap (yTilde k) + rk, v⟫_ℝ + 0 := by
    rw [add_zero, h_id (u k), h_id v, inner_smul_left, inner_smul_left, inner_sub_left,
      inner_sub_left, RCLike.conj_to_real, inner_eq_zero_of_mem_exposedSolSubspace hxStar (u k).2,
      inner_eq_zero_of_mem_exposedSolSubspace hxStar v.2, sub_zero, sub_zero]
    have hle := (mem_lmoSet_iff.mp (hs_lmo k)).2 (v + xStar)
      (lmoSet_subset K _ (exposedSolFace_def K Φ xStar ▸ extremePoints_subset hv))
    exact mul_le_mul_of_nonneg_left
      (by rw [hu_coe k hk, inner_sub_right]; rw [inner_add_right] at hle; linarith) hρk
  have hrk : ‖rk‖ ≤ ε * ‖z k‖ := (hP_le _).trans <| by
    rw [norm_smul, Real.norm_of_nonneg hρk, hz_def k hk, norm_smul, Real.norm_of_nonneg hρk]
    exact (mul_le_mul_of_nonneg_left (hrem k hk) hρk).trans_eq (by ring)
  exact (linearized_oracle_perturbation_le hRStar_le (hu_mem k hk) hv hor').trans <| by
    rw [add_zero]; exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hrk.trans
      (mul_le_mul_of_nonneg_left (hz_le_y k hk) hε)) (mul_nonneg zero_le_two
      ((norm_nonneg _).trans (hRStar_le (u k) (hu_mem k hk))))).trans_eq (by ring))

end CoreEngine

/-! ### General Schedule Rate and Uniform Last-Iterate Rate -/

section MainRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- General-schedule uniform last-iterate bound: for any admissible schedule `γ` with `γ k < 1`
for `k ≥ n`, there exists `C ≥ 0` independent of starting point and vertex tie-breaking such that
every exact vertex-returning Frank--Wolfe trajectory satisfies
$\|x_m - x^*\| \le C (W_m / \rho_m)$ for all $m > n$. -/
theorem general_schedule_last_iterate_rate {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E}
    (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {n : ℕ} (hγ_lt : ∀ k ≥ n, γ k < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s → ∀ m > n,
      ‖x m - xStar‖ ≤ C * (scheduleMaxWeight n γ m / scheduleRho n γ m) := by
  classical
  have hK_comp := isCompact_of_isPolytope hK; have hwn_pos := scheduleWeight_pos hγ hγ_lt n
  have hS := viSolutionSet_eq_singleton_of_hasFaceCoercivityAt hK.convex hmono
    (hΦ.differentiableAt hxStar.mem) hxStar hcoerc
  obtain ⟨μStar, hμStar⟩ := hasFaceCoercivityAt_iff.mp hcoerc
  obtain ⟨N₀, hN₀⟩ := exists_common_index_vertex_face_identification hK hΦ hmono hγ hS
  let TStar := exposedSolSubspace K Φ xStar; let U := faceTangentVertices K Φ xStar
  obtain ⟨hU_ne, hU_fin, h0_hull⟩ := faceTangentVertices_props hK hxStar
  by_cases hU0 : ∀ u ∈ U, u = 0
  · let N := max N₀ n; let C := Metric.diam K * (scheduleRho n γ N / scheduleWeight n γ n)
    have hC_nn : 0 ≤ C :=
      mul_nonneg Metric.diam_nonneg (div_nonneg (scheduleRho_pos hγ_lt).le hwn_pos.le)
    refine ⟨C, hC_nn, fun x s hxs m hnm ↦ ?_⟩
    rcases le_or_gt m N with hmN | hNm
    · exact general_schedule_prefix_le hK_comp hK.convex hγ hγ_lt hxStar.mem N hxs hnm hmN
    · have hrho_m : 0 < scheduleRho n γ m := scheduleRho_pos hγ_lt
      have hzm := rescaled_norm_le_of_singleton_face hK_comp hK.convex hγ hxs hxStar
        (scheduleRho_pos hγ_lt).le (fun k hk ↦ scheduleRho_smul_sub_succ (by omega)
          (hγ_lt k (by omega)) xStar ((isVertexFWTrajectory_iff.mp hxs).2.2 k))
        (fun k hk ↦ hN₀ x s hxs k (by omega)) hU0 hNm.le
      rw [norm_smul, Real.norm_of_nonneg hrho_m.le] at hzm
      exact ((le_div_iff₀' hrho_m).mpr (hzm.trans ((show scheduleRho n γ N * Metric.diam K =
          C * scheduleWeight n γ n by
          dsimp [C]; rw [mul_assoc, div_mul_cancel₀ _ hwn_pos.ne', mul_comm]) ▸
        mul_le_mul_of_nonneg_left (le_scheduleMaxWeight le_rfl hnm γ) hC_nn))).trans_eq
        (mul_div_assoc _ _ _)
  · push Not at hU0; obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hU0
    let RStar := hU_fin.toFinset.sup' (hU_fin.toFinset_nonempty.mpr hU_ne) fun u ↦ ‖u‖
    have hRStar_le : ∀ u ∈ U, ‖u‖ ≤ RStar :=
      fun u hu ↦ Finset.le_sup' (fun v : TStar ↦ ‖v‖) (hU_fin.mem_toFinset.mpr hu)
    have hRStar_pos : 0 < RStar := (norm_pos_iff.mpr hu₀_ne).trans_le (hRStar_le u₀ hu₀_mem)
    let L := fderiv ℝ Φ xStar; have hμ := isFaceCoerciveAt_iff.mp hμStar
    obtain ⟨C_w, hCw1, hCw⟩ := exists_weighted_cycling_bound hU_ne hU_fin h0_hull
      (tangentialOp TStar L).toLinearMap hμ.1 (coercive_tangentialOp TStar L hμ.2)
    let ε := (8 * C_w * RStar)⁻¹; let η := 2 * RStar * ε
    obtain ⟨δ, hδ_pos, hrem⟩ := taylor_remainder_bound_near hΦ hxStar.mem (by positivity : 0 < ε)
    obtain ⟨N₁, hN₁⟩ := exists_common_index_norm_sub_lt_generalFWTrajectory_of_unique hK_comp
      hK.convex hΦ hmono hγ hS hδ_pos
    let N := max (max N₀ N₁) n; let Q_N := (1 + μStar⁻¹ * ‖L‖) * (scheduleRho n γ N * Metric.diam K)
    have hCη_lt : C_w * η < 1 := by
      dsimp [η, ε]; field_simp [(zero_lt_one.trans_le hCw1).ne', hRStar_pos.ne']; norm_num
    let C_abs := C_w / (1 - C_w * η); let B_const := C_abs * (1 + η) * Q_N + Q_N
    let C := max (C_abs + B_const / scheduleWeight n γ n)
      (Metric.diam K * (scheduleRho n γ N / scheduleWeight n γ n))
    have hQ_nn : 0 ≤ Q_N := mul_nonneg (add_nonneg zero_le_one (mul_nonneg
      (inv_nonneg.mpr hμ.1.le) (norm_nonneg L)))
      (mul_nonneg (scheduleRho_pos hγ_lt).le Metric.diam_nonneg)
    have hC_abs_nn : 0 ≤ C_abs := div_nonneg (zero_le_one.trans hCw1) (sub_nonneg.mpr hCη_lt.le)
    have hB_nn : 0 ≤ B_const :=
      add_nonneg (mul_nonneg (mul_nonneg hC_abs_nn (by positivity)) hQ_nn) hQ_nn
    refine ⟨C, (add_nonneg hC_abs_nn (div_nonneg hB_nn hwn_pos.le)).trans (le_max_left _ _),
      fun x s hxs m hnm ↦ ?_⟩
    rcases le_or_gt m N with hmN | hNm
    · exact (general_schedule_prefix_le hK_comp hK.convex hγ hγ_lt hxStar.mem N hxs hnm
        hmN).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg
          (hwn_pos.le.trans (le_scheduleMaxWeight le_rfl hnm γ)) (scheduleRho_pos hγ_lt).le))
    · have hxs' := isVertexFWTrajectory_iff.mp hxs
      let z : ℕ → E := fun k ↦ scheduleRho n γ k • (x k - xStar)
      obtain ⟨yTilde, u, hyN_norm, hz_le_y, hy_step, hu_mem, horacle⟩ :=
        exists_tangential_shifted_recursion hK_comp hxStar hμStar hRStar_le (by positivity) (z := z)
          (N := N) (fun _ _ ↦ rfl) (fun _ _ ↦ scheduleRho_pos hγ_lt)
          (vertex_mem_K hK.convex hγ hxs) (fun k ↦ (hxs'.2.1 k).2)
          (fun k hk ↦ scheduleRho_smul_sub_succ (by omega) (hγ_lt k (by omega)) xStar (hxs'.2.2 k))
          (fun k hk ↦ hN₀ x s hxs k (by omega)) (fun k hk ↦ hrem (x k)
            (vertex_mem_K hK.convex hγ hxs k) (hN₁ x s hxs.isGeneralFWTrajectory k (by omega)))
      have hym_le : ‖yTilde m‖ ≤ C_abs * scheduleMaxWeight n γ m + C_abs * (1 + η) * Q_N :=
        (norm_le_of_state_dependent_tolerance hCw hNm (y := yTilde) (w := scheduleWeight n γ)
          (u := u) (b := η * Q_N) (η := η) (by positivity) (by positivity) hCη_lt
          (fun k hk _ ↦ hy_step k hk) (fun k hk _ ↦ hu_mem k hk)
          (fun k _ _ ↦ scheduleWeight_nn hγ hγ_lt k) (fun k hk _ ↦ horacle k hk) m hNm.le
          le_rfl).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
            (add_le_add (Finset.sup'_le _ _ fun k hk ↦ le_scheduleMaxWeight
              ((le_max_right _ n).trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2 γ)
              hyN_norm) le_rfl) (by positivity)) (sub_pos.mpr hCη_lt).le).trans_eq
            (by dsimp [C_abs]; ring))
      have hrho_m : 0 < scheduleRho n γ m := scheduleRho_pos hγ_lt
      have hW_ge := le_scheduleMaxWeight le_rfl hnm γ
      have hB_le : B_const ≤ (B_const / scheduleWeight n γ n) * scheduleMaxWeight n γ m :=
        (div_mul_cancel₀ _ hwn_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hW_ge (div_nonneg hB_nn hwn_pos.le))
      have hzm : scheduleRho n γ m * ‖x m - xStar‖ ≤
          (C_abs + B_const / scheduleWeight n γ n) * scheduleMaxWeight n γ m := by
        simpa [z, norm_smul, Real.norm_of_nonneg hrho_m.le] using
          (by have := hz_le_y m hNm.le; dsimp [B_const] at hB_le ⊢; linarith :
            ‖z m‖ ≤ (C_abs + B_const / scheduleWeight n γ n) * scheduleMaxWeight n γ m)
      exact ((le_div_iff₀' hrho_m).mpr (hzm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (hwn_pos.le.trans hW_ge)))).trans_eq (mul_div_assoc _ _ _)

private lemma scheduleMaxWeight_div_scheduleRho_reciprocal_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℕ, 1 < T →
      scheduleMaxWeight 1 (reciprocalStep α β) T /
        scheduleRho 1 (reciprocalStep α β) T ≤ K * (T : ℝ) ^ (-min α 1) := by
  obtain ⟨c₁, _, hc₁, _, hrho⟩ := exists_scheduleRho_reciprocalStep_asymp_bounds hα hαβ
  obtain ⟨C_W, hCW, hmaxW⟩ := exists_scheduleMaxWeight_reciprocalStep_bound hα hαβ
  refine ⟨2 * C_W / c₁, by positivity, fun T hT ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT.le; have hT_pos := zero_lt_one.trans_le hT1
  have hTa := Real.rpow_pos_of_pos hT_pos α
  have hnum : 1 + (T : ℝ) ^ max (α - 1) 0 ≤ 2 * (T : ℝ) ^ (-min α 1) * (T : ℝ) ^ α := by
    rw [show 1 + (T : ℝ) ^ max (α - 1) 0 =
        ((T : ℝ) ^ (-α) + (T : ℝ) ^ (max (α - 1) 0 - α)) * (T : ℝ) ^ α by
      rw [add_mul, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, neg_add_cancel,
        Real.rpow_zero, sub_add_cancel]]
    exact (mul_le_mul_of_nonneg_right (add_le_add (Real.rpow_le_rpow_of_exponent_le hT1
      (neg_le_neg (min_le_left α 1))) (Real.rpow_le_rpow_of_exponent_le hT1
      (show max (α - 1) 0 - α ≤ -min α 1 by rcases le_total α 1 with h | h <;> simp [h])))
      hTa.le).trans_eq (by ring)
  exact ((div_le_div₀ (by positivity) (hmaxW T hT) (mul_pos hc₁ hTa)
    (hrho T hT.le).1).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCW.le)
    (mul_pos hc₁ hTa).le)).trans_eq (by field_simp [hTa.ne', hc₁.ne'])

/-- Uniform last-iterate convergence rate for exact vertex-returning Frank--Wolfe trajectories
with open-loop reciprocal step sizes $\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$):
the variational inequality solution $x^*$ is unique and every trajectory satisfies
$\|x_T - x^*\| \le C_{\mathrm{FW}} T^{-\min\{\alpha, 1\}}$ for all $T \ge 1$. -/
theorem uniform_last_iterate_rate {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E}
    (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    (∀ y, GameTheory.IsVariationalInequalitySol K Φ y → y = xStar) ∧
      ∃ C_FW : ℝ, 0 ≤ C_FW ∧ ∀ x s : ℕ → E,
        IsVertexFWTrajectory K Φ (reciprocalStep α β) x s → ∀ T : ℕ, 1 ≤ T →
          ‖x T - xStar‖ ≤ C_FW * (T : ℝ) ^ (-min α 1) := by
  have hK_comp := isCompact_of_isPolytope hK; have hγ := isAdmissibleSchedule_reciprocalStep hα hαβ
  obtain ⟨C₀, hC₀, hgen⟩ := general_schedule_last_iterate_rate hK hΦ hmono hxStar hcoerc hγ
    fun _ hk ↦ reciprocalStep_lt_one hα hαβ hk
  obtain ⟨K_r, _, hrat⟩ := scheduleMaxWeight_div_scheduleRho_reciprocal_le hα hαβ
  refine ⟨fun _ hy ↦ eq_of_isVariationalInequalitySol_of_hasFaceCoercivityAt hK.convex hmono
      (hΦ.differentiableAt hxStar.mem) hxStar hcoerc hy, max (C₀ * K_r) (Metric.diam K),
    le_trans (by positivity) (le_max_left _ _), fun x s hxs T hT ↦ ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hT_gt
  · simpa using (vertex_dist_le_diam hK_comp hK.convex hγ hxs hxStar.mem 1).trans (le_max_right _ _)
  · exact ((hgen x s hxs T hT_gt).trans ((mul_le_mul_of_nonneg_left (hrat T hT_gt) hC₀).trans_eq
      (mul_assoc _ _ _).symm)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Specialization of `uniform_last_iterate_rate` for $\alpha \ge 1$, giving the optimal $O(T^{-1})$
last-iterate distance bound. -/
theorem uniform_last_iterate_rate_of_one_le {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E}
    (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {α β : ℝ} (hα : 1 ≤ α) (hαβ : α ≤ β) :
    (∀ y, GameTheory.IsVariationalInequalitySol K Φ y → y = xStar) ∧
      ∃ C_FW : ℝ, 0 ≤ C_FW ∧ ∀ x s : ℕ → E,
        IsVertexFWTrajectory K Φ (reciprocalStep α β) x s → ∀ T : ℕ, 1 ≤ T →
          ‖x T - xStar‖ ≤ C_FW * (T : ℝ)⁻¹ := by
  obtain ⟨huniq, C_FW, hC, hbound⟩ :=
    uniform_last_iterate_rate hK hΦ hmono hxStar hcoerc (zero_lt_one.trans_le hα) hαβ
  exact ⟨huniq, C_FW, hC, fun x s hxs T hT ↦
    by simpa [min_eq_right hα, Real.rpow_neg_one] using hbound x s hxs T hT⟩

end MainRates

/-! ### General Schedule Properties, Monotone Weights, and Schedule-Factor Bounds -/

section GeneralSchedules

/-- Equivalence between consecutive rescaled-weight monotonicity $w_k \le w_{k+1}$ and the
step-size ratio condition $\gamma_k / (1 + \gamma_k) \le \gamma_{k+1}$. -/
theorem scheduleWeight_nondecreasing_iff {n k : ℕ} (hnk : n ≤ k) {γ : ℕ → ℝ}
    (hγ_lt : ∀ j ≥ n, γ j < 1) (hγk : 0 ≤ γ k) :
    scheduleWeight n γ k ≤ scheduleWeight n γ (k + 1) ↔ γ k / (1 + γ k) ≤ γ (k + 1) := by
  rw [scheduleWeight_def, scheduleWeight_def, scheduleRho_succ (by omega : n ≤ k + 1),
    div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr (hγ_lt (k + 1) (by omega))), mul_assoc,
    mul_le_mul_iff_right₀ (scheduleRho_pos hγ_lt), div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- If an admissible step-size schedule satisfies eventually $\gamma_k / (1 + \gamma_k) \le
\gamma_{k+1}$, then all exact vertex Frank--Wolfe trajectories satisfy
$\|x_m - x^*\| \le C \gamma_m$ for $m \ge 1$. -/
theorem general_schedule_rate_of_eventually_nondecreasing_weights {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    (hinc : ∀ᶠ k in atTop, γ k / (1 + γ k) ≤ γ (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s → ∀ m ≥ 1,
      ‖x m - xStar‖ ≤ C * γ m := by
  have hK_comp := isCompact_of_isPolytope hK
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hγ.tendsto_zero).2 (1 / 2) (by norm_num))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hinc; let n := max N₁ N₂
  have hγ_half : ∀ k ≥ n, γ k < 1 / 2 := fun k hk ↦ hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hγ_lt : ∀ k ≥ n, γ k < 1 := fun k hk ↦ (hγ_half k hk).trans (by norm_num)
  obtain ⟨C₀, hC₀, hgen⟩ := general_schedule_last_iterate_rate hK hΦ hmono hxStar hcoerc hγ hγ_lt
  have hw_mono {j k : ℕ} (hnj : n ≤ j) (hjk : j ≤ k) :
      scheduleWeight n γ j ≤ scheduleWeight n γ k :=
    Nat.le_induction le_rfl (fun m hm ih ↦ ih.trans <| (scheduleWeight_nondecreasing_iff
      (hnj.trans hm) hγ_lt (hγ.pos m).le).mpr (hN₂ m ((le_max_right N₁ N₂).trans (hnj.trans hm))))
      _ hjk
  let C_pre := (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr n.succ_ne_zero)
    (Metric.diam K / γ ·)
  refine ⟨max (2 * C₀) C_pre, le_trans (by positivity) (le_max_left _ _), fun x s hxs m _ ↦ ?_⟩
  rcases le_or_gt m n with hmn | hnm
  · exact ((vertex_dist_le_diam hK_comp hK.convex hγ hxs hxStar.mem m).trans_eq
      (div_mul_cancel₀ _ (hγ.pos m).ne').symm).trans (mul_le_mul_of_nonneg_right ((Finset.le_sup'
        (Metric.diam K / γ ·) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
        (hγ.pos m).le)
  · have hm1 : m - 1 + 1 = m := by omega
    have hW_eq : scheduleMaxWeight n γ m = scheduleWeight n γ (m - 1) := by
      rw [scheduleMaxWeight_eq_finset_sup' hnm]
      exact le_antisymm (Finset.sup'_le _ _ fun k hk ↦ hw_mono (Finset.mem_Ico.mp hk).1
        (Nat.le_pred_of_lt (Finset.mem_Ico.mp hk).2))
        (Finset.le_sup' _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hstep_prev : γ (m - 1) ≤ 2 * γ m := by
      have h1 : γ (m - 1) ≤ γ m * (1 + γ (m - 1)) := (div_le_iff₀
        (by linarith [hγ.pos (m - 1)])).mp (by simpa [hm1] using hN₂ (m - 1) (by omega))
      nlinarith [hγ.pos (m - 1), hγ.pos m, hγ_half m hnm.le]
    exact (((hgen x s hxs m hnm).trans_eq (by rw [hW_eq, scheduleWeight_def, hm1,
        mul_div_cancel_left₀ _ (scheduleRho_pos hγ_lt (k := m)).ne'])).trans
      ((mul_le_mul_of_nonneg_left hstep_prev hC₀).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγ.pos m).le)

/-- Power-decay step-size schedule $\gamma_k = c / (k + b)^a$ ($0 < a < 1$, $0 < c \le b^a$,
$0 < b$): admissibility, eventual weight monotonicity, and $O(\gamma_m)$ uniform last-iterate
convergence rate. -/
theorem power_schedule_last_iterate_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsPolytope K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b ^ a) :
    let γ : ℕ → ℝ := fun k ↦ c / ((k : ℝ) + b) ^ a
    IsAdmissibleSchedule γ ∧ (∀ᶠ k in atTop, γ k / (1 + γ k) ≤ γ (k + 1)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s → ∀ m ≥ 1,
        ‖x m - xStar‖ ≤ C * γ m := by
  intro γ; have hbase_pos (k : ℕ) : 0 < (k : ℝ) + b := by positivity
  have hγ_bounds (k : ℕ) : 0 < γ k ∧ γ k ≤ 1 :=
    ⟨div_pos hc (Real.rpow_pos_of_pos (hbase_pos k) a),
      (div_le_one (Real.rpow_pos_of_pos (hbase_pos k) a)).mpr (hcb.trans
        (Real.rpow_le_rpow hb.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha0.le))⟩
  have hγ_adm := isAdmissibleSchedule_iff.mpr ⟨hγ_bounds, by
      simpa [γ, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop ha0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))),
    fun hsum ↦ by
      have h1 := hsum.mul_left c⁻¹
      rw [show (fun k : ℕ ↦ c⁻¹ * γ k) = fun k : ℕ ↦ 1 / |(k : ℝ) + b| ^ a from funext fun k ↦ by
        dsimp [γ]; rw [abs_of_pos (hbase_pos k)]; field_simp,
        Real.summable_one_div_nat_add_rpow] at h1; linarith⟩
  have hinc : ∀ᶠ k in atTop, γ k / (1 + γ k) ≤ γ (k + 1) := by
    have hpow_m1 : Tendsto (fun k : ℕ ↦ (a / c) * ((k : ℝ) + b) ^ (a - 1)) atTop (𝓝 0) := by
      simpa [show -(1 - a) = a - 1 by ring] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    filter_upwards [(tendsto_order.mp hpow_m1).2 1 zero_lt_one] with k hk
    let t := (k : ℝ) + b; have ht : 0 < t := hbase_pos k
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ a)
      (fun s : ℝ ↦ a * s ^ (a - 1)) (by linarith : t < t + 1)
      (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (ne_of_gt (lt_of_lt_of_le ht hs.1)))
      (fun _ hs ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (ht.trans hs.1))))
    have hinv_diff : (γ (k + 1))⁻¹ - (γ k)⁻¹ ≤ 1 := by
      rw [add_sub_cancel_left, div_one] at hslope
      have heq : (γ (k + 1))⁻¹ - (γ k)⁻¹ = c⁻¹ * ((t + 1) ^ a - t ^ a) := by
        dsimp [γ, t]; push_cast; rw [add_right_comm (k : ℝ) 1 b]; simp [div_eq_mul_inv]; ring
      exact (heq ▸ mul_le_mul_of_nonneg_left (hslope ▸ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht hξ.1.le (by linarith)) ha0.le)
        (inv_nonneg.mpr hc.le)).trans ((by dsimp [t]; ring :
          c⁻¹ * (a * t ^ (a - 1)) = a / c * ((k : ℝ) + b) ^ (a - 1)) ▸ hk.le)
    rw [show γ k / (1 + γ k) = ((γ k)⁻¹ + 1)⁻¹ by field_simp [(hγ_bounds k).1.ne']]
    exact (inv_anti₀ (inv_pos.mpr (hγ_bounds (k + 1)).1) (by linarith)).trans_eq (inv_inv _)
  exact ⟨hγ_adm, hinc,
    general_schedule_rate_of_eventually_nondecreasing_weights hK hΦ hmono hxStar hcoerc hγ_adm hinc⟩

private lemma tendsto_scheduleRho_atTop {n : ℕ} {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    (hγ_lt : ∀ k ≥ n, γ k < 1) : Tendsto (scheduleRho n γ) atTop atTop := by
  have hsum_top : Tendsto (fun m ↦ ∑ j ∈ Finset.Ico n m, γ j) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ ((tendsto_atTop.mp hγ.tendsto_sum_atTop
      (B + ∑ j ∈ Finset.range n, γ j)).and (eventually_ge_atTop n)).mono fun m ⟨hm, hnm⟩ ↦ by
      rw [Finset.sum_Ico_eq_sub _ hnm]; linarith
  have hinv_zero : Tendsto (fun m ↦ (scheduleRho n γ m)⁻¹) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (scheduleRho_pos hγ_lt).le)
      (Eventually.of_forall fun m ↦ by
        dsimp only [Function.comp_apply]
        rw [inv_scheduleRho, ← Finset.sum_neg_distrib, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hγ.le_one j))
          fun j _ ↦ by linarith [Real.add_one_le_exp (-γ j)])
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top))
  rw [show scheduleRho n γ = fun m ↦ ((scheduleRho n γ m)⁻¹)⁻¹ from funext fun _ ↦ (inv_inv _).symm]
  exact Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hinv_zero (Eventually.of_forall fun _ ↦ inv_pos.mpr (scheduleRho_pos hγ_lt))

/-- For any admissible step-size schedule `γ` with `γ k < 1` for `k ≥ n`, the normalized rate
factor $W_m / \rho_m$ converges to $0$. -/
theorem tendsto_scheduleMaxWeight_div_scheduleRho_zero {n : ℕ} {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) (hγ_lt : ∀ k ≥ n, γ k < 1) :
    Tendsto (fun m ↦ scheduleMaxWeight n γ m / scheduleRho n γ m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hγ.tendsto_zero).2 (ε / 2) (half_pos hε))
  let K₁ := max K₀ n; let M_pre := ∑ k ∈ Finset.Ico n K₁, scheduleWeight n γ k
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_scheduleRho_atTop hγ hγ_lt) ((M_pre + 1) / (ε / 2)))
  refine ⟨max (K₁ + 1) K₂, fun m hm ↦ ?_⟩
  have hnm : n < m := (le_max_right K₀ n).trans_lt (by omega)
  have hrho_m : 0 < scheduleRho n γ m := scheduleRho_pos hγ_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ((scheduleWeight_nn hγ hγ_lt n).trans
      (le_scheduleMaxWeight le_rfl hnm γ)) hrho_m.le), div_lt_iff₀ hrho_m,
    scheduleMaxWeight_eq_finset_sup' hnm, Finset.sup'_lt_iff (Finset.nonempty_Ico.mpr hnm)]
  intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hnk, hkm⟩
  rcases lt_or_ge k K₁ with hk1 | hk1
  · have := Finset.single_le_sum (fun j _ ↦ scheduleWeight_nn hγ hγ_lt j)
      (Finset.mem_Ico.mpr ⟨hnk, hk1⟩)
    have := (div_le_iff₀' (half_pos hε)).mp (hK₂ m ((le_max_right _ _).trans hm))
    linarith [mul_pos (half_pos hε) hrho_m]
  · exact (scheduleWeight_def n γ k ▸ mul_le_mul (scheduleRho_mono_of_lt_one hγ.pos hγ_lt
      (by omega) hkm) (hK₀ k ((le_max_left K₀ n).trans hk1)).le (hγ.pos k).le hrho_m.le).trans_lt
      (by linarith [mul_pos hε hrho_m])

/-- Two-iterate matching upper bound: whenever the rescaled weights `scheduleWeight n γ` are
eventually nondecreasing or eventually nonincreasing, consecutive iterates obey
$\max\{\|x_k - x^*\|, \|x_{k+1} - x^*\|\} \le C \max\{\gamma_k, \rho_k^{-1}\}$ eventually. -/
theorem two_step_max_le_scheduleRateFactor_of_monotone_weights {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {n : ℕ} (hγ_lt : ∀ k ≥ n, γ k < 1)
    (hmon : (∀ᶠ k in atTop, scheduleWeight n γ k ≤ scheduleWeight n γ (k + 1)) ∨
      (∀ᶠ k in atTop, scheduleWeight n γ (k + 1) ≤ scheduleWeight n γ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s →
      max ‖x k - xStar‖ ‖x (k + 1) - xStar‖ ≤ C * scheduleRateFactor n γ k := by
  obtain ⟨C₀, hC₀, hgen⟩ := general_schedule_last_iterate_rate hK hΦ hmono hxStar hcoerc hγ hγ_lt
  have hM_nn := scheduleWeight_nn hγ hγ_lt
  have htwo (k) (hkn : n < k) (x s : ℕ → E) (hxs : IsVertexFWTrajectory K Φ γ x s) :
      max ‖x k - xStar‖ ‖x (k + 1) - xStar‖ ≤
        C₀ * (scheduleMaxWeight n γ (k + 1) / scheduleRho n γ k) := max_le
    ((hgen x s hxs k hkn).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((scheduleMaxWeight_le_iff (by omega)).mpr fun j hnj hjk ↦ le_scheduleMaxWeight hnj
        (Nat.lt_succ_of_lt hjk) γ) (scheduleRho_pos hγ_lt).le) hC₀))
    ((hgen x s hxs (k + 1) (by omega)).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      ((hM_nn n).trans (le_scheduleMaxWeight le_rfl (by omega : n < k + 1) γ))
      (scheduleRho_pos hγ_lt) (scheduleRho_mono_of_lt_one hγ.pos hγ_lt hkn.le (Nat.le_succ k)))
      hC₀))
  rcases hmon with hinc | hdec
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hinc
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((tendsto_order.mp hγ.tendsto_zero).2 (1 / 2) (by norm_num))
    let N₀ := max N₁ n; have hwN₀ := scheduleWeight_pos hγ hγ_lt N₀
    have hw_mono {j k : ℕ} (hNj : N₀ ≤ j) (hjk : j ≤ k) :
        scheduleWeight n γ j ≤ scheduleWeight n γ k := Nat.le_induction le_rfl (fun m hm ih ↦
      ih.trans (hN₁ m ((le_max_left N₁ n).trans (hNj.trans hm)))) _ hjk
    let M_pre := ∑ i ∈ Finset.Ico n N₀, scheduleWeight n γ i
    let K_w := 1 + M_pre / scheduleWeight n γ N₀
    have hM_pre : 0 ≤ M_pre := Finset.sum_nonneg fun i _ ↦ hM_nn i
    have hKw_nn : 0 ≤ K_w := add_nonneg zero_le_one (div_nonneg hM_pre hwN₀.le)
    refine ⟨2 * C₀ * K_w, by positivity,
      eventually_atTop.mpr ⟨max (N₀ + 1) N₂, fun k hk x s hxs ↦ ?_⟩⟩
    have hnk : n < k := by dsimp [N₀] at hk; omega
    have hW_le : scheduleMaxWeight n γ (k + 1) ≤ K_w * scheduleWeight n γ k :=
      (scheduleMaxWeight_le_iff (by omega)).mpr fun j hnj hjk ↦ by
        have hwk_ge := hw_mono le_rfl ((Nat.le_succ N₀).trans ((le_max_left _ _).trans hk))
        rcases lt_or_ge j N₀ with hjN | hjN
        · have h2 : M_pre ≤ (M_pre / scheduleWeight n γ N₀) * scheduleWeight n γ k :=
            (div_mul_cancel₀ _ hwN₀.ne').symm.trans_le
              (mul_le_mul_of_nonneg_left hwk_ge (div_nonneg hM_pre hwN₀.le))
          dsimp [K_w]; rw [add_mul, one_mul]; linarith [Finset.single_le_sum (fun i _ ↦ hM_nn i)
            (Finset.mem_Ico.mpr ⟨hnj, hjN⟩), hwN₀.le.trans hwk_ge]
        · exact (hw_mono hjN (Nat.le_of_lt_succ hjk)).trans (le_mul_of_one_le_left
            (hwN₀.le.trans hwk_ge) (by dsimp [K_w]; linarith [div_nonneg hM_pre hwN₀.le]))
    have hwk_div : scheduleWeight n γ k / scheduleRho n γ k ≤ 2 * γ k := by
      rw [scheduleWeight_def, scheduleRho_succ hnk.le,
        show scheduleRho n γ k / (1 - γ k) * γ k / scheduleRho n γ k = γ k / (1 - γ k) by
          field_simp [(scheduleRho_pos hγ_lt (k := k)).ne', (sub_pos.mpr (hγ_lt k hnk.le)).ne'],
        div_le_iff₀ (sub_pos.mpr (hγ_lt k hnk.le))]
      nlinarith [(hN₂ k ((le_max_right _ _).trans hk)).le, hγ.pos k]
    exact ((htwo k hnk x s hxs).trans ((mul_le_mul_of_nonneg_left (((div_le_div_of_nonneg_right
        hW_le (scheduleRho_pos hγ_lt).le).trans_eq (mul_div_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left hwk_div hKw_nn)) hC₀).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_left (scheduleRateFactor_def n γ k ▸ le_max_left _ _) (by positivity))
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdec; let N₀ := max N₁ n
    have hw_anti {j k : ℕ} (hNj : N₀ ≤ j) (hjk : j ≤ k) :
        scheduleWeight n γ k ≤ scheduleWeight n γ j := Nat.le_induction le_rfl (fun m hm ih ↦
      (hN₁ m ((le_max_left N₁ n).trans (hNj.trans hm))).trans ih) _ hjk
    let M₂ := scheduleWeight n γ N₀ + ∑ i ∈ Finset.Ico n N₀, scheduleWeight n γ i
    have hM₂ : 0 ≤ M₂ := add_nonneg (hM_nn N₀) (Finset.sum_nonneg fun i _ ↦ hM_nn i)
    refine ⟨C₀ * M₂, mul_nonneg hC₀ hM₂, eventually_atTop.mpr ⟨n + 1, fun k hk x s hxs ↦ ?_⟩⟩
    have hW_le : scheduleMaxWeight n γ (k + 1) ≤ M₂ :=
      (scheduleMaxWeight_le_iff (by omega)).mpr fun j hnj _ ↦ if hjN : j < N₀ then
        (Finset.single_le_sum (fun i _ ↦ hM_nn i) (Finset.mem_Ico.mpr ⟨hnj, hjN⟩)).trans
          (le_add_of_nonneg_left (hM_nn N₀))
      else (hw_anti le_rfl (not_lt.mp hjN)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hM_nn i))
    exact ((htwo k hk x s hxs).trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW_le
      (scheduleRho_pos hγ_lt).le) hC₀).trans_eq (by rw [div_eq_mul_inv]; ring))).trans
      (mul_le_mul_of_nonneg_left (scheduleRateFactor_def n γ k ▸ le_max_right _ _)
        (mul_nonneg hC₀ hM₂))

/-- Telescoping identity $\rho_m = 1 + \sum_{k=n}^{m-1} w_k$ for $n \le m$. -/
theorem scheduleRho_eq_one_add_sum_scheduleWeight {n m : ℕ} (hnm : n ≤ m) {γ : ℕ → ℝ}
    (hγ_lt : ∀ k ≥ n, γ k < 1) :
    scheduleRho n γ m = 1 + ∑ k ∈ Finset.Ico n m, scheduleWeight n γ k := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← add_assoc, ← ih, scheduleWeight_def, scheduleRho_succ hk]
    field_simp [(sub_pos.mpr (hγ_lt k hk)).ne']; ring

/-- Finite-horizon lower bound $(1 - \rho_m^{-1}) / (m - n) \le W_m / \rho_m$ for $m > n$. -/
theorem scheduleMaxWeight_div_scheduleRho_lower_bound {n m : ℕ} (hnm : n < m) {γ : ℕ → ℝ}
    (hγ_lt : ∀ k ≥ n, γ k < 1) :
    (1 - (scheduleRho n γ m)⁻¹) / ((m : ℝ) - (n : ℝ)) ≤
      scheduleMaxWeight n γ m / scheduleRho n γ m := by
  have hrho_pos := scheduleRho_pos hγ_lt (n := n) (k := m) (γ := γ)
  have h2 : ∑ k ∈ Finset.Ico n m, scheduleWeight n γ k ≤
      ((m : ℝ) - (n : ℝ)) * scheduleMaxWeight n γ m := by
    simpa [Nat.cast_sub hnm.le] using (Finset.sum_le_sum fun k hk ↦
      le_scheduleMaxWeight (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 γ).trans_eq
      (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hnm.le])
  rw [div_le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hnm)) hrho_pos, sub_mul, one_mul,
    inv_mul_cancel₀ hrho_pos.ne']
  linarith [scheduleRho_eq_one_add_sum_scheduleWeight hnm.le hγ_lt]

/-- Asymptotic $\liminf_{m \to \infty} m (W_m / \rho_m) \ge 1$ bound for any admissible schedule:
for every $\varepsilon > 0$, eventually $1 - \varepsilon \le m (W_m / \rho_m)$. -/
theorem eventually_mul_scheduleMaxWeight_div_scheduleRho_ge {n : ℕ} {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) (hγ_lt : ∀ k ≥ n, γ k < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 - ε ≤ (m : ℝ) * (scheduleMaxWeight n γ m / scheduleRho n γ m) := by
  have hinv_lim : Tendsto (fun m : ℕ ↦ (1 - (n : ℝ) / (m : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
      (x := (n : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hrat_one : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) - (n : ℝ))) atTop (𝓝 1) :=
    hinv_lim.congr' ((eventually_ge_atTop (n + 1)).mono fun m hm ↦ by
      field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < m).ne'])
  have hprod : Tendsto (fun m : ℕ ↦
      ((m : ℝ) / ((m : ℝ) - (n : ℝ))) * (1 - (scheduleRho n γ m)⁻¹)) atTop (𝓝 1) := by
    simpa using hrat_one.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_scheduleRho_atTop hγ hγ_lt)))
  filter_upwards [(tendsto_order.mp hprod).1 (1 - ε) (by linarith),
    eventually_ge_atTop (n + 1)] with m hm_gt hmn
  exact hm_gt.le.trans ((by ring : ((m : ℝ) / ((m : ℝ) - (n : ℝ))) * (1 - (scheduleRho n γ m)⁻¹) =
    (m : ℝ) * ((1 - (scheduleRho n γ m)⁻¹) / ((m : ℝ) - (n : ℝ)))) ▸
      mul_le_mul_of_nonneg_left (scheduleMaxWeight_div_scheduleRho_lower_bound hmn hγ_lt)
        (Nat.cast_nonneg m))

end GeneralSchedules

/-! ### Affine Mappings and Harmonic Steps -/

section AffineHarmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Direct proof of the $O(T^{-1})$ last-iterate rate for monotone affine operators
$\Phi(x) = L x + a$ and harmonic steps $\gamma_k = 1 / (k + 1)$, using only the exact unit-step
($W = 1$, $B = 0$) perceptron cycling bound. -/
theorem affine_harmonic_last_iterate_rate {K : Set E} (hK : Convex.IsPolytope K)
    (L : E →L[ℝ] E) (a : E) (hmono : GameTheory.IsMonotoneOperatorOn K (fun x ↦ L x + a))
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K (fun x ↦ L x + a) xStar)
    (hcoerc : HasFaceCoercivityAt K (fun x ↦ L x + a) xStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x s : ℕ → E,
      IsVertexFWTrajectory K (fun x ↦ L x + a) (reciprocalStep 1 1) x s → ∀ T : ℕ, 1 ≤ T →
        ‖x T - xStar‖ ≤ C * (T : ℝ)⁻¹ := by
  classical
  let Φ : E → E := fun x ↦ L x + a; have hK_comp := isCompact_of_isPolytope hK
  have hΦ : IsContDiffNear K Φ := isContDiffNear_iff.mpr
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, (L.contDiff.add contDiff_const).contDiffOn⟩
  have hfderiv : fderiv ℝ Φ xStar = L :=
    add_zero L ▸ ((L.hasFDerivAt (x := xStar)).add (hasFDerivAt_const a xStar)).fderiv
  have hγ := isAdmissibleSchedule_reciprocalStep zero_lt_one le_rfl
  obtain ⟨μStar, hμStar⟩ := hasFaceCoercivityAt_iff.mp hcoerc
  obtain ⟨k₀, hk₀⟩ := exists_common_index_vertex_face_identification hK hΦ hmono hγ
    (viSolutionSet_eq_singleton_of_hasFaceCoercivityAt hK.convex hmono
      (hΦ.differentiableAt hxStar.mem) hxStar hcoerc)
  let N := max k₀ 1; have hN1 : 1 ≤ N := le_max_right k₀ 1
  let TStar := exposedSolSubspace K Φ xStar; let U := faceTangentVertices K Φ xStar
  obtain ⟨hU_ne, hU_fin, h0_hull⟩ := faceTangentVertices_props hK hxStar
  have hprefix {x s : ℕ → E} (hxs : IsVertexFWTrajectory K Φ (reciprocalStep 1 1) x s)
      {T} (hT1 : 1 ≤ T) (hTN : T ≤ N) : ‖x T - xStar‖ ≤ (N : ℝ) * Metric.diam K * (T : ℝ)⁻¹ :=
    (vertex_dist_le_diam hK_comp hK.convex hγ hxs hxStar.mem T).trans ((le_mul_of_one_le_right
      Metric.diam_nonneg ((one_le_div (Nat.cast_pos.mpr hT1)).mpr (Nat.cast_le.mpr hTN))).trans_eq
      (by ring))
  have hstep1 {x s : ℕ → E} (hxs : IsVertexFWTrajectory K Φ (reciprocalStep 1 1) x s) {k}
      (hk : N ≤ k) : gammaRho 1 1 (k + 1) • (x (k + 1) - xStar) =
        gammaRho 1 1 k • (x k - xStar) + (1 : ℝ) • (s k - xStar) := by
    simpa [gammaWeight_one_one (hN1.trans hk)] using gammaRho_smul_sub_succ zero_lt_one le_rfl
      (hN1.trans hk) xStar ((isVertexFWTrajectory_iff.mp hxs).2.2 k)
  by_cases hU0 : ∀ u ∈ U, u = 0
  · refine ⟨(N : ℝ) * Metric.diam K, by positivity, fun x s hxs T hT ↦ ?_⟩
    rcases le_or_gt T N with hTN | hNT
    · exact hprefix hxs hT hTN
    · have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
      have hzm := rescaled_norm_le_of_singleton_face hK_comp hK.convex hγ hxs hxStar
        (w := fun _ ↦ 1) (gammaRho_pos zero_lt_one le_rfl hN1).le (fun _ hk ↦ hstep1 hxs hk)
        (fun k hk ↦ hk₀ x s hxs k ((le_max_left k₀ 1).trans hk)) hU0 hNT.le
      rw [gammaRho_one_one hT, gammaRho_one_one hN1, norm_smul,
        Real.norm_of_nonneg hT_pos.le] at hzm
      exact (le_mul_inv_iff₀ hT_pos).mpr ((mul_comm _ _).trans_le hzm)
  · let RStar := hU_fin.toFinset.sup' (hU_fin.toFinset_nonempty.mpr hU_ne) fun u ↦ ‖u‖
    obtain ⟨C_w, hCw1, hCw⟩ := exists_weighted_cycling_bound hU_ne hU_fin h0_hull
      (tangentialOp TStar L).toLinearMap (isFaceCoerciveAt_iff.mp hμStar).1
      (coercive_tangentialOp TStar L (hfderiv ▸ (isFaceCoerciveAt_iff.mp hμStar).2))
    let Q_N := (1 + μStar⁻¹ * ‖L‖) * (gammaRho 1 1 N * Metric.diam K)
    let C := max (C_w * (1 + Q_N) + Q_N) ((N : ℝ) * Metric.diam K)
    refine ⟨C, le_trans (by positivity) (le_max_right _ _), fun x s hxs T hT ↦ ?_⟩
    rcases le_or_gt T N with hTN | hNT
    · exact (hprefix hxs hT hTN).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (Nat.cast_nonneg T)))
    · have hxs' := isVertexFWTrajectory_iff.mp hxs
      let z : ℕ → E := fun k ↦ gammaRho 1 1 k • (x k - xStar)
      obtain ⟨yTilde, u, hyN_norm, hz_le_y, hy_step, hu_mem, horacle⟩ :=
        exists_tangential_shifted_recursion hK_comp hxStar hμStar (RStar := RStar)
          (fun _ hu ↦ Finset.le_sup' (fun v : TStar ↦ ‖v‖) (hU_fin.mem_toFinset.mpr hu)) le_rfl
          (z := z) (w := fun _ ↦ 1) (fun _ _ ↦ rfl)
          (fun k hk ↦ gammaRho_pos zero_lt_one le_rfl (hN1.trans hk))
          (vertex_mem_K hK.convex hγ hxs) (fun k ↦ (hxs'.2.1 k).2) (fun _ hk ↦ hstep1 hxs hk)
          (fun k hk ↦ hk₀ x s hxs k ((le_max_left k₀ 1).trans hk)) (fun k _ ↦ by simp [Φ, hfderiv])
      rw [hfderiv] at hyN_norm hz_le_y horacle
      have hcy := (hCw (T - N) 1 0 (fun j ↦ yTilde (N + j)) (fun _ ↦ 1) (fun j ↦ u (N + j))
        zero_le_one le_rfl (fun j _ ↦ by rw [← Nat.add_assoc, hy_step _ (by omega), one_smul])
        (fun j _ ↦ hu_mem _ (by omega)) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
        (fun j _ v hv ↦ by simpa using horacle (N + j) (Nat.le_add_right N j) v hv)
        (T - N) le_rfl).trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl hyN_norm) le_rfl) (zero_le_one.trans hCw1))
      rw [Nat.add_sub_of_le hNT.le, add_zero] at hcy
      have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
      have hz_T : (T : ℝ) * ‖x T - xStar‖ ≤ C := by
        simpa only [z, gammaRho_one_one hT, norm_smul, Real.norm_of_nonneg hT_pos.le] using
          (((by linarith [hz_le_y T hNT.le] : ‖z T‖ ≤ C_w * (1 + Q_N) + Q_N).trans
            (le_max_left _ _)) : ‖z T‖ ≤ C)
      exact (le_mul_inv_iff₀ hT_pos).mpr ((mul_comm _ _).trans_le hz_T)

end AffineHarmonic

/-! ### Frank--Wolfe Gap, Dual Gap, and Squared Distance Rates -/

section GapRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear distance control on the Frank--Wolfe gap: for Lipschitz $\Phi$ with constant $L$ on
compact $K$ and VI solution $x^*$, $V(x) \le (L\,\mathrm{diam}(K) + \|\Phi(x^*)\|) \|x - x^*\|$
for every $x \in K$. -/
theorem fwGap_le_mul_norm_sub {K : Set E} (hK : IsCompact K) {Φ : E → E} {L : ℝ≥0}
    (hlip : LipschitzOnWith L Φ K) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) {x : E} (hx : x ∈ K) :
    fwGap K Φ x ≤ ((L : ℝ) * Metric.diam K + ‖Φ xStar‖) * ‖x - xStar‖ := by
  refine (fwGap_le_iff hK ⟨xStar, hxStar.mem⟩ Φ).mpr fun s hs ↦ ?_
  rw [show ⟪Φ x, x - s⟫_ℝ = ⟪Φ x - Φ xStar, x - s⟫_ℝ + ⟪Φ xStar, x - xStar⟫_ℝ -
    ⟪Φ xStar, s - xStar⟫_ℝ by simp only [inner_sub_left, inner_sub_right]; ring]
  linarith [(real_inner_le_norm (Φ x - Φ xStar) (x - s)).trans ((mul_le_mul
    (by simpa [dist_eq_norm] using hlip.dist_le_mul x hx xStar hxStar.mem)
    ((dist_eq_norm x s).symm.trans_le (Metric.dist_le_diam_of_mem hK.isBounded hx hs))
    (norm_nonneg _) (by positivity)).trans_eq (mul_right_comm _ _ _)),
    real_inner_le_norm (Φ xStar) (x - xStar), hxStar.inner_nonneg hs]

private lemma inner_sol_le_inv_scheduleRho [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) {Φ : E → E} (hΦ : IsContDiffNear K Φ)
    (hmono : GameTheory.IsMonotoneOperatorOn K Φ) {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {n : ℕ} (hγ_lt : ∀ k ≥ n, γ k < 1) :
    ∃ B_lin : ℝ, 0 ≤ B_lin ∧ ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s → ∀ m ≥ n,
      ⟪Φ xStar, x m - xStar⟫_ℝ ≤ B_lin * (scheduleRho n γ m)⁻¹ := by
  have hK_comp := isCompact_of_isPolytope hK
  obtain ⟨N₀, hN₀⟩ := exists_common_index_vertex_face_identification hK hΦ hmono hγ
    (viSolutionSet_eq_singleton_of_hasFaceCoercivityAt hK.convex hmono
      (hΦ.differentiableAt hxStar.mem) hxStar hcoerc)
  let N := max N₀ n; let B_lin := scheduleRho n γ N * ‖Φ xStar‖ * Metric.diam K
  refine ⟨B_lin, mul_nonneg (mul_nonneg (scheduleRho_pos hγ_lt).le (norm_nonneg _))
    Metric.diam_nonneg, fun x s hxs m hnm ↦ ?_⟩
  have hrho_m : 0 < scheduleRho n γ m := scheduleRho_pos hγ_lt
  have hdiam (k) : ⟪Φ xStar, x k - xStar⟫_ℝ ≤ ‖Φ xStar‖ * Metric.diam K :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (vertex_dist_le_diam hK_comp hK.convex hγ hxs hxStar.mem k) (norm_nonneg _))
  rcases le_or_gt m N with hmN | hNm
  · exact (le_mul_inv_iff₀ hrho_m).mpr ((mul_le_mul (hdiam m) (scheduleRho_mono_of_lt_one hγ.pos
      hγ_lt hnm hmN) hrho_m.le (mul_nonneg (norm_nonneg _) Metric.diam_nonneg)).trans_eq
      (by dsimp [B_lin]; ring))
  · have hconst : scheduleRho n γ m * ⟪Φ xStar, x m - xStar⟫_ℝ =
        scheduleRho n γ N * ⟪Φ xStar, x N - xStar⟫_ℝ := Nat.le_induction rfl (fun j hj ih ↦ by
      rw [← ih, ← scheduleRho_succ_mul_one_sub ((le_max_right N₀ n).trans hj)
          (hγ_lt j ((le_max_right N₀ n).trans hj)), mul_assoc,
        (isVertexFWTrajectory_iff.mp hxs).2.2 j, show x j + γ j • (s j - x j) - xStar =
          (1 - γ j) • (x j - xStar) + γ j • (s j - xStar) by module,
        inner_add_right, inner_smul_right, inner_smul_right, inner_eq_zero_of_mem_exposedSolFace
          hxStar (extremePoints_subset (hN₀ x s hxs j ((le_max_left N₀ n).trans hj))),
        mul_zero, add_zero]) m hNm.le
    exact (le_mul_inv_iff₀ hrho_m).mpr ((mul_comm _ _).trans_le (hconst.trans_le
      ((mul_le_mul_of_nonneg_left (hdiam N) (scheduleRho_pos hγ_lt).le).trans_eq
        (by dsimp [B_lin]; ring))))

/-- General-schedule Frank--Wolfe gap and dual VI gap decay bounds: for $m > n$,
$V(x_m) \le C_V (W_m / \rho_m)$ and $G(x_m) \le C_G (\rho_m^{-1} + (W_m / \rho_m)^2)$. -/
theorem general_schedule_gap_rates [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsPolytope K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {n : ℕ} (hγ_lt : ∀ k ≥ n, γ k < 1) :
    ∃ C_V C_G : ℝ, 0 ≤ C_V ∧ 0 ≤ C_G ∧ ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s → ∀ m > n,
      fwGap K Φ (x m) ≤ C_V * (scheduleMaxWeight n γ m / scheduleRho n γ m) ∧
        dualGap K Φ (x m) ≤
          C_G * ((scheduleRho n γ m)⁻¹ + (scheduleMaxWeight n γ m / scheduleRho n γ m) ^ 2) := by
  have hK_comp := isCompact_of_isPolytope hK
  obtain ⟨L, hlip⟩ := hΦ.exists_lipschitzOnWith hK_comp hK.convex
  obtain ⟨lam, hlam, _, hdual⟩ :=
    exists_radial_quadratic_growth_and_dualGap_le hK hΦ hmono hxStar hcoerc
  obtain ⟨C, hC, hdist⟩ := general_schedule_last_iterate_rate hK hΦ hmono hxStar hcoerc hγ hγ_lt
  obtain ⟨B_lin, hB_lin, hlin⟩ := inner_sol_le_inv_scheduleRho hK hΦ hmono hxStar hcoerc hγ hγ_lt
  let C_V := ((L : ℝ) * Metric.diam K + ‖Φ xStar‖) * C
  let C_G := max B_lin ((L : ℝ) ^ 2 / (4 * lam) * C ^ 2)
  refine ⟨C_V, C_G, by positivity, hB_lin.trans (le_max_left _ _), fun x s hxs m hnm ↦ ?_⟩
  have hxm_K := vertex_mem_K hK.convex hγ hxs m; have hd_m := hdist x s hxs m hnm
  refine ⟨(fwGap_le_mul_norm_sub hK_comp hlip hxStar hxm_K).trans
      ((mul_le_mul_of_nonneg_left hd_m (by positivity)).trans_eq (by dsimp [C_V]; ring)),
    ((show dualGap K Φ (x m) ≤ B_lin * (scheduleRho n γ m)⁻¹ +
        ((L : ℝ) ^ 2 / (4 * lam) * C ^ 2) * (scheduleMaxWeight n γ m / scheduleRho n γ m) ^ 2 by
        linarith [(hdual L hlip (x m) hxm_K).2, hlin x s hxs m hnm.le, mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) hd_m 2).trans_eq (by ring) :
            ‖x m - xStar‖ ^ 2 ≤ C ^ 2 * (scheduleMaxWeight n γ m / scheduleRho n γ m) ^ 2)
          (by positivity : 0 ≤ (L : ℝ) ^ 2 / (4 * lam))]).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (inv_nonneg.mpr (scheduleRho_pos hγ_lt (n := n) (k := m) (γ := γ)).le))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))).trans_eq (by ring)⟩

/-- Frank--Wolfe gap, dual VI gap, and squared distance rates for open-loop reciprocal steps
$\gamma_k = \alpha / (k + \beta)$ ($0 < \alpha \le \beta$): with $r = \min\{\alpha, 1\}$ and
$s = \min\{\alpha, 2\}$, $V(x_k) = O(k^{-r})$, $G(x_k) = O(k^{-s})$, and
$\|x_k - x^*\|^2 = O(k^{-2r})$ uniformly for $k \ge 1$. -/
theorem gap_and_sq_dist_rates [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsPolytope K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {xStar : E} (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hcoerc : HasFaceCoercivityAt K Φ xStar) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C_V C_G C_D : ℝ, 0 ≤ C_V ∧ 0 ≤ C_G ∧ 0 ≤ C_D ∧
      ∀ x sv : ℕ → E, IsVertexFWTrajectory K Φ (reciprocalStep α β) x sv → ∀ k : ℕ, 1 ≤ k →
        fwGap K Φ (x k) ≤ C_V * (k : ℝ) ^ (-min α 1) ∧
          dualGap K Φ (x k) ≤ C_G * (k : ℝ) ^ (-min α 2) ∧
          ‖x k - xStar‖ ^ 2 ≤ C_D * (k : ℝ) ^ (-(2 * min α 1)) := by
  have hK_comp := isCompact_of_isPolytope hK; have hγ := isAdmissibleSchedule_reciprocalStep hα hαβ
  have hγ_lt : ∀ m ≥ 1, reciprocalStep α β m < 1 := fun _ h ↦ reciprocalStep_lt_one hα hαβ h
  obtain ⟨L, hlip⟩ := hΦ.exists_lipschitzOnWith hK_comp hK.convex
  obtain ⟨_, C_FW, hCFW, hrate⟩ := uniform_last_iterate_rate hK hΦ hmono hxStar hcoerc hα hαβ
  obtain ⟨_, C_G0, _, hCG0, hgen_gap⟩ :=
    general_schedule_gap_rates hK hΦ hmono hxStar hcoerc hγ hγ_lt
  obtain ⟨c₁, _, hc₁, _, hrho⟩ := exists_scheduleRho_reciprocalStep_asymp_bounds hα hαβ
  obtain ⟨K_r, _, hrat⟩ := scheduleMaxWeight_div_scheduleRho_reciprocal_le hα hαβ
  let C_V := ((L : ℝ) * Metric.diam K + ‖Φ xStar‖) * C_FW
  let C_G := max (C_G0 * (c₁⁻¹ + K_r ^ 2)) C_V
  refine ⟨C_V, C_G, C_FW ^ 2, mul_nonneg (by positivity) hCFW,
    le_max_of_le_left (mul_nonneg hCG0 (by positivity)), sq_nonneg _, fun x sv hxs k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk_pos := zero_lt_one.trans_le hk1
  have hxk_K := vertex_mem_K hK.convex hγ hxs k; have hd_k := hrate x sv hxs k hk
  have hp_sq (A : ℝ) : (A * (k : ℝ) ^ (-min α 1)) ^ 2 = A ^ 2 * (k : ℝ) ^ (-(2 * min α 1)) := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hk_pos.le]; congr 2; push_cast; ring
  have hV : fwGap K Φ (x k) ≤ C_V * (k : ℝ) ^ (-min α 1) :=
    (fwGap_le_mul_norm_sub hK_comp hlip hxStar hxk_K).trans
      ((mul_le_mul_of_nonneg_left hd_k (by positivity)).trans_eq (by dsimp [C_V]; ring))
  refine ⟨hV, ?_, (pow_le_pow_left₀ (norm_nonneg _) hd_k 2).trans_eq (hp_sq C_FW)⟩
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · have h1 := (dualGap_le_fwGap hK_comp ⟨xStar, hxStar.mem⟩ hΦ.continuousOn hmono hxk_K).trans hV
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1 ⊢; exact h1.trans (le_max_right _ _)
  · have hrho_inv : (scheduleRho 1 (reciprocalStep α β) k)⁻¹ ≤ c₁⁻¹ * (k : ℝ) ^ (-min α 2) :=
      ((inv_anti₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos α)) (hrho k hk).1).trans_eq
        (by rw [mul_inv, ← Real.rpow_neg hk_pos.le])).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg (min_le_left α 2))) (by positivity))
    have hW_sq : (scheduleMaxWeight 1 (reciprocalStep α β) k /
        scheduleRho 1 (reciprocalStep α β) k) ^ 2 ≤ K_r ^ 2 * (k : ℝ) ^ (-min α 2) :=
      ((pow_le_pow_left₀ (div_nonneg ((scheduleWeight_nn hγ hγ_lt 1).trans
          (le_scheduleMaxWeight le_rfl hk_gt _)) (scheduleRho_pos hγ_lt).le)
        (hrat k hk_gt) 2).trans_eq (hp_sq K_r)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg (by
            rcases le_total α 1 with h1 | h1
            · simp [h1, h1.trans one_le_two]; linarith
            · simp [h1]))) (sq_nonneg K_r))
    exact ((hgen_gap x sv hxs k hk_gt).2.trans ((mul_le_mul_of_nonneg_left
      (add_le_add hrho_inv hW_sq) hCG0).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _))

end GapRates

/-! ### Nonsymmetric Boundary-Solution Witness (Joint Non-Vacuity Check) -/

section RoadmapWitness

/-- Unit square $[0, 1]^2 \subset \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
def roadmapPolytope : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `roadmapPolytope`. -/
theorem roadmapPolytope_def : roadmapPolytope =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `roadmapPolytope`. -/
@[simp, grind =] theorem mem_roadmapPolytope_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ roadmapPolytope ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Nonsymmetric planar operator $\Phi(\xi, \eta) = (\xi - \frac{1}{2} + 2\eta,\
-2(\xi - \frac{1}{2}) + \eta + \frac{2}{5})$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def roadmapOp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 - 1 / 2 + 2 * p 1, -2 * (p 0 - 1 / 2) + p 1 + 2 / 5]

/-- Definitional equality for `roadmapOp`. -/
theorem roadmapOp_def (p : EuclideanSpace ℝ (Fin 2)) :
    roadmapOp p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![p 0 - 1 / 2 + 2 * p 1, -2 * (p 0 - 1 / 2) + p 1 + 2 / 5] := by rfl

/-- First coordinate of `roadmapOp`. -/
@[simp] theorem roadmapOp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    roadmapOp p 0 = p 0 - 1 / 2 + 2 * p 1 := by simp [roadmapOp]

/-- Second coordinate of `roadmapOp`. -/
@[simp] theorem roadmapOp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    roadmapOp p 1 = -2 * (p 0 - 1 / 2) + p 1 + 2 / 5 := by simp [roadmapOp]

/-- Boundary solution $x^* = (\frac{1}{2}, 0)$ on $[0, 1]^2$. -/
noncomputable def roadmapSol : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]

/-- Definitional equality for `roadmapSol`. -/
theorem roadmapSol_def : roadmapSol = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0] := by rfl

/-- First coordinate of `roadmapSol`. -/
@[simp] theorem roadmapSol_apply_zero : roadmapSol 0 = 1 / 2 := by simp [roadmapSol]

/-- Second coordinate of `roadmapSol`. -/
@[simp] theorem roadmapSol_apply_one : roadmapSol 1 = 0 := by simp [roadmapSol]

private noncomputable def roadmapLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 + 2 * p 1, -2 * p 0 + p 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma roadmapOp_eq_affine :
    roadmapOp = fun p ↦ roadmapLin p + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(1 / 2), 7 / 5] := by
  ext p i; fin_cases i <;> simp [roadmapLin] <;> ring

private lemma roadmapOp_inner_sol (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪roadmapOp roadmapSol, u⟫_ℝ = 2 / 5 * u 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- `roadmapPolytope` is the convex hull of its four vertices, hence a convex polytope. -/
theorem isPolytope_roadmapPolytope : Convex.IsPolytope roadmapPolytope := by
  classical
  let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {e ![0, 0], e ![1, 0], e ![0, 1], e ![1, 1]}
  refine Convex.isPolytope_iff.mpr ⟨S, Subset.antisymm (convexHull_min (fun p hp ↦ by
      simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [e])
    fun x ⟨⟨_, _⟩, ⟨_, _⟩⟩ y ⟨⟨_, _⟩, ⟨_, _⟩⟩ a b _ _ _ ↦
      ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, ⟨by simp; nlinarith, by simp; nlinarith⟩⟩)
    fun p ⟨⟨hp0_lo, hp0_hi⟩, ⟨hp1_lo, hp1_hi⟩⟩ ↦ ?_⟩
  let H := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hm {x} (hx : x ∈ S) : x ∈ H := subset_convexHull ℝ _ hx
  have hseg {a b} (t : ℝ) (ha : a ∈ H) (hb : b ∈ H) (h0 : 0 ≤ t) (h1 : t ≤ 1) :=
    convex_convexHull ℝ _ ha hb (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 t)
  exact (by ext i; fin_cases i <;> simp [e] <;> ring :
    (1 - p 1) • ((1 - p 0) • e ![0, 0] + p 0 • e ![1, 0]) +
      p 1 • ((1 - p 0) • e ![0, 1] + p 0 • e ![1, 1]) = p) ▸
    hseg (p 1) (hseg (p 0) (hm (by simp [S])) (hm (by simp [S])) hp0_lo hp0_hi)
      (hseg (p 0) (hm (by simp [S])) (hm (by simp [S])) hp0_lo hp0_hi) hp1_lo hp1_hi

/-- `roadmapOp` is $C^1$ near `roadmapPolytope`. -/
theorem isContDiffNear_roadmapOp : IsContDiffNear roadmapPolytope roadmapOp :=
  isContDiffNear_iff.mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    roadmapOp_eq_affine ▸ (roadmapLin.contDiff.add contDiff_const).contDiffOn⟩

/-- `roadmapOp` is monotone (indeed $1$-strongly monotone) on `roadmapPolytope`. -/
theorem isMonotoneOperatorOn_roadmapOp :
    GameTheory.IsMonotoneOperatorOn roadmapPolytope roadmapOp := fun x _ y _ ↦ by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    roadmapOp_apply_zero, roadmapOp_apply_one]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- `roadmapSol` solves the variational inequality for `(roadmapPolytope, roadmapOp)`. -/
theorem isVariationalInequalitySol_roadmapSol :
    GameTheory.IsVariationalInequalitySol roadmapPolytope roadmapOp roadmapSol :=
  GameTheory.isVariationalInequalitySol_iff.mpr ⟨by simp; norm_num, fun y hy ↦ by
    rw [inner_sub_right, roadmapOp_inner_sol, roadmapOp_inner_sol, roadmapSol_apply_one]
    nlinarith [hy.2.1]⟩

/-- The exposed solution face at `roadmapSol` is the one-dimensional bottom edge
$[0, 1] \times \{0\}$. -/
theorem exposedSolFace_roadmapSol :
    exposedSolFace roadmapPolytope roadmapOp roadmapSol = {p ∈ roadmapPolytope | p 1 = 0} := by
  ext p; rw [mem_exposedSolFace_iff]; simp only [roadmapOp_inner_sol]
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, le_antisymm ?_ hp.2.1⟩, fun ⟨hp, hp1⟩ ↦ ⟨hp, fun v hv ↦ ?_⟩⟩
  · have h := hmin _ (by simp : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0] ∈ roadmapPolytope)
    simp at h; linarith
  · nlinarith [hp1, hv.2.1]

/-- `roadmapOp` satisfies exposed-face coercivity at `roadmapSol` with modulus $1$. -/
theorem isFaceCoerciveAt_roadmapSol :
    IsFaceCoerciveAt roadmapPolytope roadmapOp roadmapSol 1 := by
  refine isFaceCoerciveAt_iff.mpr ⟨zero_lt_one, fun h _ ↦ ?_⟩
  have hfderiv : fderiv ℝ roadmapOp roadmapSol = roadmapLin := roadmapOp_eq_affine ▸
    (add_zero roadmapLin ▸ (roadmapLin.hasFDerivAt (x := roadmapSol)).add
      (hasFDerivAt_const _ roadmapSol)).fderiv
  rw [hfderiv, one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply,
    Fin.sum_univ_two]; simp [roadmapLin]; linarith

/-- Joint non-vacuity instantiation on `(roadmapPolytope, roadmapOp, roadmapSol)`: uniqueness of
$x^* = (1/2, 0)$ and uniform $O(T^{-1})$ last-iterate convergence for harmonic steps, together with
nonemptiness of the trajectory family from $(1, 0)$. -/
theorem roadmap_harmonic_last_iterate_rate :
    (∀ y, GameTheory.IsVariationalInequalitySol roadmapPolytope roadmapOp y → y = roadmapSol) ∧
      (∃ x s : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0] ∧
          IsVertexFWTrajectory roadmapPolytope roadmapOp (reciprocalStep 1 1) x s) ∧
      ∃ C_FW : ℝ, 0 ≤ C_FW ∧
        ∀ x s : ℕ → EuclideanSpace ℝ (Fin 2),
          IsVertexFWTrajectory roadmapPolytope roadmapOp (reciprocalStep 1 1) x s →
          ∀ T : ℕ, 1 ≤ T → ‖x T - roadmapSol‖ ≤ C_FW * (T : ℝ)⁻¹ := by
  obtain ⟨huniq, C_FW, hC, hrate⟩ := uniform_last_iterate_rate_of_one_le
    isPolytope_roadmapPolytope isContDiffNear_roadmapOp isMonotoneOperatorOn_roadmapOp
    isVariationalInequalitySol_roadmapSol
    (hasFaceCoercivityAt_iff.mpr ⟨1, isFaceCoerciveAt_roadmapSol⟩) le_rfl le_rfl
  obtain ⟨x₀, s₀, hx₀, htraj₀, _⟩ := exists_isVertexFWTrajectory isPolytope_roadmapPolytope
    roadmapOp (fun k ↦ ⟨(reciprocalStep_pos zero_lt_one le_rfl k).le, reciprocalStep_le_one
      zero_lt_one le_rfl k⟩) (x₀ := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) (by simp)
  exact ⟨huniq, ⟨x₀, s₀, hx₀, htraj₀⟩, C_FW, hC, hrate⟩

end RoadmapWitness

end Papers.arxiv_2610_17127
