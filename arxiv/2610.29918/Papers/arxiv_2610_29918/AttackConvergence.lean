module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29918.LossCalibration
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Adaptive Model-Extraction Attack, Near-Boundary Sensitivity, and Sampling Constructions

Formalization of the adaptive model-extraction attack scheme and its finite-termination bound
(`algo:attack`, `prop:adv-algo-stop`), misaligned context sets and near-boundary sensitivity
(`lem:boundary-provide-acc-info`, `prop:info-near-boundary`), and the Uniform Sampling
(`algo:unif-sampling`) and Boundary Sampling (`algo:edge-sampling`) constructions and query-count
identities of `arXiv:2610.29918v1`.

## Main declarations

- `IsAttackRun`, `IsAttackTrajectory`, `prop_adv_algo_stop`,
  `existsUnique_attackRun_of_trajectory`
- `misalignedSet`, `IsNearBoundaryContext`, `lem_boundary_provide_acc_info`,
  `prop_info_near_boundary`
- `unifSamplingStepMeasure`, `colsToMatrix`, `BoundarySamplingCall`,
  `BoundarySamplingCall.repMatrix`, `BoundarySamplingCall.nearBoundaryQuery`,
  `BoundarySamplingCall.RetainsQueriesOn`, `BoundarySamplingCall.RetainsQueries`,
  `BoundarySamplingCall.toListOn`, `BoundarySamplingCall.toList`,
  `BoundarySamplingCall.retainsQueriesOn_toListOn`, `BoundarySamplingCall.retainsQueries_toList`,
  `BoundarySamplingCall.length_toListOn`, `BoundarySamplingCall.length_toList`,
  `exists_boundarySamplingCall`

## Source correspondence

- `sec/attacker.tex` (`\label{algo:attack}`,
  `\label{prop:adv-algo-stop}`, `\label{prop:info-near-boundary}`, L36–L77): `arXiv:2610.29918v1`.
- `sec/app.tex` (`\label{algo:unif-sampling}`,
  `\label{algo:edge-sampling}`, L176–L262, L373): `arXiv:2610.29918v1`.
- `sec/app-proof.tex` (`\label{lem:boundary-provide-acc-info}`,
  L63–L117): `arXiv:2610.29918v1`.

## Formalization notes

None.
-/

public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_29918

/-! ### 1. Adaptive Attack Execution and Finite Termination -/

section AttackTermination

variable {n m d : ℕ}

/-- A terminated execution of the adaptive attack scheme (`algo:attack`, `sec/attacker.tex:36-49`)
performing `T` inverse-optimization updates: `P_seq 0` has unit Frobenius norm, datasets grow
monotonically, each update `P_seq t.succ` (`t < T`) has unit Frobenius norm and achieves zero
inverse feasibility loss on `D_seq t`, each nonterminal iterate violates the `Δ`-stopping test on
`D_seq t`, and the terminal iterate `P_seq (Fin.last T)` satisfies the `Δ`-stopping test on
`D_seq T`. -/
def IsAttackRun {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ : ℝ) (T : ℕ) (P_seq : Fin (T + 1) → Matrix (Fin n) (Fin d) ℝ)
    (D_seq : Fin (T + 1) → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ‖P_seq 0‖ = 1 ∧
  (∀ s t : Fin (T + 1), s ≤ t → ∀ p ∈ D_seq s, p ∈ D_seq t) ∧
  (∀ t : Fin T, ‖P_seq t.succ‖ = 1 ∧
    ∀ p ∈ D_seq t.castSucc, p.2 ∈ optSet P.carrier ((P_seq t.succ).toEuclideanLin p.1)) ∧
  (∀ t : Fin T, ∃ p ∈ D_seq t.castSucc, ∃ v ∈ hP.vertices,
    Δ < ⟪(P_seq t.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ) ∧
  (∀ p ∈ D_seq (Fin.last T), ∀ v ∈ hP.vertices,
    ⟪(P_seq (Fin.last T)).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ)

theorem isAttackRun_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ T P_seq D_seq) : IsAttackRun (d := d) hP Δ T P_seq D_seq =
      (‖P_seq 0‖ = 1 ∧ (∀ s t : Fin (T + 1), s ≤ t → ∀ p ∈ D_seq s, p ∈ D_seq t) ∧
        (∀ t : Fin T, ‖P_seq t.succ‖ = 1 ∧
          ∀ p ∈ D_seq t.castSucc, p.2 ∈ optSet P.carrier ((P_seq t.succ).toEuclideanLin p.1)) ∧
        (∀ t : Fin T, ∃ p ∈ D_seq t.castSucc, ∃ v ∈ hP.vertices,
          Δ < ⟪(P_seq t.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ) ∧
        (∀ p ∈ D_seq (Fin.last T), ∀ v ∈ hP.vertices,
          ⟪(P_seq (Fin.last T)).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ)) := (rfl)

/-- Step-by-step while-loop trace of the adaptive attack scheme (`algo:attack`) prior to
establishing finite termination: `P_stream 0` has unit Frobenius norm, and whenever the
`Δ`-stopping condition fails at step `t`, `P_stream (t + 1)` has unit Frobenius norm and zero
inverse feasibility loss on `D_stream t`, while `D_stream (t + 1)` retains all observations of
`D_stream t`. -/
def IsAttackTrajectory {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ : ℝ) (P_stream : ℕ → Matrix (Fin n) (Fin d) ℝ)
    (D_stream : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ‖P_stream 0‖ = 1 ∧ ∀ t : ℕ,
    (∃ p ∈ D_stream t, ∃ v ∈ hP.vertices, Δ < ⟪(P_stream t).toEuclideanLin p.1, p.2 - v⟫_ℝ) →
    ‖P_stream (t + 1)‖ = 1 ∧
    (∀ p ∈ D_stream t, p.2 ∈ optSet P.carrier ((P_stream (t + 1)).toEuclideanLin p.1)) ∧
    (∀ p ∈ D_stream t, p ∈ D_stream (t + 1))

theorem isAttackTrajectory_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (Δ P_stream D_stream) : IsAttackTrajectory (d := d) hP Δ P_stream D_stream =
      (‖P_stream 0‖ = 1 ∧ ∀ t : ℕ, (∃ p ∈ D_stream t, ∃ v ∈ hP.vertices,
          Δ < ⟪(P_stream t).toEuclideanLin p.1, p.2 - v⟫_ℝ) →
        ‖P_stream (t + 1)‖ = 1 ∧
        (∀ p ∈ D_stream t, p.2 ∈ optSet P.carrier ((P_stream (t + 1)).toEuclideanLin p.1)) ∧
        (∀ p ∈ D_stream t, p ∈ D_stream (t + 1))) := (rfl)

private lemma norm_sub_vertex_le_maxVertexDiam {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {w v : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ P.carrier) (hv : v ∈ hP.vertices) :
    ‖w - v‖ ≤ maxVertexDiam hP := by
  have hmem : w ∈ Metric.closedBall v (maxVertexDiam hP) := by
    have hsub : P.carrier ⊆ Metric.closedBall v (maxVertexDiam hP) := by
      rw [hP.carrier_eq_convexHull_vertices]
      refine convexHull_min (fun u hu ↦ ?_) (convex_closedBall v (maxVertexDiam hP))
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact norm_sub_le_maxVertexDiam hP (Finset.mem_coe.mp hu) hv
    exact hsub hw
  rwa [Metric.mem_closedBall, dist_eq_norm] at hmem

private noncomputable def matrixToEuclideanEquiv (n d : ℕ) :
    Matrix (Fin n) (Fin d) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
  { toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ M p.1 p.2)
    invFun := fun v ↦ Matrix.of (fun i j ↦ v.ofLp (i, j))
    left_inv := fun M ↦ by ext i j; rfl
    right_inv := fun v ↦ by ext p; rfl
    map_add' := fun M N ↦ by ext p; rfl
    map_smul' := fun c M ↦ by ext p; rfl
    norm_map' := fun M ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _ }

private lemma norm_toEuclideanLin_le_frobenius (A : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  (A.norm_toEuclideanLin_le_spectralNorm x).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg x))

private lemma nonterminal_steps_le {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R) {T : ℕ}
    {P_seq : Fin (T + 1) → Matrix (Fin n) (Fin d) ℝ}
    {D_seq : Fin (T + 1) → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (h0 : ‖P_seq 0‖ = 1)
    (hnest : ∀ s t : Fin (T + 1), s ≤ t → ∀ p ∈ D_seq s, p ∈ D_seq t)
    (hupd : ∀ t : Fin T, ‖P_seq t.succ‖ = 1 ∧
      ∀ p ∈ D_seq t.castSucc, p.2 ∈ optSet P.carrier ((P_seq t.succ).toEuclideanLin p.1))
    (hviol : ∀ t : Fin T, ∃ p ∈ D_seq t.castSucc, ∃ v ∈ hP.vertices,
      Δ < ⟪(P_seq t.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ)
    (hbdd : ∀ t : Fin (T + 1), ∀ p ∈ D_seq t, ‖p.1‖ ≤ R) :
    (T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d) := by
  have hn : 1 ≤ n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    simp [Subsingleton.elim (P_seq 0) 0] at h0
  have hd : 1 ≤ d := by
    by_contra h
    obtain rfl : d = 0 := by omega
    simp [Subsingleton.elim (P_seq 0) 0] at h0
  have hne_nd : Nonempty (Fin n × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hLe_pos : 0 < maxVertexDiam hP := maxVertexDiam_pos hP hn
  let r : ℝ := Δ / (2 * R * maxVertexDiam hP)
  have hr : 0 < r := div_pos hΔ (by positivity)
  let e := matrixToEuclideanEquiv n d
  let B : Fin T → Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
    fun s ↦ Metric.ball (e (P_seq s.castSucc)) r
  have hnorm_one : ∀ s : Fin T, ‖e (P_seq s.castSucc)‖ = 1 := fun s ↦ by
    rw [e.norm_map]
    rcases Nat.eq_zero_or_pos s.val with hs0 | hs_pos
    · have hsc : s.castSucc = 0 := Fin.ext hs0
      rw [hsc, h0]
    · let u : Fin T := ⟨s.val - 1, by omega⟩
      have hsc : s.castSucc = u.succ := Fin.ext (by simp [u]; omega)
      rw [hsc, (hupd u).1]
  have hsub : ∀ s : Fin T, B s ⊆ Metric.ball 0 (1 + r) := fun s y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hy' : ‖y - e (P_seq s.castSucc)‖ < r := by
      simpa [B, Metric.mem_ball, dist_eq_norm] using hy
    calc
      ‖y‖ = ‖(y - e (P_seq s.castSucc)) + e (P_seq s.castSucc)‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - e (P_seq s.castSucc)‖ + ‖e (P_seq s.castSucc)‖ := norm_add_le _ _
      _ < r + 1 := by linarith [hnorm_one s]
      _ = 1 + r := add_comm _ _
  have hsep : ∀ a b : Fin T, a < b →
      2 * r < dist (e (P_seq a.castSucc)) (e (P_seq b.castSucc)) := fun a b hab ↦ by
    obtain ⟨p, hp, v, hv, hgt⟩ := hviol a
    let u : Fin T := ⟨b.val - 1, by omega⟩
    have ha_le : a.castSucc ≤ u.castSucc := Fin.le_def.mpr (by simp [u]; omega)
    have hu_succ : u.succ = b.castSucc := Fin.ext (by simp [u]; omega)
    have hfeas : p.2 ∈ optSet P.carrier ((P_seq b.castSucc).toEuclideanLin p.1) := by
      rw [← hu_succ]; exact (hupd u).2 p (hnest a.castSucc u.castSucc ha_le p hp)
    obtain ⟨hp_car, hp_min⟩ := mem_optSet_iff.mp hfeas
    have hle0 : ⟪(P_seq b.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ 0 := by
      rw [inner_sub_right]; linarith [hp_min v (hP.vertices_subset_carrier hv)]
    have hdiff : Δ < ‖P_seq a.castSucc - P_seq b.castSucc‖ * R * maxVertexDiam hP := by
      calc
        Δ < ⟪(P_seq a.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ -
            ⟪(P_seq b.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ := by linarith
        _ = ⟪(P_seq a.castSucc - P_seq b.castSucc).toEuclideanLin p.1, p.2 - v⟫_ℝ := by
          rw [map_sub, LinearMap.sub_apply, inner_sub_left]
        _ ≤ ‖(P_seq a.castSucc - P_seq b.castSucc).toEuclideanLin p.1‖ * ‖p.2 - v‖ :=
          real_inner_le_norm _ _
        _ ≤ (‖P_seq a.castSucc - P_seq b.castSucc‖ * ‖p.1‖) * ‖p.2 - v‖ :=
          mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_frobenius _ _) (norm_nonneg _)
        _ ≤ (‖P_seq a.castSucc - P_seq b.castSucc‖ * R) * maxVertexDiam hP :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hbdd a.castSucc p hp) (norm_nonneg _))
            (norm_sub_vertex_le_maxVertexDiam hP hp_car hv) (norm_nonneg _) (by positivity)
        _ = ‖P_seq a.castSucc - P_seq b.castSucc‖ * R * maxVertexDiam hP := rfl
    rw [e.dist_map, dist_eq_norm]
    have h2r : 2 * r = Δ / (R * maxVertexDiam hP) := by dsimp [r]; field_simp
    rw [h2r, div_lt_iff₀ (mul_pos hR hLe_pos)]
    linarith
  have hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint B :=
      fun a _ b _ hab ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Metric.ball_disjoint_ball (by linarith [hsep a b hlt])
    · exact (Metric.ball_disjoint_ball (by linarith [hsep b a hgt])).symm
  have hvol_le : ∑ s : Fin T, volume (B s) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n × Fin d)) (1 + r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
    exact MeasureTheory.measure_mono (Set.iUnion₂_subset fun s _ ↦ hsub s)
  have hcard : Fintype.card (Fin n × Fin d) = n * d := by simp
  simp only [B, EuclideanSpace.volume_ball (Fin n × Fin d)] at hvol_le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvol_le
  rw [hcard, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + r),
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg T),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + r) ^ (n * d))] at hvol_le
  have hc_pos : 0 < √Real.pi ^ (n * d) / Real.Gamma ((n * d : ℕ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have hmul_le : (T : ℝ) * r ^ (n * d) ≤ (1 + r) ^ (n * d) :=
    le_of_mul_le_mul_right (by simpa [mul_assoc] using hreal) hc_pos
  rw [← le_div_iff₀ (pow_pos hr _), ← div_pow] at hmul_le
  refine hmul_le.trans_eq ?_
  congr 1
  dsimp [r]
  field_simp
  ring

/-- **Finite termination of the adaptive attack (`prop:adv-algo-stop`, `sec/attacker.tex:53-55`)**:
any adaptive attack run with unit-Frobenius-norm iterates, zero inverse feasibility loss at each
update, stopping tolerance $\Delta > 0$, and query norm bound $\|x\| \le R$ ($R > 0$) performs at
most $(1 + \frac{2 R L_e}{\Delta})^{nd}$ inverse-optimization updates. -/
theorem prop_adv_algo_stop {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R) {T : ℕ}
    {P_seq : Fin (T + 1) → Matrix (Fin n) (Fin d) ℝ}
    {D_seq : Fin (T + 1) → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (hrun : IsAttackRun hP Δ T P_seq D_seq)
    (hbdd : ∀ t : Fin (T + 1), ∀ p ∈ D_seq t, ‖p.1‖ ≤ R) :
    (T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d) :=
  nonterminal_steps_le hP hΔ hR hrun.1 hrun.2.1 hrun.2.2.1 hrun.2.2.2.1 hbdd

/-- **Existence and uniqueness of stopping time for the adaptive attack (`algo:attack`)**: every
while-loop execution trace `IsAttackTrajectory` with bounded queries terminates at a unique
update count `T` satisfying `(T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)` and
`IsAttackRun`. -/
theorem existsUnique_attackRun_of_trajectory {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R)
    {P_stream : ℕ → Matrix (Fin n) (Fin d) ℝ}
    {D_stream : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    (htraj : IsAttackTrajectory hP Δ P_stream D_stream)
    (hbdd : ∀ t : ℕ, ∀ p ∈ D_stream t, ‖p.1‖ ≤ R) :
    ∃! T : ℕ,
      IsAttackRun hP Δ T (fun s ↦ P_stream s.val) (fun s ↦ D_stream s.val) ∧
        (T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d) := by
  classical
  have hex_stop : ∃ t : ℕ, ∀ p ∈ D_stream t, ∀ v ∈ hP.vertices,
      ⟪(P_stream t).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ := by
    by_contra hnone
    push Not at hnone
    let T_big : ℕ := Nat.floor ((1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d)) + 1
    have hnest : ∀ a b : ℕ, a ≤ b → ∀ p ∈ D_stream a, p ∈ D_stream b := by
      intro a b hab
      induction hab with
      | refl => exact fun _ hp ↦ hp
      | @step k _ ih => exact fun p hp ↦ (htraj.2 k (hnone k)).2.2 p (ih p hp)
    have hle := nonterminal_steps_le hP hΔ hR (T := T_big)
      (P_seq := fun s ↦ P_stream s.val) (D_seq := fun s ↦ D_stream s.val)
      htraj.1 (fun s t hst ↦ hnest s.val t.val hst)
      (fun t ↦ ⟨(htraj.2 t.val (hnone t.val)).1, (htraj.2 t.val (hnone t.val)).2.1⟩)
      (fun t ↦ hnone t.val) (fun t ↦ hbdd t.val)
    have hgt : (1 + 2 * R * maxVertexDiam hP / Δ) ^ (n * d) < (T_big : ℝ) := by
      push_cast [T_big]
      exact Nat.lt_floor_add_one _
    linarith
  let T := Nat.find hex_stop
  have hT_stop : ∀ p ∈ D_stream T, ∀ v ∈ hP.vertices,
      ⟪(P_stream T).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ := Nat.find_spec hex_stop
  have hlt_viol : ∀ k < T, ∃ p ∈ D_stream k, ∃ v ∈ hP.vertices,
      Δ < ⟪(P_stream k).toEuclideanLin p.1, p.2 - v⟫_ℝ := fun k hk ↦ by
    have hnot := Nat.find_min hex_stop hk
    push Not at hnot
    exact hnot
  have hnest_T : ∀ s t : Fin (T + 1), s ≤ t → ∀ p ∈ D_stream s.val, p ∈ D_stream t.val := by
    have hnest_nat : ∀ a b : ℕ, a ≤ b → b ≤ T → ∀ p ∈ D_stream a, p ∈ D_stream b := by
      intro a b hab
      induction hab with
      | refl => exact fun _ _ hp ↦ hp
      | @step k _ ih =>
        intro hk p hp
        exact (htraj.2 k (hlt_viol k (by omega))).2.2 p (ih (by omega) p hp)
    exact fun s t hst ↦ hnest_nat s.val t.val hst (Nat.lt_succ_iff.mp t.isLt)
  have hrun_T : IsAttackRun hP Δ T (fun s ↦ P_stream s.val) (fun s ↦ D_stream s.val) :=
    ⟨htraj.1, hnest_T,
      fun t ↦ ⟨(htraj.2 t.val (hlt_viol t.val t.isLt)).1,
        (htraj.2 t.val (hlt_viol t.val t.isLt)).2.1⟩,
      fun t ↦ hlt_viol t.val t.isLt, hT_stop⟩
  refine ⟨T, ⟨hrun_T, prop_adv_algo_stop hP hΔ hR hrun_T (fun t ↦ hbdd t.val)⟩, ?_⟩
  rintro T' ⟨hrun_T', _⟩
  rcases lt_trichotomy T' T with hlt | rfl | hgt
  · obtain ⟨p, hp, v, hv, hlt_Δ⟩ := hlt_viol T' hlt
    have hle_Δ : ⟪(P_stream T').toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ :=
      hrun_T'.2.2.2.2 p hp v hv
    linarith
  · rfl
  · obtain ⟨p, hp, v, hv, hlt_Δ⟩ := hrun_T'.2.2.2.1 ⟨T, hgt⟩
    change Δ < ⟪(P_stream T).toEuclideanLin p.1, p.2 - v⟫_ℝ at hlt_Δ
    have hle_Δ : ⟪(P_stream T).toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ Δ :=
      hT_stop p hp v hv
    linarith

end AttackTermination

/-! ### 2. Misaligned Context Set and Near-Boundary Sensitivity -/

section NearBoundarySensitivity

variable {n m d : ℕ}

/-- The misaligned context set
$I(P^a, P^{DM}) = \{x \in \mathbb{R}^d : L_{\mathrm{SO}}(P^a, P^{DM}, x) > 0\}$ where the
decision-maker's optimal vertex is strictly suboptimal under $P^a x$ (`sec/attacker.tex:72`). -/
noncomputable def misalignedSet
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < ⟪P_a.toEuclideanLin x, wStar (P_DM.toEuclideanLin x) - wStar (P_a.toEuclideanLin x)⟫_ℝ}

theorem misalignedSet_def (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) :
    misalignedSet wStar P_a P_DM =
      {x | 0 < ⟪P_a.toEuclideanLin x,
        wStar (P_DM.toEuclideanLin x) - wStar (P_a.toEuclideanLin x)⟫_ℝ} := (rfl)

@[simp, grind =]
theorem mem_misalignedSet_iff {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P_a P_DM : Matrix (Fin n) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ misalignedSet wStar P_a P_DM ↔
      0 < ⟪P_a.toEuclideanLin x,
        wStar (P_DM.toEuclideanLin x) - wStar (P_a.toEuclideanLin x)⟫_ℝ := Iff.rfl

theorem notMem_misalignedSet_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector S wStar)
    {P_a P_DM : Matrix (Fin n) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∉ misalignedSet wStar P_a P_DM ↔
      wStar (P_DM.toEuclideanLin x) ∈ optSet S (P_a.toEuclideanLin x) := by
  have hwDM_S : wStar (P_DM.toEuclideanLin x) ∈ S :=
    optSet_subset _ ((isOptimalVertexSelector_iff.mp hwStar _).1)
  obtain ⟨_, hmin_a⟩ := mem_optSet_iff.mp ((isOptimalVertexSelector_iff.mp hwStar
    (P_a.toEuclideanLin x)).1)
  rw [mem_misalignedSet_iff, not_lt, inner_sub_right, sub_nonpos, mem_optSet_iff]
  exact ⟨fun hle ↦ ⟨hwDM_S, fun y hy ↦ hle.trans (hmin_a y hy)⟩,
    fun ⟨_, hmin⟩ ↦ hmin _ (optSet_subset _ ((isOptimalVertexSelector_iff.mp hwStar _).1))⟩

/-- An $\epsilon$-near-boundary context for attacker matrix `P_a`: $P^a x \neq 0$ and
$\angle(P^a x, r_i) < \epsilon$ for some facet $i$ (`sec/attacker.tex:71-72`). -/
def IsNearBoundaryContext (P : LinearPolytope n m) (P_a : Matrix (Fin n) (Fin d) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  P_a.toEuclideanLin x ≠ 0 ∧
    ∃ i : Fin m, InnerProductGeometry.angle (P_a.toEuclideanLin x) (P.inwardNormal i) < ε

theorem isNearBoundaryContext_def (P : LinearPolytope n m) (P_a : Matrix (Fin n) (Fin d) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsNearBoundaryContext P P_a ε x =
      (P_a.toEuclideanLin x ≠ 0 ∧
        ∃ i : Fin m,
          InnerProductGeometry.angle (P_a.toEuclideanLin x) (P.inwardNormal i) < ε) := (rfl)

@[simp, grind =]
theorem isNearBoundaryContext_iff {P : LinearPolytope n m} {P_a : Matrix (Fin n) (Fin d) ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsNearBoundaryContext P P_a ε x ↔
      P_a.toEuclideanLin x ≠ 0 ∧
        ∃ i : Fin m,
          InnerProductGeometry.angle (P_a.toEuclideanLin x) (P.inwardNormal i) < ε := Iff.rfl

private lemma zero_notMem_interior_normalCone {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ interior (normalConeVertex P.carrier w) := fun h0 ↦ by
  rw [mem_interior_normalConeVertex_iff hP hw, optSet_zero] at h0
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  exact hvw (mem_singleton_iff.mp (h0 ▸ hP.vertices_subset_carrier hv))

/-- **Boundary ray alignment from local near-boundary consistency
(`lem:boundary-provide-acc-info`, `sec/app-proof.tex:86-92`)**: if $P^a$ has full row rank,
$P^a \bar{x} = \alpha r_i$ ($\alpha > 0$), and decision consistency holds on all nonkernel
contexts within angle $\epsilon > 0$ of $r_i$, then $P^{DM} \bar{x} = \beta r_i$ for some
$\beta \ge 0$ (and $L_{\mathrm{pred}}(P^a, P^{DM}, \bar{x}) = 0$ whenever
$P^{DM} \bar{x} \neq 0$). -/
theorem lem_boundary_provide_acc_info {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_a P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank_a : P_a.rank = n)
    {x_bar : EuclideanSpace ℝ (Fin d)} {i : Fin m} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hbnd : P_a.toEuclideanLin x_bar = α • P.inwardNormal i)
    (hcons : ∀ x : EuclideanSpace ℝ (Fin d), P_DM.toEuclideanLin x ≠ 0 →
      P_a.toEuclideanLin x ≠ 0 →
      InnerProductGeometry.angle (P_a.toEuclideanLin x) (P.inwardNormal i) < ε →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x)) :
    (∃ β : ℝ, 0 ≤ β ∧ P_DM.toEuclideanLin x_bar = β • P.inwardNormal i) ∧
      (P_DM.toEuclideanLin x_bar ≠ 0 → predLoss P_a P_DM x_bar = 0) := by
  have hn : 1 ≤ n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    exact hP.row_ne_zero i (by ext j; exact Fin.elim0 j)
  have hri_ne0 : P.inwardNormal i ≠ 0 := P.inwardNormal_ne_zero (hP.row_ne_zero i)
  have hPa_ne0 : P_a.toEuclideanLin x_bar ≠ 0 := hbnd ▸ smul_ne_zero hα.ne' hri_ne0
  have hray : ∃ β : ℝ, 0 ≤ β ∧ P_DM.toEuclideanLin x_bar = β • P.inwardNormal i := by
    by_cases hDM0 : P_DM.toEuclideanLin x_bar = 0
    · exact ⟨0, le_rfl, by simp [hDM0]⟩
    · change P_DM.toEuclideanLin x_bar ∈ {c | ∃ β : ℝ, 0 ≤ β ∧ c = β • P.inwardNormal i}
      rw [← iInter_normalConeVertex_facetVertices hP i, mem_iInter₂]
      intro w hw
      obtain ⟨hw_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp hw
      obtain ⟨c_w, hc_w⟩ := interior_normalConeVertex_nonempty hP hw_vert
      obtain ⟨h_w, hh_w⟩ := exists_preimage_of_rank_eq hrank_a c_w
      let x_t : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x_bar + t • h_w
      have hcont_t : Continuous x_t :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hcont_DM : Continuous (fun t : ℝ ↦ P_DM.toEuclideanLin (x_t t)) :=
        (LinearMap.continuous_of_finiteDimensional P_DM.toEuclideanLin).comp hcont_t
      have hcont_Pa : Continuous (fun t : ℝ ↦ P_a.toEuclideanLin (x_t t)) :=
        (LinearMap.continuous_of_finiteDimensional P_a.toEuclideanLin).comp hcont_t
      have hev_DM : ∀ᶠ t : ℝ in 𝓝[>] 0, P_DM.toEuclideanLin (x_t t) ≠ 0 :=
        ((hcont_DM.continuousAt (x := 0)).eventually_ne (by simpa [x_t] using hDM0)).filter_mono
          nhdsWithin_le_nhds
      have hev_ang : ∀ᶠ t : ℝ in 𝓝[>] 0,
          InnerProductGeometry.angle (P_a.toEuclideanLin (x_t t)) (P.inwardNormal i) < ε := by
        have hang_cont : ContinuousAt
            (fun t : ℝ ↦
              InnerProductGeometry.angle (P_a.toEuclideanLin (x_t t)) (P.inwardNormal i)) 0 := by
          simp only [InnerProductGeometry.angle]
          have hPa0 : P_a.toEuclideanLin (x_t 0) ≠ 0 := by simpa [x_t] using hPa_ne0
          exact Real.continuous_arccos.continuousAt.comp
            ((hcont_Pa.inner continuous_const).continuousAt.div
              ((continuous_norm.comp hcont_Pa).mul continuous_const).continuousAt
              (mul_ne_zero (norm_ne_zero_iff.mpr hPa0) (norm_ne_zero_iff.mpr hri_ne0)))
        have hang0 :
            InnerProductGeometry.angle (P_a.toEuclideanLin (x_t 0)) (P.inwardNormal i) = 0 := by
          simp only [x_t, zero_smul, add_zero, hbnd,
            InnerProductGeometry.angle_smul_left_of_pos _ _ hα,
            InnerProductGeometry.angle_self hri_ne0]
        exact (hang_cont.eventually_lt continuousAt_const (by linarith)).filter_mono
          (nhdsWithin_le_nhds (s := Ioi 0))
      refine (normalConeVertex_isClosed P.carrier w).mem_of_tendsto
        ((by simp [x_t] : P_DM.toEuclideanLin (x_t 0) = P_DM.toEuclideanLin x_bar) ▸
          (hcont_DM.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin, hev_DM, hev_ang] with t (ht : 0 < t) ht_DM ht_ang
      have hPa_int : P_a.toEuclideanLin (x_t t) ∈ interior (normalConeVertex P.carrier w) := by
        simp only [x_t, map_add, map_smul, hbnd, hh_w]
        rw [add_comm]
        exact add_smul_mem_interior_normalConeVertex_of_mem_interior hP hw_vert hc_w
          (inwardNormal_mem_normalConeVertex (hP.vertices_subset_carrier hw_vert) hi_act) ht hα.le
      have ht_Pa : P_a.toEuclideanLin (x_t t) ≠ 0 :=
        fun h0 ↦ zero_notMem_interior_normalCone hP hn hw_vert (h0 ▸ hPa_int)
      have hw_opt := hcons (x_t t) ht_DM ht_Pa ht_ang
      rw [(mem_interior_normalConeVertex_iff hP hw_vert).mp hPa_int, mem_singleton_iff] at hw_opt
      have hDM_opt := ((isOptimalVertexSelector_iff.mp hwStar) (P_DM.toEuclideanLin (x_t t))).1
      rw [hw_opt] at hDM_opt
      exact mem_normalConeVertex_iff.mpr hDM_opt
  refine ⟨hray, fun hDM_ne0 ↦ ?_⟩
  obtain ⟨β, hβ_nn, hβ_eq⟩ := hray
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn fun h0 ↦ hDM_ne0 (by simp [hβ_eq, ← h0])
  rw [predLoss_def, hbnd, hβ_eq, extAngle_smul_left_of_pos _ _ hα,
    extAngle_smul_right_of_pos _ _ hβ_pos, extAngle_of_ne_zero_left hri_ne0,
    InnerProductGeometry.angle_self hri_ne0]

/-- **Near-boundary exposure of misalignment (`prop:info-near-boundary`,
`sec/attacker.tex:73-75`)**: under `HasDependentFacetNormals P` (`assumption:main`), if $P^a$ and
$P^{DM}$ have full row rank $n \ge 2$ and $L_{\mathrm{pred}}(P^a, P^{DM}, x) > 0$ for some
context $x$, then for every $\epsilon > 0$ there exists an $\epsilon$-near-boundary context
$\tilde{x} \in I(P^a, P^{DM})$. -/
theorem prop_info_near_boundary (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hdep : HasDependentFacetNormals P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_a P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank_DM : P_DM.rank = n) (hrank_a : P_a.rank = n)
    (hmis : ∃ x : EuclideanSpace ℝ (Fin d), 0 < predLoss P_a P_DM x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x_tilde ∈ misalignedSet wStar P_a P_DM, IsNearBoundaryContext P P_a ε x_tilde := by
  by_contra hnone
  have hall_cons : ∀ x : EuclideanSpace ℝ (Fin d), IsNearBoundaryContext P P_a ε x →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x) := fun x hnear ↦
    (notMem_misalignedSet_iff hwStar).mp fun hx_mis ↦ hnone ⟨x, hx_mis, hnear⟩
  have hray : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
      P_a.toEuclideanLin x = P.inwardNormal i →
      ∃ β : ℝ, 0 ≤ β ∧ P_DM.toEuclideanLin x = β • P.inwardNormal i := fun i x hx ↦
    (lem_boundary_provide_acc_info hP hwStar hrank_a zero_lt_one hε (by simpa using hx)
      (fun y _ hy_Pa hy_ang ↦ hall_cons y ⟨hy_Pa, i, hy_ang⟩)).1
  have hDM_cand : P_DM ∈ candidateSpace P P_a := mem_candidateSpace_iff.mpr fun i x hx ↦ by
    obtain ⟨β, _, hβ⟩ := hray i x hx
    exact hβ ▸ Submodule.smul_mem _ β (Submodule.subset_span (Set.mem_singleton _))
  rw [(prop_one_dim_suff_condition hn2 hP hdep hrank_a).1, Submodule.mem_span_singleton] at hDM_cand
  obtain ⟨γ, hγ_eq⟩ := hDM_cand
  have hDM_ne0 : P_DM ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank_DM; omega
  have hdep' := hdep
  rw [hasDependentFacetNormals_def, hasDependentFacetNormalsOn_def] at hdep'
  obtain ⟨_, k, _⟩ := hdep'
  obtain ⟨xk, hxk⟩ := exists_preimage_of_rank_eq hrank_a (P.inwardNormal k)
  obtain ⟨βk, hβk_nn, hβk_eq⟩ := hray k xk hxk
  have hγ_eq_βk : γ = βk := by
    have heq : γ • P.inwardNormal k = βk • P.inwardNormal k := by
      calc
        γ • P.inwardNormal k = (γ • P_a).toEuclideanLin xk := by
          rw [map_smul, LinearMap.smul_apply, hxk]
        _ = P_DM.toEuclideanLin xk := by rw [hγ_eq]
        _ = βk • P.inwardNormal k := hβk_eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, heq, sub_self])).resolve_right
      (P.inwardNormal_ne_zero (hP.row_ne_zero k)))
  have hγ_pos : 0 < γ := lt_of_le_of_ne (hγ_eq_βk ▸ hβk_nn) fun h0 ↦
    hDM_ne0 (by simp [← hγ_eq, ← h0])
  have hPa_eq : P_a = γ⁻¹ • P_DM := by
    rw [← hγ_eq, smul_smul, inv_mul_cancel₀ hγ_pos.ne', one_smul]
  obtain ⟨x0, hx0⟩ := hmis
  rw [hPa_eq, predLoss_smul_pos (inv_pos.mpr hγ_pos)] at hx0
  exact lt_irrefl 0 hx0

end NearBoundarySensitivity

/-! ### 3. Uniform and Boundary Sampling Constructions -/

section SamplingConstructions

variable {n m d : ℕ}

/-- Single-query pushforward measure of Uniform Sampling (`algo:unif-sampling`,
`sec/app.tex:217-229`): draws $u \sim \mathcal{N}(0, I_n)$, normalizes $\hat u = \|u\|^{-1} u$,
maps $\hat u$ via a right inverse `x_of_dir` of `P_a`, and pairs the context with the observed
decision $w^\star(P^{DM} x)$. -/
noncomputable def unifSamplingStepMeasure
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (x_of_dir : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map fun u ↦
    let x := x_of_dir (‖u‖⁻¹ • u)
    (x, wStar (P_DM.toEuclideanLin x))

theorem unifSamplingStepMeasure_def (wStar P_DM x_of_dir) :
    unifSamplingStepMeasure (n := n) (d := d) wStar P_DM x_of_dir =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦
        let x := x_of_dir (‖u‖⁻¹ • u)
        (x, wStar (P_DM.toEuclideanLin x))) := (rfl)

/-- Assembles `r` vectors in `EuclideanSpace ℝ (Fin d)` as the columns of a `d × r` matrix. -/
noncomputable def colsToMatrix {r : ℕ}
    (v : Fin r → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun row col ↦ (v col) row

theorem colsToMatrix_def {r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin d)) :
    colsToMatrix v = Matrix.of (fun row col ↦ (v col) row) := (rfl)

@[simp, grind =]
theorem colsToMatrix_apply {r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin d))
    (row : Fin d) (col : Fin r) : colsToMatrix v row col = (v col) row := (rfl)

/-- A Boundary Sampling call (`algo:edge-sampling`, `sec/app.tex:185-194, 231-253`) at attacker
matrix `P_a` with proximity parameter `M`: for each facet $i$, chooses `r` linearly independent
boundary contexts $\bar{x}_{i0j}$ satisfying $P^a \bar{x}_{i0j} = r_i$. -/
structure BoundarySamplingCall (P : LinearPolytope n m) (hP : IsIrredundantCompactPolytope P)
    (P_a : Matrix (Fin n) (Fin d) ℝ) (M : ℝ) (r : ℕ) where
  /-- Boundary context representatives $\bar{x}_{i0j}$ for facet $i$ and index $j$. -/
  xBar : Fin m → Fin r → EuclideanSpace ℝ (Fin d)
  /-- Every boundary representative maps to the inward facet normal $r_i$ under `P_a`. -/
  map_xBar : ∀ (i : Fin m) (j : Fin r), P_a.toEuclideanLin (xBar i j) = P.inwardNormal i
  /-- Representatives for each facet $i$ are linearly independent (`algo:edge-sampling`, L236). -/
  linearIndependent_xBar : ∀ i : Fin m, LinearIndependent ℝ (xBar i)

namespace BoundarySamplingCall

variable {P : LinearPolytope n m} {hP : IsIrredundantCompactPolytope P}
  {P_a : Matrix (Fin n) (Fin d) ℝ} {M : ℝ} {r : ℕ}

/-- Representative matrix $X_i = [\bar{x}_{i01}, \dots, \bar{x}_{i0r}] \in \mathbb{R}^{d \times r}$
for facet $i$ (`sec/app.tex:186`). -/
noncomputable def repMatrix (call : BoundarySamplingCall P hP P_a M r) (i : Fin m) :
    Matrix (Fin d) (Fin r) ℝ := colsToMatrix (call.xBar i)

theorem repMatrix_def (call : BoundarySamplingCall P hP P_a M r) (i : Fin m) :
    call.repMatrix i = colsToMatrix (call.xBar i) := (rfl)

/-- Near-boundary query context
$\tilde{x}_{ikj} = \frac{M \bar{x}_{i0j} + \sum_{\ell \in I_k \setminus \{i\}} \bar{x}_{\ell 0 j}}
{\|M r_i + \sum_{\ell \in I_k \setminus \{i\}} r_\ell\|}$ for facet $i$, incident vertex
$k \in \mathcal{C}_i$, and representative index $j$ (`sec/app.tex:188, 245`). -/
noncomputable def nearBoundaryQuery (call : BoundarySamplingCall P hP P_a M r)
    (i : Fin m) (k : facetVertices hP i) (j : Fin r) : EuclideanSpace ℝ (Fin d) :=
  (‖M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ‖)⁻¹ •
    (M • call.xBar i j + ∑ ℓ ∈ activeFacets P k.1 \ {i}, call.xBar ℓ j)

theorem nearBoundaryQuery_def (call : BoundarySamplingCall P hP P_a M r)
    (i : Fin m) (k : facetVertices hP i) (j : Fin r) :
    call.nearBoundaryQuery i k j =
      (‖M • P.inwardNormal i + ∑ ℓ ∈ activeFacets P k.1 \ {i}, P.inwardNormal ℓ‖)⁻¹ •
        (M • call.xBar i j + ∑ ℓ ∈ activeFacets P k.1 \ {i}, call.xBar ℓ j) := (rfl)

/-- Predicate asserting that dataset `D` retains all boundary and near-boundary query-response
pairs of `call` for facet indices `i ∈ J` (`sec/app.tex:237-261`). -/
def RetainsQueriesOn (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) (J : Finset (Fin m))
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i ∈ J, ∀ j : Fin r,
    (call.xBar i j, wStar (P_DM.toEuclideanLin (call.xBar i j))) ∈ D) ∧
  (∀ i ∈ J, ∀ (k : facetVertices hP i) (j : Fin r),
    (call.nearBoundaryQuery i k j,
      wStar (P_DM.toEuclideanLin (call.nearBoundaryQuery i k j))) ∈ D)

theorem retainsQueriesOn_def (call : BoundarySamplingCall P hP P_a M r) (wStar P_DM J D) :
    call.RetainsQueriesOn wStar P_DM J D =
      ((∀ i ∈ J, ∀ j : Fin r,
          (call.xBar i j, wStar (P_DM.toEuclideanLin (call.xBar i j))) ∈ D) ∧
        (∀ i ∈ J, ∀ (k : facetVertices hP i) (j : Fin r),
          (call.nearBoundaryQuery i k j,
            wStar (P_DM.toEuclideanLin (call.nearBoundaryQuery i k j))) ∈ D)) := (rfl)

/-- Full-polytope query retention (`J = Finset.univ`, `algo:edge-sampling`). -/
def RetainsQueries (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : Prop :=
  call.RetainsQueriesOn wStar P_DM Finset.univ D

theorem retainsQueries_def (call : BoundarySamplingCall P hP P_a M r) (wStar P_DM D) :
    call.RetainsQueries wStar P_DM D = call.RetainsQueriesOn wStar P_DM Finset.univ D := (rfl)

/-- Finite query-response dataset assembled by Restricted Boundary Sampling on facet subset `J`
(`sec/app.tex:260-261`). -/
noncomputable def toListOn (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) (J : Finset (Fin m)) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  J.toList.flatMap fun i ↦
    (List.finRange r).flatMap fun j ↦
      (call.xBar i j, wStar (P_DM.toEuclideanLin (call.xBar i j))) ::
        (facetVertices hP i).toList.attach.map fun ⟨w, hw⟩ ↦
          let k : facetVertices hP i := ⟨w, Finset.mem_toList.mp hw⟩
          (call.nearBoundaryQuery i k j,
            wStar (P_DM.toEuclideanLin (call.nearBoundaryQuery i k j)))

theorem toListOn_def (call : BoundarySamplingCall P hP P_a M r) (wStar P_DM J) :
    call.toListOn wStar P_DM J =
      (J.toList.flatMap fun i ↦
        (List.finRange r).flatMap fun j ↦
          (call.xBar i j, wStar (P_DM.toEuclideanLin (call.xBar i j))) ::
            (facetVertices hP i).toList.attach.map fun ⟨w, hw⟩ ↦
              let k : facetVertices hP i := ⟨w, Finset.mem_toList.mp hw⟩
              (call.nearBoundaryQuery i k j,
                wStar (P_DM.toEuclideanLin (call.nearBoundaryQuery i k j)))) := (rfl)

/-- Complete finite query-response dataset returned by Boundary Sampling (`algo:edge-sampling`). -/
noncomputable def toList (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  call.toListOn wStar P_DM Finset.univ

theorem toList_def (call : BoundarySamplingCall P hP P_a M r) (wStar P_DM) :
    call.toList wStar P_DM = call.toListOn wStar P_DM Finset.univ := (rfl)

/-- `call.toListOn wStar P_DM J` retains every boundary and near-boundary query for `i ∈ J`. -/
theorem retainsQueriesOn_toListOn (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) (J : Finset (Fin m)) :
    call.RetainsQueriesOn wStar P_DM J (call.toListOn wStar P_DM J) := by
  refine ⟨fun i hi j ↦ ?_, fun i hi k j ↦ ?_⟩
  · rw [toListOn_def, List.mem_flatMap]
    exact ⟨i, Finset.mem_toList.mpr hi,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_self⟩⟩
  · rw [toListOn_def, List.mem_flatMap]
    refine ⟨i, Finset.mem_toList.mpr hi, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨⟨k.1, Finset.mem_toList.mpr k.2⟩, List.mem_attach _ _, rfl⟩)

/-- `call.toList wStar P_DM` retains every boundary and near-boundary query across all facets. -/
theorem retainsQueries_toList (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) :
    call.RetainsQueries wStar P_DM (call.toList wStar P_DM) :=
  call.retainsQueriesOn_toListOn wStar P_DM Finset.univ

/-- Query count of Restricted Boundary Sampling (`call.toListOn wStar P_DM J`) on facet subset
`J` (`sec/app.tex:260-261, 373`). -/
theorem length_toListOn (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) (J : Finset (Fin m)) :
    (call.toListOn wStar P_DM J).length = r * ∑ i ∈ J, (1 + (facetVertices hP i).card) := by
  rw [toListOn_def, List.length_flatMap]
  have hmap : (J.toList.map fun i ↦
      ((List.finRange r).flatMap fun j ↦
        (call.xBar i j, wStar (P_DM.toEuclideanLin (call.xBar i j))) ::
          (facetVertices hP i).toList.attach.map fun ⟨w, hw⟩ ↦
            let k : facetVertices hP i := ⟨w, Finset.mem_toList.mp hw⟩
            (call.nearBoundaryQuery i k j,
              wStar (P_DM.toEuclideanLin (call.nearBoundaryQuery i k j)))).length) =
      J.toList.map (fun i ↦ r * (1 + (facetVertices hP i).card)) :=
    List.map_congr_left fun i _ ↦ by rw [List.length_flatMap]; simp [Nat.add_comm]
  rw [hmap, Finset.sum_map_toList, Finset.mul_sum]

/-- A complete Boundary Sampling call (`algo:edge-sampling`) issues
`r * (m + ∑ w ∈ hP.vertices, (activeFacets P w).card)` queries, counting repeated contexts
separately (`sec/app.tex:373`). -/
theorem length_toList (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) :
    (call.toList wStar P_DM).length =
      r * (m + ∑ w ∈ hP.vertices, (activeFacets P w).card) := by
  classical
  rw [toList_def, call.length_toListOn, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  congr 2
  have hfac : ∀ i : Fin m, (facetVertices hP i).card =
      ∑ w ∈ hP.vertices, if i ∈ activeFacets P w then 1 else 0 := fun i ↦ by
    rw [show facetVertices hP i = hP.vertices.filter (fun w ↦ i ∈ activeFacets P w) by
      ext w; simp [mem_facetVertices_iff], Finset.card_filter]
  simp_rw [hfac]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.card_filter]
  exact congrArg Finset.card (by ext i; simp)

end BoundarySamplingCall

/-- Every full-row-rank matrix `P_a` (`P_a.rank = n`) admits a valid `BoundarySamplingCall` with
`d - n + 1` linearly independent boundary representatives per facet (`algo:edge-sampling`). -/
theorem exists_boundarySamplingCall {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {P_a : Matrix (Fin n) (Fin d) ℝ}
    (hrank_a : P_a.rank = n) (M : ℝ) :
    Nonempty (BoundarySamplingCall P hP P_a M (d - n + 1)) := by
  have hn_le_d : n ≤ d := by
    have hle := LinearMap.finrank_range_le P_a.toEuclideanLin
    rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank_a,
      finrank_euclideanSpace_fin] at hle
  have hK_dim : Module.finrank ℝ (LinearMap.ker P_a.toEuclideanLin) = d - n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P_a.toEuclideanLin
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank_a,
      finrank_euclideanSpace_fin] at hrn
    omega
  let K := LinearMap.ker P_a.toEuclideanLin
  let b : Module.Basis (Fin (d - n)) ℝ K := (Module.finBasis ℝ K).reindex (finCongr hK_dim)
  choose x0 hx0 using fun i : Fin m ↦ exists_preimage_of_rank_eq hrank_a (P.inwardNormal i)
  let xBar : Fin m → Fin (d - n + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦
    Fin.cases (x0 i) (fun s : Fin (d - n) ↦ x0 i + (b s : EuclideanSpace ℝ (Fin d)))
  refine ⟨⟨xBar, fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · refine Fin.cases (hx0 i) (fun s ↦ ?_) j
    simp only [xBar, Fin.cases_succ, map_add, hx0 i, LinearMap.mem_ker.mp (b s).2, add_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [xBar, Fin.cases_zero, Fin.cases_succ, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, ← add_assoc, ← add_smul] at hg
    have hmap0 : (g 0 + ∑ s : Fin (d - n), g s.succ) • P.inwardNormal i = 0 := by
      have h := congrArg P_a.toEuclideanLin hg
      simpa only [map_add, map_smul, map_sum, hx0 i, LinearMap.mem_ker.mp (b _).2, smul_zero,
        Finset.sum_const_zero, add_zero, map_zero] using h
    have hcoeff0 : g 0 + ∑ s : Fin (d - n), g s.succ = 0 :=
      (smul_eq_zero.mp hmap0).resolve_right (P.inwardNormal_ne_zero (hP.row_ne_zero i))
    rw [hcoeff0, zero_smul, zero_add] at hg
    have hg_K : ∑ s : Fin (d - n), g s.succ • b s = 0 := Subtype.ext (by simpa using hg)
    have hsucc0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun s ↦ g s.succ) hg_K
    have hg0 : g 0 = 0 := by
      have hsum0 : ∑ s : Fin (d - n), g s.succ = 0 := Finset.sum_eq_zero fun s _ ↦ hsucc0 s
      linarith
    exact fun j ↦ Fin.cases hg0 hsucc0 j

end SamplingConstructions

end Papers.arxiv_2610_29918
