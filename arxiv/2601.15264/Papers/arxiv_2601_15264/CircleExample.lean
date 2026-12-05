module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Martin, "Dynamics of self-maps in
   their primal topologies", arXiv:2601.15264, https://arxiv.org/abs/2601.15264. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2601_15264.Examples

import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Circle Power Map in Usual and Primal Topologies

This module formalizes Example 11 (`exa-1`, lines 269–276) of Section 4 of José C. Martín,
*"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`), comparing the dynamics
of $f(z) = z^m$ ($m \ge 2$) on `Circle` under the usual metric topology and under
`primalTopology` $f$, together with the componentwise topological conjugacies to `modShiftDivMap`
and `shiftDivMap`, under standard Lean axioms.

## Main declarations

- **Circle power map and fibers**: `circlePow`, `circlePow_def`, `circlePow_apply`,
  `circlePow_iterate`, `continuous_circlePow`, `surjective_circlePow`, `circlePowFiberEquiv`, and
  `ncard_preimage_singleton_circlePow`.
- **Usual topology on `Circle`**: `connectedSpace_circle`,
  `isCompatibleQuasiUniformity_uniformity_circle`, `isSensitiveToInitialConditions_circlePow`,
  `dense_periodicPts_circlePow`, `omegaSet_nonempty_circlePow`, `exists_omegaSet_eq_univ_circlePow`,
  `omegaSet_eq_univ_implies_isMartinsTransitivePt`, `isMartinsTransitive_circlePow`,
  `isAYChaotic_circlePow`, `isDChaotic_circlePow`, and `nonwanderingSet_circlePow`.
- **Primal topology on `Circle`**: `nonwanderingSet_primalTopology_circlePow`,
  `countable_funcGraphComp_circlePow`,
  `uncountable_range_connectedComponent_primalTopology_circlePow`,
  `mapsTo_connectedComponent_primalTopology_circlePow`,
  `not_isMartinsTransitive_primalTopology_circlePow`, `isLyapunovStable_primalTopology_circlePow`,
  `not_isSensitiveToInitialConditions_primalTopology_circlePow`,
  `not_isAYChaotic_primalTopology_circlePow`, `not_isDChaotic_primalTopology_circlePow`,
  `isLyapunovStable_restrict_connectedComponent_subtype_circlePow`,
  `not_isSensitiveToInitialConditions_restrict_connectedComponent_subtype_circlePow`, and
  `not_isAYChaotic_restrict_connectedComponent_subtype_circlePow`.
- **Component conjugacies and non-vacuity**:
  `exists_mem_connectedComponent_periodicPts_of_mem_singlePreperiodicSet`,
  `connectedComponent_conjugate_modShiftDivMap_circlePow`,
  `connectedComponent_eventuallyPeriodic_dynamics_circlePow`,
  `disjoint_connectedComponent_periodicPts_of_notMem_singlePreperiodicSet`,
  `connectedComponent_conjugate_shiftDivMap_circlePow`,
  `connectedComponent_not_eventuallyPeriodic_dynamics_circlePow`,
  `exists_mem_singlePreperiodicSet_circlePow`, and
  `exists_notMem_singlePreperiodicSet_circlePow`.

## Source correspondence

- Lines 269–271 (`exa-1`, usual topology): `circlePow`, `connectedSpace_circle`,
  `continuous_circlePow`, `isCompatibleQuasiUniformity_uniformity_circle`,
  `isSensitiveToInitialConditions_circlePow`, `dense_periodicPts_circlePow`,
  `omegaSet_nonempty_circlePow`, `exists_omegaSet_eq_univ_circlePow`,
  `isMartinsTransitive_circlePow`, `isDChaotic_circlePow`, `nonwanderingSet_circlePow`.
- Line 273 (`exa-1`, primal topology): `surjective_circlePow`,
  `nonwanderingSet_primalTopology_circlePow`, `countable_funcGraphComp_circlePow`,
  `uncountable_range_connectedComponent_primalTopology_circlePow`,
  `mapsTo_connectedComponent_primalTopology_circlePow`,
  `not_isMartinsTransitive_primalTopology_circlePow`, `isLyapunovStable_primalTopology_circlePow`,
  `not_isSensitiveToInitialConditions_primalTopology_circlePow`,
  `not_isAYChaotic_primalTopology_circlePow`,
  `isLyapunovStable_restrict_connectedComponent_subtype_circlePow`,
  `not_isSensitiveToInitialConditions_restrict_connectedComponent_subtype_circlePow`,
  `not_isAYChaotic_restrict_connectedComponent_subtype_circlePow`.
- Lines 275–276 (`exa-1`, component conjugacies):
  `exists_mem_connectedComponent_periodicPts_of_mem_singlePreperiodicSet`,
  `connectedComponent_conjugate_modShiftDivMap_circlePow`,
  `connectedComponent_eventuallyPeriodic_dynamics_circlePow`,
  `disjoint_connectedComponent_periodicPts_of_notMem_singlePreperiodicSet`,
  `connectedComponent_conjugate_shiftDivMap_circlePow`, and
  `connectedComponent_not_eventuallyPeriodic_dynamics_circlePow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15264

open Set Function Filter Real Complex
open scoped Topology Uniformity

section CirclePowMap

/-- The self-map $f(z) = z^m$ on the unit circle `Circle`. -/
noncomputable def circlePow (m : ℕ) (z : Circle) : Circle := z ^ m

/-- Definitional unfolding of `circlePow`. -/
lemma circlePow_def (m : ℕ) : circlePow m = fun z : Circle ↦ z ^ m := rfl

/-- Evaluation of `circlePow` on a point of `Circle`. -/
@[simp]
lemma circlePow_apply (m : ℕ) (z : Circle) : circlePow m z = z ^ m := rfl

/-- Explicit formula for the $k$-th iterate of `circlePow`: $(z \mapsto z^m)^{[k]}(z) = z^{m^k}$.
-/
theorem circlePow_iterate (m k : ℕ) (z : Circle) : (circlePow m)^[k] z = z ^ (m ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, circlePow_apply, ← pow_mul, pow_succ]

/-- For every $m \in \mathbb{N}$, `circlePow` $m$ is continuous in the usual topology on
`Circle`. -/
theorem continuous_circlePow (m : ℕ) : Continuous (circlePow m) := by
  simpa only [circlePow_def] using continuous_pow m

/-- For every $m > 0$, `circlePow` $m$ is surjective on `Circle`. -/
theorem surjective_circlePow {m : ℕ} (hm : 0 < m) : Function.Surjective (circlePow m) := by
  intro w
  refine ⟨Circle.exp (Complex.arg w / m), ?_⟩
  rw [circlePow_apply, ← Circle.exp_natCast_mul]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mul_div_cancel₀ _ hmR, Circle.exp_arg]

/-- For $m > 0$, the fiber of `circlePow` $m$ over any $c \in \mathrm{Circle}$ is in bijection with
$\mathrm{Fin}\,m$. -/
noncomputable def circlePowFiberEquiv {m : ℕ} (hm : 0 < m) (c : Circle) :
    Fin m ≃ {q : Circle // circlePow m q = c} where
  toFun r := ⟨Circle.exp ((Complex.arg c + 2 * π * r.1) / m), by
    rw [circlePow_apply, ← Circle.exp_natCast_mul]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [mul_div_cancel₀ _ hmR, Circle.exp_add, Circle.exp_arg,
      show 2 * π * (r.1 : ℝ) = ((r.1 : ℤ) : ℝ) * (2 * π) by norm_cast; ring,
      Circle.exp_int_mul_two_pi, mul_one]⟩
  invFun q :=
    let hq2 : q.1 ^ m = c := q.2
    let hex : ∃ k : ℤ, (m : ℝ) * Complex.arg q.1 = Complex.arg c + k * (2 * π) :=
      Circle.exp_eq_exp.mp (by rw [Circle.exp_natCast_mul, Circle.exp_arg, hq2, Circle.exp_arg])
    let k : ℤ := Classical.choose hex
    ⟨(k % (m : ℤ)).toNat, by
      have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
      have h0 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hmZ.ne'
      have hlt : k % (m : ℤ) < m := Int.emod_lt_of_pos k hmZ
      omega⟩
  left_inv r := by
    dsimp only
    let q : Circle := Circle.exp ((Complex.arg c + 2 * π * r.1) / m)
    have hq2 : q ^ m = c := by
      dsimp [q]; rw [← Circle.exp_natCast_mul]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [mul_div_cancel₀ _ hmR, Circle.exp_add, Circle.exp_arg,
        show 2 * π * (r.1 : ℝ) = ((r.1 : ℤ) : ℝ) * (2 * π) by norm_cast; ring,
        Circle.exp_int_mul_two_pi, mul_one]
    let hex : ∃ k : ℤ, (m : ℝ) * Complex.arg q = Complex.arg c + k * (2 * π) :=
      Circle.exp_eq_exp.mp (by rw [Circle.exp_natCast_mul, Circle.exp_arg, hq2, Circle.exp_arg])
    let k : ℤ := Classical.choose hex
    have hk : (m : ℝ) * Complex.arg q = Complex.arg c + k * (2 * π) := Classical.choose_spec hex
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp (show Circle.exp (Complex.arg q) =
        Circle.exp ((Complex.arg c + 2 * π * r.1) / m) by rw [Circle.exp_arg])
    have hk_eq : (k : ℝ) = ((r.1 : ℤ) + (m : ℤ) * j : ℤ) := by
      have hmul : (m : ℝ) * Complex.arg q =
          Complex.arg c + 2 * π * r.1 + (m : ℝ) * j * (2 * π) := by
        rw [hj]; field_simp [Nat.cast_ne_zero.mpr hm.ne']
      rw [hk] at hmul
      have hsame : (k : ℝ) * (2 * π) = (((r.1 : ℤ) + (m : ℤ) * j : ℤ) : ℝ) * (2 * π) := by
        push_cast; linarith
      exact mul_right_cancel₀ Real.two_pi_pos.ne' hsame
    have hk_int : k = (r.1 : ℤ) + (m : ℤ) * j := Int.cast_injective hk_eq
    ext
    change (k % (m : ℤ)).toNat = r.1
    rw [hk_int, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg r.1) (by exact_mod_cast r.2), Int.toNat_natCast]
  right_inv q := by
    dsimp only
    have hq2 : q.1 ^ m = c := q.2
    have hex : ∃ k : ℤ, (m : ℝ) * Complex.arg q.1 = Complex.arg c + k * (2 * π) :=
      Circle.exp_eq_exp.mp (by rw [Circle.exp_natCast_mul, Circle.exp_arg, hq2, Circle.exp_arg])
    let k : ℤ := Classical.choose hex
    have hk : (m : ℝ) * Complex.arg q.1 = Complex.arg c + k * (2 * π) := Classical.choose_spec hex
    apply Subtype.ext
    dsimp only
    have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hmod_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hmZ.ne'
    have hdiv : k = (m : ℤ) * (k / m) + k % m := (Int.mul_ediv_add_emod k m).symm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have harg : (Complex.arg c + 2 * π * (((k % (m : ℤ)).toNat : ℕ) : ℝ)) / m =
        Complex.arg q.1 - ((k / m : ℤ) : ℝ) * (2 * π) := by
      have hcast : (((k % (m : ℤ)).toNat : ℕ) : ℝ) = ((k % (m : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hmod_nonneg
      have hdivR : (k : ℝ) = (m : ℝ) * (k / m : ℤ) + (k % m : ℤ) := by exact_mod_cast hdiv
      rw [hdivR] at hk
      rw [hcast]
      field_simp [hmR]
      ring_nf at hk ⊢
      linarith
    rw [harg, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]

/-- Every singleton preimage under `circlePow` $m$ ($m > 0$) has cardinality $m$. -/
theorem ncard_preimage_singleton_circlePow {m : ℕ} (hm : 0 < m) (c : Circle) :
    {q : Circle | circlePow m q = c}.ncard = m := by
  let e : {q : Circle // circlePow m q = c} ≃ ↑{q : Circle | circlePow m q = c} :=
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr ((circlePowFiberEquiv hm c).trans e), Nat.card_fin]

end CirclePowMap

section CircleUsualTopology

/-- In the usual topology, `Circle` is connected. -/
theorem connectedSpace_circle : ConnectedSpace Circle := inferInstance

/-- The metric uniformity `(uniformity Circle).sets` is a compatible quasi-uniformity on
`Circle`. -/
theorem isCompatibleQuasiUniformity_uniformity_circle :
    QuasiUniformity.IsCompatibleQuasiUniformity (uniformity Circle).sets :=
  ⟨(isSymmetricUniformity_uniformity Circle).isQuasiUniformity,
    QuasiUniformity.inducedTopology_uniformity Circle⟩

private lemma dist_neg_self_circle (u : Circle) : dist u (-u) = 2 := by
  change dist (u : ℂ) (-(u : ℂ)) = 2
  rw [Complex.dist_eq, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, Circle.norm_coe,
    mul_one]

/-- For $m \ge 2$, `circlePow` $m$ is sensitive to initial conditions on `Circle` with respect to
the metric uniformity `(uniformity Circle).sets`. -/
theorem isSensitiveToInitialConditions_circlePow {m : ℕ} (hm : 2 ≤ m) :
    IsSensitiveToInitialConditions (uniformity Circle).sets (circlePow m) := by
  refine ⟨{p : Circle × Circle | dist p.1 p.2 < 2}, Metric.dist_mem_uniformity (by norm_num),
    fun x hx ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp hx with ⟨δ, hδpos, hδ⟩
  have hm_gt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have htend_pow : Tendsto (fun k : ℕ ↦ π / (m : ℝ) ^ k) atTop (𝓝 0) := by
    rw [← mul_zero π]
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hm_gt)).const_mul π
  have htend_dist : Tendsto (fun k : ℕ ↦ dist x (x * Circle.exp (π / (m : ℝ) ^ k)))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ dist x (x * Circle.exp t)) :=
      continuous_const.dist (continuous_const.mul Circle.exp.continuous)
    have h0 : dist x (x * Circle.exp 0) = 0 := by simp
    rw [← h0]
    exact (hcont.tendsto 0).comp htend_pow
  obtain ⟨k, hk⟩ := (htend_dist.eventually (gt_mem_nhds hδpos)).exists
  let y : Circle := x * Circle.exp (π / (m : ℝ) ^ k)
  have hy_stay : y ∈ orbitStaySet (circlePow m) x {p : Circle × Circle | dist p.1 p.2 < 2} :=
    hδ (Metric.mem_ball'.mpr hk)
  have hlt2 : dist ((circlePow m)^[k] x) ((circlePow m)^[k] y) < 2 := hy_stay k
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hy_iter : (circlePow m)^[k] y = -((circlePow m)^[k] x) := by
    rw [circlePow_iterate, circlePow_iterate, mul_pow, ← Circle.exp_natCast_mul]
    have harg : ((m ^ k : ℕ) : ℝ) * (π / (m : ℝ) ^ k) = π := by
      rw [Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero k hm_ne)]
    rw [harg]
    have hexp_pi : Circle.exp π = -1 := by
      ext; rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
    rw [hexp_pi, mul_neg_one]
  rw [hy_iter, dist_neg_self_circle] at hlt2
  linarith

/-- For $m \ge 2$, the periodic points of `circlePow` $m$ are dense in `Circle`. -/
theorem dense_periodicPts_circlePow {m : ℕ} (hm : 2 ≤ m) :
    Dense (Function.periodicPts (circlePow m)) := by
  rw [Metric.dense_iff]
  intro w ε hε
  have hcont : ContinuousAt Circle.exp (Complex.arg w) := Circle.exp.continuous.continuousAt
  rcases Metric.continuousAt_iff.mp hcont ε hε with ⟨δ, hδpos, hδ⟩
  have htend : Tendsto (fun k : ℕ ↦ 2 * π / ((m ^ k - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ ((m ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      have hm_gt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      obtain ⟨k, hk⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hm_gt).eventually_ge_atTop (b + 1)).exists
      refine ⟨max k 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ m ^ n := Nat.one_le_pow n m (by omega)
      have hsub : ((m ^ n - 1 : ℕ) : ℝ) = (m : ℝ) ^ n - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one, Nat.cast_pow]
      rw [hsub]
      have hk1 : (m : ℝ) ^ k ≤ (m : ℝ) ^ n :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (le_trans (le_max_left _ _) hn)
      linarith
    rw [← mul_zero (2 * π)]
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_atTop_zero.comp hlim).const_mul (2 * π)
  obtain ⟨k, hk_lt, hk_ge⟩ :=
    ((htend.eventually (gt_mem_nhds hδpos)).and (eventually_ge_atTop 1)).exists
  have hm_gt : 1 < m ^ k := one_lt_pow₀ (by omega) (by omega)
  have hM_pos : 0 < ((m ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m ^ k - 1)
  let j : ℤ := Int.floor (Complex.arg w * ((m ^ k - 1 : ℕ) : ℝ) / (2 * π))
  let θ : ℝ := 2 * π * (j : ℝ) / ((m ^ k - 1 : ℕ) : ℝ)
  let z : Circle := Circle.exp θ
  have hj_le : (j : ℝ) ≤ Complex.arg w * ((m ^ k - 1 : ℕ) : ℝ) / (2 * π) := Int.floor_le _
  have hj_lt : Complex.arg w * ((m ^ k - 1 : ℕ) : ℝ) / (2 * π) < (j : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hdist_θ : dist θ (Complex.arg w) < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hpi := Real.two_pi_pos
    have hmul1 : θ ≤ Complex.arg w := by
      dsimp [θ]
      rw [div_le_iff₀ hM_pos]
      have := (le_div_iff₀ hpi).mp hj_le
      linarith
    have hmul2 : Complex.arg w - θ < 2 * π / ((m ^ k - 1 : ℕ) : ℝ) := by
      dsimp [θ]
      have htmp := (div_lt_iff₀ hpi).mp hj_lt
      have hsub : Complex.arg w - 2 * π * (j : ℝ) / ((m ^ k - 1 : ℕ) : ℝ) =
          (Complex.arg w * ((m ^ k - 1 : ℕ) : ℝ) - 2 * π * (j : ℝ)) /
            ((m ^ k - 1 : ℕ) : ℝ) := by
        field_simp [hM_pos.ne']
      rw [hsub]
      exact div_lt_div_of_pos_right (by linarith) hM_pos
    constructor <;> linarith
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_ball]
    simpa only [Circle.exp_arg] using hδ hdist_θ
  · refine ⟨k, by omega, ?_⟩
    change (circlePow m)^[k] z = z
    rw [circlePow_iterate]
    have hexp_M : z ^ (m ^ k - 1) = 1 := by
      dsimp [z, θ]
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hM_pos.ne',
        show 2 * π * (j : ℝ) = (j : ℝ) * (2 * π) by ring]
      exact Circle.exp_int_mul_two_pi j
    have hsplit : m ^ k = (m ^ k - 1) + 1 := (Nat.sub_add_cancel hm_gt.le).symm
    rw [hsplit, pow_add, pow_one, hexp_M, one_mul]

/-- Every point $x \in \mathrm{Circle}$ has nonempty $\omega$-limit set under `circlePow` $m$ in the
usual topology. -/
theorem omegaSet_nonempty_circlePow (m : ℕ) (x : Circle) :
    (omegaSet (circlePow m) x).Nonempty := by
  rw [omegaSet_eq_omegaLimit]
  exact nonempty_omegaLimit Filter.atTop (fun n y ↦ (circlePow m)^[n] y) {x}
    (Set.singleton_nonempty x)

private lemma exists_next_circleInterval {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} {k : ℕ}
    (hlen : b - a = 2 * π / (m : ℝ) ^ k) (target : Circle) (n : ℕ) :
    ∃ (a' b' : ℝ) (k' : ℕ), k < k' ∧ a ≤ a' ∧ b' ≤ b ∧
      b' - a' = 2 * π / (m : ℝ) ^ k' ∧
      ∀ t ∈ Set.Icc a' b', dist ((circlePow m)^[k] (Circle.exp t)) target < 1 / ((n : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  have him_univ :
      Circle.exp '' Set.Icc ((m : ℝ) ^ k * a) ((m : ℝ) ^ k * a + 2 * π) = Set.univ := by
    rw [Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
  have htarget : target ∈ Circle.exp '' Set.Icc ((m : ℝ) ^ k * a) ((m : ℝ) ^ k * a + 2 * π) :=
    him_univ ▸ Set.mem_univ target
  rcases htarget with ⟨y, ⟨hy1, hy2⟩, hy_exp⟩
  let c : ℝ := y / (m : ℝ) ^ k
  have hc_a : a ≤ c := (le_div_iff₀ hm_pos).mpr (by linarith)
  have hc_b : c ≤ b := by
    rw [div_le_iff₀ hm_pos]
    have hmb : (m : ℝ) ^ k * b = (m : ℝ) ^ k * a + 2 * π := by
      have : b = a + 2 * π / (m : ℝ) ^ k := by linarith
      rw [this, mul_add, mul_div_cancel₀ _ hm_pos.ne']
    linarith
  have hc_hit : (circlePow m)^[k] (Circle.exp c) = target := by
    rw [circlePow_iterate, ← Circle.exp_natCast_mul, Nat.cast_pow]
    change Circle.exp ((m : ℝ) ^ k * (y / (m : ℝ) ^ k)) = target
    rw [mul_div_cancel₀ _ hm_pos.ne', hy_exp]
  have hcont : ContinuousAt (fun t : ℝ ↦ (circlePow m)^[k] (Circle.exp t)) c :=
    ((continuous_pow (m ^ k)).comp Circle.exp.continuous).continuousAt.congr
      (Eventually.of_forall fun t ↦ (circlePow_iterate m k (Circle.exp t)).symm)
  rcases Metric.continuousAt_iff.mp hcont (1 / ((n : ℝ) + 1)) (by positivity) with
    ⟨δ, hδpos, hδ⟩
  have hba_pos : 0 < (b - a) / 2 := by rw [hlen]; positivity
  have hm_gt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have htend : Tendsto (fun j : ℕ ↦ 2 * π / (m : ℝ) ^ j) atTop (𝓝 0) := by
    rw [← mul_zero (2 * π)]
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hm_gt)).const_mul _
  obtain ⟨k', hk'_lt, hk'_gt⟩ :=
    ((htend.eventually (gt_mem_nhds (lt_min hδpos hba_pos))).and (eventually_gt_atTop k)).exists
  let w : ℝ := 2 * π / (m : ℝ) ^ k'
  have hw_pos : 0 < w := by positivity
  have hw_δ : w < δ := lt_of_lt_of_le hk'_lt (min_le_left _ _)
  have hw_half : w < (b - a) / 2 := lt_of_lt_of_le hk'_lt (min_le_right _ _)
  by_cases hmid : c ≤ (a + b) / 2
  · refine ⟨c, c + w, k', hk'_gt, hc_a, by linarith, by ring, fun t ht ↦ ?_⟩
    rw [← hc_hit]
    refine hδ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · refine ⟨c - w, c, k', hk'_gt, by linarith, hc_b, by ring, fun t ht ↦ ?_⟩
    rw [← hc_hit]
    refine hδ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

private structure CircleIntervalState (m : ℕ) where
  a : ℝ
  b : ℝ
  k : ℕ
  hlen : b - a = 2 * π / (m : ℝ) ^ k

/-- For $m \ge 2$, there exists a point $x \in \mathrm{Circle}$ with dense forward orbit tail,
$\omega(x) = \mathrm{Set.univ}$, under `circlePow` $m$ in the usual topology. -/
theorem exists_omegaSet_eq_univ_circlePow {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : Circle, omegaSet (circlePow m) x = Set.univ := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Circle
  let next := fun (n : ℕ) (s : CircleIntervalState m) ↦
    let h := exists_next_circleInterval hm s.hlen (u n.unpair.1) n
    (⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.2.2.2.1⟩ : CircleIntervalState m)
  let seq : ℕ → CircleIntervalState m :=
    Nat.rec ⟨0, 2 * π, 0, by simp⟩ next
  have ha_le_b : ∀ n, (seq n).a ≤ (seq n).b := fun n ↦ by
    have hlen : (seq n).b - (seq n).a = 2 * π / (m : ℝ) ^ (seq n).k := (seq n).hlen
    have hpos : 0 ≤ 2 * π / (m : ℝ) ^ (seq n).k := by positivity
    linarith
  have hstep_sub : ∀ n, (seq n).a ≤ (seq (n + 1)).a ∧ (seq (n + 1)).b ≤ (seq n).b := fun n ↦ by
    let h := exists_next_circleInterval hm (seq n).hlen (u n.unpair.1) n
    have hspec := h.choose_spec.choose_spec.choose_spec
    exact ⟨hspec.2.1, hspec.2.2.1⟩
  have hk_strict : StrictMono (fun n ↦ (seq n).k) := strictMono_nat_of_lt_succ fun n ↦ by
    let h := exists_next_circleInterval hm (seq n).hlen (u n.unpair.1) n
    exact h.choose_spec.choose_spec.choose_spec.1
  have ha_mono : Monotone (fun n ↦ (seq n).a) :=
    monotone_nat_of_le_succ fun n ↦ (hstep_sub n).1
  have hb_anti : Antitone (fun n ↦ (seq n).b) :=
    antitone_nat_of_succ_le fun n ↦ (hstep_sub n).2
  have ha_le_all_b : ∀ i j, (seq i).a ≤ (seq j).b := fun i j ↦
    le_trans (ha_mono (le_max_left i j))
      (le_trans (ha_le_b (max i j)) (hb_anti (le_max_right i j)))
  let x₀ : ℝ := sSup (Set.range fun n ↦ (seq n).a)
  have hx₀_mem : ∀ n, x₀ ∈ Set.Icc (seq n).a (seq n).b := fun n ↦
    ⟨le_csSup ⟨(seq 0).b, fun y ⟨i, hi⟩ ↦ hi ▸ ha_le_all_b i 0⟩ ⟨n, rfl⟩,
      csSup_le (Set.range_nonempty _) fun y ⟨i, hi⟩ ↦ hi ▸ ha_le_all_b i n⟩
  let x : Circle := Circle.exp x₀
  refine ⟨x, Set.eq_univ_of_forall fun y ↦ ?_⟩
  rw [mem_omegaSet_iff]
  intro K
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hu y (ε / 2) (half_pos hε)
  rw [dist_comm] at hj
  obtain ⟨M, hM1, hM2⟩ :
      ∃ M : ℕ, 1 / ((Nat.pair j M : ℝ) + 1) < ε / 2 ∧ K ≤ (seq (Nat.pair j M)).k := by
    have hpair_ge : ∀ M : ℕ, M ≤ Nat.pair j M := fun M ↦ Nat.right_le_pair j M
    have htend1 : Tendsto (fun M : ℕ ↦ 1 / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨M₀, hM₀⟩ := (htend1.eventually (gt_mem_nhds (half_pos hε))).exists
    let M := max M₀ K
    refine ⟨M, ?_, le_trans (le_max_right M₀ K)
      (le_trans (hpair_ge M) (hk_strict.id_le (Nat.pair j M)))⟩
    have hle1 : (M₀ : ℝ) ≤ (Nat.pair j M : ℝ) := by
      exact_mod_cast le_trans (le_max_left M₀ K) (hpair_ge M)
    have hlt1 : 1 / ((Nat.pair j M : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_of_le_of_lt hlt1 hM₀
  let n := Nat.pair j M
  let k := (seq n).k
  have hk_ge : K ≤ k := hM2
  refine ⟨(circlePow m)^[k] x,
    ⟨k - K, by dsimp only; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk_ge]⟩, ?_⟩
  have hhit : dist ((circlePow m)^[k] x) (u n.unpair.1) < 1 / ((n : ℝ) + 1) := by
    let h := exists_next_circleInterval hm (seq n).hlen (u n.unpair.1) n
    exact h.choose_spec.choose_spec.choose_spec.2.2.2.2 x₀ (hx₀_mem (n + 1))
  have hunp : n.unpair.1 = j := by simp [n]
  rw [hunp] at hhit
  rw [dist_comm]
  calc dist ((circlePow m)^[k] x) y
      ≤ dist ((circlePow m)^[k] x) (u j) + dist (u j) y := dist_triangle _ _ _
    _ < 1 / ((n : ℝ) + 1) + ε / 2 := add_lt_add hhit hj
    _ < ε / 2 + ε / 2 := add_lt_add_left hM1 _
    _ = ε := add_halves ε

/-- If $\omega_f(x) = \mathrm{Set.univ}$ on any topological space, then $x$ is a transitive point
(`IsMartinsTransitivePt`) of $f$. -/
theorem omegaSet_eq_univ_implies_isMartinsTransitivePt {X : Type*} [TopologicalSpace X]
    {f : X → X} {x : X} (hx : omegaSet f x = Set.univ) :
    IsMartinsTransitivePt f x := by
  intro U hU ⟨y, hyU⟩ n
  have hy_cl : y ∈ closure (orbit f (f^[n] x)) :=
    mem_omegaSet_iff.mp (hx ▸ Set.mem_univ y) n
  rcases mem_closure_iff.mp hy_cl U hU hyU with ⟨_, hzU, ⟨k, rfl⟩⟩
  refine ⟨k + n, Nat.le_add_left n k, ?_⟩
  rwa [Function.iterate_add_apply]

/-- For $m \ge 2$, `circlePow` $m$ is transitive (`IsMartinsTransitive`) on `Circle` in the usual
topology. -/
theorem isMartinsTransitive_circlePow {m : ℕ} (hm : 2 ≤ m) :
    IsMartinsTransitive (circlePow m) :=
  let ⟨x, hx⟩ := exists_omegaSet_eq_univ_circlePow hm
  ⟨x, omegaSet_eq_univ_implies_isMartinsTransitivePt hx⟩

/-- For $m \ge 2$, `circlePow` $m$ is Auslander--Yorke chaotic on `Circle` in the usual topology. -/
theorem isAYChaotic_circlePow {m : ℕ} (hm : 2 ≤ m) :
    IsAYChaotic (uniformity Circle).sets (circlePow m) :=
  ⟨isMartinsTransitive_circlePow hm, isSensitiveToInitialConditions_circlePow hm⟩

/-- For $m \ge 2$, `circlePow` $m$ is Devaney chaotic on `Circle` in the usual topology. -/
theorem isDChaotic_circlePow {m : ℕ} (hm : 2 ≤ m) :
    IsDChaotic (uniformity Circle).sets (circlePow m) :=
  ⟨isMartinsTransitive_circlePow hm, isSensitiveToInitialConditions_circlePow hm,
    dense_periodicPts_circlePow hm⟩

/-- For $m \ge 2$, every point of `Circle` is non-wandering (`nonwanderingSet` $f =
\mathrm{Set.univ}$) for `circlePow` $m$ in the usual topology. -/
theorem nonwanderingSet_circlePow {m : ℕ} (hm : 2 ≤ m) :
    nonwanderingSet (circlePow m) = Set.univ := by
  have herg := (isMartinsTransitive_circlePow hm).isTopologicallyErgodic
  refine Set.eq_univ_of_forall fun z ↦ ?_
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_isOpen]
  intro U hU hzU
  exact herg U U hU ⟨z, hzU⟩ hU ⟨z, hzU⟩

end CircleUsualTopology

section CirclePrimalTopology

/-- For $m > 0$, every point of `Circle` is non-wandering for `circlePow` $m$ in its primal
topology. -/
theorem nonwanderingSet_primalTopology_circlePow {m : ℕ} (hm : 0 < m) :
    @nonwanderingSet Circle (primalTopology (circlePow m)) (circlePow m) = Set.univ := by
  rw [nonwanderingSet_primalTopology_eq_limitSet, Dynamics.limitSet_eq_univ_iff_surjective]
  exact surjective_circlePow hm

private lemma finite_preimage_iterate_circlePow {m : ℕ} (hm : 0 < m) :
    ∀ (b : ℕ) (w : Circle), {y : Circle | (circlePow m)^[b] y = w}.Finite := by
  intro b
  induction b with
  | zero =>
    intro w
    simpa only [Function.iterate_zero_apply, Set.ofPred_eq_eq_singleton] using
      Set.finite_singleton w
  | succ b ih =>
    intro w
    have hstep : ∀ z : Circle, {y : Circle | circlePow m y = z}.Finite := fun z ↦ by
      have hcard : ({y : Circle | circlePow m y = z}.ncard) = m :=
        ncard_preimage_singleton_circlePow hm z
      exact Set.finite_of_ncard_pos (by rw [hcard]; exact hm)
    have hunion :
        {y : Circle | (circlePow m)^[b + 1] y = w} =
          ⋃ z ∈ {z : Circle | (circlePow m)^[b] z = w}, {y : Circle | circlePow m y = z} := by
      ext y
      simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply, Set.mem_iUnion, exists_prop]
      exact ⟨fun hy ↦ ⟨circlePow m y, hy, rfl⟩, fun ⟨z, hzw, hyz⟩ ↦ by rw [hyz]; exact hzw⟩
    rw [hunion]
    exact (ih w).biUnion fun z _ ↦ hstep z

/-- For $m > 0$, every functional graph component `Dynamics.funcGraphComp` (`circlePow` $m$) $x$
is countable. -/
theorem countable_funcGraphComp_circlePow {m : ℕ} (hm : 0 < m) (x : Circle) :
    (Dynamics.funcGraphComp (circlePow m) x).Countable := by
  have heq :
      Dynamics.funcGraphComp (circlePow m) x =
        ⋃ (a : ℕ) (b : ℕ), {y : Circle | (circlePow m)^[b] y = (circlePow m)^[a] x} := by
    ext y
    simp only [Dynamics.mem_funcGraphComp_iff, Dynamics.funcGraphRel_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact exists₂_congr fun a b ↦ eq_comm
  rw [heq]
  exact Set.countable_iUnion fun a ↦ Set.countable_iUnion fun b ↦
    (finite_preimage_iterate_circlePow hm b ((circlePow m)^[a] x)).countable

private lemma uncountable_circle : Uncountable Circle := by
  have hperf : Perfect (Set.univ : Set Circle) := by
    refine ⟨isClosed_univ, fun z _ ↦ ?_⟩
    rw [accPt_iff_nhds]
    intro U hU
    by_contra h
    push Not at h
    have hnhds : ({z} : Set Circle) ∈ nhds z :=
      Filter.mem_of_superset hU fun y hyU ↦ h y ⟨hyU, trivial⟩
    have hopen : IsOpen ({z} : Set Circle) := isOpen_iff_mem_nhds.mpr fun u hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]; exact hnhds
    rcases (isClopen_iff.mp ⟨isClosed_singleton, hopen⟩) with he | hu
    · exact Set.notMem_empty z (he ▸ Set.mem_singleton z)
    · have : -z ∈ ({z} : Set Circle) := hu ▸ Set.mem_univ _
      exact Circle.neg_ne_self z (Set.mem_singleton_iff.mp this)
  obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection ⟨1, Set.mem_univ _⟩
  rw [← not_countable_iff]
  intro _
  have hcb : Countable (ℕ → Bool) := hf.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hev := congrFun hn n
  cases hgn : g n n <;> simp [hgn] at hev

/-- For $m > 0$, `Circle` has uncountably many connected components in `primalTopology`
(`circlePow` $m$). -/
theorem uncountable_range_connectedComponent_primalTopology_circlePow {m : ℕ} (hm : 0 < m) :
    Uncountable (Set.range (@connectedComponent Circle (primalTopology (circlePow m)))) := by
  rw [← not_countable_iff]
  intro hc
  have hunc := uncountable_circle
  rw [← not_countable_iff] at hunc
  refine hunc ?_
  rw [← Set.countable_univ_iff]
  have huniv :
      (Set.univ : Set Circle) =
        ⋃ C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m))), C := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, exists_prop, exists_exists_eq_and,
      true_iff]
    exact ⟨x, @mem_connectedComponent Circle (primalTopology (circlePow m)) x⟩
  rw [huniv]
  refine (Set.countable_coe_iff.mp hc).biUnion ?_
  rintro C ⟨x, rfl⟩
  rw [connectedComponent_primalTopology_eq_funcGraphComp]
  exact countable_funcGraphComp_circlePow hm x

/-- Every connected component of `(Circle, primalTopology (circlePow m))` is forward-invariant
under `circlePow` $m$. -/
theorem mapsTo_connectedComponent_primalTopology_circlePow (m : ℕ) {C : Set Circle}
    (hC : C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m)))) :
    Set.MapsTo (circlePow m) C C := by
  rw [range_connectedComponent_primalTopology_eq_range_funcGraphComp] at hC
  exact funcGraphComp_mapsTo_of_mem_range hC

/-- Every connected component of `(Circle, primalTopology (circlePow m))` is backward-invariant
under `circlePow` $m$. -/
theorem preimage_subset_connectedComponent_primalTopology_circlePow (m : ℕ) {C : Set Circle}
    (hC : C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m)))) :
    circlePow m ⁻¹' C ⊆ C := by
  rw [range_connectedComponent_primalTopology_eq_range_funcGraphComp] at hC
  exact funcGraphComp_preimage_subset_of_mem_range hC

/-- For every $m \in \mathbb{N}$, `circlePow` $m$ is not transitive in `primalTopology`
(`circlePow` $m$). -/
theorem not_isMartinsTransitive_primalTopology_circlePow (m : ℕ) :
    ¬ @IsMartinsTransitive Circle (primalTopology (circlePow m)) (circlePow m) := by
  rw [isMartinsTransitive_primalTopology_iff]
  rintro ⟨x, hx, huniv⟩
  have hunc := uncountable_circle
  rw [← not_countable_iff] at hunc
  exact hunc (Set.countable_univ_iff.mp (huniv ▸ (finite_orbit_of_mem_periodicPts hx).countable))

/-- `circlePow` $m$ is Lyapunov stable under every compatible quasi-uniformity on its primal
topology. -/
theorem isLyapunovStable_primalTopology_circlePow (m : ℕ)
    {𝒰 : Set (Set (Circle × Circle))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity Circle
      (primalTopology (circlePow m)) 𝒰) :
    @IsLyapunovStable Circle (primalTopology (circlePow m)) 𝒰 (circlePow m) :=
  let : TopologicalSpace Circle := primalTopology (circlePow m)
  let : AlexandrovDiscrete Circle := alexandrovDiscrete_primalTopology (circlePow m)
  isLyapunovStable_of_alexandrovDiscrete (continuous_self_primalTopology (circlePow m)) h𝒰

/-- `circlePow` $m$ is not sensitive to initial conditions under any compatible quasi-uniformity
on its primal topology. -/
theorem not_isSensitiveToInitialConditions_primalTopology_circlePow (m : ℕ)
    {𝒰 : Set (Set (Circle × Circle))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity Circle
      (primalTopology (circlePow m)) 𝒰) :
    ¬ @IsSensitiveToInitialConditions Circle (primalTopology (circlePow m)) 𝒰 (circlePow m) :=
  let : TopologicalSpace Circle := primalTopology (circlePow m)
  (isLyapunovStable_primalTopology_circlePow m h𝒰).not_isSensitiveToInitialConditions

/-- `circlePow` $m$ is not Auslander--Yorke chaotic under any compatible quasi-uniformity on its
primal topology. -/
theorem not_isAYChaotic_primalTopology_circlePow (m : ℕ)
    {𝒰 : Set (Set (Circle × Circle))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity Circle
      (primalTopology (circlePow m)) 𝒰) :
    ¬ @IsAYChaotic Circle (primalTopology (circlePow m)) 𝒰 (circlePow m) :=
  let : TopologicalSpace Circle := primalTopology (circlePow m)
  (isLyapunovStable_primalTopology_circlePow m h𝒰).not_isAYChaotic

/-- `circlePow` $m$ is not Devaney chaotic under any compatible quasi-uniformity on its primal
topology. -/
theorem not_isDChaotic_primalTopology_circlePow (m : ℕ)
    {𝒰 : Set (Set (Circle × Circle))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity Circle
      (primalTopology (circlePow m)) 𝒰) :
    ¬ @IsDChaotic Circle (primalTopology (circlePow m)) 𝒰 (circlePow m) :=
  let : TopologicalSpace Circle := primalTopology (circlePow m)
  fun h ↦ not_isAYChaotic_primalTopology_circlePow m h𝒰 h.isAYChaotic

private lemma subtype_primalTopology_connectedComponent_eq (m : ℕ) {C : Set Circle}
    (hC : C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m)))) :
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m hC
    @instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m)) =
      @primalTopology C (Set.MapsTo.restrict (circlePow m) C C hCf) :=
  (primalTopology_restrict_eq_subtype
    (mapsTo_connectedComponent_primalTopology_circlePow m hC)
    (preimage_subset_connectedComponent_primalTopology_circlePow m hC)).symm

/-- Restricted to any connected component $C$ of `(Circle, primalTopology (circlePow m))` with
the subspace topology, `circlePow` $m$ is Lyapunov stable under every compatible quasi-uniformity.
-/
theorem isLyapunovStable_restrict_connectedComponent_subtype_circlePow (m : ℕ) {C : Set Circle}
    (hC : C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m))))
    {𝒰 : Set (Set (C × C))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity C
      (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) 𝒰) :
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m hC
    @IsLyapunovStable C (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) 𝒰
      (Set.MapsTo.restrict (circlePow m) C C hCf) := by
  intro hCf
  rw [subtype_primalTopology_connectedComponent_eq m hC] at h𝒰 ⊢
  let fC := Set.MapsTo.restrict (circlePow m) C C hCf
  let : TopologicalSpace C := primalTopology fC
  let : AlexandrovDiscrete C := alexandrovDiscrete_primalTopology fC
  exact isLyapunovStable_of_alexandrovDiscrete (continuous_self_primalTopology fC) h𝒰

/-- Restricted to any connected component $C$ of `(Circle, primalTopology (circlePow m))` with
the subspace topology, `circlePow` $m$ is not sensitive to initial conditions under any compatible
quasi-uniformity. -/
theorem not_isSensitiveToInitialConditions_restrict_connectedComponent_subtype_circlePow (m : ℕ)
    {C : Set Circle}
    (hC : C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m))))
    {𝒰 : Set (Set (C × C))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity C
      (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) 𝒰) :
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m hC
    ¬ @IsSensitiveToInitialConditions C
      (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) 𝒰
      (Set.MapsTo.restrict (circlePow m) C C hCf) := by
  intro hCf
  rcases hC with ⟨x, rfl⟩
  let : Nonempty (@connectedComponent Circle (primalTopology (circlePow m)) x) :=
    ⟨⟨x, @mem_connectedComponent Circle (primalTopology (circlePow m)) x⟩⟩
  let : TopologicalSpace (@connectedComponent Circle (primalTopology (circlePow m)) x) :=
    @instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))
  exact (isLyapunovStable_restrict_connectedComponent_subtype_circlePow m ⟨x, rfl⟩
    h𝒰).not_isSensitiveToInitialConditions

/-- Restricted to any connected component $C$ of `(Circle, primalTopology (circlePow m))` with
the subspace topology, `circlePow` $m$ is not Auslander--Yorke chaotic under any compatible
quasi-uniformity. -/
theorem not_isAYChaotic_restrict_connectedComponent_subtype_circlePow (m : ℕ) {C : Set Circle}
    (hC : C ∈ Set.range (@connectedComponent Circle (primalTopology (circlePow m))))
    {𝒰 : Set (Set (C × C))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity C
      (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) 𝒰) :
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m hC
    ¬ @IsAYChaotic C (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) 𝒰
      (Set.MapsTo.restrict (circlePow m) C C hCf) :=
  let : TopologicalSpace C := @instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))
  (isLyapunovStable_restrict_connectedComponent_subtype_circlePow m hC h𝒰).not_isAYChaotic

end CirclePrimalTopology

section CircleComponentConjugacies

private noncomputable def circlePowRestrictFiberEquiv {m : ℕ} (hm : 0 < m)
    {C : Set Circle} (hCf : Set.MapsTo (circlePow m) C C)
    (hCb : circlePow m ⁻¹' C ⊆ C) (c : C) :
    Fin m ≃ {q : C // Set.MapsTo.restrict (circlePow m) C C hCf q = c} :=
  (circlePowFiberEquiv hm c.1).trans
    { toFun := fun q ↦ ⟨⟨q.1, hCb (show circlePow m q.1 ∈ C by rw [q.2]; exact c.2)⟩,
        Subtype.ext q.2⟩
      invFun := fun q ↦ ⟨q.1.1, congrArg Subtype.val q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- If $x \in \mathrm{Circle}$ is eventually periodic under `circlePow` $m$, then its connected
component $C_x$ in `primalTopology` (`circlePow` $m$) contains a unique periodic orbit
$\mathcal{O}(y)$. -/
theorem exists_mem_connectedComponent_periodicPts_of_mem_singlePreperiodicSet {m : ℕ} {x : Circle}
    (hx : x ∈ Dynamics.singlePreperiodicSet (circlePow m)) :
    let C := @connectedComponent Circle (primalTopology (circlePow m)) x
    ∃ y ∈ C, y ∈ Function.periodicPts (circlePow m) ∧
      ∀ y' ∈ C, y' ∈ Function.periodicPts (circlePow m) →
        orbit (circlePow m) y' = orbit (circlePow m) y := by
  intro C
  rw [Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts] at hx
  rcases hx with ⟨a, hy⟩
  have hyC : (circlePow m)^[a] x ∈ C := by
    dsimp only [C]
    rw [connectedComponent_primalTopology_eq_funcGraphComp]
    exact Dynamics.iterate_mem_funcGraphComp (circlePow m) x a
  refine ⟨(circlePow m)^[a] x, hyC, hy, fun y' hy'C hy' ↦ ?_⟩
  have hC : C ∈ Set.range (Dynamics.funcGraphComp (circlePow m)) :=
    ⟨x, (connectedComponent_primalTopology_eq_funcGraphComp (circlePow m) x).symm⟩
  exact orbit_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hy'C hyC hy' hy

private lemma minimalPeriod_restrict_eq {X : Type*} {f : X → X} {C : Set X}
    (hCf : Set.MapsTo f C C) (u : C) :
    Function.minimalPeriod (Set.MapsTo.restrict f C C hCf) u = Function.minimalPeriod f u.1 := by
  have heq : ∀ p : ℕ, Function.IsPeriodicPt (Set.MapsTo.restrict f C C hCf) p u ↔
      Function.IsPeriodicPt f p u.1 := fun p ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff,
      hCf.coe_iterate_restrict]
  refine Nat.dvd_antisymm ?_ ?_
  · by_cases hper : u.1 ∈ Function.periodicPts f
    · exact ((heq _).mpr (Function.isPeriodicPt_minimalPeriod f u.1)).minimalPeriod_dvd
    · have h0 : Function.minimalPeriod f u.1 = 0 :=
        Nat.eq_zero_of_not_pos (mt Function.minimalPeriod_pos_iff_mem_periodicPts.mp hper)
      rw [h0]
      exact dvd_zero _
  · by_cases hper : u ∈ Function.periodicPts (Set.MapsTo.restrict f C C hCf)
    · exact ((heq _).mp (Function.isPeriodicPt_minimalPeriod _ u)).minimalPeriod_dvd
    · have h0 : Function.minimalPeriod (Set.MapsTo.restrict f C C hCf) u = 0 :=
        Nat.eq_zero_of_not_pos (mt Function.minimalPeriod_pos_iff_mem_periodicPts.mp hper)
      rw [h0]
      exact dvd_zero _

/-- If a connected component $C_x$ of `(Circle, primalTopology (circlePow m))` ($m \ge 2$) contains
a periodic point $y$ of minimal period $k$, then $(C_x, f|_{C_x})$ is topologically conjugate in
the subspace topology (and in `primalTopology` $f|_{C_x}$) to
$(\mathrm{ZMod}\,k \times \mathbb{N}, f_{k,m})$. -/
theorem connectedComponent_conjugate_modShiftDivMap_circlePow {m : ℕ} (hm : 2 ≤ m) {x y : Circle}
    (hyC : y ∈ @connectedComponent Circle (primalTopology (circlePow m)) x)
    (hy : y ∈ Function.periodicPts (circlePow m)) :
    let C := @connectedComponent Circle (primalTopology (circlePow m)) x
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m ⟨x, rfl⟩
    let fC := Set.MapsTo.restrict (circlePow m) C C hCf
    let k := Function.minimalPeriod (circlePow m) y
    0 < k ∧
      ∃ e : @Homeomorph C (ZMod k × ℕ)
          (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m)))
          (primalTopology (modShiftDivMap k m)),
        ∀ z : C, e (fC z) = modShiftDivMap k m (e z) := by
  intro C hCf fC k
  have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hy
  let : NeZero k := ⟨hk_pos.ne'⟩
  have hCb : circlePow m ⁻¹' C ⊆ C :=
    preimage_subset_connectedComponent_primalTopology_circlePow m ⟨x, rfl⟩
  have hC_range : C ∈ Set.range (Dynamics.funcGraphComp (circlePow m)) :=
    ⟨x, (connectedComponent_primalTopology_eq_funcGraphComp (circlePow m) x).symm⟩
  let yC : C := ⟨y, hyC⟩
  let L₀ : Set C := orbit fC yC
  have hL₀_inv : Set.MapsTo fC L₀ L₀ := orbit_mapsTo fC yC
  have hk_eq : Function.minimalPeriod fC yC = k := minimalPeriod_restrict_eq hCf yC
  let φ : ZMod k → L₀ := fun i ↦ ⟨fC^[i.val] yC, ⟨i.val, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hval : fC^[a.val] yC = fC^[b.val] yC := congrArg Subtype.val hab
      have ha : a.val < Function.minimalPeriod fC yC := by rw [hk_eq]; exact ZMod.val_lt a
      have hb : b.val < Function.minimalPeriod fC yC := by rw [hk_eq]; exact ZMod.val_lt b
      have heq := Function.iterate_injOn_Iio_minimalPeriod ha hb hval
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, heq]
    · rintro ⟨u, ⟨n, rfl⟩⟩
      refine ⟨(n : ZMod k), Subtype.ext ?_⟩
      dsimp only [φ]
      rw [ZMod.val_natCast, ← hk_eq, Function.iterate_mod_minimalPeriod_eq]
  let e₀ : ZMod k ≃ L₀ := Equiv.ofBijective φ hφ_bij
  have he₀ : ∀ i : ZMod k, fC (e₀ i).1 = (e₀ (i + 1)).1 := fun i ↦ by
    change fC (fC^[i.val] yC) = fC^[((i + 1 : ZMod k).val)] yC
    have hval : (i + 1 : ZMod k).val = (i.val + 1) % k := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    calc fC (fC^[i.val] yC)
        = fC^[i.val + 1] yC := (Function.iterate_succ_apply' fC i.val yC).symm
      _ = fC^[(i.val + 1) % Function.minimalPeriod fC yC] yC :=
          Function.iterate_mod_minimalPeriod_eq.symm
      _ = fC^[(i + 1 : ZMod k).val] yC := by rw [hk_eq, hval]
  have hreach : ∀ z : C, ∃ d : ℕ, fC^[d] z ∈ L₀ := fun z ↦ by
    rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC_range hyC hy z.1 z.2 with
      ⟨d, hd⟩
    exact ⟨d, ⟨0, Subtype.ext (by
      change y = (fC^[d] z).1
      rw [hCf.coe_iterate_restrict]
      exact hd.symm)⟩⟩
  obtain ⟨e, he⟩ := exists_homeomorph_modShiftDivMap_of_spine hm
    (fun c ↦ ⟨circlePowRestrictFiberEquiv (by omega) hCf hCb c⟩) hL₀_inv e₀ he₀ hreach
  refine ⟨hk_pos, ?_⟩
  rw [subtype_primalTopology_connectedComponent_eq m ⟨x, rfl⟩]
  exact ⟨e, he⟩

/-- In the eventually periodic component case for `circlePow` $m$, every point $z \in C_x$ is
eventually periodic with $y \in \mathcal{O}(z)$, and $R(f|_{C_x}) = \omega(z) = \mathcal{O}(y)$
(both in the component subspace topology and ambiently). -/
theorem connectedComponent_eventuallyPeriodic_dynamics_circlePow {m : ℕ} {x y : Circle}
    (hyC : y ∈ @connectedComponent Circle (primalTopology (circlePow m)) x)
    (hy : y ∈ Function.periodicPts (circlePow m)) :
    let C := @connectedComponent Circle (primalTopology (circlePow m)) x
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m ⟨x, rfl⟩
    let fC := Set.MapsTo.restrict (circlePow m) C C hCf
    (∀ z ∈ C, z ∈ Dynamics.singlePreperiodicSet (circlePow m) ∧ y ∈ orbit (circlePow m) z) ∧
      Subtype.val '' @Dynamics.recurrentSet C
          (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) fC =
        orbit (circlePow m) y ∧
      (∀ z : C, Subtype.val '' @omegaSet C
          (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) fC z =
        orbit (circlePow m) y) ∧
      (∀ z ∈ C, @omegaSet Circle (primalTopology (circlePow m)) (circlePow m) z =
        orbit (circlePow m) y) := by
  intro C hCf fC
  have hC_range : C ∈ Set.range (Dynamics.funcGraphComp (circlePow m)) :=
    ⟨x, (connectedComponent_primalTopology_eq_funcGraphComp (circlePow m) x).symm⟩
  refine ⟨fun z hzC ↦ ?_, ?_, fun z ↦ ?_, fun z hzC ↦ ?_⟩
  · rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC_range hyC hy z hzC with
      ⟨d, hd⟩
    refine ⟨(Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts _ _).mpr
      ⟨d, hd ▸ hy⟩, ⟨d, hd⟩⟩
  · exact image_val_recurrentSet_subtype_eq_orbit hC_range hyC hy
  · exact image_val_omegaSet_subtype_eq_orbit hC_range hyC hy z
  · exact omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp hC_range hyC hy z hzC

/-- If $x \in \mathrm{Circle}$ is not eventually periodic under `circlePow` $m$, then its
connected component $C_x$ in `primalTopology` (`circlePow` $m$) contains no periodic points. -/
theorem disjoint_connectedComponent_periodicPts_of_notMem_singlePreperiodicSet {m : ℕ} {x : Circle}
    (hx : x ∉ Dynamics.singlePreperiodicSet (circlePow m)) :
    Disjoint (@connectedComponent Circle (primalTopology (circlePow m)) x)
      (Function.periodicPts (circlePow m)) := by
  rw [connectedComponent_primalTopology_eq_funcGraphComp, Set.disjoint_left]
  intro y hyC hyper
  rcases (Dynamics.mem_funcGraphComp_iff (circlePow m) x y).mp hyC with ⟨a, b, hab⟩
  rcases hyper with ⟨p, hp, hpy⟩
  refine hx ((Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts _ _).mpr
    ⟨a, p, hp, ?_⟩)
  change (circlePow m)^[p] ((circlePow m)^[a] x) = (circlePow m)^[a] x
  rw [hab, ← Function.iterate_add_apply, add_comm p b, Function.iterate_add_apply, hpy.eq]

/-- If $x \in \mathrm{Circle}$ is not eventually periodic under `circlePow` $m$ ($m \ge 2$), then
$(C_x, f|_{C_x})$ is topologically conjugate in the subspace topology (and in `primalTopology`
$f|_{C_x}$) to $(\mathbb{Z} \times \mathbb{N}, f_{0,m})$. -/
theorem connectedComponent_conjugate_shiftDivMap_circlePow {m : ℕ} (hm : 2 ≤ m) {x : Circle}
    (hx : x ∉ Dynamics.singlePreperiodicSet (circlePow m)) :
    let C := @connectedComponent Circle (primalTopology (circlePow m)) x
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m ⟨x, rfl⟩
    let fC := Set.MapsTo.restrict (circlePow m) C C hCf
    ∃ e : @Homeomorph C (ℤ × ℕ)
        (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m)))
        (primalTopology (shiftDivMap m)),
      ∀ z : C, e (fC z) = shiftDivMap m (e z) := by
  intro C hCf fC
  have hCb : circlePow m ⁻¹' C ⊆ C :=
    preimage_subset_connectedComponent_primalTopology_circlePow m ⟨x, rfl⟩
  have hsurj_fC : Function.Surjective fC := by
    rintro ⟨c, hc⟩
    rcases surjective_circlePow (by omega : 0 < m) c with ⟨q, hqc⟩
    have hqC : q ∈ C := hCb (show circlePow m q ∈ C by rw [hqc]; exact hc)
    exact ⟨⟨q, hqC⟩, Subtype.ext hqc⟩
  let xC : C := ⟨x, @mem_connectedComponent Circle (primalTopology (circlePow m)) x⟩
  obtain ⟨p, _, hp_inf⟩ := Preorbit.exists_isComplete_isInfinite_of_surjective hsurj_fC xC
  let φ : ℤ → C := fun i ↦ if 0 ≤ i then fC^[i.toNat] xC else p.applyNat hp_inf (-i).toNat
  have hφ_succ : ∀ i : ℤ, fC (φ i) = φ (i + 1) := fun i ↦ by
    by_cases hi : 0 ≤ i
    · have hi1 : 0 ≤ i + 1 := by omega
      dsimp only [φ]
      rw [ite_eq_left hi, ite_eq_left hi1, show (i + 1).toNat = i.toNat + 1 by omega,
        Function.iterate_succ_apply']
    · dsimp only [φ]
      rw [ite_eq_right hi]
      by_cases hi1 : i = -1
      · subst hi1
        rw [ite_eq_left (by omega : 0 ≤ (-1 : ℤ) + 1)]
        simpa [p.applyNat_zero hp_inf] using p.applyNat_succ hp_inf 0
      · have hneg : ¬ 0 ≤ i + 1 := by omega
        rw [ite_eq_right hneg, show (-i).toNat = (-(i + 1)).toNat + 1 by omega]
        exact p.applyNat_succ hp_inf (-(i + 1)).toNat
  have hφ_iter : ∀ (k : ℕ) (i : ℤ), fC^[k] (φ i) = φ (i + k) := fun k ↦ by
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', ih i, hφ_succ, show i + (k : ℤ) + 1 = i + ((k + 1 : ℕ) : ℤ)
        by push_cast; ring]
  have hdisj := disjoint_connectedComponent_periodicPts_of_notMem_singlePreperiodicSet hx
  have hφ_inj : Function.Injective φ := by
    have hlt : ∀ a b : ℤ, a < b → φ a ≠ φ b := fun a b hab heq ↦ by
      let d : ℕ := (b - a).toNat
      have hd_pos : 0 < d := by omega
      have hfix : fC^[d] (φ a) = φ a := by
        rw [hφ_iter, show a + (d : ℤ) = b by dsimp [d]; omega, heq]
      have hper : (φ a).1 ∈ Function.periodicPts (circlePow m) := ⟨d, hd_pos, by
        change (circlePow m)^[d] (φ a).1 = (φ a).1
        rw [← hCf.coe_iterate_restrict]
        exact congrArg Subtype.val hfix⟩
      exact Set.disjoint_left.mp hdisj (φ a).2 hper
    intro a b heq
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact False.elim (hlt a b hab heq)
    · rfl
    · exact False.elim (hlt b a hba heq.symm)
  let L₀ : Set C := Set.range φ
  have hL₀_inv : Set.MapsTo fC L₀ L₀ := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, (hφ_succ i).symm⟩
  let e₀ : ℤ ≃ L₀ := Equiv.ofInjective φ hφ_inj
  have he₀ : ∀ i : ℤ, fC (e₀ i).1 = (e₀ (i + 1)).1 := fun i ↦ by
    change fC (φ i) = φ (i + 1)
    exact hφ_succ i
  have hreach : ∀ z : C, ∃ d : ℕ, fC^[d] z ∈ L₀ := fun z ↦ by
    have hz : z.1 ∈ Dynamics.funcGraphComp (circlePow m) x :=
      (Set.ext_iff.mp (connectedComponent_primalTopology_eq_funcGraphComp (circlePow m) x) z.1).mp
        z.2
    rw [Dynamics.mem_funcGraphComp_iff, Dynamics.funcGraphRel_iff] at hz
    rcases hz with ⟨a, b, hab⟩
    refine ⟨b, a, ?_⟩
    dsimp only [φ]
    rw [ite_eq_left (Int.natCast_nonneg a), Int.toNat_natCast]
    exact Subtype.ext (by rw [hCf.coe_iterate_restrict, hCf.coe_iterate_restrict]; exact hab)
  obtain ⟨e, he⟩ := exists_homeomorph_shiftDivMap_of_spine hm
    (fun c ↦ ⟨circlePowRestrictFiberEquiv (by omega) hCf hCb c⟩) hL₀_inv e₀ he₀ hreach
  rw [subtype_primalTopology_connectedComponent_eq m ⟨x, rfl⟩]
  exact ⟨e, he⟩

/-- In the non-eventually-periodic component case for `circlePow` $m$,
$R(f|_{C_x}) = \omega(z) = \emptyset$ (both in the component subspace topology and ambiently). -/
theorem connectedComponent_not_eventuallyPeriodic_dynamics_circlePow {m : ℕ} {x : Circle}
    (hx : x ∉ Dynamics.singlePreperiodicSet (circlePow m)) :
    let C := @connectedComponent Circle (primalTopology (circlePow m)) x
    let hCf := mapsTo_connectedComponent_primalTopology_circlePow m ⟨x, rfl⟩
    let fC := Set.MapsTo.restrict (circlePow m) C C hCf
    @Dynamics.recurrentSet C
        (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) fC = ∅ ∧
      (∀ z : C, @omegaSet C
          (@instTopologicalSpaceSubtype Circle _ (primalTopology (circlePow m))) fC z = ∅) ∧
      (∀ z ∈ C, @omegaSet Circle (primalTopology (circlePow m)) (circlePow m) z = ∅) := by
  intro C hCf fC
  have hC_range : C ∈ Set.range (Dynamics.funcGraphComp (circlePow m)) :=
    ⟨x, (connectedComponent_primalTopology_eq_funcGraphComp (circlePow m) x).symm⟩
  have hdisj : Disjoint C (Function.periodicPts (circlePow m)) :=
    disjoint_connectedComponent_periodicPts_of_notMem_singlePreperiodicSet hx
  refine ⟨recurrentSet_subtype_eq_empty_of_disjoint_periodicPts hC_range hdisj,
    fun z ↦ omegaSet_subtype_eq_empty_of_disjoint_periodicPts hC_range hdisj z,
    fun z hzC ↦ omegaSet_primalTopology_eq_empty_of_disjoint_periodicPts hC_range hdisj z hzC⟩

/-- Non-vacuity check: $1 \in \mathrm{Circle}$ is an eventually periodic (in fact fixed) point of
`circlePow` $m$. -/
theorem exists_mem_singlePreperiodicSet_circlePow (m : ℕ) :
    ∃ x : Circle, x ∈ Dynamics.singlePreperiodicSet (circlePow m) := by
  refine ⟨1, (Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts _ _).mpr
    ⟨0, 1, Nat.zero_lt_one, ?_⟩⟩
  change (circlePow m)^[1] (1 : Circle) = 1
  simp [circlePow_apply]

/-- Non-vacuity check: for $m \ge 2$, there exists a point $x \in \mathrm{Circle}$ that is not
eventually periodic under `circlePow` $m$. -/
theorem exists_notMem_singlePreperiodicSet_circlePow {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : Circle, x ∉ Dynamics.singlePreperiodicSet (circlePow m) := by
  have hc_per : (Function.periodicPts (circlePow m)).Countable := by
    have heq : Function.periodicPts (circlePow m) =
        ⋃ k : ℕ, ⋃ (_ : 0 < k), {y : Circle | circlePow (m ^ k - 1) y = 1} := by
      ext y
      simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
        Set.mem_iUnion, Set.mem_ofPred_eq, circlePow_apply, exists_prop]
      refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
      rw [circlePow_iterate]
      have hk1 : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
      have hsplit : m ^ k = (m ^ k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      constructor
      · intro hy
        have hmul : y ^ (m ^ k - 1) * y = 1 * y := by
          rw [← pow_succ, ← hsplit, hy, one_mul]
        exact mul_right_cancel hmul
      · intro hy
        rw [hsplit, pow_add, pow_one, hy, one_mul]
    rw [heq]
    refine Set.countable_iUnion fun k ↦ Set.countable_iUnion fun hk ↦ ?_
    have hm_gt : 1 < m ^ k := one_lt_pow₀ (by omega) hk.ne'
    have hcard : {y : Circle | circlePow (m ^ k - 1) y = 1}.ncard = m ^ k - 1 :=
      ncard_preimage_singleton_circlePow (by omega) 1
    exact (Set.finite_of_ncard_pos (by rw [hcard]; omega)).countable
  have hc_pre : (Dynamics.singlePreperiodicSet (circlePow m)).Countable := by
    have heq : Dynamics.singlePreperiodicSet (circlePow m) =
        ⋃ a : ℕ, ⋃ y ∈ Function.periodicPts (circlePow m),
          {x : Circle | (circlePow m)^[a] x = y} := by
      ext x
      simp only [Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts,
        Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (circlePow m)^[a] x, ha, rfl⟩,
        fun ⟨a, y, hy, hxy⟩ ↦ ⟨a, hxy ▸ hy⟩⟩
    rw [heq]
    refine Set.countable_iUnion fun a ↦ hc_per.biUnion fun y _ ↦ ?_
    exact (finite_preimage_iterate_circlePow (by omega : 0 < m) a y).countable
  by_contra hnot
  push Not at hnot
  have huniv : Dynamics.singlePreperiodicSet (circlePow m) = Set.univ := Set.eq_univ_of_forall hnot
  rw [huniv, Set.countable_univ_iff] at hc_pre
  have hunc := uncountable_circle
  rw [← not_countable_iff] at hunc
  exact hunc hc_pre

end CircleComponentConjugacies

end Papers.arxiv_2601_15264
