module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_06788.AnalyticOrder
public import Papers.arxiv_2607_06788.AdjointInvariance

/-!
# RKRLS Invariant Curve and Banach-Space Global Convergence

Truncated B-series invariant curve `ButcherTableau.rkrlsInvariantCurve`, uniform `O(h^{p+1})` local
invariant error along `TauCeti.flowOfLipschitz` on arbitrary real Banach spaces, `O(h^p)` global
convergence both from the invariant curve `(y_0, z(0))` (for arbitrary `p : ℕ`) and from standard
initial data `(y_0, y_0)` (`p ≤ 5` for all `n : ℕ`, and arbitrary `p : ℕ` for `n = 0 ∨ 2 ≤ n`),
together with non-vacuity convergence witnesses on `heunTableau` (`p = 2`) and a 4-stage order-4
RKRLS tableau (`p = 4`).

## Main declarations

- `ButcherTableau.rkrlsInvariantCurve`, `ButcherTableau.rkrlsInvariantCurve_def`,
  `ButcherTableau.rkrlsInvariantCurve_apply`, `ButcherTableau.rkrlsInvariantCurve_zero_step`,
  `ButcherTableau.rkrlsInvariantCurve_zero_order`, `ButcherTableau.rkrlsInvariantCurve_one_eq`,
  `ButcherTableau.rkrlsInvariantCurve_eq_bSeriesStepSum`,
  `ButcherTableau.rkrlsInvariantCurve_eq_bSeriesStepSum_adjoint_succ`.
- `ButcherTableau.rkrlsStep_local_invariant_error_le`,
  `ButcherTableau.norm_rkrlsStep_iterate_sub_invariantCurve_le`,
  `ButcherTableau.norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_ge`,
  `ButcherTableau.norm_rkrlsRollout_fst_sub_flowOfLipschitz_le`,
  `ButcherTableau.norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_isRKRLSOrder`.
- `heunTableau_rkrls_convergence_neg`, `exists_rkrlsOrder_four_convergence_neg`.

## Source correspondence

- `RK_ReusedStageV4.tex` (§2.1, lines 507–629):
  - Truncated invariant curve `z(t)` (lines 507–510): `rkrlsInvariantCurve`,
    `rkrlsInvariantCurve_eq_bSeriesStepSum`, `rkrlsInvariantCurve_eq_bSeriesStepSum_adjoint_succ`.
  - Main convergence theorem (lines 512–623): `rkrlsStep_local_invariant_error_le`,
    `norm_rkrlsStep_iterate_sub_invariantCurve_le`,
    `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_ge`,
    `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le`,
    `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_isRKRLSOrder`.

## Formalization Notes

- In the proof of the convergence theorem (lines 521–525, `arXiv:2607.06788`), `y_{n-p}` is
  written once for `y_{n-p+1}`, and an auxiliary starting value is assumed to reproduce
  `(y_n, y_{n,1}) = (y(t_n), z(t_n))` simultaneously (whereas `z(t_n)` matches the adjoint
  step up to `O(h^{p+1})`). Evaluating the `(p-1)`- and `p`-step composed RKRLS methods from the
  exact back-flow state `y(t_n - (p-1)h)` yields the `O(h^{p+1})` local invariant error directly on
  any real Banach space.
- Lines 605–614 omit `\alpha(\tau)` in the displayed B-series and write `F(\tau)(y_{n+1})` for
  `F(\tau)(y_n)` in `y_{n,1}`.
- For `p = 0, 1`, `r = max 1 (p - 1)` guards the `p - 1` index; starting from `(y_0, y_0)`, the
  single-step `n = 1` bound holds unconditionally for `p ≤ 5`, while starting from `(y_0, z(0))`
  or restricting to `n = 0 ∨ 2 ≤ n` holds for all `p : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2607_06788

open _root_.ButcherTree _root_.ButcherTableau
open scoped ContDiff

namespace ButcherTableau

/-! ### Truncated Invariant Curve `z(t)` -/

section InvariantCurve
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Truncated B-series invariant curve matching the carried second RKRLS component `y_{n,1}` up
to `O(h^{p+1})`. -/
noncomputable def rkrlsInvariantCurve (T : ButcherTableau s) (f : E → E) (p : ℕ) (h : ℝ)
    (y : E) : E :=
  y + ∑ τ ∈ treesUpToOrder p,
    (τ.ordCoeff * rkrlsVarphi T (max 1 (p - 1)) τ * h ^ τ.order) • elemDiff f τ y

/-- Definitional unfolding of `ButcherTableau.rkrlsInvariantCurve`. -/
lemma rkrlsInvariantCurve_def (T : ButcherTableau s) (f : E → E) (p : ℕ) (h : ℝ) (y : E) :
    rkrlsInvariantCurve T f p h y = y + ∑ τ ∈ treesUpToOrder p,
      (τ.ordCoeff * rkrlsVarphi T (max 1 (p - 1)) τ * h ^ τ.order) • elemDiff f τ y := rfl

/-- Evaluation formula for `ButcherTableau.rkrlsInvariantCurve`. -/
@[grind =] lemma rkrlsInvariantCurve_apply (T : ButcherTableau s) (f : E → E) (p : ℕ) (h : ℝ)
    (y : E) :
    rkrlsInvariantCurve T f p h y = y + ∑ τ ∈ treesUpToOrder p,
      (τ.ordCoeff * rkrlsVarphi T (max 1 (p - 1)) τ * h ^ τ.order) • elemDiff f τ y := rfl

/-- At zero step size `h = 0`, `ButcherTableau.rkrlsInvariantCurve` reduces to `y`. -/
@[simp, grind =] lemma rkrlsInvariantCurve_zero_step (T : ButcherTableau s) (f : E → E) (p : ℕ)
    (y : E) : rkrlsInvariantCurve T f p 0 y = y := by
  rw [rkrlsInvariantCurve_apply, Finset.sum_eq_zero (fun τ _ ↦ by
    simp [zero_pow (Nat.ne_of_gt (order_pos τ))]), add_zero]

/-- At truncation order `p = 0`, `ButcherTableau.rkrlsInvariantCurve` reduces to `y`. -/
@[simp, grind =] lemma rkrlsInvariantCurve_zero_order (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y : E) : rkrlsInvariantCurve T f 0 h y = y := by
  have he : treesUpToOrder 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
    have := mem_treesUpToOrder_iff.mp hτ; have := order_pos τ; omega
  simp [rkrlsInvariantCurve_apply, he]

/-- At order `p = 1`, under `2 ≤ s`, `T.IsOrderOne`, `T.IsNodeConsistent`, and `c_{s-1} = 1`, the
truncated invariant curve equals `y` since `φ_1(τ_0) = 0`. -/
theorem rkrlsInvariantCurve_one_eq {T : ButcherTableau s} (hs : 2 ≤ s) (ho1 : T.IsOrderOne)
    (hnc : T.IsNodeConsistent) (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    (f : E → E) (h : ℝ) (y : E) : rkrlsInvariantCurve T f 1 h y = y := by
  rw [rkrlsInvariantCurve_apply, Finset.sum_eq_zero, add_zero]
  intro τ hτ
  have hleaf : τ = leaf := order_le_one_iff.mp (mem_treesUpToOrder_iff.mp hτ)
  subst hleaf
  rw [show max 1 (1 - 1) = 1 from rfl, rkrlsVarphi_leaf hs ho1 hnc hcs le_rfl]
  simp

/-- Exact identification of `rkrlsInvariantCurve` with the adjoint B-series sum at step
`-(max 1 (p - 1) * h)`. -/
theorem rkrlsInvariantCurve_eq_bSeriesStepSum (T : ButcherTableau s) (f : E → E) (p : ℕ)
    (h : ℝ) (y : E) :
    rkrlsInvariantCurve T f p h y = (rkrlsAdjointTableau T (max 1 (p - 1))).bSeriesStepSum f p
      (-(((max 1 (p - 1) : ℕ) : ℝ) * h)) y := by
  rw [rkrlsInvariantCurve_apply, bSeriesStepSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [rkrlsVarphi_apply, show -(((max 1 (p - 1) : ℕ) : ℝ) * h) =
    -((max 1 (p - 1) : ℕ) : ℝ) * h by ring, mul_pow]
  congr 1; ring

/-- For `2 ≤ p`, under `2 ≤ s`, `T.IsOrderOne`, `T.IsNodeConsistent`, and `c_{s-1} = 1`,
`rkrlsVarphi` invariance gives equality with the `p`-step adjoint B-series sum at `-(p * h)`. -/
theorem rkrlsInvariantCurve_eq_bSeriesStepSum_adjoint_succ {T : ButcherTableau s} (hs : 2 ≤ s)
    (ho1 : T.IsOrderOne) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ} (hp : 2 ≤ p)
    (f : E → E) (h : ℝ) (y : E) :
    rkrlsInvariantCurve T f p h y = (rkrlsAdjointTableau T p).bSeriesStepSum f p
      (-((p : ℝ) * h)) y := by
  rw [rkrlsInvariantCurve_apply, bSeriesStepSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hmax : max 1 (p - 1) = p - 1 := max_eq_right (by omega)
  rw [hmax, rkrlsVarphi_sub_one_eq hs ho1 hnc hcs hp (mem_treesUpToOrder_iff.mp hτ),
    rkrlsVarphi_apply, show -((p : ℝ) * h) = -(p : ℝ) * h by ring, mul_pow]
  congr 1; ring

end InvariantCurve

/-! ### Compact Cover and Stage Helpers -/

section ConvergenceHelpers

private lemma exists_rkrlsComposed_bSeries_cover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {p m : ℕ} (A : ButcherTableau m) (hA : A.IsExplicit)
    (hf_cd : ContDiff ℝ (p + 1) f) {S : Set E} (F : Finset S) (hFne : F.Nonempty)
    {δ M h_lim : ℝ} (hM_nn : 0 ≤ M) (hh_lim : 0 ≤ h_lim)
    (hM : ∀ x ∈ S, ∀ j ≤ p + 1, ∀ z ∈ Metric.closedBall x δ, ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (hrad : h_lim * A.rowSumNorm * M ≤ δ / 2) :
    ∃ C ≥ 0, ∀ x ∈ F, ∀ z ∈ Metric.closedBall x.1 (δ / 2), ∀ H : ℝ, |H| ≤ h_lim →
      ‖A.explicitStep f H z - A.bSeriesStepSum f p H z‖ ≤ C * |H| ^ (p + 1) := by
  have hex : ∀ x : S, ∃ C ≥ 0, ∀ z ∈ Metric.closedBall x.1 (δ / 2), ∀ H : ℝ, |H| ≤ h_lim →
      ‖A.explicitStep f H z - A.bSeriesStepSum f p H z‖ ≤ C * |H| ^ (p + 1) := fun x ↦
    A.exists_norm_explicitStep_sub_bSeriesStepSum_le_of_bound hA hf_cd x.1 (R := δ / 2) hh_lim
      hM_nn fun j hj z hz ↦ hM x.1 x.2 j hj z (Metric.closedBall_subset_closedBall (by linarith) hz)
  choose C_fn hC_nn hC using hex
  exact ⟨F.sup' hFne C_fn, (hC_nn hFne.choose).trans (Finset.le_sup' C_fn hFne.choose_spec),
    fun x hx z hz H hH ↦ (hC x z hz H hH).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C_fn hx) (pow_nonneg (abs_nonneg H) _))⟩

private lemma exists_rkrlsAdjoint_bSeries_cover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {K : NNReal} {p m : ℕ} (A : ButcherTableau m)
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖)
    (hf_cd : ContDiff ℝ (p + 1) f) {S : Set E} (F : Finset S) (hFne : F.Nonempty)
    {δ M θ : ℝ} (hδ : 0 < δ) (hM_nn : 0 ≤ M) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hM : ∀ x ∈ S, ∀ j ≤ p + 1, ∀ z ∈ Metric.closedBall x δ, ‖iteratedFDeriv ℝ j f z‖ ≤ M)
    (hrad : ∀ x : S, δ / 2 + (if A.rowSumNorm * (K : ℝ) = 0 then 0 else
      (1 - θ)⁻¹ * (θ / (K : ℝ)) * (‖f x.1‖ + (K : ℝ) * (δ / 2))) ≤ δ) :
    ∃ C ≥ 0, ∀ x ∈ F, ∀ z ∈ Metric.closedBall x.1 (δ / 2), ∀ H : ℝ,
      |H| * A.rowSumNorm * (K : ℝ) ≤ θ → ∀ Y : Fin m → E, A.IsStageSolution f H z Y →
        ‖A.stageOut f H z Y - A.bSeriesStepSum f p H z‖ ≤ C * |H| ^ (p + 1) := by
  have hex : ∀ x : S, ∃ C ≥ 0, ∀ z ∈ Metric.closedBall x.1 (δ / 2), ∀ H : ℝ,
      |H| * A.rowSumNorm * (K : ℝ) ≤ θ → ∀ Y : Fin m → E, A.IsStageSolution f H z Y →
        ‖A.stageOut f H z Y - A.bSeriesStepSum f p H z‖ ≤ C * |H| ^ (p + 1) := fun x ↦
    A.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution_of_bound hf_lip K.coe_nonneg
      hθ hf_cd x.1 (half_pos hδ).le hM_nn fun j hj z hz ↦
        hM x.1 x.2 j hj z (Metric.closedBall_subset_closedBall (hrad x) hz)
  choose C_fn hC_nn hC using hex
  exact ⟨F.sup' hFne C_fn, (hC_nn hFne.choose).trans (Finset.le_sup' C_fn hFne.choose_spec),
    fun x hx z hz H hH Y hY ↦ (hC x z hz H hH Y hY).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C_fn hx) (pow_nonneg (abs_nonneg H) _))⟩

private lemma adjoint_radius_le {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {K : NNReal} {m : ℕ} (A : ButcherTableau m) {x : E} {δ M : ℝ}
    (hδ : 0 < δ) (hfx : ‖f x‖ ≤ M) :
    let D : ℝ := M + (K : ℝ) * (δ / 2) + 1
    let θ : ℝ := min (1 / 2) (δ * (K : ℝ) / (4 * D))
    δ / 2 + (if A.rowSumNorm * (K : ℝ) = 0 then 0 else
      (1 - θ)⁻¹ * (θ / (K : ℝ)) * (‖f x‖ + (K : ℝ) * (δ / 2))) ≤ δ := by
  intro D θ
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  have hD_pos : 0 < D := by
    dsimp only [D]; have := (norm_nonneg (f x)).trans hfx; positivity
  have hθ_nn : 0 ≤ θ := le_min (by norm_num) (by positivity)
  split_ifs with hAK
  · linarith
  · have hKp : 0 < (K : ℝ) := lt_of_le_of_ne hKn (fun h ↦ hAK (by simp [← h]))
    have h1θ : (1 - θ)⁻¹ ≤ 2 := by
      have : 1 / 2 ≤ 1 - θ := by linarith [min_le_left (1 / 2) (δ * (K : ℝ) / (4 * D))]
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hθ_le : θ / (K : ℝ) ≤ δ / (4 * D) := by
      have : θ ≤ δ * (K : ℝ) / (4 * D) := min_le_right _ _
      rw [div_le_iff₀ hKp]; exact this.trans_eq (by field_simp [hKp.ne'])
    have h1 : (1 - θ)⁻¹ * (θ / (K : ℝ)) ≤ 2 * (δ / (4 * D)) :=
      mul_le_mul h1θ hθ_le (div_nonneg hθ_nn hKn) zero_le_two
    have h2 : ‖f x‖ + (K : ℝ) * (δ / 2) ≤ D := by dsimp only [D]; linarith
    have hterm : (1 - θ)⁻¹ * (θ / (K : ℝ)) * (‖f x‖ + (K : ℝ) * (δ / 2)) ≤ δ / 2 :=
      (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
        (by field_simp [hD_pos.ne']; ring)
    linarith

private lemma adjoint_step_contraction_le {K : NNReal} {m r_sc p_lim : ℕ}
    (A : ButcherTableau m) {Radj_max θ h h_adj : ℝ} (hh_pos : 0 < h)
    (hRadj_nn : 0 ≤ Radj_max) (hA : A.rowSumNorm ≤ Radj_max)
    (hp_pos : (0 : ℝ) < p_lim) (hm : (r_sc : ℝ) ≤ p_lim) (hθ_nn : 0 ≤ θ)
    (h_adj_eq : h_adj = if (K : ℝ) * Radj_max = 0 then 1 else θ / ((p_lim : ℝ) * Radj_max * K))
    (hh_le : h ≤ h_adj) :
    |(-(r_sc : ℝ) * h)| * A.rowSumNorm * (K : ℝ) ≤ θ := by
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg r_sc), abs_of_pos hh_pos]
  by_cases hk : (K : ℝ) * Radj_max = 0
  · rcases mul_eq_zero.mp hk with hK0 | hR0
    · simp [hK0, hθ_nn]
    · have hA0 : A.rowSumNorm = 0 := le_antisymm (hA.trans_eq hR0) A.rowSumNorm_nonneg
      simp [hA0, hθ_nn]
  · have hh_a : h ≤ θ / ((p_lim : ℝ) * Radj_max * (K : ℝ)) := by
      simpa [h_adj_eq, hk] using hh_le
    have hKp : 0 < (K : ℝ) := lt_of_le_of_ne hKn (fun h ↦ hk (by simp [← h]))
    have hRp : 0 < Radj_max := lt_of_le_of_ne hRadj_nn (fun h ↦ hk (by simp [← h]))
    calc (r_sc : ℝ) * h * A.rowSumNorm * (K : ℝ)
        ≤ (p_lim : ℝ) * h * Radj_max * (K : ℝ) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hm hh_pos.le) hA
            A.rowSumNorm_nonneg (by positivity)) le_rfl hKn (by positivity)
      _ ≤ (p_lim : ℝ) * (θ / ((p_lim : ℝ) * Radj_max * (K : ℝ))) * Radj_max * (K : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh_a hp_pos.le) hRadj_nn) hKn
      _ = θ := by field_simp [hp_pos.ne', hRp.ne', hKp.ne']

private lemma rkrlsInvariantCurve_lipschitzOn {s : ℕ} (T : ButcherTableau s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {p : ℕ}
    (hf_cd : ContDiff ℝ (p + 1) f) {x₀ : E} {R M h₀ : ℝ} (hM_nn : 0 ≤ M) (hh₀ : 0 ≤ h₀)
    (hM : ∀ m ≤ p + 1, ∀ z ∈ Metric.closedBall x₀ R, ‖iteratedFDeriv ℝ m f z‖ ≤ M) :
    ∃ L_z ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
        ‖rkrlsInvariantCurve T f p h u - rkrlsInvariantCurve T f p h v‖ ≤ L_z * ‖u - v‖ := by
  simpa only [rkrlsInvariantCurve_apply] using
    bSeriesSum_lipschitzOn (fun τ ↦ τ.ordCoeff * rkrlsVarphi T (max 1 (p - 1)) τ)
      hf_cd hM_nn hh₀ hM

end ConvergenceHelpers

/-! ### Banach-Space Local Truncation and Global Convergence -/

section RKRLSConvergence

private lemma rkrlsStep_local_invariant_error_zero {s : ℕ} {T : ButcherTableau s}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ t ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀,
      ‖rkrlsStep T f h (TauCeti.flowOfLipschitz f hf t y₀,
          rkrlsInvariantCurve T f 0 h (TauCeti.flowOfLipschitz f hf t y₀)) -
        (TauCeti.flowOfLipschitz f hf (t + h) y₀,
          rkrlsInvariantCurve T f 0 h (TauCeti.flowOfLipschitz f hf (t + h) y₀))‖ ≤ C * h ^ 1 := by
  rcases lt_or_ge T_end 0 with hT | hT
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun t ht ↦ by linarith [ht.1, ht.2]⟩
  · have hRn := T.rowSumNorm_nonneg
    have hWn := T.weightNorm_nonneg
    have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
    let φ := TauCeti.flowOfLipschitz f hf
    let y : ℝ → E := fun t ↦ φ t y₀
    have hy_cont : Continuous y := (TauCeti.flowOfLipschitz f hf).continuous continuous_id
      continuous_const
    obtain ⟨M_f, hM_f⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T_end + 1)).exists_bound_of_continuousOn
        (hf.continuous.comp hy_cont).norm.continuousOn
    let M : ℝ := max M_f 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hfy_bd : ∀ t ∈ Set.Icc (0 : ℝ) (T_end + 1), ‖f (y t)‖ ≤ M := fun t ht ↦
      (by simpa only [Real.norm_eq_abs, abs_norm, Function.comp_apply] using hM_f t ht :
        ‖f (y t)‖ ≤ M_f).trans (le_max_left _ _)
    let C_st : ℝ := (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ (s - 1) * (T.rowSumNorm * M)
    let M_st : ℝ := M + (K : ℝ) * C_st
    have hCst_nn : 0 ≤ C_st := by dsimp only [C_st]; positivity
    have hMst_nn : 0 ≤ M_st := by dsimp only [M_st]; positivity
    let C : ℝ := max (T.weightNorm * M_st + M) (T.rowSumNorm * M_st + M)
    refine ⟨C, le_trans (by positivity) (le_max_left _ _), 1, zero_lt_one, fun t ht h hh ↦ ?_⟩
    simp only [rkrlsInvariantCurve_zero_order, pow_one]
    have hfy_t : ‖f (y t)‖ ≤ M := hfy_bd t ⟨ht.1, by linarith [ht.2]⟩
    have hst_bd : ∀ j : Fin s, ‖f (T.explicitStages f h (y t) j)‖ ≤ M_st := fun j ↦ by
      have hj := (explicitStages_sub_self_le_of_lipschitz T hf hM_nn hfy_t zero_le_one
        (by rw [abs_of_pos hh.1]; exact hh.2) j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (by rw [abs_of_pos hh.1]; exact hh.2) le_rfl (by positivity) zero_le_one)
          (pow_nonneg (by positivity) _))
      have h1_α : 1 ≤ 1 + 1 * T.rowSumNorm * (K : ℝ) := by linarith [mul_nonneg hRn hKn]
      have hpow : (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ j.1 ≤
          (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ (s - 1) :=
        pow_le_pow_right₀ h1_α (Nat.le_pred_of_lt j.2)
      have hdiff : ‖T.explicitStages f h (y t) j - y t‖ ≤ C_st := by
        refine hj.trans ?_
        dsimp only [C_st]
        linarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hRn hM_nn)]
      have hsp : f (T.explicitStages f h (y t) j) =
          f (y t) + (f (T.explicitStages f h (y t) j) - f (y t)) := by abel
      have hfl : ‖f (T.explicitStages f h (y t) j) - f (y t)‖ ≤
          (K : ℝ) * ‖T.explicitStages f h (y t) j - y t‖ := by
        simpa [dist_eq_norm] using hf.dist_le_mul _ _
      exact (hsp ▸ norm_add_le _ _).trans (add_le_add hfy_t (hfl.trans
        (mul_le_mul_of_nonneg_left hdiff hKn)))
    have hy_step : ‖y (t + h) - y t‖ ≤ M * h := by
      have hadd : y (t + h) = φ h (y t) := by dsimp only [y]; rw [add_comm, Flow.map_add]
      rw [hadd, TauCeti.flowOfLipschitz_eq_add_integral hf (y t) h, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun τ hτ ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le hh.1.le] at hτ
        have hfl : φ τ (y t) = y (t + τ) := by dsimp only [y]; rw [← Flow.map_add, add_comm]
        rw [hfl]
        exact hfy_bd (t + τ) ⟨by linarith [ht.1, hτ.1], by linarith [ht.2, hτ.2, hh.2]⟩
      · rw [sub_zero, abs_of_pos hh.1, mul_comm]
    have hfst : ‖(rkrlsStep T f h (y t, y t)).1 - y (t + h)‖ ≤ C * h := by
      rw [rkrlsStep_self_fst, explicitStep_eq_add_smul]
      have hsp : y t + h • ∑ i : Fin s, T.weights i • f (T.explicitStages f h (y t) i) -
            y (t + h) =
          h • (∑ i : Fin s, T.weights i • f (T.explicitStages f h (y t) i)) -
            (y (t + h) - y t) := by abel
      have hsum : ‖∑ i : Fin s, T.weights i • f (T.explicitStages f h (y t) i)‖ ≤
          T.weightNorm * M_st := (norm_sum_le _ _).trans (by
        simp_rw [norm_smul, Real.norm_eq_abs]
        calc ∑ i : Fin s, |T.weights i| * ‖f (T.explicitStages f h (y t) i)‖
            ≤ ∑ i : Fin s, |T.weights i| * M_st :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hst_bd i) (abs_nonneg _)
          _ = T.weightNorm * M_st := by rw [← Finset.sum_mul, weightNorm_def])
      have h1 : ‖h • ∑ i : Fin s, T.weights i • f (T.explicitStages f h (y t) i)‖ ≤
          T.weightNorm * M_st * h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
        exact (mul_le_mul_of_nonneg_left hsum hh.1.le).trans_eq (by ring)
      rw [hsp]
      exact (norm_sub_le _ _).trans ((add_le_add h1 hy_step).trans
        ((mul_le_mul_of_nonneg_right (le_max_left (T.weightNorm * M_st + M)
          (T.rowSumNorm * M_st + M)) hh.1.le).trans_eq' (by ring)))
    have hsnd : ‖(rkrlsStep T f h (y t, y t)).2 - y (t + h)‖ ≤ C * h := by
      cases s with
      | zero =>
        rw [rkrlsStep_snd_zero]
        have hsp : y t - y (t + h) = -(y (t + h) - y t) := by abel
        rw [hsp, norm_neg]
        exact hy_step.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_add_of_nonneg_left (mul_nonneg hRn hMst_nn)) (le_max_right _ _)) hh.1.le)
      | succ s' =>
        rw [rkrlsStep_snd_succ]
        have hrw : (∑ i : Fin (s' + 1), (if i.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ i
            else 0) • f (rkrlsStages T f h (y t) (y t) i)) =
          ∑ i : Fin (s' + 1), (if i.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ i
            else 0) • f (T.explicitStages f h (y t) i) := by simp_rw [rkrlsStages_self]
        rw [hrw]
        have hsum : ‖∑ i : Fin (s' + 1), (if i.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ i
              else 0) • f (T.explicitStages f h (y t) i)‖ ≤ T.rowSumNorm * M_st :=
          (norm_sum_le _ _).trans (by
            simp_rw [norm_smul, Real.norm_eq_abs]
            calc ∑ i : Fin (s' + 1),
                  |if i.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ i else 0| *
                  ‖f (T.explicitStages f h (y t) i)‖
                ≤ ∑ i : Fin (s' + 1), |T.matrix ⟨s', Nat.lt_succ_self s'⟩ i| * M_st := by
                  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hst_bd i) (norm_nonneg _)
                    (abs_nonneg _)
                  by_cases hi : i.1 < s' <;> simp [hi]
              _ ≤ T.rowSumNorm * M_st := by
                  rw [← Finset.sum_mul]
                  exact mul_le_mul_of_nonneg_right
                    (T.sum_abs_matrix_le_rowSumNorm ⟨s', Nat.lt_succ_self s'⟩) hMst_nn)
        have hsp : y t + h • ∑ i : Fin (s' + 1), (if i.1 < s' then
                T.matrix ⟨s', Nat.lt_succ_self s'⟩ i else 0) • f (T.explicitStages f h (y t) i) -
              y (t + h) =
            h • ∑ i : Fin (s' + 1), (if i.1 < s' then T.matrix ⟨s', Nat.lt_succ_self s'⟩ i
              else 0) • f (T.explicitStages f h (y t) i) - (y (t + h) - y t) := by abel
        have h1 : ‖h • ∑ i : Fin (s' + 1), (if i.1 < s' then
              T.matrix ⟨s', Nat.lt_succ_self s'⟩ i else 0) • f (T.explicitStages f h (y t) i)‖ ≤
            T.rowSumNorm * M_st * h := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
          exact (mul_le_mul_of_nonneg_left hsum hh.1.le).trans_eq (by ring)
        rw [hsp]
        exact (norm_sub_le _ _).trans ((add_le_add h1 hy_step).trans
          ((mul_le_mul_of_nonneg_right (le_max_right (T.weightNorm * M_st + M)
            (T.rowSumNorm * M_st + M)) hh.1.le).trans_eq' (by ring)))
    rw [Prod.norm_def]
    exact max_le hfst hsnd

private lemma rkrlsStep_local_invariant_error_one {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) (ho1 : T.IsOrder 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ 2 f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ t ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀,
      ‖rkrlsStep T f h (TauCeti.flowOfLipschitz f hf t y₀,
          rkrlsInvariantCurve T f 1 h (TauCeti.flowOfLipschitz f hf t y₀)) -
        (TauCeti.flowOfLipschitz f hf (t + h) y₀,
          rkrlsInvariantCurve T f 1 h (TauCeti.flowOfLipschitz f hf (t + h) y₀))‖ ≤ C * h ^ 2 := by
  classical
  rcases lt_or_ge T_end 0 with hT_neg | hT_nn
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun t ht ↦ by linarith [ht.1, ht.2]⟩
  · have hs0 : 0 < s := by omega
    have hRn := T.rowSumNorm_nonneg
    have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
    have hO1 : T.IsOrderOne := (isOrder_one_iff_isOrderOne T).mp ho1
    let φ := TauCeti.flowOfLipschitz f hf
    let y : ℝ → E := fun t ↦ φ t y₀
    have hy_cont : Continuous y := (TauCeti.flowOfLipschitz f hf).continuous continuous_id
      continuous_const
    let S : Set E := y '' Set.Icc (-1 : ℝ) (T_end + 1)
    have hS : IsCompact S := isCompact_Icc.image hy_cont
    have hSne : S.Nonempty := ⟨y₀, 0, ⟨by norm_num, by linarith⟩, Flow.map_zero_apply φ y₀⟩
    obtain ⟨δ, hδ_pos, M, hM_nn, hM⟩ :=
      exists_local_bound_iteratedFDeriv_on_compact hf_cd hS hSne
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S ↦ Metric.ball x.1 (δ / 2))
      (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hδ_pos)⟩
    have hFne : F.Nonempty := by
      by_contra hFe
      rw [Finset.not_nonempty_iff_eq_empty] at hFe
      obtain ⟨x₀, hx₀⟩ := hSne
      have hx' := hF hx₀; simp [hFe] at hx'
    let B_fl : ℝ := (M + (K : ℝ) * (δ / 2)) * Real.exp ((K : ℝ) * 1) + 1
    let B_rk : ℝ := T.rowSumNorm * M + 1
    have hBfl_pos : 0 < B_fl := by dsimp only [B_fl]; positivity
    have hBrk_pos : 0 < B_rk := by dsimp only [B_rk]; positivity
    let h₀ : ℝ := min 1 (min (δ / (2 * B_fl)) (δ / (2 * B_rk)))
    have hh₀_pos : 0 < h₀ := lt_min zero_lt_one
      (lt_min (div_pos hδ_pos (by linarith)) (div_pos hδ_pos (by linarith)))
    have hh₀_1 : h₀ ≤ 1 := min_le_left _ _
    have hfl_cov : ∀ x : S, ∃ C ≥ 0, ∀ z ∈ Metric.closedBall x.1 (δ / 2), ∀ h : ℝ, |h| ≤ h₀ →
        ‖φ h z - exactBSeriesSum f 1 h z‖ ≤ C * |h| ^ 2 := fun x ↦ by
      refine ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_of_bound hf hf_cd x.1
        (half_pos hδ_pos).le hh₀_pos.le hM_nn fun m hm z hz ↦ ?_
      have hfx : ‖f x.1‖ ≤ M := by
        simpa only [norm_iteratedFDeriv_zero] using hM x.1 x.2 0 (by omega) x.1
          (Metric.mem_closedBall_self hδ_pos.le)
      have hrad : δ / 2 + (‖f x.1‖ + (K : ℝ) * (δ / 2)) * h₀ * Real.exp ((K : ℝ) * h₀) ≤ δ := by
        have hexp : Real.exp ((K : ℝ) * h₀) ≤ Real.exp ((K : ℝ) * 1) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh₀_1 hKn)
        have h1 : (‖f x.1‖ + (K : ℝ) * (δ / 2)) * Real.exp ((K : ℝ) * h₀) ≤ B_fl := by
          dsimp only [B_fl]
          have h_add : ‖f x.1‖ + (K : ℝ) * (δ / 2) ≤ M + (K : ℝ) * (δ / 2) := add_le_add hfx le_rfl
          have h_nn : 0 ≤ M + (K : ℝ) * (δ / 2) :=
            add_nonneg hM_nn (mul_nonneg hKn (half_pos hδ_pos).le)
          linarith [mul_le_mul h_add hexp (Real.exp_pos _).le h_nn]
        have h2 : B_fl * h₀ ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
            hBfl_pos.le).trans_eq (by field_simp [hBfl_pos.ne'])
        linarith [mul_le_mul_of_nonneg_right h1 hh₀_pos.le,
          show (‖f x.1‖ + (K : ℝ) * (δ / 2)) * h₀ * Real.exp ((K : ℝ) * h₀) =
            (‖f x.1‖ + (K : ℝ) * (δ / 2)) * Real.exp ((K : ℝ) * h₀) * h₀ by ring]
      exact hM x.1 x.2 m hm z (Metric.closedBall_subset_closedBall hrad hz)
    choose C_fl hCfl_nn hCfl using hfl_cov
    let C_fl_m : ℝ := F.sup' hFne C_fl
    have hCflm_nn : 0 ≤ C_fl_m := (hCfl_nn hFne.choose).trans (Finset.le_sup' C_fl hFne.choose_spec)
    have hrk_rad : h₀ * T.rowSumNorm * M ≤ δ / 2 := by
      have h1 : h₀ * (T.rowSumNorm * M) ≤ h₀ * B_rk :=
        mul_le_mul_of_nonneg_left (by dsimp only [B_rk]; linarith) hh₀_pos.le
      have h2 : h₀ * B_rk ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          hBrk_pos.le).trans_eq (by field_simp [hBrk_pos.ne'])
      linarith [show h₀ * T.rowSumNorm * M = h₀ * (T.rowSumNorm * M) by ring]
    obtain ⟨C_rk_m, hCrkm_nn, hCrk⟩ := exists_rkrlsComposed_bSeries_cover T hT hf_cd F hFne
      hM_nn hh₀_pos.le hM hrk_rad
    let C_st : ℝ := T.rowSumNorm * M * (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    let C_a : ℝ := (∑ j : Fin s, |lastRowVec T j|) * ((K : ℝ) * C_st)
    have hCst_nn : 0 ≤ C_st := by dsimp only [C_st]; positivity
    have hCa_nn : 0 ≤ C_a := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg hKn hCst_nn)
    refine ⟨max (C_rk_m + C_fl_m) (C_a + C_fl_m), by positivity, h₀, hh₀_pos, fun t ht h hh ↦ ?_⟩
    rw [rkrlsInvariantCurve_one_eq hs hO1 hnc hcs, rkrlsInvariantCurve_one_eq hs hO1 hnc hcs]
    have hyt_S : y t ∈ S := ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    have hyt_cov := hF hyt_S
    simp only [Set.mem_iUnion] at hyt_cov
    obtain ⟨x, hxF, hx_ball⟩ := hyt_cov
    have hyt_cb : y t ∈ Metric.closedBall x.1 (δ / 2) := Metric.ball_subset_closedBall hx_ball
    have hfy_t : ‖f (y t)‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using hM x.1 x.2 0 (by omega) (y t)
        (Metric.closedBall_subset_closedBall (by linarith [hδ_pos]) hyt_cb)
    have hh_abs : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact hh.2
    have hfl_bd : ‖y (t + h) - exactBSeriesSum f 1 h (y t)‖ ≤ C_fl_m * h ^ 2 := by
      have hadd : y (t + h) = φ h (y t) := by dsimp only [y]; rw [add_comm, Flow.map_add]
      rw [hadd]
      have hb := (hCfl x (y t) hyt_cb h hh_abs).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' C_fl hxF) (sq_nonneg |h|))
      simpa [sq_abs] using hb
    have hfst : ‖(rkrlsStep T f h (y t, y t)).1 - y (t + h)‖ ≤ (C_rk_m + C_fl_m) * h ^ 2 := by
      rw [rkrlsStep_self_fst]
      have hsp : T.explicitStep f h (y t) - y (t + h) =
          (T.explicitStep f h (y t) - T.bSeriesStepSum f 1 h (y t)) -
            (y (t + h) - exactBSeriesSum f 1 h (y t)) := by
        rw [bSeriesStepSum_eq_exactBSeriesSum_of_isOrder ho1 f h (y t)]; abel
      have hrk_bd := hCrk x hxF (y t) hyt_cb h hh_abs
      rw [abs_of_pos hh.1] at hrk_bd
      rw [hsp]
      exact (norm_sub_le _ _).trans ((add_le_add hrk_bd hfl_bd).trans_eq (by ring))
    have hexact1 : exactBSeriesSum f 1 h (y t) = y t + h • f (y t) := by
      rw [exactBSeriesSum_apply]
      have hset : treesUpToOrder 1 = {leaf} := by
        ext τ; simp only [mem_treesUpToOrder_iff, Finset.mem_singleton]; exact order_le_one_iff
      simp [hset]
    have hsnd : ‖(rkrlsStep T f h (y t, y t)).2 - y (t + h)‖ ≤ (C_a + C_fl_m) * h ^ 2 := by
      rw [rkrlsStep_snd_eq T hs0]
      have hrw1 : (∑ j : Fin s, (if j.1 < s - 1 then
          T.matrix ⟨s - 1, Nat.sub_lt hs0 zero_lt_one⟩ j else 0) •
          f (rkrlsStages T f h (y t) (y t) j)) =
          ∑ j : Fin s, lastRowVec T j • f (T.explicitStages f h (y t) j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rkrlsStages_self, lastRowVec_apply T hs0]
        by_cases hj : j.1 < s - 1
        · rw [ite_eq_left hj]
        · have hle : (⟨s - 1, Nat.sub_lt hs0 zero_lt_one⟩ : Fin s) ≤ j :=
            Fin.le_def.mpr (Nat.le_of_not_lt hj)
          rw [ite_eq_right hj, isExplicit_iff.mp hT _ _ hle, zero_smul]
      have hsum1 : (∑ j : Fin s, lastRowVec T j) • f (y t) = f (y t) := by
        rw [sum_lastRowVec_of_isNodeConsistent hnc hs0, hcs, one_smul]
      have hdiff_s : (y t + h • ∑ j : Fin s, lastRowVec T j • f (T.explicitStages f h (y t) j)) -
          (y t + h • f (y t)) =
          h • ∑ j : Fin s, lastRowVec T j • (f (T.explicitStages f h (y t) j) - f (y t)) := by
        calc (y t + h • ∑ j : Fin s, lastRowVec T j • f (T.explicitStages f h (y t) j)) -
              (y t + h • f (y t))
            = h • (∑ j : Fin s, lastRowVec T j • f (T.explicitStages f h (y t) j) -
                (∑ j : Fin s, lastRowVec T j) • f (y t)) := by rw [hsum1]; module
          _ = h • ∑ j : Fin s, lastRowVec T j • (f (T.explicitStages f h (y t) j) - f (y t)) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
      have hst_each : ∀ j : Fin s,
          ‖f (T.explicitStages f h (y t) j) - f (y t)‖ ≤ (K : ℝ) * C_st * h := fun j ↦ by
        have hf_dist : ‖f (T.explicitStages f h (y t) j) - f (y t)‖ ≤
            (K : ℝ) * ‖T.explicitStages f h (y t) j - y t‖ := by
          simpa [dist_eq_norm] using hf.dist_le_mul _ _
        have hst_j := explicitStages_sub_self_le_of_lipschitz T hf hM_nn hfy_t hh₀_pos.le
          hh_abs j
        rw [abs_of_pos hh.1] at hst_j
        have h1_α : 1 ≤ 1 + h₀ * T.rowSumNorm * (K : ℝ) :=
          by linarith [mul_nonneg (mul_nonneg hh₀_pos.le hRn) hKn]
        have hpow : (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ j.1 ≤
            (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1) :=
          pow_le_pow_right₀ h1_α (Nat.le_pred_of_lt j.2)
        have hst_j' : ‖T.explicitStages f h (y t) j - y t‖ ≤ C_st * h := by
          refine hst_j.trans ?_; dsimp only [C_st]
          exact (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg hh.1.le (mul_nonneg hRn hM_nn))).trans_eq (by ring)
        exact hf_dist.trans ((mul_le_mul_of_nonneg_left hst_j' hKn).trans_eq (by ring))
      have hca_bd : ‖h • ∑ j : Fin s, lastRowVec T j •
          (f (T.explicitStages f h (y t) j) - f (y t))‖ ≤ C_a * h ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
        have hsum_le : ‖∑ j : Fin s, lastRowVec T j •
              (f (T.explicitStages f h (y t) j) - f (y t))‖ ≤ C_a * h :=
          (norm_sum_le _ _).trans (by
            simp_rw [norm_smul, Real.norm_eq_abs]
            calc ∑ j : Fin s, |lastRowVec T j| *
                  ‖f (T.explicitStages f h (y t) j) - f (y t)‖
                ≤ ∑ j : Fin s, |lastRowVec T j| * ((K : ℝ) * C_st * h) :=
                  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hst_each j) (abs_nonneg _)
              _ = C_a * h := by rw [← Finset.sum_mul]; dsimp only [C_a]; ring)
        exact (mul_le_mul_of_nonneg_left hsum_le hh.1.le).trans_eq (by ring)
      rw [hrw1]
      have hsp : (y t + h • ∑ j : Fin s, lastRowVec T j • f (T.explicitStages f h (y t) j)) -
            y (t + h) =
          ((y t + h • ∑ j : Fin s, lastRowVec T j • f (T.explicitStages f h (y t) j)) -
            (y t + h • f (y t))) - (y (t + h) - exactBSeriesSum f 1 h (y t)) := by
        rw [hexact1]; abel
      rw [hsp]
      exact (norm_sub_le _ _).trans ((add_le_add (hdiff_s ▸ hca_bd) hfl_bd).trans_eq (by ring))
    rw [Prod.norm_def]
    exact max_le
      (hfst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h)))
      (hsnd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)))

private lemma rkrlsStep_local_invariant_error_ge_two {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1)
    {p : ℕ} (hp : 2 ≤ p) (hr_ord : (rkrlsComposedTableau T (p - 1)).IsOrder p)
    (hp_ord : (rkrlsComposedTableau T p).IsOrder p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ t ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀,
      ‖rkrlsStep T f h (TauCeti.flowOfLipschitz f hf t y₀,
          rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf t y₀)) -
        (TauCeti.flowOfLipschitz f hf (t + h) y₀,
          rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf (t + h) y₀))‖ ≤
        C * h ^ (p + 1) := by
  classical
  rcases lt_or_ge T_end 0 with hT_neg | hT_nn
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun t ht ↦ by linarith [ht.1, ht.2]⟩
  · have hs0 : 0 < s := by omega
    have hr1 : 1 ≤ p - 1 := by omega
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hO1 : T.IsOrderOne := (isOrder_one_iff_isOrderOne T).mp
      (isOrderOne_of_isOrder_rkrlsComposedTableau (by omega : 1 ≤ p) (hp_ord.mono (by omega))).1
    have hRn := T.rowSumNorm_nonneg
    have hWn := T.weightNorm_nonneg
    have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
    have hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
      simpa [dist_eq_norm] using hf.dist_le_mul u v
    let φ := TauCeti.flowOfLipschitz f hf
    let y : ℝ → E := fun t ↦ φ t y₀
    have hy_cont : Continuous y := (TauCeti.flowOfLipschitz f hf).continuous continuous_id
      continuous_const
    let S : Set E := y '' Set.Icc (-1 : ℝ) (T_end + 1)
    have hS : IsCompact S := isCompact_Icc.image hy_cont
    have hSne : S.Nonempty := ⟨y₀, 0, ⟨by norm_num, by linarith⟩, Flow.map_zero_apply φ y₀⟩
    obtain ⟨δ, hδ_pos, M, hM_nn, hM⟩ :=
      exists_local_bound_iteratedFDeriv_on_compact hf_cd hS hSne
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S ↦ Metric.ball x.1 (δ / 4))
      (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith)⟩
    have hFne : F.Nonempty := by
      by_contra hFe
      rw [Finset.not_nonempty_iff_eq_empty] at hFe
      obtain ⟨x₀, hx₀⟩ := hSne
      have hx' := hF hx₀; simp [hFe] at hx'
    let Tr := rkrlsComposedTableau T (p - 1)
    let Tp := rkrlsComposedTableau T p
    let Ar := rkrlsAdjointTableau T (p - 1)
    let Ap := rkrlsAdjointTableau T p
    let Rrk_max : ℝ := max Tr.rowSumNorm Tp.rowSumNorm
    let Radj_max : ℝ := max Ar.rowSumNorm Ap.rowSumNorm
    have hRrk_nn : 0 ≤ Rrk_max := le_trans Tr.rowSumNorm_nonneg (le_max_left _ _)
    have hRadj_nn : 0 ≤ Radj_max := le_trans Ar.rowSumNorm_nonneg (le_max_left _ _)
    let D : ℝ := M + (K : ℝ) * (δ / 2) + 1
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    let θ : ℝ := min (1 / 2) (δ * (K : ℝ) / (4 * D))
    have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    let B_fl : ℝ := (M + (K : ℝ) * (δ / 2)) * Real.exp ((K : ℝ) * 1) + 1
    let B_rk : ℝ := Rrk_max * M + 1
    have hBfl_pos : 0 < B_fl := by dsimp only [B_fl]; positivity
    have hBrk_pos : 0 < B_rk := by dsimp only [B_rk]; positivity
    let h_adj : ℝ := if (K : ℝ) * Radj_max = 0 then 1 else θ / ((p : ℝ) * Radj_max * (K : ℝ))
    have hadj_pos : 0 < h_adj := by
      by_cases hk : (K : ℝ) * Radj_max = 0
      · simp [h_adj, hk]
      · have hKp : 0 < (K : ℝ) := lt_of_le_of_ne hKn (fun h ↦ hk (by simp [← h]))
        have hRp : 0 < Radj_max := lt_of_le_of_ne hRadj_nn (fun h ↦ hk (by simp [← h]))
        have hθp : 0 < θ := lt_min (by norm_num) (div_pos (mul_pos hδ_pos hKp) (by positivity))
        dsimp only [h_adj]; split_ifs; positivity
    let h₁ : ℝ := min (1 / (p : ℝ)) (min (δ / (2 * (p : ℝ) * B_fl))
      (min (δ / (2 * (p : ℝ) * B_rk)) h_adj))
    have hh₁_pos : 0 < h₁ := lt_min (div_pos zero_lt_one hp_pos)
      (lt_min (div_pos hδ_pos (by positivity)) (lt_min (div_pos hδ_pos (by positivity)) hadj_pos))
    have hp_h1_le_1 : (p : ℝ) * h₁ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (min_le_left _ _ : h₁ ≤ 1 / (p : ℝ)) hp_pos.le
      rwa [mul_one_div_cancel hp_pos.ne'] at this
    have hfl_cov : ∀ x : S, ∃ C ≥ 0, ∀ z ∈ Metric.closedBall x.1 (δ / 2), ∀ H : ℝ,
        |H| ≤ (p : ℝ) * h₁ → ‖φ H z - exactBSeriesSum f p H z‖ ≤ C * |H| ^ (p + 1) := fun x ↦ by
      refine ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le_of_bound hf hf_cd x.1
        (half_pos hδ_pos).le (mul_nonneg hp_pos.le hh₁_pos.le) hM_nn fun m hm z hz ↦ ?_
      have hfx : ‖f x.1‖ ≤ M := by
        simpa only [norm_iteratedFDeriv_zero] using hM x.1 x.2 0 (by omega) x.1
          (Metric.mem_closedBall_self hδ_pos.le)
      have hrad : δ / 2 + (‖f x.1‖ + (K : ℝ) * (δ / 2)) * ((p : ℝ) * h₁) *
          Real.exp ((K : ℝ) * ((p : ℝ) * h₁)) ≤ δ := by
        have hexp : Real.exp ((K : ℝ) * ((p : ℝ) * h₁)) ≤ Real.exp ((K : ℝ) * 1) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp_h1_le_1 hKn)
        have h1 : (‖f x.1‖ + (K : ℝ) * (δ / 2)) * Real.exp ((K : ℝ) * ((p : ℝ) * h₁)) ≤ B_fl := by
          dsimp only [B_fl]
          have h_add : ‖f x.1‖ + (K : ℝ) * (δ / 2) ≤ M + (K : ℝ) * (δ / 2) := add_le_add hfx le_rfl
          have h_nn : 0 ≤ M + (K : ℝ) * (δ / 2) :=
            add_nonneg hM_nn (mul_nonneg hKn (half_pos hδ_pos).le)
          linarith [mul_le_mul h_add hexp (Real.exp_pos _).le h_nn]
        have h2 : B_fl * ((p : ℝ) * h₁) ≤ δ / 2 := by
          have hh1' : h₁ ≤ δ / (2 * (p : ℝ) * B_fl) :=
            (min_le_right _ _).trans (min_le_left _ _)
          exact ((mul_le_mul_of_nonneg_left hh1' (mul_nonneg hBfl_pos.le hp_pos.le)).trans_eq
            (by field_simp [hp_pos.ne', hBfl_pos.ne'])).trans_eq' (by ring)
        linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hp_pos.le hh₁_pos.le),
          show (‖f x.1‖ + (K : ℝ) * (δ / 2)) * ((p : ℝ) * h₁) *
            Real.exp ((K : ℝ) * ((p : ℝ) * h₁)) = (‖f x.1‖ + (K : ℝ) * (δ / 2)) *
              Real.exp ((K : ℝ) * ((p : ℝ) * h₁)) * ((p : ℝ) * h₁) by ring]
      exact hM x.1 x.2 m hm z (Metric.closedBall_subset_closedBall hrad hz)
    choose C_fl hCfl_nn hCfl using hfl_cov
    let C_fl_m : ℝ := F.sup' hFne C_fl
    have hCflm_nn : 0 ≤ C_fl_m := (hCfl_nn hFne.choose).trans (Finset.le_sup' C_fl hFne.choose_spec)
    have hrk_rad : ∀ {m : ℕ} (A : ButcherTableau m), A.rowSumNorm ≤ Rrk_max →
        ((p : ℝ) * h₁) * A.rowSumNorm * M ≤ δ / 2 := fun A hA ↦ by
      have h1 : A.rowSumNorm * M ≤ B_rk := by dsimp only [B_rk]; nlinarith
      have h2 : ((p : ℝ) * h₁) * B_rk ≤ δ / 2 := by
        have hh1' : h₁ ≤ δ / (2 * (p : ℝ) * B_rk) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1' hp_pos.le)
          hBrk_pos.le).trans_eq (by field_simp [hp_pos.ne', hBrk_pos.ne'])
      linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hp_pos.le hh₁_pos.le),
        show ((p : ℝ) * h₁) * A.rowSumNorm * M = ((p : ℝ) * h₁) * (A.rowSumNorm * M) by ring]
    obtain ⟨C_rkr_m, hCrkrm_nn, hCrkr⟩ := exists_rkrlsComposed_bSeries_cover Tr
      (isExplicit_rkrlsComposedTableau hT (p - 1)) hf_cd F hFne hM_nn
      (mul_nonneg hp_pos.le hh₁_pos.le) hM (hrk_rad Tr (le_max_left _ _))
    obtain ⟨C_rkp_m, hCrkpm_nn, hCrkp⟩ := exists_rkrlsComposed_bSeries_cover Tp
      (isExplicit_rkrlsComposedTableau hT p) hf_cd F hFne hM_nn
      (mul_nonneg hp_pos.le hh₁_pos.le) hM (hrk_rad Tp (le_max_right _ _))
    have hfx_le : ∀ x : S, ‖f x.1‖ ≤ M := fun x ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hM x.1 x.2 0 (by omega) x.1
        (Metric.mem_closedBall_self hδ_pos.le)
    obtain ⟨C_ar_m, hCarm_nn, hCar⟩ := exists_rkrlsAdjoint_bSeries_cover Ar hf_lip hf_cd F hFne
      hδ_pos hM_nn hθ_mem hM (fun x ↦ adjoint_radius_le (K := K) Ar hδ_pos (hfx_le x))
    obtain ⟨C_ap_m, hCapm_nn, hCap⟩ := exists_rkrlsAdjoint_bSeries_cover Ap hf_lip hf_cd F hFne
      hδ_pos hM_nn hθ_mem hM (fun x ↦ adjoint_radius_le (K := K) Ap hδ_pos (hfx_le x))
    have hlz_cov : ∀ x : S, ∃ L_z ≥ 0, ∀ h : ℝ, |h| ≤ h₁ →
        ∀ u ∈ Metric.closedBall x.1 (δ / 2), ∀ v ∈ Metric.closedBall x.1 (δ / 2),
          ‖rkrlsInvariantCurve T f p h u - rkrlsInvariantCurve T f p h v‖ ≤ L_z * ‖u - v‖ :=
      fun x ↦ rkrlsInvariantCurve_lipschitzOn T hf_cd hM_nn hh₁_pos.le fun m hm z hz ↦
        hM x.1 x.2 m hm z (Metric.closedBall_subset_closedBall (by linarith [hδ_pos]) hz)
    choose L_z hLz_nn hLz using hlz_cov
    let L_zm : ℝ := F.sup' hFne L_z
    have hLzm_nn : 0 ≤ L_zm := (hLz_nn hFne.choose).trans (Finset.le_sup' L_z hFne.choose_spec)
    let C₁ : ℝ := (C_rkr_m + C_fl_m) * (p : ℝ) ^ (p + 1)
    let C₂ : ℝ := (C_rkp_m + C_fl_m) * (p : ℝ) ^ (p + 1)
    let C₃ : ℝ := C_ar_m * (p : ℝ) ^ (p + 1) + L_zm * C₁
    let C₄ : ℝ := C_ap_m * (p : ℝ) ^ (p + 1) + L_zm * C₂
    have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC2_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hC3_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
    have hC4_nn : 0 ≤ C₄ := by dsimp only [C₄]; positivity
    let h₀ : ℝ := min 1 (min h₁ (min (δ / (4 * (C₁ + 1))) (δ / (4 * (C₂ + 1)))))
    have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min hh₁_pos
      (lt_min (div_pos hδ_pos (by positivity)) (div_pos hδ_pos (by positivity))))
    let Λ : ℝ := max T.weightNorm T.rowSumNorm * (K : ℝ) *
      (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
    let M_step : ℝ := 1 + h₀ * Λ
    have hMstep_nn : 0 ≤ M_step := by dsimp only [M_step]; positivity
    refine ⟨M_step * max C₁ C₃ + max C₂ C₄, by positivity, h₀, hh₀_pos, fun t ht h hh ↦ ?_⟩
    have hh_1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
    have hh_h1 : h ≤ h₁ := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_abs : |h| ≤ h₁ := by rw [abs_of_pos hh.1]; exact hh_h1
    have hrh_le_ph : ((p - 1 : ℕ) : ℝ) * h ≤ (p : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) hh.1.le
    have hph_le_1 : (p : ℝ) * h ≤ 1 :=
      (mul_le_mul_of_nonneg_left hh_h1 hp_pos.le).trans hp_h1_le_1
    have hrh_le_1 : ((p - 1 : ℕ) : ℝ) * h ≤ 1 := hrh_le_ph.trans hph_le_1
    have h_t_back_mem : t - ((p - 1 : ℕ) : ℝ) * h ∈ Set.Icc (-1 : ℝ) (T_end + 1) :=
      ⟨by linarith [ht.1, hrh_le_1],
        by linarith [ht.2, mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le]⟩
    let w : E := y (t - ((p - 1 : ℕ) : ℝ) * h)
    have hw_S : w ∈ S := ⟨t - ((p - 1 : ℕ) : ℝ) * h, h_t_back_mem, rfl⟩
    have hw_cov := hF hw_S; simp only [Set.mem_iUnion] at hw_cov
    obtain ⟨xw, hxwF, hxw_ball⟩ := hw_cov
    have hxw_cb : w ∈ Metric.closedBall xw.1 (δ / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxw_ball)
    have hadj_step : ∀ (r_sc : ℕ) {m : ℕ} (A : ButcherTableau m), A.rowSumNorm ≤ Radj_max →
        (r_sc : ℝ) ≤ (p : ℝ) → |(-(r_sc : ℝ) * h)| * A.rowSumNorm * (K : ℝ) ≤ θ :=
      fun r_sc {_} A hA hm ↦ adjoint_step_contraction_le A hh.1 hRadj_nn hA hp_pos hm hθ_mem.1 rfl
        (hh_h1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    let ur := ((rkrlsStep T f h)^[p - 1] (w, w)).1
    let vr := ((rkrlsStep T f h)^[p - 1] (w, w)).2
    let up := ((rkrlsStep T f h)^[p] (w, w)).1
    let vp := ((rkrlsStep T f h)^[p] (w, w)).2
    have hur_eq : ur = Tr.explicitStep f (((p - 1 : ℕ) : ℝ) * h) w :=
      (explicitStep_rkrlsComposedTableau_eq_rkrlsRollout hT hs0 hr1 f h w).symm
    have hup_eq : up = Tp.explicitStep f ((p : ℝ) * h) w :=
      (explicitStep_rkrlsComposedTableau_eq_rkrlsRollout hT hs0 (by omega : 1 ≤ p) f h w).symm
    have hur_bd : ‖ur - y t‖ ≤ C₁ * h ^ (p + 1) := by
      have hy_t_eq : y t = φ (((p - 1 : ℕ) : ℝ) * h) w := by
        dsimp only [y, w]; rw [← Flow.map_add, add_sub_cancel]
      have hsp : ur - y t = (Tr.explicitStep f (((p - 1 : ℕ) : ℝ) * h) w -
            Tr.bSeriesStepSum f p (((p - 1 : ℕ) : ℝ) * h) w) -
          (φ (((p - 1 : ℕ) : ℝ) * h) w - exactBSeriesSum f p (((p - 1 : ℕ) : ℝ) * h) w) := by
        rw [hur_eq, hy_t_eq, bSeriesStepSum_eq_exactBSeriesSum_of_isOrder hr_ord]; abel
      have hrh_abs : |((p - 1 : ℕ) : ℝ) * h| ≤ (p : ℝ) * h₁ := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le)]
        exact hrh_le_ph.trans (mul_le_mul_of_nonneg_left hh_h1 hp_pos.le)
      have h1 := hCrkr xw hxwF w hxw_cb _ hrh_abs
      have h2 := (hCfl xw w hxw_cb _ hrh_abs).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' C_fl hxwF) (pow_nonneg (abs_nonneg _) _))
      have hpow : |((p - 1 : ℕ) : ℝ) * h| ^ (p + 1) ≤ ((p : ℝ) * h) ^ (p + 1) := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le)]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le) hrh_le_ph _
      rw [hsp]
      calc ‖(Tr.explicitStep f (((p - 1 : ℕ) : ℝ) * h) w -
              Tr.bSeriesStepSum f p (((p - 1 : ℕ) : ℝ) * h) w) -
            (φ (((p - 1 : ℕ) : ℝ) * h) w - exactBSeriesSum f p (((p - 1 : ℕ) : ℝ) * h) w)‖
          ≤ (C_rkr_m + C_fl_m) * |((p - 1 : ℕ) : ℝ) * h| ^ (p + 1) :=
            (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        _ ≤ C₁ * h ^ (p + 1) :=
            (mul_le_mul_of_nonneg_left hpow (add_nonneg hCrkrm_nn hCflm_nn)).trans_eq
              (by rw [mul_pow]; dsimp only [C₁]; ring)
    have hup_bd : ‖up - y (t + h)‖ ≤ C₂ * h ^ (p + 1) := by
      have hy_th_eq : y (t + h) = φ ((p : ℝ) * h) w := by
        dsimp only [y, w]; rw [← Flow.map_add]; congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
      have hsp : up - y (t + h) = (Tp.explicitStep f ((p : ℝ) * h) w -
            Tp.bSeriesStepSum f p ((p : ℝ) * h) w) -
          (φ ((p : ℝ) * h) w - exactBSeriesSum f p ((p : ℝ) * h) w) := by
        rw [hup_eq, hy_th_eq, bSeriesStepSum_eq_exactBSeriesSum_of_isOrder hp_ord]; abel
      have hph_abs : |(p : ℝ) * h| ≤ (p : ℝ) * h₁ := by
        rw [abs_of_nonneg (mul_nonneg hp_pos.le hh.1.le)]
        exact mul_le_mul_of_nonneg_left hh_h1 hp_pos.le
      have h1 := hCrkp xw hxwF w hxw_cb _ hph_abs
      have h2 := (hCfl xw w hxw_cb _ hph_abs).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' C_fl hxwF) (pow_nonneg (abs_nonneg _) _))
      rw [abs_of_nonneg (mul_nonneg hp_pos.le hh.1.le), mul_pow] at h1 h2
      rw [hsp]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C₂]; ring))
    have hyt_S : y t ∈ S := ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    have hyt_cov := hF hyt_S; simp only [Set.mem_iUnion] at hyt_cov
    obtain ⟨x₁, hx1F, hx1_ball⟩ := hyt_cov
    have hyt_cb : y t ∈ Metric.closedBall x₁.1 (δ / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx1_ball)
    have hur_cb : ur ∈ Metric.closedBall x₁.1 (δ / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hx1_ball
      have hle_d : C₁ * h ^ (p + 1) ≤ δ / 4 := by
        have hpow : h ^ (p + 1) ≤ h := by
          simpa using pow_le_pow_of_le_one hh.1.le hh_1 (by omega : 1 ≤ p + 1)
        have hh_d1 : h ≤ δ / (4 * (C₁ + 1)) :=
          hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        calc C₁ * h ^ (p + 1) ≤ C₁ * h := mul_le_mul_of_nonneg_left hpow hC1_nn
          _ ≤ (C₁ + 1) * (δ / (4 * (C₁ + 1))) :=
              mul_le_mul (by linarith) hh_d1 hh.1.le (by positivity)
          _ = δ / 4 := by field_simp [show C₁ + 1 ≠ 0 by linarith]
      have hsp : ur - x₁.1 = (ur - y t) + (y t - x₁.1) := by abel
      exact (hsp ▸ norm_add_le _ _).trans (by linarith)
    have hvr_bd : ‖vr - rkrlsInvariantCurve T f p h (y t)‖ ≤ C₃ * h ^ (p + 1) := by
      let Yr := Tr.explicitStages f (((p - 1 : ℕ) : ℝ) * h) w
      have hvr_eq : vr = Ar.stageOut f (-(((p - 1 : ℕ) : ℝ) * h)) ur Yr :=
        rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau hT hr1 hs f h w
      have hYr_sol : Ar.IsStageSolution f (-(((p - 1 : ℕ) : ℝ) * h)) ur Yr := by
        simpa [hur_eq, Tr, Ar] using
          isStageSolution_rkrlsAdjointTableau_explicitStages hT hr1 hs0 f h w
      have hstep_adj := hadj_step (p - 1) Ar (le_max_left _ _) (by exact_mod_cast Nat.sub_le p 1)
      rw [neg_mul] at hstep_adj
      have har_bd := hCar x₁ hx1F ur hur_cb _ hstep_adj Yr hYr_sol
      have hpow_r : |-(((p - 1 : ℕ) : ℝ) * h)| ^ (p + 1) ≤ ((p : ℝ) * h) ^ (p + 1) := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le)]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le) hrh_le_ph _
      have har_bd' : ‖vr - rkrlsInvariantCurve T f p h ur‖ ≤
          C_ar_m * (p : ℝ) ^ (p + 1) * h ^ (p + 1) := by
        rw [hvr_eq, rkrlsInvariantCurve_eq_bSeriesStepSum,
          show max 1 (p - 1) = p - 1 from max_eq_right hr1]
        exact (har_bd.trans (mul_le_mul_of_nonneg_left hpow_r hCarm_nn)).trans_eq
          (by rw [mul_pow]; ring)
      have hlz_bd := (hLz x₁ h hh_abs ur hur_cb (y t) hyt_cb).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' L_z hx1F) (norm_nonneg _))
      have hlip_bd : ‖rkrlsInvariantCurve T f p h ur - rkrlsInvariantCurve T f p h (y t)‖ ≤
          L_zm * C₁ * h ^ (p + 1) :=
        hlz_bd.trans ((mul_le_mul_of_nonneg_left hur_bd hLzm_nn).trans_eq (by ring))
      have hsp : vr - rkrlsInvariantCurve T f p h (y t) =
          (vr - rkrlsInvariantCurve T f p h ur) +
            (rkrlsInvariantCurve T f p h ur - rkrlsInvariantCurve T f p h (y t)) := by abel
      exact (hsp ▸ norm_add_le _ _).trans ((add_le_add har_bd' hlip_bd).trans_eq
        (by dsimp only [C₃]; ring))
    have hyth_S : y (t + h) ∈ S :=
      ⟨t + h, ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh_1]⟩, rfl⟩
    have hyth_cov := hF hyth_S; simp only [Set.mem_iUnion] at hyth_cov
    obtain ⟨x₂, hx2F, hx2_ball⟩ := hyth_cov
    have hyth_cb : y (t + h) ∈ Metric.closedBall x₂.1 (δ / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx2_ball)
    have hup_cb : up ∈ Metric.closedBall x₂.1 (δ / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hx2_ball
      have hle_d : C₂ * h ^ (p + 1) ≤ δ / 4 := by
        have hpow : h ^ (p + 1) ≤ h := by
          simpa using pow_le_pow_of_le_one hh.1.le hh_1 (by omega : 1 ≤ p + 1)
        have hh_d2 : h ≤ δ / (4 * (C₂ + 1)) :=
          hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        calc C₂ * h ^ (p + 1) ≤ C₂ * h := mul_le_mul_of_nonneg_left hpow hC2_nn
          _ ≤ (C₂ + 1) * (δ / (4 * (C₂ + 1))) :=
              mul_le_mul (by linarith) hh_d2 hh.1.le (by positivity)
          _ = δ / 4 := by field_simp [show C₂ + 1 ≠ 0 by linarith]
      have hsp : up - x₂.1 = (up - y (t + h)) + (y (t + h) - x₂.1) := by abel
      exact (hsp ▸ norm_add_le _ _).trans (by linarith)
    have hvp_bd : ‖vp - rkrlsInvariantCurve T f p h (y (t + h))‖ ≤ C₄ * h ^ (p + 1) := by
      let Yp := Tp.explicitStages f ((p : ℝ) * h) w
      have hvp_eq : vp = Ap.stageOut f (-((p : ℝ) * h)) up Yp :=
        rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau hT (by omega : 1 ≤ p) hs f h w
      have hYp_sol : Ap.IsStageSolution f (-((p : ℝ) * h)) up Yp := by
        simpa [hup_eq, Tp, Ap] using
          isStageSolution_rkrlsAdjointTableau_explicitStages hT (by omega : 1 ≤ p) hs0 f h w
      have hstep_adj := hadj_step p Ap (le_max_right _ _) le_rfl
      rw [neg_mul] at hstep_adj
      have hap_bd := hCap x₂ hx2F up hup_cb _ hstep_adj Yp hYp_sol
      rw [abs_neg, abs_of_nonneg (mul_nonneg hp_pos.le hh.1.le), mul_pow] at hap_bd
      have hap_bd' : ‖vp - rkrlsInvariantCurve T f p h up‖ ≤
          C_ap_m * (p : ℝ) ^ (p + 1) * h ^ (p + 1) := by
        rw [hvp_eq, rkrlsInvariantCurve_eq_bSeriesStepSum_adjoint_succ hs hO1 hnc hcs hp]
        exact hap_bd.trans_eq (by ring)
      have hlz_bd := (hLz x₂ h hh_abs up hup_cb (y (t + h)) hyth_cb).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' L_z hx2F) (norm_nonneg _))
      have hlip_bd : ‖rkrlsInvariantCurve T f p h up -
            rkrlsInvariantCurve T f p h (y (t + h))‖ ≤ L_zm * C₂ * h ^ (p + 1) :=
        hlz_bd.trans ((mul_le_mul_of_nonneg_left hup_bd hLzm_nn).trans_eq (by ring))
      have hsp : vp - rkrlsInvariantCurve T f p h (y (t + h)) =
          (vp - rkrlsInvariantCurve T f p h up) +
            (rkrlsInvariantCurve T f p h up - rkrlsInvariantCurve T f p h (y (t + h))) := by abel
      exact (hsp ▸ norm_add_le _ _).trans ((add_le_add hap_bd' hlip_bd).trans_eq
        (by dsimp only [C₄]; ring))
    have hsucc_eq : rkrlsStep T f h (ur, vr) = (up, vp) := by
      dsimp only [ur, vr, up, vp]
      have hpr : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
      conv_rhs => rw [hpr, Function.iterate_succ_apply']
    have hstab := norm_rkrlsStep_sub_le T hf hh (y t, rkrlsInvariantCurve T f p h (y t)) (ur, vr)
    have hstab_le : (1 + h * (max T.weightNorm T.rowSumNorm * (K : ℝ) *
        (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1))) ≤ M_step := by
      dsimp only [M_step, Λ]; linarith [mul_le_mul_of_nonneg_right hh.2 hΛ_nn]
    have hpair_r : ‖(y t, rkrlsInvariantCurve T f p h (y t)) - (ur, vr)‖ ≤
        max C₁ C₃ * h ^ (p + 1) := by
      rw [Prod.norm_def]
      exact max_le
        (by simpa [norm_sub_rev] using hur_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg hh.1.le _)))
        (by simpa [norm_sub_rev] using hvr_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg hh.1.le _)))
    have hpair_p : ‖(up, vp) - (y (t + h), rkrlsInvariantCurve T f p h (y (t + h)))‖ ≤
        max C₂ C₄ * h ^ (p + 1) := by
      rw [Prod.norm_def]
      exact max_le
        (hup_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.1.le _)))
        (hvp_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.1.le _)))
    have hsp_fin : rkrlsStep T f h (y t, rkrlsInvariantCurve T f p h (y t)) -
          (y (t + h), rkrlsInvariantCurve T f p h (y (t + h))) =
        (rkrlsStep T f h (y t, rkrlsInvariantCurve T f p h (y t)) - rkrlsStep T f h (ur, vr)) +
          ((up, vp) - (y (t + h), rkrlsInvariantCurve T f p h (y (t + h)))) := by
      rw [hsucc_eq]; abel
    have h1_fin : ‖rkrlsStep T f h (y t, rkrlsInvariantCurve T f p h (y t)) -
          rkrlsStep T f h (ur, vr)‖ ≤ M_step * max C₁ C₃ * h ^ (p + 1) :=
      (hstab.trans (mul_le_mul hstab_le hpair_r (norm_nonneg _) hMstep_nn)).trans_eq (by ring)
    exact (hsp_fin ▸ norm_add_le _ _).trans ((add_le_add h1_fin hpair_p).trans_eq (by ring))

/-- **Local invariant truncation error** of `rkrlsStep T` along `(y(t), z(t))` in any real Banach
space `E`, matching `O(h^{p+1})` uniformly on `[0, T_end]` under `(p - 1)`- and `p`-step composed
order conditions. -/
theorem rkrlsStep_local_invariant_error_le {s : ℕ} {T : ButcherTableau s} (hs : 2 ≤ s)
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ}
    (hord1 : p = 1 → T.IsOrder 1)
    (hord2 : 2 ≤ p →
      (rkrlsComposedTableau T (p - 1)).IsOrder p ∧ (rkrlsComposedTableau T p).IsOrder p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ t ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀,
      ‖rkrlsStep T f h (TauCeti.flowOfLipschitz f hf t y₀,
          rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf t y₀)) -
        (TauCeti.flowOfLipschitz f hf (t + h) y₀,
          rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf (t + h) y₀))‖ ≤
        C * h ^ (p + 1) := by
  rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
  · have hpz : p = 0 := by omega
    subst hpz
    exact rkrlsStep_local_invariant_error_zero hf y₀ T_end
  · exact rkrlsStep_local_invariant_error_one hs hT hnc hcs (hord1 rfl) hf
      (hf_cd.of_le (by norm_num)) y₀ T_end
  · have ⟨hr, hp⟩ := hord2 hp2
    exact rkrlsStep_local_invariant_error_ge_two hs hT hnc hcs hp2 hr hp hf hf_cd y₀ T_end

/-- **Global RKRLS convergence along the invariant curve** in any real Banach space `E`:
starting from `(y₀, rkrlsInvariantCurve T f p h y₀)` under `(p - 1)`- and `p`-step composed order
conditions, both components converge to `(y(n h), z(n h))` with global error `O(h^p)` on
`0 ≤ n h ≤ T_end`. -/
theorem norm_rkrlsStep_iterate_sub_invariantCurve_le {s : ℕ} {T : ButcherTableau s} (hs : 2 ≤ s)
    (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ}
    (hord1 : p = 1 → T.IsOrder 1)
    (hord2 : 2 ≤ p →
      (rkrlsComposedTableau T (p - 1)).IsOrder p ∧ (rkrlsComposedTableau T p).IsOrder p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ T_end →
      ‖(rkrlsStep T f h)^[n] (y₀, rkrlsInvariantCurve T f p h y₀) -
        (TauCeti.flowOfLipschitz f hf (n * h) y₀,
          rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf (n * h) y₀))‖ ≤ C * h ^ p := by
  rcases lt_or_ge T_end 0 with hT_neg | hT_nn
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun h hh n hnT ↦ by
      exfalso; linarith [mul_nonneg (Nat.cast_nonneg n) hh.1.le]⟩
  · obtain ⟨C_loc, hCloc_nn, h₀, hh₀_pos, hloc⟩ :=
      rkrlsStep_local_invariant_error_le hs hT hnc hcs hord1 hord2 hf hf_cd y₀ T_end
    have hRn := T.rowSumNorm_nonneg
    have hWn := T.weightNorm_nonneg
    have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
    let Λ : ℝ := max T.weightNorm T.rowSumNorm * (K : ℝ) *
      (1 + h₀ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
    have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
    let env : ℝ := gronwallEnvelope Λ T_end
    have henv_nn : 0 ≤ env := gronwallEnvelope_nonneg hΛ_nn hT_nn
    refine ⟨C_loc * env, mul_nonneg hCloc_nn henv_nn, h₀, hh₀_pos, fun h hh n hnT ↦ ?_⟩
    let φ_pair : ℝ → E × E → E × E := fun τ q ↦
      (TauCeti.flowOfLipschitz f hf τ q.1,
        rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf τ q.1))
    let y_pair : ℝ → E × E := fun t ↦
      (TauCeti.flowOfLipschitz f hf t y₀,
        rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf t y₀))
    have hy0 : y_pair 0 = (y₀, rkrlsInvariantCurve T f p h y₀) := by simp [y_pair]
    have hgr := norm_iterate_sub_le_gronwallEnvelope (Φ := rkrlsStep T f) (φ := φ_pair)
      (y := y_pair) (p := p) (n := n) (y₀, rkrlsInvariantCurve T f p h y₀)
      hh.1.le hΛ_nn hCloc_nn (fun u v ↦ norm_rkrlsStep_sub_le T hf hh u v)
      (fun m _ ↦ by
        dsimp only [y_pair, φ_pair]
        rw [show ((m : ℝ) + 1) * h = h + m * h by ring, Flow.map_add])
      (fun m hm ↦ by
        dsimp only [localTruncationDefect_apply, y_pair, φ_pair]
        have hm_le : (m : ℝ) * h ≤ T_end := by
          have hm1 : (m : ℝ) ≤ n := by exact_mod_cast hm.le
          exact (mul_le_mul_of_nonneg_right hm1 hh.1.le).trans hnT
        have hloc_m := hloc (m * h) ⟨mul_nonneg (Nat.cast_nonneg m) hh.1.le, hm_le⟩ h hh
        rw [add_comm (m * h) h, Flow.map_add] at hloc_m; exact hloc_m)
    rw [hy0, sub_self, norm_zero, mul_zero, zero_add] at hgr
    exact hgr.trans (mul_le_mul_of_nonneg_left (gronwallEnvelope_mono_right hΛ_nn hnT)
      (mul_nonneg hCloc_nn (pow_nonneg hh.1.le _)) |>.trans_eq (by ring))

private lemma norm_rkrlsRollout_init_sub_invariantCurve_le {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) {p : ℕ} (hp : 2 ≤ p)
    (hr_ord : (rkrlsComposedTableau T (p - 1)).IsOrder p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀,
      ‖(rkrlsStep T f h)^[p - 1] (y₀, y₀) -
        (TauCeti.flowOfLipschitz f hf (((p - 1 : ℕ) : ℝ) * h) y₀,
          rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf (((p - 1 : ℕ) : ℝ) * h) y₀))‖ ≤
        C * h ^ (p + 1) := by
  have hs0 : 0 < s := by omega
  have hr1 : 1 ≤ p - 1 := by omega
  have hr_pos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr hr1
  have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
  have hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  let φ := TauCeti.flowOfLipschitz f hf
  let Tr := rkrlsComposedTableau T (p - 1)
  let Ar := rkrlsAdjointTableau T (p - 1)
  have hTr_exp : Tr.IsExplicit := isExplicit_rkrlsComposedTableau hT (p - 1)
  obtain ⟨C_u, hCu_nn, h_u, hhu_pos, hCu⟩ :=
    Tr.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder_at hTr_exp hr_ord hf hf_cd y₀
  obtain ⟨δ, hδ_pos, M, hM_nn, hM⟩ := exists_local_bound_iteratedFDeriv hf_cd y₀
  have hy_cont : Continuous (fun t ↦ φ t y₀) :=
    (TauCeti.flowOfLipschitz f hf).continuous continuous_id continuous_const
  obtain ⟨t_y, ht_y_pos, h_y_ball⟩ := Metric.continuousAt_iff.mp hy_cont.continuousAt (δ / 4)
    (by linarith)
  let D : ℝ := M + (K : ℝ) * (δ / 2) + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let θ : ℝ := min (1 / 2) (δ * (K : ℝ) / (4 * D))
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hfy₀ : ‖f y₀‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using hM 0 (by omega) y₀
      (Metric.mem_closedBall_self hδ_pos.le)
  have hrad := adjoint_radius_le (K := K) Ar hδ_pos hfy₀
  obtain ⟨C_ar, hCar_nn, hCar⟩ :=
    Ar.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution_of_bound hf_lip hKn hθ_mem
      hf_cd y₀ (half_pos hδ_pos).le hM_nn fun m hm z hz ↦
        hM m hm z (Metric.closedBall_subset_closedBall (hrad.trans (le_refl δ)) hz)
  obtain ⟨L_z, hLz_nn, hLz⟩ := rkrlsInvariantCurve_lipschitzOn T hf_cd hM_nn zero_le_one
    (R := δ / 2) fun m hm z hz ↦
      hM m hm z (Metric.closedBall_subset_closedBall (by linarith [hδ_pos]) hz)
  let C_u' : ℝ := C_u * ((p - 1 : ℕ) : ℝ) ^ (p + 1)
  have hCu'_nn : 0 ≤ C_u' := by dsimp only [C_u']; positivity
  let h_adj : ℝ := if (K : ℝ) * Ar.rowSumNorm = 0 then 1 else
    θ / (((p - 1 : ℕ) : ℝ) * Ar.rowSumNorm * (K : ℝ))
  have hadj_pos : 0 < h_adj := by
    by_cases hk : (K : ℝ) * Ar.rowSumNorm = 0
    · simp [h_adj, hk]
    · have hKp : 0 < (K : ℝ) := lt_of_le_of_ne hKn (fun h ↦ hk (by simp [← h]))
      have hRp : 0 < Ar.rowSumNorm :=
        lt_of_le_of_ne Ar.rowSumNorm_nonneg (fun h ↦ hk (by simp [← h]))
      have hθp : 0 < θ := lt_min (by norm_num) (div_pos (mul_pos hδ_pos hKp) (by positivity))
      dsimp only [h_adj]; split_ifs; positivity
  let h₀ : ℝ := min 1 (min (h_u / ((p - 1 : ℕ) : ℝ))
    (min (t_y / (2 * ((p - 1 : ℕ) : ℝ))) (min (δ / (4 * (C_u' + 1))) h_adj)))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min (div_pos hhu_pos hr_pos)
    (lt_min (div_pos ht_y_pos (by positivity)) (lt_min (div_pos hδ_pos (by positivity)) hadj_pos)))
  let C_v : ℝ := C_ar * ((p - 1 : ℕ) : ℝ) ^ (p + 1) + L_z * C_u'
  refine ⟨max C_u' C_v, le_max_of_le_left hCu'_nn, h₀, hh₀_pos, fun h hh ↦ ?_⟩
  have hh_1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hh_abs : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact hh_1
  have hrh_nn : 0 ≤ ((p - 1 : ℕ) : ℝ) * h := mul_nonneg hr_pos.le hh.1.le
  have hrh_hu : |((p - 1 : ℕ) : ℝ) * h| ≤ h_u := by
    rw [abs_of_nonneg hrh_nn, mul_comm]
    exact (le_div_iff₀ hr_pos).mp (hh.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  let ur := ((rkrlsStep T f h)^[p - 1] (y₀, y₀)).1
  let vr := ((rkrlsStep T f h)^[p - 1] (y₀, y₀)).2
  let yr := φ (((p - 1 : ℕ) : ℝ) * h) y₀
  have hur_eq : ur = Tr.explicitStep f (((p - 1 : ℕ) : ℝ) * h) y₀ :=
    (explicitStep_rkrlsComposedTableau_eq_rkrlsRollout hT hs0 hr1 f h y₀).symm
  have hur_bd : ‖ur - yr‖ ≤ C_u' * h ^ (p + 1) := by
    have hb := hCu (((p - 1 : ℕ) : ℝ) * h) hrh_hu
    rw [← hur_eq, abs_of_nonneg hrh_nn, mul_pow] at hb
    exact hb.trans_eq (by dsimp only [C_u']; ring)
  have hyr_ball : dist yr y₀ < δ / 4 := by
    have hy0_eq : φ 0 y₀ = y₀ := Flow.map_zero_apply φ y₀
    rw [← hy0_eq]
    refine h_y_ball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hrh_nn]
    have h1 : h ≤ t_y / (2 * ((p - 1 : ℕ) : ℝ)) :=
      hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : ((p - 1 : ℕ) : ℝ) * h ≤ t_y / 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 hr_pos.le
      exact hm.trans_eq (by field_simp [hr_pos.ne'])
    linarith
  have hyr_cb : yr ∈ Metric.closedBall y₀ (δ / 2) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyr_ball)
  have hur_cb : ur ∈ Metric.closedBall y₀ (δ / 2) := by
    have hd : C_u' * h ^ (p + 1) ≤ δ / 4 := by
      have hpow : h ^ (p + 1) ≤ h := by
        simpa using pow_le_pow_of_le_one hh.1.le hh_1 (by omega : 1 ≤ p + 1)
      have hh_d : h ≤ δ / (4 * (C_u' + 1)) :=
        hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      calc C_u' * h ^ (p + 1) ≤ C_u' * h := mul_le_mul_of_nonneg_left hpow hCu'_nn
        _ ≤ (C_u' + 1) * (δ / (4 * (C_u' + 1))) :=
            mul_le_mul (by linarith) hh_d hh.1.le (by positivity)
        _ = δ / 4 := by field_simp [show C_u' + 1 ≠ 0 by linarith]
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hyr_norm : ‖yr - y₀‖ < δ / 4 := by simpa only [dist_eq_norm] using hyr_ball
    have hsp : ur - y₀ = (ur - yr) + (yr - y₀) := by abel
    rw [hsp]
    have h_sum : ‖ur - yr‖ + ‖yr - y₀‖ ≤ δ / 4 + δ / 4 :=
      add_le_add (hur_bd.trans hd) hyr_norm.le
    exact (norm_add_le _ _).trans (h_sum.trans (by linarith [hδ_pos]))
  have hvr_bd : ‖vr - rkrlsInvariantCurve T f p h yr‖ ≤ C_v * h ^ (p + 1) := by
    let Yr := Tr.explicitStages f (((p - 1 : ℕ) : ℝ) * h) y₀
    have hvr_eq : vr = Ar.stageOut f (-(((p - 1 : ℕ) : ℝ) * h)) ur Yr :=
      rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau hT hr1 hs f h y₀
    have hYr_sol : Ar.IsStageSolution f (-(((p - 1 : ℕ) : ℝ) * h)) ur Yr := by
      simpa [hur_eq, Tr, Ar] using
        isStageSolution_rkrlsAdjointTableau_explicitStages hT hr1 hs0 f h y₀
    have hstep_adj : |-(((p - 1 : ℕ) : ℝ) * h)| * Ar.rowSumNorm * (K : ℝ) ≤ θ := by
      have hh_a : h ≤ h_adj := hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      simpa [neg_mul] using adjoint_step_contraction_le Ar hh.1 Ar.rowSumNorm_nonneg le_rfl
        hr_pos le_rfl hθ_mem.1 rfl hh_a
    have har_bd := hCar ur hur_cb _ hstep_adj Yr hYr_sol
    rw [← hvr_eq] at har_bd
    have har_bd' : ‖vr - rkrlsInvariantCurve T f p h ur‖ ≤
        C_ar * ((p - 1 : ℕ) : ℝ) ^ (p + 1) * h ^ (p + 1) := by
      rw [rkrlsInvariantCurve_eq_bSeriesStepSum,
        show max 1 (p - 1) = p - 1 from max_eq_right hr1]
      rw [abs_neg, abs_of_nonneg hrh_nn, mul_pow] at har_bd
      exact har_bd.trans_eq (by ring)
    have hlz_bd : ‖rkrlsInvariantCurve T f p h ur - rkrlsInvariantCurve T f p h yr‖ ≤
        L_z * C_u' * h ^ (p + 1) :=
      (hLz h hh_abs ur hur_cb yr hyr_cb).trans
        ((mul_le_mul_of_nonneg_left hur_bd hLz_nn).trans_eq (by ring))
    have hsp : vr - rkrlsInvariantCurve T f p h yr =
        (vr - rkrlsInvariantCurve T f p h ur) +
          (rkrlsInvariantCurve T f p h ur - rkrlsInvariantCurve T f p h yr) := by abel
    exact (hsp ▸ norm_add_le _ _).trans ((add_le_add har_bd' hlz_bd).trans_eq
      (by dsimp only [C_v]; ring))
  rw [Prod.norm_def]
  exact max_le
    (hur_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.1.le _)))
    (hvr_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.1.le _)))

private lemma norm_rkrlsRollout_fst_sub_flowOfLipschitz_core {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ}
    (hord : IsRKRLSAnalyticLocalOrder T p) {P : ℕ → Prop}
    (hP : ∀ n : ℕ, P n → n = 1 → 3 ≤ p → T.IsOrder (p - 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, P n → (n : ℝ) * h ≤ T_end →
      ‖((rkrlsStep T f h)^[n] (y₀, y₀)).1 - TauCeti.flowOfLipschitz f hf (n * h) y₀‖ ≤
        C * h ^ p := by
  classical
  rcases lt_or_ge T_end 0 with hT_neg | hT_nn
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun h hh n _ hnT ↦ by
      exfalso; linarith [mul_nonneg (Nat.cast_nonneg n) hh.1.le]⟩
  · have hAlg : IsRKRLSOrder T p := (isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT p).mp hord
    rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
    · have hpz : p = 0 := by omega
      subst hpz
      obtain ⟨C, hC_nn, h₀, hh₀_pos, hbd⟩ := norm_rkrlsStep_iterate_sub_invariantCurve_le hs hT hnc
        hcs (fun h ↦ by omega) (fun h ↦ by omega) hf hf_cd y₀ T_end
      refine ⟨C, hC_nn, h₀, hh₀_pos, fun h hh n _ hnT ↦ ?_⟩
      simpa only [rkrlsInvariantCurve_zero_order, Prod.fst_sub] using
        (norm_fst_le _).trans (hbd h hh n hnT)
    · have ho1 : T.IsOrder 1 :=
        (isOrderOne_of_isOrder_rkrlsComposedTableau (by omega : 1 ≤ 2) (hAlg 2 le_rfl)).1
      have hO1 : T.IsOrderOne := (isOrder_one_iff_isOrderOne T).mp ho1
      obtain ⟨C, hC_nn, h₀, hh₀_pos, hbd⟩ := norm_rkrlsStep_iterate_sub_invariantCurve_le hs hT hnc
        hcs (fun _ ↦ ho1) (fun h ↦ by omega) hf hf_cd y₀ T_end
      refine ⟨C, hC_nn, h₀, hh₀_pos, fun h hh n _ hnT ↦ ?_⟩
      have hinv := hbd h hh n hnT
      rw [rkrlsInvariantCurve_one_eq hs hO1 hnc hcs] at hinv
      exact (norm_fst_le _).trans hinv
    · have hne_s : NeZero s := ⟨by omega⟩
      have hr_ord : (rkrlsComposedTableau T (p - 1)).IsOrder p := by
        rcases eq_or_lt_of_le (by omega : 2 ≤ p) with rfl | hp3
        · have h2T : T.IsOrder 2 :=
            (isRKRLSOrder_two_iff hnc hcs).mp (hAlg.mono (le_refl 2))
          exact (rkrlsComposedTableau_one_isOrder_iff T 2).mpr h2T
        · exact hAlg (p - 1) (by omega)
      have hp_ord : (rkrlsComposedTableau T p).IsOrder p := hAlg p hp2
      obtain ⟨C_loc, hCloc_nn, h₁, hh₁_pos, hloc⟩ :=
        rkrlsStep_local_invariant_error_le hs hT hnc hcs (fun h ↦ by omega)
          (fun _ ↦ ⟨hr_ord, hp_ord⟩) hf hf_cd y₀ T_end
      obtain ⟨C_init, hCinit_nn, h₂, hh₂_pos, hinit⟩ :=
        norm_rkrlsRollout_init_sub_invariantCurve_le hs hT hp2 hr_ord hf hf_cd y₀
      have hsmall_m : ∀ m ∈ Finset.Ico 2 (p - 1), ∃ C ≥ 0, ∃ h_m > 0, ∀ h ∈ Set.Ioc 0 h_m,
          ‖((rkrlsStep T f h)^[m] (y₀, y₀)).1 - TauCeti.flowOfLipschitz f hf (m * h) y₀‖ ≤
            C * h ^ p := fun m hm ↦ by
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hTm_exp := isExplicit_rkrlsComposedTableau hT m
        obtain ⟨Cm, hCm_nn, hm_h, hhm_pos, hCm⟩ :=
          (rkrlsComposedTableau T m).exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder_at
            hTm_exp (hAlg m hm2) hf hf_cd y₀
        refine ⟨Cm * (m : ℝ) ^ (p + 1), mul_nonneg hCm_nn (by positivity),
          min 1 (hm_h / (m : ℝ)), lt_min zero_lt_one (div_pos hhm_pos hm_pos), fun h hh ↦ ?_⟩
        rw [← explicitStep_rkrlsComposedTableau_eq_rkrlsRollout hT (by omega : 0 < s)
          (by omega : 1 ≤ m) f h y₀]
        have hmh_le : |(m : ℝ) * h| ≤ hm_h := by
          rw [abs_of_nonneg (mul_nonneg hm_pos.le hh.1.le), mul_comm]
          exact (le_div_iff₀ hm_pos).mp (hh.2.trans (min_le_right _ _))
        have hbd := hCm ((m : ℝ) * h) hmh_le
        rw [abs_of_nonneg (mul_nonneg hm_pos.le hh.1.le), mul_pow] at hbd
        have hpow : h ^ (p + 1) ≤ h ^ p := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hh.1.le _) (hh.2.trans (min_le_left _ _))
        exact hbd.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
          (pow_nonneg hm_pos.le _)) hCm_nn).trans_eq (by ring))
      choose Cm_fn hCm_nn hm_fn hhm_pos hCm_bd using
        fun m : {x // x ∈ Finset.Ico 2 (p - 1)} ↦ hsmall_m m.1 m.2
      let C_small : ℝ := ∑ m : {x // x ∈ Finset.Ico 2 (p - 1)}, Cm_fn m
      have hCsmall_nn : 0 ≤ C_small := Finset.sum_nonneg fun m _ ↦ hCm_nn m
      have h_small' : ∃ hs_m > 0, ∀ m : {x // x ∈ Finset.Ico 2 (p - 1)}, hs_m ≤ hm_fn m := by
        by_cases hne : (Finset.univ : Finset {x // x ∈ Finset.Ico 2 (p - 1)}).Nonempty
        · refine ⟨Finset.univ.inf' hne hm_fn, (Finset.lt_inf'_iff _).mpr fun m _ ↦ hhm_pos m,
            fun m ↦ Finset.inf'_le hm_fn (Finset.mem_univ m)⟩
        · exact ⟨1, zero_lt_one, fun m ↦ (hne ⟨m, Finset.mem_univ m⟩).elim⟩
      obtain ⟨hs_m, hhs_m_pos, hhs_m_le⟩ := h_small'
      have hn1_ex : ∃ C1 ≥ 0, ∃ h_1 > 0, P 1 → 3 ≤ p → ∀ h ∈ Set.Ioc 0 h_1,
          ‖((rkrlsStep T f h)^[1] (y₀, y₀)).1 - TauCeti.flowOfLipschitz f hf (1 * h) y₀‖ ≤
            C1 * h ^ p := by
        by_cases h1 : P 1 ∧ 3 ≤ p
        · obtain ⟨C1, hC1_nn, h_1, hh1_pos, hC1⟩ :=
            T.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder_at hT
              (hP 1 h1.1 rfl h1.2) hf (hf_cd.of_le (by norm_cast; omega)) y₀
          refine ⟨C1, hC1_nn, h_1, hh1_pos, fun _ _ h hh ↦ ?_⟩
          have hbd := hC1 h (by rw [abs_of_pos hh.1]; exact hh.2)
          rw [abs_of_pos hh.1, show (p - 1) + 1 = p from Nat.sub_add_cancel (by omega)] at hbd
          rw [Function.iterate_one, rkrlsStep_self_fst]
          simpa only [Nat.cast_one, one_mul] using hbd
        · exact ⟨0, le_rfl, 1, zero_lt_one, fun hP1 hp3 _ _ ↦ absurd ⟨hP1, hp3⟩ h1⟩
      obtain ⟨C1, hC1_nn, h_1, hh_1_pos, hC1_bd⟩ := hn1_ex
      let h₀ : ℝ := min 1 (min h₁ (min h₂ (min hs_m h_1)))
      have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min hh₁_pos
        (lt_min hh₂_pos (lt_min hhs_m_pos hh_1_pos)))
      have hRn := T.rowSumNorm_nonneg
      have hWn := T.weightNorm_nonneg
      have hKn : (0 : ℝ) ≤ K := K.coe_nonneg
      let Λ : ℝ := max T.weightNorm T.rowSumNorm * (K : ℝ) *
        (1 + h₁ * T.rowSumNorm * (K : ℝ)) ^ (s - 1)
      have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
      let C_tail : ℝ := Real.exp (Λ * T_end) * C_init * 1 + C_loc * gronwallEnvelope Λ T_end
      have henv_nn : 0 ≤ gronwallEnvelope Λ T_end := gronwallEnvelope_nonneg hΛ_nn hT_nn
      have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
      refine ⟨max C_tail (max C_small C1), by positivity, h₀, hh₀_pos, fun h hh n hPn hnT ↦ ?_⟩
      have hh_1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
      have hh_h1 : h ≤ h₁ := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hh_h2 : h ≤ h₂ :=
        hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hh_sm : h ≤ hs_m := hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      have hh_n1 : h ≤ h_1 := hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      by_cases hge : p - 1 ≤ n
      · let k := n - (p - 1)
        have hnk : n = k + (p - 1) := (Nat.sub_add_cancel hge).symm
        let r_time : ℝ := ((p - 1 : ℕ) : ℝ) * h
        let y_shift : ℝ → E × E := fun t ↦
          (TauCeti.flowOfLipschitz f hf (t + r_time) y₀,
            rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf (t + r_time) y₀))
        let φ_pair : ℝ → E × E → E × E := fun τ q ↦
          (TauCeti.flowOfLipschitz f hf τ q.1,
            rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf τ q.1))
        let z_init : E × E := (rkrlsStep T f h)^[p - 1] (y₀, y₀)
        have hk_le : (k : ℝ) * h ≤ T_end := by
          have hk_n : (k : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (p - 1)
          exact (mul_le_mul_of_nonneg_right hk_n hh.1.le).trans hnT
        have hgr := norm_iterate_sub_le_gronwallEnvelope (Φ := rkrlsStep T f) (φ := φ_pair)
          (y := y_shift) (p := p) (n := k) z_init hh.1.le hΛ_nn hCloc_nn
          (fun u v ↦ norm_rkrlsStep_sub_le T hf ⟨hh.1, hh_h1⟩ u v)
          (fun m _ ↦ by
            dsimp only [y_shift, φ_pair]
            rw [show ((m : ℝ) + 1) * h + r_time = h + (m * h + r_time) by ring, Flow.map_add])
          (fun m hm ↦ by
            dsimp only [localTruncationDefect_apply, y_shift, φ_pair]
            have hm_le : (m : ℝ) * h + r_time ≤ T_end := by
              have hm_eq : (m : ℝ) * h + r_time = ((m + (p - 1) : ℕ) : ℝ) * h := by
                dsimp only [r_time]; rw [Nat.cast_add]; ring
              have hm_n : m + (p - 1) ≤ n := by omega
              rw [hm_eq]
              exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_n) hh.1.le).trans hnT
            have hm_nn : 0 ≤ (m : ℝ) * h + r_time :=
              add_nonneg (mul_nonneg (Nat.cast_nonneg m) hh.1.le)
                (mul_nonneg (Nat.cast_nonneg (p - 1)) hh.1.le)
            have hloc_m := hloc ((m : ℝ) * h + r_time) ⟨hm_nn, hm_le⟩ h ⟨hh.1, hh_h1⟩
            simpa only [add_comm ((m : ℝ) * h + r_time) h, Flow.map_add] using hloc_m)
        have hinit' := hinit h ⟨hh.1, hh_h2⟩
        have hy0_eq : y_shift 0 = (TauCeti.flowOfLipschitz f hf r_time y₀,
            rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf r_time y₀)) := by
          simp [y_shift]
        have hyn_eq : (y_shift ((k : ℝ) * h)).1 = TauCeti.flowOfLipschitz f hf (n * h) y₀ := by
          dsimp only [y_shift, r_time]
          congr 1; rw [hnk, Nat.cast_add]; ring
        have hstep_eq : (rkrlsStep T f h)^[n] (y₀, y₀) = (rkrlsStep T f h)^[k] z_init := by
          rw [hnk, Function.iterate_add_apply]
        have h_env_le : gronwallEnvelope Λ ((k : ℝ) * h) ≤ gronwallEnvelope Λ T_end :=
          gronwallEnvelope_mono_right hΛ_nn hk_le
        have h_exp_le : Real.exp (Λ * ((k : ℝ) * h)) ≤ Real.exp (Λ * T_end) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_le hΛ_nn)
        have h_pow_le : h ^ (p + 1) ≤ h ^ p := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hh.1.le _) hh_1
        have h_fin : ‖(rkrlsStep T f h)^[n] (y₀, y₀) - y_shift ((k : ℝ) * h)‖ ≤ C_tail * h ^ p := by
          rw [hstep_eq]
          refine hgr.trans ?_
          rw [hy0_eq]
          have ht1 : Real.exp (Λ * ((k : ℝ) * h)) * ‖z_init - (TauCeti.flowOfLipschitz f hf
              r_time y₀, rkrlsInvariantCurve T f p h (TauCeti.flowOfLipschitz f hf r_time y₀))‖ ≤
              Real.exp (Λ * T_end) * C_init * 1 * h ^ p :=
            (mul_le_mul h_exp_le hinit' (norm_nonneg _) (Real.exp_pos _).le).trans
              ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_pow_le hCinit_nn)
                (Real.exp_pos _).le).trans_eq (by ring))
          have ht2 : C_loc * h ^ p * gronwallEnvelope Λ ((k : ℝ) * h) ≤
              C_loc * gronwallEnvelope Λ T_end * h ^ p :=
            (mul_le_mul_of_nonneg_left h_env_le
              (mul_nonneg hCloc_nn (pow_nonneg hh.1.le _))).trans_eq (by ring)
          exact (add_le_add ht1 ht2).trans_eq (by dsimp only [C_tail]; ring)
        rw [← hyn_eq]
        exact (norm_fst_le _).trans (h_fin.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (pow_nonneg hh.1.le _)))
      · have hn_lt : n < p - 1 := Nat.lt_of_not_ge hge
        rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
        · have hnz : n = 0 := by omega
          subst hnz
          simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, Flow.map_zero_apply,
            sub_self, norm_zero]
          exact mul_nonneg (le_trans hCtail_nn (le_max_left _ _)) (pow_nonneg hh.1.le _)
        · have hp3 : 3 ≤ p := by omega
          simpa only [Nat.cast_one, one_mul] using (hC1_bd hPn hp3 h ⟨hh.1, hh_n1⟩).trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (pow_nonneg hh.1.le _))
        · let mf : {x // x ∈ Finset.Ico 2 (p - 1)} := ⟨n, Finset.mem_Ico.mpr ⟨hn2, hn_lt⟩⟩
          have hmf_bd := hCm_bd mf h ⟨hh.1, hh_sm.trans (hhs_m_le mf)⟩
          have hCm_le : Cm_fn mf ≤ C_small :=
            Finset.single_le_sum (fun m _ ↦ hCm_nn m) (Finset.mem_univ mf)
          exact hmf_bd.trans (mul_le_mul_of_nonneg_right
            (hCm_le.trans ((le_max_left _ _).trans (le_max_right _ _))) (pow_nonneg hh.1.le _))

/-- **Global RKRLS convergence from standard initialization `(y₀, y₀)` for all `p : ℕ`** on
`n = 0` or `2 ≤ n` (`0 ≤ n * h ≤ T_end`) in any real Banach space `E`. -/
theorem norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_ge {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ}
    (hord : IsRKRLSAnalyticLocalOrder T p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n = 0 ∨ 2 ≤ n) →
      (n : ℝ) * h ≤ T_end →
        ‖((rkrlsStep T f h)^[n] (y₀, y₀)).1 - TauCeti.flowOfLipschitz f hf (n * h) y₀‖ ≤
          C * h ^ p :=
  norm_rkrlsRollout_fst_sub_flowOfLipschitz_core hs hT hnc hcs hord
    (fun _ h hn1 _ ↦ by rcases h with rfl | h2 <;> omega) hf hf_cd y₀ T_end

/-- **Global RKRLS convergence from standard initialization `(y₀, y₀)` for orders `p ≤ 5`**
across all step counts `n : ℕ` (`0 ≤ n * h ≤ T_end`) in any real Banach space `E`, assuming only
`IsRKRLSAnalyticLocalOrder T p`. -/
theorem norm_rkrlsRollout_fst_sub_flowOfLipschitz_le {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ} (hp5 : p ≤ 5)
    (hord : IsRKRLSAnalyticLocalOrder T p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ T_end →
      ‖((rkrlsStep T f h)^[n] (y₀, y₀)).1 - TauCeti.flowOfLipschitz f hf (n * h) y₀‖ ≤
        C * h ^ p := by
  have hne_s : NeZero s := ⟨by omega⟩
  have hAlg : IsRKRLSOrder T p := (isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT p).mp hord
  have hn1 : 3 ≤ p → T.IsOrder (p - 1) := fun hp3 ↦ by
    interval_cases p
    · exact ((isRKRLSOrder_three_iff hnc hcs).mp hAlg).1.mono (by omega : 2 ≤ 3)
    · exact ((isRKRLSOrder_four_iff hnc hcs).mp hAlg).1.mono (by omega : 3 ≤ 4)
    · exact ((isRKRLSOrder_four_iff hnc hcs).mp (hAlg.mono (by omega : 4 ≤ 5))).1
  obtain ⟨C, hC, h₀, hh₀, hbd⟩ := norm_rkrlsRollout_fst_sub_flowOfLipschitz_core hs hT hnc hcs hord
    (fun _ _ _ hp3 ↦ hn1 hp3) hf hf_cd y₀ T_end
  exact ⟨C, hC, h₀, hh₀, fun h hh n hnT ↦ hbd h hh n trivial hnT⟩

/-- Algebraic-order variant of `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le` taking
`IsRKRLSOrder T p` (`p ≤ 5`). -/
theorem norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_isRKRLSOrder {s : ℕ} {T : ButcherTableau s}
    (hs : 2 ≤ s) (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hcs : T.nodes ⟨s - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1) {p : ℕ} (hp5 : p ≤ 5)
    (hord : IsRKRLSOrder T p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (y₀ : E) (T_end : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ T_end →
      ‖((rkrlsStep T f h)^[n] (y₀, y₀)).1 - TauCeti.flowOfLipschitz f hf (n * h) y₀‖ ≤
        C * h ^ p :=
  norm_rkrlsRollout_fst_sub_flowOfLipschitz_le hs hT hnc hcs hp5
    ((isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hT p).mpr hord) hf hf_cd y₀ T_end

end RKRLSConvergence

end ButcherTableau

/-! ### Non-Vacuity Convergence Witnesses -/

section ConvergenceWitnesses
open ButcherTableau

/-- Concrete `O(h^2)` RKRLS convergence witness for `heunTableau` along `y' = -y` on `[0, 1]`. -/
theorem heunTableau_rkrls_convergence_neg
    (hf : LipschitzWith 1 (fun x : ℝ ↦ -x)) (y₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ 1 →
      ‖((rkrlsStep heunTableau (fun x : ℝ ↦ -x) h)^[n] (y₀, y₀)).1 -
        TauCeti.flowOfLipschitz (fun x : ℝ ↦ -x) hf (n * h) y₀‖ ≤ C * h ^ 2 :=
  norm_rkrlsRollout_fst_sub_flowOfLipschitz_le (by omega) heunTableau_isExplicit
    heunTableau_isNodeConsistent heunTableau_nodes_one (by decide)
    heunTableau_isRKRLSAnalyticLocalOrder_two hf contDiff_neg y₀ 1

/-- Concrete `O(h^4)` RKRLS convergence witness for an explicit node-consistent 4-stage tableau
along `y' = -y` on `[0, 1]`. -/
theorem exists_rkrlsOrder_four_convergence_neg :
    ∃ T : ButcherTableau 4, T.IsExplicit ∧ T.IsNodeConsistent ∧ IsRKRLSAnalyticLocalOrder T 4 ∧
      ∀ (hf : LipschitzWith 1 (fun x : ℝ ↦ -x)) (y₀ : ℝ),
        ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ 1 →
          ‖((rkrlsStep T (fun x : ℝ ↦ -x) h)^[n] (y₀, y₀)).1 -
            TauCeti.flowOfLipschitz (fun x : ℝ ↦ -x) hf (n * h) y₀‖ ≤ C * h ^ 4 := by
  let T : ButcherTableau 4 :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 6 | 2, 0 => -5 / 6 | 2, 1 => 3 / 2
        | 3, 0 => 7 / 2 | 3, 1 => -25 / 6 | 3, 2 => 5 / 3 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 / 5 | 2 => 1 / 2 | _ => 1 / 10
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 3 | _ => 1 }
  have hE : T.IsExplicit := by
    rw [isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [T]
  have hnc : T.IsNodeConsistent := by
    rw [isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
    fin_cases i <;> norm_num [T]
  have hcs : T.nodes ⟨4 - 1, by decide⟩ = 1 := by simp [T]
  have hAc : ∀ i : Fin 4, Matrix.mulVec T.matrix T.nodes i =
      match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 / 4 | _ => 5 / 12 := fun i ↦ by
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, T, Matrix.of_apply] <;>
      norm_num
  have hAc2 : ∀ i : Fin 4, Matrix.mulVec T.matrix (fun j ↦ T.nodes j ^ 2) i =
      match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 / 24 | _ => 5 / 8 := fun i ↦ by
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, T, Matrix.of_apply] <;>
      norm_num
  have ho4 : T.IsOrder 4 := by
    rw [isOrder_four_iff hnc]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [isOrderOne_iff, Fin.sum_univ_four]; norm_num [T]
    · rw [Fin.sum_univ_four]; norm_num [T]
    · rw [Fin.sum_univ_four]; norm_num [T]
    · simp only [Fin.sum_univ_four, T, Matrix.of_apply]; norm_num
    · rw [Fin.sum_univ_four]; norm_num [T]
    · simp_rw [Fin.sum_univ_four, hAc2]; norm_num [T]
    · simp_rw [Fin.sum_univ_four, hAc]; norm_num [T]
    · simp_rw [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hAc]; norm_num [T]
  have hRK4 : IsRKRLSAnalyticLocalOrder T 4 := by
    rw [isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder hE]
    refine (isRKRLSOrder_four_iff hnc hcs).mpr ⟨ho4, Or.inl ⟨?_, ?_⟩⟩
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, T, Matrix.of_apply]; norm_num
    · simp [T]
  exact ⟨T, hE, hnc, hRK4, fun hf y₀ ↦
    norm_rkrlsRollout_fst_sub_flowOfLipschitz_le (by omega) hE hnc hcs (by decide)
      hRK4 hf contDiff_neg y₀ 1⟩

end ConvergenceWitnesses

end Papers.arxiv_2607_06788
