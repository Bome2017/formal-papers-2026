module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.ChiangHatD

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Regret Guarantees for Coordinate-Persistent `TP-VR-Opt` (`arXiv:2605.22191v1`)

Optimistic projected-gradient stability, general $(\eta, \delta)$ expected static regret bound,
recovery of the $\widetilde{O}(D d^2 \sqrt{D_T})$ regret rate for gradually evolving smooth
bandit convex optimization under standard Lean axioms, canonical infinite-product coordinate
probability space, and joint non-vacuity witness.

## Main declarations
* `chiang_ogd_stability_sum_le`: optimistic projected-gradient inequality retaining the negative
  consecutive center movement term $-\frac{1}{4\eta} \sum_{t < T-1} \|y_{t+1} - y_t\|^2$.
* `chiang_exp_regret_le`: general $(\eta, \delta)$ expected static regret bound for the
  coordinate-persistent estimator rollout.
* `chiang_gradually_evolving_regret`: explicit $\widetilde{O}(D d^2 \sqrt{D_T + 1} +
  D^2 \beta d^{3/2} \sqrt{\log T})$ expected regret bound under oracle-tuned $(\eta, \delta)$.
* `coordSampleSpace`, `coordFiltration`, `coordMeasure`: canonical infinite-product sample space,
  causal filtration, and uniform coordinate measure.
* `unitBallQuadLoss`, `chiang_nonvacuous`: concrete smooth convex loss on `unitBallDomain 2` and
  joint non-vacuity witness.

## Source correspondence
* Section 4.2 (`sec:comp_chiang`, `twopoint_vr.tex:214-224`) of `arXiv:2605.22191v1`.
* Appendix B.3 (`app:comp_chiang`, `app_two_point.tex:529-568`) of `arXiv:2605.22191v1`.

## Formalization Notes
In `app_two_point.tex:556`, the expectation operator on $\sum_{t=2}^T \|y_t - y_{t-1}\|^2$ is
omitted from the display (`chiang_exp_regret_le` states the expected sum). In
`twopoint_vr.tex:222` and `app_two_point.tex:567`, the $\widetilde{O}(D d^2 \sqrt{D_T})$ notation
suppresses the $\sqrt{D_T + 1}$ regularization offset and additive $D^2 \beta d^{3/2}
\sqrt{\log T}$ term arising from $D^2 / (2\eta)$ (`chiang_gradually_evolving_regret` states the
explicit non-asymptotic bound).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Optimistic Projected-Gradient Stability and Expected Regret Bounds -/

section ChiangRegret

private lemma integrable_sq_real_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable[mΩ] φ) {C : ℝ}
    (hbdd : ∀ ω, |φ ω| ≤ C) : Integrable (fun ω ↦ φ ω ^ 2) P :=
  Integrable.of_bound (hφ.pow_const 2).aestronglyMeasurable (C ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2)

/-- Optimistic projected-gradient regret inequality retaining the negative consecutive center
movement term `- (1 / (4 * η)) * ∑_{t < T - 1} ‖y (t + 1) - y t‖^2`. -/
lemma chiang_ogd_stability_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C)
    (y' y m gHat : ℕ → E) {yStar : E} {η : ℝ} (hη : 0 < η) (hyStar : yStar ∈ C)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪gHat t, y t - yStar⟫_ℝ ≤
      ‖yStar - y' 0‖ ^ 2 / (2 * η) + η * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 -
        (1 / (4 * η)) * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ ^ 2 := by
  have htight := optimistic_ogd_sum_tight hCne hCcl hCcv y' y m gHat hη hyStar hy hy' T
  have htail_nn : 0 ≤ ‖yStar - y' T‖ ^ 2 / (2 * η) := by positivity
  have hdrift : (1 / (4 * η)) * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ ^ 2 ≤
      ∑ t ∈ Finset.range T, (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) / (2 * η) := by
    cases T with
    | zero => simp
    | succ n =>
        rw [Nat.succ_sub_one, ← Finset.sum_div]
        have hstep : (1 / 2 : ℝ) * ∑ t ∈ Finset.range n, ‖y (t + 1) - y t‖ ^ 2 ≤
            ∑ t ∈ Finset.range (n + 1), (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) := by
          have h1 : ∑ t ∈ Finset.range n, (1 / 2 : ℝ) * ‖y (t + 1) - y t‖ ^ 2 ≤
              ∑ t ∈ Finset.range n, (‖y (t + 1) - y' (t + 1)‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ by
              have htri : ‖y (t + 1) - y t‖ ≤ ‖y (t + 1) - y' (t + 1)‖ + ‖y' (t + 1) - y t‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le
                  (y (t + 1) - y' (t + 1)) (y' (t + 1) - y t)
              have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
              nlinarith [sq_nonneg (‖y (t + 1) - y' (t + 1)‖ - ‖y' (t + 1) - y t‖)]
          have h2 : ∑ t ∈ Finset.range n,
              (‖y (t + 1) - y' (t + 1)‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) ≤
              ∑ t ∈ Finset.range (n + 1), (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hA : ∑ t ∈ Finset.range n, ‖y (t + 1) - y' (t + 1)‖ ^ 2 ≤
                ∑ t ∈ Finset.range (n + 1), ‖y t - y' t‖ ^ 2 := by
              rw [Finset.sum_range_succ']; linarith [sq_nonneg ‖y 0 - y' 0‖]
            have hB : ∑ t ∈ Finset.range n, ‖y' (t + 1) - y t‖ ^ 2 ≤
                ∑ t ∈ Finset.range (n + 1), ‖y' (t + 1) - y t‖ ^ 2 := by
              rw [Finset.sum_range_succ]; linarith [sq_nonneg ‖y' (n + 1) - y n‖]
            exact add_le_add hA hB
          rw [← Finset.mul_sum] at h1; exact h1.trans h2
        calc (1 / (4 * η)) * ∑ t ∈ Finset.range n, ‖y (t + 1) - y t‖ ^ 2
            = ((1 / 2 : ℝ) * ∑ t ∈ Finset.range n, ‖y (t + 1) - y t‖ ^ 2) / (2 * η) := by
              field_simp [hη.ne']; ring
          _ ≤ (∑ t ∈ Finset.range (n + 1),
                (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2)) / (2 * η) :=
              div_le_div_of_nonneg_right hstep (by positivity)
  rw [sub_div] at htight; linarith

private lemma chiang_bias_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {i : ℕ → Ω → Fin d} (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (hi_law : ∀ t, HasLaw (i t) (PMF.uniformFintype (Fin d)).toMeasure P)
    (hi_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (i t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (y0 : EuclideanSpace ℝ (Fin d)) {η δ : ℝ}
    (hδ0 : 0 < δ) (hδr : δ ≤ dom.r) {yStar : EuclideanSpace ℝ (Fin d)} (hyStar_X : yStar ∈ dom.X)
    (hbias_int : ∀ t, Integrable (fun ω ↦ ⟪(f t).grad
      (chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ t ω) -
      chiangGrad dom (fun s ↦ (f s).fn) i y0 η δ t ω,
      chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ t ω - yStar⟫_ℝ) P) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, ⟪(f t).grad (chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ t ω) -
        chiangGrad dom (fun s ↦ (f s).fn) i y0 η δ t ω,
        chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ t ω - yStar⟫_ℝ ∂P ≤
      dom.D * d * β * δ * T / 2 := by
  let y := chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ
  let m := chiangPred dom (fun s ↦ (f s).fn) i y0 η δ
  let gHat := chiangGrad dom (fun s ↦ (f s).fn) i y0 η δ
  change ∑ t ∈ Finset.range T, ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P ≤
    dom.D * d * β * δ * T / 2
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hy_meas := measurable_chiangCenter F dom hf_meas hi_adapt y0 η δ
  have hm_meas := measurable_chiangPred F dom hf_meas hi_adapt y0 η δ
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0.le dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  have hy_mem : ∀ t ω, y t ω ∈ dom.shrunkSet (δ / dom.r) :=
    chiangCenter_mem_shrunkSet dom (fun s ↦ (f s).fn) i y0 η δ
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦ dom.shrunkSet_subset_X hα0 hα1 (hy_mem t ω)
  have hm_bdd := norm_chiangPred_le dom f hL i y0 η hδ0 hδr
  have hterm : ∀ t ∈ Finset.range T,
      ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P ≤ dom.D * d * β * δ / 2 :=
    fun t _ ↦ by
      let aVec : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (f t).grad (y t ω) - m t ω
      let fluc : Fin d → Ω → ℝ := fun j ω ↦
        ⟪aVec ω - ((d : ℝ) * aVec ω j) • EuclideanSpace.single j (1 : ℝ), y t ω - yStar⟫_ℝ
      let rem : Ω → ℝ := fun ω ↦
        -⟪((d : ℝ) * (coordSlope d (f t).fn (y t ω) (i t ω) δ - (f t).grad (y t ω) (i t ω))) •
          EuclideanSpace.single (i t ω) (1 : ℝ), y t ω - yStar⟫_ℝ
      have hsplit : (fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ) =
          fun ω ↦ fluc (i t ω) ω + rem ω := by
        ext ω; dsimp [fluc, rem]
        have hgdiff : (f t).grad (y t ω) - gHat t ω =
            (aVec ω - ((d : ℝ) * aVec ω (i t ω)) • EuclideanSpace.single (i t ω) (1 : ℝ)) -
              ((d : ℝ) * (coordSlope d (f t).fn (y t ω) (i t ω) δ -
                (f t).grad (y t ω) (i t ω))) • EuclideanSpace.single (i t ω) (1 : ℝ) := by
          have hg0 : gHat t ω = m t ω +
              ((d : ℝ) * (coordSlope d (f t).fn (y t ω) (i t ω) δ - m t ω (i t ω))) •
                EuclideanSpace.single (i t ω) (1 : ℝ) := by dsimp [gHat, y, m]; rw [chiangGrad_def]
          rw [hg0]; dsimp [aVec]; module
        rw [hgdiff, inner_sub_left, sub_eq_add_neg]
      have ha_meas : Measurable[F t] aVec :=
        ((f t).measurable_grad.comp (hy_meas t)).sub (hm_meas t)
      have hfluc_meas : ∀ j, Measurable[F t] (fluc j) := fun j ↦
        continuous_inner.measurable.comp
          ((ha_meas.sub ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
            ha_meas).const_mul (d : ℝ)).smul measurable_const)).prodMk
            ((hy_meas t).sub_const yStar))
      have hfluc_int : ∀ j, Integrable (fluc j) P := fun j ↦
        Integrable.of_bound ((hfluc_meas j).mono (F.le t) le_rfl).aestronglyMeasurable
          (((L + (d : ℝ) * L) * (1 + (d : ℝ))) * dom.D)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            have ha_bdd : ‖aVec ω‖ ≤ L + (d : ℝ) * L :=
              (norm_sub_le _ _).trans (add_le_add ((f t).grad_norm_le _ (hy_X t ω)) (hm_bdd t ω))
            have haj : |aVec ω j| ≤ L + (d : ℝ) * L := (PiLp.norm_apply_le _ _).trans ha_bdd
            have h1 : ‖aVec ω - ((d : ℝ) * aVec ω j) • EuclideanSpace.single j (1 : ℝ)‖ ≤
                (L + (d : ℝ) * L) * (1 + (d : ℝ)) := by
              have htri := norm_sub_le (aVec ω)
                (((d : ℝ) * aVec ω j) • EuclideanSpace.single j (1 : ℝ))
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
                show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one] at htri
              nlinarith [Nat.cast_nonneg (α := ℝ) d]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul h1 (dom.norm_sub_le_D (hy_X t ω) hyStar_X) (norm_nonneg _)
                (by positivity)))
      have hfluc_sum_zero : ∀ ω, ∑ j : Fin d, fluc j ω = 0 := fun ω ↦ by
        dsimp [fluc]; rw [← sum_inner]
        have hvec : ∑ j : Fin d,
            (aVec ω - ((d : ℝ) * aVec ω j) • EuclideanSpace.single j (1 : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ]
          have hbasis : ∑ j : Fin d, (aVec ω j) • EuclideanSpace.single j (1 : ℝ) = aVec ω := by
            simpa [EuclideanSpace.basisFun_apply] using
              (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (aVec ω)
          have hsmul : ∑ j : Fin d,
              ((d : ℝ) * aVec ω j) • EuclideanSpace.single j (1 : ℝ) = (d : ℝ) • aVec ω := by
            simp_rw [← smul_smul, ← Finset.smul_sum, hbasis]
          rw [hsmul, sub_self]
        rw [hvec, inner_zero_left]
      have hfluc_exp_zero : ∫ ω, fluc (i t ω) ω ∂P = 0 := by
        rw [integral_eval_indep_uniform (F.le t) ((hi_adapt t).mono (F.le (t + 1)) le_rfl)
          (hi_law t) (hi_indep t) hfluc_meas hfluc_int,
          ← integral_finsetSum Finset.univ fun j _ ↦ hfluc_int j]
        simp [hfluc_sum_zero]
      have hfluc_i_int : Integrable (fun ω ↦ fluc (i t ω) ω) P := by
        have heq : (fun ω ↦ fluc (i t ω) ω) =
            fun ω ↦ ∑ j : Fin d, if i t ω = j then fluc j ω else 0 := by ext ω; simp
        rw [heq]
        refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.mono' (hfluc_int j).norm
          (Measurable.ite
            ((measurableSet_singleton j).preimage ((hi_adapt t).mono (F.le (t + 1)) le_rfl))
            ((hfluc_meas j).mono (F.le t) le_rfl) measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
      have hrem_int : Integrable rem P := by
        have heq : rem = fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ -
            fluc (i t ω) ω := by
          ext ω; linarith [congr_fun hsplit ω]
        rw [heq]; exact (hbias_int t).sub hfluc_i_int
      have hrem_le : ∀ ω, rem ω ≤ dom.D * d * β * δ / 2 := fun ω ↦ by
        dsimp [rem]
        have hcs := abs_real_inner_le_norm
          (((d : ℝ) * (coordSlope d (f t).fn (y t ω) (i t ω) δ - (f t).grad (y t ω) (i t ω))) •
            EuclideanSpace.single (i t ω) (1 : ℝ)) (y t ω - yStar)
        have hnorm1 : ‖((d : ℝ) * (coordSlope d (f t).fn (y t ω) (i t ω) δ -
            (f t).grad (y t ω) (i t ω))) • EuclideanSpace.single (i t ω) (1 : ℝ)‖ ≤
            (d : ℝ) * (β * δ / 2) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
            show ‖EuclideanSpace.single (i t ω) (1 : ℝ)‖ = 1 by simp, mul_one]
          exact mul_le_mul_of_nonneg_left
            (abs_coordSlope_sub_grad_le dom (f t) hβ (i t ω) hδ0 hδr (hy_mem t ω))
            (Nat.cast_nonneg d)
        have hbd := hcs.trans (mul_le_mul hnorm1 (dom.norm_sub_le_D (hy_X t ω) hyStar_X)
          (norm_nonneg _) (by positivity))
        linarith [neg_le_abs (⟪((d : ℝ) * (coordSlope d (f t).fn (y t ω) (i t ω) δ -
          (f t).grad (y t ω) (i t ω))) • EuclideanSpace.single (i t ω) (1 : ℝ),
          y t ω - yStar⟫_ℝ)]
      rw [hsplit, integral_add hfluc_i_int hrem_int, hfluc_exp_zero, zero_add]
      simpa [probReal_univ] using integral_mono hrem_int (integrable_const _) hrem_le
  calc ∑ t ∈ Finset.range T, ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P
      ≤ ∑ _ ∈ Finset.range T, (dom.D * d * β * δ / 2) := Finset.sum_le_sum hterm
    _ = dom.D * d * β * δ * T / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- General `(η, δ)` expected static regret bound for the coordinate-persistent optimistic gradient
estimator rollout over horizon `T`. -/
theorem chiang_exp_regret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {i : ℕ → Ω → Fin d} (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (hi_law : ∀ t, HasLaw (i t) (PMF.uniformFintype (Fin d)).toMeasure P)
    (hi_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (i t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    {y0 : EuclideanSpace ℝ (Fin d)} {η δ : ℝ} (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη : 0 < η) (hδ0 : 0 < δ) (hδr : δ ≤ dom.r) (T : ℕ) :
    let x := chiangPlay dom (fun t ↦ (f t).fn) i y0 η δ
    let y := chiangCenter dom (fun t ↦ (f t).fn) i y0 η δ
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      dom.D ^ 2 / (2 * η) + 12 * η * (d : ℝ) ^ 4 * gradVariation dom.X f T +
        (η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log T) - 1 / (4 * η)) *
          ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖y (t + 1) ω - y t ω‖ ^ 2 ∂P +
        (3 / 2 : ℝ) * (d : ℝ) ^ 2 * η * β ^ 2 * δ ^ 2 * T +
        dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T := by
  intro x y
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hβ : 0 ≤ β := (f 0).nonneg_beta_of_domain dom
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0.le dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  let y' := chiangAux dom (fun t ↦ (f t).fn) i y0 η δ
  let m := chiangPred dom (fun t ↦ (f t).fn) i y0 η δ
  let gHat := chiangGrad dom (fun t ↦ (f t).fn) i y0 η δ
  let Fsum : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ t ∈ Finset.range T, (f t).fn u
  have hFcont : Continuous Fsum := by
    have := fun t ↦ (f t).continuous_fn
    fun_prop
  obtain ⟨xStar, hxStar, hmin⟩ := dom.isCompact.exists_isMinOn dom.nonempty hFcont.continuousOn
  have hle : ∀ ω u, u ∈ dom.X →
      staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ≤
        staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T := fun ω u hu ↦ by
    change ∑ t ∈ Finset.range T, ((f t).fn (x t ω) - (f t).fn u) ≤
      ∑ t ∈ Finset.range T, ((f t).fn (x t ω) - (f t).fn xStar)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    exact sub_le_sub_left (hmin hu) _
  have heq_sup : ∀ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) ''
      dom.X) = staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T := fun ω ↦
    le_antisymm
      (csSup_le ⟨_, xStar, hxStar, rfl⟩ fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu)
      (le_csSup ⟨staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T,
        fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu⟩ ⟨xStar, hxStar, rfl⟩)
  simp_rw [heq_sup]
  let yStar : EuclideanSpace ℝ (Fin d) := (1 - δ / dom.r) • xStar
  have hyStar_shr : yStar ∈ dom.shrunkSet (δ / dom.r) := dom.smul_mem_shrunkSet hxStar
  have hyStar_X : yStar ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 hyStar_shr
  have hy0_X : y0 ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 hy0
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hy_meas := measurable_chiangCenter F dom hf_meas hi_adapt y0 η δ
  have hm_meas := measurable_chiangPred F dom hf_meas hi_adapt y0 η δ
  have hgHat_meas : ∀ t, Measurable[mΩ] (gHat t) := fun t ↦
    (measurable_chiangGrad F dom hf_meas hi_adapt y0 η δ t).mono (F.le (t + 1)) le_rfl
  have hy_mem := chiangCenter_mem_shrunkSet dom (fun t ↦ (f t).fn) i y0 η δ
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦ dom.shrunkSet_subset_X hα0 hα1 (hy_mem t ω)
  have hx_mem := chiangPlay_mem_X dom (fun t ↦ (f t).fn) i y0 η hδ0.le hδr
  have hm_bdd := norm_chiangPred_le dom f hL i y0 η hδ0 hδr
  have hgHat_sub_bdd : ∀ t ω, ‖gHat t ω - m t ω‖ ≤ 2 * (d : ℝ) * L := fun t ω ↦ by
    have hsq : ‖gHat t ω - m t ω‖ ^ 2 ≤ (2 * (d : ℝ) * L) ^ 2 := by
      dsimp only [gHat, m]; rw [norm_sq_chiangGrad_sub_pred]
      have hv := abs_coordSlope_le dom (f t) hL (i t ω) hδ0 hδr (hy_mem t ω)
      have hm := abs_chiangPred_apply_le dom f hL i y0 η hδ0 hδr t ω (i t ω)
      have hdiff : |coordSlope d (f t).fn (y t ω) (i t ω) δ - m t ω (i t ω)| ≤ 2 * L := by
        linarith [abs_sub (coordSlope d (f t).fn (y t ω) (i t ω) δ) (m t ω (i t ω))]
      have hp := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs] at hp; nlinarith [sq_nonneg (d : ℝ)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  have hreg_int : Integrable
      (fun ω ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T) P :=
    Integrable.of_bound ((Finset.measurable_sum (Finset.range T) fun t _ ↦
      ((f t).measurable_fn.comp ((measurable_chiangPlay F dom hf_meas hi_adapt y0 η δ t).mono
        (F.le (t + 1)) le_rfl)).sub_const ((f t).fn xStar)).aestronglyMeasurable)
      ((T : ℝ) * (L * dom.D)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T|
            ≤ ∑ t ∈ Finset.range T, |(f t).fn (x t ω) - (f t).fn xStar| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range T, (L * dom.D) := Finset.sum_le_sum fun t _ ↦
              ((f t).abs_sub_le_of_mem hL (hx_mem t ω) hxStar).trans
                (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_mem t ω) hxStar) hL)
          _ = (T : ℝ) * (L * dom.D) := by simp)
  have hsq_int : ∀ t, Integrable (fun ω ↦ ‖gHat t ω - m t ω‖ ^ 2) P := fun t ↦
    integrable_sq_real_of_bound
      (((hgHat_meas t).sub ((hm_meas t).mono (F.le t) le_rfl)).norm)
      fun ω ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hgHat_sub_bdd t ω
  have hydiff_int : ∀ t, Integrable (fun ω ↦ ‖y (t + 1) ω - y t ω‖ ^ 2) P := fun t ↦
    integrable_sq_real_of_bound
      ((((hy_meas (t + 1)).mono (F.le (t + 1)) le_rfl).sub
        ((hy_meas t).mono (F.le t) le_rfl)).norm)
      fun ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact dom.norm_sub_le_D (hy_X (t + 1) ω) (hy_X t ω)
  have hbias_int : ∀ t,
      Integrable (fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ) P := fun t ↦
    Integrable.of_bound (continuous_inner.measurable.comp
      ((((f t).measurable_grad.comp ((hy_meas t).mono (F.le t) le_rfl)).sub (hgHat_meas t)).prodMk
        (((hy_meas t).mono (F.le t) le_rfl).sub_const yStar))).aestronglyMeasurable
      ((L + (d : ℝ) * L + 2 * (d : ℝ) * L) * dom.D) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h1 : ‖(f t).grad (y t ω) - gHat t ω‖ ≤ L + (d : ℝ) * L + 2 * (d : ℝ) * L := by
          rw [show (f t).grad (y t ω) - gHat t ω =
            (f t).grad (y t ω) - m t ω - (gHat t ω - m t ω) by abel]
          linarith [norm_sub_le ((f t).grad (y t ω) - m t ω) (gHat t ω - m t ω),
            norm_sub_le ((f t).grad (y t ω)) (m t ω), (f t).grad_norm_le _ (hy_X t ω),
            hm_bdd t ω, hgHat_sub_bdd t ω]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul h1 (dom.norm_sub_le_D (hy_X t ω) hyStar_X) (norm_nonneg _) (by positivity)))
  let f1 : Ω → ℝ := fun _ ↦ dom.D ^ 2 / (2 * η)
  let f2 : Ω → ℝ := fun ω ↦ η * ∑ t ∈ Finset.range T, ‖gHat t ω - m t ω‖ ^ 2
  let f3 : Ω → ℝ :=
    fun ω ↦ -((1 / (4 * η)) * ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) ω - y t ω‖ ^ 2)
  let f4 : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ
  let f5 : Ω → ℝ := fun _ ↦ (L + L * dom.D / dom.r) * δ * T
  have hpw : ∀ ω, staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T ≤
      (((f1 ω + f2 ω) + f3 ω) + f4 ω) + f5 ω := fun ω ↦ by
    dsimp only [f1, f2, f3, f4, f5]
    have hdec := staticRegret_le_shrunk dom f (x := fun t ↦ x t ω) (y := fun t ↦ y t ω)
      (v := fun t ↦ EuclideanSpace.single (i t ω) (1 : ℝ)) T hL hxStar hδ0.le hδr
      (fun t _ ↦ hy_mem t ω) (fun t _ ↦ by simp)
      (fun t _ ↦ by dsimp only [x, y]; rw [chiangPlay_def])
    have hconv : ∑ t ∈ Finset.range T, ((f t).fn (y t ω) - (f t).fn yStar) ≤
        ∑ t ∈ Finset.range T, ⟪gHat t ω, y t ω - yStar⟫_ℝ +
          ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hc := (f t).sub_le_inner_grad (hy_X t ω) hyStar_X
      rw [show (f t).grad (y t ω) = gHat t ω + ((f t).grad (y t ω) - gHat t ω) by abel,
        inner_add_left] at hc
      linarith
    have hogd := chiang_ogd_stability_sum_le (dom.shrunkSet_nonempty (δ / dom.r))
      (dom.shrunkSet_isClosed (δ / dom.r)) (dom.shrunkSet_convex (δ / dom.r))
      (fun t ↦ y' t ω) (fun t ↦ y t ω) (fun t ↦ m t ω) (fun t ↦ gHat t ω)
      hη hyStar_shr (fun _ ↦ by dsimp only [y, y', m]; rw [chiangCenter_def]; rfl)
      (fun _ ↦ by dsimp only [y', gHat]; rw [chiangAux_succ]; rfl) T
    have hdiam : ‖yStar - y' 0 ω‖ ^ 2 / (2 * η) ≤ dom.D ^ 2 / (2 * η) := by
      have hy'0 : y' 0 ω = y0 := by dsimp only [y']; rw [chiangAux_zero]
      rw [hy'0]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (dom.norm_sub_le_D hyStar_X hy0_X) 2) (by positivity)
    linarith
  have hi1 : Integrable f1 P := integrable_const _
  have hi2 : Integrable f2 P :=
    (integrable_finsetSum (Finset.range T) fun t _ ↦ hsq_int t).const_mul η
  have hi3 : Integrable f3 P :=
    ((integrable_finsetSum (Finset.range (T - 1)) fun t _ ↦ hydiff_int t).const_mul _).neg
  have hi4 : Integrable f4 P := integrable_finsetSum (Finset.range T) fun t _ ↦ hbias_int t
  have hi5 : Integrable f5 P := integrable_const _
  have hi12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ (f1 ω + f2 ω) + f3 ω) P := hi12.add hi3
  have hi1234 : Integrable (fun ω ↦ ((f1 ω + f2 ω) + f3 ω) + f4 ω) P := hi123.add hi4
  have hi12345 : Integrable (fun ω ↦ (((f1 ω + f2 ω) + f3 ω) + f4 ω) + f5 ω) P := hi1234.add hi5
  have hint := integral_mono hreg_int hi12345 hpw
  rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3,
    integral_add hi1 hi2] at hint
  dsimp only [f1, f2, f3, f4, f5] at hint
  rw [integral_const, integral_const, integral_neg, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun t _ ↦ hsq_int t), integral_finsetSum _ (fun t _ ↦ hydiff_int t),
    integral_finsetSum _ (fun t _ ↦ hbias_int t)] at hint
  simp only [smul_eq_mul, probReal_univ, one_mul] at hint
  have hbias_sum := chiang_bias_sum_le F hi_adapt hi_law hi_indep dom f hL hβ y0 hδ0 hδr
    hyStar_X hbias_int T
  change ∑ t ∈ Finset.range T, ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P ≤
    dom.D * d * β * δ * T / 2 at hbias_sum
  have hres := sum_integral_chiangGrad_sub_pred_sq_le (P := P) (η := η) F dom f hi_adapt y0
    hδ0 hδr T
  change ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
    3 * (d : ℝ) ^ 2 * ∑ t ∈ Finset.range T, ∫ ω,
        hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P +
      (3 / 2 : ℝ) * (d : ℝ) ^ 2 * β ^ 2 * δ ^ 2 * T at hres
  have hhatD := sum_integral_hatD_le F hi_adapt hi_law hi_indep dom f y hy_meas hy_X T
  have hη_res : η * ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
      12 * η * (d : ℝ) ^ 4 * gradVariation dom.X f T +
        η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log T) *
          ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖y (t + 1) ω - y t ω‖ ^ 2 ∂P +
        (3 / 2 : ℝ) * (d : ℝ) ^ 2 * η * β ^ 2 * δ ^ 2 * T := by
    have h1 : 3 * (d : ℝ) ^ 2 *
        ∑ t ∈ Finset.range T, ∫ ω,
          hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t ∂P ≤
        12 * (d : ℝ) ^ 4 * gradVariation dom.X f T +
          24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log T *
            ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖y (t + 1) ω - y t ω‖ ^ 2 ∂P :=
      (mul_le_mul_of_nonneg_left hhatD (by positivity)).trans_eq (by ring)
    have hres' : ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
        12 * (d : ℝ) ^ 4 * gradVariation dom.X f T +
          24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log T *
            ∑ t ∈ Finset.range (T - 1), ∫ ω, ‖y (t + 1) ω - y t ω‖ ^ 2 ∂P +
          (3 / 2 : ℝ) * (d : ℝ) ^ 2 * β ^ 2 * δ ^ 2 * T := by linarith
    exact (mul_le_mul_of_nonneg_left hres' hη.le).trans_eq (by ring)
  linarith

/-- Non-asymptotic expected static regret bound for smooth gradually evolving environments under
oracle-tuned step size `η` and exploration radius `δ`. -/
theorem chiang_gradually_evolving_regret {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {i : ℕ → Ω → Fin d} (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (hi_law : ∀ t, HasLaw (i t) (PMF.uniformFintype (Fin d)).toMeasure P)
    (hi_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (i t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {T : ℕ} (hT : 2 ≤ T) {η δ : ℝ} {y0 : EuclideanSpace ℝ (Fin d)}
    (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη_eq : η = min (dom.D / (4 * (d : ℝ) ^ 2 * Real.sqrt (gradVariation dom.X f T + 1)))
      (1 / (16 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log T))))
    (hδ_eq : δ = min (Real.sqrt (gradVariation dom.X f T + 1) / (β * T))
      (min (1 / (β * Real.sqrt T)) (dom.r / 2))) :
    let x := chiangPlay dom (fun t ↦ (f t).fn) i y0 η δ
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      (6 + 3 * L / (2 * dom.r * β)) * dom.D * (d : ℝ) ^ 2 *
          Real.sqrt (gradVariation dom.X f T + 1) +
        8 * dom.D ^ 2 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log T) := by
  intro x
  obtain ⟨DT, hDT⟩ : ∃ DT : ℝ, gradVariation dom.X f T = DT := ⟨_, rfl⟩
  rw [hDT] at hη_eq hδ_eq ⊢
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hD0 : 0 ≤ dom.D := dom.D_nonneg
  have hDpos : 0 < dom.D := dom.D_pos
  have hrpos : 0 < dom.r := dom.r_pos
  have hdom2r : 2 * dom.r ≤ dom.D := dom.two_mul_r_le_D
  have hDT0 : 0 ≤ DT := hDT ▸ gradVariation_nonneg dom.X f T
  have hDT1 : 0 < DT + 1 := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlogT : (1 / 2 : ℝ) < Real.log (T : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hT2)
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hdrpow_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hd0 _
  have hdrpow_sq : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (d : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have hη : 0 < η := by
    rw [hη_eq]
    exact lt_min
      (div_pos hDpos (mul_pos (mul_pos (by norm_num) (pow_pos hd0 2)) (Real.sqrt_pos.2 hDT1)))
      (div_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) hβ) hdrpow_pos)
        (Real.sqrt_pos.2 hlogT_pos)))
  have hδ0 : 0 < δ := by
    rw [hδ_eq]
    exact lt_min (div_pos (Real.sqrt_pos.2 hDT1) (mul_pos hβ hT0))
      (lt_min (div_pos one_pos (mul_pos hβ (Real.sqrt_pos.2 hT0))) (by linarith))
  have hδr : δ ≤ dom.r :=
    (hδ_eq ▸ (min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  have hexp := chiang_exp_regret_le F hi_adapt hi_law hi_indep dom f hy0 hη hδ0 hδr T
  let Reg : ℝ :=
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) ∂P
  let S_move : ℝ := ∑ t ∈ Finset.range (T - 1),
    ∫ ω, ‖chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ (t + 1) ω -
      chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ t ω‖ ^ 2 ∂P
  have hysum_nn : 0 ≤ S_move :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  change Reg ≤ dom.D ^ 2 / (2 * η) + 12 * η * (d : ℝ) ^ 4 * gradVariation dom.X f T +
    (η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log T) - 1 / (4 * η)) * S_move +
    (3 / 2 : ℝ) * (d : ℝ) ^ 2 * η * β ^ 2 * δ ^ 2 * T +
    dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T at hexp
  rw [hDT] at hexp
  change Reg ≤ (6 + 3 * L / (2 * dom.r * β)) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) +
    8 * dom.D ^ 2 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log T)
  clear_value Reg S_move
  clear x hy0 hDT f hi_adapt hi_law hi_indep i y0 F
  have hη_le1 : η ≤ dom.D / (4 * (d : ℝ) ^ 2 * Real.sqrt (DT + 1)) := hη_eq ▸ min_le_left _ _
  have hη_le2 : η ≤ 1 / (16 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (T : ℝ))) :=
    hη_eq ▸ min_le_right _ _
  have hδ_le1 : δ ≤ Real.sqrt (DT + 1) / (β * T) := hδ_eq ▸ min_le_left _ _
  have hd2_ge_one : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hd0.le hd1
  have hneg_coef : η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log (T : ℝ)) - 1 / (4 * η) ≤ 0 := by
    have hη_sq : η ^ 2 ≤ 1 / (256 * β ^ 2 * (d : ℝ) ^ 3 * Real.log (T : ℝ)) := by
      have hp := pow_le_pow_left₀ hη.le hη_le2 2
      rw [div_pow, one_pow, mul_pow, mul_pow, mul_pow, hdrpow_sq,
        Real.sq_sqrt hlogT_pos.le] at hp
      exact hp.trans_eq (by ring)
    have h1 : η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log (T : ℝ)) * (4 * η) ≤ 1 := by
      calc η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log (T : ℝ)) * (4 * η)
          = η ^ 2 * (96 * β ^ 2 * (d : ℝ) ^ 3 * Real.log (T : ℝ)) := by ring
        _ ≤ (1 / (256 * β ^ 2 * (d : ℝ) ^ 3 * Real.log (T : ℝ))) *
              (96 * β ^ 2 * (d : ℝ) ^ 3 * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hη_sq (by positivity)
        _ = 96 / 256 := by field_simp [hβ.ne', hd0.ne', hlogT_pos.ne']
        _ ≤ 1 := by norm_num
    rw [sub_nonpos]; exact (le_div_iff₀ (by positivity)).2 h1
  have hneg_term :
      (η * (24 * (d : ℝ) ^ 3 * β ^ 2 * Real.log (T : ℝ)) - 1 / (4 * η)) * S_move ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hneg_coef hysum_nn
  have hA1 : dom.D ^ 2 / (2 * η) ≤
      2 * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) +
        8 * dom.D ^ 2 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
    let A := dom.D / (4 * (d : ℝ) ^ 2 * Real.sqrt (DT + 1))
    let B := 1 / (16 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (T : ℝ)))
    have hηA : dom.D ^ 2 / (2 * A) = 2 * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by
      dsimp [A]; field_simp [hDpos.ne']; ring
    have hηB : dom.D ^ 2 / (2 * B) =
        8 * dom.D ^ 2 * β * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
      dsimp [B]; field_simp; ring
    by_cases hAB : A ≤ B
    · have hmin : η = A := by rw [hη_eq]; exact min_eq_left hAB
      rw [hmin, hηA]
      linarith [show 0 ≤ 8 * dom.D ^ 2 * β * (d : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (Real.log (T : ℝ)) by positivity]
    · have hmin : η = B := by rw [hη_eq]; exact min_eq_right (le_of_not_ge hAB)
      rw [hmin, hηB]
      linarith [show 0 ≤ 2 * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) by positivity]
  have hspos : 0 < Real.sqrt (DT + 1) := Real.sqrt_pos.2 hDT1
  have hA2 : 12 * η * (d : ℝ) ^ 4 * DT ≤ 3 * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by
    calc 12 * η * (d : ℝ) ^ 4 * DT
        ≤ 12 * (dom.D / (4 * (d : ℝ) ^ 2 * Real.sqrt (DT + 1))) * (d : ℝ) ^ 4 * DT := by
          gcongr
      _ = 3 * dom.D * (d : ℝ) ^ 2 * (DT / Real.sqrt (DT + 1)) := by
          field_simp [hd0.ne']; ring
      _ ≤ 3 * dom.D * (d : ℝ) ^ 2 * ((DT + 1) / Real.sqrt (DT + 1)) := by gcongr; linarith
      _ = 3 * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by
          field_simp [hspos.ne']; rw [Real.sq_sqrt hDT1.le]
  have hB : (3 / 2 : ℝ) * (d : ℝ) ^ 2 * η * β ^ 2 * δ ^ 2 * T ≤
      (3 / 16 : ℝ) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by
    have hδ2 : δ ^ 2 ≤ (DT + 1) / (β ^ 2 * (T : ℝ) ^ 2) := by
      have hp := pow_le_pow_left₀ hδ0.le hδ_le1 2
      rwa [div_pow, Real.sq_sqrt hDT1.le, mul_pow] at hp
    calc (3 / 2 : ℝ) * (d : ℝ) ^ 2 * η * β ^ 2 * δ ^ 2 * T
        ≤ (3 / 2 : ℝ) * (d : ℝ) ^ 2 * (dom.D / (4 * (d : ℝ) ^ 2 * Real.sqrt (DT + 1))) *
            β ^ 2 * ((DT + 1) / (β ^ 2 * (T : ℝ) ^ 2)) * T := by gcongr
      _ = (3 / 8 : ℝ) * dom.D * ((DT + 1) / Real.sqrt (DT + 1)) / T := by
          field_simp [hd0.ne', hβ.ne', hT0.ne']; ring
      _ = (3 / 8 : ℝ) * dom.D * Real.sqrt (DT + 1) / T := by
          field_simp [hspos.ne']; rw [Real.sq_sqrt hDT1.le]
      _ ≤ (3 / 8 : ℝ) * dom.D * Real.sqrt (DT + 1) / 2 := by gcongr
      _ = (3 / 16 : ℝ) * dom.D * 1 * Real.sqrt (DT + 1) := by ring
      _ ≤ (3 / 16 : ℝ) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by gcongr
  have hC1 : dom.D * d * β * δ * T / 2 ≤
      (1 / 2 : ℝ) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by
    calc dom.D * d * β * δ * T / 2
        ≤ dom.D * d * β * (Real.sqrt (DT + 1) / (β * T)) * T / 2 := by gcongr
      _ = (1 / 2 : ℝ) * dom.D * d * Real.sqrt (DT + 1) := by
          field_simp [hβ.ne', hT0.ne']
      _ ≤ (1 / 2 : ℝ) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by gcongr
  have hC2 : (L + L * dom.D / dom.r) * δ * T ≤
      (3 * L / (2 * dom.r * β)) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by
    have hdom1 : 1 + dom.D / dom.r ≤ (3 / 2 : ℝ) * (dom.D / dom.r) := by
      have : (1 : ℝ) ≤ dom.D / (2 * dom.r) := (one_le_div (by positivity)).2 hdom2r
      linarith [show dom.D / (2 * dom.r) = (1 / 2) * (dom.D / dom.r) by ring]
    have hcoef_nn : 0 ≤ L + L * dom.D / dom.r := by positivity
    calc (L + L * dom.D / dom.r) * δ * T
        ≤ (L + L * dom.D / dom.r) * (Real.sqrt (DT + 1) / (β * T)) * T := by gcongr
      _ = (L * (1 + dom.D / dom.r) / β) * Real.sqrt (DT + 1) := by
          field_simp [hβ.ne', hT0.ne']
      _ ≤ (L * ((3 / 2 : ℝ) * (dom.D / dom.r)) / β) * Real.sqrt (DT + 1) := by gcongr
      _ = (3 * L / (2 * dom.r * β)) * dom.D * 1 * Real.sqrt (DT + 1) := by ring
      _ ≤ (3 * L / (2 * dom.r * β)) * dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) := by gcongr
  linarith [show 0 ≤ dom.D * (d : ℝ) ^ 2 * Real.sqrt (DT + 1) by positivity]

end ChiangRegret

/-! ### Canonical Infinite-Product Coordinate Sample Space and Non-Vacuity Witness -/

section CanonicalSpaceAndWitness

/-- Canonical sequence sample space of independent uniform coordinate draws in `Fin d`. -/
abbrev coordSampleSpace (d : ℕ) : Type := ℕ → Fin d

/-- Natural causal filtration `F_t = σ(i_0, ..., i_{t-1})` (`F_0 = ⊥`) on `coordSampleSpace d`. -/
def coordFiltration (d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (coordSampleSpace d)) where
  seq t := ⨆ s, ⨆ (_ : s < t),
    MeasurableSpace.comap (fun ω : coordSampleSpace d ↦ ω s) inferInstance
  mono' _ _ h := iSup₂_le fun s hs ↦ le_iSup₂_of_le s (lt_of_lt_of_le hs h) le_rfl
  le' _ := iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

/-- Canonical product probability measure `⊗_{t ∈ ℕ} Unif(Fin d)` on `coordSampleSpace d`. -/
def coordMeasure (d : ℕ) [NeZero d] : Measure (coordSampleSpace d) :=
  Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformFintype (Fin d)).toMeasure)

/-- Probability-measure instance for `coordMeasure d`. -/
local instance isProbabilityMeasure_coordMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (coordMeasure d) := by
  unfold coordMeasure; infer_instance

/-- Adaptedness of coordinate projection `ω ↦ ω t` to `coordFiltration d (t + 1)`. -/
lemma measurable_eval_coordFiltration (d t : ℕ) :
    Measurable[coordFiltration d (t + 1)] (fun ω : coordSampleSpace d ↦ ω t) := by
  exact (comap_measurable _).mono (le_iSup₂ (f := fun s (_ : s < t + 1) ↦
    MeasurableSpace.comap (fun ω : coordSampleSpace d ↦ ω s) inferInstance)
    t (Nat.lt_succ_self t)) le_rfl

/-- Uniform marginal law of coordinate projection `ω ↦ ω t` under `coordMeasure d`. -/
lemma hasLaw_eval_coordMeasure (d : ℕ) [NeZero d] (t : ℕ) :
    HasLaw (fun ω : coordSampleSpace d ↦ ω t)
      (PMF.uniformFintype (Fin d)).toMeasure (coordMeasure d) := by
  refine ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval _ t⟩

/-- Independence of `coordFiltration d t` and the `t`-th coordinate draw under `coordMeasure d`. -/
lemma indep_coordFiltration_eval (d : ℕ) [NeZero d] (t : ℕ) :
    Indep (coordFiltration d t)
      (MeasurableSpace.comap (fun ω : coordSampleSpace d ↦ ω t) inferInstance)
      (coordMeasure d) := by
  have hi : iIndepFun (fun s (ω : coordSampleSpace d) ↦ ω s) (coordMeasure d) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hdisj : Disjoint {s : ℕ | s < t} ({t} : Set ℕ) :=
    Set.disjoint_singleton_right.2 (by simp)
  have hind := indep_iSup_of_disjoint
    (m := fun s : ℕ ↦ MeasurableSpace.comap (fun ω : coordSampleSpace d ↦ ω s) inferInstance)
    (fun s ↦ (measurable_pi_apply s).comap_le) hi.iIndep hdisj
  have hr : (⨆ s ∈ ({t} : Set ℕ),
      MeasurableSpace.comap (fun ω : coordSampleSpace d ↦ ω s) inferInstance) =
      MeasurableSpace.comap (fun ω : coordSampleSpace d ↦ ω t) inferInstance := by simp
  rwa [hr] at hind

/-- Canonical `1`-Lipschitz, `1`-smooth quadratic loss `x ↦ ‖x‖^2 / 2` on `unitBallDomain 2`. -/
def unitBallQuadLoss : SmoothConvexLoss (unitBallDomain 2).X 1 1 where
  fn := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  grad := fun x ↦ x
  convex := ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have h1 := norm_add_sq_real (a • x) (b • y)
    have h2 := norm_sub_sq_real x y
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      inner_smul_left, inner_smul_right, conj_trivial] at h1
    have hlin : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 =
        a * b * ‖x - y‖ ^ 2 := by rw [h1, h2]; ring
    rw [hab, one_mul] at hlin
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]⟩
  hasFDeriv := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hid : ∀ h : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - (innerSL ℝ x) h =
          (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
      rw [norm_add_sq_real, innerSL_apply_apply]; ring
    simp_rw [hid]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < 2 * c))
        fun h hh ↦ ?_
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  lipschitzOn := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hR1 : (unitBallDomain 2).R = 1 := rfl
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain 2).subset_ball hx)
    have hy1 : ‖y‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain 2).subset_ball hy)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal 1 zero_le_one, one_mul,
      show (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 =
        ((‖x‖ + ‖y‖) / 2) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)).trans
      (by nlinarith [norm_nonneg (x - y)])
  grad_norm_le := fun x hx ↦ by
    have hR1 : (unitBallDomain 2).R = 1 := rfl
    simpa [dist_zero_right, hR1] using
      Metric.mem_closedBall.mp ((unitBallDomain 2).subset_ball hx)
  smoothOn := fun x _ y _ ↦ by simp

/-- Function-value simp lemma for `unitBallQuadLoss`. -/
@[simp] lemma unitBallQuadLoss_fn (x : EuclideanSpace ℝ (Fin 2)) :
    unitBallQuadLoss.fn x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Gradient simp lemma for `unitBallQuadLoss`. -/
@[simp] lemma unitBallQuadLoss_grad (x : EuclideanSpace ℝ (Fin 2)) :
    unitBallQuadLoss.grad x = x := by rfl

/-- Joint non-vacuity witness for `chiang_gradually_evolving_regret` at `d = 2, T = 2` on
`unitBallDomain 2` with `unitBallQuadLoss` (`L = 1`, `β = 1`, `gradVariation = 1`). -/
lemma chiang_nonvacuous :
    let dom := unitBallDomain 2
    let f : ℕ → SmoothConvexLoss dom.X 1 1 := fun _ ↦ unitBallQuadLoss
    let η := min (dom.D / (4 * ((2 : ℕ) : ℝ) ^ 2 * Real.sqrt (gradVariation dom.X f 2 + 1)))
      (1 / (16 * 1 * ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log ((2 : ℕ) : ℝ))))
    let δ := min (Real.sqrt (gradVariation dom.X f 2 + 1) / (1 * ((2 : ℕ) : ℝ)))
      (min (1 / (1 * Real.sqrt ((2 : ℕ) : ℝ))) (dom.r / 2))
    gradVariation dom.X f 2 = 1 ∧
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn)
        (fun t ↦ chiangPlay dom (fun t ↦ (f t).fn) (fun s ω ↦ ω s) 0 η δ t ω) u 2) ''
        dom.X) ∂coordMeasure 2 ≤
      (6 + 3 * (1 : ℝ) / (2 * dom.r * 1)) * dom.D * ((2 : ℕ) : ℝ) ^ 2 *
          Real.sqrt (gradVariation dom.X f 2 + 1) +
        8 * dom.D ^ 2 * 1 * ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (Real.log ((2 : ℕ) : ℝ)) := by
  intro dom f η δ
  have hr1 : dom.r = 1 := rfl
  have hR1 : dom.R = 1 := rfl
  have he0 : EuclideanSpace.single 0 (1 : ℝ) ∈ dom.X :=
    dom.ball_subset (by rw [Metric.mem_closedBall, dist_zero_right, hr1]; simp)
  have hD2 : gradVariation dom.X f 2 = 1 := by
    have h0 : gradVarRound dom.X f 0 = 1 := by
      rw [gradVarRound_zero]
      refine le_antisymm ?_ ?_
      · refine csSup_le (dom.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx1 : ‖x‖ ≤ 1 := by
          simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hx)
        simpa [f] using pow_le_pow_left₀ (norm_nonneg x) hx1 2
      · refine le_csSup (bddAbove_gradVarRound_zero dom.X f)
          ⟨EuclideanSpace.single 0 (1 : ℝ), he0, ?_⟩
        simp [f]
    have h1 : gradVarRound dom.X f 1 = 0 := by
      rw [gradVarRound_succ]
      refine le_antisymm ?_ ?_
      · refine csSup_le (dom.nonempty.image _) ?_
        rintro _ ⟨x, _, rfl⟩; simp [f]
      · exact le_csSup (bddAbove_gradVarRound_succ dom.X f 0) ⟨0, dom.zero_mem, by simp [f]⟩
    rw [gradVariation_succ, gradVariation_succ, gradVariation_zero, zero_add, h0, h1, add_zero]
  refine ⟨hD2, ?_⟩
  exact chiang_gradually_evolving_regret (coordFiltration 2)
    (fun t ↦ measurable_eval_coordFiltration 2 t) (hasLaw_eval_coordMeasure 2)
    (indep_coordFiltration_eval 2) dom f one_pos (le_refl 2) (y0 := 0)
    (dom.zero_mem_shrunkSet (δ / dom.r)) rfl rfl

end CanonicalSpaceAndWitness

end Papers.arxiv_2605_22191

end
