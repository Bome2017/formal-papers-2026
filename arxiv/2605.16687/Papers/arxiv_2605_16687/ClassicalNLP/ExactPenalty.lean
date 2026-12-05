module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.ClassicalNLP.Pseudonormality

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Classical Exact $\ell_1$ Penalization Under Pseudonormality (Lemma 2.2)

Formalizes Lemma 2.2 (`main.tex:624-627`, Bertsekas–Ozdaglar Proposition 4.2) of
`arXiv:2605.16687`: exact $\ell_1$ penalization at a strict local minimizer under classical
pseudonormality.

## Main declarations

- `exists_exactPenalty_of_isClassicalPseudonormal`: exact $\ell_1$ penalization under
  pseudonormality (Lemma 2.2, `main.tex:624-625`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 2.3
(`main.tex:622-628`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### Exact $\ell_1$ Penalization Under Classical Pseudonormality (Lemma 2.2) -/

section ExactPenaltyPseudonormality

/-- **Bertsekas–Ozdaglar Proposition 4.2** (Lemma 2.2, `main.tex:624-627`): if $x^* \in \Omega$ is
a strict local minimizer of the $C^1$ objective $f$ over
$\Omega = \{x \mid g(x) \le 0,\, h(x) = 0\}$ and pseudonormality holds at $x^*$, then there exists
$\tau^* > 0$ such that for all $\tau > \tau^*$, $x^*$ is an unconstrained local minimizer of
$F_\tau(x) = f(x) + \tau(\|g^+(x)\|_1 + \|h(x)\|_1)$. -/
theorem exists_exactPenalty_of_isClassicalPseudonormal {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : Optimization.IsStrictLocalMinOn f (toNonlinearProgram f g h).feasibleSet xStar)
    (hf : ContDiffAt ℝ 1 f xStar)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hpseudo : IsClassicalPseudonormal g h xStar) :
    ∃ tauStar > (0 : ℝ), ∀ tau > tauStar, IsLocalMin (exactPenaltyObj f g h tau) xStar := by
  classical
  rw [Optimization.isStrictLocalMinOn_iff] at hmin
  obtain ⟨hx_feas, hstrict⟩ := hmin
  have hx_feas0 : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet := by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_toNonlinearProgram_iff]
      at hx_feas ⊢
    exact hx_feas
  have hf_ev : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ f x ∧ ContinuousAt f x :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦
      ⟨hy.differentiableAt one_ne_zero, hy.continuousAt⟩
  have hg_ev : ∀ i : Fin m, ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (g i) x ∧ ContinuousAt (g i) x :=
    fun i ↦ ((hg i).eventually (by norm_num)).mono fun _ hy ↦
      ⟨hy.differentiableAt one_ne_zero, hy.continuousAt⟩
  have hh_ev : ∀ j : Fin p, ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (h j) x ∧ ContinuousAt (h j) x :=
    fun j ↦ ((hh j).eventually (by norm_num)).mono fun _ hy ↦
      ⟨hy.differentiableAt one_ne_zero, hy.continuousAt⟩
  have hall_ev : ∀ᶠ x in 𝓝 xStar,
      (x ∈ (toNonlinearProgram f g h).feasibleSet → x ≠ xStar → f xStar < f x) ∧
      (DifferentiableAt ℝ f x ∧ ContinuousAt f x) ∧
      (∀ i, DifferentiableAt ℝ (g i) x ∧ ContinuousAt (g i) x) ∧
      (∀ j, DifferentiableAt ℝ (h j) x ∧ ContinuousAt (h j) x) :=
    hstrict.and (hf_ev.and ((eventually_all.mpr hg_ev).and (eventually_all.mpr hh_ev)))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall_ev
  by_contra hnot
  push Not at hnot
  choose tau htau_gt htau_notMin using fun k : ℕ ↦ hnot ((k : ℝ) + 1) (by positivity)
  have htau_pos : ∀ k : ℕ, 0 < tau k := fun k ↦ by linarith [htau_gt k]
  have hy_step : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      y ∈ Metric.ball xStar (min r₀ (1 / ((k : ℝ) + 1))) ∧
        exactPenaltyObj f g h (tau k) y < f xStar := fun k ↦ by
    have hnot_ev : ¬ ∀ᶠ y in 𝓝 xStar,
        exactPenaltyObj f g h (tau k) xStar ≤ exactPenaltyObj f g h (tau k) y := htau_notMin k
    rw [Metric.nhds_basis_ball.eventually_iff] at hnot_ev
    push Not at hnot_ev
    obtain ⟨y, hy_mem, hy_lt⟩ := hnot_ev (min r₀ (1 / ((k : ℝ) + 1))) (lt_min hr₀ (by positivity))
    exact ⟨y, hy_mem, by rwa [exactPenaltyObj_eq_of_isFeasible (tau k) hx_feas] at hy_lt⟩
  choose y hy_ball hy_lt using hy_step
  let eps : ℕ → ℝ := fun k ↦
    min 1 ((f xStar - exactPenaltyObj f g h (tau k) (y k)) / (2 * ‖y k - xStar‖ ^ 2 + 1))
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦
    lt_min zero_lt_one (div_pos (sub_pos.mpr (hy_lt k)) (by positivity))
  have heps_le_one : ∀ k : ℕ, eps k ≤ 1 := fun _ ↦ min_le_left _ _
  let fk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ f x + eps k * ‖x - xStar‖ ^ 2
  have hfk_min_step : ∀ k : ℕ, ∃ xk ∈ Metric.closedBall xStar r₀,
      IsMinOn (exactPenaltyObj (fk k) g h (tau k)) (Metric.closedBall xStar r₀) xk := fun k ↦ by
    refine (isCompact_closedBall xStar r₀).exists_isMinOn
      ⟨xStar, Metric.mem_closedBall_self hr₀.le⟩ fun x hxB ↦ ?_
    have hx_props := hball hxB
    have hcont_fk : ContinuousAt (fk k) x :=
      hx_props.2.1.2.add (continuousAt_const.mul
        ((continuous_id.sub continuous_const).norm.pow 2).continuousAt)
    have hcont_viol : ContinuousAt (constraintViolation g h) x :=
      continuousAt_constraintViolation (fun i ↦ (hx_props.2.2.1 i).2)
        (fun j ↦ (hx_props.2.2.2 j).2)
    have heq_obj : exactPenaltyObj (fk k) g h (tau k) =
        fun w ↦ fk k w + tau k * constraintViolation g h w :=
      funext fun w ↦ exactPenaltyObj_def (fk k) g h (tau k) w
    rw [heq_obj]
    exact (hcont_fk.add (continuousAt_const.mul hcont_viol)).continuousWithinAt
  choose xk hxk_ball hxk_min using hfk_min_step
  have hxk_lt : ∀ k : ℕ, exactPenaltyObj (fk k) g h (tau k) (xk k) < f xStar := fun k ↦ by
    have hyk_closed : y k ∈ Metric.closedBall xStar r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) (hy_ball k))
    have hle := hxk_min k hyk_closed
    have hstrict_y : exactPenaltyObj (fk k) g h (tau k) (y k) < f xStar := by
      have hdef : exactPenaltyObj (fk k) g h (tau k) (y k) =
          exactPenaltyObj f g h (tau k) (y k) + eps k * ‖y k - xStar‖ ^ 2 := by
        simp only [exactPenaltyObj_def, fk]; ring
      rw [hdef]
      have hmul_le : eps k * ‖y k - xStar‖ ^ 2 ≤
          ((f xStar - exactPenaltyObj f g h (tau k) (y k)) / (2 * ‖y k - xStar‖ ^ 2 + 1)) *
            ‖y k - xStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have hdiv_lt :
          ((f xStar - exactPenaltyObj f g h (tau k) (y k)) / (2 * ‖y k - xStar‖ ^ 2 + 1)) *
            ‖y k - xStar‖ ^ 2 < f xStar - exactPenaltyObj f g h (tau k) (y k) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [hy_lt k, sq_nonneg ‖y k - xStar‖]
      linarith
    exact lt_of_le_of_lt hle hstrict_y
  have hxk_ne : ∀ k : ℕ, xk k ≠ xStar := fun k heq ↦ by
    have hlt := hxk_lt k
    rw [heq, exactPenaltyObj_def] at hlt
    dsimp only [fk] at hlt
    simp [constraintViolation_eq_zero_iff_isFeasible.mpr hx_feas] at hlt
  have hxk_not_feas : ∀ k : ℕ, xk k ∉ (toNonlinearProgram f g h).feasibleSet := fun k hfeas ↦ by
    have hlt := hxk_lt k
    rw [exactPenaltyObj_def, constraintViolation_eq_zero_iff_isFeasible.mpr hfeas, mul_zero,
      add_zero] at hlt
    have hfx_gt : f xStar < f (xk k) := (hball (hxk_ball k)).1 hfeas (hxk_ne k)
    have hnonneg : 0 ≤ eps k * ‖xk k - xStar‖ ^ 2 := mul_nonneg (heps_pos k).le (sq_nonneg _)
    dsimp only [fk] at hlt
    linarith
  have hxk_viol_pos : ∀ k : ℕ, 0 < constraintViolation g h (xk k) := fun k ↦
    lt_of_le_of_ne (constraintViolation_nonneg g h (xk k))
      (Ne.symm (mt constraintViolation_eq_zero_iff_isFeasible.mp (hxk_not_feas k)))
  have hcontOn_f : ContinuousOn f (Metric.closedBall xStar r₀) :=
    fun _ hxB ↦ (hball hxB).2.1.2.continuousWithinAt
  obtain ⟨xMinB, -, hxMinB⟩ :=
    (isCompact_closedBall xStar r₀).exists_isMinOn ⟨xStar, Metric.mem_closedBall_self hr₀.le⟩
      hcontOn_f
  have hviol_tendsto : Tendsto (fun k : ℕ ↦ constraintViolation g h (xk k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := max 0 (f xStar - f xMinB))).div_atTop
        (tendsto_atTop_mono (fun k ↦ (htau_gt k).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (fun k ↦ constraintViolation_nonneg g h (xk k)) (fun k ↦ ?_)
    have hlt := hxk_lt k
    rw [exactPenaltyObj_def] at hlt
    dsimp only [fk] at hlt
    have hlow : f xMinB ≤ f (xk k) := hxMinB (hxk_ball k)
    have hnonneg : 0 ≤ eps k * ‖xk k - xStar‖ ^ 2 := mul_nonneg (heps_pos k).le (sq_nonneg _)
    rw [le_div_iff₀ (htau_pos k)]
    nlinarith [le_max_right 0 (f xStar - f xMinB)]
  obtain ⟨xBar, hxBar_ball, φ, hφ_mono, hxφ_lim⟩ :=
    (isCompact_closedBall xStar r₀).tendsto_subseq hxk_ball
  have hxBar_eq : xBar = xStar := by
    have hviol_xBar : constraintViolation g h xBar = 0 := by
      have hp := hball hxBar_ball
      have hcont_v := continuousAt_constraintViolation (fun i ↦ (hp.2.2.1 i).2)
        (fun j ↦ (hp.2.2.2 j).2)
      exact tendsto_nhds_unique (hcont_v.tendsto.comp hxφ_lim)
        (hviol_tendsto.comp hφ_mono.tendsto_atTop)
    have hxBar_feas : xBar ∈ (toNonlinearProgram f g h).feasibleSet :=
      constraintViolation_eq_zero_iff_isFeasible.mp hviol_xBar
    have hfxBar_le : f xBar ≤ f xStar := by
      refine le_of_tendsto ((hball hxBar_ball).2.1.2.tendsto.comp hxφ_lim) ?_
      refine Eventually.of_forall fun k ↦ ?_
      dsimp only [Function.comp_apply]
      have hlt := hxk_lt (φ k)
      rw [exactPenaltyObj_def] at hlt
      dsimp only [fk] at hlt
      have h1 : 0 ≤ tau (φ k) * constraintViolation g h (xk (φ k)) :=
        mul_nonneg (htau_pos _).le (constraintViolation_nonneg _ _ _)
      have h2 : 0 ≤ eps (φ k) * ‖xk (φ k) - xStar‖ ^ 2 :=
        mul_nonneg (heps_pos _).le (sq_nonneg _)
      linarith
    by_contra hne
    exact absurd hfxBar_le (not_le.mpr ((hball hxBar_ball).1 hxBar_feas hne))
  rw [hxBar_eq] at hxφ_lim
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hxφ_lim r₀ hr₀
  let ψ : ℕ → ℕ := fun k ↦ φ (k + K₀)
  have hψ_mono : StrictMono ψ := fun _ _ hab ↦ hφ_mono (by omega)
  have hxψ_lim : Tendsto (fun k ↦ xk (ψ k)) atTop (𝓝 xStar) :=
    hxφ_lim.comp (tendsto_add_atTop_nat K₀)
  have hxψ_ball_open : ∀ k : ℕ, xk (ψ k) ∈ Metric.ball xStar r₀ := fun k ↦ by
    rw [Metric.mem_ball]; exact hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hsubgrad_step : ∀ k : ℕ, ∃ (alpha : Fin m → ℝ) (beta : Fin p → ℝ),
      (∀ i, 0 ≤ alpha i ∧ alpha i ≤ 1 ∧
        (0 < g i (xk (ψ k)) → alpha i = 1) ∧ (g i (xk (ψ k)) < 0 → alpha i = 0)) ∧
      (∀ j, -1 ≤ beta j ∧ beta j ≤ 1 ∧
        (0 < h j (xk (ψ k)) → beta j = 1) ∧ (h j (xk (ψ k)) < 0 → beta j = -1)) ∧
      0 = ∇ (fk (ψ k)) (xk (ψ k)) + tau (ψ k) •
        (∑ i : Fin m, alpha i • ∇ (g i) (xk (ψ k)) +
          ∑ j : Fin p, beta j • ∇ (h j) (xk (ψ k))) :=
    fun k ↦ by
      have hx_props := hball (hxk_ball (ψ k))
      have hdiff_fk : DifferentiableAt ℝ (fk (ψ k)) (xk (ψ k)) :=
        hx_props.2.1.1.add ((differentiableAt_norm_sq_sub xStar (xk (ψ k))).const_mul (eps (ψ k)))
      have hloc : IsLocalMin (exactPenaltyObj (fk (ψ k)) g h (tau (ψ k))) (xk (ψ k)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hxψ_ball_open k)) fun _ hz ↦
          hxk_min (ψ k) (Metric.ball_subset_closedBall hz)
      have hs := exists_isPenaltySubgrad_zero_of_isLocalMin (htau_pos (ψ k)) hdiff_fk
        (fun i ↦ (hx_props.2.2.1 i).1) (fun j ↦ (hx_props.2.2.2 j).1) hloc
      rwa [isPenaltySubgrad_def] at hs
  choose alpha beta halpha_prop hbeta_prop hstat_k using hsubgrad_step
  have hgrad_f_cont : ContinuousAt (∇ f) xStar :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto _).comp
      (by simpa using hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) :
        ContDiffAt ℝ 0 (fderiv ℝ f) xStar).continuousAt
  have hgrad_fk_eq : ∀ k : ℕ,
      ∇ (fk (ψ k)) (xk (ψ k)) = ∇ f (xk (ψ k)) + (2 * eps (ψ k)) • (xk (ψ k) - xStar) :=
    fun k ↦ by
      have hx_props := hball (hxk_ball (ψ k))
      have hnsq := differentiableAt_norm_sq_sub xStar (xk (ψ k))
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun y ↦ f y + eps (ψ k) * ‖y - xStar‖ ^ 2) (xk (ψ k))) = _
      rw [fderiv_fun_add hx_props.2.1.1 (hnsq.const_mul (eps (ψ k))),
        fderiv_const_mul hnsq (eps (ψ k)), map_add, map_smul]
      change ∇ f (xk (ψ k)) + eps (ψ k) • ∇ (fun y ↦ ‖y - xStar‖ ^ 2) (xk (ψ k)) = _
      rw [gradient_norm_sq_sub, smul_smul, mul_comm]
  have hscale_lim :
      Tendsto (fun k ↦ (tau (ψ k))⁻¹ • ∇ (fk (ψ k)) (xk (ψ k))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ (tau (ψ k))⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop
        (tendsto_atTop_mono (fun k ↦ (htau_gt (ψ k)).le)
          ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add
            tendsto_const_nhds))
    have hgrad_lim : Tendsto (fun k ↦ ∇ (fk (ψ k)) (xk (ψ k))) atTop (𝓝 (∇ f xStar + 0)) := by
      refine Tendsto.congr' (Eventually.of_forall fun k ↦ (hgrad_fk_eq k).symm) ?_
      refine (hgrad_f_cont.tendsto.comp hxψ_lim).add ?_
      have hdiff_zero : Tendsto (fun k ↦ xk (ψ k) - xStar) atTop (𝓝 0) := by
        simpa using hxψ_lim.sub (tendsto_const_nhds (x := xStar))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero).const_mul 2)
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (heps_pos (ψ k)).le)]
      have he1 := heps_le_one (ψ k); nlinarith [norm_nonneg (xk (ψ k) - xStar)]
    have hprod := hinv.smul hgrad_lim
    rwa [zero_smul] at hprod
  exact false_of_penaltySubgrad_seq hx_feas0 hg hh hpseudo hxψ_lim (fun k ↦ hxk_viol_pos (ψ k))
    (fun k ↦ htau_pos (ψ k)) hscale_lim halpha_prop hbeta_prop hstat_k

end ExactPenaltyPseudonormality

end Papers.arxiv_2605_16687
