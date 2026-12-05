module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.AnnulusDecayHighDim
public import Papers.arxiv_2601_12944.C2CutoffError

/-!
# General $\mathbb{R}^d$ Bochner Identities and Functional Inequality

Proves that for any $C^2$ positive function $u : E \to (0, \infty)$ on $(E, \mathrm{volume})$
satisfying the three $L^1$ integrability conditions for the energy terms (`hint1`, `hint3`,
`hint4`):
- the auxiliary weighted Bochner identities hold without extra $C^3$ regularity or auxiliary IBP
  hypotheses (`general_integral_laplacian_mul_norm_grad_sq_div`);
- the fourth-order gradient-to-Laplacian inequality holds unconditionally under the same minimal
  assumptions (`general_integral_norm_grad_pow_four_div_sq_le`).

## Main declarations

- `general_integral_laplacian_mul_norm_grad_sq_div`.
- `general_integral_norm_grad_pow_four_div_sq_le`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary $C^2(\mathbb{R}^d)$ Bochner identities and functional inequality complementing the
    sharp heat-flow bounds in `HeatFlowSharpBounds`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section GeneralBochnerTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Auxiliary $\mathbb{R}^d$ weighted Bochner identities**: for any $C^2$ positive function
$u : E \to (0, \infty)$ on $(E, \mathrm{volume})$ whose energy densities $(\Delta u)^2$,
$\|\nabla u\|^4 / u^2$, and $u \|\nabla^2 \sqrt{u}\|^2$ are integrable, the two $\sqrt{u}$-Bochner
identities hold unconditionally. -/
theorem general_integral_laplacian_mul_norm_grad_sq_div {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    3 * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x : E, u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) -
        8 * (∫ x : E, u x * (Δ (fun y : E ↦ √(u y)) x) ^ 2) ∧
    (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (1 / 2 : ℝ) * (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x : E, u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) -
        2 * (∫ x : E, (Δ u x) ^ 2) := by
  set v : E → ℝ := fun y ↦ √(u y)
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hint2 : Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume := by
    have hcs := (integrable_mul_of_sq_integrable (μ := volume)
      (f := fun x : E ↦ |Δ u x|) (g := fun x : E ↦ ‖∇ u x‖ ^ 2 / u x)
      (fun _ ↦ abs_nonneg _) (fun x ↦ div_nonneg (sq_nonneg _) (hu_pos x).le)
      hu.continuous_laplacian.abs.aestronglyMeasurable
      ((hgrad_cd.continuous.norm.pow 2).div hu.continuous
        fun x ↦ (hu_pos x).ne').aestronglyMeasurable
      (hint1.congr (Eventually.of_forall fun _ ↦ (sq_abs _).symm))
      (hint3.congr (Eventually.of_forall fun _ ↦ (by dsimp only; rw [div_pow, ← pow_mul])))).1
    refine hcs.mono' (hu.continuous_laplacian.mul
      ((hgrad_cd.continuous.norm.pow 2).div hu.continuous
        fun x ↦ (hu_pos x).ne')).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (hu_pos x).le)]
  have hint_8lap : Integrable (fun x : E ↦ 8 * (u x * (Δ v x) ^ 2)) volume := by
    have hpt : (fun x : E ↦ 8 * (u x * (Δ v x) ^ 2)) =
        fun x : E ↦ (2 * (Δ u x) ^ 2 - 2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x))) +
          (1 / 2 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
      ext x
      have h := eight_mul_u_mul_laplacian_sqrt_sq_eq hu hu_pos x
      dsimp only [v]
      linarith
    rw [hpt]
    exact ((hint1.const_mul 2).sub (hint2.const_mul 2)).add (hint3.const_mul (1 / 2 : ℝ))
  let LHS : E → ℝ := fun x ↦
    3 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) - ‖∇ u x‖ ^ 4 / (u x) ^ 2 -
      8 * (u x * hessianFrobNormSq v x) + 8 * (u x * (Δ v x) ^ 2)
  have hLHS_int : Integrable LHS volume :=
    (((hint2.const_mul 3).sub hint3).sub (hint4.const_mul 8)).add hint_8lap
  have htend_chi : Tendsto (fun R : ℝ ↦ ∫ x : E, radialCutoff R x * LHS x) atTop
      (𝓝 (∫ x : E, LHS x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |LHS x|)
      (Eventually.of_forall fun R ↦
        (contDiff_radialCutoff (E := E) R (n := 1)).continuous.aestronglyMeasurable.mul
          hLHS_int.aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_)
      hLHS_int.abs
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max ‖x‖ 0)] with R hR
      have hR_pos : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
      have hx_le : ‖x‖ ≤ R := (le_max_left ‖x‖ 0).trans hR.le
      rw [radialCutoff_eq_one_of_norm_le hR_pos hx_le, one_mul]
  have hLHS_zero : ∫ x : E, LHS x = 0 := by
    rw [← abs_eq_zero]
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htend_chi (ε / 2) (half_pos hε)
    obtain ⟨C_χ, hCχ, hcut⟩ := cutoff_bochner_error_bound_contDiff_two (E := E)
    set G : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
      ‖∇ u x‖ ^ 2 / u x
    have hex_R : ∃ R ≥ max R₀ 1, |∫ x : E, radialCutoff R x * LHS x| < ε / 2 := by
      have hd_cases : finrank ℝ E = 0 ∨ finrank ℝ E = 1 ∨ finrank ℝ E = 2 ∨ 3 ≤ finrank ℝ E := by
        omega
      rcases hd_cases with hd0 | hd1 | hd2 | hd3
      · refine ⟨max R₀ 1, le_rfl, ?_⟩
        have hR_pos : 0 < max R₀ 1 := by positivity
        have hcb := hcut hu hu_pos hR_pos
        have hvan := cutoff_bochner_error_vanish_finrank_zero hd0
          (fun x ↦ G x * ‖∇ u x‖) hR_pos
        change |∫ x : E, radialCutoff (max R₀ 1) x * LHS x| ≤ _ at hcb
        rw [hvan, mul_zero] at hcb
        linarith
      · have ht1 := cutoff_bochner_error_tendsto_zero_finrank_one hd1 hu hu_pos hint1 hint3 hint4
        obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp ht1 ((ε / 2) / C_χ)
          (div_pos (half_pos hε) hCχ)
        set R := max (max R₀ 1) R₁
        refine ⟨R, le_max_left _ _, ?_⟩
        have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        have hcb := hcut hu hu_pos hR_pos
        change |∫ x : E, radialCutoff R x * LHS x| ≤ _ at hcb
        have hann_lt := hR₁ R (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
          (setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_ball) fun x _ ↦
            mul_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
              (div_nonneg (sq_nonneg _) (hu_pos x).le)) (norm_nonneg _)))] at hann_lt
        have hmul_lt : (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
            G x * ‖∇ u x‖ < ε / 2 := by
          calc (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, G x * ‖∇ u x‖
              = C_χ * ((1 / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
                  G x * ‖∇ u x‖) := by ring
            _ < C_χ * ((ε / 2) / C_χ) := mul_lt_mul_of_pos_left hann_lt hCχ
            _ = ε / 2 := by field_simp [hCχ.ne']
        exact lt_of_le_of_lt hcb hmul_lt
      · obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max R₀ 1)
        obtain ⟨k, hk0, hk_lt⟩ := cutoff_bochner_error_exists_lt_finrank_two hd2 hu hu_pos
          hint1 hint3 hint4 (div_pos (half_pos hε) hCχ) K₀
        set R : ℝ := (2 : ℝ) ^ k
        have hR_ge : max R₀ 1 ≤ R := by
          have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast (Nat.lt_pow_self (a := 2) one_lt_two (n := k)).le
          have hk0_r : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          linarith
        have hR_pos : 0 < R := by positivity
        refine ⟨R, hR_ge, ?_⟩
        have hcb := hcut hu hu_pos hR_pos
        change |∫ x : E, radialCutoff R x * LHS x| ≤ _ at hcb
        have hmul_lt : (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
            G x * ‖∇ u x‖ < ε / 2 := by
          calc (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, G x * ‖∇ u x‖
              = C_χ * ((1 / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
                  G x * ‖∇ u x‖) := by ring
            _ < C_χ * ((ε / 2) / C_χ) := mul_lt_mul_of_pos_left hk_lt hCχ
            _ = ε / 2 := by field_simp [hCχ.ne']
        exact lt_of_le_of_lt hcb hmul_lt
      · obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max R₀ 1)
        have ht3 := cutoff_bochner_error_tendsto_zero_finrank_ge_three hd3 hu hu_pos
          hint1 hint3 hint4
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ht3 ((ε / 2) / C_χ)
          (div_pos (half_pos hε) hCχ)
        set k := max K₀ K₁
        set R : ℝ := (2 : ℝ) ^ k
        have hR_ge : max R₀ 1 ≤ R := by
          have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast (Nat.lt_pow_self (a := 2) one_lt_two (n := k)).le
          have h0 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left K₀ K₁
          linarith
        have hR_pos : 0 < R := by positivity
        refine ⟨R, hR_ge, ?_⟩
        have hcb := hcut hu hu_pos hR_pos
        change |∫ x : E, radialCutoff R x * LHS x| ≤ _ at hcb
        have hk_lt := hK₁ k (le_max_right K₀ K₁)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
          (setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_ball) fun x _ ↦
            mul_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
              (div_nonneg (sq_nonneg _) (hu_pos x).le)) (norm_nonneg _)))] at hk_lt
        have hmul_lt : (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
            G x * ‖∇ u x‖ < ε / 2 := by
          calc (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, G x * ‖∇ u x‖
              = C_χ * ((1 / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
                  G x * ‖∇ u x‖) := by ring
            _ < C_χ * ((ε / 2) / C_χ) := mul_lt_mul_of_pos_left hk_lt hCχ
            _ = ε / 2 := by field_simp [hCχ.ne']
        exact lt_of_le_of_lt hcb hmul_lt
    obtain ⟨R, hR, hR_lt⟩ := hex_R
    have hclose := hR₀ R (le_trans (le_max_left _ _) hR)
    rw [Real.dist_eq] at hclose
    have htri := abs_sub_abs_le_abs_sub (∫ x : E, LHS x) (∫ x : E, radialCutoff R x * LHS x)
    rw [abs_sub_comm] at htri
    linarith
  have hLHS_split : ∫ x : E, LHS x =
      3 * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) -
      (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) -
      8 * (∫ x : E, u x * hessianFrobNormSq v x) +
      8 * (∫ x : E, u x * (Δ v x) ^ 2) := by
    dsimp only [LHS]
    have hint_sub1 : Integrable
        (fun x : E ↦ 3 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) - ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume :=
      (hint2.const_mul 3).sub hint3
    have hint_sub2 : Integrable (fun x : E ↦
        3 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) - ‖∇ u x‖ ^ 4 / (u x) ^ 2 -
          8 * (u x * hessianFrobNormSq v x)) volume :=
      hint_sub1.sub (hint4.const_mul 8)
    rw [integral_add hint_sub2 hint_8lap, integral_sub hint_sub1 (hint4.const_mul 8),
      integral_sub (hint2.const_mul 3) hint3, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have heq36 : 3 * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x : E, u x * hessianFrobNormSq v x) -
        8 * (∫ x : E, u x * (Δ v x) ^ 2) := by
    linarith [hLHS_zero, hLHS_split]
  have h8lap_sq : 8 * (∫ x : E, u x * (Δ v x) ^ 2) =
      2 * (∫ x : E, (Δ u x) ^ 2) - 2 * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) +
        (1 / 2 : ℝ) * (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
    rw [← integral_const_mul]
    have hpt : (fun x : E ↦ 8 * (u x * (Δ v x) ^ 2)) =
        fun x : E ↦ (2 * (Δ u x) ^ 2 - 2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x))) +
          (1 / 2 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
      ext x
      have h := eight_mul_u_mul_laplacian_sqrt_sq_eq hu hu_pos x
      dsimp only [v]
      linarith
    have hint_2diff : Integrable
        (fun x : E ↦ 2 * (Δ u x) ^ 2 - 2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x))) volume :=
      (hint1.const_mul 2).sub (hint2.const_mul 2)
    rw [hpt, integral_add hint_2diff (hint3.const_mul (1 / 2 : ℝ)),
      integral_sub (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
      integral_const_mul, integral_const_mul]
  have heq37 : (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (1 / 2 : ℝ) * (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x : E, u x * hessianFrobNormSq v x) -
        2 * (∫ x : E, (Δ u x) ^ 2) := by
    linarith
  exact ⟨heq36, heq37⟩

/-- **Auxiliary $\mathbb{R}^d$ fourth-order functional inequality**:
for any $C^2$ positive function $u : E \to (0, \infty)$ on $(E, \mathrm{volume})$ satisfying
`hint1`, `hint3`, and `hint4`,
$$\int_E \frac{\|\nabla u(x)\|^4}{u(x)^2}\,dx \le
  (2\sqrt{5} + 6)\int_E (\Delta u(x))^2\,dx.$$ -/
theorem general_integral_norm_grad_pow_four_div_sq_le {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) ≤
      (2 * √5 + 6) * (∫ x : E, (Δ u x) ^ 2) := by
  have heq37 := (general_integral_laplacian_mul_norm_grad_sq_div hu hu_pos hint1 hint3 hint4).2
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hint2 : Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume := by
    have hcs := (integrable_mul_of_sq_integrable (μ := volume)
      (f := fun x : E ↦ |Δ u x|) (g := fun x : E ↦ ‖∇ u x‖ ^ 2 / u x)
      (fun _ ↦ abs_nonneg _) (fun x ↦ div_nonneg (sq_nonneg _) (hu_pos x).le)
      hu.continuous_laplacian.abs.aestronglyMeasurable
      ((hgrad_cd.continuous.norm.pow 2).div hu.continuous
        fun x ↦ (hu_pos x).ne').aestronglyMeasurable
      (hint1.congr (Eventually.of_forall fun _ ↦ (sq_abs _).symm))
      (hint3.congr (Eventually.of_forall fun _ ↦ (by dsimp only; rw [div_pow, ← pow_mul])))).1
    refine hcs.mono' (hu.continuous_laplacian.mul
      ((hgrad_cd.continuous.norm.pow 2).div hu.continuous
        fun x ↦ (hu_pos x).ne')).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (hu_pos x).le)]
  set ε := (1 + √5) / 2
  have h5_pos : (0 : ℝ) < 5 := by norm_num
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hcs : (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) ≤
      ε * (∫ x : E, (Δ u x) ^ 2) + (1 / (4 * ε)) * (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
    have hadd := integral_add (hint1.const_mul ε) (hint3.const_mul (1 / (4 * ε)))
    rw [← integral_const_mul, ← integral_const_mul, ← hadd]
    refine integral_mono hint2 ((hint1.const_mul ε).add (hint3.const_mul _)) fun x ↦ ?_
    have hsq : 0 ≤ (2 * ε * Δ u x - ‖∇ u x‖ ^ 2 / u x) ^ 2 := sq_nonneg _
    have hpow4 : (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      rw [div_pow, ← pow_mul]
    rw [← hpow4]
    have hid : 4 * ε * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) ≤
        4 * ε * (ε * (Δ u x) ^ 2 + (1 / (4 * ε)) * (‖∇ u x‖ ^ 2 / u x) ^ 2) := by
      have hexp : 4 * ε * (ε * (Δ u x) ^ 2 + (1 / (4 * ε)) * (‖∇ u x‖ ^ 2 / u x) ^ 2) -
          4 * ε * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
          (2 * ε * Δ u x - ‖∇ u x‖ ^ 2 / u x) ^ 2 := by
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_left hid (by positivity)
  have hhess_nn : 0 ≤ ∫ x : E, u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x :=
    integral_nonneg fun x ↦ mul_nonneg (hu_pos x).le (hessianFrobNormSq_nonneg _ x)
  have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt h5_pos.le
  have hcoeff_pos : 0 < 1 / 2 - 1 / (4 * ε) := by
    dsimp only [ε]
    have h2 : 1 < √5 := by nlinarith [Real.sqrt_pos.mpr h5_pos]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hratio : (2 + ε) / (1 / 2 - 1 / (4 * ε)) = 2 * √5 + 6 := by
    dsimp only [ε]
    have h5_gt : 1 < √5 := by nlinarith [Real.sqrt_pos.mpr h5_pos]
    have hd3 : (1 + √5) * 4 - 2 ^ 2 ≠ 0 := by linarith
    field_simp
    nlinarith [h5_sq]
  rw [← hratio, div_mul_eq_mul_div, le_div_iff₀ hcoeff_pos]
  linarith

end GeneralBochnerTheorems

end Papers.arxiv_2601_12944
