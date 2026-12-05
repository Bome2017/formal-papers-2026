module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Alexey Piunovskiy,
   Yi Zhang, "Threshold Structure of Optimal Policies in Restart POMDPs", arXiv:2608.10936,
   https://arxiv.org/abs/2608.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10936.UniformBound

/-!
# Long-Run Average Optimality of Threshold Policies

This module proves Theorem 5 (`thm:average_opt`) of `arXiv:2608.10936`:

1. **Abelian inequality** (`abelian_discounted_le_average`): for any bounded measurable one-step
   cost and any policy $\pi$, $\limsup_{\gamma \uparrow 1} (1 - \gamma) V_\gamma^\pi(s_0) \le
   J^\pi(s_0)$.
2. **Vanishing-discount relative value limit** (`Schal1993`, Theorem 3.8): under Assumptions 1
   (`OneStepCostDeterioration`), 2 (`HasGeometricErgodicCost`), and 3
   (`TransientGainDominates`), extracting a convergent subsequence $\gamma_l \uparrow 1$ with
   $(1 - \gamma_l) V_{0,\gamma_l} \to g^\star$ and constructing $h : \mathbf{S} \to \mathbb{R}$
   by backward induction below $\bar{K} := K + 1$ yields a bounded measurable solution
   $(g^\star, h)$ to the average-cost optimality equation with $\int h(z, 0)\,\nu(dz) = 0$ and
   $k \mapsto h(x, k)$ nondecreasing.
3. **Threshold average optimality** (`exists_averageOptimal_thresholdPolicy`, `thm:average_opt`):
   under Assumptions 1, 2, and 3, there exist $\bar{K} \ge 1$, $k^\star : \mathbf{X} \to
   \{0, \dots, \bar{K}-1\}$, and a deterministic stationary threshold policy $\varphi$ with
   $\varphi(x, k) = r$ for $k \ge k^\star(x)$ and $\varphi(x, k) = n$ for $k < k^\star(x)$
   that is long-run average optimal on all of $\mathbf{S}$.

## Main declarations

* `Papers.arxiv_2608_10936.abelian_discounted_le_average`: Abelian inequality linking
  $\gamma$-discounted and long-run average costs.
* `Papers.arxiv_2608_10936.limitRelValue`: vanishing-discount relative value function
  $h : \mathbf{S} \to \mathbb{R}$.
* `Papers.arxiv_2608_10936.exists_averageOptimal_thresholdPolicy`: Theorem 5 (`thm:average_opt`).

## Source correspondence

* `main.tex` (Section 5.2):
  * : `exists_averageOptimal_thresholdPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_10936

section AbelianInequality

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private lemma bernoulli_linear_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    (N : ℝ) * δ ≤ (1 + δ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpow1 : (1 : ℝ) ≤ (1 + δ) ^ N := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ']
    nlinarith

private lemma summable_geometric_mul_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun N : ℕ ↦ r ^ N * ((N + 1 : ℕ) : ℝ)) := by
  have hhalf : r < (r + 1) / 2 := by linarith
  have hq0 : 0 ≤ (r + 1) / 2 := by linarith
  have hq1 : (r + 1) / 2 < 1 := by linarith
  have hq_pos : 0 < (r + 1) / 2 := by linarith
  have hex : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      r ^ N * ((N + 1 : ℕ) : ℝ) ≤ ((r + 1) / 2) ^ N := by
    by_cases hr_zero : r = 0
    · refine ⟨1, fun N hN ↦ ?_⟩
      subst hr_zero
      rw [zero_pow (by omega), zero_mul]
      positivity
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      let a : ℝ := r / ((r + 1) / 2)
      have ha_pos : 0 < a := div_pos hr_pos hq_pos
      have ha_lt1 : a < 1 := (div_lt_one hq_pos).mpr hhalf
      let δ : ℝ := a⁻¹ - 1
      have hδ_pos : 0 < δ := sub_pos.mpr (one_lt_inv₀ ha_pos |>.mpr ha_lt1)
      have h1d : 1 + δ = a⁻¹ := by dsimp only [δ]; ring
      have hquad : ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have hlin : (k : ℝ) * δ ≤ (1 + δ) ^ k :=
            bernoulli_linear_le_pow (by linarith) k
          have hmul : δ * ((k : ℝ) * δ) ≤ δ * (1 + δ) ^ k :=
            mul_le_mul_of_nonneg_left hlin hδ_pos.le
          have hstep : (1 + δ) ^ (k + 1) = (1 + δ) ^ k + δ * (1 + δ) ^ k := by
            rw [pow_succ]; ring
          push_cast
          linarith
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / δ ^ 2 + 3)
      refine ⟨N₁, fun N hN ↦ ?_⟩
      have hN_gt : 4 / δ ^ 2 + 3 < (N : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hN)
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [show (0 : ℝ) < 4 / δ ^ 2 by positivity]
      have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have hNm1_δ2 : 4 < ((N : ℝ) - 1) * δ ^ 2 := by
        have hmul := (div_lt_iff₀ hδ2_pos).mp (by linarith : 4 / δ ^ 2 < (N : ℝ) - 1)
        linarith
      have hquadN := hquad N
      rw [h1d, inv_pow] at hquadN
      have haN_pos : 0 < a ^ N := pow_pos ha_pos N
      have hinv_ge : ((N + 1 : ℕ) : ℝ) ≤ (a ^ N)⁻¹ := by
        push_cast
        have h1 : 2 * (N : ℝ) ≤ (N : ℝ) * (((N : ℝ) - 1) / 2 * δ ^ 2) := by
          nlinarith
        have h2 : (N : ℝ) * (((N : ℝ) - 1) / 2 * δ ^ 2) =
            (N : ℝ) * ((N : ℝ) - 1) / 2 * δ ^ 2 := by ring
        linarith
      have haN_mul : a ^ N * ((N + 1 : ℕ) : ℝ) ≤ 1 := by
        calc
          a ^ N * ((N + 1 : ℕ) : ℝ) ≤ a ^ N * (a ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_ge haN_pos.le
          _ = 1 := mul_inv_cancel₀ haN_pos.ne'
      have hqN_pos : 0 < ((r + 1) / 2) ^ N := pow_pos hq_pos N
      have hmul := mul_le_mul_of_nonneg_right haN_mul hqN_pos.le
      dsimp only [a] at hmul
      rw [one_mul, div_pow, div_mul_eq_mul_div,
        div_mul_cancel₀ _ (pow_ne_zero N hq_pos.ne')] at hmul
      exact hmul
  obtain ⟨N₁, hN₁⟩ := hex
  let g : ℕ → ℝ := fun N ↦
    ((r + 1) / 2) ^ N + if N < N₁ then r ^ N * ((N + 1 : ℕ) : ℝ) else 0
  have hg_sum : Summable g := by
    refine (summable_geometric_of_lt_one hq0 hq1).add ?_
    exact summable_of_ne_finset_zero (s := Finset.range N₁) fun N hN ↦ by
      rw [Finset.mem_range] at hN; simp [hN]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) hg_sum
  dsimp only [g]
  by_cases hlt : N < N₁
  · simp only [hlt, ↓reduceIte]
    linarith [pow_nonneg hq0 N]
  · simp only [hlt, ↓reduceIte, add_zero]
    exact hN₁ N (Nat.not_lt.mp hlt)

private lemma tsum_geometric_mul_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r) ^ 2 * ∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ) = 1 := by
  have hs1 : Summable (fun N : ℕ ↦ r ^ N * ((N + 1 : ℕ) : ℝ)) :=
    summable_geometric_mul_succ hr0 hr1
  have hs0 : Summable (fun N : ℕ ↦ r ^ N) := summable_geometric_of_lt_one hr0 hr1
  have hshift : (∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ)) =
      1 + r * (∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ)) + r * ∑' N : ℕ, r ^ N := by
    calc
      (∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ))
        = r ^ 0 * ((0 + 1 : ℕ) : ℝ) + ∑' N : ℕ, r ^ (N + 1) * ((N + 1 + 1 : ℕ) : ℝ) :=
          hs1.tsum_eq_zero_add
      _ = 1 + ∑' N : ℕ, (r * (r ^ N * ((N + 1 : ℕ) : ℝ)) + r * r ^ N) := by
          simp only [pow_zero, one_mul, zero_add, Nat.cast_one]
          congr 1
          refine tsum_congr fun N ↦ ?_
          push_cast
          rw [pow_succ']
          ring
      _ = 1 + r * (∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ)) + r * ∑' N : ℕ, r ^ N := by
          rw [(hs1.mul_left r).tsum_add (hs0.mul_left r), tsum_mul_left, tsum_mul_left]
          ring
  rw [tsum_geometric_of_lt_one hr0 hr1] at hshift
  have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  calc
    (1 - r) ^ 2 * ∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ)
      = (1 - r) * ((1 - r) * ∑' N : ℕ, r ^ N * ((N + 1 : ℕ) : ℝ)) := by ring
    _ = (1 - r) * (1 + r * (1 - r)⁻¹) := by
        congr 1
        linarith
    _ = (1 - r) + r * ((1 - r) * (1 - r)⁻¹) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ h1mr]; ring

/-- Abelian inequality: for any bounded measurable one-step cost $c(s, a) \le \bar{c}$ and any
policy $\pi$, $\limsup_{\gamma \uparrow 1} (1 - \gamma) V_\gamma^\pi(s_0) \le J^\pi(s_0)$. -/
theorem abelian_discounted_le_average
    (Q : Kernel (S × A) S) [IsMarkovKernel Q]
    {c : S → A → ℝ≥0∞} (hc : Measurable (Function.uncurry c))
    {cbar : ℝ} (hcbar0 : 0 ≤ cbar) (hcb : ∀ s a, c s a ≤ ENNReal.ofReal cbar)
    (π : Policy S A) (s₀ : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₁ : ℝ≥0, 0 < γ₁ ∧ γ₁ < 1 ∧
      ∀ (γ : ℝ≥0), γ₁ ≤ γ → γ < 1 →
        (1 - (γ : ℝ)) * (discountedPolicyCost Q c γ π s₀).toReal ≤
          (averagePolicyCost Q c π s₀).toReal + ε := by
  let μ := strategicMeasure Q π s₀
  let a : ℕ → ℝ≥0∞ := fun t ↦ ∫⁻ ω, c (ω t).1 (ω t).2 ∂μ
  have ha_le : ∀ t : ℕ, a t ≤ ENNReal.ofReal cbar := by
    intro t
    calc
      ∫⁻ ω, c (ω t).1 (ω t).2 ∂μ ≤ ∫⁻ _, ENNReal.ofReal cbar ∂μ :=
        lintegral_mono fun ω ↦ hcb (ω t).1 (ω t).2
      _ = ENNReal.ofReal cbar := by simp
  have ha_ne_top : ∀ t : ℕ, a t ≠ ⊤ := fun t ↦
    ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne (ha_le t)
  have hfin_eq : ∀ N : ℕ, finiteHorizonPolicyCost Q c π s₀ N = ∑ t ∈ Finset.range N, a t := by
    intro N
    rw [finiteHorizonPolicyCost_def]
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      have hmeas_N : Measurable (fun ω : ℕ → S × A ↦ c (ω N).1 (ω N).2) :=
        hc.comp ((measurable_fst.comp (measurable_pi_apply N)).prodMk
          (measurable_snd.comp (measurable_pi_apply N)))
      rw [lintegral_add_right _ hmeas_N, ih]
  have hfin_le : ∀ N : ℕ, finiteHorizonPolicyCost Q c π s₀ N ≤ ENNReal.ofReal ((N : ℝ) * cbar) := by
    intro N
    rw [hfin_eq N]
    calc
      (∑ t ∈ Finset.range N, a t) ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal cbar :=
        Finset.sum_le_sum fun t _ ↦ ha_le t
      _ = (N : ℝ≥0∞) * ENNReal.ofReal cbar := by simp
      _ = ENNReal.ofReal ((N : ℝ) * cbar) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have hfin_ne_top : ∀ N : ℕ, finiteHorizonPolicyCost Q c π s₀ N ≠ ⊤ := fun N ↦
    ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne (hfin_le N)
  let J : ℕ → ℝ := fun N ↦ (finiteHorizonPolicyCost Q c π s₀ N).toReal
  have hJ0 : J 0 = 0 := by simp [J, finiteHorizonPolicyCost_zero]
  have hJ_nonneg : ∀ N : ℕ, 0 ≤ J N := fun _ ↦ ENNReal.toReal_nonneg
  have hJ_le : ∀ N : ℕ, J N ≤ (N : ℝ) * cbar := by
    intro N
    calc
      J N ≤ (ENNReal.ofReal ((N : ℝ) * cbar)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hfin_le N)
      _ = (N : ℝ) * cbar := ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg N) hcbar0)
  have hJ_diff : ∀ t : ℕ, J (t + 1) - J t = (a t).toReal := by
    intro t
    have hsucc : finiteHorizonPolicyCost Q c π s₀ (t + 1) =
        finiteHorizonPolicyCost Q c π s₀ t + a t := by
      rw [hfin_eq (t + 1), hfin_eq t, Finset.sum_range_succ]
    have htr := congrArg ENNReal.toReal hsucc
    rw [ENNReal.toReal_add (hfin_ne_top t) (ha_ne_top t)] at htr
    dsimp only [J]
    linarith
  have havg_le : averagePolicyCost Q c π s₀ ≤ ENNReal.ofReal cbar := by
    rw [averagePolicyCost_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ENNReal.div_le_iff hN_ne (ENNReal.natCast_ne_top N)]
    calc
      finiteHorizonPolicyCost Q c π s₀ N ≤ ENNReal.ofReal ((N : ℝ) * cbar) := hfin_le N
      _ = ENNReal.ofReal cbar * (N : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, mul_comm]
  have havg_lt_top : averagePolicyCost Q c π s₀ < ⊤ :=
    havg_le.trans_lt ENNReal.ofReal_lt_top
  let g : ℝ := (averagePolicyCost Q c π s₀).toReal
  have hg_lt : averagePolicyCost Q c π s₀ < ENNReal.ofReal (g + ε / 2) := by
    rw [← ENNReal.ofReal_toReal havg_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
  have hev_avg : ∀ᶠ N : ℕ in Filter.atTop,
      finiteHorizonPolicyCost Q c π s₀ N / (N : ℝ≥0∞) < ENNReal.ofReal (g + ε / 2) :=
    Filter.eventually_lt_of_limsup_lt hg_lt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_avg.and (Filter.eventually_ge_atTop 1))
  have hJ_bound_ge : ∀ N : ℕ, N₀ ≤ N → J N ≤ (N : ℝ) * (g + ε / 2) := by
    intro N hN
    obtain ⟨hdiv, hN1⟩ := hN₀ N hN
    have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : finiteHorizonPolicyCost Q c π s₀ N ≤
        ENNReal.ofReal (g + ε / 2) * (N : ℝ≥0∞) :=
      (ENNReal.div_le_iff hN_ne (ENNReal.natCast_ne_top N)).mp (le_of_lt hdiv)
    have hmul' : finiteHorizonPolicyCost Q c π s₀ N ≤
        ENNReal.ofReal ((N : ℝ) * (g + ε / 2)) := by
      rwa [mul_comm, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hmul
    have hg0 : 0 ≤ g + ε / 2 := by
      dsimp only [g]; linarith [ENNReal.toReal_nonneg (a := averagePolicyCost Q c π s₀)]
    calc
      J N ≤ (ENNReal.ofReal ((N : ℝ) * (g + ε / 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmul'
      _ = (N : ℝ) * (g + ε / 2) :=
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg N) hg0)
  let B : ℝ := (N₀ : ℝ) ^ 2 * cbar
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  let δ : ℝ := min (1 / 2) (Real.sqrt (ε / (2 * (B + 1))))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine lt_min (by norm_num) (Real.sqrt_pos.mpr ?_)
    positivity
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let γ₁ : ℝ≥0 := ⟨1 - δ, by linarith⟩
  have hγ₁_coe : (γ₁ : ℝ) = 1 - δ := rfl
  have hγ₁_pos : 0 < γ₁ := NNReal.coe_pos.mp (by rw [hγ₁_coe]; linarith)
  have hγ₁_lt1 : γ₁ < 1 := NNReal.coe_lt_coe.mp (by rw [hγ₁_coe, NNReal.coe_one]; linarith)
  refine ⟨γ₁, hγ₁_pos, hγ₁_lt1, ?_⟩
  intro γ hγ₁γ hγ1
  have hγ0 : (0 : ℝ) < (γ : ℝ) := lt_of_lt_of_le hγ₁_pos hγ₁γ
  have hγ1_r : (γ : ℝ) < 1 := hγ1
  have h1mγ_pos : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ1_r
  have hdisc_eq : (discountedPolicyCost Q c γ π s₀).toReal =
      ∑' t : ℕ, (γ : ℝ) ^ t * (a t).toReal := by
    have h1 : discountedPolicyCost Q c γ π s₀ = ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * a t := by
      rw [discountedPolicyCost_def]
      have hmeas_t : ∀ t : ℕ, Measurable (fun ω : ℕ → S × A ↦ c (ω t).1 (ω t).2) := fun t ↦
        hc.comp ((measurable_fst.comp (measurable_pi_apply t)).prodMk
          (measurable_snd.comp (measurable_pi_apply t)))
      rw [lintegral_tsum (f := fun t (ω : ℕ → S × A) ↦ (γ : ℝ≥0∞) ^ t * c (ω t).1 (ω t).2)
        fun t ↦ (measurable_const.mul (hmeas_t t)).aemeasurable]
      exact tsum_congr fun t ↦ lintegral_const_mul _ (hmeas_t t)
    rw [h1, ENNReal.tsum_toReal_eq fun t ↦
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (ha_ne_top t)]
    refine tsum_congr fun t ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  have hsJ_succ : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t * J (t + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg hγ0.le t) (hJ_nonneg (t + 1)))
      (fun t ↦ ?_) ((summable_geometric_mul_succ hγ0.le hγ1_r).mul_right cbar)
    calc
      (γ : ℝ) ^ t * J (t + 1) ≤ (γ : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * cbar) :=
        mul_le_mul_of_nonneg_left (hJ_le (t + 1)) (pow_nonneg hγ0.le t)
      _ = (γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ) * cbar := by ring
  have hsJ : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t * J t) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg hγ0.le t) (hJ_nonneg t))
      (fun t ↦ ?_) ((summable_geometric_mul_succ hγ0.le hγ1_r).mul_right cbar)
    have ht_le : J t ≤ ((t + 1 : ℕ) : ℝ) * cbar :=
      (hJ_le t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ t) hcbar0)
    calc
      (γ : ℝ) ^ t * J t ≤ (γ : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * cbar) :=
        mul_le_mul_of_nonneg_left ht_le (pow_nonneg hγ0.le t)
      _ = (γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ) * cbar := by ring
  have hshift_J : (∑' t : ℕ, (γ : ℝ) ^ t * J t) =
      (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * J (t + 1) := by
    rw [hsJ.tsum_eq_zero_add]
    simp only [hJ0, mul_zero, zero_add]
    have hterm : (fun t : ℕ ↦ (γ : ℝ) ^ (t + 1) * J (t + 1)) =
        fun t : ℕ ↦ (γ : ℝ) * ((γ : ℝ) ^ t * J (t + 1)) := by
      ext t; rw [pow_succ']; ring
    rw [hterm, tsum_mul_left]
  have habel : (1 - (γ : ℝ)) * (discountedPolicyCost Q c γ π s₀).toReal =
      (1 - (γ : ℝ)) ^ 2 * ∑' t : ℕ, (γ : ℝ) ^ t * J (t + 1) := by
    rw [hdisc_eq]
    have hdiff_t : (fun t : ℕ ↦ (γ : ℝ) ^ t * (a t).toReal) =
        fun t : ℕ ↦ (γ : ℝ) ^ t * J (t + 1) - (γ : ℝ) ^ t * J t := by
      ext t; rw [← hJ_diff t]; ring
    rw [hdiff_t, hsJ_succ.tsum_sub hsJ, hshift_J]
    ring
  have hpt_J : ∀ t : ℕ, (γ : ℝ) ^ t * J (t + 1) ≤
      (g + ε / 2) * ((γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) +
        if t < N₀ then (N₀ : ℝ) * cbar else 0 := by
    intro t
    by_cases ht : t < N₀
    · simp only [ht, ↓reduceIte]
      have h1 : J (t + 1) ≤ (N₀ : ℝ) * cbar :=
        (hJ_le (t + 1)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hcbar0)
      have h2 : (γ : ℝ) ^ t * J (t + 1) ≤ 1 * ((N₀ : ℝ) * cbar) :=
        mul_le_mul (pow_le_one₀ hγ0.le hγ1_r.le) h1 (hJ_nonneg _) zero_le_one
      have hg0 : 0 ≤ g + ε / 2 := by
        dsimp only [g]; linarith [ENNReal.toReal_nonneg (a := averagePolicyCost Q c π s₀)]
      have h3 : 0 ≤ (g + ε / 2) * ((γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) := by positivity
      linarith
    · simp only [ht, ↓reduceIte, add_zero]
      have hge : N₀ ≤ t + 1 := by omega
      have h1 := hJ_bound_ge (t + 1) hge
      calc
        (γ : ℝ) ^ t * J (t + 1) ≤ (γ : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) * (g + ε / 2)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0.le t)
        _ = (g + ε / 2) * ((γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) := by ring
  have hs_rhs1 : Summable (fun t : ℕ ↦ (g + ε / 2) * ((γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ))) :=
    (summable_geometric_mul_succ hγ0.le hγ1_r).mul_left _
  have hs_rhs2 : Summable (fun t : ℕ ↦ if t < N₀ then (N₀ : ℝ) * cbar else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N₀) fun t ht ↦ by
      rw [Finset.mem_range] at ht
      simp [ht]
  have htsum_rhs2 : (∑' t : ℕ, if t < N₀ then (N₀ : ℝ) * cbar else 0) = B := by
    rw [tsum_eq_sum (s := Finset.range N₀) fun t ht ↦ by
      rw [Finset.mem_range] at ht; simp [ht]]
    have hcongr : (∑ t ∈ Finset.range N₀, if t < N₀ then (N₀ : ℝ) * cbar else 0) =
        ∑ _ ∈ Finset.range N₀, (N₀ : ℝ) * cbar :=
      Finset.sum_congr rfl fun t ht ↦ by rw [Finset.mem_range] at ht; simp [ht]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [B]
    ring
  have hsum_J_le : (∑' t : ℕ, (γ : ℝ) ^ t * J (t + 1)) ≤
      (g + ε / 2) * (∑' t : ℕ, (γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) + B := by
    calc
      (∑' t : ℕ, (γ : ℝ) ^ t * J (t + 1))
        ≤ ∑' t : ℕ, ((g + ε / 2) * ((γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) +
            if t < N₀ then (N₀ : ℝ) * cbar else 0) :=
          hsJ_succ.tsum_le_tsum hpt_J (hs_rhs1.add hs_rhs2)
      _ = (g + ε / 2) * (∑' t : ℕ, (γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) + B := by
          rw [hs_rhs1.tsum_add hs_rhs2, tsum_mul_left, htsum_rhs2]
  have h1mγ_sq : (1 - (γ : ℝ)) ^ 2 * B ≤ ε / 2 := by
    have h1mγ_le_δ : 1 - (γ : ℝ) ≤ δ := by
      have hge : (γ₁ : ℝ) ≤ (γ : ℝ) := hγ₁γ
      rw [hγ₁_coe] at hge
      linarith
    have hδ_le_sqrt : δ ≤ Real.sqrt (ε / (2 * (B + 1))) := min_le_right _ _
    have hsq : (1 - (γ : ℝ)) ^ 2 ≤ ε / (2 * (B + 1)) := by
      calc
        (1 - (γ : ℝ)) ^ 2 ≤ δ ^ 2 := by nlinarith
        _ ≤ (Real.sqrt (ε / (2 * (B + 1)))) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (ε / (2 * (B + 1)))]
        _ = ε / (2 * (B + 1)) := Real.sq_sqrt (by positivity)
    calc
      (1 - (γ : ℝ)) ^ 2 * B ≤ (ε / (2 * (B + 1))) * B :=
        mul_le_mul_of_nonneg_right hsq hB0
      _ ≤ (ε / (2 * (B + 1))) * (B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show B + 1 ≠ 0 by linarith]
  calc
    (1 - (γ : ℝ)) * (discountedPolicyCost Q c γ π s₀).toReal
      = (1 - (γ : ℝ)) ^ 2 * ∑' t : ℕ, (γ : ℝ) ^ t * J (t + 1) := habel
    _ ≤ (1 - (γ : ℝ)) ^ 2 *
          ((g + ε / 2) * (∑' t : ℕ, (γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) + B) :=
        mul_le_mul_of_nonneg_left hsum_J_le (sq_nonneg _)
    _ = (g + ε / 2) *
          ((1 - (γ : ℝ)) ^ 2 * ∑' t : ℕ, (γ : ℝ) ^ t * ((t + 1 : ℕ) : ℝ)) +
          (1 - (γ : ℝ)) ^ 2 * B := by ring
    _ = (g + ε / 2) * 1 + (1 - (γ : ℝ)) ^ 2 * B := by
        rw [tsum_geometric_mul_succ hγ0.le hγ1_r]
    _ ≤ g + ε := by dsimp only [g]; linarith

end AbelianInequality

section VanishingDiscountAndAverageOpt

variable {X : Type*} [MeasurableSpace X]

/-- Backward-recursive construction of the vanishing-discount relative value function
$h(x, k) = \lim_{l \to \infty} (V_{\gamma_l}(x, k) - V_{0,\gamma_l})$ for
$k = \bar{K} - d \le \bar{K}$. -/
noncomputable def limitRelValueAux (P : Kernel X X) (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0)
    (gStar : ℝ) (Kbar : ℕ) : ℕ → X → ℝ
  | 0, x => (iterKernelCost P Kbar F x).toReal + (G .restart : ℝ) - gStar
  | d + 1, x =>
      let k := Kbar - (d + 1)
      (iterKernelCost P k F x).toReal +
        min ((G .noIntervention : ℝ) + limitRelValueAux P F G gStar Kbar d x - gStar)
            ((G .restart : ℝ) - gStar)

/-- Vanishing-discount relative value function $h : \mathbf{S} \to \mathbb{R}$, given by
$(P^k F)(x) + G(r) - g^\star$ for $k \ge \bar{K}$ and backward dynamic programming recursion
for $k < \bar{K}$. -/
noncomputable def limitRelValue (P : Kernel X X) (F : X → ℝ≥0∞) (G : RestartAction → ℝ≥0)
    (gStar : ℝ) (Kbar : ℕ) (s : BeliefState X) : ℝ :=
  if s.2 < Kbar then
    limitRelValueAux P F G gStar Kbar (Kbar - s.2) s.1
  else
    (iterKernelCost P s.2 F s.1).toReal + (G .restart : ℝ) - gStar

private lemma measurable_limitRelValueAux (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (G : RestartAction → ℝ≥0) (gStar : ℝ) (Kbar : ℕ) (d : ℕ) :
    Measurable (limitRelValueAux P F G gStar Kbar d) := by
  induction d with
  | zero =>
    change Measurable (fun x : X ↦ (iterKernelCost P Kbar F x).toReal + (G .restart : ℝ) - gStar)
    exact ((measurable_iterKernelCost P Kbar hF).ennreal_toReal.add measurable_const).sub
      measurable_const
  | succ d ih =>
    change Measurable (fun x : X ↦
      (iterKernelCost P (Kbar - (d + 1)) F x).toReal +
        min ((G .noIntervention : ℝ) + limitRelValueAux P F G gStar Kbar d x - gStar)
            ((G .restart : ℝ) - gStar))
    exact ((measurable_iterKernelCost P (Kbar - (d + 1)) hF).ennreal_toReal).add
      (((measurable_const.add ih).sub measurable_const).min measurable_const)

private lemma measurable_limitRelValue (P : Kernel X X) {F : X → ℝ≥0∞} (hF : Measurable F)
    (G : RestartAction → ℝ≥0) (gStar : ℝ) (Kbar : ℕ) :
    Measurable (limitRelValue P F G gStar Kbar) := by
  have hslice : ∀ k : ℕ, Measurable (fun x : X ↦ limitRelValue P F G gStar Kbar (x, k)) := by
    intro k
    by_cases hk : k < Kbar
    · have hfn : (fun x : X ↦ limitRelValue P F G gStar Kbar (x, k)) =
          limitRelValueAux P F G gStar Kbar (Kbar - k) := by
        ext x; simp [limitRelValue, hk]
      rw [hfn]
      exact measurable_limitRelValueAux P hF G gStar Kbar (Kbar - k)
    · have hfn : (fun x : X ↦ limitRelValue P F G gStar Kbar (x, k)) =
          fun x : X ↦ (iterKernelCost P k F x).toReal + (G .restart : ℝ) - gStar := by
        ext x; simp [limitRelValue, hk]
      rw [hfn]
      exact ((measurable_iterKernelCost P k hF).ennreal_toReal.add measurable_const).sub
        measurable_const
  let f : ℕ → BeliefState X → ℝ := fun M s ↦
    ∑ k ∈ Finset.range M, if s.2 = k then limitRelValue P F G gStar Kbar (s.1, k) else 0
  have hf : ∀ M : ℕ, Measurable (f M) := fun M ↦
    Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        ((hslice k).comp measurable_fst) measurable_const
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun ⟨x, k⟩ ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun M hM ↦ ?_
  dsimp only [f]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk

/-- Theorem 5 (`thm:average_opt`): under Assumptions 1 (`ass:PFgeF`), 2 (`ass:UniGeo`), and 3
(`ass:TG`), the reduced Belief MDP admits an average-optimal deterministic stationary policy
$\varphi$ with threshold structure: there exist $\bar{K} \ge 1$ and
$k^\star : \mathbf{X} \to \{0, \dots, \bar{K}-1\}$ such that $\varphi(x, k) = r$ for
$k \ge k^\star(x)$ and $\varphi(x, k) = n$ for $k < k^\star(x)$. -/
theorem exists_averageOptimal_thresholdPolicy
    (P : Kernel X X) [IsMarkovKernel P] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ)
    (G : RestartAction → ℝ≥0) {m : ℕ} {η : ℝ}
    (htg : TransientGainDominates P ν F G L m η) :
    ∃ (Kbar : ℕ) (kStar : X → ℕ)
      (φ : DetStationaryPolicy (BeliefState X) RestartAction),
      1 ≤ Kbar ∧
      (∀ x : X, kStar x < Kbar) ∧
      (∀ s : BeliefState X, φ.act s = thresholdPolicy (fun x ↦ (kStar x : ℕ∞)) s) ∧
      HasThresholdStructure φ.act ∧
      IsAverageOptimal (beliefKernel ν) (beliefStepCost P F G) φ.toPolicy := by
  obtain ⟨γ₀, K, hγ₀_pos, hγ₀_lt1, _, _, _, hunifK⟩ :=
    exists_uniform_bound_optimalThreshold P ν hF h1 herg G htg
  let Kbar : ℕ := K + 1
  have hKbar1 : 1 ≤ Kbar := by dsimp only [Kbar]; omega
  have hunif : ∀ (γ : ℝ≥0), γ₀ ≤ γ → γ < 1 → ∀ x : X,
      optimalThreshold P ν F G γ x < (Kbar : ℕ∞) := hunifK
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ν
  rcases herg with ⟨hFfin, hC0, hρ0, hρ1, hgeo⟩
  have herg' : HasGeometricErgodicCost P F L C ρ := ⟨hFfin, hC0, hρ0, hρ1, hgeo⟩
  have hL0 : 0 ≤ L := nonneg_L_of_ergodic P hF h1 herg' x₀
  have hLC0 : 0 ≤ L + C := add_nonneg hL0 hC0
  have hF_bound : ∀ x : X, F x ≤ ENNReal.ofReal (L + C) := fun x ↦
    iterKernelCost_zero P hF x ▸ iterKernelCost_le_ofReal_add_of_ergodic P hF herg' 0 x
  let cbar : ℝ := (L + C) + max (G .noIntervention : ℝ) (G .restart : ℝ)
  have hcbar0 : 0 ≤ cbar :=
    add_nonneg hLC0 (le_trans (NNReal.coe_nonneg _) (le_max_left _ _))
  let Mh : ℝ := max (2 * cbar / (1 - (γ₀ : ℝ))) (4 * (Kbar : ℝ) * cbar)
  have hMh0 : 0 ≤ Mh :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg Kbar)) hcbar0)
      (le_max_right _ _)
  -- Step 1: Extract a sequence γ_l ↑ 1 in [γ₀, 1) with (1 - γ_l) V_{0, γ_l} → gStar ∈ [0, cbar]
  let β : ℕ → ℝ≥0 := fun n ↦
    ⟨1 - (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ), by
      have h1m : 0 < 1 - (γ₀ : ℝ) := sub_pos.mpr hγ₀_lt1
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hdiv : (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ 1 - (γ₀ : ℝ) :=
        div_le_self h1m.le hn1
      linarith [NNReal.coe_nonneg γ₀]⟩
  have hβ_ge : ∀ n : ℕ, γ₀ ≤ β n := fun n ↦ by
    rw [← NNReal.coe_le_coe]
    have hβ_coe : (β n : ℝ) = 1 - (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ) := rfl
    rw [hβ_coe]
    have h1m : 0 < 1 - (γ₀ : ℝ) := sub_pos.mpr hγ₀_lt1
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv : (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ 1 - (γ₀ : ℝ) :=
      div_le_self h1m.le hn1
    linarith
  have hβ_lt1 : ∀ n : ℕ, β n < 1 := fun n ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    have hβ_coe : (β n : ℝ) = 1 - (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ) := rfl
    rw [hβ_coe]
    have h1m : 0 < 1 - (γ₀ : ℝ) := sub_pos.mpr hγ₀_lt1
    have hdiv_pos : 0 < (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hβ_tendsto : Filter.Tendsto (fun n : ℕ ↦ (β n : ℝ)) Filter.atTop (nhds 1) := by
    have hdiv0 : Filter.Tendsto (fun n : ℕ ↦ (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 1))
    have heq_β : (fun n : ℕ ↦ (β n : ℝ)) =
        fun n : ℕ ↦ 1 - (1 - (γ₀ : ℝ)) / ((n + 1 : ℕ) : ℝ) := funext fun _ ↦ rfl
    rw [heq_β]
    simpa using tendsto_const_nhds.sub hdiv0
  let seqV0 : ℕ → ℝ := fun n ↦ (1 - (β n : ℝ)) * (restartValue0 P ν F G (β n)).toReal
  have hseqV0_mem : ∀ n : ℕ, seqV0 n ∈ Set.Icc 0 cbar := by
    intro n
    dsimp only [seqV0]
    have h1m_pos : 0 < 1 - (β n : ℝ) := sub_pos.mpr (hβ_lt1 n)
    refine ⟨mul_nonneg h1m_pos.le ENNReal.toReal_nonneg, ?_⟩
    have hV0_le : restartValue0 P ν F G (β n) ≤ ENNReal.ofReal (cbar / (1 - (β n : ℝ))) := by
      rw [restartValue0_def]
      calc
        ∫⁻ z, optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (β n) (z, 0) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (β n : ℝ))) ∂ν :=
            lintegral_mono fun z ↦
              optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G (hβ_lt1 n) (z, 0)
        _ = ENNReal.ofReal (cbar / (1 - (β n : ℝ))) := by simp
    have hV0_real : (restartValue0 P ν F G (β n)).toReal ≤ cbar / (1 - (β n : ℝ)) := by
      calc
        (restartValue0 P ν F G (β n)).toReal ≤ (ENNReal.ofReal (cbar / (1 - (β n : ℝ)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hV0_le
        _ = cbar / (1 - (β n : ℝ)) := ENNReal.toReal_ofReal (div_nonneg hcbar0 h1m_pos.le)
    calc
      (1 - (β n : ℝ)) * (restartValue0 P ν F G (β n)).toReal
        ≤ (1 - (β n : ℝ)) * (cbar / (1 - (β n : ℝ))) :=
          mul_le_mul_of_nonneg_left hV0_real h1m_pos.le
      _ = cbar := mul_div_cancel₀ _ h1m_pos.ne'
  obtain ⟨gStar, hgStar_mem, φsub, hφ_mono, hgStar_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq hseqV0_mem
  let γl : ℕ → ℝ≥0 := fun l ↦ β (φsub l)
  have hγl_ge : ∀ l : ℕ, γ₀ ≤ γl l := fun l ↦ hβ_ge (φsub l)
  have hγl_lt1 : ∀ l : ℕ, γl l < 1 := fun l ↦ hβ_lt1 (φsub l)
  have hγl_pos : ∀ l : ℕ, 0 < γl l := fun l ↦ lt_of_lt_of_le hγ₀_pos (hγl_ge l)
  have hγl_tendsto : Filter.Tendsto (fun l : ℕ ↦ (γl l : ℝ)) Filter.atTop (nhds 1) :=
    hβ_tendsto.comp hφ_mono.tendsto_atTop
  have hV0l_tendsto : Filter.Tendsto
      (fun l : ℕ ↦ (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
      Filter.atTop (nhds gStar) := hgStar_tendsto
  have hAl_tendsto : Filter.Tendsto
      (fun l : ℕ ↦ (1 - (γl l : ℝ)) * (restartDiscountedCost P ν F G (γl l)).toReal)
      Filter.atTop (nhds gStar) := by
    have hV0_fin_l : ∀ l : ℕ, restartValue0 P ν F G (γl l) < ⊤ := fun l ↦ by
      rw [restartValue0_def]
      calc
        ∫⁻ z, optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (z, 0) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γl l : ℝ))) ∂ν :=
            lintegral_mono fun z ↦
              optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G (hγl_lt1 l) (z, 0)
        _ = ENNReal.ofReal (cbar / (1 - (γl l : ℝ))) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    have heq : (fun l : ℕ ↦ (1 - (γl l : ℝ)) * (restartDiscountedCost P ν F G (γl l)).toReal) =
        fun l : ℕ ↦ (1 - (γl l : ℝ)) * (G .restart : ℝ) +
          (γl l : ℝ) * ((1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal) := by
      ext l
      rw [restartDiscountedCost_def, ENNReal.toReal_add ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV0_fin_l l).ne), ENNReal.toReal_mul]
      simp only [ENNReal.coe_toReal]
      ring
    rw [heq]
    have h1' : Filter.Tendsto (fun l : ℕ ↦ (1 - (γl l : ℝ)) * (G .restart : ℝ))
        Filter.atTop (nhds ((1 - 1) * (G .restart : ℝ))) :=
      (tendsto_const_nhds.sub hγl_tendsto).mul tendsto_const_nhds
    have h2' : Filter.Tendsto
        (fun l : ℕ ↦ (γl l : ℝ) * ((1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal))
        Filter.atTop (nhds (1 * gStar)) :=
      hγl_tendsto.mul hV0l_tendsto
    simpa using h1'.add h2'
  -- Step 2: Pointwise convergence h_{γ_l}(s) → h(s), uniform bound, normalization, and Poisson eq
  let hγ : ℕ → BeliefState X → ℝ := fun l s ↦
    (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) s).toReal -
      (restartValue0 P ν F G (γl l)).toReal
  let h : BeliefState X → ℝ := limitRelValue P F G gStar Kbar
  have hh_meas : Measurable h := measurable_limitRelValue P hF G gStar Kbar
  have hV_fin_l : ∀ (l : ℕ) (s : BeliefState X),
      optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) s < ⊤ := fun l s ↦
    (optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G (hγl_lt1 l) s).trans_lt
      ENNReal.ofReal_lt_top
  have hV0_fin_l : ∀ l : ℕ, restartValue0 P ν F G (γl l) < ⊤ := fun l ↦ by
    rw [restartValue0_def]
    calc
      ∫⁻ z, optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (z, 0) ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γl l : ℝ))) ∂ν :=
          lintegral_mono fun z ↦
            optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G (hγl_lt1 l) (z, 0)
      _ = ENNReal.ofReal (cbar / (1 - (γl l : ℝ))) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hA_fin_l : ∀ l : ℕ, restartDiscountedCost P ν F G (γl l) < ⊤ := fun l ↦
    ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top (hV0_fin_l l)⟩
  have hhγ_ge_Kbar : ∀ (l : ℕ) (x : X) (k : ℕ), Kbar ≤ k →
      hγ l (x, k) = (iterKernelCost P k F x).toReal + (G .restart : ℝ) -
        (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal := by
    intro l x k hk
    have hthr : optimalThreshold P ν F G (γl l) x ≤ (k : ℕ∞) :=
      le_of_lt ((hunif (γl l) (hγl_ge l) (hγl_lt1 l) x).trans_le (WithTop.coe_le_coe.mpr hk))
    have hge := (optimalThreshold_le_coe_iff P ν hF h1 G (γl l) x k).mp hthr
    have hV_eq : optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (x, k) =
        iterKernelCost P k F x + restartDiscountedCost P ν F G (γl l) := by
      rw [optimalDiscountedValue_bellman_apply P ν hF G (γl l) x k, min_eq_right hge]
    dsimp only [hγ]
    rw [hV_eq, ENNReal.toReal_add (iterKernelCost_ne_top_of_ergodic P hF herg' k x) (hA_fin_l l).ne,
      restartDiscountedCost_def, ENNReal.toReal_add ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV0_fin_l l).ne), ENNReal.toReal_mul]
    simp only [ENNReal.coe_toReal]
    ring
  have hhγ_bell : ∀ (l : ℕ) (x : X) (k : ℕ),
      hγ l (x, k) = (iterKernelCost P k F x).toReal +
        min ((G .noIntervention : ℝ) + (γl l : ℝ) * hγ l (x, k + 1) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
            ((G .restart : ℝ) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal) := by
    intro l x k
    have hV_eq := optimalDiscountedValue_bellman_apply P ν hF G (γl l) x k
    have hmin_fin : min
        ((G .noIntervention : ℝ≥0∞) + (γl l : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (x, k + 1))
        (restartDiscountedCost P ν F G (γl l)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hA_fin_l l).ne (min_le_right _ _)
    have htr := congrArg ENNReal.toReal hV_eq
    rw [ENNReal.toReal_add (iterKernelCost_ne_top_of_ergodic P hF herg' k x) hmin_fin,
      ENNReal.toReal_min (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hV_fin_l l (x, k + 1)).ne⟩) (hA_fin_l l).ne,
      ENNReal.toReal_add ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV_fin_l l (x, k + 1)).ne),
      ENNReal.toReal_mul, restartDiscountedCost_def,
      ENNReal.toReal_add ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV0_fin_l l).ne),
      ENNReal.toReal_mul] at htr
    simp only [ENNReal.coe_toReal] at htr
    dsimp only [hγ]
    rw [htr]
    have hmin_sub : min ((G .noIntervention : ℝ) + (γl l : ℝ) *
          (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (x, k + 1)).toReal)
        ((G .restart : ℝ) + (γl l : ℝ) * (restartValue0 P ν F G (γl l)).toReal) -
        (restartValue0 P ν F G (γl l)).toReal =
        min ((G .noIntervention : ℝ) + (γl l : ℝ) *
              ((optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G)
                  (γl l) (x, k + 1)).toReal -
                (restartValue0 P ν F G (γl l)).toReal) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
            ((G .restart : ℝ) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal) := by
      rcases le_total
        ((G .noIntervention : ℝ) + (γl l : ℝ) *
          (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (x, k + 1)).toReal)
        ((G .restart : ℝ) + (γl l : ℝ) * (restartValue0 P ν F G (γl l)).toReal) with hle | hle
      · have hle' :
            (G .noIntervention : ℝ) + (γl l : ℝ) *
              ((optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G)
                  (γl l) (x, k + 1)).toReal -
                (restartValue0 P ν F G (γl l)).toReal) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal ≤
            (G .restart : ℝ) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal := by linarith
        rw [min_eq_left hle, min_eq_left hle']
        ring
      · have hle' :
            (G .restart : ℝ) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal ≤
            (G .noIntervention : ℝ) + (γl l : ℝ) *
              ((optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G)
                  (γl l) (x, k + 1)).toReal -
                (restartValue0 P ν F G (γl l)).toReal) -
              (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal := by linarith
        rw [min_eq_right hle, min_eq_right hle']
        ring
    linarith
  have hh_tendsto : ∀ s : BeliefState X,
      Filter.Tendsto (fun l : ℕ ↦ hγ l s) Filter.atTop (nhds (h s)) := by
    intro ⟨x, k⟩
    by_cases hk : k < Kbar
    · have hrec : ∀ d : ℕ, ∀ k' : ℕ, k' < Kbar → Kbar - k' = d →
          Filter.Tendsto (fun l : ℕ ↦ hγ l (x, k')) Filter.atTop
            (nhds (limitRelValueAux P F G gStar Kbar d x)) := by
        intro d
        induction d with
        | zero => intro k' hk' hd; omega
        | succ d ih =>
          intro k' hk' hd
          have htarget : limitRelValueAux P F G gStar Kbar (d + 1) x =
              (iterKernelCost P k' F x).toReal +
                min ((G .noIntervention : ℝ) + limitRelValueAux P F G gStar Kbar d x - gStar)
                    ((G .restart : ℝ) - gStar) := by
            simp only [limitRelValueAux, show Kbar - (d + 1) = k' by omega]
          rw [htarget]
          have hnext : Filter.Tendsto (fun l : ℕ ↦ hγ l (x, k' + 1)) Filter.atTop
              (nhds (limitRelValueAux P F G gStar Kbar d x)) := by
            by_cases hk1 : k' + 1 < Kbar
            · exact ih (k' + 1) hk1 (by omega)
            · have hk1_eq : k' + 1 = Kbar := by omega
              have hd0 : d = 0 := by omega
              subst hd0
              simp only [limitRelValueAux]
              refine (tendsto_const_nhds.sub hV0l_tendsto).congr fun l ↦ ?_
              rw [hhγ_ge_Kbar l x (k' + 1) (by omega), hk1_eq]
          have h1' : Filter.Tendsto
              (fun l : ℕ ↦ (G .noIntervention : ℝ) + (γl l : ℝ) * hγ l (x, k' + 1) -
                (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
              Filter.atTop (nhds ((G .noIntervention : ℝ) +
                limitRelValueAux P F G gStar Kbar d x - gStar)) := by
            have hl :=
              ((tendsto_const_nhds (x := (G .noIntervention : ℝ))).add
                (hγl_tendsto.mul hnext)).sub hV0l_tendsto
            simpa using hl
          have h2' : Filter.Tendsto
              (fun l : ℕ ↦ (G .restart : ℝ) -
                (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
              Filter.atTop (nhds ((G .restart : ℝ) - gStar)) :=
            tendsto_const_nhds.sub hV0l_tendsto
          refine (tendsto_const_nhds.add (h1'.min h2')).congr fun l ↦ ?_
          exact (hhγ_bell l x k').symm
      have hfn : h (x, k) = limitRelValueAux P F G gStar Kbar (Kbar - k) x := by
        simp [h, limitRelValue, hk]
      rw [hfn]
      exact hrec (Kbar - k) k hk rfl
    · have hfn : h (x, k) = (iterKernelCost P k F x).toReal + (G .restart : ℝ) - gStar := by
        simp [h, limitRelValue, hk]
      rw [hfn]
      refine (tendsto_const_nhds.sub hV0l_tendsto).congr fun l ↦ ?_
      rw [hhγ_ge_Kbar l x k (Nat.not_lt.mp hk)]
  have hhγ_bound : ∀ (l : ℕ) (s : BeliefState X), |hγ l s| ≤ Mh := by
    intro l s
    have hrel := relativeValue_uniform_bound P ν hF h1 hLC0 hF_bound G hγ₀_lt1
      hunif (γl l) (hγl_pos l) (hγl_lt1 l) s
    let V := optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l)
    have hinf_le_V0 : (⨅ s', V s').toReal ≤ (restartValue0 P ν F G (γl l)).toReal := by
      have hle : ⨅ s', V s' ≤ restartValue0 P ν F G (γl l) := by
        rw [restartValue0_def]
        calc
          ⨅ s', V s' = ∫⁻ _, (⨅ s', V s') ∂ν := by simp
          _ ≤ ∫⁻ z, V (z, 0) ∂ν := lintegral_mono fun z ↦ iInf_le V (z, 0)
      exact ENNReal.toReal_mono (hV0_fin_l l).ne hle
    have hinf_le_Vs : (⨅ s', V s').toReal ≤ (V s).toReal :=
      ENNReal.toReal_mono (hV_fin_l l s).ne (iInf_le V s)
    have h2 : (restartValue0 P ν F G (γl l)).toReal - (⨅ s', V s').toReal ≤ Mh := by
      have hV0_sub : (restartValue0 P ν F G (γl l)).toReal - (⨅ s', V s').toReal ≤
          ∫ z, ((V (z, 0)).toReal - (⨅ s', V s').toReal) ∂ν := by
        have hmeas_z : Measurable (fun z : X ↦ V (z, 0)) :=
          (measurable_optimalDiscountedValue P ν hF G (γl l)).comp
            (measurable_id.prodMk measurable_const)
        have hint1 : Integrable (fun z ↦ (V (z, 0)).toReal) ν := by
          refine Integrable.of_bound hmeas_z.ennreal_toReal.aestronglyMeasurable
            (cbar / (1 - (γl l : ℝ))) (Filter.Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          calc
            (V (z, 0)).toReal ≤ (ENNReal.ofReal (cbar / (1 - (γl l : ℝ)))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
                (optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G
                  (hγl_lt1 l) (z, 0))
            _ = cbar / (1 - (γl l : ℝ)) :=
              ENNReal.toReal_ofReal
                (div_nonneg hcbar0 (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hγl_lt1 l))).le)
        rw [integral_sub hint1 (integrable_const _), integral_const, smul_eq_mul,
          MeasureTheory.integral_toReal hmeas_z.aemeasurable
            (Filter.Eventually.of_forall fun z ↦ hV_fin_l l (z, 0))]
        simp [restartValue0_def, V]
      calc
        (restartValue0 P ν F G (γl l)).toReal - (⨅ s', V s').toReal
          ≤ ∫ z, ((V (z, 0)).toReal - (⨅ s', V s').toReal) ∂ν := hV0_sub
        _ ≤ ∫ _, Mh ∂ν := by
            refine integral_mono ?_ (integrable_const Mh) fun z ↦
              relativeValue_uniform_bound P ν hF h1 hLC0 hF_bound G hγ₀_lt1
                hunif (γl l) (hγl_pos l) (hγl_lt1 l) (z, 0)
            refine Integrable.of_bound
              (((measurable_optimalDiscountedValue P ν hF G (γl l)).comp
                (measurable_id.prodMk measurable_const)).ennreal_toReal.sub
                measurable_const).aestronglyMeasurable
              Mh (Filter.Eventually.of_forall fun z ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
              (ENNReal.toReal_mono (hV_fin_l l (z, 0)).ne (iInf_le V (z, 0))))]
            exact relativeValue_uniform_bound P ν hF h1 hLC0 hF_bound G hγ₀_lt1
              hunif (γl l) (hγl_pos l) (hγl_lt1 l) (z, 0)
        _ = Mh := by simp
    rw [abs_le]
    dsimp only [hγ]
    constructor <;> linarith
  have hh_bound : ∀ s : BeliefState X, |h s| ≤ Mh := fun s ↦
    le_of_tendsto ((continuous_abs.tendsto (h s)).comp (hh_tendsto s))
      (Filter.Eventually.of_forall fun l ↦ hhγ_bound l s)
  have hh_int0 : ∫ z, h (z, 0) ∂ν = 0 := by
    have h0_l : ∀ l : ℕ, ∫ z, hγ l (z, 0) ∂ν = 0 := by
      intro l
      have hmeas_z : Measurable (fun z : X ↦
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (z, 0)) :=
        (measurable_optimalDiscountedValue P ν hF G (γl l)).comp
          (measurable_id.prodMk measurable_const)
      have hint1 : Integrable (fun z ↦
          (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (z, 0)).toReal)
          ν := by
        refine Integrable.of_bound hmeas_z.ennreal_toReal.aestronglyMeasurable
          (cbar / (1 - (γl l : ℝ))) (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        calc
          (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) (z, 0)).toReal
            ≤ (ENNReal.ofReal (cbar / (1 - (γl l : ℝ)))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
                (optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G
                  (hγl_lt1 l) (z, 0))
          _ = cbar / (1 - (γl l : ℝ)) :=
              ENNReal.toReal_ofReal
                (div_nonneg hcbar0 (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hγl_lt1 l))).le)
      dsimp only [hγ]
      rw [integral_sub hint1 (integrable_const _), integral_const, smul_eq_mul,
        MeasureTheory.integral_toReal hmeas_z.aemeasurable
          (Filter.Eventually.of_forall fun z ↦ hV_fin_l l (z, 0))]
      simp [restartValue0_def]
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : X ↦ Mh)
      (fun l ↦ (((measurable_optimalDiscountedValue P ν hF G (γl l)).comp
        (measurable_id.prodMk measurable_const)).ennreal_toReal.sub
        measurable_const).aestronglyMeasurable)
      (integrable_const Mh (μ := ν))
      (fun l ↦ Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact hhγ_bound l (z, 0))
      (Filter.Eventually.of_forall fun z ↦ hh_tendsto (z, 0))
    have hdct0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop
        (nhds (∫ z, h (z, 0) ∂ν)) := hdct.congr h0_l
    exact tendsto_nhds_unique hdct0 tendsto_const_nhds
  -- Step 3: Poisson optimality equation and monotonicity k ↦ h(x, k)
  have hh_poisson : ∀ (x : X) (k : ℕ),
      gStar + h (x, k) = (iterKernelCost P k F x).toReal +
        min ((G .noIntervention : ℝ) + h (x, k + 1)) (G .restart : ℝ) := by
    intro x k
    have h1' : Filter.Tendsto (fun l : ℕ ↦ hγ l (x, k)) Filter.atTop (nhds (h (x, k))) :=
      hh_tendsto (x, k)
    have h2' : Filter.Tendsto
        (fun l : ℕ ↦ (iterKernelCost P k F x).toReal +
          min ((G .noIntervention : ℝ) + (γl l : ℝ) * hγ l (x, k + 1) -
                (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
              ((G .restart : ℝ) -
                (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal))
        Filter.atTop
        (nhds ((iterKernelCost P k F x).toReal +
          min ((G .noIntervention : ℝ) + h (x, k + 1) - gStar) ((G .restart : ℝ) - gStar))) := by
      have ha :=
        (((tendsto_const_nhds (x := (G .noIntervention : ℝ))).add
          (hγl_tendsto.mul (hh_tendsto (x, k + 1)))).sub hV0l_tendsto)
      have hb := (tendsto_const_nhds (x := (G .restart : ℝ))).sub hV0l_tendsto
      have hc := (tendsto_const_nhds (x := (iterKernelCost P k F x).toReal)).add (ha.min hb)
      simpa using hc
    have hlim_eq : h (x, k) = (iterKernelCost P k F x).toReal +
        min ((G .noIntervention : ℝ) + h (x, k + 1) - gStar) ((G .restart : ℝ) - gStar) :=
      tendsto_nhds_unique (h1'.congr fun l ↦ hhγ_bell l x k) h2'
    rcases le_total ((G .noIntervention : ℝ) + h (x, k + 1)) (G .restart : ℝ) with hle | hle
    · have hle' : (G .noIntervention : ℝ) + h (x, k + 1) - gStar ≤ (G .restart : ℝ) - gStar := by
        linarith
      rw [hlim_eq, min_eq_left hle', min_eq_left hle]
      ring
    · have hle' : (G .restart : ℝ) - gStar ≤ (G .noIntervention : ℝ) + h (x, k + 1) - gStar := by
        linarith
      rw [hlim_eq, min_eq_right hle', min_eq_right hle]
      ring
  have hh_mono_k : ∀ (x : X) {k₁ k₂ : ℕ}, k₁ ≤ k₂ → h (x, k₁) ≤ h (x, k₂) := by
    intro x k₁ k₂ hle
    refine le_of_tendsto_of_tendsto (hh_tendsto (x, k₁)) (hh_tendsto (x, k₂))
      (Filter.Eventually.of_forall fun l ↦ ?_)
    dsimp only [hγ]
    refine sub_le_sub_right ?_ _
    exact ENNReal.toReal_mono (hV_fin_l l (x, k₂)).ne
      (optimalDiscountedValue_monotone_k P ν hF h1 G (γl l) x hle)
  -- Step 4: Construct greedy threshold kStar(x) < Kbar and optimal policy φStar
  have hrestart_at_prev : ∀ x : X,
      (G .restart : ℝ) ≤ (G .noIntervention : ℝ) + h (x, Kbar) := by
    intro x
    have hle_l : ∀ l : ℕ,
        (G .restart : ℝ) - (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal ≤
          (G .noIntervention : ℝ) + (γl l : ℝ) * hγ l (x, Kbar) -
            (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal := by
      intro l
      have hthr : optimalThreshold P ν F G (γl l) x ≤ ((Kbar - 1 : ℕ) : ℕ∞) := by
        have hlt := hunif (γl l) (hγl_ge l) (hγl_lt1 l) x
        obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        rw [← hk₀] at hlt ⊢
        have hk₀_lt : k₀ < Kbar := Nat.cast_lt.mp hlt
        exact Nat.cast_le.mpr (show k₀ ≤ Kbar - 1 by omega)
      have hge := (optimalThreshold_le_coe_iff P ν hF h1 G (γl l) x (Kbar - 1)).mp hthr
      rw [show Kbar - 1 + 1 = Kbar by omega] at hge
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
          ENNReal.mul_ne_top ENNReal.coe_ne_top (hV_fin_l l (x, Kbar)).ne⟩) hge
      rw [restartDiscountedCost_def,
        ENNReal.toReal_add ENNReal.coe_ne_top
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV0_fin_l l).ne),
        ENNReal.toReal_add ENNReal.coe_ne_top
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV_fin_l l (x, Kbar)).ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
      simp only [ENNReal.coe_toReal] at hr
      dsimp only [hγ]
      linarith
    have h1' := (tendsto_const_nhds (x := (G .restart : ℝ))).sub hV0l_tendsto
    have h2' : Filter.Tendsto
        (fun l : ℕ ↦ (G .noIntervention : ℝ) + (γl l : ℝ) * hγ l (x, Kbar) -
          (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal)
        Filter.atTop (nhds ((G .noIntervention : ℝ) + h (x, Kbar) - gStar)) := by
      simpa using ((tendsto_const_nhds.add (hγl_tendsto.mul (hh_tendsto (x, Kbar)))).sub
        hV0l_tendsto)
    have hlim := le_of_tendsto_of_tendsto h1' h2' (Filter.Eventually.of_forall hle_l)
    linarith
  classical
  let hex_k : ∀ x : X, ∃ k : ℕ, (G .restart : ℝ) ≤ (G .noIntervention : ℝ) + h (x, k + 1) :=
    fun x ↦ ⟨Kbar - 1, by
      rw [show Kbar - 1 + 1 = Kbar by omega]
      exact hrestart_at_prev x⟩
  let kStar : X → ℕ := fun x ↦ Nat.find (hex_k x)
  have hkStar_spec : ∀ x : X,
      (G .restart : ℝ) ≤ (G .noIntervention : ℝ) + h (x, kStar x + 1) := fun x ↦
    Nat.find_spec (hex_k x)
  have hkStar_lt : ∀ x : X, kStar x < Kbar := fun x ↦ by
    have hle : kStar x ≤ Kbar - 1 := Nat.find_min' (hex_k x) (by
      rw [show Kbar - 1 + 1 = Kbar by omega]
      exact hrestart_at_prev x)
    omega
  have hkStar_min : ∀ (x : X) (k : ℕ), k < kStar x →
      (G .noIntervention : ℝ) + h (x, k + 1) < (G .restart : ℝ) := fun x k hk ↦
    not_le.mp (Nat.find_min (hex_k x) hk)
  let φStar : DetStationaryPolicy (BeliefState X) RestartAction :=
    { act := thresholdPolicy (fun x ↦ (kStar x : ℕ∞))
      measurable_act := by
        rw [thresholdPolicy_def]
        have hset : {s : BeliefState X | (kStar s.1 : ℕ∞) ≤ (s.2 : ℕ∞)} =
            {s : BeliefState X |
              (G .restart : ℝ) ≤ (G .noIntervention : ℝ) + h (s.1, s.2 + 1)} := by
          ext ⟨x, k⟩
          simp only [Set.mem_ofPred_eq]
          rw [Nat.cast_le]
          constructor
          · intro hk
            exact (hkStar_spec x).trans
              (add_le_add_right (hh_mono_k x (Nat.add_le_add_right hk 1)) _)
          · intro hge
            by_contra hlt
            push Not at hlt
            linarith [hkStar_min x k hlt]
        have hmeas_cond : MeasurableSet {s : BeliefState X | (kStar s.1 : ℕ∞) ≤ (s.2 : ℕ∞)} := by
          rw [hset]
          have hR : Measurable
              (fun s : BeliefState X ↦ (G .noIntervention : ℝ) + h (s.1, s.2 + 1)) :=
            measurable_const.add
              (hh_meas.comp (measurable_fst.prodMk (measurable_snd.add_const 1)))
          exact measurableSet_le measurable_const hR
        exact Measurable.ite hmeas_cond measurable_const measurable_const }
  -- Step 5: φStar attains the 1-step Poisson equation and achieves average cost gStar
  have h1step_φStar : ∀ s : BeliefState X,
      gStar + h s = (beliefStepCost P F G s (φStar.act s)).toReal +
        ∫ s', h s' ∂(beliefKernel ν (s, φStar.act s)) := by
    intro ⟨x, k⟩
    dsimp only [φStar]
    simp only [thresholdPolicy_apply, Nat.cast_le]
    split_ifs with hk
    · have hge : (G .restart : ℝ) ≤ (G .noIntervention : ℝ) + h (x, k + 1) :=
        (hkStar_spec x).trans (add_le_add_right (hh_mono_k x (Nat.add_le_add_right hk 1)) _)
      rw [hh_poisson x k, min_eq_right hge, beliefStepCost_apply,
        ENNReal.toReal_add (iterKernelCost_ne_top_of_ergodic P hF herg' k x) ENNReal.coe_ne_top,
        ENNReal.coe_toReal, beliefKernel_restart]
      have hprod : ∫ s', h s' ∂(ν.prod (Measure.dirac 0)) = ∫ z, h (z, 0) ∂ν := by
        have hmeas_z0 : Measurable (fun z : X ↦ (z, (0 : ℕ))) :=
          measurable_id.prodMk measurable_const
        have hprod_eq : ν.prod (Measure.dirac (0 : ℕ)) = ν.map (fun z : X ↦ (z, (0 : ℕ))) := by
          refine Measure.prod_eq fun A B hA hB ↦ ?_
          rw [Measure.map_apply hmeas_z0 (hA.prod hB)]
          by_cases h0 : (0 : ℕ) ∈ B
          · have hpre : (fun z : X ↦ (z, (0 : ℕ))) ⁻¹' (A ×ˢ B) = A := by ext z; simp [h0]
            rw [hpre]; simp [Measure.dirac_apply' _ hB, h0]
          · have hpre : (fun z : X ↦ (z, (0 : ℕ))) ⁻¹' (A ×ˢ B) = ∅ := by ext z; simp [h0]
            rw [hpre]; simp [Measure.dirac_apply' _ hB, h0]
        rw [hprod_eq, integral_map hmeas_z0.aemeasurable hh_meas.aestronglyMeasurable]
      rw [hprod, hh_int0, add_zero]
    · have hlt := hkStar_min x k (Nat.not_le.mp hk)
      rw [hh_poisson x k, min_eq_left (le_of_lt hlt), beliefStepCost_apply,
        ENNReal.toReal_add (iterKernelCost_ne_top_of_ergodic P hF herg' k x) ENNReal.coe_ne_top,
        ENNReal.coe_toReal, beliefKernel_noIntervention,
        integral_dirac' h (x, k + 1) hh_meas.stronglyMeasurable, add_assoc]
  have hNstep_φStar : ∀ (N : ℕ) (s₀ : BeliefState X),
      (N : ℝ) * gStar + h s₀ ≤
        (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
          φStar.toPolicy s₀ N).toReal + Mh := by
    intro N
    induction N with
    | zero =>
      intro s₀
      simp only [Nat.cast_zero, zero_mul, zero_add, finiteHorizonPolicyCost_zero,
        ENNReal.toReal_zero]
      linarith [(abs_le.mp (hh_bound s₀)).2]
    | succ N ih =>
      intro s₀
      have hc_meas : Measurable (Function.uncurry (beliefStepCost P F G)) :=
        measurable_beliefStepCost P hF G
      have hcost_bound : ∀ s : BeliefState X,
          finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s N ≤ ENNReal.ofReal ((N : ℝ) * cbar) := by
        intro s
        rw [finiteHorizonPolicyCost_def]
        calc
          ∫⁻ ω, ∑ t ∈ Finset.range N, beliefStepCost P F G (ω t).1 (ω t).2
              ∂(strategicMeasure (beliefKernel ν) φStar.toPolicy s)
            ≤ ∫⁻ _, ∑ _ ∈ Finset.range N, ENNReal.ofReal cbar
                ∂(strategicMeasure (beliefKernel ν) φStar.toPolicy s) :=
              lintegral_mono fun ω ↦ Finset.sum_le_sum fun t _ ↦
                beliefStepCost_le_ofReal_of_bounded P hLC0 hF_bound G _ _
          _ = ENNReal.ofReal ((N : ℝ) * cbar) := by
              simp [ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      have hcost_fin : ∀ s : BeliefState X,
          finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s N < ⊤ := fun s ↦
        (hcost_bound s).trans_lt ENNReal.ofReal_lt_top
      have hsucc := finiteHorizonPolicyCost_detStationary_succ
        (beliefKernel ν) hc_meas φStar s₀ N
      have hsucc_real :
          (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₀ (N + 1)).toReal =
          (beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
            ∫ s₁, (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N).toReal ∂(beliefKernel ν (s₀, φStar.act s₀)) := by
        have hstep_ne : beliefStepCost P F G s₀ (φStar.act s₀) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
            (beliefStepCost_le_ofReal_of_bounded P hLC0 hF_bound G s₀ (φStar.act s₀))
        have hint_ne : (∫⁻ s₁, finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₁ N ∂(beliefKernel ν (s₀, φStar.act s₀))) ≠ ⊤ := by
          have hle : (∫⁻ s₁, finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N ∂(beliefKernel ν (s₀, φStar.act s₀))) ≤
              ENNReal.ofReal ((N : ℝ) * cbar) := by
            calc
              (∫⁻ s₁, finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
                  φStar.toPolicy s₁ N ∂(beliefKernel ν (s₀, φStar.act s₀)))
                ≤ ∫⁻ _, ENNReal.ofReal ((N : ℝ) * cbar)
                    ∂(beliefKernel ν (s₀, φStar.act s₀)) :=
                  lintegral_mono hcost_bound
              _ = ENNReal.ofReal ((N : ℝ) * cbar) := by simp
          exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hle
        have htr := congrArg ENNReal.toReal hsucc
        rw [ENNReal.toReal_add hstep_ne hint_ne,
          ← MeasureTheory.integral_toReal
            (measurable_finiteHorizonPolicyCost (beliefKernel ν) hc_meas
              φStar.toPolicy N).aemeasurable
            (Filter.Eventually.of_forall hcost_fin)] at htr
        exact htr
      have hint_ih :
          (N : ℝ) * gStar + ∫ s₁, h s₁ ∂(beliefKernel ν (s₀, φStar.act s₀)) ≤
          (∫ s₁, (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₁ N).toReal ∂(beliefKernel ν (s₀, φStar.act s₀))) + Mh := by
        have hmeas_JN : Measurable (fun s₁ : BeliefState X ↦
            (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N).toReal) :=
          (measurable_finiteHorizonPolicyCost (beliefKernel ν) hc_meas
            φStar.toPolicy N).ennreal_toReal
        have hint_JN : Integrable (fun s₁ : BeliefState X ↦
            (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N).toReal) (beliefKernel ν (s₀, φStar.act s₀)) := by
          refine Integrable.of_bound hmeas_JN.aestronglyMeasurable ((N : ℝ) * cbar)
            (Filter.Eventually.of_forall fun s₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          calc
            (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
                φStar.toPolicy s₁ N).toReal
              ≤ (ENNReal.ofReal ((N : ℝ) * cbar)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hcost_bound s₁)
            _ = (N : ℝ) * cbar := ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg N) hcbar0)
        have hint_h : Integrable h (beliefKernel ν (s₀, φStar.act s₀)) :=
          Integrable.of_bound hh_meas.aestronglyMeasurable Mh
            (Filter.Eventually.of_forall hh_bound)
        have hm := integral_mono ((integrable_const ((N : ℝ) * gStar)).add hint_h)
          (hint_JN.add (integrable_const Mh)) ih
        simp only [Pi.add_apply] at hm
        rw [integral_add (integrable_const _) hint_h,
          integral_add hint_JN (integrable_const _),
          integral_const, integral_const, smul_eq_mul, smul_eq_mul] at hm
        simpa using hm
      calc
        ((N + 1 : ℕ) : ℝ) * gStar + h s₀
          = (N : ℝ) * gStar + (gStar + h s₀) := by push_cast; ring
        _ = (N : ℝ) * gStar + ((beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
              ∫ s₁, h s₁ ∂(beliefKernel ν (s₀, φStar.act s₀))) := by
            rw [h1step_φStar s₀]
        _ ≤ (beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
              ((∫ s₁, (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
                φStar.toPolicy s₁ N).toReal ∂(beliefKernel ν (s₀, φStar.act s₀))) + Mh) := by
            linarith
        _ = (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₀ (N + 1)).toReal + Mh := by
            rw [hsucc_real]; ring
  have hNstep_φStar_tele : ∀ (N : ℕ) (s₀ : BeliefState X),
      (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
        φStar.toPolicy s₀ N).toReal ≤ (N : ℝ) * gStar + h s₀ + Mh := by
    intro N
    induction N with
    | zero =>
      intro s₀
      simp only [Nat.cast_zero, zero_mul, zero_add, finiteHorizonPolicyCost_zero,
        ENNReal.toReal_zero]
      linarith [(abs_le.mp (hh_bound s₀)).1]
    | succ N ih =>
      intro s₀
      have hc_meas : Measurable (Function.uncurry (beliefStepCost P F G)) :=
        measurable_beliefStepCost P hF G
      have hcost_bound : ∀ s : BeliefState X,
          finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s N ≤ ENNReal.ofReal ((N : ℝ) * cbar) := by
        intro s
        rw [finiteHorizonPolicyCost_def]
        calc
          ∫⁻ ω, ∑ t ∈ Finset.range N, beliefStepCost P F G (ω t).1 (ω t).2
              ∂(strategicMeasure (beliefKernel ν) φStar.toPolicy s)
            ≤ ∫⁻ _, ∑ _ ∈ Finset.range N, ENNReal.ofReal cbar
                ∂(strategicMeasure (beliefKernel ν) φStar.toPolicy s) :=
              lintegral_mono fun ω ↦ Finset.sum_le_sum fun t _ ↦
                beliefStepCost_le_ofReal_of_bounded P hLC0 hF_bound G _ _
          _ = ENNReal.ofReal ((N : ℝ) * cbar) := by
              simp [ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      have hcost_fin : ∀ s : BeliefState X,
          finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s N < ⊤ := fun s ↦
        (hcost_bound s).trans_lt ENNReal.ofReal_lt_top
      have hsucc := finiteHorizonPolicyCost_detStationary_succ
        (beliefKernel ν) hc_meas φStar s₀ N
      have hsucc_real :
          (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₀ (N + 1)).toReal =
          (beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
            ∫ s₁, (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N).toReal ∂(beliefKernel ν (s₀, φStar.act s₀)) := by
        have hstep_ne : beliefStepCost P F G s₀ (φStar.act s₀) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
            (beliefStepCost_le_ofReal_of_bounded P hLC0 hF_bound G s₀ (φStar.act s₀))
        have hint_ne : (∫⁻ s₁, finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₁ N ∂(beliefKernel ν (s₀, φStar.act s₀))) ≠ ⊤ := by
          have hle : (∫⁻ s₁, finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N ∂(beliefKernel ν (s₀, φStar.act s₀))) ≤
              ENNReal.ofReal ((N : ℝ) * cbar) := by
            calc
              (∫⁻ s₁, finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
                  φStar.toPolicy s₁ N ∂(beliefKernel ν (s₀, φStar.act s₀)))
                ≤ ∫⁻ _, ENNReal.ofReal ((N : ℝ) * cbar)
                    ∂(beliefKernel ν (s₀, φStar.act s₀)) :=
                  lintegral_mono hcost_bound
              _ = ENNReal.ofReal ((N : ℝ) * cbar) := by simp
          exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hle
        have htr := congrArg ENNReal.toReal hsucc
        rw [ENNReal.toReal_add hstep_ne hint_ne,
          ← MeasureTheory.integral_toReal
            (measurable_finiteHorizonPolicyCost (beliefKernel ν) hc_meas
              φStar.toPolicy N).aemeasurable
            (Filter.Eventually.of_forall hcost_fin)] at htr
        exact htr
      have hint_ih :
          (∫ s₁, (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₁ N).toReal ∂(beliefKernel ν (s₀, φStar.act s₀))) ≤
          (N : ℝ) * gStar + (∫ s₁, h s₁ ∂(beliefKernel ν (s₀, φStar.act s₀))) + Mh := by
        have hmeas_JN : Measurable (fun s₁ : BeliefState X ↦
            (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N).toReal) :=
          (measurable_finiteHorizonPolicyCost (beliefKernel ν) hc_meas
            φStar.toPolicy N).ennreal_toReal
        have hint_JN : Integrable (fun s₁ : BeliefState X ↦
            (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
              φStar.toPolicy s₁ N).toReal) (beliefKernel ν (s₀, φStar.act s₀)) := by
          refine Integrable.of_bound hmeas_JN.aestronglyMeasurable ((N : ℝ) * cbar)
            (Filter.Eventually.of_forall fun s₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          calc
            (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
                φStar.toPolicy s₁ N).toReal
              ≤ (ENNReal.ofReal ((N : ℝ) * cbar)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hcost_bound s₁)
            _ = (N : ℝ) * cbar := ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg N) hcbar0)
        have hint_h : Integrable h (beliefKernel ν (s₀, φStar.act s₀)) :=
          Integrable.of_bound hh_meas.aestronglyMeasurable Mh
            (Filter.Eventually.of_forall hh_bound)
        have hm := integral_mono hint_JN
          ((integrable_const ((N : ℝ) * gStar)).add (hint_h.add (integrable_const Mh)))
          fun s₁ ↦ (ih s₁).trans_eq (add_assoc _ _ _)
        have hsum_int :
            (∫ s₁, ((N : ℝ) * gStar + (h s₁ + Mh))
              ∂(beliefKernel ν (s₀, φStar.act s₀))) =
            (N : ℝ) * gStar + (∫ s₁, h s₁ ∂(beliefKernel ν (s₀, φStar.act s₀))) + Mh := by
          have h1 := integral_add (integrable_const ((N : ℝ) * gStar))
            (hint_h.add (integrable_const Mh)) (μ := beliefKernel ν (s₀, φStar.act s₀))
          have h2 := integral_add hint_h (integrable_const Mh)
            (μ := beliefKernel ν (s₀, φStar.act s₀))
          simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at h1 h2
          linarith
        exact hm.trans_eq hsum_int
      have h1s := h1step_φStar s₀
      have hN1_g : ((N + 1 : ℕ) : ℝ) * gStar = (N : ℝ) * gStar + gStar := by
        push_cast; ring
      calc
        (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₀ (N + 1)).toReal
          = (beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
              ∫ s₁, (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
                φStar.toPolicy s₁ N).toReal ∂(beliefKernel ν (s₀, φStar.act s₀)) := hsucc_real
        _ ≤ (beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
              ((N : ℝ) * gStar + (∫ s₁, h s₁ ∂(beliefKernel ν (s₀, φStar.act s₀))) + Mh) :=
            add_le_add_right hint_ih _
        _ = (N : ℝ) * gStar + ((beliefStepCost P F G s₀ (φStar.act s₀)).toReal +
              ∫ s₁, h s₁ ∂(beliefKernel ν (s₀, φStar.act s₀))) + Mh := by ring
        _ = (N : ℝ) * gStar + (gStar + h s₀) + Mh := by rw [← h1s]
        _ = ((N + 1 : ℕ) : ℝ) * gStar + h s₀ + Mh := by rw [hN1_g]; ring
  have hNstep_φStar_upper : ∀ (N : ℕ) (s₀ : BeliefState X),
      (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
        φStar.toPolicy s₀ N).toReal ≤ (N : ℝ) * gStar + 2 * Mh := fun N s₀ ↦ by
    linarith [hNstep_φStar_tele N s₀, (abs_le.mp (hh_bound s₀)).2]
  have havg_φStar : ∀ s₀ : BeliefState X,
      averagePolicyCost (beliefKernel ν) (beliefStepCost P F G) φStar.toPolicy s₀ =
        ENNReal.ofReal gStar := by
    intro s₀
    rw [averagePolicyCost_def]
    have htend_real : Filter.Tendsto
        (fun N : ℕ ↦ (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
          φStar.toPolicy s₀ N / (N : ℝ≥0∞)).toReal)
        Filter.atTop (nhds gStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Filter.Tendsto (fun N : ℕ ↦ 2 * Mh / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_toReal :
          (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₀ N / (N : ℝ≥0∞)).toReal =
          (finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
            φStar.toPolicy s₀ N).toReal / (N : ℝ) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
      rw [hdiv_toReal, norm_norm, Real.norm_eq_abs, abs_le]
      have hlow := hNstep_φStar N s₀
      have hup := hNstep_φStar_upper N s₀
      have hhs0 := (abs_le.mp (hh_bound s₀)).1
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hN_pos]
        nlinarith [div_mul_cancel₀ (2 * Mh) hN_pos.ne']
      · rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]
        nlinarith [div_mul_cancel₀ (2 * Mh) hN_pos.ne']
    have htend_enn : Filter.Tendsto
        (fun N : ℕ ↦ finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
          φStar.toPolicy s₀ N / (N : ℝ≥0∞))
        Filter.atTop (nhds (ENNReal.ofReal gStar)) := by
      have h1' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
      refine h1'.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_ne : finiteHorizonPolicyCost (beliefKernel ν) (beliefStepCost P F G)
          φStar.toPolicy s₀ N / (N : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top
          (ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne (by
            rw [finiteHorizonPolicyCost_def]
            calc
              ∫⁻ ω, ∑ t ∈ Finset.range N, beliefStepCost P F G (ω t).1 (ω t).2
                  ∂(strategicMeasure (beliefKernel ν) φStar.toPolicy s₀)
                ≤ ∫⁻ _, ∑ _ ∈ Finset.range N, ENNReal.ofReal cbar
                    ∂(strategicMeasure (beliefKernel ν) φStar.toPolicy s₀) :=
                  lintegral_mono fun ω ↦ Finset.sum_le_sum fun t _ ↦
                    beliefStepCost_le_ofReal_of_bounded P hLC0 hF_bound G _ _
              _ = ENNReal.ofReal ((N : ℝ) * cbar) := by
                  simp [ENNReal.ofReal_mul (Nat.cast_nonneg N)]))
          hN_ne
      exact ENNReal.ofReal_toReal hdiv_ne
    exact htend_enn.limsup_eq
  -- Step 6: Optimality against every policy π via the Abelian inequality
  refine ⟨Kbar, kStar, φStar, hKbar1, hkStar_lt, fun _ ↦ rfl,
    ⟨fun x ↦ (kStar x : ℕ∞), fun _ _ ↦ rfl⟩, fun s₀ ↦ ?_⟩
  rw [havg_φStar s₀, optimalAverageCost_def]
  refine le_antisymm (le_iInf fun π ↦ ?_)
    ((iInf_le (fun π ↦ averagePolicyCost (beliefKernel ν) (beliefStepCost P F G) π s₀)
      φStar.toPolicy).trans_eq (havg_φStar s₀))
  by_cases htop : averagePolicyCost (beliefKernel ν) (beliefStepCost P F G) π s₀ = ⊤
  · simp [htop]
  · rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨γ₁, _, hγ₁_lt1, habel⟩ := abelian_discounted_le_average
      (beliefKernel ν) (measurable_beliefStepCost P hF G) hcbar0
      (beliefStepCost_le_ofReal_of_bounded P hLC0 hF_bound G) π s₀ hε
    have hev_γ : ∀ᶠ l : ℕ in Filter.atTop, γ₁ ≤ γl l := by
      have h1' := (Metric.tendsto_nhds.mp hγl_tendsto) ((1 - (γ₁ : ℝ)) / 2)
        (div_pos (sub_pos.mpr hγ₁_lt1) two_pos)
      filter_upwards [h1'] with l hl
      rw [Real.dist_eq, abs_lt] at hl
      rw [← NNReal.coe_le_coe]
      linarith
    have hV_lim : Filter.Tendsto
        (fun l : ℕ ↦ (1 - (γl l : ℝ)) *
          (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) s₀).toReal)
        Filter.atTop (nhds gStar) := by
      have hsplit :
          (fun l : ℕ ↦ (1 - (γl l : ℝ)) *
            (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) s₀).toReal) =
          fun l : ℕ ↦ (1 - (γl l : ℝ)) * (restartValue0 P ν F G (γl l)).toReal +
            (1 - (γl l : ℝ)) * hγ l s₀ := by
        ext l; dsimp only [hγ]; ring
      rw [hsplit]
      have h0 : Filter.Tendsto (fun l : ℕ ↦ (1 - (γl l : ℝ)) * hγ l s₀)
          Filter.atTop (nhds 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlim : Filter.Tendsto (fun l : ℕ ↦ |1 - (γl l : ℝ)| * Mh) Filter.atTop (nhds 0) := by
          have h1' : Filter.Tendsto (fun l : ℕ ↦ |1 - (γl l : ℝ)|) Filter.atTop (nhds |1 - 1|) :=
            (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hγl_tendsto)
          simpa using h1'.mul tendsto_const_nhds
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hlim
        rw [sub_zero, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hhγ_bound l s₀) (abs_nonneg _)
      simpa using hV0l_tendsto.add h0
    refine le_of_tendsto hV_lim ?_
    filter_upwards [hev_γ] with l hl
    have hle_Vπ :
        (1 - (γl l : ℝ)) *
          (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) (γl l) s₀).toReal ≤
        (1 - (γl l : ℝ)) *
          (discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) (γl l) π s₀).toReal := by
      refine mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono ?_ (iInf_le _ π))
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hγl_lt1 l))).le
      exact (discountedPolicyCost_le_ofReal_div_of_bounded P ν hLC0 hF_bound G
        (hγl_lt1 l) π s₀).trans_lt ENNReal.ofReal_lt_top |>.ne
    exact hle_Vπ.trans (habel (γl l) hl (hγl_lt1 l))

end VanishingDiscountAndAverageOpt

end Papers.arxiv_2608_10936
