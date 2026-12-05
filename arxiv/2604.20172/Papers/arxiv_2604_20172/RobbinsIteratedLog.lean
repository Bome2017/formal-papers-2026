module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.RobbinsRegret

/-!
# Eventual Iterated-Logarithm Regret and Pathwise Self-Normalized SLLN and LIL

Formalizes Section 4 (`Bounded_CR_content_revised.tex`, lines 182–187)
and Appendix A (`Bounded_CR_Appendix.tex`, lines 608–647) of `arXiv:2604.20172v3`: the
four-branch pathwise lower bound on
`ln W_n`, finiteness of large-drift excursions on `lilEvent` `\tilde{E}_0`, pathwise
self-normalized strong law `|S_n| / V_n → 0`, pathwise self-normalized upper law of the iterated
logarithm `limsup |S_n| / √(2 V_n ln ln V_n) ≤ 1`, eventual `(1 + o(1)) ln ln V_n` regret bound,
contrapositive wealth-explosion witness, and almost-sure stochastic supermartingale corollaries.

## Main declarations

* Four-branch log-wealth lower bound and large-drift linear growth:
  `log_robbinsMixtureWealth_four_branch_ge`, `log_robbinsMixtureWealth_ge_linear_of_largeDrift`,
  `robbinsMixture_regret_three_branch_linearized`.
* Pathwise consequences on `lilEvent`:
  `eventually_abs_partialDrift_le_medDrift_of_lilEvent`,
  `eventually_le_medDrift_or_smallDrift_of_lilEvent`,
  `tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent`,
  `eventually_abs_partialDrift_div_sqrt_two_mul_log_log_le_of_lilEvent`,
  `limsup_abs_partialDrift_div_sqrt_two_mul_log_log_le_one_of_lilEvent`,
  `eventually_robbinsMixture_regret_le_mul_log_log_of_lilEvent`,
  `limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent`.
* Contrapositive witness and stochastic almost-sure corollaries:
  `not_tendsto_or_lil_violated_implies_unbounded_robbinsMixtureWealth`,
  `ae_lilEvent_of_isTestSupermartingale_robbinsMixture`,
  `ae_slln_lil_and_regret_of_isTestSupermartingale_robbinsMixture`,
  `ae_slln_lil_and_regret_of_supermartingale_succ_robbinsMixture`,
  `exists_intended_path_mem_lilEvent_and_villeEvent`.

## Source correspondence (`arXiv:2604.20172`)

* `Bounded_CR_content_revised.tex` Section 4 (`\label{th:lilasregretV}`, lines 182–187):
  `eventually_abs_partialDrift_le_medDrift_of_lilEvent`,
  `tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent`,
  `limsup_abs_partialDrift_div_sqrt_two_mul_log_log_le_one_of_lilEvent`,
  `eventually_robbinsMixture_regret_le_mul_log_log_of_lilEvent`,
  `limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent`,
  `not_tendsto_or_lil_violated_implies_unbounded_robbinsMixtureWealth`, and
  `ae_lilEvent_of_isTestSupermartingale_robbinsMixture`.
* `Bounded_CR_Appendix.tex` Appendix A (`\label{app:proof_lilasregret}`, lines 608–647):
  `log_robbinsMixtureWealth_four_branch_ge`,
  `log_robbinsMixtureWealth_ge_linear_of_largeDrift`,
  `eventually_le_medDrift_or_smallDrift_of_lilEvent`, and
  `robbinsMixture_regret_three_branch_linearized`.

## Implementation notes

On `lilEvent`, `V_n → ∞` implies `V_n > e^e` eventually, so `ln ln V_n > 1` holds eventually
without logarithm totalization.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

/-! ### Pathwise lower bound `eq:lbonWn` on `ln W_n` -/

private lemma selfNorm_quad_identities {S V : ℝ} (hV : 0 < V) :
    S ^ 2 / ((4 / 3) * |S| + 2 * V) = (S ^ 2 / V) / ((4 / 3) * (|S| / V) + 2) ∧
      (1 / 2) * (S ^ 2 / ((4 / 3) * |S| + 2 * V)) =
        (V / 2) * ((S ^ 2 / V ^ 2) / ((4 / 3) * (|S| / V) + 2)) ∧
      |S| / sqrt ((4 / 3) * |S| + 2 * V) =
        (|S| / sqrt V) / sqrt ((4 / 3) * (|S| / V) + 2) := by
  have hS_nn : 0 ≤ |S| := abs_nonneg S
  have hr_nn : 0 ≤ |S| / V := div_nonneg hS_nn hV.le
  have hd1 : (4 / 3) * |S| + 2 * V ≠ 0 := by positivity
  have hd2 : (4 / 3) * (|S| / V) + 2 ≠ 0 := by positivity
  refine ⟨by field_simp [hV.ne', hd1, hd2], by field_simp [hV.ne', hd1, hd2], ?_⟩
  rw [div_div, ← sqrt_mul hV.le]
  congr 2
  field_simp [hV.ne']

/-- Four-branch pathwise lower bound on `ln (robbinsMixtureWealth X m₀ n)` obtained by combining
`lowerBoundOptimalLogWealth` with `robbinsMixture_regret_four_branch` and completing the square in
the medium-drift branch. -/
theorem log_robbinsMixtureWealth_four_branch_ge {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalInterior m₀ →
        (partialDrift X m₀ n ^ 2 / intrinsicVariance X m₀ n) /
            ((4 / 3) * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2) -
          log (8 / robbinsConstant) -
          log (log (14 * exp 1 * betaHigh m₀ /
            betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n))) -
          2 / betaLow m₀ ^ 2 - 1 -
          2 * log (log (log (14 * exp 1 * betaHigh m₀ /
            betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n)))) ≤
          log (robbinsMixtureWealth X m₀ n)) ∧
      (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalBoundary m₀ →
        (partialDrift X m₀ n ^ 2 / intrinsicVariance X m₀ n) /
            ((4 / 3) * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2) -
          1 / betaLow m₀ ^ 2 +
          log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)) ≤
          log (robbinsMixtureWealth X m₀ n)) ∧
      (0 < intrinsicVariance X m₀ n →
        sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n →
        ((|partialDrift X m₀ n| / sqrt (intrinsicVariance X m₀ n)) /
            sqrt ((4 / 3) * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2) - 1 / 2) ^ 2 -
          log (20 / 3) - 1 / 4 - log (4 / robbinsConstant) -
          log (log (14 * exp 1 /
            betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) -
          2 * log (log (log (14 * exp 1 /
            betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n))))) ≤
          log (robbinsMixtureWealth X m₀ n)) ∧
      (sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n| →
        (intrinsicVariance X m₀ n / 2) *
            ((partialDrift X m₀ n ^ 2 / intrinsicVariance X m₀ n ^ 2) /
              ((4 / 3) * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2)) -
          log 4 - log (log (6.6 * exp 1)) -
          log (log (log (6.6 * exp 1))) -
          2 * log (2 * betaHigh m₀ + 5 / betaLow m₀) ≤
          log (robbinsMixtureWealth X m₀ n)) := by
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  have hlb_opt := lowerBoundOptimalLogWealth hm0 hm1 hX
  obtain ⟨hb1, hb2, hb3, hb4⟩ := robbinsMixture_regret_four_branch hm0 hm1 hX
  have hV_of_lt : |S| < sqrt (2 * V) → 0 < V := fun hlt ↦ by
    by_contra hle
    have h0 : sqrt (2 * V) = 0 := sqrt_eq_zero_of_nonpos (by linarith [not_lt.mp hle])
    linarith [abs_nonneg S]
  refine ⟨fun hS hint ↦ ?_, fun hS hbdry ↦ ?_, fun hV hlo hhi ↦ ?_, fun hlo hgt ↦ ?_⟩
  · have hV := hV_of_lt hS
    have hid := (selfNorm_quad_identities (S := S) hV).1
    have hr := hb1 hS hint; rw [regret_def] at hr; linarith
  · have hV := hV_of_lt hS
    have hid := (selfNorm_quad_identities (S := S) hV).1
    have hr := hb2 hS hbdry; rw [regret_def] at hr; linarith
  · obtain ⟨_, _, hid3⟩ := selfNorm_quad_identities (S := S) hV
    set z : ℝ := (|S| / sqrt V) / sqrt ((4 / 3) * (|S| / V) + 2)
    have hS_pos : 0 < |S| := (sqrt_pos.mpr (by linarith)).trans_le hlo
    have hD_pos : 0 < sqrt ((4 / 3) * |S| + 2 * V) := sqrt_pos.mpr (by positivity)
    have hz_eq : |S| / sqrt ((4 / 3) * |S| + 2 * V) = z := hid3
    have hz_pos : 0 < z := hz_eq ▸ div_pos hS_pos hD_pos
    have hz_sq : S ^ 2 / ((4 / 3) * |S| + 2 * V) = z ^ 2 := by
      rw [← hz_eq, div_pow, sq_abs, sq_sqrt (by positivity)]
    have hlog_split : log (20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V))) =
        log (20 / 3) + log z := by
      rw [show 20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V)) =
        (20 / 3) * (|S| / sqrt ((4 / 3) * |S| + 2 * V)) by ring, hz_eq,
        log_mul (by norm_num) hz_pos.ne']
    have hlog_z : log z ≤ z - 1 := log_le_sub_one_of_pos hz_pos
    have hsq_id : (z - 1 / 2) ^ 2 - 1 / 4 = z ^ 2 - z := by ring
    have hr := hb3 hV hlo hhi; rw [regret_def, hlog_split] at hr
    linarith
  · have hS_pos : 0 < |S| :=
      (mul_nonneg (div_nonneg (betaLow_pos hm0 hm1).le (by norm_num))
        (intrinsicVariance_nonneg X m₀ n)).trans_lt hgt
    have hV : 0 < V :=
      (intrinsicVariance_nonneg X m₀ n).lt_of_ne' fun hV0 ↦
        (abs_pos.mp hS_pos) (partialDrift_eq_zero_of_intrinsicVariance_eq_zero hV0)
    have hid2 := (selfNorm_quad_identities (S := S) hV).2.1
    have hr := hb4 hlo hgt; rw [regret_def] at hr; linarith

/-- Linear-in-`V_n` lower bound on `ln (robbinsMixtureWealth X m₀ n)` whenever
`(β_l / 5) V_n < |S_n|`. -/
theorem log_robbinsMixtureWealth_ge_linear_of_largeDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hgt : (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) :
    (intrinsicVariance X m₀ n / 2) *
        (betaLow m₀ ^ 2 / (25 * (4 * betaLow m₀ / 15 + 2))) -
      log 4 - log (log (6.6 * exp 1)) -
      log (log (log (6.6 * exp 1))) -
      2 * log (2 * betaHigh m₀ + 5 / betaLow m₀) ≤
      log (robbinsMixtureWealth X m₀ n) := by
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  have hbl := betaLow_pos hm0 hm1
  have hS_pos : 0 < |S| :=
    (mul_nonneg (div_nonneg hbl.le (by norm_num)) (intrinsicVariance_nonneg X m₀ n)).trans_lt hgt
  have hV : 0 < V :=
    (intrinsicVariance_nonneg X m₀ n).lt_of_ne' fun hV0 ↦
      (abs_pos.mp hS_pos) (partialDrift_eq_zero_of_intrinsicVariance_eq_zero hV0)
  have hr_ge : betaLow m₀ / 5 ≤ |S| / V := (le_div_iff₀ hV).mpr hgt.le
  have hmono : (betaLow m₀ / 5) ^ 2 / ((4 / 3) * (betaLow m₀ / 5) + 2) ≤
      (|S| / V) ^ 2 / ((4 / 3) * (|S| / V) + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (|S| / V) ^ 2 * ((4 / 3) * (betaLow m₀ / 5) + 2) -
        (betaLow m₀ / 5) ^ 2 * ((4 / 3) * (|S| / V) + 2) =
        (|S| / V - betaLow m₀ / 5) *
          ((4 / 3) * (|S| / V) * (betaLow m₀ / 5) + 2 * (|S| / V + betaLow m₀ / 5)) := by ring
    have hpos : 0 ≤ (|S| / V - betaLow m₀ / 5) *
        ((4 / 3) * (|S| / V) * (betaLow m₀ / 5) + 2 * (|S| / V + betaLow m₀ / 5)) :=
      mul_nonneg (sub_nonneg.mpr hr_ge) (by positivity)
    linarith
  have halg1 : (betaLow m₀ / 5) ^ 2 / ((4 / 3) * (betaLow m₀ / 5) + 2) =
      betaLow m₀ ^ 2 / (25 * (4 * betaLow m₀ / 15 + 2)) := by field_simp; ring
  have halg2 : (|S| / V) ^ 2 = S ^ 2 / V ^ 2 := by rw [div_pow, sq_abs]
  rw [halg1, halg2] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ V / 2)
  have hid2 := (selfNorm_quad_identities (S := S) hV).2.1
  have hlb_opt := lowerBoundOptimalLogWealth hm0 hm1 hX
  have hr := robbinsMixture_regret_largeDrift hm0 hm1 hX hgt
  have h10 : 10 ≤ 5 / betaLow m₀ := (le_div_iff₀ hbl).mpr (by linarith [betaLow_le_half m₀])
  have hlog_pos : 0 < log (2 * betaHigh m₀ + 5 / betaLow m₀) :=
    log_pos (by linarith [betaHigh_pos hm0 hm1])
  rw [regret_def] at hr
  linarith

/-! ### Finiteness of Branch 4, self-normalized SLLN, upper LIL, and eventual regret -/

/-- On `lilEvent`, the large-drift inequality `(β_l / 5) V_n < |S_n|` occurs only finitely often:
eventually `|S_n| ≤ (β_l / 5) V_n`. -/
theorem eventually_abs_partialDrift_le_medDrift_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) :
    ∀ᶠ n in atTop, |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n := by
  obtain ⟨hV_top, hbdd⟩ := lilEvent_iff _ _ _ |>.mp hlil
  obtain ⟨M, hM⟩ := limsupBoundedEvent_iff_exists_forall_le.mp hbdd
  let C : ℝ := max M 1
  have hbl := betaLow_pos hm0 hm1
  set c₀ : ℝ := betaLow m₀ ^ 2 / (50 * (4 * betaLow m₀ / 15 + 2))
  have hc₀_pos : 0 < c₀ := by positivity
  let K₀ : ℝ := log 4 + log (log (6.6 * exp 1)) + log (log (log (6.6 * exp 1))) +
    2 * log (2 * betaHigh m₀ + 5 / betaLow m₀)
  filter_upwards [hV_top.eventually_gt_atTop ((log C + K₀) / c₀)] with n hn
  by_contra hgt
  have hlin := log_robbinsMixtureWealth_ge_linear_of_largeDrift hm0 hm1 (fun i _ ↦ hX i)
    (not_le.mp hgt)
  have hlogW : log (robbinsMixtureWealth X m₀ n) ≤ log C :=
    log_le_log (robbinsMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i) ((hM n).trans (le_max_left M 1))
  have hmul : log C + K₀ < c₀ * intrinsicVariance X m₀ n := by
    have := (div_lt_iff₀ hc₀_pos).mp hn; linarith
  have heq : (intrinsicVariance X m₀ n / 2) *
      (betaLow m₀ ^ 2 / (25 * (4 * betaLow m₀ / 15 + 2))) = c₀ * intrinsicVariance X m₀ n := by
    dsimp only [c₀]; field_simp; ring
  dsimp only [K₀] at hmul
  linarith

/-- On `lilEvent`, eventually only the first three drift regimes occur (`|S_n| < √(2 V_n)` or
`|S_n| ≤ (β_l / 5) V_n`). -/
theorem eventually_le_medDrift_or_smallDrift_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) :
    ∀ᶠ n in atTop, |partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) ∨
      |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n :=
  (eventually_abs_partialDrift_le_medDrift_of_lilEvent hm0 hm1 hX hlil).mono fun _ h ↦ Or.inr h

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * sqrt x := by
  have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  have h2 := log_sqrt hx.le
  linarith

private lemma subleading_iterLog_domination {m₀ V : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hV_big : max (exp (exp 1) + 1)
      (max (2 * (14 * exp 1 * betaHigh m₀ / betaLow m₀) ^ 2)
        (4 * (14 * exp 1 / betaLow m₀) ^ 2)) ≤ V) :
    0 < V ∧ 1 < log (log V) ∧
      log (log (14 * exp 1 * betaHigh m₀ / betaLow m₀ * sqrt (1 + V))) ≤ log (log V) ∧
      log (log (log (14 * exp 1 * betaHigh m₀ / betaLow m₀ * sqrt (1 + V)))) ≤
        2 * sqrt (log (log V)) ∧
      log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))) ≤ log (log V) ∧
      log (log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)))) ≤ 2 * sqrt (log (log V)) := by
  have hbl := betaLow_pos hm0 hm1
  have hbu := betaHigh_pos hm0 hm1
  have hV_ee : exp (exp 1) < V := by linarith [(le_max_left _ _).trans hV_big]
  have hV_pos : 0 < V := (exp_pos _).trans hV_ee
  have hV_ge1 : 1 ≤ V := by linarith [one_lt_exp_iff.mpr (exp_pos 1)]
  have hllV_gt1 : 1 < log (log V) :=
    one_lt_log_of_exp_one_lt ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hV_ee))
  have hlllV_le : log (log (log V)) ≤ 2 * sqrt (log (log V)) :=
    log_le_two_mul_sqrt (zero_lt_one.trans hllV_gt1)
  set K₁ : ℝ := 14 * exp 1 * betaHigh m₀ / betaLow m₀
  set K₃ : ℝ := 14 * exp 1 / betaLow m₀
  have hV_K₁ : 2 * K₁ ^ 2 ≤ V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hV_big
  have hV_K₃ : 4 * K₃ ^ 2 ≤ V :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hV_big
  have hA₁_gt : exp 1 < K₁ * sqrt (1 + V) := by
    have h1 : 7 * exp 1 ≤ K₁ := by
      dsimp only [K₁]; rw [le_div_iff₀ hbl]
      nlinarith [exp_pos 1, half_le_betaHigh m₀, (betaLow_le_left m₀).trans_lt hm1]
    have h2 : 1 ≤ sqrt (1 + V) := one_le_sqrt.mpr (by linarith)
    nlinarith [exp_pos 1]
  have hA₁_le : K₁ * sqrt (1 + V) ≤ V := by
    have hsq : (K₁ * sqrt (1 + V)) ^ 2 ≤ V ^ 2 := by
      rw [mul_pow, sq_sqrt (by linarith)]; nlinarith
    nlinarith [sqrt_nonneg (1 + V), ( show 0 < K₁ by positivity)]
  have hA₃_gt : exp 1 < K₃ * (1 + sqrt V) := by
    have h1 : 14 * exp 1 ≤ K₃ := (le_div_iff₀ hbl).mpr
      (mul_le_of_le_one_right (by positivity) ((betaLow_le_half m₀).trans (by norm_num)))
    nlinarith [exp_pos 1, sqrt_nonneg V]
  have hA₃_le : K₃ * (1 + sqrt V) ≤ V := by
    have h1 : 1 ≤ sqrt V := one_le_sqrt.mpr hV_ge1
    have hsq : (K₃ * (1 + sqrt V)) ^ 2 ≤ V ^ 2 := by
      have : (1 + sqrt V) ^ 2 ≤ 4 * V := by nlinarith [sq_sqrt hV_pos.le]
      rw [mul_pow]; nlinarith [sq_nonneg K₃]
    nlinarith [sqrt_nonneg V, (show 0 < K₃ by positivity)]
  obtain ⟨h1a, h1b⟩ := iterLog_mono hA₁_gt hA₁_le
  obtain ⟨h3a, h3b⟩ := iterLog_mono hA₃_gt hA₃_le
  exact ⟨hV_pos, hllV_gt1, h1a, h1b.trans hlllV_le, h3a, h3b.trans hlllV_le⟩

private lemma eventually_selfNorm_z_le_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      1 < log (log (intrinsicVariance X m₀ n)) ∧
        (|partialDrift X m₀ n| / sqrt (intrinsicVariance X m₀ n)) /
            sqrt ((4 / 3) * (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) + 2) ≤
          sqrt ((1 + δ) * log (log (intrinsicVariance X m₀ n))) := by
  obtain ⟨hV_top, hbdd⟩ := (lilEvent_iff _ _ _).mp hlil
  obtain ⟨M, hM⟩ := limsupBoundedEvent_iff_exists_forall_le.mp hbdd
  let C : ℝ := max M 1
  let B₁ : ℝ := log C + |log (8 / robbinsConstant)| + 2 / betaLow m₀ ^ 2 + 1
  let B₂ : ℝ := log C + 1 / betaLow m₀ ^ 2 +
    |log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2))|
  let B₃ : ℝ := log C + log (20 / 3) + 1 / 4 + |log (4 / robbinsConstant)|
  let B₀ : ℝ := max 0 (max B₁ (max B₂ B₃))
  have hB₀_nn : 0 ≤ B₀ := le_max_left _ _
  have hB₁_le : B₁ ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂_le : B₂ ≤ B₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB₃_le : B₃ ≤ B₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set η : ℝ := sqrt (1 + δ) - 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    rw [sub_pos]
    calc (1 : ℝ) = sqrt 1 := sqrt_one.symm
      _ < sqrt (1 + δ) := sqrt_lt_sqrt zero_le_one (by linarith)
  set T₀ : ℝ := max 1 ((B₀ + 5) / η)
  let V_thresh : ℝ := max (exp (exp (T₀ ^ 2)))
    (max (exp (exp 1) + 1)
      (max (2 * (14 * exp 1 * betaHigh m₀ / betaLow m₀) ^ 2)
        (4 * (14 * exp 1 / betaLow m₀) ^ 2)))
  filter_upwards [hV_top.eventually_ge_atTop V_thresh,
    eventually_abs_partialDrift_le_medDrift_of_lilEvent hm0 hm1 hX hlil] with n hVn hmed
  obtain ⟨hV_pos, hllV_gt1, h1a, h1b, h3a, h3b⟩ :=
    subleading_iterLog_domination hm0 hm1 ((le_max_right _ _).trans hVn)
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set L := log (log V)
  set z := (|S| / sqrt V) / sqrt ((4 / 3) * (|S| / V) + 2)
  have hz_nn : 0 ≤ z := div_nonneg (div_nonneg (abs_nonneg S) (sqrt_nonneg V)) (sqrt_nonneg _)
  have hlogW : log (robbinsMixtureWealth X m₀ n) ≤ log C :=
    log_le_log (robbinsMixtureWealth X m₀ n |> fun _ ↦
      robbinsMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i) ((hM n).trans (le_max_left M 1))
  have ht_ge : T₀ ≤ sqrt L := by
    have hV_ee : exp (exp (T₀ ^ 2)) ≤ V := (le_max_left _ _).trans hVn
    have hL_ge : T₀ ^ 2 ≤ L := by
      have h1 : exp (T₀ ^ 2) ≤ log V :=
        (log_exp (exp (T₀ ^ 2))).symm.trans_le (log_le_log (exp_pos _) hV_ee)
      exact (log_exp (T₀ ^ 2)).symm.trans_le (log_le_log (exp_pos _) h1)
    exact (sqrt_sq (le_max_left 1 _ |> zero_le_one.trans)).symm.trans_le (sqrt_le_sqrt hL_ge)
  obtain ⟨hlb1, hlb2, hlb3, _⟩ := log_robbinsMixtureWealth_four_branch_ge hm0 hm1 fun i _ ↦ hX i
  have hz_sq_eq : (S ^ 2 / V) / ((4 / 3) * (|S| / V) + 2) = z ^ 2 := by
    dsimp only [z]
    rw [div_pow, div_pow, sq_abs, sq_sqrt hV_pos.le, sq_sqrt (by positivity)]
  have hz_step : z ≤ 1 / 2 + sqrt (B₀ + L + 4 * sqrt L) := by
    rcases lt_or_ge (|S|) (sqrt (2 * V)) with hlt | hge
    · rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
        hint | hbdry
      · have hb := hlb1 hlt hint
        have hsq : z ^ 2 ≤ B₀ + L + 4 * sqrt L := by
          have := le_abs_self (log (8 / robbinsConstant))
          dsimp only [B₁] at hB₁_le; linarith
        exact (sqrt_sq hz_nn).symm.trans_le ((sqrt_le_sqrt hsq).trans (by linarith))
      · have hb := hlb2 hlt hbdry
        have hsq : z ^ 2 ≤ B₀ + L + 4 * sqrt L := by
          have := neg_abs_le (log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)))
          dsimp only [B₂] at hB₂_le; linarith [sqrt_nonneg L]
        exact (sqrt_sq hz_nn).symm.trans_le ((sqrt_le_sqrt hsq).trans (by linarith))
    · have hb := hlb3 hV_pos hge hmed
      have hsq : (z - 1 / 2) ^ 2 ≤ B₀ + L + 4 * sqrt L := by
        have := le_abs_self (log (4 / robbinsConstant))
        dsimp only [B₃] at hB₃_le; linarith
      have habs : z - 1 / 2 ≤ sqrt (B₀ + L + 4 * sqrt L) :=
        (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt hsq))
      linarith
  refine ⟨hllV_gt1, hz_step.trans ?_⟩
  set t := sqrt L
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht_ge
  have hηt : B₀ + 5 ≤ η * t := by
    have := (div_le_iff₀ hη_pos).mp ((le_max_right 1 _).trans ht_ge); linarith
  have hL_eq : L = t ^ 2 := (sq_sqrt (zero_lt_one.trans hllV_gt1).le).symm
  rw [sqrt_mul (by linarith), hL_eq, sqrt_sq (zero_le_one.trans ht1)]
  have htarget_pos : 0 ≤ sqrt (1 + δ) * t - 1 / 2 := by
    have : sqrt (1 + δ) * t = t + η * t := by dsimp only [η]; ring
    linarith
  have hsq_cmp : B₀ + t ^ 2 + 4 * t ≤ (sqrt (1 + δ) * t - 1 / 2) ^ 2 := by
    have hlin : t + B₀ + 4 ≤ sqrt (1 + δ) * t - 1 / 2 := by
      have : sqrt (1 + δ) * t = t + η * t := by dsimp only [η]; ring
      linarith
    have hsq1 : (t + B₀ + 4) ^ 2 ≤ (sqrt (1 + δ) * t - 1 / 2) ^ 2 :=
      sq_le_sq' (by linarith) hlin
    nlinarith
  have hrt := (sqrt_le_sqrt hsq_cmp).trans_eq (sqrt_sq htarget_pos)
  linarith

/-- Pathwise self-normalized strong law of large numbers on `lilEvent`:
`|S_n| / V_n → 0` as `n → ∞`. -/
theorem tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) :
    Tendsto (fun n ↦ |partialDrift X m₀ n| / intrinsicVariance X m₀ n) atTop (𝓝 0) := by
  obtain ⟨hV_top, _⟩ := (lilEvent_iff _ _ _).mp hlil
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (eventually_selfNorm_z_le_of_lilEvent hm0 hm1 hX hlil zero_lt_one).and
    ((eventually_abs_partialDrift_le_medDrift_of_lilEvent hm0 hm1 hX hlil).and
      (hV_top.eventually_gt_atTop ((16 / ε ^ 2) ^ 2 + exp 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hllV, hz_le⟩, hmed, hV_gt⟩ := hN n hn
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  have hV_e : exp 1 < V := by linarith [sq_nonneg (16 / ε ^ 2)]
  have hV_pos : 0 < V := (exp_pos 1).trans hV_e
  have hr_nn : 0 ≤ |S| / V := div_nonneg (abs_nonneg S) hV_pos.le
  have hr_le : |S| / V ≤ 1 := by
    have := betaLow_le_half m₀
    rw [div_le_iff₀ hV_pos]; nlinarith
  have hden_le : sqrt ((4 / 3) * (|S| / V) + 2) ≤ 2 := by
    have : (4 / 3) * (|S| / V) + 2 ≤ 2 ^ 2 := by linarith
    exact (sqrt_le_sqrt this).trans_eq (sqrt_sq zero_le_two)
  have hS_sqV : |S| / sqrt V ≤ 2 * sqrt (2 * log (log V)) := by
    have hmul := mul_le_mul hz_le hden_le (sqrt_nonneg _) (sqrt_nonneg _)
    rw [div_mul_cancel₀ _ (sqrt_pos.mpr (by positivity)).ne', show (1 : ℝ) + 1 = 2 by norm_num]
      at hmul
    linarith
  have hll_le : log (log V) ≤ 2 * sqrt V := by
    have h1 : log (log V) ≤ log V :=
      (log_le_sub_one_of_pos (zero_lt_one.trans (one_lt_log_of_exp_one_lt hV_e))).trans
        (by linarith)
    exact h1.trans (log_le_two_mul_sqrt hV_pos)
  have hr_sq : (|S| / V) ^ 2 ≤ 16 / sqrt V := by
    have h1 : (|S| / sqrt V) ^ 2 ≤ 8 * log (log V) := by
      have hsq := sq_le_sq' (by linarith [div_nonneg (abs_nonneg S) (sqrt_nonneg V)]) hS_sqV
      rw [mul_pow, sq_sqrt (by linarith)] at hsq; linarith
    have h2 : (|S| / V) ^ 2 = (|S| / sqrt V) ^ 2 / V := by
      rw [div_pow, div_pow, sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
    rw [h2, div_le_div_iff₀ hV_pos (sqrt_pos.mpr hV_pos)]
    have h3 : V = sqrt V * sqrt V := (mul_self_sqrt hV_pos.le).symm
    nlinarith [sqrt_pos.mpr hV_pos]
  have h16_lt : 16 / sqrt V < ε ^ 2 := by
    have hsqV_gt : 16 / ε ^ 2 < sqrt V :=
      (sqrt_sq (by positivity : 0 ≤ 16 / ε ^ 2)).symm.trans_lt
        (sqrt_lt_sqrt (sq_nonneg _) (by linarith [exp_pos 1]))
    rw [div_lt_iff₀ (sqrt_pos.mpr hV_pos)]
    have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hsqV_gt; linarith
  have hr_lt : |S| / V < ε := by
    have : (|S| / V) ^ 2 < ε ^ 2 := hr_sq.trans_lt h16_lt
    nlinarith
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]

private lemma limsup_ereal_le_of_eventually_le {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ c + ε) :
    Filter.limsup (fun n ↦ (f n : EReal)) atTop ≤ (c : EReal) := by
  have hle : ∀ ε > 0, Filter.limsup (fun n ↦ (f n : EReal)) atTop ≤ ((c + ε : ℝ) : EReal) :=
    fun ε hε ↦ Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
      ((h ε hε).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)
  induction hL : Filter.limsup (fun n ↦ (f n : EReal)) atTop using EReal.rec with
  | bot => exact bot_le
  | top =>
    have := hle 1 zero_lt_one; rw [hL] at this
    exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hgt ↦ ?_)
    have := hle ((r - c) / 2) (by linarith); rw [hL, EReal.coe_le_coe_iff] at this; linarith

/-- Pathwise self-normalized upper law of the iterated logarithm (`∀ ε > 0` eventual form) on
`lilEvent`. -/
theorem eventually_abs_partialDrift_div_sqrt_two_mul_log_log_le_of_lilEvent {X : ℕ → ℝ}
    {m₀ ε : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      |partialDrift X m₀ n| /
        sqrt (2 * intrinsicVariance X m₀ n * log (log (intrinsicVariance X m₀ n))) ≤ 1 + ε := by
  have hslln := tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent hm0 hm1 hX hlil
  have hr_small : ∀ᶠ n in atTop,
      |partialDrift X m₀ n| / intrinsicVariance X m₀ n < (3 / 2) * ε :=
    (tendsto_order.mp hslln).2 ((3 / 2) * ε) (by positivity)
  filter_upwards [eventually_selfNorm_z_le_of_lilEvent hm0 hm1 hX hlil hε, hr_small,
    hlil.1.eventually_gt_atTop 1] with n ⟨hllV, hz_le⟩ hr_lt hV1
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set L := log (log V)
  have hV_pos : 0 < V := zero_lt_one.trans hV1
  have hL_pos : 0 < L := zero_lt_one.trans hllV
  have hfac_le : sqrt (((4 / 3) * (|S| / V) + 2) / 2) ≤ sqrt (1 + ε) :=
    sqrt_le_sqrt (by linarith)
  have hz_div : ((|S| / sqrt V) / sqrt ((4 / 3) * (|S| / V) + 2)) / sqrt L ≤ sqrt (1 + ε) := by
    rw [div_le_iff₀ (sqrt_pos.mpr hL_pos), ← sqrt_mul (by linarith)]; exact hz_le
  have hprod := mul_le_mul hz_div hfac_le (sqrt_nonneg _) (sqrt_nonneg _)
  rw [mul_self_sqrt (by positivity)] at hprod
  have hlhs_eq : |S| / sqrt (2 * V * L) =
      (((|S| / sqrt V) / sqrt ((4 / 3) * (|S| / V) + 2)) / sqrt L) *
        sqrt (((4 / 3) * (|S| / V) + 2) / 2) := by
    have hd_pos : 0 < (4 / 3) * (|S| / V) + 2 := by
      have := div_nonneg (abs_nonneg S) hV_pos.le; positivity
    rw [sqrt_div hd_pos.le, mul_comm (2 : ℝ) V, mul_assoc V 2 L, sqrt_mul hV_pos.le,
      sqrt_mul zero_le_two]
    field_simp [(sqrt_pos.mpr hV_pos).ne', (sqrt_pos.mpr hL_pos).ne',
      (sqrt_pos.mpr hd_pos).ne', (sqrt_pos.mpr zero_lt_two).ne']
  rwa [hlhs_eq]

/-- Pathwise self-normalized upper law of the iterated logarithm (`EReal` `limsup ≤ 1` form) on
`lilEvent`. -/
theorem limsup_abs_partialDrift_div_sqrt_two_mul_log_log_le_one_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) :
    Filter.limsup
        (fun n ↦ ((|partialDrift X m₀ n| /
          sqrt (2 * intrinsicVariance X m₀ n *
            log (log (intrinsicVariance X m₀ n))) : ℝ) : EReal))
        atTop ≤ 1 :=
  limsup_ereal_le_of_eventually_le fun ε hε ↦
    eventually_abs_partialDrift_div_sqrt_two_mul_log_log_le_of_lilEvent (ε := ε)
      hm0 hm1 hX hlil hε

/-- Three-branch linearized regret upper bound obtained via `1 + ln x ≤ x` in the medium-drift
branch. -/
theorem robbinsMixture_regret_three_branch_linearized {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalInterior m₀ →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          2 / betaLow m₀ ^ 2 + 1 + log (8 / robbinsConstant) +
            log (log (14 * exp 1 * betaHigh m₀ /
              betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n))) +
            2 * log (log (log (14 * exp 1 * betaHigh m₀ /
              betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n))))) ∧
      (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalBoundary m₀ →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          1 / betaLow m₀ ^ 2 -
            log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2))) ∧
      (0 < intrinsicVariance X m₀ n →
        sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          log (4 / robbinsConstant) +
            log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) +
            20 * |partialDrift X m₀ n| /
              (3 * sqrt ((4 / 3) * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n)) +
            2 * log (log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))))) := by
  obtain ⟨hb1, hb2, hb3, _⟩ := robbinsMixture_regret_four_branch hm0 hm1 hX
  refine ⟨hb1, hb2, fun hV hlo hhi ↦ ?_⟩
  have hS_pos : 0 < |partialDrift X m₀ n| := (sqrt_pos.mpr (by linarith)).trans_le hlo
  have hD_pos : 0 < sqrt ((4 / 3) * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n) :=
    sqrt_pos.mpr (by positivity)
  have hlog := log_le_sub_one_of_pos (div_pos (mul_pos (by norm_num : (0 : ℝ) < 20) hS_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 3) hD_pos))
  linarith [hb3 hV hlo hhi]

/-- Eventual `(1 + ε) ln ln V_n` pathwise regret bound on `lilEvent` for `robbinsMixtureWealth`. -/
theorem eventually_robbinsMixture_regret_le_mul_log_log_of_lilEvent {X : ℕ → ℝ} {m₀ ε : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      regret (robbinsMixtureWealth X m₀) X m₀ n ≤
        (1 + ε) * log (log (intrinsicVariance X m₀ n)) := by
  let C₁ : ℝ := 2 / betaLow m₀ ^ 2 + 1 + |log (8 / robbinsConstant)|
  let C₂ : ℝ := 1 / betaLow m₀ ^ 2 +
    |log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2))|
  let C₃ : ℝ := |log (4 / robbinsConstant)|
  let C₀ : ℝ := max C₁ (max C₂ C₃)
  have hC₁_le : C₁ ≤ C₀ := le_max_left _ _
  have hC₂_le : C₂ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃_le : C₃ ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  set T₁ : ℝ := max 1 ((|C₀| + 19) / ε)
  let V_thresh : ℝ := max (exp (exp (T₁ ^ 2)))
    (max (exp (exp 1) + 1)
      (max (2 * (14 * exp 1 * betaHigh m₀ / betaLow m₀) ^ 2)
        (4 * (14 * exp 1 / betaLow m₀) ^ 2)))
  filter_upwards [hlil.1.eventually_ge_atTop V_thresh,
    eventually_abs_partialDrift_le_medDrift_of_lilEvent hm0 hm1 hX hlil,
    eventually_selfNorm_z_le_of_lilEvent hm0 hm1 hX hlil zero_lt_one] with n hVn hmed ⟨_, hz_le⟩
  obtain ⟨hV_pos, hllV_gt1, h1a, h1b, h3a, h3b⟩ :=
    subleading_iterLog_domination hm0 hm1 ((le_max_right _ _).trans hVn)
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set L := log (log V)
  set t := sqrt L
  have ht_ge : T₁ ≤ t := by
    have hV_ee : exp (exp (T₁ ^ 2)) ≤ V := (le_max_left _ _).trans hVn
    have hL_ge : T₁ ^ 2 ≤ L := by
      have h1 : exp (T₁ ^ 2) ≤ log V :=
        (log_exp (exp (T₁ ^ 2))).symm.trans_le (log_le_log (exp_pos _) hV_ee)
      exact (log_exp (T₁ ^ 2)).symm.trans_le (log_le_log (exp_pos _) h1)
    exact (sqrt_sq ((le_max_left 1 _).trans' zero_le_one)).symm.trans_le (sqrt_le_sqrt hL_ge)
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht_ge
  have hεt : |C₀| + 19 ≤ ε * t := by
    have := (div_le_iff₀ hε).mp ((le_max_right 1 _).trans ht_ge); linarith
  have hsub_le : C₀ + 18 * t ≤ ε * L := by
    have hL_eq : L = t ^ 2 := (sq_sqrt (zero_lt_one.trans hllV_gt1).le).symm
    calc C₀ + 18 * t ≤ |C₀| + 18 * t := by linarith [le_abs_self C₀]
      _ ≤ (|C₀| + 19) * t := by nlinarith [abs_nonneg C₀]
      _ ≤ (ε * t) * t := mul_le_mul_of_nonneg_right hεt (by linarith)
      _ = ε * L := by rw [hL_eq]; ring
  obtain ⟨hb1, hb2, hb3⟩ := robbinsMixture_regret_three_branch_linearized hm0 hm1 fun i _ ↦ hX i
  rcases lt_or_ge (|S|) (sqrt (2 * V)) with hlt | hge
  · rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
      hint | hbdry
    · have hr := hb1 hlt hint
      have := le_abs_self (log (8 / robbinsConstant))
      dsimp only [C₁, t] at *; linarith [zero_lt_one.trans hllV_gt1]
    · have hr := hb2 hlt hbdry
      have := neg_abs_le (log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)))
      dsimp only [C₂, t] at *; linarith [zero_lt_one.trans hllV_gt1]
  · have hr := hb3 hV_pos hge hmed
    have hid3 := (selfNorm_quad_identities (S := S) hV_pos).2.2
    have hlin_z : 20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V)) ≤ 14 * t := by
      have hz2 : |S| / sqrt ((4 / 3) * |S| + 2 * V) ≤ sqrt 2 * t := by
        rw [hid3]
        exact hz_le.trans_eq (by rw [show (1 : ℝ) + 1 = 2 by norm_num, sqrt_mul zero_le_two])
      have hsq2 : sqrt 2 ≤ 2 := by
        have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
        exact (sqrt_le_sqrt this).trans_eq (sqrt_sq zero_le_two)
      have hmul : (20 / 3) * (|S| / sqrt ((4 / 3) * |S| + 2 * V)) ≤ (20 / 3) * (2 * t) :=
        mul_le_mul_of_nonneg_left (hz2.trans (mul_le_mul_of_nonneg_right hsq2 (by positivity)))
          (by norm_num)
      linarith [show 20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V)) =
        (20 / 3) * (|S| / sqrt ((4 / 3) * |S| + 2 * V)) by ring]
    have := le_abs_self (log (4 / robbinsConstant))
    dsimp only [C₃, t] at *; linarith

/-- Asymptotic `limsup` form `limsup R_n / ln ln V_n ≤ 1` on `lilEvent` for
`robbinsMixtureWealth`. -/
theorem limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀) :
    Filter.limsup
        (fun n ↦ ((regret (robbinsMixtureWealth X m₀) X m₀ n /
          log (log (intrinsicVariance X m₀ n)) : ℝ) : EReal))
        atTop ≤ 1 := by
  refine limsup_ereal_le_of_eventually_le fun ε hε ↦ ?_
  filter_upwards [eventually_robbinsMixture_regret_le_mul_log_log_of_lilEvent hm0 hm1 hX hlil hε,
    hlil.1.eventually_gt_atTop (exp (exp 1))] with n hreg hV_ee
  have hlogV : exp 1 < log (intrinsicVariance X m₀ n) :=
    (log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hV_ee)
  have hllV : 1 < log (log (intrinsicVariance X m₀ n)) :=
    (log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1) hlogV)
  exact (div_le_iff₀ (zero_lt_one.trans hllV)).mpr hreg

/-! ### Contrapositive wealth-explosion witness and stochastic measure-1 corollaries -/

/-- Deterministic witness contrapositive: along any `[0, 1]`-valued path with `V_n → ∞`, if either
the self-normalized SLLN fails, the self-normalized upper LIL fails, or the eventual `ln ln V_n`
regret bound fails, then `robbinsMixtureWealth X m₀` explodes (`limsup = ∞`). -/
theorem not_tendsto_or_lil_violated_implies_unbounded_robbinsMixtureWealth {X : ℕ → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : Tendsto (intrinsicVariance X m₀) atTop atTop)
    (hviol :
      ¬ Tendsto (fun n ↦ |partialDrift X m₀ n| / intrinsicVariance X m₀ n) atTop (𝓝 0) ∨
        (1 : EReal) <
          Filter.limsup
            (fun n ↦ ((|partialDrift X m₀ n| /
              sqrt (2 * intrinsicVariance X m₀ n *
                log (log (intrinsicVariance X m₀ n))) : ℝ) : EReal))
            atTop ∨
        (1 : EReal) <
          Filter.limsup
            (fun n ↦ ((regret (robbinsMixtureWealth X m₀) X m₀ n /
              log (log (intrinsicVariance X m₀ n)) : ℝ) : EReal))
            atTop) :
    ¬ limsupBoundedEvent (robbinsMixtureWealth X m₀) ∧
      Filter.limsup (fun n ↦ ENNReal.ofReal (robbinsMixtureWealth X m₀ n)) atTop = ⊤ := by
  have hnot : ¬ limsupBoundedEvent (robbinsMixtureWealth X m₀) := fun hbdd ↦ by
    have hlil : lilEvent (robbinsMixtureWealth X m₀) X m₀ := ⟨hV, hbdd⟩
    rcases hviol with hslln | hlil_s | hlil_r
    · exact hslln (tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent hm0 hm1 hX hlil)
    · exact not_le_of_gt hlil_s
        (limsup_abs_partialDrift_div_sqrt_two_mul_log_log_le_one_of_lilEvent hm0 hm1 hX hlil)
    · exact not_le_of_gt hlil_r
        (limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent hm0 hm1 hX hlil)
  exact ⟨hnot, not_limsupBoundedEvent_iff_limsup_ennreal_eq_top.mp hnot⟩

private lemma prob_eq_one_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hae : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  have hc : P sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = P (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P s + P sᶜ := measure_union_le s sᶜ
    _ = P s := by rw [hc, add_zero]

/-- Whenever `robbinsMixtureWealth` forms a test supermartingale under `P` and `V_n → ∞` `P`-almost
surely, `lilEvent` holds `P`-almost surely and has `P`-measure `1`. -/
theorem ae_lilEvent_of_isTestSupermartingale_robbinsMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hW : IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P)
    (hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop) :
    (∀ᵐ ω ∂P, lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀) ∧
      P {ω | lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀} = 1 := by
  have hae : ∀ᵐ ω ∂P, lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀ :=
    (hV.and (ae_limsupBoundedEvent_of_supermartingale hW.supermartingale hW.ae_nonneg)).mono
      fun _ h ↦ h
  exact ⟨hae, prob_eq_one_of_ae hae⟩

/-- Almost-sure self-normalized SLLN, upper LIL, and asymptotic `ln ln V_n` regret bound under any
probability measure `P` making `robbinsMixtureWealth` a test supermartingale with `V_n → ∞` a.s. -/
theorem ae_slln_lil_and_regret_of_isTestSupermartingale_robbinsMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P)
    (hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop) :
    P {ω | lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀} = 1 ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ |partialDrift (fun i ↦ X i ω) m₀ n| /
          intrinsicVariance (fun i ↦ X i ω) m₀ n) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((|partialDrift (fun i ↦ X i ω) m₀ n| /
            sqrt (2 * intrinsicVariance (fun i ↦ X i ω) m₀ n *
              log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n))) : ℝ) : EReal))
          atTop ≤ 1) ∧
      (∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((regret (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀ n /
            log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) : ℝ) : EReal))
          atTop ≤ 1) := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  obtain ⟨hae_lil, hP1⟩ := ae_lilEvent_of_isTestSupermartingale_robbinsMixture hW hV
  have hcomb := hae_X.and hae_lil
  exact ⟨hP1,
    hcomb.mono fun ω ⟨hXω, hlil⟩ ↦
      tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent hm0 hm1 hXω hlil,
    hcomb.mono fun ω ⟨hXω, hlil⟩ ↦
      limsup_abs_partialDrift_div_sqrt_two_mul_log_log_le_one_of_lilEvent hm0 hm1 hXω hlil,
    hcomb.mono fun ω ⟨hXω, hlil⟩ ↦
      limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent hm0 hm1 hXω hlil⟩

/-- Almost-sure self-normalized SLLN, upper LIL, and asymptotic `ln ln V_n` regret bound assuming
only that the `[0, 1]`-supported data make `(W_n)_{n ≥ 1}` a supermartingale and `V_n → ∞` a.s. -/
theorem ae_slln_lil_and_regret_of_supermartingale_succ_robbinsMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ' : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : Supermartingale (fun k ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ (k + 1)) ℱ' P)
    (hV : ∀ᵐ ω ∂P, Tendsto (intrinsicVariance (fun i ↦ X i ω) m₀) atTop atTop) :
    P {ω | lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀} = 1 ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ |partialDrift (fun i ↦ X i ω) m₀ n| /
          intrinsicVariance (fun i ↦ X i ω) m₀ n) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((|partialDrift (fun i ↦ X i ω) m₀ n| /
            sqrt (2 * intrinsicVariance (fun i ↦ X i ω) m₀ n *
              log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n))) : ℝ) : EReal))
          atTop ≤ 1) ∧
      (∀ᵐ ω ∂P,
        Filter.limsup
          (fun n ↦ ((regret (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀ n /
            log (log (intrinsicVariance (fun i ↦ X i ω) m₀ n)) : ℝ) : EReal))
          atTop ≤ 1) := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  have hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] fun ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n := fun n _ ↦
    hae_X.mono fun ω hXω ↦ (robbinsMixtureWealth_pos hm0 hm1 fun i _ ↦ hXω i).le
  have hae_lil : ∀ᵐ ω ∂P,
      lilEvent (robbinsMixtureWealth (fun i ↦ X i ω) m₀) (fun i ↦ X i ω) m₀ :=
    (hV.and (ae_limsupBoundedEvent_of_supermartingale_succ hW hnn)).mono fun _ h ↦ h
  have hcomb := hae_X.and hae_lil
  exact ⟨prob_eq_one_of_ae hae_lil,
    hcomb.mono fun ω ⟨hXω, hlil⟩ ↦
      tendsto_abs_partialDrift_div_intrinsicVariance_of_lilEvent hm0 hm1 hXω hlil,
    hcomb.mono fun ω ⟨hXω, hlil⟩ ↦
      limsup_abs_partialDrift_div_sqrt_two_mul_log_log_le_one_of_lilEvent hm0 hm1 hXω hlil,
    hcomb.mono fun ω ⟨hXω, hlil⟩ ↦
      limsup_robbinsMixture_regret_div_log_log_le_one_of_lilEvent hm0 hm1 hXω hlil⟩

/-- Joint intended-domain non-vacuity check: the alternating `{0, 1}` sequence `X_i = 1_{2 ∣ i}` at
`m₀ = 1 / 2` takes values in `[0, 1]`, has `V_n = n / 4 → ∞`, and satisfies both `villeEvent` at
`α = 1` and `lilEvent` simultaneously for `robbinsMixtureWealth`. -/
theorem exists_intended_path_mem_lilEvent_and_villeEvent :
    ∃ (X : ℕ → ℝ) (m₀ : ℝ),
      0 < m₀ ∧ m₀ < 1 ∧ (∀ i, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, intrinsicVariance X m₀ n = (n : ℝ) / 4) ∧
      villeEvent (robbinsMixtureWealth X m₀) 1 ∧
      lilEvent (robbinsMixtureWealth X m₀) X m₀ := by
  let X : ℕ → ℝ := fun i ↦ if i % 2 = 0 then 1 else 0
  have hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [X]; split_ifs <;> constructor <;> norm_num
  have hV_eq : ∀ n, intrinsicVariance X (1 / 2) n = (n : ℝ) / 4 := fun n ↦ by
    have hsq : ∀ i, (X i - 1 / 2) ^ 2 = 1 / 4 := fun i ↦ by
      dsimp only [X]; split_ifs <;> norm_num
    rw [intrinsicVariance_def]
    simp_rw [hsq]
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hV_top : Tendsto (intrinsicVariance X (1 / 2)) atTop atTop := by
    rw [show intrinsicVariance X (1 / 2) = fun n : ℕ ↦ (n : ℝ) / 4 from funext hV_eq]
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hw_le : ∀ n, robbinsMixtureWealth X (1 / 2) n ≤ 1 :=
    robbinsMixtureWealth_antithetic_le_one hX fun j ↦ by
      have h0 : (2 * j) % 2 = 0 := by omega
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      simp [X, h0, h1]; norm_num
  have hv_rob : villeEvent (robbinsMixtureWealth X (1 / 2)) 1 := fun n _ ↦
    (hw_le n).trans (by norm_num)
  have hbdd_rob : limsupBoundedEvent (robbinsMixtureWealth X (1 / 2)) :=
    limsupBoundedEvent_iff_exists_forall_le.mpr ⟨1, hw_le⟩
  have hlil_rob : lilEvent (robbinsMixtureWealth X (1 / 2)) X (1 / 2) := ⟨hV_top, hbdd_rob⟩
  exact ⟨X, 1 / 2, by norm_num, by norm_num, hX, hV_eq, hv_rob, hlil_rob⟩


end Papers.arxiv_2604_20172
