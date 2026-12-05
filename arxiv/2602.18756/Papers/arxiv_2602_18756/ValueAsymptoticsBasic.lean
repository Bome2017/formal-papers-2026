module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.EVTQuantiles
public import Papers.arxiv_2602_18756.RecursionsBasic

/-!
# Deterministic Stochastic Approximation Lemmas and Counterexample

Deterministic 1D stochastic-approximation (SA) convergence criteria (`tendsto_of_trapped_sa_drift`
and `tendsto_of_linear_sa`) together with the divergence counterexample to the unguarded
deterministic SA lemma (`lem:det-SA`) for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.detSACounterSeq`, `Papers.arxiv_2602_18756.det_sa_counterexample`:
  explicit divergence witness for `x_{n+1} = x_n + (1 / n) * (-x_n ^ 3)` with `x_1 = 2`.
- `Papers.arxiv_2602_18756.tendsto_of_trapped_sa_drift`: sharp bounded/trapped deterministic SA
  convergence criterion.
- `Papers.arxiv_2602_18756.tendsto_of_linear_sa`: linear-contraction deterministic SA convergence
  lemma requiring no prior boundedness.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

/-- Counterexample sequence for `lem:det-SA`: `x_0 = 0`, `x_1 = 2`, and
`x_{n + 1} = x_n + (1 / n) * (-x_n ^ 3)` for `n ≥ 1`. -/
noncomputable def detSACounterSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
      detSACounterSeq (n + 1) + (1 / ((n + 1 : ℕ) : ℝ)) * (-(detSACounterSeq (n + 1)) ^ 3)

@[simp]
theorem detSACounterSeq_zero : detSACounterSeq 0 = 0 := by rfl

@[simp]
theorem detSACounterSeq_one : detSACounterSeq 1 = 2 := by rfl

theorem detSACounterSeq_succ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    detSACounterSeq (n + 1) = detSACounterSeq n + (1 / (n : ℝ)) * (-(detSACounterSeq n) ^ 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

private theorem two_mul_le_two_pow_two_pow : ∀ n : ℕ, 2 ≤ n → 2 * n ≤ 2 ^ (2 ^ (n - 1))
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => by norm_num
  | n + 3, _ => by
      have ih := two_mul_le_two_pow_two_pow (n + 2) (by omega)
      have h1 : 2 * (n + 3) ≤ 4 * (n + 2) := by omega
      have h2 : 4 * (n + 2) ≤ (2 * (n + 2)) * (2 * (n + 2)) := by nlinarith
      have h3 : (2 * (n + 2)) * (2 * (n + 2)) ≤ (2 ^ (2 ^ (n + 1))) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul ih ih
      have h4 : (2 ^ (2 ^ (n + 1))) ^ 2 = 2 ^ (2 ^ (n + 2)) := by
        rw [← pow_mul, mul_two, ← two_mul, ← pow_succ']
      exact h1.trans (h2.trans (h3.trans_eq h4))

theorem det_sa_counterexample :
    Continuous (fun x : ℝ ↦ -x ^ 3) ∧
    StrictAnti (fun x : ℝ ↦ -x ^ 3) ∧
    ((fun x : ℝ ↦ -x ^ 3) 0 = 0) ∧
    detSACounterSeq 2 = -6 ∧
    detSACounterSeq 3 = 102 ∧
    (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (2 ^ (n - 1)) ≤ |detSACounterSeq n|) ∧
    ¬ Tendsto detSACounterSeq atTop (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ -x ^ 3) := by fun_prop
  have hanti : StrictAnti (fun x : ℝ ↦ -x ^ 3) :=
    fun _ _ hab ↦ neg_lt_neg ((by decide : Odd 3).strictMono_pow hab)
  have hroot : (fun x : ℝ ↦ -x ^ 3) 0 = 0 := by norm_num
  have h2 : detSACounterSeq 2 = -6 := by
    rw [detSACounterSeq_succ_of_pos (by omega), detSACounterSeq_one]
    norm_num
  have h3 : detSACounterSeq 3 = 102 := by
    rw [detSACounterSeq_succ_of_pos (by omega), h2]
    norm_num
  have hgrow : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (2 ^ (n - 1)) ≤ |detSACounterSeq n| := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        rw [detSACounterSeq_one]
        norm_num
    | succ k hk ih =>
        rcases eq_or_lt_of_le hk with rfl | hk2
        · rw [h2]
          norm_num
        · rw [detSACounterSeq_succ_of_pos hk]
          have hfact :
              detSACounterSeq k + (1 / (k : ℝ)) * (-(detSACounterSeq k) ^ 3) =
                detSACounterSeq k * (1 - (detSACounterSeq k) ^ 2 / k) := by
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp [hk0]
            ring
          rw [hfact, abs_mul]
          have h2k : (2 : ℝ) * k ≤ (2 : ℝ) ^ (2 ^ (k - 1)) := by
            exact_mod_cast two_mul_le_two_pow_two_pow k (by omega)
          have hak_ge_2k : (2 : ℝ) * k ≤ |detSACounterSeq k| := h2k.trans ih
          have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          have hak_ge4 : 4 ≤ |detSACounterSeq k| := by linarith
          have hk_pos : (0 : ℝ) < k := by positivity
          have hdiv : 2 ≤ |detSACounterSeq k| / k := (le_div_iff₀ hk_pos).mpr (by linarith)
          have hsq : 2 * |detSACounterSeq k| ≤ |detSACounterSeq k| ^ 2 / k := by
            have h1 := mul_le_mul_of_nonneg_left hdiv (abs_nonneg (detSACounterSeq k))
            rw [sq, mul_div_assoc]
            linarith
          have hsub : |detSACounterSeq k| ≤ |detSACounterSeq k| ^ 2 / k - 1 := by linarith
          have habs_sub :
              |detSACounterSeq k| ≤ |1 - (detSACounterSeq k) ^ 2 / k| := by
            calc
              |detSACounterSeq k| ≤ (detSACounterSeq k) ^ 2 / k - 1 := by
                rwa [← sq_abs (detSACounterSeq k)]
              _ = |(detSACounterSeq k) ^ 2 / k - 1| := by
                rw [abs_of_nonneg]; rw [← sq_abs]; linarith
              _ = |1 - (detSACounterSeq k) ^ 2 / k| := by rw [abs_sub_comm]
          calc
            (2 : ℝ) ^ (2 ^ (k + 1 - 1))
              = ((2 : ℝ) ^ (2 ^ (k - 1))) ^ 2 := by
                have hk_sub : k + 1 - 1 = k - 1 + 1 := by omega
                rw [hk_sub, pow_succ, pow_mul]
            _ ≤ |detSACounterSeq k| ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
            _ = |detSACounterSeq k| * |detSACounterSeq k| := sq _
            _ ≤ |detSACounterSeq k| * |1 - (detSACounterSeq k) ^ 2 / k| :=
                mul_le_mul_of_nonneg_left habs_sub (abs_nonneg _)
  have hndiv : ¬ Tendsto detSACounterSeq atTop (𝓝 0) := by
    intro hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
    have hlt : |detSACounterSeq (max N 1)| < 1 := by
      simpa [Real.dist_eq] using hN (max N 1) (le_max_left _ _)
    have hge : (2 : ℝ) ≤ |detSACounterSeq (max N 1)| := by
      have h1 := hgrow (max N 1) (le_max_right _ _)
      have hpos : 1 ≤ 2 ^ (max N 1 - 1) := Nat.one_le_two_pow
      have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (max N 1 - 1)) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpos
      exact hpow1.trans h1
    linarith
  exact ⟨hcont, hanti, hroot, h2, h3, hgrow, hndiv⟩

private theorem log_div_le_sum_Ico_inv (N : ℕ) (hN : 1 ≤ N) :
    ∀ m : ℕ, Real.log (((N + m : ℕ) : ℝ) / N) ≤ ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹
  | 0 => by simp
  | m + 1 => by
      have ih := log_div_le_sum_Ico_inv N hN m
      have hNm_pos : (0 : ℝ) < (N + m : ℕ) := by positivity
      have hN_pos : (0 : ℝ) < N := by positivity
      have hNm1_pos : (0 : ℝ) < (N + (m + 1) : ℕ) := by positivity
      have hlog_step :
          Real.log (((N + (m + 1) : ℕ) : ℝ) / (N + m : ℕ)) ≤ ((N + m : ℕ) : ℝ)⁻¹ := by
        have hpos : 0 < ((N + (m + 1) : ℕ) : ℝ) / (N + m : ℕ) := div_pos hNm1_pos hNm_pos
        have h1 := Real.log_le_sub_one_of_pos hpos
        have hcalc : ((N + (m + 1) : ℕ) : ℝ) / (N + m : ℕ) - 1 = ((N + m : ℕ) : ℝ)⁻¹ := by
          push_cast
          field_simp [hNm_pos.ne']
          ring
        linarith
      have hsplit :
          Real.log (((N + (m + 1) : ℕ) : ℝ) / N) =
            Real.log (((N + m : ℕ) : ℝ) / N) +
              Real.log (((N + (m + 1) : ℕ) : ℝ) / (N + m : ℕ)) := by
        rw [← Real.log_mul (div_pos hNm_pos hN_pos).ne' (div_pos hNm1_pos hNm_pos).ne']
        congr 1
        field_simp [hNm_pos.ne', hN_pos.ne']
      have hsum :
          ∑ j ∈ Finset.Ico N (N + (m + 1)), (j : ℝ)⁻¹ =
            (∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) + ((N + m : ℕ) : ℝ)⁻¹ := by
        rw [show N + (m + 1) = (N + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      linarith

private theorem tendsto_sum_Ico_inv (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) atTop atTop := by
  have hlim : Tendsto (fun m : ℕ ↦ Real.log (((N + m : ℕ) : ℝ) / N)) atTop atTop := by
    have hdiv : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) / N) atTop atTop := by
      have hnat : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m ↦ Nat.add_comm m N)
      exact hnat.atTop_div_const (by positivity : (0 : ℝ) < N)
    exact Real.tendsto_log_atTop.comp hdiv
  exact tendsto_atTop_mono (log_div_le_sum_Ico_inv N hN) hlim

theorem tendsto_of_trapped_sa_drift {x drift : ℕ → ℝ} {xStar : ℝ}
    (hx_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |x n| ≤ M)
    (hx_rec : ∀ᶠ n in atTop, x (n + 1) - x n = (1 / (n : ℝ)) * drift n)
    (hstep : Tendsto (fun n : ℕ ↦ x (n + 1) - x n) atTop (𝓝 0))
    (hpos : ∀ a < xStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, x n ≤ a → δ ≤ drift n)
    (hneg : ∀ b > xStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, b ≤ x n → drift n ≤ -δ) :
    Tendsto x atTop (𝓝 xStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hx_bdd
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hM
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hx_rec
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  obtain ⟨δ1, hδ1, N3, hN3⟩ := hpos (xStar - ε / 2) (by linarith)
  obtain ⟨δ2, hδ2, N4, hN4⟩ := hneg (xStar + ε / 2) (by linarith)
  let N : ℕ := max (max N0 N1) (max (max N2 N3) (max N4 1))
  have hN_ge0 : N0 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN_ge1 : N1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN_ge2 : N2 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hN_ge3 : N3 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hN_ge4 : N4 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN_pos : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hstep_small : ∀ n ≥ N, |x (n + 1) - x n| < ε / 2 := fun n hn ↦ by
    simpa [Real.dist_eq] using hN2 n (hN_ge2.trans hn)
  have hhi_enter : ∃ n₀ ≥ N, x n₀ < xStar + ε := by
    by_contra! hall
    have hsum_drop : ∀ m : ℕ, x (N + m) ≤ x N - δ2 * ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hNm_ge : N ≤ N + m := Nat.le_add_right N m
          have hge_b : xStar + ε / 2 ≤ x (N + m) := by linarith [hall (N + m) hNm_ge]
          have hdrift : drift (N + m) ≤ -δ2 := hN4 (N + m) (hN_ge4.trans hNm_ge) hge_b
          have hrec := hN1 (N + m) (hN_ge1.trans hNm_ge)
          have hstep_le : x (N + m + 1) - x (N + m) ≤ -δ2 * ((N + m : ℕ) : ℝ)⁻¹ := by
            rw [hrec, one_div]
            exact (mul_le_mul_of_nonneg_left hdrift (by positivity)).trans_eq (mul_comm _ _)
          have hsum_eq :
              ∑ j ∈ Finset.Ico N (N + m + 1), (j : ℝ)⁻¹ =
                (∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) + ((N + m : ℕ) : ℝ)⁻¹ :=
            Finset.sum_Ico_succ_top (by omega) _
          rw [show N + (m + 1) = N + m + 1 by omega, hsum_eq]
          linarith
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (tendsto_atTop.mp (tendsto_sum_Ico_inv N hN_pos) ((x N + M + 1) / δ2))
    have hK_le := hK K le_rfl
    have hM_bound := hN0 (N + K) (hN_ge0.trans (Nat.le_add_right N K))
    have hx_le := (abs_le.mp hM_bound).1
    have hdrop := hsum_drop K
    have hmul : x N + M + 1 ≤ δ2 * ∑ j ∈ Finset.Ico N (N + K), (j : ℝ)⁻¹ :=
      (div_le_iff₀ hδ2).mp hK_le |>.trans_eq (mul_comm _ δ2)
    linarith
  have hlo_enter : ∃ n₁ ≥ N, xStar - ε < x n₁ := by
    by_contra! hall
    have hsum_rise : ∀ m : ℕ, x N + δ1 * ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹ ≤ x (N + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hNm_ge : N ≤ N + m := Nat.le_add_right N m
          have hle_a : x (N + m) ≤ xStar - ε / 2 := by linarith [hall (N + m) hNm_ge]
          have hdrift : δ1 ≤ drift (N + m) := hN3 (N + m) (hN_ge3.trans hNm_ge) hle_a
          have hrec := hN1 (N + m) (hN_ge1.trans hNm_ge)
          have hstep_ge : δ1 * ((N + m : ℕ) : ℝ)⁻¹ ≤ x (N + m + 1) - x (N + m) := by
            rw [hrec, one_div, mul_comm δ1]
            exact mul_le_mul_of_nonneg_left hdrift (by positivity)
          have hsum_eq :
              ∑ j ∈ Finset.Ico N (N + m + 1), (j : ℝ)⁻¹ =
                (∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) + ((N + m : ℕ) : ℝ)⁻¹ :=
            Finset.sum_Ico_succ_top (by omega) _
          rw [show N + (m + 1) = N + m + 1 by omega, hsum_eq]
          linarith
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (tendsto_atTop.mp (tendsto_sum_Ico_inv N hN_pos) ((M - x N + 1) / δ1))
    have hK_le := hK K le_rfl
    have hM_bound := hN0 (N + K) (hN_ge0.trans (Nat.le_add_right N K))
    have hx_le := (abs_le.mp hM_bound).2
    have hrise := hsum_rise K
    have hmul : M - x N + 1 ≤ δ1 * ∑ j ∈ Finset.Ico N (N + K), (j : ℝ)⁻¹ :=
      (div_le_iff₀ hδ1).mp hK_le |>.trans_eq (mul_comm _ δ1)
    linarith
  obtain ⟨n₀, hn₀, hx₀⟩ := hhi_enter
  obtain ⟨n₁, hn₁, hx₁⟩ := hlo_enter
  have hhi_trap : ∀ m : ℕ, x (n₀ + m) < xStar + ε := by
    intro m
    induction m with
    | zero => simpa using hx₀
    | succ m ih =>
        have hm_ge : N ≤ n₀ + m := hn₀.trans (Nat.le_add_right n₀ m)
        rw [show n₀ + (m + 1) = n₀ + m + 1 by omega]
        by_cases hle : x (n₀ + m) ≤ xStar + ε / 2
        · have hs := (abs_lt.mp (hstep_small (n₀ + m) hm_ge)).2
          linarith
        · have hdrift : drift (n₀ + m) ≤ -δ2 := hN4 (n₀ + m) (hN_ge4.trans hm_ge) (by linarith)
          have hrec := hN1 (n₀ + m) (hN_ge1.trans hm_ge)
          have hstep_nonpos : x (n₀ + m + 1) - x (n₀ + m) ≤ 0 := by
            rw [hrec]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith
  have hlo_trap : ∀ m : ℕ, xStar - ε < x (n₁ + m) := by
    intro m
    induction m with
    | zero => simpa using hx₁
    | succ m ih =>
        have hm_ge : N ≤ n₁ + m := hn₁.trans (Nat.le_add_right n₁ m)
        rw [show n₁ + (m + 1) = n₁ + m + 1 by omega]
        by_cases hge : xStar - ε / 2 ≤ x (n₁ + m)
        · have hs := (abs_lt.mp (hstep_small (n₁ + m) hm_ge)).1
          linarith
        · have hdrift : δ1 ≤ drift (n₁ + m) := hN3 (n₁ + m) (hN_ge3.trans hm_ge) (by linarith)
          have hstep_nonneg : 0 ≤ x (n₁ + m + 1) - x (n₁ + m) := by
            rw [hN1 (n₁ + m) (hN_ge1.trans hm_ge)]
            exact mul_nonneg (by positivity) (by linarith)
          linarith
  refine ⟨max n₀ n₁, fun n hn ↦ ?_⟩
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_left n₀ n₁).trans hn)
  have hlt := hhi_trap m₀
  have hn₁_le : n₁ ≤ m₀ + n₀ := (le_max_right n₀ n₁).trans hn
  obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_add_of_le' hn₁_le
  have hgt := hlo_trap m₁
  have hidx1 : m₀ + n₀ = n₀ + m₀ := Nat.add_comm m₀ n₀
  have hidx2 : m₀ + n₀ = n₁ + m₁ := by omega
  rw [← hidx1] at hlt
  rw [← hidx2] at hgt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem tendsto_of_linear_sa {e α β : ℕ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hrec : ∀ᶠ n in atTop, e (n + 1) = (1 + α n) * e n + β n)
    (hα : Tendsto (fun n : ℕ ↦ (n : ℝ) * α n) atTop (𝓝 (-c)))
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 (c * L))) :
    Tendsto e atTop (𝓝 L) := by
  have herr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (β n + α n * L)) atTop (𝓝 0) := by
    have h1 := hβ.add (hα.mul_const L)
    rw [show c * L + (-c) * L = 0 by ring] at h1
    exact h1.congr fun n ↦ by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hrec
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hα.eventually (Icc_mem_nhds
    (by linarith : -2 * c < -c) (by linarith : -c < -c / 2)))
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp herr_lim (c * ε / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := exists_nat_gt (4 * c)
  let N : ℕ := max (max N0 N1) (max N2 (max N3 2))
  have hN_ge0 : N0 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN_ge1 : N1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN_ge2 : N2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_ge3 : N3 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN_pos : 1 ≤ N := by
    have : 2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  let u : ℕ → ℝ := fun n ↦ max (|e n - L| - ε / 2) 0
  have hu_step : ∀ n ≥ N, u (n + 1) ≤ Real.exp (-(c / 2) * (n : ℝ)⁻¹) * u n := by
    intro n hn
    have hn1 : 1 ≤ n := hN_pos.trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hrec_n := hN0 n (hN_ge0.trans hn)
    have hα_n := hN1 n (hN_ge1.trans hn)
    have herr_n : |(n : ℝ) * (β n + α n * L)| ≤ c * ε / 4 := by
      simpa [Real.dist_eq] using (hN2 n (hN_ge2.trans hn)).le
    have h4c : 4 * c < n := hN3.trans_le (by exact_mod_cast (hN_ge3.trans hn))
    let r : ℝ := (c / 2) * (n : ℝ)⁻¹
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [mul_inv_lt_iff₀ hn_pos]
      linarith
    have h1α_nonneg : 0 ≤ 1 + α n := by
      have hlo : -(2 * c) / n ≤ α n := by
        simpa [neg_mul] using (div_le_iff₀' hn_pos).mpr hα_n.1
      have h2cn : 2 * c / n ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      rw [neg_div] at hlo
      linarith
    have h1α_le : 1 + α n ≤ 1 - r := by
      have hhi : α n ≤ -r := by
        dsimp [r]
        have := (le_div_iff₀' hn_pos).mpr hα_n.2
        linarith [show (-c / 2) / n = -((c / 2) * (n : ℝ)⁻¹) by ring]
      linarith
    have herr_bd : |β n + α n * L| ≤ r * (ε / 2) := by
      rw [abs_mul, abs_of_pos hn_pos] at herr_n
      have h1 := (le_div_iff₀' hn_pos).mpr herr_n
      have h2 : c * ε / 4 / n = r * (ε / 2) := by dsimp [r]; ring
      linarith
    have hdiff : e (n + 1) - L = (1 + α n) * (e n - L) + (β n + α n * L) := by
      rw [hrec_n]; ring
    have habs_le : |e (n + 1) - L| ≤ (1 - r) * |e n - L| + r * (ε / 2) := by
      calc
        |e (n + 1) - L|
          ≤ |(1 + α n) * (e n - L)| + |β n + α n * L| := by rw [hdiff]; exact abs_add_le _ _
        _ = (1 + α n) * |e n - L| + |β n + α n * L| := by rw [abs_mul, abs_of_nonneg h1α_nonneg]
        _ ≤ (1 - r) * |e n - L| + r * (ε / 2) :=
            add_le_add (mul_le_mul_of_nonneg_right h1α_le (abs_nonneg _)) herr_bd
    have hu_le : |e (n + 1) - L| - ε / 2 ≤ (1 - r) * u n := by
      have h1 : |e (n + 1) - L| - ε / 2 ≤ (1 - r) * (|e n - L| - ε / 2) := by linarith
      have h2 : (1 - r) * (|e n - L| - ε / 2) ≤ (1 - r) * u n :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      exact h1.trans h2
    have hu_nn : 0 ≤ (1 - r) * u n := mul_nonneg (by linarith) (le_max_right _ _)
    have hmax_le : u (n + 1) ≤ (1 - r) * u n := max_le hu_le hu_nn
    have hexp : 1 - r ≤ Real.exp (-(c / 2) * (n : ℝ)⁻¹) := by
      have h1 := Real.add_one_le_exp (-r)
      rw [show -r = -(c / 2) * (n : ℝ)⁻¹ by dsimp [r]; ring] at h1
      dsimp [r]
      linarith
    exact hmax_le.trans (mul_le_mul_of_nonneg_right hexp (le_max_right _ _))
  have hu_decay : ∀ m : ℕ,
      u (N + m) ≤ Real.exp (-(c / 2) * ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) * u N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have h1 := hu_step (N + m) (Nat.le_add_right N m)
        have hsum_eq :
            ∑ j ∈ Finset.Ico N (N + m + 1), (j : ℝ)⁻¹ =
              (∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) + ((N + m : ℕ) : ℝ)⁻¹ :=
          Finset.sum_Ico_succ_top (by omega) _
        rw [show N + (m + 1) = N + m + 1 by omega]
        calc
          u (N + m + 1)
            ≤ Real.exp (-(c / 2) * ((N + m : ℕ) : ℝ)⁻¹) * u (N + m) := h1
          _ ≤ Real.exp (-(c / 2) * ((N + m : ℕ) : ℝ)⁻¹) *
                (Real.exp (-(c / 2) * ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) * u N) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = Real.exp (-(c / 2) * ∑ j ∈ Finset.Ico N (N + m + 1), (j : ℝ)⁻¹) * u N := by
              rw [hsum_eq, mul_add, ← mul_assoc, ← Real.exp_add]
              congr 1; ring_nf
  have hu_lim : Tendsto (fun m : ℕ ↦
      Real.exp (-(c / 2) * ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹) * u N) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun m : ℕ ↦
        Real.exp (-(c / 2) * ∑ j ∈ Finset.Ico N (N + m), (j : ℝ)⁻¹)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_sum_Ico_inv N hN_pos).const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (half_pos hc)))
    simpa only [zero_mul] using hexp_lim.mul_const (u N)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu_lim.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨N + M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm_ge : M ≤ M + m := Nat.le_add_right M m
  have hu_lt : u (N + (M + m)) < ε / 2 := (hu_decay (M + m)).trans_lt (hM (M + m) hm_ge)
  have hidx : m + (N + M) = N + (M + m) := by omega
  rw [hidx, Real.dist_eq]
  linarith [le_max_left (|e (N + (M + m)) - L| - ε / 2) 0]

end Papers.arxiv_2602_18756
