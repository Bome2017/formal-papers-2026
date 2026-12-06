module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Spencer Hutchinson,
   Mahnoosh Alizadeh, and Cédric Langbort, "Steady-state Based Approach to Online Non-stochastic
   Control", arXiv:2604.17686v1, https://arxiv.org/abs/2604.17686. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_17686.BatchedControl

/-!
# Main Expected Regret Bound for Batched Online Non-Stochastic Control

This module formalizes the finite geometric-series estimates, the per-batch tracking error bound,
the expected tracking cost bound for Term $(B)$, and the main $\mathcal{O}(\sqrt{T})$ expected
steady-state regret theorem for Algorithm 1 (`arXiv:2604.17686v1`, Section IV, Theorem 8, and
Appendix C).

## Main declarations

* `sum_pow_le_inv_one_sub`, `sum_succ_mul_pow_le_inv_sq`: partial geometric and
  arithmetico-geometric series bounds $\sum_{k < n} \nu^k \le (1 - \nu)^{-1}$ and
  $\sum_{k < n} (k + 1) \nu^k \le (1 - \nu)^{-2}$ for $\nu \in [0, 1)$.
* `norm_batchedNominalTrajectory_batch_sub_le`: pointwise tracking error bound within batch `n`
  at intra-batch step `r < H` in terms of past target steady-state increments $\|z^m - z^n\|$.
* `expected_tracking_cost_le`: expected Term $(B)$ tracking cost bound across `N_H` batches of
  size `H`.
* `regretComplexityFactor`, `batchLearningRate`, `rebalancedBatchLearningRate`,
  `expected_batched_control_regret_le`, `expected_batched_control_regret_le_sqrtT`,
  `expected_batched_control_regret_le_sqrtT_of_gradient_bound`,
  `expected_batched_control_regret_le_rebalanced`: general and $\mathcal{O}(\sqrt{T})$ expected
  steady-state regret bounds for Algorithm 1.

## Source correspondence

* Section IV, Eq. (8) (`root.tex:399-408`) and Appendix C, Eq. (12) (`root.tex:645-647`,
  `arXiv:2604.17686v1`): `cumulativeCost_sub_eq_batched_add_rem`, `expected_tracking_cost_le`.
* Section IV, Theorem 8 (`root.tex:378-389`) and Appendix C (`root.tex:623-778`,
  `arXiv:2604.17686v1`): `regretComplexityFactor`, `batchLearningRate`,
  `expected_batched_control_regret_le`, `expected_batched_control_regret_le_sqrtT`,
  `expected_batched_control_regret_le_sqrtT_of_gradient_bound`,
  `expected_batched_control_regret_le_rebalanced`.

## Formalization Notes

* Statement discrepancy in Theorem 8 (`root.tex:378-389`) and Appendix C Term $(A)$
  (`root.tex:625, 637-639`, `arXiv:2604.17686v1`): propagating the $\ell_\infty$ diameter
  $2 \bar D$ of the feasible set $\mathcal{Z} \subseteq [-\bar D, \bar D]^N$ into Term $(A)$
  yields $\mathbb{E}[\langle \sigma, z^\star - z^1 \rangle] \le 2 \bar D N / \eta$ rather than
  $\bar D N / \eta$. Consequently, with the paper's learning rate
  $\eta = (5 L \sqrt{2 N T C})^{-1}$ (where $C = 1 - \ln(2\kappa)/\ln(1-\gamma) +
  8\kappa^3/\gamma^2$), the leading $\sqrt{T}$ coefficient is $5 + 10 = 15$
  (`expected_batched_control_regret_le_sqrtT`), while re-balancing with
  $\eta' = (5 L \sqrt{N T C})^{-1}$ gives $20 N L \bar D \sqrt{N T C}$
  (`expected_batched_control_regret_le_rebalanced`).
* Assumption 5 vs. Appendix C Lipschitz scaling (`root.tex:293-296, 639, 644-647`): under literal
  Assumption 5 ($\|\nabla f_t(x)\| \le L D$ on $\|x\| \le D$), the effective Lipschitz constant on
  $\overline{B}(0, \bar D)$ is $L \bar D$
  (`expected_batched_control_regret_le_sqrtT_of_gradient_bound`, assuming `0 < \bar D`), whereas
  Appendix C uses $L$-Lipschitzness on $\overline{B}(0, \bar D)$
  (`expected_batched_control_regret_le_sqrtT`).
* Domain guard $\gamma < 1$: Definition 2 (`root.tex:242-256`) states $\gamma \in (0, 1]$, while
  $H$ and $C(\gamma, \kappa)$ in Theorem 8 require $\gamma < 1$ so $\ln(1 - \gamma)$ in the
  denominator is defined. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_17686

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

/-! ### Finite geometric and arithmetico-geometric series bounds -/

section GeomSeries

/-- Finite geometric series bound $\sum_{k=0}^{n-1} \nu^k \le (1 - \nu)^{-1}$ for
$\nu \in [0, 1)$. -/
theorem sum_pow_le_inv_one_sub {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ν ^ k ≤ 1 / (1 - ν) := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hmul : (1 - ν) * ∑ k ∈ Finset.range n, ν ^ k = 1 - ν ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle1 : 1 - ν ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hν0 n)
  rw [le_div_iff₀' h1ν, hmul]
  exact hle1

/-- Finite arithmetico-geometric series bound $\sum_{k=0}^{n-1} (k + 1) \nu^k \le (1 - \nu)^{-2}$
for $\nu \in [0, 1)$. -/
theorem sum_succ_mul_pow_le_inv_sq {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ) * ν ^ k) ≤ 1 / (1 - ν) ^ 2 := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hmul : (1 - ν) * ∑ k ∈ Finset.range n, ((k + 1 : ℝ) * ν ^ k) =
      (∑ k ∈ Finset.range n, ν ^ k) - (n : ℝ) * ν ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ]
      push_cast
      ring
  have hsub : (∑ k ∈ Finset.range n, ν ^ k) - (n : ℝ) * ν ^ n ≤ 1 / (1 - ν) := by
    have hnonneg : 0 ≤ (n : ℝ) * ν ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hν0 n)
    linarith [sum_pow_le_inv_one_sub hν0 hν1 n]
  have hmul2 : (1 - ν) ^ 2 * ∑ k ∈ Finset.range n, ((k + 1 : ℝ) * ν ^ k) =
      (1 - ν) * ((1 - ν) * ∑ k ∈ Finset.range n, ((k + 1 : ℝ) * ν ^ k)) := by ring
  rw [le_div_iff₀' (sq_pos_of_pos h1ν), hmul2, hmul]
  exact (le_div_iff₀' h1ν).mp hsub

end GeomSeries

/-! ### Pointwise and expected tracking error bounds (Appendix C, Eq. (12)) -/

section TrackingBound

variable {N M : ℕ}

private theorem norm_toEuclideanLin_le_op {P Q : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (x : EuclideanSpace ℝ (Fin Q)) :
    ‖Matrix.toEuclideanLin G x‖ ≤ ‖G‖ * ‖x‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin P) (n := Fin Q)).trans
    LinearMap.toContinuousLinearMap G).le_opNorm x

/-- Pointwise intra-batch tracking error bound: for any batch `n`, step `r < H`, and valid batch
policy `(Kseq, vseq, zSeq)` with `‖x₀‖ ≤ barD` and `∀ m, ‖zSeq m‖ ≤ barD`,
$\|x_{n H + r} - z^n\| \le (1 - \gamma)^r \left(2 \kappa \bar D \nu^n +
\frac{2 \kappa^3}{\gamma} \sum_{m=0}^{n-1} \nu^{n - 1 - m} \|z^m - z^n\|\right)$,
where $\nu = \kappa (1 - \gamma)^H$ (for positive state dimension `0 < N`). -/
theorem norm_batchedNominalTrajectory_batch_sub_le {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ barD : ℝ} (hN : 0 < N) (hbarD : 0 ≤ barD)
    {Uset : Set (EuclideanSpace ℝ (Fin M))} {H : ℕ} (hH : 0 < H)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ ≤ barD)
    {Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ} {vseq : ℕ → EuclideanSpace ℝ (Fin M)}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hPol : IsValidBatchPolicy A B γ κ Uset Kseq vseq zSeq)
    (hz_norm : ∀ m, ‖zSeq m‖ ≤ barD) (n r : ℕ) (hr : r < H) :
    let ν : ℝ := κ * (1 - γ) ^ H
    ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r) - zSeq n‖ ≤
      (1 - γ) ^ r * (2 * κ * barD * ν ^ n +
        (2 * κ ^ 3 / γ) * ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) := by
  intro ν
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0) := (hPol 0).1
  have hγ0 : 0 < γ := hK0.gamma_pos
  have hγ1 : γ ≤ 1 := hK0.gamma_le_one
  have hκ0 : 0 ≤ κ := hK0.kappa_nonneg
  have h1κ : 1 ≤ κ := hK0.one_le_kappa hN
  have hmaxκ : max 1 κ = κ := max_eq_right h1κ
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hν0 : 0 ≤ ν := mul_nonneg hκ0 (pow_nonneg h1γ H)
  rcases Nat.eq_zero_or_pos (n * H + r) with hzero | hpos
  · have hn0 : n = 0 := by
      by_contra hn
      have : 0 < n * H + r := Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero hn) hH) r
      omega
    have hr0 : r = 0 := by omega
    subst hn0 hr0
    simp only [Nat.zero_mul, batchedNominalTrajectory_zero, pow_zero, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    calc
      ‖x₀ - zSeq 0‖ ≤ ‖x₀‖ + ‖zSeq 0‖ := norm_sub_le _ _
      _ ≤ barD + barD := add_le_add hx₀ (hz_norm 0)
      _ = 2 * 1 * barD * 1 := by ring
      _ ≤ 2 * κ * barD * 1 := by gcongr
  · set t : ℕ := n * H + r - 1
    have ht_succ : t + 1 = n * H + r := Nat.sub_add_cancel hpos
    have hunroll := batchedNominalTrajectory_sub_eq H x₀ hPol t (zSeq n)
    rw [ht_succ] at hunroll
    have hinit :
        ‖Matrix.toEuclideanLin (statePhi A B H Kseq t 0) (x₀ - zSeq n)‖ ≤
          (1 - γ) ^ r * (2 * κ * barD * ν ^ n) := by
      have hphi0 := norm_statePhi_shift_le (fun m ↦ (hPol m).1) hH 0 n r hr (ht_succ ▸ hpos)
      rw [Nat.zero_add, Nat.zero_mul, hmaxκ] at hphi0
      calc
        ‖Matrix.toEuclideanLin (statePhi A B H Kseq t 0) (x₀ - zSeq n)‖
            ≤ ‖statePhi A B H Kseq t 0‖ * ‖x₀ - zSeq n‖ := norm_toEuclideanLin_le_op _ _
        _ ≤ (κ * (1 - γ) ^ r * ν ^ n) * (2 * barD) := by
              refine mul_le_mul hphi0 ?_ (norm_nonneg _)
                (mul_nonneg (mul_nonneg hκ0 (pow_nonneg h1γ r)) (pow_nonneg hν0 n))
              calc
                ‖x₀ - zSeq n‖ ≤ ‖x₀‖ + ‖zSeq n‖ := norm_sub_le _ _
                _ ≤ barD + barD := add_le_add hx₀ (hz_norm n)
                _ = 2 * barD := by ring
        _ = (1 - γ) ^ r * (2 * κ * barD * ν ^ n) := by ring
    set term : ℕ → EuclideanSpace ℝ (Fin N) := fun τ ↦
      Matrix.toEuclideanLin (statePhi A B H Kseq t (τ + 1) * (1 - clMat A B H Kseq τ))
        (zSeq (batchIdx H τ) - zSeq n)
    have hsum_split : ∑ τ ∈ Finset.range (n * H + r), term τ =
        ∑ m ∈ Finset.range n, ∑ r' ∈ Finset.range H, term (m * H + r') := by
      have hsplit1 : ∑ τ ∈ Finset.range (n * H + r), term τ =
          (∑ τ ∈ Finset.range (n * H), term τ) +
            ∑ r' ∈ Finset.range r, term (n * H + r') := Finset.sum_range_add term (n * H) r
      have hcurr_zero : ∑ r' ∈ Finset.range r, term (n * H + r') = 0 := by
        refine Finset.sum_eq_zero fun r' hr' ↦ ?_
        have hr'_lt : r' < H := lt_trans (Finset.mem_range.mp hr') hr
        simp [term, batchIdx_mul_add_of_lt hr'_lt]
      have hpast : ∑ τ ∈ Finset.range (n * H), term τ =
          ∑ m ∈ Finset.range n, ∑ r' ∈ Finset.range H, term (m * H + r') := by
        have haux : ∀ K : ℕ, ∑ τ ∈ Finset.range (K * H), term τ =
            ∑ m ∈ Finset.range K, ∑ r' ∈ Finset.range H, term (m * H + r') := fun K ↦ by
          induction K with
          | zero => simp
          | succ k ihk =>
            rw [Nat.succ_mul, Finset.sum_range_add, ihk, Finset.sum_range_succ]
        exact haux n
      rw [hsplit1, hcurr_zero, add_zero, hpast]
    have hbatch_m : ∀ m ∈ Finset.range n,
        ‖∑ r' ∈ Finset.range H, term (m * H + r')‖ ≤
          (1 - γ) ^ r * ((2 * κ ^ 3 / γ) * (ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖)) := by
      intro m hm
      have hm_lt : m < n := Finset.mem_range.mp hm
      have h1sub_norm : ‖(1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * Kseq m)‖ ≤ 2 * κ :=
        (hPol m).1.norm_one_sub_closedLoop_le
      have hinner : ∀ r' ∈ Finset.range H,
          ‖term (m * H + r')‖ ≤
            2 * κ ^ 3 * (1 - γ) ^ r * ν ^ (n - 1 - m) * (1 - γ) ^ (H - 1 - r') *
              ‖zSeq m - zSeq n‖ := by
        intro r' hr'
        have hr'_lt : r' < H := Finset.mem_range.mp hr'
        set τ : ℕ := m * H + r'
        have hτ_batch : batchIdx H τ = m := batchIdx_mul_add_of_lt hr'_lt
        have hcl_eq : clMat A B H Kseq τ = A - B * Kseq m := by rw [clMat_def, hτ_batch]
        set k_bnd : ℕ := m * H + (H - 1)
        have hk_step : k_bnd + 1 = (m + 1) * H := by
          calc
            m * H + (H - 1) + 1 = m * H + (H - 1 + 1) := by ring
            _ = m * H + H := by rw [Nat.sub_add_cancel hH]
            _ = (m + 1) * H := by ring
        have h1 : τ + 1 ≤ k_bnd + 1 := by
          rw [hk_step]
          dsimp [τ]
          omega
        have h2 : k_bnd ≤ t := by
          have : k_bnd < (m + 1) * H := by omega
          have : (m + 1) * H ≤ n * H := Nat.mul_le_mul_right H hm_lt
          omega
        have hcoc := statePhi_mul_statePhi A B H Kseq h1 h2
        rw [hk_step] at hcoc
        have htail_eq : statePhi A B H Kseq k_bnd (τ + 1) =
            (A - B * Kseq m) ^ (H - 1 - r') := by
          have hk_eq : k_bnd = m * H + r' + (H - 1 - r') := by
            dsimp [k_bnd]
            omega
          rw [hk_eq]
          exact statePhi_within_batch A B Kseq m r' (H - 1 - r') (by omega)
        have hhead_norm : ‖statePhi A B H Kseq t ((m + 1) * H)‖ ≤
            κ * (1 - γ) ^ r * ν ^ (n - 1 - m) := by
          have hn_eq : m + 1 + (n - 1 - m) = n := by omega
          rcases Nat.eq_zero_or_pos ((n - 1 - m) * H + r) with hdr0 | hdr
          · have hd0 : n - 1 - m = 0 := by
              by_contra hne
              have : 0 < (n - 1 - m) * H + r :=
                Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero hne) hH) r
              omega
            have hr0 : r = 0 := by omega
            have ht_lt : t < (m + 1) * H := by
              have : (m + 1) * H = n * H := by congr 1; omega
              omega
            rw [statePhi_of_lt A B H Kseq ht_lt, hd0, hr0, pow_zero, pow_zero,
              mul_one, mul_one]
            have hnorm1 : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := by
              rw [Matrix.cstar_norm_def, map_one]
              exact ContinuousLinearMap.norm_id_le
            exact hnorm1.trans h1κ
          · have hsh := norm_statePhi_shift_le (fun j ↦ (hPol j).1) hH (m + 1) (n - 1 - m) r hr hdr
            rw [hn_eq, hmaxκ] at hsh
            exact hsh
        have htail_norm : ‖statePhi A B H Kseq k_bnd (τ + 1)‖ ≤ κ * (1 - γ) ^ (H - 1 - r') := by
          rw [htail_eq]
          exact (hPol m).1.norm_closedLoop_pow_le (H - 1 - r')
        have hphi_norm : ‖statePhi A B H Kseq t (τ + 1)‖ ≤
            (κ * (1 - γ) ^ r * ν ^ (n - 1 - m)) * (κ * (1 - γ) ^ (H - 1 - r')) := by
          rw [← hcoc]
          exact (norm_mul_le _ _).trans (mul_le_mul hhead_norm htail_norm (norm_nonneg _)
            (mul_nonneg (mul_nonneg hκ0 (pow_nonneg h1γ r)) (pow_nonneg hν0 _)))
        dsimp [term]
        rw [hcl_eq, hτ_batch]
        calc
          ‖Matrix.toEuclideanLin (statePhi A B H Kseq t (τ + 1) *
              (1 - (A - B * Kseq m))) (zSeq m - zSeq n)‖
              ≤ ‖statePhi A B H Kseq t (τ + 1) * (1 - (A - B * Kseq m))‖ *
                  ‖zSeq m - zSeq n‖ := norm_toEuclideanLin_le_op _ _
          _ ≤ (‖statePhi A B H Kseq t (τ + 1)‖ *
                ‖(1 : Matrix (Fin N) (Fin N) ℝ) - (A - B * Kseq m)‖) * ‖zSeq m - zSeq n‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (((κ * (1 - γ) ^ r * ν ^ (n - 1 - m)) * (κ * (1 - γ) ^ (H - 1 - r'))) * (2 * κ)) *
                ‖zSeq m - zSeq n‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact mul_le_mul hphi_norm h1sub_norm (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg hκ0 (pow_nonneg h1γ r)) (pow_nonneg hν0 _))
                    (mul_nonneg hκ0 (pow_nonneg h1γ _)))
          _ = 2 * κ ^ 3 * (1 - γ) ^ r * ν ^ (n - 1 - m) * (1 - γ) ^ (H - 1 - r') *
                ‖zSeq m - zSeq n‖ := by ring
      have hgeom_H : ∑ r' ∈ Finset.range H, (1 - γ) ^ (H - 1 - r') ≤ 1 / γ := by
        have hrev : ∑ r' ∈ Finset.range H, (1 - γ) ^ (H - 1 - r') =
            ∑ k ∈ Finset.range H, (1 - γ) ^ k := Finset.sum_range_reflect (fun k ↦ (1 - γ) ^ k) H
        rw [hrev]
        have hsub_eq : 1 - (1 - γ) = γ := by ring
        simpa [hsub_eq] using sum_pow_le_inv_one_sub h1γ (by linarith) H
      calc
        ‖∑ r' ∈ Finset.range H, term (m * H + r')‖
            ≤ ∑ r' ∈ Finset.range H, ‖term (m * H + r')‖ := norm_sum_le _ _
        _ ≤ ∑ r' ∈ Finset.range H,
              (2 * κ ^ 3 * (1 - γ) ^ r * ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) *
                (1 - γ) ^ (H - 1 - r') := by
              refine Finset.sum_le_sum fun r' hr' ↦ ?_
              exact (hinner r' hr').trans_eq (by ring)
        _ = (2 * κ ^ 3 * (1 - γ) ^ r * ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) *
              ∑ r' ∈ Finset.range H, (1 - γ) ^ (H - 1 - r') := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * κ ^ 3 * (1 - γ) ^ r * ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) * (1 / γ) := by
              refine mul_le_mul_of_nonneg_left hgeom_H ?_
              exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1γ r))
                (pow_nonneg hν0 _)) (norm_nonneg _)
        _ = (1 - γ) ^ r * ((2 * κ ^ 3 / γ) * (ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖)) := by ring
    have hsum_all :
        ‖∑ τ ∈ Finset.range (n * H + r), term τ‖ ≤
          (1 - γ) ^ r * ((2 * κ ^ 3 / γ) *
            ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) := by
      rw [hsum_split]
      calc
        ‖∑ m ∈ Finset.range n, ∑ r' ∈ Finset.range H, term (m * H + r')‖
            ≤ ∑ m ∈ Finset.range n, ‖∑ r' ∈ Finset.range H, term (m * H + r')‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range n,
              ((1 - γ) ^ r * (2 * κ ^ 3 / γ)) * (ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              exact (hbatch_m m hm).trans_eq (by ring)
        _ = ((1 - γ) ^ r * (2 * κ ^ 3 / γ)) *
              ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖ :=
              (Finset.mul_sum _ _ _).symm
        _ = (1 - γ) ^ r * ((2 * κ ^ 3 / γ) *
              ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) := by ring
    rw [hunroll]
    calc
      ‖Matrix.toEuclideanLin (statePhi A B H Kseq t 0) (x₀ - zSeq n) +
          ∑ τ ∈ Finset.range (n * H + r), term τ‖
          ≤ ‖Matrix.toEuclideanLin (statePhi A B H Kseq t 0) (x₀ - zSeq n)‖ +
              ‖∑ τ ∈ Finset.range (n * H + r), term τ‖ := norm_add_le _ _
      _ ≤ (1 - γ) ^ r * (2 * κ * barD * ν ^ n) +
            (1 - γ) ^ r * ((2 * κ ^ 3 / γ) *
              ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) :=
            add_le_add hinit hsum_all
      _ = (1 - γ) ^ r * (2 * κ * barD * ν ^ n +
            (2 * κ ^ 3 / γ) * ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖zSeq m - zSeq n‖) := by
            ring

end TrackingBound

/-! ### Expected Term $(B)$ bound and main $\mathcal{O}(\sqrt{T})$ regret theorems -/

section MainRegret

variable {N M : ℕ}

private lemma continuousOn_closedBall_of_lip {E : Type*} [SeminormedAddCommGroup E] {R L : ℝ}
    {g : E → ℝ} (hLip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      |g x - g y| ≤ L * ‖x - y‖) :
    ContinuousOn g (Metric.closedBall (0 : E) R) := by
  rw [Metric.continuousOn_iff]
  intro x hx δ hδ
  refine ⟨δ / (max L 0 + 1), div_pos hδ (by positivity), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm, norm_sub_rev] at hdist
  have hle : |g x - g y| ≤ max L 0 * ‖x - y‖ :=
    (hLip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  rw [abs_sub_comm] at hle
  have hpos : 0 < max L 0 + 1 := by positivity
  calc
    |g y - g x| ≤ max L 0 * ‖x - y‖ := hle
    _ ≤ (max L 0 + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
    _ < (max L 0 + 1) * (δ / (max L 0 + 1)) := mul_lt_mul_of_pos_left hdist hpos
    _ = δ := mul_div_cancel₀ δ hpos.ne'

private lemma measurable_comp_closedBall_of_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {R L : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hLip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, |g x - g y| ≤ L * ‖x - y‖)
    {u : Ω → EuclideanSpace ℝ (Fin N)} (hu_meas : Measurable u)
    (hu_mem : ∀ ω, u ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    Measurable fun ω ↦ g (u ω) := by
  have hcont : Continuous ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R).domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_closedBall_of_lip hLip)
  have hu_sub : Measurable (fun ω ↦
      (⟨u ω, hu_mem ω⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    hu_meas.subtype_mk
  exact hcont.measurable.comp hu_sub

/-- Batched cumulative regret decomposition (Section IV, Eq. (8), `root.tex:399-408`), extended to
arbitrary horizon `T = (T / H) * H + (T % H)`: the cumulative cost difference against `zStar` splits
into the batched FTPL regret Term $(A)$, the intra-batch tracking error Term $(B)$, and a residual
tail over the final incomplete batch of length `T % H < H`. -/
theorem cumulativeCost_sub_eq_batched_add_rem {N : ℕ} (T H : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (x zSeq : ℕ → EuclideanSpace ℝ (Fin N))
    (zStar : EuclideanSpace ℝ (Fin N)) :
    cumulativeCost T f x - ∑ t ∈ Finset.range T, f t zStar =
      (∑ n ∈ Finset.range (T / H), (batchCost H f n (zSeq n) - batchCost H f n zStar)) +
        (∑ n ∈ Finset.range (T / H), ∑ r ∈ Finset.range H,
          (f (n * H + r) (x (n * H + r)) - f (n * H + r) (zSeq n))) +
        ∑ r ∈ Finset.range (T % H),
          (f ((T / H) * H + r) (x ((T / H) * H + r)) - f ((T / H) * H + r) zStar) := by
  have hT_eq : (T / H) * H + T % H = T := by
    simpa [Nat.mul_comm] using Nat.div_add_mod T H
  have hblocks : ∀ M : ℕ,
      ∑ t ∈ Finset.range (M * H), (f t (x t) - f t zStar) =
        (∑ n ∈ Finset.range M, (batchCost H f n (zSeq n) - batchCost H f n zStar)) +
          ∑ n ∈ Finset.range M, ∑ r ∈ Finset.range H,
            (f (n * H + r) (x (n * H + r)) - f (n * H + r) (zSeq n)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      have hblock_eq : ∑ r ∈ Finset.range H, (f (M * H + r) (x (M * H + r)) - f (M * H + r) zStar) =
          (∑ r ∈ Finset.range H, (f (M * H + r) (zSeq M) - f (M * H + r) zStar)) +
            ∑ r ∈ Finset.range H, (f (M * H + r) (x (M * H + r)) - f (M * H + r) (zSeq M)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hblock_eq]
      simp only [batchCost_def, Nat.mul_comm _ H, Finset.sum_sub_distrib]
      abel
  rw [cumulativeCost_def, ← Finset.sum_sub_distrib]
  conv_lhs => rw [← hT_eq]
  rw [Finset.sum_range_add, hblocks]

/-- Expected Term $(B)$ tracking cost bound across `N_H` complete batches of length `H`:
when $\nu = \kappa (1 - \gamma)^H \le 1 / 2$, `0 < H`, `0 < N`, `0 < η`, `0 < L`, `0 ≤ ε`,
and all stage costs `f t` are `L`-Lipschitz on `Metric.closedBall 0 barD`,
$\mathbb{E}\left[\sum_{n < N_H} \sum_{r < H} (f_{n H + r}(x_{n H + r}) - f_{n H + r}(z^n))\right]
\le \frac{4 \kappa L \bar D}{\gamma} + 50 \eta N^2 (N_H H) L^2 \bar D \frac{8 \kappa^3}{\gamma^2}
+ \epsilon \frac{24 N_H \kappa^3}{H \gamma^2}$. -/
theorem expected_tracking_cost_le {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ η L ε barD : ℝ} (hN : 0 < N) (hη : 0 < η) (hL : 0 < L) (hε : 0 ≤ ε)
    {Uset : Set (EuclideanSpace ℝ (Fin M))} {H N_H : ℕ} (hH : 0 < H)
    (hcontract : κ * (1 - γ) ^ H ≤ 1 / 2)
    (hZ_bound : ∀ z ∈ closedLoopSteadyStates A B γ κ Uset, ‖z‖ ≤ barD)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : ‖x₀‖ ≤ barD)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD, |f t x - f t y| ≤ L * ‖x - y‖)
    {Kseq : EuclideanSpace ℝ (Fin N) → ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin M)}
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hPol : ∀ σ, IsValidBatchPolicy A B γ κ Uset (Kseq σ) (vseq σ) (fun n ↦ z n σ))
    (hz_meas : ∀ n ≤ N_H, Measurable (z n))
    (hx_meas : ∀ t < N_H * H,
      Measurable fun σ ↦ batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) t)
    (hx_norm : ∀ t < N_H * H, ∀ σ,
      ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) t‖ ≤ barD)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ N_H,
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost H f m x)
        (closedLoopSteadyStates A B γ κ Uset) ε (z n σ)) :
    Integrable (fun σ ↦ ∑ n ∈ Finset.range N_H, ∑ r ∈ Finset.range H,
        (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ))) (expVecMeasure N η) ∧
      ∫ σ, (∑ n ∈ Finset.range N_H, ∑ r ∈ Finset.range H,
          (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
            f (n * H + r) (z n σ))) ∂(expVecMeasure N η) ≤
        4 * κ * L * barD / γ +
          50 * η * (N : ℝ) ^ 2 * ((N_H * H : ℕ) : ℝ) * L ^ 2 * barD * (8 * κ ^ 3 / γ ^ 2) +
          ε * (24 * (N_H : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2)) := by
  have : IsProbabilityMeasure (expVecMeasure N η) := isProbabilityMeasure_expVecMeasure N hη
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0 0) := (hPol 0 0).1
  have hγ0 : 0 < γ := hK0.gamma_pos
  have hγ1 : γ ≤ 1 := hK0.gamma_le_one
  have hκ0 : 0 ≤ κ := hK0.kappa_nonneg
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hbarD : 0 ≤ barD := le_trans (norm_nonneg x₀) hx₀
  set Z : Set (EuclideanSpace ℝ (Fin N)) := closedLoopSteadyStates A B γ κ Uset
  have hz_mem_all : ∀ m : ℕ, ∀ σ, z m σ ∈ Z := fun m σ ↦
    (hPol σ).mem_closedLoopSteadyStates m
  have hz_norm_all : ∀ m : ℕ, ∀ σ, ‖z m σ‖ ≤ barD := fun m σ ↦
    hZ_bound (z m σ) (hz_mem_all m σ)
  have hZ_coord : ∀ x ∈ Z, ∀ i : Fin N, |x i| ≤ barD := fun x hx i ↦
    (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans (hZ_bound x hx)
  set ν : ℝ := κ * (1 - γ) ^ H
  have hν0 : 0 ≤ ν := mul_nonneg hκ0 (pow_nonneg h1γ H)
  have hν_half : ν ≤ 1 / 2 := hcontract
  have hν_lt1 : ν < 1 := by linarith
  have h1ν_ge : (1 / 2 : ℝ) ≤ 1 - ν := by linarith
  have hinv_1ν : 1 / (1 - ν) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv_1ν_sq : 1 / (1 - ν) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hterm_int : ∀ n ∈ Finset.range N_H, ∀ r ∈ Finset.range H,
      Integrable (fun σ ↦
        f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ)) (expVecMeasure N η) := by
    intro n hn r hr
    have hn_lt : n < N_H := Finset.mem_range.mp hn
    have hr_lt : r < H := Finset.mem_range.mp hr
    have ht_lt : n * H + r < N_H * H := by
      calc
        n * H + r < n * H + H := Nat.add_lt_add_left hr_lt _
        _ = (n + 1) * H := (Nat.succ_mul n H).symm
        _ ≤ N_H * H := Nat.mul_le_mul_right H hn_lt
    have hx_ball : ∀ σ, batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD := fun σ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm (n * H + r) ht_lt σ
    have hz_ball : ∀ σ, z n σ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD := fun σ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm_all n σ
    have hmeas_diff : Measurable fun σ ↦
        f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ) :=
      (measurable_comp_closedBall_of_lip (hf_lip (n * H + r))
        (hx_meas (n * H + r) ht_lt) hx_ball).sub
        (measurable_comp_closedBall_of_lip (hf_lip (n * H + r)) (hz_meas n hn_lt.le) hz_ball)
    refine Integrable.of_bound hmeas_diff.aestronglyMeasurable (2 * L * barD)
      (ae_of_all _ fun σ ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ)|
          ≤ L * ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r) - z n σ‖ :=
            hf_lip (n * H + r) _ (hx_ball σ) _ (hz_ball σ)
      _ ≤ L * (2 * barD) := by
            refine mul_le_mul_of_nonneg_left ?_ hL.le
            calc
              ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r) - z n σ‖
                  ≤ ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)‖ +
                      ‖z n σ‖ := norm_sub_le _ _
              _ ≤ barD + barD := add_le_add (hx_norm (n * H + r) ht_lt σ) (hz_norm_all n σ)
              _ = 2 * barD := by ring
      _ = 2 * L * barD := by ring
  have hint_all : Integrable (fun σ ↦ ∑ n ∈ Finset.range N_H, ∑ r ∈ Finset.range H,
      (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
        f (n * H + r) (z n σ))) (expVecMeasure N η) :=
    integrable_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun r hr ↦ hterm_int n hn r hr
  refine ⟨hint_all, ?_⟩
  have hsingle_nr : ∀ n ∈ Finset.range N_H, ∀ r ∈ Finset.range H,
      ∫ σ, (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ)) ∂(expVecMeasure N η) ≤
        L * (1 - γ) ^ r * (2 * κ * barD * ν ^ n +
          (2 * κ ^ 3 / γ) *
            (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD * (4 : ℝ) +
              6 * ε / ((H : ℝ) * L) * (2 : ℝ))) := by
    intro n hn r hr
    have hn_lt : n < N_H := Finset.mem_range.mp hn
    have hr_lt : r < H := Finset.mem_range.mp hr
    have ht_lt : n * H + r < N_H * H := by
      calc
        n * H + r < n * H + H := Nat.add_lt_add_left hr_lt _
        _ = (n + 1) * H := (Nat.succ_mul n H).symm
        _ ≤ N_H * H := Nat.mul_le_mul_right H hn_lt
    have hdiff_int : ∀ m ∈ Finset.range n,
        Integrable (fun σ ↦ ‖z m σ - z n σ‖) (expVecMeasure N η) := by
      intro m hm
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hmeas_d : Measurable fun σ ↦ ‖z m σ - z n σ‖ :=
        continuous_norm.measurable.comp ((hz_meas m (le_trans hm_lt.le hn_lt.le)).sub
          (hz_meas n hn_lt.le))
      refine Integrable.of_bound hmeas_d.aestronglyMeasurable (2 * barD)
        (ae_of_all _ fun σ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc
        ‖z m σ - z n σ‖ ≤ ‖z m σ‖ + ‖z n σ‖ := norm_sub_le _ _
        _ ≤ barD + barD := add_le_add (hz_norm_all m σ) (hz_norm_all n σ)
        _ = 2 * barD := by ring
    have hstab_m : ∀ m ∈ Finset.range n,
        ∫ σ, ‖z m σ - z n σ‖ ∂(expVecMeasure N η) ≤
          50 * η * ((n - m : ℕ) : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
            6 * ε / (((n - m : ℕ) : ℝ) * (H : ℝ) * L) := by
      intro m hm
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hh_pos : 0 < n - m := Nat.sub_pos_of_lt hm_lt
      have hmn_eq : m + (n - m) = n := Nat.add_sub_of_le hm_lt.le
      have hz_ball_all : ∀ x ∈ Z, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD :=
        fun x hx ↦ Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le (hZ_bound x hx))
      obtain ⟨_, hle⟩ := expected_batched_ftpl_norm_stability_le_fifty (N := N) hη hL hε hbarD
        hH hh_pos ⟨z 0 0, hz_mem_all 0 0⟩ hZ_coord
        (fun t x hx y hy ↦ hf_lip t x (hz_ball_all x hx) y (hz_ball_all y hy))
        (hz_meas m (le_trans hm_lt.le hn_lt.le))
        (by rw [hmn_eq]; exact hz_meas n hn_lt.le)
        (hz_mem_all m)
        (fun σ ↦ by rw [hmn_eq]; exact hz_mem_all n σ)
        (fun σ hσ ↦ hz_opt σ hσ m (le_trans hm_lt.le hn_lt.le))
        (fun σ hσ ↦ by rw [hmn_eq]; exact hz_opt σ hσ n hn_lt.le)
      have hsymm : (fun σ ↦ ‖z m σ - z n σ‖) = fun σ ↦ ‖z (m + (n - m)) σ - z m σ‖ := by
        ext σ
        rw [hmn_eq, norm_sub_rev]
      rw [hsymm]
      exact hle
    have hseries_stab :
        ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) *
            (∫ σ, ‖z m σ - z n σ‖ ∂(expVecMeasure N η)) ≤
          50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD * (4 : ℝ) +
            6 * ε / ((H : ℝ) * L) * (2 : ℝ) := by
      have hterm_m : ∀ m ∈ Finset.range n,
          ν ^ (n - 1 - m) * (∫ σ, ‖z m σ - z n σ‖ ∂(expVecMeasure N η)) ≤
            (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD) *
                (((n - 1 - m + 1 : ℕ) : ℝ) * ν ^ (n - 1 - m)) +
              (6 * ε / ((H : ℝ) * L)) * ν ^ (n - 1 - m) := by
        intro m hm
        have hm_lt : m < n := Finset.mem_range.mp hm
        have hsub_eq : n - 1 - m + 1 = n - m := by omega
        have hnm_ge1 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m)
        have hHL_pos : 0 < (H : ℝ) * L := by positivity
        have hdiv_le : 6 * ε / (((n - m : ℕ) : ℝ) * (H : ℝ) * L) ≤ 6 * ε / ((H : ℝ) * L) := by
          rw [show ((n - m : ℕ) : ℝ) * (H : ℝ) * L = ((n - m : ℕ) : ℝ) * ((H : ℝ) * L) by ring]
          exact div_le_div_of_nonneg_left (by positivity) hHL_pos
            (le_mul_of_one_le_left hHL_pos.le hnm_ge1)
        calc
          ν ^ (n - 1 - m) * (∫ σ, ‖z m σ - z n σ‖ ∂(expVecMeasure N η))
              ≤ ν ^ (n - 1 - m) *
                  (50 * η * ((n - m : ℕ) : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
                    6 * ε / (((n - m : ℕ) : ℝ) * (H : ℝ) * L)) :=
                mul_le_mul_of_nonneg_left (hstab_m m hm) (pow_nonneg hν0 _)
          _ ≤ ν ^ (n - 1 - m) *
                (50 * η * ((n - 1 - m + 1 : ℕ) : ℝ) * (H : ℝ) * L * (N : ℝ) ^ 2 * barD +
                  6 * ε / ((H : ℝ) * L)) := by
                rw [hsub_eq]
                gcongr
          _ = (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD) *
                  (((n - 1 - m + 1 : ℕ) : ℝ) * ν ^ (n - 1 - m)) +
                (6 * ε / ((H : ℝ) * L)) * ν ^ (n - 1 - m) := by ring
      have hsum1 : ∑ m ∈ Finset.range n,
          (((n - 1 - m + 1 : ℕ) : ℝ) * ν ^ (n - 1 - m)) ≤ 4 := by
        have hrev : ∑ m ∈ Finset.range n, (((n - 1 - m + 1 : ℕ) : ℝ) * ν ^ (n - 1 - m)) =
            ∑ k ∈ Finset.range n, ((k + 1 : ℝ) * ν ^ k) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Finset.sum_range_reflect (fun k ↦ ((k + 1 : ℝ) * ν ^ k)) n
        rw [hrev]
        exact (sum_succ_mul_pow_le_inv_sq hν0 hν_lt1 n).trans hinv_1ν_sq
      have hsum2 : ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) ≤ 2 := by
        have hrev : ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) =
            ∑ k ∈ Finset.range n, ν ^ k := Finset.sum_range_reflect (fun k ↦ ν ^ k) n
        rw [hrev]
        exact (sum_pow_le_inv_one_sub hν0 hν_lt1 n).trans hinv_1ν
      calc
        ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * (∫ σ, ‖z m σ - z n σ‖ ∂(expVecMeasure N η))
            ≤ ∑ m ∈ Finset.range n,
                ((50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD) *
                    (((n - 1 - m + 1 : ℕ) : ℝ) * ν ^ (n - 1 - m)) +
                  (6 * ε / ((H : ℝ) * L)) * ν ^ (n - 1 - m)) :=
              Finset.sum_le_sum hterm_m
        _ = (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD) *
                (∑ m ∈ Finset.range n, (((n - 1 - m + 1 : ℕ) : ℝ) * ν ^ (n - 1 - m))) +
              (6 * ε / ((H : ℝ) * L)) * ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD) * 4 +
              (6 * ε / ((H : ℝ) * L)) * 2 := by gcongr
    set rhs : EuclideanSpace ℝ (Fin N) → ℝ := fun σ ↦
      L * ((1 - γ) ^ r * (2 * κ * barD * ν ^ n +
        (2 * κ ^ 3 / γ) * ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖z m σ - z n σ‖))
    have hrhs_int : Integrable rhs (expVecMeasure N η) := by
      have hsum_int : Integrable (fun σ ↦
          ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) * ‖z m σ - z n σ‖) (expVecMeasure N η) :=
        integrable_finsetSum _ fun m hm ↦ (hdiff_int m hm).const_mul _
      exact (((integrable_const _).add (hsum_int.const_mul _)).const_mul _).const_mul _
    have hpt : ∀ σ,
        f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ) ≤ rhs σ := by
      intro σ
      have hx_b : batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm (n * H + r) ht_lt σ
      have hz_b : z n σ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm_all n σ
      calc
        f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
            f (n * H + r) (z n σ)
            ≤ |f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
                f (n * H + r) (z n σ)| := le_abs_self _
        _ ≤ L * ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r) - z n σ‖ :=
              hf_lip (n * H + r) _ hx_b _ hz_b
        _ ≤ rhs σ := by
              refine mul_le_mul_of_nonneg_left ?_ hL.le
              exact norm_batchedNominalTrajectory_batch_sub_le hN hbarD hH hx₀ (hPol σ)
                (fun m ↦ hz_norm_all m σ) n r hr_lt
    calc
      ∫ σ, (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
          f (n * H + r) (z n σ)) ∂(expVecMeasure N η)
          ≤ ∫ σ, rhs σ ∂(expVecMeasure N η) :=
            integral_mono (hterm_int n hn r hr) hrhs_int hpt
      _ = L * ((1 - γ) ^ r * (2 * κ * barD * ν ^ n +
            (2 * κ ^ 3 / γ) *
              ∑ m ∈ Finset.range n, ν ^ (n - 1 - m) *
                (∫ σ, ‖z m σ - z n σ‖ ∂(expVecMeasure N η)))) := by
            dsimp [rhs]
            rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _)
              ((integrable_finsetSum _ fun m hm ↦ (hdiff_int m hm).const_mul _).const_mul _),
              integral_const, integral_const_mul,
              integral_finsetSum _ fun m hm ↦ (hdiff_int m hm).const_mul _]
            simp only [probReal_univ, one_smul, integral_const_mul]
      _ ≤ L * (1 - γ) ^ r * (2 * κ * barD * ν ^ n +
            (2 * κ ^ 3 / γ) *
              (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD * (4 : ℝ) +
                6 * ε / ((H : ℝ) * L) * (2 : ℝ))) := by
            rw [mul_assoc L]
            gcongr
  have hgeom_H : ∑ r ∈ Finset.range H, (1 - γ) ^ r ≤ 1 / γ := by
    have hsub_eq : 1 - (1 - γ) = γ := by ring
    simpa [hsub_eq] using sum_pow_le_inv_one_sub h1γ (by linarith) H
  have hgeom_NH : ∑ n ∈ Finset.range N_H, ν ^ n ≤ 2 :=
    (sum_pow_le_inv_one_sub hν0 hν_lt1 N_H).trans hinv_1ν
  have hbatch_n : ∀ n ∈ Finset.range N_H,
      ∫ σ, (∑ r ∈ Finset.range H,
          (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
            f (n * H + r) (z n σ))) ∂(expVecMeasure N η) ≤
        (L / γ) * (2 * κ * barD * ν ^ n +
          (2 * κ ^ 3 / γ) *
            (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD * (4 : ℝ) +
              6 * ε / ((H : ℝ) * L) * (2 : ℝ))) := by
    intro n hn
    rw [integral_finsetSum _ fun r hr ↦ hterm_int n hn r hr]
    set C_n : ℝ := 2 * κ * barD * ν ^ n +
      (2 * κ ^ 3 / γ) *
        (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD * (4 : ℝ) +
          6 * ε / ((H : ℝ) * L) * (2 : ℝ))
    have hCn_nonneg : 0 ≤ C_n := by positivity
    calc
      ∑ r ∈ Finset.range H,
          ∫ σ, (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
            f (n * H + r) (z n σ)) ∂(expVecMeasure N η)
          ≤ ∑ r ∈ Finset.range H, (L * C_n) * (1 - γ) ^ r := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            exact (hsingle_nr n hn r hr).trans_eq (by ring)
      _ = (L * C_n) * ∑ r ∈ Finset.range H, (1 - γ) ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ (L * C_n) * (1 / γ) := mul_le_mul_of_nonneg_left hgeom_H (by positivity)
      _ = (L / γ) * C_n := by ring
  rw [integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun r hr ↦ hterm_int n hn r hr]
  set C_const : ℝ := (2 * κ ^ 3 / γ) *
    (50 * η * (H : ℝ) * L * (N : ℝ) ^ 2 * barD * (4 : ℝ) + 6 * ε / ((H : ℝ) * L) * (2 : ℝ))
  have hH_pos' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc
    ∑ n ∈ Finset.range N_H,
        ∫ σ, (∑ r ∈ Finset.range H,
            (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
              f (n * H + r) (z n σ))) ∂(expVecMeasure N η)
        ≤ ∑ n ∈ Finset.range N_H,
            ((2 * κ * L * barD / γ) * ν ^ n + (L / γ) * C_const) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact (hbatch_n n hn).trans_eq (by dsimp [C_const]; ring)
    _ = (2 * κ * L * barD / γ) * (∑ n ∈ Finset.range N_H, ν ^ n) +
          (N_H : ℝ) * ((L / γ) * C_const) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
    _ ≤ (2 * κ * L * barD / γ) * 2 + (N_H : ℝ) * ((L / γ) * C_const) := by gcongr
    _ = 4 * κ * L * barD / γ +
          50 * η * (N : ℝ) ^ 2 * ((N_H * H : ℕ) : ℝ) * L ^ 2 * barD * (8 * κ ^ 3 / γ ^ 2) +
          ε * (24 * (N_H : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2)) := by
          dsimp [C_const]
          push_cast
          field_simp [hγ0.ne', hL.ne', hH_pos'.ne']
          ring

/-- Complexity constant $C(\gamma, \kappa) = 1 - \frac{\ln(2 \kappa)}{\ln(1 - \gamma)} +
\frac{8 \kappa^3}{\gamma^2}$ appearing in Theorem 8 (`root.tex:378-389`). -/
@[expose] noncomputable def regretComplexityFactor (γ κ : ℝ) : ℝ :=
  1 - Real.log (2 * κ) / Real.log (1 - γ) + 8 * κ ^ 3 / γ ^ 2

/-- Definitional unfolding of `regretComplexityFactor`. -/
lemma regretComplexityFactor_def (γ κ : ℝ) :
    regretComplexityFactor γ κ =
      1 - Real.log (2 * κ) / Real.log (1 - γ) + 8 * κ ^ 3 / γ ^ 2 :=
  rfl

/-- Positivity of `regretComplexityFactor γ κ` for $\gamma \in (0, 1)$ and $\kappa \ge 1$. -/
theorem regretComplexityFactor_pos {γ κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hκ : 1 ≤ κ) :
    0 < regretComplexityFactor γ κ := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h1γ_lt : 1 - γ < 1 := by linarith
  have hlog_neg : Real.log (1 - γ) < 0 := Real.log_neg h1γ_pos h1γ_lt
  have hnum_nonneg : 0 ≤ Real.log (2 * κ) := Real.log_nonneg (by linarith)
  have hdiv_nonpos : Real.log (2 * κ) / Real.log (1 - γ) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hnum_nonneg hlog_neg.le
  have hterm3 : 0 < 8 * κ ^ 3 / γ ^ 2 := by positivity
  rw [regretComplexityFactor_def]
  linarith

/-- Learning rate $\eta = \left(5 L \sqrt{2 N T \left(1 - \frac{\ln(2 \kappa)}{\ln(1 - \gamma)} +
\frac{8 \kappa^3}{\gamma^2}\right)}\right)^{-1}$ specified in Theorem 8
(`root.tex:378-389`). -/
@[expose] noncomputable def batchLearningRate (L : ℝ) (N T : ℕ) (γ κ : ℝ) : ℝ :=
  (5 * L * Real.sqrt (2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ))⁻¹

/-- Definitional unfolding of `batchLearningRate`. -/
lemma batchLearningRate_def (L : ℝ) (N T : ℕ) (γ κ : ℝ) :
    batchLearningRate L N T γ κ =
      (5 * L * Real.sqrt (2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ))⁻¹ :=
  rfl

/-- Positivity of `batchLearningRate L N T γ κ` when `0 < L`, `0 < N`, `0 < T`,
$\gamma \in (0, 1)$, and $\kappa \ge 1$. -/
theorem batchLearningRate_pos {L γ κ : ℝ} (hL : 0 < L) {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hκ : 1 ≤ κ) :
    0 < batchLearningRate L N T γ κ := by
  have hC : 0 < regretComplexityFactor γ κ := regretComplexityFactor_pos hγ0 hγ1 hκ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [batchLearningRate_def]
  positivity

/-- Re-balanced learning rate $\eta' = \left(5 L \sqrt{N T C(\gamma, \kappa)}\right)^{-1}$
corresponding to the corrected $2 \bar D N / \eta$ perturbation bound in Term $(A)$. -/
noncomputable def rebalancedBatchLearningRate (L : ℝ) (N T : ℕ) (γ κ : ℝ) : ℝ :=
  (5 * L * Real.sqrt ((N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ))⁻¹

/-- Positivity of `rebalancedBatchLearningRate L N T γ κ`. -/
theorem rebalancedBatchLearningRate_pos {L γ κ : ℝ} (hL : 0 < L) {N T : ℕ} (hN : 0 < N)
    (hT : 0 < T) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hκ : 1 ≤ κ) :
    0 < rebalancedBatchLearningRate L N T γ κ := by
  have hC : 0 < regretComplexityFactor γ κ := regretComplexityFactor_pos hγ0 hγ1 hκ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [rebalancedBatchLearningRate]
  positivity

/-- General expected steady-state regret bound for Algorithm 1 at arbitrary positive learning rate
`η > 0` and horizon `T : ℕ` (including any residual partial batch `T % H < H` when `H ∤ T`). -/
theorem expected_batched_control_regret_le {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ η L ε U : ℝ} (hN : 0 < N) (hη : 0 < η) (hL : 0 < L)
    (hε : 0 ≤ ε) (hU_nonneg : 0 ≤ U) (hγ1 : γ < 1)
    {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : ∀ v ∈ Uset, ‖v‖ ≤ U)
    (x₀ : EuclideanSpace ℝ (Fin N)) (T : ℕ)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)), |f t x - f t y| ≤ L * ‖x - y‖)
    {Kseq : EuclideanSpace ℝ (Fin N) → ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin M)}
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hPol : ∀ σ, IsValidBatchPolicy A B γ κ Uset (Kseq σ) (vseq σ) (fun n ↦ z n σ))
    (hz_meas : ∀ n ≤ T / batchSizeOf γ κ, Measurable (z n))
    (hx_meas : ∀ t < T, Measurable fun σ ↦
      batchedNominalTrajectory A B (batchSizeOf γ κ) x₀ (Kseq σ) (vseq σ) t)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ T / batchSizeOf γ κ,
      IsApproxMinOn
        (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost (batchSizeOf γ κ) f m x)
        (closedLoopSteadyStates A B γ κ Uset) ε (z n σ)) :
    let H : ℕ := batchSizeOf γ κ
    let barD : ℝ := max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)
    let Z : Set (EuclideanSpace ℝ (Fin N)) := closedLoopSteadyStates A B γ κ Uset
    ∫ σ, steadyStateRegret T f Z
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η) ≤
      50 * η * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ +
        2 * barD * (N : ℝ) / η + 4 * κ * L * barD / γ +
        ε * (7 * ((T / H : ℕ) : ℝ) + 1 + 24 * ((T / H : ℕ) : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2)) +
        if H ∣ T then 0 else 2 * (H : ℝ) * L * barD := by
  intro H barD Z
  have : IsProbabilityMeasure (expVecMeasure N η) := isProbabilityMeasure_expVecMeasure N hη
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0 0) := (hPol 0 0).1
  have hγ0 : 0 < γ := hK0.gamma_pos
  have hκ0 : 0 ≤ κ := hK0.kappa_nonneg
  have h1κ : 1 ≤ κ := hK0.one_le_kappa hN
  have hH_pos : 0 < H := batchSizeOf_pos hγ0 hγ1 h1κ
  have hcontract : κ * (1 - γ) ^ H ≤ 1 / 2 := mul_one_sub_pow_batchSizeOf_le_half hγ0 hγ1 h1κ
  have hH_le : (H : ℝ) ≤ 1 - Real.log (2 * κ) / Real.log (1 - γ) := batchSizeOf_le hγ0 hγ1 h1κ
  have hZ_bound : ∀ w ∈ Z, ‖w‖ ≤ barD := fun w hw ↦
    (norm_le_of_mem_closedLoopSteadyStates hw hU).trans (le_max_right _ _)
  have hZ_coord : ∀ w ∈ Z, ∀ i : Fin N, |w i| ≤ barD := fun w hw i ↦
    (Real.norm_eq_abs (w i) ▸ PiLp.norm_apply_le w i).trans (hZ_bound w hw)
  have hx_bound : ∀ t : ℕ, ∀ σ,
      ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) t‖ ≤ barD := fun t σ ↦
    (norm_batchedNominalTrajectory_le hU_nonneg hU hH_pos hcontract x₀ (hPol σ) t).trans
      (le_max_left _ _)
  have hx₀_le : ‖x₀‖ ≤ barD := by simpa using hx_bound 0 0
  have hbarD : 0 ≤ barD := le_trans (norm_nonneg x₀) hx₀_le
  set N_H : ℕ := T / H
  have hNH_H_le : N_H * H ≤ T := Nat.div_mul_le_self T H
  have hf_lip_Z : ∀ t, ∀ x ∈ Z, ∀ y ∈ Z, |f t x - f t y| ≤ L * ‖x - y‖ := fun t x hx y hy ↦
    hf_lip t x (Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le (hZ_bound x hx)))
      y (Metric.mem_closedBall.mpr ((dist_zero_right y).trans_le (hZ_bound y hy)))
  obtain ⟨hintB, hleB⟩ := expected_tracking_cost_le hN hη hL hε hH_pos hcontract hZ_bound hx₀_le
    hf_lip hPol hz_meas (fun t ht ↦ hx_meas t (lt_of_lt_of_le ht hNH_H_le))
    (fun t _ σ ↦ hx_bound t σ) hz_opt
  set termB : EuclideanSpace ℝ (Fin N) → ℝ := fun σ ↦
    ∑ n ∈ Finset.range N_H, ∑ r ∈ Finset.range H,
      (f (n * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (n * H + r)) -
        f (n * H + r) (z n σ))
  have hNH_H_real : ((N_H * H : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hNH_H_le
  have hquad_le : 50 * η * (H : ℝ) * ((N_H * H : ℕ) : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD +
      50 * η * (N : ℝ) ^ 2 * ((N_H * H : ℕ) : ℝ) * L ^ 2 * barD * (8 * κ ^ 3 / γ ^ 2) ≤
      50 * η * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ := by
    have hnonneg_base : 0 ≤ 50 * η * (N : ℝ) ^ 2 * L ^ 2 * barD := by positivity
    calc
      50 * η * (H : ℝ) * ((N_H * H : ℕ) : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD +
          50 * η * (N : ℝ) ^ 2 * ((N_H * H : ℕ) : ℝ) * L ^ 2 * barD * (8 * κ ^ 3 / γ ^ 2)
          = (50 * η * (N : ℝ) ^ 2 * L ^ 2 * barD) * ((N_H * H : ℕ) : ℝ) *
              ((H : ℝ) + 8 * κ ^ 3 / γ ^ 2) := by ring
      _ ≤ (50 * η * (N : ℝ) ^ 2 * L ^ 2 * barD) * (T : ℝ) *
            regretComplexityFactor γ κ := by
            rw [regretComplexityFactor_def]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hNH_H_real hnonneg_base)
              (by linarith) (by positivity) (mul_nonneg hnonneg_base (Nat.cast_nonneg T))
      _ = 50 * η * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ := by ring
  set rhs : ℝ := 50 * η * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ +
    2 * barD * (N : ℝ) / η + 4 * κ * L * barD / γ +
    ε * (7 * (N_H : ℝ) + 1 + 24 * (N_H : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2)) +
    if H ∣ T then 0 else 2 * (H : ℝ) * L * barD
  have h_forall_zStar : ∀ zStar ∈ Z,
      Integrable (fun σ ↦ cumulativeCost T f
          (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) -
        ∑ t ∈ Finset.range T, f t zStar) (expVecMeasure N η) ∧
      ∫ σ, (cumulativeCost T f (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) -
        ∑ t ∈ Finset.range T, f t zStar) ∂(expVecMeasure N η) ≤ rhs := by
    intro zStar hzStar
    obtain ⟨hintA, hleA⟩ := expected_batched_ftpl_regret_le_fifty (N := N) hη hL hε hbarD hH_pos
      (rfl : N_H * H = N_H * H) hZ_coord hzStar hf_lip_Z hz_meas
      (fun n _ σ ↦ (hPol σ).mem_closedLoopSteadyStates n) hz_opt
    set termA : EuclideanSpace ℝ (Fin N) → ℝ := fun σ ↦
      ∑ n ∈ Finset.range N_H, (batchCost H f n (z n σ) - batchCost H f n zStar)
    set remFn : EuclideanSpace ℝ (Fin N) → ℝ := fun σ ↦
      ∑ r ∈ Finset.range (T % H),
        (f (N_H * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r)) -
          f (N_H * H + r) zStar)
    have hrem_int : Integrable remFn (expVecMeasure N η) := by
      refine integrable_finsetSum _ fun r hr ↦ ?_
      have hr_mod : r < T % H := Finset.mem_range.mp hr
      have ht_lt : N_H * H + r < T := by
        have hdiv : N_H * H + T % H = T := by
          simpa [N_H, Nat.mul_comm] using Nat.div_add_mod T H
        omega
      have hx_b : ∀ σ, batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD := fun σ ↦
        Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hx_bound (N_H * H + r) σ))
      have hmeas_r : Measurable fun σ ↦
          f (N_H * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r)) -
            f (N_H * H + r) zStar :=
        (measurable_comp_closedBall_of_lip (hf_lip (N_H * H + r))
          (hx_meas (N_H * H + r) ht_lt) hx_b).sub measurable_const
      refine Integrable.of_bound hmeas_r.aestronglyMeasurable (2 * L * barD)
        (ae_of_all _ fun σ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hzS_b : zStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD :=
        Metric.mem_closedBall.mpr ((dist_zero_right zStar).trans_le (hZ_bound zStar hzStar))
      calc
        |f (N_H * H + r) (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r)) -
            f (N_H * H + r) zStar|
            ≤ L * ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r) - zStar‖ :=
              hf_lip (N_H * H + r) _ (hx_b σ) _ hzS_b
        _ ≤ L * (2 * barD) := by
              refine mul_le_mul_of_nonneg_left ?_ hL.le
              calc
                ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r) - zStar‖
                    ≤ ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r)‖ +
                        ‖zStar‖ := norm_sub_le _ _
                _ ≤ barD + barD := add_le_add (hx_bound (N_H * H + r) σ) (hZ_bound zStar hzStar)
                _ = 2 * barD := by ring
        _ = 2 * L * barD := by ring
    have hrem_bound : ∫ σ, remFn σ ∂(expVecMeasure N η) ≤
        if H ∣ T then 0 else 2 * (H : ℝ) * L * barD := by
      split_ifs with hdvd
      · have hmod0 : T % H = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hrem0 : remFn = fun _ ↦ 0 := by
          ext σ
          simp [remFn, hmod0]
        rw [hrem0, integral_zero]
      · have hmod_le : ((T % H : ℕ) : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast (Nat.mod_lt T hH_pos).le
        have hpt_rem : ∀ σ, remFn σ ≤ 2 * (H : ℝ) * L * barD := by
          intro σ
          have hzS_b : zStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD :=
            Metric.mem_closedBall.mpr ((dist_zero_right zStar).trans_le (hZ_bound zStar hzStar))
          calc
            remFn σ ≤ ∑ r ∈ Finset.range (T % H),
                |f (N_H * H + r)
                    (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r)) -
                  f (N_H * H + r) zStar| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
            _ ≤ ∑ _r ∈ Finset.range (T % H), L * (2 * barD) := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  have hx_b : batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r) ∈
                      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) barD :=
                    Metric.mem_closedBall.mpr
                      ((dist_zero_right _).trans_le (hx_bound (N_H * H + r) σ))
                  refine (hf_lip (N_H * H + r) _ hx_b _ hzS_b).trans
                    (mul_le_mul_of_nonneg_left ?_ hL.le)
                  calc
                    ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r) - zStar‖
                        ≤ ‖batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ) (N_H * H + r)‖ +
                            ‖zStar‖ := norm_sub_le _ _
                    _ ≤ barD + barD := add_le_add (hx_bound (N_H * H + r) σ) (hZ_bound zStar hzStar)
                    _ = 2 * barD := by ring
            _ = ((T % H : ℕ) : ℝ) * (L * (2 * barD)) := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (H : ℝ) * (L * (2 * barD)) := by gcongr
            _ = 2 * (H : ℝ) * L * barD := by ring
        calc
          ∫ σ, remFn σ ∂(expVecMeasure N η)
              ≤ ∫ _σ, (2 * (H : ℝ) * L * barD) ∂(expVecMeasure N η) :=
                integral_mono hrem_int (integrable_const _) hpt_rem
          _ = 2 * (H : ℝ) * L * barD := by simp
    have hdiff_eq : (fun σ ↦ cumulativeCost T f
          (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) -
        ∑ t ∈ Finset.range T, f t zStar) =
        fun σ ↦ termA σ + termB σ + remFn σ := by
      ext σ
      exact cumulativeCost_sub_eq_batched_add_rem T H f _ (fun n ↦ z n σ) zStar
    rw [hdiff_eq]
    refine ⟨(hintA.add hintB).add hrem_int, ?_⟩
    have hint_split : ∫ σ, (termA σ + termB σ + remFn σ) ∂(expVecMeasure N η) =
        (∫ σ, termA σ ∂(expVecMeasure N η)) + (∫ σ, termB σ ∂(expVecMeasure N η)) +
          (∫ σ, remFn σ ∂(expVecMeasure N η)) := by
      have h1 := integral_add (hintA.add hintB) hrem_int
      have h2 := integral_add hintA hintB
      simpa [Pi.add_apply] using h1.trans (congrArg (· + ∫ σ, remFn σ ∂(expVecMeasure N η)) h2)
    calc
      ∫ σ, (termA σ + termB σ + remFn σ) ∂(expVecMeasure N η)
          = (∫ σ, termA σ ∂(expVecMeasure N η)) + (∫ σ, termB σ ∂(expVecMeasure N η)) +
              (∫ σ, remFn σ ∂(expVecMeasure N η)) := hint_split
      _ ≤ (50 * η * (H : ℝ) * ((N_H * H : ℕ) : ℝ) * L ^ 2 * (N : ℝ) ^ 2 * barD +
              2 * barD * (N : ℝ) / η + ε * (7 * (N_H : ℝ) + 1)) +
            (4 * κ * L * barD / γ +
              50 * η * (N : ℝ) ^ 2 * ((N_H * H : ℕ) : ℝ) * L ^ 2 * barD * (8 * κ ^ 3 / γ ^ 2) +
              ε * (24 * (N_H : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2))) +
            (if H ∣ T then 0 else 2 * (H : ℝ) * L * barD) := by
            gcongr
      _ ≤ rhs := by
            dsimp [rhs]
            linarith
  set z₀ : EuclideanSpace ℝ (Fin N) := z 0 0
  have hz₀ : z₀ ∈ Z := (hPol 0).mem_closedLoopSteadyStates 0
  obtain ⟨hint_diff₀, _⟩ := h_forall_zStar z₀ hz₀
  set c_inf : ℝ := sInf ((fun w ↦ ∑ t ∈ Finset.range T, f t w) '' Z)
  have hcost_int : Integrable (fun σ ↦ cumulativeCost T f
      (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ))) (expVecMeasure N η) := by
    have h_eq : (fun σ ↦ cumulativeCost T f
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ))) =
        fun σ ↦ (cumulativeCost T f
          (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) -
            ∑ t ∈ Finset.range T, f t z₀) + ∑ t ∈ Finset.range T, f t z₀ := by
      ext σ; ring
    rw [h_eq]
    exact hint_diff₀.add (integrable_const _)
  have hinf_ge : (∫ σ, cumulativeCost T f
      (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η)) - rhs ≤
      c_inf := by
    refine le_csInf ⟨∑ t ∈ Finset.range T, f t z₀, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨zStar, hzStar, rfl⟩
    obtain ⟨_, hle_zStar⟩ := h_forall_zStar zStar hzStar
    rw [integral_sub hcost_int (integrable_const _), integral_const] at hle_zStar
    simp only [probReal_univ, one_smul] at hle_zStar
    linarith
  have hreg_eq : ∫ σ, steadyStateRegret T f Z
      (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η) =
      (∫ σ, cumulativeCost T f
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η)) - c_inf := by
    simp only [steadyStateRegret_def, c_inf]
    rw [integral_sub hcost_int (integrable_const _), integral_const]
    simp
  rw [hreg_eq]
  linarith

private lemma expected_batched_control_regret_le_of_lead {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ η L ε c_eps U lead : ℝ} (hN : 0 < N) {T : ℕ} (hT : 0 < T)
    (hη : 0 < η) (hL : 0 < L) (hε0 : 0 ≤ ε) (hε_rate : ε ≤ c_eps / (T : ℝ)) (hU_nonneg : 0 ≤ U)
    (hγ1 : γ < 1) {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : ∀ v ∈ Uset, ‖v‖ ≤ U)
    (x₀ : EuclideanSpace ℝ (Fin N))
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)), |f t x - f t y| ≤ L * ‖x - y‖)
    {Kseq : EuclideanSpace ℝ (Fin N) → ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin M)}
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hPol : ∀ σ, IsValidBatchPolicy A B γ κ Uset (Kseq σ) (vseq σ) (fun n ↦ z n σ))
    (hz_meas : ∀ n ≤ T / batchSizeOf γ κ, Measurable (z n))
    (hx_meas : ∀ t < T, Measurable fun σ ↦
      batchedNominalTrajectory A B (batchSizeOf γ κ) x₀ (Kseq σ) (vseq σ) t)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ T / batchSizeOf γ κ,
      IsApproxMinOn
        (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost (batchSizeOf γ κ) f m x)
        (closedLoopSteadyStates A B γ κ Uset) ε (z n σ))
    (hlead :
      let barD : ℝ := max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)
      50 * η * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ +
        2 * barD * (N : ℝ) / η ≤ lead) :
    let H : ℕ := batchSizeOf γ κ
    let barD : ℝ := max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)
    let Z : Set (EuclideanSpace ℝ (Fin N)) := closedLoopSteadyStates A B γ κ Uset
    ∫ σ, steadyStateRegret T f Z
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η) ≤
      lead + 4 * κ * L * barD / γ + c_eps * (8 + 24 * κ ^ 3 / γ ^ 2) +
        2 * (H : ℝ) * L * barD := by
  intro H barD Z
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0 0) := (hPol 0 0).1
  have hγ0 : 0 < γ := hK0.gamma_pos
  have h1κ : 1 ≤ κ := hK0.one_le_kappa hN
  have hH_pos : 0 < H := batchSizeOf_pos hγ0 hγ1 h1κ
  have hgen := expected_batched_control_regret_le hN hη hL hε0 hU_nonneg hγ1 hU x₀ T hf_lip
    hPol hz_meas hx_meas hz_opt
  dsimp only at hgen hlead
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH_pos
  have hbarD : 0 ≤ barD := le_trans (norm_nonneg x₀)
    ((norm_batchedNominalTrajectory_le hU_nonneg hU hH_pos
      (mul_one_sub_pow_batchSizeOf_le_half hγ0 hγ1 h1κ) x₀ (hPol 0) 0).trans (le_max_left _ _))
  have hNH_le_T : ((T / H : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.div_le_self T H)
  have heps_term :
      ε * (7 * ((T / H : ℕ) : ℝ) + 1 + 24 * ((T / H : ℕ) : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2)) ≤
        c_eps * (8 + 24 * κ ^ 3 / γ ^ 2) := by
    have hbrack_le :
        7 * ((T / H : ℕ) : ℝ) + 1 + 24 * ((T / H : ℕ) : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2) ≤
          (T : ℝ) * (8 + 24 * κ ^ 3 / γ ^ 2) := by
      have hdiv_H : 24 * ((T / H : ℕ) : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2) ≤
          24 * (T : ℝ) * κ ^ 3 / γ ^ 2 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity)
          (le_mul_of_one_le_left (sq_nonneg γ) hH_ge1)
      have h1_le_T : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      calc
        7 * ((T / H : ℕ) : ℝ) + 1 + 24 * ((T / H : ℕ) : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2)
            ≤ 7 * (T : ℝ) + (T : ℝ) + 24 * (T : ℝ) * κ ^ 3 / γ ^ 2 := by gcongr
        _ = (T : ℝ) * (8 + 24 * κ ^ 3 / γ ^ 2) := by ring
    calc
      ε * (7 * ((T / H : ℕ) : ℝ) + 1 + 24 * ((T / H : ℕ) : ℝ) * κ ^ 3 / ((H : ℝ) * γ ^ 2))
          ≤ ε * ((T : ℝ) * (8 + 24 * κ ^ 3 / γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbrack_le hε0
      _ ≤ (c_eps / (T : ℝ)) * ((T : ℝ) * (8 + 24 * κ ^ 3 / γ ^ 2)) :=
            mul_le_mul_of_nonneg_right hε_rate (by positivity)
      _ = c_eps * (8 + 24 * κ ^ 3 / γ ^ 2) := by field_simp [hT'.ne']
  have hrem_le : (if H ∣ T then (0 : ℝ) else 2 * (H : ℝ) * L * barD) ≤ 2 * (H : ℝ) * L * barD := by
    split_ifs
    · positivity
    · exact le_rfl
  linarith

/-- Main $\mathcal{O}(\sqrt{T})$ regret theorem (Theorem 8, `root.tex:378-389`):
picking inputs according to Algorithm 1 with batch size $H = \mathrm{batchSizeOf}(\gamma, \kappa)$,
learning rate $\eta = \mathrm{batchLearningRate}(L, N, T, \gamma, \kappa)$, and oracle accuracy
$\varepsilon \le c_\varepsilon / T$ (`0 < T`, `0 < N`, `0 < L`, $\gamma \in (0, 1)$) guarantees
$\mathbb{E}[\mathcal{R}_{\mathcal{Z}}(T)] \le
15 N L \bar D \sqrt{2 N T \left(1 - \frac{\ln(2\kappa)}{\ln(1-\gamma)} +
\frac{8\kappa^3}{\gamma^2}\right)} + \frac{4 \kappa L \bar D}{\gamma} +
c_\varepsilon \left(8 + \frac{24 \kappa^3}{\gamma^2}\right) + 2 H L \bar D$. -/
theorem expected_batched_control_regret_le_sqrtT {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ L ε c_eps U : ℝ} (hN : 0 < N) {T : ℕ} (hT : 0 < T)
    (hL : 0 < L) (hε0 : 0 ≤ ε) (hε_rate : ε ≤ c_eps / (T : ℝ)) (hU_nonneg : 0 ≤ U)
    (hγ1 : γ < 1) {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : ∀ v ∈ Uset, ‖v‖ ≤ U)
    (x₀ : EuclideanSpace ℝ (Fin N))
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)), |f t x - f t y| ≤ L * ‖x - y‖)
    {Kseq : EuclideanSpace ℝ (Fin N) → ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin M)}
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hPol : ∀ σ, IsValidBatchPolicy A B γ κ Uset (Kseq σ) (vseq σ) (fun n ↦ z n σ))
    (hz_meas : ∀ n ≤ T / batchSizeOf γ κ, Measurable (z n))
    (hx_meas : ∀ t < T, Measurable fun σ ↦
      batchedNominalTrajectory A B (batchSizeOf γ κ) x₀ (Kseq σ) (vseq σ) t)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ T / batchSizeOf γ κ,
      IsApproxMinOn
        (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost (batchSizeOf γ κ) f m x)
        (closedLoopSteadyStates A B γ κ Uset) ε (z n σ)) :
    let H : ℕ := batchSizeOf γ κ
    let η : ℝ := batchLearningRate L N T γ κ
    let barD : ℝ := max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)
    let Z : Set (EuclideanSpace ℝ (Fin N)) := closedLoopSteadyStates A B γ κ Uset
    ∫ σ, steadyStateRegret T f Z
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η) ≤
      15 * (N : ℝ) * L * barD *
          Real.sqrt (2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ) +
        4 * κ * L * barD / γ + c_eps * (8 + 24 * κ ^ 3 / γ ^ 2) +
        2 * (H : ℝ) * L * barD := by
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0 0) := (hPol 0 0).1
  have hη_pos : 0 < batchLearningRate L N T γ κ :=
    batchLearningRate_pos hL hN hT hK0.gamma_pos hγ1 (hK0.one_le_kappa hN)
  refine expected_batched_control_regret_le_of_lead hN hT hη_pos hL hε0 hε_rate hU_nonneg hγ1
    hU x₀ hf_lip hPol hz_meas hx_meas hz_opt ?_
  intro barD
  have hC_pos : 0 < regretComplexityFactor γ κ :=
    regretComplexityFactor_pos hK0.gamma_pos hγ1 (hK0.one_le_kappa hN)
  set S : ℝ := Real.sqrt (2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ :=
    Real.sq_sqrt (by positivity)
  have hterm1 : 50 * batchLearningRate L N T γ κ * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD *
      regretComplexityFactor γ κ = 5 * (N : ℝ) * L * barD * S := by
    rw [batchLearningRate_def]
    have hNT : 2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ = S ^ 2 := hS_sq.symm
    calc
      50 * (5 * L * S)⁻¹ * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ
          = 5 * (N : ℝ) * L * barD * (5 * L * S)⁻¹ *
              (2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ) * (5 * L) := by ring
      _ = 5 * (N : ℝ) * L * barD * (5 * L * S)⁻¹ * S ^ 2 * (5 * L) := by rw [hNT]
      _ = 5 * (N : ℝ) * L * barD * S := by field_simp [hL.ne', hS_pos.ne']
  have hterm2 : 2 * barD * (N : ℝ) / batchLearningRate L N T γ κ =
      10 * (N : ℝ) * L * barD * S := by
    rw [batchLearningRate_def, div_inv_eq_mul]
    ring
  linarith

/-- Differentiable gradient-bound form of Theorem 8 (`root.tex:378-389`) under literal
Assumption 5 (`root.tex:293-296`): if each stage cost $f_t$ is differentiable on
$\overline{B}(0, \bar D)$ with $\|\nabla f_t(x)\| \le L \bar D$ (`0 < \bar D`), then $f_t$ is
$(L \bar D)$-Lipschitz on $\overline{B}(0, \bar D)$ and Algorithm 1 achieves the
$\mathcal{O}(\sqrt{T})$ steady-state regret bound with effective Lipschitz constant $L \bar D$. -/
theorem expected_batched_control_regret_le_sqrtT_of_gradient_bound {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ L ε c_eps U : ℝ} (hN : 0 < N) {T : ℕ} (hT : 0 < T)
    (hL : 0 < L) (hε0 : 0 ≤ ε) (hε_rate : ε ≤ c_eps / (T : ℝ)) (hU_nonneg : 0 ≤ U)
    (hγ1 : γ < 1) {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : ∀ v ∈ Uset, ‖v‖ ≤ U)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hbarD_pos : 0 < max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U))
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_grad : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)),
      DifferentiableAt ℝ (f t) x ∧
        ‖gradient (f t) x‖ ≤ L * max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U))
    {Kseq : EuclideanSpace ℝ (Fin N) → ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin M)}
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hPol : ∀ σ, IsValidBatchPolicy A B γ κ Uset (Kseq σ) (vseq σ) (fun n ↦ z n σ))
    (hz_meas : ∀ n ≤ T / batchSizeOf γ κ, Measurable (z n))
    (hx_meas : ∀ t < T, Measurable fun σ ↦
      batchedNominalTrajectory A B (batchSizeOf γ κ) x₀ (Kseq σ) (vseq σ) t)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ T / batchSizeOf γ κ,
      IsApproxMinOn
        (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost (batchSizeOf γ κ) f m x)
        (closedLoopSteadyStates A B γ κ Uset) ε (z n σ)) :
    let H : ℕ := batchSizeOf γ κ
    let barD : ℝ := max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)
    let η : ℝ := batchLearningRate (L * barD) N T γ κ
    let Z : Set (EuclideanSpace ℝ (Fin N)) := closedLoopSteadyStates A B γ κ Uset
    ∫ σ, steadyStateRegret T f Z
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η) ≤
      15 * (N : ℝ) * (L * barD) * barD *
          Real.sqrt (2 * (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ) +
        4 * κ * (L * barD) * barD / γ + c_eps * (8 + 24 * κ ^ 3 / γ ^ 2) +
        2 * (H : ℝ) * (L * barD) * barD :=
  expected_batched_control_regret_le_sqrtT hN hT (mul_pos hL hbarD_pos) hε0 hε_rate hU_nonneg
    hγ1 hU x₀ (fun t _ hx _ hy ↦ abs_sub_le_of_gradient_bound_closedBall (hf_grad t) hx hy)
    hPol hz_meas hx_meas hz_opt

/-- Re-balanced $\mathcal{O}(\sqrt{T})$ regret bound with $\eta' = (5 L \sqrt{N T C})^{-1}$
matching the corrected $2 \bar D N / \eta$ perturbation term, yielding leading constant $20$
with respect to $\sqrt{N T C}$ (i.e., $10 \sqrt{2}$ with respect to $\sqrt{2 N T C}$). -/
theorem expected_batched_control_regret_le_rebalanced {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ L ε c_eps U : ℝ} (hN : 0 < N) {T : ℕ} (hT : 0 < T)
    (hL : 0 < L) (hε0 : 0 ≤ ε) (hε_rate : ε ≤ c_eps / (T : ℝ)) (hU_nonneg : 0 ≤ U)
    (hγ1 : γ < 1) {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : ∀ v ∈ Uset, ‖v‖ ≤ U)
    (x₀ : EuclideanSpace ℝ (Fin N))
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lip : ∀ t, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)), |f t x - f t y| ≤ L * ‖x - y‖)
    {Kseq : EuclideanSpace ℝ (Fin N) → ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin M)}
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hPol : ∀ σ, IsValidBatchPolicy A B γ κ Uset (Kseq σ) (vseq σ) (fun n ↦ z n σ))
    (hz_meas : ∀ n ≤ T / batchSizeOf γ κ, Measurable (z n))
    (hx_meas : ∀ t < T, Measurable fun σ ↦
      batchedNominalTrajectory A B (batchSizeOf γ κ) x₀ (Kseq σ) (vseq σ) t)
    (hz_opt : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ T / batchSizeOf γ κ,
      IsApproxMinOn
        (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, batchCost (batchSizeOf γ κ) f m x)
        (closedLoopSteadyStates A B γ κ Uset) ε (z n σ)) :
    let H : ℕ := batchSizeOf γ κ
    let η : ℝ := rebalancedBatchLearningRate L N T γ κ
    let barD : ℝ := max (stateBoundOf A B γ κ U x₀) ((κ / γ) * ‖B‖ * U)
    let Z : Set (EuclideanSpace ℝ (Fin N)) := closedLoopSteadyStates A B γ κ Uset
    ∫ σ, steadyStateRegret T f Z
        (batchedNominalTrajectory A B H x₀ (Kseq σ) (vseq σ)) ∂(expVecMeasure N η) ≤
      20 * (N : ℝ) * L * barD *
          Real.sqrt ((N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ) +
        4 * κ * L * barD / γ + c_eps * (8 + 24 * κ ^ 3 / γ ^ 2) +
        2 * (H : ℝ) * L * barD := by
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0 0) := (hPol 0 0).1
  have hη_pos : 0 < rebalancedBatchLearningRate L N T γ κ :=
    rebalancedBatchLearningRate_pos hL hN hT hK0.gamma_pos hγ1 (hK0.one_le_kappa hN)
  refine expected_batched_control_regret_le_of_lead hN hT hη_pos hL hε0 hε_rate hU_nonneg hγ1
    hU x₀ hf_lip hPol hz_meas hx_meas hz_opt ?_
  intro barD
  have hC_pos : 0 < regretComplexityFactor γ κ :=
    regretComplexityFactor_pos hK0.gamma_pos hγ1 (hK0.one_le_kappa hN)
  set S : ℝ := Real.sqrt ((N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ :=
    Real.sq_sqrt (by positivity)
  have hterm1 : 50 * rebalancedBatchLearningRate L N T γ κ * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 *
      barD * regretComplexityFactor γ κ = 10 * (N : ℝ) * L * barD * S := by
    rw [rebalancedBatchLearningRate]
    have hNT : (N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ = S ^ 2 := hS_sq.symm
    calc
      50 * (5 * L * S)⁻¹ * (N : ℝ) ^ 2 * (T : ℝ) * L ^ 2 * barD * regretComplexityFactor γ κ
          = 10 * (N : ℝ) * L * barD * (5 * L * S)⁻¹ *
              ((N : ℝ) * (T : ℝ) * regretComplexityFactor γ κ) * (5 * L) := by ring
      _ = 10 * (N : ℝ) * L * barD * (5 * L * S)⁻¹ * S ^ 2 * (5 * L) := by rw [hNT]
      _ = 10 * (N : ℝ) * L * barD * S := by field_simp [hL.ne', hS_pos.ne']
  have hterm2 : 2 * barD * (N : ℝ) / rebalancedBatchLearningRate L N T γ κ =
      10 * (N : ℝ) * L * barD * S := by
    rw [rebalancedBatchLearningRate, div_inv_eq_mul]
    ring
  linarith

end MainRegret

end Papers.arxiv_2604_17686

end
