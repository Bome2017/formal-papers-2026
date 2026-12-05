module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Zong, Yige Wang, Jiashuo Jiang,
   "Cross-Epoch Adaptive Rollout Optimization for RL Post-Training", arXiv:2606.05606 (v1),
   https://arxiv.org/abs/2606.05606v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05606.OnlineGradientAscent

/-!
# CERO Rollout Allocation Algorithm and Theorem 1 Regret Guarantee

Formalizes Algorithm 1 (`\label{alg:rollout-allocation}`, lines 428--537) and Theorem 1
(`\label{thm:rollout-allocation-regret}`, lines 545--575) together with its complete primal--dual
proof (Appendix A, Steps 2--5, lines 855--1105) of `arXiv:2606.05606v1`:

- Prompt-wise threshold rollout allocation rule `ceroAllocRule` (Section 4, lines 428--443):
  `N_{i,k} = Nmax` if `θ_i^k > μ^k` and `0` otherwise, maximizing `(θ_i^k - μ^k) n` over
  `n ∈ [0, Nmax]`.
- Primal--dual CERO trajectory predicate `IsCeroTrajectory` and constructive recursive rollout
  `ceroRolloutTheta`, `ceroRolloutMu`, `ceroRolloutAlloc` (`isCeroTrajectory_ceroRollout`).
- Realized algorithm utility `onlineAlgUtility` and regret
  `ceroRegret = optValue - onlineAlgUtility`.
- Exact `[0, c_i]` vs. `[ε, c_i]` truncation error lemma `expUtil_truncation_bound`, Step 2
  utility OCO control (`step2_utility_oco_control`), Step 3 budget-violation OCO control
  (`step3_budget_oco_control`), and Step 4 comparison against the evenly spread offline optimum
  `n_i^⋆ / K` (`step4_offline_comparison`).
- Theorem 1 (`thm_rollout_allocation_regret` and `thm_rollout_allocation_regret_sqrt`): simultaneous
  `O(√K)` regret and budget-violation bounds under projected online gradient ascent on `Θ_ε` and
  `ℳ = [0, \bar{μ}]`, plus a concrete counterexample (`exists_step2_truncation_counterexample`)
  showing why the `ε`-truncation term is necessary and a nontrivial joint witness
  (`exists_cero_nontrivial_witness`).

## Main declarations

- `Papers.arxiv_2606_05606.ceroAllocRule`, `Papers.arxiv_2606_05606.ceroAllocRule_maximizes`.
- `Papers.arxiv_2606_05606.IsCeroTrajectory`, `Papers.arxiv_2606_05606.ceroRolloutTheta`,
  `Papers.arxiv_2606_05606.ceroRolloutMu`, `Papers.arxiv_2606_05606.ceroRolloutAlloc`,
  `Papers.arxiv_2606_05606.isCeroTrajectory_ceroRollout`.
- `Papers.arxiv_2606_05606.onlineAlgUtility`, `Papers.arxiv_2606_05606.ceroRegret`.
- `Papers.arxiv_2606_05606.expUtil_truncation_bound`,
  `Papers.arxiv_2606_05606.step2_utility_oco_control`,
  `Papers.arxiv_2606_05606.step3_budget_oco_control`,
  `Papers.arxiv_2606_05606.step4_offline_comparison`.
- `Papers.arxiv_2606_05606.thm_rollout_allocation_regret`,
  `Papers.arxiv_2606_05606.thm_rollout_allocation_regret_sqrt`.
- `Papers.arxiv_2606_05606.exists_step2_truncation_counterexample`,
  `Papers.arxiv_2606_05606.exists_cero_nontrivial_witness`.

## Source correspondence

- `paper.tex`: `\label{alg:rollout-allocation}` (lines 428--537),
  `\label{thm:rollout-allocation-regret}` (lines 559--575), Appendix A Steps 2--5 (lines 855--1105).

## Formalization Notes

- In Appendix A, Step 2 (`Eq. (6)`, lines 907--920) and Theorem 1
  (`\label{thm:rollout-allocation-regret}`, line 569), replacing `Θ = ∏_{i=1}^M [0, c_i]` by
  `Θ_ε = ∏_{i=1}^M [ε, c_i]` introduces an explicit truncation residual
  `ε ∑_{i=1}^M ∑_{k=1}^K N_{i,k}` (bounded by `√K` when `ε ≤ 1 / (M √K Nmax)`), whereas
  `Eq. (6)` omits that `ε`-term. `exists_step2_truncation_counterexample` proves `Eq. (6)`
  literally fails without the `ε`-term.
- Theorem 1 implicitly requires `0 < ε ≤ c_i` (so `Θ_ε` is nonempty) and `1 ≤ \bar{μ}` (used in
  Appendix A, Step 3, line 932, so `[z]_+ ≤ max_{μ ∈ [0, \bar{μ}]} μ z` holds for all `z`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2606_05606

open Set BigOperators Filter
open scoped Topology InnerProductSpace

/-! ### Prompt-wise threshold rollout allocation rule -/

/-- Threshold rollout allocation rule `N_{i,k} = Nmax` if `θ > μ` else `0`
(Section 4, lines 428--443). -/
noncomputable def ceroAllocRule (Nmax : ℕ) (θ μ : ℝ) : ℕ :=
  if θ > μ then Nmax else 0

/-- Definitional unfolding of `ceroAllocRule`. -/
theorem ceroAllocRule_def (Nmax : ℕ) (θ μ : ℝ) :
    ceroAllocRule Nmax θ μ = if θ > μ then Nmax else 0 := rfl

/-- `ceroAllocRule Nmax θ μ` never exceeds the per-prompt cap `Nmax`. -/
theorem ceroAllocRule_le_Nmax (Nmax : ℕ) (θ μ : ℝ) : ceroAllocRule Nmax θ μ ≤ Nmax := by
  rw [ceroAllocRule_def]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le Nmax

/-- Optimality of `ceroAllocRule Nmax θ μ` over the continuous box `[0, Nmax]`
(Section 4, line 430): `(θ - μ) * n ≤ (θ - μ) * ceroAllocRule Nmax θ μ` for all
`0 ≤ n ≤ Nmax`. -/
theorem ceroAllocRule_maximizes (Nmax : ℕ) (θ μ : ℝ) {n : ℝ} (hn0 : 0 ≤ n)
    (hnmax : n ≤ (Nmax : ℝ)) :
    (θ - μ) * n ≤ (θ - μ) * (ceroAllocRule Nmax θ μ : ℝ) := by
  rw [ceroAllocRule_def]
  split_ifs with hgt
  · exact mul_le_mul_of_nonneg_left hnmax (sub_nonneg.mpr hgt.le)
  · simp only [Nat.cast_zero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hgt)) hn0

/-! ### CERO primal-dual trajectory and constructive rollout -/

/-- Primal--dual trajectory predicate for CERO (`Algorithm 1`, unclipped box-constrained analysis
setting of line 444):
1. Initialization `θ 1 ∈ Θ_ε`, `μ 1 ∈ [0, μBar]`;
2. Threshold allocation `N k i = ceroAllocRule Nmax (θ k i) (μ k)` for `1 ≤ k ≤ K`;
3. Projected gradient ascent update on `θ k` (Section 4, line 467) using `promptDualSupergrad`;
4. Projected gradient ascent update on `μ k` (Section 4, line 486) using `budgetDualSupergrad`. -/
def IsCeroTrajectory {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ) (c : Fin M → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin M)) (μ : ℕ → ℝ) (N : ℕ → Fin M → ℕ) : Prop :=
  θ 1 ∈ ceroThetaDomain ε c ∧
    μ 1 ∈ ceroMuDomain μBar ∧
    (∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M, N k i = ceroAllocRule Nmax (θ k i) (μ k)) ∧
    (∀ k ∈ Finset.Icc 1 K,
      θ (k + 1) = projAscentStep (ceroThetaDomain ε c) η_θ
        (promptDualSupergrad K c (fun i ↦ (N k i : ℝ)) (θ k)) (θ k)) ∧
    (∀ k ∈ Finset.Icc 1 K,
      μ (k + 1) = projAscentStep (ceroMuDomain μBar) η_μ
        (budgetDualSupergrad (B / (K : ℝ)) (fun i ↦ (N k i : ℝ))) (μ k))

/-- Definitional unfolding of `IsCeroTrajectory`. -/
theorem isCeroTrajectory_def {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ) (c : Fin M → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin M)) (μ : ℕ → ℝ) (N : ℕ → Fin M → ℕ) :
    IsCeroTrajectory K Nmax B ε μBar η_θ η_μ c θ μ N =
      (θ 1 ∈ ceroThetaDomain ε c ∧
        μ 1 ∈ ceroMuDomain μBar ∧
        (∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M, N k i = ceroAllocRule Nmax (θ k i) (μ k)) ∧
        (∀ k ∈ Finset.Icc 1 K,
          θ (k + 1) = projAscentStep (ceroThetaDomain ε c) η_θ
            (promptDualSupergrad K c (fun i ↦ (N k i : ℝ)) (θ k)) (θ k)) ∧
        (∀ k ∈ Finset.Icc 1 K,
          μ (k + 1) = projAscentStep (ceroMuDomain μBar) η_μ
            (budgetDualSupergrad (B / (K : ℝ)) (fun i ↦ (N k i : ℝ))) (μ k))) := rfl

/-- Every prompt dual iterate `θ k` (`1 ≤ k ≤ K + 1`) of a CERO trajectory remains in
`ceroThetaDomain ε c`. -/
theorem IsCeroTrajectory.theta_mem {M K Nmax : ℕ} {B ε μBar η_θ η_μ : ℝ} {c : Fin M → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin M)} {μ : ℕ → ℝ} {N : ℕ → Fin M → ℕ}
    (htraj : IsCeroTrajectory K Nmax B ε μBar η_θ η_μ c θ μ N)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    θ k ∈ ceroThetaDomain ε c := by
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  induction k, hk1 using Nat.le_induction with
  | base => exact htraj.1
  | succ m hm1 ih =>
      have hmK : m ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hm1, Nat.le_of_succ_le_succ hkK⟩
      rw [htraj.2.2.2.1 m hmK]
      exact projAscentStep_mem ⟨θ 1, htraj.1⟩
        (isClosed_ceroThetaDomain ε c) (convex_ceroThetaDomain ε c) _ _ _

/-- Every budget dual iterate `μ k` (`1 ≤ k ≤ K + 1`) of a CERO trajectory remains in
`ceroMuDomain μBar`. -/
theorem IsCeroTrajectory.mu_mem {M K Nmax : ℕ} {B ε μBar η_θ η_μ : ℝ} {c : Fin M → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin M)} {μ : ℕ → ℝ} {N : ℕ → Fin M → ℕ}
    (htraj : IsCeroTrajectory K Nmax B ε μBar η_θ η_μ c θ μ N)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    μ k ∈ ceroMuDomain μBar := by
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  induction k, hk1 using Nat.le_induction with
  | base => exact htraj.2.1
  | succ m hm1 ih =>
      have hmK : m ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hm1, Nat.le_of_succ_le_succ hkK⟩
      rw [htraj.2.2.2.2 m hmK]
      exact projAscentStep_mem ⟨μ 1, htraj.2.1⟩ isClosed_Icc (convex_Icc 0 μBar) _ _ _

/-- Auxiliary recursive dual state `(θ^k, μ^k)` for constructive CERO rollouts. -/
noncomputable def ceroDualState {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ)
    (c : Fin M → ℝ) (θ₁ : EuclideanSpace ℝ (Fin M)) (μ₁ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin M) × ℝ
  | 0 => (θ₁, μ₁)
  | 1 => (θ₁, μ₁)
  | k + 1 =>
      let prev := ceroDualState K Nmax B ε μBar η_θ η_μ c θ₁ μ₁ k
      let alloc : Fin M → ℝ := fun i ↦ (ceroAllocRule Nmax (prev.1 i) prev.2 : ℝ)
      (projAscentStep (ceroThetaDomain ε c) η_θ (promptDualSupergrad K c alloc prev.1) prev.1,
        projAscentStep (ceroMuDomain μBar) η_μ (budgetDualSupergrad (B / (K : ℝ)) alloc) prev.2)

/-- Constructive prompt dual sequence `θ^k` produced by CERO from `(θ₁, μ₁)`. -/
noncomputable def ceroRolloutTheta {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ)
    (c : Fin M → ℝ) (θ₁ : EuclideanSpace ℝ (Fin M)) (μ₁ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin M) :=
  (ceroDualState K Nmax B ε μBar η_θ η_μ c θ₁ μ₁ k).1

/-- Constructive budget dual sequence `μ^k` produced by CERO from `(θ₁, μ₁)`. -/
noncomputable def ceroRolloutMu {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ)
    (c : Fin M → ℝ) (θ₁ : EuclideanSpace ℝ (Fin M)) (μ₁ : ℝ) (k : ℕ) : ℝ :=
  (ceroDualState K Nmax B ε μBar η_θ η_μ c θ₁ μ₁ k).2

/-- Constructive rollout allocation sequence `N_{i,k}` produced by CERO from `(θ₁, μ₁)`. -/
noncomputable def ceroRolloutAlloc {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ)
    (c : Fin M → ℝ) (θ₁ : EuclideanSpace ℝ (Fin M)) (μ₁ : ℝ) (k : ℕ) (i : Fin M) : ℕ :=
  ceroAllocRule Nmax
    (ceroRolloutTheta K Nmax B ε μBar η_θ η_μ c θ₁ μ₁ k i)
    (ceroRolloutMu K Nmax B ε μBar η_θ η_μ c θ₁ μ₁ k)

/-- The constructive CERO rollout satisfies `IsCeroTrajectory` for any feasible initialization
`θ₁ ∈ ceroThetaDomain ε c` and `μ₁ ∈ ceroMuDomain μBar`. -/
theorem isCeroTrajectory_ceroRollout {M : ℕ} (K Nmax : ℕ) (B ε μBar η_θ η_μ : ℝ)
    (c : Fin M → ℝ) {θ₁ : EuclideanSpace ℝ (Fin M)} {μ₁ : ℝ}
    (hθ₁ : θ₁ ∈ ceroThetaDomain ε c) (hμ₁ : μ₁ ∈ ceroMuDomain μBar) :
    IsCeroTrajectory K Nmax B ε μBar η_θ η_μ c
      (ceroRolloutTheta K Nmax B ε μBar η_θ η_μ c θ₁ μ₁)
      (ceroRolloutMu K Nmax B ε μBar η_θ η_μ c θ₁ μ₁)
      (ceroRolloutAlloc K Nmax B ε μBar η_θ η_μ c θ₁ μ₁) := by
  refine ⟨hθ₁, hμ₁, fun _ _ _ ↦ rfl, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rfl
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rfl

/-! ### Realized utility, regret, and `[ε, c_i]` truncation error -/

/-- Realized cumulative utility `ALG = ∑_{i=1}^M U_i(∑_{k=1}^K N_{i,k})` (Section 4.1, line 548).
-/
noncomputable def onlineAlgUtility {M : ℕ} (K : ℕ) (η : ℝ) (q : Fin M → ℝ)
    (N : ℕ → Fin M → ℕ) : ℝ :=
  ∑ i : Fin M, ceroUtility η (q i) (∑ k ∈ Finset.Icc 1 K, (N k i : ℝ))

/-- Definitional unfolding of `onlineAlgUtility`. -/
theorem onlineAlgUtility_def {M : ℕ} (K : ℕ) (η : ℝ) (q : Fin M → ℝ) (N : ℕ → Fin M → ℕ) :
    onlineAlgUtility K η q N =
      ∑ i : Fin M, ceroUtility η (q i) (∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)) := rfl

/-- Regret `Reg = OPT - ALG` (Section 4.1, line 556). -/
noncomputable def ceroRegret {M : ℕ} (K Nmax : ℕ) (B η : ℝ) (q : Fin M → ℝ)
    (N : ℕ → Fin M → ℕ) : ℝ :=
  optValue M K Nmax B η q - onlineAlgUtility K η q N

/-- Definitional unfolding of `ceroRegret`. -/
theorem ceroRegret_def {M : ℕ} (K Nmax : ℕ) (B η : ℝ) (q : Fin M → ℝ) (N : ℕ → Fin M → ℕ) :
    ceroRegret K Nmax B η q N = optValue M K Nmax B η q - onlineAlgUtility K η q N := rfl

/-- Exact `[ε, c]` truncation bound for the concave Fenchel representation of `1 - exp(-c s)`:
with `θ̃ = max ε (min c (c * exp(-c s))) ∈ [ε, c]`,
`-(1 - exp(-c s)) ≤ (ceroConj c θ̃ - θ̃ * s) + ε * s` for all `0 < ε ≤ c` and `0 ≤ s`. -/
theorem expUtil_truncation_bound {c ε s : ℝ} (hε : 0 < ε) (hεc : ε ≤ c) (hs : 0 ≤ s) :
    let θ_tilde : ℝ := max ε (min c (c * Real.exp (-c * s)))
    (θ_tilde ∈ Set.Icc ε c) ∧
      (-(1 - Real.exp (-c * s)) ≤ (ceroConj c θ_tilde - θ_tilde * s) + ε * s) := by
  have hc : 0 < c := hε.trans_le hεc
  set θ_star : ℝ := c * Real.exp (-c * s)
  set θ_tilde : ℝ := max ε (min c θ_star)
  have hmem : θ_tilde ∈ Set.Icc ε c :=
    ⟨le_max_left _ _, max_le hεc (min_le_left _ _)⟩
  refine ⟨hmem, ?_⟩
  by_cases hcase : ε ≤ θ_star
  · have hle_c : θ_star ≤ c := by
      have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc θ_star = c * Real.exp (-c * s) := rfl
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left hexp hc.le
        _ = c := mul_one c
    have hmin : min c θ_star = θ_star := min_eq_right hle_c
    have htilde : θ_tilde = θ_star := by
      change max ε (min c θ_star) = θ_star
      rw [hmin, max_eq_right hcase]
    have hexact := mul_sub_ceroConj_eq_expUtil hc hs
    have hεs : 0 ≤ ε * s := mul_nonneg hε.le hs
    rw [htilde]
    linarith
  · push Not at hcase
    have hlt_c : θ_star < c := hcase.trans_le hεc
    have hmin : min c θ_star = θ_star := min_eq_right hlt_c.le
    have htilde : θ_tilde = ε := by
      change max ε (min c θ_star) = ε
      rw [hmin, max_eq_left hcase.le]
    have hconj_ε := ceroConj_of_mem_Ioc hε hεc
    have hlog_nn : 0 ≤ (ε / c) * Real.log (c / ε) :=
      mul_nonneg (div_nonneg hε.le hc.le) (Real.log_nonneg ((one_le_div hε).mpr hεc))
    have hexp_lt : Real.exp (-c * s) < ε / c := by
      rw [lt_div_iff₀ hc]
      linarith [show θ_star = Real.exp (-c * s) * c by dsimp [θ_star]; ring]
    rw [htilde, hconj_ε]
    linarith

/-! ### Appendix A Steps 2, 3, and 4 -/

/-- **Step 2** (`Eq. (6)`, lines 907--920, with explicit
`ε`-truncation residual): given prompt-level OCO regret `Reg_θ` on `Θ_ε = ceroThetaDomain ε c`
(`c_i = η q_i`, `0 < ε ≤ c_i`),
`-ALG ≤ ∑_{k=1}^K ∑_{i=1}^M (U_i^*(θ_i^k) / K - θ_i^k N_{i,k}) + Reg_θ + ε ∑_{i,k} N_{i,k}`. -/
theorem step2_utility_oco_control {M K : ℕ} (hK : 0 < K) {η ε Reg_θ : ℝ} (hη : 0 < η)
    {q : Fin M → ℝ} (hq : ∀ i, 0 < q i) (hε : 0 < ε) (hεc : ∀ i, ε ≤ η * q i)
    {θ : ℕ → EuclideanSpace ℝ (Fin M)} {N : ℕ → Fin M → ℕ}
    (hreg_θ : sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 K,
        promptDualReward K (fun i ↦ η * q i) (fun i ↦ (N k i : ℝ)) y) ''
        ceroThetaDomain ε (fun i ↦ η * q i)) -
      ∑ k ∈ Finset.Icc 1 K,
        promptDualReward K (fun i ↦ η * q i) (fun i ↦ (N k i : ℝ)) (θ k) ≤ Reg_θ) :
    -onlineAlgUtility K η q N ≤
      (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M,
        ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * (N k i : ℝ))) +
        Reg_θ + ε * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ) := by
  let c : Fin M → ℝ := fun i ↦ η * q i
  let s : Fin M → ℝ := fun i ↦ ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)
  let θ_tilde : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 fun i ↦ max ε (min (c i) (c i * Real.exp (-c i * s i)))
  have hθ_mem : θ_tilde ∈ ceroThetaDomain ε c := by
    intro i
    have hs_nn : 0 ≤ s i := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact (expUtil_truncation_bound hε (hεc i) hs_nn).1
  have hpointwise : -onlineAlgUtility K η q N ≤
      (∑ k ∈ Finset.Icc 1 K, promptDualReward K c (fun i ↦ (N k i : ℝ)) θ_tilde) +
        ε * ∑ i : Fin M, s i := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hrewrite : ∑ k ∈ Finset.Icc 1 K, promptDualReward K c (fun i ↦ (N k i : ℝ)) θ_tilde =
        ∑ i : Fin M, (ceroConj (c i) (θ_tilde i) - θ_tilde i * s i) := by
      simp only [promptDualReward_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hK_cancel : (K : ℝ) * ((1 / (K : ℝ)) * ceroConj (c i) (θ_tilde i)) =
          ceroConj (c i) (θ_tilde i) := by field_simp [hK_ne]
      exact congrArg (· - θ_tilde i * s i) hK_cancel
    rw [hrewrite, onlineAlgUtility_def, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs_nn : 0 ≤ s i := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hbound := (expUtil_truncation_bound hε (hεc i) hs_nn).2
    simpa only [ceroUtility_def, c, s] using hbound
  have hbdd : BddAbove ((fun y ↦ ∑ k ∈ Finset.Icc 1 K,
      promptDualReward K c (fun i ↦ (N k i : ℝ)) y) '' ceroThetaDomain ε c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun i _ ↦ ?_
    have hyi := hy i
    have hconj_le : ceroConj (c i) (y i) ≤ 0 :=
      (ceroConj_mem_Icc (mul_pos hη (hq i)) (hε.le.trans hyi.1)).2
    have h1 : (1 / (K : ℝ)) * ceroConj (c i) (y i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hconj_le
    have h2 : 0 ≤ y i * (N k i : ℝ) :=
      mul_nonneg (hε.le.trans hyi.1) (Nat.cast_nonneg _)
    linarith
  have hle_sup : ∑ k ∈ Finset.Icc 1 K, promptDualReward K c (fun i ↦ (N k i : ℝ)) θ_tilde ≤
      sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 K,
        promptDualReward K c (fun i ↦ (N k i : ℝ)) y) '' ceroThetaDomain ε c) :=
    le_csSup hbdd ⟨θ_tilde, hθ_mem, rfl⟩
  dsimp only [c] at hpointwise hle_sup
  simp only [promptDualReward_def] at hreg_θ hle_sup hpointwise
  linarith

/-- **Step 3** (`Eq. (7)`, line 960): when `0 < K` and `1 ≤ μBar`,
the positive budget violation `[∑_{k=1}^K ∑_{i=1}^M N_{i,k} - B]_+` is bounded by
`∑_{k=1}^K μ^k (∑_{i=1}^M N_{i,k} - B / K) + Reg_μ`. -/
theorem step3_budget_oco_control {M K : ℕ} (hK : 0 < K) {B μBar Reg_μ : ℝ} (hμBar : 1 ≤ μBar)
    {μ : ℕ → ℝ} {N : ℕ → Fin M → ℕ}
    (hreg_μ : sSup ((fun v ↦ ∑ k ∈ Finset.Icc 1 K,
        budgetDualReward (B / (K : ℝ)) (fun i ↦ (N k i : ℝ)) v) '' ceroMuDomain μBar) -
      ∑ k ∈ Finset.Icc 1 K,
        budgetDualReward (B / (K : ℝ)) (fun i ↦ (N k i : ℝ)) (μ k) ≤ Reg_μ) :
    max 0 ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M, (N k i : ℝ)) - B) ≤
      (∑ k ∈ Finset.Icc 1 K, μ k * ((∑ i : Fin M, (N k i : ℝ)) - B / (K : ℝ))) + Reg_μ := by
  let b : ℝ := B / (K : ℝ)
  let z : ℝ := ∑ k ∈ Finset.Icc 1 K, ((∑ i : Fin M, (N k i : ℝ)) - b)
  have hz_eq : z = (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M, (N k i : ℝ)) - B := by
    dsimp [z, b]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hKb : (K : ℝ) * (B / (K : ℝ)) = B := by field_simp [hK_ne]
    rw [hKb]
  have hsum_v : ∀ v : ℝ,
      ∑ k ∈ Finset.Icc 1 K, budgetDualReward b (fun i ↦ (N k i : ℝ)) v = v * z := by
    intro v
    simp only [budgetDualReward_def, ← Finset.mul_sum, z, b]
  have hbdd : BddAbove ((fun v ↦ ∑ k ∈ Finset.Icc 1 K,
      budgetDualReward b (fun i ↦ (N k i : ℝ)) v) '' ceroMuDomain μBar) := by
    refine ⟨μBar * |z|, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hsum_v v]
    have hv0 : 0 ≤ v := hv.1
    have hvBar : v ≤ μBar := hv.2
    calc v * z ≤ v * |z| := mul_le_mul_of_nonneg_left (le_abs_self z) hv0
      _ ≤ μBar * |z| := mul_le_mul_of_nonneg_right hvBar (abs_nonneg z)
  have hmax_le : max 0 z ≤ sSup ((fun v ↦ ∑ k ∈ Finset.Icc 1 K,
      budgetDualReward b (fun i ↦ (N k i : ℝ)) v) '' ceroMuDomain μBar) := by
    apply max_le
    · have h0_mem : (0 : ℝ) ∈ ceroMuDomain μBar := ⟨le_rfl, zero_le_one.trans hμBar⟩
      have h0_eq : (0 : ℝ) = (fun v ↦ ∑ k ∈ Finset.Icc 1 K,
          budgetDualReward b (fun i ↦ (N k i : ℝ)) v) 0 := by
        dsimp only
        rw [hsum_v 0, zero_mul]
      rw [h0_eq]
      exact le_csSup hbdd ⟨0, h0_mem, rfl⟩
    · have hBar_mem : μBar ∈ ceroMuDomain μBar := ⟨zero_le_one.trans hμBar, le_rfl⟩
      have hle_sup := le_csSup hbdd ⟨μBar, hBar_mem, rfl⟩
      dsimp only at hle_sup
      rw [hsum_v μBar] at hle_sup
      by_cases hz_nn : 0 ≤ z
      · nlinarith
      · push Not at hz_nn
        have h0_mem : (0 : ℝ) ∈ ceroMuDomain μBar := ⟨le_rfl, zero_le_one.trans hμBar⟩
        have h0_sup := le_csSup hbdd ⟨0, h0_mem, rfl⟩
        dsimp only at h0_sup
        rw [hsum_v 0, zero_mul] at h0_sup
        linarith
  dsimp only [b] at hmax_le
  simp only [budgetDualReward_def] at hreg_μ hmax_le
  rw [← hz_eq]
  linarith

/-- **Step 4** (`Eq. (10)`, line 1070): comparing the threshold
allocation rule `ceroAllocRule` against the evenly spread offline benchmark `n_i^⋆ / K` yields
`∑_{k=1}^K { ∑_{i=1}^M (U_i^*(θ_i^k) / K - θ_i^k N_{i,k}) + μ^k (∑_i N_{i,k} - B / K) } ≤ -U(N^⋆)`
for every feasible offline allocation `N^⋆`. -/
theorem step4_offline_comparison {M K Nmax : ℕ} (hK : 0 < K) {B η : ℝ} (hη : 0 < η)
    {q : Fin M → ℝ} (hq : ∀ i, 0 < q i)
    {θ : ℕ → EuclideanSpace ℝ (Fin M)} {μ : ℕ → ℝ} {N : ℕ → Fin M → ℕ}
    {Nstar : Fin M → Fin K → ℕ}
    (hθ_dom : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M, 0 ≤ θ k i ∧ θ k i ≤ η * q i)
    (hμ_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ μ k)
    (hrule : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M, N k i = ceroAllocRule Nmax (θ k i) (μ k))
    (hfeas : IsFeasibleAlloc Nmax B Nstar) :
    ∑ k ∈ Finset.Icc 1 K,
      (∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * (N k i : ℝ)) +
        μ k * ((∑ i : Fin M, (N k i : ℝ)) - B / (K : ℝ))) ≤
      -allocUtility η q Nstar := by
  let b : ℝ := B / (K : ℝ)
  let nStar : Fin M → ℝ := fun i ↦ ∑ k : Fin K, (Nstar i k : ℝ)
  let NBar : Fin M → ℝ := fun i ↦ nStar i / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hNBar_bounds : ∀ i : Fin M, 0 ≤ NBar i ∧ NBar i ≤ (Nmax : ℝ) := by
    intro i
    have hn0 : 0 ≤ nStar i := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnmax : nStar i ≤ (K : ℝ) * (Nmax : ℝ) := by
      calc nStar i ≤ ∑ _k : Fin K, (Nmax : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (hfeas.1 i k)
        _ = (K : ℝ) * (Nmax : ℝ) := by simp
    refine ⟨div_nonneg hn0 hK_pos.le, ?_⟩
    rw [div_le_iff₀ hK_pos]
    linarith
  have hNBar_budget : ∑ i : Fin M, NBar i ≤ b := by
    dsimp [NBar, nStar, b]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hfeas.2 hK_pos.le
  have hround : ∀ k ∈ Finset.Icc 1 K,
      ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * (N k i : ℝ)) +
        μ k * ((∑ i : Fin M, (N k i : ℝ)) - b) ≤
      -(1 / (K : ℝ)) * allocUtility η q Nstar := by
    intro k hk
    have hcomp :
        ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * (N k i : ℝ)) +
          μ k * ((∑ i : Fin M, (N k i : ℝ)) - b) ≤
        ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * NBar i) +
          μ k * ((∑ i : Fin M, NBar i) - b) := by
      have hterm : ∀ i : Fin M,
          ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * (N k i : ℝ) +
            μ k * (N k i : ℝ)) ≤
          ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * NBar i +
            μ k * NBar i) := by
        intro i
        have hmax := ceroAllocRule_maximizes Nmax (θ k i) (μ k)
          (hNBar_bounds i).1 (hNBar_bounds i).2
        rw [← hrule k hk i] at hmax
        linarith [show (θ k i - μ k) * NBar i = θ k i * NBar i - μ k * NBar i by ring,
          show (θ k i - μ k) * (N k i : ℝ) = θ k i * (N k i : ℝ) - μ k * (N k i : ℝ) by ring]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linarith
    have hfench :
        ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * NBar i) ≤
        -(1 / (K : ℝ)) * allocUtility η q Nstar := by
      have hrew :
          ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * NBar i) =
          (1 / (K : ℝ)) * ∑ i : Fin M, (ceroConj (η * q i) (θ k i) - θ k i * nStar i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [NBar]
        ring
      rw [hrew, allocUtility_def]
      have hsum_f :
          ∑ i : Fin M, (ceroConj (η * q i) (θ k i) - θ k i * nStar i) ≤
          -∑ i : Fin M, ceroUtility η (q i) (nStar i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hθi := hθ_dom k hk i
        have hn0 : 0 ≤ nStar i := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hfc := ceroConj_le_mul_sub_expUtil (mul_pos hη (hq i)) hn0 hθi.1
        rw [ceroUtility_def]
        linarith
      have h1k : 0 ≤ (1 / (K : ℝ)) := by positivity
      nlinarith
    have hbud : μ k * ((∑ i : Fin M, NBar i) - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hμ_nn k hk) (sub_nonpos.mpr hNBar_budget)
    linarith
  calc ∑ k ∈ Finset.Icc 1 K,
        (∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (η * q i) (θ k i) - θ k i * (N k i : ℝ)) +
          μ k * ((∑ i : Fin M, (N k i : ℝ)) - b))
      ≤ ∑ _k ∈ Finset.Icc 1 K, (-(1 / (K : ℝ)) * allocUtility η q Nstar) :=
        Finset.sum_le_sum hround
    _ = (K : ℝ) * (-(1 / (K : ℝ)) * allocUtility η q Nstar) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = -allocUtility η q Nstar := by field_simp [hK_ne]

/-! ### Theorem 1: CERO regret and budget-violation bounds -/

/-- **Theorem 1 (General OCO regret decomposition)** (`\label{thm:rollout-allocation-regret}`,
lines 559--570): under `0 < K`, `0 < η`, `0 < q_i`, `0 < ε ≤ η q_i`, `1 ≤ \bar{μ}`, `0 ≤ B`,
dual trajectories in `Θ_ε` and `[0, \bar{μ}]`, threshold allocation `ceroAllocRule`, and OCO
regret guarantees `Reg_θ` and `Reg_μ`, CERO satisfies both the joint regret + budget-violation
bound
`Reg + [∑_{k,i} N_{i,k} - B]_+ ≤ Reg_θ + Reg_μ + ε ∑_{i,k} N_{i,k}`
and the regret bound `Reg ≤ Reg_θ + Reg_μ + ε ∑_{i,k} N_{i,k}`. -/
theorem thm_rollout_allocation_regret {M K Nmax : ℕ} (hK : 0 < K) {B η ε μBar Reg_θ Reg_μ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {q : Fin M → ℝ} (hq : ∀ i, 0 < q i)
    (hε : 0 < ε) (hεc : ∀ i, ε ≤ η * q i) (hμBar : 1 ≤ μBar)
    {θ : ℕ → EuclideanSpace ℝ (Fin M)} {μ : ℕ → ℝ} {N : ℕ → Fin M → ℕ}
    (hθ_mem : ∀ k ∈ Finset.Icc 1 K, θ k ∈ ceroThetaDomain ε (fun i ↦ η * q i))
    (hμ_mem : ∀ k ∈ Finset.Icc 1 K, μ k ∈ ceroMuDomain μBar)
    (hrule : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M, N k i = ceroAllocRule Nmax (θ k i) (μ k))
    (hreg_θ : sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 K,
        promptDualReward K (fun i ↦ η * q i) (fun i ↦ (N k i : ℝ)) y) ''
        ceroThetaDomain ε (fun i ↦ η * q i)) -
      ∑ k ∈ Finset.Icc 1 K,
        promptDualReward K (fun i ↦ η * q i) (fun i ↦ (N k i : ℝ)) (θ k) ≤ Reg_θ)
    (hreg_μ : sSup ((fun v ↦ ∑ k ∈ Finset.Icc 1 K,
        budgetDualReward (B / (K : ℝ)) (fun i ↦ (N k i : ℝ)) v) '' ceroMuDomain μBar) -
      ∑ k ∈ Finset.Icc 1 K,
        budgetDualReward (B / (K : ℝ)) (fun i ↦ (N k i : ℝ)) (μ k) ≤ Reg_μ) :
    (ceroRegret K Nmax B η q N +
        max 0 ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M, (N k i : ℝ)) - B) ≤
      Reg_θ + Reg_μ + ε * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)) ∧
    (ceroRegret K Nmax B η q N ≤
      Reg_θ + Reg_μ + ε * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)) := by
  obtain ⟨Nstar, hfeas, hopt⟩ := exists_isFeasibleAlloc_max M K Nmax hB η q
  have hstep2 := step2_utility_oco_control hK hη hq hε hεc hreg_θ
  have hstep3 := step3_budget_oco_control hK hμBar hreg_μ
  have hθ_dom : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M, 0 ≤ θ k i ∧ θ k i ≤ η * q i := fun k hk i ↦
    ⟨hε.le.trans (hθ_mem k hk i).1, (hθ_mem k hk i).2⟩
  have hμ_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ μ k := fun k hk ↦ (hμ_mem k hk).1
  have hstep4 := step4_offline_comparison hK hη hq hθ_dom hμ_nn hrule hfeas
  rw [Finset.sum_add_distrib] at hstep4
  have hjoint : ceroRegret K Nmax B η q N +
      max 0 ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M, (N k i : ℝ)) - B) ≤
      Reg_θ + Reg_μ + ε * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ) := by
    rw [ceroRegret_def, ← hopt]
    linarith
  have hviol_nn : 0 ≤ max 0 ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M, (N k i : ℝ)) - B) :=
    le_max_left _ _
  exact ⟨hjoint, by linarith⟩

/-- **Theorem 1 (End-to-end `O(√K)` regret bound)** (`\label{thm:rollout-allocation-regret}`,
lines 571--574): along any `IsCeroTrajectory` with tuned step sizes
`η_θ = D_θ / (G_θ √K)` and `η_μ = D_μ / (G_μ √K)` and truncation level
`ε ≤ 1 / (M √K Nmax)` (`0 < M, 0 < K, 0 < Nmax`), CERO achieves explicit `O(√K)` regret
and budget-violation bounds `(D_θ G_θ + D_μ G_μ + 1) √K`. -/
theorem thm_rollout_allocation_regret_sqrt {M K Nmax : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hNmax : 0 < Nmax) {B η ε μBar : ℝ} (hB : 0 ≤ B) (hη : 0 < η)
    {q : Fin M → ℝ} (hq : ∀ i, 0 < q i) (hε : 0 < ε) (hεc : ∀ i, ε ≤ η * q i)
    (hε_small : ε ≤ 1 / ((M : ℝ) * Real.sqrt K * (Nmax : ℝ))) (hμBar : 1 ≤ μBar)
    {θ : ℕ → EuclideanSpace ℝ (Fin M)} {μ : ℕ → ℝ} {N : ℕ → Fin M → ℕ}
    (htraj : IsCeroTrajectory K Nmax B ε μBar
      (thetaDomainDiam ε (fun i ↦ η * q i) /
        (Real.sqrt (∑ i : Fin M,
          ((1 / (K : ℝ)) * (Real.log ((η * q i) / ε) / (η * q i)) + (Nmax : ℝ)) ^ 2) *
          Real.sqrt K))
      (muDomainDiam μBar / (max (B / (K : ℝ)) ((M : ℝ) * (Nmax : ℝ)) * Real.sqrt K))
      (fun i ↦ η * q i) θ μ N) :
    let c : Fin M → ℝ := fun i ↦ η * q i
    let G_θ : ℝ := Real.sqrt
      (∑ i : Fin M, ((1 / (K : ℝ)) * (Real.log (c i / ε) / c i) + (Nmax : ℝ)) ^ 2)
    let G_μ : ℝ := max (B / (K : ℝ)) ((M : ℝ) * (Nmax : ℝ))
    (ceroRegret K Nmax B η q N +
        max 0 ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin M, (N k i : ℝ)) - B) ≤
      (thetaDomainDiam ε c * G_θ + muDomainDiam μBar * G_μ + 1) * Real.sqrt K) ∧
    (ceroRegret K Nmax B η q N ≤
      (thetaDomainDiam ε c * G_θ + muDomainDiam μBar * G_μ + 1) * Real.sqrt K) := by
  let c : Fin M → ℝ := fun i ↦ η * q i
  let G_θ : ℝ := Real.sqrt
    (∑ i : Fin M, ((1 / (K : ℝ)) * (Real.log (c i / ε) / c i) + (Nmax : ℝ)) ^ 2)
  let G_μ : ℝ := max (B / (K : ℝ)) ((M : ℝ) * (Nmax : ℝ))
  have hc : ∀ i, 0 < c i := fun i ↦ mul_pos hη (hq i)
  have hG_θ : 0 ≤ G_θ := Real.sqrt_nonneg _
  have hG_μ : 0 ≤ G_μ := le_trans (by positivity) (le_max_left (B / (K : ℝ)) _)
  have hθ_mem : ∀ k ∈ Finset.Icc 1 K, θ k ∈ ceroThetaDomain ε c := fun k hk ↦
    htraj.theta_mem (Finset.Icc_subset_Icc_right (Nat.le_succ K) hk)
  have hμ_mem : ∀ k ∈ Finset.Icc 1 K, μ k ∈ ceroMuDomain μBar := fun k hk ↦
    htraj.mu_mem (Finset.Icc_subset_Icc_right (Nat.le_succ K) hk)
  have hN_bounds : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin M,
      0 ≤ (N k i : ℝ) ∧ (N k i : ℝ) ≤ (Nmax : ℝ) := by
    intro k hk i
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [htraj.2.2.1 k hk i]
    exact Nat.cast_le.mpr (ceroAllocRule_le_Nmax Nmax (θ k i) (μ k))
  have htraj_θ : IsProjAscentTraj (ceroThetaDomain ε c)
      (fun k y ↦ promptDualReward K c (fun i ↦ (N k i : ℝ)) y) K
      (fun _ ↦ thetaDomainDiam ε c / (G_θ * Real.sqrt K)) θ
      (fun k ↦ promptDualSupergrad K c (fun i ↦ (N k i : ℝ)) (θ k)) := by
    refine ⟨htraj.1, fun k hk y hy ↦ ?_, htraj.2.2.2.1⟩
    have hθk := hθ_mem k hk
    exact promptDualReward_supergrad_on_nonneg K hc (fun i ↦ (N k i : ℝ))
      (fun i ↦ hε.trans_le (hθk i).1) (fun i ↦ (hθk i).2)
      (fun i ↦ hε.le.trans (hy i).1)
  have htraj_μ : IsProjAscentTraj (ceroMuDomain μBar)
      (fun k v ↦ budgetDualReward (B / (K : ℝ)) (fun i ↦ (N k i : ℝ)) v) K
      (fun _ ↦ muDomainDiam μBar / (G_μ * Real.sqrt K)) μ
      (fun k ↦ budgetDualSupergrad (B / (K : ℝ)) (fun i ↦ (N k i : ℝ))) :=
    IsProjAscentTraj.of_hilbertSubdiff htraj.2.1
      (fun k _ ↦ neg_budgetDualSupergrad_mem_hilbertSubdiff (B / (K : ℝ)) _ (μ k))
      htraj.2.2.2.2
  have hg_θ_norm : ∀ k ∈ Finset.Icc 1 K,
      ‖promptDualSupergrad K c (fun i ↦ (N k i : ℝ)) (θ k)‖ ≤ G_θ := fun k hk ↦
    norm_promptDualSupergrad_le K Nmax hε (hθ_mem k hk)
      (fun i ↦ (hN_bounds k hk i).1) (fun i ↦ (hN_bounds k hk i).2)
  have hg_μ_norm : ∀ k ∈ Finset.Icc 1 K,
      ‖budgetDualSupergrad (B / (K : ℝ)) (fun i ↦ (N k i : ℝ))‖ ≤ G_μ := fun k hk ↦
    norm_budgetDualSupergrad_le Nmax (div_nonneg hB (Nat.cast_nonneg K))
      (fun i ↦ (hN_bounds k hk i).1) (fun i ↦ (hN_bounds k hk i).2)
  obtain ⟨hreg_θ, hreg_μ⟩ := lem_oco_dual_regret hεc (zero_le_one.trans hμBar) hG_θ hG_μ
    htraj_θ htraj_μ hg_θ_norm hg_μ_norm
  obtain ⟨hjoint, hreg⟩ := thm_rollout_allocation_regret hK hB hη hq hε hεc hμBar
    hθ_mem hμ_mem htraj.2.2.1 hreg_θ hreg_μ
  have htrunc_le : ε * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ) ≤ Real.sqrt K := by
    have hsum_le : ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ) ≤
        (M : ℝ) * ((K : ℝ) * (Nmax : ℝ)) := by
      calc ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)
          ≤ ∑ _i : Fin M, ((K : ℝ) * (Nmax : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)
                ≤ ∑ k ∈ Finset.Icc 1 K, (Nmax : ℝ) :=
                  Finset.sum_le_sum fun k hk ↦ (hN_bounds k hk i).2
              _ = (K : ℝ) * (Nmax : ℝ) := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (M : ℝ) * ((K : ℝ) * (Nmax : ℝ)) := by simp
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    have hN_pos : (0 : ℝ) < (Nmax : ℝ) := Nat.cast_pos.mpr hNmax
    have hK_sq : (K : ℝ) = Real.sqrt K ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg K)).symm
    have hcancel : (1 / ((M : ℝ) * Real.sqrt K * (Nmax : ℝ))) *
        ((M : ℝ) * ((K : ℝ) * (Nmax : ℝ))) = Real.sqrt K := by
      calc (1 / ((M : ℝ) * Real.sqrt K * (Nmax : ℝ))) * ((M : ℝ) * ((K : ℝ) * (Nmax : ℝ)))
          = (1 / ((M : ℝ) * Real.sqrt K * (Nmax : ℝ))) *
              ((M : ℝ) * ((Real.sqrt K ^ 2) * (Nmax : ℝ))) := by rw [← hK_sq]
        _ = Real.sqrt K := by field_simp [hM_pos.ne', hsqK.ne', hN_pos.ne']
    calc ε * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 K, (N k i : ℝ)
        ≤ ε * ((M : ℝ) * ((K : ℝ) * (Nmax : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le hε.le
      _ ≤ (1 / ((M : ℝ) * Real.sqrt K * (Nmax : ℝ))) * ((M : ℝ) * ((K : ℝ) * (Nmax : ℝ))) :=
          mul_le_mul_of_nonneg_right hε_small (by positivity)
      _ = Real.sqrt K := hcancel
  have hlin : thetaDomainDiam ε c * G_θ * Real.sqrt K + muDomainDiam μBar * G_μ * Real.sqrt K +
      Real.sqrt K = (thetaDomainDiam ε c * G_θ + muDomainDiam μBar * G_μ + 1) * Real.sqrt K := by
    ring
  exact ⟨by dsimp [c, G_θ, G_μ]; linarith, by dsimp [c, G_θ, G_μ]; linarith⟩

/-! ### Counterexample to omission of `ε` in Eq. (6) and concrete non-vacuity witness -/

/-- **Counterexample to unadjusted Step 2 (`Eq. (6)`)**: for
`M = 1`, `K = 1`, `Nmax = 1`, `B = 1`, `η = 1`, `q 0 = 1`, `ε = 1`, `μBar = 1`, with
`θ 1 = (1)`, `μ 1 = 0`, `N 1 0 = 1`, the prompt-level OCO regret `Reg_θ` is `0`, while
`-ALG = -(1 - exp(-1)) > -1 = ∑_{k,i} (U_i^*(θ_i^k) / K - θ_i^k N_{i,k}) + Reg_θ`.
Thus `Eq. (6)` requires the explicit `ε`-truncation residual `ε ∑_{i,k} N_{i,k}` proved in
`step2_utility_oco_control`. -/
theorem exists_step2_truncation_counterexample :
    ∃ (q : Fin 1 → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin 1)) (μ : ℕ → ℝ) (N : ℕ → Fin 1 → ℕ),
      (∀ i, 0 < q i) ∧
      (∀ i, (1 : ℝ) ≤ 1 * q i) ∧
      IsCeroTrajectory 1 1 1 1 1 0 0 (fun i ↦ 1 * q i) θ μ N ∧
      (sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 1,
          promptDualReward 1 (fun i ↦ 1 * q i) (fun i ↦ (N k i : ℝ)) y) ''
          ceroThetaDomain 1 (fun i ↦ 1 * q i)) -
        ∑ k ∈ Finset.Icc 1 1,
          promptDualReward 1 (fun i ↦ 1 * q i) (fun i ↦ (N k i : ℝ)) (θ k) ≤ 0) ∧
      ((∑ k ∈ Finset.Icc 1 1, ∑ i : Fin 1,
          ((1 / (1 : ℝ)) * ceroConj (1 * q i) (θ k i) - θ k i * (N k i : ℝ))) + 0 <
        -onlineAlgUtility 1 1 q N) := by
  let q : Fin 1 → ℝ := fun _ ↦ 1
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let θ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ θ₁
  let μ : ℕ → ℝ := fun _ ↦ 0
  let N : ℕ → Fin 1 → ℕ := fun _ _ ↦ 1
  have hθ₁ : θ₁ ∈ ceroThetaDomain 1 (fun i ↦ 1 * q i) := fun i ↦ by
    simp [θ₁, q]
  have hμ₁ : (0 : ℝ) ∈ ceroMuDomain 1 := ⟨le_rfl, zero_le_one⟩
  have htraj : IsCeroTrajectory 1 1 1 1 1 0 0 (fun i ↦ 1 * q i) θ μ N := by
    refine ⟨hθ₁, hμ₁, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · have h10 : (0 : ℝ) < (1 : ℝ) := zero_lt_one
      simp [ceroAllocRule_def, θ, θ₁, μ, N, h10]
    · dsimp only [θ]
      rw [projAscentStep_def, zero_smul, add_zero, Optimization.metricProj_eq_self hθ₁]
    · dsimp only [μ]
      rw [projAscentStep_def, zero_smul, add_zero, Optimization.metricProj_eq_self hμ₁]
  have hreg0 : sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 1,
      promptDualReward 1 (fun i ↦ 1 * q i) (fun i ↦ (N k i : ℝ)) y) ''
      ceroThetaDomain 1 (fun i ↦ 1 * q i)) -
    ∑ k ∈ Finset.Icc 1 1,
      promptDualReward 1 (fun i ↦ 1 * q i) (fun i ↦ (N k i : ℝ)) (θ k) ≤ 0 := by
    have hle : sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 1,
        promptDualReward 1 (fun i ↦ 1 * q i) (fun i ↦ (N k i : ℝ)) y) ''
        ceroThetaDomain 1 (fun i ↦ 1 * q i)) ≤
      ∑ k ∈ Finset.Icc 1 1,
        promptDualReward 1 (fun i ↦ 1 * q i) (fun i ↦ (N k i : ℝ)) (θ k) := by
      refine csSup_le ⟨_, ⟨θ₁, hθ₁, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy0 : y 0 = 1 := le_antisymm (by simpa [q] using (hy 0).2) (hy 0).1
      have hθ0 : θ 1 0 = 1 := rfl
      simp [promptDualReward_def, hy0, hθ0]
    linarith
  have hstrict : (∑ k ∈ Finset.Icc 1 1, ∑ i : Fin 1,
      ((1 / (1 : ℝ)) * ceroConj (1 * q i) (θ k i) - θ k i * (N k i : ℝ))) + 0 <
      -onlineAlgUtility 1 1 q N := by
    have hlhs : (∑ k ∈ Finset.Icc 1 1, ∑ i : Fin 1,
        ((1 / (1 : ℝ)) * ceroConj (1 * q i) (θ k i) - θ k i * (N k i : ℝ))) + 0 = -1 := by
      simp [θ, θ₁, q, N]
    have hrhs : -onlineAlgUtility 1 1 q N = -(1 - Real.exp (-1)) := by
      simp [onlineAlgUtility_def, ceroUtility_def, q, N]
    rw [hlhs, hrhs]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  exact ⟨q, θ, μ, N, fun _ ↦ zero_lt_one, fun _ ↦ by simp [q], htraj, hreg0, hstrict⟩

/-- **Non-vacuity joint witness**: instantiates a non-degenerate CERO instance (`M = 2`, `K = 4`,
`Nmax = 2`, `B = 8`, `η = 1`, `ε = 1 / 16`, `μBar = 2`) with Beta-posterior informativeness
scores `q 0 = betaInfoScore 1 1 = 1 / 6` and `q 1 = betaInfoScore 3 1 = 3 / 20`, verifying that
all hypotheses of `thm_rollout_allocation_regret_sqrt` hold simultaneously alongside positive
offline optimal utility `0 < optValue`. -/
theorem exists_cero_nontrivial_witness :
    ∃ (q : Fin 2 → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin 2)) (μ : ℕ → ℝ) (N : ℕ → Fin 2 → ℕ),
      q 0 = betaInfoScore 1 1 ∧
      q 1 = betaInfoScore 3 1 ∧
      (∀ i, 0 < q i) ∧
      (∀ i, (1 / 16 : ℝ) ≤ 1 * q i) ∧
      ((1 / 16 : ℝ) ≤ 1 / ((2 : ℝ) * Real.sqrt 4 * (2 : ℝ))) ∧
      IsCeroTrajectory 4 2 8 (1 / 16) 2
        (thetaDomainDiam (1 / 16) (fun i ↦ 1 * q i) /
          (Real.sqrt (∑ i : Fin 2,
            ((1 / (4 : ℝ)) * (Real.log ((1 * q i) / (1 / 16)) / (1 * q i)) + (2 : ℝ)) ^ 2) *
            Real.sqrt 4))
        (muDomainDiam 2 / (max (8 / (4 : ℝ)) ((2 : ℝ) * (2 : ℝ)) * Real.sqrt 4))
        (fun i ↦ 1 * q i) θ μ N ∧
      0 < optValue 2 4 2 8 1 q := by
  let q : Fin 2 → ℝ := ![betaInfoScore 1 1, betaInfoScore 3 1]
  have hq0 : q 0 = 1 / 6 := by
    change betaInfoScore 1 1 = 1 / 6
    rw [betaInfoScore_eq zero_lt_one zero_lt_one]
    norm_num
  have hq1 : q 1 = 3 / 20 := by
    change betaInfoScore 3 1 = 3 / 20
    rw [betaInfoScore_eq (by norm_num) zero_lt_one]
    norm_num
  have hq_pos : ∀ i : Fin 2, 0 < q i := by
    intro i
    fin_cases i
    · have : q ⟨0, by omega⟩ = 1 / 6 := hq0; linarith
    · have : q ⟨1, by omega⟩ = 3 / 20 := hq1; linarith
  have hεc : ∀ i : Fin 2, (1 / 16 : ℝ) ≤ 1 * q i := by
    intro i
    fin_cases i
    · have : q ⟨0, by omega⟩ = 1 / 6 := hq0; linarith
    · have : q ⟨1, by omega⟩ = 3 / 20 := hq1; linarith
  have hε_small : (1 / 16 : ℝ) ≤ 1 / ((2 : ℝ) * Real.sqrt 4 * (2 : ℝ)) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  let c : Fin 2 → ℝ := fun i ↦ 1 * q i
  let η_θ : ℝ := thetaDomainDiam (1 / 16) c /
    (Real.sqrt (∑ i : Fin 2,
      ((1 / (4 : ℝ)) * (Real.log (c i / (1 / 16)) / c i) + (2 : ℝ)) ^ 2) * Real.sqrt 4)
  let η_μ : ℝ := muDomainDiam 2 / (max (8 / (4 : ℝ)) ((2 : ℝ) * (2 : ℝ)) * Real.sqrt 4)
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 16 : ℝ))
  have hθ₁ : θ₁ ∈ ceroThetaDomain (1 / 16) c := fun i ↦ ⟨le_rfl, hεc i⟩
  have hμ₁ : (0 : ℝ) ∈ ceroMuDomain 2 := ⟨le_rfl, by norm_num⟩
  have hopt_pos : 0 < optValue 2 4 2 8 1 q := by
    let Nfeas : Fin 2 → Fin 4 → ℕ := fun _ _ ↦ 1
    have hfeas : IsFeasibleAlloc 2 8 Nfeas := by
      refine ⟨fun _ _ ↦ by norm_num, ?_⟩
      simp only [Nfeas, Nat.cast_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    have hutil_pos : 0 < allocUtility 1 q Nfeas := by
      rw [allocUtility_def, Fin.sum_univ_two]
      have hs0 : ∑ k : Fin 4, (Nfeas 0 k : ℝ) = 4 := by simp [Nfeas]
      rw [hs0]
      exact add_pos
        ((ceroUtility_nonneg zero_le_one (hq_pos 0).le (by norm_num)).lt_of_ne'
          (by
            rw [ceroUtility_def]
            have hlt : Real.exp (-(1 * q 0) * 4) < 1 :=
              Real.exp_lt_one_iff.mpr (by have := hq_pos 0; nlinarith)
            linarith))
        ((ceroUtility_nonneg zero_le_one (hq_pos 1).le (by norm_num)).lt_of_ne'
          (by
            rw [ceroUtility_def]
            have hlt : Real.exp (-(1 * q 1) * 4) < 1 :=
              Real.exp_lt_one_iff.mpr (by have := hq_pos 1; nlinarith)
            linarith))
    exact hutil_pos.trans_le (allocUtility_le_optValue hfeas)
  exact ⟨q,
    ceroRolloutTheta 4 2 8 (1 / 16) 2 η_θ η_μ c θ₁ 0,
    ceroRolloutMu 4 2 8 (1 / 16) 2 η_θ η_μ c θ₁ 0,
    ceroRolloutAlloc 4 2 8 (1 / 16) 2 η_θ η_μ c θ₁ 0,
    rfl, rfl, hq_pos, hεc, hε_small,
    isCeroTrajectory_ceroRollout 4 2 8 (1 / 16) 2 η_θ η_μ c hθ₁ hμ₁,
    hopt_pos⟩

end Papers.arxiv_2606_05606
