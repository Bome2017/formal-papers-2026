module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09337.ZerothOrderOracle

/-!
# Unified Two-Timescale Stochastic Approximation Drift Process and Algorithm 1 Instantiation

This module formalizes the unified two-timescale stochastic approximation framework from
Appendix B.2 of `arXiv:2605.09337v1`, including the $\lambda_n^2$ finite-difference Taylor-bias
second-moment coefficient required in the zeroth-order setting:

1. **Unified two-timescale drift process (`IsTwoTimescaleDriftProcess`)**: packages the adapted
   iterates $(x_n, y_n, \tau_n)$, fast/slow recursions, conditional expectation identities,
   bias bound $K_1 \lambda_n$, conditional second-moment bound
   $K_2 \|\cdot\|^2 + K_3 / \lambda_n^2 + K_4 + K_{4,\lambda} \lambda_n^2$, and uniform slow
   drift bound $K_5$.
2. **Measurability, growth, and $L^2$ propagation** (`stronglyMeasurable_x_delayed`,
   `norm_x_le_of_norm_x_zero_le`, `memLp_x`, `integrable_x`, `memLp_y`, `integrable_y`,
   `memLp_x_delayed`, `stronglyMeasurable_gradf_x`, `memLp_gradf_x`, `memLp_gradf_x_delayed`).
3. **Algorithm 1 instantiation** (`IsTwoTimescaleDriftProcess.ofFirstOrder`,
   `IsTwoTimescaleDriftProcess.ofZerothOrder`, `IsTwoTimescaleDriftProcess.ofZerothOrderCoupled`):
   explicitly derives `IsTwoTimescaleDriftProcess` from `farSignStepX` / `farSignStepY` under
   Assumptions 1–3 and uniform asynchronous arrivals (Lemmas B.1, B.2, Remark B.1, Lemma B.3).

## Main declarations

* `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess`.
* `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.stronglyMeasurable_x_delayed`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.norm_x_le_of_norm_x_zero_le`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.memLp_x`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.integrable_x`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.memLp_y`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.integrable_y`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.memLp_x_delayed`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.memLp_gradf_x`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.memLp_gradf_x_delayed`.
* `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.ofFirstOrder`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.ofZerothOrder`,
  `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.ofZerothOrderCoupled`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Algorithm 1 (`\label{alg:R-SIGN_Pseudocode}`, lines 414–477) and Appendix A.1
    (`\label{eq:slow time scaleA}`–`\label{AZOSJDr}`, lines 3095–3175).
  * Section B.2 (`\label{hwn}`, lines 3562–3628).

## Formalization Notes

None (the explicit $K_{4,\lambda} \lambda_n^2$ term tracks the $\mathcal{O}(\lambda_n^2)$
Taylor-bias contribution from Lemma B.2(b) / Remark B.1 into the rate analysis).
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-- Unified two-timescale stochastic approximation process and drift conditions from Section B.2
(equations `\label{eq:slow time scaleA}`, and `\label{rysh}`, lines 3095–3108 and 3562–3628).
Here `K4_lam`
captures the $\mathcal{O}(\lambda_n^2)$ second-moment Taylor-bias term from Lemma B.2(b) and
Remark B.1. -/
structure IsTwoTimescaleDriftProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) {d N m : ℕ}
    (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β lam : ℕ → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ)
    (g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (K1 K2 K3 K4 K4_lam K5 : ℝ) : Prop where
  /-- Strong adaptedness of the global parameter iterates $x_n$ to $\mathcal{F}_n$. -/
  adapted_x : StronglyAdapted ℱ x
  /-- Strong adaptedness of the worker auxiliary iterates $y_n^{(w)}$ to $\mathcal{F}_n$. -/
  adapted_y : ∀ w, StronglyAdapted ℱ (fun n ω ↦ y n ω w)
  /-- Strong adaptedness of the staleness delays $\tau_n^{(w)}$ to $\mathcal{F}_n$. -/
  adapted_τ : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w)
  /-- Causal delay bound $0 \le \tau_n^{(w)} \le n$. -/
  τ_le : ∀ n ω w, τ_w n ω w ≤ n
  /-- Strong $\mathcal{F}_{n+1}$-measurability of the slow-timescale drift $\widetilde{g}(n)$. -/
  stronglyMeasurable_g_tilde : ∀ n, StronglyMeasurable[ℱ (n + 1)] (g_tilde n)
  /-- Strong $\mathcal{F}_{n+1}$-measurability of the fast-timescale drift
  $\widetilde{h}^{(w)}(n)$ for honest workers $w \in \mathcal{A}^c$. -/
  stronglyMeasurable_h_tilde : ∀ n, ∀ w ∈ A_advᶜ,
    StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ h_tilde n ω w)
  /-- Square-integrability of $\widetilde{g}(n)$. -/
  memLp_g_tilde : ∀ n, MemLp (g_tilde n) 2 μ
  /-- Square-integrability of $\widetilde{h}^{(w)}(n)$ for honest workers $w \in \mathcal{A}^c$. -/
  memLp_h_tilde : ∀ n, ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ h_tilde n ω w) 2 μ
  /-- Fast-timescale ($y$-update) recursion (`\label{eq:slow time scaleA}`, line 3096):
  $y_{n+1}^{(w)} = y_n^{(w)} + \beta_n \widetilde{h}^{(w)}(n)$. -/
  step_y : ∀ n ω w, y (n + 1) ω w = y n ω w + β n • h_tilde n ω w
  /-- Slow-timescale ($x$-update) recursion (`\label{eq:fast time scaleB}`, line 3104):
  $x_{n+1} = x_n + \alpha_n \widetilde{g}(n)$. -/
  step_x : ∀ n ω, x (n + 1) ω = x n ω + α n • g_tilde n ω
  /-- Strong adaptedness of the finite-difference bias $B_n^{(w)}$ for honest workers. -/
  adapted_B_bias : ∀ w ∈ A_advᶜ, StronglyAdapted ℱ (fun n ω ↦ B_bias n ω w)
  /-- Nonnegativity of $K_1 \ge 0$. -/
  K1_nonneg : 0 ≤ K1
  /-- Nonnegativity of $K_2 \ge 0$. -/
  K2_nonneg : 0 ≤ K2
  /-- Nonnegativity of $K_3 \ge 0$. -/
  K3_nonneg : 0 ≤ K3
  /-- Nonnegativity of $K_4 \ge 0$. -/
  K4_nonneg : 0 ≤ K4
  /-- Nonnegativity of $K_{4,\lambda} \ge 0$. -/
  K4_lam_nonneg : 0 ≤ K4_lam
  /-- Strict positivity of the uniform slow-drift bound $K_5 > 0$. -/
  K5_pos : 0 < K5
  /-- Fast-timescale conditional expectation identity (`\label{hwn}`, line 3568) for all honest
  workers $w \in \mathcal{A}^c$. -/
  condExp_h_tilde : ∀ n, ∀ w ∈ A_advᶜ,
    μ[fun ω ↦ h_tilde n ω w | ℱ n] =ᵐ[μ]
      fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w + B_bias n ω w
  /-- Uniform bias bound $\|B_n^{(w)}\| \le K_1 \lambda_n$ (`\label{hwn}`, line 3578) for all
  honest workers $w \in \mathcal{A}^c$. -/
  norm_B_bias_le : ∀ n, ∀ w ∈ A_advᶜ, ∀ ω, ‖B_bias n ω w‖ ≤ K1 * lam n
  /-- Fast-timescale conditional second-moment bound (`\label{C2M}`, line 3586) for all honest
  workers $w \in \mathcal{A}^c$. -/
  condExp_norm_sq_h_tilde_le : ∀ n, ∀ w ∈ A_advᶜ,
    μ[fun ω ↦ ‖h_tilde n ω w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K2 * ‖dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w‖ ^ 2 +
        K3 / lam n ^ 2 + K4 + K4_lam * lam n ^ 2
  /-- Slow-timescale conditional expectation decomposition (`\label{Tgn}`, line 3606):
  $\mathbb{E}[\widetilde{g}(n) \mid \mathcal{F}_n] = g(x_n, y_n) + b(x_n, y_n)$. -/
  condExp_g_tilde : ∀ n,
    μ[g_tilde n | ℱ n] =ᵐ[μ]
      fun ω ↦ idealSlowDrift A A_adv gradf (x n ω) (y n ω) +
        biasSlowDrift A A_adv gradf (x n ω) (y n ω)
  /-- Uniform pointwise slow-timescale drift bound $\|\widetilde{g}(n)\| \le K_5$
  (`\label{rysh}`, line 3619). -/
  norm_g_tilde_le : ∀ n ω, ‖g_tilde n ω‖ ≤ K5

private theorem stronglyMeasurable_x_delayed_prefix {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {d N : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (τ_w : ℕ → Ω → Fin N → ℕ)
    {n : ℕ} (w : Fin N)
    (hx_adp : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hτ_meas : StronglyMeasurable[ℱ n] (fun ω ↦ τ_w n ω w)) :
    StronglyMeasurable[ℱ n] (fun ω ↦ x (n - τ_w n ω w) ω) := by
  have hsum : (fun ω ↦ x (n - τ_w n ω w) ω) =
      ∑ k ∈ Finset.range (n + 1),
        fun ω ↦ (if n - τ_w n ω w = k then (1 : ℝ) else 0) • x k ω := by
    ext ω i; simp only [Finset.sum_apply]
    have hmem : n - τ_w n ω w ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n (τ_w n ω w)))
    rw [Finset.sum_eq_single (n - τ_w n ω w)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hnot; exact False.elim (hnot hmem)
  rw [hsum]
  refine Finset.stronglyMeasurable_sum (Finset.range (n + 1)) fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hτm : Measurable[ℱ n] (fun ω ↦ n - τ_w n ω w) :=
    (measurable_of_countable (fun t : ℕ ↦ n - t)).comp hτ_meas.measurable
  have hind : StronglyMeasurable[ℱ n]
      (fun ω ↦ if n - τ_w n ω w = k then (1 : ℝ) else 0) :=
    (Measurable.ite (hτm (measurableSet_singleton k))
      measurable_const measurable_const).stronglyMeasurable
  exact hind.smul ((hx_adp k hkle).mono (ℱ.mono hkle))

private theorem memLp_x_delayed_prefix {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {d N : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (τ_w : ℕ → Ω → Fin N → ℕ)
    {n : ℕ} (w : Fin N)
    (hτ_meas : StronglyMeasurable[ℱ n] (fun ω ↦ τ_w n ω w))
    (hx_L2 : ∀ k ≤ n, MemLp (x k) 2 μ) :
    MemLp (fun ω ↦ x (n - τ_w n ω w) ω) 2 μ := by
  have hsum : (fun ω ↦ x (n - τ_w n ω w) ω) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        (if n - τ_w n ω w = k then (1 : ℝ) else 0) • x k ω := by
    ext ω
    have hmem : n - τ_w n ω w ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n (τ_w n ω w)))
    rw [Finset.sum_eq_single (n - τ_w n ω w)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hnot; exact False.elim (hnot hmem)
  rw [hsum]
  refine memLp_finsetSum (Finset.range (n + 1)) fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hτm : Measurable (fun ω ↦ n - τ_w n ω w) :=
    (measurable_of_countable (fun t : ℕ ↦ n - t)).comp (hτ_meas.mono (ℱ.le n)).measurable
  have hind : StronglyMeasurable (fun ω ↦ if n - τ_w n ω w = k then (1 : ℝ) else 0) :=
    (Measurable.ite (hτm (measurableSet_singleton k))
      measurable_const measurable_const).stronglyMeasurable
  refine (hx_L2 k hkle).norm.mono'
    (hind.aestronglyMeasurable.smul (hx_L2 k hkle).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  split_ifs <;> simp

private theorem memLp_gradf_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 μ) :
    MemLp (fun ω ↦ gradf (z ω)) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ gradf (z ω)) μ :=
    hf.continuous_gradf.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hg : MemLp (fun ω ↦ ‖gradf 0‖ + L * ‖z ω‖) 2 μ :=
    (memLp_const ‖gradf 0‖).add (hz.norm.const_mul L)
  refine hg.mono' hm (ae_of_all _ fun ω ↦ ?_)
  calc ‖gradf (z ω)‖
      = ‖(gradf (z ω) - gradf 0) + gradf 0‖ := by abel_nf
    _ ≤ ‖gradf (z ω) - gradf 0‖ + ‖gradf 0‖ := norm_add_le _ _
    _ ≤ L * ‖z ω - 0‖ + ‖gradf 0‖ := by gcongr; exact hf.lipschitz_grad (z ω) 0
    _ = ‖gradf 0‖ + L * ‖z ω‖ := by simp [add_comm]

private theorem memLp_centralDiffBias_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d N m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz_meas : StronglyMeasurable z)
    {lam : ℝ} (hlam : 0 < lam) (w : Fin N) :
    MemLp (fun ω ↦ zerothOrderBiasVec f gradf A (z ω) lam w) 2 μ := by
  have hm : StronglyMeasurable (fun ω ↦ zerothOrderBiasVec f gradf A (z ω) lam w) :=
    (continuous_zerothOrderBiasVec hf.continuous_f hf.continuous_gradf A lam
      w).comp_stronglyMeasurable hz_meas
  refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt m * L * lam * A_bar ^ 2)
    (ae_of_all _ fun ω ↦ norm_zerothOrderBiasVec_le hf hA (z ω) hlam w)

namespace IsTwoTimescaleDriftProcess

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
  {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
  {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {α β lam : ℕ → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {τ_w : ℕ → Ω → Fin N → ℕ}
  {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {K1 K2 K3 K4 K4_lam K5 : ℝ}

/-- Every delayed iterate $\omega \mapsto x_{n - \tau_n^{(w)}(\omega)}(\omega)$ is
$\mathcal{F}_n$-strongly measurable. -/
theorem stronglyMeasurable_x_delayed
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (n : ℕ) (w : Fin N) :
    StronglyMeasurable[ℱ n] (fun ω ↦ x (n - τ_w n ω w) ω) :=
  stronglyMeasurable_x_delayed_prefix x τ_w w (fun k _ ↦ hp.adapted_x k) (hp.adapted_τ w n)

/-- Deterministic finite-horizon growth bound on $\|x_n(\omega)\|$: if $\|x_0(\omega)\| \le R_0$,
then $\|x_n(\omega)\| \le R_0 + (\sum_{k < n} |\alpha_k|) K_5$. -/
theorem norm_x_le_of_norm_x_zero_le
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {R₀ : ℝ} (hx₀ : ∀ ω, ‖x 0 ω‖ ≤ R₀) (n : ℕ) (ω : Ω) :
    ‖x n ω‖ ≤ R₀ + (∑ k ∈ Finset.range n, |α k|) * K5 := by
  induction n with
  | zero => simpa using hx₀ ω
  | succ k ih =>
    rw [hp.step_x k ω, Finset.sum_range_succ, add_mul]
    calc ‖x k ω + α k • g_tilde k ω‖
        ≤ ‖x k ω‖ + ‖α k • g_tilde k ω‖ := norm_add_le _ _
      _ ≤ (R₀ + (∑ j ∈ Finset.range k, |α j|) * K5) + |α k| * K5 := by
          refine add_le_add ih ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hp.norm_g_tilde_le k ω) (abs_nonneg _)
      _ = R₀ + ((∑ j ∈ Finset.range k, |α j|) * K5 + |α k| * K5) := by ring

/-- Square-integrability `MemLp (x n) 2 μ` for all $n \ge 0$ when `MemLp (x 0) 2 μ`. -/
theorem memLp_x
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) (n : ℕ) :
    MemLp (x n) 2 μ := by
  induction n with
  | zero => exact hx₀
  | succ k ih =>
    have hstep : x (k + 1) = fun ω ↦ x k ω + α k • g_tilde k ω := funext (hp.step_x k)
    rw [hstep]; exact ih.add ((hp.memLp_g_tilde k).const_smul (α k))

/-- Integrability of $x_n$ for all $n \ge 0$ when `MemLp (x 0) 2 μ`. -/
theorem integrable_x [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) (n : ℕ) :
    Integrable (x n) μ :=
  (hp.memLp_x hx₀ n).integrable one_le_two

/-- Square-integrability `MemLp (fun ω ↦ y n ω w) 2 μ` for honest workers $w \in \mathcal{A}^c$
and all $n \ge 0$ when `MemLp (fun ω ↦ y 0 ω w) 2 μ`. -/
theorem memLp_y
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {w : Fin N} (hw : w ∈ A_advᶜ) (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ y n ω w) 2 μ := by
  induction n with
  | zero => exact hy₀
  | succ k ih =>
    have hstep : (fun ω ↦ y (k + 1) ω w) = fun ω ↦ y k ω w + β k • h_tilde k ω w :=
      funext fun ω ↦ hp.step_y k ω w
    rw [hstep]; exact ih.add ((hp.memLp_h_tilde k w hw).const_smul (β k))

/-- Integrability of $y_n^{(w)}$ for honest workers $w \in \mathcal{A}^c$ and all $n \ge 0$. -/
theorem integrable_y [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {w : Fin N} (hw : w ∈ A_advᶜ) (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) (n : ℕ) :
    Integrable (fun ω ↦ y n ω w) μ :=
  (hp.memLp_y hw hy₀ n).integrable one_le_two

/-- Square-integrability of $\omega \mapsto x_{n - \tau_n^{(w)}(\omega)}(\omega)$
for all $n \ge 0$ when `MemLp (x 0) 2 μ`. -/
theorem memLp_x_delayed
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) (n : ℕ) (w : Fin N) :
    MemLp (fun ω ↦ x (n - τ_w n ω w) ω) 2 μ :=
  memLp_x_delayed_prefix x τ_w w (hp.adapted_τ w n) (fun k _ ↦ hp.memLp_x hx₀ k)

/-- Strong $\mathcal{F}_n$-measurability of $\nabla f(x_n)$ under `IsSmoothCoerciveObjective`. -/
theorem stronglyMeasurable_gradf_x
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x n ω)) :=
  hf.continuous_gradf.comp_stronglyMeasurable (hp.adapted_x n)

/-- Strong $\mathcal{F}_n$-measurability of $\nabla f(x_{n - \tau_n^{(w)}})$ under
`IsSmoothCoerciveObjective`. -/
theorem stronglyMeasurable_gradf_x_delayed
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (n : ℕ) (w : Fin N) :
    StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x (n - τ_w n ω w) ω)) :=
  hf.continuous_gradf.comp_stronglyMeasurable (hp.stronglyMeasurable_x_delayed n w)

/-- Square-integrability of $\nabla f(x_n)$ under `IsSmoothCoerciveObjective` and
`MemLp (x 0) 2 μ`. -/
theorem memLp_gradf_x [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (hx₀ : MemLp (x 0) 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ gradf (x n ω)) 2 μ :=
  memLp_gradf_comp hf (hp.memLp_x hx₀ n)

/-- Square-integrability of $\nabla f(x_{n - \tau_n^{(w)}})$ under `IsSmoothCoerciveObjective` and
`MemLp (x 0) 2 μ`. -/
theorem memLp_gradf_x_delayed [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (hx₀ : MemLp (x 0) 2 μ) (n : ℕ) (w : Fin N) :
    MemLp (fun ω ↦ gradf (x (n - τ_w n ω w) ω)) 2 μ :=
  memLp_gradf_comp hf (hp.memLp_x_delayed hx₀ n w)

end IsTwoTimescaleDriftProcess

/-! ### Algorithm 1 (`farSignStepX`, `farSignStepY`) Instantiation -/

private theorem asyncSlowDrift_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {d N m : ℕ} (A : WorkerDictionary d N m)
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (hy_n : ∀ w, StronglyMeasurable[ℱ n] (fun ω ↦ y n ω w)) :
    StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω)) := by
  have hind : ∀ l₀ i₀, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ if l n ω = l₀ ∧ i n ω = i₀ then (1 : ℝ) else 0) := fun l₀ i₀ ↦ by
    have hs : MeasurableSet[ℱ (n + 1)] {ω | l n ω = l₀ ∧ i n ω = i₀} :=
      ((hl_meas n) (measurableSet_singleton l₀)).inter
        ((hi_meas n) (measurableSet_singleton i₀))
    exact (Measurable.ite hs measurable_const measurable_const).stronglyMeasurable
  have hsum : (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω)) =
      ∑ l₀ : Fin N, ∑ i₀ : Fin m, fun ω ↦
        (if l n ω = l₀ ∧ i n ω = i₀ then (1 : ℝ) else 0) •
          asyncSlowDrift A (y n ω) l₀ i₀ := by
    ext ω r; simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (l n ω)]
    · rw [Finset.sum_eq_single (i n ω)]
      · simp
      · intro i₀ _ hi₀; simp [hi₀.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · intro l₀ _ hl₀; exact Finset.sum_eq_zero fun i₀ _ ↦ by simp [hl₀.symm]
    · intro hl; exact False.elim (hl (Finset.mem_univ _))
  rw [hsum]
  refine Finset.stronglyMeasurable_sum Finset.univ fun l₀ _ ↦
    Finset.stronglyMeasurable_sum Finset.univ fun i₀ _ ↦ ?_
  have hcoord : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ -y n ω l₀ i₀) := by
    have hy1 := ((hy_n l₀).mono (ℱ.mono (Nat.le_succ n)))
    exact ((EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin m) →L[ℝ]
      ℝ).continuous.comp_stronglyMeasurable hy1).neg
  have hsgn : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ ODE.scalarSgn (-y n ω l₀ i₀)) := by
    have hm_sgn : Measurable ODE.scalarSgn := by
      rw [show ODE.scalarSgn = fun t : ℝ ↦ if 0 < t then 1 else if t < 0 then -1 else 0
        from funext ODE.scalarSgn_def]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const)
    exact (hm_sgn.comp hcoord.measurable).stronglyMeasurable
  have hdrift : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ asyncSlowDrift A (y n ω) l₀ i₀) := by
    simp_rw [asyncSlowDrift_def]
    exact (hsgn.const_mul ((m : ℝ) * (N : ℝ))).smul stronglyMeasurable_const
  exact (hind l₀ i₀).smul hdrift

private theorem asyncFastDrift_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {N m : ℕ} (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (Y_resp y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (hY_n : ∀ w, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_resp n ω w))
    (hy_n : ∀ w, StronglyMeasurable[ℱ n] (fun ω ↦ y n ω w)) (w : Fin N) :
    StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) := by
  have hind : ∀ l₀ i₀, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ if l n ω = l₀ ∧ i n ω = i₀ then (1 : ℝ) else 0) := fun l₀ i₀ ↦ by
    have hs : MeasurableSet[ℱ (n + 1)] {ω | l n ω = l₀ ∧ i n ω = i₀} :=
      ((hl_meas n) (measurableSet_singleton l₀)).inter
        ((hi_meas n) (measurableSet_singleton i₀))
    exact (Measurable.ite hs measurable_const measurable_const).stronglyMeasurable
  have hsum : (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) =
      ∑ l₀ : Fin N, ∑ i₀ : Fin m, fun ω ↦
        (if l n ω = l₀ ∧ i n ω = i₀ then (1 : ℝ) else 0) •
          asyncFastDrift (Y_resp n ω) (y n ω) l₀ i₀ w := by
    ext ω r; simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (l n ω)]
    · rw [Finset.sum_eq_single (i n ω)]
      · simp
      · intro i₀ _ hi₀; simp [hi₀.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · intro l₀ _ hl₀; exact Finset.sum_eq_zero fun i₀ _ ↦ by simp [hl₀.symm]
    · intro hl; exact False.elim (hl (Finset.mem_univ _))
  rw [hsum]
  refine Finset.stronglyMeasurable_sum Finset.univ fun l₀ _ ↦
    Finset.stronglyMeasurable_sum Finset.univ fun i₀ _ ↦ ?_
  have hdiff : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_resp n ω w - y n ω w) :=
    (hY_n w).sub ((hy_n w).mono (ℱ.mono (Nat.le_succ n)))
  have hdrift : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) l₀ i₀ w) := by
    have heq : (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) l₀ i₀ w) =
        if w = l₀ then fun ω ↦ (((m : ℝ) * (N : ℝ)) * ((Y_resp n ω w - y n ω w) i₀)) •
          EuclideanSpace.single i₀ (1 : ℝ)
        else 0 := by
      ext ω j; by_cases hwl : w = l₀ <;> by_cases hji : j = i₀ <;>
        simp [asyncFastDrift_apply, hwl, hji]
    rw [heq]
    rcases eq_or_ne w l₀ with rfl | hwl
    · simp only [↓reduceIte]
      have hcoord : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ (Y_resp n ω w - y n ω w) i₀) :=
        (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin m) →L[ℝ]
          ℝ).continuous.comp_stronglyMeasurable hdiff
      exact (hcoord.const_mul ((m : ℝ) * (N : ℝ))).smul stronglyMeasurable_const
    · simp only [hwl, ↓reduceIte]; exact stronglyMeasurable_zero
  exact (hind l₀ i₀).smul hdrift

private theorem asyncFastDrift_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {N m : ℕ} (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (Y_resp y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (n : ℕ) (w : Fin N)
    (hh_meas : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w))
    (hY_L2 : MemLp (fun ω ↦ Y_resp n ω w) 2 μ) (hy_L2 : MemLp (fun ω ↦ y n ω w) 2 μ) :
    MemLp (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) 2 μ := by
  refine MemLp.mono' ((hY_L2.sub hy_L2).norm.const_mul ((m : ℝ) * (N : ℝ)))
    (hh_meas.mono (ℱ.le (n + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.sub_apply]
  have hsq : ∑ j : Fin m, ‖asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w j‖ ^ 2 ≤
      ((m : ℝ) * (N : ℝ) * ‖Y_resp n ω w - y n ω w‖) ^ 2 := by
    by_cases hwl : w = l n ω
    · rw [Finset.sum_eq_single (i n ω)]
      · simp only [asyncFastDrift_apply, hwl, true_and, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        simp_rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [EuclideanSpace.norm_sq_eq]
        have hle := Finset.single_le_sum
          (f := fun j ↦ ‖(Y_resp n ω (l n ω) - y n ω (l n ω)) j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (i n ω))
        simpa [Real.norm_eq_abs] using hle
      · intro j _ hj; simp [hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · simp only [asyncFastDrift_apply, hwl, false_and, ↓reduceIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  have hle_rt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), ← EuclideanSpace.norm_eq]
    at hle_rt

private theorem adapted_and_memLp_of_farSign_rec {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    (A : WorkerDictionary d N m) (A_adv : Finset (Fin N)) {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar) (hm : 0 < m) (hN : 0 < N)
    (α_alg β_alg : ℕ → ℝ) (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (Y_resp : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hY_step : ∀ n, (∀ k ≤ n, StronglyMeasurable[ℱ k] (x k)) →
      (∀ k ≤ n, MemLp (x k) 2 μ) →
      (∀ w, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_resp n ω w)) ∧
        (∀ w ∈ A_advᶜ, MemLp (fun ω ↦ Y_resp n ω w) 2 μ))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω) (Y_resp n ω) w) :
    StronglyAdapted ℱ x ∧ (∀ w, StronglyAdapted ℱ (fun n ω ↦ y n ω w)) ∧
      (∀ n, MemLp (x n) 2 μ) ∧ (∀ n, ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y n ω w) 2 μ) ∧
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω))) ∧
      (∀ n, ∀ w ∈ A_advᶜ, StronglyMeasurable[ℱ (n + 1)]
        (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w)) ∧
      (∀ n, MemLp (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω)) 2 μ) ∧
      (∀ n, ∀ w ∈ A_advᶜ, MemLp
        (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) 2 μ) := by
  have hmain : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧
      (∀ w, StronglyMeasurable[ℱ n] (fun ω ↦ y n ω w)) ∧
      MemLp (x n) 2 μ ∧ (∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y n ω w) 2 μ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | k
      · exact ⟨hx₀_meas, hy₀_meas, hx₀_L2, hy₀_L2⟩
      · have ih_k := ih k (Nat.lt_succ_self k)
        obtain ⟨hY_k_meas, hY_k_L2⟩ := hY_step k
          (fun j hj ↦ (ih j (Nat.lt_succ_of_le hj)).1)
          (fun j hj ↦ (ih j (Nat.lt_succ_of_le hj)).2.2.1)
        have hg_k_meas := asyncSlowDrift_meas A l i hl_meas hi_meas y k ih_k.2.1
        have hh_k_meas : ∀ w, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ asyncFastDrift (Y_resp k ω) (y k ω) (l k ω) (i k ω) w) :=
          asyncFastDrift_meas l i hl_meas hi_meas Y_resp y k hY_k_meas ih_k.2.1
        have hg_k_L2 : MemLp (fun ω ↦ asyncSlowDrift A (y k ω) (l k ω) (i k ω)) 2 μ :=
          MemLp.of_bound (hg_k_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable
            ((m : ℝ) * (N : ℝ) * A_bar) (ae_of_all _ fun ω ↦ norm_asyncSlowDrift_le hA _ _ _)
        have hh_k_L2 : ∀ w ∈ A_advᶜ, MemLp
            (fun ω ↦ asyncFastDrift (Y_resp k ω) (y k ω) (l k ω) (i k ω) w) 2 μ :=
          fun w hw ↦ asyncFastDrift_memLp l i Y_resp y k w (hh_k_meas w)
            (hY_k_L2 w hw) (ih_k.2.2.2 w hw)
        have hx_eq : x (k + 1) = x k + (α_alg k / ((m : ℝ) * (N : ℝ))) •
            fun ω ↦ asyncSlowDrift A (y k ω) (l k ω) (i k ω) :=
          funext fun ω ↦ by rw [hstepX k ω, farSignStepX_singleton hm hN]; rfl
        have hy_eq : ∀ w, (fun ω ↦ y (k + 1) ω w) = (fun ω ↦ y k ω w) +
            (β_alg k / ((m : ℝ) * (N : ℝ))) •
              fun ω ↦ asyncFastDrift (Y_resp k ω) (y k ω) (l k ω) (i k ω) w :=
          fun w ↦ funext fun ω ↦ by rw [hstepY k ω w, farSignStepY_singleton hm hN]; rfl
        refine ⟨?_, fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩
        · rw [hx_eq]; exact (ih_k.1.mono (ℱ.mono (Nat.le_succ k))).add (hg_k_meas.const_smul _)
        · rw [hy_eq w]
          exact ((ih_k.2.1 w).mono (ℱ.mono (Nat.le_succ k))).add ((hh_k_meas w).const_smul _)
        · rw [hx_eq]; exact ih_k.2.2.1.add (hg_k_L2.const_smul _)
        · rw [hy_eq w]; exact (ih_k.2.2.2 w hw).add ((hh_k_L2 w hw).const_smul _)
  have hY_all : ∀ n, (∀ w, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_resp n ω w)) ∧
      (∀ w ∈ A_advᶜ, MemLp (fun ω ↦ Y_resp n ω w) 2 μ) := fun n ↦
    hY_step n (fun k _ ↦ (hmain k).1) (fun k _ ↦ (hmain k).2.2.1)
  have hg_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω)) :=
    fun n ↦ asyncSlowDrift_meas A l i hl_meas hi_meas y n (hmain n).2.1
  have hh_meas : ∀ n, ∀ w ∈ A_advᶜ, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) :=
    fun n w _ ↦ asyncFastDrift_meas l i hl_meas hi_meas Y_resp y n (hY_all n).1 (hmain n).2.1 w
  refine ⟨fun n ↦ (hmain n).1, fun w n ↦ (hmain n).2.1 w, fun n ↦ (hmain n).2.2.1,
    fun n w hw ↦ (hmain n).2.2.2 w hw, hg_meas, hh_meas, ?_, ?_⟩
  · exact fun n ↦ MemLp.of_bound ((hg_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      ((m : ℝ) * (N : ℝ) * A_bar) (ae_of_all _ fun ω ↦ norm_asyncSlowDrift_le hA _ _ _)
  · exact fun n w hw ↦ asyncFastDrift_memLp l i Y_resp y n w (hh_meas n w hw)
      ((hY_all n).2 w hw) ((hmain n).2.2.2 w hw)

private theorem mk_driftProcess_of_farSign {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (A_adv : Finset (Fin N)) (hFG : ∀ n, ℱ n ≤ 𝒢 n)
    (α_alg β_alg lam : ℕ → ℝ)
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ)
    (Y_resp B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K1 K2 K3 K4 K4_lam : ℝ}
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK4_lam : 0 ≤ K4_lam)
    (hx_adp : StronglyAdapted ℱ x)
    (hy_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ y n ω w))
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hg_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω)))
    (hh_meas : ∀ n, ∀ w ∈ A_advᶜ, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w))
    (hg_L2 : ∀ n, MemLp (fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω)) 2 μ)
    (hh_L2 : ∀ n, ∀ w ∈ A_advᶜ, MemLp
      (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) 2 μ)
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω) (Y_resp n ω) w)
    (hB_adp : ∀ w ∈ A_advᶜ, StronglyAdapted ℱ (fun n ω ↦ B_bias n ω w))
    (hB_norm : ∀ n, ∀ w ∈ A_advᶜ, ∀ ω, ‖B_bias n ω w‖ ≤ K1 * lam n)
    (hcond_h : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w | ℱ n] =ᵐ[μ]
        fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w + B_bias n ω w)
    (hcond_h_sq : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ ‖asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ K2 * ‖dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w‖ ^ 2 +
          K3 / lam n ^ 2 + K4 + K4_lam * lam n ^ 2) :
    IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun n ↦ α_alg n / ((m : ℝ) * (N : ℝ)))
      (fun n ↦ β_alg n / ((m : ℝ) * (N : ℝ)))
      lam x y τ_w
      (fun n ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω))
      (fun n ω w ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w)
      B_bias K1 K2 K3 K4 K4_lam ((m : ℝ) * (N : ℝ) * A_bar) := by
  have hunif_F : HasUniformArrival μ ℱ l i := by
    refine hunif.of_filtration_le hFG fun n w j ↦ ?_
    have hs : MeasurableSet[ℱ (n + 1)] {ω | l n ω = w ∧ i n ω = j} :=
      ((hl_meas n) (measurableSet_singleton w)).inter
        ((hi_meas n) (measurableSet_singleton j))
    exact (Measurable.ite hs measurable_const measurable_const).stronglyMeasurable
  exact
    { adapted_x := hx_adp
      adapted_y := hy_adp
      adapted_τ := hτ_adp
      τ_le := hτ_le
      stronglyMeasurable_g_tilde := hg_meas
      stronglyMeasurable_h_tilde := hh_meas
      memLp_g_tilde := hg_L2
      memLp_h_tilde := hh_L2
      step_y := fun n ω w ↦ by rw [hstepY n ω w, farSignStepY_singleton hunif.m_pos hunif.N_pos]
      step_x := fun n ω ↦ by rw [hstepX n ω, farSignStepX_singleton hunif.m_pos hunif.N_pos]
      adapted_B_bias := hB_adp
      K1_nonneg := hK1
      K2_nonneg := hK2
      K3_nonneg := hK3
      K4_nonneg := hK4
      K4_lam_nonneg := hK4_lam
      K5_pos := by have := hunif.m_pos; have := hunif.N_pos; have := hA.pos; positivity
      condExp_h_tilde := hcond_h
      norm_B_bias_le := hB_norm
      condExp_norm_sq_h_tilde_le := hcond_h_sq
      condExp_g_tilde := fun n ↦
        condExp_asyncSlowDrift_eq A A_adv gradf hunif_F x y n (fun w ↦ hy_adp w n)
      norm_g_tilde_le := fun n ω ↦ norm_asyncSlowDrift_omega_le hA y l i n ω }

/-- Rescaling a two-timescale step-size schedule `(α_alg, β_alg)` by a positive constant
`c > 0` (`α_n = α_alg n / c`, `β_n = β_alg n / c`) preserves `IsStepSizeSchedule`. -/
theorem isStepSizeSchedule_div_const {α β : ℕ → ℝ} (h : IsStepSizeSchedule α β)
    {c : ℝ} (hc : 0 < c) :
    IsStepSizeSchedule (fun n ↦ α n / c) (fun n ↦ β n / c) := by
  have hα : (fun n ↦ α n / c) = fun n ↦ c⁻¹ * α n := funext fun n ↦ div_eq_inv_mul _ _
  have hβ : (fun n ↦ β n / c) = fun n ↦ c⁻¹ * β n := funext fun n ↦ div_eq_inv_mul _ _
  rw [hα, hβ]
  exact h.const_mul (inv_pos.mpr hc) (inv_pos.mpr hc)

/-- Rescaling `(α_alg, β_alg)` by a positive constant `c > 0` preserves
`IsZerothOrderStepSizeSchedule`. -/
theorem isZerothOrderStepSizeSchedule_div_const {α β lam : ℕ → ℝ}
    (h : IsZerothOrderStepSizeSchedule α β lam) {c : ℝ} (hc : 0 < c) :
    IsZerothOrderStepSizeSchedule (fun n ↦ α n / c) (fun n ↦ β n / c) lam where
  toIsStepSizeSchedule := isStepSizeSchedule_div_const h.toIsStepSizeSchedule hc
  lam_pos := h.lam_pos
  summable_β_sq_div_lam_sq := by
    have hrew : (fun n ↦ (β n / c) ^ 2 / lam n ^ 2) =
        fun n ↦ c⁻¹ ^ 2 * (β n ^ 2 / lam n ^ 2) := by
      ext n; ring
    rw [hrew]; exact h.summable_β_sq_div_lam_sq.mul_left _
  summable_β_mul_lam := by
    have hrew : (fun n ↦ (β n / c) * lam n) = fun n ↦ c⁻¹ * (β n * lam n) := by
      ext n; ring
    rw [hrew]; exact h.summable_β_mul_lam.mul_left _

/-- Combined worker directional-derivative response vector in the first-order setting: honest
workers $u \in \mathcal{A}^c$ return `firstOrderResponse A (gradEst u) u`, while adversarial
workers $u \in \mathcal{A}$ return arbitrary `Y_adv u`. -/
noncomputable def farSignFirstOrderResp {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradEst : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : Fin N → EuclideanSpace ℝ (Fin m)) (u : Fin N) : EuclideanSpace ℝ (Fin m) :=
  by classical exact if u ∈ A_advᶜ then firstOrderResponse A (gradEst u) u else Y_adv u

theorem farSignFirstOrderResp_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradEst : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : Fin N → EuclideanSpace ℝ (Fin m)) (u : Fin N) :
    farSignFirstOrderResp A A_adv gradEst Y_adv u =
      by classical exact if u ∈ A_advᶜ then firstOrderResponse A (gradEst u) u else Y_adv u := by
  unfold farSignFirstOrderResp; rfl

@[simp, grind =]
theorem farSignFirstOrderResp_of_mem_compl {d N m : ℕ} (A : WorkerDictionary d N m)
    {A_adv : Finset (Fin N)} (gradEst : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : Fin N → EuclideanSpace ℝ (Fin m)) {u : Fin N} (hu : u ∈ A_advᶜ) :
    farSignFirstOrderResp A A_adv gradEst Y_adv u = firstOrderResponse A (gradEst u) u := by
  classical simp [farSignFirstOrderResp, hu]

@[simp, grind =]
theorem farSignFirstOrderResp_of_mem {d N m : ℕ} (A : WorkerDictionary d N m)
    {A_adv : Finset (Fin N)} (gradEst : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : Fin N → EuclideanSpace ℝ (Fin m)) {u : Fin N} (hu : u ∈ A_adv) :
    farSignFirstOrderResp A A_adv gradEst Y_adv u = Y_adv u := by
  classical simp [farSignFirstOrderResp, hu]

/-- Combined worker directional-derivative response vector in the zeroth-order setting: honest
workers $u \in \mathcal{A}^c$ return `zerothOrderResponse f A (x_del u) lam_n (ζ₁ u) (ζ₂ u) u`,
while adversarial workers $u \in \mathcal{A}$ return arbitrary `Y_adv u`. -/
noncomputable def farSignZerothOrderResp {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (x_del : Fin N → EuclideanSpace ℝ (Fin d)) (lam_n : ℝ)
    (ζ₁ ζ₂ : Fin N → Fin m → ℝ) (Y_adv : Fin N → EuclideanSpace ℝ (Fin m))
    (u : Fin N) : EuclideanSpace ℝ (Fin m) :=
  by classical exact
    if u ∈ A_advᶜ then zerothOrderResponse f A (x_del u) lam_n (ζ₁ u) (ζ₂ u) u else Y_adv u

theorem farSignZerothOrderResp_def {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (x_del : Fin N → EuclideanSpace ℝ (Fin d)) (lam_n : ℝ)
    (ζ₁ ζ₂ : Fin N → Fin m → ℝ) (Y_adv : Fin N → EuclideanSpace ℝ (Fin m)) (u : Fin N) :
    farSignZerothOrderResp f A A_adv x_del lam_n ζ₁ ζ₂ Y_adv u =
      by classical exact if u ∈ A_advᶜ then
        zerothOrderResponse f A (x_del u) lam_n (ζ₁ u) (ζ₂ u) u else Y_adv u := by
  unfold farSignZerothOrderResp; rfl

@[simp, grind =]
theorem farSignZerothOrderResp_of_mem_compl {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    {A_adv : Finset (Fin N)} (x_del : Fin N → EuclideanSpace ℝ (Fin d)) (lam_n : ℝ)
    (ζ₁ ζ₂ : Fin N → Fin m → ℝ) (Y_adv : Fin N → EuclideanSpace ℝ (Fin m))
    {u : Fin N} (hu : u ∈ A_advᶜ) :
    farSignZerothOrderResp f A A_adv x_del lam_n ζ₁ ζ₂ Y_adv u =
      zerothOrderResponse f A (x_del u) lam_n (ζ₁ u) (ζ₂ u) u := by
  classical simp [farSignZerothOrderResp, hu]

@[simp, grind =]
theorem farSignZerothOrderResp_of_mem {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    {A_adv : Finset (Fin N)} (x_del : Fin N → EuclideanSpace ℝ (Fin d)) (lam_n : ℝ)
    (ζ₁ ζ₂ : Fin N → Fin m → ℝ) (Y_adv : Fin N → EuclideanSpace ℝ (Fin m))
    {u : Fin N} (hu : u ∈ A_adv) :
    farSignZerothOrderResp f A A_adv x_del lam_n ζ₁ ζ₂ Y_adv u = Y_adv u := by
  classical simp [farSignZerothOrderResp, hu]

/-- **First-order Algorithm 1 instantiation** (Lemmas B.1 and B.3): an Algorithm 1 execution with
single uniform worker-direction arrivals `(l_n, i_n)` and honest first-order gradient estimates
`gradEst n w` satisfying Assumption 2 yields `IsTwoTimescaleDriftProcess` with
`α_n = α_alg n / (m * N)`, `β_n = β_alg n / (m * N)`, `K1 = 0`, `K2 = 2 * m * N`, `K3 = 0`,
`K4 = 2 * m * N * A_bar^2 * σ^2`, `K4_lam = 0`, and `K5 = m * N * A_bar`. -/
theorem IsTwoTimescaleDriftProcess.ofFirstOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (A_adv : Finset (Fin N)) (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (α_alg β_alg lam : ℕ → ℝ)
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ)
    (gradEst : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hgradEst_meas : ∀ n, ∀ w ∈ A_advᶜ, StronglyMeasurable[𝒢 n] (fun ω ↦ gradEst n ω w))
    (hgradEst_L2 : ∀ n, ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ gradEst n ω w) 2 μ)
    (hgradEst_mean : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ gradEst n ω w | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x (n - τ_w n ω w) ω))
    (hgradEst_var : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ ‖gradEst n ω w - gradf (x (n - τ_w n ω w) ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignFirstOrderResp A A_adv (gradEst n ω) (Y_adv n ω)) w) :
    IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun n ↦ α_alg n / ((m : ℝ) * (N : ℝ)))
      (fun n ↦ β_alg n / ((m : ℝ) * (N : ℝ)))
      lam x y τ_w
      (fun n ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω))
      (fun n ω w ↦ asyncFastDrift (farSignFirstOrderResp A A_adv (gradEst n ω) (Y_adv n ω))
        (y n ω) (l n ω) (i n ω) w)
      (fun _ _ _ ↦ 0)
      0 (2 * (m : ℝ) * (N : ℝ)) 0 (2 * (m : ℝ) * (N : ℝ) * A_bar ^ 2 * σ ^ 2) 0
      ((m : ℝ) * (N : ℝ) * A_bar) := by
  classical
  let Y_resp : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m) :=
    fun n ω ↦ farSignFirstOrderResp A A_adv (gradEst n ω) (Y_adv n ω)
  have hY_step : ∀ n, (∀ k ≤ n, StronglyMeasurable[ℱ k] (x k)) →
      (∀ k ≤ n, MemLp (x k) 2 μ) →
      (∀ w, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_resp n ω w)) ∧
        (∀ w ∈ A_advᶜ, MemLp (fun ω ↦ Y_resp n ω w) 2 μ) := by
    intro n _ _
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hw : w ∈ A_advᶜ
      · have heq : (fun ω ↦ Y_resp n ω w) = fun ω ↦ dictTransposeCLM A w (gradEst n ω w) :=
          funext fun ω ↦ by
            simp only [Y_resp, farSignFirstOrderResp_of_mem_compl _ _ _ hw, firstOrderResponse_def,
              dictTransposeCLM_apply]
        rw [heq]
        exact (dictTransposeCLM A w).continuous.comp_stronglyMeasurable
          ((hgradEst_meas n w hw).mono (hGF n))
      · have hwA : w ∈ A_adv := by simpa using hw
        have heq : (fun ω ↦ Y_resp n ω w) = fun ω ↦ Y_adv n ω w :=
          funext fun ω ↦ by simp only [Y_resp, farSignFirstOrderResp_of_mem _ _ _ hwA]
        rw [heq]; exact hYadv_meas n w hwA
    · have heq : (fun ω ↦ Y_resp n ω w) = fun ω ↦ dictTransposeCLM A w (gradEst n ω w) :=
        funext fun ω ↦ by
          simp only [Y_resp, farSignFirstOrderResp_of_mem_compl _ _ _ hw, firstOrderResponse_def,
            dictTransposeCLM_apply]
      rw [heq]; exact (dictTransposeCLM A w).comp_memLp' (hgradEst_L2 n w hw)
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2, hg_meas, hh_meas, hg_L2, hh_L2⟩ :=
    adapted_and_memLp_of_farSign_rec A A_adv hA hunif.m_pos hunif.N_pos α_alg β_alg l i
      hl_meas hi_meas x y Y_resp hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hY_step hstepX hstepY
  have horacle : ∀ n, ∀ w ∈ A_advᶜ,
      IsFirstOrderOracleNoise μ ℱ 𝒢 n gradf (fun ω ↦ x (n - τ_w n ω w) ω)
        (fun ω ↦ gradEst n ω w) σ := fun n w hw ↦
    { le_G := hFG n
      σ_pos := hσ
      stronglyMeasurable_gradf := hf.continuous_gradf.comp_stronglyMeasurable
        (stronglyMeasurable_x_delayed_prefix x τ_w w (fun k _ ↦ hx_adp k) (hτ_adp w n))
      memLp_gradf := memLp_gradf_comp hf
        (memLp_x_delayed_prefix x τ_w w (hτ_adp w n) (fun k _ ↦ hx_L2 k))
      stronglyMeasurable_gradEst := hgradEst_meas n w hw
      memLp_gradEst := hgradEst_L2 n w hw
      condExp_gradEst := hgradEst_mean n w hw
      condExp_norm_sq_err_le := hgradEst_var n w hw }
  refine mk_driftProcess_of_farSign hA A_adv hFG α_alg β_alg lam l i hunif hl_meas hi_meas
    x y τ_w Y_resp (fun _ _ _ ↦ 0) le_rfl (by positivity) le_rfl (by positivity) le_rfl
    hx_adp hy_adp hτ_adp hτ_le hg_meas hh_meas hg_L2 hh_L2 hstepX hstepY
    (fun _ _ _ ↦ stronglyMeasurable_zero) (fun _ _ _ _ ↦ by simp)
    (fun n w hw ↦ ?_) (fun n w hw ↦ ?_)
  · have hiff : (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) =
        fun ω ↦ asyncFastDrift (fun u ↦ firstOrderResponse A (gradEst n ω w) u)
          (y n ω) (l n ω) (i n ω) w :=
      funext fun ω ↦ by
        ext j; simp only [asyncFastDrift_apply, Y_resp, farSignFirstOrderResp_of_mem_compl _ _ _ hw]
    rw [hiff]
    simpa only [add_zero] using condExp_asyncFastDrift_firstOrder A gradf (horacle n w hw) hunif
      (y n) w (hy_adp w n) ((hy_L2 n w hw).integrable one_le_two)
  · have hiff : (fun ω ↦ ‖asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w‖ ^ 2) =
        fun ω ↦ ‖asyncFastDrift (fun u ↦ firstOrderResponse A (gradEst n ω w) u)
          (y n ω) (l n ω) (i n ω) w‖ ^ 2 :=
      funext fun ω ↦ by
        congr 2; ext j
        simp only [asyncFastDrift_apply, Y_resp, farSignFirstOrderResp_of_mem_compl _ _ _ hw]
    rw [hiff]
    simpa only [zero_div, zero_mul, add_zero] using
      condExp_norm_sq_asyncFastDrift_firstOrder hA gradf (horacle n w hw) hunif (y n) w
        (hy_adp w n) (hy_L2 n w hw)

private theorem zerothOrderOracle_step_helpers {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (A_adv : Finset (Fin N)) (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (τ_w : ℕ → Ω → Fin N → ℕ)
    (ζ₁ ζ₂ : ℕ → Ω → Fin N → Fin m → ℝ)
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hζ₁_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₁ n ω w j))
    (hζ₂_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₂ n ω w j))
    (hζ₁_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₁ n ω w j) 2 μ)
    (hζ₂_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₂ n ω w j) 2 μ)
    (hζ₁_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₁ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₂_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₂ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₁_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₁ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hζ₂_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₂ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (n : ℕ) (hx_pre : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k ≤ n, MemLp (x k) 2 μ) :
    (∀ w, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
        (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω) w)) ∧
      (∀ w ∈ A_advᶜ, MemLp
        (fun ω ↦ farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω) w) 2 μ) ∧
      (∀ w ∈ A_advᶜ, IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w)
        (fun ω ↦ x (n - τ_w n ω w) ω) (lam n)
        (fun ω ↦ ζ₁ n ω w) (fun ω ↦ ζ₂ n ω w) K) := by
  classical
  let Y_resp : Ω → Fin N → EuclideanSpace ℝ (Fin m) := fun ω ↦
    farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
      (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)
  have hxdel_F : ∀ w, StronglyMeasurable[ℱ n] (fun ω ↦ x (n - τ_w n ω w) ω) :=
    fun w ↦ stronglyMeasurable_x_delayed_prefix x τ_w w hx_pre (hτ_adp w n)
  have hxdel_L2 : ∀ w, MemLp (fun ω ↦ x (n - τ_w n ω w) ω) 2 μ :=
    fun w ↦ memLp_x_delayed_prefix x τ_w w (hτ_adp w n) hx_L2
  have hdir_meas : ∀ w, StronglyMeasurable[ℱ n]
      (fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω))) := fun w ↦ by
    have heq : (fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω))) =
        fun ω ↦ dictTransposeCLM A w (gradf (x (n - τ_w n ω w) ω)) := rfl
    rw [heq]
    exact (dictTransposeCLM A w).continuous.comp_stronglyMeasurable
      (hf.continuous_gradf.comp_stronglyMeasurable (hxdel_F w))
  have hdir_L2 : ∀ w, MemLp (fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω))) 2 μ :=
    fun w ↦ (dictTransposeCLM A w).comp_memLp' (memLp_gradf_comp hf (hxdel_L2 w))
  have hbias_meas : ∀ w, StronglyMeasurable[ℱ n]
      (fun ω ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w) := fun w ↦
    (continuous_zerothOrderBiasVec hf.continuous_f hf.continuous_gradf A (lam n)
      w).comp_stronglyMeasurable (hxdel_F w)
  have hbias_L2 : ∀ w, MemLp
      (fun ω ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w) 2 μ := fun w ↦
    memLp_centralDiffBias_comp hf hA ((hxdel_F w).mono (ℱ.le n)) (hlam n) w
  have horacle : ∀ w ∈ A_advᶜ, IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w)
      (fun ω ↦ x (n - τ_w n ω w) ω) (lam n)
      (fun ω ↦ ζ₁ n ω w) (fun ω ↦ ζ₂ n ω w) K := fun w hw ↦
    { le_G := hFG n
      lam_pos := hlam n
      K_pos := hK
      stronglyMeasurable_dirGrad := by simpa only [dictTranspose_def] using hdir_meas w
      memLp_dirGrad := by simpa only [dictTranspose_def] using hdir_L2 w
      stronglyMeasurable_bias := by simpa only [zerothOrderBiasVec_def] using hbias_meas w
      memLp_bias := by simpa only [zerothOrderBiasVec_def] using hbias_L2 w
      stronglyMeasurable_ζ₁ := hζ₁_meas n w hw
      stronglyMeasurable_ζ₂ := hζ₂_meas n w hw
      memLp_ζ₁ := hζ₁_L2 n w hw
      memLp_ζ₂ := hζ₂_L2 n w hw
      condExp_ζ₁ := hζ₁_mean n w hw
      condExp_ζ₂ := hζ₂_mean n w hw
      condExp_sq_ζ₁_le := hζ₁_var n w hw
      condExp_sq_ζ₂_le := hζ₂_var n w hw }
  have hnoise_sum : ∀ w, (fun ω ↦ (WithLp.toLp 2 (fun j ↦
      (ζ₁ n ω w j - ζ₂ n ω w j) / (2 * lam n)) : EuclideanSpace ℝ (Fin m))) =
      ∑ j : Fin m, fun ω ↦ ((2 * lam n)⁻¹ * (ζ₁ n ω w j - ζ₂ n ω w j)) •
        EuclideanSpace.single j (1 : ℝ) := fun w ↦ by
    ext ω r; simp [Finset.sum_apply, Pi.single_apply, div_eq_inv_mul]
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_, horacle⟩
  · by_cases hw : w ∈ A_advᶜ
    · have heq : (fun ω ↦ Y_resp ω w) =
          fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) +
            zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w +
            WithLp.toLp 2 (fun j ↦ (ζ₁ n ω w j - ζ₂ n ω w j) / (2 * lam n)) :=
        funext fun ω ↦ by
          simp only [Y_resp, farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hw]
          exact zerothOrderResponse_eq f gradf A (x (n - τ_w n ω w) ω) (lam n)
            (ζ₁ n ω w) (ζ₂ n ω w) w
      rw [heq]
      have hdet : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) +
            zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w) :=
        ((hdir_meas w).add (hbias_meas w)).mono (ℱ.mono (Nat.le_succ n))
      have hns : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ (WithLp.toLp 2
          (fun j ↦ (ζ₁ n ω w j - ζ₂ n ω w j) / (2 * lam n)) : EuclideanSpace ℝ (Fin m))) := by
        rw [hnoise_sum w]
        exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
          ((((hζ₁_meas n w hw j).sub (hζ₂_meas n w hw j)).mono (hGF n)).const_mul
            (2 * lam n)⁻¹).smul stronglyMeasurable_const
      exact hdet.add hns
    · have hwA : w ∈ A_adv := by simpa using hw
      have heq : (fun ω ↦ Y_resp ω w) = fun ω ↦ Y_adv n ω w :=
        funext fun ω ↦ by simp only [Y_resp, farSignZerothOrderResp_of_mem _ _ _ _ _ _ _ hwA]
      rw [heq]; exact hYadv_meas n w hwA
  · have heq : (fun ω ↦ Y_resp ω w) =
        fun ω ↦ dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) +
          zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w +
          WithLp.toLp 2 (fun j ↦ (ζ₁ n ω w j - ζ₂ n ω w j) / (2 * lam n)) :=
      funext fun ω ↦ by
        simp only [Y_resp, farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hw]
        exact zerothOrderResponse_eq f gradf A (x (n - τ_w n ω w) ω) (lam n)
          (ζ₁ n ω w) (ζ₂ n ω w) w
    rw [heq]
    have hns : MemLp (fun ω ↦ (WithLp.toLp 2
        (fun j ↦ (ζ₁ n ω w j - ζ₂ n ω w j) / (2 * lam n)) : EuclideanSpace ℝ (Fin m))) 2 μ := by
      have hsum2 : (fun ω ↦ (WithLp.toLp 2
          (fun j ↦ (ζ₁ n ω w j - ζ₂ n ω w j) / (2 * lam n)) : EuclideanSpace ℝ (Fin m))) =
          fun ω ↦ ∑ j : Fin m, ((2 * lam n)⁻¹ * (ζ₁ n ω w j - ζ₂ n ω w j)) •
            EuclideanSpace.single j (1 : ℝ) := by
        ext ω r; simpa [Finset.sum_apply] using congr_arg (fun v ↦ v ω r) (hnoise_sum w)
      rw [hsum2]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
          (((hζ₁_L2 n w hw j).sub (hζ₂_L2 n w hw j)).const_mul (2 * lam n)⁻¹)
    exact ((hdir_L2 w).add (hbias_L2 w)).add hns

/-- **Zeroth-order Algorithm 1 instantiation** (Lemmas B.2 and B.3): an Algorithm 1 execution
with single uniform worker-direction arrivals `(l_n, i_n)` and honest two-point finite-difference
evaluations `zerothOrderResponse f A (x_{n - τ}) (lam n) (ζ₁ n ω w) (ζ₂ n ω w)` yields
`IsTwoTimescaleDriftProcess` with `α_n = α_alg n / (m * N)`, `β_n = β_alg n / (m * N)`,
`K1 = √m * L * A_bar^2`, `K2 = 4 * m * N`, `K3 = 2 * K * m^2 * N`, `K4 = 0`,
`K4_lam = 4 * m^2 * N * L^2 * A_bar^4`, and `K5 = m * N * A_bar`. -/
theorem IsTwoTimescaleDriftProcess.ofZerothOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (A_adv : Finset (Fin N)) (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (α_alg β_alg lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ)
    (ζ₁ ζ₂ : ℕ → Ω → Fin N → Fin m → ℝ)
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hζ₁_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₁ n ω w j))
    (hζ₂_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₂ n ω w j))
    (hζ₁_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₁ n ω w j) 2 μ)
    (hζ₂_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₂ n ω w j) 2 μ)
    (hζ₁_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₁ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₂_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₂ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₁_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₁ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hζ₂_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₂ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)) w) :
    IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun n ↦ α_alg n / ((m : ℝ) * (N : ℝ)))
      (fun n ↦ β_alg n / ((m : ℝ) * (N : ℝ)))
      lam x y τ_w
      (fun n ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω))
      (fun n ω w ↦ asyncFastDrift
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω))
        (y n ω) (l n ω) (i n ω) w)
      (fun n ω w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w)
      (Real.sqrt m * L * A_bar ^ 2)
      (4 * (m : ℝ) * (N : ℝ))
      (2 * K * (m : ℝ) ^ 2 * (N : ℝ))
      0
      (4 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4)
      ((m : ℝ) * (N : ℝ) * A_bar) := by
  classical
  let Y_resp : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m) := fun n ω ↦
    farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
      (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)
  have hstep_pack := fun n hx_pre hx_L2 ↦
    zerothOrderOracle_step_helpers hf hA A_adv hFG hGF lam hlam x τ_w ζ₁ ζ₂ Y_adv hK
      hτ_adp hζ₁_meas hζ₂_meas hζ₁_L2 hζ₂_L2 hζ₁_mean hζ₂_mean hζ₁_var hζ₂_var hYadv_meas n
      hx_pre hx_L2
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2, hg_meas, hh_meas, hg_L2, hh_L2⟩ :=
    adapted_and_memLp_of_farSign_rec A A_adv hA hunif.m_pos hunif.N_pos α_alg β_alg l i
      hl_meas hi_meas x y Y_resp hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
      (fun n hx_pre hx_L2 ↦ ⟨(hstep_pack n hx_pre hx_L2).1, (hstep_pack n hx_pre hx_L2).2.1⟩)
      hstepX hstepY
  have horacle : ∀ n, ∀ w ∈ A_advᶜ, IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w)
      (fun ω ↦ x (n - τ_w n ω w) ω) (lam n)
      (fun ω ↦ ζ₁ n ω w) (fun ω ↦ ζ₂ n ω w) K := fun n ↦
    (hstep_pack n (fun k _ ↦ hx_adp k) (fun k _ ↦ hx_L2 k)).2.2
  refine mk_driftProcess_of_farSign hA A_adv hFG α_alg β_alg lam l i hunif hl_meas hi_meas
    x y τ_w Y_resp (fun n ω w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w)
    (by have := hf.L_pos; positivity) (by positivity) (by positivity) le_rfl (by positivity)
    hx_adp hy_adp hτ_adp hτ_le hg_meas hh_meas hg_L2 hh_L2 hstepX hstepY
    (fun w _ n ↦ (continuous_zerothOrderBiasVec hf.continuous_f hf.continuous_gradf A (lam n)
      w).comp_stronglyMeasurable
      (stronglyMeasurable_x_delayed_prefix x τ_w w (fun k _ ↦ hx_adp k) (hτ_adp w n)))
    (fun n w _ ω ↦ by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        norm_zerothOrderBiasVec_le hf hA (x (n - τ_w n ω w) ω) (hlam n) w)
    (fun n w hw ↦ ?_) (fun n w hw ↦ ?_)
  · have hiff : (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) =
        fun ω ↦ asyncFastDrift (fun u ↦ zerothOrderResponse f A (x (n - τ_w n ω w) ω) (lam n)
          (ζ₁ n ω w) (ζ₂ n ω w) u) (y n ω) (l n ω) (i n ω) w :=
      funext fun ω ↦ by
        ext j
        simp only [asyncFastDrift_apply, Y_resp,
          farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hw]
    rw [hiff]
    exact condExp_asyncFastDrift_zerothOrder f gradf A w (horacle n w hw) hunif (y n)
      (hy_adp w n) ((hy_L2 n w hw).integrable one_le_two)
  · have hiff : (fun ω ↦ ‖asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w‖ ^ 2) =
        fun ω ↦ ‖asyncFastDrift (fun u ↦ zerothOrderResponse f A (x (n - τ_w n ω w) ω) (lam n)
          (ζ₁ n ω w) (ζ₂ n ω w) u) (y n ω) (l n ω) (i n ω) w‖ ^ 2 :=
      funext fun ω ↦ by
        congr 2; ext j
        simp only [asyncFastDrift_apply, Y_resp,
          farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hw]
    rw [hiff]
    filter_upwards [condExp_norm_sq_asyncFastDrift_zerothOrder hf hA w (horacle n w hw) hunif
      (y n) (hy_adp w n) (hy_L2 n w hw)] with ω hω
    linarith

/-- **Coupled zeroth-order Algorithm 1 instantiation** (Remark B.1 and Lemma B.3): when the two
function evaluations share the same additive noise $\zeta_{n+1}^{(1)} = \zeta_{n+1}^{(2)}$, we
obtain `IsTwoTimescaleDriftProcess` with `K3 = 0`, `K4 = 0`, `K2 = 2 * m * N`, and
`K4_lam = 2 * m^2 * N * L^2 * A_bar^4`. -/
theorem IsTwoTimescaleDriftProcess.ofZerothOrderCoupled {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (A_adv : Finset (Fin N)) (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (α_alg β_alg lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m)
    (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ)
    (ζ : ℕ → Ω → Fin N → Fin m → ℝ)
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hζ_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ n ω w j))
    (hζ_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ n ω w j) 2 μ)
    (hζ_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ n ω) (ζ n ω) (Y_adv n ω)) w) :
    IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun n ↦ α_alg n / ((m : ℝ) * (N : ℝ)))
      (fun n ↦ β_alg n / ((m : ℝ) * (N : ℝ)))
      lam x y τ_w
      (fun n ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω))
      (fun n ω w ↦ asyncFastDrift
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
          (ζ n ω) (ζ n ω) (Y_adv n ω))
        (y n ω) (l n ω) (i n ω) w)
      (fun n ω w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w)
      (Real.sqrt m * L * A_bar ^ 2)
      (2 * (m : ℝ) * (N : ℝ))
      0
      0
      (2 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4)
      ((m : ℝ) * (N : ℝ) * A_bar) := by
  classical
  let Y_resp : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m) := fun n ω ↦
    farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
      (ζ n ω) (ζ n ω) (Y_adv n ω)
  have hstep_pack := fun n hx_pre hx_L2 ↦
    zerothOrderOracle_step_helpers hf hA A_adv hFG hGF lam hlam x τ_w ζ ζ Y_adv hK
      hτ_adp hζ_meas hζ_meas hζ_L2 hζ_L2 hζ_mean hζ_mean hζ_var hζ_var hYadv_meas n
      hx_pre hx_L2
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2, hg_meas, hh_meas, hg_L2, hh_L2⟩ :=
    adapted_and_memLp_of_farSign_rec A A_adv hA hunif.m_pos hunif.N_pos α_alg β_alg l i
      hl_meas hi_meas x y Y_resp hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
      (fun n hx_pre hx_L2 ↦ ⟨(hstep_pack n hx_pre hx_L2).1, (hstep_pack n hx_pre hx_L2).2.1⟩)
      hstepX hstepY
  have horacle : ∀ n, ∀ w ∈ A_advᶜ, IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w)
      (fun ω ↦ x (n - τ_w n ω w) ω) (lam n)
      (fun ω ↦ ζ n ω w) (fun ω ↦ ζ n ω w) K := fun n ↦
    (hstep_pack n (fun k _ ↦ hx_adp k) (fun k _ ↦ hx_L2 k)).2.2
  refine mk_driftProcess_of_farSign hA A_adv hFG α_alg β_alg lam l i hunif hl_meas hi_meas
    x y τ_w Y_resp (fun n ω w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w)
    (by have := hf.L_pos; positivity) (by positivity) le_rfl le_rfl (by positivity)
    hx_adp hy_adp hτ_adp hτ_le hg_meas hh_meas hg_L2 hh_L2 hstepX hstepY
    (fun w _ n ↦ (continuous_zerothOrderBiasVec hf.continuous_f hf.continuous_gradf A (lam n)
      w).comp_stronglyMeasurable
      (stronglyMeasurable_x_delayed_prefix x τ_w w (fun k _ ↦ hx_adp k) (hτ_adp w n)))
    (fun n w _ ω ↦ by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        norm_zerothOrderBiasVec_le hf hA (x (n - τ_w n ω w) ω) (hlam n) w)
    (fun n w hw ↦ ?_) (fun n w hw ↦ ?_)
  · have hiff : (fun ω ↦ asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w) =
        fun ω ↦ asyncFastDrift (fun u ↦ zerothOrderResponse f A (x (n - τ_w n ω w) ω) (lam n)
          (ζ n ω w) (ζ n ω w) u) (y n ω) (l n ω) (i n ω) w :=
      funext fun ω ↦ by
        ext j
        simp only [asyncFastDrift_apply, Y_resp,
          farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hw]
    rw [hiff]
    exact condExp_asyncFastDrift_zerothOrder f gradf A w (horacle n w hw) hunif (y n)
      (hy_adp w n) ((hy_L2 n w hw).integrable one_le_two)
  · have hiff : (fun ω ↦ ‖asyncFastDrift (Y_resp n ω) (y n ω) (l n ω) (i n ω) w‖ ^ 2) =
        fun ω ↦ ‖asyncFastDrift (fun u ↦ zerothOrderResponse f A (x (n - τ_w n ω w) ω) (lam n)
          (ζ n ω w) (ζ n ω w) u) (y n ω) (l n ω) (i n ω) w‖ ^ 2 :=
      funext fun ω ↦ by
        congr 2; ext j
        simp only [asyncFastDrift_apply, Y_resp,
          farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hw]
    rw [hiff]
    filter_upwards [condExp_norm_sq_asyncFastDrift_zerothOrder_coupled hf hA w (horacle n w hw)
      hunif (y n) (hy_adp w n) (hy_L2 n w hw)] with ω hω
    simpa only [zero_div, add_zero] using hω

end Papers.arxiv_2605_09337
