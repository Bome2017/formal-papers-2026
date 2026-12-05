module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "Exact ensemble
   controllability for neural differential equations via neural interpolation",
   arXiv:2607.21112, https://arxiv.org/abs/2607.21112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21112.ControlArch
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef

/-!
# Exact Ensemble Controllability for Neural Differential Equations (`arXiv:2607.21112`)

Formalization of the main exact ensemble controllability theorems of Section 4 (Theorem
`\label{thm3}`, a priori bound `\label{aprioristeuerbar}`, the planar remark, the common-target
interior tracking remark, and the Conclusion's $d = 2 \to 3$ dimension-augmentation remark) of
Martin Gugat, *"Exact ensemble controllability for neural differential equations via neural
interpolation"* (`arXiv:2607.21112`).

We also formalize three compiling counterexamples documenting Section 4 statement discrepancies
(`not_time_independent_layer1_for_kernel_sum`, `not_width_2d_layer1_for_innerSum`, and
`exists_contDiff1_traj_weights_not_differentiable`) and a concrete $d = 3, N = 3$ intended-domain
non-vacuity witness with nonzero linear drift $L \neq 0$.

## Main declarations

- `Papers.arxiv_2607_21112.exact_ensemble_controllability_of_trajectories`: exact trajectory
  tracking and a priori bound in any dimension $d \ge 1$ for pairwise disjoint $C^2$ desired
  trajectories.
- `Papers.arxiv_2607_21112.exact_ensemble_controllability_dim_ge_three`: main exact ensemble
  controllability theorem for $d \ge 3$, $T > 0$,
  depth $2$, arbitrary linear drift $L$, and distinct initial/target states.
- `Papers.arxiv_2607_21112.exact_ensemble_controllability_depth_ge_two`: extension to arbitrary
  network depth $d_e \ge 2$ via `prependTanhLayers`, linking all layer parameters directly to the
  composed architecture and a priori bound.
- `Papers.arxiv_2607_21112.exact_ensemble_controllability_dim_two_of_disjoint`,
  `Papers.arxiv_2607_21112.exact_ensemble_controllability_dim_two_augmented`, and
  `Papers.arxiv_2607_21112.exact_ensemble_tracking_common_targets_interior`: the $d = 2$ planar
  remark, the $d = 2 \to 3$ augmentation remark, and the common-target interior-tracking remark.
- `Papers.arxiv_2607_21112.not_time_independent_layer1_for_kernel_sum`,
  `Papers.arxiv_2607_21112.not_width_2d_layer1_for_innerSum`, and
  `Papers.arxiv_2607_21112.exists_contDiff1_traj_weights_not_differentiable`: compiling
  counterexamples for Section 4 errata.
- `Papers.arxiv_2607_21112.witnessDriftOp`,
  `Papers.arxiv_2607_21112.witnessControlSeminorm`,
  `Papers.arxiv_2607_21112.witnessTargets`, and
  `Papers.arxiv_2607_21112.exists_exact_ensemble_control_witness_dim3`: concrete $d = 3, N = 3$
  non-vacuity witness with $L \neq 0$.

## Source correspondence

- `\label{thm3}`, `\label{aprioristeuerbar}`:
  `Papers.arxiv_2607_21112.exact_ensemble_controllability_of_trajectories`,
  `Papers.arxiv_2607_21112.exact_ensemble_controllability_dim_ge_three`,
  `Papers.arxiv_2607_21112.exact_ensemble_controllability_depth_ge_two`.
- Planar remark following `\label{thm3}` (`main__5_.tex`, lines 1840–1852):
  `Papers.arxiv_2607_21112.exact_ensemble_controllability_dim_two_of_disjoint`.
- Common-target remark preceding `\label{thm3}` (`main__5_.tex`, lines 1746–1751):
  `Papers.arxiv_2607_21112.exact_ensemble_tracking_common_targets_interior`.
- Dimension-augmentation remark (`main__5_.tex`, Section 6, lines 2311–2312):
  `Papers.arxiv_2607_21112.exact_ensemble_controllability_dim_two_augmented`.

## Formalization Notes

- In `\label{thm3}` (`main__5_.tex`, lines 1783–1788 and 1830–1834), realizing the kernel-sum
  vector field $F(t, y) = \sum_{j=1}^N G_0(y, y^{\mathrm{desi}, j}(t)) w^j(t)$ as a single
  depth-$2$ network uses $2 N d$ columns in $W^{(1)}$ ($2 d$ columns per bump $G_0$) and a
  time-dependent inner bias $b^{(1)}(t)$ encoding the moving centers $y^{\mathrm{desi}, j}(t)$,
  while $W^{(1)}, A^{(1)}, A^{(2)}, b^{(2)}$ are time-independent. Universally over all positive
  kernel parameters $(\gamma_1, h_1, \gamma_2, h_2)$, for $N = 1, d = 3, L = 0$ along
  $y^{\mathrm{desi}, 0}(t) = (t, 0, 0)$ on $[0, 1]$, no time-independent feature map
  $\Phi : \mathbb{R}^3 \to \mathbb{R}^2$ and outer matrix $W^{(2)}(t) \in \mathbb{R}^{3 \times 2}$
  can satisfy $W^{(2)}(t) \Phi(y) = F(t, y)$ (`not_time_independent_layer1_for_kernel_sum`).
  Moreover, for every $d \ge 1$ and $\gamma_1, h_1 > 0$, there exist $2 d + 1$ distinct centers
  whose $N$-channel layer-$1$ map $y \mapsto (\mathrm{innerSum}(\gamma_1, h_1, y, z^j))_j$ cannot
  be represented by a single $\tanh$ layer with $2 d$ columns in $W^{(1)}$
  (`not_width_2d_layer1_for_innerSum`).
- In the proof of `\label{thm3}` (`main__5_.tex`, lines 1861–1866 and 1916–1924), asserting that
  $w^k(t)$ is $C^1$ for arbitrary $C^1$ trajectories $y^{\mathrm{desi}, j}$ overlooks that the
  forcing $(y^{\mathrm{desi}, k})'(t) - L y^{\mathrm{desi}, k}(t)$ is only continuous unless
  $y^{\mathrm{desi}, j}$ is $C^2$ (`exists_contDiff1_traj_weights_not_differentiable`). Since
  Theorem `\label{thm3}` allows choosing the desired trajectories, our $C^\infty$ quadratic
  trajectories (`parabolaTraj`) yield $C^\infty$ (in particular $C^1$) controls $W^{(2)}(t)$ so
  the theorem conclusion holds intact.
- In the proof of `\label{thm3}` (`main__5_.tex`, line 1885), the summand prints $w^k(t)$ where
  $w^j(t)$ is intended.
-/

public section

namespace Papers.arxiv_2607_21112

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Part 1: Main exact ensemble controllability theorems and remarks -/

/-- Trajectory-tracking exact ensemble controllability in any dimension $d \ge 1$: given $N$
pairwise disjoint $C^2$ trajectories $y^{\mathrm{desi}, 1}, \ldots, y^{\mathrm{desi}, N}$ on
$[0, T]$ ($T \ge 0$), there exist time-independent $(W^{(1)}, A^{(1)}, A^{(2)}, b^{(2)})$, $C^1$
outer controls $W^{(2)}(t)$ of width $2 N$, $C^1$ inner bias $b^{(1)}(t)$, and positive parameters
$(\gamma_1, h_1, \gamma_2, h_2)$ realizing the kernel-sum vector field $F(t, y) = \sum_{j=1}^N
G_0(y, y^{\mathrm{desi}, j}(t)) w^j(t)$ such that every $y^{\mathrm{desi}, j}$ is the unique
solution of the neural ODE with initial condition $y^{\mathrm{desi}, j}(0)$ on $[0, T]$, and the
uniform parameter seminorm a priori bound holds on $[0, T]$. -/
theorem exact_ensemble_controllability_of_trajectories {N d : ℕ} (hd : 1 ≤ d)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (yDesi : Fin N → ℝ → Fin d → ℝ)
    (hC2 : ∀ j, ContDiff ℝ 2 (yDesi j))
    (hdisj : ∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → yDesi j t ≠ yDesi k t)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    ∃ (C_N γ₁ h₁ γ₂ h₂ : ℝ)
      (W₁ : Matrix (Fin N) (Fin (2 * N * d)) ℝ)
      (A₁ : Matrix (Fin (2 * N * d)) (Fin d) ℝ)
      (b₁ : ℝ → Fin (2 * N * d) → ℝ)
      (W₂ : ℝ → Matrix (Fin d) (Fin (2 * N)) ℝ)
      (A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ)
      (b₂ : Fin (2 * N) → ℝ),
      0 < C_N ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
      ContDiffOn ℝ 1 W₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ 1 b₁ (Set.Icc 0 T) ∧
      let F : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t y ↦
        (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂)).eval Real.tanh y
      (∀ t y, F t y = timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi t y) ∧
      (∀ j : Fin N, IsNeuralODESolution L F T (yDesi j)) ∧
      (∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
        IsNeuralODESolution L F T y → y 0 = yDesi j 0 → Set.EqOn y (yDesi j) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T,
        p ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ensembleC1Norm T yDesi)) := by
  have hy_cont : ∀ j, ContinuousOn (yDesi j) (Set.Icc 0 T) :=
    fun j ↦ (hC2 j).continuous.continuousOn
  have hdiff : ∀ j, Differentiable ℝ (yDesi j) :=
    fun j ↦ (hC2 j).differentiable (by norm_num)
  have hy'_C1 : ∀ j, ContDiff ℝ 1 (deriv (yDesi j)) :=
    fun j ↦ (hC2 j).deriv'
  obtain ⟨Δ, hΔ, hsep⟩ := exists_uniform_separation_of_pairwise_disjoint hy_cont hdisj
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C_N, hCN, γ₁, hγ₁, γ₂, hγ₂, hh₁_pos, hh₂_pos, hmain⟩ :=
    exists_uniform_controllability_apriori_bound hd N L hΔ hε p
  set h₁ : ℝ := Δ * γ₁
  set h₂ : ℝ := h2Param d (1 / 2) (2 * Δ) γ₁ γ₂
  rcases hmain hT yDesi hdiff (fun j ↦ (hy'_C1 j).continuous.continuousOn) hsep with
    ⟨heig, harch, hsol, huniq, hapriori⟩
  have hdet : ∀ t ∈ Set.Icc 0 T,
      (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t)).det ≠ 0 := by
    intro t ht
    have hpos : (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t)).PosDef := by
      have hherm := interpolationMatrix_isHermitian γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t)
      rw [hherm.posDef_iff_eigenvalues_pos]
      intro k
      linarith [heig t ht k]
    exact hpos.det_pos.ne'
  have hC1_y : ∀ j, ContDiffOn ℝ 1 (yDesi j) (Set.Icc 0 T) :=
    fun j ↦ ((hC2 j).of_le (by norm_num)).contDiffOn
  have hC1_y' : ∀ j, ContDiffOn ℝ 1 (deriv (yDesi j)) (Set.Icc 0 T) :=
    fun j ↦ (hy'_C1 j).contDiffOn
  have hW2_C1 : ContDiffOn ℝ 1
      (fun t ↦ outerWeightMatrix2N h₂ (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t))
      (Set.Icc 0 T) :=
    contDiffOn_outerWeightMatrix2N_timeVaryingWeights hh₁_pos.ne' hh₂_pos.ne' hC1_y hC1_y' hdet
  have hb1_C1 : ContDiffOn ℝ 1
      (fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ yDesi j t)) (Set.Icc 0 T) :=
    contDiffOn_innerBiasVec2Nd γ₁ h₁ hC1_y
  refine ⟨C_N, γ₁, h₁, γ₂, h₂,
    innerWeightMatrix2Nd h₁, innerInputMatrix2Nd γ₁,
    fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ yDesi j t),
    fun t ↦ outerWeightMatrix2N h₂ (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t),
    outerInputMatrix2N γ₂, outerBiasVec2N d γ₂ h₂,
    hCN, hγ₁, hh₁_pos, hγ₂, hh₂_pos, hW2_C1, hb1_C1, ?_, ?_, ?_, hapriori⟩
  · intro t y
    dsimp only
    rw [← depth2ControlArch_def]
    exact (harch t y).symm
  · intro j
    have hFeq : (fun t y ↦ (NeuralArch.cons (innerWeightMatrix2Nd h₁) (innerInputMatrix2Nd γ₁)
        (innerBiasVec2Nd γ₁ h₁ (fun k ↦ yDesi k t))
        (NeuralArch.single (outerWeightMatrix2N h₂ (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t))
          (outerInputMatrix2N γ₂) (outerBiasVec2N d γ₂ h₂))).eval Real.tanh y) =
        timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi := by
      ext t y i
      rw [← depth2ControlArch_def]
      exact congr_fun (harch t y).symm i
    simpa only [hFeq] using hsol j
  · intro j y hy_sol hy0
    have hFeq : (fun t y ↦ (NeuralArch.cons (innerWeightMatrix2Nd h₁) (innerInputMatrix2Nd γ₁)
        (innerBiasVec2Nd γ₁ h₁ (fun k ↦ yDesi k t))
        (NeuralArch.single (outerWeightMatrix2N h₂ (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t))
          (outerInputMatrix2N γ₂) (outerBiasVec2N d γ₂ h₂))).eval Real.tanh y) =
        timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi := by
      ext t y i
      rw [← depth2ControlArch_def]
      exact congr_fun (harch t y).symm i
    rw [hFeq] at hy_sol
    exact huniq j y hy_sol hy0

/-- Exact ensemble controllability for depth-$2$ neural ODEs in dimension $d \ge 3$: for $T > 0$,
any linear drift $L$ on $\mathrm{Fin}\, d \to \mathbb{R}$, any $N$ pairwise distinct initial
states $y_0^1, \ldots, y_0^N$, any $N$ pairwise distinct target states $y_T^1, \ldots, y_T^N$, and
any seminorm $p$ on the parameter space $((W^{(1)}, W^{(2)}), h_1, h_2, \gamma_1, \gamma_2)$,
there exist pairwise disjoint $C^\infty$ desired trajectories $y^{\mathrm{desi}, j}$, positive
parameters $(\gamma_1, h_1, \gamma_2, h_2)$, time-independent $(W^{(1)}, A^{(1)}, A^{(2)},
b^{(2)})$, $C^1$ outer matrix $W^{(2)}(t)$ with $2 N$ columns, and $C^1$ inner bias $b^{(1)}(t)$
such that the depth-$2$ $\tanh$ neural ODE steers every $y_0^j$ uniquely to $y_T^j$ at time $T$
and satisfies the parameter seminorm a priori bound
$p((W^{(1)}, W^{(2)}(t)), h_1, h_2, \gamma_1, \gamma_2) \le
C_N (1 + \max_j \|y^{\mathrm{desi}, j}\|_{C^1([0, T])})$ for all $t \in [0, T]$. -/
theorem exact_ensemble_controllability_dim_ge_three {N d : ℕ} (hd : 3 ≤ d)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {T : ℝ} (hT : 0 < T)
    {y₀ yT : Fin N → Fin d → ℝ}
    (hy₀ : Function.Injective y₀) (hyT : Function.Injective yT)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    ∃ (yDesi : Fin N → ℝ → Fin d → ℝ) (C_N γ₁ h₁ γ₂ h₂ : ℝ)
      (W₁ : Matrix (Fin N) (Fin (2 * N * d)) ℝ)
      (A₁ : Matrix (Fin (2 * N * d)) (Fin d) ℝ)
      (b₁ : ℝ → Fin (2 * N * d) → ℝ)
      (W₂ : ℝ → Matrix (Fin d) (Fin (2 * N)) ℝ)
      (A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ)
      (b₂ : Fin (2 * N) → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (yDesi j)) ∧
      (∀ j, yDesi j 0 = y₀ j) ∧
      (∀ j, yDesi j T = yT j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → yDesi j t ≠ yDesi k t) ∧
      0 < C_N ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
      ContDiffOn ℝ 1 W₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ 1 b₁ (Set.Icc 0 T) ∧
      let F : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t y ↦
        (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂)).eval Real.tanh y
      (∀ t y, F t y = timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi t y) ∧
      (∀ j : Fin N, IsNeuralODESolution L F T (yDesi j)) ∧
      (∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
        IsNeuralODESolution L F T y → y 0 = y₀ j → y T = yT j) ∧
      (∀ t ∈ Set.Icc 0 T,
        p ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ensembleC1Norm T yDesi)) := by
  obtain ⟨yDesi, hsmooth, h0, hT_eq, hdisj⟩ :=
    exists_pairwise_disjoint_trajectories_of_three_le hd hT hy₀ hyT
  obtain ⟨C_N, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    hCN, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol, huniq, hapriori⟩ :=
    exact_ensemble_controllability_of_trajectories (by omega : 1 ≤ d) L hT.le yDesi
      (fun j ↦ (hsmooth j).of_le (by simp)) hdisj p
  refine ⟨yDesi, C_N, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    hsmooth, h0, hT_eq, hdisj, hCN, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1,
    hFeq, hsol, ?_, hapriori⟩
  intro j y hy_sol hy0
  have heqOn := huniq j y hy_sol (hy0.trans (h0 j).symm)
  exact (heqOn ⟨hT.le, le_refl T⟩).trans (hT_eq j)

/-- Exact ensemble controllability for neural ODEs of arbitrary depth $d_e \ge 2$ in dimension
$d \ge 3$: prepending $d_e - 2$ time-independent identity-weight $\tanh$ layers
(`prependTanhLayers (d_e - 2)`) to the depth-$2$ control architecture preserves injectivity,
$C^\infty$ regularity, exact steering, initial-value uniqueness, and the parameter seminorm a
priori bound, with every layer parameter and kernel hyperparameter directly linked into the
composed architecture `arch`. -/
theorem exact_ensemble_controllability_depth_ge_two {N d : ℕ} (hd : 3 ≤ d) {d_e : ℕ} (hde : 2 ≤ d_e)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {T : ℝ} (hT : 0 < T)
    {y₀ yT : Fin N → Fin d → ℝ}
    (hy₀ : Function.Injective y₀) (hyT : Function.Injective yT)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    ∃ (yDesi : Fin N → ℝ → Fin d → ℝ) (C_N γ₁ h₁ γ₂ h₂ : ℝ)
      (W₁ : Matrix (Fin N) (Fin (2 * N * d)) ℝ)
      (A₁ : Matrix (Fin (2 * N * d)) (Fin d) ℝ)
      (b₁ : ℝ → Fin (2 * N * d) → ℝ)
      (W₂ : ℝ → Matrix (Fin d) (Fin (2 * N)) ℝ)
      (A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ)
      (b₂ : Fin (2 * N) → ℝ)
      (arch : ℝ → NeuralArch d_e d d),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (yDesi j)) ∧
      (∀ j, yDesi j 0 = y₀ j) ∧
      (∀ j, yDesi j T = yT j) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → yDesi j t ≠ yDesi k t) ∧
      0 < C_N ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
      ContDiffOn ℝ 1 W₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ 1 b₁ (Set.Icc 0 T) ∧
      (∀ t, arch t = (Nat.sub_add_cancel hde) ▸
        prependTanhLayers (d_e - 2)
          (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂))) ∧
      let F : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t y ↦ (arch t).eval Real.tanh y
      (∀ t y, F t y =
        neuralInterpolant γ₁ h₁ γ₂ h₂ (fun j ↦ iterTanh (d_e - 2) (yDesi j t))
          (interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ iterTanh (d_e - 2) (yDesi j t))
            (timeVaryingForcing L yDesi t))
          (iterTanh (d_e - 2) y)) ∧
      (∀ j : Fin N, IsNeuralODESolution L F T (yDesi j)) ∧
      (∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
        IsNeuralODESolution L F T y → y 0 = y₀ j → y T = yT j) ∧
      (∀ t ∈ Set.Icc 0 T,
        p ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ensembleC1Norm T yDesi)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hde
  obtain ⟨yDesi, hsmooth, h0, hT_eq, hdisj⟩ :=
    exists_pairwise_disjoint_trajectories_of_three_le hd hT hy₀ hyT
  let zDesi : Fin N → ℝ → Fin d → ℝ := fun j t ↦ iterTanh k (yDesi j t)
  have hz_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (zDesi j) :=
    fun j ↦ (contDiff_iterTanh k).comp (hsmooth j)
  have hz_disj : ∀ t ∈ Set.Icc 0 T, ∀ j l : Fin N, j ≠ l → zDesi j t ≠ zDesi l t :=
    fun t ht j l hjl heq ↦ hdisj t ht j l hjl (injective_iterTanh k heq)
  obtain ⟨Δ, hΔ, hsep⟩ := exists_uniform_separation_of_pairwise_disjoint
    (fun j ↦ (hz_smooth j).continuous.continuousOn) hz_disj
  have h2Δ : 0 < 2 * Δ := by linarith
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh⟩ :=
    exists_interpolation_params (by omega : 1 ≤ d) N h2Δ hlam hε
  have hh₁_eq : (1 / 2 : ℝ) * (2 * Δ) * γ₁ = Δ * γ₁ := by ring
  set h₁ : ℝ := Δ * γ₁
  set h₂ : ℝ := h2Param d (1 / 2) (2 * Δ) γ₁ γ₂
  have hh₁_pos : 0 < h₁ := by positivity
  have hh₂_pos : 0 < h₂ := h2Param_pos (by omega : 1 ≤ d) hh₁ hγ₂
  let w : ℝ → Fin N → Fin d → ℝ := fun t ↦
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ zDesi j t) (timeVaryingForcing L yDesi t)
  let arch : ℝ → NeuralArch (k + 2) d d := fun t ↦
    prependTanhLayers k (depth2ControlArch γ₁ h₁ γ₂ h₂ (fun j ↦ zDesi j t) (w t))
  have harch_eval : ∀ t y, (arch t).eval Real.tanh y =
      neuralInterpolant γ₁ h₁ γ₂ h₂ (fun j ↦ zDesi j t) (w t) (iterTanh k y) := by
    intro t y
    simp only [arch, prependTanhLayers_eval, depth2ControlArch_eval]
  have hy_diff : ∀ j, Differentiable ℝ (yDesi j) :=
    fun j ↦ (hsmooth j).differentiable (by simp)
  have hy_cont : ∀ j, ContinuousOn (yDesi j) (Set.Icc 0 T) :=
    fun j ↦ (hsmooth j).continuous.continuousOn
  have hy'_C1 : ∀ j, ContDiff ℝ 1 (deriv (yDesi j)) :=
    fun j ↦ ((hsmooth j).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
  have hy'_cont : ∀ j, ContinuousOn (deriv (yDesi j)) (Set.Icc 0 T) :=
    fun j ↦ (hy'_C1 j).continuous.continuousOn
  have hdet : ∀ t ∈ Set.Icc 0 T,
      (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun l ↦ zDesi l t)).det ≠ 0 := by
    intro t ht
    have h := det_interpolationMatrix_ne_zero (by omega : 1 ≤ d) h2Δ hlam hε.1 hγ₁ hγ₂ hh₁ hκ
      hgersh (hsep t ht)
    simpa only [hh₁_eq] using h
  have hW2_C1 : ContDiffOn ℝ 1 (fun t ↦ outerWeightMatrix2N h₂ (w t)) (Set.Icc 0 T) := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun col ↦ ?_
    have hker : ContDiff ℝ (1 : WithTop ℕ∞)
        (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ kernelG0 γ₁ h₁ γ₂ h₂ q.1 q.2) :=
      contDiff_kernelG0 (γ₁ := γ₁) (γ₂ := γ₂) hh₁_pos.ne' hh₂_pos.ne'
    have hP : ∀ r c : Fin N, ContDiffOn ℝ 1
        (fun t ↦ interpolationMatrix γ₁ h₁ γ₂ h₂ (fun l ↦ zDesi l t) r c) (Set.Icc 0 T) := by
      intro r c
      have heq : (fun t ↦ interpolationMatrix γ₁ h₁ γ₂ h₂ (fun l ↦ zDesi l t) r c) =
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ kernelG0 γ₁ h₁ γ₂ h₂ q.1 q.2) ∘
            (fun t ↦ (zDesi r t, zDesi c t)) := by ext t; rfl
      rw [heq]
      exact hker.comp_contDiffOn
        (((hz_smooth r).of_le (by simp)).contDiffOn.prodMk
          ((hz_smooth c).of_le (by simp)).contDiffOn)
    have hPinv := fun r c ↦ contDiffOn_matrix_inv_apply hP hdet r c
    have hrhs : ∀ m : Fin N, ContDiffOn ℝ 1 (fun t ↦ timeVaryingForcing L yDesi t m i)
        (Set.Icc 0 T) := by
      intro m
      have heq : (fun t ↦ timeVaryingForcing L yDesi t m i) =
          fun t ↦ deriv (yDesi m) t i - (LinearMap.toContinuousLinearMap L (yDesi m t)) i := by
        ext t
        simp [timeVaryingForcing_def, LinearMap.coe_toContinuousLinearMap']
      rw [heq]
      exact ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp_contDiffOn (hy'_C1 m).contDiffOn).sub
        ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp_contDiffOn
          ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
            ((hsmooth m).of_le (by simp)).contDiffOn))
    have hw_c1 : ContDiffOn ℝ 1 (fun t ↦ w t (finProdFinEquiv.symm col).2 i) (Set.Icc 0 T) := by
      have heq : (fun t ↦ w t (finProdFinEquiv.symm col).2 i) =
          fun t ↦ ∑ m : Fin N,
            (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun l ↦ zDesi l t))⁻¹
              (finProdFinEquiv.symm col).2 m * timeVaryingForcing L yDesi t m i := by
        ext t
        simp [w, interpolationWeights_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact ContDiffOn.sum fun m _ ↦ (hPinv _ m).mul (hrhs m)
    by_cases h0 : (finProdFinEquiv.symm col).1 = 0
    · have heq : (fun t ↦ outerWeightMatrix2N h₂ (w t) i col) =
          fun t ↦ w t (finProdFinEquiv.symm col).2 i / (2 * Real.tanh h₂) := by
        ext t; simp only [outerWeightMatrix2N_apply, h0, ↓reduceIte]
      rw [heq]
      exact hw_c1.div_const _
    · have heq : (fun t ↦ outerWeightMatrix2N h₂ (w t) i col) =
          fun t ↦ -(w t (finProdFinEquiv.symm col).2 i) / (2 * Real.tanh h₂) := by
        ext t; simp only [outerWeightMatrix2N_apply, h0, ↓reduceIte]
      rw [heq]
      exact hw_c1.neg.div_const _
  have hb1_C1 : ContDiffOn ℝ 1
      (fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ zDesi j t)) (Set.Icc 0 T) :=
    contDiffOn_innerBiasVec2Nd γ₁ h₁ (fun j ↦ ((hz_smooth j).of_le (by simp)).contDiffOn)
  have hw_bound : ∀ t ∈ Set.Icc 0 T,
      ‖w t‖ ≤ (1 / 2 : ℝ)⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) *
        ensembleC1Norm T yDesi := by
    intro t ht
    have h1 := norm_interpolationWeights_le (by omega : 1 ≤ d) h2Δ hlam hε.1 hγ₁ hγ₂ hh₁ hκ
      hgersh (hsep t ht) (timeVaryingForcing L yDesi t)
    rw [hh₁_eq] at h1
    have hforc : ‖timeVaryingForcing L yDesi t‖ ≤
        (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi := by
      have hrhs : 0 ≤ (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi :=
        mul_nonneg (by linarith [norm_nonneg (LinearMap.toContinuousLinearMap L)])
          (ensembleC1Norm_nonneg T yDesi)
      refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun j ↦ ?_
      rw [timeVaryingForcing_def]
      exact (norm_deriv_sub_linearMap_le L hT.le (hy_cont j) (hy'_cont j) ht).trans
        (mul_le_mul_of_nonneg_left (c1NormOn_le_ensembleC1Norm yDesi j)
          (by linarith [norm_nonneg (LinearMap.toContinuousLinearMap L)]))
    exact h1.trans ((mul_le_mul_of_nonneg_left hforc (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  let ι₂ : Matrix (Fin d) (Fin (2 * N)) ℝ →ₗ[ℝ]
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ) :=
    (LinearMap.inl ℝ _ _).comp (LinearMap.inr ℝ _ _)
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_seminorm_outerWeightMatrix2N_bound h₂ (p.comp ι₂)
  let K₀ : ℝ := p ((innerWeightMatrix2Nd h₁, 0), h₁, h₂, γ₁, γ₂)
  let C_N : ℝ := K₀ + c₂ * 2 * (1 + ‖LinearMap.toContinuousLinearMap L‖) + 1
  have hK₀_nn : 0 ≤ K₀ := apply_nonneg p _
  have hL_nn : 0 ≤ ‖LinearMap.toContinuousLinearMap L‖ := norm_nonneg _
  have hCN_pos : 0 < C_N := by
    have : 0 ≤ c₂ * 2 * (1 + ‖LinearMap.toContinuousLinearMap L‖) := by positivity
    dsimp only [C_N]
    linarith
  have hsol : ∀ j : Fin N, IsNeuralODESolution L (fun t y ↦ (arch t).eval Real.tanh y) T
      (yDesi j) := by
    intro j
    rw [isNeuralODESolution_iff]
    intro t ht
    rw [harch_eval]
    have hinterp := neuralInterpolant_interpolationWeights_eq (by omega : 1 ≤ d) h2Δ hlam hε.1
      hγ₁ hγ₂ hh₁ hκ hgersh (hsep t ht) (timeVaryingForcing L yDesi t) j
    rw [hh₁_eq] at hinterp
    change HasDerivWithinAt (yDesi j)
      (L (yDesi j t) + neuralInterpolant γ₁ h₁ γ₂ h₂ (fun l ↦ zDesi l t) (w t) (zDesi j t))
      (Set.Icc 0 T) t
    rw [hinterp, timeVaryingForcing_def, add_sub_cancel]
    exact (hy_diff j t).hasDerivAt.hasDerivWithinAt
  have huniq : ∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
      IsNeuralODESolution L (fun t y ↦ (arch t).eval Real.tanh y) T y →
      y 0 = y₀ j → y T = yT j := by
    intro j y hy_sol hy0
    let M_w := 2 * (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi
    let K : NNReal := Real.toNNReal (4 * (d : ℝ) * |γ₁| * |γ₂| * (N : ℝ) * M_w)
    have hLip : ∀ t ∈ Set.Ico 0 T, LipschitzWith K (fun x ↦ (arch t).eval Real.tanh x) := by
      intro t ht
      have hfun : (fun x ↦ (arch t).eval Real.tanh x) =
          (neuralInterpolant γ₁ h₁ γ₂ h₂ (fun l ↦ zDesi l t) (w t)) ∘ (iterTanh k) := by
        ext x i
        exact congr_fun (harch_eval t x) i
      rw [hfun]
      have hcomp := (lipschitzWith_neuralInterpolant (γ₁ := γ₁) (γ₂ := γ₂) hh₁_pos hh₂_pos
        (fun l ↦ zDesi l t) (w t)).comp (lipschitzWith_iterTanh (d := d) k)
      rw [mul_one] at hcomp
      refine hcomp.weaken (Real.toNNReal_le_toNNReal ?_)
      have hwt := hw_bound t ⟨ht.1, ht.2.le⟩
      norm_num at hwt
      exact mul_le_mul_of_nonneg_left hwt (by positivity)
    have heqOn := eqOn_of_isNeuralODESolution_of_lipschitz hLip hy_sol (hsol j)
      (hy0.trans (h0 j).symm)
    exact (heqOn ⟨hT.le, le_refl T⟩).trans (hT_eq j)
  refine ⟨yDesi, C_N, γ₁, h₁, γ₂, h₂, innerWeightMatrix2Nd h₁, innerInputMatrix2Nd γ₁,
    fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ zDesi j t),
    fun t ↦ outerWeightMatrix2N h₂ (w t),
    outerInputMatrix2N γ₂, outerBiasVec2N d γ₂ h₂, arch,
    hsmooth, h0, hT_eq, hdisj, hCN_pos, hγ₁, hh₁_pos, hγ₂, hh₂_pos, hW2_C1, hb1_C1, ?_, ?_,
    hsol, huniq, ?_⟩
  · intro t
    dsimp only [arch]
    rw [depth2ControlArch_def]
    have hcast : ∀ {m : ℕ} (h : m = k) (hm : m + 2 = k + 2) (a : NeuralArch 2 d d),
        prependTanhLayers k a = hm ▸ prependTanhLayers m a := by
      rintro m rfl _ a
      rfl
    exact hcast (Nat.add_sub_cancel k 2) (Nat.sub_add_cancel hde) _
  · intro t y
    simpa only [Nat.add_sub_cancel] using harch_eval t y
  · intro t ht
    have hsplit : ((innerWeightMatrix2Nd h₁, outerWeightMatrix2N h₂ (w t)), h₁, h₂, γ₁, γ₂) =
        ι₂ (outerWeightMatrix2N h₂ (w t)) + ((innerWeightMatrix2Nd h₁, 0), h₁, h₂, γ₁, γ₂) := by
      simp [ι₂]
    have hp_add : p ((innerWeightMatrix2Nd h₁, outerWeightMatrix2N h₂ (w t)), h₁, h₂, γ₁, γ₂) ≤
        (p.comp ι₂) (outerWeightMatrix2N h₂ (w t)) + K₀ := by
      rw [hsplit]
      exact map_add_le_add p _ _
    have hwt := hw_bound t ht
    norm_num at hwt
    have hp_w : (p.comp ι₂) (outerWeightMatrix2N h₂ (w t)) ≤
        c₂ * (2 * (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi) :=
      (hc₂ (w t)).trans (mul_le_mul_of_nonneg_left hwt hc₂_pos.le)
    have hnorm_nn : 0 ≤ ensembleC1Norm T yDesi := ensembleC1Norm_nonneg T yDesi
    have hc2_nn : 0 ≤ c₂ * 2 * (1 + ‖LinearMap.toContinuousLinearMap L‖) := by positivity
    dsimp only [C_N]
    nlinarith

/-- Planar exact ensemble controllability in dimension $d = 2$ whenever there exist pairwise
disjoint $C^2$ desired trajectories connecting the initial states to the target states on
$[0, T]$. -/
theorem exact_ensemble_controllability_dim_two_of_disjoint {N : ℕ}
    (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (yDesi : Fin N → ℝ → Fin 2 → ℝ)
    (hC2 : ∀ j, ContDiff ℝ 2 (yDesi j))
    (hdisj : ∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → yDesi j t ≠ yDesi k t)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * 2)) ℝ × Matrix (Fin 2) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    ∃ (C_N γ₁ h₁ γ₂ h₂ : ℝ)
      (W₁ : Matrix (Fin N) (Fin (2 * N * 2)) ℝ)
      (A₁ : Matrix (Fin (2 * N * 2)) (Fin 2) ℝ)
      (b₁ : ℝ → Fin (2 * N * 2) → ℝ)
      (W₂ : ℝ → Matrix (Fin 2) (Fin (2 * N)) ℝ)
      (A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ)
      (b₂ : Fin (2 * N) → ℝ),
      0 < C_N ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
      ContDiffOn ℝ 1 W₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ 1 b₁ (Set.Icc 0 T) ∧
      let F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y ↦
        (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂)).eval Real.tanh y
      (∀ t y, F t y = timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi t y) ∧
      (∀ j : Fin N, IsNeuralODESolution L F T (yDesi j)) ∧
      (∀ j : Fin N, ∀ y : ℝ → Fin 2 → ℝ,
        IsNeuralODESolution L F T y → y 0 = yDesi j 0 → Set.EqOn y (yDesi j) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T,
        p ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ensembleC1Norm T yDesi)) :=
  exact_ensemble_controllability_of_trajectories (by decide : 1 ≤ 2) L hT yDesi hC2 hdisj p

/-- Interior trajectory tracking with possibly coinciding target states in dimension $d \ge 3$:
given distinct initial states $y_0^j$ and arbitrary (not necessarily distinct) target states
$y_T^j$, there exist $C^\infty$ desired trajectories connecting $y_0^j$ to $y_T^j$ at time $T$
that remain pairwise disjoint on $[0, T)$, so for every $T' \in [0, T)$ the depth-$2$ neural ODE
tracks all $N$ trajectories exactly and uniquely on $[0, T']$ while converging to $y_T^j$ as
$T' \to T^-$. -/
theorem exact_ensemble_tracking_common_targets_interior {N d : ℕ} (hd : 3 ≤ d)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {T : ℝ} (hT : 0 < T)
    {y₀ : Fin N → Fin d → ℝ} (hy₀ : Function.Injective y₀) (yT : Fin N → Fin d → ℝ)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    ∃ yDesi : Fin N → ℝ → Fin d → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (yDesi j)) ∧
      (∀ j, yDesi j 0 = y₀ j) ∧
      (∀ j, yDesi j T = yT j) ∧
      ∀ T' ∈ Set.Ico 0 T,
        ∃ (C_N γ₁ h₁ γ₂ h₂ : ℝ)
          (W₁ : Matrix (Fin N) (Fin (2 * N * d)) ℝ)
          (A₁ : Matrix (Fin (2 * N * d)) (Fin d) ℝ)
          (b₁ : ℝ → Fin (2 * N * d) → ℝ)
          (W₂ : ℝ → Matrix (Fin d) (Fin (2 * N)) ℝ)
          (A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ)
          (b₂ : Fin (2 * N) → ℝ),
          0 < C_N ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
          ContDiffOn ℝ 1 W₂ (Set.Icc 0 T') ∧
          ContDiffOn ℝ 1 b₁ (Set.Icc 0 T') ∧
          let F : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t y ↦
            (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂)).eval Real.tanh y
          (∀ t y, F t y = timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi t y) ∧
          (∀ j : Fin N, IsNeuralODESolution L F T' (yDesi j)) ∧
          (∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
            IsNeuralODESolution L F T' y → y 0 = y₀ j → Set.EqOn y (yDesi j) (Set.Icc 0 T')) ∧
          (∀ t ∈ Set.Icc 0 T',
            p ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ensembleC1Norm T' yDesi)) := by
  obtain ⟨yDesi, hsmooth, h0, hT_eq, hdisj⟩ :=
    exists_interior_disjoint_trajectories_of_three_le hd hT hy₀ yT
  refine ⟨yDesi, hsmooth, h0, hT_eq, fun T' hT' ↦ ?_⟩
  have hdisj' : ∀ t ∈ Set.Icc 0 T', ∀ j k : Fin N, j ≠ k → yDesi j t ≠ yDesi k t :=
    fun t ht j k hjk ↦ hdisj t ⟨ht.1, lt_of_le_of_lt ht.2 hT'.2⟩ j k hjk
  obtain ⟨C_N, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    hCN, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol, huniq, hapriori⟩ :=
    exact_ensemble_controllability_of_trajectories (by omega : 1 ≤ d) L hT'.1 yDesi
      (fun j ↦ (hsmooth j).of_le (by simp)) hdisj' p
  exact ⟨C_N, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    hCN, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol,
    fun j y hy_sol hy0 ↦ huniq j y hy_sol (hy0.trans (h0 j).symm), hapriori⟩

/-- Dimension augmentation from $d = 2$ to $d = 3$: embedding any $N$ distinct planar initial
states $y_0^j \in \mathbb{R}^2$ and $N$ distinct planar target states $y_T^j \in \mathbb{R}^2$
into $\mathbb{R}^3$ via an auxiliary third coordinate initialized and terminated at $0$ yields
exact ensemble controllability in the augmented $3$-dimensional state space. -/
theorem exact_ensemble_controllability_dim_two_augmented {N : ℕ}
    (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {T : ℝ} (hT : 0 < T)
    {y₀ yT : Fin N → Fin 2 → ℝ}
    (hy₀ : Function.Injective y₀) (hyT : Function.Injective yT)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * 3)) ℝ × Matrix (Fin 3) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    let lift : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun v ↦ ![v 0, v 1, 0]
    ∃ (yDesi : Fin N → ℝ → Fin 3 → ℝ) (C_N γ₁ h₁ γ₂ h₂ : ℝ)
      (W₁ : Matrix (Fin N) (Fin (2 * N * 3)) ℝ)
      (A₁ : Matrix (Fin (2 * N * 3)) (Fin 3) ℝ)
      (b₁ : ℝ → Fin (2 * N * 3) → ℝ)
      (W₂ : ℝ → Matrix (Fin 3) (Fin (2 * N)) ℝ)
      (A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ)
      (b₂ : Fin (2 * N) → ℝ),
      (∀ j, yDesi j 0 = lift (y₀ j)) ∧
      (∀ j, yDesi j T = lift (yT j)) ∧
      (∀ j (i : Fin 2), yDesi j 0 i.castSucc = y₀ j i ∧ yDesi j T i.castSucc = yT j i) ∧
      0 < C_N ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
      ContDiffOn ℝ 1 W₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ 1 b₁ (Set.Icc 0 T) ∧
      let F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t y ↦
        (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂)).eval Real.tanh y
      (∀ t y, F t y = timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi t y) ∧
      (∀ j : Fin N, IsNeuralODESolution L F T (yDesi j)) ∧
      (∀ j : Fin N, ∀ y : ℝ → Fin 3 → ℝ,
        IsNeuralODESolution L F T y → y 0 = lift (y₀ j) → y T = lift (yT j)) ∧
      (∀ t ∈ Set.Icc 0 T,
        p ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ensembleC1Norm T yDesi)) := by
  intro lift
  have hlift_inj : Function.Injective lift := by
    intro u v huv
    ext i
    fin_cases i
    · simpa [lift] using congr_fun huv 0
    · simpa [lift] using congr_fun huv 1
  obtain ⟨yDesi, C_N, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    -, h0, hT_eq, -, hCN, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol, huniq, hapriori⟩ :=
    exact_ensemble_controllability_dim_ge_three (by decide : 3 ≤ 3) L hT
      (hlift_inj.comp hy₀) (hlift_inj.comp hyT) p
  refine ⟨yDesi, C_N, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    h0, hT_eq, ?_, hCN, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol, huniq, hapriori⟩
  intro j i
  fin_cases i
  · exact ⟨by simpa [lift] using congr_fun (h0 j) 0, by simpa [lift] using congr_fun (hT_eq j) 0⟩
  · exact ⟨by simpa [lift] using congr_fun (h0 j) 1, by simpa [lift] using congr_fun (hT_eq j) 1⟩

/-! ### Part 2: Compiling Section 4 counterexamples (`README.md#formalization-notes`) -/

private lemma tendsto_exp_mul_g0_atTop {γ₁ h₁ : ℝ} (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (t : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ Real.exp (2 * γ₁ * u) * g0 (γ₁ * (u - t)) h₁)
      Filter.atTop (nhds (2 * (1 + Real.cosh (2 * h₁)) * Real.exp (2 * γ₁ * t))) := by
  have halg : ∀ u : ℝ, Real.exp (2 * γ₁ * u) * g0 (γ₁ * (u - t)) h₁ =
      (2 * (1 + Real.cosh (2 * h₁))) /
        (Real.exp (-2 * γ₁ * t) + Real.exp (-4 * γ₁ * u + 2 * γ₁ * t) +
          2 * Real.cosh (2 * h₁) * Real.exp (-2 * γ₁ * u)) := by
    intro u
    rw [g0_eq_one_add_cosh_div hh₁.ne', Real.cosh_eq (2 * (γ₁ * (u - t)))]
    have hden1 : (Real.exp (2 * (γ₁ * (u - t))) + Real.exp (-(2 * (γ₁ * (u - t))))) / 2 +
        Real.cosh (2 * h₁) ≠ 0 := by positivity
    have hden2 : Real.exp (-2 * γ₁ * t) + Real.exp (-4 * γ₁ * u + 2 * γ₁ * t) +
        2 * Real.cosh (2 * h₁) * Real.exp (-2 * γ₁ * u) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
    have h1 : Real.exp (2 * γ₁ * u) * Real.exp (-2 * γ₁ * t) =
        Real.exp (2 * (γ₁ * (u - t))) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * γ₁ * u) * Real.exp (-4 * γ₁ * u + 2 * γ₁ * t) =
        Real.exp (-(2 * (γ₁ * (u - t)))) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (2 * γ₁ * u) * Real.exp (-2 * γ₁ * u) = 1 := by
      rw [← Real.exp_add]; simp
    have hL : Real.exp (2 * γ₁ * u) * (1 + Real.cosh (2 * h₁)) *
          (Real.exp (-2 * γ₁ * t) + Real.exp (-4 * γ₁ * u + 2 * γ₁ * t) +
            2 * Real.cosh (2 * h₁) * Real.exp (-2 * γ₁ * u)) =
        (1 + Real.cosh (2 * h₁)) *
          (Real.exp (2 * γ₁ * u) * Real.exp (-2 * γ₁ * t) +
            Real.exp (2 * γ₁ * u) * Real.exp (-4 * γ₁ * u + 2 * γ₁ * t) +
            2 * Real.cosh (2 * h₁) * (Real.exp (2 * γ₁ * u) * Real.exp (-2 * γ₁ * u))) := by
      ring
    rw [hL, h1, h2, h3]
    ring
  simp_rw [halg]
  have he1 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-2 * γ₁ * u)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ ↦ (-2 * γ₁) * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have heq : (fun u : ℝ ↦ Real.exp (-2 * γ₁ * u)) = Real.exp ∘ fun u ↦ (-2 * γ₁) * u := by
      ext u; rfl
    rw [heq]
    exact Real.tendsto_exp_atBot.comp hlin
  have he2 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-4 * γ₁ * u + 2 * γ₁ * t))
      Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ ↦ (-4 * γ₁) * u + 2 * γ₁ * t)
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.atBot_add
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
        tendsto_const_nhds
    have heq : (fun u : ℝ ↦ Real.exp (-4 * γ₁ * u + 2 * γ₁ * t)) =
        Real.exp ∘ fun u ↦ (-4 * γ₁) * u + 2 * γ₁ * t := by
      ext u; rfl
    rw [heq]
    exact Real.tendsto_exp_atBot.comp hlin
  have hden : Filter.Tendsto
      (fun u : ℝ ↦ Real.exp (-2 * γ₁ * t) + Real.exp (-4 * γ₁ * u + 2 * γ₁ * t) +
        2 * Real.cosh (2 * h₁) * Real.exp (-2 * γ₁ * u))
      Filter.atTop (nhds (Real.exp (-2 * γ₁ * t))) := by
    have h := ((tendsto_const_nhds (x := Real.exp (-2 * γ₁ * t))).add he2).add
      (he1.const_mul (2 * Real.cosh (2 * h₁)))
    simpa using h
  have hdiv := (tendsto_const_nhds (x := 2 * (1 + Real.cosh (2 * h₁)))).div hden
    (Real.exp_pos _).ne'
  have hlim : 2 * (1 + Real.cosh (2 * h₁)) / Real.exp (-2 * γ₁ * t) =
      2 * (1 + Real.cosh (2 * h₁)) * Real.exp (2 * γ₁ * t) := by
    rw [show -2 * γ₁ * t = -(2 * γ₁ * t) by ring, Real.exp_neg, div_inv_eq_mul]
  rw [hlim] at hdiv
  exact hdiv.congr fun _ ↦ rfl

private lemma tendsto_g0_shifted_zero {γ₁ h₁ : ℝ} (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (t : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ g0 (γ₁ * (u - t)) h₁) Filter.atTop (nhds 0) := by
  have he : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-2 * γ₁ * u)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ ↦ (-2 * γ₁) * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have heq : (fun u : ℝ ↦ Real.exp (-2 * γ₁ * u)) = Real.exp ∘ fun u ↦ (-2 * γ₁) * u := by
      ext u; rfl
    rw [heq]
    exact Real.tendsto_exp_atBot.comp hlin
  have hprod := he.mul (tendsto_exp_mul_g0_atTop hγ₁ hh₁ t)
  rw [zero_mul] at hprod
  refine hprod.congr fun u ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- Universal obstruction to time-independence of layer $1$ for the kernel-sum vector field: for
every choice of positive kernel parameters $(\gamma_1, h_1, \gamma_2, h_2)$, along the smooth
trajectory $y^{\mathrm{desi}, 0}(t) = (t, 0, 0)$ on $[0, 1]$ with zero linear drift ($N = 1$,
$d = 3$, $L = 0$), no time-independent feature map
$\Phi : (\mathrm{Fin}\, 3 \to \mathbb{R}) \to (\mathrm{Fin}\, 2 \to \mathbb{R})$ and outer matrix
$W^{(2)} : \mathbb{R} \to \mathrm{Matrix}\, (\mathrm{Fin}\, 3)\, (\mathrm{Fin}\, 2)\, \mathbb{R}$
satisfy $W^{(2)}(t) \Phi(y) = F(t, y)$ for all $t \in [0, 1]$ and $y \in \mathbb{R}^3$. -/
theorem not_time_independent_layer1_for_kernel_sum {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂) :
    ¬ ∃ (W₂ : ℝ → Matrix (Fin 3) (Fin 2) ℝ) (Φ : (Fin 3 → ℝ) → (Fin 2 → ℝ)),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin 3 → ℝ,
        (W₂ t).mulVec (Φ y) =
          timeVaryingField 0 γ₁ h₁ γ₂ h₂ (fun _ : Fin 1 ↦ fun s ↦ ![s, 0, 0]) t y := by
  let yDesi : Fin 1 → ℝ → Fin 3 → ℝ := fun _ s ↦ ![s, 0, 0]
  have hderiv : ∀ t : ℝ, HasDerivAt (yDesi 0) ![1, 0, 0] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [yDesi] using hasDerivAt_id' t
    · simpa [yDesi] using hasDerivAt_const t (0 : ℝ)
    · simpa [yDesi] using hasDerivAt_const t (0 : ℝ)
  let q : ℝ → ℝ := fun s ↦ g0 (γ₂ * (1 - s)) h₂
  let z : ℝ → ℝ → ℝ := fun t u ↦ g0 (γ₁ * (u - t)) h₁
  have hfield0 : ∀ t u : ℝ,
      timeVaryingField 0 γ₁ h₁ γ₂ h₂ yDesi t ![u, 0, 0] 0 = q (z t u) := by
    intro t u
    have hP1 : interpolationMatrix γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) = 1 := by
      ext r c
      fin_cases r; fin_cases c
      change interpolationMatrix γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) 0 0 = 1
      exact interpolationMatrix_diag hh₁.ne' hh₂.ne' (fun j ↦ yDesi j t) 0
    have hw0 : timeVaryingWeights 0 γ₁ h₁ γ₂ h₂ yDesi t 0 0 = 1 := by
      rw [timeVaryingWeights_def, interpolationWeights_apply, hP1, inv_one, Matrix.one_mulVec,
        timeVaryingForcing_def, LinearMap.zero_apply, sub_zero, (hderiv t).deriv]
      rfl
    rw [timeVaryingField_def, neuralInterpolant_apply, Fin.sum_univ_one, hw0, mul_one]
    dsimp only [yDesi, q, z]
    rw [kernelG0_def, innerSum_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, sub_self, mul_zero, g0_zero_left hh₁.ne']
    have harg : γ₂ * (g0 (γ₁ * (u - t)) h₁ + 1 + 1 - ((3 : ℕ) : ℝ)) =
        -(γ₂ * (1 - g0 (γ₁ * (u - t)) h₁)) := by
      push_cast
      ring
    rw [harg, g0_neg_left]
  have hq0_pos : 0 < q 0 := g0_pos hh₂ (γ₂ * (1 - 0))
  let D : ℝ := 2 * (1 + Real.cosh (2 * h₂)) * Real.sinh (2 * γ₂) * γ₂ /
    (Real.cosh (2 * γ₂) + Real.cosh (2 * h₂)) ^ 2
  have hD_pos : 0 < D := by
    have hsinh : 0 < Real.sinh (2 * γ₂) := Real.sinh_pos_iff.mpr (by linarith)
    have hch2 : 0 < Real.cosh (2 * h₂) := Real.cosh_pos _
    have hcg2 : 0 < Real.cosh (2 * γ₂) := Real.cosh_pos _
    dsimp only [D]
    positivity
  have hq_deriv : HasDerivAt q D 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ γ₂ * (1 - s)) (-γ₂) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul γ₂
    have hcomp := (hasDerivAt_g0 hh₂.ne' (γ₂ * (1 - 0))).comp 0 hlin
    have hq_eq : q = (fun x ↦ g0 x h₂) ∘ fun s ↦ γ₂ * (1 - s) := rfl
    rw [hq_eq]
    convert hcomp using 1
    have h0 : γ₂ * (1 - (0 : ℝ)) = γ₂ := by ring
    rw [h0]
    dsimp only [D]
    ring
  let C₁ : ℝ := 2 * (1 + Real.cosh (2 * h₁))
  have hC₁_pos : 0 < C₁ := by
    have : 0 < Real.cosh (2 * h₁) := Real.cosh_pos _
    dsimp only [C₁]
    positivity
  have hq_asymp : ∀ t : ℝ,
      Filter.Tendsto (fun u : ℝ ↦ Real.exp (2 * γ₁ * u) * (q (z t u) - q 0))
        Filter.atTop (nhds (D * C₁ * Real.exp (2 * γ₁ * t))) := by
    intro t
    have hslope : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ • (q (0 + s) - q 0))
        (nhdsWithin 0 {0}ᶜ) (nhds D) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hq_deriv
    have hz_nhds : Filter.Tendsto (z t) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_g0_shifted_zero hγ₁ hh₁ t)
        (Filter.Eventually.of_forall fun u ↦ (g0_pos hh₁ _).ne')
    have hcomp := hslope.comp hz_nhds
    have hmul := hcomp.mul (tendsto_exp_mul_g0_atTop hγ₁ hh₁ t)
    rw [← mul_assoc] at hmul
    refine hmul.congr fun u ↦ ?_
    have hz_ne : z t u ≠ 0 := (g0_pos hh₁ _).ne'
    simp only [Function.comp_apply, zero_add, smul_eq_mul]
    dsimp only [z] at hz_ne ⊢
    field_simp [hz_ne]
  rintro ⟨W₂, Φ, hrep⟩
  let R : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun s k ↦ W₂ ((k : ℝ) / 2) 0 s
  have hnot_inj : ¬ Function.Injective R.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  have hker : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ R.mulVec c = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    exact hall c hc0 (by simpa [Matrix.mulVecLin_apply] using hc)
  obtain ⟨c, hc0, hRc⟩ := hker
  have hlin_zero : ∀ u : ℝ, ∑ k : Fin 3, c k * q (z ((k : ℝ) / 2) u) = 0 := by
    intro u
    have hterm : ∀ k : Fin 3,
        q (z ((k : ℝ) / 2) u) = ∑ s : Fin 2, W₂ ((k : ℝ) / 2) 0 s * Φ ![u, 0, 0] s := by
      intro k
      have ht_mem : ((k : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := by
        fin_cases k <;> constructor <;> norm_num
      have hcoord := congr_fun (hrep ((k : ℝ) / 2) ht_mem ![u, 0, 0]) 0
      rw [hfield0] at hcoord
      simpa [Matrix.mulVec, dotProduct] using hcoord.symm
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs : ∑ k : Fin 3, W₂ ((k : ℝ) / 2) 0 s * c k = 0 := by
      simpa [R, Matrix.mulVec, dotProduct] using congr_fun hRc s
    calc
      ∑ k : Fin 3, c k * (W₂ ((k : ℝ) / 2) 0 s * Φ ![u, 0, 0] s)
        = (∑ k : Fin 3, W₂ ((k : ℝ) / 2) 0 s * c k) * Φ ![u, 0, 0] s := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hs, zero_mul]
  have hlim0 : Filter.Tendsto (fun u : ℝ ↦ ∑ k : Fin 3, c k * q (z ((k : ℝ) / 2) u))
      Filter.atTop (nhds (∑ k : Fin 3, c k * q 0)) := by
    have hq_cont : ContinuousAt q 0 := hq_deriv.continuousAt
    have ht : ∀ k : Fin 3, Filter.Tendsto (fun u : ℝ ↦ c k * q (z ((k : ℝ) / 2) u))
        Filter.atTop (nhds (c k * q 0)) :=
      fun k ↦ (hq_cont.tendsto.comp (tendsto_g0_shifted_zero hγ₁ hh₁ ((k : ℝ) / 2))).const_mul (c k)
    simp_rw [Fin.sum_univ_three]
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hsum_q0 : ∑ k : Fin 3, c k * q 0 = 0 :=
    tendsto_nhds_unique hlim0 (by simpa only [hlin_zero] using tendsto_const_nhds)
  have hc_sum : c 0 + c 1 + c 2 = 0 := by
    rw [Fin.sum_univ_three] at hsum_q0
    have hfac : (c 0 + c 1 + c 2) * q 0 = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right hq0_pos.ne'
  have hdiff_zero : ∀ u : ℝ, ∑ k : Fin 3, c k * (q (z ((k : ℝ) / 2) u) - q 0) = 0 := by
    intro u
    have h1 := hlin_zero u
    rw [Fin.sum_univ_three] at h1 ⊢
    linear_combination h1 - hc_sum * q 0
  have hlim_pos : Filter.Tendsto
      (fun u : ℝ ↦ ∑ k : Fin 3, c k * (Real.exp (2 * γ₁ * u) * (q (z ((k : ℝ) / 2) u) - q 0)))
      Filter.atTop (nhds (∑ k : Fin 3, c k * (D * C₁ * Real.exp (2 * γ₁ * ((k : ℝ) / 2))))) := by
    have ht : ∀ k : Fin 3, Filter.Tendsto
        (fun u : ℝ ↦ c k * (Real.exp (2 * γ₁ * u) * (q (z ((k : ℝ) / 2) u) - q 0)))
        Filter.atTop (nhds (c k * (D * C₁ * Real.exp (2 * γ₁ * ((k : ℝ) / 2))))) :=
      fun k ↦ (hq_asymp ((k : ℝ) / 2)).const_mul (c k)
    simp_rw [Fin.sum_univ_three]
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hzero_pos : ∀ u : ℝ,
      ∑ k : Fin 3, c k * (Real.exp (2 * γ₁ * u) * (q (z ((k : ℝ) / 2) u) - q 0)) = 0 := by
    intro u
    calc
      ∑ k : Fin 3, c k * (Real.exp (2 * γ₁ * u) * (q (z ((k : ℝ) / 2) u) - q 0))
        = Real.exp (2 * γ₁ * u) * ∑ k : Fin 3, c k * (q (z ((k : ℝ) / 2) u) - q 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hdiff_zero u, mul_zero]
  have hsum_pos : ∑ k : Fin 3, c k * (D * C₁ * Real.exp (2 * γ₁ * ((k : ℝ) / 2))) = 0 :=
    tendsto_nhds_unique hlim_pos (by simpa only [hzero_pos] using tendsto_const_nhds)
  have hsymm : ∀ t u : ℝ, z t (-u) = z (-t) u := by
    intro t u
    dsimp only [z]
    rw [show γ₁ * (-u - t) = -(γ₁ * (u - -t)) by ring, g0_neg_left]
  have hlim_neg : Filter.Tendsto
      (fun u : ℝ ↦ ∑ k : Fin 3, c k * (Real.exp (2 * γ₁ * u) * (q (z (-((k : ℝ) / 2)) u) - q 0)))
      Filter.atTop (nhds (∑ k : Fin 3, c k * (D * C₁ * Real.exp (2 * γ₁ * (-((k : ℝ) / 2)))))) := by
    have ht : ∀ k : Fin 3, Filter.Tendsto
        (fun u : ℝ ↦ c k * (Real.exp (2 * γ₁ * u) * (q (z (-((k : ℝ) / 2)) u) - q 0)))
        Filter.atTop (nhds (c k * (D * C₁ * Real.exp (2 * γ₁ * (-((k : ℝ) / 2)))))) :=
      fun k ↦ (hq_asymp (-((k : ℝ) / 2))).const_mul (c k)
    simp_rw [Fin.sum_univ_three]
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hzero_neg : ∀ u : ℝ,
      ∑ k : Fin 3, c k * (Real.exp (2 * γ₁ * u) * (q (z (-((k : ℝ) / 2)) u) - q 0)) = 0 := by
    intro u
    calc
      ∑ k : Fin 3, c k * (Real.exp (2 * γ₁ * u) * (q (z (-((k : ℝ) / 2)) u) - q 0))
        = Real.exp (2 * γ₁ * u) * ∑ k : Fin 3, c k * (q (z ((k : ℝ) / 2) (-u)) - q 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hsymm]; ring
      _ = 0 := by rw [hdiff_zero (-u), mul_zero]
  have hsum_neg : ∑ k : Fin 3, c k * (D * C₁ * Real.exp (2 * γ₁ * (-((k : ℝ) / 2)))) = 0 :=
    tendsto_nhds_unique hlim_neg (by simpa only [hzero_neg] using tendsto_const_nhds)
  set r : ℝ := Real.exp γ₁
  have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr hγ₁
  have hr_pos : 0 < r := Real.exp_pos γ₁
  have hr2 : Real.exp (2 * γ₁) = r ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hDC_pos : 0 < D * C₁ := mul_pos hD_pos hC₁_pos
  have hc_pos : c 0 + c 1 * r + c 2 * r ^ 2 = 0 := by
    rw [Fin.sum_univ_three] at hsum_pos
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_div, mul_zero, Real.exp_zero, mul_one,
      show 2 * γ₁ * ((1 : ℝ) / 2) = γ₁ by ring,
      show 2 * γ₁ * ((2 : ℝ) / 2) = 2 * γ₁ by ring, hr2] at hsum_pos
    have hfac : D * C₁ * (c 0 + c 1 * r + c 2 * r ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hDC_pos.ne'
  have hc_neg : c 0 * r ^ 2 + c 1 * r + c 2 = 0 := by
    rw [Fin.sum_univ_three] at hsum_neg
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_div, neg_zero, mul_zero, Real.exp_zero, mul_one,
      show 2 * γ₁ * -((1 : ℝ) / 2) = -γ₁ by ring,
      show 2 * γ₁ * -((2 : ℝ) / 2) = -(2 * γ₁) by ring, Real.exp_neg, hr2] at hsum_neg
    have hfac : D * C₁ * (c 0 + c 1 * r⁻¹ + c 2 * (r ^ 2)⁻¹) = 0 := by linarith
    have hinv : c 0 + c 1 * r⁻¹ + c 2 * (r ^ 2)⁻¹ = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hDC_pos.ne'
    have := congr_arg (· * r ^ 2) hinv
    field_simp [hr_pos.ne'] at this
    linarith
  have h20 : (c 2 - c 0) * (r ^ 2 - 1) = 0 := by linarith
  have hc2_eq : c 2 = c 0 := by
    have : c 2 - c 0 = 0 := (mul_eq_zero.mp h20).resolve_right (by nlinarith)
    linarith
  have hc1_eq : c 1 = -2 * c 0 := by linarith
  have hc0_sq : c 0 * (r - 1) ^ 2 = 0 := by nlinarith
  have hc0_eq : c 0 = 0 := (mul_eq_zero.mp hc0_sq).resolve_right (by nlinarith)
  apply hc0
  ext k
  fin_cases k
  · exact hc0_eq
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith

/-- Universal width obstruction for layer $1$: for every dimension $d \ge 1$ and positive
parameters $\gamma_1, h_1 > 0$, there exist $2 d + 1$ pairwise distinct centers
$z^0, \ldots, z^{2 d} \in \mathrm{Fin}\, d \to \mathbb{R}$ such that the $(2 d + 1)$-channel
layer-$1$ bump map $y \mapsto (\mathrm{innerSum}(\gamma_1, h_1, y, z^j))_j$ cannot be realized as
a single $\tanh$ layer `neuralLayer Real.tanh W₁ A₁ b₁` whose outer weight matrix $W^{(1)}$ has
only $2 d$ columns. -/
theorem not_width_2d_layer1_for_innerSum {d : ℕ} (hd : 1 ≤ d) {γ₁ h₁ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) :
    ∃ z : Fin (2 * d + 1) → Fin d → ℝ,
      Function.Injective z ∧
      ¬ ∃ (W₁ : Matrix (Fin (2 * d + 1)) (Fin (2 * d)) ℝ)
          (A₁ : Matrix (Fin (2 * d)) (Fin d) ℝ)
          (b₁ : Fin (2 * d) → ℝ),
        ∀ y : Fin d → ℝ,
          neuralLayer Real.tanh W₁ A₁ b₁ y = fun j ↦ innerSum γ₁ h₁ y (z j) := by
  let M : ℝ := 2 * (d : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have h8M_gt : 1 < 8 * M := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [M]
    linarith
  let R : ℝ := (h₁ + Real.log (8 * M) + 1) / γ₁
  have hlog_pos : 0 < Real.log (8 * M) := Real.log_pos h8M_gt
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let z : Fin (2 * d + 1) → Fin d → ℝ := fun k i ↦ if i.val = 0 then (k : ℝ) * R else 0
  have hz_inj : Function.Injective z := by
    intro j k hjk
    have h0 := congr_fun hjk ⟨0, by omega⟩
    simp only [z, ↓reduceIte] at h0
    have hval : (j : ℝ) = (k : ℝ) := mul_right_cancel₀ hR_pos.ne' h0
    exact Fin.ext (by exact_mod_cast hval)
  have hg0_small : ∀ {x : ℝ}, γ₁ * R ≤ |x| → g0 x h₁ ≤ 1 / (2 * M) := by
    intro x hx
    have harg_ge : h₁ + Real.log (8 * M) + 1 ≤ |x| := by
      have hγR : γ₁ * R = h₁ + Real.log (8 * M) + 1 := by
        dsimp only [R]; field_simp [hγ₁.ne']
      linarith
    have hch1 : Real.cosh (2 * h₁) ≤ Real.exp (2 * h₁) := by
      rw [Real.cosh_eq]
      have hle : Real.exp (-(2 * h₁)) ≤ Real.exp (2 * h₁) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcx : Real.exp (2 * |x|) / 2 ≤ Real.cosh (2 * x) := by
      rw [show Real.cosh (2 * x) = Real.cosh (2 * |x|) by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, Real.cosh_neg]]
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(2 * |x|))]
    have h1 : g0 x h₁ ≤ 4 * Real.exp (-2 * (|x| - h₁)) := by
      rw [g0_eq_one_add_cosh_div hh₁.ne']
      have hden_pos : 0 < Real.cosh (2 * x) + Real.cosh (2 * h₁) :=
        add_pos (Real.cosh_pos _) (Real.cosh_pos _)
      have hnum_le : 1 + Real.cosh (2 * h₁) ≤ 2 * Real.exp (2 * h₁) := by
        linarith [Real.one_le_cosh (2 * h₁)]
      have hden_ge : Real.exp (2 * |x|) / 2 ≤ Real.cosh (2 * x) + Real.cosh (2 * h₁) := by
        linarith [Real.cosh_pos (2 * h₁)]
      have hdiv : (1 + Real.cosh (2 * h₁)) / (Real.cosh (2 * x) + Real.cosh (2 * h₁)) ≤
          (2 * Real.exp (2 * h₁)) / (Real.exp (2 * |x|) / 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      refine hdiv.trans_eq ?_
      rw [div_div_eq_mul_div, show -2 * (|x| - h₁) = 2 * h₁ - 2 * |x| by ring, Real.exp_sub]
      ring
    have h2 : 4 * Real.exp (-2 * (|x| - h₁)) ≤ 1 / (2 * M) := by
      have hexp : Real.exp (-2 * (|x| - h₁)) ≤ Real.exp (-Real.log (8 * M)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by linarith)] at hexp
      calc
        4 * Real.exp (-2 * (|x| - h₁)) ≤ 4 * (8 * M)⁻¹ := by linarith
        _ = 1 / (2 * M) := by field_simp [hM_pos.ne']; ring
    exact h1.trans h2
  refine ⟨z, hz_inj, ?_⟩
  rintro ⟨W₁, A₁, b₁, hrep⟩
  let A : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) ℝ :=
    Matrix.of fun j m ↦ innerSum γ₁ h₁ (z m) (z j)
  let C : Matrix (Fin (2 * d)) (Fin (2 * d + 1)) ℝ :=
    Matrix.of fun s m ↦ Real.tanh ((A₁.mulVec (z m) + b₁) s)
  have hfac : A = W₁ * C := by
    ext j m
    have hjm := congr_fun (hrep (z m)) j
    rw [Matrix.mul_apply]
    simpa [A, C, neuralLayer_apply, Matrix.mulVec, dotProduct] using hjm.symm
  have hnot_inj : ¬ Function.Injective C.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  have hker : ∃ v : Fin (2 * d + 1) → ℝ, v ≠ 0 ∧ C.mulVec v = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact hall v hv0 (by simpa [Matrix.mulVecLin_apply] using hv)
  obtain ⟨v, hv0, hCv⟩ := hker
  have hAv : A.mulVec v = 0 := by
    rw [hfac, ← Matrix.mulVec_mulVec, hCv, Matrix.mulVec_zero]
  have hquad0 : dotProduct v (A.mulVec v) = 0 := by
    rw [hAv, dotProduct_zero]
  let E : Fin (2 * d + 1) → Fin (2 * d + 1) → ℝ :=
    fun j m ↦ if j = m then 0 else g0 (γ₁ * (((m : ℝ) - (j : ℝ)) * R)) h₁
  have hA_split : ∀ j m : Fin (2 * d + 1),
      A j m = (if j = m then (1 : ℝ) else 0) + ((d : ℝ) - 1) + E j m := by
    intro j m
    dsimp only [A, E]
    rw [Matrix.of_apply, innerSum_def]
    let i0 : Fin d := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0, g0 (γ₁ * (z m i - z j i)) h₁ = (d : ℝ) - 1 := by
      have hterm : ∀ i ∈ Finset.univ.erase i0, g0 (γ₁ * (z m i - z j i)) h₁ = 1 := by
        intro i hi
        have hne : i.val ≠ 0 := by
          intro h0
          exact (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        simp only [z, hne, ↓reduceIte, sub_self, mul_zero, g0_zero_left hh₁.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hd, Nat.cast_one]
    rw [hrest]
    by_cases hjm : j = m
    · subst hjm
      simp [z, i0, g0_zero_left hh₁.ne']
    · simp only [hjm, ↓reduceIte, z, i0]
      have : γ₁ * ((m : ℝ) * R - (j : ℝ) * R) = γ₁ * (((m : ℝ) - (j : ℝ)) * R) := by ring
      rw [this]
      ring
  have hE_bound : ∀ j m : Fin (2 * d + 1), 0 ≤ E j m ∧ E j m ≤ 1 / (2 * M) := by
    intro j m
    dsimp only [E]
    split_ifs with hjm
    · exact ⟨le_refl 0, by positivity⟩
    · refine ⟨(g0_pos hh₁ _).le, hg0_small ?_⟩
      have hne_nat : (m : ℕ) ≠ (j : ℕ) := fun h ↦ hjm (Fin.ext h.symm)
      have hdiff_ge : (1 : ℝ) ≤ |(m : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : (m : ℕ) + 1 ≤ (j : ℕ) := hlt
          have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
          rw [abs_of_neg (by linarith)]
          linarith
        · have : (j : ℕ) + 1 ≤ (m : ℕ) := hgt
          have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
          rw [abs_of_pos (by linarith)]
          linarith
      rw [abs_mul, abs_mul, abs_of_pos hγ₁, abs_of_pos hR_pos]
      calc
        γ₁ * R = γ₁ * (1 * R) := by ring
        _ ≤ γ₁ * (|(m : ℝ) - (j : ℝ)| * R) := by gcongr
  let S : ℝ := ∑ j : Fin (2 * d + 1), (v j) ^ 2
  have hS_pos : 0 < S := by
    have hex : ∃ j₀ : Fin (2 * d + 1), v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀))
  have hquad_expand : dotProduct v (A.mulVec v) =
      S + ((d : ℝ) - 1) * (∑ j : Fin (2 * d + 1), v j) ^ 2 +
        ∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1), v j * E j m * v m := by
    simp only [dotProduct, Matrix.mulVec, hA_split, Finset.mul_sum]
    have h1 : ∀ j : Fin (2 * d + 1),
        ∑ m : Fin (2 * d + 1),
          v j * (((if j = m then (1 : ℝ) else 0) + ((d : ℝ) - 1) + E j m) * v m) =
        (v j) ^ 2 + ((d : ℝ) - 1) * (v j * ∑ m : Fin (2 * d + 1), v m) +
          ∑ m : Fin (2 * d + 1), v j * E j m * v m := by
      intro j
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      have ha :
          ∑ m : Fin (2 * d + 1), v j * ((if j = m then (1 : ℝ) else 0) * v m) = (v j) ^ 2 := by
        have hite : ∀ m : Fin (2 * d + 1),
            v j * ((if j = m then (1 : ℝ) else 0) * v m) =
              if j = m then (v j) ^ 2 else 0 := fun m ↦ by split_ifs with h <;> simp [h, sq]
        simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hb : ∑ m : Fin (2 * d + 1), v j * (((d : ℝ) - 1) * v m) =
          ((d : ℝ) - 1) * (v j * ∑ m : Fin (2 * d + 1), v m) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have hc : ∑ m : Fin (2 * d + 1), v j * (E j m * v m) =
          ∑ m : Fin (2 * d + 1), v j * E j m * v m :=
        Finset.sum_congr rfl fun m _ ↦ by ring
      rw [ha, hb, hc]
    simp_rw [h1, Finset.sum_add_distrib]
    have hsq : ∑ j : Fin (2 * d + 1), ((d : ℝ) - 1) * (v j * ∑ m : Fin (2 * d + 1), v m) =
        ((d : ℝ) - 1) * (∑ j : Fin (2 * d + 1), v j) ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hsq]
  have hE_sum_bound :
      |∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1), v j * E j m * v m| ≤ (1 / 2 : ℝ) * S := by
    calc
      |∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1), v j * E j m * v m|
        ≤ ∑ j : Fin (2 * d + 1), |∑ m : Fin (2 * d + 1), v j * E j m * v m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1), |v j * E j m * v m| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1),
            (1 / (2 * M)) * (((v j) ^ 2 + (v m) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          have hEjm := hE_bound j m
          have hab : |v j| * |v m| ≤ ((v j) ^ 2 + (v m) ^ 2) / 2 := by
            have := sq_nonneg (|v j| - |v m|)
            have hsq1 : |v j| ^ 2 = (v j) ^ 2 := sq_abs (v j)
            have hsq2 : |v m| ^ 2 = (v m) ^ 2 := sq_abs (v m)
            nlinarith
          rw [abs_mul, abs_mul, abs_of_nonneg hEjm.1, mul_comm |v j| (E j m), mul_assoc]
          exact mul_le_mul hEjm.2 hab (by positivity) (by positivity)
      _ = (1 / (2 * M)) *
            ∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1), (((v j) ^ 2 + (v m) ^ 2) / 2) := by
          simp_rw [← Finset.mul_sum]
      _ = (1 / (2 * M)) * (M * S) := by
          congr 1
          have hcard : (Fintype.card (Fin (2 * d + 1)) : ℝ) = M := by
            simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_one, M]
          have hinner : ∀ j : Fin (2 * d + 1),
              ∑ m : Fin (2 * d + 1), (((v j) ^ 2 + (v m) ^ 2) / 2) =
                (M * (v j) ^ 2 + S) / 2 := by
            intro j
            simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, hcard]
            ring
          simp_rw [hinner, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          dsimp only [S]
          ring
      _ = (1 / 2 : ℝ) * S := by field_simp [hM_pos.ne']
  have hd_sub_nn : 0 ≤ ((d : ℝ) - 1) * (∑ j : Fin (2 * d + 1), v j) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hneg_bound : -(1 / 2 : ℝ) * S ≤
      ∑ j : Fin (2 * d + 1), ∑ m : Fin (2 * d + 1), v j * E j m * v m := by
    have := (abs_le.mp hE_sum_bound).1
    linarith
  linarith

private lemma hasDerivAt_shifted_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) * |s - 1 / 2|) (2 * |t - 1 / 2|) t := by
  rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ (s - 1 / 2) * |s - 1 / 2|) =ᶠ[nhds t]
        fun s ↦ -((s - 1 / 2) ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [abs_of_neg (sub_neg.mpr hs)]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -((s - 1 / 2) ^ 2)) (-(2 * (t - 1 / 2))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
        simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).fun_pow 2
      exact h1.fun_neg
    have hval : -(2 * (t - 1 / 2)) = 2 * |t - 1 / 2| := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    exact (hval ▸ hd).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hfun : (fun h : ℝ ↦ h⁻¹ • (((1 / 2 + h) - 1 / 2) * |(1 / 2 + h) - 1 / 2| -
        ((1 / 2 - 1 / 2) * |1 / 2 - 1 / 2|))) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ] fun h ↦ |h| := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
      simp only [smul_eq_mul, add_sub_cancel_left, sub_self, abs_zero, mul_zero, sub_zero]
      field_simp [hh]
    have hlim : Filter.Tendsto (fun h : ℝ ↦ |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_self, abs_zero, mul_zero] using hlim.congr' hfun.symm
  · have hev : (fun s : ℝ ↦ (s - 1 / 2) * |s - 1 / 2|) =ᶠ[nhds t]
        fun s ↦ (s - 1 / 2) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [abs_of_pos (sub_pos.mpr hs)]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).fun_pow 2
    have hval : 2 * (t - 1 / 2) = 2 * |t - 1 / 2| := by
      rw [abs_of_pos (sub_pos.mpr hgt)]
    exact (hval ▸ hd).congr_of_eventuallyEq hev

/-- Counterexample showing that a merely $C^1$ (non-$C^2$) trajectory does not yield $C^1$
controls $w(t)$: for $N = 1, d = 3, L = 0, T = 1$ and the $C^1$ trajectory
$y^{\mathrm{desi}, 0}(t) = ((t - 1/2)|t - 1/2|, 0, 0)$, the collocation weight
$w^0_0(t) = 2 |t - 1/2|$ is not differentiable at $t = 1/2 \in (0, 1)$, so $t \mapsto W^{(2)}(t)$
fails to be differentiable at $t = 1/2$. -/
theorem exists_contDiff1_traj_weights_not_differentiable {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    ∃ yDesi : Fin 1 → ℝ → Fin 3 → ℝ,
      (∀ j, ContDiff ℝ 1 (yDesi j)) ∧
      ¬ DifferentiableAt ℝ
        (fun t ↦ timeVaryingWeights 0 γ₁ h₁ γ₂ h₂ yDesi t 0 0) (1 / 2) := by
  let yDesi : Fin 1 → ℝ → Fin 3 → ℝ := fun _ t ↦ ![(t - 1 / 2) * |t - 1 / 2|, 0, 0]
  have hderiv : ∀ t, HasDerivAt (yDesi 0) ![2 * |t - 1 / 2|, 0, 0] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [yDesi] using hasDerivAt_shifted_mul_abs t
    · simpa [yDesi] using hasDerivAt_const t (0 : ℝ)
    · simpa [yDesi] using hasDerivAt_const t (0 : ℝ)
  have hC1 : ∀ j : Fin 1, ContDiff ℝ 1 (yDesi j) := by
    intro j
    fin_cases j
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
    have hdeq : deriv (yDesi 0) = fun t ↦ ![2 * |t - 1 / 2|, 0, 0] :=
      funext fun t ↦ (hderiv t).deriv
    rw [hdeq]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun t : ℝ ↦ 2 * |t - 1 / 2|)
      fun_prop
    · exact continuous_const
    · exact continuous_const
  refine ⟨yDesi, hC1, ?_⟩
  have hw_eq : (fun t ↦ timeVaryingWeights 0 γ₁ h₁ γ₂ h₂ yDesi t 0 0) =
      fun t ↦ 2 * |t - 1 / 2| := by
    ext t
    have hP1 : interpolationMatrix γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) = 1 := by
      ext r c
      fin_cases r; fin_cases c
      change interpolationMatrix γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) 0 0 = 1
      exact interpolationMatrix_diag hh₁ hh₂ (fun j ↦ yDesi j t) 0
    rw [timeVaryingWeights_def, interpolationWeights_apply, hP1, inv_one,
      Matrix.one_mulVec, timeVaryingForcing_def, LinearMap.zero_apply, sub_zero,
      (hderiv t).deriv]
    rfl
  rw [hw_eq]
  intro hdiff
  have hL := hdiff.hasDerivAt
  have hR : HasDerivWithinAt (fun t : ℝ ↦ 2 * |t - 1 / 2|) 2 (Set.Ici (1 / 2)) (1 / 2) := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ 2 * (t - 1 / 2)) 2 (Set.Ici (1 / 2)) (1 / 2) := by
      simpa using
        (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul 2).hasDerivWithinAt
    refine hlin.congr (fun s hs ↦ ?_) (by simp)
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  have hL_side : HasDerivWithinAt (fun t : ℝ ↦ 2 * |t - 1 / 2|) (-2) (Set.Iic (1 / 2)) (1 / 2) := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ -2 * (t - 1 / 2)) (-2) (Set.Iic (1 / 2)) (1 / 2) := by
      simpa using
        (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul (-2)).hasDerivWithinAt
    refine hlin.congr (fun s hs ↦ ?_) (by simp)
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    ring
  have h2 : deriv (fun t : ℝ ↦ 2 * |t - 1 / 2|) (1 / 2) = 2 :=
    (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hL.hasDerivWithinAt hR
  have hm2 : deriv (fun t : ℝ ↦ 2 * |t - 1 / 2|) (1 / 2) = -2 :=
    (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hL.hasDerivWithinAt hL_side
  linarith

/-! ### Part 3: Concrete intended-domain non-vacuity witness ($d = 3, N = 3, L \neq 0$) -/

/-- Nontrivial linear drift operator $L(x_0, x_1, x_2) = (x_1, -x_0, 2 x_2)$ on
$\mathrm{Fin}\, 3 \to \mathbb{R}$. -/
def witnessDriftOp : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 1, -x 0, 2 * x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
    ring

/-- Concrete $\ell_1$ seminorm on the depth-$2$ control parameter space
$((W^{(1)}, W^{(2)}), h_1, h_2, \gamma_1, \gamma_2)$ for $N = 3, d = 3$. -/
noncomputable def witnessControlSeminorm :
    Seminorm ℝ
      ((Matrix (Fin 3) (Fin (2 * 3 * 3)) ℝ × Matrix (Fin 3) (Fin (2 * 3)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ) :=
  Seminorm.of
    (fun q ↦ (∑ i : Fin 3, ∑ j : Fin (2 * 3 * 3), |q.1.1 i j|) +
      (∑ i : Fin 3, ∑ j : Fin (2 * 3), |q.1.2 i j|) +
      |q.2.1| + |q.2.2.1| + |q.2.2.2.1| + |q.2.2.2.2|)
    (fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply]
      have hW1 : (∑ i : Fin 3, ∑ j : Fin (2 * 3 * 3), |x.1.1 i j + y.1.1 i j|) ≤
          (∑ i : Fin 3, ∑ j : Fin (2 * 3 * 3), |x.1.1 i j|) +
            (∑ i : Fin 3, ∑ j : Fin (2 * 3 * 3), |y.1.1 i j|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      have hW2 : (∑ i : Fin 3, ∑ j : Fin (2 * 3), |x.1.2 i j + y.1.2 i j|) ≤
          (∑ i : Fin 3, ∑ j : Fin (2 * 3), |x.1.2 i j|) +
            (∑ i : Fin 3, ∑ j : Fin (2 * 3), |y.1.2 i j|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      linarith [abs_add_le x.2.1 y.2.1, abs_add_le x.2.2.1 y.2.2.1,
        abs_add_le x.2.2.2.1 y.2.2.2.1, abs_add_le x.2.2.2.2 y.2.2.2.2])
    (fun a x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, abs_mul,
        Real.norm_eq_abs, ← Finset.mul_sum]
      ring)

/-- Asymmetric target configuration in $\mathbb{R}^3$ for the $d = 3, N = 3$ controllability
witness. -/
def witnessTargets : Fin 3 → Fin 3 → ℝ
  | 0 => ![2, -1, 0]
  | 1 => ![0, 3, 1]
  | 2 => ![-1, 1, 4]

/-- Concrete intended-domain non-vacuity witness for exact ensemble controllability in dimension
$d = 3$ with $N = 3$, $T = 1$, nonzero drift `witnessDriftOp ≠ 0`, non-collinear initial states
`threeNoncollinearNodes`, asymmetric target states `witnessTargets`, and genuine $\ell_1$ control
seminorm `witnessControlSeminorm`, linking all positive kernel parameters and layer matrices to
the kernel-sum feedback vector field `timeVaryingField`. -/
theorem exists_exact_ensemble_control_witness_dim3 :
    witnessDriftOp ≠ 0 ∧
    Function.Injective threeNoncollinearNodes ∧
    Function.Injective witnessTargets ∧
    ∃ (yDesi : Fin 3 → ℝ → Fin 3 → ℝ) (C₃ γ₁ h₁ γ₂ h₂ : ℝ)
      (W₁ : Matrix (Fin 3) (Fin (2 * 3 * 3)) ℝ)
      (A₁ : Matrix (Fin (2 * 3 * 3)) (Fin 3) ℝ)
      (b₁ : ℝ → Fin (2 * 3 * 3) → ℝ)
      (W₂ : ℝ → Matrix (Fin 3) (Fin (2 * 3)) ℝ)
      (A₂ : Matrix (Fin (2 * 3)) (Fin 3) ℝ)
      (b₂ : Fin (2 * 3) → ℝ),
      (∀ j, yDesi j 0 = threeNoncollinearNodes j) ∧
      (∀ j, yDesi j 1 = witnessTargets j) ∧
      0 < C₃ ∧ 0 < γ₁ ∧ 0 < h₁ ∧ 0 < γ₂ ∧ 0 < h₂ ∧
      ContDiffOn ℝ 1 W₂ (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 b₁ (Set.Icc 0 1) ∧
      let F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t y ↦
        (NeuralArch.cons W₁ A₁ (b₁ t) (NeuralArch.single (W₂ t) A₂ b₂)).eval Real.tanh y
      (∀ t y, F t y = timeVaryingField witnessDriftOp γ₁ h₁ γ₂ h₂ yDesi t y) ∧
      (∀ j : Fin 3, IsNeuralODESolution witnessDriftOp F 1 (yDesi j)) ∧
      (∀ j : Fin 3, ∀ y : ℝ → Fin 3 → ℝ,
        IsNeuralODESolution witnessDriftOp F 1 y →
        y 0 = threeNoncollinearNodes j → y 1 = witnessTargets j) ∧
      (∀ t ∈ Set.Icc 0 1,
        witnessControlSeminorm ((W₁, W₂ t), h₁, h₂, γ₁, γ₂) ≤
          C₃ * (1 + ensembleC1Norm 1 yDesi)) := by
  have hL_ne : witnessDriftOp ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) ↦ f ![1, 0, 0]) h0) 1
    simp [witnessDriftOp] at this
  have hy₀_inj : Function.Injective threeNoncollinearNodes :=
    threeNoncollinearNodes_injective_and_noncollinear.1
  have hyT_inj : Function.Injective witnessTargets := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · rfl
    · have := congr_fun hjk 0; simp [witnessTargets] at this
    · have := congr_fun hjk 0; simp [witnessTargets] at this; norm_num at this
    · have := congr_fun hjk 0; simp [witnessTargets] at this
    · rfl
    · have := congr_fun hjk 0; simp [witnessTargets] at this
    · have := congr_fun hjk 0; simp [witnessTargets] at this; norm_num at this
    · have := congr_fun hjk 0; simp [witnessTargets] at this
    · rfl
  obtain ⟨yDesi, C₃, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    -, h0, h1, -, hC₃, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol, huniq, hapriori⟩ :=
    exact_ensemble_controllability_dim_ge_three (by decide : 3 ≤ 3) witnessDriftOp zero_lt_one
      hy₀_inj hyT_inj witnessControlSeminorm
  exact ⟨hL_ne, hy₀_inj, hyT_inj, yDesi, C₃, γ₁, h₁, γ₂, h₂, W₁, A₁, b₁, W₂, A₂, b₂,
    h0, h1, hC₃, hγ₁, hh₁, hγ₂, hh₂, hW2_C1, hb1_C1, hFeq, hsol, huniq, hapriori⟩

end Papers.arxiv_2607_21112
