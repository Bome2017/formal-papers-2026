module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Dokania, Yashwanth Kumar Nakka,
   "Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through
   Terminal CBF Constraint in Safety-Critical Control", arXiv:2605.05575 (v1),
   https://arxiv.org/abs/2605.05575. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05575.InvarianceAndCBF

/-!
# MPC-MCI Formulation, Recursive Feasibility, Safety Guarantee, and Reachability Enhancement

Formalizes Section IV of Tanmay Dokania and Yashwanth Kumar Nakka,
*Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through
Terminal CBF Constraint in Safety-Critical Control* (`arXiv:2605.05575v1`):

1. **MPC-MCI optimization problem (Problem 4)**: trajectory validity predicate
   `IsMPCMCIValidTrajectory`, feasibility predicate `IsMCMCIFeasible`, feasible state set
   `feasibleSetMPCMCI`, and optimal cost-to-go `mpcMCIOptimalCost`.
2. **Shifted and concatenated control policies**: one-step warm-start shifted control policy
   `shiftControl` (Eq. (25)) and infinite-horizon concatenated policy `concatControl` (Eq. (27))
   with exact flow rollout identities.
3. **Initial and recursive feasibility (Lemma 1 and Corollary 0.1)**:
   - Case 1 (`isMCMCIFeasible_of_mem_safeSet`): initial feasibility at $t = 0$ for any
     $\mathbf{x}_0 \in \mathcal{X}_{\mathrm{safe}}$.
   - Case 2 (`isMPCMCIValidTrajectory_shiftControl`, `isMCMCIFeasible_step`): constructive
     one-step recursive feasibility $t \mapsto t + 1$ using `shiftControl`.
   - Closed-loop receding-horizon execution (`IsRecedingHorizonClosedLoop`), full induction from
     $\mathbf{x}_0 \in \mathcal{X}_{\mathrm{safe}}$
     (`exists_recedingHorizonClosedLoop_of_mem_safeSet`), and Corollary 0.1 from initial
     feasibility at $t = 0$ (`exists_recedingHorizonClosedLoop_of_feasible_zero`).
4. **Infinite-horizon safety guarantee (Lemma 2)**: proof that any feasible state — and therefore
   every closed-loop state $\mathbf{x}_t$ ($t \in \mathbb{N}$) — lies in the maximal controlled
   invariant safe subset $\mathcal{X}_{\mathrm{safe}}^*$ (`mem_maximalSafeSet_of_isMCMCIFeasible`,
   `closedLoop_mem_maximalSafeSet`).
5. **One-step reachability and Reachability Enhancement (Theorem 1)**:
   one-step reachable sets $\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}}(\mathbf{x}_0)$
   (`reachableSetNMPC`, Eq. (29)) and $\mathcal{R}_N^{\mathrm{MPC-MCI}}(\mathbf{x}_0)$
   (`reachableSetMPCMCI`, Eq. (33) / predicted-state distance formulation, and
   `reachableSetMPCMCIInit`, Eq. (30) literal $0 \le i < N$ formulation), proof of
   $\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}} = \mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}} =
   \mathcal{R}_1^{\mathrm{MPC-MCI}}$ and
   $\mathcal{R}_N^{\mathrm{MPC-MCI}} \subseteq \mathcal{R}_{N+1}^{\mathrm{MPC-MCI}}$,
   dominance $\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}} \subseteq \mathcal{R}_N^{\mathrm{MPC-MCI}}$
   (Remark 2), and monotone expansion of the MPC-MCI feasible state set with prediction horizon $N$.

## Main declarations

- `Papers.arxiv_2605_05575.IsMPCMCIValidTrajectory`,
  `Papers.arxiv_2605_05575.IsMCMCIFeasible`,
  `Papers.arxiv_2605_05575.feasibleSetMPCMCI`,
  `Papers.arxiv_2605_05575.mpcMCIOptimalCost`.
- `Papers.arxiv_2605_05575.shiftControl`, `Papers.arxiv_2605_05575.flow_shiftControl_le`,
  `Papers.arxiv_2605_05575.flow_shiftControl_terminal`,
  `Papers.arxiv_2605_05575.concatControl`, `Papers.arxiv_2605_05575.flow_concatControl_le`,
  `Papers.arxiv_2605_05575.flow_concatControl_add`.
- `Papers.arxiv_2605_05575.isMCMCIFeasible_of_mem_safeSet`,
  `Papers.arxiv_2605_05575.isMPCMCIValidTrajectory_shiftControl`,
  `Papers.arxiv_2605_05575.isMCMCIFeasible_step`,
  `Papers.arxiv_2605_05575.IsRecedingHorizonClosedLoop`,
  `Papers.arxiv_2605_05575.exists_recedingHorizonClosedLoop_of_mem_safeSet`,
  `Papers.arxiv_2605_05575.exists_recedingHorizonClosedLoop_of_feasible_zero`.
- `Papers.arxiv_2605_05575.mem_maximalSafeSet_of_isMCMCIFeasible`,
  `Papers.arxiv_2605_05575.closedLoop_mem_maximalSafeSet`,
  `Papers.arxiv_2605_05575.closedLoop_mem_maximalSafeSet_of_mem_safeSet`.
- `Papers.arxiv_2605_05575.reachableSetNMPC`,
  `Papers.arxiv_2605_05575.reachableSetMPCMCI`,
  `Papers.arxiv_2605_05575.reachableSetMPCMCIInit`,
  `Papers.arxiv_2605_05575.reachableSetNMPC_eq_one_one`,
  `Papers.arxiv_2605_05575.reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one`,
  `Papers.arxiv_2605_05575.reachableSetNMPC_one_one_eq_reachableSetMPCMCIInit_one`,
  `Papers.arxiv_2605_05575.reachableSetMPCMCI_subset_succ`,
  `Papers.arxiv_2605_05575.reachableSetMPCMCIInit_subset_succ`,
  `Papers.arxiv_2605_05575.reachability_enhancement`,
  `Papers.arxiv_2605_05575.reachableSetNMPC_subset_reachableSetMPCMCI`,
  `Papers.arxiv_2605_05575.feasibleSetMPCMCI_mono`.

## Source correspondence

In `main.tex` (`arXiv:2605.05575v1`, Section IV):
- Problem 4, Eqs. (22)–(24) (lines 362–371): `IsMPCMCIValidTrajectory`, `IsMCMCIFeasible`,
  `feasibleSetMPCMCI`, `mpcMCIOptimalCost`.
- Lemma 1 and Eq. (25) (lines 380–413): `shiftControl`, `flow_shiftControl_le`,
  `flow_shiftControl_terminal`, `isMCMCIFeasible_of_mem_safeSet`,
  `isMPCMCIValidTrajectory_shiftControl`, `isMCMCIFeasible_step`,
  `IsRecedingHorizonClosedLoop`, `exists_recedingHorizonClosedLoop_of_mem_safeSet`.
- Corollary 0.1 (lines 415–417): `exists_recedingHorizonClosedLoop_of_feasible_zero`.
- Lemma 2 (Safety Guarantee) and Eqs. (26)–(28) (lines 419–444): `concatControl`,
  `flow_concatControl_le`, `flow_concatControl_add`, `mem_maximalSafeSet_of_isMCMCIFeasible`,
  `closedLoop_mem_maximalSafeSet`, `closedLoop_mem_maximalSafeSet_of_mem_safeSet`.
- Eqs. (29)–(30), Theorem 1 (Eqs. (31a)–(31c)), Eqs. (32)–(34), Remark 2, and lines 446–520:
  `reachableSetNMPC`, `reachableSetMPCMCI`, `reachableSetMPCMCIInit`,
  `reachableSetNMPC_eq_one_one`, `reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one`,
  `reachableSetNMPC_one_one_eq_reachableSetMPCMCIInit_one`,
  `reachableSetMPCMCI_subset_succ`, `reachableSetMPCMCIInit_subset_succ`,
  `reachability_enhancement`, `reachableSetNMPC_subset_reachableSetMPCMCI`,
  `isMCMCIFeasible_iff_reachableSetMPCMCIInit_nonempty`, `feasibleSetMPCMCI_mono`.
  See `Papers/arxiv_2605_05575/README.md` (`Formalization Notes`) for details on the indexing
  comparison between Eq. (30) and Eq. (33).
-/

@[expose] public section

namespace Papers.arxiv_2605_05575

/-! ### Section IV: MPC-MCI formulation (Problem 4) -/

section MPCMCIFormulation
variable {X U : Type*}

/-- A control trajectory $\pi : \mathbb{N} \to U$ is valid for the MPC-MCI optimization problem
(Problem 4) of horizon $N$ from initial state $x_t$ if:
1. For all $k < N$, the predicted state $\phi_f^\pi(k, x_t) \in \mathcal{X}$, the input
   $\pi(k) \in \mathcal{U}$, and the signed distance constraint $d(\phi_f^\pi(k, x_t)) \ge 0$
   holds (Eq. (23)); and
2. The terminal state $\phi_f^\pi(N, x_t)$ lies in the known safe set
   $\mathcal{X}_{\mathrm{safe}} = \{x \in \mathcal{X} \mid h(x) \ge 0\}$ (Eq. (24)). -/
def IsMPCMCIValidTrajectory (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x_t : X) (π : ℕ → U) : Prop :=
  (∀ k < N, flow f π k x_t ∈ 𝕏 ∧ π k ∈ 𝕌 ∧ 0 ≤ d (flow f π k x_t)) ∧
    flow f π N x_t ∈ safeSet 𝕏 h

/-- Definitional characterization of `IsMPCMCIValidTrajectory`. -/
theorem isMPCMCIValidTrajectory_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x_t : X) (π : ℕ → U) :
    IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π =
      ((∀ k < N, flow f π k x_t ∈ 𝕏 ∧ π k ∈ 𝕌 ∧ 0 ≤ d (flow f π k x_t)) ∧
        flow f π N x_t ∈ safeSet 𝕏 h) := rfl

@[simp, grind =]
lemma isMPCMCIValidTrajectory_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} {x_t : X} {π : ℕ → U} :
    IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π ↔
      (∀ k < N, flow f π k x_t ∈ 𝕏 ∧ π k ∈ 𝕌 ∧ 0 ≤ d (flow f π k x_t)) ∧
        flow f π N x_t ∈ safeSet 𝕏 h := Iff.rfl

/-- Equivalence between `IsMPCMCIValidTrajectory` and `IsVanillaMPCFeasible` with terminal set
$\mathcal{X}_f = \mathcal{X}_{\mathrm{safe}}$ plus transient distance constraints
$d(\phi_f^\pi(k, x_t)) \ge 0$ for $k < N$. -/
theorem isMPCMCIValidTrajectory_iff_isVanillaMPCFeasible
    (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ) (N : ℕ) (x_t : X) (π : ℕ → U) :
    IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π ↔
      IsVanillaMPCFeasible f 𝕏 𝕌 (safeSet 𝕏 h) N x_t π ∧
        ∀ k < N, 0 ≤ d (flow f π k x_t) := by
  simp only [isMPCMCIValidTrajectory_iff, isVanillaMPCFeasible_iff]
  exact ⟨fun ⟨hstep, hterm⟩ ↦
      ⟨⟨fun k hk ↦ ⟨(hstep k hk).1, (hstep k hk).2.1⟩, hterm⟩, fun k hk ↦ (hstep k hk).2.2⟩,
    fun ⟨⟨hstep, hterm⟩, hd⟩ ↦
      ⟨fun k hk ↦ ⟨(hstep k hk).1, (hstep k hk).2, hd k hk⟩, hterm⟩⟩

/-- The MPC-MCI optimization problem (Problem 4) is feasible at state $x_t$ for horizon $N$ if
there exists a control trajectory $\pi : \mathbb{N} \to U$ satisfying
`IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π`. -/
def IsMCMCIFeasible (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x_t : X) : Prop :=
  ∃ π : ℕ → U, IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π

/-- Definitional characterization of `IsMCMCIFeasible`. -/
theorem isMCMCIFeasible_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x_t : X) :
    IsMCMCIFeasible f 𝕏 𝕌 h d N x_t =
      ∃ π : ℕ → U, IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π := rfl

@[simp, grind =]
lemma isMCMCIFeasible_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} {x_t : X} :
    IsMCMCIFeasible f 𝕏 𝕌 h d N x_t ↔
      ∃ π : ℕ → U, IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π := Iff.rfl

/-- Set of initial states $x_0 \in \mathcal{X}$ for which the MPC-MCI optimization problem
(Problem 4) with horizon $N$ is feasible. -/
def feasibleSetMPCMCI (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ) (N : ℕ) : Set X :=
  {x₀ ∈ 𝕏 | IsMCMCIFeasible f 𝕏 𝕌 h d N x₀}

/-- Definitional characterization of `feasibleSetMPCMCI`. -/
theorem feasibleSetMPCMCI_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ) (N : ℕ) :
    feasibleSetMPCMCI f 𝕏 𝕌 h d N = {x₀ ∈ 𝕏 | IsMCMCIFeasible f 𝕏 𝕌 h d N x₀} := rfl

@[simp, grind =]
lemma mem_feasibleSetMPCMCI_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} {x₀ : X} :
    x₀ ∈ feasibleSetMPCMCI f 𝕏 𝕌 h d N ↔
      x₀ ∈ 𝕏 ∧ IsMCMCIFeasible f 𝕏 𝕌 h d N x₀ := Iff.rfl

/-- Optimal cost-to-go $J_t^*(x_t)$ of the MPC-MCI problem (Problem 4), defined as the infimum of
`mpcObjective f p q N x_t` over all valid trajectories $\pi$. -/
noncomputable def mpcMCIOptimalCost (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (p : X → ℝ) (q : X → U → ℝ) (N : ℕ) (x_t : X) : ℝ :=
  sInf (mpcObjective f p q N x_t '' {π | IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π})

/-- Definitional characterization of `mpcMCIOptimalCost`. -/
theorem mpcMCIOptimalCost_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (p : X → ℝ) (q : X → U → ℝ) (N : ℕ) (x_t : X) :
    mpcMCIOptimalCost f 𝕏 𝕌 h d p q N x_t =
      sInf (mpcObjective f p q N x_t '' {π | IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π}) := rfl

/-- If the objective cost is bounded below on valid MPC-MCI trajectories, then the optimal
cost-to-go $J_t^*(x_t)$ is less than or equal to the cost of any valid trajectory $\pi$. -/
theorem mpcMCIOptimalCost_le {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {p : X → ℝ} {q : X → U → ℝ} {N : ℕ} {x_t : X} {π : ℕ → U}
    (hπ : IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π)
    (hbdd : BddBelow
      (mpcObjective f p q N x_t '' {π' | IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π'})) :
    mpcMCIOptimalCost f 𝕏 𝕌 h d p q N x_t ≤ mpcObjective f p q N x_t π :=
  csInf_le hbdd ⟨π, hπ, rfl⟩

end MPCMCIFormulation

/-! ### Shifted and concatenated control trajectories (Eqs. (25) and (27)) -/

section PolicyConstructions
variable {X U : Type*}

/-- Shifted warm-start control trajectory $\hat{\pi}$ of length $N$ (Eq. (25)):
$\hat{\pi}(t) = \pi^*(t + 1)$ for $t < N - 1$, and $\hat{\pi}(t) = \hat{u}$ for $t \ge N - 1$. -/
def shiftControl (N : ℕ) (π : ℕ → U) (u_hat : U) (t : ℕ) : U :=
  if t + 1 < N then π (t + 1) else u_hat

/-- Definitional characterization of `shiftControl`. -/
theorem shiftControl_def (N : ℕ) (π : ℕ → U) (u_hat : U) (t : ℕ) :
    shiftControl N π u_hat t = if t + 1 < N then π (t + 1) else u_hat := rfl

@[simp, grind =]
lemma shiftControl_of_lt {N : ℕ} (π : ℕ → U) (u_hat : U) {t : ℕ} (ht : t + 1 < N) :
    shiftControl N π u_hat t = π (t + 1) := by
  simp [shiftControl, ht]

@[simp, grind =]
lemma shiftControl_of_ge {N : ℕ} (π : ℕ → U) (u_hat : U) {t : ℕ} (ht : N ≤ t + 1) :
    shiftControl N π u_hat t = u_hat := by
  simp [shiftControl, not_lt.mpr ht]

/-- For $k + 1 \le N$, the flow from $f(x, \pi(0))$ under `shiftControl N π u_hat` at step $k$
equals $\phi_f^\pi(k + 1, x)$. -/
theorem flow_shiftControl_le (f : X → U → X) (N : ℕ) (π : ℕ → U) (u_hat : U) (x : X)
    {k : ℕ} (hk : k + 1 ≤ N) :
    flow f (shiftControl N π u_hat) k (f x (π 0)) = flow f π (k + 1) x := by
  rw [flow_succ_eq_shift]
  refine flow_congr fun j hj ↦ ?_
  exact shiftControl_of_lt π u_hat (Nat.add_lt_add_right hj 1 |>.trans_le hk)

/-- For $N \ge 1$, the terminal state at step $N$ from $f(x, \pi(0))$ under
`shiftControl N π u_hat` is $f(\phi_f^\pi(N, x), \hat{u})$. -/
theorem flow_shiftControl_terminal (f : X → U → X) {N : ℕ} (hN : 1 ≤ N)
    (π : ℕ → U) (u_hat : U) (x : X) :
    flow f (shiftControl N π u_hat) N (f x (π 0)) = f (flow f π N x) u_hat := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  rw [flow_succ, flow_shiftControl_le f (m + 1) π u_hat x le_rfl,
    shiftControl_of_ge π u_hat le_rfl]

/-- Infinite-horizon concatenated control policy $\hat{\pi}$ (Eq. (27)): follows the finite-horizon
control trajectory $\pi(t)$ for $t < N$, and the infinite-horizon invariant policy
$\pi^*(t - N)$ for $t \ge N$. -/
def concatControl (N : ℕ) (π π_star : ℕ → U) (t : ℕ) : U :=
  if t < N then π t else π_star (t - N)

/-- Definitional characterization of `concatControl`. -/
theorem concatControl_def (N : ℕ) (π π_star : ℕ → U) (t : ℕ) :
    concatControl N π π_star t = if t < N then π t else π_star (t - N) := rfl

@[simp, grind =]
lemma concatControl_of_lt {N : ℕ} (π π_star : ℕ → U) {t : ℕ} (ht : t < N) :
    concatControl N π π_star t = π t := by
  simp [concatControl, ht]

@[simp, grind =]
lemma concatControl_of_ge {N : ℕ} (π π_star : ℕ → U) {t : ℕ} (ht : N ≤ t) :
    concatControl N π π_star t = π_star (t - N) := by
  simp [concatControl, not_lt.mpr ht]

/-- For $k \le N$, the flow under `concatControl N π π_star` agrees with the flow under $\pi$. -/
theorem flow_concatControl_le (f : X → U → X) (N : ℕ) (π π_star : ℕ → U) (x : X)
    {k : ℕ} (hk : k ≤ N) :
    flow f (concatControl N π π_star) k x = flow f π k x :=
  flow_congr fun _ hj ↦ concatControl_of_lt π π_star (hj.trans_le hk)

/-- For any $m \in \mathbb{N}$, the flow under `concatControl N π π_star` at time $N + m$ equals
the flow under $\pi^*$ at time $m$ starting from the terminal state $\phi_f^\pi(N, x)$. -/
theorem flow_concatControl_add (f : X → U → X) (N : ℕ) (π π_star : ℕ → U) (x : X) (m : ℕ) :
    flow f (concatControl N π π_star) (N + m) x = flow f π_star m (flow f π N x) := by
  rw [flow_add, flow_concatControl_le f N π π_star x le_rfl]
  refine flow_congr fun j _ ↦ ?_
  rw [concatControl_of_ge π π_star (Nat.le_add_right N j), Nat.add_sub_cancel_left]

end PolicyConstructions

/-! ### Lemma 1, Corollary 0.1, and Lemma 2: Feasibility and Safety Guarantees -/

section FeasibilityAndSafety
variable {X U : Type*}

/-- **Initial feasibility at $t = 0$**: if $h$ is a discrete-time CBF compatible with $d$ and
$x_0 \in \mathcal{X}_{\mathrm{safe}}$, then the MPC-MCI optimization problem (Problem 4) is
feasible at $x_0$ for any horizon $N \in \mathbb{N}$. -/
theorem isMCMCIFeasible_of_mem_safeSet
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    (N : ℕ) {x₀ : X} (hx₀ : x₀ ∈ safeSet 𝕏 h) :
    IsMCMCIFeasible f 𝕏 𝕌 h d N x₀ := by
  rcases hcbf.isControlledInvariant_safeSet.exists_finite_policy N hx₀ with ⟨π, hπU, hπS⟩
  refine ⟨π, fun k hk ↦ ?_, hπS N le_rfl⟩
  have hkS : flow f π k x₀ ∈ safeSet 𝕏 h := hπS k hk.le
  exact ⟨hkS.1, hπU k hk, hcomp _ hkS.1 hkS.2⟩

/-- **Constructive warm-start step**: if $\pi^*$ is a valid MPC-MCI trajectory of horizon $N \ge 1$
from $x_t$ and $\hat{u} \in \mathcal{U}$ maps the terminal state
$x_f = \phi_f^{\pi^*}(N, x_t) \in \mathcal{X}_{\mathrm{safe}}$ into $\mathcal{X}_{\mathrm{safe}}$,
then the shifted trajectory `shiftControl N π_star u_hat` is a valid MPC-MCI trajectory of horizon
$N$ from the next state $x_{t+1} = f(x_t, \pi^*(0))$. -/
theorem isMPCMCIValidTrajectory_shiftControl
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcomp : IsCompatibleCBF 𝕏 h d) {N : ℕ} (hN : 1 ≤ N)
    {x_t : X} {π_star : ℕ → U}
    (hvalid : IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π_star)
    {u_hat : U} (hu : u_hat ∈ 𝕌)
    (hstep_f : f (flow f π_star N x_t) u_hat ∈ safeSet 𝕏 h) :
    IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N (f x_t (π_star 0)) (shiftControl N π_star u_hat) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [flow_shiftControl_le f N π_star u_hat x_t hk]
    by_cases hk1 : k + 1 < N
    · rcases hvalid.1 (k + 1) hk1 with ⟨hx, hu', hd⟩
      rw [shiftControl_of_lt π_star u_hat hk1]
      exact ⟨hx, hu', hd⟩
    · have hkN : k + 1 = N := Nat.le_antisymm hk (not_lt.mp hk1)
      rw [shiftControl_of_ge π_star u_hat hkN.ge, hkN]
      exact ⟨hvalid.2.1, hu, hcomp _ hvalid.2.1 hvalid.2.2⟩
  · rw [flow_shiftControl_terminal f hN π_star u_hat x_t]
    exact hstep_f

/-- **Recursive feasibility ($t \mapsto t + 1$)**: under a discrete-time CBF $h$ compatible with
$d$ and horizon $N \ge 1$, for any valid MPC-MCI trajectory $\pi^*$ at state $x_t$, Problem 4
remains feasible at the next state $x_{t+1} = f(x_t, \pi^*(0))$. -/
theorem isMCMCIFeasible_step
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) {x_t : X} {π_star : ℕ → U}
    (hvalid : IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N x_t π_star) :
    IsMCMCIFeasible f 𝕏 𝕌 h d N (f x_t (π_star 0)) := by
  rcases hcbf.isControlledInvariant_safeSet.2 (flow f π_star N x_t) hvalid.2 with ⟨u_hat, hu, hfu⟩
  exact ⟨shiftControl N π_star u_hat,
    isMPCMCIValidTrajectory_shiftControl hcomp hN hvalid hu hfu⟩

/-- Closed-loop receding-horizon MPC-MCI execution: a state sequence $x : \mathbb{N} \to X$ and a
family of horizon-$N$ plans $\pi_{\mathrm{cl}} : \mathbb{N} \to \mathbb{N} \to U$ such that at
every time step $t \in \mathbb{N}$, $\pi_{\mathrm{cl}}(t)$ is a valid MPC-MCI trajectory from
$x(t)$ and the system advances by applying the first element $\pi_{\mathrm{cl}}(t, 0)$, i.e.
$x(t + 1) = f(x(t), \pi_{\mathrm{cl}}(t, 0))$. -/
def IsRecedingHorizonClosedLoop (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x : ℕ → X) (π_cl : ℕ → ℕ → U) : Prop :=
  ∀ t, IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N (x t) (π_cl t) ∧ x (t + 1) = f (x t) (π_cl t 0)

/-- Definitional characterization of `IsRecedingHorizonClosedLoop`. -/
theorem isRecedingHorizonClosedLoop_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x : ℕ → X) (π_cl : ℕ → ℕ → U) :
    IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl =
      (∀ t, IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N (x t) (π_cl t) ∧
        x (t + 1) = f (x t) (π_cl t 0)) := rfl

@[simp, grind =]
lemma isRecedingHorizonClosedLoop_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} {x : ℕ → X} {π_cl : ℕ → ℕ → U} :
    IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl ↔
      ∀ t, IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N (x t) (π_cl t) ∧
        x (t + 1) = f (x t) (π_cl t 0) := Iff.rfl

/-- **Recursive feasibility from initial feasibility (Corollary 0.1)**: if the MPC-MCI problem
(Problem 4) with horizon $N \ge 1$ is feasible at $t = 0$ from $x_0$, then there exists a
closed-loop receding-horizon execution $(x, \pi_{\mathrm{cl}})$ with $x(0) = x_0$ such that
Problem 4 is feasible at $x(t)$ for all $t \in \mathbb{N}$ (and in particular for all $t > 0$). -/
theorem exists_recedingHorizonClosedLoop_of_feasible_zero
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) {x₀ : X} (hfeas₀ : IsMCMCIFeasible f 𝕏 𝕌 h d N x₀) :
    ∃ (x : ℕ → X) (π_cl : ℕ → ℕ → U),
      x 0 = x₀ ∧ IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl ∧
        ∀ t, IsMCMCIFeasible f 𝕏 𝕌 h d N (x t) := by
  classical
  rcases hfeas₀ with ⟨π₀, hπ₀⟩
  choose u_next hu_next hfu_next using hcbf.isControlledInvariant_safeSet.2
  let step :
      {p : X × (ℕ → U) // IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N p.1 p.2} →
        {p : X × (ℕ → U) // IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N p.1 p.2} :=
    fun ⟨⟨xt, πt⟩, hval⟩ ↦
      let xf := flow f πt N xt
      let u_hat := u_next xf hval.2
      ⟨⟨f xt (πt 0), shiftControl N πt u_hat⟩,
        isMPCMCIValidTrajectory_shiftControl hcomp hN hval
          (hu_next xf hval.2) (hfu_next xf hval.2)⟩
  let seq : ℕ → {p : X × (ℕ → U) // IsMPCMCIValidTrajectory f 𝕏 𝕌 h d N p.1 p.2} :=
    fun t ↦ Nat.rec ⟨⟨x₀, π₀⟩, hπ₀⟩ (fun _ s ↦ step s) t
  refine ⟨fun t ↦ (seq t).1.1, fun t ↦ (seq t).1.2, rfl, fun t ↦ ⟨(seq t).2, rfl⟩,
    fun t ↦ ⟨(seq t).1.2, (seq t).2⟩⟩

/-- **Initial and recursive feasibility from $\mathcal{X}_{\mathrm{safe}}$**: if $h$ is a
discrete-time CBF compatible with $d$, $N \ge 1$, and $x_0 \in \mathcal{X}_{\mathrm{safe}}$, then
Problem 4 is feasible at $t = 0$ and admits a closed-loop receding-horizon execution remaining
feasible for all $t \ge 0$. -/
theorem exists_recedingHorizonClosedLoop_of_mem_safeSet
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) {x₀ : X} (hx₀ : x₀ ∈ safeSet 𝕏 h) :
    IsMCMCIFeasible f 𝕏 𝕌 h d N x₀ ∧
      ∃ (x : ℕ → X) (π_cl : ℕ → ℕ → U),
        x 0 = x₀ ∧ IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl ∧
          ∀ t, IsMCMCIFeasible f 𝕏 𝕌 h d N (x t) := by
  have hfeas₀ := isMCMCIFeasible_of_mem_safeSet hcbf hcomp N hx₀
  exact ⟨hfeas₀, exists_recedingHorizonClosedLoop_of_feasible_zero hcbf hcomp hN hfeas₀⟩

/-- **Safety guarantee for any feasible state**: if $h$ is a discrete-time CBF compatible with $d$
and Problem 4 is feasible at state $x_t$ for horizon $N$, then
$x_t \in \mathcal{X}_{\mathrm{safe}}^*$, where $\mathcal{X}_{\mathrm{safe}}^*$ is the maximal
controlled invariant subset of $\mathcal{X} \setminus \mathcal{X}_{\mathrm{avoid}}$. -/
theorem mem_maximalSafeSet_of_isMCMCIFeasible
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} {x_t : X} (hfeas : IsMCMCIFeasible f 𝕏 𝕌 h d N x_t) :
    x_t ∈ maximalSafeSet f 𝕏 𝕌 d := by
  rcases hfeas with ⟨π, hstep, hterm⟩
  rcases hcbf.isControlledInvariant_safeSet.exists_infinite_policy hterm with
    ⟨π_star, hπ_starU, hπ_starS⟩
  rw [maximalSafeSet_def, mem_maximalControlledInvariantSubset_iff_exists_policy]
  refine ⟨concatControl N π π_star, fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hk : k < N
    · rw [concatControl_of_lt π π_star hk]
      exact (hstep k hk).2.1
    · rw [concatControl_of_ge π π_star (not_lt.mp hk)]
      exact hπ_starU (k - N)
  · rw [mem_diff_avoidSet_iff]
    by_cases hk : k < N
    · rw [flow_concatControl_le f N π π_star x_t hk.le]
      exact ⟨(hstep k hk).1, (hstep k hk).2.2⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
      rw [flow_concatControl_add f N π π_star x_t m]
      have hmS := hπ_starS m
      exact ⟨hmS.1, hcomp _ hmS.1 hmS.2⟩

/-- **Closed-loop safety guarantee**: along any closed-loop receding-horizon MPC-MCI execution
$(x, \pi_{\mathrm{cl}})$, every state $x(t)$ ($t \in \mathbb{N}$) lies in the maximal controlled
invariant safe subset $\mathcal{X}_{\mathrm{safe}}^*$ (and hence outside
$\mathcal{X}_{\mathrm{avoid}}$). -/
theorem closedLoop_mem_maximalSafeSet
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} {x : ℕ → X} {π_cl : ℕ → ℕ → U}
    (hcl : IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl) (t : ℕ) :
    x t ∈ maximalSafeSet f 𝕏 𝕌 d :=
  mem_maximalSafeSet_of_isMCMCIFeasible hcbf hcomp ⟨π_cl t, (hcl t).1⟩

/-- Combined initial feasibility, recursive feasibility, and infinite-horizon safety guarantee
from any initial state $x_0 \in \mathcal{X}_{\mathrm{safe}}$. -/
theorem closedLoop_mem_maximalSafeSet_of_mem_safeSet
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) {x₀ : X} (hx₀ : x₀ ∈ safeSet 𝕏 h) :
    ∃ (x : ℕ → X) (π_cl : ℕ → ℕ → U),
      x 0 = x₀ ∧ IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl ∧
        ∀ t, x t ∈ maximalSafeSet f 𝕏 𝕌 d := by
  rcases (exists_recedingHorizonClosedLoop_of_mem_safeSet hcbf hcomp hN hx₀).2 with
    ⟨x, π_cl, hx0, hcl, _⟩
  exact ⟨x, π_cl, hx0, hcl, closedLoop_mem_maximalSafeSet hcbf hcomp hcl⟩

end FeasibilityAndSafety

/-! ### Section IV.A: Theoretical Comparison of Reachability and Feasibility -/

section ReachabilityEnhancement
variable {X U : Type*}

/-- One-step reachable state set $\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}}(x_0)$ for NMPC-DCBF
with slack variables $\omega_k = 0$ (Eq. (29)): the set of next states $x_1 \in \mathcal{X}$
realized as $x_1 = \phi_f^\pi(1, x_0)$ under some control trajectory $\pi : \mathbb{N} \to U$ of
horizon $N$ such that $\pi(i) \in \mathcal{U}$ and $\phi_f^\pi(i + 1, x_0) \in \mathcal{X}$ for all
$i < N$, and $h(\phi_f^\pi(j + 1, x_0)) \ge 0$ for all $j < M$. -/
def reachableSetNMPC (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h : X → ℝ)
    (N M : ℕ) (x₀ : X) : Set X :=
  {x₁ ∈ 𝕏 | ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
    (∀ i < N, π i ∈ 𝕌 ∧ flow f π (i + 1) x₀ ∈ 𝕏) ∧
    ∀ j < M, 0 ≤ h (flow f π (j + 1) x₀)}

/-- Definitional characterization of `reachableSetNMPC`. -/
theorem reachableSetNMPC_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h : X → ℝ)
    (N M : ℕ) (x₀ : X) :
    reachableSetNMPC f 𝕏 𝕌 h N M x₀ =
      {x₁ ∈ 𝕏 | ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
        (∀ i < N, π i ∈ 𝕌 ∧ flow f π (i + 1) x₀ ∈ 𝕏) ∧
        ∀ j < M, 0 ≤ h (flow f π (j + 1) x₀)} := rfl

@[simp, grind =]
lemma mem_reachableSetNMPC_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h : X → ℝ}
    {N M : ℕ} {x₀ x₁ : X} :
    x₁ ∈ reachableSetNMPC f 𝕏 𝕌 h N M x₀ ↔
      x₁ ∈ 𝕏 ∧ ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
        (∀ i < N, π i ∈ 𝕌 ∧ flow f π (i + 1) x₀ ∈ 𝕏) ∧
        ∀ j < M, 0 ≤ h (flow f π (j + 1) x₀) := Iff.rfl

/-- Explicit single-step characterization of $\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(x_0)$
(Eq. (32)):
$\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(x_0) =
\{x_1 \in \mathcal{X} \mid \exists u_0 \in \mathcal{U},\ x_1 = f(x_0, u_0) \land h(x_1) \ge 0\}$. -/
theorem reachableSetNMPC_one_one_eq (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h : X → ℝ)
    (x₀ : X) :
    reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ =
      {x₁ ∈ 𝕏 | ∃ u₀ ∈ 𝕌, f x₀ u₀ = x₁ ∧ 0 ≤ h x₁} := by
  ext x₁
  simp only [mem_reachableSetNMPC_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx₁, π, hflow1, hstep, hcbf⟩ ↦ ?_, fun ⟨hx₁, u₀, hu₀, hfu₀, hh⟩ ↦ ?_⟩
  · have hu0 : π 0 ∈ 𝕌 := (hstep 0 Nat.zero_lt_one).1
    have hh1 : 0 ≤ h (flow f π 1 x₀) := hcbf 0 Nat.zero_lt_one
    rw [hflow1] at hh1
    exact ⟨hx₁, π 0, hu0, hflow1, hh1⟩
  · refine ⟨hx₁, fun _ ↦ u₀, hfu₀, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact ⟨hu₀, by simpa [hfu₀] using hx₁⟩
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      simpa [hfu₀] using hh

/-- One-step reachable state set $\mathcal{R}_N^{\mathrm{MPC-MCI}}(x_0)$ for MPC-MCI imposing
the distance constraint $d(\mathbf{x}_{i+1}) \ge 0$ on the predicted states ($i < N$) and the
terminal CBF constraint $h(\mathbf{x}_N) \ge 0$ (matching Eq. (33), line 469, and Appendix
line 651). -/
def reachableSetMPCMCI (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x₀ : X) : Set X :=
  {x₁ ∈ 𝕏 | ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
    (∀ i < N, π i ∈ 𝕌 ∧ flow f π (i + 1) x₀ ∈ 𝕏 ∧ 0 ≤ d (flow f π (i + 1) x₀)) ∧
    0 ≤ h (flow f π N x₀)}

/-- Definitional characterization of `reachableSetMPCMCI`. -/
theorem reachableSetMPCMCI_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x₀ : X) :
    reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ =
      {x₁ ∈ 𝕏 | ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
        (∀ i < N, π i ∈ 𝕌 ∧ flow f π (i + 1) x₀ ∈ 𝕏 ∧ 0 ≤ d (flow f π (i + 1) x₀)) ∧
        0 ≤ h (flow f π N x₀)} := rfl

@[simp, grind =]
lemma mem_reachableSetMPCMCI_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} {x₀ x₁ : X} :
    x₁ ∈ reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ ↔
      x₁ ∈ 𝕏 ∧ ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
        (∀ i < N, π i ∈ 𝕌 ∧ flow f π (i + 1) x₀ ∈ 𝕏 ∧ 0 ≤ d (flow f π (i + 1) x₀)) ∧
        0 ≤ h (flow f π N x₀) := Iff.rfl

/-- Explicit single-step characterization of $\mathcal{R}_1^{\mathrm{MPC-MCI}}(x_0)$ (Eq. (33)):
$\mathcal{R}_1^{\mathrm{MPC-MCI}}(x_0) =
\{x_1 \in \mathcal{X} \mid \exists u_0 \in \mathcal{U},\
x_1 = f(x_0, u_0) \land d(x_1) \ge 0 \land h(x_1) \ge 0\}$. -/
theorem reachableSetMPCMCI_one_eq (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (x₀ : X) :
    reachableSetMPCMCI f 𝕏 𝕌 h d 1 x₀ =
      {x₁ ∈ 𝕏 | ∃ u₀ ∈ 𝕌, f x₀ u₀ = x₁ ∧ 0 ≤ d x₁ ∧ 0 ≤ h x₁} := by
  ext x₁
  simp only [mem_reachableSetMPCMCI_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx₁, π, hflow1, hstep, hcbf⟩ ↦ ?_, fun ⟨hx₁, u₀, hu₀, hfu₀, hd, hh⟩ ↦ ?_⟩
  · rcases hstep 0 Nat.zero_lt_one with ⟨hu0, _, hd1⟩
    rw [hflow1] at hd1 hcbf
    exact ⟨hx₁, π 0, hu0, hflow1, hd1, hcbf⟩
  · refine ⟨hx₁, fun _ ↦ u₀, hfu₀, fun i hi ↦ ?_, by simpa [hfu₀] using hh⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨hu₀, by simpa [hfu₀] using hx₁, by simpa [hfu₀] using hd⟩

/-- Variant of the one-step reachable set $\mathcal{R}_N^{\mathrm{MPC-MCI, init}}(x_0)$ indexing
the distance constraint as $d(\mathbf{x}_i) \ge 0$ for $0 \le i < N$ (literal Eq. (30) including
$i = 0$). -/
def reachableSetMPCMCIInit (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x₀ : X) : Set X :=
  {x₁ ∈ 𝕏 | ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
    (∀ i < N, π i ∈ 𝕌 ∧ flow f π i x₀ ∈ 𝕏 ∧ 0 ≤ d (flow f π i x₀)) ∧
    flow f π N x₀ ∈ safeSet 𝕏 h}

/-- Definitional characterization of `reachableSetMPCMCIInit`. -/
theorem reachableSetMPCMCIInit_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h d : X → ℝ)
    (N : ℕ) (x₀ : X) :
    reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀ =
      {x₁ ∈ 𝕏 | ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
        (∀ i < N, π i ∈ 𝕌 ∧ flow f π i x₀ ∈ 𝕏 ∧ 0 ≤ d (flow f π i x₀)) ∧
        flow f π N x₀ ∈ safeSet 𝕏 h} := rfl

@[simp, grind =]
lemma mem_reachableSetMPCMCIInit_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} {x₀ x₁ : X} :
    x₁ ∈ reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀ ↔
      x₁ ∈ 𝕏 ∧ ∃ π : ℕ → U, flow f π 1 x₀ = x₁ ∧
        (∀ i < N, π i ∈ 𝕌 ∧ flow f π i x₀ ∈ 𝕏 ∧ 0 ≤ d (flow f π i x₀)) ∧
        flow f π N x₀ ∈ safeSet 𝕏 h := Iff.rfl

/-- Under compatibility $h \ge 0 \implies d \ge 0$, for any obstacle-free initial state
$x_0 \in \mathcal{X}$ with $d(x_0) \ge 0$ and horizon $N \ge 1$, the two one-step reachable set
definitions `reachableSetMPCMCIInit` and `reachableSetMPCMCI` coincide. -/
theorem reachableSetMPCMCIInit_eq_reachableSetMPCMCI
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcomp : IsCompatibleCBF 𝕏 h d) {N : ℕ} (hN : 1 ≤ N)
    {x₀ : X} (hx₀ : x₀ ∈ 𝕏) (hd₀ : 0 ≤ d x₀) :
    reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀ = reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ := by
  ext x₁
  simp only [mem_reachableSetMPCMCIInit_iff, mem_reachableSetMPCMCI_iff]
  refine ⟨fun ⟨hx₁, π, hflow1, hstep, hterm⟩ ↦ ⟨hx₁, π, hflow1, fun i hi ↦ ?_, hterm.2⟩,
    fun ⟨hx₁, π, hflow1, hstep, hterm⟩ ↦ ⟨hx₁, π, hflow1, fun i hi ↦ ?_, ?_⟩⟩
  · refine ⟨(hstep i hi).1, ?_⟩
    by_cases hi1 : i + 1 < N
    · exact ⟨(hstep (i + 1) hi1).2.1, (hstep (i + 1) hi1).2.2⟩
    · have hiN : i + 1 = N := Nat.le_antisymm hi (not_lt.mp hi1)
      rw [hiN]
      exact ⟨hterm.1, hcomp _ hterm.1 hterm.2⟩
  · refine ⟨(hstep i hi).1, ?_⟩
    cases i with
    | zero => exact ⟨hx₀, hd₀⟩
    | succ i =>
      have hi' : i < N := Nat.lt_of_succ_lt hi
      exact ⟨(hstep i hi').2.1, (hstep i hi').2.2⟩
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    exact ⟨(hstep m (Nat.lt_succ_self m)).2.1, hterm⟩

/-- **Reachability Enhancement Part 1 (Eq. (31a))**: for any discrete-time CBF $h$ and any horizons
$N \ge 1$ and $M \ge 1$, the NMPC-DCBF one-step reachable set is independent of $N$ and $M$:
$\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}}(x_0) = \mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(x_0)$. -/
theorem reachableSetNMPC_eq_one_one
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x₀ : X) :
    reachableSetNMPC f 𝕏 𝕌 h N M x₀ = reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ := by
  rw [reachableSetNMPC_one_one_eq]
  ext x₁
  simp only [mem_reachableSetNMPC_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx₁, π, hflow1, hstep, hbar⟩ ↦ ?_, fun ⟨hx₁, u₀, hu₀, hfu₀, hh₁⟩ ↦ ?_⟩
  · have hu0 : π 0 ∈ 𝕌 := (hstep 0 hN).1
    have hh1 : 0 ≤ h (flow f π 1 x₀) := hbar 0 hM
    rw [hflow1] at hh1
    exact ⟨hx₁, π 0, hu0, hflow1, hh1⟩
  · have hx₁_safe : x₁ ∈ safeSet 𝕏 h := ⟨hx₁, hh₁⟩
    rcases hcbf.isControlledInvariant_safeSet.exists_infinite_policy hx₁_safe with
      ⟨π_star, hπ_starU, hπ_starS⟩
    let π : ℕ → U := concatControl 1 (fun _ ↦ u₀) π_star
    have hflow_succ : ∀ k, flow f π (k + 1) x₀ = flow f π_star k x₁ := by
      intro k
      rw [Nat.add_comm k 1, flow_concatControl_add f 1 (fun _ ↦ u₀) π_star x₀ k]
      simp [hfu₀]
    refine ⟨hx₁, π, ?_, fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · simpa using hflow_succ 0
    · refine ⟨?_, ?_⟩
      · cases i with
        | zero => simp [π, hu₀]
        | succ i => simp [π, hπ_starU i]
      · rw [hflow_succ i]
        exact (hπ_starS i).1
    · rw [hflow_succ j]
      exact (hπ_starS j).2

/-- **Reachability Enhancement Part 2 (Eq. (31b))**: under compatibility $h \ge 0 \implies d \ge 0$,
$\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(x_0) = \mathcal{R}_1^{\mathrm{MPC-MCI}}(x_0)$. -/
theorem reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcomp : IsCompatibleCBF 𝕏 h d) (x₀ : X) :
    reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ = reachableSetMPCMCI f 𝕏 𝕌 h d 1 x₀ := by
  rw [reachableSetNMPC_one_one_eq, reachableSetMPCMCI_one_eq]
  ext x₁
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx₁, u₀, hu₀, hfu₀, hh₁⟩ ↦ ⟨hx₁, u₀, hu₀, hfu₀, hcomp x₁ hx₁ hh₁, hh₁⟩,
    fun ⟨hx₁, u₀, hu₀, hfu₀, _, hh₁⟩ ↦ ⟨hx₁, u₀, hu₀, hfu₀, hh₁⟩⟩

/-- Variant of Eq. (31b) for `reachableSetMPCMCIInit` when $x_0 \in \mathcal{X}$ and
$d(x_0) \ge 0$. -/
theorem reachableSetNMPC_one_one_eq_reachableSetMPCMCIInit_one
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcomp : IsCompatibleCBF 𝕏 h d) {x₀ : X} (hx₀ : x₀ ∈ 𝕏) (hd₀ : 0 ≤ d x₀) :
    reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ = reachableSetMPCMCIInit f 𝕏 𝕌 h d 1 x₀ := by
  rw [reachableSetMPCMCIInit_eq_reachableSetMPCMCI hcomp le_rfl hx₀ hd₀]
  exact reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one hcomp x₀

/-- Counterexample showing that if $d(x_0) < 0$, the literal $i = 0$ constraint in Eq. (30)
(`reachableSetMPCMCIInit`) makes $\mathcal{R}_1^{\mathrm{MPC-MCI, init}}(x_0) = \emptyset$,
which differs from $\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}(x_0)$ whenever $x_0$ can step into
$\mathcal{X}_{\mathrm{safe}}$ in one step. -/
theorem erratum_reachableSetMPCMCIInit_one_ne_of_dist_neg :
    let f : ℝ → ℝ → ℝ := fun x u ↦ x + u
    let 𝕏 : Set ℝ := Set.univ
    let 𝕌 : Set ℝ := Set.Icc (-2 : ℝ) 2
    let d : ℝ → ℝ := fun x ↦ x
    let h : ℝ → ℝ := fun x ↦ x - 1
    let x₀ : ℝ := -1 / 2
    IsDiscreteCBF f 𝕏 𝕌 h ∧
      IsCompatibleCBF 𝕏 h d ∧
      reachableSetMPCMCIInit f 𝕏 𝕌 h d 1 x₀ = ∅ ∧
      (1 : ℝ) ∈ reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ ∧
      reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ ≠ reachableSetMPCMCIInit f 𝕏 𝕌 h d 1 x₀ := by
  intro f 𝕏 𝕌 d h x₀
  have hcbf : IsDiscreteCBF f 𝕏 𝕌 h := by
    refine isDiscreteCBF_of_recovery_policy (fun _ ↦ 0)
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ trivial) (fun x _ ↦ ?_)
    simp [f, h]
  have hcomp : IsCompatibleCBF 𝕏 h d := by
    intro x _ hh
    simp only [h, d] at hh ⊢
    linarith
  have hemp : reachableSetMPCMCIInit f 𝕏 𝕌 h d 1 x₀ = ∅ := by
    ext x₁
    simp only [mem_reachableSetMPCMCIInit_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro _ π _ hstep _
    have hd0 : 0 ≤ d (flow f π 0 x₀) := (hstep 0 Nat.zero_lt_one).2.2
    simp only [flow_zero, d, x₀] at hd0
    linarith
  have hmem : (1 : ℝ) ∈ reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ := by
    rw [reachableSetNMPC_one_one_eq]
    refine ⟨trivial, 3 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp [f, x₀]; ring
    · simp [h]
  refine ⟨hcbf, hcomp, hemp, hmem, ?_⟩
  intro heq
  rw [heq, hemp] at hmem
  exact hmem

/-- **Reachability Enhancement Part 3 (Eq. (31c))**: under a discrete-time CBF $h$ compatible with
$d$, the MPC-MCI one-step reachable set expands monotonically with the prediction horizon $N \ge 1$:
$\mathcal{R}_N^{\mathrm{MPC-MCI}}(x_0) \subseteq \mathcal{R}_{N+1}^{\mathrm{MPC-MCI}}(x_0)$. -/
theorem reachableSetMPCMCI_subset_succ
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) (x₀ : X) :
    reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ ⊆ reachableSetMPCMCI f 𝕏 𝕌 h d (N + 1) x₀ := by
  intro x₁ ⟨hx₁, π, hflow1, hstep, hterm⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  have hterm_mem : flow f π (m + 1) x₀ ∈ safeSet 𝕏 h :=
    ⟨(hstep m (Nat.lt_succ_self m)).2.1, hterm⟩
  rcases hcbf.isControlledInvariant_safeSet.2 (flow f π (m + 1) x₀) hterm_mem with
    ⟨u_hat, hu_hat, hfu_hat⟩
  let π_hat : ℕ → U := concatControl (m + 1) π (fun _ ↦ u_hat)
  have hflow_le : ∀ k ≤ m + 1, flow f π_hat k x₀ = flow f π k x₀ :=
    fun k hk ↦ flow_concatControl_le f (m + 1) π (fun _ ↦ u_hat) x₀ hk
  have hflow_top : flow f π_hat (m + 1 + 1) x₀ = f (flow f π (m + 1) x₀) u_hat := by
    rw [flow_succ, hflow_le (m + 1) le_rfl]
    simp [π_hat]
  refine ⟨hx₁, π_hat, ?_, fun i hi ↦ ?_, ?_⟩
  · rw [hflow_le 1 (Nat.succ_le_succ (Nat.zero_le m)), hflow1]
  · by_cases hi_lt : i < m + 1
    · dsimp only [π_hat]
      rw [concatControl_of_lt π (fun _ ↦ u_hat) hi_lt,
        hflow_le (i + 1) (Nat.succ_le_of_lt hi_lt)]
      exact hstep i hi_lt
    · have hi_eq : i = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (not_lt.mp hi_lt)
      subst hi_eq
      dsimp only [π_hat]
      rw [concatControl_of_ge π (fun _ ↦ u_hat) le_rfl]
      rw [hflow_top]
      exact ⟨hu_hat, hfu_hat.1, hcomp _ hfu_hat.1 hfu_hat.2⟩
  · rw [hflow_top]
    exact hfu_hat.2

/-- Monotone horizon inclusion for `reachableSetMPCMCIInit`:
$\mathcal{R}_N^{\mathrm{MPC-MCI, init}}(x_0) \subseteq
\mathcal{R}_{N+1}^{\mathrm{MPC-MCI, init}}(x_0)$. -/
theorem reachableSetMPCMCIInit_subset_succ
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) (x₀ : X) :
    reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀ ⊆ reachableSetMPCMCIInit f 𝕏 𝕌 h d (N + 1) x₀ := by
  intro x₁ ⟨hx₁, π, hflow1, hstep, hterm⟩
  rcases hcbf.isControlledInvariant_safeSet.2 (flow f π N x₀) hterm with ⟨u_hat, hu_hat, hfu_hat⟩
  let π_hat : ℕ → U := concatControl N π (fun _ ↦ u_hat)
  have hflow_le : ∀ k ≤ N, flow f π_hat k x₀ = flow f π k x₀ :=
    fun k hk ↦ flow_concatControl_le f N π (fun _ ↦ u_hat) x₀ hk
  have hflow_top : flow f π_hat (N + 1) x₀ = f (flow f π N x₀) u_hat := by
    rw [flow_succ, hflow_le N le_rfl]
    simp [π_hat]
  refine ⟨hx₁, π_hat, ?_, fun i hi ↦ ?_, ?_⟩
  · rw [hflow_le 1 hN, hflow1]
  · by_cases hi_lt : i < N
    · dsimp only [π_hat]
      rw [concatControl_of_lt π (fun _ ↦ u_hat) hi_lt, hflow_le i hi_lt.le]
      exact hstep i hi_lt
    · have hi_eq : i = N := Nat.le_antisymm (Nat.le_of_lt_succ hi) (not_lt.mp hi_lt)
      subst hi_eq
      dsimp only [π_hat]
      rw [concatControl_of_ge π (fun _ ↦ u_hat) le_rfl]
      rw [hflow_le i le_rfl]
      exact ⟨hu_hat, hterm.1, hcomp _ hterm.1 hterm.2⟩
  · rw [hflow_top]
    exact hfu_hat

/-- **Reachability Enhancement Theorem (Eqs. (31a)–(31c))**: combined statement of
$\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}} = \mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}}$,
$\mathcal{R}_{1, 1}^{\mathrm{NMPC-DCBF}} = \mathcal{R}_1^{\mathrm{MPC-MCI}}$, and
$\mathcal{R}_N^{\mathrm{MPC-MCI}} \subseteq \mathcal{R}_{N+1}^{\mathrm{MPC-MCI}}$. -/
theorem reachability_enhancement
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x₀ : X) :
    reachableSetNMPC f 𝕏 𝕌 h N M x₀ = reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ ∧
      reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ = reachableSetMPCMCI f 𝕏 𝕌 h d 1 x₀ ∧
      reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ ⊆ reachableSetMPCMCI f 𝕏 𝕌 h d (N + 1) x₀ :=
  ⟨reachableSetNMPC_eq_one_one hcbf hN hM x₀,
    reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one hcomp x₀,
    reachableSetMPCMCI_subset_succ hcbf hcomp hN x₀⟩

/-- Monotonicity of $\mathcal{R}_N^{\mathrm{MPC-MCI}}(x_0)$ with respect to the prediction horizon
for $1 \le N_1 \le N_2$. -/
theorem reachableSetMPCMCI_mono
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) (x₀ : X) :
    reachableSetMPCMCI f 𝕏 𝕌 h d N₁ x₀ ⊆ reachableSetMPCMCI f 𝕏 𝕌 h d N₂ x₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    exact (ih (Nat.le_add_right N₁ k)).trans
      (reachableSetMPCMCI_subset_succ hcbf hcomp (hN₁.trans (Nat.le_add_right N₁ k)) x₀)

/-- **Reachability dominance (Remark 2)**: for any $N \ge 1$ and $M \ge 1$, the one-step reachable
set of NMPC-DCBF is contained in that of MPC-MCI:
$\mathcal{R}_{N, M}^{\mathrm{NMPC-DCBF}}(x_0) \subseteq \mathcal{R}_N^{\mathrm{MPC-MCI}}(x_0)$. -/
theorem reachableSetNMPC_subset_reachableSetMPCMCI
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x₀ : X) :
    reachableSetNMPC f 𝕏 𝕌 h N M x₀ ⊆ reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ := by
  rw [reachableSetNMPC_eq_one_one hcbf hN hM x₀,
    reachableSetNMPC_one_one_eq_reachableSetMPCMCI_one hcomp x₀]
  exact reachableSetMPCMCI_mono hcbf hcomp le_rfl hN x₀

/-- For $N \ge 1$, the MPC-MCI optimization problem (Problem 4) is feasible at $x_0$ if and only if
the one-step reachable set `reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀` is non-empty. -/
theorem isMCMCIFeasible_iff_reachableSetMPCMCIInit_nonempty
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    {N : ℕ} (hN : 1 ≤ N) (x₀ : X) :
    IsMCMCIFeasible f 𝕏 𝕌 h d N x₀ ↔ (reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀).Nonempty := by
  refine ⟨fun ⟨π, hstep, hterm⟩ ↦ ?_, fun ⟨x₁, _, π, _, hstep, hterm⟩ ↦ ?_⟩
  · have hx₁ : flow f π 1 x₀ ∈ 𝕏 := by
      by_cases h1 : 1 < N
      · exact (hstep 1 h1).1
      · have hN1 : N = 1 := Nat.le_antisymm (not_lt.mp h1) hN
        rw [← hN1]
        exact hterm.1
    exact ⟨flow f π 1 x₀, hx₁, π, rfl, fun i hi ↦ ⟨(hstep i hi).2.1, (hstep i hi).1,
      (hstep i hi).2.2⟩, hterm⟩
  · exact ⟨π, fun i hi ↦ ⟨(hstep i hi).2.1, (hstep i hi).1, (hstep i hi).2.2⟩, hterm⟩

/-- Non-emptiness of `reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀` for $N \ge 1$ guarantees initial
feasibility of Problem 4 at $x_0$ and infinite-horizon safety
$x_0 \in \mathcal{X}_{\mathrm{safe}}^*$. -/
theorem mem_maximalSafeSet_of_reachableSetMPCMCIInit_nonempty
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N : ℕ} (hN : 1 ≤ N) {x₀ : X}
    (hne : (reachableSetMPCMCIInit f 𝕏 𝕌 h d N x₀).Nonempty) :
    IsMCMCIFeasible f 𝕏 𝕌 h d N x₀ ∧ x₀ ∈ maximalSafeSet f 𝕏 𝕌 d := by
  have hfeas := (isMCMCIFeasible_iff_reachableSetMPCMCIInit_nonempty hN x₀).mpr hne
  exact ⟨hfeas, mem_maximalSafeSet_of_isMCMCIFeasible hcbf hcomp hfeas⟩

/-- **Monotone expansion of the MPC-MCI feasible state set**: for $1 \le N_1 \le N_2$, the set of
feasible initial states `feasibleSetMPCMCI` expands monotonically with the prediction horizon:
`feasibleSetMPCMCI f 𝕏 𝕌 h d N₁ ⊆ feasibleSetMPCMCI f 𝕏 𝕌 h d N₂`. -/
theorem feasibleSetMPCMCI_mono
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    feasibleSetMPCMCI f 𝕏 𝕌 h d N₁ ⊆ feasibleSetMPCMCI f 𝕏 𝕌 h d N₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    refine (ih (Nat.le_add_right N₁ k)).trans fun x₀ ⟨hx₀, hfeas⟩ ↦ ⟨hx₀, ?_⟩
    have hNk : 1 ≤ N₁ + k := hN₁.trans (Nat.le_add_right N₁ k)
    rw [← Nat.add_assoc,
      isMCMCIFeasible_iff_reachableSetMPCMCIInit_nonempty (Nat.le_succ_of_le hNk)]
    rw [isMCMCIFeasible_iff_reachableSetMPCMCIInit_nonempty hNk] at hfeas
    exact hfeas.mono (reachableSetMPCMCIInit_subset_succ hcbf hcomp hNk x₀)

end ReachabilityEnhancement

end Papers.arxiv_2605_05575
