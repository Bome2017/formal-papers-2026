module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunal Garg and Xi Yu, "Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism", arXiv:2603.13529v1 (submitted 2026-03-13, updated 2026-03-17),
https://arxiv.org/abs/2603.13529. Original paper copyright (c) 2026 Kunal Garg and Xi Yu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_13529.DynamicsAndCosts

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Broadcast Communication Protocol and Delay-Aware Position Estimation

This module formalizes Sections 4.1 ("Communication protocol") and 4.2 ("Position estimation") of
Kunal Garg and Xi Yu, *"Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism"* (`IROS_main.tex`, lines 378–500):

1. **Broadcast communication delay and latest-timestamp selection (Section 4.1, lines 378–393)**:
   - `Papers.arxiv_2603_13529.commDelay`: propagation plus transmission time delay
     $\delta T = d / v + \delta T_l$ and its uniform upper bound $\frac{R}{v} + \delta T_M$.
   - `Papers.arxiv_2603_13529.latestBroadcastTimestamp` and
     `Papers.arxiv_2603_13529.latestBroadcastPositions`: latest timestamp
     $t_i^l = \max_{k \in \mathcal{N}_l(t)} t_i^k$ and corresponding received position set
     $p_i^l = \{p_i^k \mid k \in \mathcal{N}_l(t),\, t_i^k = t_i^l\}$.
2. **Exponentially stabilizing feedback policy and disturbance error bound (Section 4.2,
   Assumption 1 & Theorem 1, lines 398–456)**:
   - `Papers.arxiv_2603_13529.IsExpStablePolicy` (`\label{assum: stable policy}`) and
     `Papers.arxiv_2603_13529.IsContractingAlongRef`: quadratic contraction along a reference
     trajectory $\dot{x}_{i,r} = F(x_{i,r})$ with rate $\lambda > 1/2$.
   - `Papers.arxiv_2603_13529.error_bound_le` (`\label{thm: error bound}`, line 445 / eq. (5)):
     proves the repaired error bound
     $\|\varphi_{i,0}(t) - \varphi_{i,d}(t)\| \le
     \sqrt{\frac{2(1 - e^{-(\lambda - 1/2)t})}{2\lambda - 1}}\,d_M$ for all $t \ge 0$ via
     Lyapunov comparison on $[0, \infty)$.
   - `Papers.arxiv_2603_13529.erratum_thm1_square_dM_counterexample`: explicit 1D linear system
     witness showing that the displayed $d_M^2$ bound at line 416 fails for $d_M = 1/10$ while
     `error_bound_le` holds.
   - `Papers.arxiv_2603_13529.posErrorRadius` ($\epsilon_{\delta t}$, eq. (5), line 455):
     monotonicity in $\delta t \ge 0$ (`posErrorRadius_mono`) showing why maximizing $t_i^l$
     minimizes estimation error.
3. **1-hop, multi-hop, and edge-refined position uncertainty sets (eqs. (6)–(7), lines 458–498)**:
   - `Papers.arxiv_2603_13529.oneHopPosRegion`
     ($P_l^i(t) = \overline{B}_{v\delta t_l}(p_i(t)) \cap
     \overline{B}_{\epsilon_{\delta t_l}}(p_l(t_l))$),
     `Papers.arxiv_2603_13529.multiHopPosRegion` ($P_m^1(t)$), and
     `Papers.arxiv_2603_13529.edgeRefinedPosRegion` with soundness and shrinkage proofs.

## Main declarations

- **Communication protocol (Section 4.1)**:
  - `Papers.arxiv_2603_13529.commDelay`, `Papers.arxiv_2603_13529.commDelay_def`,
    `Papers.arxiv_2603_13529.commDelay_le_bound`
  - `Papers.arxiv_2603_13529.latestBroadcastTimestamp`,
    `Papers.arxiv_2603_13529.latestBroadcastTimestamp_def`,
    `Papers.arxiv_2603_13529.le_latestBroadcastTimestamp`,
    `Papers.arxiv_2603_13529.latestBroadcastTimestamp_le`,
    `Papers.arxiv_2603_13529.exists_mem_latestBroadcastTimestamp_eq`
  - `Papers.arxiv_2603_13529.latestBroadcastPositions`,
    `Papers.arxiv_2603_13529.mem_latestBroadcastPositions_iff`,
    `Papers.arxiv_2603_13529.latestBroadcastPositions_nonempty`
- **Stability policy & Theorem 1 (Section 4.2)**:
  - `Papers.arxiv_2603_13529.IsExpStablePolicy`,
    `Papers.arxiv_2603_13529.isExpStablePolicy_iff`
  - `Papers.arxiv_2603_13529.IsContractingAlongRef`,
    `Papers.arxiv_2603_13529.IsContractingAlongRef.to_isExpStablePolicy`
  - `Papers.arxiv_2603_13529.error_bound_le`
  - `Papers.arxiv_2603_13529.erratum_thm1_square_dM_counterexample`
  - `Papers.arxiv_2603_13529.posErrorRadius`, `Papers.arxiv_2603_13529.posErrorRadius_def`,
    `Papers.arxiv_2603_13529.posErrorRadius_nonneg`,
    `Papers.arxiv_2603_13529.posErrorRadius_zero`,
    `Papers.arxiv_2603_13529.posErrorRadius_mono`,
    `Papers.arxiv_2603_13529.posErrorRadius_le_asymptotic`
- **1-hop, multi-hop & edge-refined position uncertainty sets**:
  - `Papers.arxiv_2603_13529.oneHopPosRegion`, `Papers.arxiv_2603_13529.mem_oneHopPosRegion`,
    `Papers.arxiv_2603_13529.oneHopPosRegion_subset_errorBall`
  - `Papers.arxiv_2603_13529.multiHopPosRegion`,
    `Papers.arxiv_2603_13529.mem_multiHopPosRegion_cons`,
    `Papers.arxiv_2603_13529.multiHopPosRegion_subset_errorBall`
  - `Papers.arxiv_2603_13529.edgeRefinedPosRegion`,
    `Papers.arxiv_2603_13529.mem_edgeRefinedPosRegion`
  - `Papers.arxiv_2603_13529.positionEstimation_witness`

## Source correspondence

Corresponds to `IROS_main.tex`, Sections 4.1–4.2 (lines 378–500):
- Lines 383–391 ($\delta T = d/v + \delta T_l$, $t_i^l$, $p_i^l$):
  `commDelay`, `commDelay_le_bound`, `latestBroadcastTimestamp`, `latestBroadcastPositions`.
- Lines 398–406 (`\label{assum: stable policy}`): `IsExpStablePolicy`, `IsContractingAlongRef`.
- Lines 413–448 (`\label{thm: error bound}`, repaired bound at line 445): `error_bound_le`,
  `erratum_thm1_square_dM_counterexample`.
- Lines 455–498 ($\epsilon_{\delta t}$, `\label{eq: pos est 1 hop}`,
  `\label{eq: pos est multi hop}`, connectivity refinement): `posErrorRadius`,
  `oneHopPosRegion`, `multiHopPosRegion`, `edgeRefinedPosRegion`.

## Formalization notes

See `Papers/arxiv_2603_13529/README.md` (`## Formalization Notes`) for details on the Theorem 1
display discrepancy at line 416 (`erratum_thm1_square_dM_counterexample`) versus the proof
conclusion at line 445 / eq. (5), as well as the explicit contraction hypotheses along both
$\phi_{i,0}$ and $\phi_{i,d}$ in `error_bound_le` (matching line 424 of the proof).
-/

@[expose] public section

namespace Papers.arxiv_2603_13529

open SimpleGraph

/-! ### 1. Broadcast Communication Delay and Latest-Timestamp Protocol (Section 4.1) -/

section CommunicationProtocol

/-- Total communication delay $\delta T = d / v + \delta T_l$ for a message of temporal length
`δTl` propagating across distance `d` at medium speed `v`. -/
noncomputable def commDelay (d v δTl : ℝ) : ℝ :=
  d / v + δTl

/-- Definitional unfolding of `commDelay`. -/
theorem commDelay_def (d v δTl : ℝ) : commDelay d v δTl = d / v + δTl :=
  rfl

/-- Uniform upper bound $\delta T \le R / v + \delta T_M$ when $0 < v$, $d \le R$, and
$\delta T_l \le \delta T_M$. -/
theorem commDelay_le_bound {d R v δTl δTM : ℝ} (hv : 0 < v) (hd : d ≤ R) (hδ : δTl ≤ δTM) :
    commDelay d v δTl ≤ R / v + δTM := by
  rw [commDelay_def]
  exact add_le_add (div_le_div_of_nonneg_right hd hv.le) hδ

/-- Latest timestamp $t_i^l = \max_{k \in \mathcal{N}_l} t_i^k$ of information about robot `i`
available to robot `l` from a nonempty finite neighbor set `N_l`. -/
def latestBroadcastTimestamp {V : Type*} (N_l : Finset V) (hN : N_l.Nonempty) (ts : V → ℝ) : ℝ :=
  N_l.sup' hN ts

/-- Definitional unfolding of `latestBroadcastTimestamp`. -/
theorem latestBroadcastTimestamp_def {V : Type*} (N_l : Finset V) (hN : N_l.Nonempty)
    (ts : V → ℝ) :
    latestBroadcastTimestamp N_l hN ts = N_l.sup' hN ts :=
  rfl

/-- Every neighbor `k ∈ N_l` has timestamp `ts k ≤ latestBroadcastTimestamp N_l hN ts`. -/
theorem le_latestBroadcastTimestamp {V : Type*} {N_l : Finset V} (hN : N_l.Nonempty)
    (ts : V → ℝ) {k : V} (hk : k ∈ N_l) :
    ts k ≤ latestBroadcastTimestamp N_l hN ts :=
  Finset.le_sup' ts hk

/-- If every neighbor `k ∈ N_l` carries a valid timestamp `ts k ≤ t`, then so does
`latestBroadcastTimestamp N_l hN ts`. -/
theorem latestBroadcastTimestamp_le {V : Type*} {N_l : Finset V} (hN : N_l.Nonempty)
    {ts : V → ℝ} {t : ℝ} (hts : ∀ k ∈ N_l, ts k ≤ t) :
    latestBroadcastTimestamp N_l hN ts ≤ t :=
  Finset.sup'_le hN ts hts

/-- At least one neighbor `k ∈ N_l` attains the maximum timestamp
`latestBroadcastTimestamp N_l hN ts`. -/
theorem exists_mem_latestBroadcastTimestamp_eq {V : Type*} (N_l : Finset V) (hN : N_l.Nonempty)
    (ts : V → ℝ) :
    ∃ k ∈ N_l, ts k = latestBroadcastTimestamp N_l hN ts := by
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hN ts
  exact ⟨k, hk, heq.symm⟩

/-- Set of latest broadcast positions
$p_i^l = \{p_i^k \mid k \in \mathcal{N}_l,\, t_i^k = t_i^l\}$ retained by robot `l` for robot `i`.
-/
def latestBroadcastPositions {V : Type*} (N_l : Finset V) (hN : N_l.Nonempty)
    (ts : V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ k ∈ N_l, ts k = latestBroadcastTimestamp N_l hN ts ∧ pos k = p}

@[simp, grind =]
theorem mem_latestBroadcastPositions_iff {V : Type*} (N_l : Finset V) (hN : N_l.Nonempty)
    (ts : V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ latestBroadcastPositions N_l hN ts pos ↔
      ∃ k ∈ N_l, ts k = latestBroadcastTimestamp N_l hN ts ∧ pos k = p :=
  Iff.rfl

/-- The set `latestBroadcastPositions` is always nonempty whenever `N_l` is nonempty. -/
theorem latestBroadcastPositions_nonempty {V : Type*} (N_l : Finset V) (hN : N_l.Nonempty)
    (ts : V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 3)) :
    (latestBroadcastPositions N_l hN ts pos).Nonempty := by
  obtain ⟨k, hk, hts⟩ := exists_mem_latestBroadcastTimestamp_eq N_l hN ts
  exact ⟨pos k, k, hk, hts, rfl⟩

end CommunicationProtocol

/-! ### 2. Exponentially Stabilizing Policy, Theorem 1, and Erratum 1 (Section 4.2) -/

section ErrorBound

/-- Exponentially stabilizing feedback condition (`\label{assum: stable policy}`): along a
reference trajectory `x_r` solving $\dot{x}_r = F(x_r)$, trajectory `φ` satisfies
$\langle \varphi(t) - x_r(t), F(\varphi(t)) - F(x_r(t))\rangle \le
-\lambda \|\varphi(t) - x_r(t)\|^2$ for all $t \ge 0$ with $\lambda > 1/2$. -/
def IsExpStablePolicy {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_r φ : ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  1 / 2 < lam ∧
    IsClosedLoopSol F (fun _ _ ↦ 0) (x_r 0) x_r ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      inner ℝ (φ t - x_r t) (F (φ t) - F (x_r t)) ≤ -lam * ‖φ t - x_r t‖ ^ 2

@[simp, grind =]
theorem isExpStablePolicy_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_r φ : ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    IsExpStablePolicy F x_r φ lam ↔
      1 / 2 < lam ∧
        IsClosedLoopSol F (fun _ _ ↦ 0) (x_r 0) x_r ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          inner ℝ (φ t - x_r t) (F (φ t) - F (x_r t)) ≤ -lam * ‖φ t - x_r t‖ ^ 2 :=
  Iff.rfl

/-- Uniform one-sided contraction of `F` around reference trajectory `x_r` with rate
$\lambda > 1/2$, implying `IsExpStablePolicy` along every trajectory. -/
def IsContractingAlongRef {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_r : ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  1 / 2 < lam ∧
    IsClosedLoopSol F (fun _ _ ↦ 0) (x_r 0) x_r ∧
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin n),
      inner ℝ (y - x_r t) (F y - F (x_r t)) ≤ -lam * ‖y - x_r t‖ ^ 2

/-- Uniform contraction along `x_r` implies `IsExpStablePolicy` for any trajectory `φ`. -/
theorem IsContractingAlongRef.to_isExpStablePolicy {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x_r : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : IsContractingAlongRef F x_r lam) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsExpStablePolicy F x_r φ lam :=
  ⟨h.1, h.2.1, fun t ht ↦ h.2.2 t ht (φ t)⟩

private lemma hasDerivWithinAt_half_norm_sq {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {y' : EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * ‖y u‖ ^ 2) (inner ℝ (y t) y') s t := by
  have hnsq : HasDerivWithinAt (fun u ↦ ‖y u‖ ^ 2) (2 * inner ℝ (y t) y') s t :=
    hy.norm_sq
  have heq : (1 / 2 : ℝ) * (2 * inner ℝ (y t) y') = inner ℝ (y t) y' := by ring
  rw [← heq]
  exact hnsq.const_mul (1 / 2 : ℝ)

private lemma nonpos_on_Ici_of_hasDerivWithinAt_nonpos {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : g 0 ≤ 0)
    (hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      ∃ g' : ℝ, HasDerivWithinAt g g' (Set.Ici 0) t ∧ g' ≤ 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), g t ≤ 0 := by
  intro t ht
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (hf := hg_cont.mono Set.Icc_subset_Ici_self) (ha := hg0) (hB := continuousOn_const)
    (hB' := fun x _ ↦ hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ))
    (bound := fun x hx r hr ↦ ?_) ⟨ht, le_rfl⟩
  obtain ⟨g', hg', hg'_le⟩ := hg_deriv x hx.1
  have htend : Filter.Tendsto (slope g x) (nhdsWithin x (Set.Ioi x)) (nhds g') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg').mono_left
      (nhdsWithin_mono x fun z hz ↦ ⟨hx.1.trans (le_of_lt hz), ne_of_gt hz⟩)
  exact (htend.eventually (gt_mem_nhds (hg'_le.trans_lt hr))).frequently

private lemma ode_comparison_exp_le {V : ℝ → ℝ}
    (hcont : ContinuousOn V (Set.Ici 0)) (hV0 : V 0 = 0)
    {μ c : ℝ} (hμ : 0 < μ)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      ∃ v' : ℝ, HasDerivWithinAt V v' (Set.Ici 0) t ∧ v' ≤ -μ * V t + c) :
    ∀ t ∈ Set.Ici (0 : ℝ), V t ≤ (c / μ) * (1 - Real.exp (-μ * t)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * (V t - c / μ)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcont.sub continuousOn_const)
  have hg0_eq : g 0 = -c / μ := by
    simp only [g, mul_zero, Real.exp_zero, one_mul, hV0, zero_sub]
    ring
  let h : ℝ → ℝ := fun t ↦ g t - (-c / μ)
  have hh_cont : ContinuousOn h (Set.Ici 0) := hg_cont.sub continuousOn_const
  have hh0 : h 0 ≤ 0 := by simp [h, hg0_eq]
  have hh_le := nonpos_on_Ici_of_hasDerivWithinAt_nonpos hh_cont hh0 fun t ht ↦ by
    obtain ⟨v', hv', hv'_le⟩ := hderiv t ht
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (μ * u))
        (Real.exp (μ * t) * μ) (Set.Ici 0) t := by
      simpa [mul_comm] using ((hasDerivWithinAt_id t (Set.Ici 0)).const_mul μ).exp
    have hdh : HasDerivWithinAt h
        (Real.exp (μ * t) * μ * (V t - c / μ) + Real.exp (μ * t) * v') (Set.Ici 0) t :=
      (hexp.mul (hv'.sub_const (c / μ))).sub_const (-c / μ)
    refine ⟨_, hdh, ?_⟩
    have hfac : Real.exp (μ * t) * μ * (V t - c / μ) + Real.exp (μ * t) * v' =
        Real.exp (μ * t) * (v' - (-μ * V t + c)) := by
      have hμ_ne : μ ≠ 0 := hμ.ne'
      field_simp [hμ_ne]
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hv'_le)
  intro t ht
  have hgt_le : g t ≤ -c / μ := sub_nonpos.mp (hh_le t ht)
  have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hgt_le hexp_pos.le
  have hcancel : Real.exp (-μ * t) * g t = V t - c / μ := by
    simp only [g, ← mul_assoc, ← Real.exp_add]
    have hsum : -μ * t + μ * t = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  have hfinal : V t ≤ c / μ + Real.exp (-μ * t) * (-c / μ) := by linarith
  calc V t ≤ c / μ + Real.exp (-μ * t) * (-c / μ) := hfinal
    _ = (c / μ) * (1 - Real.exp (-μ * t)) := by ring

/-- **Theorem 1 (`\label{thm: error bound}`, repaired form at line 445 / eq. (5))**:
under uniform disturbance bound `‖d t x‖ ≤ d_M` (`0 ≤ d_M`), initial state coincidence
`φ₀ 0 = φd 0 = x_r 0`, and exponential stabilization (`IsExpStablePolicy` with rate `1 / 2 < lam`),
the trajectory deviation `‖φ₀ t - φd t‖` satisfies
$$\|\varphi_0(t) - \varphi_d(t)\| \le
\sqrt{\frac{2(1 - e^{-(\lambda - 1/2)t})}{2\lambda - 1}}\,d_M$$
for all $t \ge 0$. -/
theorem error_bound_le {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {x_r φ₀ φd : ℝ → EuclideanSpace ℝ (Fin n)}
    {lam d_M : ℝ} (hd_M : 0 ≤ d_M)
    (hd_bound : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n), ‖d t x‖ ≤ d_M)
    (hsol₀ : IsClosedLoopSol F (fun _ _ ↦ 0) x₀ φ₀)
    (hsold : IsClosedLoopSol F d x₀ φd)
    (hinit : x₀ = x_r 0)
    (hstab₀ : IsExpStablePolicy F x_r φ₀ lam)
    (hstabd : IsExpStablePolicy F x_r φd lam) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      ‖φ₀ t - φd t‖ ≤
        Real.sqrt (2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) * d_M := by
  have hlam : 1 / 2 < lam := hstab₀.1
  have hxr_sol : IsClosedLoopSol F (fun _ _ ↦ 0) (x_r 0) x_r := hstab₀.2.1
  let e₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φ₀ t - x_r t
  let ed : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φd t - x_r t
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖e₀ t‖ ^ 2 + (1 / 2 : ℝ) * ‖ed t‖ ^ 2
  have he₀_cont : ContinuousOn e₀ (Set.Ici 0) := hsol₀.continuousOn.sub hxr_sol.continuousOn
  have hed_cont : ContinuousOn ed (Set.Ici 0) := hsold.continuousOn.sub hxr_sol.continuousOn
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    (continuousOn_const.mul (he₀_cont.norm.pow 2)).add
      (continuousOn_const.mul (hed_cont.norm.pow 2))
  have hV0 : V 0 = 0 := by
    simp [V, e₀, ed, hsol₀.init, hsold.init, hinit]
  have hμ : 0 < lam - 1 / 2 := by linarith
  have hV_bound :=
    ode_comparison_exp_le hV_cont hV0 hμ (c := (1 / 2 : ℝ) * d_M ^ 2) fun t ht ↦ by
      have hd₀ := (hsol₀.hasDerivWithinAt ht).sub (hxr_sol.hasDerivWithinAt ht)
      have hdd := (hsold.hasDerivWithinAt ht).sub (hxr_sol.hasDerivWithinAt ht)
      simp only [add_zero] at hd₀ hdd
      have hdd' : HasDerivWithinAt ed (F (φd t) - F (x_r t) + d t (φd t)) (Set.Ici 0) t := by
        convert hdd using 1
        abel
      have hv₀ : HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * ‖e₀ u‖ ^ 2)
          (inner ℝ (e₀ t) (F (φ₀ t) - F (x_r t))) (Set.Ici 0) t :=
        hasDerivWithinAt_half_norm_sq hd₀
      have hvd : HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * ‖ed u‖ ^ 2)
          (inner ℝ (ed t) (F (φd t) - F (x_r t) + d t (φd t))) (Set.Ici 0) t :=
        hasDerivWithinAt_half_norm_sq hdd'
      refine ⟨inner ℝ (e₀ t) (F (φ₀ t) - F (x_r t)) +
          inner ℝ (ed t) (F (φd t) - F (x_r t) + d t (φd t)), hv₀.add hvd, ?_⟩
      rw [inner_add_right]
      have h1 : inner ℝ (e₀ t) (F (φ₀ t) - F (x_r t)) ≤ -lam * ‖e₀ t‖ ^ 2 := hstab₀.2.2 t ht
      have h2 : inner ℝ (ed t) (F (φd t) - F (x_r t)) ≤ -lam * ‖ed t‖ ^ 2 := hstabd.2.2 t ht
      have h3 : inner ℝ (ed t) (d t (φd t)) ≤ ‖ed t‖ * d_M :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hd_bound t ht (φd t)) (norm_nonneg _))
      have hyoung : ‖ed t‖ * d_M ≤ (1 / 2 : ℝ) * ‖ed t‖ ^ 2 + (1 / 2 : ℝ) * d_M ^ 2 := by
        have hsq : 0 ≤ (‖ed t‖ - d_M) ^ 2 := sq_nonneg _
        linarith
      have hcmp : -lam * ‖e₀ t‖ ^ 2 - (lam - 1 / 2) * ‖ed t‖ ^ 2 ≤ -(lam - 1 / 2) * V t := by
        dsimp [V]
        have h0sq : 0 ≤ ‖e₀ t‖ ^ 2 := sq_nonneg _
        have hdsq : 0 ≤ ‖ed t‖ ^ 2 := sq_nonneg _
        nlinarith
      linarith
  have he₀_zero : ∀ t ∈ Set.Ici (0 : ℝ), φ₀ t = x_r t := by
    let V₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖e₀ t‖ ^ 2
    have hV₀_cont : ContinuousOn V₀ (Set.Ici 0) :=
      continuousOn_const.mul (he₀_cont.norm.pow 2)
    have hV₀0 : V₀ 0 ≤ 0 := by simp [V₀, e₀, hsol₀.init, hinit]
    have hV₀_le := nonpos_on_Ici_of_hasDerivWithinAt_nonpos hV₀_cont hV₀0 fun t ht ↦ by
      have hd₀ := (hsol₀.hasDerivWithinAt ht).sub (hxr_sol.hasDerivWithinAt ht)
      simp only [add_zero] at hd₀
      have hv₀ : HasDerivWithinAt V₀ (inner ℝ (e₀ t) (F (φ₀ t) - F (x_r t))) (Set.Ici 0) t :=
        hasDerivWithinAt_half_norm_sq hd₀
      have h1 : inner ℝ (e₀ t) (F (φ₀ t) - F (x_r t)) ≤ -lam * ‖e₀ t‖ ^ 2 :=
        hstab₀.2.2 t ht
      have hnonpos : -lam * ‖e₀ t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact ⟨_, hv₀, h1.trans hnonpos⟩
    intro t ht
    have hle0 : V₀ t ≤ 0 := hV₀_le t ht
    have hge0 : 0 ≤ V₀ t := by dsimp [V₀]; positivity
    have heq0 : (1 / 2 : ℝ) * ‖e₀ t‖ ^ 2 = 0 := le_antisymm hle0 hge0
    have hnorm0 : ‖e₀ t‖ = 0 := by
      have hsq0 : ‖e₀ t‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  intro t ht
  have hVt := hV_bound t ht
  have htwoV : ‖φ₀ t - φd t‖ ^ 2 ≤ 2 * V t := by
    rw [he₀_zero t ht, norm_sub_rev]
    dsimp [V, ed]
    have h0sq : 0 ≤ ‖e₀ t‖ ^ 2 := sq_nonneg _
    linarith
  have hcoeff : 2 * (((1 / 2 : ℝ) * d_M ^ 2) / (lam - 1 / 2) *
      (1 - Real.exp (-(lam - 1 / 2) * t))) =
      (2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) * d_M ^ 2 := by
    have h1 : lam - 1 / 2 ≠ 0 := hμ.ne'
    have h2 : 2 * lam - 1 ≠ 0 := by linarith
    field_simp [h1, h2]
  have hsq_le : ‖φ₀ t - φd t‖ ^ 2 ≤
      (2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) * d_M ^ 2 := by
    calc ‖φ₀ t - φd t‖ ^ 2 ≤ 2 * V t := htwoV
      _ ≤ 2 * (((1 / 2 : ℝ) * d_M ^ 2) / (lam - 1 / 2) *
            (1 - Real.exp (-(lam - 1 / 2) * t))) :=
          mul_le_mul_of_nonneg_left hVt (by norm_num)
      _ = (2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) * d_M ^ 2 := hcoeff
  have hnonneg : 0 ≤ 2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1) := by
    have hexp_le : Real.exp (-(lam - 1 / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
    have hden : 0 < 2 * lam - 1 := by linarith
    exact div_nonneg (by linarith) hden.le
  calc ‖φ₀ t - φd t‖ = Real.sqrt (‖φ₀ t - φd t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) * d_M ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) *
          Real.sqrt (d_M ^ 2) := Real.sqrt_mul hnonneg _
    _ = Real.sqrt (2 * (1 - Real.exp (-(lam - 1 / 2) * t)) / (2 * lam - 1)) * d_M := by
        rw [Real.sqrt_sq hd_M]

/-- **Erratum 1 counterexample (Section 4.2, Theorem 1, line 416)**: on $\mathbb{R}^1$ with
$F(x) = -x$ ($\lambda = 1 > 1/2$), $x_r \equiv 0$, $x_0 = 0$, and constant disturbance
$d(t, x) = d_M = 1/10$, all hypotheses of Assumption 1 and Theorem 1 hold, yet at $t = 1$ the
literal line-416 bound $\frac{\sqrt{2}}{2\lambda - 1} d_M^2 (1 - e^{-(\lambda - 1/2)t})$ is
strictly smaller than $\|\varphi_0(1) - \varphi_d(1)\| = \frac{1}{10}(1 - e^{-1})$. -/
theorem erratum_thm1_square_dM_counterexample :
    let u1 : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let d : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ (1 / 10 : ℝ) • u1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x_r : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let φ₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let φd : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ((1 / 10 : ℝ) * (1 - Real.exp (-t))) • u1
    IsClosedLoopSol F (fun _ _ ↦ 0) x₀ φ₀ ∧
      IsClosedLoopSol F d x₀ φd ∧
      IsContractingAlongRef F x_r 1 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 1), ‖d t x‖ ≤ 1 / 10) ∧
      Real.sqrt 2 / (2 * (1 : ℝ) - 1) * ((1 / 10 : ℝ) ^ 2) *
        (1 - Real.exp (-((1 : ℝ) - 1 / 2) * 1)) < ‖φ₀ 1 - φd 1‖ := by
  intro u1 F d x₀ x_r φ₀ φd
  have hnorm_unit : ‖u1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u1]
  have hsol_zero : IsClosedLoopSol F (fun _ _ ↦ 0) x₀ φ₀ := by
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    simpa [F, φ₀] using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin 1))
  have hsold : IsClosedLoopSol F d x₀ φd := by
    have hcont : Continuous φd :=
      (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).smul
        continuous_const
    refine ⟨by simp [φd, x₀], hcont.continuousOn, fun t _ ↦ ?_⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (1 - Real.exp (-s)))
        ((1 / 10 : ℝ) * Real.exp (-t)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      convert (hexp.const_sub (1 : ℝ)).const_mul (1 / 10 : ℝ) using 1
      ring
    have hφ : HasDerivAt φd (((1 / 10 : ℝ) * Real.exp (-t)) • u1) t := hd1.smul_const u1
    have heq : ((1 / 10 : ℝ) * Real.exp (-t)) • u1 = F (φd t) + d t (φd t) := by
      ext i
      fin_cases i
      simp only [F, d, φd, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq] at hφ
    exact hφ.hasDerivWithinAt
  have hcontract : IsContractingAlongRef F x_r 1 := by
    refine ⟨by norm_num, hsol_zero, fun t _ y ↦ ?_⟩
    simp only [x_r, F, sub_zero, neg_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖y‖]
  have hd_bound : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 1), ‖d t x‖ ≤ 1 / 10 := by
    intro _ _ _
    simp only [d, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
      hnorm_unit, mul_one, le_refl]
  have herr_val : ‖φ₀ 1 - φd 1‖ = (1 / 10 : ℝ) * (1 - Real.exp (-1)) := by
    simp only [φ₀, φd, zero_sub, norm_neg, norm_smul, hnorm_unit, mul_one, Real.norm_eq_abs]
    have hpos : 0 ≤ (1 / 10 : ℝ) * (1 - Real.exp (-1)) := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    exact abs_of_nonneg hpos
  have hstrict :
      Real.sqrt 2 / (2 * (1 : ℝ) - 1) * ((1 / 10 : ℝ) ^ 2) *
        (1 - Real.exp (-((1 : ℝ) - 1 / 2) * 1)) < ‖φ₀ 1 - φd 1‖ := by
    rw [herr_val]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
    have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hfactor : 1 - Real.exp (-1) = (1 - Real.exp (-1 / 2)) * (1 + Real.exp (-1 / 2)) := by
      have hsq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      rw [hsq]
      ring
    have hlhs_eq :
        Real.sqrt 2 / (2 * (1 : ℝ) - 1) * ((1 / 10 : ℝ) ^ 2) *
          (1 - Real.exp (-((1 : ℝ) - 1 / 2) * 1)) =
          (Real.sqrt 2 / 100) * (1 - Real.exp (-1 / 2)) := by
      ring_nf
    rw [hlhs_eq, hfactor]
    nlinarith
  exact ⟨hsol_zero, hsold, hcontract, hd_bound, hstrict⟩

/-- Position estimation error radius $\epsilon_{\delta t} =
\sqrt{\frac{2(1 - e^{-(\lambda - 1/2)\delta t})}{2\lambda - 1}}\,d_M$ (eq. (5), line 455). -/
noncomputable def posErrorRadius (lam d_M δt : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - Real.exp (-(lam - 1 / 2) * δt)) / (2 * lam - 1)) * d_M

/-- Definitional unfolding of `posErrorRadius`. -/
theorem posErrorRadius_def (lam d_M δt : ℝ) :
    posErrorRadius lam d_M δt =
      Real.sqrt (2 * (1 - Real.exp (-(lam - 1 / 2) * δt)) / (2 * lam - 1)) * d_M :=
  rfl

/-- `posErrorRadius` is nonnegative whenever $0 \le d_M$. -/
theorem posErrorRadius_nonneg (lam : ℝ) {d_M : ℝ} (hd_M : 0 ≤ d_M) (δt : ℝ) :
    0 ≤ posErrorRadius lam d_M δt := by
  rw [posErrorRadius_def]
  exact mul_nonneg (Real.sqrt_nonneg _) hd_M

/-- At zero delay $\delta t = 0$, `posErrorRadius lam d_M 0 = 0`. -/
@[simp]
theorem posErrorRadius_zero (lam d_M : ℝ) : posErrorRadius lam d_M 0 = 0 := by
  simp [posErrorRadius_def]

/-- Monotonicity of `posErrorRadius` in the time delay $\delta t$: smaller delay (larger received
timestamp) yields a strictly tighter or equal error bound. -/
theorem posErrorRadius_mono {lam d_M δt₁ δt₂ : ℝ} (hlam : 1 / 2 < lam) (hd_M : 0 ≤ d_M)
    (h12 : δt₁ ≤ δt₂) :
    posErrorRadius lam d_M δt₁ ≤ posErrorRadius lam d_M δt₂ := by
  rw [posErrorRadius_def, posErrorRadius_def]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hd_M
  have hexp : Real.exp (-(lam - 1 / 2) * δt₂) ≤ Real.exp (-(lam - 1 / 2) * δt₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h12 (by linarith))
  have hden : 0 < 2 * lam - 1 := by linarith
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Uniform asymptotic ceiling $\epsilon_{\delta t} \le \sqrt{\frac{2}{2\lambda - 1}}\,d_M$ for
all $\delta t \in \mathbb{R}$. -/
theorem posErrorRadius_le_asymptotic {lam d_M : ℝ} (hlam : 1 / 2 < lam) (hd_M : 0 ≤ d_M)
    (δt : ℝ) :
    posErrorRadius lam d_M δt ≤ Real.sqrt (2 / (2 * lam - 1)) * d_M := by
  rw [posErrorRadius_def]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hd_M
  have hexp : 0 < Real.exp (-(lam - 1 / 2) * δt) := Real.exp_pos _
  have hden : 0 < 2 * lam - 1 := by linarith
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end ErrorBound

/-! ### 3. 1-Hop, Multi-Hop, and Connectivity-Refined Position Regions -/

section PositionRegions

/-- 1-hop position uncertainty region $P_l^i(t) = \overline{B}_{r_{\mathrm{comm}}}(p_i(t)) \cap
\overline{B}_{r_{\mathrm{err}}}(p_l(t_l))$ (eq. (6), line 459), where $r_{\mathrm{comm}} =
v\,\delta t_l$ and $r_{\mathrm{err}} = \epsilon_{\delta t_l}$. -/
noncomputable def oneHopPosRegion (r_comm r_err : ℝ) (p_i p_l_delayed : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall p_i r_comm ∩ Metric.closedBall p_l_delayed r_err

/-- Soundness of 1-hop position estimation: if $\|p_l(t) - p_i(t)\| \le r_{\mathrm{comm}}$ and
$\|p_l(t) - p_l(t_l)\| \le r_{\mathrm{err}}$, then $p_l(t) \in P_l^i(t)$. -/
theorem mem_oneHopPosRegion {r_comm r_err : ℝ}
    {p_i p_l_delayed p_l : EuclideanSpace ℝ (Fin 3)}
    (hcomm : Dist.dist p_l p_i ≤ r_comm) (herr : Dist.dist p_l p_l_delayed ≤ r_err) :
    p_l ∈ oneHopPosRegion r_comm r_err p_i p_l_delayed :=
  ⟨hcomm, herr⟩

/-- The 1-hop intersection shrinks the disturbance error ball:
$P_l^i(t) \subseteq \overline{B}_{r_{\mathrm{err}}}(p_l(t_l))$. -/
theorem oneHopPosRegion_subset_errorBall (r_comm r_err : ℝ)
    (p_i p_l_delayed : EuclideanSpace ℝ (Fin 3)) :
    oneHopPosRegion r_comm r_err p_i p_l_delayed ⊆ Metric.closedBall p_l_delayed r_err :=
  Set.inter_subset_right

/-- Multi-hop recursive position uncertainty region $P_m^1(t)$ (eq. (7), lines 463–465): given
initial 1-hop region `P₂` and a chain of hops `hops` where each entry `(p_k, r_comm_k, r_err_k)`
gives the delayed anchor position `p_k`, hop communication radius `r_comm_k = v δt_{k-1}`, and
estimation radius `r_err_k = ε_{δt_k}`, each hop intersects the union of `closedBall p r_comm_k`
over `p ∈ P_prev` with `closedBall p_k r_err_k`. -/
noncomputable def multiHopPosRegion (P₂ : Set (EuclideanSpace ℝ (Fin 3))) :
    List (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) → Set (EuclideanSpace ℝ (Fin 3))
  | [] => P₂
  | (p_k, r_comm_k, r_err_k) :: rest =>
      let P_prev := multiHopPosRegion P₂ rest
      (⋃ p ∈ P_prev, Metric.closedBall p r_comm_k) ∩ Metric.closedBall p_k r_err_k

/-- Every multi-hop position estimate along a nonempty hop list shrinks the final anchor's
disturbance error ball. -/
theorem multiHopPosRegion_subset_errorBall (P₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (p_k : EuclideanSpace ℝ (Fin 3)) (r_comm_k r_err_k : ℝ)
    (rest : List (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ)) :
    multiHopPosRegion P₂ ((p_k, r_comm_k, r_err_k) :: rest) ⊆ Metric.closedBall p_k r_err_k :=
  Set.inter_subset_right

/-- Single-step membership propagation for `multiHopPosRegion`. -/
theorem mem_multiHopPosRegion_cons {P₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {rest : List (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ)}
    {p_prev p_curr p_k : EuclideanSpace ℝ (Fin 3)} {r_comm_k r_err_k : ℝ}
    (hprev : p_prev ∈ multiHopPosRegion P₂ rest)
    (hcomm : Dist.dist p_curr p_prev ≤ r_comm_k)
    (herr : Dist.dist p_curr p_k ≤ r_err_k) :
    p_curr ∈ multiHopPosRegion P₂ ((p_k, r_comm_k, r_err_k) :: rest) := by
  refine ⟨?_, herr⟩
  exact Set.mem_iUnion₂.mpr ⟨p_prev, hprev, hcomm⟩

/-- Connectivity-refined position uncertainty region (lines 494–498): shrinks `P_i` to points
having at least one compatible neighbor position in `P_j` within communication radius `R` for
every graph neighbor `j` of `i`. -/
def edgeRefinedPosRegion {V : Type*} (G : SimpleGraph V)
    (P : V → Set (EuclideanSpace ℝ (Fin 3))) (R : ℝ) (i : V) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {q ∈ P i | ∀ j : V, G.Adj i j → ∃ q' ∈ P j, Dist.dist q q' ≤ R}

/-- Soundness of connectivity-refined position estimation: if true positions `p : V → ℝ³` satisfy
`p k ∈ P k` for all `k` and `G ≤ commGraph p R`, then `p i ∈ edgeRefinedPosRegion G P R i`. -/
theorem mem_edgeRefinedPosRegion {V : Type*} {G : SimpleGraph V}
    {P : V → Set (EuclideanSpace ℝ (Fin 3))} {p : V → EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hP : ∀ k : V, p k ∈ P k) (hG : G ≤ commGraph p R) (i : V) :
    p i ∈ edgeRefinedPosRegion G P R i :=
  ⟨hP i, fun j hij ↦ ⟨p j, hP j, dist_le_of_le_commGraph hG hij⟩⟩

/-- Concrete non-degenerate witness instantiating `posErrorRadius`, `oneHopPosRegion`,
`multiHopPosRegion`, and `edgeRefinedPosRegion` in $\mathbb{R}^3$. -/
theorem positionEstimation_witness :
    let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]
    let P₁ : Set (EuclideanSpace ℝ (Fin 3)) := oneHopPosRegion 1 1 p₀ p₁
    let P₂ : Set (EuclideanSpace ℝ (Fin 3)) := multiHopPosRegion P₁ [(p₂, 1, 1)]
    0 < posErrorRadius 1 1 1 ∧
      p₁ ∈ P₁ ∧
      p₂ ∈ P₂ ∧
      !₂[4, 0, 0] ∉ P₂ := by
  intro p₀ p₁ p₂ P₁ P₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posErrorRadius_def, mul_one]
    refine Real.sqrt_pos.mpr ?_
    have hexp : Real.exp (-(1 - 1 / 2) * (1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · refine mem_oneHopPosRegion ?_ (by simp)
    rw [EuclideanSpace.dist_eq]
    simp [p₀, p₁, Fin.sum_univ_three]
  · refine mem_multiHopPosRegion_cons (p_prev := p₁) ?_ ?_ (by simp)
    · refine mem_oneHopPosRegion ?_ (by simp)
      rw [EuclideanSpace.dist_eq]
      simp [p₀, p₁, Fin.sum_univ_three]
    · rw [EuclideanSpace.dist_eq]
      simp only [p₁, p₂, Fin.sum_univ_three, Real.dist_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  · intro hmem
    have hball : (!₂[4, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.closedBall p₂ 1 :=
      multiHopPosRegion_subset_errorBall P₁ p₂ 1 1 [] hmem
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_three] at hball
    simp only [p₂, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hball
    rw [Real.sqrt_le_left (by norm_num)] at hball
    norm_num at hball

end PositionRegions

end Papers.arxiv_2603_13529
